"""Share compiled community dependencies across isolated proof checks."""

import hashlib
import json
import logging
import os
import re
import shutil
import tempfile
from dataclasses import dataclass

from artifact_digests import module_digests, stored_digest

OUTSIDE_IMPORT = re.compile(
    rb"(?:^|\A\xef\xbb\xbf)import (Conjectures\.[A-Za-z0-9_.]+)[ \t]*\r?$", re.MULTILINE,
)
LOCK_FILES = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
KPROOF_EXPORT_GENERATION = ".kproof-export-generation"
# Frozen solely to look up files written by the pre-upgrade controller.
LEGACY_CACHE_IMAGE = "docker.m.daocloud.io/jenkins/jenkins@sha256:4d85f6cf5a8939647921564952d12a5a761f32a3bc520c2f4e5c3cafa7ea660f"


def lock_digests(project):
    return tuple(hashlib.sha256((project / n).read_bytes()).digest() for n in LOCK_FILES)


def kproof_suffix(project):
    try:
        generation = (project.parent / KPROOF_EXPORT_GENERATION).read_text("ascii").strip()
    except FileNotFoundError:
        return ".kproof"  # Original on-disk format, including already warmed exports.
    if not re.fullmatch("[0-9a-f]{64}", generation):
        raise ValueError("Invalid trusted KProof export generation")
    return "." + generation + ".kproof"


@dataclass
class PinnedInputs:
    locks: tuple[bytes, ...]
    modules: dict[str, bytes]

    @classmethod
    def read(cls, project, work, cache=None):
        names = (work / "base-imports.txt").read_text().splitlines()
        return cls(lock_digests(project), module_digests(project, names, cache))

    def digest(self, build_id, names=None):
        digest = hashlib.sha256(build_id)
        for value in self.locks:
            digest.update(value)
        for name in sorted(self.modules if names is None else names):
            digest.update(name.encode() + b"\0")
            digest.update(self.modules[name])
        return digest.digest()


def pinned_scopes(work):
    """Old guards have only the whole-job closure. Never infer an empty scope."""
    try:
        scopes = json.loads((work / "outside-pinned-imports.json").read_bytes())
    except FileNotFoundError:
        return {}
    allowed = set((work / "base-imports.txt").read_text().splitlines())
    if not isinstance(scopes, dict) or any(
            not isinstance(names, list) or any(not isinstance(n, str) or n not in allowed for n in names)
            for names in scopes.values()):
        raise ValueError("Invalid pinned import index")
    return scopes


def context(project, work, build_id):
    return PinnedInputs.read(project, work).digest(build_id)


def compile_context(pinned, scope):
    return pinned.digest(b"goldbach-olean-v3", scope)


def key(context_digest, module, source, earlier_keys):
    # The guard only accepts one bare import per line in outside sources.
    parents = [p.decode("ascii") for p in OUTSIDE_IMPORT.findall(source)]
    return key_from_parts(context_digest, module, hashlib.sha256(source).digest(), parents, earlier_keys)


def key_from_parts(context_digest, module, source_digest, parents, earlier_keys):
    digest = hashlib.sha256(context_digest + module.encode() + b"\0" + source_digest)
    for name in parents:
        digest.update(bytes.fromhex(earlier_keys[name]))
    return digest.hexdigest()


def export_key(pinned, scope, module, source, compiled_digest, parents):
    # The exporter reads this module's compiled declarations in its imported environment.
    context = export_context(pinned, scope)
    names = [p.decode("ascii") for p in OUTSIDE_IMPORT.findall(source)]
    return key_from_parts(context, module, compiled_digest, names, parents)


def export_context(pinned, scope):
    return pinned.digest(b"goldbach-kproof-export-v1", scope)


def migrated_export_key(build_key, exact_key):
    # Historical paired exports retain their source/build restrictions. A missing
    # or replaced .olean cannot silently acquire an orphaned .kproof.
    return hashlib.sha256(b"legacy-kproof-pair\0" + bytes.fromhex(build_key) + bytes.fromhex(exact_key)).hexdigest()


def _publish(stored, artifact, digest=None):
    with tempfile.NamedTemporaryFile(dir=stored.parent) as pending:
        shutil.copyfile(artifact, pending.name)
        os.chmod(pending.name, 0o444)
        os.link(pending.name, stored)
    with stored.open("rb") as stream:
        return stored_digest(stored, stream, known=digest)


def _copy_stored(stored, artifact):
    with stored.open("rb") as stream:
        digest = stored_digest(stored, stream)
        # On Linux this keeps sendfile and SameFileError while copying the exact inode we hashed.
        shutil.copyfile(f"/proc/self/fd/{stream.fileno()}", artifact)
    return digest


def store_cached(cache, module, cache_key, artifact, *, suffix=".olean", digest=None):
    import fcntl

    stored = cache / (cache_key + suffix)
    if stored.is_file():
        return False
    with (cache / (cache_key + ".lock")).open("a+b") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if stored.is_file():
            return False
        _publish(stored, artifact, digest)
    logging.info("Lean dependency cache stored accepted module: %s", module)
    return True


def compile_cached(cache, module, cache_key, artifact, build, *, suffix=".olean"):
    import fcntl

    stored = cache / (cache_key + suffix)
    if not stored.is_file():
        with (cache / (cache_key + ".lock")).open("a+b") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            if not stored.is_file():
                logging.info("Lean dependency cache miss: %s", module)
                build()
                return _publish(stored, artifact)
    logging.info("Lean dependency cache hit: %s", module)
    return _copy_stored(stored, artifact)


def cached_export(cache, module, exact_key, build_key, dest, build, suffix):
    # Old controllers stored an export beside the .olean under its build key.
    # Keep reading that pair under its original build inputs. Only a fresh export
    # from the observed artifacts can populate the cross-build content key.
    legacy = cache / (migrated_export_key(build_key, exact_key) + suffix)
    if legacy.is_file() and not (cache / (exact_key + suffix)).is_file():
        return _copy_stored(legacy, dest)
    return compile_cached(cache, module, exact_key, dest, build, suffix=suffix)
