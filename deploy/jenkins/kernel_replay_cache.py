"""Controller-only cache of declarations produced by independent Lean kernel replay."""

import hashlib
import json
import logging
import os
import re
import stat
import tempfile
import time
from pathlib import Path

from artifact_digests import file_digest, module_digests
from lean_dep_cache import LEGACY_CACHE_IMAGE, OUTSIDE_IMPORT, PinnedInputs, key_from_parts, lock_digests
from verdict_manifest import GRH_MODULE, module_path


REPLAY_VERSIONS = {"grh": b"grh-v1", "community": b"goldbach-kernel-import-v1", "kproof": b"kproof-deps-v1"}
REPLAY_ALIASES = ".kernel-replay-domains.json"
SOURCE_TAG = b"goldbach-source-replay-v2"
LEGACY_SOURCE_TAG = f"goldbach-source-replay-v2:{LEGACY_CACHE_IMAGE}".encode()


def _directory_id(directory, final_path=None):
    info = directory.stat()
    path = (final_path or directory).resolve()
    return hashlib.sha256(os.fsencode(path) + f":{info.st_dev}:{info.st_ino}".encode()).hexdigest()


def snapshot_generation(base):
    """Proof and catalogue publications share their parent's immutable Lean environment."""
    ident = _directory_id(base)
    try:
        owner, generation = (base / ".kernel-replay-base").read_text("ascii").split()
        if owner == ident and re.fullmatch("[0-9a-f]{64}", generation):
            return generation
    except (OSError, ValueError):
        pass
    return ident


def inherit_proof_generation(base, snapshot, final_path=None):
    # cp -al shares the old file. Replace its directory entry without touching the old inode.
    marker = snapshot / ".kernel-replay-base"
    marker.unlink(missing_ok=True)
    marker.write_text(f"{_directory_id(snapshot, final_path)} {snapshot_generation(base)}\n", encoding="ascii")


def _valid_record(store, key):
    try:
        digest = (store / (key + ".receipt")).read_text("ascii").strip()
        if re.fullmatch("[0-9a-f]{64}", digest):
            blob = store / (digest + ".kernel")
            if file_digest(blob).hex() == digest:
                return blob
    except (OSError, ValueError):
        pass
    return None


def _get_record(store, key, build, *, wait=False, legacy_key=None):
    import fcntl

    record = _valid_record(store, key)
    if record is not None:
        return record
    with (store / (key + ".lock")).open("a+b") as lock:
        # Another job can be certifying this same dependency for minutes. Let this job
        # take the existing full-replay path instead of waiting in a verifier slot.
        try:
            fcntl.flock(lock, fcntl.LOCK_EX if wait else fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return None
        record = _valid_record(store, key)
        if record is not None:
            return record
        with tempfile.TemporaryDirectory(dir=store) as temporary:
            scratch = Path(temporary)
            if legacy_key is not None:
                record = _valid_record(store, legacy_key)
                if record is not None:
                    # Write the digest we actually verified, even if an old worker is active.
                    receipt = scratch / "receipt"
                    receipt.write_text(record.stem, encoding="ascii")
                    os.replace(receipt, store / (key + ".receipt"))
                    return record
            output = scratch / "out"
            output.mkdir()
            os.chown(output, 1000, 1000)
            if not build(output):
                return None
            data = output / "module.kernel"
            info = data.lstat()
            if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1 or not 0 < info.st_size <= 536870912:
                raise ValueError("invalid kernel cache output")
            digest = file_digest(data).hex()
            record = store / (digest + ".kernel")
            os.chown(data, os.geteuid(), os.getegid())
            os.chmod(data, 0o444)
            os.replace(data, record)
            receipt = scratch / "receipt"
            receipt.write_text(digest, encoding="ascii")
            os.replace(receipt, store / (key + ".receipt"))
            return record


def release_metadata(project):
    try:
        return json.loads((project.parent / REPLAY_ALIASES).read_bytes())
    except FileNotFoundError:
        return {}


def replay_inputs(project, cache=None):
    # CheckLemma.loadStmtContext always loads Mathlib and ResearchSupport.Defs.
    # Lake locks Mathlib; the Definitions root is built inside the project.
    lib = project / ".lake/build/lib/lean"
    support = lib / "ResearchSupport"
    oleans = [support / "Defs.olean", *(support / "Defs").rglob("*.olean")]
    modules = (".".join(p.relative_to(lib).with_suffix("").parts) for p in oleans)
    digests = {name.replace(".", "/") + ".olean": digest
               for name, digest in module_digests(project, modules, cache).items()}
    for p in (*support.glob("Defs.olean.*"), *(support / "Defs").rglob("*.olean.*")):
        digests[p.relative_to(lib).as_posix()] = file_digest(p)
    return PinnedInputs(lock_digests(project), digests)


def domain_digest(inputs, family, resets, *, mixed=False):
    tag = REPLAY_VERSIONS[family] + b"\0"
    for name in ((family, "grh") if mixed else (family,)):
        if name in resets:
            tag += name.encode() + b"\0" + bytes.fromhex(resets[name])
    return inputs.digest(tag)


def replay_domains(project, family, *, mixed=False, cache=None):
    meta = release_metadata(project)
    current = domain_digest(replay_inputs(project, cache), family, meta.get("resets", {}), mixed=mixed)
    # Only an explicitly imported legacy namespace for these exact lock files and
    # resets can supply old inputs. New receipts always use the canonical domain.
    legacy = meta.get("legacy", {}).get(("mixed:" if mixed else "") + current.hex())
    return current, bytes.fromhex(legacy) if legacy is not None else None


def receipt_keys(domains, inputs):
    current, legacy = domains
    return (hashlib.sha256(current + inputs).hexdigest(),
            hashlib.sha256(legacy + inputs).hexdigest() if legacy is not None else None)


def grh_receipt_keys(project, pinned, names, manifest, *, old_domain=None, cache=None):
    def key(domain, tag):
        return hashlib.sha256(domain + pinned.digest(tag, names) + manifest).hexdigest()

    if old_domain is not None:
        return key(old_domain, LEGACY_SOURCE_TAG), None
    current, legacy = replay_domains(project, "grh", cache=cache)
    return key(current, SOURCE_TAG), key(legacy, LEGACY_SOURCE_TAG) if legacy is not None else None


def prepare_grh(store, staging, project, toolchain, modules, pinned, certify, *, wait=False):
    """Certify the guarded pinned GRH closure together in one isolated kernel replay."""
    names = sorted({name for name in modules if GRH_MODULE.fullmatch(name)})
    if not names:
        return False
    store.mkdir(mode=0o700, exist_ok=True)
    staging.mkdir(mode=0o755, exist_ok=True)
    manifest = ("\n".join(names) + "\n").encode("ascii")
    (staging / "grh-modules").write_bytes(manifest)
    key, legacy = grh_receipt_keys(project, pinned, names, manifest, cache=store.parent)
    record = _get_record(store, key, certify, wait=wait, legacy_key=legacy)
    if record is None:
        return False
    os.link(record, staging / "grh.kernel")
    return True


def prepare_kproof(store, project, toolchain, paths, certify, *, wait=False, digests=None):
    """Bind the independent replay to the exact ordered controller-exported artifacts."""
    store.mkdir(mode=0o700, exist_ok=True)
    inputs = b"".join(file_digest(path) if digests is None else digests[path] for path in paths)
    key, legacy = receipt_keys(replay_domains(project, "kproof", cache=store.parent), inputs)
    return _get_record(store, key, certify, wait=wait, legacy_key=legacy)


def prepare_imports(store, staging, project, toolchain, compiled, modules, pinned, scopes, certify, seconds, *,
                    wait=False, mixed_modules=(), compiled_digests=None):
    """Stage compatible kernel deltas. Never offer the submission or a compiler output as a delta."""
    deadline = time.monotonic() + seconds
    plain = replay_domains(project, "community", cache=store.parent)
    mixed = replay_domains(project, "community", mixed=True, cache=store.parent) if mixed_modules else plain
    store.mkdir(mode=0o700, exist_ok=True)
    staging.mkdir(mode=0o755, exist_ok=True)
    keys, old_keys, closures = {}, {}, {}
    sources, old_sources = {}, {}
    cold = 0
    for index, name in enumerate(modules):
        path = Path(module_path(name))
        source = (project / path).read_bytes()
        source_hash = hashlib.sha256(source).digest()
        parents = [p.decode("ascii") for p in OUTSIDE_IMPORT.findall(source)]
        olean_hash = (file_digest((compiled / path).with_suffix(".olean")) if compiled_digests is None
                      else compiled_digests[name])
        ancestors = set(parents)
        domain, legacy = mixed if name in mixed_modules else plain

        def receipt(domain, tag, source_keys, parent_receipts):
            context = pinned.digest(tag, scopes[name])
            source_keys[name] = key_from_parts(context, name, source_hash, parents, source_keys)
            inputs = bytes.fromhex(source_keys[name]) + olean_hash
            return hashlib.sha256(domain + inputs + b"".join(parent_receipts[p] for p in parents)).digest()

        keys[name] = receipt(domain, SOURCE_TAG, sources, keys)
        if legacy is not None and all(p in old_keys for p in parents):
            old_keys[name] = receipt(legacy, LEGACY_SOURCE_TAG, old_sources, old_keys)
        for parent in parents:
            ancestors.update(closures[parent])
        closures[name] = ancestors

        def build(output):
            nonlocal cold
            cold += 1
            remaining = int(deadline - time.monotonic())
            if remaining < 1:
                return False
            # Only artifacts in this module's own transitive source closure can participate.
            view = staging.parent / f"replay-input-{index}"
            view.mkdir(mode=0o755)
            for ancestor in ancestors:
                artifact = ancestor + ".kernel"
                os.link(staging / artifact, view / artifact)
            return certify(name, view, output, remaining)

        legacy_key = old_keys[name].hex() if name in old_keys else None
        record = _get_record(store, keys[name].hex(), build, wait=wait, legacy_key=legacy_key)
        if record is None:
            logging.info("Kernel import unavailable, using full replay: %s", name)
            return False
        os.link(record, staging / (name + ".kernel"))
    logging.info("Kernel import cache: %d hits, %d builds", len(modules) - cold, cold)
    return True
