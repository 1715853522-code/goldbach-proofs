"""Controller-only cache of declarations produced by independent Lean kernel replay."""

import hashlib
import json
import logging
import os
import re
import stat
import tempfile
import time
from functools import lru_cache
from pathlib import Path

from lean_dep_cache import OUTSIDE_IMPORT
from verdict_manifest import GRH_MODULE, module_path


REPLAY_VERSIONS = {"grh": b"grh-v1", "community": b"goldbach-kernel-import-v1", "kproof": b"kproof-deps-v1"}
REPLAY_ALIASES = ".kernel-replay-domains.json"


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").digest()


@lru_cache(maxsize=32)
def _installation_digest(path, identity):
    return file_digest(path)


def installation_digest(path):
    info = path.stat()
    return _installation_digest(path, (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns))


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


def _get_record(store, key, build, *, wait=False):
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


def local_replay_domain(project, toolchain, version, generation):
    checker = project / ".lake/build/bin/checklemma"
    runtime = toolchain / "lib/lean/libleanshared.so"
    return hashlib.sha256(version + b"\0" + installation_digest(checker)
                          + installation_digest(runtime) + os.fsencode(toolchain.resolve())
                          + generation.encode()).digest()


def replay_domain(project, toolchain, version, *, mixed=False):
    local = local_replay_domain(project, toolchain, version, snapshot_generation(project.parent))
    # Only the trusted checker release builder writes aliases. The lookup itself binds
    # the new checker, runtime, toolchain path, snapshot generation and replay format.
    try:
        aliases = json.loads((project.parent / REPLAY_ALIASES).read_bytes())
        original = aliases.get(local.hex()) if isinstance(aliases, dict) else None
        if mixed and isinstance(aliases, dict):
            original = aliases.get("mixed:" + local.hex(), original)
        if isinstance(original, str) and re.fullmatch("[0-9a-f]{64}", original):
            return bytes.fromhex(original)
    except (OSError, ValueError):
        pass
    return local


def grh_key(project, toolchain, context, manifest):
    return hashlib.sha256(replay_domain(project, toolchain, REPLAY_VERSIONS["grh"]) + context + manifest).hexdigest()


def prepare_grh(store, staging, project, toolchain, modules, context, certify, *, wait=False):
    """Certify the guarded pinned GRH closure together in one isolated kernel replay."""
    names = sorted({name for name in modules if GRH_MODULE.fullmatch(name)})
    if not names:
        return False
    store.mkdir(mode=0o700, exist_ok=True)
    staging.mkdir(mode=0o755, exist_ok=True)
    manifest = ("\n".join(names) + "\n").encode("ascii")
    (staging / "grh-modules").write_bytes(manifest)
    # context covers the .olean bytes from base-imports, as well as the locked dependencies.
    key = grh_key(project, toolchain, context, manifest)
    record = _get_record(store, key, certify, wait=wait)
    if record is None:
        return False
    os.link(record, staging / "grh.kernel")
    return True


def prepare_kproof(store, project, toolchain, paths, certify, *, wait=False):
    """Bind the independent replay to the exact ordered controller-exported artifacts."""
    store.mkdir(mode=0o700, exist_ok=True)
    key = hashlib.sha256(replay_domain(project, toolchain, REPLAY_VERSIONS["kproof"]))
    for path in paths:
        key.update(file_digest(path))
    return _get_record(store, key.hexdigest(), certify, wait=wait)


def prepare_imports(store, staging, project, toolchain, compiled, modules, source_keys, certify, seconds, *,
                    wait=False, mixed_modules=()):
    """Stage compatible kernel deltas. Never offer the submission or a compiler output as a delta."""
    deadline = time.monotonic() + seconds
    domain = replay_domain(project, toolchain, REPLAY_VERSIONS["community"])
    mixed_domain = replay_domain(project, toolchain, REPLAY_VERSIONS["community"], mixed=True) if mixed_modules else domain
    store.mkdir(mode=0o700, exist_ok=True)
    staging.mkdir(mode=0o755, exist_ok=True)
    keys, closures = {}, {}
    cold = 0
    for index, name in enumerate(modules):
        path = Path(module_path(name))
        parents = [p.decode("ascii") for p in OUTSIDE_IMPORT.findall((project / path).read_bytes())]
        ancestors = set(parents)
        h = hashlib.sha256((mixed_domain if name in mixed_modules else domain) + bytes.fromhex(source_keys[name])
                           + file_digest((compiled / path).with_suffix(".olean")))
        for parent in parents:
            h.update(keys[parent])
            ancestors.update(closures[parent])
        keys[name], closures[name] = h.digest(), ancestors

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

        record = _get_record(store, h.hexdigest(), build, wait=wait)
        if record is None:
            logging.info("Kernel import unavailable, using full replay: %s", name)
            return False
        os.link(record, staging / (name + ".kernel"))
    logging.info("Kernel import cache: %d hits, %d builds", len(modules) - cold, cold)
    return True
