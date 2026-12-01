"""Prepare an unpublished checker-only snapshot with reviewed replay compatibility."""

import argparse
import hashlib
import json
import os
import secrets
import shutil
import subprocess
import tempfile
from pathlib import Path

from artifact_digests import DEFAULT_CACHE, publish_manifest
from kernel_replay_cache import (
    REPLAY_ALIASES, REPLAY_VERSIONS, _directory_id, domain_digest, file_digest, release_metadata, replay_inputs,
    snapshot_generation,
)
from lean_dep_cache import KPROOF_EXPORT_GENERATION


def old_replay_domains(base, toolchain):
    """Reproduce the pre-upgrade filenames only during a one-time import."""
    previous = release_metadata(base / "lean")
    installation = (file_digest(base / "lean/.lake/build/bin/checklemma")
                    + file_digest(toolchain / "lib/lean/libleanshared.so")
                    + os.fsencode(toolchain.resolve()) + snapshot_generation(base).encode())
    domains = {}
    for family, version in REPLAY_VERSIONS.items():
        local = hashlib.sha256(version + b"\0" + installation).hexdigest()
        domains[family] = previous.get(local, local)
        if family == "community":
            domains["mixed"] = previous.get("mixed:" + local, domains[family])
    return domains


def stage_checker(base, target, source, binary, toolchain, invalidate, *, guard=None, cache=None):
    base = base.resolve(strict=True)
    if target.parent.resolve(strict=True) != base.parent or os.path.lexists(target):
        raise ValueError("Use a new snapshot name beside the current trusted base")
    invalid = set(invalidate)
    if invalid - REPLAY_VERSIONS.keys():
        raise ValueError("Unknown replay family")
    with tempfile.TemporaryDirectory(dir=base.parent) as tmp:
        stage = Path(tmp) / "base"
        subprocess.run(["cp", "-al", "--", base, stage], check=True)
        files = [("lean/CheckLemma.lean", source, 0o444), ("lean/.lake/build/bin/checklemma", binary, 0o555)]
        if guard is not None:
            files.append((".github/scripts/outside-guard.mjs", guard, 0o444))
        for path, artifact, mode in files:
            dest = stage / path
            if dest.parent.resolve() != dest.parent or dest.is_symlink() or not dest.is_file():
                raise ValueError(f"Expected an ordinary trusted checker file: {path}")
            dest.unlink()
            shutil.copyfile(artifact, dest)
            dest.chmod(mode)
        if cache is not None:
            publish_manifest(stage / "lean", cache, reuse_hardlinks=True)
        # Keep a new worker generation. Share only reviewed, equivalent replay domains.
        (stage / ".kernel-replay-base").unlink(missing_ok=True)
        marker = stage / REPLAY_ALIASES
        marker.unlink(missing_ok=True)
        previous = release_metadata(base / "lean")
        resets = dict(previous.get("resets", {}))
        for family in invalid:
            resets[family] = secrets.token_hex(32)
        if "kproof" in invalid:
            export_marker = stage / KPROOF_EXPORT_GENERATION
            export_marker.unlink(missing_ok=True)
            export_marker.write_text(resets["kproof"], encoding="ascii")
        legacy = dict(previous.get("legacy", {}))
        if toolchain is not None and previous.get("key_format") != 2:
            old = old_replay_domains(base, toolchain)
            inputs = replay_inputs(stage / "lean", cache)
            for family in REPLAY_VERSIONS:
                if family in invalid:
                    continue
                legacy[domain_digest(inputs, family, resets).hex()] = old[family]
                if family == "community" and "grh" not in invalid:
                    legacy["mixed:" + domain_digest(inputs, family, resets, mixed=True).hex()] = old["mixed"]
        metadata = {"key_format": 2, "staged_from": str(base), "generation": _directory_id(stage, target),
                    "resets": resets, "legacy": legacy}
        marker.write_text(json.dumps(metadata, sort_keys=True), encoding="ascii")
        stage.rename(target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path, help="current trusted snapshot or its symlink")
    parser.add_argument("target", type=Path, help="new immutable snapshot path")
    parser.add_argument("source", type=Path, help="reviewed CheckLemma.lean")
    parser.add_argument("binary", type=Path, help="checklemma built from that source")
    parser.add_argument("--toolchain", type=Path, help="old Lean installation, only to import pre-upgrade receipt keys")
    parser.add_argument("--guard", type=Path, help="reviewed compatible guard for this release")
    parser.add_argument("--cache", type=Path, default=Path(os.environ.get("GOLDBACH_LEAN_DEP_CACHE", DEFAULT_CACHE)),
                        help="controller cache holding shared base module manifests")
    parser.add_argument("--invalidate", nargs="+", choices=REPLAY_VERSIONS, default=(),
                        help="re-certify these families in the new snapshot")
    args = parser.parse_args()
    stage_checker(args.base, args.target, args.source, args.binary, args.toolchain, args.invalidate,
                  guard=args.guard, cache=args.cache)
