"""Prepare an unpublished checker-only snapshot with reviewed replay compatibility."""

import argparse
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from kernel_replay_cache import (
    REPLAY_ALIASES, REPLAY_VERSIONS, _directory_id, local_replay_domain, replay_domain,
)
from lean_dep_cache import KPROOF_EXPORT_GENERATION


def stage_checker(base, target, source, binary, toolchain, invalidate, *, guard=None):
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
        # Keep a new worker generation. Share only reviewed, equivalent replay domains.
        (stage / ".kernel-replay-base").unlink(missing_ok=True)
        marker = stage / REPLAY_ALIASES
        marker.unlink(missing_ok=True)
        generation = _directory_id(stage, target)
        if "kproof" in invalid:
            export_marker = stage / KPROOF_EXPORT_GENERATION
            export_marker.unlink(missing_ok=True)
            export_marker.write_text(generation, encoding="ascii")
        aliases = {"staged_from": str(base), "generation": generation}
        for family, version in REPLAY_VERSIONS.items():
            if family not in invalid:
                new = local_replay_domain(stage / "lean", toolchain, version, generation)
                old = replay_domain(base / "lean", toolchain, version)
                aliases[new.hex()] = old.hex()
                if family == "community":
                    # A mixed certificate can embed GRH results. Plain community proofs cannot.
                    mixed = new if "grh" in invalid else replay_domain(base / "lean", toolchain, version, mixed=True)
                    aliases["mixed:" + new.hex()] = mixed.hex()
        marker.write_text(json.dumps(aliases, sort_keys=True), encoding="ascii")
        stage.rename(target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path, help="current trusted snapshot or its symlink")
    parser.add_argument("target", type=Path, help="new immutable snapshot path")
    parser.add_argument("source", type=Path, help="reviewed CheckLemma.lean")
    parser.add_argument("binary", type=Path, help="checklemma built from that source")
    parser.add_argument("--toolchain", type=Path, required=True, help="unchanged pinned Lean installation")
    parser.add_argument("--guard", type=Path, help="reviewed compatible guard for this release")
    parser.add_argument("--invalidate", nargs="+", choices=REPLAY_VERSIONS, default=(),
                        help="re-certify these families in the new snapshot")
    args = parser.parse_args()
    stage_checker(args.base, args.target, args.source, args.binary, args.toolchain, args.invalidate, guard=args.guard)
