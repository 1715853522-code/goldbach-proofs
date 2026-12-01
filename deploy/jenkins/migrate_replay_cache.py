"""Translate the pre-upgrade build cache and check Main before selecting a staged snapshot."""

import argparse
import collections
import functools
import graphlib
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

from kernel_replay_cache import (
    REPLAY_ALIASES, REPLAY_VERSIONS, _valid_record, file_digest, grh_key, replay_domain, snapshot_generation,
)
from lean_dep_cache import (LOCK_FILES, OUTSIDE_IMPORT, PinnedInputs, export_context, key_from_parts, kproof_suffix,
                            migrated_export_key)
from prepare_proof import guard
from verdict_manifest import GRH_MODULE, MODULE, PROOF_MODULE, module_path
from verify_proof import IMAGE, PROOF_CPUS, module_threads


def history_contexts():
    prefix = "built before the locked step: "
    contexts = set()
    with subprocess.Popen(["journalctl", "-u", "goldbach-ci-site-runner.service", "--all", "--no-pager",
                           "-o", "cat", "--grep", "^" + prefix], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            if line.startswith(prefix):
                names = line[len(prefix):].strip().split()
                if all(MODULE.fullmatch(n) for n in names):
                    contexts.add(tuple(sorted(names)))
        # journalctl --grep exits 1 if retained logs contain no matching messages.
        if proc.wait() not in (0, 1):
            raise RuntimeError("Could not read the runner journal")
    return contexts


def catalogue_groups(base, candidate):
    groups, seen = set(), set()
    # Proof-only snapshots hard-link the catalogues. Parse each retained version once.
    for snapshot in {base, candidate, *base.parent.glob("*-stage-*")}:
        for name in ("gaps", "problems"):
            path = snapshot / "research" / (name + ".json")
            try:
                with path.open("rb") as stream:
                    st = os.fstat(stream.fileno())
                    identity = (st.st_dev, st.st_ino, name)
                    if identity in seen:
                        continue
                    data = json.load(stream)
                    seen.add(identity)
            except FileNotFoundError:
                if snapshot in {base, candidate}:
                    raise
                continue
            catalogues = [data] if name == "gaps" else data.values()
            groups.update(tuple(g.get("imports", [])) for catalogue in catalogues for g in catalogue["gaps"])
    return groups


def inventory(base, groups):
    project = base / "lean"
    roots = {"Main", *(n for group in groups for n in group if MODULE.fullmatch(n))}
    for path in (project / "Conjectures").rglob("*.lean"):
        name = ".".join(path.relative_to(project).with_suffix("").parts)
        if PROOF_MODULE.fullmatch(name):
            roots.add(name)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        os.chown(work, 1000, 1000)
        (work / "roots.json").write_text(json.dumps(sorted(roots)))
        (work / "roots.json").chmod(0o444)
        guard(base, work, "cache-inventory", "/base", "/input/roots.json", "/input", quiet=True, timeout=900)
        result = json.loads((work / "cache-inventory.json").read_bytes())
    print(f"Guarded {len(result['scopes'])} modules, skipped {len(result['skipped'])}", flush=True)
    if result["skipped"]:
        print("Unavailable under this guard:", ", ".join(result["skipped"]))
    return {n: tuple(sorted(names)) for n, names in result["scopes"].items()}


def pinned_inputs(project, names):
    lib = project / ".lake/build/lib/lean"
    return PinnedInputs(tuple(file_digest(project / path) for path in LOCK_FILES),
                        {n: file_digest(lib / Path(module_path(n)).with_suffix(".olean")) for n in names})


class Migration:
    def __init__(self, cache, apply):
        self.cache, self.apply = cache, apply
        self.planned = {}
        self.stats = collections.Counter()
        self.matched = set()
        self.original = set(cache.glob("*.olean"))

    def available(self, path):
        return self.planned.get(path, path)

    @functools.lru_cache(maxsize=None)
    def digest(self, path):
        return file_digest(path)

    def link(self, old, new, new_key):
        """Only publish complete existing entries; an active worker may win the same key."""
        import fcntl

        if old.is_symlink() or new.is_symlink():
            self.stats["symlinks_skipped"] += 1
            return False
        self.matched.add(old)
        existing = self.available(new)
        if existing.is_file():
            if old.samefile(existing) or self.digest(old) == self.digest(existing):
                return True
            self.stats["conflicting_" + new.suffix[1:]] += 1
            return False
        if self.apply:
            with (self.cache / (new_key + ".lock")).open("a+b") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                try:
                    os.link(old, new)
                except FileExistsError:
                    if not new.is_symlink() and (old.samefile(new) or self.digest(old) == self.digest(new)):
                        return True
                    self.stats["conflicting_" + new.suffix[1:]] += 1
                    return False
        else:
            self.planned[new] = old
        self.stats["new_" + new.suffix[1:]] += 1
        return True

    def translate(self, project, pinned, scopes, contexts, export_suffix):
        parents, hashes = {}, {}
        for n in scopes:
            if PROOF_MODULE.fullmatch(n):
                source = (project / module_path(n)).read_bytes()
                parents[n] = [p.decode("ascii") for p in OUTSIDE_IMPORT.findall(source)]
                hashes[n] = hashlib.sha256(source).digest()
        graph = graphlib.TopologicalSorter(parents)
        try:
            graph.prepare()
        except graphlib.CycleError:
            # An unbuildable source in the inventory must not block independent proofs.
            pass
        order = []
        while graph.is_active():
            ready = graph.get_ready()
            order.extend(ready)
            graph.done(*ready)
        if blocked := parents.keys() - set(order):
            self.stats["cyclic_or_blocked_modules"] += len(blocked)

        @functools.lru_cache(maxsize=None)
        def context(names):
            cpu = module_threads(names, PROOF_CPUS)
            return pinned.digest(f"goldbach-olean-v2:{IMAGE}:{cpu}".encode(), names), cpu

        @functools.lru_cache(maxsize=None)
        def export_ctx(names):
            return export_context(pinned, names, IMAGE)

        new_keys = {}
        for n in order:
            if n in hashes and all(p in new_keys for p in parents[n]):
                new_keys[n] = key_from_parts(context(scopes[n])[0], n, hashes[n], parents[n], new_keys)
        for names in sorted(contexts, key=lambda v: (any(GRH_MODULE.fullmatch(n) for n in v), len(v), v)):
            if not set(names).issubset(pinned.modules):
                self.stats["unavailable_contexts"] += 1
                continue
            full = set(names)
            old_ctx, old_threads = context(names)
            old_keys, same_build, exports = {}, set(), {}
            for n in order:
                if n not in new_keys or not full.issuperset(scopes[n]):
                    continue
                old_key = key_from_parts(old_ctx, n, hashes[n], parents[n], old_keys)
                old_keys[n] = old_key
                new_key = new_keys[n]
                old = self.cache / (old_key + ".olean")
                new = self.cache / (new_key + ".olean")
                if old not in self.original or not old.is_file():
                    continue
                self.matched.add(old)
                if not same_build.issuperset(parents[n]):
                    continue
                if context(scopes[n])[1] != old_threads:
                    # Different Lean --threads flags: only an independently matching
                    # compiled result can establish byte identity in this case.
                    existing = self.available(new)
                    if not existing.is_file() or self.digest(old) != self.digest(existing):
                        self.stats["different_compile_options"] += 1
                        continue
                if not self.link(old, new, new_key):
                    continue
                same_build.add(n)
                if export_suffix:
                    exports[n] = key_from_parts(export_ctx(scopes[n]), n, self.digest(old), parents[n], exports)
                    src = self.cache / (old_key + export_suffix)
                    if src.is_file():
                        dest = migrated_export_key(new_key, exports[n])
                        self.link(src, self.cache / (dest + export_suffix), dest)


def main_record(base, toolchain, cache, names):
    names = sorted(n for n in names if GRH_MODULE.fullmatch(n))
    if "Main" not in names:
        raise ValueError("Main is missing from its guarded closure")
    project = base / "lean"
    ctx = pinned_inputs(project, names).digest(f"goldbach-source-replay-v2:{IMAGE}".encode())
    key = grh_key(project, toolchain, ctx, ("\n".join(names) + "\n").encode())
    return key, _valid_record(cache / "kernel-v1", key)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path, help="staged snapshot with the reviewed guard")
    parser.add_argument("--base", type=Path, default=Path("/opt/goldbach-ci/proof-bases/current"))
    parser.add_argument("--cache", type=Path, default=Path("/var/cache/goldbach-lean-deps"))
    parser.add_argument("--toolchain", type=Path, default=Path("/opt/goldbach-ci/toolchains/lean-4.36.0"))
    parser.add_argument("--apply", action="store_true", help="add hard links; default is a read-only preview")
    parser.add_argument("--contexts", type=Path, help="additional historical base-import lists (JSON array of arrays)")
    parser.add_argument("--allow-cold-main", action="store_true", help="Main was deliberately invalidated")
    args = parser.parse_args()
    base, candidate = args.base.resolve(strict=True), args.candidate.resolve(strict=True)
    cache, toolchain = args.cache.resolve(strict=True), args.toolchain.resolve(strict=True)
    if candidate != base:
        metadata = json.loads((candidate / REPLAY_ALIASES).read_bytes())
        if metadata.get("staged_from") != str(base) or metadata.get("generation") != snapshot_generation(candidate):
            raise SystemExit("Candidate was not staged from the selected base. Re-stage before migrating.")
    groups = catalogue_groups(base, candidate)
    scopes = inventory(candidate, groups)
    contexts = history_contexts() | {(), *scopes.values()}
    if args.contexts:
        extra = json.loads(args.contexts.read_bytes())
        if not isinstance(extra, list) or any(not isinstance(g, list) or any(
                not isinstance(n, str) or not MODULE.fullmatch(n) for n in g) for g in extra):
            raise ValueError("Expected lists of guarded module names")
        contexts.update(tuple(sorted(set(g))) for g in extra)
    for group in groups:
        if all(n in scopes for n in group):
            contexts.add(tuple(sorted({v for n in group for v in scopes[n]})))
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        os.chown(work, 1000, 1000)
        (work / "imports.json").write_text('["Main"]')
        (work / "imports.json").chmod(0o444)
        guard(base, work, "closure", "/base", "/input/imports.json", "lean/Conjectures/Warmup/CacheProbe.lean",
              "/input", quiet=True)
        old_main = (work / "base-imports.txt").read_text().splitlines()
    old_key, old_record = main_record(base, toolchain, cache, old_main)
    new_key, new_record = main_record(candidate, toolchain, cache, scopes["Main"])
    print(f"Main before: {old_key} ({'warm' if old_record else 'cold'})")
    print(f"Main after:  {new_key} ({'warm' if new_record else 'cold'})", flush=True)
    if old_record and not new_record and not args.allow_cold_main:
        raise SystemExit("Warm Main would become cold. Check the candidate's compatibility before switching.")
    for family, v in REPLAY_VERSIONS.items():
        for mixed in ([False, True] if family == "community" else [False]):
            old = replay_domain(base / "lean", toolchain, v, mixed=mixed)
            new = replay_domain(candidate / "lean", toolchain, v, mixed=mixed)
            print(f"{family}{' + GRH' if mixed else ''} receipts: {'same domain' if new == old else 'new domain'}")
    project = candidate / "lean"
    lib = project / ".lake/build/lib/lean"
    names = {n for g in contexts for n in g}
    available = {n for n in names if (lib / Path(module_path(n)).with_suffix(".olean")).is_file()}
    pinned = pinned_inputs(project, available)
    suffix = kproof_suffix(project)
    migration = Migration(cache, args.apply)
    contexts = {tuple(sorted(set(g))) for g in contexts}
    scopes = {n: g for n, g in scopes.items() if set(g).issubset(available)}
    migration.translate(project, pinned, scopes, contexts, suffix if suffix == kproof_suffix(base / "lean") else None)
    print("Applied" if args.apply else "Preview", dict(migration.stats))
    print(f"Matched {len(migration.original & migration.matched)}/{len(migration.original)} stored .olean filenames; "
          "unmatched inputs and old keys are retained.")
    if base != args.base.resolve(strict=True):
        raise SystemExit("Active baseline changed during migration. Re-stage on the latest baseline before switching.")


if __name__ == "__main__":
    main()
