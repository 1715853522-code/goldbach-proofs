"""Translate the pre-upgrade build cache and check Main before selecting a staged snapshot."""

import argparse
import collections
import functools
import graphlib
import hashlib
import itertools
import json
import os
import subprocess
import tempfile
from pathlib import Path

from kernel_replay_cache import (
    REPLAY_ALIASES, REPLAY_VERSIONS, _get_record, _valid_record, file_digest, receipt_keys, release_metadata,
    replay_domains, snapshot_generation,
)
from lean_dep_cache import (OUTSIDE_IMPORT, PinnedInputs, compile_context, export_context, key_from_parts, kproof_suffix,
                            lock_digests, migrated_export_key)
from prepare_proof import guard
from stage_checker_snapshot import old_replay_domains
from verdict_manifest import GRH_MODULE, MODULE, PROOF_MODULE, module_path
from verify_proof import IMAGE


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
    return PinnedInputs(lock_digests(project),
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
            return compile_context(pinned, names, IMAGE)

        @functools.lru_cache(maxsize=None)
        def export_ctx(names):
            return export_context(pinned, names, IMAGE)

        new_keys = {}
        for n in order:
            if n in hashes and all(p in new_keys for p in parents[n]):
                new_keys[n] = key_from_parts(context(scopes[n]), n, hashes[n], parents[n], new_keys)
        available = [g for g in contexts if set(g).issubset(pinned.modules)]
        self.stats["unavailable_contexts"] += len(contexts) - len(available)
        for names, old_threads in itertools.product(sorted(available, key=lambda g: (len(g), g)), (6, 16, 4)):
            full = set(names)
            old_ctx = pinned.digest(f"goldbach-olean-v2:{IMAGE}:{old_threads}".encode(), names)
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
                if not self.link(old, new, new_key):
                    continue
                same_build.add(n)
                if export_suffix:
                    exports[n] = key_from_parts(export_ctx(scopes[n]), n, self.digest(old), parents[n], exports)
                    src = self.cache / (old_key + export_suffix)
                    if src.is_file():
                        dest = migrated_export_key(new_key, exports[n])
                        self.link(src, self.cache / (dest + export_suffix), dest)


def main_record(base, toolchain, cache, names, *, before=False, promote=False):
    names = sorted(n for n in names if GRH_MODULE.fullmatch(n))
    if "Main" not in names:
        raise ValueError("Main is missing from its guarded closure")
    project = base / "lean"
    ctx = pinned_inputs(project, names).digest(f"goldbach-source-replay-v2:{IMAGE}".encode())
    domains = replay_domains(project, "grh")
    if before and release_metadata(project).get("key_format") != 2:
        domains = bytes.fromhex(old_replay_domains(base, toolchain)["grh"]), None
    key, legacy = receipt_keys(domains, ctx + ("\n".join(names) + "\n").encode())
    store = cache / "kernel-v1"
    record = _valid_record(store, key)
    if record is None and legacy is not None:
        record = _valid_record(store, legacy)
        if record is not None and promote:
            record = _get_record(store, key, lambda _: False, wait=True, legacy_key=legacy)
    return key, record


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
    old_key, old_record = main_record(base, toolchain, cache, old_main, before=True)
    new_key, new_record = main_record(candidate, toolchain, cache, scopes["Main"])
    print(f"Main before: {old_key} ({'warm' if old_record else 'cold'})")
    print(f"Main after:  {new_key} ({'warm' if new_record else 'cold'})", flush=True)
    if old_record and not new_record and not args.allow_cold_main:
        raise SystemExit("Warm Main would become cold. Check the candidate's compatibility before switching.")
    if args.apply and new_record is not None:
        _, ready = main_record(candidate, toolchain, cache, scopes["Main"], promote=True)
        if ready is None:
            raise SystemExit("Main receipt became unavailable during migration.")
    for family in REPLAY_VERSIONS:
        for mixed in ([False, True] if family == "community" else [False]):
            new, legacy = replay_domains(candidate / "lean", family, mixed=mixed)
            print(f"{family}{' + GRH' if mixed else ''} receipts: {new.hex()} "
                  f"({'legacy import available' if legacy is not None else 'canonical only'})")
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
