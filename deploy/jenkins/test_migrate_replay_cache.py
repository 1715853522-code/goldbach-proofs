import hashlib
import json
import os
import subprocess
import sys
import unittest
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from artifact_digests import file_digest
from kernel_replay_cache import snapshot_generation
from lean_dep_cache import (
    LEGACY_CACHE_IMAGE, LOCK_FILES, PinnedInputs, cached_export, export_key, key as module_key, migrated_export_key,
)
from migrate_replay_cache import Migration, main, main_record, pinned_inputs
from stage_checker_snapshot import stage_checker
from verdict_manifest import module_path
from verify_proof import GRH_PROOF_CPUS, KProofWorker, PROOF_CPUS, compiled_key, module_threads, verify


@unittest.skipUnless(os.name == "posix", "uses the Jenkins filesystem")
class MigrationTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.project = self.root / "old/lean"
        self.cache = self.root / "cache"
        self.cache.mkdir()
        self.base, self.child = "Conjectures.Demo.Base", "Conjectures.Demo.Child"
        self.sources = {self.base: b"import Mathlib\n", self.child: f"import {self.base}\n".encode()}
        for name, content in self.sources.items():
            path = self.project / module_path(name)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
        self.pin = PinnedInputs((), {"ResearchSupport.Extra": b"extra", "Main": b"grh"})
        self.scopes = {self.base: (), self.child: ()}
        self.context = ("ResearchSupport.Extra",)
        self.old = self.keys(self.context, old_threads=6)
        self.new = self.keys(())
        for n, k in self.old.items():
            (self.cache / (k + ".olean")).write_bytes(n.encode())
            (self.cache / (k + ".kproof")).write_bytes(b"export " + n.encode())

    def keys(self, scope, *, old_threads=None):
        keys = {}
        for n, source in self.sources.items():
            if old_threads is None:
                keys[n] = compiled_key(self.pin, scope, n, source, keys)
            else:
                ctx = self.pin.digest(f"goldbach-olean-v2:{LEGACY_CACHE_IMAGE}:{old_threads}".encode(), scope)
                keys[n] = module_key(ctx, n, source, keys)
        return keys

    def migrate(self, apply):
        run = Migration(self.cache, apply)
        run.translate(self.project, self.pin, self.scopes, {self.context}, ".kproof")
        return run

    def test_preview_apply_retry_and_actual_consumer(self):
        before = set(self.cache.iterdir())
        self.assertEqual(self.migrate(False).stats["new_olean"], 2)
        self.assertEqual(set(self.cache.iterdir()), before)
        self.assertEqual(self.migrate(True).stats["new_kproof"], 2)
        self.assertEqual(self.migrate(True).stats["new_olean"], 0)
        exports = {}
        for n in self.sources:
            artifact = self.cache / (self.new[n] + ".olean")
            self.assertTrue(artifact.samefile(self.cache / (self.old[n] + ".olean")))
            exports[n] = export_key(self.pin, (), n, self.sources[n], file_digest(artifact), exports)
            migrated = migrated_export_key(self.new[n], exports[n])
            self.assertTrue((self.cache / (migrated + ".kproof")).samefile(self.cache / (self.old[n] + ".kproof")))
        dest = self.root / "out.kproof"
        cached_export(self.cache, self.child, exports[self.child], self.new[self.child], dest,
                      lambda: self.fail("unexpected re-export"), ".kproof")
        self.assertEqual(dest.read_bytes(), b"export " + self.child.encode())
        cached_export(self.cache, self.child, "f" * 64, self.new[self.child], dest,
                      lambda: dest.write_bytes(b"fresh"), ".kproof")
        self.assertEqual(dest.read_bytes(), b"fresh")

    def test_conflicting_parent_prevents_child_migration(self):
        (self.cache / (self.new[self.base] + ".olean")).write_bytes(b"another compilation")
        run = self.migrate(True)
        self.assertEqual(run.stats["conflicting_olean"], 1)
        self.assertFalse((self.cache / (self.new[self.child] + ".olean")).exists())
        self.assertFalse((self.cache / (self.new[self.base] + ".kproof")).exists())

    def test_cycle_elsewhere_does_not_block_an_existing_cache_pair(self):
        child = self.project / module_path(self.child)
        child.write_text(f"import {self.child}\n")
        run = self.migrate(True)
        self.assertEqual(run.stats["cyclic_or_blocked_modules"], 1)
        self.assertEqual(run.stats["new_olean"], 1)

    def test_worker_reuses_ordinary_dependency_across_grh_jobs_and_identical_exports(self):
        calls = []
        main = self.project / ".lake/build/lib/lean/Main.olean"
        main.parent.mkdir(parents=True)
        main.write_bytes(b"pinned GRH")
        for n in LOCK_FILES:
            (self.project / n).write_text(n)
        for i, imports in enumerate(["Main\n", "", ""]):
            work = self.root / f"job-{i}"
            req = work / "request"
            req.mkdir(parents=True)
            (work / "base-imports.txt").write_text(imports)
            (work / "outside-pinned-imports.json").write_text(json.dumps({self.base: []}))
            if i == 2:
                (self.project / module_path(self.base)).write_bytes(self.sources[self.base] + b"-- comment\n")

            def sandbox(cmd, **kwargs):
                out = work / "kproof-deps-out"
                if "-o" in cmd:
                    calls.append(next(arg for arg in cmd if arg.startswith("--threads=")))
                    (out / Path(cmd[cmd.index("-o") + 1]).name).write_bytes(b"same compiled declarations")
                elif "--export-kproof" in cmd:
                    calls.append("export")
                    (out / Path(cmd[-1]).name).write_bytes(b"export")

            with patch.dict(os.environ, GOLDBACH_LEAN_DEP_CACHE=str(self.cache), GOLDBACH_KERNEL_REPLAY="off"), \
                 patch("verify_proof.IMAGE", f"test-image-{i}"), \
                 patch("verify_proof.subprocess.check_output", return_value=str(self.project)), \
                 patch("verify_proof.subprocess.run", side_effect=sandbox), patch("verify_proof.os.chown"):
                KProofWorker.prepare_dependencies([self.base], work, self.project, self.root / "tc",
                                                  self.root / "ownership", req)
            self.assertEqual((req / "dep_0.kproof").read_bytes(), b"export")
        self.assertEqual(calls, ["--threads=6", "export", "--threads=6"])

    def test_unrelated_main_and_old_thread_counts(self):
        scope = ("Main",)
        self.assertEqual(module_threads((), GRH_PROOF_CPUS), PROOF_CPUS)
        self.assertEqual(module_threads(scope, GRH_PROOF_CPUS), GRH_PROOF_CPUS)
        old = self.keys(scope, old_threads=16)[self.base]
        src = self.cache / (old + ".olean")
        src.write_bytes(b"another build")
        (self.cache / (old + ".kproof")).write_bytes(b"old export")
        run = Migration(self.cache, True)
        run.translate(self.project, self.pin, self.scopes, {scope}, ".kproof")
        dest = self.cache / (self.new[self.base] + ".olean")
        self.assertTrue(dest.samefile(src))
        self.assertEqual(run.stats["new_kproof"], 1)
        historical = self.keys(scope, old_threads=4)[self.base]
        (self.cache / (historical + ".olean")).write_bytes(b"another build")
        run = Migration(self.cache, True)
        run.translate(self.project, self.pin, self.scopes, {scope}, ".kproof")
        self.assertIn(self.cache / (historical + ".olean"), run.matched)
        self.assertEqual(run.stats["new_olean"], 0)

    def test_export_key_tracks_real_compiled_inputs(self):
        artifact = self.cache / (self.old[self.base] + ".olean")
        def key(name, source, parents):
            return export_key(self.pin, (), name, source, file_digest(artifact), parents)
        base = key(self.base, self.sources[self.base], {})
        self.assertEqual(base, key(self.base, b"import Mathlib\n-- comment", {}))
        a = key(self.child, self.sources[self.child], {self.base: base})
        self.assertNotEqual(a, key(self.child, self.sources[self.child], {self.base: "0" * 64}))
        artifact.write_bytes(b"changed compiled module")
        self.assertNotEqual(base, key(self.base, self.sources[self.base], {}))

    def test_submission_exports_the_checked_leaf_when_an_older_build_won_its_key(self):
        work = self.root / "submission"
        work.mkdir()
        for name in LOCK_FILES:
            (self.project / name).write_text(name)
        checker = self.project / ".lake/build/bin/checklemma"
        checker.parent.mkdir(parents=True)
        checker.touch()
        leaf = "Conjectures.Demo.Leaf"
        source = f"theorem {leaf} : True := trivial\n"
        for name, value in {"base-imports.txt": "", "outside-build-order.txt": "", "pr.module": leaf,
                            "proof.lean": source, "statement.txt": "True"}.items():
            (work / name).write_text(value)
        pinned = PinnedInputs.read(self.project, work)
        build = compiled_key(pinned, (), leaf, source.encode(), {})
        stored = self.cache / (build + ".olean")
        stored.write_bytes(b"older compiled leaf")
        compiled = b"actual checked leaf"

        def sandbox(args, **kwargs):
            stdout = ""
            if "-o" in args:
                (work / "build/Leaf.olean").write_bytes(compiled)
            elif "--export-kproof" in args:
                (work / "build/Leaf.kproof").write_bytes(b"actual export")
            elif "/input/statement.txt" in args:
                stdout = f"MODULES {leaf}\nDEFS {leaf}\nACCEPTED (check): {leaf}; ok\n"
            return subprocess.CompletedProcess(args, 0, stdout)

        with patch.dict(os.environ, GOLDBACH_LEAN_DEP_CACHE=str(self.cache)), patch("verify_proof.os.chown"), \
             patch("verify_proof.subprocess.run", side_effect=sandbox), \
             patch("verify_proof.subprocess.check_output", return_value=str(self.project)):
            verify("lean/" + module_path(leaf), work, self.project, self.root / "tc", self.root / "ownership")
        actual = export_key(pinned, (), leaf, source.encode(), hashlib.sha256(compiled).digest(), {})
        older = export_key(pinned, (), leaf, source.encode(), file_digest(stored), {})
        self.assertEqual((self.cache / (actual + ".kproof")).read_bytes(), b"actual export")
        self.assertFalse((self.cache / (older + ".kproof")).exists())

    def test_cli_preserves_existing_main_and_blocks_an_unexpected_cold_switch(self):
        old = self.project.parent
        current = self.root / "current"
        current.symlink_to(old)
        tc = self.root / "tc"
        binary = self.project / ".lake/build/bin/checklemma"
        runtime = tc / "lib/lean/libleanshared.so"
        artifact = self.project / ".lake/build/lib/lean/Main.olean"
        for p in (binary, runtime, artifact, artifact.parent / "ResearchSupport/Defs.olean"):
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(b"pinned")
        source = self.project / "CheckLemma.lean"
        source.touch()
        for n in LOCK_FILES:
            (self.project / n).write_text(n)
        (old / "research").mkdir()
        (old / "research/gaps.json").write_text('{"gaps":[]}')
        (old / "research/problems.json").write_text('{}')
        store = self.cache / "kernel-v1"
        store.mkdir()
        # Manufacture the deployed format independently of the migration code.
        old_domain = hashlib.sha256(b"grh-v1\0" + hashlib.sha256(binary.read_bytes()).digest()
                                    + hashlib.sha256(runtime.read_bytes()).digest() + os.fsencode(tc.resolve())
                                    + snapshot_generation(old).encode()).digest()
        ctx = pinned_inputs(self.project, ["Main"]).digest(f"goldbach-source-replay-v2:{LEGACY_CACHE_IMAGE}".encode())
        key = hashlib.sha256(old_domain + ctx + b"Main\n").hexdigest()
        blob = b"legacy kernel output"
        digest = hashlib.sha256(blob).hexdigest()
        (store / (key + ".receipt")).write_text(digest)
        (store / (digest + ".kernel")).write_bytes(blob)
        candidate = self.root / "candidate"
        stage_checker(old, candidate, source, binary, tc, (), cache=self.cache)
        def fake_guard(base, work, cmd, *args, **opts):
            if cmd == "cache-inventory":
                (work / "cache-inventory.json").write_text(json.dumps({"scopes": {"Main": ["Main"]}, "skipped": []}))
            else:
                (work / "base-imports.txt").write_text("Main\n")
        def invoke(target, apply=True):
            argv = ["migrate", str(target), "--base", str(current), "--cache", str(self.cache),
                    "--toolchain", str(tc)]
            if apply:
                argv.append("--apply")
            with patch.object(sys, "argv", argv), patch("migrate_replay_cache.guard", fake_guard), \
                 patch("migrate_replay_cache.os.chown"), patch("migrate_replay_cache.history_contexts", return_value=set()), \
                 redirect_stdout(StringIO()):
                main()
        invoke(candidate, apply=False)
        new, record = main_record(candidate, tc, self.cache, ["Main"])
        self.assertNotEqual(new, key)
        self.assertEqual(record, store / (digest + ".kernel"))
        self.assertFalse((store / (new + ".receipt")).exists())
        invoke(candidate)
        self.assertEqual((store / (new + ".receipt")).read_text(), digest)
        cold = self.root / "incompatible"
        stage_checker(old, cold, source, binary, tc, ["grh"])
        with self.assertRaisesRegex(SystemExit, "would become cold"):
            invoke(cold)
        self.assertEqual(current.resolve(), old)
