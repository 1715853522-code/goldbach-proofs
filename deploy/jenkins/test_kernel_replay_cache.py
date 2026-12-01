import hashlib
import json
import os
import shutil
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from artifact_digests import file_digest
from kernel_replay_cache import (
    REPLAY_VERSIONS, inherit_proof_generation, prepare_grh, prepare_imports, prepare_kproof,
    replay_domains, snapshot_generation,
)
from lean_dep_cache import (
    LEGACY_CACHE_IMAGE, LOCK_FILES, PinnedInputs, cached_export, compile_cached, key as source_key, kproof_suffix,
    store_cached,
)
from stage_checker_snapshot import old_replay_domains, stage_checker
from verdict_manifest import module_path


class ReplayCacheTests(unittest.TestCase):
    def setUp(self):
        self.tmp = TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

    def write_locks(self, project):
        project.mkdir(parents=True, exist_ok=True)
        for name in LOCK_FILES:
            (project / name).write_text(name)
        defs = project / ".lake/build/lib/lean/ResearchSupport/Defs.olean"
        defs.parent.mkdir(parents=True, exist_ok=True)
        defs.write_bytes(b"definitions")

    def test_only_explicitly_inherited_snapshot_shares_generation(self):
        original = self.root / "original"
        copied = self.root / "copy"
        original.mkdir()
        copied.mkdir()
        published = self.root / "new-proof-revision"
        inherit_proof_generation(original, copied, published)
        copied.rename(published)
        self.assertEqual(snapshot_generation(published), snapshot_generation(original))
        release = self.root / "another-release"
        shutil.copytree(published, release)
        self.assertNotEqual(snapshot_generation(release), snapshot_generation(original))

    @unittest.skipUnless(os.name == "posix", "uses the Jenkins snapshot filesystem and file locks")
    def test_checker_upgrade_preserves_legacy_receipts_and_invalidates_selected_families(self):
        old, toolchain, store = (self.root / n for n in ("old", "toolchain", "store"))
        self.write_locks(old / "lean")
        checker = Path("lean/.lake/build/bin/checklemma")
        runtime = toolchain / "lib/lean/libleanshared.so"
        (old / checker).parent.mkdir(parents=True)
        runtime.parent.mkdir(parents=True)
        (old / checker).write_bytes(b"old binary")
        (old / "lean/CheckLemma.lean").write_text("old")
        runtime.write_bytes(b"Lean")
        src, exe = self.root / "source", self.root / "binary"
        src.write_text("new")
        exe.write_bytes(b"new binary")

        def domains(base):
            return {k: replay_domains(base / "lean", k)[0] for k in REPLAY_VERSIONS}

        def unexpected(*_):
            self.fail("expected to use the existing cached result")

        before = domains(old)
        dep = self.root / "dep.kproof"
        dep.write_bytes(b"export")
        store.mkdir()
        blob = b"previously checked"
        first = store / (hashlib.sha256(blob).hexdigest() + ".kernel")
        first.write_bytes(blob)
        old_domain = bytes.fromhex(old_replay_domains(old, toolchain)["kproof"])
        legacy_key = hashlib.sha256(old_domain + hashlib.sha256(dep.read_bytes()).digest()).hexdigest()
        (store / (legacy_key + ".receipt")).write_text(first.stem)
        new = self.root / "new"
        stage_checker(old, new, src, exe, toolchain, ())
        self.assertNotEqual(snapshot_generation(new), snapshot_generation(old))
        self.assertEqual((old / checker).read_bytes(), b"old binary")
        self.assertEqual(domains(new), before)
        self.assertEqual(prepare_kproof(store, new / "lean", toolchain, [dep], unexpected), first)
        stable_key = hashlib.sha256(before["kproof"] + hashlib.sha256(dep.read_bytes()).digest()).hexdigest()
        self.assertNotEqual(stable_key, legacy_key)
        self.assertEqual((store / (stable_key + ".receipt")).read_text(), first.stem)

        from merge_proofs import snapshot_for
        with snapshot_for(self.root, new, "catalogue", catalogue_only=True) as staged:
            (staged / "CATALOGUE_REVISION").write_text("catalogue")
        published = (self.root / "current").resolve()
        self.assertEqual(domains(published), before)
        fixed = self.root / "grh-fix"
        stage_checker(published, fixed, src, exe, toolchain, ["grh"])
        fixed_domains = domains(fixed)
        self.assertNotEqual(fixed_domains["grh"], before["grh"])
        self.assertEqual(fixed_domains["community"], before["community"])
        self.assertNotEqual(replay_domains(fixed / "lean", "community", mixed=True)[0],
                            before["community"])
        self.assertEqual(fixed_domains["kproof"], before["kproof"])
        self.assertEqual(kproof_suffix(fixed / "lean"), ".kproof")
        newer = self.root / "kproof-fix"
        stage_checker(fixed, newer, src, exe, toolchain, ["kproof"])
        last = domains(newer)
        self.assertEqual(last["grh"], fixed_domains["grh"])
        self.assertEqual(last["community"], fixed_domains["community"])
        self.assertNotEqual(last["kproof"], before["kproof"])

        # Re-export only the KProof when the old .olean is still warm.
        artifact = self.root / "dep.olean"
        artifact.write_bytes(b"olean")
        build_key = "1" * 64
        store_cached(store, "Dep", build_key, artifact)
        store_cached(store, "Dep", build_key, dep, suffix=".kproof")
        fresh = self.root / "fresh.kproof"
        compile_cached(store, "Dep", build_key, artifact, unexpected)
        cached_export(store, "Dep", "2" * 64, build_key, fresh, lambda: fresh.write_bytes(b"new format"),
                      kproof_suffix(newer / "lean"))
        self.assertEqual(fresh.read_bytes(), b"new format")
        self.assertEqual((store / (build_key + ".kproof")).read_bytes(), b"export")
        self.assertEqual(kproof_suffix(fixed / "lean"), ".kproof")
        moved = self.root / "moved"
        shutil.copytree(new, moved)
        (moved / checker).unlink()
        runtime.unlink()
        self.assertEqual(domains(moved), before)
        self.assertEqual(prepare_kproof(store, moved / "lean", self.root / "other-toolchain", [dep], unexpected), first)
        for name in (*LOCK_FILES, ".lake/build/lib/lean/ResearchSupport/Defs.olean"):
            lock = moved / "lean" / name
            previous = lock.read_bytes()
            lock.write_bytes(b"changed")
            for family in REPLAY_VERSIONS:
                new_domain, legacy = replay_domains(moved / "lean", family)
                self.assertNotEqual(new_domain, before[family])
                self.assertIsNone(legacy)
            lock.write_bytes(previous)

    @unittest.skipUnless(os.name == "posix", "requires Linux file locking")
    def test_migrated_community_child_uses_legacy_parent_key(self):
        project, compiled, store = [self.root / name for name in ("snapshot/lean", "compiled", "store")]
        self.write_locks(project)
        store.mkdir()
        plain, child = "Conjectures.Demo.Base", "Conjectures.Demo.Child"
        domain = replay_domains(project, "community")[0].hex()
        old = hashlib.sha256(b"old verifier").digest()
        from kernel_replay_cache import REPLAY_ALIASES
        (project.parent / REPLAY_ALIASES).write_text(json.dumps(
            {"legacy": {domain: old.hex(), "mixed:" + domain: old.hex()}}))
        pinned = PinnedInputs((), {"Main": b"grh"})
        scopes = {plain: [], child: ["Main"]}
        old_tag = f"goldbach-source-replay-v2:{LEGACY_CACHE_IMAGE}".encode()
        old_sources = {}
        for name, source in [(plain, "import Mathlib\n"), (child, f"import {plain}\nimport Main\n")]:
            path = Path(module_path(name))
            (project / path).parent.mkdir(parents=True, exist_ok=True)
            (project / path).write_text(source)
            art = (compiled / path).with_suffix(".olean")
            art.parent.mkdir(parents=True, exist_ok=True)
            art.write_bytes(name.encode())
            old_sources[name] = source_key(pinned.digest(old_tag, scopes[name]), name, source.encode(), old_sources)
            old_key = hashlib.sha256(old + bytes.fromhex(old_sources[name]) + hashlib.sha256(art.read_bytes()).digest()
                                     + (b"" if name == plain else parent_key)).digest()
            if name == plain:
                parent_key = old_key
            blob = hashlib.sha256(name.encode()).hexdigest()
            (store / (old_key.hex() + ".receipt")).write_text(blob)
            (store / (blob + ".kernel")).write_bytes(name.encode())
        for i in range(2):
            stage = self.root / f"request-{i}"
            self.assertTrue(prepare_imports(store, stage, project, self.root / "tc", compiled, [plain, child],
                                            pinned, scopes, lambda *_: self.fail("unnecessary replay"), 120,
                                            mixed_modules={child}))
            self.assertEqual((stage / (child + ".kernel")).read_bytes(), child.encode())
            if i == 0:
                (project.parent / REPLAY_ALIASES).unlink()

    @unittest.skipUnless(os.name == "posix", "requires Linux file locking")
    def test_grh_closure_and_kproof_bundle_identity(self):
        store = self.root / "store"
        project, toolchain = self.root / "base/lean", self.root / "toolchain"
        self.write_locks(project)
        for f in [project / ".lake/build/bin/checklemma", toolchain / "lib/lean/libleanshared.so"]:
            f.parent.mkdir(parents=True)
            f.write_bytes(b"release")
        calls = []

        def certify(output):
            calls.append(output)
            (output / "module.kernel").write_bytes(b"checked" + bytes([len(calls)]))
            return True

        with patch("kernel_replay_cache.os.chown"):
            for i, (names, context, builds) in enumerate([
                    (["Main", "Lib.Base"], b"artifacts", 1), (["Lib.Base", "Main"], b"artifacts", 1),
                    (["Lib.Base"], b"artifacts", 2), (["Lib.Base"], b"changed", 3)]):
                staging = self.root / str(i)
                pinned = PinnedInputs((), dict.fromkeys(names, context))
                self.assertTrue(prepare_grh(store, staging, project, toolchain, names, pinned, certify))
                self.assertEqual((staging / "grh-modules").read_text().splitlines(), sorted(names))
                self.assertEqual(len(calls), builds)
            a, b = self.root / "a.kproof", self.root / "b.kproof"
            a.write_bytes(b"one")
            b.write_bytes(b"two")
            first = prepare_kproof(store, project, toolchain, [a, b], certify)
            self.assertEqual(prepare_kproof(store, project, toolchain, [a, b], certify), first)
            digests = {p: file_digest(p) for p in (a, b)}
            with patch("kernel_replay_cache.file_digest", wraps=file_digest) as reader:
                self.assertEqual(prepare_kproof(store, project, toolchain, [a, b], certify, digests=digests), first)
                self.assertTrue(all(call.args[0] not in digests for call in reader.call_args_list))
            self.assertNotEqual(prepare_kproof(store, project, toolchain, [b, a], certify), first)
            a.write_bytes(b"replacement")
            self.assertNotEqual(prepare_kproof(store, project, toolchain, [a, b], certify), first)
            self.assertEqual(len(calls), 6)

    @unittest.skipUnless(os.name == "posix", "requires Linux file locking")
    def test_artifact_and_transitive_identity_isolation_and_repair(self):
        project = self.root / "base/lean"
        self.write_locks(project)
        toolchain = self.root / "toolchain"
        compiled = self.root / "compiled"
        store = self.root / "store"
        base, independent, child = ["Conjectures.Demo." + n for n in ("Base", "Independent", "Child")]
        names = [base, independent, child]
        sources = [b"import Mathlib\n", b"import Mathlib\n", ("import " + base + "\n").encode()]
        pinned = PinnedInputs((), {})
        scopes = dict.fromkeys(names, ())
        for name, content in zip(names, sources):
            path = Path(module_path(name))
            for f, b in [(project / path, content), ((compiled / path).with_suffix(".olean"), name.encode())]:
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_bytes(b)
        for binary in [project / ".lake/build/bin/checklemma", toolchain / "lib/lean/libleanshared.so"]:
            binary.parent.mkdir(parents=True)
            binary.write_bytes(b"release one")

        built = []

        def certify(name, inputs, output, seconds):
            self.assertGreater(seconds, 0)
            expected = [base + ".kernel"] if name == child else []
            self.assertEqual(sorted(p.name for p in inputs.iterdir()), expected)
            built.append(name)
            (output / "module.kernel").write_bytes(("kernel output " + name).encode())
            return True

        def prepare(index, callback=certify, compiled_digests=None):
            work = self.root / str(index)
            work.mkdir()
            with patch("kernel_replay_cache.os.chown"):
                return prepare_imports(store, work / "stage", project, toolchain, compiled, names,
                                       pinned, scopes, callback, 120, compiled_digests=compiled_digests)

        self.assertTrue(prepare(1))
        self.assertEqual(built, names)
        built.clear()
        olean_digests = {n: file_digest((compiled / module_path(n)).with_suffix(".olean")) for n in names}
        with patch("kernel_replay_cache.file_digest", wraps=file_digest) as reader:
            self.assertTrue(prepare(2, compiled_digests=olean_digests))
            self.assertTrue(all(compiled not in call.args[0].parents for call in reader.call_args_list))
        self.assertEqual(built, [])
        (compiled / Path(module_path(base)).with_suffix(".olean")).write_bytes(b"different exact build")
        self.assertTrue(prepare(3))
        self.assertEqual(built, [base, child])
        built.clear()
        corrupted = (self.root / "3/stage" / (child + ".kernel"))
        corrupted.chmod(0o644)
        corrupted.write_bytes(b"broken")
        self.assertTrue(prepare(4))
        self.assertEqual(built, [child])
        (project / ".lake/build/bin/checklemma").write_bytes(b"another checker binary")
        built.clear()
        self.assertTrue(prepare(5, lambda *args: self.fail("checker-only update should hit")))
        (project / "lean-toolchain").write_text("new Lean version")
        self.assertTrue(prepare(6))
        self.assertEqual(built, names)

    @unittest.skipUnless(os.name == "posix", "requires Linux file locking")
    def test_busy_record_returns_to_full_replay(self):
        import fcntl
        from kernel_replay_cache import _get_record

        with (self.root / "work.lock").open("a+b") as held:
            fcntl.flock(held, fcntl.LOCK_EX)
            self.assertIsNone(_get_record(self.root, "work", lambda _: self.fail("already building")))

    @unittest.skipUnless(os.name == "posix", "requires Linux file locking")
    def test_mixed_import_certifies_only_its_own_grh_or_keeps_the_grh_fast_path(self):
        from types import SimpleNamespace
        from verify_proof import stage_source_replay

        project, toolchain = self.root / "project", self.root / "toolchain"
        self.write_locks(project)
        compiled, store = self.root / "compiled", self.root / "store"
        for f in [project / ".lake/build/bin/checklemma", toolchain / "lib/lean/libleanshared.so"]:
            f.parent.mkdir(parents=True)
            f.write_bytes(b"pinned")
        dep = "Conjectures.Demo.Dep"
        path = Path(module_path(dep))
        (project / path).parent.mkdir(parents=True)
        (project / path).write_text("import Lib.Part\n")
        (compiled / path).parent.mkdir(parents=True)
        (compiled / path).with_suffix(".olean").write_bytes(b"compiled")
        pinned = PinnedInputs((), {"Lib.Part": b"part", "Main": b"main"})
        calls = []

        def stage(i, scope, successful, wait=False):
            work = self.root / str(i)
            work.mkdir()
            if scope is not None:
                (work / "outside-pinned-imports.json").write_text(json.dumps({dep: scope}))

            def certify(inputs, output, seconds, flag, *names):
                actual = (inputs / "grh-modules").read_text().splitlines()
                calls.append((flag, actual))
                if flag == "--certify-mixed-import":
                    self.assertEqual((inputs / "grh.kernel").read_bytes(), "\n".join(actual).encode())
                    if not successful:
                        return False
                (output / "module.kernel").write_bytes("\n".join(actual).encode())
                return True

            with patch("kernel_replay_cache.os.chown"):
                return stage_source_replay(store, work / "imports", work, project, toolchain, compiled, [dep],
                                           pinned, SimpleNamespace(kernel_seconds=60, dependency_seconds=60),
                                           certify, wait=wait)

        both = ["Lib.Part", "Main"]
        self.assertEqual(stage(1, both, True), ("--check-with-mixed", 3))
        self.assertEqual(calls, [("--certify-grh", both), ("--certify-mixed-import", both)])
        calls.clear()
        with patch("verify_proof.IMAGE", "replacement-runtime-image"):
            self.assertEqual(stage("new-image", both, True), ("--check-with-mixed", 3))
        self.assertEqual(calls, [])
        self.assertEqual(stage(2, ["Lib.Part"], False), ("--check-with-grh", 2))
        self.assertEqual(calls, [("--certify-grh", ["Lib.Part"]), ("--certify-mixed-import", ["Lib.Part"])])
        self.assertEqual(stage(3, ["Lib.Part"], False, wait=True), (None, 0))
        self.assertEqual(stage(4, None, False), ("--check-with-grh", 2))

    def test_shadow_compares_decisions_but_allows_different_replay_counts(self):
        from subprocess import CompletedProcess
        from verify_proof import replay_signature

        def result(axioms, count):
            return CompletedProcess([], 0, f"MODULES Foo\nDEFS Bar\nACCEPTED (check): Foo; "
                                           f"axioms {axioms}; kernel re-checked {count} constants of [Foo]")

        self.assertEqual(replay_signature(result("[]", 1)), replay_signature(result("[]", 100)))
        self.assertNotEqual(replay_signature(result("[]", 1)), replay_signature(result("[propext]", 1)))
