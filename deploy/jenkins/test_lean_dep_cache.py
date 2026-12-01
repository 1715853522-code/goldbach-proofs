import hashlib
import os
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import Mock

from lean_dep_cache import LOCK_FILES, PinnedInputs, compile_cached, key, store_cached


class LeanDependencyCacheTests(unittest.TestCase):
    def test_pinned_subset_and_existing_whole_build_identity(self):
        with TemporaryDirectory() as temp:
            project = Path(temp)
            for lock in LOCK_FILES:
                (project / lock).write_bytes(lock.encode())
            lib = project / ".lake/build/lib/lean"
            (lib / "Lib").mkdir(parents=True)
            (lib / "Lib/Base.olean").write_bytes(b"base")
            (lib / "Main.olean").write_bytes(b"main")
            (project / "base-imports.txt").write_text("Main\nLib.Base\n")
            before = PinnedInputs.read(project, project)
            expected = hashlib.sha256(b"build")
            for lock in LOCK_FILES:
                expected.update(hashlib.sha256(lock.encode()).digest())
            for name, data in [("Lib.Base", b"base"), ("Main", b"main")]:
                expected.update(name.encode() + b"\0" + hashlib.sha256(data).digest())
            self.assertEqual(before.digest(b"build"), expected.digest())
            (lib / "Main.olean").write_bytes(b"another main")
            after = PinnedInputs.read(project, project)
            self.assertEqual(before.digest(b"build", ["Lib.Base"]), after.digest(b"build", ["Lib.Base"]))
            self.assertNotEqual(before.digest(b"build"), after.digest(b"build"))

    def test_keys_follow_transitive_source_changes(self):
        base = "Conjectures.Goldbach.Base"
        middle = "Conjectures.Goldbach.Middle"
        root = "Conjectures.Goldbach.Root"
        state = b"frozen-toolchain-and-mathlib"
        bom_import = b"\xef\xbb\xbfimport " + base.encode() + b"\n"
        self.assertNotEqual(key(state, middle, bom_import, {base: "0" * 64}),
                            key(state, middle, bom_import, {base: "1" * 64}))

        def root_key(source):
            keys = {base: key(state, base, source, {})}
            keys[middle] = key(state, middle, f"import {base}\r\n".encode(), keys)
            return key(state, root, f"import {middle}\n".encode(), keys)

        self.assertNotEqual(root_key(b"original"), root_key(b"changed"))
        self.assertNotEqual(key(state, base, b"source", {}), key(b"new-toolchain", base, b"source", {}))

    @unittest.skipUnless(os.name == "posix", "the Jenkins cache uses Linux file locks")
    def test_second_job_reuses_only_the_complete_dependency_artifact(self):
        with TemporaryDirectory() as temporary:
            store = Path(temporary)
            first = store / "cold.olean"
            second = store / "warm.olean"
            compile_cached(store, "Conjectures.Goldbach.Test", "a" * 64, first,
                           lambda: first.write_bytes(b"compiled in the sandbox"))
            compile_again = Mock()
            compile_cached(store, "Conjectures.Goldbach.Test", "a" * 64, second, compile_again)
            compile_again.assert_not_called()
            self.assertEqual(first.read_bytes(), second.read_bytes())

    @unittest.skipUnless(os.name == "posix", "the Jenkins cache uses Linux file locks")
    def test_accepted_leaf_artifact_warms_downstream_dependency_lookup(self):
        with TemporaryDirectory() as temporary:
            store = Path(temporary)
            leaf = store / "leaf.olean"
            downstream = store / "downstream.olean"
            leaf.write_bytes(b"accepted submission olean")
            digest = key(b"ctx", "Conjectures.Goldbach.Leaf", b"import Mathlib\n", {})
            self.assertTrue(store_cached(store, "Conjectures.Goldbach.Leaf", digest, leaf))
            self.assertFalse(store_cached(store, "Conjectures.Goldbach.Leaf", digest, leaf))
            build = Mock()
            compile_cached(store, "Conjectures.Goldbach.Leaf", digest, downstream, build)
            build.assert_not_called()
            self.assertEqual(downstream.read_bytes(), b"accepted submission olean")
