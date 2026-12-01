import hashlib
import json
import os
import shutil
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import artifact_digests as ad
from lean_dep_cache import cached_export, compile_cached, migrated_export_key
from merge_proofs import snapshot_for


@unittest.skipUnless(os.name == "posix", "uses the Jenkins cache filesystem")
class ArtifactDigestsTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        self.cache = self.root / "cache"
        self.cache.mkdir()
        self.project = self.root / "base/lean"
        self.lib = self.project / ".lake/build/lib/lean"
        (self.lib / "Lib").mkdir(parents=True)
        (self.lib / "Lib/Base.olean").write_bytes(b"abc")
        (self.lib / "Main.olean").write_bytes(b"hello")
        self.names = ["Main", "Lib.Base"]

    def test_content_address_matches_exact_utf8_and_only_indexes_base_modules(self):
        for name in ("Conjectures/Demo/A.olean", "CheckerSuite.olean", "Lib/Base.olean.hash"):
            path = self.lib / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"other")
        key = ad.publish_manifest(self.project, self.cache)
        data = (self.cache / "sha256/manifests" / (key + ".json")).read_bytes()
        expected = (b'{"Lib.Base":"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",'
                    b'"Main":"2cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b9824"}')
        self.assertEqual(data, expected)
        self.assertEqual(key, hashlib.sha256(expected).hexdigest())
        self.assertEqual(json.loads((self.project / ad.MANIFEST_REF).read_bytes())["modules_manifest_sha256"], key)

    def test_catalogue_and_proof_publications_share_the_manifest_and_keys(self):
        old = self.project.parent
        key = ad.publish_manifest(self.project, self.cache)
        expected = ad.module_digests(self.project, self.names)
        with patch.object(ad, "file_digest", side_effect=AssertionError("unexpected .olean read")):
            for kind in ("proof_only", "catalogue_only"):
                with snapshot_for(self.root, old, kind, **{kind: True}):
                    pass
                old = (self.root / "current").resolve()
                self.assertTrue((old / "lean" / ad.MANIFEST_REF).samefile(self.project / ad.MANIFEST_REF))
                self.assertEqual(ad.module_digests(old / "lean", self.names, self.cache), expected)
            self.assertEqual(ad.publish_manifest(old / "lean", self.cache, reuse_hardlinks=True), key)
        # An independently restored base gets the same content ID after indexing on this filesystem.
        restored = self.root / "restored"
        shutil.copytree(old / "lean", restored)
        self.assertEqual(ad.publish_manifest(restored, self.cache), key)
        self.assertEqual(len(list((self.cache / "sha256/manifests").glob("*.json"))), 1)

    def test_changed_file_rehashes_only_that_module_and_preserves_parent(self):
        key = ad.publish_manifest(self.project, self.cache)
        child = self.root / "copy"
        shutil.copytree(self.project, child, copy_function=os.link)
        replaced = child / ".lake/build/lib/lean/Main.olean"
        changed = self.root / "built"
        changed.write_bytes(b"other")
        shutil.copystat(replaced, changed)
        changed.replace(replaced)
        with patch.object(ad, "file_digest", wraps=ad.file_digest) as reader:
            self.assertEqual(ad.module_digests(child, self.names, self.cache)["Main"], hashlib.sha256(b"other").digest())
            reader.assert_called_once_with(replaced)
            reader.reset_mock()
            self.assertNotEqual(ad.publish_manifest(child, self.cache, reuse_hardlinks=True), key)
            reader.assert_called_once_with(replaced)
        with patch.object(ad, "file_digest", side_effect=AssertionError("unexpected .olean read")):
            self.assertEqual(ad.module_digests(self.project, self.names, self.cache)["Main"], hashlib.sha256(b"hello").digest())
            self.assertEqual(ad.module_digests(child, self.names, self.cache)["Main"], hashlib.sha256(b"other").digest())

    def test_rebuilt_base_is_remeasured_even_if_the_builder_preserved_mtime(self):
        key = ad.publish_manifest(self.project, self.cache)
        main = self.lib / "Main.olean"
        before = main.stat()
        main.write_bytes(b"other")
        os.utime(main, ns=(before.st_atime_ns, before.st_mtime_ns))
        self.assertNotEqual(ad.publish_manifest(self.project, self.cache), key)
        self.assertEqual(ad.module_digests(self.project, ["Main"], self.cache)["Main"], hashlib.sha256(b"other").digest())

    def test_missing_and_corrupt_metadata_fall_back_to_the_real_file(self):
        key = ad.publish_manifest(self.project, self.cache)
        path = self.cache / "sha256/manifests" / (key + ".json")
        expected = {"Main": hashlib.sha256(b"hello").digest()}
        for data in (b'{"Main":"' + b"0" * 64 + b'"}', None):
            path.unlink()
            if data is not None:
                path.write_bytes(data)
            self.assertEqual(ad.module_digests(self.project, ["Main"], self.cache), expected)
        ad.publish_manifest(self.project, self.cache)
        (self.project / ad.MANIFEST_REF).unlink()
        (self.project / ad.MANIFEST_REF).write_bytes(b"[")
        self.assertEqual(ad.module_digests(self.project, ["Main"], self.cache), expected)

    def test_fresh_olean_and_old_generation_kproof_avoid_a_second_hash(self):
        build_key, exact_key = "1" * 64, "2" * 64
        dest = self.root / "dependency"
        compiler_output = b"compiled module"
        digest = compile_cached(self.cache, "Example", build_key, dest, lambda: dest.write_bytes(compiler_output))
        self.assertEqual(digest, hashlib.sha256(compiler_output).digest())
        suffix = "." + "3" * 64 + ".kproof"
        alias = self.cache / (migrated_export_key(build_key, exact_key) + suffix)
        alias.write_bytes(b"old export")
        rejected_build = lambda: self.fail("unexpected rebuild")
        exported = cached_export(self.cache, "Example", exact_key, build_key, dest, rejected_build, suffix)
        self.assertEqual(exported, hashlib.sha256(b"old export").digest())
        for name, expected in [(build_key + ".olean", digest), (alias.name, exported)]:
            self.assertEqual((self.cache / "sha256" / (name + ".sha256")).read_bytes(), expected.hex().encode("ascii"))
        with patch.object(ad, "sha256_file", side_effect=AssertionError("unexpected rehash")):
            self.assertEqual(compile_cached(self.cache, "Example", build_key, dest, rejected_build), digest)
            self.assertEqual(dest.read_bytes(), compiler_output)
            self.assertEqual(cached_export(self.cache, "Example", exact_key, build_key, dest, rejected_build, suffix), exported)
            self.assertEqual(dest.read_bytes(), b"old export")

    def test_stale_replaced_or_corrupted_sidecar_and_read_only_cache(self):
        key = "c" * 64
        stored = self.cache / (key + ".kproof")
        dest = self.root / "job"
        stored.write_bytes(b"first")
        def read():
            return compile_cached(self.cache, "Example", key, dest, lambda: self.fail("unexpected build"), suffix=".kproof")
        self.assertEqual(read(), hashlib.sha256(b"first").digest())
        replacement = self.root / "replacement"
        replacement.write_bytes(b"other")
        shutil.copystat(stored, replacement)
        replacement.replace(stored)
        expected = hashlib.sha256(b"other").digest()
        self.assertEqual(read(), expected)
        meta = self.cache / "sha256" / (stored.name + ".sha256")
        # Even a syntactically valid digest that does not match its attribution is ignored.
        meta.chmod(0o644)
        meta.write_bytes(b"0" * 64)
        with patch.object(ad, "atomic_write", side_effect=PermissionError):
            self.assertEqual(read(), expected)
        self.assertEqual(dest.read_bytes(), b"other")
