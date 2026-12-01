"""Optional Linux/runsc integration test against a built, pinned judge project."""

import hashlib
import json
import os
import shutil
import subprocess
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

from artifact_digests import file_digest
from lean_dep_cache import PinnedInputs, export_key
from prepare_proof import guard
from verdict_manifest import module_path, trusted_source
from verify_proof import KProofWorker, ProofRejected, verify
from warm_proof_cache import warm


@unittest.skipUnless(os.environ.get("GOLDBACH_REPLAY_TEST_BASE"), "needs the isolated Lean judge")
class KernelReplayIntegrationTests(unittest.TestCase):
    def setUp(self):
        base = Path(os.environ["GOLDBACH_REPLAY_TEST_BASE"])
        toolchain = Path(os.environ["GOLDBACH_REPLAY_TEST_TOOLCHAIN"])
        checker = Path(os.environ.get("GOLDBACH_REPLAY_TEST_CHECKER", base / ".lake/build/bin/checklemma"))
        ownership = Path(__file__).resolve().parents[2] / ".github/scripts/build-ownership.sh"
        # TMPDIR must allow hard links to the prepared project's packages.
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        project = root / "base/lean"
        lib = Path(".lake/build/lib/lean")
        (project / lib / "Conjectures").mkdir(parents=True)
        (project / ".lake/build/bin").mkdir()
        subprocess.run(["cp", "-al", base / ".lake/packages", project / ".lake/packages"], check=True)
        for path in [lib / "ResearchSupport", Path("ResearchSupport")]:
            shutil.copytree(base / path, project / path)
        for name in ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]:
            shutil.copy2(base / name, project / name)
        shutil.copy2(checker, project / ".lake/build/bin/checklemma")
        cache = root / "cache"
        cache.mkdir()
        self.enterContext(patch.dict(os.environ, GOLDBACH_LEAN_DEP_CACHE=str(cache)))
        self.root, self.project, self.cache = root, project, cache
        self.toolchain, self.ownership, self.base = toolchain, ownership, base

    def test_cached_and_full_decisions(self):
        project, root, ownership, toolchain = self.project, self.root, self.ownership, self.toolchain

        base_mod, middle, leaf = ["Conjectures.Demo." + x for x in ["Base", "Middle", "Parent"]]
        sources = {base_mod: "import Mathlib\ninductive DemoColor where | red | green\n"
                   "def demoTag : DemoColor → Nat | .red => 2 | .green => 5\naxiom demoExtra : True\n"
                   f"theorem {base_mod} : demoTag .red = 2 := rfl\n",
                   middle: f"import {base_mod}\ntheorem {middle} : demoTag .red = 2 := {base_mod}\n"}
        for name, source in sources.items():
            path = project / module_path(name)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source, encoding="utf-8")

        def judge(mode, statement, theorem):
            with tempfile.TemporaryDirectory(dir=root) as temp, patch.dict(os.environ, GOLDBACH_KERNEL_REPLAY=mode):
                work = Path(temp)
                files = {"pr.module": leaf, "statement.txt": statement, "proof.lean": f"import {middle}\n{theorem}\n",
                         "base-imports.txt": "", "outside-build-order.txt": f"{base_mod}\n{middle}\n"}
                for name, value in files.items():
                    (work / name).write_text(value, encoding="utf-8")
                try:
                    return verify("lean/" + module_path(leaf), work, project, toolchain, ownership)
                except ProofRejected as err:
                    return str(err)

        good = f"theorem {leaf} : (1 : Nat) + 1 = 2 := {middle}"
        for statement, theorem, expected in [
                ("(1 : Nat) + 1 = 2", good, dict), ("False", good, "REJECTED (statement)"),
                ("True", f"theorem {leaf} : True := demoExtra", "REJECTED (axiom)")]:
            with self.subTest(statement=statement):
                with self.assertLogs(level="INFO") as log:
                    cached = judge("on", statement, theorem)
                self.assertTrue(any("Kernel replay reused 2 imports" in line for line in log.output))
                self.assertEqual(cached, judge("off", statement, theorem))
                if expected is dict:
                    self.assertIsInstance(cached, dict)
                else:
                    self.assertTrue(cached.startswith(expected), cached)

    def install_grh_modules(self, names):
        for mod in names:
            source = trusted_source(self.base, mod)
            dest = trusted_source(self.project, mod)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, dest)
            relative = Path(".lake/build/lib/lean", module_path(mod)).with_suffix(".olean")
            (self.project / relative).parent.mkdir(parents=True, exist_ok=True)
            os.link(self.base / relative, self.project / relative)

    def test_grh_closure(self):
        leaf = "Conjectures.Demo.Grh"
        imports = ["Lib.Base", "Lib.Speed"]
        self.install_grh_modules(imports)

        def judge(mode, actual, statement):
            work = Path(self.enterContext(tempfile.TemporaryDirectory(dir=self.root)))
            for name, data in {"base-imports.txt": "\n".join(imports), "outside-build-order.txt": "",
                               "pr.module": leaf, "statement.txt": statement,
                               "proof.lean": f"import {actual}\ntheorem {leaf} : True := trivial\n"}.items():
                (work / name).write_text(data)
            with patch.dict(os.environ, GOLDBACH_KERNEL_REPLAY=mode):
                try:
                    return verify("lean/" + module_path(leaf), work, self.project, self.toolchain, self.ownership)
                except ProofRejected as error:
                    return str(error)

        with self.assertLogs(level="INFO") as log:
            warm = judge("on", "Lib.Base", "True")
        self.assertTrue(any("Kernel replay reused 2 imports" in msg for msg in log.output), log.output)
        self.assertEqual(warm, judge("off", "Lib.Base", "True"))
        self.assertTrue(judge("on", "Lib.Base", "False").startswith("REJECTED (statement)"))
        # An allowed-but-unused module may never enlarge the actual leaf environment.
        self.assertEqual(judge("on", "Lib.Speed", "True"), judge("off", "Lib.Speed", "True"))

    def test_mixed_community_replay(self):
        self.install_grh_modules(["Lib.Base", "Lib.Speed"])
        base = self.project.parent
        (base / ".github/scripts").mkdir(parents=True)
        shutil.copyfile(Path(__file__).resolve().parents[2] / ".github/scripts/outside-guard.mjs",
                        base / ".github/scripts/outside-guard.mjs")
        plain, mixed, leaf = ["Conjectures.Demo." + n for n in ("Plain", "Mixed", "Leaf")]
        for mod, content in [(plain, f"import Mathlib\ntheorem {plain} : True := trivial\n"),
                             (mixed, f"import Lib.Speed\nimport {plain}\ntheorem {mixed} : True := {plain}\n")]:
            path = self.project / module_path(mod)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)

        def judge(mode, listed, actual, statement):
            work = Path(self.enterContext(tempfile.TemporaryDirectory(dir=self.root)))
            work.chmod(0o755)
            os.chown(work, 1000, 1000)
            (work / "imports.json").write_text(json.dumps(listed))
            file = "lean/" + module_path(leaf)
            guard(base, work, "closure", "/base", "/input/imports.json", file, "/input")
            (work / "pr.module").write_text(leaf)
            (work / "statement.txt").write_text(statement)
            source = "".join(f"import {n}\n" for n in actual)
            (work / "proof.lean").write_text(source + f"theorem {leaf} : True := {actual[-1]}\n")
            with patch.dict(os.environ, GOLDBACH_KERNEL_REPLAY=mode):
                try:
                    return verify(file, work, self.project, self.toolchain, self.ownership)
                except ProofRejected as error:
                    return str(error)

        self.assertIsInstance(judge("on", [plain], [plain], "True"), dict)
        both = ["Lib.Base", mixed]
        full = judge("off", both, both, "True")
        self.assertIsInstance(full, dict)
        verified = {n: hashlib.sha256((self.project / module_path(n)).read_bytes()).hexdigest()
                    for n in (plain, mixed)}
        scratch = Path(self.enterContext(tempfile.TemporaryDirectory(dir=self.root)))
        with self.assertLogs(level="INFO") as cold:
            warm(base, verified, both, scratch, self.toolchain, self.ownership)
        self.assertTrue(any("1 hits, 1 builds" in msg for msg in cold.output), cold.output)
        with self.assertLogs(level="INFO") as accepted:
            self.assertEqual(judge("on", both, both, "True"), full)
        self.assertTrue(any("2 hits, 0 builds" in msg for msg in accepted.output), accepted.output)
        self.assertTrue(any("Kernel replay reused 4 imports" in msg for msg in accepted.output), accepted.output)
        with self.assertLogs(level="INFO") as hot:
            rejected = judge("on", both, both, "False")
        self.assertTrue(any("2 hits, 0 builds" in msg for msg in hot.output), hot.output)
        self.assertTrue(any("Kernel replay reused 4 imports" in msg for msg in hot.output), hot.output)
        self.assertTrue(rejected.startswith("REJECTED (statement)"), rejected)
        self.assertEqual(rejected, judge("off", both, both, "False"))
        # A listed but unused GRH module must not widen the actual leaf environment.
        self.assertEqual(judge("on", both, [mixed], "True"), judge("off", both, [mixed], "True"))

    def test_prewarmer_builds_once_without_a_submission(self):
        base = self.project.parent
        guard = Path(__file__).resolve().parents[2] / ".github/scripts/outside-guard.mjs"
        (base / ".github/scripts").mkdir(parents=True)
        shutil.copyfile(guard, base / ".github/scripts/outside-guard.mjs")
        dep = "Conjectures.Demo.Preheated"
        source = self.project / module_path(dep)
        source.parent.mkdir(parents=True)
        source.write_text(f"import Mathlib\ntheorem {dep} : True := trivial\n")
        verified = {dep: hashlib.sha256(source.read_bytes()).hexdigest()}
        for i in range(2):
            work = self.root / str(i)
            work.mkdir()
            with patch("verify_proof.subprocess.run", wraps=subprocess.run) as calls:
                warm(base, verified, (dep,), work, self.toolchain, self.ownership)
            commands = [call.args[0] for call in calls.call_args_list]
            for flag in ("--certify-import", "--export-kproof", "--certify-kproof-deps"):
                self.assertEqual(any(flag in cmd for cmd in commands), i == 0, flag)
        self.assertEqual(len(list((self.cache / "kernel-v1").glob("*.receipt"))), 2)
        leaf = "Conjectures.Demo.Consumer"
        work = self.root / "submission"
        work.mkdir()
        for name, value in {"pr.module": leaf, "statement.txt": "True", "outside-build-order.txt": dep,
                            "base-imports.txt": "", "proof.lean": f"import {dep}\ntheorem {leaf} : True := {dep}\n"}.items():
            (work / name).write_text(value)
        with self.assertLogs(level="INFO") as log:
            manifest = verify("lean/" + module_path(leaf), work, self.project, self.toolchain, self.ownership)
        self.assertEqual([row["module"] for row in manifest["rests_on"]], [dep, leaf])
        self.assertTrue(any("1 hits, 0 builds" in line for line in log.output), log.output)

    def test_kproof_dependency_cache(self):
        dep, leaf = "Conjectures.Demo.Dependency", "Conjectures.Demo.Leaf"
        dep_src = self.project / module_path(dep)
        dep_src.parent.mkdir(parents=True)
        dep_src.write_text(f"import Mathlib\ntheorem {dep} : True := trivial\n")
        files = {"pr.module": leaf, "statement.txt": "True", "base-imports.txt": "",
                 "outside-build-order.txt": dep, "proof.lean": f"import {dep}\ntheorem {leaf} : True := {dep}\n"}
        file = "lean/" + module_path(leaf)

        def request():
            work = Path(self.enterContext(tempfile.TemporaryDirectory(dir=self.root)))
            for name, value in files.items():
                (work / name).write_text(value)
            return work

        work = request()
        expected = verify(file, work, self.project, self.toolchain, self.ownership)
        pinned = PinnedInputs.read(self.project, work)
        compiled = work / "compiled"
        dep_key = export_key(pinned, (), dep, dep_src.read_bytes(),
                             file_digest((compiled / module_path(dep)).with_suffix(".olean")), {})
        leaf_key = export_key(pinned, (), leaf, (work / "proof.lean").read_bytes(),
                              file_digest((compiled / module_path(leaf)).with_suffix(".olean")), {dep: dep_key})
        worker = KProofWorker(self.root / "stage")
        self.addCleanup(worker.close)
        for mode, statement in [("off", "True"), ("on", "True"), ("on", "True"), ("on", "False")]:
            item = request()
            (item / "statement.txt").write_text(statement)
            shutil.copyfile(self.cache / (leaf_key + ".kproof"), item / "proof.kproof")
            start = time.monotonic()
            with patch.dict(os.environ, GOLDBACH_KERNEL_REPLAY=mode), self.assertLogs(level="INFO") as log:
                if statement == "False":
                    with self.assertRaisesRegex(ProofRejected, r"REJECTED \(statement\)"):
                        worker.verify_kproof(file, item, self.project, self.toolchain, self.ownership)
                else:
                    self.assertEqual(expected, worker.verify_kproof(file, item, self.project, self.toolchain, self.ownership))
            self.assertEqual(any("KProof replay reused 1 dependencies" in msg for msg in log.output), mode == "on")
            print(f"KProof integration {mode} {statement} {time.monotonic() - start:.1f}s", flush=True)
