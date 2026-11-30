"""Optional Linux/runsc integration test against a built, pinned judge project."""

import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from verdict_manifest import module_path
from verify_proof import ProofRejected, verify


@unittest.skipUnless(os.environ.get("GOLDBACH_REPLAY_TEST_BASE"), "needs the isolated Lean judge")
class KernelReplayIntegrationTests(unittest.TestCase):
    def test_cached_and_full_decisions(self):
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
