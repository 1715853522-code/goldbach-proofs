import unittest
from pathlib import Path

from tools.goldbach import local_check_proof


class GrhImportTests(unittest.TestCase):
    def test_task_scoped_grh_imports(self):
        root = Path(__file__).resolve().parents[1]
        for module in ("ResearchSupport.GRH", "ResearchSupport.GRHSource.Statements"):
            proof = f"import {module}\ntheorem smoke : True := True.intro\n".encode()
            with self.subTest(module=module):
                local_check_proof(proof, {"imports": ["ResearchSupport.GRH"]}, root)
                with self.assertRaisesRegex(SystemExit, "is not allowed"):
                    local_check_proof(proof, {"imports": []}, root)

    def test_similar_prefix_requires_separate_authorization(self):
        proof = b"import ResearchSupport.GRHSourceX.Statements\ntheorem smoke : True := True.intro\n"
        with self.assertRaisesRegex(SystemExit, "is not allowed"):
            local_check_proof(proof, {"imports": ["ResearchSupport.GRH"]}, Path.cwd())
