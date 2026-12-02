import importlib.util
import pathlib
import unittest


MODULE_PATH = pathlib.Path(__file__).with_name("verify_tool.py")
SPEC = importlib.util.spec_from_file_location("verify_tool", MODULE_PATH)
assert SPEC.loader is not None
VERIFY_TOOL = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(VERIFY_TOOL)


class AxiomsFromTests(unittest.TestCase):
    def test_allowed_axioms_pass(self):
        ok, used, message = VERIFY_TOOL.axioms_from(
            "'Conjectures.Goldbach.X' depends on axioms: [propext, Classical.choice, Quot.sound]")
        self.assertTrue(ok)
        self.assertEqual(used, {"propext", "Classical.choice", "Quot.sound"})
        self.assertEqual(message, "")

    def test_no_axioms_pass(self):
        ok, used, message = VERIFY_TOOL.axioms_from(
            "'Conjectures.Goldbach.X' does not depend on any axioms")
        self.assertTrue(ok)
        self.assertEqual(used, set())
        self.assertEqual(message, "")

    def test_unexpected_axiom_fails(self):
        ok, used, message = VERIFY_TOOL.axioms_from("'X' depends on axioms: [propext, sorryAx]")
        self.assertFalse(ok)
        self.assertIn("sorryAx", message)

    def test_missing_output_fails(self):
        ok, used, message = VERIFY_TOOL.axioms_from("error: something else\n")
        self.assertFalse(ok)
        self.assertIn("no `#print axioms` output found", message)


if __name__ == "__main__":
    unittest.main()
