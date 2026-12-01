import unittest

from validate_proof import parse_axioms

EMPTY = "'Conjectures.Cuts.Task0123456789abcdef01234567' does not depend on any axioms\n"


class ParseAxiomsTests(unittest.TestCase):
    def test_no_dependency_report_is_the_empty_set(self):
        self.assertEqual(parse_axioms("PASS\n" + EMPTY), set())

    def test_allowed_list(self):
        out = "'Foo.bar' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
        self.assertEqual(parse_axioms(out), {"propext", "Classical.choice", "Quot.sound"})

    def test_disallowed_axiom_survives(self):
        self.assertIn("Foo.mystery", parse_axioms("'Foo.bar' depends on axioms: [Foo.mystery]\n"))

    def test_missing_verdict_is_none(self):
        self.assertIsNone(parse_axioms("PASS compile: exit 0, 0 warnings\n"))


if __name__ == "__main__":
    unittest.main()
