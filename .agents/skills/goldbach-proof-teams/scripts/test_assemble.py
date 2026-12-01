import contextlib
import io
import json
import pathlib
import tempfile
import unittest

from assemble import assemble, main, read_blocks
from validate_proof import check_header, restatement

MODULE = "Conjectures.Cuts.Task0123456789abcdef01234567"
STATEMENT = "∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → x1 + x1 ≤ x1 * x1"
HEADER = f"theorem {MODULE} : ({STATEMENT}) := by"
IFACE = """-- BEGIN first
theorem first : True := by
  placeholder_one
-- END first
-- BEGIN second
theorem second : True := by
  placeholder_two
-- END second
"""


class AssembleTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.work = pathlib.Path(self.tmp.name)
        (self.work / "dev").mkdir()
        (self.work / "parts").mkdir()
        (self.work / "project.json").write_text(json.dumps({
            "module": MODULE, "imports": ["Mathlib", "Main"], "statement_file": "statement.txt",
            "prelude": ["dev/P0.lean"], "interface": "dev/P1.lean", "main": ["dev/P2.lean"],
            "final": "dev/P3.lean"}), encoding="utf-8")
        (self.work / "statement.txt").write_text(STATEMENT + "\n", encoding="utf-8")
        (self.work / "dev/P0.lean").write_text("def base : Nat := 0\n", encoding="utf-8")
        (self.work / "dev/P1.lean").write_text(IFACE, encoding="utf-8")
        (self.work / "dev/P2.lean").write_text("theorem glue : True := trivial\n", encoding="utf-8")
        (self.work / "dev/P3.lean").write_text("  exact fun n hn => Nat.le_refl _\n", encoding="utf-8")

    def tearDown(self):
        self.tmp.cleanup()

    def test_skeleton_keeps_placeholders_and_builds_the_frozen_header(self):
        text, stubs = assemble(self.work, {})
        self.assertEqual(stubs, ["first", "second"])
        self.assertTrue(text.startswith("import Mathlib\nimport Main\n\ndef base"))
        self.assertIn("\n" + HEADER + "\n  exact fun n hn => Nat.le_refl _\n", text)
        self.assertNotIn("-- BEGIN", text)
        self.assertLess(text.index("placeholder_one"), text.index("placeholder_two"))
        self.assertLess(text.index("placeholder_two"), text.index("theorem glue"))

    def test_command_line_part_wins_over_integrated_part(self):
        (self.work / "parts/first.part.lean").write_text("theorem first : True := trivial\n", encoding="utf-8")
        mine = self.work / "mine.lean"
        mine.write_text("theorem first : True := by trivial\n", encoding="utf-8")
        text, stubs = assemble(self.work, {})
        self.assertEqual(stubs, ["second"])
        self.assertIn("theorem first : True := trivial\n", text)
        text, stubs = assemble(self.work, {"first": str(mine)})
        self.assertIn("theorem first : True := by trivial\n", text)
        self.assertNotIn("placeholder_one", text)

    def test_upto_stops_before_main_and_final(self):
        text, stubs = assemble(self.work, {}, upto="first")
        self.assertEqual(stubs, ["first"])
        self.assertNotIn("placeholder_two", text)
        self.assertNotIn("theorem glue", text)
        self.assertNotIn(MODULE, text)

    def test_axioms_line_and_header_file(self):
        (self.work / "header.txt").write_text(f"theorem {MODULE} :\n    {STATEMENT} := by\n", encoding="utf-8")
        cfg = json.loads((self.work / "project.json").read_text(encoding="utf-8"))
        cfg["header_file"] = "header.txt"
        (self.work / "project.json").write_text(json.dumps(cfg), encoding="utf-8")
        text, _ = assemble(self.work, {}, axioms=True)
        self.assertIn(f"theorem {MODULE} :\n    {STATEMENT} := by\n  exact", text)
        self.assertTrue(text.endswith(f"#print axioms {MODULE}\n"))

    def test_strict_fails_until_every_block_is_proved(self):
        out = str(self.work / "Out.lean")
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(main(["--project", str(self.work), out, "--strict"]), 1)
            for name in ("first", "second"):
                (self.work / f"parts/{name}.part.lean").write_text(f"theorem {name} : True := trivial\n",
                                                                   encoding="utf-8")
            self.assertEqual(main(["--project", str(self.work), out, "--strict"]), 0)

    def test_unknown_and_malformed_blocks_are_refused(self):
        with self.assertRaises(SystemExit):
            assemble(self.work, {"third": "x.lean"})
        with self.assertRaises(SystemExit):
            read_blocks("-- BEGIN a\ntheorem a : True := trivial\n")
        with self.assertRaises(SystemExit):
            read_blocks(IFACE + IFACE)


class HeaderTests(unittest.TestCase):
    def check(self, text):
        with contextlib.redirect_stdout(io.StringIO()):
            return check_header(text, MODULE, HEADER)

    def test_exact_header_once(self):
        self.assertTrue(self.check(f"import Mathlib\n\n{HEADER}\n  intro n hn\n  omega\n"))

    def test_changed_statement_or_second_declaration_fails(self):
        weaker = HEADER.replace("(2 : ℕ)", "(3 : ℕ)")
        self.assertFalse(self.check(f"import Mathlib\n\n{weaker}\n  omega\n"))
        self.assertFalse(self.check(f"{HEADER}\n  omega\ntheorem {MODULE} : True := trivial\n"))
        self.assertFalse(self.check(f"{HEADER}\n  omega\n{HEADER}\n  omega\n"))

    def test_longer_names_are_other_declarations(self):
        text = f"theorem {MODULE}_aux : True := trivial\n{HEADER}\n  omega\n"
        self.assertTrue(self.check(text))

    def test_restatement_closes_the_frozen_type_with_the_theorem(self):
        self.assertEqual(restatement(HEADER, MODULE), f"example : ({STATEMENT}) := {MODULE}")
        self.assertIsNone(restatement(f"lemma {MODULE} : True := by", MODULE))


if __name__ == "__main__":
    unittest.main()
