import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from match_statements import match_statements


def frozen(ident, statement):
    return {"id": ident, "statement_sha256": hashlib.sha256(statement.encode("utf-8")).hexdigest()}


class MatchStatementsTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        (self.repo / "research").mkdir()
        self.registry = self.repo / "research/gaps.json"
        self.registry.write_text(json.dumps({"gaps": [{"id": "static", "statement": "True"}]}))
        self.cuts = self.repo / "lean/Conjectures/Cuts"
        self.cuts.mkdir(parents=True)
        self.tasks = {"problem": "goldbach", "tasks": [{"id": k} for k in ["static", "cut", "cut", "absent"]]}

    def run_match(self, catalogue, *ids):
        return match_statements(self.tasks, {"gaps": catalogue}, self.repo, ids)

    def test_unmodified_types_order_and_unavailable_digests(self):
        statement = "∀ (n : ℕ),\n  (let x := n; x = n)"
        content = ("theorem Conjectures.Cuts.Cutabc\n"
                   "    (a : (let n := (1 : ℕ); n = 1)) (b : True) :\n"
                   f"    ({statement}) := by\n  simp\n")
        (self.cuts / "Cutabc.lean").write_bytes(content.replace("\n", "\r\n").encode("utf-8"))
        cat = [frozen("static", "True"), frozen("cut", statement)]
        rows = self.run_match(cat)
        self.assertEqual([r["id"] for r in rows], ["static", "cut", "absent"])
        self.assertEqual([r["statement"] for r in rows[:2]], ["True", statement])
        self.assertEqual(rows[1]["source"], "lean/Conjectures/Cuts/Cutabc.lean")
        self.assertEqual(rows[2]["reason"], "no_catalogue_entry")
        self.assertEqual(self.run_match(cat, "cut", "static", "cut"), [rows[1], rows[0]])
        stale, = self.run_match([frozen("cut", statement.replace("= n", "≠ n"))], "cut")
        self.assertEqual(stale["reason"], "no_local_match")
        self.assertNotIn("statement", stale)

    def test_wrapped_and_reformatted_premises_need_the_exact_catalogue_hash(self):
        (self.cuts / "Cutabc.lean").write_text(
            "theorem Conjectures.Cuts.Cutabc (first : True)\n"
            "    (second : (∀ n : ℕ,\n        n = n)) {x : ℕ} : False := by\n"
            "  contradiction\n")
        rows = self.run_match([frozen("static", "False"), frozen("cut", "∀ n : ℕ, n = n"),
                               frozen("absent", "∀ m : ℕ, m = m")])
        self.assertEqual([r["status"] for r in rows], ["matched", "matched", "missing"])
        self.assertEqual(rows[1]["statement"], "∀ n : ℕ, n = n")

    def test_unwrapped_conclusion_can_contain_a_local_function_definition(self):
        statement = "let f : ℕ → ℕ := fun x => x; f 0 = 0"
        (self.cuts / "Cutxyz.lean").write_text(
            f"theorem Conjectures.Cuts.Cutxyz (h : True) : {statement} := by rfl\n")
        result, = self.run_match([frozen("cut", statement)], "cut")
        self.assertEqual(result["statement"], statement)

    def test_source_id_and_proof_body_do_not_establish_a_match(self):
        (self.cuts / "Cutabc.lean").write_text(
            "theorem Conjectures.Cuts.Cutabc (h : True) : (True) := by\n"
            "  have unused : (False) := by contradiction\n  trivial\n")
        rows = self.run_match([frozen("static", "False"), frozen("cut", "False")])
        self.assertEqual([r["status"] for r in rows], ["missing"] * 3)

    def test_shared_digest_and_alternate_desk(self):
        self.tasks["problem"] = "twin-primes"
        (self.repo / "research/problems.json").write_text(json.dumps({
            "twin-primes": {"gaps": [{"id": "static", "statement": "1 = 1"}]}}))
        rows = self.run_match([frozen(k, "1 = 1") for k in ["cut", "static", "cut"]], "static", "cut")
        self.assertEqual([(r["id"], r["statement"], r["source"]) for r in rows],
                         [(k, "1 = 1", "research/problems.json") for k in ["static", "cut"]])

    def test_invalid_snapshots_and_unknown_selection(self):
        with self.assertRaisesRegex(ValueError, "conflicting"):
            self.run_match([frozen("cut", "True"), frozen("cut", "False")])
        with self.assertRaisesRegex(ValueError, "invalid statement_sha256"):
            self.run_match([{"id": "cut", "statement_sha256": "short"}])
        with self.assertRaisesRegex(ValueError, "absent from"):
            self.run_match([], "not-a-task")

    def test_cli_reads_both_saved_files_and_emits_json(self):
        tasks = self.repo / "tasks.json"
        catalogue = self.repo / "catalogue.json"
        tasks.write_text(json.dumps(self.tasks))
        catalogue.write_text(json.dumps({"gaps": [frozen("static", "True")]}))
        output = subprocess.check_output([
            sys.executable, str(Path(__file__).with_name("match_statements.py")),
            "--repo", str(self.repo), "--catalogue", str(catalogue), "--tasks", str(tasks),
            "--ids", "static", "absent", "static",
        ])
        self.assertEqual([(r["id"], r["status"]) for r in json.loads(output)],
                         [("static", "matched"), ("absent", "missing")])


if __name__ == "__main__":
    unittest.main()
