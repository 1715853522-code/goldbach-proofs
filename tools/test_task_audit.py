"""Tests for tools/task_audit.py (offline statement recovery and cut audit)."""

from __future__ import annotations

import json
import os
import shutil
import sys
import unittest
import unittest.mock
import uuid
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import task_audit  # noqa: E402

# ``tempfile.mkdtemp`` creates its root with mode 0o700; on Windows the sandbox
# then refuses to create anything below it (WinError 5), which the skill
# fixtures already work around with os.makedirs(mode=0o777).  ``scratch/`` is
# gitignored by the repository, so fixtures live there and are cleaned up.
SCRATCH = ROOT / "scratch"


def scratch_directory(test: unittest.TestCase) -> Path:
    os.makedirs(SCRATCH, mode=0o777, exist_ok=True)
    path = SCRATCH / ("task-audit-" + uuid.uuid4().hex[:8])
    os.makedirs(path, mode=0o777)
    test.addCleanup(shutil.rmtree, path, True)
    return path


# Pinned regression: the desk hashes ``problem + "\\n" + statement`` and the
# merged cut files let us rebuild exactly that string.
PINNED_STATEMENT = "∀ (n : ℕ), 0 < n → n ≤ n + 1"
PINNED_ID = "L-goldbach-cut-b179a0efc64b3a9263c0d3ec"

PARENT = "∀ (x : ℝ), 0 < x → x ≤ 1 → x < x + 1"


class Fixture:
    """A temporary checkout with a ``lean/Conjectures/Cuts`` directory."""

    def __init__(self, test: unittest.TestCase):
        self.repo = scratch_directory(test)
        self.cuts = self.repo / "lean" / "Conjectures" / "Cuts"
        self.cuts.mkdir(parents=True)

    def write(self, name: str, body: str):
        (self.cuts / name).write_text(body, encoding="utf-8")

    def cut(self, key: str, hypotheses, conclusion: str, name: str = "cut_test"):
        """Write a cut file with ``(h₁ : …) … : (conclusion) := by exact h₁``."""
        binders = " ".join(f"(h{i} : {text})" for i, text in enumerate(hypotheses, 1))
        self.write(f"Cut{key}.lean",
                   f"theorem {name} {binders} : ({conclusion}) := by\n  exact h1\n")


class TaskIdTest(unittest.TestCase):
    def test_matches_desk_formula(self):
        self.assertEqual(task_audit.task_id("goldbach", PINNED_STATEMENT), PINNED_ID)

    def test_problem_slug_changes_the_id(self):
        self.assertNotEqual(task_audit.task_id("goldbach", PINNED_STATEMENT),
                            task_audit.task_id("square-packing", PINNED_STATEMENT))


class StatementRecoveryTest(unittest.TestCase):
    def test_recovers_premise_from_cut_hypothesis(self):
        fixture = Fixture(self)
        fixture.cut(PINNED_ID[len("L-goldbach-cut-"):], [PINNED_STATEMENT], PARENT)
        index = task_audit.build_index(fixture.repo)
        self.assertIn(PINNED_ID, index)
        self.assertEqual(index[PINNED_ID]["kind"], "premise")
        self.assertEqual(index[PINNED_ID]["file"], "Cutb179a0efc64b3a9263c0d3ec.lean")

    def test_recovers_parent_from_cut_conclusion(self):
        fixture = Fixture(self)
        key = task_audit.task_id("goldbach", PARENT)[len("L-goldbach-cut-"):]
        fixture.cut(key, [PINNED_STATEMENT], PARENT)
        index = task_audit.build_index(fixture.repo)
        self.assertIn(task_audit.task_id("goldbach", PARENT), index)
        self.assertEqual(index[task_audit.task_id("goldbach", PARENT)]["kind"], "cut")

    def test_recovers_across_line_breaks_and_indentation(self):
        fixture = Fixture(self)
        key = "a" * 24
        fixture.write(f"Cut{key}.lean",
                      "theorem t (h₁ : ∀ (n : ℕ),\n    0 < n →\n    n ≤ n + 1) : "
                      f"({PARENT}) := by\n  exact h₁\n")
        index = task_audit.build_index(fixture.repo)
        self.assertIn(PINNED_ID, index, "collapsed whitespace must match the desk statement")

    def test_reads_desk_tasks_json_and_plain_lines(self):
        directory = scratch_directory(self)
        payload = directory / "pool.json"
        payload.write_text(json.dumps({"tasks": [{"id": PINNED_ID}, {"id": "L-x"}]}),
                           encoding="utf-8")
        self.assertEqual(task_audit._read_ids(payload), [PINNED_ID, "L-x"])
        lines = directory / "ids.txt"
        lines.write_text(f"{PINNED_ID}\n\n  L-y  \n", encoding="utf-8")
        self.assertEqual(task_audit._read_ids(lines), [PINNED_ID, "L-y"])


class TelescopeTest(unittest.TestCase):
    def test_guards_and_body(self):
        guards, body = task_audit.telescope(PARENT)
        self.assertEqual(body, "x < x + 1")
        self.assertEqual(guards, ["∀ (x : ℝ)", "0 < x", "x ≤ 1"])

    def test_nested_arrow_stays_inside_guard(self):
        guards, body = task_audit.telescope("∀ (x : ℝ), (0 < x → x < 1) → x < 2")
        self.assertEqual(body, "x < 2")
        self.assertEqual(guards, ["∀ (x : ℝ)", "(0 < x → x < 1)"])


class DegenerateCutTest(unittest.TestCase):
    def findings(self, hypotheses, conclusion=PARENT):
        fixture = Fixture(self)
        fixture.cut("b" * 24, hypotheses, conclusion)
        findings, _ = task_audit.analyze_cuts(fixture.repo)
        return findings

    def test_restated_parent_is_flagged(self):
        findings = self.findings([PARENT])
        self.assertEqual([item["kind"] for item in findings], [task_audit.RESTATES])

    def test_dropped_guard_is_flagged_as_implies_parent(self):
        weaker = "∀ (x : ℝ), 0 < x → x < x + 1"
        findings = self.findings([weaker, "∀ (x : ℝ), 0 < x → x ≤ 1 → 2 < x"])
        self.assertIn(task_audit.IMPLIES, [item["kind"] for item in findings])

    def test_extra_guard_is_not_flagged(self):
        stronger = "∀ (x : ℝ), 0 < x → x ≤ 1 → x ≤ 2 → x < x + 1"
        findings = self.findings([stronger])
        self.assertEqual(findings, [])

    def test_numeric_variant_of_parent_is_flagged(self):
        parent = "∀ (n : ℕ), 0 < n → n ≤ 30"
        variant = "∀ (n : ℕ), 0 < n → n ≤ 40"
        fixture = Fixture(self)
        fixture.cut("c" * 24, [variant], parent)
        findings, _ = task_audit.analyze_cuts(fixture.repo)
        self.assertIn(task_audit.NUMERIC, [item["kind"] for item in findings])

    def test_numeric_instance_series_is_flagged(self):
        parent = "∀ (n : ℕ), 0 < n → n ≤ 30"
        fixture = Fixture(self)
        fixture.cut("d" * 24, ["∀ (n : ℕ), 0 < n → n ≤ 10", "∀ (n : ℕ), 0 < n → n ≤ 20"], parent)
        findings, _ = task_audit.analyze_cuts(fixture.repo)
        self.assertIn(task_audit.SERIES, [item["kind"] for item in findings])

    def test_genuine_split_is_not_flagged(self):
        parent = "∀ (n : ℕ), P n ∧ Q n"
        fixture = Fixture(self)
        fixture.cut("e" * 24, ["∀ (n : ℕ), P n", "∀ (n : ℕ), Q n"], parent)
        findings, _ = task_audit.analyze_cuts(fixture.repo)
        self.assertEqual(findings, [])

    def test_child_ids_are_reported(self):
        fixture = Fixture(self)
        fixture.cut("f" * 24, [PARENT], PARENT)
        findings, index = task_audit.analyze_cuts(fixture.repo)
        self.assertEqual(len(findings), 1)
        self.assertIn(task_audit.task_id("goldbach", PARENT), index)
        # The premise is the parent itself, so its id is the parent id.
        self.assertEqual(findings[0]["child_ids"], [task_audit.task_id("goldbach", PARENT)])


class CliTest(unittest.TestCase):
    def test_statements_writes_json_and_reports_coverage(self):
        fixture = Fixture(self)
        fixture.cut(PINNED_ID[len("L-goldbach-cut-"):], [PINNED_STATEMENT], PARENT)
        pool = fixture.repo / "pool.json"
        pool.write_text(json.dumps({"tasks": [{"id": PINNED_ID}, {"id": "L-goldbach-cut-" + "0" * 24}]}),
                        encoding="utf-8")
        out = fixture.repo / "recovered.json"
        arguments = ["task_audit.py", "--repo", str(fixture.repo), "statements",
                     "--ids", str(pool), "--json", str(out), "--stats"]
        with unittest.mock.patch.object(sys, "argv", arguments):
            self.assertEqual(task_audit.main(), 0)
        recovered = json.loads(out.read_text(encoding="utf-8"))
        self.assertEqual(list(recovered), [PINNED_ID])

    def test_duplicates_exit_code(self):
        fixture = Fixture(self)
        fixture.cut("f" * 24, [PARENT], PARENT)
        arguments = ["task_audit.py", "--repo", str(fixture.repo), "duplicates"]
        with unittest.mock.patch.object(sys, "argv", arguments):
            self.assertEqual(task_audit.main(), 1)


if __name__ == "__main__":
    unittest.main()
