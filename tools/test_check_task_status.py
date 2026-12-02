#!/usr/bin/env python3
"""Tests for tools/check_task_status.py."""

import json
import os
import shutil
import sys
import unittest
import uuid

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import check_task_status as status  # noqa: E402

CUT_OPEN = "L-goldbach-cut-" + "a" * 24
CUT_SOLVED = "L-goldbach-cut-" + "b" * 24


class StatusTest(unittest.TestCase):
    def setUp(self):
        # Build the fixture by hand: ``tempfile.TemporaryDirectory`` creates its
        # directory with mode 0o700, and some sandboxed Windows runners refuse
        # writes inside such a directory afterwards.
        self.repo = os.path.join(os.getcwd(), ".status-test-" + uuid.uuid4().hex[:8])
        os.makedirs(os.path.join(self.repo, "research"), mode=0o777, exist_ok=True)
        os.makedirs(os.path.join(self.repo, "lean", "Conjectures", "Cuts"), mode=0o777, exist_ok=True)
        os.makedirs(os.path.join(self.repo, "lean", "Conjectures", "Goldbach"), mode=0o777, exist_ok=True)
        gaps = {"gaps": [
            {"id": "L-goldbach-solved", "module": "Conjectures.Goldbach.Solved",
             "file": "lean/Conjectures/Goldbach/Solved.lean"},
            {"id": "L-goldbach-open", "module": "Conjectures.Goldbach.Open",
             "file": "lean/Conjectures/Goldbach/Open.lean"},
        ]}
        with open(os.path.join(self.repo, "research", "gaps.json"), "w", encoding="utf-8") as f:
            json.dump(gaps, f)
        with open(os.path.join(self.repo, "lean", "Conjectures", "Goldbach", "Solved.lean"), "w") as f:
            f.write("theorem x : True := trivial\n")
        # content-addressed cut task with a proof module, and one with only the cut
        with open(os.path.join(self.repo, "lean", "Conjectures", "Cuts", "Task" + "b" * 24 + ".lean"), "w") as f:
            f.write("theorem y : True := trivial\n")
        with open(os.path.join(self.repo, "lean", "Conjectures", "Cuts", "Cut" + "a" * 24 + ".lean"), "w") as f:
            f.write("theorem z : True := trivial\n")
        self.registry = status.load_registry(self.repo, "goldbach")

    def tearDown(self):
        shutil.rmtree(self.repo, ignore_errors=True)

    def test_named_solved(self):
        item = status.task_status(self.repo, "L-goldbach-solved", self.registry)
        self.assertTrue(item["solved"])

    def test_named_open(self):
        item = status.task_status(self.repo, "L-goldbach-open", self.registry)
        self.assertFalse(item["solved"])

    def test_unknown_id_is_open(self):
        item = status.task_status(self.repo, "L-goldbach-not-in-registry", self.registry)
        self.assertFalse(item["solved"])
        self.assertIn("absent", item["reason"])

    def test_cut_with_proof_module(self):
        item = status.task_status(self.repo, CUT_SOLVED, self.registry)
        self.assertTrue(item["solved"])
        self.assertTrue(item["module"].endswith("b" * 24))

    def test_cut_with_only_reduction(self):
        item = status.task_status(self.repo, CUT_OPEN, self.registry)
        self.assertFalse(item["solved"])
        self.assertIn("premise still open", item["reason"])

    def test_ids_from_tasks_payload(self):
        path = os.path.join(self.repo, "tasks.json")
        with open(path, "w", encoding="utf-8") as f:
            json.dump({"tasks": [{"id": "L-goldbach-solved"}, {"id": CUT_OPEN}]}, f)
        self.assertEqual(status.ids_from_tasks(path), ["L-goldbach-solved", CUT_OPEN])


if __name__ == "__main__":
    unittest.main()
