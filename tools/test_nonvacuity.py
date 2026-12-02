#!/usr/bin/env python3
"""Tests for tools/check_nonvacuity.py."""

import os
import sys
import unittest
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import check_nonvacuity as checker  # noqa: E402


def lean(theorem_type: str) -> str:
    return f"theorem Example : {theorem_type} := by\n  trivial\n"


class EvaluateTest(unittest.TestCase):
    def test_plain_integer(self):
        self.assertEqual(checker.evaluate("(99999999999999 : ℝ)"), Fraction(99999999999999))

    def test_power_with_ascriptions(self):
        self.assertEqual(checker.evaluate("(10 : ℝ) ^ (14 : ℕ)"), Fraction(10 ** 14))

    def test_sqrt_product(self):
        value = checker.evaluate("√10 * (10 : ℝ) ^ (14 : ℕ)")
        self.assertIsNotNone(value)
        self.assertAlmostEqual(float(value) / 10 ** 14, 10 ** 0.5, places=9)

    def test_garbage_is_none(self):
        self.assertIsNone(checker.evaluate("Finset.range (x + 1)"))


class VacuityTest(unittest.TestCase):
    def test_binder_guard_contradiction(self):
        # the template used by the 10^14 / 10^19 family
        text = lean(
            "(∀ x1 ≤ (99999999999999 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 →\n"
            "    x1 ≤ (10 : ℝ) ^ (19 : ℕ) → |x1| ≤ 1)"
        )
        hit = checker.vacuity(checker.theorem_statement(text))
        self.assertIsNotNone(hit)
        self.assertEqual(hit[0], "x1")

    def test_hypothesis_guard_contradiction(self):
        text = lean(
            "(∀ (x1 : ℝ), ((10 : ℝ) ^ (17 : ℕ) + (10 : ℝ) ^ (19 : ℕ)) / (2 : ℝ) < x1 →\n"
            "    x1 ≤ (10 : ℝ) ^ (18 : ℕ) → |x1| ≤ 1)"
        )
        self.assertIsNotNone(checker.vacuity(checker.theorem_statement(text)))

    def test_consistent_interval_is_not_flagged(self):
        text = lean(
            "(∀ (x1 : ℝ), (8000000000 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |x1| ≤ 1)"
        )
        self.assertIsNone(checker.vacuity(checker.theorem_statement(text)))

    def test_absolute_value_term_is_not_a_guard(self):
        # `|ψ x1 - x1| ≤ 0.94 * √x1` must not be read as `x1 ≤ 0.94`
        text = lean(
            "(∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 →\n"
            "    |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)"
        )
        self.assertIsNone(checker.vacuity(checker.theorem_statement(text)))

    def test_no_theorem(self):
        self.assertEqual(checker.theorem_statement("lemma foo : True := by trivial"), "")


if __name__ == "__main__":
    unittest.main()
