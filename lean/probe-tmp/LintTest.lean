import Mathlib

theorem t1 (h : (1:ℝ) = 2) : (1:ℝ) = 2 := by
  first | rfl | skip
  exact h

theorem t2 (h : (1:ℝ) = 2) : (1:ℝ) = 2 := by
  try rfl
  exact h

theorem t3 (h : (1:ℝ) = 2) : (1:ℝ) = 2 ∧ (1:ℝ) = 2 := by
  constructor <;> first | rfl | skip
  exact h

theorem t4 (h : (1:ℝ) = 2) : (1:ℝ) = 2 ∧ (1:ℝ) = 2 := by
  constructor <;> first | rfl | (try rfl)
  exact h
