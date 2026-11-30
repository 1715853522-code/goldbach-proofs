import Mathlib
import Main

theorem Conjectures.Cuts.Taskabde1a7589ad8846e43d4c00 : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (7 / 8 : ℝ) < x4.re → ¬(x3 = (1 : DirichletCharacter ℂ x1) ∧ x4 = (1 : ℂ)) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) := by
  intro x1 _ x3 x4 hre h
  exact LFunction_ne_zero_of_half_lt_re x1 x3 x4 (by linarith) (not_and_or.mp h)
