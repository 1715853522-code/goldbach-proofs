import Main

theorem Conjectures.Cuts.Refutea60e54002822b2610b8bae96 : ¬ (have x1 : ℕ → ℝ := fun (x1 : ℕ) => ArithmeticFunction.vonMangoldt x1 - (1 : ℝ); RiemannHypothesis → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∀ (x5 : ℕ), (2 : ℕ) ≤ x5 → |∑ x7 ∈ Finset.Icc (1 : ℕ) x5, ∑ x8 ∈ Finset.Icc (1 : ℕ) (x5 - x7), x1 x7 * x1 x8| ≤ x3 * ↑x5 * Real.log ↑x5 ^ (2 : ℕ)) := by
  have hRH : RiemannHypothesis := riemannHypothesis
  intro h
  dsimp only at h
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hs : 0 < (Real.log (2 : ℝ)) ^ 2 := sq_pos_of_pos hl
  have hc : 0 < (1 : ℝ) / (4 * (Real.log 2) ^ 2) := by positivity
  have hh := h hRH ((1 : ℝ) / (4 * (Real.log 2) ^ 2)) hc 2 (by omega)
  have hi2 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hi1 : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  have hi0 : Finset.Icc (1 : ℕ) 0 = ∅ := by decide
  norm_num [hi2, hi1, hi0] at hh
  have hn : Real.log (2 : ℝ) ≠ 0 := ne_of_gt hl
  field_simp at hh
  nlinarith

