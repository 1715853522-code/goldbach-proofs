import Conjectures.Cuts.Task205278aa2a17617033c3bd76

theorem Conjectures.Cuts.Task522f13a6f9214d80c614e960 : (∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ) < x1 → x1 ≤ (75 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hlo hhi
  exact W11bLeaf.both x1 (by norm_num at hlo ⊢; linarith) (by norm_num at hhi ⊢; linarith)
