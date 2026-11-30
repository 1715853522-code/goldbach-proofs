import Conjectures.Cuts.Taska94d632967570e9e5d4aeac8

theorem Conjectures.Cuts.Task8e78ac21647ba04105f97cb2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x hlo hhi
  exact (Conjectures.Cuts.Taska94d632967570e9e5d4aeac8 x hlo hhi).1
