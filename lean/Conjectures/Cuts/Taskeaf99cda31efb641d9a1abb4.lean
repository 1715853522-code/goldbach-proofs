import Conjectures.Cuts.Taska94d632967570e9e5d4aeac8

theorem Conjectures.Cuts.Taskeaf99cda31efb641d9a1abb4 : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (8 : ℕ) ≤ x1 := by
  intro x hx hmax
  exact ⟨(Conjectures.Cuts.Taska94d632967570e9e5d4aeac8 x hx hmax).1, hx⟩
