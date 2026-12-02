import Mathlib
import Conjectures.Cuts.Task210bb614adf36e462009f5f5
import Conjectures.Cuts.Taskd1a0655de05f4b03e80615bb

theorem Conjectures.Cuts.Task733a34de7d763ab7bec538b9 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (30 : ℕ) → Even x1 → x1 ≤ (10 : ℕ) → x1 ≤ (6 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 h105 h30 he h10 h6 hlt hcop h8
  by_cases h4 : x1 ≤ (4 : ℕ)
  · exact Conjectures.Cuts.Task210bb614adf36e462009f5f5 x1 x2 x3 h3 h105 h30 he h10 h6 h4 hlt hcop h8
  · exact Conjectures.Cuts.Taskd1a0655de05f4b03e80615bb x1 x2 x3 h3 h105 h30 he h10 h6 (Nat.lt_of_not_ge h4) hlt hcop h8
