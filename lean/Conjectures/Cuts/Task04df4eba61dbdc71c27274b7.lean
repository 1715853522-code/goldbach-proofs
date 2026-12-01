import Conjectures.Cuts.Task845e45376bef9f780647ba13
import Conjectures.Cuts.Task205278aa2a17617033c3bd76

theorem Conjectures.Cuts.Task04df4eba61dbdc71c27274b7 :
    ∀ (x1 : ℕ), (8000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1 := by
  intro n lo hi
  by_cases h : n ≤ 50000000000
  · exact Conjectures.Cuts.Task845e45376bef9f780647ba13 n lo h
  · exact Conjectures.Cuts.Task205278aa2a17617033c3bd76 n (Nat.le_of_lt (Nat.lt_of_not_ge h)) hi
