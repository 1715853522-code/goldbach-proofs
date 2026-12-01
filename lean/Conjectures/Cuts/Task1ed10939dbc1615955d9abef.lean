import Mathlib
import Conjectures.Cuts.Taskd919199b287c202e8fb43263

/-!
Proof of `L-goldbach-cut-1ed10939dbc1615955d9abef`.

The statement is `|ψ(n; q, a) - n / φ(q)| ≤ 4 √n + log n` for odd moduli `3 ≤ q ≤ 105` and `8 * 10^9 ≤ n ≤ 9 * 10^9`.
The verified row `Taskd919199b287c202e8fb43263` states the same bound for the same `q`, `a`, `n` with the extra
(redundant) hypothesis `n ≤ 10^10`, which follows from `n ≤ 9 * 10^9`.
This file only re-arranges the hypotheses; all computations are in the verified module(s).
-/

theorem Conjectures.Cuts.Task1ed10939dbc1615955d9abef :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (9000000000 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 := by
  intro q a n h3 h105 ho haq hcop hlo hhi
  exact Conjectures.Cuts.Taskd919199b287c202e8fb43263 q a n h3 h105 ho haq hcop hlo (le_trans hhi (by norm_num)) hhi
