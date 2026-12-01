import Mathlib
import Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75
import Conjectures.Cuts.Task37c554ff148b52930367d702

/-!
Proof of `L-goldbach-cut-5fa50fcb3c9021265d7873c7`.

The statement is the explicit bound `|ψ(x) - x| ≤ 0.94 √x` (or one side of it) on a range that is
the union of ranges already settled by verified modules of this project:
`Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75` ([10^10, 2.5*10^10]), `Conjectures.Cuts.Task37c554ff148b52930367d702` ((2.5*10^10, 5*10^10]).
This file only splits the range and applies those theorems; the computations are theirs.
-/

theorem Conjectures.Cuts.Task5fa50fcb3c9021265d7873c7 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → x1 ≤ (50000000000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x h1 _ h3
  have e : (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ) = 50000000000 := by norm_num
  have key : |Chebyshev.psi x - x| ≤ 0.94 * √x := by
    by_cases c0 : x ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
    · exact Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75 x h1 c0
    exact Conjectures.Cuts.Task37c554ff148b52930367d702 x (not_le.mp c0) (e ▸ h3)
  exact le_trans (le_abs_self _) key
