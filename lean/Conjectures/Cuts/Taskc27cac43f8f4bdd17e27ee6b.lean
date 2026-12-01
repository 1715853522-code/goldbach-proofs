import Conjectures.Cuts.Task205278aa2a17617033c3bd76
import Conjectures.Cuts.Task37c554ff148b52930367d702
import Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- All the numerical work is done in these modules of this repository:
-- Conjectures.Cuts.Task205278aa2a17617033c3bd76 (gfhdhytghd, commit
-- f9b2ca4fc1c23c13e501d7566cbfcc344c81c3a2): the range from fifty to one hundred billion.
-- Conjectures.Cuts.Task37c554ff148b52930367d702 (cediric, commit
-- 2c0447399aed24d04651906592fdba4cf67e45cb): the range up to fifty billion.
-- Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75 (buyixian, commit
-- b7f874857e6d79576ad4476a04b807492517ae2c): the range up to twenty-five billion.
-- Conjectures.Cuts.Taska94d632967570e9e5d4aeac8 (qeeweew, commit
-- f2fde0ca298aaeef471af5fa7eac0b23fe556a25): the range up to ten billion, on which the first module is built.
-- The theorem W11bLeaf.both of the first module is used in its form for real numbers.
-- New here: only the passage to the stated range and form.
theorem Conjectures.Cuts.Taskc27cac43f8f4bdd17e27ee6b : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1 := by
  intro x h1 h2
  have key : |Chebyshev.psi x - x| ≤ 0.94 * √x := by
    by_cases c0 : x ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
    · exact Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75 x h1 c0
    · by_cases c1 : x ≤ (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ)
      · exact Conjectures.Cuts.Task37c554ff148b52930367d702 x (not_le.mp c0) c1
      · exact W11bLeaf.both x (le_trans (by norm_num) (not_le.mp c1).le) (le_trans h2 (by norm_num))
  have := (abs_le.mp key).1
  linarith
