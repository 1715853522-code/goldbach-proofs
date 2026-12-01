import Conjectures.Cuts.Task37c554ff148b52930367d702
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75
import Conjectures.Cuts.Taska94d632967570e9e5d4aeac8

namespace ChebGlue_845e4537

def StmtA94d : Prop := (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1)
def Stmt1a84 : Prop := (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
def Stmt37c5 : Prop := (∀ (x1 : ℝ), (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
def Stmt522f : Prop := (∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ) < x1 → x1 ≤ (75 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
def Stmt31d1 : Prop := (∀ (x1 : ℝ), (75 : ℝ) * (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)

private lemma nat_sum_eq_psi (n : ℕ) :
    (∑ k ∈ Finset.range (n + (1 : ℕ)), ArithmeticFunction.vonMangoldt k) = Chebyshev.psi (n : ℝ) := by
  have hrange : Finset.Icc 0 n = Finset.range (n + 1) := by
    ext k
    simp
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, hrange]

-- ============================================================================
-- WAVE A (Unlocked immediately once 37c554ff `(2.5e10, 5e10]` lands: 3,986 pts)
-- ============================================================================

theorem prove_5fa50fcb (h1a84 : Stmt1a84) (h37c5 : Stmt37c5) : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → x1 ≤ (50000000000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  dsimp only [Stmt1a84, Stmt37c5] at h1a84 h37c5
  intro x1 hlo _ h50
  have habs : |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
    by_cases h25 : x1 ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
    · exact h1a84 x1 hlo h25
    · exact h37c5 x1 (lt_of_not_ge h25) (by linarith)
  exact (abs_le.mp habs).2

theorem prove_845e4537 (ha94d : StmtA94d) (h1a84 : Stmt1a84) (h37c5 : Stmt37c5) : (∀ (x1 : ℕ), (8000000000 : ℕ) ≤ x1 → x1 ≤ (50000000000 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) := by
  dsimp only [StmtA94d, Stmt1a84, Stmt37c5] at ha94d h1a84 h37c5
  intro n hnlo hnhi
  rw [nat_sum_eq_psi n, show (94 / 100 : ℝ) = 0.94 by norm_num]
  have hxlo : (8000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnlo
  have hxhi : (n : ℝ) ≤ (50000000000 : ℝ) := by exact_mod_cast hnhi
  by_cases h10 : (n : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ)
  · exact (ha94d (n : ℝ) (by linarith) h10).1
  · by_cases h25 : (n : ℝ) ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
    · exact h1a84 (n : ℝ) (le_of_not_ge h10) h25
    · exact h37c5 (n : ℝ) (lt_of_not_ge h25) (by linarith)

theorem prove_232952fa (ha94d : StmtA94d) (h1a84 : Stmt1a84) (h37c5 : Stmt37c5) : (∀ (x1 : ℕ), (8000000000 : ℕ) ≤ x1 → x1 ≤ (50000000000 : ℕ) → (1024 : ℕ) ∣ x1 - (8000000000 : ℕ) → |∑ x5 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x5 - ↑x1| ≤ (2 : ℝ) * √↑x1) := by
  have h845 := prove_845e4537 ha94d h1a84 h37c5
  intro n hnlo hnhi _
  have hb := h845 n hnlo hnhi
  have hsq : (0 : ℝ) ≤ √(n : ℝ) := Real.sqrt_nonneg (n : ℝ)
  linarith

-- ============================================================================
-- WAVE B (Unlocked once 37c554ff + 522f13a6 `(5e10, 7.5e10]` land: +1,805 pts)
-- ============================================================================

theorem prove_8e67bca6 (h1a84 : Stmt1a84) (h37c5 : Stmt37c5) (h522f : Stmt522f) : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (11 : ℕ)) / (2 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  dsimp only [Stmt1a84, Stmt37c5, Stmt522f] at h1a84 h37c5 h522f
  intro x1 hlo h55
  have habs : |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
    by_cases h25 : x1 ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
    · exact h1a84 x1 hlo h25
    · by_cases h50 : x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ)
      · exact h37c5 x1 (lt_of_not_ge h25) h50
      · exact h522f x1 (lt_of_not_ge h50) (by linarith)
  exact (abs_le.mp habs).2

-- ============================================================================
-- WAVE C (Unlocked once 31d10d83 `(7.5e10, 1e11]` is ALSO proved: +7,871 pts!)
-- ============================================================================

theorem prove_8953c8c1 (h1a84 : Stmt1a84) (h37c5 : Stmt37c5) (h522f : Stmt522f) (h31d1 : Stmt31d1) : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  dsimp only [Stmt1a84, Stmt37c5, Stmt522f, Stmt31d1] at h1a84 h37c5 h522f h31d1
  intro x1 hlo hhi
  by_cases h25 : x1 ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
  · exact h1a84 x1 hlo h25
  · by_cases h50 : x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ)
    · exact h37c5 x1 (lt_of_not_ge h25) h50
    · by_cases h75 : x1 ≤ (75 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
      · exact h522f x1 (lt_of_not_ge h50) h75
      · exact h31d1 x1 (lt_of_not_ge h75) hhi

theorem prove_97f3d1aa (h522f : Stmt522f) (h31d1 : Stmt31d1) : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → (50000000000 : ℝ) < x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  dsimp only [Stmt522f, Stmt31d1] at h522f h31d1
  intro x1 _ hhi hgt50
  have habs : |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
    by_cases h75 : x1 ≤ (75 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
    · exact h522f x1 (by linarith) h75
    · exact h31d1 x1 (lt_of_not_ge h75) hhi
  exact (abs_le.mp habs).2

theorem prove_b8d7e52e (h522f : Stmt522f) (h31d1 : Stmt31d1) : (∀ (x1 : ℝ), ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (11 : ℕ)) / (2 : ℝ) < x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  dsimp only [Stmt522f, Stmt31d1] at h522f h31d1
  intro x1 hgt55 hhi
  have habs : |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
    by_cases h75 : x1 ≤ (75 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
    · exact h522f x1 (by linarith) h75
    · exact h31d1 x1 (lt_of_not_ge h75) hhi
  exact (abs_le.mp habs).2

theorem prove_70efadc0 (h1a84 : Stmt1a84) (h37c5 : Stmt37c5) (h522f : Stmt522f) (h31d1 : Stmt31d1) : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  have h895 := prove_8953c8c1 h1a84 h37c5 h522f h31d1
  intro x1 hlo hhi
  exact (abs_le.mp (h895 x1 hlo hhi)).2

theorem prove_c27cac43 (h1a84 : Stmt1a84) (h37c5 : Stmt37c5) (h522f : Stmt522f) (h31d1 : Stmt31d1) : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) := by
  have h895 := prove_8953c8c1 h1a84 h37c5 h522f h31d1
  intro x1 hlo hhi
  have hl := (abs_le.mp (h895 x1 hlo hhi)).1
  linarith

theorem prove_205278aa (h37c5 : Stmt37c5) (h522f : Stmt522f) (h31d1 : Stmt31d1) : (∀ (x1 : ℕ), (50000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) := by
  dsimp only [Stmt37c5, Stmt522f, Stmt31d1] at h37c5 h522f h31d1
  intro n hnlo hnhi
  rw [nat_sum_eq_psi n, show (94 / 100 : ℝ) = 0.94 by norm_num]
  have hxlo : (50000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnlo
  have hxhi : (n : ℝ) ≤ (10 : ℝ) ^ (11 : ℕ) := by exact_mod_cast hnhi
  by_cases h50 : (n : ℝ) ≤ (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ)
  · exact h37c5 (n : ℝ) (by linarith) h50
  · by_cases h75 : (n : ℝ) ≤ (75 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
    · exact h522f (n : ℝ) (lt_of_not_ge h50) h75
    · exact h31d1 (n : ℝ) (lt_of_not_ge h75) hxhi

theorem prove_04df4eba (ha94d : StmtA94d) (h1a84 : Stmt1a84) (h37c5 : Stmt37c5) (h522f : Stmt522f) (h31d1 : Stmt31d1) : (∀ (x1 : ℕ), (8000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) := by
  have h845 := prove_845e4537 ha94d h1a84 h37c5
  have h205 := prove_205278aa h37c5 h522f h31d1
  intro n hnlo hnhi
  by_cases h50 : n ≤ (50000000000 : ℕ)
  · exact h845 n hnlo h50
  · exact h205 n (Nat.le_of_not_le h50) hnhi

theorem prove_6f12aa5e (h1a84 : Stmt1a84) (h37c5 : Stmt37c5) (h522f : Stmt522f) (h31d1 : Stmt31d1) : (∀ x1 ≤ (10 : ℝ) ^ (11 : ℕ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  have h895 := prove_8953c8c1 h1a84 h37c5 h522f h31d1
  intro x1 hhi hlo _
  exact h895 x1 hlo hhi

end ChebGlue_845e4537

theorem Conjectures.Cuts.Task845e45376bef9f780647ba13 : (∀ (x1 : ℕ), (8000000000 : ℕ) ≤ x1 → x1 ≤ (50000000000 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) :=
  ChebGlue_845e4537.prove_845e4537 Conjectures.Cuts.Taska94d632967570e9e5d4aeac8 Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75 Conjectures.Cuts.Task37c554ff148b52930367d702
