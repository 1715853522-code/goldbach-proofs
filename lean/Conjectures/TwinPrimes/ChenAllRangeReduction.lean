import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
The three-range assembly follows the route proposed by Visio-Vanitas in
buchstab-switching, TwinSections/FullRange.lean, commit
e870018b3dc75018e084ed2c03aa9fd69e69e429. The finite-range argument
below is proved directly from the eighteen counts in the frozen statement.
-/

namespace Conjectures.TwinPrimes.ChenRangeAux

private def rows : List (ℕ × ℕ) :=
  [(1, 2), (2, 8), (3, 35), (4, 205), (5, 1224), (6, 8169), (7, 58980),
   (8, 440312), (9, 3424506), (10, 27412679), (11, 224376048),
   (12, 1870585220), (13, 15834664872), (14, 135780321665),
   (15, 1177209242304), (16, 10304195697298), (17, 90948839353159),
   (18, 808675888577436)]

private noncomputable def chen (x : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.range (x + 1)).filter fun p =>
    p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2

private noncomputable def twins (u : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.range u).filter fun p => p.Prime ∧ (p + 2).Prime

private theorem includes_twin {u x : ℕ} (hu : u ≤ x + 1) :
    twins u ⊆ chen x := by
  let := Classical.propDecidable
  intro p hp
  obtain ⟨hr, hp, hq⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hr).trans_le hu),
    hp, (Nat.prime_iff.mp hq).squarefree, by simp [Nat.primeFactorsList_prime hq]⟩

private theorem log_threshold {k x : ℕ} (hx : 10 ^ k ≤ x) :
    (k : ℝ) * (9 / 4) ≤ Real.log (x : ℝ) := by
  have hcomp : Real.log ((2 : ℝ) ^ 13) ≤ Real.log ((10 : ℝ) ^ 4) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hcomp
  norm_num at hcomp
  have ht : (9 / 4 : ℝ) ≤ Real.log 10 := by linarith [Real.log_two_gt_d9]
  have hx' : (10 : ℝ) ^ k ≤ (x : ℝ) := by exact_mod_cast hx
  calc
    _ ≤ (k : ℝ) * Real.log 10 := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = Real.log ((10 : ℝ) ^ k) := (Real.log_pow _ _).symm
    _ ≤ _ := Real.log_le_log (by positivity) hx'

private theorem window {x n b l : ℕ} (hx : x ≤ b) (hl : 0 < l)
    (hlog : (l : ℝ) ≤ Real.log x) (hc : n ≤ (chen x).card)
    (hbudget : b ≤ 250 * n * l ^ 2) :
    (1 / 250 : ℝ) * x / Real.log x ^ 2 ≤ ((chen x).card : ℝ) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hbudget' : (x : ℝ) ≤ 250 * (n : ℝ) * (l : ℝ) ^ 2 := by
    exact_mod_cast hx.trans hbudget
  have hsq := pow_le_pow_left₀ hl'.le hlog 2
  have hprod := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  apply le_trans _ (show (n : ℝ) ≤ (chen x).card by exact_mod_cast hc)
  apply (div_le_iff₀ (pow_pos (hl'.trans_le hlog) 2)).mpr
  linarith

/-- Every decade before the last published count has enough twin primes
even at its right endpoint when the logarithm is bounded below by 2k. -/
private theorem decade_budgets :
    ∀ k ∈ Finset.Icc 1 17, ∃ row ∈ rows.toFinset,
      row.1 = k ∧ 10 ^ (k + 1) ≤ 250 * row.2 * (2 * k) ^ 2 := by
  decide

private theorem small_range (x : ℕ) (hx : 3 ≤ x) (hmax : x < 4 * 10 ^ 20)
    (table : ∀ row ∈ rows, row.2 ≤ (twins (10 ^ row.1)).card) :
    (1 / 250 : ℝ) * x / Real.log x ^ 2 ≤ ((chen x).card : ℝ) := by
  by_cases hx10 : 10 ≤ x
  · have anchor {k n : ℕ} (hrow : (k, n) ∈ rows) (hk : 10 ^ k ≤ x) :
        n ≤ (chen x).card :=
      (table (k, n) hrow).trans (Finset.card_le_card (includes_twin (Nat.le_succ_of_le hk)))
    by_cases hx18 : x < 10 ^ 18
    · let k := Nat.log 10 x
      have hk₀ : 1 ≤ k := Nat.le_log_of_pow_le (by decide) hx10
      have hk₁ : k < 18 := Nat.log_lt_of_lt_pow (by omega) hx18
      have hkx : 10 ^ k ≤ x := Nat.pow_log_le_self _ (by omega)
      obtain ⟨⟨k', n⟩, hrow, heq, hbudget⟩ :=
        decade_budgets k (Finset.mem_Icc.mpr ⟨hk₀, by omega⟩)
      change k' = k at heq
      subst k'
      apply window (Nat.lt_pow_succ_log_self (b := 10) (by decide) x).le
        (l := 2 * k) (by omega) _ (anchor (List.mem_toFinset.mp hrow) hkx) hbudget
      push_cast
      linarith [log_threshold hkx, Nat.cast_nonneg (α := ℝ) k]
    · have hx18' : 10 ^ 18 ≤ x := Nat.le_of_not_gt hx18
      have hc := anchor (k := 18) (n := 808675888577436) (by decide) hx18'
      by_cases hx20 : x < 10 ^ 20
      · apply window hx20.le (l := 36) (by decide) _ hc (by decide)
        have := log_threshold hx18'
        norm_num at this ⊢
        linarith
      · apply window hmax.le (l := 45) (by decide) _ hc (by decide)
        have := log_threshold (k := 20) (Nat.le_of_not_gt hx20)
        norm_num at this ⊢
        exact this
  · have hp : 3 ∈ twins 4 := by
      let := Classical.propDecidable
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by norm_num), Nat.prime_three, Nat.prime_five⟩
    have hc : 1 ≤ (chen x).card := Finset.card_pos.mpr ⟨3, includes_twin (by omega) hp⟩
    apply window (b := 10) (by omega) (l := 1) (by decide) _ hc (by decide)
    have hx' : (3 : ℝ) ≤ x := by exact_mod_cast hx
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx'
    norm_num
    linarith [Real.log_three_gt_d9]

end Conjectures.TwinPrimes.ChenRangeAux

open Conjectures.TwinPrimes.ChenRangeAux

theorem Conjectures.TwinPrimes.ChenAllRangeReduction : (letI := Classical.propDecidable;
((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ x : ℕ, 4 * 10 ^ 20 ≤ x → Real.log (x : ℝ) ≤ 4600 → (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (((Finset.range (x + 1)).filter fun p => p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2).card : ℝ)) → ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ x : ℕ, 4600 ≤ Real.log (x : ℝ) → (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (((Finset.range (x + 1)).filter fun p => p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2).card : ℝ)) → (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ k ∈ ([(1, 2), (2, 8), (3, 35), (4, 205), (5, 1224), (6, 8169), (7, 58980), (8, 440312), (9, 3424506), (10, 27412679), (11, 224376048), (12, 1870585220), (13, 15834664872), (14, 135780321665), (15, 1177209242304), (16, 10304195697298), (17, 90948839353159), (18, 808675888577436)] : List (ℕ × ℕ)), k.2 ≤ ((Finset.range (10 ^ k.1)).filter fun p => p.Prime ∧ (p + 2).Prime).card) → ∀ x : ℕ, 3 ≤ x → (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (((Finset.range (x + 1)).filter fun p => p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactorsList.length ≤ 2).card : ℝ)) := by
  classical
  intro mid tail grh table x hx
  by_cases h : 4 * 10 ^ 20 ≤ x
  · rcases le_total (Real.log (x : ℝ)) 4600 with hmid | htail
    · exact mid grh x h hmid
    · exact tail grh x htail
  · apply Conjectures.TwinPrimes.ChenRangeAux.small_range x hx (lt_of_not_ge h)
    intro row hrow
    simpa only [twins] using table row hrow
