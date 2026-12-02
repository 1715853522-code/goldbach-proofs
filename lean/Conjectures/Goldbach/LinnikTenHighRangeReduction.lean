import Mathlib

-- New: the case split for ten powers of two described in the task. Below 9.5 * 10^30 the hypothesis
-- of the doubled-window bridge (the statement of Conjectures.Goldbach.LinnikShortIntervalBridgeWide)
-- is applied with K = 10, C = 4/5, X0 = 4 * 10^18, X1 = 10^44 and the short-interval hypothesis;
-- the other two ranges are the remaining hypotheses.

namespace LinnikTenHighRange

open Real

theorem log_le (N : ℕ) (hN : (N : ℝ) ≤ 95 * 10 ^ 29) (h1 : 1 ≤ (N : ℝ)) :
    Real.log (N : ℝ) ≤ 71.3302 := by
  have h10 : Real.log 10 ≤ 2.302586 := by
    have e : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [e]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have h095 : Real.log (0.95 : ℝ) ≤ -0.05 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 0.95 by norm_num); linarith
  have hb : Real.log (95 * 10 ^ 29 : ℝ) = Real.log 0.95 + 31 * Real.log 10 := by
    rw [show (95 * 10 ^ 29 : ℝ) = 0.95 * 10 ^ 31 by norm_num, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]; norm_num
  calc Real.log (N : ℝ) ≤ Real.log (95 * 10 ^ 29 : ℝ) := Real.log_le_log (by linarith) hN
    _ ≤ 71.3302 := by rw [hb]; linarith

end LinnikTenHighRange

theorem Conjectures.Goldbach.LinnikTenHighRangeReduction :
    (∀ (K : ℕ) (C X₀ X₁ : ℝ), 0 < C → 1 ≤ X₀ → (∀ X : ℝ, X₀ ≤ X → X ≤ X₁ → ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + C * Real.log X ^ 2 ∧ Even n ∧ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, Even N → X₀ ≤ (N : ℝ) - (2 ^ (K + 2) - 4) → (N : ℝ) - (2 ^ (K + 2) - 4) ≤ X₁ → C * Real.log (N : ℝ) ^ 2 ≤ 2 ^ (K + 2) - 4 - 2 * (K : ℝ) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin K → ℕ, N = p + q + ∑ i : Fin K, 2 ^ (a i + 1)) → ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ X : ℝ, 4 * 10 ^ 18 ≤ X → X ≤ 10 ^ 44 → ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + 4 / 5 * Real.log X ^ 2 ∧ Even n ∧ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, 95 * 10 ^ 29 < N → N < 2 ^ 143 → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 10 → ℕ, N = p + q + ∑ i : Fin 10, 2 ^ (a i + 1))) → ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, 2 ^ 143 ≤ N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 10 → ℕ, N = p + q + ∑ i : Fin 10, 2 ^ (a i + 1))) → ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 11 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 10 → ℕ, N = p + q + ∑ i : Fin 10, 2 ^ (a i + 1))) := by
  intro hBridge hShort hSlab hTail hGRH N hN hEven
  by_cases hA : N ≤ 95 * 10 ^ 29
  · have hNR : (N : ℝ) ≤ 95 * 10 ^ 29 := by exact_mod_cast hA
    have hlo : ((2 ^ 11 - 2) * 2 ^ 61 + 4 * 10 ^ 18 : ℕ) < N := hN
    have hloR : (4 * 10 ^ 18 + 4092 : ℝ) ≤ (N : ℝ) := by
      have : 4 * 10 ^ 18 + 4092 ≤ N := by
        have : 4 * 10 ^ 18 + 4092 ≤ (2 ^ 11 - 2) * 2 ^ 61 + 4 * 10 ^ 18 := by norm_num
        omega
      exact_mod_cast this
    have hL := LinnikTenHighRange.log_le N hNR (by linarith)
    have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
    refine hBridge 10 (4 / 5) (4 * 10 ^ 18) (10 ^ 44) (by norm_num) (by norm_num) (hShort hGRH) N hEven ?_ ?_ ?_
    · norm_num; linarith
    · norm_num; linarith
    · have h2 : Real.log (N : ℝ) ^ 2 ≤ 71.3302 ^ 2 := pow_le_pow_left₀ hL0 hL 2
      norm_num; nlinarith
  · by_cases hB : N < 2 ^ 143
    · exact hSlab hGRH N (by omega) hB hEven
    · exact hTail hGRH N (by omega) hEven
