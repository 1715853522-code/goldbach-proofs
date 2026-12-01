import Mathlib

open scoped BigOperators

theorem Conjectures.Goldbach.LinnikTwelveShortBridgeReduction : ((∀ (K : ℕ) (C X₀ X₁ : ℝ), 0 < C → 1 ≤ X₀ → (∀ X : ℝ, X₀ ≤ X → X ≤ X₁ → ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + C * Real.log X ^ 2 ∧ Even n ∧ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, Even N → X₀ ≤ (N : ℝ) - (2 ^ (K + 1) - 2) → (N : ℝ) - (2 ^ (K + 1) - 2) ≤ X₁ → C * Real.log (N : ℝ) ^ 2 ≤ 2 ^ (K + 1) - 2 - 2 * (K : ℝ) → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin K → ℕ, N = p + q + ∑ i : Fin K, 2 ^ (a i + 1)) → ((∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 28 ≤ N → N ≤ (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))) → ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ X : ℝ, 4 * 10 ^ 18 ≤ X → X ≤ 10 ^ 44 → ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + 4 / 5 * Real.log X ^ 2 ∧ Even n ∧ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, 7 * 10 ^ 43 < N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))) → ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 28 ≤ N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1)))) := by
  intro bridge low short high grh verified N hN even
  by_cases hl : N ≤ (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18
  · exact low verified N hN hl even
  by_cases hh : 7 * 10 ^ 43 < N
  · exact high grh N hh even
  have upper : (N : ℝ) ≤ 7 * 10 ^ 43 := by exact_mod_cast le_of_not_gt hh
  have lower : 4 * 10 ^ 18 + (8190 : ℝ) ≤ N := by
    exact_mod_cast (show 4 * 10 ^ 18 + 8190 ≤ N by norm_num at hl ⊢; omega)
  apply bridge 12 (4/5) (4*10^18) (10^44) (by norm_num) (by norm_num) (short grh) N even
  · norm_num
    linarith
  · norm_num
    linarith
  · have pos : 0 < (N : ℝ) := by positivity
    have logLo : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have logHi : Real.log (N : ℝ) ≤ 101 := by
      apply (Real.log_le_iff_le_exp pos).mpr
      calc
        (N:ℝ) ≤ 7*10^43 := upper
        _ ≤ Real.exp 101 := by
          have h := Real.exp_one_gt_d9
          have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283) h.le 101
          rw [← Real.exp_nat_mul] at hp
          norm_num at hp ⊢
          linarith
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr logHi) (show 0 ≤ 101+Real.log (N:ℝ) by linarith)]
