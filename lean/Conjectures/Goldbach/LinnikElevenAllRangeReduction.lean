import Mathlib

theorem Conjectures.Goldbach.LinnikElevenAllRangeReduction :
    ((∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 26 ≤ N → N ≤ (2 ^ 12 - 2) * 2 ^ 61 + 4 * 10 ^ 18 → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 11 → ℕ, N = p + q + ∑ i : Fin 11, 2 ^ (a i + 1))) → ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 12 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 11 → ℕ, N = p + q + ∑ i : Fin 11, 2 ^ (a i + 1))) → ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) → ∀ N : ℕ, 26 ≤ N → Even N → (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 11 → ℕ, N = p + q + ∑ i : Fin 11, 2 ^ (a i + 1))) := by
  intro hBridge hHigh hGRH hFin N hN hEven
  by_cases h : N ≤ (2 ^ 12 - 2) * 2 ^ 61 + 4 * 10 ^ 18
  · exact hBridge hFin N hN h hEven
  · exact hHigh hGRH N (Nat.lt_of_not_ge h) hEven
