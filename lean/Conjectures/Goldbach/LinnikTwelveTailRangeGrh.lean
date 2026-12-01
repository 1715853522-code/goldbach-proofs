import Mathlib
import Conjectures.Goldbach.LinnikTwelveHighRangeGrh

theorem Conjectures.Goldbach.LinnikTwelveTailRangeGrh :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ N : ℕ, 7 * 10 ^ 43 < N → Even N →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1)) := by
  intro hGRH N hN hEven
  exact Conjectures.Goldbach.LinnikTwelveHighRangeGrh hGRH N (by norm_num; omega) hEven
