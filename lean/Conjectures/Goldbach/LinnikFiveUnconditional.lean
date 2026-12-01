import Mathlib
import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

theorem Conjectures.Goldbach.LinnikFiveUnconditional :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        ∃ a : Fin 5 → ℕ, N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1) := by
  obtain ⟨N₀, represent⟩ := Goldbach.linnik_five_powers LFunction_eq_zero_re
  refine ⟨N₀, ?_⟩
  intro N hN heven
  obtain ⟨p, q, v₁, v₂, v₃, v₄, v₅, hp, hq, h₁, h₂, h₃, h₄, h₅, heq⟩ :=
    represent N hN heven
  refine ⟨p, q, hp, hq, ![v₁ - 1, v₂ - 1, v₃ - 1, v₄ - 1, v₅ - 1], ?_⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂, Nat.sub_add_cancel h₃,
    Nat.sub_add_cancel h₄, Nat.sub_add_cancel h₅]
  omega
