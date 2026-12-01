import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

theorem Conjectures.Cuts.Task58bd11b56d9ab16f5b0c3796 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (5 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (5 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)) := by
  have five := Goldbach.linnik_five_powers LFunction_eq_zero_re
  obtain ⟨N₀, represent⟩ := five
  refine ⟨N₀, ?_⟩
  intro N hN heven
  obtain ⟨p, q, v₁, v₂, v₃, v₄, v₅, hp, hq, h₁, h₂, h₃, h₄, h₅, heq⟩ :=
    represent N hN heven
  refine ⟨p, q, hp, hq, ![v₁ - 1, v₂ - 1, v₃ - 1, v₄ - 1, v₅ - 1], ?_⟩
  simpa [Fin.sum_univ_succ, Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂,
    Nat.sub_add_cancel h₃, Nat.sub_add_cancel h₄, Nat.sub_add_cancel h₅, Nat.add_assoc]
    using heq.symm
