import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

open Finset Filter Goldbach Goldbach.Linnik Goldbach.Linnik5

private theorem positive_count (n p q : ℕ) (a : Fin 5 → ℕ)
    (hp : p.Prime) (hq : q.Prime) (hn : n = p + q + ∑ i, 2 ^ (a i + 1)) :
    0 < {v ∈ (Finset.range (n+1)).product (Fintype.piFinset fun (_ : Fin 5) => Finset.range (n+1)) |
      Nat.Prime v.1 ∧ Nat.Prime (n - (v.1 + ∑ i, 2 ^ (v.2 i + 1)))}.card := by
  apply Finset.card_pos.mpr
  refine ⟨(p, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hp, ?_⟩⟩
  · exact Finset.mem_range.mpr (by omega)
  · apply Fintype.mem_piFinset.mpr
    intro i
    have hterm : 2 ^ (a i + 1) ≤ ∑ j : Fin 5, 2 ^ (a j + 1) :=
      Finset.single_le_sum (f := fun j : Fin 5 => 2 ^ (a j + 1)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have he := Nat.lt_two_pow_self (n := a i + 1)
    apply Finset.mem_range.mpr
    change a i < n + 1
    omega
  · change (n - (p + ∑ i, 2 ^ (a i + 1))).Prime
    rwa [show n - (p + ∑ i, 2 ^ (a i + 1)) = q by omega]

private theorem five_representation :
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 5 → ℕ, N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1)) := by
  obtain ⟨T, hT⟩ := Goldbach.linnik_five_powers LFunction_eq_zero_re
  refine ⟨T, ?_⟩
  intro n hn heven
  obtain ⟨p, q, a, b, c, d, e, hp, hq, ha, hb, hc, hd, he, hsum⟩ := hT n hn heven
  refine ⟨p, q, hp, hq, ![a - 1, b - 1, c - 1, d - 1, e - 1], ?_⟩
  simpa [Fin.sum_univ_succ, Nat.sub_add_cancel ha, Nat.sub_add_cancel hb,
    Nat.sub_add_cancel hc, Nat.sub_add_cancel hd, Nat.sub_add_cancel he, Nat.add_assoc]
    using hsum.symm

theorem Conjectures.Cuts.Taskbeb0a2ac68700a43ff11315b :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card) := by
  obtain ⟨T, h⟩ := five_representation
  refine ⟨T, ?_⟩
  intro n hn he
  obtain ⟨p, q, hp, hq, a, hsum⟩ := h n hn he
  exact positive_count n p q a hp hq hsum
