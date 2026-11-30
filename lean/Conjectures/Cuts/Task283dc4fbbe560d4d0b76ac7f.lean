import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

private theorem from_full_count
    (density : ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X : ℕ, N ≤ X →
      ((((Finset.range (X + 1)).filter (fun n =>
        4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
          Nat.Prime p ∧ Nat.Prime (n - p))).card = 0)).card : ℕ) : ℝ) ≤
        C * (X : ℝ) ^ ((1 / 2 : ℝ) + e)) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 ∈ Finset.Icc (x5 / (2 : ℕ) + (1 : ℕ)) x5 | (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) := by
  classical
  intro e he
  obtain ⟨C, N, hC, h⟩ := density (1 / 14 + e) (by positivity)
  refine ⟨C, N, hC, ?_⟩
  intro X hX
  have sub : {n ∈ Finset.Icc (X / 2 + 1) X | 4 ≤ n ∧ Even n ∧
      ¬ ∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)} ⊆
      (Finset.range (X+1)).filter (fun n => 4 ≤ n ∧ n % 2 = 0 ∧
        ((Finset.range (n+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))).card = 0) := by
    intro n hn
    obtain ⟨hr, h4, hev, hbad⟩ := Finset.mem_filter.mp hn
    have htop := (Finset.mem_Icc.mp hr).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h4, Nat.even_iff.mp hev, ?_⟩
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hbad ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hc := Finset.card_le_card sub
  have hreal : (1/2 : ℝ) + (1/14 + e) = 4/7 + e := by ring
  have bound := h X hX
  rw [hreal] at bound
  exact (Nat.cast_le.mpr hc).trans bound

theorem Conjectures.Cuts.Task283dc4fbbe560d4d0b76ac7f :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 ∈ Finset.Icc (x5 / (2 : ℕ) + (1 : ℕ)) x5 | (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) :=
  from_full_count (Conjectures.Goldbach.GrhGoldbachExceptionDensity LFunction_eq_zero_re)
