import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

theorem Conjectures.Goldbach.ExceptionFourSeventhsUnconditional :
    let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
    ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X : ℕ, N ≤ X →
      ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤
        C * (X : ℝ) ^ (4 / 7 + e) := by
  intro bad e he
  obtain ⟨C, X₀, hC, hE⟩ := Conjectures.Goldbach.GrhGoldbachExceptionDensity LFunction_eq_zero_re e he
  refine ⟨C, max X₀ 1, hC, ?_⟩
  intro X hX
  have hX0 : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hsub : @Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X) ⊆
      (Finset.range (X + 1)).filter (fun n =>
        4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
          Nat.Prime p ∧ Nat.Prime (n - p))).card = 0) := by
    intro n hn
    rw [@Finset.mem_filter ℕ _ (Classical.decPred bad), Finset.mem_Icc] at hn
    obtain ⟨⟨h4, hle⟩, ⟨_, hev, hno⟩⟩ := hn
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, h4, Nat.even_iff.mp hev, ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨hpp, hpq⟩
    rw [Finset.mem_range] at hp
    exact hno ⟨p, n - p, hpp, hpq, by omega⟩
  have hcard : ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤
      (((Finset.range (X + 1)).filter (fun n =>
        4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
          Nat.Prime p ∧ Nat.Prime (n - p))).card = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hpow : (X : ℝ) ^ ((1 / 2 : ℝ) + e) ≤ (X : ℝ) ^ ((4 / 7 : ℝ) + e) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by norm_num)
  calc
    ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ)
      ≤ _ := hcard
    _ ≤ C * (X : ℝ) ^ ((1 / 2 : ℝ) + e) := hE X hX0
    _ ≤ C * (X : ℝ) ^ ((4 / 7 : ℝ) + e) := mul_le_mul_of_nonneg_left hpow hC.le
