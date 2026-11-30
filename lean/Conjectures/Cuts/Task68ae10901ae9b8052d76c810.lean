import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

theorem Conjectures.Cuts.Task68ae10901ae9b8052d76c810 : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Even x3 → ↑{x6 ∈ Finset.Ico (x3 / (2 : ℕ)) ((2 : ℕ) * x3) | Even x6 ∧ {x7 ∈ Finset.Icc (2 : ℕ) x6 | Nat.Prime x7 ∧ Nat.Prime (x6 - x7)}.card = (0 : ℕ)}.card ≤ x1 * ↑x3 ^ (37 / 50 : ℝ)) := by
  classical
  obtain ⟨C, X₀, hC, hbound⟩ :=
    Conjectures.Goldbach.GrhGoldbachExceptionDensity LFunction_eq_zero_re (6 / 25 : ℝ) (by norm_num)
  have hexp : (1 / 2 : ℝ) + 6 / 25 = 37 / 50 := by norm_num
  refine ⟨C * (2 : ℝ) ^ (37 / 50 : ℝ),
    mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _), max X₀ 8, ?_⟩
  intro X hX _
  have h8 : 8 ≤ X := (le_max_right X₀ 8).trans hX
  have hlarge : X₀ ≤ 2 * X := ((le_max_left X₀ 8).trans hX).trans (by omega)
  have hcard :
      (Finset.filter (fun n => Even n ∧
        (Finset.filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))
          (Finset.Icc 2 n)).card = 0) (Finset.Ico (X / 2) (2 * X))).card ≤
      (Finset.filter (fun n => 4 ≤ n ∧ Nat.mod n 2 = 0 ∧
        (Finset.filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))
          (Finset.range (n + 1))).card = 0) (Finset.range (2 * X + 1))).card := by
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn, heven, hzero⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, Nat.even_iff.mp heven, ?_⟩
    have hset :
        (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p)) =
        (Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨hp, hprime⟩
        exact ⟨⟨hprime.1.two_le, Nat.le_of_lt_succ hp⟩, hprime⟩
      · rintro ⟨⟨_, hp⟩, hprime⟩
        exact ⟨Nat.lt_succ_of_le hp, hprime⟩
    rw [hset]
    exact hzero
  have hb := hbound (2 * X) hlarge
  rw [hexp] at hb
  calc
    _ ≤ ((Finset.filter (fun n => 4 ≤ n ∧ Nat.mod n 2 = 0 ∧
        (Finset.filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))
          (Finset.range (n + 1))).card = 0) (Finset.range (2 * X + 1))).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ C * ((2 * X : ℕ) : ℝ) ^ (37 / 50 : ℝ) := hb
    _ = (C * (2 : ℝ) ^ (37 / 50 : ℝ)) * (X : ℝ) ^ (37 / 50 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg X)]
      ring
