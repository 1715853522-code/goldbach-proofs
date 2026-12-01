import Mathlib
open scoped BigOperators

/-! Bounded window `M ≤ 2` of the injective quadruple-collision bound: the counted set
sits inside `(A^4) × (A^4)`, hence has at most `|A|^8` elements; for `|A| ≤ 2` this is
absorbed by `1024 * |A|^k` for both exponents `k = 5` and `k = 4` occurring here. -/

theorem Conjectures.Cuts.Task1b1c4828d22d518f4bfdf6d4 :
    ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 x6 ≤ (2 : ℕ) →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9;                     have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (4 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14};                     have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ {x14 ∈ x13 | Function.Injective x14.1} | Function.Injective x14.2};                     ↑x14.card ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ) := by
  intro P hdeg ε hε
  refine ⟨1024, by norm_num, ?_⟩
  intro M hM hM2 A hA
  have hMeq : M = 2 := by omega
  subst hMeq
  have hAc : A.card ≤ 2 := by
    have h := Finset.card_le_card hA
    have h2 : (Finset.Icc 1 2).card = 2 := by decide
    omega
  have hn : (A.card : ℝ) ≤ 2 := by exact_mod_cast hAc
  have hn0 : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  have hr : (1 : ℝ) ≤ (2 : ℝ) ^ ε := Real.one_le_rpow (by norm_num) (le_of_lt hε)
  have h8 : ((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).card = A.card ^ 8 := by
    rw [show ((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).card = (Fintype.piFinset fun _ : Fin 4 => A).card * (Fintype.piFinset fun _ : Fin 4 => A).card from Finset.card_product _ _]
    simp [Fintype.card_piFinset]
    ring
  refine le_trans (b := ((((Fintype.piFinset fun _ : Fin 4 => A).product (Fintype.piFinset fun _ : Fin 4 => A)).card : ℕ) : ℝ)) ?_ ?_
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact hp.1.1.1
  · rw [h8]
    push_cast
    split_ifs with h3
    ·
      have step1 : (A.card : ℝ) ^ 8 ≤ 1024 * (A.card : ℝ) ^ 5 := by
        calc (A.card : ℝ) ^ 8 = (A.card : ℝ) ^ 5 * (A.card : ℝ) ^ 3 := by ring
          _ ≤ (A.card : ℝ) ^ 5 * (2 : ℝ) ^ 3 := by gcongr
          _ ≤ (A.card : ℝ) ^ 5 * 1024 := by gcongr; norm_num
          _ = 1024 * (A.card : ℝ) ^ 5 := by ring
      have step2 : 1024 * (A.card : ℝ) ^ 5 ≤ 1024 * (2 : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
        have h4 : (0 : ℝ) ≤ (A.card : ℝ) ^ 5 := pow_nonneg hn0 5
        calc 1024 * (A.card : ℝ) ^ 5 = 1024 * 1 * (A.card : ℝ) ^ 5 := by ring
          _ ≤ 1024 * (2 : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
              apply mul_le_mul_of_nonneg_right _ h4
              exact mul_le_mul_of_nonneg_left hr (by norm_num)
      exact le_trans step1 step2
    ·
      have step1 : (A.card : ℝ) ^ 8 ≤ 1024 * (A.card : ℝ) ^ 4 := by
        calc (A.card : ℝ) ^ 8 = (A.card : ℝ) ^ 4 * (A.card : ℝ) ^ 4 := by ring
          _ ≤ (A.card : ℝ) ^ 4 * (2 : ℝ) ^ 4 := by gcongr
          _ ≤ (A.card : ℝ) ^ 4 * 1024 := by gcongr; norm_num
          _ = 1024 * (A.card : ℝ) ^ 4 := by ring
      have step2 : 1024 * (A.card : ℝ) ^ 4 ≤ 1024 * (2 : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
        have h4 : (0 : ℝ) ≤ (A.card : ℝ) ^ 4 := pow_nonneg hn0 4
        calc 1024 * (A.card : ℝ) ^ 4 = 1024 * 1 * (A.card : ℝ) ^ 4 := by ring
          _ ≤ 1024 * (2 : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
              apply mul_le_mul_of_nonneg_right _ h4
              exact mul_le_mul_of_nonneg_left hr (by norm_num)
      exact le_trans step1 step2
