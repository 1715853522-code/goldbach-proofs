import Mathlib
open scoped BigOperators

/-! Bounded window `M ≤ 2`: the collision set sits inside `(A^r) × (A^r)`,
hence has at most `|A|^(2r)` elements; for `|A| ≤ 2` this is absorbed by
`1024 * |A|^k` for every exponent `k` occurring in the statement. -/

theorem Conjectures.Cuts.Task1898a9d6dce8e70325f5e151 :
    ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   x7 ≤ (2 : ℕ) →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7,                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                       ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ) := by
  intro P hdeg hne ε hε
  refine ⟨1024, by norm_num, ?_⟩
  intro M hM hM2 A hA
  have hMeq : M = 2 := by omega
  subst hMeq
  have hAc : A.card ≤ 2 := by
    have h := Finset.card_le_card hA
    have h2 : (Finset.Icc 1 2).card = 2 := by decide
    omega
  have hX : (Fintype.piFinset fun _ : Fin 3 => A).card = A.card ^ 3 := by
    rw [Fintype.card_piFinset]
    simp
  have hprod : ((Fintype.piFinset fun _ : Fin 3 => A).product (Fintype.piFinset fun _ : Fin 3 => A)).card = A.card ^ 6 := by
    rw [show ((Fintype.piFinset fun _ : Fin 3 => A).product (Fintype.piFinset fun _ : Fin 3 => A)).card = (Fintype.piFinset fun _ : Fin 3 => A).card * (Fintype.piFinset fun _ : Fin 3 => A).card from Finset.card_product _ _, hX]
    ring
  have hcast : ((((Fintype.piFinset fun _ : Fin 3 => A).product (Fintype.piFinset fun _ : Fin 3 => A)).card : ℕ) : ℝ) = (A.card : ℝ) ^ 6 := by
    rw [hprod]; push_cast; ring
  have hn : (A.card : ℝ) ≤ 2 := by exact_mod_cast hAc
  have hn0 : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  have hr : (1 : ℝ) ≤ (2 : ℝ) ^ ε := Real.one_le_rpow (by norm_num) (le_of_lt hε)
  refine le_trans (b := ((((Fintype.piFinset fun _ : Fin 3 => A).product (Fintype.piFinset fun _ : Fin 3 => A)).card : ℕ) : ℝ)) ?_ ?_
  · exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  · rw [hcast]
    have step1 : (A.card : ℝ) ^ 6 ≤ 1024 * (A.card : ℝ) ^ 3 := by
      calc (A.card : ℝ) ^ 6 = (A.card : ℝ) ^ 3 * (A.card : ℝ) ^ 3 := by ring
        _ ≤ (A.card : ℝ) ^ 3 * (2 : ℝ) ^ 3 := by gcongr
        _ ≤ (A.card : ℝ) ^ 3 * 1024 := by gcongr; norm_num
        _ = 1024 * (A.card : ℝ) ^ 3 := by ring
    have step2 : 1024 * (A.card : ℝ) ^ 3 ≤ 1024 * (2 : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
      have h4 : (0 : ℝ) ≤ (A.card : ℝ) ^ 3 := pow_nonneg hn0 3
      calc 1024 * (A.card : ℝ) ^ 3 = 1024 * 1 * (A.card : ℝ) ^ 3 := by ring
        _ ≤ 1024 * (2 : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
            apply mul_le_mul_of_nonneg_right _ h4
            exact mul_le_mul_of_nonneg_left hr (by norm_num)
    exact le_trans step1 step2
