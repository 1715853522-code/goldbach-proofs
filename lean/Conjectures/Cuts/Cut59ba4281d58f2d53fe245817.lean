import Mathlib
open scoped BigOperators

/-! Cut of `L-goldbach-cut-5eb70d35d0d67d8ffb2800d9` (the `3 ≤ M` tail of the triple-collision bound) by the size of
the ambient interval: child 1 is the bounded window `M ≤ 2` (elementary: only a
cardinality bound is required), child 2 is the tail `2+1 ≤ M`. -/

theorem Conjectures.Cuts.Cut59ba4281d58f2d53fe245817
    (h₁ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 → x7 ≤ 2 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9;                     have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (3 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 → 2+1 ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9;                     have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (3 : ℕ)) :
    ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9;                     have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (3 : ℕ) := by
  intro P hdeg hne ε hε
  obtain ⟨c₁, hc₁, hb₁⟩ := h₁ P hdeg hne ε hε
  obtain ⟨c₂, hc₂, hb₂⟩ := h₂ P hdeg hne ε hε
  refine ⟨max c₁ c₂, lt_max_of_lt_left hc₁, ?_⟩
  intro M hM A hA
  by_cases hs : M ≤ 2
  · have h := hb₁ M hM hs A hA
    refine le_trans h ?_
    gcongr
    exact le_max_left _ _
  · have h3 : 2+1 ≤ M := by omega
    have h := hb₂ M hM h3 A hA
    refine le_trans h ?_
    gcongr
    exact le_max_right _ _
