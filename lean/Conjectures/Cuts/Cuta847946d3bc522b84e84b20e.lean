import Mathlib
open scoped BigOperators

/-! Cut of `L-goldbach-cut-d114212d6c52bf3acc0a2d0c` by the size of the ambient interval: child 1 is the bounded
window `M ≤ 2`, child 2 is the tail `2+1 ≤ M`. -/

theorem Conjectures.Cuts.Cuta847946d3bc522b84e84b20e
    (h₁ : have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 ≤ 2 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x9 x11‖ ^ (6 : ℕ) - ↑x9.card ^ (2 : ℕ) * ‖x1 x2 x9 x11‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (3 : ℕ))
    (h₂ : have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → 2+1 ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x9 x11‖ ^ (6 : ℕ) - ↑x9.card ^ (2 : ℕ) * ‖x1 x2 x9 x11‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (3 : ℕ)) :
    have x1 : Polynomial ℤ → Finset ℕ → ℝ → ℂ := fun (x1 : Polynomial ℤ) (x2 : Finset ℕ) (x3 : ℝ) => ∑ x4 : ↥x2, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑↑x4) x1) * ↑x3); ∀ (x2 : Polynomial ℤ), (3 : ℕ) ≤ x2.natDegree → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7, ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), Max.max (0 : ℝ) (‖x1 x2 x9 x11‖ ^ (6 : ℕ) - ↑x9.card ^ (2 : ℕ) * ‖x1 x2 x9 x11‖ ^ (2 : ℕ)) ≤ x6 * ↑x7 ^ x4 * ↑x9.card ^ (3 : ℕ) := by
  intro F P hdeg eps heps
  obtain ⟨c₁, hc₁, hb₁⟩ := h₁ P hdeg eps heps
  obtain ⟨c₂, hc₂, hb₂⟩ := h₂ P hdeg eps heps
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
