import Mathlib
import Conjectures.Cuts.Task205278aa2a17617033c3bd76

private theorem psiCorUp (x : ℝ) (hl : (50000000000 : ℝ) ≤ x) (hh : x ≤ 100000000000) :
    Chebyshev.psi x - x ≤ 0.94 * √x := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hn1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hlo : 50000000000 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hhi : ⌊x⌋₊ ≤ 10 ^ 11 := by
    have : (⌊x⌋₊ : ℝ) ≤ ((10 ^ 11 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h := (abs_le.mp (Conjectures.Cuts.Task205278aa2a17617033c3bd76 ⌊x⌋₊ hlo hhi)).2
  have e : ∑ k ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt k = Chebyshev.psi x := by
    unfold Chebyshev.psi
    rw [← Finset.sum_subset (s₁ := Finset.Ioc 0 ⌊x⌋₊)]
    · intro k hk
      simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢
      omega
    · intro k hk hk'
      simp only [Finset.mem_Ioc, Finset.mem_range] at hk hk'
      have : k = 0 := by omega
      simp [this]
  rw [e] at h
  have hs : √(⌊x⌋₊ : ℝ) ≤ √x := Real.sqrt_le_sqrt hn1
  norm_num at h ⊢
  linarith

theorem Conjectures.Cuts.Task97f3d1aa1231a2bae9a587f3 : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → (50000000000 : ℝ) < x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x hl hh h3
  exact psiCorUp x (by linarith) (by linarith)
