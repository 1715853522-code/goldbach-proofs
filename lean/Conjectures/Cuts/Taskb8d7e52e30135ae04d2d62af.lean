import Mathlib
import Conjectures.Cuts.Task205278aa2a17617033c3bd76

/-!
Proof of L-goldbach-cut-b8d7e52e30135ae04d2d62af.

The statement is the one-sided bound psi(x) - x <= 0.94 * sqrt(x) on ((10^10 + 10^11)/2, 10^11].
That range sits inside [5*10^10, 10^11], which is already settled -- two-sided, written in
vonMangoldt-sum form over the natural numbers -- by the verified module
Conjectures.Cuts.Task205278aa2a17617033c3bd76.

This file only converts the form (natural-number variable and vonMangoldt sum  ->  real variable
and Chebyshev.psi) and drops the lower side.  The computation is theirs; nothing of their proof
body is reproduced here, only the exported statement is used.

zz_bridge and zz_up_transfer are abstract in a, b and C on purpose: the transfer does not depend
on the numbers.  Only the upper side transfers -- the lower side loses the fractional part
x - floor(x) < 1, which cannot be absorbed into C * sqrt(x) at this constant (measured:
sqrt(x) - sqrt(floor(x)) <= 7e-6 for x around 5*10^10, while 1/C is about 1.07).
-/

private lemma zz_bridge (n : ℕ) :
    Chebyshev.psi (n : ℝ) =
      ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt k : ℝ) := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, ← Nat.range_succ_eq_Icc_zero]

private lemma zz_up_transfer {a b : ℕ} {C : ℝ} (hC : 0 ≤ C) (x1 : ℝ) (hx0 : 0 ≤ x1)
    (hlo : (a : ℝ) ≤ x1) (hhi : x1 ≤ (b : ℝ))
    (H : ∀ n : ℕ, a ≤ n → n ≤ b →
      |∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt k : ℝ) - (n : ℝ)| ≤
        C * √(n : ℝ)) :
    Chebyshev.psi x1 - x1 ≤ C * √x1 := by
  have hn_lo : a ≤ ⌊x1⌋₊ := Nat.le_floor hlo
  have hn_hi : ⌊x1⌋₊ ≤ b := by
    have h1 : (⌊x1⌋₊ : ℝ) ≤ x1 := Nat.floor_le hx0
    have h2 : (⌊x1⌋₊ : ℝ) ≤ (b : ℝ) := le_trans h1 hhi
    exact_mod_cast h2
  have hH := H ⌊x1⌋₊ hn_lo hn_hi
  have hH' : |Chebyshev.psi (⌊x1⌋₊ : ℝ) - (⌊x1⌋₊ : ℝ)| ≤ C * √(⌊x1⌋₊ : ℝ) := by
    rw [zz_bridge]
    exact hH
  have hup : Chebyshev.psi (⌊x1⌋₊ : ℝ) - (⌊x1⌋₊ : ℝ) ≤ C * √(⌊x1⌋₊ : ℝ) :=
    le_trans (le_abs_self _) hH'
  have hfl : (⌊x1⌋₊ : ℝ) ≤ x1 := Nat.floor_le hx0
  have hsq : √(⌊x1⌋₊ : ℝ) ≤ √x1 := Real.sqrt_le_sqrt hfl
  calc Chebyshev.psi x1 - x1
      = Chebyshev.psi (⌊x1⌋₊ : ℝ) - x1 := by rw [Chebyshev.psi_eq_psi_coe_floor]
    _ ≤ Chebyshev.psi (⌊x1⌋₊ : ℝ) - (⌊x1⌋₊ : ℝ) := by linarith
    _ ≤ C * √(⌊x1⌋₊ : ℝ) := hup
    _ ≤ C * √x1 := mul_le_mul_of_nonneg_left hsq hC

private lemma zz_H (n : ℕ) (hn1 : (50000000000 : ℕ) ≤ n) (hn2 : n ≤ (10 : ℕ) ^ (11 : ℕ)) :
    |∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.vonMangoldt k : ℝ) - (n : ℝ)| ≤
      (0.94 : ℝ) * √(n : ℝ) := by
  have h := Conjectures.Cuts.Task205278aa2a17617033c3bd76 n hn1 hn2
  have hc : (0.94 : ℝ) = (94 : ℝ) / 100 := by norm_num
  rw [hc]
  simpa [Nat.cast_sum] using h

private lemma zz_cast1e11 : (((10 : ℕ) ^ (11 : ℕ) : ℕ) : ℝ) = (10 : ℝ) ^ (11 : ℕ) := by norm_num

theorem Conjectures.Cuts.Taskb8d7e52e30135ae04d2d62af : (∀ (x1 : ℝ), ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (11 : ℕ)) / (2 : ℝ) < x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 hlo hhi
  have hx0 : (0 : ℝ) ≤ x1 := by
    have hp : (0 : ℝ) < ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (11 : ℕ)) / (2 : ℝ) := by norm_num
    linarith
  have ha : ((50000000000 : ℕ) : ℝ) ≤
      ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (11 : ℕ)) / (2 : ℝ) := by norm_num
  refine zz_up_transfer (a := (50000000000 : ℕ)) (b := (10 : ℕ) ^ (11 : ℕ)) (C := 0.94)
    (by norm_num) x1 hx0 ?_ ?_ ?_
  · exact le_trans ha (le_of_lt hlo)
  · rw [zz_cast1e11]; exact hhi
  · intro n hn1 hn2; exact zz_H n hn1 hn2
