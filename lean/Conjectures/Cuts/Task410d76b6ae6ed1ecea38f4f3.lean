import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi

private theorem psi_upper_on_exp_window
    (schoenfeld : ∀ t : ℝ, 30000 ≤ t →
      |Chebyshev.psi t - t| < Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi))
    (x : ℝ) (lo : Real.exp 100 ≤ x) (hi : x ≤ Real.exp 2500) :
    Chebyshev.psi x - x < 245299e-17 * x := by
  have xpos : 0 < x := (Real.exp_pos _).trans_le lo
  have logLo : 100 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (100 : ℝ)) lo
  have logHi : Real.log x ≤ 2500 := by
    simpa only [Real.log_exp] using Real.log_le_log xpos hi
  have sqrtLo : (10 : ℝ) ^ 19 ≤ Real.sqrt x := by
    calc
      (10 : ℝ) ^ 19 ≤ (5 / 2 : ℝ) ^ 50 := by norm_num
      _ ≤ (Real.exp 1) ^ 50 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9]) 50
      _ = Real.exp 50 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.sqrt x := by
        apply Real.le_sqrt_of_sq_le
        calc
          (Real.exp 50) ^ 2 = Real.exp 100 := by rw [pow_two, ← Real.exp_add]; norm_num
          _ ≤ x := lo
  have rangeLo : (30000 : ℝ) ≤ x := by
    calc
      (30000 : ℝ) ≤ (200 : ℝ) ^ 2 := by norm_num
      _ ≤ Real.sqrt x ^ 2 := pow_le_pow_left₀ (by norm_num)
        (le_trans (by norm_num : (200 : ℝ) ≤ 10 ^ 19) sqrtLo) 2
      _ = x := Real.sq_sqrt xpos.le
  have coeff : Real.log x ^ 2 < 245299e-17 * Real.sqrt x := by
    calc
      Real.log x ^ 2 ≤ (2500 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) logHi 2
      _ < 245299e-17 * (10 : ℝ) ^ 19 := by norm_num
      _ ≤ 245299e-17 * Real.sqrt x := mul_le_mul_of_nonneg_left sqrtLo (by norm_num)
  calc
    Chebyshev.psi x - x ≤ |Chebyshev.psi x - x| := le_abs_self _
    _ < Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := schoenfeld x rangeLo
    _ ≤ Real.sqrt x * Real.log x ^ 2 := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
    _ < Real.sqrt x * (245299e-17 * Real.sqrt x) :=
      mul_lt_mul_of_pos_left coeff (Real.sqrt_pos.2 xpos)
    _ = 245299e-17 * Real.sqrt x ^ 2 := by ring
    _ = 245299e-17 * x := by rw [Real.sq_sqrt xpos.le]

theorem Conjectures.Cuts.Task410d76b6ae6ed1ecea38f4f3 : (∀ (x1 : ℝ), Real.exp (100 : ℝ) ≤ x1 → x1 ≤ Real.exp (2500 : ℝ) → Chebyshev.psi x1 - x1 < 245299e-17 * x1) :=
  psi_upper_on_exp_window (SchoenfeldRH.schoenfeld_large_of_RH riemannHypothesis)
