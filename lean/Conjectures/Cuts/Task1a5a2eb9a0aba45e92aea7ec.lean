import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi

namespace Conjectures.Cuts.Task1a5a2eb9a0aba45e92aea7ec_aux

private lemma exp_three_gt_twenty : (20 : ℝ) < Real.exp 3 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (2.7182818283 : ℝ) ^ (3 : ℕ) < Real.exp 1 ^ (3 : ℕ) :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h3 : Real.exp 1 ^ (3 : ℕ) = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hnum : (20 : ℝ) < (2.7182818283 : ℝ) ^ (3 : ℕ) := by norm_num
  linarith

private lemma log_cube_le_bound {x : ℝ} (hx : (10 : ℝ) ^ (20 : ℕ) < x) :
    (Real.log x) ^ (3 : ℕ) ≤ 8 * Real.pi * 1e-6 * Real.sqrt x := by
  have hx0 : (0 : ℝ) < x := lt_trans (by norm_num) hx
  set b : ℝ := x ^ ((1 : ℝ) / 12)
  have hb0 : 0 < b := Real.rpow_pos_of_pos hx0 _
  have hb12 : b ^ (12 : ℕ) = x := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hb6 : b ^ (6 : ℕ) = Real.sqrt x := by
    have hsq : (b ^ (6 : ℕ)) ^ (2 : ℕ) = x := by
      rw [← pow_mul]
      simpa using hb12
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hb46 : (46 : ℝ) < b := by
    by_contra! hle
    have hpow : b ^ (12 : ℕ) ≤ (46 : ℝ) ^ (12 : ℕ) :=
      pow_le_pow_left₀ hb0.le hle 12
    have h46 : (46 : ℝ) ^ (12 : ℕ) < (10 : ℝ) ^ (20 : ℕ) := by norm_num
    linarith
  have hlogb : Real.log b ≤ 2 + b / 20 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb0 (Real.exp_pos 3))
    rw [Real.log_div hb0.ne' (Real.exp_ne_zero 3), Real.log_exp] at h1
    have h20 : b / Real.exp 3 ≤ b / 20 :=
      div_le_div_of_nonneg_left hb0.le (by norm_num) exp_three_gt_twenty.le
    linarith
  have hlogx : Real.log x ≤ (6 / 5 : ℝ) * b := by
    have hEq : Real.log x = 12 * Real.log b := by
      rw [← hb12, Real.log_pow]
      norm_num
    linarith
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hcube : (Real.log x) ^ (3 : ℕ) ≤ (216 / 125 : ℝ) * b ^ (3 : ℕ) := by
    have h := pow_le_pow_left₀ hlogx0 hlogx 3
    have hr : ((6 / 5 : ℝ) * b) ^ (3 : ℕ) = (216 / 125 : ℝ) * b ^ (3 : ℕ) := by ring
    linarith
  have hb3 : (97336 : ℝ) < b ^ (3 : ℕ) := by
    have h := pow_lt_pow_left₀ hb46 (by norm_num) (by norm_num : 3 ≠ 0)
    linarith [show (46 : ℝ) ^ (3 : ℕ) = 97336 by norm_num]
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hcoeff : (216 / 125 : ℝ) ≤ 8 * Real.pi * 1e-6 * b ^ (3 : ℕ) := by
    have h1 : (8 * (3.14 : ℝ) * 1e-6) * 97336 < (8 * Real.pi * 1e-6) * b ^ (3 : ℕ) := by
      have hp1 : (0 : ℝ) < 8 * (3.14 : ℝ) * 1e-6 := by norm_num
      have hp2 : 8 * (3.14 : ℝ) * 1e-6 < 8 * Real.pi * 1e-6 := by linarith
      exact mul_lt_mul'' hp2 hb3 hp1.le (by norm_num)
    linarith [show (216 / 125 : ℝ) < (8 * (3.14 : ℝ) * 1e-6) * 97336 by norm_num]
  have hb3_nonneg : 0 ≤ b ^ (3 : ℕ) := by positivity
  calc
    (Real.log x) ^ (3 : ℕ) ≤ (216 / 125 : ℝ) * b ^ (3 : ℕ) := hcube
    _ ≤ (8 * Real.pi * 1e-6 * b ^ (3 : ℕ)) * b ^ (3 : ℕ) :=
      mul_le_mul_of_nonneg_right hcoeff hb3_nonneg
    _ = 8 * Real.pi * 1e-6 * b ^ (6 : ℕ) := by ring
    _ = 8 * Real.pi * 1e-6 * Real.sqrt x := by rw [hb6]

end Conjectures.Cuts.Task1a5a2eb9a0aba45e92aea7ec_aux

theorem Conjectures.Cuts.Task1a5a2eb9a0aba45e92aea7ec :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (20 : ℕ) < x1 → Chebyshev.theta x1 - x1 ≤ 1e-6 * x1 / Real.log x1 := by
  intro x hx
  have hx0 : (0 : ℝ) < x := lt_trans (by norm_num) hx
  have hx1 : (1 : ℝ) < x := lt_trans (by norm_num) hx
  have hx73 : (73.2 : ℝ) ≤ x := le_of_lt (lt_trans (by norm_num) hx)
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hne
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      LFunction_ne_zero_of_half_lt_re (1 : ℕ) (1 : DirichletCharacter ℂ 1) s hs (Or.inr hne)
  have hpsi_sum := Conjectures.Goldbach.RhSchoenfeldPsi hRH x hx73
  have hrng : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n
    simp [Nat.succ_le_iff]
  have hpsi_abs : |Chebyshev.psi x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := by
    simpa only [Chebyshev.psi, hrng] using hpsi_sum
  have hpsi_ub : Chebyshev.psi x - x ≤ Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) :=
    (abs_le.mp hpsi_abs).2
  have htheta_le : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
  have hbound : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) ≤ 1e-6 * x / Real.log x := by
    have h8pi : 0 < 8 * Real.pi := by positivity
    rw [div_le_div_iff₀ h8pi hlog_pos]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have hlc := Conjectures.Cuts.Task1a5a2eb9a0aba45e92aea7ec_aux.log_cube_le_bound hx
    have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    calc
      Real.sqrt x * (Real.log x) ^ 2 * Real.log x
          = Real.sqrt x * (Real.log x) ^ (3 : ℕ) := by ring
      _ ≤ Real.sqrt x * (8 * Real.pi * 1e-6 * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hlc hsqrt_nonneg
      _ = 1e-6 * (Real.sqrt x * Real.sqrt x) * (8 * Real.pi) := by ring
      _ = 1e-6 * x * (8 * Real.pi) := by rw [hsq]
  linarith
