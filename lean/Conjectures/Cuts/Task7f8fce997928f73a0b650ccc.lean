import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi

namespace Conjectures.Cuts.Task7f8fce997928f73a0b650ccc_aux

private lemma pow_two_60_le_exp_375 : (2 : ℝ) ^ (60 : ℕ) ≤ Real.exp 375 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ (60 : ℕ) ≤ Real.exp 1 ^ (60 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) he 60
  have h60 : Real.exp 1 ^ (60 : ℕ) = Real.exp 60 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hle : Real.exp 60 ≤ Real.exp 375 := Real.exp_le_exp.mpr (by norm_num)
  linarith

end Conjectures.Cuts.Task7f8fce997928f73a0b650ccc_aux

theorem Conjectures.Cuts.Task7f8fce997928f73a0b650ccc :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → (750 : ℝ) ≤ Real.log x1 →
      -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x hx19 hlog_le hlog_ge
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx19
  have hx73 : (73.2 : ℝ) ≤ x := le_trans (by norm_num) hx19
  have hlog_pos : (0 : ℝ) < Real.log x := lt_of_lt_of_le (by norm_num) hlog_ge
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
  have hpsi_lb : -(Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) ≤ Chebyshev.psi x - x :=
    (abs_le.mp hpsi_abs).1
  have hbound : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) ≤ 875e-9 * x / Real.log x := by
    have h8pi : 0 < 8 * Real.pi := by positivity
    rw [div_le_div_iff₀ h8pi hlog_pos]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have hlog_cube : (Real.log x) ^ (3 : ℕ) ≤ (1500 : ℝ) ^ (3 : ℕ) :=
      pow_le_pow_left₀ hlog_pos.le hlog_le 3
    have hexp750 : Real.exp 750 ≤ x := by
      calc
        Real.exp 750 ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hlog_ge
        _ = x := Real.exp_log hx0
    have hexp375_le_sqrt : Real.exp 375 ≤ Real.sqrt x := by
      have hsqe : Real.exp 375 * Real.exp 375 = Real.exp 750 := by
        rw [← Real.exp_add]
        norm_num
      rw [← Real.sqrt_mul_self (Real.exp_pos 375).le]
      exact Real.sqrt_le_sqrt (hsqe.le.trans hexp750)
    have h2_60_le_sqrt : (2 : ℝ) ^ (60 : ℕ) ≤ Real.sqrt x :=
      Conjectures.Cuts.Task7f8fce997928f73a0b650ccc_aux.pow_two_60_le_exp_375.trans hexp375_le_sqrt
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hlc : (Real.log x) ^ (3 : ℕ) ≤ 8 * Real.pi * 875e-9 * Real.sqrt x := by
      have h1 : (8 * (3.14 : ℝ) * 875e-9) * (2 : ℝ) ^ (60 : ℕ) ≤
          (8 * Real.pi * 875e-9) * Real.sqrt x := by
        have hp1 : (0 : ℝ) ≤ 8 * (3.14 : ℝ) * 875e-9 := by norm_num
        have hp2 : 8 * (3.14 : ℝ) * 875e-9 ≤ 8 * Real.pi * 875e-9 := by linarith
        exact mul_le_mul hp2 h2_60_le_sqrt (by positivity) (by linarith)
      have hnum : (1500 : ℝ) ^ (3 : ℕ) ≤ (8 * (3.14 : ℝ) * 875e-9) * (2 : ℝ) ^ (60 : ℕ) := by
        norm_num
      linarith
    have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    calc
      Real.sqrt x * (Real.log x) ^ 2 * Real.log x
          = Real.sqrt x * (Real.log x) ^ (3 : ℕ) := by ring
      _ ≤ Real.sqrt x * (8 * Real.pi * 875e-9 * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hlc hsqrt_nonneg
      _ = 875e-9 * (Real.sqrt x * Real.sqrt x) * (8 * Real.pi) := by ring
      _ = 875e-9 * x * (8 * Real.pi) := by rw [hsq]
  linarith
