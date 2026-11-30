import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Cuts.Task6a8e353356cd9be8910d6a57

namespace Conjectures.Cuts.Taskca971468Aux

open Real

private lemma riemannZeta_ne_zero_of_half_lt_re :
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hne1 hz
  have hnt : ¬∃ n : ℕ, s = -2 * (↑n + 1) := by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.add_re,
        Complex.natCast_re, Complex.one_re, Complex.neg_im, Complex.im_ofNat,
        Complex.add_im, Complex.natCast_im, Complex.one_im]
      ring
    have hneg : (-2 * ((n : ℝ) + 1)) ≤ -2 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    linarith
  have hhalf := riemannHypothesis s hz hnt hne1
  linarith

private lemma log_ten_gt_two : (2 : ℝ) < Real.log 10 := by
  have h1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 < (10 : ℝ) := by
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10)]
  exact h2

private lemma log_ten_lt_seven_thirds : Real.log 10 < (7 / 3 : ℝ) := by
  have h1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h7 : (10 : ℝ) ^ 3 < Real.exp 7 := by
    have hpow : Real.exp 7 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have h1pow : (2.718 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hnum : (10 : ℝ) ^ 3 < (2.718 : ℝ) ^ 7 := by norm_num
    linarith
  have hlog : Real.log ((10 : ℝ) ^ 3) < 7 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    exact h7
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_four_lt_two : Real.log 4 < (2 : ℝ) := by
  have h1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : (4 : ℝ) < Real.exp 2 := by
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hsq]
    nlinarith [Real.exp_pos 1]
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4)]
  exact h2

private lemma log_cube_div_sqrt_antitone :
    AntitoneOn (fun t : ℝ => (Real.log t) ^ 3 / Real.sqrt t) (Set.Ici (Real.exp 6)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 6))
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 6) ht
    have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    exact (((Real.continuousAt_log ht_pos.ne').pow 3).div
      (Real.continuous_sqrt.continuousAt) hsqrt_ne).continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := lt_trans (Real.exp_pos 6) ht
    have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    have h1 : DifferentiableAt ℝ (fun u : ℝ => (Real.log u) ^ 3) t :=
      (Real.differentiableAt_log ht_pos.ne').pow 3
    have h2 : DifferentiableAt ℝ Real.sqrt t :=
      (Real.hasDerivAt_sqrt ht_pos.ne').differentiableAt
    exact (h1.div h2 hsqrt_ne).differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := lt_trans (Real.exp_pos 6) ht
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hlog_gt : 6 < Real.log t := by
      rw [← Real.log_exp 6]
      exact Real.log_lt_log (Real.exp_pos 6) ht
    have hd1 : HasDerivAt (fun u : ℝ => (Real.log u) ^ 3)
        (3 * (Real.log t) ^ 2 * t⁻¹) t := by
      have h := (Real.hasDerivAt_log ht_pos.ne').fun_pow 3
      convert h using 1
    have hd2 : HasDerivAt (fun u : ℝ => Real.sqrt u) (1 / (2 * Real.sqrt t)) t :=
      Real.hasDerivAt_sqrt ht_pos.ne'
    have hdiv : HasDerivAt (fun u : ℝ => (Real.log u) ^ 3 / Real.sqrt u)
        (((3 * (Real.log t) ^ 2 * t⁻¹) * Real.sqrt t -
          (Real.log t) ^ 3 * (1 / (2 * Real.sqrt t))) / (Real.sqrt t) ^ 2) t :=
      hd1.div hd2 hsqrt_pos.ne'
    rw [hdiv.deriv]
    apply div_nonpos_of_nonpos_of_nonneg
    · have hnum : (3 * (Real.log t) ^ 2 * t⁻¹) * Real.sqrt t -
          (Real.log t) ^ 3 * (1 / (2 * Real.sqrt t)) =
          (Real.log t) ^ 2 * (6 - Real.log t) / (2 * Real.sqrt t) := by
        have ht_ne : t ≠ 0 := ht_pos.ne'
        have hs_ne : Real.sqrt t ≠ 0 := hsqrt_pos.ne'
        field_simp
        rw [Real.sq_sqrt ht_pos.le]
        ring
      rw [hnum]
      apply div_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
      · positivity
    · positivity

private lemma theta_err_bound_of_ge_ten_pow_19 (t : ℝ) (ht : (10 : ℝ) ^ (19 : ℕ) ≤ t) :
    |Chebyshev.theta t - t| ≤ (16e-7 : ℝ) * t / Real.log t := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have ht2 : (2 : ℝ) ≤ t := le_trans (by norm_num) ht
  have ht73 : (73.2 : ℝ) ≤ t := le_trans (by norm_num) ht
  have hlog19 : (38 : ℝ) < Real.log ((10 : ℝ) ^ (19 : ℕ)) := by
    rw [Real.log_pow]
    push_cast
    linarith [log_ten_gt_two]
  have hlogt_gt : (38 : ℝ) < Real.log t :=
    lt_of_lt_of_le hlog19 (Real.log_le_log (by norm_num) ht)
  have hlogt_pos : 0 < Real.log t := by linarith
  have hpsi_raw := Conjectures.Goldbach.RhSchoenfeldPsi riemannZeta_ne_zero_of_half_lt_re t ht73
  have hpsi_eq : (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) = Chebyshev.psi t :=
    Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev t
  rw [hpsi_eq] at hpsi_raw
  have hdiff := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound ht2
  have habs_diff : |Chebyshev.psi t - Chebyshev.theta t| ≤
      Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t := by
    rw [abs_of_nonneg hdiff.1]
    exact hdiff.2
  have htri : |Chebyshev.theta t - t| ≤
      |Chebyshev.psi t - t| + |Chebyshev.psi t - Chebyshev.theta t| := by
    have hsplit : Chebyshev.theta t - t = (Chebyshev.psi t - t) - (Chebyshev.psi t - Chebyshev.theta t) := by ring
    rw [hsplit]
    exact abs_sub _ _
  have hcomb : |Chebyshev.theta t - t| ≤
      Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) +
      Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t := by
    linarith
  have hpi : (25 : ℝ) < 8 * Real.pi := by linarith [Real.pi_gt_d2]
  have hterm1 : Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) * Real.log t ≤
      (1 / 25 : ℝ) * Real.sqrt t * (Real.log t) ^ 3 := by
    have h1 : Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) ≤
        Real.sqrt t * (Real.log t) ^ 2 / 25 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
    calc Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) * Real.log t
        ≤ Real.sqrt t * (Real.log t) ^ 2 / 25 * Real.log t :=
          mul_le_mul_of_nonneg_right h1 hlogt_pos.le
      _ = (1 / 25 : ℝ) * Real.sqrt t * (Real.log t) ^ 3 := by ring
  have hterm2 : Real.log 4 * Real.sqrt t * Real.log t ≤
      (2 / 1444 : ℝ) * Real.sqrt t * (Real.log t) ^ 3 := by
    have hsq : (1444 : ℝ) ≤ (Real.log t) ^ 2 := by nlinarith
    have h4 : Real.log 4 ≤ 2 := log_four_lt_two.le
    have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    calc Real.log 4 * Real.sqrt t * Real.log t
        ≤ 2 * Real.sqrt t * Real.log t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hs) hlogt_pos.le
      _ = (2 / 1444 : ℝ) * Real.sqrt t * (1444 * Real.log t) := by ring
      _ ≤ (2 / 1444 : ℝ) * Real.sqrt t * ((Real.log t) ^ 2 * Real.log t) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_right hsq hlogt_pos.le
          · positivity
      _ = (2 / 1444 : ℝ) * Real.sqrt t * (Real.log t) ^ 3 := by ring
  have hterm3 : 2 * t ^ (1 / 3 : ℝ) * Real.log t * Real.log t ≤
      (2 / 38000 : ℝ) * Real.sqrt t * (Real.log t) ^ 3 := by
    have h1000 : (1000 : ℝ) * t ^ (1 / 3 : ℝ) ≤ Real.sqrt t := by
      rw [Real.sqrt_eq_rpow]
      have ht18 : ((1000 : ℝ) ^ (6 : ℕ)) ≤ t := le_trans (by norm_num) ht
      have hpow6 : (1000 : ℝ) ≤ t ^ (1 / 6 : ℝ) := by
        have h1 : ((1000 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) ≤ t ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (by positivity) ht18 (by norm_num)
        rw [← Real.rpow_natCast (1000 : ℝ) 6, ← Real.rpow_mul (by norm_num)] at h1
        norm_num at h1
        exact h1
      calc (1000 : ℝ) * t ^ (1 / 3 : ℝ)
          ≤ t ^ (1 / 6 : ℝ) * t ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hpow6 (by positivity)
        _ = t ^ ((1 / 6 : ℝ) + (1 / 3 : ℝ)) := (Real.rpow_add ht_pos _ _).symm
        _ = t ^ (1 / 2 : ℝ) := by norm_num
    have h38 : (38 : ℝ) ≤ Real.log t := hlogt_gt.le
    calc 2 * t ^ (1 / 3 : ℝ) * Real.log t * Real.log t
        = (2 / 1000 : ℝ) * ((1000 : ℝ) * t ^ (1 / 3 : ℝ)) * (Real.log t) ^ 2 := by ring
      _ ≤ (2 / 1000 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left h1000 (by norm_num)
          · positivity
      _ = (2 / 38000 : ℝ) * Real.sqrt t * (38 * (Real.log t) ^ 2) := by ring
      _ ≤ (2 / 38000 : ℝ) * Real.sqrt t * (Real.log t * (Real.log t) ^ 2) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_right h38 (sq_nonneg _)
          · positivity
      _ = (2 / 38000 : ℝ) * Real.sqrt t * (Real.log t) ^ 3 := by ring
  have hmul_log : |Chebyshev.theta t - t| * Real.log t ≤
      (1 / 20 : ℝ) * Real.sqrt t * (Real.log t) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hcomb hlogt_pos.le
    have hsum : (1 / 25 : ℝ) + (2 / 1444 : ℝ) + (2 / 38000 : ℝ) ≤ (1 / 20 : ℝ) := by norm_num
    have hpos_rhs : 0 ≤ Real.sqrt t * (Real.log t) ^ 3 := by positivity
    nlinarith
  have hexp6 : Real.exp 6 ≤ (10 : ℝ) ^ (19 : ℕ) := by
    have h1 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h6]
    have hpow : (Real.exp 1) ^ 6 < (3 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (3 : ℝ) ^ 6 ≤ (10 : ℝ) ^ (19 : ℕ) by norm_num]
  have hanti : (Real.log t) ^ 3 / Real.sqrt t ≤
      (Real.log ((10 : ℝ) ^ (19 : ℕ))) ^ 3 / Real.sqrt ((10 : ℝ) ^ (19 : ℕ)) :=
    log_cube_div_sqrt_antitone hexp6 (hexp6.trans ht) ht
  have hlog19_lt : Real.log ((10 : ℝ) ^ (19 : ℕ)) < 45 := by
    rw [Real.log_pow]
    push_cast
    linarith [log_ten_lt_seven_thirds]
  have hsqrt19_gt : (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) < Real.sqrt ((10 : ℝ) ^ (19 : ℕ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hnum_ratio : (Real.log ((10 : ℝ) ^ (19 : ℕ))) ^ 3 / Real.sqrt ((10 : ℝ) ^ (19 : ℕ)) ≤
      (32e-6 : ℝ) := by
    have hnum : (Real.log ((10 : ℝ) ^ (19 : ℕ))) ^ 3 ≤ (45 : ℝ) ^ 3 := by
      exact pow_le_pow_left₀ (by linarith) hlog19_lt.le 3
    calc (Real.log ((10 : ℝ) ^ (19 : ℕ))) ^ 3 / Real.sqrt ((10 : ℝ) ^ (19 : ℕ))
        ≤ (45 : ℝ) ^ 3 / ((3 : ℝ) * (10 : ℝ) ^ (9 : ℕ)) := by
          apply div_le_div₀ (by positivity) hnum (by positivity) hsqrt19_gt.le
      _ ≤ (32e-6 : ℝ) := by norm_num
  have hratio : (Real.log t) ^ 3 / Real.sqrt t ≤ (32e-6 : ℝ) := hanti.trans hnum_ratio
  have hsqrt_cube : Real.sqrt t * (Real.log t) ^ 3 ≤ (32e-6 : ℝ) * t := by
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have h1 := (div_le_iff₀ hsqrt_pos).mp hratio
    have h2 := mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
    calc Real.sqrt t * (Real.log t) ^ 3
        ≤ Real.sqrt t * ((32e-6 : ℝ) * Real.sqrt t) := h2
      _ = (32e-6 : ℝ) * (Real.sqrt t * Real.sqrt t) := by ring
      _ = (32e-6 : ℝ) * t := by rw [hsq]
  rw [le_div_iff₀ hlogt_pos]
  calc |Chebyshev.theta t - t| * Real.log t
      ≤ (1 / 20 : ℝ) * (Real.sqrt t * (Real.log t) ^ 3) := by linarith
    _ ≤ (1 / 20 : ℝ) * ((32e-6 : ℝ) * t) :=
        mul_le_mul_of_nonneg_left hsqrt_cube (by norm_num)
    _ = (16e-7 : ℝ) * t := by ring

end Conjectures.Cuts.Taskca971468Aux

theorem Conjectures.Cuts.Taskca9714688ff12ce532bcaf58 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1);
    ∀ (x2 : ℕ), (10 : ℕ) ^ (19 : ℕ) < x2 → (19 : ℝ) * Real.log (10 : ℝ) < Real.log ↑x2 → Real.log ((19 : ℝ) * Real.log (10 : ℝ)) < Real.log (Real.log ↑x2) → Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x6 ∈ Finset.range x2 with Nat.Prime x6, (1 : ℝ) / ↑x6 := by
  dsimp only
  intro x2 hx19 hlog19 _
  have hxR : (10 : ℝ) ^ (19 : ℕ) ≤ (x2 : ℝ) := by
    exact_mod_cast hx19.le
  have hx2 : (2 : ℝ) ≤ (x2 : ℝ) := le_trans (by norm_num) hxR
  have hlog38 : (38 : ℝ) < Real.log (x2 : ℝ) := by
    linarith [Conjectures.Cuts.Taskca971468Aux.log_ten_gt_two]
  have hlog1 : (1 : ℝ) ≤ Real.log (x2 : ℝ) := by linarith
  have hlog_pos : (0 : ℝ) < Real.log (x2 : ℝ) := by linarith
  have htrans := ExplicitReciprocalTail.strict_transfer (x2 : ℝ) (16e-7 : ℝ)
    hx2 hlog1 (by norm_num) (fun t ht =>
      Conjectures.Cuts.Taskca971468Aux.theta_err_bound_of_ge_ten_pow_19 t (hxR.trans ht))
  unfold ExplicitReciprocalTail.strictSum ExplicitReciprocalTail.mertensConstant at htrans
  rw [Nat.ceil_natCast] at htrans
  have hlo := (abs_le.mp htrans).1
  have hterm2 : (3 : ℝ) * (16e-7 : ℝ) / ((2 : ℝ) * Real.log (x2 : ℝ) ^ (2 : ℕ)) ≤
      (1e-7 : ℝ) / Real.log (x2 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hlog_pos]
    have hsq : Real.log (x2 : ℝ) ^ (2 : ℕ) = Real.log (x2 : ℝ) * Real.log (x2 : ℝ) := sq _
    rw [hsq]
    nlinarith
  have hterm3 : (1 : ℝ) / (x2 : ℝ) ≤ (1e-7 : ℝ) / Real.log (x2 : ℝ) := by
    have hx_pos : (0 : ℝ) < (x2 : ℝ) := by linarith
    rw [div_le_div_iff₀ hx_pos hlog_pos]
    have hlog_le : Real.log (x2 : ℝ) ≤ 2 * Real.sqrt (x2 : ℝ) := by
      have hs : 0 < Real.sqrt (x2 : ℝ) := Real.sqrt_pos.mpr hx_pos
      have h := Real.log_le_sub_one_of_pos hs
      rw [Real.log_sqrt hx_pos.le] at h
      linarith
    have hsqrt_le : Real.sqrt (x2 : ℝ) ≤ (x2 : ℝ) / ((3 : ℝ) * (10 : ℝ) ^ (9 : ℕ)) := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ))]
      have hsq : (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ Real.sqrt (x2 : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hx_pos.le]
        linarith
      calc Real.sqrt (x2 : ℝ) * ((3 : ℝ) * (10 : ℝ) ^ (9 : ℕ))
          ≤ Real.sqrt (x2 : ℝ) * Real.sqrt (x2 : ℝ) :=
            mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
        _ = (x2 : ℝ) := Real.mul_self_sqrt hx_pos.le
    nlinarith
  have htot : (16e-7 : ℝ) / Real.log (x2 : ℝ) +
      (3 : ℝ) * (16e-7 : ℝ) / ((2 : ℝ) * Real.log (x2 : ℝ) ^ (2 : ℕ)) +
      (1 : ℝ) / (x2 : ℝ) ≤ 2964e-9 / Real.log (x2 : ℝ) := by
    have h1 : (16e-7 : ℝ) / Real.log (x2 : ℝ) + (1e-7 : ℝ) / Real.log (x2 : ℝ) +
        (1e-7 : ℝ) / Real.log (x2 : ℝ) = (18e-7 : ℝ) / Real.log (x2 : ℝ) := by ring
    have h2 : (18e-7 : ℝ) / Real.log (x2 : ℝ) ≤ 2964e-9 / Real.log (x2 : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hlog_pos.le
    linarith
  linarith
