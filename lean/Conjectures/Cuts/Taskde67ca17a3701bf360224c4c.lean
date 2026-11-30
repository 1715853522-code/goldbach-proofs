import Main
import Mathlib
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.ReflectedLowerTailDensity

open Filter Real Finset
open scoped Topology

namespace SmoothedZeroMass

private noncomputable def harmonicUpper (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - 1 / (2 * ((n : ℝ) + 1))

private theorem harmonicUpper_step {n : ℕ} (hn : 0 < n) :
    harmonicUpper (n + 1) ≤ harmonicUpper n := by
  let r : ℝ := n
  have hr : 0 < r := by
    dsimp [r]
    exact_mod_cast hn
  have hs := Real.hasSum_log_one_add_inv hr
  have h := hs.summable.sum_le_tsum (Finset.range 1) (fun k _ => by positivity)
  rw [hs.tsum_eq] at h
  have hlog : 2 / (2 * r + 1) ≤ Real.log (1 + r⁻¹) := by
    simpa [Finset.sum_range_one, div_eq_mul_inv, mul_assoc] using h
  have heq : Real.log (1 + r⁻¹) = Real.log (r + 1) - Real.log r := by
    rw [← Real.log_div (by positivity : r + 1 ≠ 0) hr.ne']
    congr 1
    field_simp
  rw [heq] at hlog
  have hb : 1 / (r + 1) + 1 / (2 * (r + 1)) - 1 / (2 * (r + 2))
      ≤ 2 / (2 * r + 1) := by
    have hp : 0 < (2 * r + 1) * (r + 1) * (r + 2) := by positivity
    refine le_of_mul_le_mul_right ?_ hp
    field_simp
    nlinarith only [hr]
  unfold harmonicUpper
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  push_cast
  change (harmonic n : ℝ) + (r + 1)⁻¹ - Real.log (r + 1) - 1 / (2 * (r + 1 + 1)) ≤
    (harmonic n : ℝ) - Real.log r - 1 / (2 * (r + 1))
  rw [show r + 1 + 1 = r + 2 by ring, ← one_div]
  linarith only [hlog, hb]

private theorem gamma_le_harmonicUpper {n : ℕ} (hn : 0 < n) :
    Real.eulerMascheroniConstant ≤ harmonicUpper n := by
  have hzero : Tendsto (fun k : ℕ => 1 / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have hcast : Tendsto (fun k : ℕ => ((k : ℝ) + 1)) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    have ht : Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 1)) atTop atTop :=
      hcast.const_mul_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop ht
  have ht : Tendsto harmonicUpper atTop (𝓝 Real.eulerMascheroniConstant) := by
    unfold harmonicUpper
    simpa only [sub_zero] using Real.tendsto_harmonic_sub_log.sub hzero
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => simp
  | succ j ih =>
      exact (harmonicUpper_step (n := n + j) (by omega)).trans (ih (by omega))

set_option maxRecDepth 8192 in
theorem gamma_le : Real.eulerMascheroniConstant ≤ 0.57722201 := by
  have hn := gamma_le_harmonicUpper (n := 256) (by norm_num)
  have hrat : harmonic 256 ≤ (612434497 : ℚ) / 100000000 := by
    rw [harmonic]
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).2 hrat
  push_cast at hr
  have hlog : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  norm_num only [harmonicUpper, Nat.cast_ofNat] at hn
  rw [hlog] at hn
  linarith only [hr, hn, Real.log_two_gt_d9]

theorem log_four_pi_ge : 2.5310239 ≤ Real.log (4 * Real.pi) := by
  let a : ℝ := 3.14159265358979323846 / 2 - 1
  have ha : 0 ≤ a := by norm_num [a]
  have hs := Real.hasSum_log_one_add ha
  have h := hs.summable.sum_le_tsum (Finset.range 4) (fun k _ => by positivity)
  rw [hs.tsum_eq] at h
  have hr : 0.4515824 ≤ Real.log (1 + a) := by
    refine le_trans ?_ h
    norm_num [a, Finset.sum_range_succ]
  have ht : Real.log (1 + a) ≤ Real.log (Real.pi / 2) := by
    apply Real.log_le_log (by positivity)
    dsimp [a]
    linarith only [Real.pi_gt_d20]
  have heq : Real.log (4 * Real.pi) = 3 * Real.log 2 + Real.log (Real.pi / 2) := by
    rw [show 4 * Real.pi = (2 : ℝ)^3 * (Real.pi / 2) by ring, Real.log_mul (by norm_num)
      (ne_of_gt (by positivity)), Real.log_pow]
    norm_num
  linarith only [heq, hr, ht, Real.log_two_gt_d9]

theorem xiConst_bound : 2 * SchoenfeldRH.xiConst ≤ 0.0462 := by
  unfold SchoenfeldRH.xiConst
  linarith only [gamma_le, log_four_pi_ge]

theorem zeroMass_bound (hRH : RiemannHypothesis) :
    (∑' ρ : {ρ : ℂ // Complex.riemannXi ρ = 0},
      (analyticOrderNatAt Complex.riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) ≤ 0.0462 := by
  rw [(SchoenfeldRH.hasSum_zero_inv_norm_sq hRH).tsum_eq]
  exact xiConst_bound

end SmoothedZeroMass

open Set MeasureTheory Real Complex

namespace SmoothedZeroLaplace

noncomputable def weight (L u : ℝ) : ℝ := (1 + u) * Real.exp (-L * u)

noncomputable def logWeight (L : ℝ) : ℝ := 1 / L + 1 / L ^ 2

private theorem weight_nonneg (L : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ weight L u := by
  unfold weight
  positivity

private theorem weight_integrable {L : ℝ} (hL : 0 < L) :
    IntegrableOn (weight L) (Ioi 0) := by
  have he := integrableOn_exp_mul_Ioi (a := -L) (neg_neg_of_pos hL) 0
  have hp := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ)) (p := (1 : ℝ))
    (b := L) (by norm_num) (by norm_num) hL
  have hfun : weight L = (fun u : ℝ => Real.exp (-L * u)) +
      (fun u : ℝ => u * Real.exp (-L * u)) := by
    funext u
    simp [weight, add_mul]
  rw [hfun]
  exact he.add (by simpa only [Real.rpow_one, neg_mul] using hp)

private theorem weight_integral {L : ℝ} (hL : 0 < L) :
    (∫ u : ℝ in Ioi 0, weight L u) = logWeight L := by
  have he := integrableOn_exp_mul_Ioi (a := -L) (neg_neg_of_pos hL) 0
  have hp := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ)) (p := (1 : ℝ))
    (b := L) (by norm_num) (by norm_num) hL
  simp only [Real.rpow_one, neg_mul] at hp
  have hpow := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hL
  norm_num [Real.Gamma_two, Real.rpow_two, neg_mul] at hpow
  simp only [weight, logWeight, add_mul, one_mul, neg_mul]
  have he' : IntegrableOn (fun u : ℝ => Real.exp (-(L * u))) (Ioi 0) := by
    simpa only [neg_mul] using he
  rw [integral_add he' hp, hpow]
  have hi := integral_exp_mul_Ioi (a := -L) (neg_neg_of_pos hL) 0
  simp only [neg_mul, mul_zero, Real.exp_zero, neg_div_neg_eq] at hi
  simp only [hi, one_div]

private theorem norm_le_norm_add_real {z : ℂ} (hz : 0 ≤ z.re) {u : ℝ} (hu : 0 ≤ u) :
    ‖z‖ ≤ ‖z + (u : ℂ)‖ := by
  have hs : ‖z‖ ^ 2 ≤ ‖z + (u : ℂ)‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
      Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith only [mul_nonneg hz hu, sq_nonneg u]
  exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg _) hs

private noncomputable def kernel (L : ℝ) (z : ℂ) (u v : ℝ) : ℂ :=
  (weight L u : ℂ) * Complex.exp (-(z + (u : ℂ)) * (v : ℂ))

private theorem kernel_integrable {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : 0 < z.re) :
    Integrable (Function.uncurry (kernel L z))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hf := (weight_integrable hL).mul_prod
    (integrableOn_exp_mul_Ioi (a := -z.re) (neg_neg_of_pos hz) 0)
  refine hf.mono' (Continuous.aestronglyMeasurable ?_) ?_
  · unfold Function.uncurry kernel weight
    fun_prop
  · apply (Measure.ae_prod_iff_ae_ae ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hule : 0 ≤ u := hu.le
      have hvle : 0 ≤ v := hv.le
      change ‖kernel L z u v‖ ≤ weight L u * Real.exp ((-z.re) * v)
      rw [kernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg L hule),
        Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg L hule)
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith only [mul_nonneg hule hvle]
    · apply measurableSet_le
      · unfold Function.uncurry kernel weight
        fun_prop
      · unfold weight
        fun_prop

private theorem kernel_sum_u {L : ℝ} (hL : 0 < L) (z : ℂ) {v : ℝ} (hv : 0 < v) :
    (∫ u : ℝ in Ioi 0, kernel L z u v) =
      (logWeight (L + v) : ℂ) * Complex.exp (-z * (v : ℂ)) := by
  have hfun : ∀ u : ℝ, kernel L z u v = (weight (L + v) u : ℂ) * Complex.exp (-z * (v : ℂ)) := by
    intro u
    simp only [kernel, weight, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_one, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hfun]
  rw [integral_mul_const, integral_complex_ofReal, weight_integral (add_pos hL hv)]

private theorem kernel_sum_v (L : ℝ) {z : ℂ} (hz : 0 < z.re) {u : ℝ} (hu : 0 < u) :
    (∫ v : ℝ in Ioi 0, kernel L z u v) = (weight L u : ℂ) / (z + (u : ℂ)) := by
  have hre : (-(z + (u : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith only [hu, hz]
  unfold kernel
  rw [integral_const_mul, integral_exp_mul_complex_Ioi hre]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  simp [div_eq_mul_inv]

theorem norm_shifted_integral_le {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : 0 < z.re) :
    ‖∫ v : ℝ in Ioi 0, (logWeight (L + v) : ℂ) * Complex.exp (-z * (v : ℂ))‖
      ≤ logWeight L / ‖z‖ := by
  have hfub := integral_integral_swap (kernel_integrable hL hz)
  have hu : (∫ u : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0, kernel L z u v) =
      ∫ u : ℝ in Ioi 0, (weight L u : ℂ) / (z + (u : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hu => kernel_sum_v L hz hu)
  have hv : (∫ v : ℝ in Ioi 0, ∫ u : ℝ in Ioi 0, kernel L z u v) =
      ∫ v : ℝ in Ioi 0, (logWeight (L + v) : ℂ) * Complex.exp (-z * (v : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hv => kernel_sum_u hL z hv)
  rw [← hv, ← hfub, hu, ← weight_integral hL, ← integral_div]
  refine norm_integral_le_of_norm_le ((weight_integrable hL).div_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_re] at hz; exact (lt_irrefl 0) hz)
  have hmono := norm_le_norm_add_real hz.le hu.le
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg L hu.le)]
  exact div_le_div_of_nonneg_left (weight_nonneg L hu.le) hzn hmono

noncomputable def zeroTerm (X : ℝ) (ρ : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi X, (((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) : ℝ) : ℂ) *
    (t : ℂ) ^ ρ / ρ

theorem exponential_change {X : ℝ} (hX : 1 < X) (ρ : ℂ) :
    zeroTerm X ρ = (Complex.exp ((ρ - 1) * (Real.log X : ℂ)) / ρ) *
      (∫ v : ℝ in Ioi 0, (logWeight (Real.log X + v) : ℂ) *
        Complex.exp (-(1 - ρ) * (v : ℂ))) := by
  let L : ℝ := Real.log X
  let F : ℝ → ℝ := fun v => Real.exp (L + v)
  let g : ℝ → ℂ := fun t => (((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) : ℝ) : ℂ) *
    (t : ℂ) ^ ρ / ρ
  have hXp := zero_lt_one.trans hX
  have hLp : 0 < L := Real.log_pos hX
  have himg : F '' Ioi 0 = Ioi X := by
    ext t
    constructor
    · rintro ⟨v, hv, rfl⟩
      change X < Real.exp (L + v)
      rw [← Real.exp_log hXp]
      exact Real.exp_lt_exp.mpr (lt_add_of_pos_right _ hv)
    · intro ht
      have htp : 0 < t := hXp.trans ht
      have h := Real.log_lt_log hXp ht
      refine ⟨Real.log t - L, sub_pos.mpr h, ?_⟩
      change Real.exp (L + (Real.log t - L)) = t
      rw [show L + (Real.log t - L) = Real.log t by ring, Real.exp_log htp]
  have hd (v : ℝ) : HasDerivAt F (F v) v := by
    simpa only [F, id_eq, mul_one] using ((hasDerivAt_id v).const_add L).exp
  have hinj : InjOn F (Ioi 0) := by
    intro a _ b _ hab
    change Real.exp (L + a) = Real.exp (L + b) at hab
    exact add_left_cancel (Real.exp_injective hab)
  change (∫ t in Ioi X, g t) = _
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun v _ => (hd v).hasDerivWithinAt) hinj, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  change 0 < v at hv
  let w : ℝ := L + v
  have hw : 0 < w := add_pos hLp hv
  have he : Real.exp w ≠ 0 := (Real.exp_pos _).ne'
  have hce : (↑(Real.exp w) : ℂ) ≠ 0 := by exact_mod_cast he
  have hker : Real.exp w * ((w + 1) / (Real.exp w ^ 2 * w ^ 2)) = logWeight w / Real.exp w := by
    unfold logWeight
    field_simp [he, hw.ne']
  change |Real.exp w| • g (Real.exp w) =
    (Complex.exp ((ρ - 1) * (L : ℂ)) / ρ) *
      ((logWeight w : ℂ) * Complex.exp (-(1 - ρ) * (v : ℂ)))
  have hcpow : (↑(Real.exp w) : ℂ) ^ ρ = Complex.exp ((w : ℂ) * ρ) := by
    rw [Complex.cpow_def_of_ne_zero hce, ← Complex.ofReal_log (Real.exp_pos w).le, Real.log_exp]
  have hcombine : (Complex.exp (w : ℂ))⁻¹ * Complex.exp ((w : ℂ) * ρ) =
      Complex.exp ((ρ - 1) * (L : ℂ)) * Complex.exp (-(1 - ρ) * (v : ℂ)) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast [w]
    ring
  rw [abs_of_pos (Real.exp_pos _), Complex.real_smul]
  simp only [g, Real.log_exp, hcpow]
  calc
    _ = Complex.ofReal (Real.exp w * ((w + 1) / (Real.exp w ^ 2 * w ^ 2))) *
        Complex.exp ((w : ℂ) * ρ) / ρ := by rw [Complex.ofReal_mul]; ring
    _ = (logWeight w : ℂ) * ((Complex.exp (w : ℂ))⁻¹ * Complex.exp ((w : ℂ) * ρ)) / ρ := by
      rw [congrArg Complex.ofReal hker, Complex.ofReal_div, Complex.ofReal_exp]
      ring
    _ = _ := by rw [hcombine]; ring

theorem norm_zeroTerm_le {X : ℝ} (hX : 1 < X) {ρ : ℂ} (hre : ρ.re < 1) :
    ‖zeroTerm X ρ‖ ≤ Real.exp ((ρ.re - 1) * Real.log X) * logWeight (Real.log X) /
      (‖ρ‖ * ‖1 - ρ‖) := by
  have hz : 0 < (1 - ρ).re := by simpa only [Complex.sub_re, Complex.one_re, sub_pos] using hre
  rw [exponential_change hX ρ, norm_mul, norm_div, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  calc
    _ ≤ (Real.exp ((ρ.re - 1) * Real.log X) / ‖ρ‖) *
        (logWeight (Real.log X) / ‖1 - ρ‖) :=
      mul_le_mul_of_nonneg_left (norm_shifted_integral_le (Real.log_pos hX) hz) (by positivity)
    _ = _ := by rw [div_mul_div_comm]

end SmoothedZeroLaplace

namespace SmoothedPsiTail

open Complex Filter Set MeasureTheory SchoenfeldRH SmoothedZeroLaplace
open Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux
open scoped Topology

private theorem xiForm : ∀ s : ℂ, s ≠ 0 → s ≠ 1 →
    riemannXi s = s * (s - 1) * completedRiemannZeta s / 2 :=
  fun _ hs0 hs1 => riemannXi_eq_mul_completedRiemannZeta hs0 hs1

private noncomputable def zeros : {ρ : ℂ // riemannXi ρ = 0} ≃ K :=
  XiZetaOrder.zeroEquiv riemannXi xiForm riemannXi_zero_re_mem

private noncomputable def invWeight (ρ : K) : ℝ :=
  (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2

private theorem invWeight_eq (ρ : {ρ : ℂ // riemannXi ρ = 0}) :
    invWeight (zeros ρ) = (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := by
  have h : ((zeros ρ : K) : ℂ) = (ρ : ℂ) := rfl
  unfold invWeight
  rw [h, XiZetaOrder.order_eq riemannXi xiForm differentiable_riemannXi (ρ : ℂ)
    (riemannXi_zero_re_mem ρ.property)]

private theorem invWeight_summable (hRH : RiemannHypothesis) : Summable invWeight := by
  apply (zeros.summable_iff (f := invWeight)).mp
  simpa only [Function.comp_def, invWeight_eq] using summable_zero_inv_norm_sq hRH

private theorem invWeight_tsum_le (hRH : RiemannHypothesis) : (∑' ρ : K, invWeight ρ) ≤ 0.0462 := by
  rw [← zeros.tsum_eq invWeight]
  simpa only [invWeight_eq] using SmoothedZeroMass.zeroMass_bound hRH

private noncomputable def envelope (X : ℝ) : ℝ := logWeight (Real.log X) / Real.sqrt X

private theorem envelope_nonneg {X : ℝ} (hX : 1 < X) : 0 ≤ envelope X := by
  have := Real.log_pos hX
  unfold envelope logWeight
  positivity

private theorem term_le (hRH : RiemannHypothesis) {X : ℝ} (hX : 1 < X) (ρ : K) :
    ‖m ρ * x1 X (ρ : ℂ)‖ ≤ envelope X * invWeight ρ := by
  have hhalf : (ρ : ℂ).re = 1 / 2 := by
    obtain ⟨s, hs⟩ := zeros.surjective ρ
    subst ρ
    exact riemannXi_zero_re_of_RH hRH s.property
  have hnormsq : ‖1 - (ρ : ℂ)‖ ^ 2 = ‖(ρ : ℂ)‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hhalf]
    ring
  have hnorm : ‖1 - (ρ : ℂ)‖ = ‖(ρ : ℂ)‖ := by
    apply le_antisymm <;> apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
    · exact norm_nonneg _
    · exact hnormsq.le
    · exact norm_nonneg _
    · exact hnormsq.ge
  have hexp : Real.exp (((ρ : ℂ).re - 1) * Real.log X) = 1 / Real.sqrt X := by
    rw [hhalf, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (zero_lt_one.trans hX)]
    rw [show (1 / 2 - 1 : ℝ) * Real.log X = -(Real.log X * (1 / 2)) by ring]
    simp only [Real.exp_neg, one_div]
  have h := norm_zeroTerm_le hX (ρ := (ρ : ℂ)) (by linarith only [hhalf])
  change ‖x1 X (ρ : ℂ)‖ ≤ _ at h
  rw [hexp, hnorm, ← pow_two] at h
  rw [norm_mul, m, Complex.norm_natCast]
  calc
    _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        (1 / Real.sqrt X * logWeight (Real.log X) / ‖(ρ : ℂ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by unfold envelope invWeight; ring

private noncomputable def zeroContribution (X : ℝ) : ℂ := ∑' ρ : K, m ρ * x1 X (ρ : ℂ)

private theorem zeroContribution_summable_norm (hRH : RiemannHypothesis) {X : ℝ} (hX : 1 < X) :
    Summable fun ρ : K => ‖m ρ * x1 X (ρ : ℂ)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_le hRH hX)
    ((invWeight_summable hRH).mul_left (envelope X))

private theorem zeroContribution_bound (hRH : RiemannHypothesis) {X : ℝ} (hX : 1 < X) :
    ‖zeroContribution X‖ ≤ 0.0462 * envelope X := by
  have hs := zeroContribution_summable_norm hRH hX
  unfold zeroContribution
  calc
    _ ≤ ∑' ρ : K, ‖m ρ * x1 X (ρ : ℂ)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' ρ : K, envelope X * invWeight ρ :=
      hs.tsum_le_tsum (term_le hRH hX) ((invWeight_summable hRH).mul_left _)
    _ = envelope X * ∑' ρ : K, invWeight ρ := tsum_mul_left
    _ ≤ _ := by
      rw [mul_comm (0.0462 : ℝ)]
      exact mul_le_mul_of_nonneg_left (invWeight_tsum_le hRH) (envelope_nonneg hX)

theorem finite_bound (hRH : RiemannHypothesis) {X Y : ℝ} (hX : (90000000000 : ℝ) ≤ X) (hXY : X ≤ Y) :
    -(∫ t in X..Y, (Chebyshev.psi t - t) * ker t) ≤
      0.0462 * (envelope X + envelope Y) + 2 / (X * Real.log X) := by
  have hXp : 1 < X := by linarith only [hX]
  have hYp := hXp.trans_le hXY
  have hsX := (zeroContribution_summable_norm hRH hXp).of_norm
  have hsY := (zeroContribution_summable_norm hRH hYp).of_norm
  have hsum : (∑' ρ : K, m ρ * (x1 X (ρ : ℂ) - x1 Y (ρ : ℂ))) =
      zeroContribution X - zeroContribution Y := by
    simp_rw [mul_sub]
    exact hsX.tsum_sub hsY
  have hRe := Complex.re_le_norm (zeroContribution X - zeroContribution Y)
  have h := main_bound hX hXY
  rw [hsum, gker] at h
  rw [show 2 * (1 / (X * Real.log X)) = 2 / (X * Real.log X) by ring] at h
  linarith only [h, hRe, norm_sub_le (zeroContribution X) (zeroContribution Y),
    zeroContribution_bound hRH hXp, zeroContribution_bound hRH hYp]

theorem log_lower {X : ℝ} (hX : (90000000000 : ℝ) ≤ X) : 25 ≤ Real.log X := by
  apply (Real.le_log_iff_exp_le (by linarith only [hX])).mpr
  calc
    Real.exp 25 = (Real.exp 1) ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.72 : ℝ) ^ 25 := pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    _ ≤ X := by norm_num at hX ⊢; linarith only [hX]

private theorem log_upper {X : ℝ} (hX : 0 < X) (hM : X ≤ 10 ^ 12) : Real.log X ≤ 28 := by
  apply (Real.log_le_iff_le_exp hX).mpr
  calc
    X ≤ 10 ^ 12 := hM
    _ ≤ (2.7 : ℝ) ^ 28 := by norm_num
    _ ≤ (Real.exp 1) ^ 28 := pow_le_pow_left₀ (by norm_num)
      (Real.exp_one_gt_d9.le.trans' (by norm_num)) _
    _ = Real.exp 28 := by rw [← Real.exp_nat_mul]; norm_num

theorem finite_normalized (hRH : RiemannHypothesis) {X : ℝ}
    (hX : (90000000000 : ℝ) ≤ X) (hM : X ≤ 10 ^ 12) :
    -(0.0481 : ℝ) ≤ Real.sqrt X * Real.log X *
      ∫ t in X..(10 : ℝ) ^ 19, (Chebyshev.psi t - t) * ker t := by
  let Y : ℝ := 10 ^ 19
  have hXY : X ≤ Y := hM.trans (by norm_num [Y])
  have hXp : 0 < X := by linarith only [hX]
  have hYp := hXp.trans_le hXY
  have hL := log_lower hX
  have hLY := log_lower (hX.trans hXY)
  have hU := log_upper hXp hM
  have hS : 300000 ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) hXp.le).mpr (by norm_num; exact hX)
  have hSU : Real.sqrt X ≤ 1000000 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num at hM ⊢; exact hM)
  have hSY : 3000000000 ≤ Real.sqrt Y := (Real.le_sqrt (by norm_num) hYp.le).mpr (by norm_num [Y])
  have R : 0 ≤ Real.sqrt X * Real.log X := by positivity
  have hEY : envelope Y ≤ (1 / 25 + 1 / 625) / 3000000000 := by
    have hly : 0 < Real.log Y := by linarith only [hLY]
    have hs : (625 : ℝ) ≤ Real.log Y ^ 2 := by nlinarith only [hLY]
    unfold envelope logWeight
    calc
      _ ≤ (1 / 25 + 1 / 625) / Real.sqrt Y := by
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLY)
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hSY
  have hxweight : Real.sqrt X * Real.log X * envelope X = 1 + 1 / Real.log X := by
    have hlp : 0 < Real.log X := by linarith only [hL]
    unfold envelope logWeight
    field_simp [(Real.sqrt_pos.mpr hXp).ne', hlp.ne']
  have hElem : Real.sqrt X * Real.log X * (2 / (X * Real.log X)) = 2 / Real.sqrt X := by
    have hlp : 0 < Real.log X := by linarith only [hL]
    field_simp [hXp.ne', hlp.ne', (Real.sqrt_pos.mpr hXp).ne']
    exact Real.sq_sqrt hXp.le
  have hXw : Real.sqrt X * Real.log X * envelope X ≤ 1 + (1 / 25 : ℝ) := by
    rw [hxweight]
    have hdiv : (1 : ℝ) / Real.log X ≤ 1 / 25 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
    linarith only [hdiv]
  have hYw : Real.sqrt X * Real.log X * envelope Y ≤
      1000000 * 28 * ((1 / 25 + 1 / 625) / 3000000000) := by
    have he0 : 0 ≤ envelope Y := envelope_nonneg (by linarith only [hX, hXY])
    gcongr
  have hew : Real.sqrt X * Real.log X * (2 / (X * Real.log X)) ≤ 2 / 300000 := by
    rw [hElem]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hS
  have hb := mul_le_mul_of_nonneg_left (finite_bound hRH hX hXY) R
  change -(0.0481 : ℝ) ≤ Real.sqrt X * Real.log X * ∫ t in X..Y, (Chebyshev.psi t - t) * ker t
  linarith only [hb, hXw, hYw, hew]

end SmoothedPsiTail

namespace SmoothedPrimePower

open Real Filter Set ArithmeticFunction MeasureTheory GoldbachMertensSource
open SmoothedPsiTail SmoothedZeroLaplace
open Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux
open scoped Topology BigOperators

private noncomputable def error (t : ℝ) : ℝ := Chebyshev.psi t - t

private theorem abel {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    E₂Λ b - E₂Λ a = error b * gker b - error a * gker a + ∫ t in a..b, error t * ker t := by
  have hcw := GoldbachMertensSum.g_continuousOn (b := b) ha
  have hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ GoldbachMertensSum.w t :=
    fun _ ht => (GoldbachMertensSum.w_hasDerivAt (ha.trans ht.1)).differentiableAt
  have hd : IntegrableOn (deriv GoldbachMertensSum.w) (Icc a b) := by
    apply (hcw.neg.congr ?_).integrableOn_Icc
    intro t ht
    exact (GoldbachMertensSum.w_hasDerivAt (ha.trans ht.1)).deriv
  have hf := sum_mul_eq_sub_sub_integral_mul vonMangoldt (show 0 ≤ a by linarith) hab hdiff hd
  rw [← intervalIntegral.integral_of_le hab] at hf
  simp_rw [← Chebyshev.psi_eq_sum_Icc] at hf
  have hi : (∫ t in a..b, deriv GoldbachMertensSum.w t * Chebyshev.psi t) =
      -(∫ t in a..b, Chebyshev.psi t * ker t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    change deriv GoldbachMertensSum.w t * Chebyshev.psi t = -(Chebyshev.psi t * ker t)
    rw [(GoldbachMertensSum.w_hasDerivAt (ha.trans ht.1)).deriv]
    change -(ker t) * Chebyshev.psi t = -(Chebyshev.psi t * ker t)
    ring
  rw [hi] at hf
  have hp : IntervalIntegrable (fun t => Chebyshev.psi t * ker t) volume a b :=
    Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn (uIcc_of_le hab ▸ hcw)
  have ht : IntervalIntegrable (fun t => t * ker t) volume a b :=
    GoldbachMertensSmooth.baseline_integrable ha hab
  have hsplit : (∫ t in a..b, error t * ker t) =
      (∫ t in a..b, Chebyshev.psi t * ker t) - ∫ t in a..b, t * ker t := by
    simp only [error, sub_mul]
    exact intervalIntegral.integral_sub hp ht
  have hsum : (∑ n ∈ Finset.Ioc 0 ⌊a⌋₊, vonMangoldt n / ((n : ℝ) * Real.log n)) +
      (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, vonMangoldt n / ((n : ℝ) * Real.log n)) =
      ∑ n ∈ Finset.Ioc 0 ⌊b⌋₊, vonMangoldt n / ((n : ℝ) * Real.log n) := by
    rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)),
      Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
  have hterm : (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, GoldbachMertensSum.w n * vonMangoldt n) =
      ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, vonMangoldt n / ((n : ℝ) * Real.log n) := by
    apply Finset.sum_congr rfl
    intro n _
    unfold GoldbachMertensSum.w
    ring
  rw [hterm] at hf
  have hbase := GoldbachMertensSmooth.baseline ha hab
  change b * gker b - a * gker a + (∫ t in a..b, t * ker t) = _ at hbase
  change _ = GoldbachMertensSum.w b * Chebyshev.psi b - GoldbachMertensSum.w a * Chebyshev.psi a -
    -(∫ t in a..b, Chebyshev.psi t * ker t) at hf
  change _ = gker b * Chebyshev.psi b - gker a * Chebyshev.psi a -
    -(∫ t in a..b, Chebyshev.psi t * ker t) at hf
  rw [hsplit]
  unfold E₂Λ error
  linear_combination hf - hsum + hbase

private theorem boundary_tendsto : Tendsto (fun t => error t * gker t) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun t : ℝ => 7 / Real.log t)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith only [ht]
    have hlog : 0 < Real.log t := Real.log_pos (by linarith only [ht])
    have hp := Chebyshev.psi_le_const_mul_self ht0.le
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    have hw : |error t| ≤ 7 * t := by
      unfold error
      apply abs_le.mpr
      constructor <;> nlinarith only [hp, mul_le_mul_of_nonneg_right h4 ht0.le,
        Chebyshev.psi_nonneg t, ht0]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ gker t by unfold gker; positivity)]
    calc
      _ ≤ 7 * t * gker t := mul_le_mul_of_nonneg_right hw (by unfold gker; positivity)
      _ = _ := by unfold gker; field_simp
  · exact tendsto_const_nhds.div_atTop Real.tendsto_log_atTop

private theorem envelope_tendsto : Tendsto envelope atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun t : ℝ => 2 / Real.sqrt t)
  · filter_upwards [eventually_ge_atTop (90000000000 : ℝ)] with t ht
    have ht0 : 1 < t := by linarith only [ht]
    have h25 := log_lower ht
    have h1 : (1 : ℝ) ≤ Real.log t := by linarith only [h25]
    have hsq : (1 : ℝ) ≤ Real.log t ^ 2 := by nlinarith only [h25]
    rw [Real.norm_eq_abs, abs_of_nonneg (envelope_nonneg ht0)]
    unfold envelope logWeight
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hA : (1 : ℝ) / Real.log t ≤ 1 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
    have hB : (1 : ℝ) / Real.log t ^ 2 ≤ 1 / 1 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
    linarith only [hA, hB]
  · exact tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop

theorem abel_upper (hRH : RiemannHypothesis) {x : ℝ} (hx : (90000000000 : ℝ) ≤ x) :
    E₂Λ x - error x * gker x ≤ 0.0462 * envelope x + 2 / (x * Real.log x) := by
  have hZ : Tendsto E₂Λ atTop (𝓝 0) := (Asymptotics.isLittleO_one_iff ℝ).mp E₂Λ.bound'
  have hlim : Tendsto (fun y => E₂Λ y - error y * gker y +
      (0.0462 * (envelope x + envelope y) + 2 / (x * Real.log x))) atTop
      (𝓝 (0.0462 * envelope x + 2 / (x * Real.log x))) := by
    have hE := (((tendsto_const_nhds (x := envelope x)).add envelope_tendsto).const_mul (0.0462 : ℝ)).add_const
      (2 / (x * Real.log x))
    simpa only [zero_sub, neg_zero, zero_add, add_zero] using (hZ.sub boundary_tendsto).add hE
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop x] with y hy
  have hi := finite_bound hRH hx hy
  change -(∫ t in x..y, error t * ker t) ≤ _ at hi
  have hf := abel (by linarith only [hx]) hy
  linarith only [hf, hi]

theorem normalized_upper (hRH : RiemannHypothesis) {x : ℝ} (hx : (90000000000 : ℝ) ≤ x) :
    Real.sqrt x * Real.log x * ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        vonMangoldt n / ((n : ℝ) * Real.log n)) - Real.log (Real.log x) - Real.eulerMascheroniConstant)
      ≤ (Chebyshev.psi x - x) / Real.sqrt x + 0.0481 := by
  have hL := log_lower hx
  have hLp : 0 < Real.log x := by linarith only [hL]
  have hxp : 0 < x := by linarith only [hx]
  have hs : 300000 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hxp.le).mpr (by norm_num; exact hx)
  have hsp := Real.sqrt_pos.mpr hxp
  have hR : 0 ≤ Real.sqrt x * Real.log x := by positivity
  have hw (c : ℝ) : Real.sqrt x * Real.log x * (c * gker x) = c / Real.sqrt x := by
    unfold gker
    calc
      _ = c * (Real.sqrt x)^2 / (x * Real.sqrt x) := by field_simp
      _ = _ := by rw [Real.sq_sqrt hxp.le]; field_simp
  have he : Real.sqrt x * Real.log x * envelope x = 1 + 1 / Real.log x := by
    unfold envelope logWeight
    field_simp [hsp.ne', hLp.ne']
  have h := abel_upper hRH hx
  change ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, vonMangoldt n / ((n : ℝ) * Real.log n)) -
      Real.log (Real.log x) - γ) - error x * gker x ≤ _ at h
  rw [γ.eq_eulerMascheroni] at h
  have hb := mul_le_mul_of_nonneg_left h hR
  simp only [mul_sub, mul_add] at hb
  rw [hw, show Real.sqrt x * Real.log x * (0.0462 * envelope x) =
      0.0462 * (Real.sqrt x * Real.log x * envelope x) by ring, he] at hb
  have hTwo : Real.sqrt x * Real.log x * (2 / (x * Real.log x)) = 2 / Real.sqrt x := by
    convert hw 2 using 2
    unfold gker
    ring
  rw [hTwo] at hb
  have hsmall : (1 : ℝ) / Real.log x ≤ 1 / 25 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have htiny : (2 : ℝ) / Real.sqrt x ≤ 2 / 300000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  unfold error at hb
  linarith only [hb, hsmall, htiny]

end SmoothedPrimePower

open Filter Real Finset
open scoped Topology

namespace SmoothedEuler

private noncomputable def corrected (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - 1 / (2 * (n : ℝ)) + 1 / (12 * (n : ℝ) ^ 2)

private theorem logarithm_lower {r : ℝ} (hr : 0 < r) :
    1 / (2 * r) + 1 / (2 * (r + 1)) - 1 / (12 * r ^ 2) + 1 / (12 * (r + 1) ^ 2)
      ≤ Real.log (r + 1) - Real.log r := by
  have hs := Real.hasSum_log_one_add_inv hr
  have hf := hs.summable.sum_le_tsum (Finset.range 2) (fun k _ => by positivity)
  rw [hs.tsum_eq] at hf
  have hlog : 2 / (2 * r + 1) + 2 / (3 * (2 * r + 1) ^ 3) ≤ Real.log (1 + r⁻¹) := by
    convert hf using 1
    norm_num [Finset.sum_range_succ]
    have h : 0 < 2 * r + 1 := by positivity
    field_simp [h.ne']
  have heq : Real.log (1 + r⁻¹) = Real.log (r + 1) - Real.log r := by
    rw [← Real.log_div (by positivity : r + 1 ≠ 0) hr.ne']
    congr 1
    field_simp
  rw [heq] at hlog
  refine le_trans ?_ hlog
  rw [← sub_nonneg]
  have h1 : 0 < r + 1 := by positivity
  have h2 : 0 < 2 * r + 1 := by positivity
  have h3 : 0 < (2 * r + 1) ^ 2 - 1 := by nlinarith only [hr, sq_nonneg r]
  have hdiff : 2 / (2 * r + 1) + 2 / (3 * (2 * r + 1) ^ 3) -
      (1 / (2 * r) + 1 / (2 * (r + 1)) - 1 / (12 * r ^ 2) + 1 / (12 * (r + 1) ^ 2)) =
      2 * ((2 * r + 1) ^ 2 + 1) / (3 * (2 * r + 1) ^ 3 * ((2 * r + 1) ^ 2 - 1) ^ 2) := by
    field_simp [hr.ne', h1.ne', h2.ne', h3.ne']
    ring
  rw [hdiff]
  positivity

private theorem corrected_step {n : ℕ} (hn : 0 < n) : corrected (n + 1) ≤ corrected n := by
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  have h := logarithm_lower hr
  unfold corrected
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  push_cast
  have h1 : ((n : ℝ) + 1)⁻¹ = 2 * (1 / (2 * ((n : ℝ) + 1))) := by
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  rw [h1]
  linarith only [h]

private theorem gamma_le_corrected {n : ℕ} (hn : 0 < n) :
    Real.eulerMascheroniConstant ≤ corrected n := by
  have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hcast.const_mul_atTop (by norm_num))
  have h2 : Tendsto (fun k : ℕ => 1 / (12 * (k : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hsq := (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hcast
    exact tendsto_const_nhds.div_atTop (hsq.const_mul_atTop (by norm_num))
  have ht : Tendsto corrected atTop (𝓝 Real.eulerMascheroniConstant) := by
    unfold corrected
    simpa only [sub_zero, add_zero] using (Real.tendsto_harmonic_sub_log.sub h1).add h2
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => simp
  | succ j ih => exact (corrected_step (n := n + j) (by omega)).trans (ih (by omega))

theorem log_two_lower : 0.6931471805599 ≤ Real.log 2 := by
  have hs := Real.hasSum_log_one_add (a := 1) (by norm_num)
  have h := hs.summable.sum_le_tsum (Finset.range 13) (fun i _ => by positivity)
  rw [hs.tsum_eq] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

set_option maxRecDepth 8192 in
theorem gamma_upper : Real.eulerMascheroniConstant ≤ 0.57721566492 := by
  have hn := gamma_le_corrected (n := 256) (by norm_num)
  have hrat : harmonic 256 ≤ (6124344962817281 : ℚ) / 1000000000000000 := by
    rw [harmonic]
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).2 hrat
  push_cast at hr
  have hlog : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  norm_num only [corrected, Nat.cast_ofNat] at hn
  rw [hlog] at hn
  linarith only [hn, hr, log_two_lower]

end SmoothedEuler

open Finset ArithmeticFunction
open scoped BigOperators

namespace PrimePowerPrefix

private noncomputable def term (n p i : ℕ) : ℝ :=
  if p ^ (i + 1) ≤ n then 1 / (((i + 1 : ℕ) : ℝ) * (p : ℝ) ^ (i + 1)) else 0

theorem prime_set (n : ℕ) : (Finset.Ioc 0 n).filter Nat.Prime = Nat.primesLE n := by
  ext p
  simp only [mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩

private theorem square_sum (n : ℕ) :
    (∑ p ∈ Nat.primesLE n, term n p 1) = ∑ p ∈ Nat.primesLE n.sqrt, (1 : ℝ) / (2 * (p : ℝ)^2) := by
  have hfilter : (Nat.primesLE n).filter (fun p => p ^ 2 ≤ n) = Nat.primesLE n.sqrt := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, ← Nat.le_sqrt']
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (Nat.sqrt_le_self n), h.2⟩, h.1⟩⟩
  rw [← hfilter, sum_filter]
  apply sum_congr rfl
  intro p hp
  norm_num [term]

private theorem range_split (n cap p : ℕ) (hp : p ∈ Nat.primesLE n) :
    (∑ i ∈ range (cap + 2), term n p i) = (1 : ℝ) / p + term n p 1 +
      ∑ i ∈ range cap, if p ^ (i + 3) ≤ n then (1 : ℝ) / (((i + 3 : ℕ) : ℝ) * (p : ℝ) ^ (i + 3)) else 0 := by
  have h0 : term n p 0 = (1 : ℝ) / p := by
    simp [term, Nat.le_of_mem_primesLE hp]
  have hr : (∑ i ∈ range cap, term n p (i + 1 + 1)) =
      ∑ i ∈ range cap, if p ^ (i + 3) ≤ n then (1 : ℝ) / (((i + 3 : ℕ) : ℝ) * (p : ℝ) ^ (i + 3)) else 0 := by
    apply sum_congr rfl
    intro i _
    rfl
  rw [sum_range_succ', sum_range_succ', h0]
  rw [hr]
  ring

private theorem full_term (p i : ℕ) (hp : p.Prime) :
    vonMangoldt (p ^ (i + 1)) / (((p ^ (i + 1) : ℕ) : ℝ) * Real.log ((p ^ (i + 1) : ℕ) : ℝ)) =
      (1 : ℝ) / (((i + 1 : ℕ) : ℝ) * (p : ℝ) ^ (i + 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hl := Real.log_pos hp1
  rw [vonMangoldt_apply_pow (Nat.succ_ne_zero i), vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
  push_cast
  field_simp [hp0.ne', hi.ne', hl.ne']

private theorem range_bound (n cap : ℕ) :
    (∑ p ∈ Nat.primesLE n, ∑ i ∈ range cap, term n p i) ≤
      ∑ d ∈ Finset.Ioc 0 n, vonMangoldt d / ((d : ℝ) * Real.log d) := by
  classical
  let box := (Nat.primesLE n).product (range cap)
  let good := box.filter (fun a : ℕ × ℕ => a.1 ^ (a.2 + 1) ≤ n)
  let power := fun a : ℕ × ℕ => a.1 ^ (a.2 + 1)
  let f := fun d : ℕ => vonMangoldt d / ((d : ℝ) * Real.log d)
  have hp (a : ℕ × ℕ) (ha : a ∈ good) : a.1.Prime :=
    Nat.prime_of_mem_primesLE (mem_product.mp (mem_filter.mp ha).1).1
  have hinj : Set.InjOn power (↑good : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    change a ∈ good at ha
    change b ∈ good at hb
    let p : Nat.Primes := ⟨a.1, hp a ha⟩
    let q : Nat.Primes := ⟨b.1, hp b hb⟩
    have heq : Nat.Primes.prodNatEquiv (p, a.2) = Nat.Primes.prodNatEquiv (q, b.2) := by
      apply Subtype.ext
      exact (Nat.Primes.coe_prodNatEquiv_apply p a.2).trans
        (hab.trans (Nat.Primes.coe_prodNatEquiv_apply q b.2).symm)
    have h := Nat.Primes.prodNatEquiv.injective heq
    exact Prod.ext (congrArg (fun a : Nat.Primes × ℕ => a.1.val) h)
      (congrArg (fun a : Nat.Primes × ℕ => a.2) h)
  have hsub : good.image power ⊆ Finset.Ioc 0 n := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
    exact Finset.mem_Ioc.mpr ⟨pow_pos (hp a ha).pos _, (mem_filter.mp ha).2⟩
  calc
    _ = ∑ a ∈ box, term n a.1 a.2 :=
      (sum_product (Nat.primesLE n) (range cap) (fun a : ℕ × ℕ => term n a.1 a.2)).symm
    _ = ∑ a ∈ good, f (power a) := by
      dsimp only [good]
      rw [sum_filter]
      apply sum_congr rfl
      intro a ha
      have hprime := Nat.prime_of_mem_primesLE (mem_product.mp ha).1
      simp only [term, power, f, ← full_term a.1 a.2 hprime]
    _ = ∑ d ∈ good.image power, f d := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun d hd _ => by
      have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
      unfold f
      exact div_nonneg vonMangoldt_nonneg (by positivity))

theorem truncated_le (n cap : ℕ) :
    (∑ p ∈ Nat.primesLE n, (1 : ℝ) / p) +
      ((∑ p ∈ Nat.primesLE n.sqrt, (1 : ℝ) / (2 * (p : ℝ) ^ 2)) +
        ∑ p ∈ Nat.primesLE n, ∑ i ∈ range cap, if p ^ (i + 3) ≤ n then
          (1 : ℝ) / (((i + 3 : ℕ) : ℝ) * (p : ℝ) ^ (i + 3)) else 0) ≤
      ∑ d ∈ Finset.Ioc 0 n, vonMangoldt d / ((d : ℝ) * Real.log d) := by
  have h := range_bound n (cap + 2)
  have heq := sum_congr (s₁ := Nat.primesLE n) rfl (range_split n cap)
  rw [sum_add_distrib, sum_add_distrib, square_sum] at heq
  rw [heq] at h
  simpa only [add_assoc] using h

end PrimePowerPrefix

namespace SmoothedTruncatedPrefix

open Finset
open scoped BigOperators

theorem upper (hRH : RiemannHypothesis) (cap : ℕ) {y : ℝ} (hy : 90000000000 ≤ y) :
    Real.sqrt y * Real.log y *
      ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / p) +
        ((∑ p ∈ Nat.primesLE (Nat.sqrt ⌊y⌋₊), (1 : ℝ) / (2 * (p : ℝ) ^ 2)) +
          ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ i ∈ range cap, if p ^ (i + 3) ≤ ⌊y⌋₊ then
            (1 : ℝ) / (((i + 3 : ℕ) : ℝ) * (p : ℝ) ^ (i + 3)) else 0) -
        Real.log (Real.log y) - 0.57721566492)
      ≤ (Chebyshev.psi y - y) / Real.sqrt y + 0.0481 := by
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by linarith only [hy])
  refine le_trans ?_ (SmoothedPrimePower.normalized_upper hRH hy)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) hlog)
  linarith only [PrimePowerPrefix.truncated_le ⌊y⌋₊ cap, SmoothedEuler.gamma_upper]

end SmoothedTruncatedPrefix

open Finset

theorem Conjectures.Cuts.Taskde67ca17a3701bf360224c4c :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.filter Nat.Prime (Finset.Ioc (0 : ℕ) x1); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ x1 x2.sqrt, (1 : ℝ) / ((2 : ℝ) * ↑x3 ^ (2 : ℕ)) + ∑ x3 ∈ x1 x2, ∑ x4 ∈ Finset.range (38 : ℕ), if x3 ^ (x4 + (3 : ℕ)) ≤ x2 then (1 : ℝ) / (↑(x4 + (3 : ℕ)) * ↑x3 ^ (x4 + (3 : ℕ))) else (0 : ℝ); ∀ (x3 : ℝ), (90000000000 : ℝ) ≤ x3 → x3 ≤ (10 : ℝ) ^ (12 : ℕ) → √x3 * Real.log x3 * (∑ x6 ∈ ⌊x3⌋₊.primesLE, (1 : ℝ) / ↑x6 + x2 ⌊x3⌋₊ - Real.log (Real.log x3) - 0.57721566492) ≤ (Chebyshev.psi x3 - x3) / √x3 + 49e-3 := by
  dsimp only
  intro y hy _
  simp_rw [PrimePowerPrefix.prime_set]
  exact (SmoothedTruncatedPrefix.upper riemannHypothesis 38 hy).trans (by linarith)
