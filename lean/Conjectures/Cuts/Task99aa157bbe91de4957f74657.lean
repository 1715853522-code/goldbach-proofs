import Main
import Mathlib
import Conjectures.Cuts.Taska94d632967570e9e5d4aeac8
import Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75
import Conjectures.Cuts.Task37c554ff148b52930367d702
import Conjectures.Cuts.Task205278aa2a17617033c3bd76
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Refute381823bab84c203ff962aeb2
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.MertensSmallRangeCert

namespace Task99aa157bWork

section EulerConst
open Filter Real Finset
open scoped Topology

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

private theorem log_two_lower : 0.6931471805599 ≤ Real.log 2 := by
  have hs := Real.hasSum_log_one_add (a := 1) (by norm_num)
  have h := hs.summable.sum_le_tsum (Finset.range 13) (fun i _ => by positivity)
  rw [hs.tsum_eq] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private def harmChunk (a len : ℕ) : ℚ :=
  ∑ i ∈ Finset.range len, ((a + i + 1 : ℕ) : ℚ)⁻¹

private theorem harmonic_add_chunk (a b : ℕ) :
    harmonic (a + b) = harmonic a + harmChunk a b := by
  simp only [harmonic, harmChunk, Finset.sum_range_add]

private theorem harmonic_256_eq :
    harmonic 256 =
      harmChunk 0 32 + harmChunk 32 32 + harmChunk 64 32 + harmChunk 96 32 +
      harmChunk 128 32 + harmChunk 160 32 + harmChunk 192 32 + harmChunk 224 32 := by
  have h0 : harmonic 0 = 0 := by simp [harmonic]
  have h1 := harmonic_add_chunk 0 32
  have h2 := harmonic_add_chunk 32 32
  have h3 := harmonic_add_chunk 64 32
  have h4 := harmonic_add_chunk 96 32
  have h5 := harmonic_add_chunk 128 32
  have h6 := harmonic_add_chunk 160 32
  have h7 := harmonic_add_chunk 192 32
  have h8 := harmonic_add_chunk 224 32
  norm_num only at h1 h2 h3 h4 h5 h6 h7 h8
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem harmonic_256_le :
    harmonic 256 ≤ (6124344962817281 : ℚ) / 1000000000000000 := by
  rw [harmonic_256_eq]
  decide +kernel

private theorem gamma_upper : Real.eulerMascheroniConstant ≤ 0.57721566492 := by
  have hn := gamma_le_corrected (n := 256) (by norm_num)
  have hr := (Rat.cast_le (K := ℝ)).2 harmonic_256_le
  push_cast at hr
  have hlog : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  norm_num only [corrected, Nat.cast_ofNat] at hn
  rw [hlog] at hn
  linarith only [hn, hr, log_two_lower]

private theorem log_four_pi_ge : 2.5310239 ≤ Real.log (4 * Real.pi) := by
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

private theorem xiConst_bound : 2 * SchoenfeldRH.xiConst ≤ 0.0462 := by
  unfold SchoenfeldRH.xiConst
  linarith only [gamma_upper, log_four_pi_ge]

private theorem zeroMass_bound (hRH : RiemannHypothesis) :
    (∑' ρ : {ρ : ℂ // Complex.riemannXi ρ = 0},
      (analyticOrderNatAt Complex.riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) ≤ 0.0462 := by
  rw [(SchoenfeldRH.hasSum_zero_inv_norm_sq hRH).tsum_eq]
  exact xiConst_bound

end EulerConst

section SmoothedPsi1e8
open Set MeasureTheory Real Complex Filter ArithmeticFunction
open Mertens SchoenfeldRH
open Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux
open scoped Topology BigOperators

private noncomputable abbrev mker : ℝ → ℝ := Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker

private noncomputable def lapWeight (L u : ℝ) : ℝ := (1 + u) * Real.exp (-L * u)
private noncomputable def logWeight (L : ℝ) : ℝ := 1 / L + 1 / L ^ 2

private theorem lapWeight_nonneg (L : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ lapWeight L u := by
  unfold lapWeight; positivity

private theorem lapWeight_integrable {L : ℝ} (hL : 0 < L) :
    IntegrableOn (lapWeight L) (Ioi 0) := by
  have he := integrableOn_exp_mul_Ioi (a := -L) (neg_neg_of_pos hL) 0
  have hp := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ)) (p := (1 : ℝ))
    (b := L) (by norm_num) (by norm_num) hL
  have hfun : lapWeight L = (fun u : ℝ => Real.exp (-L * u)) +
      (fun u : ℝ => u * Real.exp (-L * u)) := by
    funext u; simp [lapWeight, add_mul]
  rw [hfun]
  exact he.add (by simpa only [Real.rpow_one, neg_mul] using hp)

private theorem lapWeight_integral {L : ℝ} (hL : 0 < L) :
    (∫ u : ℝ in Ioi 0, lapWeight L u) = logWeight L := by
  have he := integrableOn_exp_mul_Ioi (a := -L) (neg_neg_of_pos hL) 0
  have hp := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ)) (p := (1 : ℝ))
    (b := L) (by norm_num) (by norm_num) hL
  simp only [Real.rpow_one, neg_mul] at hp
  have hpow := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hL
  norm_num [Real.Gamma_two, Real.rpow_two, neg_mul] at hpow
  simp only [lapWeight, logWeight, add_mul, one_mul, neg_mul]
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

private noncomputable def lapKernel (L : ℝ) (z : ℂ) (u v : ℝ) : ℂ :=
  (lapWeight L u : ℂ) * Complex.exp (-(z + (u : ℂ)) * (v : ℂ))

private theorem lapKernel_integrable {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : 0 < z.re) :
    Integrable (Function.uncurry (lapKernel L z))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hf := (lapWeight_integrable hL).mul_prod
    (integrableOn_exp_mul_Ioi (a := -z.re) (neg_neg_of_pos hz) 0)
  refine hf.mono' (Continuous.aestronglyMeasurable ?_) ?_
  · unfold Function.uncurry lapKernel lapWeight; fun_prop
  · apply (Measure.ae_prod_iff_ae_ae ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hule : 0 ≤ u := hu.le
      have hvle : 0 ≤ v := hv.le
      change ‖lapKernel L z u v‖ ≤ lapWeight L u * Real.exp ((-z.re) * v)
      rw [lapKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (lapWeight_nonneg L hule),
        Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (lapWeight_nonneg L hule)
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith only [mul_nonneg hule hvle]
    · apply measurableSet_le
      · unfold Function.uncurry lapKernel lapWeight; fun_prop
      · unfold lapWeight; fun_prop

private theorem lapKernel_sum_u {L : ℝ} (hL : 0 < L) (z : ℂ) {v : ℝ} (hv : 0 < v) :
    (∫ u : ℝ in Ioi 0, lapKernel L z u v) =
      (logWeight (L + v) : ℂ) * Complex.exp (-z * (v : ℂ)) := by
  have hfun : ∀ u : ℝ, lapKernel L z u v = (lapWeight (L + v) u : ℂ) * Complex.exp (-z * (v : ℂ)) := by
    intro u
    simp only [lapKernel, lapWeight, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_one, mul_assoc, ← Complex.exp_add]
    congr 2; ring
  simp_rw [hfun]
  rw [integral_mul_const, integral_complex_ofReal, lapWeight_integral (add_pos hL hv)]

private theorem lapKernel_sum_v (L : ℝ) {z : ℂ} (hz : 0 < z.re) {u : ℝ} (hu : 0 < u) :
    (∫ v : ℝ in Ioi 0, lapKernel L z u v) = (lapWeight L u : ℂ) / (z + (u : ℂ)) := by
  have hre : (-(z + (u : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]; linarith only [hu, hz]
  unfold lapKernel
  rw [integral_const_mul, integral_exp_mul_complex_Ioi hre]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  simp [div_eq_mul_inv]

private theorem norm_shifted_integral_le {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : 0 < z.re) :
    ‖∫ v : ℝ in Ioi 0, (logWeight (L + v) : ℂ) * Complex.exp (-z * (v : ℂ))‖
      ≤ logWeight L / ‖z‖ := by
  have hfub := integral_integral_swap (lapKernel_integrable hL hz)
  have hu : (∫ u : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0, lapKernel L z u v) =
      ∫ u : ℝ in Ioi 0, (lapWeight L u : ℂ) / (z + (u : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hu => lapKernel_sum_v L hz hu)
  have hv : (∫ v : ℝ in Ioi 0, ∫ u : ℝ in Ioi 0, lapKernel L z u v) =
      ∫ v : ℝ in Ioi 0, (logWeight (L + v) : ℂ) * Complex.exp (-z * (v : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hv => lapKernel_sum_u hL z hv)
  rw [← hv, ← hfub, hu, ← lapWeight_integral hL, ← integral_div]
  refine norm_integral_le_of_norm_le ((lapWeight_integrable hL).div_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_re] at hz; exact (lt_irrefl 0) hz)
  have hmono := norm_le_norm_add_real hz.le hu.le
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (lapWeight_nonneg L hu.le)]
  exact div_le_div_of_nonneg_left (lapWeight_nonneg L hu.le) hzn hmono

private noncomputable def zeroTerm (X : ℝ) (ρ : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi X, (((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) : ℝ) : ℂ) *
    (t : ℂ) ^ ρ / ρ

private theorem exponential_change {X : ℝ} (hX : 1 < X) (ρ : ℂ) :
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
    unfold logWeight; field_simp [he, hw.ne']
  change |Real.exp w| • g (Real.exp w) =
    (Complex.exp ((ρ - 1) * (L : ℂ)) / ρ) *
      ((logWeight w : ℂ) * Complex.exp (-(1 - ρ) * (v : ℂ)))
  have hcpow : (↑(Real.exp w) : ℂ) ^ ρ = Complex.exp ((w : ℂ) * ρ) := by
    rw [Complex.cpow_def_of_ne_zero hce, ← Complex.ofReal_log (Real.exp_pos w).le, Real.log_exp]
  have hcombine : (Complex.exp (w : ℂ))⁻¹ * Complex.exp ((w : ℂ) * ρ) =
      Complex.exp ((ρ - 1) * (L : ℂ)) * Complex.exp (-(1 - ρ) * (v : ℂ)) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast [w]; ring
  rw [abs_of_pos (Real.exp_pos _), Complex.real_smul]
  simp only [g, Real.log_exp, hcpow]
  calc
    _ = Complex.ofReal (Real.exp w * ((w + 1) / (Real.exp w ^ 2 * w ^ 2))) *
        Complex.exp ((w : ℂ) * ρ) / ρ := by rw [Complex.ofReal_mul]; ring
    _ = (logWeight w : ℂ) * ((Complex.exp (w : ℂ))⁻¹ * Complex.exp ((w : ℂ) * ρ)) / ρ := by
      rw [congrArg Complex.ofReal hker, Complex.ofReal_div, Complex.ofReal_exp]; ring
    _ = _ := by rw [hcombine]; ring

private theorem norm_zeroTerm_le {X : ℝ} (hX : 1 < X) {ρ : ℂ} (hre : ρ.re < 1) :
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
  simpa only [invWeight_eq] using zeroMass_bound hRH

private noncomputable def envelope (X : ℝ) : ℝ := logWeight (Real.log X) / Real.sqrt X

private theorem envelope_nonneg {X : ℝ} (hX : 1 < X) : 0 ≤ envelope X := by
  have := Real.log_pos hX; unfold envelope logWeight; positivity

private theorem term_le (hRH : RiemannHypothesis) {X : ℝ} (hX : 1 < X) (ρ : K) :
    ‖m ρ * x1 X (ρ : ℂ)‖ ≤ envelope X * invWeight ρ := by
  have hhalf : (ρ : ℂ).re = 1 / 2 := by
    obtain ⟨s, hs⟩ := zeros.surjective ρ
    subst ρ
    exact riemannXi_zero_re_of_RH hRH s.property
  have hnormsq : ‖1 - (ρ : ℂ)‖ ^ 2 = ‖(ρ : ℂ)‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hhalf]; ring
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

private theorem endpoint_bound_80 {X Y : ℝ} (hX : (80 : ℝ) ≤ X) (hXY : X ≤ Y) :
    Real.log (2 * Real.pi) * (gker X - gker Y) + 2 * mker X ≤ 2 * gker X := by
  have hlog19 : Real.log (2 * Real.pi) ≤ 1.9 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have h1 := Real.sum_le_exp_of_nonneg (x := (1.9 : ℝ)) (by norm_num) 6
    have h2 : (6.3 : ℝ) ≤ ∑ i ∈ Finset.range 6, (1.9 : ℝ) ^ i / ((Nat.factorial i : ℕ) : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [Real.pi_lt_d2]
  have hlog0 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hX1 : 1 < X := by linarith
  have hY1 : 1 < Y := by linarith
  have hgX : 0 ≤ gker X := by
    unfold gker
    exact div_nonneg zero_le_one (mul_pos (by linarith) (Real.log_pos hX1)).le
  have hgY : 0 ≤ gker Y := by
    unfold gker
    exact div_nonneg zero_le_one (mul_pos (by linarith) (Real.log_pos hY1)).le
  have hker : 2 * mker X ≤ (1 / 20) * gker X := by
    have hL1 : 1 ≤ Real.log X := log_ge_one (by linarith)
    have hLpos : 0 < Real.log X := by linarith
    have hXpos : 0 < X := by linarith
    have hkey : 40 * (Real.log X + 1) ≤ X * Real.log X := by
      have hA : 40 * (Real.log X + 1) ≤ 80 * Real.log X := by linarith
      have hB : 80 * Real.log X ≤ X * Real.log X :=
        mul_le_mul_of_nonneg_right hX (by linarith)
      linarith
    have h1 : 0 < X ^ (2 : ℕ) * Real.log X ^ (2 : ℕ) :=
      mul_pos (pow_pos hXpos 2) (pow_pos hLpos 2)
    have h2 : 0 < 20 * (X * Real.log X) := by positivity
    have hXL : 0 ≤ X * Real.log X := (mul_pos hXpos hLpos).le
    have hrw1 : 2 * mker X = (2 * (Real.log X + 1)) / (X ^ (2 : ℕ) * Real.log X ^ (2 : ℕ)) := by
      unfold mker Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker; ring
    have hrw2 : (1 / 20 : ℝ) * gker X = 1 / (20 * (X * Real.log X)) := by
      unfold gker; ring
    rw [hrw1, hrw2, div_le_div_iff₀ h1 h2]
    calc 2 * (Real.log X + 1) * (20 * (X * Real.log X))
        = 40 * (Real.log X + 1) * (X * Real.log X) := by ring
      _ ≤ (X * Real.log X) * (X * Real.log X) := mul_le_mul_of_nonneg_right hkey hXL
      _ = 1 * (X ^ (2 : ℕ) * Real.log X ^ (2 : ℕ)) := by ring
  have hmain : Real.log (2 * Real.pi) * (gker X - gker Y) ≤ 1.9 * gker X := by
    have hsub : gker X - gker Y ≤ gker X := by linarith
    calc Real.log (2 * Real.pi) * (gker X - gker Y)
        ≤ Real.log (2 * Real.pi) * gker X := mul_le_mul_of_nonneg_left hsub hlog0
      _ ≤ 1.9 * gker X := mul_le_mul_of_nonneg_right hlog19 hgX
  linarith

private theorem main_bound_80 {X Y : ℝ} (hX : (80 : ℝ) ≤ X) (hXY : X ≤ Y) :
    -∫ t in X..Y, (Chebyshev.psi t - t) * mker t ≤
      (∑' z : K, m z * (x1 X (z : ℂ) - x1 Y (z : ℂ))).re + 2 * gker X := by
  have h1 := main_real (by linarith : (3 : ℝ) ≤ X) hXY
  have h2 := endpoint_bound_80 hX hXY
  change -∫ t in X..Y, (Chebyshev.psi t - t) * mker t ≤ _ at h1
  linarith

private theorem finite_bound_80 (hRH : RiemannHypothesis) {X Y : ℝ} (hX : (80 : ℝ) ≤ X) (hXY : X ≤ Y) :
    -(∫ t in X..Y, (Chebyshev.psi t - t) * mker t) ≤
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
  have h := main_bound_80 hX hXY
  rw [hsum, gker] at h
  rw [show 2 * (1 / (X * Real.log X)) = 2 / (X * Real.log X) by ring] at h
  linarith only [h, hRe, norm_sub_le (zeroContribution X) (zeroContribution Y),
    zeroContribution_bound hRH hXp, zeroContribution_bound hRH hYp]

private noncomputable def psiErr (t : ℝ) : ℝ := Chebyshev.psi t - t

private theorem abel_identity {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    E₂Λ b - E₂Λ a = psiErr b * gker b - psiErr a * gker a + ∫ t in a..b, psiErr t * mker t := by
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
      -(∫ t in a..b, Chebyshev.psi t * mker t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    change deriv GoldbachMertensSum.w t * Chebyshev.psi t = -(Chebyshev.psi t * mker t)
    rw [(GoldbachMertensSum.w_hasDerivAt (ha.trans ht.1)).deriv]
    change -(mker t) * Chebyshev.psi t = -(Chebyshev.psi t * mker t)
    ring
  rw [hi] at hf
  have hp : IntervalIntegrable (fun t => Chebyshev.psi t * mker t) volume a b :=
    Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn (uIcc_of_le hab ▸ hcw)
  have ht : IntervalIntegrable (fun t => t * mker t) volume a b :=
    GoldbachMertensSmooth.baseline_integrable ha hab
  have hsplit : (∫ t in a..b, psiErr t * mker t) =
      (∫ t in a..b, Chebyshev.psi t * mker t) - ∫ t in a..b, t * mker t := by
    simp only [psiErr, sub_mul]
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
    unfold GoldbachMertensSum.w; ring
  rw [hterm] at hf
  have hbase := GoldbachMertensSmooth.baseline ha hab
  change b * gker b - a * gker a + (∫ t in a..b, t * mker t) = _ at hbase
  change _ = GoldbachMertensSum.w b * Chebyshev.psi b - GoldbachMertensSum.w a * Chebyshev.psi a -
    -(∫ t in a..b, Chebyshev.psi t * mker t) at hf
  change _ = gker b * Chebyshev.psi b - gker a * Chebyshev.psi a -
    -(∫ t in a..b, Chebyshev.psi t * mker t) at hf
  rw [hsplit]
  unfold E₂Λ psiErr
  linear_combination hf - hsum + hbase

private theorem boundary_tendsto : Tendsto (fun t => psiErr t * gker t) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun t : ℝ => 7 / Real.log t)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith only [ht]
    have hlog : 0 < Real.log t := Real.log_pos (by linarith only [ht])
    have hp := Chebyshev.psi_le_const_mul_self ht0.le
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    have hw : |psiErr t| ≤ 7 * t := by
      unfold psiErr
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
  · filter_upwards [eventually_ge_atTop (10 : ℝ)] with t ht
    have ht0 : 1 < t := by linarith only [ht]
    have h1 : (1 : ℝ) ≤ Real.log t := log_ge_one (by linarith only [ht])
    have hsq : (1 : ℝ) ≤ Real.log t ^ 2 := by nlinarith only [h1]
    rw [Real.norm_eq_abs, abs_of_nonneg (envelope_nonneg ht0)]
    unfold envelope logWeight
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hA : (1 : ℝ) / Real.log t ≤ 1 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
    have hB : (1 : ℝ) / Real.log t ^ 2 ≤ 1 / 1 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
    linarith only [hA, hB]
  · exact tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop

private theorem abel_upper_80 (hRH : RiemannHypothesis) {x : ℝ} (hx : (80 : ℝ) ≤ x) :
    E₂Λ x - psiErr x * gker x ≤ 0.0462 * envelope x + 2 / (x * Real.log x) := by
  have hZ : Tendsto E₂Λ atTop (𝓝 0) := (Asymptotics.isLittleO_one_iff ℝ).mp E₂Λ.bound'
  have hlim : Tendsto (fun y => E₂Λ y - psiErr y * gker y +
      (0.0462 * (envelope x + envelope y) + 2 / (x * Real.log x))) atTop
      (𝓝 (0.0462 * envelope x + 2 / (x * Real.log x))) := by
    have hE := (((tendsto_const_nhds (x := envelope x)).add envelope_tendsto).const_mul (0.0462 : ℝ)).add_const
      (2 / (x * Real.log x))
    simpa only [zero_sub, neg_zero, zero_add, add_zero] using (hZ.sub boundary_tendsto).add hE
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop x] with y hy
  have hi := finite_bound_80 hRH hx hy
  change -(∫ t in x..y, psiErr t * mker t) ≤ _ at hi
  have hf := abel_identity (by linarith only [hx]) hy
  linarith only [hf, hi]

private theorem normalized_upper_of (hRH : RiemannHypothesis) {x L S c : ℝ}
    (hx : (80 : ℝ) ≤ x) (hLpos : 0 < L) (hL : L ≤ Real.log x)
    (hSpos : 0 < S) (hS : S ≤ Real.sqrt x) (hc : 0.0462 * (1 + 1 / L) + 2 / S ≤ c) :
    Real.sqrt x * Real.log x * ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        vonMangoldt n / ((n : ℝ) * Real.log n)) - Real.log (Real.log x) - Real.eulerMascheroniConstant)
      ≤ (Chebyshev.psi x - x) / Real.sqrt x + c := by
  have hLp : 0 < Real.log x := hLpos.trans_le hL
  have hxp : 0 < x := by linarith only [hx]
  have hsp := Real.sqrt_pos.mpr hxp
  have hR : 0 ≤ Real.sqrt x * Real.log x := by positivity
  have hw (a : ℝ) : Real.sqrt x * Real.log x * (a * gker x) = a / Real.sqrt x := by
    unfold gker
    calc
      _ = a * (Real.sqrt x)^2 / (x * Real.sqrt x) := by field_simp
      _ = _ := by rw [Real.sq_sqrt hxp.le]; field_simp
  have he : Real.sqrt x * Real.log x * envelope x = 1 + 1 / Real.log x := by
    unfold envelope logWeight
    field_simp [hsp.ne', hLp.ne']
  have h := abel_upper_80 hRH hx
  change ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, vonMangoldt n / ((n : ℝ) * Real.log n)) -
      Real.log (Real.log x) - γ) - psiErr x * gker x ≤ _ at h
  rw [γ.eq_eulerMascheroni] at h
  have hb := mul_le_mul_of_nonneg_left h hR
  simp only [mul_sub, mul_add] at hb
  rw [hw, show Real.sqrt x * Real.log x * (0.0462 * envelope x) =
      0.0462 * (Real.sqrt x * Real.log x * envelope x) by ring, he] at hb
  have hTwo : Real.sqrt x * Real.log x * (2 / (x * Real.log x)) = 2 / Real.sqrt x := by
    convert hw 2 using 2; unfold gker; ring
  rw [hTwo] at hb
  have hsmall : (1 : ℝ) / Real.log x ≤ 1 / L := div_le_div_of_nonneg_left (by norm_num) hLpos hL
  have htiny : (2 : ℝ) / Real.sqrt x ≤ 2 / S := div_le_div_of_nonneg_left (by norm_num) hSpos hS
  unfold psiErr at hb
  linarith only [hb, hsmall, htiny, hc]

private noncomputable def ppTerm (n p i : ℕ) : ℝ :=
  if p ^ (i + 1) ≤ n then 1 / (((i + 1 : ℕ) : ℝ) * (p : ℝ) ^ (i + 1)) else 0

private theorem prime_set_eq (n : ℕ) : (Finset.Ioc 0 n).filter Nat.Prime = Nat.primesLE n := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩

private theorem square_sum_eq (n : ℕ) :
    (∑ p ∈ Nat.primesLE n, ppTerm n p 1) = ∑ p ∈ Nat.primesLE n.sqrt, (1 : ℝ) / (2 * (p : ℝ)^2) := by
  have hfilter : (Nat.primesLE n).filter (fun p => p ^ 2 ≤ n) = Nat.primesLE n.sqrt := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, ← Nat.le_sqrt']
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (Nat.sqrt_le_self n), h.2⟩, h.1⟩⟩
  rw [← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  norm_num [ppTerm]

private theorem range_split_eq (n cap p : ℕ) (hp : p ∈ Nat.primesLE n) :
    (∑ i ∈ Finset.range (cap + 2), ppTerm n p i) = (1 : ℝ) / p + ppTerm n p 1 +
      ∑ i ∈ Finset.range cap, if p ^ (i + 3) ≤ n then (1 : ℝ) / (((i + 3 : ℕ) : ℝ) * (p : ℝ) ^ (i + 3)) else 0 := by
  have h0 : ppTerm n p 0 = (1 : ℝ) / p := by
    simp [ppTerm, Nat.le_of_mem_primesLE hp]
  have hr : (∑ i ∈ Finset.range cap, ppTerm n p (i + 1 + 1)) =
      ∑ i ∈ Finset.range cap, if p ^ (i + 3) ≤ n then (1 : ℝ) / (((i + 3 : ℕ) : ℝ) * (p : ℝ) ^ (i + 3)) else 0 := by
    apply Finset.sum_congr rfl; intro i _; rfl
  rw [Finset.sum_range_succ', Finset.sum_range_succ', h0, hr]; ring

private theorem full_term_eq (p i : ℕ) (hp : p.Prime) :
    vonMangoldt (p ^ (i + 1)) / (((p ^ (i + 1) : ℕ) : ℝ) * Real.log ((p ^ (i + 1) : ℕ) : ℝ)) =
      (1 : ℝ) / (((i + 1 : ℕ) : ℝ) * (p : ℝ) ^ (i + 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hl := Real.log_pos hp1
  rw [vonMangoldt_apply_pow (Nat.succ_ne_zero i), vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
  push_cast
  field_simp [hp0.ne', hi.ne', hl.ne']

private theorem range_bound_le (n cap : ℕ) :
    (∑ p ∈ Nat.primesLE n, ∑ i ∈ Finset.range cap, ppTerm n p i) ≤
      ∑ d ∈ Finset.Ioc 0 n, vonMangoldt d / ((d : ℝ) * Real.log d) := by
  classical
  let box := (Nat.primesLE n).product (Finset.range cap)
  let good := box.filter (fun a : ℕ × ℕ => a.1 ^ (a.2 + 1) ≤ n)
  let power := fun a : ℕ × ℕ => a.1 ^ (a.2 + 1)
  let f := fun d : ℕ => vonMangoldt d / ((d : ℝ) * Real.log d)
  have hp (a : ℕ × ℕ) (ha : a ∈ good) : a.1.Prime :=
    Nat.prime_of_mem_primesLE (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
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
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_Ioc.mpr ⟨pow_pos (hp a ha).pos _, (Finset.mem_filter.mp ha).2⟩
  calc
    _ = ∑ a ∈ box, ppTerm n a.1 a.2 :=
      (Finset.sum_product (Nat.primesLE n) (Finset.range cap) (fun a : ℕ × ℕ => ppTerm n a.1 a.2)).symm
    _ = ∑ a ∈ good, f (power a) := by
      dsimp only [good]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      have hprime := Nat.prime_of_mem_primesLE (Finset.mem_product.mp ha).1
      simp only [ppTerm, power, f, ← full_term_eq a.1 a.2 hprime]
    _ = ∑ d ∈ good.image power, f d := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by
      have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
      unfold f
      exact div_nonneg vonMangoldt_nonneg (by positivity))

private theorem truncated_le (n cap : ℕ) :
    (∑ p ∈ Nat.primesLE n, (1 : ℝ) / p) +
      ((∑ p ∈ Nat.primesLE n.sqrt, (1 : ℝ) / (2 * (p : ℝ) ^ 2)) +
        ∑ p ∈ Nat.primesLE n, ∑ i ∈ Finset.range cap, if p ^ (i + 3) ≤ n then
          (1 : ℝ) / (((i + 3 : ℕ) : ℝ) * (p : ℝ) ^ (i + 3)) else 0) ≤
      ∑ d ∈ Finset.Ioc 0 n, vonMangoldt d / ((d : ℝ) * Real.log d) := by
  have h := range_bound_le n (cap + 2)
  have heq := Finset.sum_congr (s₁ := Nat.primesLE n) rfl (range_split_eq n cap)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, square_sum_eq] at heq
  rw [heq] at h
  simpa only [add_assoc] using h

private theorem log_ge_18 {t : ℝ} (ht : 100000000 ≤ t) : 18 ≤ Real.log t := by
  have hp : 0 < t := by linarith
  apply (Real.le_log_iff_exp_le hp).mpr
  calc
    Real.exp (18 : ℝ) = (Real.exp 1) ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.72 : ℝ) ^ 18 := pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    _ ≤ t := by norm_num at ht ⊢; linarith only [ht]

private theorem log_ge_20 {t : ℝ} (ht : 500000000 ≤ t) : 20 ≤ Real.log t := by
  have hp : 0 < t := by linarith
  apply (Real.le_log_iff_exp_le hp).mpr
  calc
    Real.exp (20 : ℝ) = (Real.exp 1) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.72 : ℝ) ^ 20 := pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    _ ≤ t := by norm_num at ht ⊢; linarith only [ht]

private theorem log_ge_24 {t : ℝ} (ht : 50000000000 ≤ t) : 24 ≤ Real.log t := by
  have hp : 0 < t := by linarith
  apply (Real.le_log_iff_exp_le hp).mpr
  calc
    Real.exp (24 : ℝ) = (Real.exp 1) ^ 24 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.72 : ℝ) ^ 24 := pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    _ ≤ t := by norm_num at ht ⊢; linarith only [ht]

private theorem log_le_25 {t : ℝ} (ht : t ≤ 50000000000) (hp : 0 < t) : Real.log t ≤ 25 := by
  apply (Real.log_le_iff_le_exp hp).mpr
  calc
    t ≤ 50000000000 := ht
    _ ≤ (2.7 : ℝ) ^ 25 := by norm_num
    _ ≤ (Real.exp 1) ^ 25 := pow_le_pow_left₀ (by norm_num)
        (Real.exp_one_gt_d9.le.trans' (by norm_num)) _
    _ = Real.exp (25 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num

private theorem log_le_26 {t : ℝ} (ht : t ≤ 100000000000) (hp : 0 < t) : Real.log t ≤ 26 := by
  apply (Real.log_le_iff_le_exp hp).mpr
  calc
    t ≤ 100000000000 := ht
    _ ≤ (2.7 : ℝ) ^ 26 := by norm_num
    _ ≤ (Real.exp 1) ^ 26 := pow_le_pow_left₀ (by norm_num)
        (Real.exp_one_gt_d9.le.trans' (by norm_num)) _
    _ = Real.exp (26 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num

private def primesSet (z : ℕ) : Finset ℕ := (Finset.Ioc 0 z).filter Nat.Prime

private noncomputable def higher (n : ℕ) : ℝ :=
  (∑ p ∈ primesSet n.sqrt, (1 : ℝ) / (2 * (p : ℝ) ^ 2)) +
  ∑ p ∈ primesSet n, ∑ i ∈ Finset.range 38,
    if p ^ (i + 3) ≤ n then (1 : ℝ) / (((i + 3 : ℕ) : ℝ) * (p : ℝ) ^ (i + 3)) else 0

private theorem smoothed_upper_1e8 (hRH : RiemannHypothesis) {y : ℝ} (hy : 100000000 ≤ y) :
    Real.sqrt y * Real.log y *
      ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / p) + higher ⌊y⌋₊ -
        Real.log (Real.log y) - 0.57721566492)
      ≤ (Chebyshev.psi y - y) / Real.sqrt y + 0.049 := by
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by linarith only [hy])
  have hs : 10000 ≤ Real.sqrt y := (Real.le_sqrt (by norm_num) (by linarith only [hy])).mpr (by linarith only [hy])
  have hc0 : (0.0462 : ℝ) * (1 + 1 / 18) + 2 / 10000 ≤ 0.049 := by norm_num
  have hup := normalized_upper_of hRH (by linarith only [hy]) (by norm_num : (0 : ℝ) < 18)
    (log_ge_18 hy) (by norm_num : (0 : ℝ) < 10000) hs hc0
  refine le_trans ?_ hup
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) hlog)
  have htr := truncated_le ⌊y⌋₊ 38
  have hhi : higher ⌊y⌋₊ =
      (∑ p ∈ Nat.primesLE (Nat.sqrt ⌊y⌋₊), (1 : ℝ) / (2 * (p : ℝ) ^ 2)) +
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ i ∈ Finset.range 38,
        if p ^ (i + 3) ≤ ⌊y⌋₊ then (1 : ℝ) / (((i + 3 : ℕ) : ℝ) * (p : ℝ) ^ (i + 3)) else 0 := by
    unfold higher primesSet
    simp_rw [prime_set_eq]
  rw [hhi]
  linarith only [htr, gamma_upper]

private theorem smoothed_upper_5e10 (hRH : RiemannHypothesis) {y : ℝ} (hy : 50000000000 ≤ y) :
    Real.sqrt y * Real.log y *
      ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / p) + higher ⌊y⌋₊ -
        Real.log (Real.log y) - 0.57721566492)
      ≤ (Chebyshev.psi y - y) / Real.sqrt y + 0.0482 := by
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by linarith only [hy])
  have hs : 223600 ≤ Real.sqrt y :=
    (Real.le_sqrt (by norm_num) (by linarith only [hy])).mpr (by norm_num; linarith only [hy])
  have hc0 : (0.0462 : ℝ) * (1 + 1 / 24) + 2 / 223600 ≤ 0.0482 := by norm_num
  have hup := normalized_upper_of hRH (by linarith only [hy]) (by norm_num : (0 : ℝ) < 24)
    (log_ge_24 hy) (by norm_num : (0 : ℝ) < 223600) hs hc0
  refine le_trans ?_ hup
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) hlog)
  have htr := truncated_le ⌊y⌋₊ 38
  have hhi : higher ⌊y⌋₊ =
      (∑ p ∈ Nat.primesLE (Nat.sqrt ⌊y⌋₊), (1 : ℝ) / (2 * (p : ℝ) ^ 2)) +
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ i ∈ Finset.range 38,
        if p ^ (i + 3) ≤ ⌊y⌋₊ then (1 : ℝ) / (((i + 3 : ℕ) : ℝ) * (p : ℝ) ^ (i + 3)) else 0 := by
    unfold higher primesSet
    simp_rw [prime_set_eq]
  rw [hhi]
  linarith only [htr, gamma_upper]

end SmoothedPsi1e8

section HigherPowerCert
open Finset Real SmallRangeInputs.MertensFiniteCorrection

private def upperLog (u v : ℕ) : ℕ :=
  let k := Nat.log 2 (u / v)
  k * roundedUp 2 1 + roundedUp u (v * 2 ^ k)

private theorem upperLog_ge (u v : ℕ) (hv : 0 < v) (huv : v ≤ u) :
    Real.log ((u : ℝ) / v) ≤ (upperLog u v : ℝ) / scale := by
  let k := Nat.log 2 (u / v)
  have hq : 0 < u / v := (Nat.le_div_iff_mul_le hv).mpr (by simpa using huv)
  have hlow : v * 2 ^ k ≤ u := by
    simpa [mul_comm] using (Nat.le_div_iff_mul_le hv).mp (Nat.pow_log_le_self 2 hq.ne')
  have hhigh : u ≤ 2 * (v * 2 ^ k) := by
    have h := (Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u / v))
    simpa [k, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h.le
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have huR : (0 : ℝ) < u := by exact_mod_cast (hv.trans_le huv)
  have hfac : (u : ℝ) / v = (2 : ℝ) ^ k * ((u : ℝ) / ((v * 2 ^ k : ℕ) : ℝ)) := by
    push_cast; field_simp
  rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hi0 := log_le_roundedUp 2 1 (by decide) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at hi0
  have hi := log_le_roundedUp u (v * 2 ^ k) (by positivity) hlow hhigh
  change _ ≤ (((k * roundedUp 2 1 + roundedUp u (v * 2 ^ k) : ℕ) : ℝ)) / _
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hi ⊢
  apply (add_le_add (mul_le_mul_of_nonneg_left hi0 (Nat.cast_nonneg (α := ℝ) k)) hi).trans
  exact le_of_eq (by ring)

private def Q : ℕ := 2000 * scale
private def massUnits : ℕ := 63143690424000000
private def prim557 : ℕ := 1435626364184616525344593631006921385120806701387686527815553074299489808109929181482606325443788648158680773797406646719784966780615352007682001766090079288486500932652961265112128822061531207476892899033822509910792951470110

private def checkDvdRange (a len : ℕ) : Bool :=
  (List.range len).all fun i =>
    let q := a + i
    !SmallRangeInputs.GoldbachGridPrimes.fastPrime q || Nat.mod prim557 q == 0

private theorem dvd_0 : checkDvdRange 0 112 = true := by decide +kernel
private theorem dvd_1 : checkDvdRange 112 112 = true := by decide +kernel
private theorem dvd_2 : checkDvdRange 224 112 = true := by decide +kernel
private theorem dvd_3 : checkDvdRange 336 112 = true := by decide +kernel
private theorem dvd_4 : checkDvdRange 448 112 = true := by decide +kernel

private theorem dvd_of_checkRange {a len q : ℕ} (h : checkDvdRange a len = true)
    (hlo : a ≤ q) (hhi : q < a + len) (hfp : SmallRangeInputs.GoldbachGridPrimes.fastPrime q = true) :
    q ∣ prim557 := by
  have hmem : q - a ∈ List.range len := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp h (q - a) hmem
  have hqeq : a + (q - a) = q := by omega
  simp only [hqeq, hfp, Bool.not_true, Bool.false_or, beq_iff_eq] at hall
  exact Nat.dvd_of_mod_eq_zero hall

private theorem dvd_prim557 {q : ℕ} (hq : q.Prime) (h559 : q ≤ 559) : q ∣ prim557 := by
  have hfp : SmallRangeInputs.GoldbachGridPrimes.fastPrime q = true :=
    (SmallRangeInputs.GoldbachGridPrimes.fastPrime_spec (by omega)).mpr hq
  by_cases h0 : q < 112
  · exact dvd_of_checkRange dvd_0 (by omega) h0 hfp
  by_cases h1 : q < 224
  · exact dvd_of_checkRange dvd_1 (by omega) h1 hfp
  by_cases h2 : q < 336
  · exact dvd_of_checkRange dvd_2 (by omega) h2 hfp
  by_cases h3 : q < 448
  · exact dvd_of_checkRange dvd_3 (by omega) h3 hfp
  exact dvd_of_checkRange dvd_4 (by omega) (by omega) hfp

private def testP (p : ℕ) : Bool :=
  if p ≤ 563 then SmallRangeInputs.GoldbachGridPrimes.fastPrime p
  else decide (Nat.Coprime p prim557)

private theorem prime_of_testP {p : ℕ} (hp : p ≤ 312500) (checked : testP p = true) : p.Prime := by
  unfold testP at checked
  split at checked
  next h => exact (SmallRangeInputs.GoldbachGridPrimes.fastPrime_spec (by omega)).mp checked
  next h =>
    have hc : Nat.Coprime p prim557 := of_decide_eq_true checked
    by_contra hn
    have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hn
    have hd : p.minFac ≤ 559 := by
      by_contra! hg
      have hsq := Nat.pow_le_pow_left (show 560 ≤ p.minFac by omega) 2
      omega
    have hprime := Nat.minFac_prime (show p ≠ 1 by omega)
    have hdiv := Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_prim557 hprime hd)
    change p.gcd prim557 = 1 at hc
    rw [hc] at hdiv
    exact hprime.not_dvd_one hdiv

private def sqWeight (p : ℕ) : ℕ := Q / (2 * p ^ 2)
private def cubeWeight (p : ℕ) : ℕ := Q / (3 * p ^ 3)
private def powWeight (m p : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 38, if p ^ (i + 3) ≤ m then Q / ((i + 3) * p ^ (i + 3)) else 0
private def squares (z : ℕ) : ℕ := ∑ p ∈ primesSet z, sqWeight p
private def band (a b : ℕ) : Finset ℕ := (Finset.Ioc a b).filter Nat.Prime
private def cubes (h : ℕ) : ℕ := ∑ p ∈ band 563 h, cubeWeight p

private def unpack : ℕ → ℕ → ℕ → List ℕ
  | _, 0, _ => []
  | a, n + 1, v =>
      let b := a + 1 + Nat.mod v 256
      b :: unpack b n (v / 256)

private theorem unpack_above (a n v : ℕ) : ∀ p ∈ unpack a n v, a < p := by
  induction n generalizing a v with
  | zero => simp [unpack]
  | succ n ih =>
    intro p hp
    rw [unpack, List.mem_cons] at hp
    rcases hp with rfl | ht
    · omega
    · have := ih _ _ p ht; omega

private theorem unpack_nodup (a n v : ℕ) : (unpack a n v).Nodup := by
  induction n generalizing a v with
  | zero => simp [unpack]
  | succ n ih =>
    rw [unpack, List.nodup_cons]
    refine ⟨fun h => ?_, ih ..⟩
    exact (lt_irrefl _) (unpack_above _ _ _ _ h)

private def checks (b : ℕ) (ps : List ℕ) : Bool :=
  ps.all fun p => decide (p ≤ b) && testP p

private theorem lower_band {a b n v : ℕ} (hb : b ≤ 312500) (f : ℕ → ℕ)
    (h : checks b (unpack a n v) = true) :
    ((unpack a n v).map f).sum ≤ ∑ p ∈ band a b, f p := by
  have sub : (unpack a n v).toFinset ⊆ band a b := by
    intro p hp
    have hm := List.mem_toFinset.mp hp
    have hc := List.all_eq_true.mp h p hm
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp hc
    have hpb := of_decide_eq_true hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨unpack_above a n v p hm, hpb⟩,
      prime_of_testP (hpb.trans hb) ht⟩
  rw [← List.sum_toFinset f (unpack_nodup a n v)]
  exact Finset.sum_le_sum_of_subset sub

private theorem sum_split (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∑ p ∈ primesSet b, f p) = (∑ p ∈ primesSet a, f p) + ∑ p ∈ band a b, f p := by
  have hset : primesSet b = primesSet a ∪ band a b := by
    ext p
    simp only [primesSet, band, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]
    constructor
    · rintro ⟨⟨h0, hb⟩, hp⟩
      by_cases h : p ≤ a
      · exact Or.inl ⟨⟨h0, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hb⟩, hp⟩
    · rintro (⟨⟨h0, h⟩, hp⟩ | ⟨⟨h0, h⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have dis : Disjoint (primesSet a) (band a b) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    omega
  rw [hset, Finset.sum_union dis]

private theorem band_split (f : ℕ → ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ p ∈ band a c, f p) = (∑ p ∈ band a b, f p) + ∑ p ∈ band b c, f p := by
  have hset : band a c = band a b ∪ band b c := by
    ext p
    simp only [band, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]
    constructor
    · rintro ⟨⟨ha, hc⟩, hp⟩
      by_cases h : p ≤ b
      · exact Or.inl ⟨⟨ha, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hc⟩, hp⟩
    · rintro (⟨⟨ha, hb⟩, hp⟩ | ⟨⟨hb, hc⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have dis : Disjoint (band a b) (band b c) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    omega
  rw [hset, Finset.sum_union dis]

private theorem sq_step {a b n v old inc : ℕ} (hh : a ≤ b) (hb : b ≤ 312500)
    (start : old ≤ squares a) (tested : checks b (unpack a n v) = true)
    (eval : ((unpack a n v).map sqWeight).sum = inc) : old + inc ≤ squares b := by
  unfold squares at *
  rw [sum_split sqWeight hh, ← eval]
  exact Nat.add_le_add start (lower_band hb _ tested)

private theorem cube_step {a b n v old inc : ℕ} (h563 : 563 ≤ a) (hh : a ≤ b) (hb : b ≤ 312500)
    (start : old ≤ cubes a) (tested : checks b (unpack a n v) = true)
    (eval : ((unpack a n v).map cubeWeight).sum = inc) : old + inc ≤ cubes b := by
  unfold cubes at *
  rw [band_split cubeWeight h563 hh, ← eval]
  exact Nat.add_le_add start (lower_band hb _ tested)

private theorem rounded_Q (d : ℕ) (hp : 0 < d) : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) / d :=
  (le_div_iff₀ (by exact_mod_cast hp)).mpr (by exact_mod_cast Nat.div_mul_le_self Q d)

private theorem cubeWeight_le_powWeight {m p : ℕ} (hp3 : p ^ 3 ≤ m) :
    cubeWeight p ≤ powWeight m p := by
  unfold powWeight cubeWeight
  have hmem : (0 : ℕ) ∈ Finset.range 38 := by decide
  have hle := Finset.single_le_sum (f := fun i => if p ^ (i + 3) ≤ m then Q / ((i + 3) * p ^ (i + 3)) else 0)
    (fun _ _ => Nat.zero_le _) hmem
  simpa only [zero_add, hp3, ite_true] using hle

private theorem mass_bound_split {n z m h s c1 c2 : ℕ}
    (hz : z ≤ n.sqrt) (hm : m ≤ n) (h563 : 563 ≤ h) (hhn : h ≤ n)
    (hh3 : h = 563 ∨ h ^ 3 ≤ m)
    (sq : s ≤ squares z) (sp : c1 ≤ ∑ p ∈ primesSet 563, powWeight m p) (cb : c2 ≤ cubes h) :
    ((s + (c1 + c2) : ℕ) : ℝ) ≤ (Q : ℝ) * higher n := by
  have inc {a b : ℕ} (ha : a ≤ b) : primesSet a ⊆ primesSet b := by
    intro p hp
    obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hp).1, (Finset.mem_Ioc.mp hp).2.trans ha⟩, hv⟩
  have hs : (s : ℝ) ≤ (Q : ℝ) * (∑ p ∈ primesSet n.sqrt, (1 : ℝ) / (2 * (p : ℝ) ^ 2)) := by
    apply (show (s : ℝ) ≤ (squares z : ℝ) by exact_mod_cast sq).trans
    unfold squares
    rw [Nat.cast_sum, Finset.mul_sum]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (inc hz) (fun _ _ _ => by positivity))
    apply Finset.sum_le_sum
    intro p hp
    have hpos := (Finset.mem_filter.mp hp).2.pos
    have h' := rounded_Q (2 * p ^ 2) (by positivity)
    simpa [sqWeight, div_eq_mul_inv] using h'
  have hcb_le : cubes h ≤ ∑ p ∈ band 563 h, powWeight m p := by
    rcases hh3 with rfl | hh3
    · have hempty : band 563 563 = ∅ := by
        ext p; simp only [band, Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      simp [cubes, hempty]
    · unfold cubes
      apply Finset.sum_le_sum
      intro p hp
      have hph : p ≤ h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      have hp3 : p ^ 3 ≤ m := (Nat.pow_le_pow_left hph 3).trans hh3
      exact cubeWeight_le_powWeight hp3
  have hc_nat : c1 + c2 ≤ ∑ p ∈ primesSet h, powWeight m p := by
    rw [sum_split (powWeight m) h563]
    exact Nat.add_le_add sp (cb.trans hcb_le)
  have hc : ((c1 + c2 : ℕ) : ℝ) ≤ (Q : ℝ) *
      (∑ p ∈ primesSet n, ∑ i ∈ Finset.range 38,
        if p ^ (i + 3) ≤ n then (1 : ℝ) / (((i + 3 : ℕ) : ℝ) * (p : ℝ) ^ (i + 3)) else 0) := by
    apply (show ((c1 + c2 : ℕ) : ℝ) ≤ ((∑ p ∈ primesSet h, powWeight m p : ℕ) : ℝ) by exact_mod_cast hc_nat).trans
    rw [Nat.cast_sum, Finset.mul_sum]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (inc hhn) (fun p _ _ => by
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro i _; split <;> positivity))
    apply Finset.sum_le_sum
    intro p hp
    unfold powWeight
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hpos := (Finset.mem_filter.mp hp).2.pos
    by_cases hpow : p ^ (i + 3) ≤ m
    · have hpow' := hpow.trans hm
      simp only [hpow, hpow', ite_true]
      have h' := rounded_Q ((i + 3) * p ^ (i + 3)) (Nat.mul_pos (by omega) (Nat.pow_pos hpos))
      simpa [div_eq_mul_inv] using h'
    · simp only [hpow, ite_false, Nat.cast_zero]
      split <;> positivity
  rw [Nat.cast_add, higher, mul_add]
  exact add_le_add hs hc

private noncomputable def hError (y : ℝ) : ℝ :=
  Real.sqrt y * Real.log y * (0.31571845212 - higher ⌊y⌋₊)

private def cover (t a b : ℕ) : Prop :=
  ∀ y : ℝ, 0 ≤ y → (a : ℝ) ≤ Real.sqrt y → Real.sqrt y ≤ (b : ℝ) → hError y ≤ (t : ℝ) / 10000

private theorem cover_join {t a b c : ℕ} (lo : cover t a b) (hi : cover t b c) : cover t a c := by
  intro y hy ha hc
  by_cases hb : Real.sqrt y ≤ (b : ℝ)
  · exact lo y hy ha hb
  · exact hi y hy (le_of_not_ge hb) hc

private theorem cover_mono {t1 t2 a b : ℕ} (ht : t1 ≤ t2) (h : cover t1 a b) : cover t2 a b := by
  intro y hy ha hb
  refine (h y hy ha hb).trans ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast ht) (by norm_num)

private theorem block_cover {a b s c1 c2 h m t : ℕ}
    (ha : 10000 ≤ a) (hab : a ≤ b)
    (sq : s ≤ squares a) (sp : c1 ≤ ∑ p ∈ primesSet 563, powWeight m p) (cb : c2 ≤ cubes h)
    (hm : m ≤ a ^ 2) (h563 : 563 ≤ h) (hhn : h ≤ a ^ 2) (hh3 : h = 563 ∨ h ^ 3 ≤ m)
    (units : s + (c1 + c2) ≤ massUnits)
    (check : (massUnits - (s + (c1 + c2))) * (2 * b) * upperLog b 1 * 10000 ≤ t * Q * scale) :
    cover t a b := by
  intro y hy left right
  have haR : (10000 : ℝ) ≤ a := by exact_mod_cast ha
  have hr : 0 < Real.sqrt y := by linarith
  have hsq : a ^ 2 ≤ ⌊y⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) left 2).trans_eq (Real.sq_sqrt hy)
  have hp := mass_bound_split (Nat.le_sqrt'.mpr hsq) (hm.trans hsq) h563 (hhn.trans hsq) hh3 sq sp cb
  have hQ : (Q : ℝ) = 200000000000000000 := by norm_num [Q, scale]
  have hSc : (scale : ℝ) = 100000000000000 := by norm_num [scale]
  have hG : (massUnits : ℝ) = 63143690424000000 := by norm_num [massUnits]
  have hx : (Q : ℝ) * (0.31571845212 - higher ⌊y⌋₊) ≤ ((massUnits - (s + (c1 + c2)) : ℕ) : ℝ) := by
    rw [Nat.cast_sub units, hQ, hG]
    rw [hQ] at hp
    linarith only [hp]
  have hi := upperLog_ge b 1 (by decide) (by omega)
  norm_num only [Nat.cast_one, div_one] at hi
  have logy : Real.log y = 2 * Real.log (Real.sqrt y) := by
    calc
      Real.log y = Real.log ((Real.sqrt y) ^ 2) := congrArg Real.log (Real.sq_sqrt hy).symm
      _ = _ := by rw [Real.log_pow]; norm_num
  have hl : 0 ≤ Real.log y := by
    rw [logy]
    have h' : 1 ≤ Real.sqrt y := by linarith
    exact mul_nonneg (by norm_num) (Real.log_nonneg h')
  have hlog : Real.log y ≤ 2 * ((upperLog b 1 : ℝ) / scale) := by
    rw [logy]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_log hr right).trans hi) (by norm_num)
  have hR : Real.sqrt y * Real.log y ≤ (b : ℝ) * (2 * ((upperLog b 1 : ℝ) / scale)) :=
    mul_le_mul right hlog hl (by positivity)
  have hq : (0 : ℝ) < Q := by rw [hQ]; norm_num
  have hrem : 0.31571845212 - higher ⌊y⌋₊ ≤ ((massUnits - (s + (c1 + c2)) : ℕ) : ℝ) / Q :=
    (le_div_iff₀ hq).mpr (by simpa only [mul_comm] using hx)
  unfold hError
  apply (mul_le_mul_of_nonneg_left hrem (mul_nonneg hr.le hl)).trans
  apply (mul_le_mul_of_nonneg_right hR (by positivity)).trans
  have hnum : ((massUnits - (s + (c1 + c2)) : ℕ) : ℝ) * (2 * (b : ℝ)) * (upperLog b 1 : ℝ) * 10000 ≤
      (t : ℝ) * (Q : ℝ) * scale := by
    exact_mod_cast check
  rw [hQ, hSc] at hnum ⊢
  have hrew : (b : ℝ) * (2 * ((upperLog b 1 : ℝ) / 100000000000000)) *
      (((massUnits - (s + (c1 + c2)) : ℕ) : ℝ) / 200000000000000000) =
      (((massUnits - (s + (c1 + c2)) : ℕ) : ℝ) * (2 * (b : ℝ)) * (upperLog b 1 : ℝ) * 10000) /
        (200000000000000000 * 100000000000000 * 10000) := by ring
  rw [hrew]
  linarith only [hnum]

private theorem advance_step {a b n v s inc c1 c2 h m t : ℕ}
    (ha : 10000 ≤ a) (hab : a ≤ b) (hb : b ≤ 312500)
    (hs : s ≤ squares a)
    (tested : checks b (unpack a n v) = true)
    (eval : ((unpack a n v).map sqWeight).sum = inc)
    (sp : c1 ≤ ∑ p ∈ primesSet 563, powWeight m p) (cb : c2 ≤ cubes h)
    (hm : m ≤ a ^ 2) (h563 : 563 ≤ h) (hhn : h ≤ a ^ 2) (hh3 : h = 563 ∨ h ^ 3 ≤ m)
    (units : s + (c1 + c2) ≤ massUnits)
    (check : (massUnits - (s + (c1 + c2))) * (2 * b) * upperLog b 1 * 10000 ≤ t * Q * scale) :
    (s + inc ≤ squares b) ∧ cover t a b :=
  ⟨sq_step hab hb hs tested eval, block_cover ha hab hs sp cb hm h563 hhn hh3 units check⟩

private def list563 : List ℕ := unpack 0 103 0x5090511010b05030703070b0301030705030501090109070307050305050705030109050d0301030d09010305010505050901050301030b0b0103010901050503050501090105030d030103010307050305010305010505030103050105030103010301010001
private theorem ok563 : checks 563 list563 = true := by decide +kernel
private theorem sp_of_eval {m c1 : ℕ} (h : (list563.map (powWeight m)).sum = c1) :
    c1 ≤ ∑ p ∈ primesSet 563, powWeight m p := by
  rw [← h]
  have hb := lower_band (a := 0) (b := 563) (n := 103) (v := 0x5090511010b05030703070b0301030705030501090109070307050305050705030109050d0301030d09010305010505050901050301030b0b0103010901050503050501090105030d030103010307050305010305010505030103050105030103010301010001) (by decide) (powWeight m) ok563
  have heq : band 0 563 = primesSet 563 := rfl
  rwa [heq] at hb

-- Initial prime squares up to 10000
private theorem sp_0 : 45206858274705318 ≤ squares 733 :=
  @sq_step 0 733 130 0x5070907090705030b0105050301090b010305050105050905010505090511010b05030703070b0301030705030501090109070307050305050705030109050d0301030d09010305010505050901050301030b0b0103010901050503050501090105030d030103010307050305010305010505030103050105030103010301010001 0 45206858274705318 (by decide) (by decide) (by simp [squares, primesSet]) (by decide +kernel) (by decide +kernel)
private theorem sp_1 : 45217616598214900 ≤ squares 1657 :=
  @sq_step 733 1657 130 0x1309050105030105030d030703070503050b070b0b0503010301090b05010307050301030d09110705052105010b030103050105030111090b05010505030b070505090709011505050705050301031105010901090501090105030b05070505030d05050307090703130301030d0301030d0901030109010b090d03070305070305 45206858274705318 10758323509582 (by decide) (by decide) sp_0 (by decide +kernel) (by decide +kernel)
private theorem sp_2 : 45220534005448124 ≤ squares 2687 :=
  @sq_step 1657 2687 130 0x30505070301090d0b03070f010b1505010503070911190305070b05030d05050b0503050103050d050305010515010b0305050703010f0703010f07050317110709010305010f010b090103010b05090d090109050703010305070515010f011105050b0901030103050d0f070b090b010305110505050709010b09010317010305 45217616598214900 2917407233224 (by decide) (by decide) sp_1 (by decide +kernel) (by decide +kernel)
private theorem sp_3 : 45221834240838224 ≤ squares 3727 :=
  @sq_step 2687 3727 130 0x7090703050d03010b0f0505070503050d0901090b0109050105030109050b071501030103070f13050f010f0109010b030b010503050505011b0b01030115070307050b03050b0103190f01091305030b050b07030d030709011b010505030d0b0907050509071103050705030d0f010305010b090d030709010905010307050301 45220534005448124 1300235390100 (by decide) (by decide) sp_2 (by decide +kernel) (by decide +kernel)
private theorem sp_4 : 45222555393306150 ≤ squares 4831 :=
  @sq_step 3727 4831 130 0xd030b0105030103170711030501110b0b05090505010503010f110505070f050b0117030103050d0901110505030511010b0b05110905070901091d070509010901050901090109010509171101030d0503010f0b05010b050f0501150501050503010b1513030b0105030105031107030d0901030d09011105030d090105150505 45221834240838224 721152467926 (by decide) (by decide) sp_3 (by decide +kernel) (by decide +kernel)
private theorem sp_5 : 45223005361647395 ≤ squares 5939 :=
  @sq_step 4831 5939 130 0xb0313050f0109010503050105030b050705050907031d0501031305090703050d090103010305010f1f0907030505190305010b03011103010515050103050b010305070505051d030d090d05050f01050b17030103110b070907030d051b050505010b050311070b0f010901050305050d03010905070503010b09050d0b05091d 45222555393306150 449968341245 (by decide) (by decide) sp_4 (by decide +kernel) (by decide +kernel)
private theorem sp_6 : 45223312393029690 ≤ squares 7103 :=
  @sq_step 5939 7103 130 0x17090b0d030b07050b030507050503050109011d0503070f0b0105050f0703010313090109010f0117030d090501090109050b01050f110b07110305010509010311071d09070311011505170709050505010509050705050509010b0905010505091107030507030117090b07090109070b09010905050d05030507110313051b0d 45223005361647395 307031382295 (by decide) (by decide) sp_5 (by decide +kernel) (by decide +kernel)
private theorem sp_7 : 45223532641747402 ≤ squares 8291 :=
  @sq_step 7103 8291 130 0x30d030513050301090109110b0703050d17050509070301050b09050d1505010f1d0b010b0305070b0511030103050d0b0b050517031d01030b0d03050d030703050703130503110d030b010505030b0109010503070505090709010503110105110f05111711010f01090b01090d1d05030507090501030d050911071501050b05 45223312393029690 220248717712 (by decide) (by decide) sp_6 (by decide +kernel) (by decide +kernel)
private theorem sp_8 : 45223697920401775 ≤ squares 9439 :=
  @sq_step 8291 9439 130 0x103010901050905050d05150501030d030711090103130f010b050b05030b05070b03050d030511050b17070905010b0f010305011b01050b090703051d051303010b09010509010b0313031107050503050b0505070503070307050f050b01030d09010f07091303010905070b21050d030b0105031d0109070509170b050d0301 45223532641747402 165278654373 (by decide) (by decide) sp_7 (by decide +kernel) (by decide +kernel)
private theorem sp_9 : 45223760433994413 ≤ squares 10000 :=
  @sq_step 9439 10000 59 0x511070901050f050d030b0b01050b05030b05070b03050b01110503050b01150709010f0b050b010503050b0d230307050b090d050b0505030115 45223697920401775 62513592638 (by decide) (by decide) sp_8 (by decide +kernel) (by decide +kernel)

-- Small-prime higher-power sums (p <= 563) at anchors
private theorem sm_10000 : 17918920612158038 ≤ ∑ p ∈ primesSet 563, powWeight 100000000 p := sp_of_eval (by decide +kernel)
private theorem sm_11200 : 17918924820262383 ≤ ∑ p ∈ primesSet 563, powWeight 125440000 p := sp_of_eval (by decide +kernel)
private theorem sm_12544 : 17918928166288999 ≤ ∑ p ∈ primesSet 563, powWeight 157351936 p := sp_of_eval (by decide +kernel)
private theorem sm_14049 : 17918930060675496 ≤ ∑ p ∈ primesSet 563, powWeight 197374401 p := sp_of_eval (by decide +kernel)
private theorem sm_15734 : 17918930419978733 ≤ ∑ p ∈ primesSet 563, powWeight 247558756 p := sp_of_eval (by decide +kernel)
private theorem sm_17622 : 17918930879370712 ≤ ∑ p ∈ primesSet 563, powWeight 310534884 p := sp_of_eval (by decide +kernel)
private theorem sm_19736 : 17918931183925009 ≤ ∑ p ∈ primesSet 563, powWeight 389509696 p := sp_of_eval (by decide +kernel)
private theorem sm_22104 : 17918931349202950 ≤ ∑ p ∈ primesSet 563, powWeight 488586816 p := sp_of_eval (by decide +kernel)
private theorem sm_24756 : 17918931698001105 ≤ ∑ p ∈ primesSet 563, powWeight 612859536 p := sp_of_eval (by decide +kernel)
private theorem sm_27726 : 17918931824781466 ≤ ∑ p ∈ primesSet 563, powWeight 768731076 p := sp_of_eval (by decide +kernel)
private theorem sm_31053 : 17918932092414580 ≤ ∑ p ∈ primesSet 563, powWeight 964288809 p := sp_of_eval (by decide +kernel)
private theorem sm_34779 : 17918932202969422 ≤ ∑ p ∈ primesSet 563, powWeight 1209578841 p := sp_of_eval (by decide +kernel)
private theorem sm_38952 : 17918932352002803 ≤ ∑ p ∈ primesSet 563, powWeight 1517258304 p := sp_of_eval (by decide +kernel)
private theorem sm_43626 : 17918932406055824 ≤ ∑ p ∈ primesSet 563, powWeight 1903227876 p := sp_of_eval (by decide +kernel)
private theorem sm_48861 : 17918932472200195 ≤ ∑ p ∈ primesSet 563, powWeight 2387397321 p := sp_of_eval (by decide +kernel)
private theorem sm_54724 : 17918932559387382 ≤ ∑ p ∈ primesSet 563, powWeight 2994716176 p := sp_of_eval (by decide +kernel)
private theorem sm_61290 : 17918932613792290 ≤ ∑ p ∈ primesSet 563, powWeight 3756464100 p := sp_of_eval (by decide +kernel)
private theorem sm_68644 : 17918932649460863 ≤ ∑ p ∈ primesSet 563, powWeight 4711998736 p := sp_of_eval (by decide +kernel)
private theorem sm_76881 : 17918932701404382 ≤ ∑ p ∈ primesSet 563, powWeight 5910688161 p := sp_of_eval (by decide +kernel)
private theorem sm_86106 : 17918932735200728 ≤ ∑ p ∈ primesSet 563, powWeight 7414243236 p := sp_of_eval (by decide +kernel)
private theorem sm_96438 : 17918932746193102 ≤ ∑ p ∈ primesSet 563, powWeight 9300287844 p := sp_of_eval (by decide +kernel)
private theorem sm_108010 : 17918932775053460 ≤ ∑ p ∈ primesSet 563, powWeight 11666160100 p := sp_of_eval (by decide +kernel)
private theorem sm_120971 : 17918932790600209 ≤ ∑ p ∈ primesSet 563, powWeight 14633982841 p := sp_of_eval (by decide +kernel)
private theorem sm_135487 : 17918932809027425 ≤ ∑ p ∈ primesSet 563, powWeight 18356727169 p := sp_of_eval (by decide +kernel)
private theorem sm_151745 : 17918932822216037 ≤ ∑ p ∈ primesSet 563, powWeight 23026545025 p := sp_of_eval (by decide +kernel)
private theorem sm_169954 : 17918932829758959 ≤ ∑ p ∈ primesSet 563, powWeight 28884362116 p := sp_of_eval (by decide +kernel)
private theorem sm_190348 : 17918932837947806 ≤ ∑ p ∈ primesSet 563, powWeight 36232361104 p := sp_of_eval (by decide +kernel)
private theorem sm_213189 : 17918932845902916 ≤ ∑ p ∈ primesSet 563, powWeight 45449549721 p := sp_of_eval (by decide +kernel)
private theorem sm_223606 : 17918932848871013 ≤ ∑ p ∈ primesSet 563, powWeight 49999643236 p := sp_of_eval (by decide +kernel)
private theorem sm_223607 : 17918932848871013 ≤ ∑ p ∈ primesSet 563, powWeight 50000090449 p := sp_of_eval (by decide +kernel)
private theorem sm_238771 : 17918932852127576 ≤ ∑ p ∈ primesSet 563, powWeight 57011590441 p := sp_of_eval (by decide +kernel)
private theorem sm_267423 : 17918932855401124 ≤ ∑ p ∈ primesSet 563, powWeight 71515060929 p := sp_of_eval (by decide +kernel)
private theorem sm_299513 : 17918932859263642 ≤ ∑ p ∈ primesSet 563, powWeight 89708037169 p := sp_of_eval (by decide +kernel)

-- Cube sums on (563, h]
private theorem cb_563 : 0 ≤ cubes 563 := Nat.zero_le _
private theorem cb_582 : 1067024323 ≤ cubes 582 :=
  @cube_step 563 582 3 0x50105 0 1067024323 (by decide) (by decide) (by decide) cb_563 (by decide +kernel) (by decide +kernel)
private theorem cb_627 : 3486042605 ≤ cubes 627 :=
  @cube_step 582 627 8 0x103050501050504 1067024323 2419018282 (by decide) (by decide) (by decide) cb_582 (by decide +kernel) (by decide +kernel)
private theorem cb_677 : 5638203118 ≤ cubes 677 :=
  @cube_step 627 677 9 0x30b01050503010903 3486042605 2152160513 (by decide) (by decide) (by decide) cb_627 (by decide +kernel) (by decide +kernel)
private theorem cb_730 : 6782950472 ≤ cubes 730 :=
  @cube_step 677 730 6 0x70907090705 5638203118 1144747354 (by decide) (by decide) (by decide) cb_677 (by decide +kernel) (by decide +kernel)
private theorem cb_787 : 8169994538 ≤ cubes 787 :=
  @cube_step 730 787 9 0xd0307030507030502 6782950472 1387044066 (by decide) (by decide) (by decide) cb_730 (by decide +kernel) (by decide +kernel)
private theorem cb_849 : 9140399798 ≤ cubes 849 :=
  @cube_step 787 849 8 0x901030109010b09 8169994538 970405260 (by decide) (by decide) (by decide) cb_787 (by decide +kernel) (by decide +kernel)
private theorem cb_916 : 10128851384 ≤ cubes 916 :=
  @cube_step 849 916 10 0x3130301030d03010303 9140399798 988451586 (by decide) (by decide) (by decide) cb_849 (by decide +kernel) (by decide +kernel)
private theorem cb_987 : 10902685124 ≤ cubes 987 :=
  @cube_step 916 987 10 0x505030d050503070902 10128851384 773833740 (by decide) (by decide) (by decide) cb_916 (by decide +kernel) (by decide +kernel)
private theorem cb_1065 : 11700376842 ≤ cubes 1065 :=
  @cube_step 987 1065 13 0x10901090501090105030b0503 10902685124 797691718 (by decide) (by decide) (by decide) cb_987 (by decide +kernel) (by decide +kernel)
private theorem cb_1149 : 12199541709 ≤ cubes 1149 :=
  @cube_step 1065 1149 10 0x5050705050301031103 11700376842 499164867 (by decide) (by decide) (by decide) cb_1065 (by decide +kernel) (by decide +kernel)
private theorem cb_1239 : 12746391231 ≤ cubes 1239 :=
  @cube_step 1149 1239 14 0x5010505030b0705050907090101 12199541709 546849522 (by decide) (by decide) (by decide) cb_1149 (by decide +kernel) (by decide +kernel)
private theorem cb_1336 : 13178895034 ≤ cubes 1336 :=
  @cube_step 1239 1336 14 0x5010b0301030501050301110909 12746391231 432503803 (by decide) (by decide) (by decide) cb_1239 (by decide +kernel) (by decide +kernel)
private theorem cb_1441 : 13444639943 ≤ cubes 1441 :=
  @cube_step 1336 1441 11 0x50301030d091107050518 13178895034 265744909 (by decide) (by decide) (by decide) cb_1336 (by decide +kernel) (by decide +kernel)
private theorem cb_1554 : 13784524517 ≤ cubes 1554 :=
  @cube_step 1441 1554 17 0x3050b070b0b0503010301090b05010305 13444639943 339884574 (by decide) (by decide) (by decide) cb_1441 (by decide +kernel) (by decide +kernel)
private theorem cb_1676 : 14070864711 ≤ cubes 1676 :=
  @cube_step 1554 1676 18 0x103051309050105030105030d0307030704 13784524517 286340194 (by decide) (by decide) (by decide) cb_1554 (by decide +kernel) (by decide +kernel)
private theorem cb_1808 : 14272256749 ≤ cubes 1808 :=
  @cube_step 1676 1808 16 0xb010305110505050709010b09010310 14070864711 201392038 (by decide) (by decide) (by decide) cb_1676 (by decide +kernel) (by decide +kernel)
private theorem cb_1949 : 14443192791 ≤ cubes 1949 :=
  @cube_step 1808 1949 17 0xf011105050b0901030103050d0f070b02 14272256749 170936042 (by decide) (by decide) (by decide) cb_1808 (by decide +kernel) (by decide +kernel)
private theorem cb_2102 : 14611009856 ≤ cubes 2102 :=
  @cube_step 1949 2102 21 0x90103010b05090d09010905070301030507051501 14443192791 167817065 (by decide) (by decide) (by decide) cb_1949 (by decide +kernel) (by decide +kernel)
private theorem cb_2267 : 14733131466 ≤ cubes 2267 :=
  @cube_step 2102 2267 19 0xf0703010f07050317110709010305010f0108 14611009856 122121610 (by decide) (by decide) (by decide) cb_2102 (by decide +kernel) (by decide +kernel)
private theorem cb_2445 : 14866356432 ≤ cubes 2445 :=
  @cube_step 2267 2445 26 0x30d05050b0503050103050d050305010515010b030505070301 14733131466 133224966 (by decide) (by decide) (by decide) cb_2267 (by decide +kernel) (by decide +kernel)
private theorem cb_2637 : 14947676005 ≤ cubes 2637 :=
  @cube_step 2445 2637 20 0xb03070f010b1505010503070911190305070b01 14866356432 81319573 (by decide) (by decide) (by decide) cb_2445 (by decide +kernel) (by decide +kernel)
private theorem cb_2844 : 15048788112 ≤ cubes 2844 :=
  @cube_step 2637 2844 31 0x5030d0f010305010b090d0307090109050103070503010305050703010909 14947676005 101112107 (by decide) (by decide) (by decide) cb_2637 (by decide +kernel) (by decide +kernel)
private theorem cb_3068 : 15115854424 ≤ cubes 3068 :=
  @cube_step 2844 3068 26 0x50b07030d030709011b010505030d0b09070505090711030506 15048788112 67066312 (by decide) (by decide) (by decide) cb_2844 (by decide +kernel) (by decide +kernel)
private theorem cb_3309 : 15169140715 ≤ cubes 3309 :=
  @cube_step 3068 3309 26 0x5011b0b01030115070307050b03050b0103190f01091305030a 15115854424 53286291 (by decide) (by decide) (by decide) cb_3068 (by decide +kernel) (by decide +kernel)
private theorem cb_3568 : 15225065392 ≤ cubes 3568 :=
  @cube_step 3309 3568 34 0x109050105030109050b071501030103070f13050f010f0109010b030b0105030503 15169140715 55924677 (by decide) (by decide) (by decide) cb_3309 (by decide +kernel) (by decide +kernel)
private theorem cb_3684 : 15246064655 ≤ cubes 3684 :=
  @cube_step 3568 3684 15 0x3010b0f0505070503050d09010902 15225065392 20999263 (by decide) (by decide) (by decide) cb_3568 (by decide +kernel) (by decide +kernel)
private theorem cb_3848 : 15269847574 ≤ cubes 3848 :=
  @cube_step 3684 3848 19 0xd09011105030d090105150505070907030506 15246064655 23782919 (by decide) (by decide) (by decide) cb_3684 (by decide +kernel) (by decide +kernel)
private theorem cb_4150 : 15308643812 ≤ cubes 4150 :=
  @cube_step 3848 4150 37 0x503010f0b05010b050f0501150501050503010b1513030b0105030105031107030d090102 15269847574 38796238 (by decide) (by decide) (by decide) cb_3848 (by decide +kernel) (by decide +kernel)
private theorem cb_4476 : 15339598639 ≤ cubes 4476 :=
  @cube_step 4150 4476 37 0x505030511010b0b05110905070901091d0705090109010509010901090105091711010302 15308643812 30954827 (by decide) (by decide) (by decide) cb_4150 (by decide +kernel) (by decide +kernel)

-- Segment 1: [10000, 223606] at target 0.9470
private theorem ivLo_0 : (45223779089794864 ≤ squares 10168) ∧ cover 9470 10000 10168 :=
  @advance_step 10000 10168 19 0x30709010515070305010b09010515011b0106 45223760433994413 18655800451 17918920612158038 0 563 100000000 9470 (by decide) (by decide) (by decide) sp_9 (by decide +kernel) (by decide +kernel) sm_10000 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_1 : (45223799034036371 ≤ squares 10340) ∧ cover 9470 10168 10340 :=
  @advance_step 10168 10340 21 0x301090709010b0f010307050503130b110b030700 45223779089794864 19944241507 17918920612158038 0 563 100000000 9470 (by decide) (by decide) (by decide) ivLo_0.1 (by decide +kernel) (by decide +kernel) sm_10000 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_2 : (45223816440156995 ≤ squares 10532) ∧ cover 9470 10340 10532 :=
  @advance_step 10340 10532 19 0x10f0b010b090d0301031303011b07150b0d02 45223799034036371 17406120624 17918920612158038 0 563 100000000 9470 (by decide) (by decide) (by decide) ivLo_1.1 (by decide +kernel) (by decide +kernel) sm_10000 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_3 : (45223830606066276 ≤ squares 10705) ∧ cover 9470 10532 10705 :=
  @advance_step 10532 10705 16 0x3130305050b07030d0505030715071a 45223816440156995 14165909281 17918920612158038 0 563 100000000 9470 (by decide) (by decide) (by decide) ivLo_2.1 (by decide +kernel) (by decide +kernel) sm_10000 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_4 : (45223842680902891 ≤ squares 10851) ∧ cover 9470 10705 10851 :=
  @advance_step 10705 10851 14 0x9051f090709110d0503050b0103 45223830606066276 12074836615 17918920612158038 0 563 100000000 9470 (by decide) (by decide) (by decide) ivLo_3.1 (by decide +kernel) (by decide +kernel) sm_10000 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_5 : (45223854454056111 ≤ squares 10978) ∧ cover 9470 10851 10978 :=
  @advance_step 10851 10978 14 0xf0709011b050b01050f05010501 45223842680902891 11773153220 17918920612158038 0 563 100000000 9470 (by decide) (by decide) (by decide) ivLo_4.1 (by decide +kernel) (by decide +kernel) sm_10000 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_6 : (45223865115339986 ≤ squares 11106) ∧ cover 9470 10978 11106 :=
  @advance_step 10978 11106 13 0x5030b01090109131709050700 45223854454056111 10661283875 17918920612158038 0 563 100000000 9470 (by decide) (by decide) (by decide) ivLo_5.1 (by decide +kernel) (by decide +kernel) sm_10000 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_7 : (45223874756342723 ≤ squares 11224) ∧ cover 9470 11106 11224 :=
  @advance_step 11106 11224 12 0xf130301090109110b010306 45223865115339986 9641002737 17918920612158038 0 563 100000000 9470 (by decide) (by decide) (by decide) ivLo_6.1 (by decide +kernel) (by decide +kernel) sm_10000 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_8 : (45223887295483735 ≤ squares 11381) ∧ cover 9470 11224 11381 :=
  @advance_step 11224 11381 16 0xf01150703050b0b07050b030507030e 45223874756342723 12539141012 17918924820262383 0 563 125440000 9470 (by decide) (by decide) (by decide) ivLo_7.1 (by decide +kernel) (by decide +kernel) sm_11200 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_9 : (45223900245301483 ≤ squares 11528) ∧ cover 9470 11381 11528 :=
  @advance_step 11381 11528 17 0x70f050501050b031303050d0b0b050901 45223887295483735 12949817748 17918924820262383 0 563 125440000 9470 (by decide) (by decide) (by decide) ivLo_8.1 (by decide +kernel) (by decide +kernel) sm_11200 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_10 : (45223909145444665 ≤ squares 11684) ∧ cover 9470 11528 11684 :=
  @advance_step 11528 11684 12 0x313170b03130305071b0114 45223900245301483 8900143182 17918924820262383 0 563 125440000 9470 (by decide) (by decide) (by decide) ivLo_9.1 (by decide +kernel) (by decide +kernel) sm_11200 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_11 : (45223917128257529 ≤ squares 11793) ∧ cover 9470 11684 11793 :=
  @advance_step 11684 11793 11 0x50301210b0b010f010904 45223909145444665 7982812864 17918924820262383 0 563 125440000 9470 (by decide) (by decide) (by decide) ivLo_10.1 (by decide +kernel) (by decide +kernel) sm_11200 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_12 : (45223924981257146 ≤ squares 11894) ∧ cover 9470 11793 11894 :=
  @advance_step 11793 11894 11 0x1303170501030507050507 45223917128257529 7852999617 17918924820262383 0 563 125440000 9470 (by decide) (by decide) (by decide) ivLo_11.1 (by decide +kernel) (by decide +kernel) sm_11200 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_13 : (45223934797836749 ≤ squares 11994) ∧ cover 9470 11894 11994 :=
  @advance_step 11894 11994 14 0x5090109050b010505030d050502 45223924981257146 9816579603 17918924820262383 0 563 125440000 9470 (by decide) (by decide) (by decide) ivLo_12.1 (by decide +kernel) (by decide +kernel) sm_11200 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_14 : (45223944408119704 ≤ squares 12122) ∧ cover 9470 11994 12122 :=
  @advance_step 11994 12122 14 0x50301050317011505010319030c 45223934797836749 9610282955 17918924820262383 0 563 125440000 9470 (by decide) (by decide) (by decide) ivLo_13.1 (by decide +kernel) (by decide +kernel) sm_11200 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_15 : (45223951810810583 ≤ squares 12250) ∧ cover 9470 12122 12250 :=
  @advance_step 12122 12250 11 0x10b0f0705210103070514 45223944408119704 7402690879 17918924820262383 0 563 125440000 9470 (by decide) (by decide) (by decide) ivLo_14.1 (by decide +kernel) (by decide +kernel) sm_11200 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_16 : (45223959750726014 ≤ squares 12351) ∧ cover 9470 12250 12351 :=
  @advance_step 12250 12351 12 0x30d05150b07030705090100 45223951810810583 7939915431 17918924820262383 0 563 125440000 9470 (by decide) (by decide) (by decide) ivLo_15.1 (by decide +kernel) (by decide +kernel) sm_11200 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_17 : (45223967540337298 ≤ squares 12461) ∧ cover 9470 12351 12461 :=
  @advance_step 12351 12461 12 0x50d030b070307090b010315 45223959750726014 7789611284 17918924820262383 0 563 125440000 9470 (by decide) (by decide) (by decide) ivLo_16.1 (by decide +kernel) (by decide +kernel) sm_11200 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_18 : (45223976476565951 ≤ squares 12571) ∧ cover 9470 12461 12571 :=
  @advance_step 12461 12571 14 0xf0505010b09050705050307050b 45223967540337298 8936228653 17918924820262383 0 563 125440000 9470 (by decide) (by decide) (by decide) ivLo_17.1 (by decide +kernel) (by decide +kernel) sm_11200 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_19 : (45223988964951417 ≤ squares 12748) ∧ cover 9470 12571 12748 :=
  @advance_step 12571 12748 20 0x31107090507110b05050503110501090b050505 45223976476565951 12488385466 17918928166288999 0 563 157351936 9470 (by decide) (by decide) (by decide) ivLo_18.1 (by decide +kernel) (by decide +kernel) sm_12544 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_20 : (45224000474557244 ≤ squares 12934) ∧ cover 9470 12748 12934 :=
  @advance_step 12748 12934 19 0x3010503070503230b0b05010b090709110508 45223988964951417 11509605827 17918928166288999 0 563 157351936 9470 (by decide) (by decide) (by decide) ivLo_19.1 (by decide +kernel) (by decide +kernel) sm_12544 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_21 : (45224012272742644 ≤ squares 13111) ∧ cover 9470 12934 13111 :=
  @advance_step 12934 13111 20 0x503051d0d050503170103011103050507050b06 45224000474557244 11798185400 17918928166288999 0 563 157351936 9470 (by decide) (by decide) (by decide) ivLo_20.1 (by decide +kernel) (by decide +kernel) sm_12544 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_22 : (45224023172981090 ≤ squares 13297) ∧ cover 9470 13111 13297 :=
  @advance_step 13111 13297 19 0x5170709070b09011d03050507030703130509 45224012272742644 10900238446 17918928166288999 0 563 157351936 9470 (by decide) (by decide) (by decide) ivLo_21.1 (by decide +kernel) (by decide +kernel) sm_12544 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_23 : (45224033212103443 ≤ squares 13475) ∧ cover 9470 13297 13475 :=
  @advance_step 13297 13475 18 0x50505091303050b010f0d1b0105030d030b 45224023172981090 10039122353 17918928166288999 0 563 157351936 9470 (by decide) (by decide) (by decide) ivLo_22.1 (by decide +kernel) (by decide +kernel) sm_12544 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_24 : (45224041369183724 ≤ squares 13643) ∧ cover 9470 13475 13643 :=
  @advance_step 13475 13643 15 0x507050f050d090d0f0d090d0b0901 45224033212103443 8157080281 17918928166288999 0 563 157351936 9470 (by decide) (by decide) (by decide) ivLo_23.1 (by decide +kernel) (by decide +kernel) sm_12544 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_25 : (45224050940245650 ≤ squares 13782) ∧ cover 9470 13643 13782 :=
  @advance_step 13643 13782 18 0x1103010515050109010b0301030501091305 45224041369183724 9571061926 17918928166288999 0 563 157351936 9470 (by decide) (by decide) (by decide) ivLo_24.1 (by decide +kernel) (by decide +kernel) sm_12544 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_26 : (45224060295968078 ≤ squares 13950) ∧ cover 9470 13782 13950 :=
  @advance_step 13782 13950 18 0x10907050301110301030d11090115070906 45224050940245650 9355722428 17918928166288999 0 563 157351936 9470 (by decide) (by decide) (by decide) ivLo_25.1 (by decide +kernel) (by decide +kernel) sm_12544 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_27 : (45224067909678101 ≤ squares 14118) ∧ cover 9470 13950 14118 :=
  @advance_step 13950 14118 15 0x130301090d051103110109011d030c 45224060295968078 7613710023 17918928166288999 0 563 157351936 9470 (by decide) (by decide) (by decide) ivLo_26.1 (by decide +kernel) (by decide +kernel) sm_12544 cb_563 (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide +kernel)
private theorem ivLo_28 : (45224075335102534 ≤ squares 14314) ∧ cover 9470 14118 14314 :=
  @advance_step 14118 14314 15 0x90b1d0105150d0913030d05030518 45224067909678101 7425424433 17918930060675496 1067024323 582 197374401 9470 (by decide) (by decide) (by decide) ivLo_27.1 (by decide +kernel) (by decide +kernel) sm_14049 cb_582 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_29 : (45224083545089948 ≤ squares 14454) ∧ cover 9470 14314 14454 :=
  @advance_step 14314 14454 17 0x1090507030703050b011115050d030106 45224075335102534 8209987414 17918930060675496 1067024323 582 197374401 9470 (by decide) (by decide) (by decide) ivLo_28.1 (by decide +kernel) (by decide +kernel) sm_14049 cb_582 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_30 : (45224090645016984 ≤ squares 14613) ∧ cover 9470 14454 14613 :=
  @advance_step 14454 14613 15 0x11b010305010505030d0f0d091106 45224083545089948 7099927036 17918930060675496 1067024323 582 197374401 9470 (by decide) (by decide) (by decide) ivLo_29.1 (by decide +kernel) (by decide +kernel) sm_14049 cb_582 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_31 : (45224098989493696 ≤ squares 14754) ∧ cover 9470 14613 14754 :=
  @advance_step 14613 14754 18 0x50503050705030d0f0d0b030d0503010507 45224090645016984 8344476712 17918930060675496 1067024323 582 197374401 9470 (by decide) (by decide) (by decide) ivLo_30.1 (by decide +kernel) (by decide +kernel) sm_14049 cb_582 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_32 : (45224107174671677 ≤ squares 14922) ∧ cover 9470 14754 14922 :=
  @advance_step 14754 14922 18 0x5030709010f070b0305070f0d0307030704 45224098989493696 8185177981 17918930060675496 1067024323 582 197374401 9470 (by decide) (by decide) (by decide) ivLo_31.1 (by decide +kernel) (by decide +kernel) sm_14049 cb_582 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_33 : (45224114724818491 ≤ squares 15092) ∧ cover 9470 14922 15092 :=
  @advance_step 14922 15092 17 0x705030b07150d031d0d0b050307090500 45224107174671677 7550146814 17918930060675496 1067024323 582 197374401 9470 (by decide) (by decide) (by decide) ivLo_32.1 (by decide +kernel) (by decide +kernel) sm_14049 cb_582 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_34 : (45224121677850484 ≤ squares 15252) ∧ cover 9470 15092 15252 :=
  @advance_step 15092 15252 16 0x705091105050d0b0b090105090d0508 45224114724818491 6953031993 17918930060675496 1067024323 582 197374401 9470 (by decide) (by decide) (by decide) ivLo_33.1 (by decide +kernel) (by decide +kernel) sm_14049 cb_582 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_35 : (45224130620743019 ≤ squares 15403) ∧ cover 9470 15252 15403 :=
  @advance_step 15252 15403 21 0x90705030b01091101090505070901090501050306 45224121677850484 8942892535 17918930060675496 1067024323 582 197374401 9470 (by decide) (by decide) (by decide) ivLo_34.1 (by decide +kernel) (by decide +kernel) sm_14049 cb_582 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_36 : (45224138524824492 ≤ squares 15601) ∧ cover 9470 15403 15601 :=
  @advance_step 15403 15601 19 0x11010b0907090d0f0d031305050907030b0d09 45224130620743019 7904081473 17918930060675496 1067024323 582 197374401 9470 (by decide) (by decide) (by decide) ivLo_35.1 (by decide +kernel) (by decide +kernel) sm_14049 cb_582 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_37 : (45224147054392052 ≤ squares 15781) ∧ cover 9470 15601 15781 :=
  @advance_step 15601 15781 21 0x5050b09010301032b030703050b0103010b090b05 45224138524824492 8529567560 17918930060675496 1067024323 582 197374401 9470 (by decide) (by decide) (by decide) ivLo_36.1 (by decide +kernel) (by decide +kernel) sm_14049 cb_582 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_38 : (45224156946102792 ≤ squares 16046) ∧ cover 9470 15781 16046 :=
  @advance_step 15781 16046 25 0x19050911010b150d030505050b010503112305070505050305 45224147054392052 9891710740 17918930419978733 3486042605 627 247558756 9470 (by decide) (by decide) (by decide) ivLo_37.1 (by decide +kernel) (by decide +kernel) sm_15734 cb_627 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_39 : (45224166911367833 ≤ squares 16286) ∧ cover 9470 16046 16286 :=
  @advance_step 16046 16286 26 0x50d03110105051703010329010b0f070505030d03010301030a 45224156946102792 9965265041 17918930419978733 3486042605 627 247558756 9470 (by decide) (by decide) (by decide) ivLo_38.1 (by decide +kernel) (by decide +kernel) sm_15734 cb_627 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_40 : (45224175446875058 ≤ squares 16535) ∧ cover 9470 16286 16535 :=
  @advance_step 16286 16535 23 0x9190505031701030d050503051d0b05010b09050d110e 45224166911367833 8535507225 17918930419978733 3486042605 627 247558756 9470 (by decide) (by decide) (by decide) ivLo_39.1 (by decide +kernel) (by decide +kernel) sm_15734 cb_627 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_41 : (45224183387903725 ≤ squares 16755) ∧ cover 9470 16535 16755 :=
  @advance_step 16535 16755 22 0x50b19030501110b0305010f010b0b031d050507050b 45224175446875058 7941028667 17918930419978733 3486042605 627 247558756 9470 (by decide) (by decide) (by decide) ivLo_40.1 (by decide +kernel) (by decide +kernel) sm_15734 cb_627 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_42 : (45224190415900446 ≤ squares 16966) ∧ cover 9470 16755 16966 :=
  @advance_step 16755 16966 20 0x130505030511010b0503071b0b01050b17170303 45224183387903725 7027996721 17918930419978733 3486042605 627 247558756 9470 (by decide) (by decide) (by decide) ivLo_41.1 (by decide +kernel) (by decide +kernel) sm_15734 cb_627 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_43 : (45224196951754603 ≤ squares 17157) ∧ cover 9470 16966 17157 :=
  @advance_step 16966 17157 19 0xd050907050f1705050703010509110505010c 45224190415900446 6535854157 17918930419978733 3486042605 627 247558756 9470 (by decide) (by decide) (by decide) ivLo_42.1 (by decide +kernel) (by decide +kernel) sm_15734 cb_627 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_44 : (45224203004385070 ≤ squares 17338) ∧ cover 9470 17157 17338 :=
  @advance_step 17157 17338 18 0x505031105012111071501030b01050f0701 45224196951754603 6052630467 17918930419978733 3486042605 627 247558756 9470 (by decide) (by decide) (by decide) ivLo_43.1 (by decide +kernel) (by decide +kernel) sm_15734 cb_627 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_45 : (45224210247418948 ≤ squares 17510) ∧ cover 9470 17338 17510 :=
  @advance_step 17338 17510 22 0xb05010505050311050b0b010f070301030511070902 45224203004385070 7243033878 17918930419978733 3486042605 627 247558756 9470 (by decide) (by decide) (by decide) ivLo_44.1 (by decide +kernel) (by decide +kernel) sm_15734 cb_627 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_46 : (45224216369114880 ≤ squares 17721) ∧ cover 9470 17510 17721 :=
  @advance_step 17510 17721 19 0x517010b09011d030d09010f010503110b1308 45224210247418948 6121695932 17918930419978733 3486042605 627 247558756 9470 (by decide) (by decide) (by decide) ivLo_45.1 (by decide +kernel) (by decide +kernel) sm_15734 cb_627 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_47 : (45224225144742229 ≤ squares 17982) ∧ cover 9470 17721 17982 :=
  @advance_step 17721 17982 28 0x3050b01110905010901050b09110b0b0109130f0105150b01090707 45224216369114880 8775627349 17918930879370712 5638203118 677 310534884 9470 (by decide) (by decide) (by decide) ivLo_46.1 (by decide +kernel) (by decide +kernel) sm_17622 cb_677 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_48 : (45224233974341814 ≤ squares 18252) ∧ cover 9470 17982 18252 :=
  @advance_step 17982 18252 29 0x11030505050b07090b1305090103050115070b0f01090103011b170104 45224225144742229 8829599585 17918930879370712 5638203118 677 310534884 9470 (by decide) (by decide) (by decide) ivLo_47.1 (by decide +kernel) (by decide +kernel) sm_17622 cb_677 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_49 : (45224243141383465 ≤ squares 18533) ∧ cover 9470 18252 18533 :=
  @advance_step 18252 18533 31 0x1030d090b130305070305050d0b031107030d0b0b0f0103050b01110b0300 45224233974341814 9167041651 17918930879370712 5638203118 677 310534884 9470 (by decide) (by decide) (by decide) ivLo_48.1 (by decide +kernel) (by decide +kernel) sm_17622 cb_677 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_50 : (45224250016720095 ≤ squares 18835) ∧ cover 9470 18533 18835 :=
  @advance_step 18533 18835 24 0x503050d0f07050b0b050b090b070917131705031d0b0105 45224243141383465 6875336630 17918930879370712 5638203118 677 310534884 9470 (by decide) (by decide) (by decide) ivLo_49.1 (by decide +kernel) (by decide +kernel) sm_17622 cb_677 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_51 : (45224255028616517 ≤ squares 19068) ∧ cover 9470 18835 19068 :=
  @advance_step 18835 19068 18 0xd0511030715050d0b1b0103010b1d091303 45224250016720095 5011896422 17918930879370712 5638203118 677 310534884 9470 (by decide) (by decide) (by decide) ivLo_50.1 (by decide +kernel) (by decide +kernel) sm_17622 cb_677 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_52 : (45224259934472414 ≤ squares 19242) ∧ cover 9470 19068 19242 :=
  @advance_step 19068 19242 18 0x50b050103170111050f0111210501050300 45224255028616517 4905855897 17918930879370712 5638203118 677 310534884 9470 (by decide) (by decide) (by decide) ivLo_51.1 (by decide +kernel) (by decide +kernel) sm_17622 cb_677 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_53 : (45224263950049092 ≤ squares 19416) ∧ cover 9470 19242 19416 :=
  @advance_step 19242 19416 15 0xb03050105270d09070b0f05070906 45224259934472414 4015576678 17918930879370712 5638203118 677 310534884 9470 (by decide) (by decide) (by decide) ivLo_52.1 (by decide +kernel) (by decide +kernel) sm_17622 cb_677 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_54 : (45224269749806951 ≤ squares 19560) ∧ cover 9470 19416 19560 :=
  @advance_step 19416 19560 22 0x509010917050b050505010505090507030103010300 45224263950049092 5799757859 17918930879370712 5638203118 677 310534884 9470 (by decide) (by decide) (by decide) ivLo_53.1 (by decide +kernel) (by decide +kernel) sm_17622 cb_677 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_55 : (45224274656669991 ≤ squares 19773) ∧ cover 9470 19560 19773 :=
  @advance_step 19560 19773 19 0x305010b0b090709010905133305050d05050a 45224269749806951 4906863040 17918930879370712 5638203118 677 310534884 9470 (by decide) (by decide) (by decide) ivLo_54.1 (by decide +kernel) (by decide +kernel) sm_17622 cb_677 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_56 : (45224280968333354 ≤ squares 20011) ∧ cover 9470 19773 20011 :=
  @advance_step 19773 20011 25 0xd03010b0509010b0b0907051501150507090115050b070f03 45224274656669991 6311663363 17918931183925009 6782950472 730 389509696 9470 (by decide) (by decide) (by decide) ivLo_55.1 (by decide +kernel) (by decide +kernel) sm_19736 cb_730 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_57 : (45224287385595391 ≤ squares 20255) ∧ cover 9470 20011 20255 :=
  @advance_step 20011 20255 26 0xf010b111105030b0b01030d05050305050b11070b0311050109 45224280968333354 6417262037 17918931183925009 6782950472 730 389509696 9470 (by decide) (by decide) (by decide) ivLo_56.1 (by decide +kernel) (by decide +kernel) sm_19736 cb_730 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_58 : (45224293405295187 ≤ squares 20508) ∧ cover 9470 20255 20508 :=
  @advance_step 20255 20508 25 0x17030121010913030705031309010305050705031909110705 45224287385595391 6019699796 17918931183925009 6782950472 730 389509696 9470 (by decide) (by decide) (by decide) ivLo_57.1 (by decide +kernel) (by decide +kernel) sm_19736 cb_730 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_59 : (45224299038728411 ≤ squares 20753) ∧ cover 9470 20508 20753 :=
  @advance_step 20508 20753 24 0x301030b0b01090d0b1115010b0f0b051d0b0105090b0b00 45224293405295187 5633433224 17918931183925009 6782950472 730 389509696 9470 (by decide) (by decide) (by decide) ivLo_58.1 (by decide +kernel) (by decide +kernel) sm_19736 cb_730 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_60 : (45224304084755191 ≤ squares 20987) ∧ cover 9470 20753 20987 :=
  @advance_step 20753 20987 22 0x111030b0709071103010907050f072701110f010b05 45224299038728411 5046026780 17918931183925009 6782950472 730 389509696 9470 (by decide) (by decide) (by decide) ivLo_59.1 (by decide +kernel) (by decide +kernel) sm_19736 cb_730 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_61 : (45224309475838267 ≤ squares 21201) ∧ cover 9470 20987 21201 :=
  @advance_step 20987 21201 24 0x10307090505070503110d050b1505011b0703010301090d 45224304084755191 5391083076 17918931183925009 6782950472 730 389509696 9470 (by decide) (by decide) (by decide) ivLo_60.1 (by decide +kernel) (by decide +kernel) sm_19736 cb_730 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_62 : (45224314311023038 ≤ squares 21436) ∧ cover 9470 21201 21436 :=
  @advance_step 21201 21436 22 0xd0b0503050703011d05110301031d05071513050909 45224309475838267 4835184771 17918931183925009 6782950472 730 389509696 9470 (by decide) (by decide) (by decide) ivLo_61.1 (by decide +kernel) (by decide +kernel) sm_19736 cb_730 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_63 : (45224319692404432 ≤ squares 21651) ∧ cover 9470 21436 21651 :=
  @advance_step 21436 21651 25 0x11d03010901090109070503011b0501030d03050103050d1e 45224314311023038 5381381394 17918931183925009 6782950472 730 389509696 9470 (by decide) (by decide) (by decide) ivLo_62.1 (by decide +kernel) (by decide +kernel) sm_19736 cb_730 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_64 : (45224324960651036 ≤ squares 21895) ∧ cover 9470 21651 21895 :=
  @advance_step 21651 21895 25 0xb09070307090111030d030b0d0509050b01090d0b11090b09 45224319692404432 5268246604 17918931183925009 6782950472 730 389509696 9470 (by decide) (by decide) (by decide) ivLo_63.1 (by decide +kernel) (by decide +kernel) sm_19736 cb_730 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_65 : (45224330315488018 ≤ squares 22140) ∧ cover 9470 21895 22140 :=
  @advance_step 21895 22140 26 0x3050b010f010b0505030b0b0105030d0905050d0f110507110f 45224324960651036 5354836982 17918931183925009 6782950472 730 389509696 9470 (by decide) (by decide) (by decide) ivLo_64.1 (by decide +kernel) (by decide +kernel) sm_19736 cb_730 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_66 : (45224336547166897 ≤ squares 22471) ∧ cover 9470 22140 22471 :=
  @advance_step 22140 22471 31 0xf050507170b05090b01110523030b07030103010b0b112303110b01030506 45224330315488018 6231678879 17918931349202950 8169994538 787 488586816 9470 (by decide) (by decide) (by decide) ivLo_65.1 (by decide +kernel) (by decide +kernel) sm_22104 cb_787 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_67 : (45224342792570742 ≤ squares 22778) ∧ cover 9470 22471 22778 :=
  @advance_step 22471 22778 32 0x71109010b0503070901050b09110703010f0105270103110501091309110109 45224336547166897 6245403845 17918931349202950 8169994538 787 488586816 9470 (by decide) (by decide) (by decide) ivLo_66.1 (by decide +kernel) (by decide +kernel) sm_22104 cb_787 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_68 : (45224349245106794 ≤ squares 23094) ∧ cover 9470 22778 23094 :=
  @advance_step 22778 23094 34 0x509070301030b010901050305070913090111050f0d051705090105230503130304 45224342792570742 6452536052 17918931349202950 8169994538 787 488586816 9470 (by decide) (by decide) (by decide) ivLo_67.1 (by decide +kernel) (by decide +kernel) sm_22104 cb_787 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_69 : (45224354789259844 ≤ squares 23432) ∧ cover 9470 23094 23432 :=
  @advance_step 23094 23432 30 0xd111b010b11050505090d03010b09111711050103070f05070f0b0d1104 45224349245106794 5544153050 17918931349202950 8169994538 787 488586816 9470 (by decide) (by decide) (by decide) ivLo_68.1 (by decide +kernel) (by decide +kernel) sm_22104 cb_787 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_70 : (45224360001402697 ≤ squares 23730) ∧ cover 9470 23432 23730 :=
  @advance_step 23432 23730 29 0x1d01090501051d0301030d0503050b0d03010307090105150b170d0b0e 45224354789259844 5212142853 17918931349202950 8169994538 787 488586816 9470 (by decide) (by decide) (by decide) ivLo_69.1 (by decide +kernel) (by decide +kernel) sm_22104 cb_787 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_71 : (45224365619779327 ≤ squares 24018) ∧ cover 9470 23730 24018 :=
  @advance_step 23730 24018 32 0x5070b03050d1b0b05010905050705030b17010307050b0b0f0505070503010a 45224360001402697 5618376630 17918931349202950 8169994538 787 488586816 9470 (by decide) (by decide) (by decide) ivLo_70.1 (by decide +kernel) (by decide +kernel) sm_22104 cb_787 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_72 : (45224371108699667 ≤ squares 24336) ∧ cover 9470 24018 24336 :=
  @advance_step 24018 24336 32 0xb231d0307090513050f0109110d030b070301030505070505090b050d050300 45224365619779327 5488920340 17918931349202950 8169994538 787 488586816 9470 (by decide) (by decide) (by decide) ivLo_71.1 (by decide +kernel) (by decide +kernel) sm_22104 cb_787 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_73 : (45224375615336668 ≤ squares 24656) ∧ cover 9470 24336 24656 :=
  @advance_step 24336 24656 27 0x70b111513030d050907091107031903110105050f0b05010b1500 45224371108699667 4506637001 17918931349202950 8169994538 787 488586816 9470 (by decide) (by decide) (by decide) ivLo_72.1 (by decide +kernel) (by decide +kernel) sm_22104 cb_787 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_74 : (45224379845053598 ≤ squares 24925) ∧ cover 9470 24656 24925 :=
  @advance_step 24656 24925 26 0x30109110b11070305130b09050b0d030d0f170b050705050b02 45224375615336668 4229716930 17918931349202950 8169994538 787 488586816 9470 (by decide) (by decide) (by decide) ivLo_73.1 (by decide +kernel) (by decide +kernel) sm_22104 cb_787 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_75 : (45224385080185189 ≤ squares 25265) ∧ cover 9470 24925 25265 :=
  @advance_step 24925 25265 33 0x705030507091d050b01050905130503050d090d0f1303011117090105030d0911 45224379845053598 5235131591 17918931698001105 9140399798 849 612859536 9470 (by decide) (by decide) (by decide) ivLo_74.1 (by decide +kernel) (by decide +kernel) sm_24756 cb_849 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_76 : (45224389718296805 ≤ squares 25595) ∧ cover 9470 25265 25595 :=
  @advance_step 25265 25595 30 0x503010f13030d330105050305070f0b0111110509070503110b01030123 45224385080185189 4638111616 17918931698001105 9140399798 849 612859536 9470 (by decide) (by decide) (by decide) ivLo_75.1 (by decide +kernel) (by decide +kernel) sm_24756 cb_849 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_77 : (45224394248426151 ≤ squares 25896) ∧ cover 9470 25595 25896 :=
  @advance_step 25595 25896 30 0xf05110105151101051507030b05070f0d090d0505090d03050b0b050105 45224389718296805 4530129346 17918931698001105 9140399798 849 612859536 9470 (by decide) (by decide) (by decide) ivLo_76.1 (by decide +kernel) (by decide +kernel) sm_24756 cb_849 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_78 : (45224398819080611 ≤ squares 26196) ∧ cover 9470 25896 26196 :=
  @advance_step 25896 26196 31 0x5050509070b15050103070f1d0b0b07030d03010f0b11070305010b050906 45224394248426151 4570654460 17918931698001105 9140399798 849 612859536 9470 (by decide) (by decide) (by decide) ivLo_77.1 (by decide +kernel) (by decide +kernel) sm_24756 cb_849 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_79 : (45224403427109593 ≤ squares 26507) ∧ cover 9470 26196 26507 :=
  @advance_step 26196 26507 32 0x3070913090b050705090705050f0d09071103070b0319030109010b09110506 45224398819080611 4608028982 17918931698001105 9140399798 849 612859536 9470 (by decide) (by decide) (by decide) ivLo_78.1 (by decide +kernel) (by decide +kernel) sm_24756 cb_849 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_80 : (45224407781965081 ≤ squares 26828) ∧ cover 9470 26507 26828 :=
  @advance_step 26507 26828 31 0x70b110511150501050503010901050503010b150507051d05110b03111905 45224403427109593 4354855488 17918931698001105 9140399798 849 612859536 9470 (by decide) (by decide) (by decide) ivLo_79.1 (by decide +kernel) (by decide +kernel) sm_24756 cb_849 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_81 : (45224412316118561 ≤ squares 27139) ∧ cover 9470 26828 27139 :=
  @advance_step 26828 27139 33 0x1101030b0d030505010f0b0d0511050515050103130511090109010f010b090504 45224407781965081 4534153480 17918931698001105 9140399798 849 612859536 9470 (by decide) (by decide) (by decide) ivLo_80.1 (by decide +kernel) (by decide +kernel) sm_24756 cb_849 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_82 : (45224415801551225 ≤ squares 27471) ∧ cover 9470 27139 27471 :=
  @advance_step 27139 27471 26 0x70b05031101091d0517071d0f0103050b050b011b0d050b2303 45224412316118561 3485432664 17918931698001105 9140399798 849 612859536 9470 (by decide) (by decide) (by decide) ivLo_81.1 (by decide +kernel) (by decide +kernel) sm_24756 cb_849 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_83 : (45224418560126902 ≤ squares 27732) ∧ cover 9470 27471 27732 :=
  @advance_step 27471 27732 21 0x305010f13050f0d051b011d090109011115050107 45224415801551225 2758575677 17918931698001105 9140399798 849 612859536 9470 (by decide) (by decide) (by decide) ivLo_82.1 (by decide +kernel) (by decide +kernel) sm_24756 cb_849 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_84 : (45224423198511202 ≤ squares 28029) ∧ cover 9470 27732 28029 :=
  @advance_step 27732 28029 36 0x711030d0f050705030115010f07091f0313030507050305010b0505030b010503010300 45224418560126902 4638384300 17918931824781466 10128851384 916 768731076 9470 (by decide) (by decide) (by decide) ivLo_83.1 (by decide +kernel) (by decide +kernel) sm_27726 cb_916 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_85 : (45224427096044330 ≤ squares 28393) ∧ cover 9470 28029 28393 :=
  @advance_step 28029 28393 31 0x523011d090109070503012f0907091101110b1b0b01090109050b0b051301 45224423198511202 3897533128 17918931824781466 10128851384 916 768731076 9470 (by decide) (by decide) (by decide) ivLo_84.1 (by decide +kernel) (by decide +kernel) sm_27726 cb_916 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_86 : (45224431754612299 ≤ squares 28706) ∧ cover 9470 28393 28706 :=
  @advance_step 28393 28706 38 0x5091105010307050b0305010b0305050b05010b0901050313030d050f0d0f07050311010509 45224427096044330 4658567969 17918931824781466 10128851384 916 768731076 9470 (by decide) (by decide) (by decide) ivLo_85.1 (by decide +kernel) (by decide +kernel) sm_27726 cb_916 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_87 : (45224435947999887 ≤ squares 29091) ∧ cover 9470 28706 29091 :=
  @advance_step 28706 29091 35 0xd031905030103071d110b0f05050b07150703070f051303050d03110b050115050b04 45224431754612299 4193387588 17918931824781466 10128851384 916 768731076 9470 (by decide) (by decide) (by decide) ivLo_86.1 (by decide +kernel) (by decide +kernel) sm_27726 cb_916 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_88 : (45224440381934914 ≤ squares 29446) ∧ cover 9470 29091 29446 :=
  @advance_step 29091 29446 38 0x507050b0901090103130f0705050f0705091111070b090b0105090b05050d05090501051509 45224435947999887 4433935027 17918931824781466 10128851384 916 768731076 9470 (by decide) (by decide) (by decide) ivLo_87.1 (by decide +kernel) (by decide +kernel) sm_27726 cb_916 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_89 : (45224443798037122 ≤ squares 29832) ∧ cover 9470 29446 29832 :=
  @advance_step 29446 29832 30 0xf0d1b01050b1105210b0105150703110b0b050703011d05031911091306 45224440381934914 3416102208 17918931824781466 10128851384 916 768731076 9470 (by decide) (by decide) (by decide) ivLo_88.1 (by decide +kernel) (by decide +kernel) sm_27726 cb_916 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_90 : (45224447133350160 ≤ squares 30137) ∧ cover 9470 29832 30137 :=
  @advance_step 29832 30137 30 0x30d050305050501110b0b110f011505170b13050323010505030b0d0300 45224443798037122 3335313038 17918931824781466 10128851384 916 768731076 9470 (by decide) (by decide) (by decide) ivLo_89.1 (by decide +kernel) (by decide +kernel) sm_27726 cb_916 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_91 : (45224450077797265 ≤ squares 30441) ∧ cover 9470 30137 30441 :=
  @advance_step 30137 30441 27 0x3170b01151305110305050d150109050b110b070509050b071501 45224447133350160 2944447105 17918931824781466 10128851384 916 768731076 9470 (by decide) (by decide) (by decide) ivLo_90.1 (by decide +kernel) (by decide +kernel) sm_27726 cb_916 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_92 : (45224452963625111 ≤ squares 30715) ∧ cover 9470 30441 30715 :=
  @advance_step 30441 30715 27 0x50305070b05090b050505250f1101030d090b070b030115011107 45224450077797265 2885827846 17918931824781466 10128851384 916 768731076 9470 (by decide) (by decide) (by decide) ivLo_91.1 (by decide +kernel) (by decide +kernel) sm_27726 cb_916 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_93 : (45224455693406206 ≤ squares 30988) ∧ cover 9470 30715 30988 :=
  @advance_step 30715 30988 26 0x5051507030513110b09010905010901090b0705150709051d0b 45224452963625111 2729781095 17918931824781466 10128851384 916 768731076 9470 (by decide) (by decide) (by decide) ivLo_92.1 (by decide +kernel) (by decide +kernel) sm_27726 cb_916 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_94 : (45224458581342537 ≤ squares 31252) ∧ cover 9470 30988 31252 :=
  @advance_step 30988 31252 28 0x109050703190305010311050103070f011d090109050b0b050d0518 45224455693406206 2887936331 17918931824781466 10128851384 916 768731076 9470 (by decide) (by decide) (by decide) ivLo_93.1 (by decide +kernel) (by decide +kernel) sm_27726 cb_916 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_95 : (45224462022469261 ≤ squares 31639) ∧ cover 9470 31252 31639 :=
  @advance_step 31252 31639 34 0x1305110905130301090d03011507030747030103071513030505010b1d0503070500 45224458581342537 3441126724 17918932092414580 10902685124 987 964288809 9470 (by decide) (by decide) (by decide) ivLo_94.1 (by decide +kernel) (by decide +kernel) sm_31053 cb_987 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_96 : (45224464891639299 ≤ squares 31987) ∧ cover 9470 31639 31987 :=
  @advance_step 31639 31987 29 0x70905310f07090d09011d1105150111090b010301150b130305070503 45224462022469261 2869170038 17918932092414580 10902685124 987 964288809 9470 (by decide) (by decide) (by decide) ivLo_95.1 (by decide +kernel) (by decide +kernel) sm_31053 cb_987 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_97 : (45224467798471026 ≤ squares 32283) ∧ cover 9470 31987 32283 :=
  @advance_step 31987 32283 30 0x3050d0313090b0105090d0f011501110905050705030105150111050b03 45224464891639299 2906831727 17918932092414580 10902685124 987 964288809 9470 (by decide) (by decide) (by decide) ivLo_96.1 (by decide +kernel) (by decide +kernel) sm_31053 cb_987 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_98 : (45224471315943733 ≤ squares 32589) ∧ cover 9470 32283 32589 :=
  @advance_step 32283 32589 37 0x705030501170301170305050b0b17010b05090109130305010503050b0d03010b0503010d 45224467798471026 3517472707 17918932092414580 10902685124 987 964288809 9470 (by decide) (by decide) (by decide) ivLo_97.1 (by decide +kernel) (by decide +kernel) sm_31053 cb_987 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_99 : (45224474480373267 ≤ squares 32967) ∧ cover 9470 32589 32967 :=
  @advance_step 32589 32967 34 0xf01050f05011511190305011b010307050307151d0103050d0521050d0b0901050d 45224471315943733 3164429534 17918932092414580 10902685124 987 964288809 9470 (by decide) (by decide) (by decide) ivLo_98.1 (by decide +kernel) (by decide +kernel) sm_31053 cb_987 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_100 : (45224477580195946 ≤ squares 33316) ∧ cover 9470 32967 33316 :=
  @advance_step 32967 33316 34 0x90b0127170b07030709011109011d05050f07090111030b0705090d0505030b0101 45224474480373267 3099822679 17918932092414580 10902685124 987 964288809 9470 (by decide) (by decide) (by decide) ivLo_99.1 (by decide +kernel) (by decide +kernel) sm_31053 cb_987 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_101 : (45224481234643500 ≤ squares 33665) ∧ cover 9470 33316 33665 :=
  @advance_step 33316 33665 41 0x50307050301030b010901050307050f0d0307110905070907031d0d03050b0d11050301030b010b00 45224477580195946 3654447554 17918932092414580 10902685124 987 964288809 9470 (by decide) (by decide) (by decide) ivLo_100.1 (by decide +kernel) (by decide +kernel) sm_31053 cb_987 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_102 : (45224484460945584 ≤ squares 34087) ∧ cover 9470 33665 34087 :=
  @advance_step 33665 34087 37 0x31105010b151d05130305070b11031107050515010f010b0511030109050109110709170d 45224481234643500 3226302084 17918932092414580 10902685124 987 964288809 9470 (by decide) (by decide) (by decide) ivLo_101.1 (by decide +kernel) (by decide +kernel) sm_31053 cb_987 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_103 : (45224487525036313 ≤ squares 34468) ∧ cover 9470 34087 34468 :=
  @advance_step 34087 34468 36 0x11090711150b0105090d0907050901030d0905050105150d03011b0b0b0109050b010323 45224484460945584 3064090729 17918932092414580 10902685124 987 964288809 9470 (by decide) (by decide) (by decide) ivLo_102.1 (by decide +kernel) (by decide +kernel) sm_31053 cb_987 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_104 : (45224490610352412 ≤ squares 34839) ∧ cover 9470 34468 34839 :=
  @advance_step 34468 34839 37 0xb19110301090709071109050705050f01111105030b010521050511050109010b030b0100 45224487525036313 3085316099 17918932092414580 10902685124 987 964288809 9470 (by decide) (by decide) (by decide) ivLo_103.1 (by decide +kernel) (by decide +kernel) sm_31053 cb_987 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_105 : (45224494428903929 ≤ squares 35335) ∧ cover 9470 34839 35335 :=
  @advance_step 34839 35335 47 0x305051309010b09051705131d0b0503070b0b0503070905010b09050117032911010b0913050f0d05051501030101 45224490610352412 3818551517 17918932202969422 11700376842 1065 1209578841 9470 (by decide) (by decide) (by decide) ivLo_104.1 (by decide +kernel) (by decide +kernel) sm_34779 cb_1065 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_106 : (45224497670509319 ≤ squares 35823) ∧ cover 9470 35335 35823 :=
  @advance_step 35335 35823 41 0x50103190b05050f013305350d05030111031905030103050b010f1d0b01090d030b05070b11090d03 45224494428903929 3241605390 17918932202969422 11700376842 1065 1209578841 9470 (by decide) (by decide) (by decide) ivLo_105.1 (by decide +kernel) (by decide +kernel) sm_34779 cb_1065 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_107 : (45224500830327494 ≤ squares 36249) ∧ cover 9470 35823 36249 :=
  @advance_step 35823 36249 41 0xb0b07110319090d051501090d09050517130301030705090507050b11090b0b011109050b0b010507 45224497670509319 3159818175 17918932202969422 11700376842 1065 1209578841 9470 (by decide) (by decide) (by decide) ivLo_106.1 (by decide +kernel) (by decide +kernel) sm_34779 cb_1065 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_108 : (45224503914259850 ≤ squares 36674) ∧ cover 9470 36249 36674 :=
  @advance_step 36249 36674 41 0x1109050715070b030b070307090b010319030d0503010905112b050913090115050507050f07050b01 45224500830327494 3083932356 17918932202969422 11700376842 1065 1209578841 9470 (by decide) (by decide) (by decide) ivLo_107.1 (by decide +kernel) (by decide +kernel) sm_34779 cb_1065 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_109 : (45224507296947513 ≤ squares 37100) ∧ cover 9470 36674 37100 :=
  @advance_step 36674 37100 46 0x9190307091101050905110519030b010503050b010b09050d090d0b0b0f010305010b050b091107030b05070502 45224503914259850 3382687663 17918932202969422 11700376842 1065 1209578841 9470 (by decide) (by decide) (by decide) ivLo_108.1 (by decide +kernel) (by decide +kernel) sm_34779 cb_1065 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_110 : (45224510663198433 ≤ squares 37578) ∧ cover 9470 37100 37578 :=
  @advance_step 37100 37578 47 0x103050b0109070b050305070305130f05110d0b110905010311010f0703011d03130913050f010907090b130f0510 45224507296947513 3366250920 17918932202969422 11700376842 1065 1209578841 9470 (by decide) (by decide) (by decide) ivLo_109.1 (by decide +kernel) (by decide +kernel) sm_34779 cb_1065 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_111 : (45224513529994008 ≤ squares 38068) ∧ cover 9470 37578 38068 :=
  @advance_step 37578 38068 41 0x5071b0d030103130305052b090709070907050f11010b0f01211d1105011b050705090d0b0f010900 45224510663198433 2866795575 17918932202969422 11700376842 1065 1209578841 9470 (by decide) (by decide) (by decide) ivLo_110.1 (by decide +kernel) (by decide +kernel) sm_34779 cb_1065 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_112 : (45224516055432973 ≤ squares 38496) ∧ cover 9470 38068 38496 :=
  @advance_step 38068 38496 37 0x10503010f250f051311030105030d030b05070b1501050b1103070505090d031d051d0d00 45224513529994008 2525438965 17918932202969422 11700376842 1065 1209578841 9470 (by decide) (by decide) (by decide) ivLo_111.1 (by decide +kernel) (by decide +kernel) sm_34779 cb_1065 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_113 : (45224518592725504 ≤ squares 38881) ∧ cover 9470 38496 38881 :=
  @advance_step 38496 38881 38 0x505090b050b110b070f110109070509010307050f05010f010b0911010509170105030d2904 45224516055432973 2537292531 17918932202969422 11700376842 1065 1209578841 9470 (by decide) (by decide) (by decide) ivLo_112.1 (by decide +kernel) (by decide +kernel) sm_34779 cb_1065 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_114 : (45224521145495420 ≤ squares 39276) ∧ cover 9470 38881 39276 :=
  @advance_step 38881 39276 39 0x901050301090709070911010311050d0505030507091f03011103190f050b05130901030d0b09 45224518592725504 2552769916 17918932202969422 11700376842 1065 1209578841 9470 (by decide) (by decide) (by decide) ivLo_113.1 (by decide +kernel) (by decide +kernel) sm_34779 cb_1065 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_115 : (45224524089795659 ≤ squares 39787) ∧ cover 9470 39276 39787 :=
  @advance_step 39276 39787 46 0x9070b0f05070905170703071b07030b190b050b0913090105032509070313090b0d090103070f011105030b0710 45224521145495420 2944300239 17918932352002803 12199541709 1149 1517258304 9470 (by decide) (by decide) (by decide) ivLo_114.1 (by decide +kernel) (by decide +kernel) sm_38952 cb_1149 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_116 : (45224527024897101 ≤ squares 40269) ∧ cover 9470 39787 40269 :=
  @advance_step 39787 40269 47 0xb03051113030b070509011501030b0b050517170105110313050307110f071b0d0305070505090501090105150703 45224524089795659 2935101442 17918932352002803 12199541709 1149 1517258304 9470 (by decide) (by decide) (by decide) ivLo_115.1 (by decide +kernel) (by decide +kernel) sm_38952 cb_1149 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_117 : (45224529460295111 ≤ squares 40763) ∧ cover 9470 40269 40763 :=
  @advance_step 40269 40763 40 0x3070b1d090103350109110b050705110f0b01090b070505030b0b19030103231903050735050507 45224527024897101 2435398010 17918932352002803 12199541709 1149 1517258304 9470 (by decide) (by decide) (by decide) ivLo_116.1 (by decide +kernel) (by decide +kernel) sm_38952 cb_1149 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_118 : (45224531902724138 ≤ squares 41182) ∧ cover 9470 40763 41182 :=
  @advance_step 40763 41182 41 0x10f0b0501090d031f03130503070f050511130b0b09050517050d030b0d0301050b0503050b0d0f07 45224529460295111 2442429027 17918932352002803 12199541709 1149 1517258304 9470 (by decide) (by decide) (by decide) ivLo_117.1 (by decide +kernel) (by decide +kernel) sm_38952 cb_1149 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_119 : (45224534412488656 ≤ squares 41611) ∧ cover 9470 41182 41611 :=
  @advance_step 41182 41611 43 0x10505030d1d0503110105050f0b0b0d091d010b0901051705090721110b05050d090103050709010b0500 45224531902724138 2509764518 17918932352002803 12199541709 1149 1517258304 9470 (by decide) (by decide) (by decide) ivLo_118.1 (by decide +kernel) (by decide +kernel) sm_38952 cb_1149 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_120 : (45224537039976819 ≤ squares 42062) ∧ cover 9470 41611 42062 :=
  @advance_step 41611 42062 46 0x11130301030d0f010b09010305050d0f07050305070f0b01051d0307170509011507091f050b090703050d050305 45224534412488656 2627488163 17918932352002803 12199541709 1149 1517258304 9470 (by decide) (by decide) (by decide) ivLo_119.1 (by decide +kernel) (by decide +kernel) sm_38952 cb_1149 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_121 : (45224539888899430 ≤ squares 42546) ∧ cover 9470 42062 42546 :=
  @advance_step 42062 42546 51 0x170907030d050301030507050317010305050b050d090b05070f0705090117110b03010b0b03050501090b11071d0b05090108 45224537039976819 2848922611 17918932352002803 12199541709 1149 1517258304 9470 (by decide) (by decide) (by decide) ivLo_120.1 (by decide +kernel) (by decide +kernel) sm_38952 cb_1149 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_122 : (45224542780447945 ≤ squares 43084) ∧ cover 9470 42546 43084 :=
  @advance_step 42546 43084 53 0x30b010b1105090d090b05070905070515012303050b0109071703050d050f0705090709050103070505091105011d150b05010b0a 45224539888899430 2891548515 17918932352002803 12199541709 1149 1517258304 9470 (by decide) (by decide) (by decide) ivLo_121.1 (by decide +kernel) (by decide +kernel) sm_38952 cb_1149 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_123 : (45224545171529321 ≤ squares 43644) ∧ cover 9470 43084 43644 :=
  @advance_step 43084 43644 45 0x50d030109050b01031d0117110b051705090d0f070301053b09010515070b09170d0f050b0b1107110f0d0908 45224542780447945 2391081376 17918932352002803 12199541709 1149 1517258304 9470 (by decide) (by decide) (by decide) ivLo_122.1 (by decide +kernel) (by decide +kernel) sm_38952 cb_1149 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_124 : (45224548070542374 ≤ squares 44240) ∧ cover 9470 43644 44240 :=
  @advance_step 43644 44240 56 0xd03010b09070b1b01050307090b010f0b050b0b0105031305030d030501090709131501150d3307030103010311051f0305131507090104 45224545171529321 2899013053 17918932406055824 12746391231 1239 1903227876 9470 (by decide) (by decide) (by decide) ivLo_123.1 (by decide +kernel) (by decide +kernel) sm_43626 cb_1239 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_125 : (45224550843037632 ≤ squares 44835) ∧ cover 9470 44240 44835 :=
  @advance_step 44240 44835 55 0x90b070b0301110b0b1109010b0319050305070901031d070f0d050503010b0b050305071d031f1b0501090d05390b0105030103050708 45224548070542374 2772495258 17918932406055824 12746391231 1239 1903227876 9470 (by decide) (by decide) (by decide) ivLo_124.1 (by decide +kernel) (by decide +kernel) sm_43626 cb_1239 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_126 : (45224553445915275 ≤ squares 45419) ∧ cover 9470 44835 45419 :=
  @advance_step 44835 45419 53 0x90d0b0f110103070901090d030711030b0d230509011115010503050123050f07270513030b0703050d0b09070f05070b0f070303 45224550843037632 2602877643 17918932406055824 12746391231 1239 1903227876 9470 (by decide) (by decide) (by decide) ivLo_125.1 (by decide +kernel) (by decide +kernel) sm_43626 cb_1239 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_127 : (45224555791538539 ≤ squares 45983) ∧ cover 9470 45419 45983 :=
  @advance_step 45419 45983 49 0x70b05030531051105090b0705030103250b0305050d1d09050d0305071109110d0901110b030b07091305050929050507 45224553445915275 2345623264 17918932406055824 12746391231 1239 1903227876 9470 (by decide) (by decide) (by decide) ivLo_126.1 (by decide +kernel) (by decide +kernel) sm_43626 cb_1239 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_128 : (45224557941949782 ≤ squares 46503) ∧ cover 9470 45983 46503 :=
  @advance_step 45983 46503 46 0x90b050d050305011b0b111d010b0911010515050109170709130b030109110505071d030501110b090115051f05 45224555791538539 2150411243 17918932406055824 12746391231 1239 1903227876 9470 (by decide) (by decide) (by decide) ivLo_127.1 (by decide +kernel) (by decide +kernel) sm_43626 cb_1239 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_129 : (45224559911754947 ≤ squares 46991) ∧ cover 9470 46503 46991 :=
  @advance_step 46503 46991 43 0x170d110b0b09050715010901050323010b05031303130b0305010f0d0503050d1109010f050709190b0303 45224557941949782 1969805165 17918932406055824 12746391231 1239 1903227876 9470 (by decide) (by decide) (by decide) ivLo_128.1 (by decide +kernel) (by decide +kernel) sm_43626 cb_1239 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_130 : (45224561839734158 ≤ squares 47448) ∧ cover 9470 46991 47448 :=
  @advance_step 46991 47448 43 0x90b01091101051109010b1507050503050709110d0f0d111b0b0103050705030711051b01050917130301 45224559911754947 1927979211 17918932406055824 12746391231 1239 1903227876 9470 (by decide) (by decide) (by decide) ivLo_129.1 (by decide +kernel) (by decide +kernel) sm_43626 cb_1239 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_131 : (45224563775666061 ≤ squares 47904) ∧ cover 9470 47448 47904 :=
  @advance_step 47448 47904 44 0x150b0b0d0511090109050b012101031303010901111501030d09050d0907090b051309050507050503051f0a 45224561839734158 1935931903 17918932406055824 12746391231 1239 1903227876 9470 (by decide) (by decide) (by decide) ivLo_130.1 (by decide +kernel) (by decide +kernel) sm_43626 cb_1239 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_132 : (45224565502368872 ≤ squares 48372) ∧ cover 9470 47904 48372 :=
  @advance_step 47904 48372 40 0x110b0317010b11090b0b0711170305070f0519090109110b0517130505230307050b0307050f0506 45224563775666061 1726702811 17918932406055824 12746391231 1239 1903227876 9470 (by decide) (by decide) (by decide) ivLo_131.1 (by decide +kernel) (by decide +kernel) sm_43626 cb_1239 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_133 : (45224567239415038 ≤ squares 48797) ∧ cover 9470 48372 48797 :=
  @advance_step 48372 48797 41 0x5010b05030511013301030b0b01170307110311071501050503190503050105090d0b170301090d0a 45224565502368872 1737046166 17918932406055824 12746391231 1239 1903227876 9470 (by decide) (by decide) (by decide) ivLo_132.1 (by decide +kernel) (by decide +kernel) sm_43626 cb_1239 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_134 : (45224569070485443 ≤ squares 49232) ∧ cover 9470 48797 49232 :=
  @advance_step 48797 49232 44 0xb030501050f05010b110f01030705150b0b0d0503010b09050b010f13052711050b01090109170103070901 45224567239415038 1831070405 17918932406055824 12746391231 1239 1903227876 9470 (by decide) (by decide) (by decide) ivLo_133.1 (by decide +kernel) (by decide +kernel) sm_43626 cb_1239 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_135 : (45224571352133976 ≤ squares 49829) ∧ cover 9470 49232 49829 :=
  @advance_step 49232 49829 56 0xb03050b0103190905010b0f0d0f0b01031705050d0905250901090501051711030d030711030b05010f01150103170501170911010f0714 45224569070485443 2281648533 17918932472200195 13178895034 1336 2387397321 9470 (by decide) (by decide) (by decide) ivLo_134.1 (by decide +kernel) (by decide +kernel) sm_48861 cb_1336 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_136 : (45224573660083554 ≤ squares 50429) ∧ cover 9470 49829 50429 :=
  @advance_step 49829 50429 58 0x5051703050d03110703070913030d09011d03050d1d1105050f0105030709070509070f01030d0901150501210d03010905011b0d0511090b01 45224571352133976 2307949578 17918932472200195 13178895034 1336 2387397321 9470 (by decide) (by decide) (by decide) ivLo_135.1 (by decide +kernel) (by decide +kernel) sm_48861 cb_1336 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_137 : (45224575640263831 ≤ squares 51052) ∧ cover 9470 50429 51052 :=
  @advance_step 50429 51052 51 0x30b1d070311010b0515050d0f011105090709050b1f0b03050d0b110f170b1303131b050103051d0105030b0d09052301110b 45224573660083554 1980180277 17918932472200195 13178895034 1336 2387397321 9470 (by decide) (by decide) (by decide) ivLo_136.1 (by decide +kernel) (by decide +kernel) sm_48861 cb_1336 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_138 : (45224577726497023 ≤ squares 51599) ∧ cover 9470 51052 51599 :=
  @advance_step 51052 51599 55 0x50b030d0b0b110305070f0501050b0b090105030501050517150b0103010b15130313050f01090b0d030103170b050d03011525090106 45224575640263831 2086233192 17918932472200195 13178895034 1336 2387397321 9470 (by decide) (by decide) (by decide) ivLo_137.1 (by decide +kernel) (by decide +kernel) sm_48861 cb_1336 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_139 : (45224579768878405 ≤ squares 52188) ∧ cover 9470 51599 52188 :=
  @advance_step 51599 52188 55 0x1030d0905130511150b01090517050b110d030115070b0f050705150109050d0901090d05091101111b0105150703050d0b0905110507 45224577726497023 2042381382 17918932472200195 13178895034 1336 2387397321 9470 (by decide) (by decide) (by decide) ivLo_138.1 (by decide +kernel) (by decide +kernel) sm_48861 cb_1336 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_140 : (45224581619778363 ≤ squares 52780) ∧ cover 9470 52188 52780 :=
  @advance_step 52188 52780 51 0xb090d050509010b0511051b07031119030703050709010b0b05090b1f031329030709050127070b0901150705030b0d150b00 45224579768878405 1850899958 17918932472200195 13178895034 1336 2387397321 9470 (by decide) (by decide) (by decide) ivLo_139.1 (by decide +kernel) (by decide +kernel) sm_48861 cb_1336 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_141 : (45224583502171372 ≤ squares 53328) ∧ cover 9470 52780 53328 :=
  @advance_step 52780 53328 53 0x30d09110109011b05011d03070f01090b01110b030b070301090711031d0d031107050305050d110f010b05031101151303051702 45224581619778363 1882393009 17918932472200195 13178895034 1336 2387397321 9470 (by decide) (by decide) (by decide) ivLo_140.1 (by decide +kernel) (by decide +kernel) sm_48861 cb_1336 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_142 : (45224585275206097 ≤ squares 53898) ∧ cover 9470 53328 53898 :=
  @advance_step 53328 53898 51 0x50305130307110b05150705030d1b0b0111050b17030d0503050505010b030115110115130317190b03110703051303110518 45224583502171372 1773034725 17918932472200195 13178895034 1336 2387397321 9470 (by decide) (by decide) (by decide) ivLo_141.1 (by decide +kernel) (by decide +kernel) sm_48861 cb_1336 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_143 : (45224586943971527 ≤ squares 54446) ∧ cover 9470 53898 54446 :=
  @advance_step 53898 54446 49 0x50f0105030501170503050d0f070307110509071121170b0d030b0b050b13090717090b17010907051b070b0b03051100 45224585275206097 1668765430 17918932472200195 13178895034 1336 2387397321 9470 (by decide) (by decide) (by decide) ivLo_142.1 (by decide +kernel) (by decide +kernel) sm_48861 cb_1336 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_144 : (45224588548439433 ≤ squares 54973) ∧ cover 9470 54446 54973 :=
  @advance_step 54446 54973 48 0xd09071501091903071111031d0b0705050f170507031d0505130f0105050f1101030d030b050111030d030103171302 45224586943971527 1604467906 17918932472200195 13178895034 1336 2387397321 9470 (by decide) (by decide) (by decide) ivLo_143.1 (by decide +kernel) (by decide +kernel) sm_48861 cb_1336 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_145 : (45224590250520523 ≤ squares 55605) ∧ cover 9470 54973 55605 :=
  @advance_step 54973 55605 52 0xd091f050b11090d110b0f011b0b110715070301030111151f09050d09010305051d070f1309070517050b0305011b0b07110305 45224588548439433 1702081090 17918932559387382 13444639943 1441 2994716176 9470 (by decide) (by decide) (by decide) ivLo_144.1 (by decide +kernel) (by decide +kernel) sm_54724 cb_1441 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_146 : (45224592108849427 ≤ squares 56168) ∧ cover 9470 55605 56168 :=
  @advance_step 55605 56168 58 0x111107090b010505051b0b011d05050913110f0103051101030711150505070503010305070505171d0b03050d05090705030115050109010903 45224590250520523 1858328904 17918932559387382 13444639943 1441 2994716176 9470 (by decide) (by decide) (by decide) ivLo_145.1 (by decide +kernel) (by decide +kernel) sm_54724 cb_1441 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_147 : (45224593989038198 ≤ squares 56795) ∧ cover 9470 56168 56795 :=
  @advance_step 56168 56795 60 0x305051309051101090d050907031903110b01051519090103070905010b090103050d0905050d0f070905070919150b1d01030d09011b0109110702 45224592108849427 1880188771 17918932559387382 13444639943 1441 2994716176 9470 (by decide) (by decide) (by decide) ivLo_146.1 (by decide +kernel) (by decide +kernel) sm_54724 cb_1441 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_148 : (45224595982368775 ≤ squares 57445) ∧ cover 9470 56795 57445 :=
  @advance_step 56795 57445 65 0xd0f0705090511010f011b0d030b0109070911011109010b05090d0503070b0b09070b030d0b050325050305130505090b050109010b0301110f0d0f050703010b 45224593989038198 1993330577 17918932559387382 13444639943 1441 2994716176 9470 (by decide) (by decide) (by decide) ivLo_147.1 (by decide +kernel) (by decide +kernel) sm_54724 cb_1441 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_149 : (45224597927420452 ≤ squares 58152) ∧ cover 9470 57445 58152 :=
  @advance_step 57445 58152 65 0x3111101091905050307050b030d150d03190313050f0111150505070913050901030507150d05030705030b07090b0d0307032307050f0b011b0117090513090b 45224595982368775 1945051677 17918932559387382 13444639943 1441 2994716176 9470 (by decide) (by decide) (by decide) ivLo_148.1 (by decide +kernel) (by decide +kernel) sm_54724 cb_1441 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_150 : (45224599711579077 ≤ squares 58859) ∧ cover 9470 58152 58859 :=
  @advance_step 58152 58859 61 0x29010f07050f07050f0b050507110319110901150505110505191d03170109010b09050709010b090103190f0703251b0505010b050307050311010f00 45224597927420452 1784158625 17918932559387382 13444639943 1441 2994716176 9470 (by decide) (by decide) (by decide) ivLo_149.1 (by decide +kernel) (by decide +kernel) sm_54724 cb_1441 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_151 : (45224601681070608 ≤ squares 59524) ∧ cover 9470 58859 59524 :=
  @advance_step 58859 59524 69 0x30b1701030d050301150109070505090709010509073307091303050b010901090d0f070907110305050d09050705090115050109010b050b0b0313050f0703010503071d 45224599711579077 1969491531 17918932559387382 13444639943 1441 2994716176 9470 (by decide) (by decide) (by decide) ivLo_150.1 (by decide +kernel) (by decide +kernel) sm_54724 cb_1441 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_152 : (45224603492589863 ≤ squares 60276) ∧ cover 9470 59524 60276 :=
  @advance_step 59524 60276 65 0xb01051b05072701050b090505130301090105052303070b030d11090d05150721070f1d170b050b071105030d050f0705150105030715010503051d0d0503110e 45224601681070608 1811519255 17918932559387382 13444639943 1441 2994716176 9470 (by decide) (by decide) (by decide) ivLo_151.1 (by decide +kernel) (by decide +kernel) sm_54724 cb_1441 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_153 : (45224605178205168 ≤ squares 60986) ∧ cover 9470 60276 60986 :=
  @advance_step 60276 60986 62 0x709050d0301030b01090111092509110d05090103130305070f0d0911010901090507050503050b310b050b0b032307050f0d0f0d09130905050d17030c 45224603492589863 1685615305 17918932559387382 13444639943 1441 2994716176 9470 (by decide) (by decide) (by decide) ivLo_152.1 (by decide +kernel) (by decide +kernel) sm_54724 cb_1441 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_154 : (45224606745301770 ≤ squares 61663) ∧ cover 9470 60986 61663 :=
  @advance_step 60986 61663 59 0x5070505030d03051315010505031707030d05030b01051517070515010f050d030501210507150715070b290f01090b0715072105070b0313050e 45224605178205168 1567096602 17918932559387382 13444639943 1441 2994716176 9470 (by decide) (by decide) (by decide) ivLo_153.1 (by decide +kernel) (by decide +kernel) sm_54724 cb_1441 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_155 : (45224608485279174 ≤ squares 62470) ∧ cover 9470 61663 62470 :=
  @advance_step 61663 62470 67 0x723050f111f0313030b07030117270d0505050901111b01030501091311090d0305071505070b0305010b050b0f05111d0709110511051f17051505050d0f05070503 45224606745301770 1739977404 17918932613792290 13784524517 1554 3756464100 9470 (by decide) (by decide) (by decide) ivLo_154.1 (by decide +kernel) (by decide +kernel) sm_61290 cb_1554 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_156 : (45224610106991798 ≤ squares 63205) ∧ cover 9470 62470 63205 :=
  @advance_step 62470 63205 64 0x1111d11030d0905110505071b012701030109011d09010511051703070917071109110b07090b07150d0317050d0505090d050509110d09051905030d050302 45224608485279174 1621712624 17918932613792290 13784524517 1554 3756464100 9470 (by decide) (by decide) (by decide) ivLo_155.1 (by decide +kernel) (by decide +kernel) sm_61290 cb_1554 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_157 : (45224611913646325 ≤ squares 63907) ∧ cover 9470 63205 63907 :=
  @advance_step 63205 63907 73 0x52505030b010f0d0503050b070b1105090709050505011103070901110b0503050109010911110705051505050d050313031101090b05010b0905070509050d03010b11031d051d05 45224610106991798 1806654527 17918932613792290 13784524517 1554 3756464100 9470 (by decide) (by decide) (by decide) ivLo_156.1 (by decide +kernel) (by decide +kernel) sm_61290 cb_1554 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_158 : (45224613412239479 ≤ squares 64708) ∧ cover 9470 63907 64708 :=
  @advance_step 63907 64708 62 0xd0b03011b0505070307090b01090d270d09051d010b051d0311072705070f01110307210507051b010f0d03011b0d11090d0319030d050509131b130f05 45224611913646325 1498593154 17918932613792290 13784524517 1554 3756464100 9470 (by decide) (by decide) (by decide) ivLo_157.1 (by decide +kernel) (by decide +kernel) sm_61290 cb_1554 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_159 : (45224614829968094 ≤ squares 65388) ∧ cover 9470 64708 65388 :=
  @advance_step 64708 65388 60 0x90d0319030d0f05110109111909130305010313050b0503070901091107091303010f07051b110d09050111090b010511031f05110901110f1d0700 45224613412239479 1417728615 17918932613792290 13784524517 1554 3756464100 9470 (by decide) (by decide) (by decide) ivLo_158.1 (by decide +kernel) (by decide +kernel) sm_61290 cb_1554 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_160 : (45224616312487492 ≤ squares 66046) ∧ cover 9470 65388 66046 :=
  @advance_step 65388 66046 64 0x30723090111050515010515110d0f070301050311130b0f1d010901030505010b091305030d030b07090b05010f05050703010f0115111d01090d0305050d04 45224614829968094 1482519398 17918932613792290 13784524517 1554 3756464100 9470 (by decide) (by decide) (by decide) ivLo_159.1 (by decide +kernel) (by decide +kernel) sm_61290 cb_1554 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_161 : (45224617650198163 ≤ squares 66749) ∧ cover 9470 66046 66749 :=
  @advance_step 66046 66749 59 0x9050b070b030d1d090d0b0f07050f010f0b0703050d0907170305071111091305030b010b03052307151f111d0b050307171b01030d050b031300 45224616312487492 1337710671 17918932613792290 13784524517 1554 3756464100 9470 (by decide) (by decide) (by decide) ivLo_160.1 (by decide +kernel) (by decide +kernel) sm_61290 cb_1554 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_162 : (45224618939663768 ≤ squares 67397) ∧ cover 9470 66749 67397 :=
  @advance_step 66749 67397 58 0x151305031f110f01090d0f0b0103011501050b0b030b0109071117050b030705090b1119030d0901030b07031d05050d090109130b0b051b0b01 45224617650198163 1289465605 17918932613792290 13784524517 1554 3756464100 9470 (by decide) (by decide) (by decide) ivLo_161.1 (by decide +kernel) (by decide +kernel) sm_61290 cb_1554 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_163 : (45224620336205741 ≤ squares 68035) ∧ cover 9470 67397 68035 :=
  @advance_step 67397 68035 64 0x1d05070b05030d030501031909070f0d090d090b050b05050d0301050907090d09131b130b0b050b090109070b0905070b0b0503070317050d03010509010901 45224618939663768 1396541973 17918932613792290 13784524517 1554 3756464100 9470 (by decide) (by decide) (by decide) ivLo_162.1 (by decide +kernel) (by decide +kernel) sm_61290 cb_1554 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_164 : (45224621554573357 ≤ squares 68739) ∧ cover 9470 68035 68739 :=
  @advance_step 68035 68739 57 0x70f010b0b030d091305150d0f0d170307090d050901050503170103052509111315111d0111150b0705030123090d051b010b0b0f0b050b05 45224620336205741 1218367616 17918932613792290 13784524517 1554 3756464100 9470 (by decide) (by decide) (by decide) ivLo_163.1 (by decide +kernel) (by decide +kernel) sm_61290 cb_1554 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_165 : (45224623018877281 ≤ squares 69534) ∧ cover 9470 68739 69534 :=
  @advance_step 68739 69534 70 0x10301090705030511070317010b0503071d0313033103010907050b110503011b0b01050f07092305051d01090709071d0f1309070503010509010f290105150d0503110503 45224621554573357 1464303924 17918932649460863 14070864711 1676 4711998736 9470 (by decide) (by decide) (by decide) ivLo_164.1 (by decide +kernel) (by decide +kernel) sm_68644 cb_1676 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_166 : (45224624346757511 ≤ squares 70308) ∧ cover 9470 69534 70308 :=
  @advance_step 69534 70308 65 0x71115070307050f05010f01030d050f010f0103050b130b05090b1309050103051f110901110b151101090d0301050b1d0b030115011b0b050d0f071d1d231104 45224623018877281 1327880230 17918932649460863 14070864711 1676 4711998736 9470 (by decide) (by decide) (by decide) ivLo_165.1 (by decide +kernel) (by decide +kernel) sm_68644 cb_1676 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_167 : (45224625707908312 ≤ squares 71026) ∧ cover 9470 70308 71026 :=
  @advance_step 70308 71026 68 0xb0b01050901090b05010b0f01050b090b01090d030501111d090d0f170b0715130305110b05010b11050901150b0715050b01051501050b09051d0b0105151705070300 45224624346757511 1361150801 17918932649460863 14070864711 1676 4711998736 9470 (by decide) (by decide) (by decide) ivLo_166.1 (by decide +kernel) (by decide +kernel) sm_68644 cb_1676 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_168 : (45224627061409471 ≤ squares 71777) ∧ cover 9470 71026 71777 :=
  @advance_step 71026 71777 69 0xf1315050103070515070f0d230317050b010b091713030501110905070905010b0901170305050501050301091705170103070b0317111303050705030d091d070b09130c 45224625707908312 1353501159 17918932649460863 14070864711 1676 4711998736 9470 (by decide) (by decide) (by decide) ivLo_167.1 (by decide +kernel) (by decide +kernel) sm_68644 cb_1676 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_169 : (45224628406692145 ≤ squares 72541) ∧ cover 9470 71777 72541 :=
  @advance_step 71777 72541 70 0x1d05030b0b01051d0925030b0d0b031705130905010f01150103010925030105151d050109010b031305030b0b130505030b070f05070f07090b05010b050b05050f0b01110b 45224627061409471 1345282674 17918932649460863 14070864711 1676 4711998736 9470 (by decide) (by decide) (by decide) ivLo_168.1 (by decide +kernel) (by decide +kernel) sm_68644 cb_1676 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_170 : (45224629667324010 ≤ squares 73318) ∧ cover 9470 72541 73318 :=
  @advance_step 72541 73318 67 0x50b0d110f052f07270705051d0b0f011103011105030b13030d05030b05070b03050703050b01092305131d03170505070b050b090501090b01031305032311070305 45224628406692145 1260631865 17918932649460863 14070864711 1676 4711998736 9470 (by decide) (by decide) (by decide) ivLo_169.1 (by decide +kernel) (by decide +kernel) sm_68644 cb_1676 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_171 : (45224630864777753 ≤ squares 74062) ∧ cover 9470 73318 74062 :=
  @advance_step 73318 74062 65 0x313050311190b0907031f090d05090709011703230b0d0517050b09050b01051507051703010907050b0907051105052105050b05130b031d0709050109130308 45224629667324010 1197453743 17918932649460863 14070864711 1676 4711998736 9470 (by decide) (by decide) (by decide) ivLo_170.1 (by decide +kernel) (by decide +kernel) sm_68644 cb_1676 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_172 : (45224632110588978 ≤ squares 74783) ∧ cover 9470 74062 74783 :=
  @advance_step 74062 74783 69 0x709010b0f0109010305070b211d0b010b090d0505091303050b0111111103071505011b01030d05031d05050d03050715190b09050103070b09050109050b1d01050f0508 45224630864777753 1245811225 17918932649460863 14070864711 1676 4711998736 9470 (by decide) (by decide) (by decide) ivLo_171.1 (by decide +kernel) (by decide +kernel) sm_68644 cb_1676 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_173 : (45224633296260456 ≤ squares 75549) ∧ cover 9470 74783 75549 :=
  @advance_step 74783 75549 67 0x1050505090717290517030109010b090d050907050f110b070f0d0b030505010f0b0b01050b0f1719032503070b03013311070305130505030d0307030d0b0305170d 45224632110588978 1185671478 17918932649460863 14070864711 1676 4711998736 9470 (by decide) (by decide) (by decide) ivLo_172.1 (by decide +kernel) (by decide +kernel) sm_68644 cb_1676 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_174 : (45224634458949826 ≤ squares 76294) ∧ cover 9470 75549 76294 :=
  @advance_step 75549 76294 67 0x515010503050b11052b0301091105130307090127071b0103050105030b190305111d0d0f130b170305050705170b090b01030d050313050b0b0901051b05050d0303 45224633296260456 1162689370 17918932649460863 14070864711 1676 4711998736 9470 (by decide) (by decide) (by decide) ivLo_173.1 (by decide +kernel) (by decide +kernel) sm_68644 cb_1676 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_175 : (45224635513580455 ≤ squares 77040) ∧ cover 9470 76294 77040 :=
  @advance_step 76294 77040 62 0x5050d0b1b010b051705051709011709050109111303050d03130f131105050f011117030511111101031107030d05050907151101110f07090117091d08 45224634458949826 1054630629 17918932649460863 14070864711 1676 4711998736 9470 (by decide) (by decide) (by decide) ivLo_174.1 (by decide +kernel) (by decide +kernel) sm_68644 cb_1676 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_176 : (45224636896362760 ≤ squares 77897) ∧ cover 9470 77040 77897 :=
  @advance_step 77040 77897 83 0x19030d09190b030d090b0d030b070305010b090105150b0513030513030d0305050501050f0507031101090105170f0b01210507090703070f05190b090103010b050301170b0913030d0b0323070b0b150500 45224635513580455 1382782305 17918932701404382 14272256749 1808 5910688161 9470 (by decide) (by decide) (by decide) ivLo_175.1 (by decide +kernel) (by decide +kernel) sm_76881 cb_1808 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_177 : (45224638166254531 ≤ squares 78825) ∧ cover 9470 77897 78825 :=
  @advance_step 77897 78825 78 0xd050505030501290f07050905250305130f0d090505010f0b011505010b09070b1b010919211305170503051105111107031909010b0505030511010f1315130907090d09070f05071111031d01 45224636896362760 1269891771 17918932701404382 14272256749 1808 5910688161 9470 (by decide) (by decide) (by decide) ivLo_176.1 (by decide +kernel) (by decide +kernel) sm_76881 cb_1808 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_178 : (45224639391057093 ≤ squares 79697) ∧ cover 9470 78825 79697 :=
  @advance_step 78825 79697 77 0x30103110b170103050703070b091101090b05250b1d1105030b0b01030d0b09070b030d09071103050d1109011b07050515050103070515070f17130307290901230b09110703010913030d0d 45224638166254531 1224802562 17918932701404382 14272256749 1808 5910688161 9470 (by decide) (by decide) (by decide) ivLo_177.1 (by decide +kernel) (by decide +kernel) sm_76881 cb_1808 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_179 : (45224640543661483 ≤ squares 80559) ∧ cover 9470 79697 80559 :=
  @advance_step 79697 80559 74 0x13090d15010f01150111151311050f050b0b07150705090b0b0501090b010f0d03050d0301051d031d05130b1115010907050517031f03010b0f05050d03010b050503010917070b3901 45224639391057093 1152604390 17918932701404382 14272256749 1808 5910688161 9470 (by decide) (by decide) (by decide) ivLo_178.1 (by decide +kernel) (by decide +kernel) sm_76881 cb_1808 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_180 : (45224641779325315 ≤ squares 81387) ∧ cover 9470 80559 81387 :=
  @advance_step 80559 81387 81 0x10b0503050b17070509012905091303010f070905190b11030d05051501030109070301030b0b19091303050505010b210d0f010b09050d0503010f0b0109170b0d03010305010b051501050907031f07 45224640543661483 1235663832 17918932701404382 14272256749 1808 5910688161 9470 (by decide) (by decide) (by decide) ivLo_179.1 (by decide +kernel) (by decide +kernel) sm_76881 cb_1808 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_181 : (45224643017903862 ≤ squares 82296) ∧ cover 9470 81387 82296 :=
  @advance_step 81387 82296 83 0xb05130305070301090d03050b07090b010937050f0b010509070301031d01030d090505010911010f0d0f050715111903070b0b091303010b0b05031101090709072905030501030d0509072d0511110b070d 45224641779325315 1238578547 17918932701404382 14272256749 1808 5910688161 9470 (by decide) (by decide) (by decide) ivLo_180.1 (by decide +kernel) (by decide +kernel) sm_76881 cb_1808 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_182 : (45224644156995508 ≤ squares 83228) ∧ cover 9470 82296 83228 :=
  @advance_step 82296 83228 78 0x5010b031927130f07030b0507030b170d05050f111719090b0105230917010b0505051103011b010301152905110d050307091303050109110115070505030b010505231b050d0b0901091f0504 45224643017903862 1139091646 17918932701404382 14272256749 1808 5910688161 9470 (by decide) (by decide) (by decide) ivLo_181.1 (by decide +kernel) (by decide +kernel) sm_76881 cb_1808 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_183 : (45224645200460227 ≤ squares 84105) ∧ cover 9470 83228 84105 :=
  @advance_step 83228 84105 73 0x15050105051d0517030d1d050b09070b11030b0d0913150d030b1711010f0b19090b011103070b050b0f0103132713050b0905050507050905010905190f011b0b190301090d090102 45224644156995508 1043464719 17918932701404382 14272256749 1808 5910688161 9470 (by decide) (by decide) (by decide) ivLo_182.1 (by decide +kernel) (by decide +kernel) sm_76881 cb_1808 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_184 : (45224646223033191 ≤ squares 84925) ∧ cover 9470 84105 84925 :=
  @advance_step 84105 84925 73 0x5290109011d0f010f0519090d050b050b0305110d05031101271d071109010b0503110d030507050505090d0509010b1b011b01030507230f07090501090b0709010f13050503050f 45224645200460227 1022572964 17918932701404382 14272256749 1808 5910688161 9470 (by decide) (by decide) (by decide) ivLo_183.1 (by decide +kernel) (by decide +kernel) sm_76881 cb_1808 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_185 : (45224647225426172 ≤ squares 85746) ∧ cover 9470 84925 85746 :=
  @advance_step 84925 85746 73 0xf05070b15010511030b05010b05031305151107050319110f01030709010f1d0b05011b01110905250b03050705090b0105210b0d0b0b0509010305130b0b09050b110b0109050d15 45224646223033191 1002392981 17918932701404382 14272256749 1808 5910688161 9470 (by decide) (by decide) (by decide) ivLo_184.1 (by decide +kernel) (by decide +kernel) sm_76881 cb_1808 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_186 : (45224648208280909 ≤ squares 86567) ∧ cover 9470 85746 86567 :=
  @advance_step 85746 86567 73 0x1505011507090d0905070b11090d090709010b030109110b0d0301031105050705031d07030d0307091105050d03011b0507270109050b07390115050d2305030505010901170b1d04 45224647225426172 982854737 17918932701404382 14272256749 1808 5910688161 9470 (by decide) (by decide) (by decide) ivLo_185.1 (by decide +kernel) (by decide +kernel) sm_76881 cb_1808 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_187 : (45224649328652934 ≤ squares 87560) ∧ cover 9470 86567 87560 :=
  @advance_step 86567 87560 85 0x1030505010f0505011109071d0905050d031317150d05030d050b031303011b01091705011b010f0b010b03130b1507031701110b0b09070b090103350703050705171d0b030d090d090711030b2f011b0b070505 45224648208280909 1120372025 17918932735200728 14443192791 1949 7414243236 9470 (by decide) (by decide) (by decide) ivLo_186.1 (by decide +kernel) (by decide +kernel) sm_86106 cb_1949 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_188 : (45224650310115139 ≤ squares 88520) ∧ cover 9470 87560 88520 :=
  @advance_step 87560 88520 76 0xd0515010523030b0d1127010905130b1b0111030d0b2107270b170d091f110b0301090d030b010f0b0d05170503070f1315070503190f070311011103050703071505010901050917010316 45224649328652934 981462205 17918932735200728 14443192791 1949 7414243236 9470 (by decide) (by decide) (by decide) ivLo_187.1 (by decide +kernel) (by decide +kernel) sm_86106 cb_1949 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_189 : (45224651257993747 ≤ squares 89379) ∧ cover 9470 88520 89379 :=
  @advance_step 88520 89379 75 0x7210b0d091303071705030d03050d230f0d030505050d030b010b050913030705050317110d110f050d09050507091701030103050105031117050b07270d030103050721010f01291702 45224650310115139 947878608 17918932735200728 14443192791 1949 7414243236 9470 (by decide) (by decide) (by decide) ivLo_188.1 (by decide +kernel) (by decide +kernel) sm_86106 cb_1949 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_190 : (45224652312036212 ≤ squares 90226) ∧ cover 9470 89379 90226 :=
  @advance_step 89379 90226 85 0xd030105030d090d15050d110f01030705150703010503050b05050d03130f0507090105171109050b01090b0d030b07053f07090109010313050f070301051703011b050501050b090d1109050b0d030d05050501 45224651257993747 1054042465 17918932735200728 14443192791 1949 7414243236 9470 (by decide) (by decide) (by decide) ivLo_189.1 (by decide +kernel) (by decide +kernel) sm_86106 cb_1949 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_191 : (45224653296311623 ≤ squares 91187) ∧ cover 9470 90226 91187 :=
  @advance_step 90226 91187 81 0x13030501090109010515010f012d0d090b070b05170f0d0503050d170f0507090111090525111505051101110b05090b01110f230d0301030b0b1107031d011d0301031105010b0527170709070f070b00 45224652312036212 984275411 17918932735200728 14443192791 1949 7414243236 9470 (by decide) (by decide) (by decide) ivLo_190.1 (by decide +kernel) (by decide +kernel) sm_86106 cb_1949 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_192 : (45224654189571094 ≤ squares 92104) ∧ cover 9470 91187 92104 :=
  @advance_step 91187 92104 75 0x51909071705051b010503050703110b230519030d0901030513090d031315070b112107091d070503011d0b0f0d051d03010313090b0d0305050703012315050505071d030505071d0505 45224653296311623 893259471 17918932735200728 14443192791 1949 7414243236 9470 (by decide) (by decide) (by decide) ivLo_191.1 (by decide +kernel) (by decide +kernel) sm_86106 cb_1949 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_193 : (45224655194094021 ≤ squares 92953) ∧ cover 9470 92104 92953 :=
  @advance_step 92104 92953 86 0x90d051505190301030711090b070901090b05070f0d05090705090109010b0905010b031d0b0b0109052b030d090b05011b0b050b010b03010307050503050d0f050d1b110705030505010f0d090103130917070302 45224654189571094 1004522927 17918932735200728 14443192791 1949 7414243236 9470 (by decide) (by decide) (by decide) ivLo_192.1 (by decide +kernel) (by decide +kernel) sm_86106 cb_1949 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_194 : (45224656133547164 ≤ squares 93928) ∧ cover 9470 92953 93928 :=
  @advance_step 92953 93928 82 0x901090703010f13170f0115170115130f01112d07150513110301031705130503010305010f23070b170505210705030b130301110503010901091d0b0709110b05011109050705051105052d07051b0103 45224655194094021 939453143 17918932735200728 14443192791 1949 7414243236 9470 (by decide) (by decide) (by decide) ivLo_193.1 (by decide +kernel) (by decide +kernel) sm_86106 cb_1949 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_195 : (45224657087394218 ≤ squares 94859) ∧ cover 9470 93928 94859 :=
  @advance_step 93928 94859 85 0x105030d030711030703051713030d0f0523011b0709050d090b010b030109010f1d050d0f05010505051501111b01050b03050b010f110b0717090b051f0f011d03050109130f05070f1701090d03070311070308 45224656133547164 953847054 17918932735200728 14443192791 1949 7414243236 9470 (by decide) (by decide) (by decide) ivLo_194.1 (by decide +kernel) (by decide +kernel) sm_86106 cb_1949 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_196 : (45224658077138557 ≤ squares 95825) ∧ cover 9470 94859 95825 :=
  @advance_step 94859 95825 90 0x5090109010509190905070503050531110307030d050f0b070b09070313170307030511010b09050b07090d1d0b09051707050505031105010b05090b010b17090b130305070301030b0723050b0503051f09010f19030d0f0d 45224657087394218 989744339 17918932735200728 14443192791 1949 7414243236 9470 (by decide) (by decide) (by decide) ivLo_195.1 (by decide +kernel) (by decide +kernel) sm_86106 cb_1949 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_197 : (45224659014262843 ≤ squares 96848) ∧ cover 9470 95825 96848 :=
  @advance_step 95825 96848 87 0x13030115010907090505070901051b0519030511290b0105170319091303050709070305070b0b1117170f0501051d03070b0503190901090b11010b09070b271113050919030b0b010f0b010911050505130907030b1f 45224658077138557 937124286 17918932735200728 14443192791 1949 7414243236 9470 (by decide) (by decide) (by decide) ivLo_196.1 (by decide +kernel) (by decide +kernel) sm_86106 cb_1949 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_198 : (45224660035643093 ≤ squares 98031) ∧ cover 9470 96848 98031 :=
  @advance_step 96848 98031 97 0x501150d0505110b03072303070901090103010b0f170109052911170d15012303011703010509070301170b09012303050b0b051909050105030127170111171109111909050109010517090d150721110d0301030709050d051513030d230502 45224659014262843 1021380250 17918932746193102 14611009856 2102 9300287844 9470 (by decide) (by decide) (by decide) ivLo_197.1 (by decide +kernel) (by decide +kernel) sm_96438 cb_2102 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_199 : (45224661053222016 ≤ squares 99140) ∧ cover 9470 98031 99140 :=
  @advance_step 98031 99140 99 0x103010b09050d0503190b1105030d050b1109050709010f01090103050d0301110b1b010515052305010b030115130515010b051717090111090d0b0f0b05050705090d09070311010907151303010311011b0b05170507051b230d05151317090509 45224660035643093 1017578923 17918932746193102 14611009856 2102 9300287844 9470 (by decide) (by decide) (by decide) ivLo_198.1 (by decide +kernel) (by decide +kernel) sm_96438 cb_2102 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_200 : (45224661978639348 ≤ squares 100271) ∧ cover 9470 99140 100271 :=
  @advance_step 99140 100271 92 0x31d17050d03050d0f01151305210b0705170f0b0111091f050f051303050b1305030505070f0513051b0b0105030111090b0511130b031903050703071501031909111d07150703050d050311011d1b0b1101050907091f09071708 45224661053222016 925417332 17918932746193102 14611009856 2102 9300287844 9470 (by decide) (by decide) (by decide) ivLo_199.1 (by decide +kernel) (by decide +kernel) sm_96438 cb_2102 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_201 : (45224662874258270 ≤ squares 101323) ∧ cover 9470 100271 101323 :=
  @advance_step 100271 101323 91 0x1d05050105052d0b0103050d090b01090715010301031107110b17050b090b05170d0505030d05350511050b09010b111505071d03051303131b0703111f0901090d0301050907090d090b1d050709010b0f01030d09130f050b07 45224661978639348 895618922 17918932746193102 14611009856 2102 9300287844 9470 (by decide) (by decide) (by decide) ivLo_200.1 (by decide +kernel) (by decide +kernel) sm_96438 cb_2102 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_202 : (45224663838349917 ≤ squares 102364) ∧ cover 9470 101323 102364 :=
  @advance_step 101323 102364 100 0x15070b0f01052105010907030b0d03010509130b09110d030115010509010f0b0703050b010b090d0511090703190b05030517010319090711150105030d0311070b11090b0d0f070311070b170301030d09010b050509111309070b0f050d030b050709 45224662874258270 964091647 17918932746193102 14611009856 2102 9300287844 9470 (by decide) (by decide) (by decide) ivLo_201.1 (by decide +kernel) (by decide +kernel) sm_96438 cb_2102 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_203 : (45224664659821294 ≤ squares 103510) ∧ cover 9470 102364 103510 :=
  @advance_step 102364 103510 87 0xb0d051b010b090501031d070f0d0b0f0133050d2105051d111705010307090111052305110f0d15010f011d03050b110b110d031705013b150103050d05031f030d05170307030705091303010f13090d031701091d02 45224663838349917 821471377 17918932746193102 14611009856 2102 9300287844 9470 (by decide) (by decide) (by decide) ivLo_202.1 (by decide +kernel) (by decide +kernel) sm_96438 cb_2102 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_204 : (45224665454969957 ≤ squares 104507) ∧ cover 9470 103510 104507 :=
  @advance_step 103510 104507 86 0xb05010b29110509010b1513030b010b090525030501171703050b0b011703050511011b05050d0b0b0505030109010901030b1f05090d151701031701090d112d13030b050b0b050717051507050305050703131100 45224664659821294 795148663 17918932746193102 14611009856 2102 9300287844 9470 (by decide) (by decide) (by decide) ivLo_203.1 (by decide +kernel) (by decide +kernel) sm_96438 cb_2102 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_205 : (45224666244401491 ≤ squares 105493) ∧ cover 9470 104507 105493 :=
  @advance_step 104507 105493 87 0x17110b1d0503070905050501110305070329070509010b09010f0b190517051d091921050703130b0f0b05050d0f05130b091101110317010b09050b010f0d05050503050709010311070b0f19030d1109010505090d05 45224665454969957 789431534 17918932746193102 14611009856 2102 9300287844 9470 (by decide) (by decide) (by decide) ivLo_204.1 (by decide +kernel) (by decide +kernel) sm_96438 cb_2102 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_206 : (45224667027515358 ≤ squares 106490) ∧ cover 9470 105493 106490 :=
  @advance_step 105493 106490 88 0x210109070509050d0511050305071109010b0305050b01030b1117010305110105112105010b050f35010b050f0d0505030d090d0f05070f0b07210b2f010509110519090709050d031d05050525050f0703010907050305 45224666244401491 783113867 17918932746193102 14611009856 2102 9300287844 9470 (by decide) (by decide) (by decide) ivLo_205.1 (by decide +kernel) (by decide +kernel) sm_96438 cb_2102 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_207 : (45224667752991143 ≤ squares 107499) ∧ cover 9470 106490 107499 :=
  @advance_step 106490 107499 83 0x50d03073f130503070f0d1d050311070f1107030d0b210d031101090b05010b03130b1b0d0f0103070b0f0d031905030501051d150d030115050103070b051103050b0b050103070b0905011b2f0103051d0a 45224667027515358 725475785 17918932746193102 14611009856 2102 9300287844 9470 (by decide) (by decide) (by decide) ivLo_206.1 (by decide +kernel) (by decide +kernel) sm_96438 cb_2102 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_208 : (45224668439018645 ≤ squares 108452) ∧ cover 9470 107499 108452 :=
  @advance_step 107499 108452 80 0x11070b1501110b03290703010f070f0d090505070901030711150703110111091113030d09010307110913090d0313050f0705090d030109230d030b0d051501030d05050f1705130b05031111350107 45224667752991143 686027502 17918932746193102 14611009856 2102 9300287844 9470 (by decide) (by decide) (by decide) ivLo_207.1 (by decide +kernel) (by decide +kernel) sm_96438 cb_2102 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_209 : (45224669297253600 ≤ squares 109574) ∧ cover 9470 108452 109574 :=
  @advance_step 108452 109574 102 0x1305031101091909010f01090709190503070b03051909070905110b0d171109011b01090b0501050b09070517090d0b170b09130305010901030d0505090d0503010307052305110305011507090b0b11011d1b0505052b0f0d030b07030b0d030121010304 45224668439018645 858234955 17918932775053460 14733131466 2267 11666160100 9470 (by decide) (by decide) (by decide) ivLo_208.1 (by decide +kernel) (by decide +kernel) sm_108010 cb_2267 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_210 : (45224670088300251 ≤ squares 110749) ∧ cover 9470 109574 110749 :=
  @advance_step 109574 110749 96 0x1101111d1d03050b050d0505090507030103050d09051701090b01111103050b3b130f01091309070307090d030b25151f09230d0503070b0f051d191105110509050507090d090103010901090b0d03250913032b0901151101090b07050304 45224669297253600 791046651 17918932775053460 14733131466 2267 11666160100 9470 (by decide) (by decide) (by decide) ivLo_209.1 (by decide +kernel) (by decide +kernel) sm_108010 cb_2267 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_211 : (45224670855128619 ≤ squares 111856) ∧ cover 9470 110749 111856 :=
  @advance_step 110749 111856 95 0xd0301051507090105050f110109171d07050b030d0b0b050b0325050b0b0b030103131703070311231905030d050f1d01050917010905130325050f050109050b2503050b01270b071103070505030103070911010f0d1b0105051d051103 45224670088300251 766828368 17918932775053460 14733131466 2267 11666160100 9470 (by decide) (by decide) (by decide) ivLo_210.1 (by decide +kernel) (by decide +kernel) sm_108010 cb_2267 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_212 : (45224671575597904 ≤ squares 112952) ∧ cover 9470 111856 112952 :=
  @advance_step 111856 112952 91 0xb0b050105030717110f0b17070b0f0b010f310317050d1511010b050503010b0f230513151d190521010b0901050317050501091107030105030d0905071111090d0907090705091101051d0b1513030d05031d05131501050500 45224670855128619 720469285 17918932775053460 14733131466 2267 11666160100 9470 (by decide) (by decide) (by decide) ivLo_211.1 (by decide +kernel) (by decide +kernel) sm_108010 cb_2267 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_213 : (45224672290436313 ≤ squares 114002) ∧ cover 9470 112952 114002 :=
  @advance_step 112952 114002 92 0xb050d0505090d0b0b0503072f0511090b0d03010f01091107030121190917011d17091101170b0307150d0f132101090703010f0b0127072d050d03130b0301030501050301030b07050511030501110b09010b030103050d110b0e 45224671575597904 714838409 17918932775053460 14733131466 2267 11666160100 9470 (by decide) (by decide) (by decide) ivLo_212.1 (by decide +kernel) (by decide +kernel) sm_108010 cb_2267 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_214 : (45224672953649085 ≤ squares 115064) ∧ cover 9470 114002 115064 :=
  @advance_step 114002 115064 87 0x32301050b031705191b0b0b05170b0d051109010f0703070307051d15010907090109050117030b01050f05110535050705050f1f0b1d051b0d09070b110307091d07030d0301031905030d1d1705050305170109110a 45224672290436313 663212772 17918932775053460 14733131466 2267 11666160100 9470 (by decide) (by decide) (by decide) ivLo_213.1 (by decide +kernel) (by decide +kernel) sm_108010 cb_2267 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_215 : (45224673634857186 ≤ squares 116068) ∧ cover 9470 115064 116068 :=
  @advance_step 115064 116068 91 0x50d111505010f1d011b0109070301030b0105030b05070b030d0901030501050505090705210d0f05130511090103071109070517090d1b01091d071523011105050305010905011513090b0d0b09111309011105030511130b02 45224672953649085 681208101 17918932775053460 14733131466 2267 11666160100 9470 (by decide) (by decide) (by decide) ivLo_214.1 (by decide +kernel) (by decide +kernel) sm_108010 cb_2267 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_216 : (45224674274738501 ≤ squares 117119) ∧ cover 9470 116068 117119 :=
  @advance_step 116068 117119 87 0x9071d110901030d051703070b0905130301030b07150d110f05070f0505012905090b0b1101051105112d0d1d09010301170f070b090d03050d0b1705090b07090b230d05030b0d032509010b09071109110505010914 45224673634857186 639881315 17918932775053460 14733131466 2267 11666160100 9470 (by decide) (by decide) (by decide) ivLo_215.1 (by decide +kernel) (by decide +kernel) sm_108010 cb_2267 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_217 : (45224674910782638 ≤ squares 118124) ∧ cover 9470 117119 118124 :=
  @advance_step 117119 118124 88 0xb13030507050329010901030d1513050b090501031909010515010b0907050905051303050b05011505010b0f17012705071501090b05070301350505030d170f0109071501090b190b090709010f0d05090117031d0507 45224674274738501 636044137 17918932775053460 14733131466 2267 11666160100 9470 (by decide) (by decide) (by decide) ivLo_216.1 (by decide +kernel) (by decide +kernel) sm_108010 cb_2267 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_218 : (45224675514616682 ≤ squares 119142) ∧ cover 9470 118124 119142 :=
  @advance_step 118124 119142 85 0x11505010901030d0b09070505350523030d0503010305110b110b0b11010b1d05030715071103050703071b0b010f0d050b15050d231507050317050b01090b0d0307112d13030d0503011b0501151101050f1302 45224674910782638 603834044 17918932775053460 14733131466 2267 11666160100 9470 (by decide) (by decide) (by decide) ivLo_217.1 (by decide +kernel) (by decide +kernel) sm_108010 cb_2267 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_219 : (45224676108194155 ≤ squares 120125) ∧ cover 9470 119142 120125 :=
  @advance_step 119142 120125 85 0x1105050b010911010517051109010907091705011d090b11010907030d030b0d09010b0b090d1501090109050b0103130509051315050505010f13090d291109011b190325090b0103011717050305230703050d10 45224675514616682 593577473 17918932775053460 14733131466 2267 11666160100 9470 (by decide) (by decide) (by decide) ivLo_218.1 (by decide +kernel) (by decide +kernel) sm_108010 cb_2267 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_220 : (45224676699000246 ≤ squares 121108) ∧ cover 9470 120125 121108 :=
  @advance_step 120125 121108 86 0xd030115110105050503131d0301030709010907090b05070b030d030505051f0b030d09010f070311010b05090d0511030b1309070505050b1b071d29030d0b0305070b15110b130509051d0d090d09050b0d03051f 45224676108194155 590806091 17918932775053460 14733131466 2267 11666160100 9470 (by decide) (by decide) (by decide) ivLo_219.1 (by decide +kernel) (by decide +kernel) sm_108010 cb_2267 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_221 : (45224677441285940 ≤ squares 122356) ∧ cover 9470 121108 122356 :=
  @advance_step 121108 122356 110 0x13030115130505030b130b090103011b0511010f0d11110b0f01090105030105090d0319030b010b05090b13050f0d093501172305090d0919170301090b010f0b01050b05050f070f050705110f050501111117090109050105090505070311070b03071d270709010b050b0f0e 45224676699000246 742285694 17918932790600209 14866356432 2445 14633982841 9470 (by decide) (by decide) (by decide) ivLo_220.1 (by decide +kernel) (by decide +kernel) sm_120971 cb_2445 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_222 : (45224678168284938 ≤ squares 123637) ∧ cover 9470 122356 123637 :=
  @advance_step 122356 123637 110 0x50b110709011b010313090d0305010b1507090505070b05031101031f110b0311130913090b07050b15190f05071507051109110d09051d0705030d09071d031101050b090505071d0b0f0709011511071d090127010901111103170511050103070b0511030529010503011706 45224677441285940 726998998 17918932790600209 14866356432 2445 14633982841 9470 (by decide) (by decide) (by decide) ivLo_221.1 (by decide +kernel) (by decide +kernel) sm_120971 cb_2445 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_223 : (45224678873992968 ≤ squares 124918) ∧ cover 9470 123637 124918 :=
  @advance_step 123637 124918 109 0x1092b0517031305090103050109050d11030d03050d050319091f17090511010b0f13030b050b0b0d03013b030b010503011b050103050d1b010f110d050901091105070509011709132d130307050305130b09070b171709130307030d0b031d13030103070b05170905070f 45224678168284938 705708030 17918932790600209 14866356432 2445 14633982841 9470 (by decide) (by decide) (by decide) ivLo_222.1 (by decide +kernel) (by decide +kernel) sm_120971 cb_2445 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_224 : (45224679559058307 ≤ squares 126189) ∧ cover 9470 124918 126189 :=
  @advance_step 124918 126189 108 0x15070b031309110b13050305070305010925031107030105150109172907090b010b170905050d05030d05030d090709010b05031305270b0b11010919110b0b050f070b030b110d091107030b1107110b09010b05030d2107090b01030505071d09170b0d0b0305011b1f00 45224678873992968 685065339 17918932790600209 14866356432 2445 14633982841 9470 (by decide) (by decide) (by decide) ivLo_223.1 (by decide +kernel) (by decide +kernel) sm_120971 cb_2445 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_225 : (45224680181001094 ≤ squares 127449) ∧ cover 9470 126189 127449 :=
  @advance_step 126189 127449 100 0x1713031909130b09130305010b05090b01051501091119051105091315011b0d03012915050b0513093501050b0b03291303050703050d05090b071d0b09110109111f0305171105010305070b030d090b17250907030d050503230d0f070301030b0b09 45224679559058307 621942787 17918932790600209 14866356432 2445 14633982841 9470 (by decide) (by decide) (by decide) ivLo_224.1 (by decide +kernel) (by decide +kernel) sm_120971 cb_2445 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_226 : (45224680821564598 ≤ squares 128616) ∧ cover 9470 127449 128616 :=
  @advance_step 127449 128616 105 0x3071b0b011b01091305050305050b0b0511010b05030b190305010b050913030d0f11010f0709010b0f0d05051b05010b2d050d0b171105151309072303050709050511010919110f070505090501050b09010905050705051b0105030507031d070b150d05051b03 45224680181001094 640563504 17918932790600209 14866356432 2445 14633982841 9470 (by decide) (by decide) (by decide) ivLo_225.1 (by decide +kernel) (by decide +kernel) sm_120971 cb_2445 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_227 : (45224681462387901 ≤ squares 129841) ∧ cover 9470 128616 129841 :=
  @advance_step 128616 129841 107 0x2509170505070b030d0b231b010901150d0301051b0d0503010907090105150703070503130f0115110d051b13030105030d2105010b0b030511290501050f0705150b0b0d0b09070503010901090709010f1317050b031303010b052d050b011d170905070503011b0704 45224680821564598 640823303 17918932790600209 14866356432 2445 14633982841 9470 (by decide) (by decide) (by decide) ivLo_226.1 (by decide +kernel) (by decide +kernel) sm_120971 cb_2445 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_228 : (45224682067647413 ≤ squares 131092) ∧ cover 9470 129841 131092 :=
  @advance_step 129841 131092 103 0x70311110b01150507030b1d350d0f010b0b050313030d271d0505051705010503050109011d0919050f070503170505070b09070f0b0109130901030d05051d03170b0501050b110b09010f0b171305150b0705030b05070f05111f0307050f11010f0705210b 45224681462387901 605259512 17918932790600209 14866356432 2445 14633982841 9470 (by decide) (by decide) (by decide) ivLo_227.1 (by decide +kernel) (by decide +kernel) sm_120971 cb_2445 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_229 : (45224682638490672 ≤ squares 132296) ∧ cover 9470 131092 132296 :=
  @advance_step 131092 132296 99 0x31305090507031d19030b050d1703051f0b09011b111f090b05010505110905011d0b0901270d0301050b09050b110103050d0f1d010b090513091311170b05030709011b01050305111f090705230305070503190f01110907091f15050d0f010908 45224682067647413 570843259 17918932790600209 14866356432 2445 14633982841 9470 (by decide) (by decide) (by decide) ivLo_228.1 (by decide +kernel) (by decide +kernel) sm_120971 cb_2445 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_230 : (45224683233181487 ≤ squares 133453) ∧ cover 9470 132296 133453 :=
  @advance_step 132296 133453 105 0x307150d0b03071b010b0905010f1303010509070b1b0b0d030d0b031f03070505090d03110b0513171103050703011111110517030105110f350103050109110b01050307090b050d090507030703112905070301030b0b07151d010f0b05130b03050d0f010f0d02 45224682638490672 594690815 17918932790600209 14866356432 2445 14633982841 9470 (by decide) (by decide) (by decide) ivLo_229.1 (by decide +kernel) (by decide +kernel) sm_120971 cb_2445 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_231 : (45224683772766014 ≤ squares 134682) ∧ cover 9470 133453 134682 :=
  @advance_step 133453 134682 97 0x3071d1d0b030103054305030d111b05130f011b010503050b0105052101031105050d0f0705050f0d050907172303010503110505070521050b010b030d1d290313090b110109130b23090505010b0511030b070f01210d0b0b0f011513050b1b 45224683233181487 539584527 17918932790600209 14866356432 2445 14633982841 9470 (by decide) (by decide) (by decide) ivLo_230.1 (by decide +kernel) (by decide +kernel) sm_120971 cb_2445 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_232 : (45224684319227239 ≤ squares 135817) ∧ cover 9470 134682 135817 :=
  @advance_step 134682 135817 100 0xb05170d0b030501110319090b01090d0503050501050307090b19150d11090103010b0f010311050b01150d0301110911110103050d0f1309010b030b0715130b110b0b1109050d0901090709250317010307150d0509050b011d110b170b0917070f00 45224683772766014 546461225 17918932790600209 14866356432 2445 14633982841 9470 (by decide) (by decide) (by decide) ivLo_231.1 (by decide +kernel) (by decide +kernel) sm_120971 cb_2445 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_233 : (45224684984537352 ≤ squares 137204) ∧ cover 9470 135817 137204 :=
  @advance_step 135817 137204 124 0x30507051705030b0b011b01092f1d0501030705090b01052d070503110109071b0121070f010b05050f010f012105011b0d03011b0d0b050305070307091101090709051107030d0301030d050b090705030507090519030b0d090d05090d030b0d1705150b051701090d09050d210127070f010b05051b07090b0b 45224684319227239 665310113 17918932809027425 14947676005 2637 18356727169 9470 (by decide) (by decide) (by decide) ivLo_232.1 (by decide +kernel) (by decide +kernel) sm_135487 cb_2637 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_234 : (45224685646510983 ≤ squares 138662) ∧ cover 9470 137204 138662 :=
  @advance_step 137204 138662 126 0xd0503070b110b0503050105030b1d050d03170709010f051303010b0f01150b0d030715051f0305011d0b0509010f050d031905051501050b050b2107050919090507050f01230301111103170b0d051b050d09050727050d05091903050d051d110b0f070517050305170d0505030d0503050b0111111705150b130904 45224684984537352 661973631 17918932809027425 14947676005 2637 18356727169 9470 (by decide) (by decide) (by decide) ivLo_233.1 (by decide +kernel) (by decide +kernel) sm_135487 cb_2637 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_235 : (45224686243245186 ≤ squares 140146) ∧ cover 9470 138662 140146 :=
  @advance_step 138662 140146 116 0x130b27010b032b090703050b011703110d0509070b091705110b0d1b05050709070b05050f11012107090b0501111709190907050317011109050d0b030511010511030513030501030511051927010b09072309010b110b0b210b2b0907150d05110503050d05150b071501031d1707032b0310 45224685646510983 596734203 17918932809027425 14947676005 2637 18356727169 9470 (by decide) (by decide) (by decide) ivLo_234.1 (by decide +kernel) (by decide +kernel) sm_135487 cb_2637 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_236 : (45224686858544004 ≤ squares 141512) ∧ cover 9470 140146 141512 :=
  @advance_step 140146 141512 122 0x109010f131103190905190b052107030511050705050f0709010b091101110319090d051505050513112105052509130b0301150103170105030d0f11050b011109010b1b0501030d0313090109050709051d05010f05052b0313030513030105030513110b0b050b03130f0b050d0b09050d09050d0503070c 45224686243245186 615298818 17918932809027425 14947676005 2637 18356727169 9470 (by decide) (by decide) (by decide) ivLo_235.1 (by decide +kernel) (by decide +kernel) sm_135487 cb_2637 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_237 : (45224687451956412 ≤ squares 142951) ∧ cover 9470 141512 142951 :=
  @advance_step 141512 142951 120 0x91f03051701031903190b09010f0b0117150b01170f2509010509010f050705050305071b1f0f130505110b090b0b1d07151921050705051103050d0901051b0b0b011d05030709070b0b0f1309011103050d09230709011103110709130301051d0b09010907090105030d030b070503050b0d230b0910 45224686858544004 593412408 17918932809027425 14947676005 2637 18356727169 9470 (by decide) (by decide) (by decide) ivLo_236.1 (by decide +kernel) (by decide +kernel) sm_135487 cb_2637 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_238 : (45224687984917791 ≤ squares 144367) ∧ cover 9470 142951 144367 :=
  @advance_step 142951 144367 110 0x7110b030709110b05050511131d0301030115231d01091705110d1103051105251b010527010305070509050b230d09070b0b09070f01150b070f1303010f0d0907050305010b050509051117050b0d1d170325030511010307050329131111031701030d1d093b0b010503050b 45224687451956412 532961379 17918932809027425 14947676005 2637 18356727169 9470 (by decide) (by decide) (by decide) ivLo_237.1 (by decide +kernel) (by decide +kernel) sm_135487 cb_2637 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_239 : (45224688498425376 ≤ squares 145664) ∧ cover 9470 144367 145664 :=
  @advance_step 144367 145664 108 0x1105031d010b0b1b01030b0d0301090d090507030709070905110709130b29030d050f07052105050d0f25050b0b111505130505090b011709050513090d110901032307090b190b050905050d050b09071d03071d1111030505070515011b0d0f0111090b0b0d030117030b 45224687984917791 513507585 17918932809027425 14947676005 2637 18356727169 9470 (by decide) (by decide) (by decide) ivLo_238.1 (by decide +kernel) (by decide +kernel) sm_135487 cb_2637 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_240 : (45224688998453275 ≤ squares 146938) ∧ cover 9470 145664 146938 :=
  @advance_step 145664 146938 107 0xb03170121070505030d0b05170911051711110103071507150705151113030b050105231b0b0d05091105010b090b1705070901051117091107090505110b131711050f0d030105110901090111031101030d0f011b0511111f05030b0715050b01031d010b050f05010e 45224688498425376 500027899 17918932809027425 14947676005 2637 18356727169 9470 (by decide) (by decide) (by decide) ivLo_239.1 (by decide +kernel) (by decide +kernel) sm_135487 cb_2637 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_241 : (45224689480749965 ≤ squares 148200) ∧ cover 9470 146938 148200 :=
  @advance_step 146938 148200 105 0x5150d030103070f1f0b05090127070f131b0b1125110305190f0b05050705030711030b11050d0f01090d110b0305170b0d050305170d0f051705011d090703050d170505090b070b050305130917010509010b110f0b0b011d09070509190f011115010305170b02 45224688998453275 482296690 17918932809027425 14947676005 2637 18356727169 9470 (by decide) (by decide) (by decide) ivLo_240.1 (by decide +kernel) (by decide +kernel) sm_135487 cb_2637 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_242 : (45224689981709162 ≤ squares 149440) ∧ cover 9470 148200 149440 :=
  @advance_step 148200 149440 111 0x301050b050b0305130907090d0b09110b050109190f0d090b01050917050109010b0907090103130505090d051d03070f01030507151105050105170b170901110f130301091101150103170505111d05170b050d030b110b010b11091107030b050d0515071b01151d050d150500 45224689480749965 500959197 17918932809027425 14947676005 2637 18356727169 9470 (by decide) (by decide) (by decide) ivLo_241.1 (by decide +kernel) (by decide +kernel) sm_135487 cb_2637 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_243 : (45224690465661764 ≤ squares 150750) ∧ cover 9470 149440 150750 :=
  @advance_step 149440 150750 109 0x150d0925091f05031101030b0b071109050d05172107030d0505110301031d0d0515010b27070f010305010505031711131709050105050905070b1d090715010f0d1109010905130505150109170b1303070911010b0301153b010313170f010907090109010f0505011d1100 45224689981709162 483952602 17918932809027425 14947676005 2637 18356727169 9470 (by decide) (by decide) (by decide) ivLo_242.1 (by decide +kernel) (by decide +kernel) sm_135487 cb_2637 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_244 : (45224690980453863 ≤ squares 152039) ∧ cover 9470 150750 152039 :=
  @advance_step 150750 152039 118 0x901090d21011b011b0501030d0b15010517030d0b030b0123030b0d09050507050f0705051501030511050b07030b05070509070f05051311030519050901150d0301210d09051305030103170b0b11010505030b131d210501150d03010f01090b05011d090b05070305010b150d051d050b090110 45224690465661764 514792099 17918932809027425 14947676005 2637 18356727169 9470 (by decide) (by decide) (by decide) ivLo_243.1 (by decide +kernel) (by decide +kernel) sm_135487 cb_2637 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_245 : (45224691537095183 ≤ squares 153563) ∧ cover 9470 152039 153563 :=
  @advance_step 152039 153563 130 0x5170305010901090b110b07050509050b011b070b05090511051905030501090b37270d031305110b030103073907030715050505011d0901111505070301030b0109110705090d17050523090d0f0109050511011d031705010b1127010f010b050301090d0307030d330d0305131109070b050905070523170b110901030d1501 45224690980453863 556641320 17918932822216037 15048788112 2844 23026545025 9470 (by decide) (by decide) (by decide) ivLo_244.1 (by decide +kernel) (by decide +kernel) sm_151745 cb_2844 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_246 : (45224692082404236 ≤ squares 155191) ∧ cover 9470 153563 155191 :=
  @advance_step 153563 155191 130 0x130305070f111f03010b15130907050b09250503051d0d0503011507110f070901110f050d05031707090b011715010515010905011b131507051b130f0507150d03110b050b07090b0b010913030d0f011b01150103190f0d090501050505030d0f190305250301050b0f01150109051d173505070503050d110b2707110b031119 45224691537095183 545309053 17918932822216037 15048788112 2844 23026545025 9470 (by decide) (by decide) (by decide) ivLo_245.1 (by decide +kernel) (by decide +kernel) sm_151745 cb_2844 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_247 : (45224692616867657 ≤ squares 156781) ∧ cover 9470 155191 156781 :=
  @advance_step 155191 156781 130 0x1f0f05070b030b070301050b110907031107030b251109110103131d0f012f09070511090b250901030b0b01093b050b070307091311090111150703551b0103170109010f0b0b07030d0503190509070301090705031107050319050b09050b01090b11010f0b071b0b070913090d0b030103052505090d03071511130b09050109 45224692082404236 534463421 17918932822216037 15048788112 2844 23026545025 9470 (by decide) (by decide) (by decide) ivLo_246.1 (by decide +kernel) (by decide +kernel) sm_151745 cb_2844 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_248 : (45224693140618882 ≤ squares 158357) ∧ cover 9470 156781 158357 :=
  @advance_step 156781 158357 130 0x5090b190917071109010311070b1b11010b0f230517110b07050307271101170503070b0919030507090d0515011507050b290901110901092f0709010f130305170505131703010f111d0b0115050d030b0b0103010b0505030b01090105031107030d150705110515130305010b1105051b070317011b0b010b2d07090511010f 45224692616867657 523751225 17918932822216037 15048788112 2844 23026545025 9470 (by decide) (by decide) (by decide) ivLo_247.1 (by decide +kernel) (by decide +kernel) sm_151745 cb_2844 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_249 : (45224693653779554 ≤ squares 159899) ∧ cover 9470 158357 159899 :=
  @advance_step 158357 159899 130 0x1b010b030d05150b0501030705030517010f0d05030d090103230105051b110105090b0111110307110305051305090d030d1b0b0109110711053505030d0905010b0901050325050f11050d230503130b15110d030d1b0d030d05270b0d05090109010f1f2305090d0b03050d05090705030b0d09070b1127050d090b0d15070301 45224693140618882 513160672 17918932822216037 15048788112 2844 23026545025 9470 (by decide) (by decide) (by decide) ivLo_248.1 (by decide +kernel) (by decide +kernel) sm_151745 cb_2844 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_250 : (45224694149472225 ≤ squares 161491) ∧ cover 9470 159899 161491 :=
  @advance_step 159899 161491 128 0x90105290313090d150105090d05150d0319030b1321070907030d1d050f0b050507050f070b0f0b012119031303010f130b0b030511071703010b0f0b010b09050b050b0109010905010f0b0703190b21070f011b0b110d0505090d05090d17050337090b0d0905110d05031117170103050105170f010b090715012705130b 45224693653779554 495692671 17918932822216037 15048788112 2844 23026545025 9470 (by decide) (by decide) (by decide) ivLo_249.1 (by decide +kernel) (by decide +kernel) sm_151745 cb_2844 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_251 : (45224694635632760 ≤ squares 163017) ∧ cover 9470 161491 163017 :=
  @advance_step 161491 163017 128 0x5070f0117091309050b07150505070905011d03071b010907030d03050b07050515070b050b09070f0d0503170103051105130f050b130515011d0f310301090705050515070b411709110b1305230503070f0505010b091701091d0105031d0717170305010907090109010b211711010b0f0b0711030501110b03050d030b 45224694149472225 486160535 17918932822216037 15048788112 2844 23026545025 9470 (by decide) (by decide) (by decide) ivLo_250.1 (by decide +kernel) (by decide +kernel) sm_151745 cb_2844 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_252 : (45224695112747201 ≤ squares 164543) ∧ cover 9470 163017 164543 :=
  @advance_step 163017 164543 128 0x110919051501030b01090519090507050f130b09070b0b0f01090501150709070917011d031303110d050b0f0b0d0301030501052d1107110b09010505051507150709110b07031f11050b1105030505070b1b050511191d03010307230f0501050919030b0d09050b012f0905130b0b050b09011103110109072d0121050101 45224694635632760 477114441 17918932822216037 15048788112 2844 23026545025 9470 (by decide) (by decide) (by decide) ivLo_251.1 (by decide +kernel) (by decide +kernel) sm_151745 cb_2844 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_253 : (45224695540809232 ≤ squares 166070) ∧ cover 9470 164543 166070 :=
  @advance_step 164543 166070 117 0x130b0305071d150d05091d0d03051317030b050b131d1b0105030103011b050d2305090b0111090501090705030b1f090505070505270507030b11050b0d03011105270d03110715070b1b1d0d0503130901050323010b170929110b290105090b131103170d150511050d0919030103110b050b19 45224695112747201 428062031 17918932822216037 15048788112 2844 23026545025 9470 (by decide) (by decide) (by decide) ivLo_252.1 (by decide +kernel) (by decide +kernel) sm_151745 cb_2844 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_254 : (45224695972095525 ≤ squares 167466) ∧ cover 9470 166070 167466 :=
  @advance_step 166070 167466 120 0x50103070509050d0b2701090b05012701050b1b070f050d030d091d010305070b05030513030705090103071507050511110b092503050703010301110f070f0127010f13090d0901090d0b0307050305010319030513350f0d1b0b070503051d0505011d0f0103070f0d0b09110b11050d0b05032f110a 45224695540809232 431286293 17918932822216037 15048788112 2844 23026545025 9470 (by decide) (by decide) (by decide) ivLo_253.1 (by decide +kernel) (by decide +kernel) sm_151745 cb_2844 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_255 : (45224696339785413 ≤ squares 168897) ∧ cover 9470 167466 168897 :=
  @advance_step 167466 168897 104 0x511050b2f150b071105050b050f13031d0b010b0f012711070503170709110505010f171125050f071d0b0307050905130f0d0329070f1113050b031705070509190f1123050b07030705090133071501050b0b11111b050d1507050301090d0331050f1d070b04 45224695972095525 367689888 17918932822216037 15048788112 2844 23026545025 9470 (by decide) (by decide) (by decide) ivLo_254.1 (by decide +kernel) (by decide +kernel) sm_151745 cb_2844 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_256 : (45224696705155301 ≤ squares 170137) ∧ cover 9470 168897 170137 :=
  @advance_step 168897 170137 105 0xb0901111105091107110b031d050705030d050311011d0f050507051b0505070f0111170f01090d050307090505130f070f0d1507150703050b0d1d110919030711030b0501050517170905011501111103110715110d030d0901030d1d0901030b0d2105170b0101 45224696339785413 365369888 17918932822216037 15048788112 2844 23026545025 9470 (by decide) (by decide) (by decide) ivLo_255.1 (by decide +kernel) (by decide +kernel) sm_151745 cb_2844 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_257 : (45224697140194706 ≤ squares 171646) ∧ cover 9470 170137 171646 :=
  @advance_step 170137 171646 127 0x3070b210b0b050b01090b190907030111090b170111290b0b110515070901111d17090103011d1b0b0b01170301030d050f230d031905150b05070f050705090d0307170305050109071d03050b131505070511051715050b011b05050d0919051b1303050b0105090103050d1b050d0b030d050307030d050907090b1903 45224696705155301 435039405 17918932829758959 15115854424 3068 28884362116 9470 (by decide) (by decide) (by decide) ivLo_256.1 (by decide +kernel) (by decide +kernel) sm_169954 cb_3068 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_258 : (45224697577687503 ≤ squares 173167) ∧ cover 9470 171646 173167 :=
  @advance_step 171646 173167 130 0x703250b0515050d0f0115050505070323310505030705031315050d1b070913030715050709050705090d0b03050705090b070b150109112f0105050301090b190f05070b090705090d03130f130301030d1109010b0305131d030d09131103050b0735090705051b070307050b17030b0703051d0103170d0505091105010b0506 45224697140194706 437492797 17918932829758959 15115854424 3068 28884362116 9470 (by decide) (by decide) (by decide) ivLo_257.1 (by decide +kernel) (by decide +kernel) sm_169954 cb_3068 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_259 : (45224698004005916 ≤ squares 174724) ∧ cover 9470 173167 174724 :=
  @advance_step 173167 174724 129 0x1117050d05030b050d030d0f0b0123052303050b01090d0b1105111513090501110b09071103010f13171b0b0705050f13090b010503050b011b01090d0b0307230905070b051705090b0b070b170301031d010b0f05070b030b01090703110b11190b0b0503071d030507092901450109250b03011105030d1d09010f01050509 45224697577687503 426318413 17918932829758959 15115854424 3068 28884362116 9470 (by decide) (by decide) (by decide) ivLo_258.1 (by decide +kernel) (by decide +kernel) sm_169954 cb_3068 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_260 : (45224698403138659 ≤ squares 176271) ∧ cover 9470 174724 176271 :=
  @advance_step 174724 176271 123 0x11050905070505090b1101051705210105110901030511010317010b0f010b090111090b05110d05090507111b0115010319030d0907030d090d0f0109131b1d130313050b1109050d150709011d0b0f0511050b0d09051f11450b1915010901051519090b011d0f0b010b0905070f1107150715190503010b0b0c 45224698004005916 399132743 17918932829758959 15115854424 3068 28884362116 9470 (by decide) (by decide) (by decide) ivLo_259.1 (by decide +kernel) (by decide +kernel) sm_169954 cb_3068 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_261 : (45224698786479761 ≤ squares 177744) ∧ cover 9470 176271 177744 :=
  @advance_step 176271 177744 120 0x32f0b011d17150b230d05151105050705210103050b19031f090d0311110d0b110f050501230523030d0307092f17050103110505191105030111030b1d071d090109050109011705051b010b1519090b1101090105110f05010b05090b010305071505011b0b01030b0b050d0b03050d030105030d031b 45224698403138659 383341102 17918932829758959 15115854424 3068 28884362116 9470 (by decide) (by decide) (by decide) ivLo_260.1 (by decide +kernel) (by decide +kernel) sm_169954 cb_3068 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_262 : (45224699185175846 ≤ squares 179184) ∧ cover 9470 177744 179184 :=
  @advance_step 177744 179184 127 0x50511170703070905190509070307210d150b0501090b010305070b030d05150b01030507050b17033703010925030b050703050103190305011505110b0b01050b150501150d05031f09010f0513050b1b0109010f070f13030d11090d090d090115011b010f13150b0d03050d0b03050d03010329010f0b0d0503170110 45224698786479761 398696085 17918932829758959 15115854424 3068 28884362116 9470 (by decide) (by decide) (by decide) ivLo_261.1 (by decide +kernel) (by decide +kernel) sm_169954 cb_3068 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_263 : (45224699586883960 ≤ squares 180629) ∧ cover 9470 179184 180629 :=
  @advance_step 179184 180629 130 0x5052f050f050105150705051109191105150b07090d09050d050311010511030b0501050b091d011117271303011109130f050109070b0b030103070f05070503012f0f050501050505151d050511011703010f0b01051109130901090105090d0f0507150d030709070b030711030d09010b0b051705031d050b07110913030512 45224699185175846 401708114 17918932829758959 15115854424 3068 28884362116 9470 (by decide) (by decide) (by decide) ivLo_262.1 (by decide +kernel) (by decide +kernel) sm_169954 cb_3068 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_264 : (45224699966191216 ≤ squares 182271) ∧ cover 9470 180629 182271 :=
  @advance_step 180629 182271 125 0x110305170715010907110901050b030501091d0109050b010f010b0f0d090d0b030705090b010f0121171701090d0301050b090703051117011b1309010331030b0d090b01270111110b090109193901030d0503130917050109010509190f112305110115070b0f01290929170b17230b01030d051501111d150b1311 45224699586883960 379307256 17918932829758959 15115854424 3068 28884362116 9470 (by decide) (by decide) (by decide) ivLo_263.1 (by decide +kernel) (by decide +kernel) sm_169954 cb_3068 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_265 : (45224700345335618 ≤ squares 183772) ∧ cover 9470 182271 183772 :=
  @advance_step 182271 183772 127 0x12f030109050715171911050503050129030b010503010907050b090b0127070505030b0b050d0901090501090513030b2b0b170f1f1b0115070b05030d17110b0b03130301051505051309050b1107090d0905192101090d051501030b010b090d03050507110b0b1109050d0f01030d090b07051b01210b0105170b1107 45224699966191216 379144402 17918932829758959 15115854424 3068 28884362116 9470 (by decide) (by decide) (by decide) ivLo_264.1 (by decide +kernel) (by decide +kernel) sm_169954 cb_3068 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_266 : (45224700712343099 ≤ squares 185300) ∧ cover 9470 183772 185300 :=
  @advance_step 183772 185300 125 0x71717090b1f0505090507030b050717090b050105050517051501031701090723090115130f050501052d17130505090709051111010f010311011d050307051d05051501090d0f05170727110d030b0b110b05010b1109130b0901051703130f051705070f0d03071105031705010b090517010919030529050d0b18 45224700345335618 367007481 17918932829758959 15115854424 3068 28884362116 9470 (by decide) (by decide) (by decide) ivLo_265.1 (by decide +kernel) (by decide +kernel) sm_169954 cb_3068 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_267 : (45224701088027785 ≤ squares 186761) ∧ cover 9470 185300 186761 :=
  @advance_step 185300 186761 130 0x30d09051101050b09071103011109110d03010b11450109110d1115050b0121190509010f0b0b05050709010f1303170103071d05050305191507030d0305050d050f0b01050317050d05031303130f010901050f07150d0301090d0b0307050901031909131505170109050703050103071b070509190b1b1d0105031f030d0502 45224700712343099 375684686 17918932829758959 15115854424 3068 28884362116 9470 (by decide) (by decide) (by decide) ivLo_266.1 (by decide +kernel) (by decide +kernel) sm_169954 cb_3068 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_268 : (45224701451899145 ≤ squares 188369) ∧ cover 9470 186761 188369 :=
  @advance_step 186761 188369 128 0x9071109050507030709070b0b330709070b0b03051d4d070305170d090b1303050b01090d05050911131d05170b1d090b0b1107090b01030121170d0b0f11051d05010515070905070f05070505050b0901211903230d0301051103070305071501050301030b130907030111050f11052b0b1d1b0505050109112905130901 45224701088027785 363871360 17918932829758959 15115854424 3068 28884362116 9470 (by decide) (by decide) (by decide) ivLo_267.1 (by decide +kernel) (by decide +kernel) sm_169954 cb_3068 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_269 : (45224701815250733 ≤ squares 189887) ∧ cover 9470 188369 189887 :=
  @advance_step 188369 189887 130 0x5031105011b0511011d090d09130b0305130907091701030d0509170b110505070f010b0505031701030b0d0509010b0f070301091903230d03010b0905170b111101090b3b0511011501050b0f19030b0105050f13150501030d09010319090b0b0d17090703050705050317130b0b05170f1d05071b07090d0f05050d09050b13 45224701451899145 363351588 17918932829758959 15115854424 3068 28884362116 9470 (by decide) (by decide) (by decide) ivLo_268.1 (by decide +kernel) (by decide +kernel) sm_169954 cb_3068 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_270 : (45224702153507015 ≤ squares 191480) ∧ cover 9470 189887 191480 :=
  @advance_step 189887 191480 123 0x50501050301051b3b0b0127010f1d010b0503250f0b1101030d031309110d09070505051711390703070901111b0507050b030d05030d050305230501091d010907090513050f070301031d0507050f233d050b03110109110709070b030d0b090b052319150b110717031d0b13031d07050509050b01110f0b0d 45224701815250733 338256282 17918932829758959 15115854424 3068 28884362116 9470 (by decide) (by decide) (by decide) ivLo_269.1 (by decide +kernel) (by decide +kernel) sm_169954 cb_3068 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_271 : (45224702505325045 ≤ squares 192971) ∧ cover 9470 191480 192971 :=
  @advance_step 191480 192971 130 0x90b1107051b0103051105050d0f050b07090d090705052713091d05010b0301090d0301090d030507091d0121011d170f07050319030111030109230703070b05032301030d0b0b0f0b0709050525050305070f050715070f171107032517030103170109070917011d090705030b05010b1d0515130f01090d03010b090109050a 45224702153507015 351818030 17918932837947806 15169140715 3309 36232361104 9470 (by decide) (by decide) (by decide) ivLo_270.1 (by decide +kernel) (by decide +kernel) sm_190348 cb_3309 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_272 : (45224702851583050 ≤ squares 194653) ∧ cover 9470 192971 194653 :=
  @advance_step 192971 194653 130 0x52511090b190f050d1703071b0b112305111d0d270103172305110b110715050b0705030b010b1d090d090d15050703012d0705030109010b051b010b050311070505090d0313170f0d1d0b03010313030d09071b050d17050b030507091d05050105050913091911150d03290b0501110905070527130f05070b1103050b0b0105 45224702505325045 346258005 17918932837947806 15169140715 3309 36232361104 9470 (by decide) (by decide) (by decide) ivLo_271.1 (by decide +kernel) (by decide +kernel) sm_190348 cb_3309 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_273 : (45224703192066436 ≤ squares 196171) ∧ cover 9470 194653 196171 :=
  @advance_step 194653 196171 130 0x109131505170507150703051d05050d03010323010905050d05030d052d0711030513090703010301150b050d113b050b27010b0f0d030d090b0d0f0d05050b1d0509010b09071d03050b050b0b1905031d010313050305110d0b05110301030d052107030d1d0f050b0715010301150b0705032503111305050305130301090b05 45224702851583050 340483386 17918932837947806 15169140715 3309 36232361104 9470 (by decide) (by decide) (by decide) ivLo_272.1 (by decide +kernel) (by decide +kernel) sm_190348 cb_3309 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_274 : (45224703527036399 ≤ squares 197767) ∧ cover 9470 196171 197767 :=
  @advance_step 196171 197767 130 0x7050b1b010b090505190305130b09011703010f0b110d1b190b11031d05010901090b05011b0b01030d050307030d090b0d0329010b090d050f0b05050d0319090d0509011d21070b05150501110f050d111b01110b0b0907090b051101030d1d0f0d03110b0501110311011511050d092907290517030b0b0105172d0705050305 45224703192066436 334969963 17918932837947806 15169140715 3309 36232361104 9470 (by decide) (by decide) (by decide) ivLo_273.1 (by decide +kernel) (by decide +kernel) sm_190348 cb_3309 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_275 : (45224703856785406 ≤ squares 199379) ∧ cover 9470 197767 199379 :=
  @advance_step 197767 199379 130 0x50f0d050f071715050d23030d0b1b012905151f0901030b171305030705090103071b012707090105030103050529071b0d110b0f0d0b05030d090d050311111303190b0b0905011501090d030b050d1b01090d090b130311010509110117030d05210b110b05070919030b0d032901050301090d05050b0f010331051703170505 45224703527036399 329749007 17918932837947806 15169140715 3309 36232361104 9470 (by decide) (by decide) (by decide) ivLo_274.1 (by decide +kernel) (by decide +kernel) sm_190348 cb_3309 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_276 : (45224704181233590 ≤ squares 201007) ∧ cover 9470 199379 201007 :=
  @advance_step 199379 201007 130 0x1101030b290111050307090b01051123090709072707090d09110d111d0b0503070503371d0f0511051d05110109070505090b051903130f13050319090705050b05150d1d1715070305050705031f051b01090b130b0313150b050103070f0517010901090717090705030b130f1101110f07231501090103190305110b05070313 45224703856785406 324448184 17918932837947806 15169140715 3309 36232361104 9470 (by decide) (by decide) (by decide) ivLo_275.1 (by decide +kernel) (by decide +kernel) sm_190348 cb_3309 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_277 : (45224704500468284 ≤ squares 202613) ∧ cover 9470 201007 202613 :=
  @advance_step 201007 202613 130 0x150d09111309190b091d1f0509050513030d030b1111010b210b0b110d033501050b090b1303010b1109130311050b0705090d0307030d0307210d030103010b0b0503050b01090d0b1507110905050717050b0b09070313091d050b0103011115010b1709010b1d15071513051d030d1501050919030b0b11010b051b170b051303 45224704181233590 319234694 17918932837947806 15169140715 3309 36232361104 9470 (by decide) (by decide) (by decide) ivLo_276.1 (by decide +kernel) (by decide +kernel) sm_190348 cb_3309 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_278 : (45224704814654810 ≤ squares 204266) ∧ cover 9470 202613 204266 :=
  @advance_step 202613 204266 130 0x113b090109070503190521070b1703050507090b05010f051909010b17030b0d150b01110f0103052f2b050301030b0d09190b09050d11450109110109011705030111090109010f010305010f0d1d0f050507030117091f173b050b0f05050b0b050705110f01090d110901111111051115130301030d030b170d0b051501090507 45224704500468284 314186526 17918932837947806 15169140715 3309 36232361104 9470 (by decide) (by decide) (by decide) ivLo_277.1 (by decide +kernel) (by decide +kernel) sm_190348 cb_3309 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_279 : (45224705121492116 ≤ squares 205843) ∧ cover 9470 204266 205843 :=
  @advance_step 204266 205843 129 0xd052113032511270103051105070b030d1d05030b07090b0d0503050d090b070503010311010521110b070b091d0d0f0d0901090d0f0d050907031107050f0b051309010b230305190f070503190f0b012311050301091d010f0d0b1b0b1911090b010b0313052303050115051311030105031d13050305010515010907090120 45224704814654810 306837306 17918932837947806 15169140715 3309 36232361104 9470 (by decide) (by decide) (by decide) ivLo_278.1 (by decide +kernel) (by decide +kernel) sm_190348 cb_3309 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_280 : (45224705426043311 ≤ squares 207408) ∧ cover 9470 205843 207408 :=
  @advance_step 205843 207408 130 0x1705031701090115050705110b0f010b1b010503111d0b050721050b1303070b031327010b05090505010b090733050105050313031d312f09010b0313050329070f07110b050509050d1b050103070f0d110305250307090105090b010b030b0b050505070301171d270103071103070505050b0f01090d030505010b171d031f03 45224705121492116 304551195 17918932837947806 15169140715 3309 36232361104 9470 (by decide) (by decide) (by decide) ivLo_279.1 (by decide +kernel) (by decide +kernel) sm_190348 cb_3309 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_281 : (45224705726163442 ≤ squares 208907) ∧ cover 9470 207408 208907 :=
  @advance_step 207408 208907 130 0xf010b21051d070b1b1309071501090d050919031111010b171709050109010503130503010f07170f0103070b1d030d09110703010f071507050305112905010907090b190509070b1b0501031701030d050509072d07150d0b090b011b05131501091d05010907090d09190313050b030511010305010b0509010905050d091700 45224705426043311 300120131 17918932837947806 15169140715 3309 36232361104 9470 (by decide) (by decide) (by decide) ivLo_280.1 (by decide +kernel) (by decide +kernel) sm_190348 cb_3309 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_282 : (45224706021916739 ≤ squares 210347) ∧ cover 9470 208907 210347 :=
  @advance_step 208907 210347 130 0x170301110f050d0509050703130f01030d030b0d0307030d03070319110f050b07170305050b050d0901091d1903050d0f010503070b110317170109050d11090b070f01170f010901030d05090d1513050b0907091d070b090b0103050d0509050b1d010305070f05050709010b09050d0b172111071709071703011b011b010313 45224705726163442 295753297 17918932837947806 15169140715 3309 36232361104 9470 (by decide) (by decide) (by decide) ivLo_281.1 (by decide +kernel) (by decide +kernel) sm_190348 cb_3309 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_283 : (45224706313471991 ≤ squares 211931) ∧ cover 9470 210347 211931 :=
  @advance_step 210347 211931 130 0x3230109010305072905090b07031d050d030b1101091101030d0313150d09010b0f23050105170b0f0705171d031309050d050f05070b170509010901030d0505091701151f03130503010901091f2705110d05090103051f0b030d0b030b01051d0b15070b0503250b0f0b0b110129170503170703050d05170f0d0301091d010b 45224706021916739 291555252 17918932837947806 15169140715 3309 36232361104 9470 (by decide) (by decide) (by decide) ivLo_282.1 (by decide +kernel) (by decide +kernel) sm_190348 cb_3309 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_284 : (45224706600460445 ≤ squares 213641) ∧ cover 9470 211931 213641 :=
  @advance_step 211931 213641 130 0x30d09010b091f030d05091f090d050b290905071501090b07090b1101051109051105050705090b07170905010b15050b0b170d0503130b050b2d050705050f0703010f07050919090d4b11050501111105210507050b033105150b050705090d03071b0d0f37030b25030b110103130f051309070511111711091f110913050901 45224706313471991 286988454 17918932837947806 15169140715 3309 36232361104 9470 (by decide) (by decide) (by decide) ivLo_283.1 (by decide +kernel) (by decide +kernel) sm_190348 cb_3309 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_285 : (45224706883130337 ≤ squares 215279) ∧ cover 9470 213641 215279 :=
  @advance_step 213641 215279 130 0x50b0b0929050703110709011123090d0b39051317031915070f0d03110d05031101030b0703110703051f11050305050b0717030d1b0111090b0109070f010b0505050b0521070907090b290b0d170f05110501150b0d0f050703250311050b070901090b01030d0b03130301030d09110d05150b0d05051507270d090507350907 45224706600460445 282669892 17918932845902916 15225065392 3568 45449549721 9470 (by decide) (by decide) (by decide) ivLo_284.1 (by decide +kernel) (by decide +kernel) sm_213189 cb_3568 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_286 : (45224707161427569 ≤ squares 216967) ∧ cover 9470 215279 216967 :=
  @advance_step 215279 216967 130 0x131b01050901151107090b190b030501110305070b0b0f17110703010517091d05010f011b0d0f0b1d13091303110501171109011b1903190f051f050f070f05070505030b1309170d270115050d0b050b09051d0505070905190319030d0f0d1d0301051505231d0d091f090d03050d0b09010b031911050307150501150b070b11 45224706883130337 278297232 17918932845902916 15225065392 3568 45449549721 9470 (by decide) (by decide) (by decide) ivLo_285.1 (by decide +kernel) (by decide +kernel) sm_213189 cb_3568 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_287 : (45224707435537403 ≤ squares 218599) ∧ cover 9470 216967 218599 :=
  @advance_step 216967 218599 130 0x70b1b0111030507031d11010505090d03010f0b0709070545071d0f050d1513150505050d050313030103071519111501091f03170105290913051d0b091707050509130503050d0511172701030b0127011109190511090709010b0911010301090b01030d05030123110b0b05030b05011d05052303051d0b0b17051701091105 45224707161427569 274109834 17918932845902916 15225065392 3568 45449549721 9470 (by decide) (by decide) (by decide) ivLo_286.1 (by decide +kernel) (by decide +kernel) sm_213189 cb_3568 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_288 : (45224707705746114 ≤ squares 220019) ∧ cover 9470 218599 220019 :=
  @advance_step 218599 220019 130 0x503190301050b05090103050d0515070913030709050d09010913030103071103050d110503011b0111090505070b091d0d0305050d0b17030b0d031701110b050907270109070b03191b051d1119090d0f0505070b0b050b090b010f0703010f01050f0511230d0f070503050d090b0d150b0b0d0301051d031305090b01030b0b 45224707435537403 270208711 17918932845902916 15225065392 3568 45449549721 9470 (by decide) (by decide) (by decide) ivLo_287.1 (by decide +kernel) (by decide +kernel) sm_213189 cb_3568 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_289 : (45224707972188354 ≤ squares 221677) ∧ cover 9470 220019 221677 :=
  @advance_step 220019 221677 130 0x50b01031d01110f050d1109011b0b070b050907052101090105410905071513090b0505070905010317010b39070503050501090b192f2105010b0b030103070901030b01111d030d03050b0d09190b090b05070503311709050d050905070f012701151909070307110307030511051305090b23191b0b07050b0305113b052301 45224707705746114 266442240 17918932845902916 15225065392 3568 45449549721 9470 (by decide) (by decide) (by decide) ivLo_288.1 (by decide +kernel) (by decide +kernel) sm_213189 cb_3568 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_290 : (45224708234818623 ≤ squares 223259) ∧ cover 9470 221677 223259 :=
  @advance_step 221677 223259 130 0x50503010b0901050337110319030b170109010b1109010f0b01090d0505090b051d050d050f010f1705010307052911051b130b0317050b0d1d0313050f0b051f17110f0d090b050b010907050505110313152f01031d0109010b090d03012105070f010b050b030709011d0301091f11111711030d05091719090705030103051d 45224707972188354 262630269 17918932845902916 15225065392 3568 45449549721 9470 (by decide) (by decide) (by decide) ivLo_289.1 (by decide +kernel) (by decide +kernel) sm_213189 cb_3568 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_291 : (45224708292917876 ≤ squares 223606) ∧ cover 9470 223259 223606 :=
  @advance_step 223259 223606 29 0xb1b01030d150d0b0b051501090513150d051501050b05090b0705030d 45224708234818623 58099253 17918932845902916 15225065392 3568 45449549721 9470 (by decide) (by decide) (by decide) ivLo_290.1 (by decide +kernel) (by decide +kernel) sm_213189 cb_3568 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivLo_grp_0 : cover 9470 10000 12250 := (cover_join (cover_join (cover_join (cover_join ivLo_0.2 ivLo_1.2) (cover_join ivLo_2.2 ivLo_3.2)) (cover_join (cover_join ivLo_4.2 ivLo_5.2) (cover_join ivLo_6.2 ivLo_7.2))) (cover_join (cover_join (cover_join ivLo_8.2 ivLo_9.2) (cover_join ivLo_10.2 ivLo_11.2)) (cover_join (cover_join ivLo_12.2 ivLo_13.2) (cover_join ivLo_14.2 ivLo_15.2))))
private theorem ivLo_grp_1 : cover 9470 12250 14754 := (cover_join (cover_join (cover_join (cover_join ivLo_16.2 ivLo_17.2) (cover_join ivLo_18.2 ivLo_19.2)) (cover_join (cover_join ivLo_20.2 ivLo_21.2) (cover_join ivLo_22.2 ivLo_23.2))) (cover_join (cover_join (cover_join ivLo_24.2 ivLo_25.2) (cover_join ivLo_26.2 ivLo_27.2)) (cover_join (cover_join ivLo_28.2 ivLo_29.2) (cover_join ivLo_30.2 ivLo_31.2))))
private theorem ivLo_grp_2 : cover 9470 14754 17982 := (cover_join (cover_join (cover_join (cover_join ivLo_32.2 ivLo_33.2) (cover_join ivLo_34.2 ivLo_35.2)) (cover_join (cover_join ivLo_36.2 ivLo_37.2) (cover_join ivLo_38.2 ivLo_39.2))) (cover_join (cover_join (cover_join ivLo_40.2 ivLo_41.2) (cover_join ivLo_42.2 ivLo_43.2)) (cover_join (cover_join ivLo_44.2 ivLo_45.2) (cover_join ivLo_46.2 ivLo_47.2))))
private theorem ivLo_grp_3 : cover 9470 17982 21651 := (cover_join (cover_join (cover_join (cover_join ivLo_48.2 ivLo_49.2) (cover_join ivLo_50.2 ivLo_51.2)) (cover_join (cover_join ivLo_52.2 ivLo_53.2) (cover_join ivLo_54.2 ivLo_55.2))) (cover_join (cover_join (cover_join ivLo_56.2 ivLo_57.2) (cover_join ivLo_58.2 ivLo_59.2)) (cover_join (cover_join ivLo_60.2 ivLo_61.2) (cover_join ivLo_62.2 ivLo_63.2))))
private theorem ivLo_grp_4 : cover 9470 21651 26507 := (cover_join (cover_join (cover_join (cover_join ivLo_64.2 ivLo_65.2) (cover_join ivLo_66.2 ivLo_67.2)) (cover_join (cover_join ivLo_68.2 ivLo_69.2) (cover_join ivLo_70.2 ivLo_71.2))) (cover_join (cover_join (cover_join ivLo_72.2 ivLo_73.2) (cover_join ivLo_74.2 ivLo_75.2)) (cover_join (cover_join ivLo_76.2 ivLo_77.2) (cover_join ivLo_78.2 ivLo_79.2))))
private theorem ivLo_grp_5 : cover 9470 26507 31639 := (cover_join (cover_join (cover_join (cover_join ivLo_80.2 ivLo_81.2) (cover_join ivLo_82.2 ivLo_83.2)) (cover_join (cover_join ivLo_84.2 ivLo_85.2) (cover_join ivLo_86.2 ivLo_87.2))) (cover_join (cover_join (cover_join ivLo_88.2 ivLo_89.2) (cover_join ivLo_90.2 ivLo_91.2)) (cover_join (cover_join ivLo_92.2 ivLo_93.2) (cover_join ivLo_94.2 ivLo_95.2))))
private theorem ivLo_grp_6 : cover 9470 31639 38068 := (cover_join (cover_join (cover_join (cover_join ivLo_96.2 ivLo_97.2) (cover_join ivLo_98.2 ivLo_99.2)) (cover_join (cover_join ivLo_100.2 ivLo_101.2) (cover_join ivLo_102.2 ivLo_103.2))) (cover_join (cover_join (cover_join ivLo_104.2 ivLo_105.2) (cover_join ivLo_106.2 ivLo_107.2)) (cover_join (cover_join ivLo_108.2 ivLo_109.2) (cover_join ivLo_110.2 ivLo_111.2))))
private theorem ivLo_grp_7 : cover 9470 38068 45983 := (cover_join (cover_join (cover_join (cover_join ivLo_112.2 ivLo_113.2) (cover_join ivLo_114.2 ivLo_115.2)) (cover_join (cover_join ivLo_116.2 ivLo_117.2) (cover_join ivLo_118.2 ivLo_119.2))) (cover_join (cover_join (cover_join ivLo_120.2 ivLo_121.2) (cover_join ivLo_122.2 ivLo_123.2)) (cover_join (cover_join ivLo_124.2 ivLo_125.2) (cover_join ivLo_126.2 ivLo_127.2))))
private theorem ivLo_grp_8 : cover 9470 45983 54446 := (cover_join (cover_join (cover_join (cover_join ivLo_128.2 ivLo_129.2) (cover_join ivLo_130.2 ivLo_131.2)) (cover_join (cover_join ivLo_132.2 ivLo_133.2) (cover_join ivLo_134.2 ivLo_135.2))) (cover_join (cover_join (cover_join ivLo_136.2 ivLo_137.2) (cover_join ivLo_138.2 ivLo_139.2)) (cover_join (cover_join ivLo_140.2 ivLo_141.2) (cover_join ivLo_142.2 ivLo_143.2))))
private theorem ivLo_grp_9 : cover 9470 54446 65388 := (cover_join (cover_join (cover_join (cover_join ivLo_144.2 ivLo_145.2) (cover_join ivLo_146.2 ivLo_147.2)) (cover_join (cover_join ivLo_148.2 ivLo_149.2) (cover_join ivLo_150.2 ivLo_151.2))) (cover_join (cover_join (cover_join ivLo_152.2 ivLo_153.2) (cover_join ivLo_154.2 ivLo_155.2)) (cover_join (cover_join ivLo_156.2 ivLo_157.2) (cover_join ivLo_158.2 ivLo_159.2))))
private theorem ivLo_grp_10 : cover 9470 65388 77040 := (cover_join (cover_join (cover_join (cover_join ivLo_160.2 ivLo_161.2) (cover_join ivLo_162.2 ivLo_163.2)) (cover_join (cover_join ivLo_164.2 ivLo_165.2) (cover_join ivLo_166.2 ivLo_167.2))) (cover_join (cover_join (cover_join ivLo_168.2 ivLo_169.2) (cover_join ivLo_170.2 ivLo_171.2)) (cover_join (cover_join ivLo_172.2 ivLo_173.2) (cover_join ivLo_174.2 ivLo_175.2))))
private theorem ivLo_grp_11 : cover 9470 77040 91187 := (cover_join (cover_join (cover_join (cover_join ivLo_176.2 ivLo_177.2) (cover_join ivLo_178.2 ivLo_179.2)) (cover_join (cover_join ivLo_180.2 ivLo_181.2) (cover_join ivLo_182.2 ivLo_183.2))) (cover_join (cover_join (cover_join ivLo_184.2 ivLo_185.2) (cover_join ivLo_186.2 ivLo_187.2)) (cover_join (cover_join ivLo_188.2 ivLo_189.2) (cover_join ivLo_190.2 ivLo_191.2))))
private theorem ivLo_grp_12 : cover 9470 91187 107499 := (cover_join (cover_join (cover_join (cover_join ivLo_192.2 ivLo_193.2) (cover_join ivLo_194.2 ivLo_195.2)) (cover_join (cover_join ivLo_196.2 ivLo_197.2) (cover_join ivLo_198.2 ivLo_199.2))) (cover_join (cover_join (cover_join ivLo_200.2 ivLo_201.2) (cover_join ivLo_202.2 ivLo_203.2)) (cover_join (cover_join ivLo_204.2 ivLo_205.2) (cover_join ivLo_206.2 ivLo_207.2))))
private theorem ivLo_grp_13 : cover 9470 107499 124918 := (cover_join (cover_join (cover_join (cover_join ivLo_208.2 ivLo_209.2) (cover_join ivLo_210.2 ivLo_211.2)) (cover_join (cover_join ivLo_212.2 ivLo_213.2) (cover_join ivLo_214.2 ivLo_215.2))) (cover_join (cover_join (cover_join ivLo_216.2 ivLo_217.2) (cover_join ivLo_218.2 ivLo_219.2)) (cover_join (cover_join ivLo_220.2 ivLo_221.2) (cover_join ivLo_222.2 ivLo_223.2))))
private theorem ivLo_grp_14 : cover 9470 124918 145664 := (cover_join (cover_join (cover_join (cover_join ivLo_224.2 ivLo_225.2) (cover_join ivLo_226.2 ivLo_227.2)) (cover_join (cover_join ivLo_228.2 ivLo_229.2) (cover_join ivLo_230.2 ivLo_231.2))) (cover_join (cover_join (cover_join ivLo_232.2 ivLo_233.2) (cover_join ivLo_234.2 ivLo_235.2)) (cover_join (cover_join ivLo_236.2 ivLo_237.2) (cover_join ivLo_238.2 ivLo_239.2))))
private theorem ivLo_grp_15 : cover 9470 145664 168897 := (cover_join (cover_join (cover_join (cover_join ivLo_240.2 ivLo_241.2) (cover_join ivLo_242.2 ivLo_243.2)) (cover_join (cover_join ivLo_244.2 ivLo_245.2) (cover_join ivLo_246.2 ivLo_247.2))) (cover_join (cover_join (cover_join ivLo_248.2 ivLo_249.2) (cover_join ivLo_250.2 ivLo_251.2)) (cover_join (cover_join ivLo_252.2 ivLo_253.2) (cover_join ivLo_254.2 ivLo_255.2))))
private theorem ivLo_grp_16 : cover 9470 168897 192971 := (cover_join (cover_join (cover_join (cover_join ivLo_256.2 ivLo_257.2) (cover_join ivLo_258.2 ivLo_259.2)) (cover_join (cover_join ivLo_260.2 ivLo_261.2) (cover_join ivLo_262.2 ivLo_263.2))) (cover_join (cover_join (cover_join ivLo_264.2 ivLo_265.2) (cover_join ivLo_266.2 ivLo_267.2)) (cover_join (cover_join ivLo_268.2 ivLo_269.2) (cover_join ivLo_270.2 ivLo_271.2))))
private theorem ivLo_grp_17 : cover 9470 192971 218599 := (cover_join (cover_join (cover_join (cover_join ivLo_272.2 ivLo_273.2) (cover_join ivLo_274.2 ivLo_275.2)) (cover_join (cover_join ivLo_276.2 ivLo_277.2) (cover_join ivLo_278.2 ivLo_279.2))) (cover_join (cover_join (cover_join ivLo_280.2 ivLo_281.2) (cover_join ivLo_282.2 ivLo_283.2)) (cover_join (cover_join ivLo_284.2 ivLo_285.2) (cover_join ivLo_286.2 ivLo_287.2))))
private theorem ivLo_grp_18 : cover 9470 218599 223606 := (cover_join (cover_join ivLo_288.2 ivLo_289.2) (cover_join ivLo_290.2 ivLo_291.2))
private theorem ivLo_all : cover 9470 10000 223606 := (cover_join (cover_join (cover_join (cover_join ivLo_grp_0 ivLo_grp_1) (cover_join ivLo_grp_2 ivLo_grp_3)) (cover_join (cover_join ivLo_grp_4 ivLo_grp_5) (cover_join ivLo_grp_6 (cover_join ivLo_grp_7 ivLo_grp_8)))) (cover_join (cover_join (cover_join ivLo_grp_9 ivLo_grp_10) (cover_join ivLo_grp_11 (cover_join ivLo_grp_12 ivLo_grp_13))) (cover_join (cover_join ivLo_grp_14 ivLo_grp_15) (cover_join ivLo_grp_16 (cover_join ivLo_grp_17 ivLo_grp_18)))))

-- Segment 2: [223606, 223607] at target 0.9465
private theorem ivMid_0 : (45224708292917876 ≤ squares 223607) ∧ cover 9465 223606 223607 :=
  @advance_step 223606 223607 0 0x0 45224708292917876 0 17918932848871013 15246064655 3684 49999643236 9465 (by decide) (by decide) (by decide) ivLo_291.1 (by decide +kernel) (by decide +kernel) sm_223606 cb_3684 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivMid_grp_0 : cover 9465 223606 223607 := ivMid_0.2
private theorem ivMid_all : cover 9465 223606 223607 := ivMid_grp_0

-- Segment 3: [223607, 312500] at target 0.9465
private theorem ivHi_0 : (45224708550981824 ≤ squares 225227) ∧ cover 9465 223607 225227 :=
  @advance_step 223607 225227 130 0x30103310301030705090d091309010905170d1d0f071103110709010b05090b051f110f190b0f05070b050b0f050723030b05070b0b0905230d0b091105050b050d05152503071709070503071705090b050b0b07031305110311010f0b1d010b090507050f0b1d051711010f350501030501052915010305230d0f010b1d030b0d 45224708292917876 258063948 17918932848871013 15246064655 3684 50000090449 9465 (by decide) (by decide) (by decide) ivMid_0.1 (by decide +kernel) (by decide +kernel) sm_223607 cb_3684 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_1 : (45224708805441487 ≤ squares 226819) ∧ cover 9465 225227 226819 :=
  @advance_step 225227 226819 130 0x1030d090505070f0b2b0515050507050505090b071d1103010f1317031309011105110b0f010b09131705170f19090d0f0109050d1b07030513030b17230d05050b05050f0b0501090b1d110b1309070b1b0109010f010f0b1707050b21070905010911010b2701030d0503050d110319032b090111030103012107090117050f0d 45224708550981824 254459663 17918932848871013 15246064655 3684 50000090449 9465 (by decide) (by decide) (by decide) ivHi_0.1 (by decide +kernel) (by decide +kernel) sm_223607 cb_3684 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_2 : (45224709056238184 ≤ squares 228469) ∧ cover 9465 226819 228469 :=
  @advance_step 226819 228469 130 0x70305070f0501091917050b03051303050111170511090b0703010f2907030d0905130f0b190913030b190335130313151d072d0d090b07051507090115010f010505030b0b01051703010b1103070f01030705150b0b0705050905073b03110d090511010b0b0f010b090705050f11011103071b190f132f05170503011d1b1303 45224708805441487 250796697 17918932848871013 15246064655 3684 50000090449 9465 (by decide) (by decide) (by decide) ivHi_1.1 (by decide +kernel) (by decide +kernel) sm_223607 cb_3684 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_3 : (45224709303699565 ≤ squares 229903) ∧ cover 9465 228469 229903 :=
  @advance_step 228469 229903 130 0x52f01050311050d11030501050305010b0b09050703050b290105030d0b0901051507030111090b070b110919090d050305131507150b190f05070301090d05030d0907090d030d0505031d0b2b09170d0515010517050901090d03010b090505050b1d0103130f050d030111051d1d09110105090705050311130f010305011d09 45224709056238184 247461381 17918932848871013 15246064655 3684 50000090449 9465 (by decide) (by decide) (by decide) ivHi_2.1 (by decide +kernel) (by decide +kernel) sm_223607 cb_3684 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_4 : (45224709547975221 ≤ squares 231493) ∧ cover 9465 229903 231493 :=
  @advance_step 229903 231493 130 0xb010f011109010b091d0b0709010f07051105030b05011b11191b2515011b0b0d0b090b010f0115070911010503251109010b0f05070b1b05010305110d091909130905230d1d0301090b1f051507030d0311250301030d0b030b010b0f01050b09070f1105050507090d2705050d0509050b07030d030b1d0d15010f010b090121 45224709303699565 244275656 17918932848871013 15246064655 3684 50000090449 9465 (by decide) (by decide) (by decide) ivHi_3.1 (by decide +kernel) (by decide +kernel) sm_223607 cb_3684 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_5 : (45224709788788141 ≤ squares 233231) ∧ cover 9465 231493 233231 :=
  @advance_step 231493 233231 130 0x91311090b010f0117031d0b012f21170117110b05090d0509070517030709171701091d0109110b0513090b0d090513031119090d0b1b01050b050f050111090d03051719032b290911010f11170b07050b090105150123050323050d03130311070f050b11010b03010b09133b0907170f110b110103070911070307030d031909 45224709547975221 240812920 17918932848871013 15246064655 3684 50000090449 9465 (by decide) (by decide) (by decide) ivHi_4.1 (by decide +kernel) (by decide +kernel) sm_223607 cb_3684 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_6 : (45224710026047026 ≤ squares 234851) ∧ cover 9465 233231 234851 :=
  @advance_step 233231 234851 130 0x30d1501050307090b1305090505071d090d05170f0d09010f17050109010f0b1905030103192f15110109070301170505090b1315050705030103050d050b090709110d050f170d150d090d1b010f0103051d0111090d3b110b031d130301030d0515130307090721050127130b270d030109230d0305050b010319030d0b0f0b07 45224709788788141 237258885 17918932848871013 15246064655 3684 50000090449 9465 (by decide) (by decide) (by decide) ivHi_5.1 (by decide +kernel) (by decide +kernel) sm_223607 cb_3684 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_7 : (45224710260027527 ≤ squares 236609) ∧ cover 9465 234851 236609 :=
  @advance_step 234851 236609 130 0x23090d15070b03170105090b1315070b050325050305190305191d0b0901270d090d110313090705091f0313110b0f17071109010b05152301110301031f03171713050901270d05090d11050b030d0305130305230501291b130b1b01110f1d0109130b1103050b29050b07150b05071d0301030d09010905010b0f0d090d17050b 45224710026047026 233980501 17918932848871013 15246064655 3684 50000090449 9465 (by decide) (by decide) (by decide) ivHi_6.1 (by decide +kernel) (by decide +kernel) sm_223607 cb_3684 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_8 : (45224710490607406 ≤ squares 238237) ∧ cover 9465 236609 238237 :=
  @advance_step 236609 238237 130 0x705090505130907030105091f0503050b012701050b09070313030103071d110911051101051d1d090d030d0b03190509010509290b0b1909070f251513390715050b110b0b050b0d0305050d170f0d17050901030507052d010f01030d091707110901211d070b030109010901350517030501150b0705090505011115050b0d11 45224710260027527 230579879 17918932848871013 15246064655 3684 50000090449 9465 (by decide) (by decide) (by decide) ivHi_7.1 (by decide +kernel) (by decide +kernel) sm_223607 cb_3684 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_9 : (45224710718099758 ≤ squares 239851) ∧ cover 9465 238237 239851 :=
  @advance_step 238237 239851 130 0x1050b17031303190f0511010b09111d07090b0d09070b090d030703050b131b13090105051b010319090d031f090d090b070503011d1507031309111f050b0f19030519171105031101150d030111050b03071b0b07150b1101030d050b09070f07090b2311190f010913110305070b0b0f05131703050115070907050f17050d09 45224710490607406 227492352 17918932848871013 15246064655 3684 50000090449 9465 (by decide) (by decide) (by decide) ivHi_8.1 (by decide +kernel) (by decide +kernel) sm_223607 cb_3684 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_10 : (45224710942555168 ≤ squares 241453) ∧ cover 9465 239851 241453 :=
  @advance_step 239851 241453 130 0xb0b071b011b01110503050507090b130901050313151705071b0d09170d09010509010b090d0f1d0705091d0d0509010b09050b0b110d1b0513030505070b0517111109070f0709010f132107050b0b0523030b290711030105151f030b0703012f05051703110b071103070b0f0d0901030117050307150d05090d03230d050f05 45224710718099758 224455410 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_9.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_11 : (45224711164155897 ≤ squares 243031) ∧ cover 9465 241453 243031 :=
  @advance_step 241453 243031 130 0x130b09112b030b170d05032b050509070905190f010f170703110b07050307030d0b27110b01091107030b0d03010515050d050f050d1b131d050b030d0f19031701090d11091107090d09012f0f0b0105090b0b0709010b0313050305050d170505030d0901091f0b0f1303070b030b0703230103071505010f0513030115130509 45224710942555168 221600729 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_10.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_12 : (45224711382778713 ≤ squares 244597) ∧ cover 9465 243031 244597 :=
  @advance_step 243031 244597 130 0x7050f05070511150d0b0907050515050b0703050b010b09050b0513090103051d07050317011115110109050b070b11032b090b0b050d0f13150d0515110705050b0913090b050b3b0103011b0117030b070917010305170d050505031d070503071703010911010917171f0925031305051105051d0503070b0f010907090d0329 45224711164155897 218622816 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_11.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_13 : (45224711598631714 ≤ squares 246217) ∧ cover 9465 244597 246217 :=
  @advance_step 244597 246217 130 0x70509050d050f110109011517171f05150501030d151d0109010f110b011b1f050b0b0505051103071b0109110d0901051b010317011b050501050b170301211101050311052b110311070b0907030529190503011511011513030b1f05030519270d032503070b030b010f01031719051505050d0b09070b0311011b01030d0f05 45224711382778713 215853001 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_12.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_14 : (45224711811679915 ≤ squares 247811) ∧ cover 9465 246217 247811 :=
  @advance_step 246217 247811 130 0xb1109010913090b050d030127010f1303010301090b19050f010911250b0b050b0b0f01090b051303011b07151309070b0515070929290b0d03012317051507170503050105030505070931050f05010509050507031d071103011105151101031701030715070b110b030b010b17031d230b13090b050d09011b0b051303051105 45224711598631714 213048201 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_13.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_15 : (45224712022098643 ≤ squares 249341) ∧ cover 9465 247811 249341 :=
  @advance_step 247811 249341 130 0xb0b05171d0313030b050b0b052509010313030507091315131d05093d0509010307090105090b0b05070f07050319030b0d030b0511190f010b050b0b03050709190503171905030b0d050917050b110d051b050709050117090d0b1b010b090109051303110111090b0507050509070b15010301210d03190b0b09051305110f01 45224711811679915 210418728 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_14.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_16 : (45224712229788987 ≤ squares 251059) ∧ cover 9465 249341 251059 :=
  @advance_step 249341 251059 130 0x105111d090d0901030b011d1d11030d0b03070f0507050509170109010b050b05090505071d172327290109250907090d0529112305150b0705351d0f05170d11110f0501050505030d05110f01031303130b1d090703010313050f0d110f0d0b09051119050b0b270d0305131501050b030d0301210d090103050501150d050919 45224712022098643 207690344 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_15.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_17 : (45224712434837612 ≤ squares 252607) ∧ cover 9465 251059 252607 :=
  @advance_step 251059 252607 130 0x1105171107171b110507050b0b090709071711110305130305051713090d0f0b07030505050703251529070b030b110b01150501150d0503050711030d09011511011b171d05170d090d0f01090129051103050507050b0907050305170505010b17051b050517190503170103170109010f0103050b01050b090519110b05090703 45224712229788987 205048625 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_16.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_18 : (45224712637203167 ≤ squares 254213) ∧ cover 9465 252607 254213 :=
  @advance_step 252607 254213 130 0x3010911110d0515230b110505010b05110305051111010b110901051507030d1d0307090b010907050b09070f0d150111090b0103130301051b050d0905051705070b0b1507050503051d050b01050b05150d2119030d45010313170515110d2309130307150b1105010b050505030727010305250b051705030d03111719170503 45224712434837612 202365555 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_17.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_19 : (45224712837014336 ≤ squares 255847) ∧ cover 9465 254213 255847 :=
  @advance_step 254213 255847 130 0x501232303050d0913031d0b0705030703130317010f131b050507030b0d0301090d17051d0b090b130f350501030715070b0301090105170b0305050d090d050511030513030b0d0509050703110b010f0b0b0705030b170103170b07050313050509010f0d23030b13031d2313111b011b0d09170511050507271d070901150723 45224712637203167 199811169 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_18.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_20 : (45224713034334962 ≤ squares 257503) ∧ cover 9465 255847 257503 :=
  @advance_step 255847 257503 130 0x103070f0d0b03051d0501110911010b11090d03050507090d0911011d0b050913110f07050f070f230d150d0911071b010b0b0329110b011b0d2101150b190907031d050d090109051317110503050b011b111d0115050d0b170505153b070b0901050b050f0d030703170d15070f0109011d0b0301090d17030109130907090703 45224712837014336 197320626 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_19.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_21 : (45224713229110963 ≤ squares 259157) ∧ cover 9465 257503 259157 :=
  @advance_step 257503 259157 130 0x51b0115410d0907090705050307091d011d0f171311050f070f1305030b0d0305050d030d15050705030103190b050b0b0b05150703111305050f0705030d0f130f05010901110f05170b07150d170b030d0b03070503010521051d0703190301051b051911090d090103010313270507330d03010311010f0d110b0f131d15130f 45224713034334962 194776001 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_20.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_22 : (45224713421441612 ≤ squares 260849) ∧ cover 9465 259157 260849 :=
  @advance_step 259157 260849 130 0x27010f110b070517050323051303111315050703110105030b25050f05070b150103010b0b1717090b2f051f11030105090109072119150721170505010509011711050503192719030705090b110109131109051305090d090d03070305010f13051d09050d09072705011507090d09050127110b1f052909050109110507050301 45224713229110963 192330649 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_21.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_23 : (45224713611286222 ≤ squares 262513) ∧ cover 9465 260849 262513 :=
  @advance_step 260849 262513 130 0x1090b130919150b07031111010b050907091f09070f050d170521010307050505090105170911011513170503010b291d0521171707030d0b031111070509171d0103050b11070505030d051b050d29030b0b050103131109190509070515130913090b05350127190b0b0509010f0b0d03010b0b030d090709131b0d0509010307 45224713421441612 189844610 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_22.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_24 : (45224713798759917 ≤ squares 264101) ∧ cover 9465 262513 264101 :=
  @advance_step 262513 264101 130 0x9070b0b0515010f05171903010907050f0109110b01030d050f05010f29011507052d1305031909010b0511050517030b0105090b012d0507050b09010b030d2d1309050d030109110b0d030709070b03250907090b050505070f170d1b17070b1b07030d0517210b170121050105090d0b030b170501050f05170d0f0d09011505 45224713611286222 187473695 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_23.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_25 : (45224713983958278 ≤ squares 265747) ∧ cover 9465 264101 265747 :=
  @advance_step 264101 265747 130 0x7090b050105510105051b0703050d03011b0111090b0b071703050d031129010313230301090b010509170d17050505090b050517010b290f0d0305050d0f0109110b13050307091f09010f110103070905050705030721250f05050b110111031105170127171305210b130b0503050b07150b050d0529091f09011b0103050d0b 45224713798759917 185198361 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_24.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_26 : (45224714166938771 ≤ squares 267341) ∧ cover 9465 265747 267341 :=
  @advance_step 265747 267341 130 0x1709050115050b190301090d0305051317030501212f0b1311050905050d03050d05050b090105170317010f13031d072707090b0103010305070f05071d030b251b1d0109011b011d0509130b09050111230301090b071511250511050f070b050b05030501150501031101030d050f1903231d070901090d05090b050513051709 45224713983958278 182980493 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_25.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_27 : (45224714347886203 ≤ squares 268843) ∧ cover 9465 267341 268843 :=
  @advance_step 267341 268843 130 0x1110301030115050103050b01090d03071b1f1105170521190905010901090507051b13233b2d05070b030d0f19030709111113091f15050d051d092901110b0f0505010505090d0517031107050509110d09010905010521010503050b010305070f01090705050b0b0509110103050d030b0109110b05010b05090109010f130b 45224714166938771 180947432 17918932852127576 15269847574 3848 57011590441 9465 (by decide) (by decide) (by decide) ivHi_26.1 (by decide +kernel) (by decide +kernel) sm_238771 cb_3848 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_28 : (45224714526697420 ≤ squares 270443) ∧ cover 9465 268843 270443 :=
  @advance_step 268843 270443 130 0x50f0d1b071b0507050b03070b0f011b0109050507111703050d0901091717010b1505011b0d051b05070f190503071b3b0703110b071103050b11130b0911051311050b11030b0705270b1309010905130301030519090705092317050d05090109070b0503010919090d1b1305050f0109051701030d05031f090507030b0d1511 45224714347886203 178811217 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_27.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_29 : (45224714703398495 ≤ squares 272053) ∧ cover 9465 270443 272053 :=
  @advance_step 270443 272053 130 0xd09110105150b011b0b070f05110b050703070b1103130f010f1705130923050b01110f05170111031f0f0109050b070b15130f19030505112b0901030b070b090d051d0307052101110b110b090d0f0507091d0505070f0507090d2711070b1501051b010b0b1109070b090b0705150b11070503050d090103070b110f1d010907 45224714526697420 176701075 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_28.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_30 : (45224714878001279 ≤ squares 273773) ∧ cover 9465 272053 273773 :=
  @advance_step 272053 273773 130 0x210b07090b2b09010b0b030b1f111705030d1d0f1741070919090115050109010f13270505170711030d0517090505010b030d1b01090501090b19050905070f070f3103011d050901151101170917071d11150d030d090103191d170319050503070f010b090501030507030b110b11010305071103170109010503071d09252105 45224714703398495 174602784 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_29.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_31 : (45224715050410829 ≤ squares 275399) ∧ cover 9465 273773 275399 :=
  @advance_step 273773 275399 130 0x503110d110f010b091d050b171305110f050105050f012903170505070b1709130b0305070b15131103050705030505010b05170305190b0f0b010b030d0b052111110703310b1b110d03010911132903070f1f1105050b0f050d090b010b0905070f070f01030d090b0b071b0d0b0911070317010b09050b0111171d051105090d 45224714878001279 172409550 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_30.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_32 : (45224715220866083 ≤ squares 276929) ∧ cover 9465 275399 276929 :=
  @advance_step 275399 276929 130 0x9010905110d1507050503010323010b0317110d21012107051705030105170319090d030b13050b0503250b0f010b0b03050d03190f13050307091311030507150d171507031d01030103110703070b050b05150109050103050d0f2b090d1d0905190b09070b15070b05091117050109010517050b09110b011b01050301170313 45224715050410829 170455254 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_31.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_33 : (45224715389301894 ≤ squares 278627) ∧ cover 9465 276929 278627 :=
  @advance_step 276929 278627 130 0x305050111091101030705270103050109131517130517090511072909071703050709010f0d1b0103130307170f070b090b0b11051f290f05050105170b110f1303011d050305250b0317050d030121010311010911010f110d05093501050925091f15070311050b010b0f0705031d050705053901090d090b1d0d03190f070313 45224715220866083 168435811 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_32.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_34 : (45224715555727996 ≤ squares 280327) ∧ cover 9465 278627 280327 :=
  @advance_step 278627 280327 130 0x51105131703050d05030b070b032b09071103011b071705110307090d09110715051d1305091705250b05091315011109130907031105050d0905050d030109110b1d011b070b090705092b0f070b05292f09070f07051d050503050109231911050f0513211d0501050b09010b11050f0705030105210d0901170f0b010f130b0b 45224715389301894 166426102 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_33.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_35 : (45224715720234406 ≤ squares 281839) ∧ cover 9465 280327 281839 :=
  @advance_step 280327 281839 130 0x10319030505070509050d091101210d05090103050d03010b1b010f050501090703114d010503251105030d0b050313050b051501050905130f01150705150d230b0509130919110b0305070905050507030b0d03070b0f05130527010907150b050703010f07210b0d050305050105150b0105031705070b170b270123150b0109 45224715555727996 164506410 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_34.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_36 : (45224715882938108 ≤ squares 283571) ∧ cover 9465 281839 283571 :=
  @advance_step 281839 283571 130 0x110b1507090b01170f2307051b410d0b0937030d0901110313050b03050b01030d1b17110105090d030d2903010311070b11030d05110b170301350503050507030105092b11090b05070341050513150b0d03010f0105051b230103070b051b0b01090735090d0f1701030501110b052107090703110b0b0d0503011b0513090709 45224715720234406 162703702 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_35.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_37 : (45224716043730082 ≤ squares 285091) ∧ cover 9465 283571 285091 :=
  @advance_step 283571 285091 130 0xb071511070f11130b1d0911010f171105010b05050313051109010301030501050f050b0715010511091d01030d0b090b0b050b011105050913110509051309070b0f1d1117010511050301031909110b01050311010b051109170105091113171103070b1b230b0115050d0305070515010515131709111d010515010511030501 45224715882938108 160791974 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_36.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_38 : (45224716202711691 ≤ squares 286777) ∧ cover 9465 285091 286777 :=
  @advance_step 285091 286777 130 0x5070901110b090705090d15110d050311012305030115050d05050305070901031905090d030b0b01211f0b27052b1b0721191d09010b05170907030d030117030b411d010b0329070503050711090b0109170505110109010f010b1d0901030d050b03131703050505110b2b21190f0b0103011d170515070b11090b1101050b09 45224716043730082 158981609 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_37.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_39 : (45224716359734450 ≤ squares 288649) ∧ cover 9465 286777 288649 :=
  @advance_step 286777 288649 130 0x13f05050b070b09011b050b0d051b050d090d051501091f03050d091909050d110503070901291b130b0f0703190f1d25050b210d05030505011b070b0b05230f1d0b07090127110d1115070b210109290b2b0503230507050517050901090b050b01030d1b0b05050709070313090705051b01092b030b05072d350d1b110b0b0b 45224716202711691 157022759 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_38.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_40 : (45224716514956932 ≤ squares 290161) ∧ cover 9465 288649 290161 :=
  @advance_step 288649 290161 130 0x1303110505171909050105050301090b0b0d0509050d2707110b05050301032f11070311070505032f0b0d051d030d0b030d0f1f150b0705090d0f05130f0b070b0517090b050709130305011b130307090111090109010f0105031f030d0905010901110305010905190f010f051d17010b0509050d1d050f110121070503110703 45224716359734450 155222482 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_39.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_41 : (45224716668506100 ≤ squares 291791) ∧ cover 9465 290161 291791 :=
  @advance_step 290161 291791 130 0xb1b070f051309010b0f0b011b3105030b07110b050b09170d0301112903010307090b051f05050f0d0323070907110301171d0503010b0b21010317050705050f0703231911090715010905110b1705171903051705010503011d030103050d032311050103110b070f011703010b091305090d09070313094305090d09070b0515 45224716514956932 153549168 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_40.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_42 : (45224716820297205 ≤ squares 293507) ∧ cover 9465 291791 293507 :=
  @advance_step 291791 293507 130 0x17090507050b09110d29050b09112905010323070505150103170111050f0705050509311b0d0503230b0b1d0b110703110b05070f11051909050105090d0505051d031917030b0b07090d17030505050109110d210b0d030b07170907110f1107090727011709050727010901090b130905170d03072f15010b09070b0313030b19 45224716668506100 151791105 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_41.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_43 : (45224716970306437 ≤ squares 295199) ∧ cover 9465 293507 295199 :=
  @advance_step 293507 295199 130 0xb2117050b1d0105170901031909050109190301170307110511091d070b0503050505070b0305131b1d0d0901050b410b15050d09130b0515071b0505071d0505031101030111030b071103050d030b0b110109010907110317230705090d05090b010905190f29051d011d03170b1105111305050f130311070b050b030d033723 45224716820297205 150009232 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_42.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_44 : (45224717118622915 ≤ squares 296827) ∧ cover 9465 295199 296827 :=
  @advance_step 295199 296827 130 0x711031701030d0307090109051305030d050b17230305010f0103051f0901030d0901031f033b070509052f0b070503110105050f070b111715070b110f0b17050d090511130b090105051b0501150103010907050305050b1f09070907171703051d3d0913030d0b170335110105030b05171705170d05150705050b0b09111101 45224716970306437 148316478 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_43.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_45 : (45224717265288975 ≤ squares 298601) ∧ cover 9465 296827 298601 :=
  @advance_step 296827 298601 130 0xb0503132d1d0519170f010919031305030b130313150d090d0901090d0f01090103350505170d050b0907150111030d1513030d03071b0b0715010b030d151d070b0f0717110b05050305050b072f090d050f050b010911111105050d050b291b190505030d2915070911130f0d030b050b19031f030109011b0b07090141090103 45224717118622915 146666060 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_44.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_46 : (45224717405827167 ≤ squares 300245) ∧ cover 9465 298601 300245 :=
  @advance_step 298601 300245 126 0x503071b0103170b010b1109130f1d1305090d09050711090717050b0913030d231d0515050b070b09010f0109111d050d21011b0b05070b15010301171b010f07031107030117030b0517051315190f050b0717091705070b170305170109050b053105272307050515010f0115110117090d0f010305010b0f13090d05 45224717265288975 140538192 17918932855401124 15308643812 4150 71515060929 9465 (by decide) (by decide) (by decide) ivHi_45.1 (by decide +kernel) (by decide +kernel) sm_267423 cb_4150 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_47 : (45224717549298018 ≤ squares 301793) ∧ cover 9465 300245 301793 :=
  @advance_step 300245 301793 130 0x31d05010323071507030b07050f0711090703012d1d0703010f07030b11050d051511010b0f010b0f231303010311071b010311050b0d032b050f050b0b0d0f1303050507150123030b070b051b010b090b071103070503050b011b070905050b010f071d0305010b0b2d0b01030109111707030d0f1d13030b0703010f01151d01 45224717405827167 143470851 17918932859263642 15339598639 4476 89708037169 9465 (by decide) (by decide) (by decide) ivHi_46.1 (by decide +kernel) (by decide +kernel) sm_299513 cb_4476 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_48 : (45224717691203554 ≤ squares 303463) ∧ cover 9465 301793 303463 :=
  @advance_step 301793 303463 130 0x1f090b13090105030513030d0905070505030b0d271d1d050703131505010f1303130905010307090505050109110d050b050b110f05070503011d090b0b070b170b1d110f11130b030505010505030b250517170f0d0b050b450b11010907050b21050715010f010317130b392b090103010b1d0509050d05050313091701091113 45224717549298018 141905536 17918932859263642 15339598639 4476 89708037169 9465 (by decide) (by decide) (by decide) ivHi_47.1 (by decide +kernel) (by decide +kernel) sm_299513 cb_4476 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_49 : (45224717831671175 ≤ squares 304949) ∧ cover 9465 303463 304949 :=
  @advance_step 303463 304949 130 0x50503190301030d030b11010f11051107090705050b09050d15170b070b150b2301050b030d0505090b070311011105030b05110111090507111b011513051d05051117050901171b07090b01030d09050b07030b0d1715050d0911110b130b090d150d1111030d090b0105031d01031701031305050911010307091f0301110305 45224717691203554 140467621 17918932859263642 15339598639 4476 89708037169 9465 (by decide) (by decide) (by decide) ivHi_48.1 (by decide +kernel) (by decide +kernel) sm_299513 cb_4476 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_50 : (45224717970719084 ≤ squares 306541) ∧ cover 9465 304949 306541 :=
  @advance_step 304949 306541 130 0x7030b05070b0b050905130509010b110b090709010f011b25030505071d0f011501090709050b1d0721070b050b0b1b170d05092b05050307091111130b090109050115013517050b090705030b110b110b170705030105150711030501030517070509010b091f0f0d1705050b093d030b0b0501090717150d030501032301110b 45224717831671175 139047909 17918932859263642 15339598639 4476 89708037169 9465 (by decide) (by decide) (by decide) ivHi_49.1 (by decide +kernel) (by decide +kernel) sm_299513 cb_4476 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_51 : (45224718108300213 ≤ squares 308303) ∧ cover 9465 306541 308303 :=
  @advance_step 306541 308303 130 0x9011b0d1d053b030703070b0905070b1d090d090d211d130f0b11010b0f0b070539191511010311110b05010311130505210507050b1d09131b0d09010f0d051501230b0505030505010509290b010f01050f11071109010b0b21010b09112503010515050d050905050d03051101050b1b110d090b1303010b1b07093501090d15 45224717970719084 137581129 17918932859263642 15339598639 4476 89708037169 9465 (by decide) (by decide) (by decide) ivHi_50.1 (by decide +kernel) (by decide +kernel) sm_299513 cb_4476 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_52 : (45224718244363025 ≤ squares 309929) ∧ cover 9465 308303 309929 :=
  @advance_step 308303 309929 130 0x1d151303011b0b0d0f01091f0511051d05031d0705170f05050b11010f0111090b0109070313031d0b13030729030111030b0501090709111d1305091305090b010f07031315050b0501030709250b05030103170b1d0501150d03071b0b25090b131115011117090d03110d09050109010509011513090d0b1b1719050305050105 45224718108300213 136062812 17918932859263642 15339598639 4476 89708037169 9465 (by decide) (by decide) (by decide) ivHi_51.1 (by decide +kernel) (by decide +kernel) sm_299513 cb_4476 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_53 : (45224718378952243 ≤ squares 311677) ∧ cover 9465 309929 311677 :=
  @advance_step 309929 311677 130 0x11052b0521010503050b01033b13051b0b0d150b0b050b05130305010b29210507050503130f0d0b0b390705050b0b0911131103190b050f051d010503110b0709170507030105090d031d130f230d05030705052303050b0711030b07050919110f010317131507091d0505010523050b270109051303051f050f05011d0b270501 45224718244363025 134589218 17918932859263642 15339598639 4476 89708037169 9465 (by decide) (by decide) (by decide) ivHi_52.1 (by decide +kernel) (by decide +kernel) sm_299513 cb_4476 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_54 : (45224718446712724 ≤ squares 312500) ∧ cover 9465 311677 312500 :=
  @advance_step 311677 312500 66 0x11170d0505030d0b1103050b11011505010b0f010907030b050105030123270d050b05090117030b01050f19110505350f0b0127050d030b29010305170117030103 45224718378952243 67760481 17918932859263642 15339598639 4476 89708037169 9465 (by decide) (by decide) (by decide) ivHi_53.1 (by decide +kernel) (by decide +kernel) sm_299513 cb_4476 (by decide) (by decide) (by decide) (Or.inr (by decide)) (by decide) (by decide +kernel)
private theorem ivHi_grp_0 : cover 9465 223607 249341 := (cover_join (cover_join (cover_join (cover_join ivHi_0.2 ivHi_1.2) (cover_join ivHi_2.2 ivHi_3.2)) (cover_join (cover_join ivHi_4.2 ivHi_5.2) (cover_join ivHi_6.2 ivHi_7.2))) (cover_join (cover_join (cover_join ivHi_8.2 ivHi_9.2) (cover_join ivHi_10.2 ivHi_11.2)) (cover_join (cover_join ivHi_12.2 ivHi_13.2) (cover_join ivHi_14.2 ivHi_15.2))))
private theorem ivHi_grp_1 : cover 9465 249341 275399 := (cover_join (cover_join (cover_join (cover_join ivHi_16.2 ivHi_17.2) (cover_join ivHi_18.2 ivHi_19.2)) (cover_join (cover_join ivHi_20.2 ivHi_21.2) (cover_join ivHi_22.2 ivHi_23.2))) (cover_join (cover_join (cover_join ivHi_24.2 ivHi_25.2) (cover_join ivHi_26.2 ivHi_27.2)) (cover_join (cover_join ivHi_28.2 ivHi_29.2) (cover_join ivHi_30.2 ivHi_31.2))))
private theorem ivHi_grp_2 : cover 9465 275399 301793 := (cover_join (cover_join (cover_join (cover_join ivHi_32.2 ivHi_33.2) (cover_join ivHi_34.2 ivHi_35.2)) (cover_join (cover_join ivHi_36.2 ivHi_37.2) (cover_join ivHi_38.2 ivHi_39.2))) (cover_join (cover_join (cover_join ivHi_40.2 ivHi_41.2) (cover_join ivHi_42.2 ivHi_43.2)) (cover_join (cover_join ivHi_44.2 ivHi_45.2) (cover_join ivHi_46.2 ivHi_47.2))))
private theorem ivHi_grp_3 : cover 9465 301793 312500 := (cover_join (cover_join ivHi_48.2 (cover_join ivHi_49.2 ivHi_50.2)) (cover_join (cover_join ivHi_51.2 ivHi_52.2) (cover_join ivHi_53.2 ivHi_54.2)))
private theorem ivHi_all : cover 9465 223607 312500 := (cover_join (cover_join ivHi_grp_0 ivHi_grp_1) (cover_join ivHi_grp_2 ivHi_grp_3))

private theorem higher_low : ∀ y : ℝ, 100000000 ≤ y → y ≤ 50000000000 → hError y ≤ 0.947 := by
  intro y hy0 hy1
  have hcov : cover 9470 10000 223607 := cover_join ivLo_all (cover_mono (by decide) ivMid_all)
  have hlo : (10000 : ℝ) ≤ Real.sqrt y :=
    (Real.le_sqrt (by norm_num) (by linarith only [hy0])).mpr (by norm_num; linarith only [hy0])
  have hhi : Real.sqrt y ≤ (223607 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num; linarith only [hy1])
  have h := hcov y (by linarith only [hy0]) hlo hhi
  norm_num only at h
  linarith only [h]

private theorem higher_high : ∀ y : ℝ, 50000000000 ≤ y → y ≤ 97656250000 → hError y ≤ 0.9465 := by
  intro y hy0 hy1
  have hcov : cover 9465 223606 312500 := cover_join ivMid_all ivHi_all
  have hlo : (223606 : ℝ) ≤ Real.sqrt y :=
    (Real.le_sqrt (by norm_num) (by linarith only [hy0])).mpr (by norm_num; linarith only [hy0])
  have hhi : Real.sqrt y ≤ (312500 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num; linarith only [hy1])
  have h := hcov y (by linarith only [hy0]) hlo hhi
  norm_num only at h
  linarith only [h]

end HigherPowerCert

section Accounting
open Real Finset Chebyshev

private def D64 : ℕ := 2 ^ 64
private def paid (n : ℕ) : ℕ := ∑ p ∈ Nat.primesLE n, ((D64 - 1) / p + 1)
private noncomputable def gridX (k : ℕ) : ℝ := (k : ℝ) ^ 2 / 1024
private noncomputable def gridY (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2 / 1024
private noncomputable def Rnorm (y : ℝ) : ℝ := Real.sqrt y * Real.log y

private theorem count_price_of {M : ℕ} {L : ℝ} (hLpos : 0 < L)
    (hlogM : ∀ t : ℝ, (M : ℝ) ≤ t → L ≤ Real.log t) (n : ℕ) :
    ((Nat.primesLE n).card : ℝ) ≤ (M : ℝ) + Chebyshev.psi n / L := by
  let ps := Nat.primesLE n
  have hc : (ps.filter (fun p => p < M)).card ≤ M := by
    have sub : ps.filter (fun p => p < M) ⊆ Finset.range M :=
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa only [Finset.card_range] using Finset.card_le_card sub
  have each (p : ℕ) (hm : p ∈ ps) :
      (1 : ℝ) ≤ (if p < M then 1 else 0) + (p.log n : ℝ) * Real.log p / L := by
    have hp := Nat.prime_of_mem_primesLE hm
    have hu := Nat.le_of_mem_primesLE hm
    have hR : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    by_cases small : p < M
    · simp only [small, ite_true, le_add_iff_nonneg_right]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hR)) hLpos.le
    · have vv : (M : ℝ) ≤ p := by exact_mod_cast (show M ≤ p by omega)
      have hl := hlogM (p : ℝ) vv
      have hlog : (1 : ℝ) ≤ p.log n := by exact_mod_cast Nat.log_pos hp.one_lt hu
      have prod := mul_le_mul hlog hl hLpos.le (Nat.cast_nonneg _)
      simp only [small, ite_false, zero_add]
      have hdiv : 1 ≤ (p.log n : ℝ) * Real.log p / L := (one_le_div hLpos).mpr (by linarith only [prod])
      linarith only [hdiv]
  have H := Finset.sum_le_sum each
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_boole] at H
  change (#ps : ℝ) ≤ _ at H
  rw [Chebyshev.psi_eq_sum_mul_log_prime]
  exact H.trans (add_le_add (by exact_mod_cast hc) le_rfl)

private theorem paid_bound (n : ℕ) :
    (paid n : ℝ) / (D64 : ℝ) ≤ (∑ p ∈ Nat.primesLE n, (1 : ℝ) / p) + ((Nat.primesLE n).card : ℝ) / D64 := by
  have hd : (0 : ℝ) < D64 := by norm_num [D64]
  have term (p : ℕ) (hp : p ∈ Nat.primesLE n) :
      ((((D64 - 1) / p + 1 : ℕ) : ℝ)) ≤ (D64 : ℝ) * (1 / (p : ℝ)) + 1 := by
    have pos := (Nat.prime_of_mem_primesLE hp).pos
    have hnat : (D64 - 1) / p * p ≤ D64 := (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
    have hr : ((((D64 - 1) / p : ℕ) : ℝ)) ≤ (D64 : ℝ) / p :=
      (le_div_iff₀ (by exact_mod_cast pos)).mpr (by exact_mod_cast hnat)
    simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul] using add_le_add hr (le_refl (1 : ℝ))
  have H := Finset.sum_le_sum term
  rw [← Nat.cast_sum] at H
  conv_rhs at H => rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  apply (div_le_iff₀ hd).mpr
  rw [add_mul, div_mul_cancel₀ _ hd.ne', mul_comm _ (D64 : ℝ)]
  exact H

private theorem grid_args {k : ℕ} (lo : 320000 ≤ k) (hi : k < 10000000) :
    100000000 ≤ gridY k ∧ gridY k ≤ 97656250000 ∧ 100000000 ≤ gridX k ∧
      Real.sqrt (gridY k) = ((k : ℝ) + 1) / 32 := by
  have a : (320000 : ℝ) ≤ k := by exact_mod_cast lo
  have b : (k : ℝ) + 1 ≤ 10000000 := by exact_mod_cast (show k + 1 ≤ 10000000 by omega)
  have lower := pow_le_pow_left₀ (show (0 : ℝ) ≤ 320000 by norm_num) a 2
  have up := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) b 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold gridY; nlinarith only [lower, a]
  · unfold gridY; nlinarith only [up]
  · unfold gridX; nlinarith only [lower]
  · unfold gridY
    rw [show ((k : ℝ) + 1) ^ 2 / 1024 = (((k : ℝ) + 1) / 32) ^ 2 by ring, Real.sqrt_sq (by positivity)]

private theorem grid_loss {k : ℕ} (lo : 320000 ≤ k) (hi : k < 10000000) :
    Rnorm (gridY k) * (Real.log (Real.log (gridY k)) - Real.log (Real.log (gridX k))) ≤ 0.0626 := by
  obtain ⟨ha, _, hc, hs⟩ := grid_args lo hi
  have kR : (320000 : ℝ) ≤ k := by exact_mod_cast lo
  have kp : (0 : ℝ) < k := by linarith
  have X := log_ge_18 hc
  have Xp : 0 < Real.log (gridX k) := by linarith
  have Yp : 0 < Real.log (gridY k) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 18) (log_ge_18 ha)
  have rat := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) kp)
  rw [Real.log_div (by positivity) kp.ne', show ((k : ℝ) + 1) / k - 1 = 1 / (k : ℝ) by field_simp; ring] at rat
  have inc : Real.log (gridY k) - Real.log (gridX k) ≤ 2 / (k : ℝ) := by
    unfold gridX gridY
    rw [Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [div_eq_mul_inv] at rat ⊢
    linarith only [rat]
  have ll := Real.log_le_sub_one_of_pos (div_pos Yp Xp)
  rw [Real.log_div Yp.ne' Xp.ne',
    show Real.log (gridY k) / Real.log (gridX k) - 1 =
      (Real.log (gridY k) - Real.log (gridX k)) / Real.log (gridX k) by field_simp] at ll
  have sqrat : ((k : ℝ) + 1) / k ≤ 1.0001 := (div_le_iff₀ kp).mpr (by linarith)
  have lograt : Real.log (gridY k) / Real.log (gridX k) ≤ 1.0001 := by
    apply (div_le_iff₀ Xp).mpr
    have hh : 2 / (k : ℝ) ≤ 0.0001 := (div_le_iff₀ kp).mpr (by linarith)
    linarith only [inc, hh, X]
  have e : Real.log (Real.log (gridY k)) - Real.log (Real.log (gridX k)) ≤
      (2 / (k : ℝ)) / Real.log (gridX k) :=
    ll.trans (div_le_div_of_nonneg_right inc Xp.le)
  unfold Rnorm
  rw [hs]
  calc
    _ ≤ (((k : ℝ) + 1) / 32 * Real.log (gridY k)) * ((2 / k) / Real.log (gridX k)) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    _ = (((k : ℝ) + 1) / k) * (Real.log (gridY k) / Real.log (gridX k)) / 16 := by ring
    _ ≤ (1.0001 * 1.0001 : ℝ) / 16 := by gcongr
    _ ≤ _ := by norm_num

private theorem accounting {X Y u cSmooth cHigh Lmax Lcut : ℝ} {M : ℕ}
    (hY : 100000000 ≤ Y) (hu : Real.sqrt Y ≤ u)
    (hLmax : Real.log Y ≤ Lmax) (hLcutPos : 0 < Lcut)
    (hlogM : ∀ t : ℝ, (M : ℝ) ≤ t → Lcut ≤ Real.log t)
    (hf : Rnorm Y * ((∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 : ℝ) / p) + higher ⌊Y⌋₊ -
      Real.log (Real.log Y) - 0.57721566492) ≤ (Chebyshev.psi Y - Y) / Real.sqrt Y + cSmooth)
    (power : hError Y ≤ cHigh)
    (hpsi : Chebyshev.psi Y - Y ≤ 0.94 * Real.sqrt Y)
    (hgrid : Rnorm Y * (Real.log (Real.log Y) - Real.log (Real.log X)) ≤ 0.0626)
    (numeric : 0.94 + cSmooth + cHigh + 0.0626 +
      u * Lmax * ((M : ℝ) + (u ^ 2 + 0.94 * u) / Lcut) / (2 ^ 64 : ℝ) ≤ 2) :
    (paid ⌊Y⌋₊ : ℝ) / (D64 : ℝ) ≤ Real.log (Real.log X) + 0.2614972128 + 2 / Rnorm Y := by
  have py : 0 < Y := by linarith
  have pr : 0 < Real.sqrt Y := Real.sqrt_pos.mpr py
  have hL : 0 < Real.log Y := Real.log_pos (by linarith)
  have pos : 0 < Rnorm Y := mul_pos pr hL
  have uq : Y ≤ u ^ 2 := (Real.sq_sqrt py.le).symm.le.trans (pow_le_pow_left₀ pr.le hu 2)
  have Rcap : Rnorm Y ≤ u * Lmax := mul_le_mul hu hLmax hL.le (pr.le.trans hu)
  have mid := hf.trans (add_le_add ((div_le_iff₀ pr).mpr hpsi) le_rfl)
  have hpi := count_price_of hLcutPos hlogM ⌊Y⌋₊
  rw [← Chebyshev.psi_eq_psi_coe_floor Y] at hpi
  have pd : 0.94 * Real.sqrt Y ≤ 0.94 * u := mul_le_mul_of_nonneg_left hu (by norm_num)
  have hpsi_u : Chebyshev.psi Y ≤ u ^ 2 + 0.94 * u := by linarith only [hpsi, uq, pd]
  have hdiv : Chebyshev.psi Y / Lcut ≤ (u ^ 2 + 0.94 * u) / Lcut :=
    div_le_div_of_nonneg_right hpsi_u hLcutPos.le
  have cnt : ((Nat.primesLE ⌊Y⌋₊).card : ℝ) ≤ (M : ℝ) + (u ^ 2 + 0.94 * u) / Lcut := by
    linarith only [hpi, hdiv]
  have hweight := paid_bound ⌊Y⌋₊
  have delta : Rnorm Y * ((paid ⌊Y⌋₊ : ℝ) / D64 - ∑ p ∈ Nat.primesLE ⌊Y⌋₊, (1 : ℝ) / p) ≤
      u * Lmax * ((M : ℝ) + (u ^ 2 + 0.94 * u) / Lcut) / (2 ^ 64 : ℝ) := by
    apply (mul_le_mul_of_nonneg_left ((sub_le_iff_le_add').mpr hweight) pos.le).trans
    rw [show (D64 : ℝ) = 2 ^ 64 by norm_num [D64], ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul Rcap cnt (Nat.cast_nonneg _) (by linarith only [pos.le, Rcap])) (by norm_num)
  have hpow : Rnorm Y * (0.31571845212 - higher ⌊Y⌋₊) ≤ cHigh := power
  have main : Rnorm Y * ((paid ⌊Y⌋₊ : ℝ) / D64 - Real.log (Real.log X) - 0.2614972128) ≤ 2 := by
    linarith only [delta, mid, hpow, hgrid, numeric]
  have quotient : (paid ⌊Y⌋₊ : ℝ) / D64 - Real.log (Real.log X) - 0.2614972128 ≤ 2 / Rnorm Y :=
    (le_div_iff₀ pos).mpr (by simpa only [mul_comm] using main)
  linarith only [quotient]

private theorem main_of_rh_and_psi (hRH : RiemannHypothesis)
    (hpsi_all : ∀ y : ℝ, 100000000 ≤ y → y ≤ 100000000000 → Chebyshev.psi y - y ≤ 0.94 * Real.sqrt y) :
    ∀ (x1 : ℕ), (320000 : ℕ) ≤ x1 → x1 < (32000000 : ℕ) → x1 < (10000000 : ℕ) →
      have x5 : ℕ := (2 : ℕ) ^ (64 : ℕ);
      have x6 : ℕ := (x1 + (1 : ℕ)) ^ (2 : ℕ) / (1024 : ℕ);
      have x7 : ℝ := ↑x1 ^ (2 : ℕ) / (1024 : ℝ);
      have x8 : ℝ := (↑x1 + (1 : ℝ)) ^ (2 : ℕ) / (1024 : ℝ);
      ↑(∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with Nat.Prime x9, ((x5 - (1 : ℕ)) / x9 + (1 : ℕ))) / ↑x5 ≤
        Real.log (Real.log x7) + 0.2614972128 + (2 : ℝ) / ((↑x1 + (1 : ℝ)) / (32 : ℝ) * Real.log x8) := by
  intro k hlo _ hhi
  obtain ⟨hY, hY', _, hr⟩ := grid_args hlo hhi
  have hfl : ⌊gridY k⌋₊ = (k + 1) ^ 2 / 1024 := by
    rw [show gridY k = ((((k + 1) ^ 2 : ℕ) : ℝ) / (1024 : ℕ)) by unfold gridY; push_cast; ring]
    exact (Nat.floor_div_natCast ((((k + 1) ^ 2 : ℕ) : ℝ)) 1024).trans (by rw [Nat.floor_natCast])
  have hc : Chebyshev.psi (gridY k) - gridY k ≤ 0.94 * Real.sqrt (gridY k) :=
    hpsi_all (gridY k) hY (by linarith only [hY'])
  have core : (paid ⌊gridY k⌋₊ : ℝ) / (D64 : ℝ) ≤
      Real.log (Real.log (gridX k)) + 0.2614972128 + 2 / Rnorm (gridY k) := by
    by_cases hlow : gridY k ≤ 50000000000
    · have hroot : Real.sqrt (gridY k) ≤ 223607 :=
        (Real.sqrt_le_left (by norm_num)).mpr (by norm_num; linarith only [hlow])
      exact accounting (M := 100000000) (Lcut := 18) hY hroot
        (log_le_25 hlow (by linarith only [hY])) (by norm_num) (fun t ht => log_ge_18 (by norm_num at ht ⊢; linarith))
        (smoothed_upper_1e8 hRH hY) (higher_low (gridY k) hY hlow) hc (grid_loss hlo hhi)
        (by norm_num)
    · have hge : 50000000000 ≤ gridY k := le_of_not_ge hlow
      have hroot : Real.sqrt (gridY k) ≤ 312500 :=
        (Real.sqrt_le_left (by norm_num)).mpr (by norm_num; linarith only [hY'])
      exact accounting (M := 500000000) (Lcut := 20) hY hroot
        (log_le_26 (by linarith only [hY']) (by linarith only [hY])) (by norm_num)
        (fun t ht => log_ge_20 (by norm_num at ht ⊢; linarith))
        (smoothed_upper_5e10 hRH hge) (higher_high (gridY k) hge hY') hc (grid_loss hlo hhi)
        (by norm_num)
  rw [hfl] at core
  dsimp only [Rnorm] at core
  rw [hr] at core
  simpa only [paid, D64, gridX, gridY, Nat.primesLE, Nat.primesBelow, Nat.succ_eq_add_one,
    Nat.cast_pow, Nat.cast_ofNat] using core

end Accounting

section Endpoints

private theorem psi_upper_all (y : ℝ) (hlo : 100000000 ≤ y) (hhi : y ≤ 100000000000) :
    Chebyshev.psi y - y ≤ 0.94 * Real.sqrt y := by
  by_cases h1 : y ≤ (10 : ℝ) ^ (10 : ℕ)
  · have h := (Conjectures.Cuts.Taska94d632967570e9e5d4aeac8 y (by norm_num; linarith only [hlo]) h1).1
    exact (le_abs_self _).trans h
  · by_cases h2 : y ≤ (25 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
    · have h := Conjectures.Cuts.Task1a84cf0e5a18f577266c9f75 y (le_of_not_ge h1) h2
      exact (le_abs_self _).trans h
    · by_cases h3 : y ≤ (5 : ℝ) * (10 : ℝ) ^ (10 : ℕ)
      · have h := Conjectures.Cuts.Task37c554ff148b52930367d702 y (lt_of_not_ge h2) h3
        exact (le_abs_self _).trans h
      · have h50 : (50000000000 : ℝ) ≤ y := by norm_num at h3; linarith only [h3]
        have hy0 : 0 ≤ y := by linarith only [hlo]
        set n : ℕ := ⌊y⌋₊
        have hn_lo : 50000000000 ≤ n :=
          Nat.le_floor (by norm_num; exact h50)
        have hn_hi : n ≤ (10 : ℕ) ^ (11 : ℕ) :=
          Nat.cast_le (α := ℝ).mp ((Nat.floor_le hy0).trans (by push_cast; linarith only [hhi]))
        have h205 := Conjectures.Cuts.Task205278aa2a17617033c3bd76 n hn_lo hn_hi
        have hsum : ∑ x4 ∈ Finset.range (n + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 =
            Chebyshev.psi y := by
          rw [Chebyshev.psi_eq_psi_coe_floor y, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
            Nat.range_succ_eq_Icc_zero]
        rw [hsum] at h205
        have hsub := (le_abs_self _).trans h205
        have hny : (n : ℝ) ≤ y := Nat.floor_le hy0
        have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt y := Real.sqrt_le_sqrt hny
        linarith only [hsub, hny, hsq]

end Endpoints

end Task99aa157bWork

theorem Conjectures.Cuts.Task99aa157bbe91de4957f74657 :
    ∀ (x1 : ℕ), (320000 : ℕ) ≤ x1 → x1 < (32000000 : ℕ) → x1 < (10000000 : ℕ) →
      have x5 : ℕ := (2 : ℕ) ^ (64 : ℕ);
      have x6 : ℕ := (x1 + (1 : ℕ)) ^ (2 : ℕ) / (1024 : ℕ);
      have x7 : ℝ := ↑x1 ^ (2 : ℕ) / (1024 : ℝ);
      have x8 : ℝ := (↑x1 + (1 : ℝ)) ^ (2 : ℕ) / (1024 : ℝ);
      ↑(∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with Nat.Prime x9, ((x5 - (1 : ℕ)) / x9 + (1 : ℕ))) / ↑x5 ≤
        Real.log (Real.log x7) + 0.2614972128 + (2 : ℝ) / ((↑x1 + (1 : ℝ)) / (32 : ℝ) * Real.log x8) :=
  Task99aa157bWork.main_of_rh_and_psi riemannHypothesis Task99aa157bWork.psi_upper_all

