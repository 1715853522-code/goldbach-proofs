import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Goldbach.RhSchoenfeldPsi

section

namespace TailTransfer

open Filter Finset MeasureTheory Real Set Topology Asymptotics
open scoped Interval
open GoldbachMertensSum (w g)

private noncomputable def primeSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p

private lemma rpow_lb {x₀ x q : ℝ} {a b : ℕ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (hq : 0 ≤ q)
    (hb : 0 < b) (h : q ^ b ≤ x₀ ^ a) : q ≤ x ^ ((a : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx0 : 0 ≤ x := hx₀.trans hx
  rw [← Real.rpow_le_rpow_iff hq (Real.rpow_nonneg hx0 _) hb',
    ← Real.rpow_mul hx0, div_mul_cancel₀ _ hb'.ne', Real.rpow_natCast, Real.rpow_natCast]
  exact h.trans (pow_le_pow_left₀ hx₀ hx a)

private lemma log_four_le : Real.log 4 ≤ 1.39 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9]

private lemma log_two_pi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
  Real.log_nonneg (by linarith only [Real.pi_gt_three])

private lemma log_ten_bounds : (2.302585 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.302586 := by
  have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h10]
  constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma schoenfeld_psi_large {t : ℝ} (ht : 30000 ≤ t) :
    |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) :=
  (SchoenfeldRH.schoenfeld_large_of_RH riemannHypothesis t ht).le

-- ============================================================
-- 2. Laplace transform bound on zero integral x1 and signed tail
-- ============================================================

section LaplaceTail

open Complex
open Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux (K m x1 gker)
private noncomputable abbrev tker := Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker

private noncomputable def lapDensity (L t : ℝ) : ℝ :=
  (1 + t) * Real.exp (-(L * t))

private lemma lap_shifted_norm (z : ℂ) (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖z‖ ≤ ‖z + (t : ℂ)‖ := by
  have h : ‖z‖ ^ 2 ≤ ‖z + (t : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    nlinarith only [mul_nonneg hz ht, sq_nonneg t]
  nlinarith only [h, norm_nonneg z, norm_nonneg (z + (t : ℂ))]

private lemma lap_moments {L : ℝ} (hL : 0 < L) :
    (∫ t : ℝ in Ioi 0, Real.exp (-(L * t))) = 1 / L ∧
      (∫ t : ℝ in Ioi 0, t * Real.exp (-(L * t))) = (1 / L) ^ 2 := by
  constructor
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (by norm_num) hL
    simpa only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] using h
  · have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hL
    norm_num [Real.Gamma_add_one] at h ⊢
    exact h

private lemma lap_total {L : ℝ} (hL : 0 < L) :
    IntegrableOn (lapDensity L) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, lapDensity L t) = 1 / L + 1 / L ^ 2 := by
  obtain ⟨h₀, h₁⟩ := lap_moments hL
  have i₀ : IntegrableOn (fun t : ℝ => Real.exp (-(L * t))) (Ioi 0) := by
    by_contra hn
    have h := integral_undef hn
    rw [h₀] at h
    exact (by positivity : (0 : ℝ) < 1 / L).ne' h
  have i₁ : IntegrableOn (fun t : ℝ => t * Real.exp (-(L * t))) (Ioi 0) := by
    by_contra hn
    have h := integral_undef hn
    rw [h₁] at h
    exact (by positivity : (0 : ℝ) < (1 / L) ^ 2).ne' h
  have heq : lapDensity L =
      (fun t : ℝ => Real.exp (-(L * t))) + (fun t : ℝ => t * Real.exp (-(L * t))) := by
    funext t
    simp [lapDensity, add_mul]
  rw [heq]
  refine ⟨i₀.add i₁, ?_⟩
  change (∫ t : ℝ in Ioi 0, Real.exp (-(L * t)) + t * Real.exp (-(L * t))) = _
  rw [integral_add i₀ i₁, h₀, h₁]
  ring

private lemma lap_original_bound {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : 0 < z.re) :
    ‖∫ u : ℝ in Ioi 0, Complex.exp (-z * u) * ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ)‖ ≤
      (1 / L + 1 / L ^ 2) / ‖z‖ := by
  let F : ℝ → ℝ → ℂ := fun u t => (lapDensity L t : ℂ) * Complex.exp (-(z + (t : ℂ)) * u)
  have hsplit : ∀ u t : ℝ,
      F u t = Complex.exp (-z * u) * (lapDensity (L + u) t : ℂ) := by
    intro u t
    dsimp only [F, lapDensity]
    rw [show -(z + (t : ℂ)) * (u : ℂ) = (-z) * (u : ℂ) + (((-(u * t) : ℝ) : ℝ) : ℂ) by
        push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp,
      show -((L + u) * t) = -(L * t) + -(u * t) by ring, Real.exp_add]
    push_cast
    ring
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hmem : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p ∈ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact ⟨hu, ht⟩
  have hFint : Integrable (Function.uncurry F) (μ.prod μ) := by
    have i₀ := integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0
    have i₁ := (lap_total hL).1
    apply (i₀.mul_prod i₁).mono'
    · apply Continuous.aestronglyMeasurable
      dsimp only [Function.uncurry, F, lapDensity]
      fun_prop
    · filter_upwards [hmem] with p hp
      obtain ⟨u, t⟩ := p
      obtain ⟨hu, ht⟩ := hp
      change 0 < u at hu
      change 0 < t at ht
      have hpos : 0 ≤ lapDensity L t := by dsimp [lapDensity]; positivity
      change ‖(lapDensity L t : ℂ) * Complex.exp (-(z + (t : ℂ)) * u)‖ ≤
        Real.exp (-z.re * u) * lapDensity L t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos,
        Complex.norm_exp, mul_comm (lapDensity L t)]
      apply mul_le_mul_of_nonneg_right _ hpos
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith only [mul_nonneg ht.le hu.le]
  have heq : (∫ u : ℝ in Ioi 0, Complex.exp (-z * u) *
        ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ)) =
      ∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ)) := by
    calc (∫ u : ℝ in Ioi 0, Complex.exp (-z * u) *
            ((1 / (L + u) + 1 / (L + u) ^ 2 : ℝ) : ℂ))
        = ∫ u : ℝ in Ioi 0, ∫ t : ℝ in Ioi 0, F u t := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro u hu
          have hp : 0 < L + u := add_pos hL hu
          simp_rw [hsplit]
          rw [integral_const_mul, integral_complex_ofReal, (lap_total hp).2]
      _ = ∫ t : ℝ in Ioi 0, ∫ u : ℝ in Ioi 0, F u t := integral_integral_swap hFint
      _ = ∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          have hr : (-(z + (t : ℂ))).re < 0 := by
            simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
            exact neg_neg_of_pos (add_pos hz ht)
          dsimp only [F]
          rw [integral_const_mul, integral_exp_mul_complex_Ioi hr]
          simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
            div_eq_mul_inv, inv_neg, neg_one_mul, neg_neg]
  rw [heq]
  obtain ⟨hI, hval⟩ := lap_total hL
  have hzne : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  calc ‖∫ t : ℝ in Ioi 0, (lapDensity L t : ℂ) / (z + (t : ℂ))‖
      ≤ ∫ t : ℝ in Ioi 0, lapDensity L t / ‖z‖ := by
        apply norm_integral_le_of_norm_le (hI.div_const _)
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have hpos : 0 ≤ lapDensity L t := by dsimp [lapDensity]; positivity
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
        exact div_le_div_of_nonneg_left hpos hzn (lap_shifted_norm z hz.le (le_of_lt ht))
    _ = (1 / L + 1 / L ^ 2) / ‖z‖ := by rw [integral_div, hval]

private lemma x1_eq_laplace {y : ℝ} (hy : 1 < y) (ρ : ℂ) :
    x1 y ρ = (Complex.exp ((ρ - 1) * (Real.log y : ℂ)) / ρ) *
      ∫ u : ℝ in Ioi 0, Complex.exp (-(1 - ρ) * u) *
        ((1 / (Real.log y + u) + 1 / (Real.log y + u) ^ 2 : ℝ) : ℂ) := by
  let L := Real.log y
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hL : 0 < L := Real.log_pos hy
  have himg : (fun u : ℝ => Real.exp (L + u)) '' Ioi 0 = Ioi y := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      change y < Real.exp (L + u)
      calc y = Real.exp L := (Real.exp_log hy0).symm
        _ < Real.exp (L + u) := Real.exp_lt_exp.mpr (lt_add_of_pos_right L hu)
    · intro ht
      have ht0 : 0 < t := hy0.trans ht
      refine ⟨Real.log t - L, sub_pos.mpr (Real.log_lt_log hy0 ht), ?_⟩
      change Real.exp (L + (Real.log t - L)) = t
      rw [show L + (Real.log t - L) = Real.log t by ring, Real.exp_log ht0]
  have hD (u : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (L + u)) (Real.exp (L + u)) u := by
    have hid : HasDerivAt (fun v : ℝ => L + v) 1 u := by
      simpa only [id_eq] using (hasDerivAt_id u).const_add L
    simpa only [Function.comp_def, mul_one] using ((Real.hasDerivAt_exp (L + u)).comp u hid)
  have hinj : Set.InjOn (fun u : ℝ => Real.exp (L + u)) (Ioi 0) :=
    fun _ _ _ _ he => add_left_cancel (Real.exp_injective he)
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ => (hD u).hasDerivWithinAt) hinj (fun t : ℝ => ((tker t : ℂ) * (t : ℂ) ^ ρ) / ρ)
  rw [himg] at hcv
  change ∫ t : ℝ in Ioi y, ((tker t : ℂ) * (t : ℂ) ^ ρ) / ρ = _
  rw [hcv, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change |Real.exp (L + u)| • (((tker (Real.exp (L + u)) : ℂ) *
      ((Real.exp (L + u) : ℝ) : ℂ) ^ ρ) / ρ) = _
  let v := L + u
  have hv : 0 < v := add_pos hL hu
  have he : 0 < Real.exp v := Real.exp_pos v
  have hjac : Real.exp v * tker (Real.exp v) = Real.exp (-v) * (1 / v + 1 / v ^ 2) := by
    dsimp only [tker]
    unfold Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker
    rw [Real.log_exp, Real.exp_neg]
    field_simp [he.ne', hv.ne']
  have hp : ((Real.exp v : ℝ) : ℂ) ^ ρ = Complex.exp (ρ * (v : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast he.ne'),
      ← Complex.ofReal_log he.le, Real.log_exp, mul_comm]
  have hpair : (Real.exp (-v) : ℂ) * Complex.exp (ρ * (v : ℂ)) =
      Complex.exp ((ρ - 1) * (L : ℂ)) * Complex.exp (-(1 - ρ) * (u : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [v]
    push_cast
    ring
  rw [abs_of_pos he, Complex.real_smul, hp]
  calc (Real.exp v : ℂ) * ((tker (Real.exp v) : ℂ) * Complex.exp (ρ * (v : ℂ)) / ρ)
      = ((Real.exp v * tker (Real.exp v) : ℝ) : ℂ) * Complex.exp (ρ * (v : ℂ)) / ρ := by
        push_cast; ring
    _ = ((Real.exp (-v) : ℂ) * Complex.exp (ρ * (v : ℂ))) *
          ((1 / v + 1 / v ^ 2 : ℝ) : ℂ) / ρ := by
        rw [hjac, Complex.ofReal_mul]; ring
    _ = _ := by rw [hpair]; dsimp [v]; ring

private lemma norm_x1_le_of_re_half {y : ℝ} (hy : 1 < y) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖x1 y ρ‖ ≤ (1 / Real.sqrt y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖ ^ 2 := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hL : 0 < Real.log y := Real.log_pos hy
  have hre : 0 < (1 - ρ).re := by simp [hρ]; norm_num
  have hnorm_sym : ‖1 - ρ‖ = ‖ρ‖ := by
    have hsq : ‖1 - ρ‖ ^ 2 = ‖ρ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [hρ]
      norm_num
    nlinarith only [hsq, norm_nonneg (1 - ρ), norm_nonneg ρ]
  have hexp : Real.exp ((ρ.re - 1) * Real.log y) = 1 / Real.sqrt y := by
    rw [hρ, show (1 / 2 - 1 : ℝ) * Real.log y = -(Real.log y / 2) by ring, Real.exp_neg,
      one_div]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy0]
    congr 1
    ring
  rw [x1_eq_laplace hy ρ, norm_mul, norm_div, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rw [hexp]
  have hlap := lap_original_bound hL (1 - ρ) hre
  rw [hnorm_sym] at hlap
  calc (1 / Real.sqrt y / ‖ρ‖) *
        ‖∫ u : ℝ in Ioi 0, Complex.exp (-(1 - ρ) * u) *
          ((1 / (Real.log y + u) + 1 / (Real.log y + u) ^ 2 : ℝ) : ℂ)‖
      ≤ (1 / Real.sqrt y / ‖ρ‖) * ((1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖) :=
        mul_le_mul_of_nonneg_left hlap (by positivity)
    _ = (1 / Real.sqrt y) * (1 / Real.log y + 1 / (Real.log y) ^ 2) / ‖ρ‖ ^ 2 := by ring

private lemma psi_tail_integral_bound {x b : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hxb : x ≤ b) :
    ∫ t in x..b, (Chebyshev.psi t - t) * g t ≤
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) +
        (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) := by
  have hx3 : (3 : ℝ) ≤ x := (by norm_num : (3 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hx
  have hx1 : (1 : ℝ) < x := by linarith
  have hb1 : (1 : ℝ) < b := lt_of_lt_of_le hx1 hxb
  have hx0 : 0 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hLb : 0 < Real.log b := Real.log_pos hb1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hmain := congrArg Complex.re
    (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.main_identity hx3 hxb)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hmain
  have hker_eq : (∫ t in x..b, (Chebyshev.psi t - t) * tker t) =
      ∫ t in x..b, (Chebyshev.psi t - t) * g t := rfl
  rw [hker_eq] at hmain
  let Ax : ℝ := (1 / Real.sqrt x) * (1 / Real.log x + 1 / (Real.log x) ^ 2)
  let Ab : ℝ := (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2)
  have hAxnn : 0 ≤ Ax := by dsimp [Ax]; positivity
  have hAbnn : 0 ≤ Ab := by dsimp [Ab]; positivity
  let e : {ρ : ℂ // riemannXi ρ = 0} ≃ K :=
    XiZetaOrder.zeroEquiv riemannXi
      (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
      SchoenfeldRH.riemannXi_zero_re_mem
  have htsum_re : |(∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re| ≤
      (1 / 20 : ℝ) * (Ax + Ab) := by
    have heq : (∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))) =
        ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (x1 x (ρ : ℂ) - x1 b (ρ : ℂ)) := by
      rw [← e.tsum_eq]
      refine tsum_congr fun ρ => ?_
      have hord : m (e ρ) = ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℕ) : ℂ) := by
        unfold m
        change ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℕ) : ℂ) = _
        rw [XiZetaOrder.order_eq riemannXi
          (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
          differentiable_riemannXi (ρ : ℂ) (SchoenfeldRH.riemannXi_zero_re_mem ρ.2)]
      rw [hord]
      rfl
    rw [heq]
    let f := fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (x1 x (ρ : ℂ) - x1 b (ρ : ℂ))
    let u := fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (Ax + Ab) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
    have hpt : ∀ ρ, ‖f ρ‖ ≤ u ρ := by
      intro ρ
      have hre := SchoenfeldRH.riemannXi_zero_re_of_RH riemannHypothesis ρ.2
      have hxbd := norm_x1_le_of_re_half hx1 hre
      have hbbd := norm_x1_le_of_re_half hb1 hre
      have hdiff : ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖ ≤ (Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2 := by
        calc ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖
            ≤ ‖x1 x (ρ : ℂ)‖ + ‖x1 b (ρ : ℂ)‖ := norm_sub_le _ _
          _ ≤ Ax / ‖(ρ : ℂ)‖ ^ 2 + Ab / ‖(ρ : ℂ)‖ ^ 2 := add_le_add hxbd hbbd
          _ = (Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2 := (add_div _ _ _).symm
      dsimp only [f, u]
      rw [norm_mul, Complex.norm_natCast]
      calc (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ‖x1 x (ρ : ℂ) - x1 b (ρ : ℂ)‖
          ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ((Ax + Ab) / ‖(ρ : ℂ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)
        _ = (Ax + Ab) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
    have hu : Summable u := (SchoenfeldRH.summable_zero_inv_norm_sq riemannHypothesis).mul_left _
    have hfn : Summable (fun ρ => ‖f ρ‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hu
    calc |(∑' ρ, f ρ).re|
        ≤ ‖∑' ρ, f ρ‖ := Complex.abs_re_le_norm _
      _ ≤ ∑' ρ, ‖f ρ‖ := norm_tsum_le_tsum_norm hfn
      _ ≤ ∑' ρ, u ρ := Summable.tsum_le_tsum hpt hfn hu
      _ = (Ax + Ab) * ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := tsum_mul_left
      _ ≤ (Ax + Ab) * (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left (SchoenfeldRH.tsum_zero_inv_norm_sq_le riemannHypothesis)
            (add_nonneg hAxnn hAbnn)
      _ = (1 / 20 : ℝ) * (Ax + Ab) := mul_comm _ _
  have hlog_nn : 0 ≤ Real.log (2 * Real.pi) * (gker x - gker b) := by
    apply mul_nonneg log_two_pi_nonneg
    apply sub_nonneg.mpr
    unfold gker
    apply one_div_le_one_div_of_le (mul_pos hx0 hLx)
    exact mul_le_mul hxb (Real.log_le_log hx0 hxb) hLx.le (hx0.trans_le hxb).le
  have hrem := Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.norm_E_le hx3 hxb
  have hrem_lower := (abs_le.mp ((Complex.abs_re_le_norm _).trans hrem)).1
  have hker_bd : 2 * tker x ≤ (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
    have hL1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr
      (Real.exp_one_lt_d9.le.trans (by linarith [show (2.72 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]))
    dsimp only [tker]
    unfold Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker
    have h1 : 2 * (Real.log x + 1) ≤ 4 * Real.log x := by linarith
    have h2 : (4 : ℝ) ≤ 0.01 * x := by linarith [show (400 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
    have htarget : (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) = 0.01 / (x * Real.log x) := by
      field_simp [hx0.ne', hLx.ne', hsx.ne']
      nlinarith only [Real.sq_sqrt hx0.le]
    rw [htarget]
    rw [show 2 * ((Real.log x + 1) / (x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ))) =
        (2 * (Real.log x + 1)) / (x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 2 * (Real.log x + 1) * (x * Real.log x) ≤ 4 * x * Real.log x ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hx0.le hLx.le)
      linarith
    have h4 : 4 * x * Real.log x ^ 2 ≤ 0.01 * (x ^ 2 * Real.log x ^ 2) := by
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hx0.le (sq_nonneg (Real.log x)))
      linarith
    linarith
  have hAx_eq : (1 / 20 : ℝ) * Ax =
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) := by
    dsimp [Ax]
    field_simp [hsx.ne', hLx.ne']
  have hAb_eq : (1 / 20 : ℝ) * Ab =
      (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) := by
    dsimp [Ab]
    ring
  have hsum_eq :
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) +
        (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) =
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 0.01 / Real.sqrt x) /
        (Real.sqrt x * Real.log x) := by ring
  have hzero_lower := (abs_le.mp htsum_re).1
  linarith only [hmain, hzero_lower, hlog_nn, hrem_lower, hker_bd,
    hAx_eq, hAb_eq, hsum_eq]

end LaplaceTail

private noncomputable def oddTail (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ (Finset.Icc K ⌊Real.log t / Real.log 2⌋₊).filter Odd,
    Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))

private lemma card_Icc_odd_mul_two_le (K N : ℕ) (hK : 3 ≤ K) :
    ((Finset.Icc K N).filter Odd).card * 2 ≤ N := by
  let A := (Finset.Icc K N).filter Odd
  let B := (Finset.Icc 2 N).filter Even
  have hsubA : A ⊆ Finset.Icc 2 N := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).1
    simp only [Finset.mem_Icc] at h ⊢
    omega
  have hsubB : B ⊆ Finset.Icc 2 N := Finset.filter_subset _ _
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hkA).2) (Finset.mem_filter.mp hkB).2
  have hle : A.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun k => k - 1) ?_ ?_
    · intro k hk
      obtain ⟨hI, hodd⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkK, hkN⟩ := Finset.mem_Icc.mp hI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
      obtain ⟨m, rfl⟩ := hodd
      exact ⟨m, by dsimp only; omega⟩
    · intro a ha b hb hab
      have ha' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hb' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      dsimp only at hab
      omega
  have hunion : A.card + B.card ≤ (Finset.Icc 2 N).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsubA hsubB)
  have hcard : (Finset.Icc 2 N).card ≤ N := by
    rw [Nat.card_Icc]
    omega
  dsimp only [A, B] at hle hunion
  omega

private lemma psi_sub_theta_split {t : ℝ} (ht : 8 ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t =
      Chebyshev.psi (Real.sqrt t) + Chebyshev.theta (t ^ (1 / 3 : ℝ)) + oddTail 5 t := by
  have ht0 : 0 < t := by linarith
  have ht2 : 2 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hst2 : 2 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) ht0.le]
    linarith
  have hN3 : 3 ≤ ⌊Real.log t / Real.log 2⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le)]
    rw [le_div_iff₀ hlog2]
    have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ t := by linarith
    have hlog := Real.log_le_log (by positivity) h8
    rw [Real.log_pow] at hlog
    simpa [mul_comm] using hlog
  set N : ℕ := ⌊Real.log t / Real.log 2⌋₊
  set M : ℕ := ⌊Real.log (Real.sqrt t) / Real.log 2⌋₊
  have hM1 : 1 ≤ M := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le),
      le_div_iff₀ hlog2]
    norm_num
    exact Real.log_le_log (by norm_num) hst2
  have hM_iff : ∀ m : ℕ, m ≤ M ↔ 2 * m ≤ N := by
    intro m
    have hdiv_nn : 0 ≤ Real.log t / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
    have hdiv_s : Real.log (Real.sqrt t) / Real.log 2 = (Real.log t / Real.log 2) / 2 := by
      rw [Real.log_sqrt ht0.le]
      ring
    rw [Nat.le_floor_iff (by rw [hdiv_s]; positivity),
      Nat.le_floor_iff hdiv_nn, hdiv_s, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    push_cast
    constructor <;> intro h <;> linarith
  have hdiff : Chebyshev.psi t - Chebyshev.theta t =
      ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta ht2]
    ring
  have hsplit_par : (∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      (∑ k ∈ (Finset.Icc 2 N).filter Even, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) +
        (∑ k ∈ (Finset.Icc 2 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) := by
    have hnot : (Finset.Icc 2 N).filter (fun k => ¬ Even k) = (Finset.Icc 2 N).filter Odd := by
      ext k
      simp [Nat.not_even_iff_odd]
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  have heven : (∑ k ∈ (Finset.Icc 2 N).filter Even, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      Chebyshev.psi (Real.sqrt t) := by
    have hpsi_s : Chebyshev.psi (Real.sqrt t) =
        ∑ m ∈ Finset.Icc 1 M, Chebyshev.theta ((Real.sqrt t) ^ ((1 : ℝ) / (m : ℝ))) := by
      rw [Chebyshev.psi_eq_theta_add_sum_theta hst2]
      have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp [M]
    rw [hpsi_s]
    symm
    refine Finset.sum_bij (fun m _ => 2 * m) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (hM_iff m).mp hmM⟩, even_two_mul m⟩
    · intro a _ b _ hab
      omega
    · intro k hk
      obtain ⟨hkI, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk2, hkN⟩ := Finset.mem_Icc.mp hkI
      refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, (hM_iff m).mpr (by omega)⟩, by omega⟩
    · intro m _
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
      congr 1
      push_cast
      ring
  have hodd : (∑ k ∈ (Finset.Icc 2 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) =
      Chebyshev.theta (t ^ (1 / 3 : ℝ)) + oddTail 5 t := by
    have hset : (Finset.Icc 2 N).filter Odd = insert 3 ((Finset.Icc 5 N).filter Odd) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hk2, hkN⟩, hodd_k⟩
        by_cases h3 : k = 3
        · exact Or.inl h3
        · refine Or.inr ⟨⟨?_, hkN⟩, hodd_k⟩
          by_contra hklt
          have : k = 2 ∨ k = 4 := by omega
          rcases this with rfl | rfl <;> exact absurd hodd_k (by decide)
      · rintro (rfl | ⟨⟨hk5, hkN⟩, hodd_k⟩)
        · exact ⟨⟨by omega, hN3⟩, by decide⟩
        · exact ⟨⟨by omega, hkN⟩, hodd_k⟩
    have hnotmem : (3 : ℕ) ∉ (Finset.Icc 5 N).filter Odd := by simp
    rw [hset, Finset.sum_insert hnotmem]
    unfold oddTail
    simp [N]
  rw [hdiff, hsplit_par, heven, hodd]
  ring

private lemma oddTail_nonneg (K : ℕ) (t : ℝ) : 0 ≤ oddTail K t :=
  Finset.sum_nonneg fun _ _ => Chebyshev.theta_nonneg _

private lemma g_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ g t := by
  have hl := Real.log_pos ht
  unfold g
  positivity


private lemma integrable_mono_mul_g {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0))
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => f t * g t) volume a b := by
  have hGc := GoldbachMertensSum.g_continuousOn (b := b) ha
  rw [← Set.uIcc_of_le hab] at hGc
  have hmono : MonotoneOn f (Set.uIcc a b) := hf.mono (by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact (by linarith : (0 : ℝ) ≤ a).trans ht.1)
  exact hmono.intervalIntegrable.mul_continuousOn hGc

private lemma abel_error {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Mertens.E₂p b - Mertens.E₂p a =
      (Chebyshev.theta b - b) * w b - (Chebyshev.theta a - a) * w a +
        ∫ t in a..b, (Chebyshev.theta t - t) * g t := by
  have hθeq : GoldbachMertensSum.theta = Chebyshev.theta :=
    funext Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev
  have hdiff : (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) =
      primeSum b - primeSum a := by
    unfold primeSum
    have heq : (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime =
        (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
    have hd := (Finset.Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
      (Finset.filter_subset Nat.Prime (Finset.Ioc 0 ⌊a⌋₊))
      (Finset.filter_subset Nat.Prime (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊))
    rw [heq, Finset.sum_union hd]
    ring
  have hs := GoldbachMertensSum.abel_reciprocal_sum ha hab
  rw [hθeq, hdiff] at hs
  have hB := GoldbachMertensSmooth.baseline ha hab
  change b * w b - a * w a + (∫ t in a..b, t * g t) =
    Real.log (Real.log b) - Real.log (Real.log a) at hB
  have hθ := GoldbachMertensSum.theta_mul_g_integrable ha hab
  rw [hθeq] at hθ
  have ht := GoldbachMertensSmooth.baseline_integrable ha hab
  change IntervalIntegrable (fun t => t * g t) volume a b at ht
  have hI := intervalIntegral.integral_sub hθ ht
  change primeSum b - Real.log (Real.log b) - Mertens.M -
    (primeSum a - Real.log (Real.log a) - Mertens.M) = _
  simp only [sub_mul, hI]
  linarith only [hs, hB]

private lemma tendsto_theta_boundary :
    Tendsto (fun b : ℝ => (Chebyshev.theta b - b) * w b) atTop (𝓝 0) := by
  have hzero : Tendsto (fun b : ℝ => (10 : ℝ) / b ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have hp : Tendsto (fun b : ℝ => b ^ (1 / 4 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop hp
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop ((10 : ℝ) ^ (8 : ℕ))] with b hb
  have hb0 : 0 < b := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hb1 : 1 < b := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hb2 : 2 ≤ b := by linarith [show (2 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
  have hbLarge : (30000 : ℝ) ≤ b := (by norm_num : (30000 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hb
  have hLb : 0 < Real.log b := Real.log_pos hb1
  have hLb1 : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb0).mpr
    (Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hb))
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hsch := schoenfeld_psi_large hbLarge
  have hsub := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hb2
  have hlog6 : Real.log b ≤ 6 * b ^ (1 / 6 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log b / 6)
    rw [Real.rpow_def_of_pos hb0, mul_one_div]
    linarith only [he]
  have hlog4 : Real.log b ≤ 4 * b ^ (1 / 4 : ℝ) := by
    have he := Real.add_one_le_exp (Real.log b / 4)
    rw [Real.rpow_def_of_pos hb0, mul_one_div]
    linarith only [he]
  have hpp : Chebyshev.psi b - Chebyshev.theta b ≤ 14 * Real.sqrt b := by
    have h1 : Real.log 4 * Real.sqrt b ≤ 2 * Real.sqrt b :=
      mul_le_mul_of_nonneg_right (log_four_le.trans (by norm_num)) hsb.le
    have h2 : 2 * b ^ (1 / 3 : ℝ) * Real.log b ≤ 2 * b ^ (1 / 3 : ℝ) * (6 * b ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog6 (by positivity)
    have h3 : b ^ (1 / 3 : ℝ) * b ^ (1 / 6 : ℝ) = Real.sqrt b := by
      rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]
      norm_num
    linarith only [hsub.2, h1, h2, h3]
  have hθ_abs : |Chebyshev.theta b - b| ≤
      Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b := by
    have hpi : (24 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_three]
    have hpsi24 : |Chebyshev.psi b - b| ≤ Real.sqrt b * (Real.log b) ^ 2 / 24 :=
      hsch.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi)
    rw [abs_le]
    obtain ⟨hl, hu⟩ := abs_le.mp hpsi24
    constructor <;> linarith only [hl, hu, hpp, hsub.1]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ w b by unfold w; positivity)]
  have hq : b ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ) = Real.sqrt b := by
    rw [← Real.rpow_add hb0, Real.sqrt_eq_rpow]
    norm_num
  have h1 : (Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b) * w b ≤
      10 / b ^ (1 / 4 : ℝ) := by
    have hw_rew : (Real.sqrt b * (Real.log b) ^ 2 / 24 + 14 * Real.sqrt b) * w b =
        Real.log b / (24 * Real.sqrt b) + 14 / (Real.sqrt b * Real.log b) := by
      unfold w
      field_simp [hb0.ne', hLb.ne', hsb.ne']
      nlinarith only [Real.sq_sqrt hb0.le]
    rw [hw_rew]
    have ht1 : Real.log b / (24 * Real.sqrt b) ≤ 1 / b ^ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hb0 _)]
      nlinarith only [hlog4, hq, Real.rpow_pos_of_pos hb0 (1 / 4 : ℝ)]
    have hb4_le : (100 : ℝ) ≤ b ^ (1 / 4 : ℝ) :=
      rpow_lb (by positivity) hb (by norm_num) (by norm_num) (by norm_num)
    have ht2 : 14 / (Real.sqrt b * Real.log b) ≤ 9 / b ^ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hb0 _)]
      have hs1 : Real.sqrt b ≤ Real.sqrt b * Real.log b :=
        le_mul_of_one_le_right hsb.le hLb1
      have h9 : 14 * b ^ (1 / 4 : ℝ) ≤ 9 * Real.sqrt b := by
        nlinarith only [hq, hb4_le, Real.rpow_pos_of_pos hb0 (1 / 4 : ℝ)]
      nlinarith only [h9, hs1]
    have h10 : (1 : ℝ) / b ^ (1 / 4 : ℝ) + 9 / b ^ (1 / 4 : ℝ) = 10 / b ^ (1 / 4 : ℝ) := by ring
    linarith only [ht1, ht2, h10]
  exact (mul_le_mul_of_nonneg_right hθ_abs (by unfold w; positivity)).trans h1

private lemma tendsto_zero_tail_b :
    Tendsto (fun b : ℝ => (1 / 20 : ℝ) * (1 / Real.sqrt b) *
      (1 / Real.log b + 1 / (Real.log b) ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => 1 / Real.sqrt b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun b : ℝ => 1 / Real.log b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h3 : Tendsto (fun b : ℝ => 1 / (Real.log b) ^ 2) atTop (𝓝 0) := by
    have := h2.mul h2
    simp only [mul_zero] at this
    refine this.congr fun b => by ring
  have h := ((tendsto_const_nhds (x := (1 / 20 : ℝ))).mul h1).mul (h2.add h3)
  simpa using h

private lemma log_bounds {x : ℝ} (hx : (10 : ℝ) ^ (13 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (15 : ℕ)) : 29 ≤ Real.log x ∧ Real.log x ≤ 35 := by
  have hx0 : 0 < x := (by positivity : (0 : ℝ) < 10 ^ (13 : ℕ)).trans_le hx
  have hlow := Real.log_le_log (by positivity : (0 : ℝ) < 10 ^ (13 : ℕ)) hx
  have hhigh := Real.log_le_log hx0 hhi
  rw [Real.log_pow] at hlow hhigh
  norm_num only [Nat.cast_ofNat] at hlow hhigh
  constructor <;> linarith only [hlow, hhigh, log_ten_bounds.1, log_ten_bounds.2]

private lemma sqrt_lower {x : ℝ} (hx : (10 : ℝ) ^ (13 : ℕ) ≤ x) :
    (3000000 : ℝ) ≤ Real.sqrt x := by
  rw [Real.le_sqrt (by norm_num) (by linarith [show (0 : ℝ) < 10 ^ (13 : ℕ) by positivity])]
  exact (by norm_num : (3000000 : ℝ) ^ 2 ≤ 10 ^ (13 : ℕ)).trans hx

private lemma psi_sqrt_relative {t : ℝ} (ht : (10 : ℝ) ^ (13 : ℕ) ≤ t) :
    |Chebyshev.psi (Real.sqrt t) - Real.sqrt t| ≤ 0.006 * Real.sqrt t := by
  have ht0 : 0 < t := (by positivity : (0 : ℝ) < 10 ^ (13 : ℕ)).trans_le ht
  have ht1 : 1 < t := (by norm_num : (1 : ℝ) < 10 ^ (13 : ℕ)).trans_le ht
  have hL : 0 ≤ Real.log t := (Real.log_pos ht1).le
  have hAlog : Real.log ((10 : ℝ) ^ (13 : ℕ)) ≤ 30 := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_ten_bounds.2]
  have hAexp : Real.exp ((1 / 8 : ℝ)⁻¹) ≤ (10 : ℝ) ^ (13 : ℕ) := by
    rw [← Real.le_log_iff_exp_le (by positivity)]
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_ten_bounds.1]
  have hAroot : (42 : ℝ) ≤ ((10 : ℝ) ^ (13 : ℕ)) ^ (1 / 8 : ℝ) :=
    rpow_lb (by positivity) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hratio : Real.log t / t ^ (1 / 8 : ℝ) ≤ 30 / 42 := by
    calc Real.log t / t ^ (1 / 8 : ℝ)
        ≤ Real.log ((10 : ℝ) ^ (13 : ℕ)) / ((10 : ℝ) ^ (13 : ℕ)) ^ (1 / 8 : ℝ) :=
          Real.log_div_self_rpow_antitoneOn (by norm_num : (0 : ℝ) < 1 / 8)
            hAexp (hAexp.trans ht) ht
      _ ≤ 30 / ((10 : ℝ) ^ (13 : ℕ)) ^ (1 / 8 : ℝ) :=
          div_le_div_of_nonneg_right hAlog (by positivity)
      _ ≤ 30 / 42 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hAroot
  have hroot8 : 0 < t ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hroot4 : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hlog : Real.log t ≤ (30 / 42 : ℝ) * t ^ (1 / 8 : ℝ) :=
    (div_le_iff₀ hroot8).mp hratio
  have hsq8 : (t ^ (1 / 8 : ℝ)) ^ (2 : ℕ) = t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have hsq4 : (t ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, Real.sqrt_eq_rpow]
    norm_num
  have hlogsq : (Real.log t) ^ 2 ≤ (25 / 49 : ℝ) * t ^ (1 / 4 : ℝ) := by
    have h := pow_le_pow_left₀ hL hlog 2
    rw [mul_pow, hsq8] at h
    norm_num at h
    exact h
  have hmul := mul_le_mul_of_nonneg_left hlogsq hroot4.le
  have hss : Real.sqrt (Real.sqrt t) = t ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
    norm_num
  have hschoenfeld := schoenfeld_psi_large (t := Real.sqrt t)
    ((by norm_num : (30000 : ℝ) ≤ 3000000).trans (sqrt_lower ht))
  rw [hss, Real.log_sqrt ht0.le] at hschoenfeld
  apply hschoenfeld.trans
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi)]
  have hpi := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Real.sqrt_nonneg t)
  nlinarith only [hmul, hsq4, hpi, Real.sqrt_nonneg t]

private lemma oddTail_five_le {t : ℝ} (ht : 2 ≤ t) :
    oddTail 5 t ≤ t ^ (1 / 5 : ℝ) * Real.log t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  set N : ℕ := ⌊Real.log t / Real.log 2⌋₊
  have hNle : (N : ℝ) ≤ Real.log t / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg ht1) hlog2.le)
  have hterm : ∀ k ∈ (Finset.Icc 5 N).filter Odd,
      Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))) ≤ Real.log 4 * t ^ (1 / 5 : ℝ) := by
    intro k hk
    have hk5 : (5 : ℕ) ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hk5r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
    have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) hk5r
    calc Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))
        ≤ Real.log 4 * t ^ ((1 : ℝ) / (k : ℝ)) :=
          Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le _)
      _ ≤ Real.log 4 * t ^ (1 / 5 : ℝ) := by gcongr
  have hcard : (((Finset.Icc 5 N).filter Odd).card : ℝ) ≤ Real.log t / (2 * Real.log 2) := by
    have hc := card_Icc_odd_mul_two_le 5 N (by decide)
    have hcr : (((Finset.Icc 5 N).filter Odd).card : ℝ) * 2 ≤ (N : ℝ) := by exact_mod_cast hc
    rw [le_div_iff₀ (by positivity)]
    calc (((Finset.Icc 5 N).filter Odd).card : ℝ) * (2 * Real.log 2)
        = ((((Finset.Icc 5 N).filter Odd).card : ℝ) * 2) * Real.log 2 := by ring
      _ ≤ (N : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hcr hlog2.le
      _ ≤ (Real.log t / Real.log 2) * Real.log 2 := mul_le_mul_of_nonneg_right hNle hlog2.le
      _ = Real.log t := div_mul_cancel₀ _ hlog2.ne'
  unfold oddTail
  calc (∑ k ∈ (Finset.Icc 5 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))))
      ≤ ∑ _k ∈ (Finset.Icc 5 N).filter Odd, Real.log 4 * t ^ (1 / 5 : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.Icc 5 N).filter Odd).card : ℝ) * (Real.log 4 * t ^ (1 / 5 : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log t / (2 * Real.log 2)) * (Real.log 4 * t ^ (1 / 5 : ℝ)) := by gcongr
    _ = t ^ (1 / 5 : ℝ) * Real.log t := by
        rw [hlog4]
        field_simp [hlog2.ne']

private lemma prime_power_bounds {t : ℝ} (ht : (10 : ℝ) ^ (13 : ℕ) ≤ t) :
    0.994 * Real.sqrt t ≤ Chebyshev.psi t - Chebyshev.theta t ∧
      Chebyshev.psi t - Chebyshev.theta t ≤
        1.006 * Real.sqrt t + 1.39 * t ^ (1 / 3 : ℝ) + t ^ (1 / 5 : ℝ) * Real.log t := by
  have ht8 : 8 ≤ t := (by norm_num : (8 : ℝ) ≤ 10 ^ (13 : ℕ)).trans ht
  have ht2 : 2 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨hl, hu⟩ := abs_le.mp (psi_sqrt_relative ht)
  have hsplit := psi_sub_theta_split ht8
  have hodd := oddTail_five_le ht2
  have htheta : Chebyshev.theta (t ^ (1 / 3 : ℝ)) ≤ 1.39 * t ^ (1 / 3 : ℝ) :=
    (Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0 _)).trans
      (mul_le_mul_of_nonneg_right log_four_le (Real.rpow_nonneg ht0 _))
  constructor
  · linarith only [hsplit, hl, Chebyshev.theta_nonneg (t ^ (1 / 3 : ℝ)), oddTail_nonneg 5 t]
  · linarith only [hsplit, hu, hodd, htheta]


private lemma integral_sqrt_mul_g_lower {x b : ℝ} (hx : 2 ≤ x)
    (hlog : 18 ≤ Real.log x) (hxb : x ≤ b) :
    1.9 / (Real.sqrt x * Real.log x) - 1.9 / (Real.sqrt b * Real.log b) ≤
      ∫ t in x..b, Real.sqrt t * g t := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  let H : ℝ → ℝ := fun t => 1.9 * (t ^ (-1 / 2 : ℝ) / Real.log t)
  let D : ℝ → ℝ := fun t =>
    t ^ (-3 / 2 : ℝ) * (0.95 / Real.log t + 1.9 / (Real.log t) ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc x b, HasDerivAt H (-D t) t := by
    intro t ht
    rw [Set.uIcc_of_le hxb] at ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have h1 : HasDerivAt (fun y : ℝ => y ^ (-1 / 2 : ℝ))
        ((-1 / 2 : ℝ) * t ^ ((-1 / 2 : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hq := (h1.div h2 hL.ne').const_mul (1.9 : ℝ)
    convert hq using 1
    dsimp only [D]
    have hexp : t ^ (-1 / 2 : ℝ) * t⁻¹ = t ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]
      norm_num
    rw [hexp]
    norm_num only [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]
    field_simp [hL.ne']
    ring
  have hDcont : ContinuousOn D (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hl := Real.continuousAt_log ht0.ne'
    have hp := Real.continuousAt_rpow_const t (-3 / 2 : ℝ) (Or.inl ht0.ne')
    dsimp only [D]
    exact (hp.mul ((continuousAt_const.div hl hL.ne').add
      (continuousAt_const.div (hl.pow 2) (pow_ne_zero 2 hL.ne')))).continuousWithinAt
  have hDint : IntervalIntegrable D volume x b := hDcont.intervalIntegrable
  have hftc : (∫ t in x..b, D t) = H x - H b := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hDint.neg
    rw [intervalIntegral.integral_neg] at h
    linarith only [h]
  have hIs : IntervalIntegrable (fun t => Real.sqrt t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Real.sqrt_le_sqrt h) hx hxb
  have hmono : (∫ t in x..b, D t) ≤ ∫ t in x..b, Real.sqrt t * g t := by
    apply intervalIntegral.integral_mono_on hxb hDint hIs
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hL18 : 18 ≤ Real.log t := hlog.trans (Real.log_le_log hx0 ht.1)
    have hrw : Real.sqrt t * g t =
        t ^ (-3 / 2 : ℝ) * (1 / Real.log t + 1 / (Real.log t) ^ 2) := by
      unfold g
      have hp : Real.sqrt t / t ^ (2 : ℕ) = t ^ (-3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]
        norm_num
      calc Real.sqrt t * ((Real.log t + 1) / (t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ)))
          = (Real.sqrt t / t ^ (2 : ℕ)) * ((Real.log t + 1) / Real.log t ^ (2 : ℕ)) := by ring
        _ = _ := by rw [hp]; congr 1; field_simp [hL.ne']
    rw [hrw]
    dsimp only [D]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht0.le _)
    apply sub_nonneg.mp
    have heq : (1 / Real.log t + 1 / Real.log t ^ 2) -
        (0.95 / Real.log t + 1.9 / Real.log t ^ 2) =
        (0.05 * Real.log t - 0.9) / Real.log t ^ 2 := by
      field_simp [hL.ne']
      ring
    rw [heq]
    exact div_nonneg (by linarith only [hL18]) (sq_nonneg _)
  have hH : ∀ t, 0 < t → H t = 1.9 / (Real.sqrt t * Real.log t) := by
    intro t ht
    dsimp only [H]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    ring
  rw [hftc, hH x hx0, hH b (hx0.trans_le hxb)] at hmono
  exact hmono

private lemma prime_power_endpoint_upper {x : ℝ} (hx : (10 : ℝ) ^ (14 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (15 : ℕ)) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 1.02 * Real.sqrt x := by
  have hx13 : (10 : ℝ) ^ (13 : ℕ) ≤ x := (by norm_num : (10 : ℝ) ^ (13 : ℕ) ≤ 10 ^ (14 : ℕ)).trans hx
  have hx0 : 0 < x := (by positivity : (0 : ℝ) < 10 ^ (14 : ℕ)).trans_le hx
  have hc : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
  have ho : 0 ≤ x ^ (1 / 5 : ℝ) := Real.rpow_nonneg hx0.le _
  have hroot6 : (200 : ℝ) ≤ x ^ (1 / 6 : ℝ) :=
    rpow_lb (by positivity) hx (by norm_num) (by norm_num) (by norm_num)
  have hroot10 : (10000 : ℝ) ≤ x ^ (3 / 10 : ℝ) :=
    rpow_lb (by positivity) hx (by norm_num) (by norm_num) (by norm_num)
  have hpc : x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]
    norm_num
  have hpo : x ^ (1 / 5 : ℝ) * x ^ (3 / 10 : ℝ) = Real.sqrt x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]
    norm_num
  have hcbd := mul_le_mul_of_nonneg_left hroot6 hc
  have hobd := mul_le_mul_of_nonneg_left hroot10 ho
  rw [hpc] at hcbd
  rw [hpo] at hobd
  have hlogbd := mul_le_mul_of_nonneg_left (log_bounds hx13 hhi).2 ho
  have hP := (prime_power_bounds hx13).2
  nlinarith only [hP, hcbd, hobd, hlogbd, Real.sqrt_nonneg x]

private lemma prime_power_tail_lower {x b : ℝ} (hx : (10 : ℝ) ^ (14 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (15 : ℕ)) (hxb : x ≤ b) :
    (Chebyshev.psi x - Chebyshev.theta x) * w x -
      (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t) ≤
        -0.86 / (Real.sqrt x * Real.log x) + 1.9 / (Real.sqrt b * Real.log b) := by
  have hx13 : (10 : ℝ) ^ (13 : ℕ) ≤ x := (by norm_num : (10 : ℝ) ^ (13 : ℕ) ≤ 10 ^ (14 : ℕ)).trans hx
  have hx0 : 0 < x := (by positivity : (0 : ℝ) < 10 ^ (14 : ℕ)).trans_le hx
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 10 ^ (14 : ℕ)).trans_le hx
  have hx2 : 2 ≤ x := (by norm_num : (2 : ℝ) ≤ 10 ^ (14 : ℕ)).trans hx
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hD : 0 < Real.sqrt x * Real.log x := mul_pos hs hL
  have hDb : 0 < Real.sqrt b * Real.log b :=
    mul_pos (Real.sqrt_pos.mpr (hx0.trans_le hxb)) (Real.log_pos (hx1.trans_le hxb))
  have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono h) hx2 hxb
  have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.theta_mono h) hx2 hxb
  have hIP : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * g t) volume x b := by
    simpa only [sub_mul] using hIψ.sub hIθ
  have hIs : IntervalIntegrable (fun t => Real.sqrt t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Real.sqrt_le_sqrt h) hx2 hxb
  have hIbound : 0.994 * (∫ t in x..b, Real.sqrt t * g t) ≤
      ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
    have hmono := intervalIntegral.integral_mono_on hxb (hIs.const_mul (0.994 : ℝ)) hIP
      (fun t ht => by
        have h := mul_le_mul_of_nonneg_right (prime_power_bounds (hx13.trans ht.1)).1
          (g_nonneg (hx1.trans_le ht.1))
        simpa only [mul_assoc] using h)
    simpa only [intervalIntegral.integral_const_mul] using hmono
  have hS := integral_sqrt_mul_g_lower hx2
    ((by norm_num : (18 : ℝ) ≤ 29).trans (log_bounds hx13 hhi).1) hxb
  have hE : (Chebyshev.psi x - Chebyshev.theta x) * w x ≤
      1.02 / (Real.sqrt x * Real.log x) := by
    have h := mul_le_mul_of_nonneg_right (prime_power_endpoint_upper hx hhi)
      (show 0 ≤ w x by unfold w; positivity)
    have heq : (1.02 * Real.sqrt x) * w x = 1.02 / (Real.sqrt x * Real.log x) := by
      unfold w
      field_simp [hx0.ne', hL.ne', hs.ne']
      nlinarith only [Real.sq_sqrt hx0.le]
    rwa [heq] at h
  have hSlower := mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 0.994)
  calc (Chebyshev.psi x - Chebyshev.theta x) * w x -
        (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t)
      ≤ 1.02 / (Real.sqrt x * Real.log x) -
        0.994 * (1.9 / (Real.sqrt x * Real.log x) - 1.9 / (Real.sqrt b * Real.log b)) :=
        sub_le_sub hE (hSlower.trans hIbound)
    _ = -0.8686 / (Real.sqrt x * Real.log x) + 1.8886 / (Real.sqrt b * Real.log b) := by ring
    _ ≤ -0.86 / (Real.sqrt x * Real.log x) + 1.9 / (Real.sqrt b * Real.log b) := by
      exact add_le_add (div_le_div_of_nonneg_right (by norm_num) hD.le)
        (div_le_div_of_nonneg_right (by norm_num) hDb.le)

private lemma psi_tail_small {x b : ℝ} (hx : (10 : ℝ) ^ (13 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (15 : ℕ)) (hxb : x ≤ b) :
    (∫ t in x..b, (Chebyshev.psi t - t) * g t) ≤
      0.06 / (Real.sqrt x * Real.log x) +
        (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) := by
  have h := psi_tail_integral_bound
    ((by norm_num : (10 : ℝ) ^ (8 : ℕ) ≤ 10 ^ (13 : ℕ)).trans hx) hxb
  have hL : 0 < Real.log x := lt_of_lt_of_le (by norm_num) (log_bounds hx hhi).1
  have hs : 0 < Real.sqrt x := lt_of_lt_of_le (by norm_num) (sqrt_lower hx)
  have hInvL : 1 / Real.log x ≤ (1 / 29 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (log_bounds hx hhi).1
  have hInvS : 0.01 / Real.sqrt x ≤ (0.01 / 3000000 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (sqrt_lower hx)
  have hC : (1 / 20 : ℝ) * (1 + 1 / Real.log x) + 0.01 / Real.sqrt x ≤ 0.06 := by
    linarith only [hInvL, hInvS]
  exact h.trans (add_le_add (div_le_div_of_nonneg_right hC (mul_pos hs hL).le) le_rfl)

theorem mertens_neg_E2p_le_psi_endpoint {x : ℝ} (hx : (10 : ℝ) ^ (14 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (15 : ℕ)) :
    -(Mertens.E₂p x) ≤ (x - Chebyshev.psi x) * GoldbachMertensSum.w x -
      0.8 / (Real.sqrt x * Real.log x) := by
  have hx13 : (10 : ℝ) ^ (13 : ℕ) ≤ x := (by norm_num : (10 : ℝ) ^ (13 : ℕ) ≤ 10 ^ (14 : ℕ)).trans hx
  have hx2 : 2 ≤ x := (by norm_num : (2 : ℝ) ≤ 10 ^ (14 : ℕ)).trans hx
  have hE : Tendsto Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have hPtail : Tendsto (fun b : ℝ => 1.9 / (Real.sqrt b * Real.log b)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun b : ℝ => 1.9 / Real.sqrt b) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    have h2 : Tendsto (fun b : ℝ => 1 / Real.log b) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h := h1.mul h2
    simp only [mul_zero] at h
    exact h.congr (fun b => by ring)
  have htend : Tendsto (fun b : ℝ => -Mertens.E₂p b + (Chebyshev.theta b - b) * w b +
      (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) +
      1.9 / (Real.sqrt b * Real.log b) +
      ((x - Chebyshev.psi x) * w x - 0.8 / (Real.sqrt x * Real.log x))) atTop
      (𝓝 ((x - Chebyshev.psi x) * w x - 0.8 / (Real.sqrt x * Real.log x))) := by
    simpa using (((hE.neg.add tendsto_theta_boundary).add tendsto_zero_tail_b).add hPtail).add
      (tendsto_const_nhds (x := (x - Chebyshev.psi x) * w x - 0.8 / (Real.sqrt x * Real.log x)))
  apply ge_of_tendsto htend
  filter_upwards [eventually_ge_atTop x] with b hxb
  have hA := abel_error hx2 hxb
  have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono h) hx2 hxb
  have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.theta_mono h) hx2 hxb
  have hIt : IntervalIntegrable (fun t => t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => h) hx2 hxb
  have hdecomp : (∫ t in x..b, (Chebyshev.theta t - t) * g t) =
      (∫ t in x..b, (Chebyshev.psi t - t) * g t) -
        (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t) := by
    have hL1 : IntervalIntegrable (fun t => (Chebyshev.psi t - t) * g t) volume x b := by
      simpa only [sub_mul] using hIψ.sub hIt
    have hL2 : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * g t) volume x b := by
      simpa only [sub_mul] using hIψ.sub hIθ
    rw [← intervalIntegral.integral_sub hL1 hL2]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  have hEnd : (x - Chebyshev.theta x) * w x =
      (x - Chebyshev.psi x) * w x + (Chebyshev.psi x - Chebyshev.theta x) * w x := by ring
  have hEq : -Mertens.E₂p x = -Mertens.E₂p b + (Chebyshev.theta b - b) * w b +
      (x - Chebyshev.psi x) * w x + (∫ t in x..b, (Chebyshev.psi t - t) * g t) +
      ((Chebyshev.psi x - Chebyshev.theta x) * w x -
        (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t)) := by
    have hneg : (x - Chebyshev.theta x) * w x = -(Chebyshev.theta x - x) * w x := by ring
    linarith only [hA, hdecomp, hEnd, hneg]
  have hP := prime_power_tail_lower hx hhi hxb
  have hΨ := psi_tail_small hx13 hhi hxb
  have hC : 0.06 / (Real.sqrt x * Real.log x) + -0.86 / (Real.sqrt x * Real.log x) =
      -(0.8 / (Real.sqrt x * Real.log x)) := by ring
  linarith only [hEq, hP, hΨ, hC]

end TailTransfer

namespace G6LowerEndpoint

private theorem log_bound : Real.log (800000 : ℝ) ≤ 13.60 := by
  rw [show (800000 : ℝ) = 2 ^ (8 : ℕ) * 5 ^ (5 : ℕ) by norm_num,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]

theorem zero_bound :
    (2500001 : ℝ) * SchoenfeldRH.zeroSumW (2500001 + 1 / 2) ≤ 29.91 := by
  let B : ℝ := 2500001 + 1 / 2
  have hB : 50 ≤ B := by norm_num [B]
  have hlo : 1 ≤ B / Real.pi := by rw [one_le_div Real.pi_pos]; linarith only [hB, Real.pi_lt_d2]
  have hhi : B / Real.pi ≤ 800000 := by rw [div_le_iff₀ Real.pi_pos]; dsimp [B]; linarith only [Real.pi_gt_d2]
  have hlog := (Real.log_le_log (by linarith only [hlo] : 0 < B / Real.pi) hhi).trans log_bound
  have hsq := pow_le_pow_left₀ (Real.log_nonneg hlo) hlog 2
  have hdiv : Real.log (B / Real.pi) ^ 2 / (2 * Real.pi) ≤ 29.46 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hsq, Real.pi_gt_d2]
  have hz := SchoenfeldRH.zeroSumW_le_of_RH' riemannHypothesis B hB
  have hn := SchoenfeldRH.zeroSumW_nonneg B
  change 2500001 * SchoenfeldRH.zeroSumW B ≤ 29.91
  dsimp only [B] at *
  linarith only [hz, hn, hdiv]

theorem odd_parameter (k : ℕ) : (2500001 : ℝ) ≠ 2 * k := by
  intro h
  have h' : 2500001 = 2 * k := by exact_mod_cast h
  omega

theorem psi_lower_fixed {x : ℝ} (hx : 2 ≤ x) :
    x - Chebyshev.psi x ≤ x / 2500000 + 29.91 * Real.sqrt x + 34 := by
  let n := ⌊x⌋₊
  have hn : 2 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hψ := SchoenfeldRH.sub_psi_le_of_RH riemannHypothesis n hn 2500001 (by norm_num) odd_parameter
  have hcoeff := mul_le_mul_of_nonneg_left zero_bound (by positivity : 0 ≤ Real.sqrt (n : ℝ) + 1)
  have hroot := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnx) (by norm_num : (0 : ℝ) ≤ 29.91)
  have hfrac : (n : ℝ) / (2500001 + 1) ≤ x / 2500000 := by
    calc _ ≤ x / (2500001 + 1) := div_le_div_of_nonneg_right hnx (by norm_num)
      _ ≤ x / 2500000 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  linarith only [hψ, hcoeff, hroot, hfrac, hxn]

theorem high_endpoint {x : ℝ} (hx : (130000000000000 : ℝ) ≤ x) :
    x - Chebyshev.psi x ≤ 2964e-9 * x + 0.79 * Real.sqrt x := by
  have hs : (11400000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hm := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)
  rw [← sq, Real.sq_sqrt (by linarith only [hx] : 0 ≤ x)] at hm
  linarith only [psi_lower_fixed (x := x) (by linarith only [hx]), hs, hm]

end G6LowerEndpoint

namespace G6Mertens

theorem log_ten_bounds : 2.302585 ≤ Real.log 10 ∧ Real.log 10 ≤ 2.302586 := by
  have h : Real.log (10:ℝ) = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h]
  constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

private theorem log_fifteen {x : ℝ} (hx : 0 < x) (hu : x ≤ 10^(15 : ℕ)) : Real.log x ≤ 35 := by
  have h := Real.log_le_log hx hu
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h, log_ten_bounds.2]

theorem lower_of_endpoint {x : ℝ} (hx : (10 : ℝ)^ (14 : ℕ) ≤ x) (hu : x ≤ 10^(15 : ℕ))
    (hp : x - Chebyshev.psi x ≤ 2964e-9 * x + 0.79 * Real.sqrt x) :
    Real.log (Real.log x) + MertensLowerTransfer.mertensConstant - 2964e-9 / Real.log x ≤
      MertensLowerTransfer.strictSum x := by
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < 10^(14 : ℕ)).trans_le hx
  have hx0 := zero_lt_one.trans hx1
  have hL := Real.log_pos hx1
  have hs : (10000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hsp : 0 < Real.sqrt x := by linarith only [hs]
  have hscale : 0.8 / (Real.sqrt x * Real.log x) = 0.8 * Real.sqrt x / (x * Real.log x) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    linear_combination -(0.8 * Real.log x) * Real.sq_sqrt hx0.le
  have hE := TailTransfer.mertens_neg_E2p_le_psi_endpoint hx hu
  have hsuff : -Mertens.E₂p x ≤ 2964e-9 / Real.log x - 1/x := calc
    _ ≤ (x - Chebyshev.psi x) * GoldbachMertensSum.w x - 0.8 / (Real.sqrt x * Real.log x) := hE
    _ = ((x - Chebyshev.psi x) - 0.8 * Real.sqrt x)/(x*Real.log x) := by
      rw [hscale]; unfold GoldbachMertensSum.w; ring
    _ ≤ (2964e-9*x - Real.log x)/(x*Real.log x) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hp, log_fifteen hx0 hu, hs]
    _ = _ := by field_simp
  change -(MertensLowerTransfer.primeSum x - Real.log (Real.log x) - Mertens.M) ≤ _ at hsuff
  rw [← MertensLowerTransfer.constant_eq] at hsuff
  linarith only [hsuff, (MertensLowerTransfer.strict_endpoints x hx0).2]

theorem high_range {x : ℝ} (hx : 130000000000000 ≤ x) (hu : x ≤ 10^(15 : ℕ)) :
    Real.log (Real.log x) + MertensLowerTransfer.mertensConstant - 2964e-9 / Real.log x ≤
      MertensLowerTransfer.strictSum x :=
  lower_of_endpoint (by linarith only [hx]) hu (G6LowerEndpoint.high_endpoint hx)

end G6Mertens

end

section

namespace G6Signed

open Complex ArithmeticFunction SchoenfeldRH SchoenfeldRH.Explicit Finset

abbrev Zero := {ρ : ℂ // riemannXi ρ = 0}
noncomputable def mult (z : Zero) : ℝ := analyticOrderNatAt riemannXi z.val
noncomputable def coeff (lam : ℝ) (z : Zero) : ℂ := (lam : ℂ) / (z.val * (z.val + lam))
noncomputable def phase (L t : ℝ) : ℂ := Complex.exp (I * ((t * L : ℝ) : ℂ))
noncomputable def gain (L lam : ℝ) (z : Zero) : ℝ :=
  ‖coeff lam z‖ - (phase L z.val.im * coeff lam z).re

-- Keep the signed nontrivial-zero term in the Schoenfeld lower minorant.
-- Adapted from SchoenfeldRH.sub_psi_le_of_RH, Andrew V. Sutherland, Apache-2.0.
theorem sub_psi_le_signed (x : ℕ) (hx : 2 ≤ x) (lam : ℝ) (hlam : 2 < lam)
    (hne : ∀ k : ℕ, lam ≠ 2 * k) :
    x - Chebyshev.psi x ≤ x / (lam + 1) +
      (∑' ρ : Zero, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x lam ρ).re + 3 := by
  have hX : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hX0 : (0 : ℝ) < x := by linarith
  have hl0 : 0 ≤ lam := by linarith
  have hne' : ∀ k : ℕ, trivZero k + (lam : ℂ) ≠ 0 := by
    intro k h
    apply hne (k + 1)
    have := congrArg re h
    rw [add_re, trivZero_re, ofReal_re, zero_re] at this
    push_cast
    linarith
  obtain ⟨hZs, hTs, hE⟩ := explicit_formula_mu x (by omega) lam (Or.inl (by linarith)) hne'
  set S : ℝ := ∑ n ∈ Finset.Ioo 0 x, (Λ n : ℝ) * (1 - ((n : ℝ) / x) ^ lam) with hS
  set Z : ℂ := ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x lam ρ
    with hZdef
  set T : ℂ := ∑' k : ℕ, pairE x lam (trivZero k) with hTdef
   
  have h1 : pairE x lam 1 = ((lam * ((x : ℝ) - (x : ℝ) ^ (-lam)) / (1 + lam) : ℝ) : ℂ) := by
    have := pairE_ofReal hX0 lam 1
    rw [ofReal_one] at this
    rw [this, Real.rpow_one, one_mul]
  have hre : S = lam * ((x : ℝ) - (x : ℝ) ^ (-lam)) / (1 + lam)
      - Real.log (2 * Real.pi) * (1 - (x : ℝ) ^ (-lam)) - Z.re - T.re := by
    rw [h1, ← ofReal_mul, ← ofReal_sub] at hE
    have := congrArg re hE
    simpa only [sub_re, ofReal_re] using this
   
  have hT : T.re ≤ 0 := by
    rw [hTdef, Complex.re_tsum hTs]
    refine tsum_nonpos fun k => ?_
    rw [trivZero_eq_ofReal, pairE_ofReal hX0, ofReal_re]
    set r : ℝ := -(2 * ((k : ℝ) + 1)) with hr_def
    have hr : r < 0 := by rw [hr_def]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
    have hrl : r + lam ≠ 0 := by
      intro h
      apply hne (k + 1)
      push_cast
      rw [hr_def] at h
      linarith
    have hq : 0 ≤ ((x : ℝ) ^ r - (x : ℝ) ^ (-lam)) / (r + lam) := by
      rcases lt_or_gt_of_ne hrl with h | h
      · exact div_nonneg_of_nonpos
          (sub_nonpos.2 (Real.rpow_le_rpow_of_exponent_le hX (by linarith))) h.le
      · exact div_nonneg (sub_nonneg.2 (Real.rpow_le_rpow_of_exponent_le hX (by linarith))) h.le
    have e : lam * ((x : ℝ) ^ r - (x : ℝ) ^ (-lam)) / (r * (r + lam))
        = (lam / r) * (((x : ℝ) ^ r - (x : ℝ) ^ (-lam)) / (r + lam)) := by
      field_simp
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hl0 hr.le) hq
   
  have hψ : S ≤ Chebyshev.psi x := by
    rw [hS, sum_Ioo_eq_sum_Ioc x (by omega), Chebyshev.psi, Nat.floor_natCast]
    refine Finset.sum_le_sum fun n _ => ?_
    have h1 : 0 ≤ ((n : ℝ) / x) ^ lam := by positivity
    have h2 : 0 ≤ (Λ n : ℝ) := vonMangoldt_nonneg
    nlinarith
  have hxl0 : 0 ≤ (x : ℝ) ^ (-lam) := by positivity
  have hxl1 : (x : ℝ) ^ (-lam) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
  have hlog0 := log_two_pi_nonneg
  have hlog2 := log_two_pi_le_two
  have e1 : (x : ℝ) - lam * ((x : ℝ) - (x : ℝ) ^ (-lam)) / (1 + lam)
      = x / (lam + 1) + lam / (1 + lam) * (x : ℝ) ^ (-lam) := by
    field_simp
    ring
  have e2 : lam / (1 + lam) * (x : ℝ) ^ (-lam) ≤ 1 := by
    have : lam / (1 + lam) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h0 : 0 ≤ lam / (1 + lam) := by positivity
    nlinarith
  have e3 : Real.log (2 * Real.pi) * (1 - (x : ℝ) ^ (-lam)) ≤ 2 := by nlinarith
  change x - Chebyshev.psi x ≤ x / (lam + 1) + Z.re + 3
  linarith only [e1, e2, e3, hre, hT, hψ]

private theorem norm_phase (L t : ℝ) : ‖phase L t‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem gain_nonneg (L lam : ℝ) (z : Zero) : 0 ≤ gain L lam z := by
  have h := Complex.re_le_norm (phase L z.val.im * coeff lam z)
  rwa [norm_mul, norm_phase, one_mul, ← sub_nonneg] at h

private theorem power_phase {x : ℝ} (hx : 0 < x) (z : Zero) :
    ((x : ℂ) ^ z.val) = (Real.sqrt x : ℂ) * phase (Real.log x) z.val.im := by
  have hr := riemannXi_zero_re_of_RH riemannHypothesis z.property
  have he : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
    congr 1
    ring
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le,
    ← he, Complex.ofReal_exp, phase, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [hr, Complex.mul_re, Complex.mul_im] <;> ring

private theorem mass_eq (lam : ℝ) (hl : 0 ≤ lam) (z : Zero) :
    mult z * ‖coeff lam z‖ = lam * ((analyticOrderNatAt riemannXi z.val : ℝ) /
      (‖z.val‖ * ‖(((lam + 1 / 2 : ℝ) : ℂ) + 1 / 2) - z.val‖)) := by
  have hr := riemannXi_zero_re_of_RH riemannHypothesis z.property
  have he : ‖z.val + lam‖ = ‖(((lam + 1 / 2 : ℝ) : ℂ) + 1 / 2) - z.val‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp [hr]
    ring
  rw [coeff, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl, he]
  unfold mult
  ring

private theorem pair_allow {x lam : ℝ} (hx : 1 ≤ x) (hl : 0 ≤ lam) (z : Zero) :
    Real.sqrt x * (mult z * gain (Real.log x) lam z) ≤
      (Real.sqrt x + 1) * (mult z * ‖coeff lam z‖) -
        ((analyticOrderNatAt riemannXi z : ℂ) * pairE x lam z).re := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let a := coeff lam z
  let u := phase (Real.log x) z.val.im
  let b := (x : ℂ) ^ (-(lam : ℂ))
  have hb : ‖b‖ ≤ 1 := by
    dsimp [b]
    rw [norm_cpow_eq_rpow_re_of_pos hx0, neg_re, ofReal_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hneg := (Complex.abs_re_le_norm (b * a)).trans_eq (norm_mul b a)
  have hba : -(b * a).re ≤ ‖a‖ := (neg_le_abs _).trans (hneg.trans ((mul_le_mul_of_nonneg_right hb (norm_nonneg a)).trans_eq (one_mul _)))
  have he : pairE x lam z = (Real.sqrt x : ℂ) * (u * a) - b * a := by
    unfold pairE
    rw [power_phase hx0 z]
    dsimp only [a, b, u, coeff]
    ring
  have hM : 0 ≤ mult z := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_left hba hM
  rw [he, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul]
  change Real.sqrt x * (mult z * (‖a‖ - (u * a).re)) ≤
    (Real.sqrt x + 1) * (mult z * ‖a‖) - mult z * (Real.sqrt x * (u * a).re - (b * a).re)
  linarith only [hh]

theorem psi_le_after_gain (x : ℕ) (hx : 2 ≤ x) (lam : ℝ) (hl : 2 < lam)
    (hne : ∀ k : ℕ, lam ≠ 2*k) (S : Finset Zero) :
    (x : ℝ) - Chebyshev.psi x + Real.sqrt x * ∑ z ∈ S, mult z * gain (Real.log x) lam z ≤
      x / (lam+1) + (Real.sqrt x + 1) * (lam * zeroSumW (lam+1/2)) + 3 := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hn (k : ℕ) : trivZero k + (lam : ℂ) ≠ 0 := by
    intro h
    apply hne (k+1)
    have hh := congrArg Complex.re h
    rw [add_re, trivZero_re, ofReal_re, zero_re] at hh
    push_cast
    linarith
  obtain ⟨hsZ, _, _⟩ := explicit_formula_mu x (by omega) lam (Or.inl (by linarith)) hn
  let m := fun z : Zero => (Real.sqrt (x : ℝ) + 1) * (mult z * ‖coeff lam z‖)
  let f := fun z : Zero => (analyticOrderNatAt riemannXi z : ℂ) * pairE x lam z
  have hMass : HasSum m ((Real.sqrt x + 1) * (lam * zeroSumW (lam+1/2))) := by
    simp only [m, mass_eq lam (by linarith)]
    exact (((summable_zeroSumW riemannHypothesis _ (by linarith : 0 < lam+1/2)).hasSum.mul_left lam).mul_left _)
  have hZ : HasSum (fun z => (f z).re) (∑' z, f z).re := Complex.hasSum_re hsZ.hasSum
  have hpt := pair_allow hx1 (by linarith : 0 ≤ lam)
  have hdiff (z : Zero) : 0 ≤ m z - (f z).re := by
    exact (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (gain_nonneg _ _ z))).trans (hpt z)
  have hs := sum_le_hasSum S (fun z _ => hdiff z) (hMass.sub hZ)
  have hsum := Finset.sum_le_sum (fun z (_ : z ∈ S) => hpt z)
  rw [← Finset.mul_sum] at hsum
  have hp := sub_psi_le_signed x hx lam hl hne
  change (x : ℝ) - Chebyshev.psi x ≤ x / (lam+1) + (∑' z, f z).re + 3 at hp
  change ∑ z ∈ S, (m z - (f z).re) ≤ _ at hs
  change Real.sqrt x * _ ≤ ∑ z ∈ S, (m z - (f z).re) at hsum
  linarith only [hsum, hs, hp]


private lemma mult_ge_one (z : Zero) : 1 ≤ mult z := by
  have ht := Complex.Hadamard.analyticOrderAt_ne_top_of_exists_ne_zero differentiable_riemannXi
    ⟨1, by rw [riemannXi_one]; norm_num⟩ z.val
  have hn : analyticOrderNatAt riemannXi z.val ≠ 0 := by
    intro h
    have he := Nat.cast_analyticOrderNatAt (f := riemannXi) (z₀ := z.val) ht
    rw [h, Nat.cast_zero] at he
    exact (analyticOrderAt_ne_zero.mpr ⟨differentiable_riemannXi.analyticAt _, z.property⟩) he.symm
  unfold mult
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)

private lemma coeff_near_imag (z : Zero) {v : ℝ} (hv : 10 ≤ |v|)
    (ht : |z.val.im - v| ≤ 1e-8) :
    ‖coeff 2500001 z - ((v : ℂ)*I)⁻¹‖ ≤ 0.51 / |v|^2 + 4e-7 := by
  let d := (v : ℂ) * I
  have hr := riemannXi_zero_re_of_RH riemannHypothesis z.property
  have hd : ‖d‖ = |v| := by simp [d]
  have hv0 : 0 < |v| := by linarith
  have hd0 : d ≠ 0 := norm_pos_iff.mp (hd.symm ▸ hv0)
  have hz0 := riemannXi_zero_ne_zero z.property
  have hplus : (2500001 : ℝ) ≤ ‖z.val + 2500001‖ := by
    have h := Complex.re_le_norm (z.val + 2500001)
    norm_num [Complex.add_re, hr] at h
    linarith
  have hplus0 : z.val + 2500001 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hz : 0.9999 * |v| ≤ ‖z.val‖ := by
    have hab := abs_sub_abs_le_abs_sub v z.val.im
    rw [abs_sub_comm v] at hab
    linarith only [hab, ht, hv, Complex.abs_im_le_norm z.val]
  have hclose : ‖d - z.val‖ ≤ 0.50000001 := by
    have h := Complex.norm_le_abs_re_add_abs_im (d - z.val)
    simp only [d, Complex.sub_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, zero_sub,
      abs_neg, hr, Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re] at h
    rw [abs_sub_comm v] at h
    norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    linarith only [h, ht]
  have denom : ‖d - z.val‖ / (‖z.val‖ * |v|) ≤ 0.51 / |v|^2 := by
    apply (div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr hz0) hv0) (sq_pos_of_pos hv0)).2
    nlinarith only [mul_le_mul_of_nonneg_right hclose (sq_nonneg |v|),
      mul_le_mul_of_nonneg_right hz hv0.le, sq_nonneg |v|]
  have hp : (‖z.val + 2500001‖)⁻¹ ≤ 4e-7 := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    linarith only [hplus]
  change ‖coeff 2500001 z - d⁻¹‖ ≤ _
  calc ‖coeff 2500001 z - d⁻¹‖ = ‖(d - z.val)/(z.val*d) - (z.val+2500001)⁻¹‖ := by
          congr 1
          simp only [coeff, Complex.ofReal_ofNat]
          field_simp [hz0, hd0, hplus0]
          ring
    _ ≤ _ := norm_sub_le _ _
    _ = ‖d - z.val‖ / (‖z.val‖ * |v|) + (‖z.val + 2500001‖)⁻¹ := by
          rw [norm_div, norm_mul, hd, norm_inv]
    _ ≤ _ := add_le_add denom hp

theorem gain_near_height (z : Zero) {v L : ℝ} (hv : 10 ≤ |v|)
    (ht : |z.val.im - v| ≤ 1e-8) (hL : |L| ≤ 35) :
    (1 - Real.sin (|v| * L)) / |v| - 1.02 / |v| ^ 2 - 1e-6 ≤
      mult z * gain L 2500001 z := by
  let w := ((v : ℂ)*I)⁻¹
  let a := coeff 2500001 z
  let u := phase L z.val.im
  have hv0 : 0 < |v| := by linarith
  have hw : ‖w‖ = 1 / |v| := by simp [w, one_div]
  have hu : ‖u‖ = 1 := norm_phase _ _
  have hdiff : ‖a-w‖ ≤ 0.51 / |v|^2 + 4e-7 := coeff_near_imag z hv ht
  have hd1 := norm_sub_norm_le w a
  rw [norm_sub_rev w a, hw] at hd1
  have hd2 : (u*a).re - (u*w).re ≤ ‖a-w‖ := calc
    _ = (u*(a-w)).re := by rw [mul_sub, Complex.sub_re]
    _ ≤ _ := Complex.re_le_norm _
    _ = _ := by rw [norm_mul, hu, one_mul]
  have hmodel : (u*w).re = Real.sin (z.val.im*L) / v := by
    simp only [u, w, phase, mul_inv_rev, Complex.inv_I, ← Complex.ofReal_inv,
      mul_comm I (((z.val.im*L : ℝ)) : ℂ), Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  have hsin := Real.abs_sin_sub_sin_le (z.val.im*L) (v*L)
  rw [← sub_mul, abs_mul] at hsin
  have hsin' := hsin.trans (mul_le_mul ht hL (abs_nonneg L) (by norm_num))
  have hs : Real.sin (z.val.im*L)/v - Real.sin (v*L)/v ≤ 4e-8 := by
    calc _ ≤ |(Real.sin (z.val.im*L) - Real.sin (v*L))/v| := by rw [sub_div]; exact le_abs_self _
      _ = _ := abs_div _ _
      _ ≤ 4e-8 := (div_le_iff₀ hv0).2 (by linarith only [hsin', hv])
  have hodd : Real.sin (v * L) / v = Real.sin (|v| * L) / |v| := by
    rcases le_or_gt 0 v with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_mul, Real.sin_neg, neg_div_neg_eq]
  rw [hmodel] at hd2
  rw [hodd] at hs
  have hg : (1 - Real.sin (|v| * L)) / |v| - 1.02 / |v| ^ 2 - 1e-6 ≤
      gain L 2500001 z := by
    change _ ≤ ‖a‖ - (u*a).re
    rw [sub_div]
    have hsl : (0 : ℝ) ≤ 1.6e-7 := by norm_num
    linear_combination hd1 + hd2 + hs + 2 * hdiff + hsl
  exact hg.trans (le_mul_of_one_le_left (gain_nonneg L 2500001 z) (mult_ge_one z))

end G6Signed

end

section

namespace G6Mertens

private lemma logBox {n : ℝ} (hn : (10 : ℝ)^ (14 : ℕ) ≤ n) :
    32.236 ≤ Real.log n ∧
    (n ≤ 130000000000000 → Real.log n ≤ 32.5) ∧
    (n ≤ 102500000000000 → Real.log n ≤ 32.262) := by
  have hn0 : 0 < n := (by positivity : (0 : ℝ) < 10^ (14 : ℕ)).trans_le hn
  have hlow := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at hlow
  norm_num only [Nat.cast_ofNat] at hlow
  refine ⟨by linarith only [hlow, log_ten_bounds.1], ?_, ?_⟩
  · intro hu
    have hh : Real.log n ≤ Real.log ((10 : ℝ)^ (14 : ℕ) * 1.3) :=
      Real.log_le_log hn0 (by linarith only [hu])
    have hr : Real.log (1.3:ℝ) ≤ Real.log ((1.002635:ℝ)^ (100 : ℕ)) := by
      apply Real.log_le_log (by norm_num)
      norm_num1
    rw [Real.log_pow] at hr
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hr hh
    linarith only [hh, hr, log_ten_bounds.2, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.002635)]
  · intro hu
    have hh : Real.log n ≤ Real.log ((10 : ℝ)^ (14 : ℕ) * 1.025) :=
      Real.log_le_log hn0 (by linarith only [hu])
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh, log_ten_bounds.2, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.025)]

def GainBox : Prop := ∀ L : ℝ, 32.236 ≤ L → L ≤ 32.5 → ∃ S : Finset G6Signed.Zero,
    (3.188 ≤ ∑ z ∈ S, G6Signed.mult z * G6Signed.gain L 2500001 z) ∧
    (L ≤ 32.262 → 3.498 ≤ ∑ z ∈ S, G6Signed.mult z * G6Signed.gain L 2500001 z)

private theorem psi_fixed_gain {x : ℝ} (hx : 2 ≤ x) (S : Finset G6Signed.Zero) {g : ℝ}
    (hg : g ≤ ∑ z ∈ S, G6Signed.mult z * G6Signed.gain (Real.log (⌊x⌋₊ : ℝ)) 2500001 z)
    (hpos : 0 ≤ 29.91-g) :
    x - Chebyshev.psi x ≤ x/2500000 + (29.91-g)*Real.sqrt x + 34 := by
  let n := ⌊x⌋₊
  have hn : 2 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hψ := G6Signed.psi_le_after_gain n hn 2500001 (by norm_num) G6LowerEndpoint.odd_parameter S
  have hcoeff := mul_le_mul_of_nonneg_left G6LowerEndpoint.zero_bound (by positivity : 0 ≤ Real.sqrt (n : ℝ) + 1)
  have hgr := mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg (n : ℝ))
  have hroot := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnx) hpos
  have hfrac : (n : ℝ) / (2500001 + 1) ≤ x / 2500000 := by
    calc _ ≤ x / (2500001+1) := div_le_div_of_nonneg_right hnx (by norm_num)
      _ ≤ x / 2500000 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  linarith only [hψ, hgr, hcoeff, hroot, hfrac, hxn]

theorem lower_of_gainBox (hb : GainBox) {x : ℝ} (hx : (10 : ℝ)^(14 : ℕ) ≤ x)
    (hu : x ≤ (10 : ℝ)^(15 : ℕ)) : Real.log (Real.log x) + MertensLowerTransfer.mertensConstant -
      2964e-9 / Real.log x ≤ MertensLowerTransfer.strictSum x := by
  by_cases hh : (130000000000000 : ℝ) ≤ x
  · exact high_range hh hu
  apply lower_of_endpoint hx hu
  have hx2 : 2 ≤ x := (by norm_num : (2:ℝ) ≤ 10^(14:ℕ)).trans hx
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hn : ((10:ℝ)^(14:ℕ)) ≤ (⌊x⌋₊ : ℝ) := by
    exact_mod_cast (Nat.le_floor (show ((10^(14:ℕ) : ℕ):ℝ) ≤ x by exact_mod_cast hx))
  obtain ⟨hlo, hhi, ht⟩ := logBox hn
  obtain ⟨S, hm, hl⟩ := hb _ hlo (hhi (le_trans hnx (le_of_not_ge hh)))
  by_cases hs : x ≤ 102500000000000
  · have hg := psi_fixed_gain hx2 S (hl (ht (hnx.trans hs))) (by norm_num)
    have hy : (10000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
    have hp := mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg x)
    rw [← sq, Real.sq_sqrt (by linarith only [hx2] : 0 ≤ x)] at hp
    linarith only [hg, hp, hy]
  · have hg := psi_fixed_gain hx2 S hm (by norm_num)
    have hy : (10120000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hs])
    have hp := mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg x)
    rw [← sq, Real.sq_sqrt (by linarith only [hx2] : 0 ≤ x)] at hp
    linarith only [hg, hp, hy]

end G6Mertens

end

section

namespace G6HeightData

-- Candidate ordinates from LMFDB, truncated to 16 decimal places.
-- Each entry requires an independent critical-line enclosure.
def ordinates : List ℕ := [
  141347251417346937, 210220396387715549, 250108575801456887, 304248761258595132, 329350615877391896, 375861781588256712,
  409187190121474951, 433270732809149995, 480051508811671597, 497738324776723021, 529703214777144606, 564462476970633948,
  593470440026023530, 608317785246098098, 651125440480816066, 670798105294941737, 695464017111739792, 720671576744819075,
  757046906990839331, 771448400688748053, 793373750202493679, 829103808540860301, 847354929805170501, 874252746131252294,
  888091112076344654, 924918992705584842, 946513440405198869, 958706342282453097, 988311942181936922, 1013178510057313912,
  1037255380404783394, 1054466230523260944, 1071686111842764075, 1110295355431696745, 1118746591769926370, 1143202209154527127,
  1162266803208575543, 1187907828659762173, 1213701250024206459, 1229468292935525882, 1242568185543457671, 1275166838795964951,
  1295787041999560509, 1310876885309326567, 1334977372029975864, 1347565097533738713, 1381160420545334432, 1397362089521213889,
  1411237074040211237, 1431118458076206327, 1460009824867655185, 1474227653425596020, 1500535204207848803, 1509252576122414667,
  1530246938111988961, 1561129092942378675, 1575975918175940598, 1588499881714204987, 1611889641375960275, 1630307096871819872,
  1655370691879004188, 1671844399781745134, 1690945154155688214, 1699119764794116989, 1734115365195915529, 1747541915233657258,
  1764414342977104188, 1783774077760999772, 1799164840202569961, 1822070784843664619, 1848744678483875088, 1855987836777074714,
  1872289225835018519, 1894161586560169370, 1920266563607137865, 1930797266038457040, 1952653966795292353, 1968764818409583169,
  1980153096762519124, 2012647519437037887, 2024935945141405342, 2041896718031045543, 2053946972021632860, 2079062588878062098,
  2095765097168562598, 2116908625953653075, 2133479193597126661, 2145470447834914232, 2161695385082637002, 2190675963490213789,
  2207149188393140033, 2214307055546933387, 2240070002546043352, 2249833246695822875, 2274214442796792913, 2293374133055253481,
  2312501887004991647, 2319872352531802486, 2336934041789083006, 2365242296658162058, 2377698204809252040, 2395554775733276287,
  2410491577962165864, 2428232719342226000, 2440708984970781582, 2471369900748974994, 2481019900601484592, 2495736896447072091,
  2510149477950160011, 2530699867479994771, 2553062564549140227, 2563807136944344777, 2586104394915313682, 2598744069896780003,
  2608050845045968701, 2635738939048701322, 2655578518388763202, 2666149737815010724, 2679219150828240594, 2699704490239976025,
  2714940556416449990, 2734596091884032870, 2755874926493438412, 2764520495031329386, 2782507435298419544, 2792292509277451892,
  2824651147650520962, 2832111857332338674, 2848359639809047241, 2866674453630028842, 2879119205014221871, 2895798549292188341,
  2918462913290673958, 2935584341393562853, 2949653696192655421, 2955732548789582923, 2979792770619434152, 2998403260537213129,
  3016493254621941836, 3026967495896069170, 3048643713408572977, 3057289126020368092, 3072194961281700547, 3101094631467018988,
  3111651415303560032, 3124278011806008919, 3139852857311589229, 3154756160894757338, 3177348059423701803, 3188531042563165979,
  3211601343091135782, 3221445586724829322, 3234669695575120505, 3248628660517396132, 3274439012619054573, 3290330716804809340,
  3299532397282338663, 3314744675826634243, 3336453785248698505, 3342113548332443832, 3368418504283906847, 3383399928508066118,
  3398582167253635401, 3410422611110465604, 3420548775103635854, 3446617029402523370, 3463478705660099473, 3472726775844204844,
  3493162608706961441, 3504084193491920991, 3518786490253592804, 3534889004887188067, 3560175749772649473, 3571513022520396248,
  3579526851016322737, 3597437549531144487, 3612893616958046503, 3633313305789738347, 3647360241140889937, 3662127102883313168,
  3679935754817403033, 3689684380957343898, 3700509192121060003, 3730619283721128384, 3738648739109085697, 3758259127667393341,
  3763240922306680521, 3784366802499654797, 3798729753465323466, 3814844686171865249, 3834435294495364877, 3849561168148636871,
  3858613008459742291, 3872228902223879809, 3888461283542322546, 3914560835636380457, 3922450833395190967, 3934277438444340259,
  3955828700109937209, 3963818542225921869, 3979187362096142433, 3999851198761948995, 4018392286005332165, 4028619177638861141,
  4042364418002080047, 4051343874599099272, 4075814603868961820, 4089472455023511125, 4105138691933666386, 4119722678042787506,
  4132627360701850468, 4150188097551551156, 4154552149962945988, 4183877057895347792, 4198613648181523236, 4206438276250417862,
  4220767100588267596, 4237165796274818186, 4250698824944613476, 4272088250840745805, 4281279140766166821, 4303287454309386366,
  4313013069307035920, 4321386417345885683, 4338892184809272253, 4361610064326469840, 4375816981676685811, 4386217386562721962,
  4399184422143706564, 4416831992011890238, 4429045463026094494, 4443193362775591559, 4468606226964295225, 4474417041944932900,
  4491485456850233047, 4501269457803135240, 4514033084453887954, 4539867378066779160, 4549746837686167888, 4563284266892460512,
  4579038930641029715, 4595134152811060117, 4600879444221758412, 4620653672748825309, 4640572869105482845, 4656715392113710945,
  4665702869308262551, 4674390462102616388, 4695360045591120321, 4707736554781016476, 4727991746619088166, 4738352323451396870,
  4756003393693757856, 4767690152374845208, 4780752637666709691, 4789421815346348265, 4818303393762865613, 4828347827909823973,
  4838514272124825375, 4855391481293560069, 4865287182616512443, 4883805670900174485, 4896617615779561315, 4913988215936630065,
  4933144415817853009, 4939579978053694649, 4953588288221312774, 4964296962157591034, 4985807824296865420, 5003090849416904955,
  5016044469651454776, 5022762703271182331, 5044997733134277371, 5054152317422444420, 5064641527095235312, 5088007003364678208,
  5102642279436728344, 5115622897003745954, 5126231445314074186, 5136689855554736834, 5154350571672993772, 5175896685724674253,
  5182342231475501435, 5201063104117232559, 5215251934494920409, 5224566961777302104, 5239605308920158404, 5250773856872796221,
  5279036416012723452, 5284062138522926589, 5298062263187069007, 5308669178839610896, 5326881830282937305, 5337796307537687325,
  5356643140758732246, 5370697590831223275, 5384285261762479628, 5402131663762281333, 5406313902472951173, 5418474371212012815,
  5443238901010052629, 5456368332489348182, 5470109120581222924, 5479316133644893383, 5494975675626613784, 5509700100394838890,
  5520495722005648927, 5537649721191588146, 5557920205616825084, 5568994764068553512, 5575646591720585284, 5593162370286821637,
  5602408074972956682, 5625592076160458511, 5641608791107861178, 5645060559381498351, 5666987876828079562, 5677317579011769374,
  5689239551796293684, 5700511147824635920, 5724199841324527640, 5736146105267581299, 5750938860144948856, 5758072471409287807,
  5770390034720982112, 5790988346720366074, 5801369593623846286, 5819465762659016255, 5832360882191672782, 5845617059034655283,
  5859845632049883005, 5867427718912501556, 5881396632662479564, 5906603975167652756, 5917258580650480566, 5925713583002255698,
  5939747146822310292, 5957281536973889491, 5963627683283936840, 5984930773461647544, 5995456403643648539, 6016021367359326360,
  6025791678863873542, 6036256189035791606, 6046162184937532329, 6063834604221090410, 6084132173111873251, 6093895751547200805,
  6108391629377394069, 6117742096208872046, 6135997786756371194, 6146462378722326215, 6155385633694070278, 6181128313664423733,
  6191844825979536342, 6202728936722275219, 6217092945279486229, 6223750027397790092, 6242699000181778808, 6260192834276543821,
  6272683968507830207, 6283258623594603619, 6304738874382920458, 6308057809271975326, 6322251411671159519, 6335468582522517774,
  6355238003106054538, 6373971931598373071, 6379255139808225810, 6389279382668567701, 6406947946688256676, 6419454996657052945,
  6432788837813978893, 6449905782297480025, 6463481915955015920, 6477617530042888837, 6487864008887824407, 6501975193452564590,
  6506686838913959825, 6536495716053946919, 6543019205863193422, 6557094630223556363, 6569640845994606174, 6581756144186053997,
  6596638459729641078, 6607167325952792700, 6622965864311004106, 6642446046522730134, 6653427630955990405, 6665151477041729605,
  6671484948945554299, 6689758488202351314, 6703235852058625840, 6724581835841697341, 6730435782861476457, 6743558978101231678,
  6761396743636267482, 6772301806687639732, 6778004447462213349, 6797421978825282177, 6818949915331518891, 6826027350197505454,
  6840135498138695052, 6849726298620984525, 6861632235877279496, 6879615431847036484, 6893689413622723684, 6904747350323503976,
  6924516844155208488, 6931769700606018248, 6945339086998731400, 6957263359209267301, 6966260699003456149, 6991320954760135067,
  7002967391321434945, 7013017429546461556, 7022273431457605001, 7040338392955253093, 7051258139546192276, 7061846547995179190,
  7082690708851098999, 7092295885702843007, 7111302741796854315, 7119002899143753120, 7127493834701012902, 7140827718206693930,
  7161123964540521101, 7174825697031001907, 7187427865454858939, 7196971009883656651, 7213511622185364171, 7222775049756742373,
  7238458210451284155, 7245626138903790795, 7270564032300493816, 7284054815889340600, 7287587497956142685, 7304164821227564347,
  7314173549185985250, 7328180527144998492, 7347896432523779942, 7357654592085783210, 7370529289122653080, 7385804211713738225,
  7399095236740419440, 7405738074472950105, 7417573355729416732, 7438950131424736593, 7453449895506118743, 7464993058994323295,
  7476745636242695283, 7482427544650845478, 7506559503621242998, 7509663810666508372, 7528876215672023747, 7543223704717126726,
  7558393089760378298, 7567682484399509307, 7581017292464125834, 7589002382248923747, 7602823669835120645, 7627000332496910547,
  7635930661728372229, 7643075227241802217, 7660875400998362053, 7672184721555395140, 7682814618065092308, 7696934072526244243,
  7710708393136783163, 7729616175657570243, 7741177446279405074, 7750478470965805080, 7759997119631714424, 7772997485295925648,
  7791570769491890040, 7803489250041816705, 7821376643908120947, 7825979439460735398, 7842888226124655014, 7857390897007150518,
  7864611474505062774, 7874684638159100383, 7900590923641195642, 7908316204679210350, 7924277076086045268, 7928886525626225880,
  7944837918698931644, 7956065961561624126, 7972634700380355849, 7987075701662962113, 7996543362108976327, 8016042464629820559,
  8025419848784181496, 8032430962042701941, 8047622391126617639, 8058616356670948028, 8081518149359937473, 8091977833633007103,
  8100818048864070998, 8111843588465062603
]

noncomputable def ordinate (n : ℕ) : ℝ := (n : ℝ) / 10000000000000000

end G6HeightData

end

section

open Complex Finset
open G6HeightData G6Signed

namespace G6Witness

noncomputable def reflect (z : Zero) : Zero :=
  ⟨1 - z.val, by simpa only [Complex.riemannXi_one_sub] using z.property⟩

theorem reflect_im (z : Zero) : (reflect z).val.im = -z.val.im := by
  simp only [reflect, Complex.sub_im, Complex.one_im, zero_sub]

noncomputable def lowerModel (L : ℝ) (q : ℕ) : ℝ :=
  (1 - Real.sin (ordinate q * L)) / ordinate q - 1.02 / (ordinate q) ^ 2 - 1e-6

theorem not_mem_of_height_gap (l : List ℕ) (S : Finset Zero) (q : ℕ)
    (hgap : ∀ r ∈ l, ordinate q + 1e-6 ≤ ordinate r)
    (hmem : ∀ z ∈ S, ∃ r ∈ l, |abs z.val.im - ordinate r| ≤ 1e-8)
    (z : Zero) (hz : |abs z.val.im - ordinate q| ≤ 1e-8) : z ∉ S := by
  intro hzS
  obtain ⟨r, hr, hzR⟩ := hmem z hzS
  have hqr := hgap r hr
  have hq := abs_le.mp hz
  have hr := abs_le.mp hzR
  linarith

theorem exists_finset_gain_aux (l : List ℕ) (L : ℝ) (hL : |L| ≤ 35) :
    (∀ q ∈ l, 14 ≤ ordinate q) →
    l.Pairwise (fun a b => ordinate a + 1e-6 ≤ ordinate b) →
    (∀ q ∈ l, ∃ z : Zero, |z.val.im - ordinate q| ≤ 1e-8) →
    ∃ S : Finset Zero,
      2 * (l.map (lowerModel L)).sum ≤ ∑ z ∈ S, mult z * gain L 2500001 z ∧
      ∀ z ∈ S, ∃ q ∈ l, |abs z.val.im - ordinate q| ≤ 1e-8 := by
  classical
  induction l with
  | nil =>
    intro _ _ _
    exact ⟨∅, by simp, by simp⟩
  | cons q l ih =>
    intro hmin hsep hwitness
    obtain ⟨hgap, hsepTail⟩ := List.pairwise_cons.mp hsep
    obtain ⟨S, hsum, hmem⟩ := ih
      (fun r hr => hmin r (List.mem_cons_of_mem q hr)) hsepTail
      (fun r hr => hwitness r (List.mem_cons_of_mem q hr))
    obtain ⟨z, hz⟩ := hwitness q List.mem_cons_self
    have hq : 14 ≤ ordinate q := hmin q List.mem_cons_self
    have hqpos : 0 < ordinate q := by linarith
    have hzpos : 0 < z.val.im := by
      have hh := abs_le.mp hz
      linarith
    have hzabs : |abs z.val.im - ordinate q| ≤ 1e-8 := by
      rwa [abs_of_pos hzpos]
    have hrabs : |abs (reflect z).val.im - ordinate q| ≤ 1e-8 := by
      simpa only [reflect_im, abs_neg] using hzabs
    have hrnear : |(reflect z).val.im - (-ordinate q)| ≤ 1e-8 := by
      rw [reflect_im, neg_sub_neg, abs_sub_comm]
      exact hz
    have hzfresh : z ∉ S := not_mem_of_height_gap l S q hgap hmem z hzabs
    have hrfresh : reflect z ∉ S := not_mem_of_height_gap l S q hgap hmem (reflect z) hrabs
    have hdistinct : z ≠ reflect z := by
      intro he
      have hi := congrArg (fun w : Zero => w.val.im) he
      rw [reflect_im] at hi
      linarith
    have hzlower : lowerModel L q ≤ mult z * gain L 2500001 z := by
      have hh := gain_near_height z (v := ordinate q)
        (by rw [abs_of_pos hqpos]; linarith) hz hL
      simpa only [lowerModel, abs_of_pos hqpos] using hh
    have hrlower : lowerModel L q ≤ mult (reflect z) * gain L 2500001 (reflect z) := by
      have hh := gain_near_height (reflect z) (v := -ordinate q)
        (by rw [abs_neg, abs_of_pos hqpos]; linarith) hrnear hL
      simpa only [lowerModel, abs_neg, abs_of_pos hqpos] using hh
    have hzfresh' : z ∉ insert (reflect z) S := by
      simpa only [Finset.mem_insert, not_or] using And.intro hdistinct hzfresh
    refine ⟨insert z (insert (reflect z) S), ?_, ?_⟩
    · rw [Finset.sum_insert hzfresh', Finset.sum_insert hrfresh]
      simp only [List.map_cons, List.sum_cons]
      linarith
    · intro w hw
      simp only [Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hw
      · exact ⟨q, List.mem_cons_self, hzabs⟩
      · exact ⟨q, List.mem_cons_self, hrabs⟩
      · obtain ⟨r, hr, hwr⟩ := hmem w hw
        exact ⟨r, List.mem_cons_of_mem q hr, hwr⟩

theorem lowerModel_sum (l : List ℕ) (L : ℝ) :
    (l.map (lowerModel L)).sum =
      (l.map (fun q => (1 - Real.sin (ordinate q * L)) / ordinate q)).sum -
        1.02 * (l.map (fun q => 1 / (ordinate q) ^ 2)).sum - 1e-6 * l.length := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih,
      lowerModel]
    ring

theorem exists_finset_gain
    (hWitness : ∀ q ∈ ordinates, ∃ z : Zero, |z.val.im - ordinate q| ≤ 1e-8)
    (hmin : ∀ q ∈ ordinates, 14 ≤ ordinate q)
    (hsep : ordinates.Pairwise (fun a b => ordinate a + 1e-6 ≤ ordinate b))
    (hsq : 2 * (ordinates.map (fun q => 1 / (ordinate q) ^ 2)).sum ≤ 0.05)
    (hlen : ordinates.length = 500) {L : ℝ} (hL : |L| ≤ 35) :
    ∃ S : Finset Zero,
      2 * (ordinates.map (fun q => (1 - Real.sin (ordinate q * L)) / ordinate q)).sum -
        0.052 ≤ ∑ z ∈ S, mult z * gain L 2500001 z := by
  obtain ⟨S, hsum, _⟩ := exists_finset_gain_aux ordinates L hL hmin hsep hWitness
  refine ⟨S, ?_⟩
  rw [lowerModel_sum, hlen] at hsum
  norm_num only [Nat.cast_ofNat] at hsum
  linarith

end G6Witness

end

section

namespace G6Interval

open G6HeightData

noncomputable def rawGain (L : ℝ) : ℝ :=
  2 * (ordinates.map (fun q => (1 - Real.sin (ordinate q * L)) / ordinate q)).sum

theorem of_roots_and_grid
    (hroots : ∀ q ∈ ordinates, ∃ z : G6Signed.Zero, |z.val.im - ordinate q| ≤ 1e-8)
    (hmin : ∀ q ∈ ordinates, 14 ≤ ordinate q)
    (hsep : ordinates.Pairwise (fun a b => ordinate a + 1e-6 ≤ ordinate b))
    (hsq : 2 * (ordinates.map (fun q => 1 / (ordinate q)^2)).sum ≤ 0.05)
    (hlen : ordinates.length = 500)
    (hgrid : ∀ L : ℝ, 32.236 ≤ L → L ≤ 32.5 →
      3.24 ≤ rawGain L ∧ (L ≤ 32.262 → 3.55 ≤ rawGain L)) :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → (10 : ℝ) ^ (14 : ℕ) ≤ x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 := by
  have hB : G6Mertens.GainBox := by
    intro L hl hu
    obtain ⟨S, hS⟩ := G6Witness.exists_finset_gain hroots hmin hsep hsq hlen
      (abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩ : |L| ≤ 35)
    obtain ⟨ha,hb⟩ := hgrid L hl hu
    change rawGain L - 0.052 ≤ _ at hS
    refine ⟨S, by linarith only [ha,hS], fun h => ?_⟩
    linarith only [hb h, hS]
  dsimp only
  intro x _ hu hx
  exact G6Mertens.lower_of_gainBox hB hx hu

end G6Interval

end

section

-- Finite-difference and rounded-complex primitives adapted from Refuteb33bcb38c2d7d72e87fc4394.
open Complex Finset Set

namespace GoldbachChebyshevEndpoint.Accelerated

noncomputable def powerDiff (s : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun u => (u : ℂ) ^ (-s)
  | k + 1 => fun u => powerDiff s k u - powerDiff s k (u + 1)

theorem hasDerivAt_powerDiff (s : ℂ) (hs : 0 < s.re) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (powerDiff s k) (-s * powerDiff (s + 1) k u) u := by
  induction k generalizing u with
  | zero =>
    change HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-(s + 1))) u
    have hn : s ≠ 0 := fun h => by simp [h] at hs
    simpa only [neg_add_rev, add_comm, sub_eq_add_neg] using
      (hasDerivAt_ofReal_cpow_const hu.ne' (neg_ne_zero.mpr hn))
  | succ k hk =>
    have ha := hk hu
    have hb := (hk (u := u + 1) (by positivity)).scomp u ((hasDerivAt_id u).add_const 1)
    have h := ha.sub hb
    simpa only [powerDiff, id_eq, one_smul, Pi.sub_def, Function.comp_def, ← mul_sub] using h

theorem norm_powerDiff_le (s : ℂ) (hs : 0 < s.re) (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hFactors : ∀ j : ℕ, j < k → ‖s + j‖ ≤ C) {u : ℝ} (hu : 0 < u) :
    ‖powerDiff s k u‖ ≤ C ^ k * u ^ (-s.re - (k : ℝ)) := by
  induction k generalizing s u with
  | zero => simp [powerDiff, norm_cpow_eq_rpow_re_of_pos hu]
  | succ k ih =>
    have hs' : 0 < (s + 1).re := by simp; linarith
    have hNext (j : ℕ) (hj : j < k) : ‖s + 1 + (j : ℂ)‖ ≤ C := by
      have hh := hFactors (j + 1) (by omega)
      convert hh using 2
      push_cast
      ring
    have hn : ‖s‖ ≤ C := by simpa using hFactors 0 (by omega)
    have hb (t : ℝ) (ht : t ∈ Icc u (u + 1)) :
        ‖-s * powerDiff (s + 1) k t‖ ≤ C ^ (k + 1) * u ^ (-s.re - ((k + 1 : ℕ) : ℝ)) := by
      rw [norm_mul, norm_neg]
      have htpos : 0 < t := hu.trans_le ht.1
      have htN := ih (s + 1) hs' hNext htpos
      have hx : t ^ (-(s + 1).re - (k : ℝ)) ≤
          u ^ (-s.re - ((k + 1 : ℕ) : ℝ)) := by
        rw [show -(s + 1).re - (k : ℝ) = -s.re - ((k + 1 : ℕ) : ℝ) by simp; ring]
        apply Real.rpow_le_rpow_of_nonpos hu ht.1
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        push_cast
        linarith
      calc
        _ ≤ C * (C ^ k * t ^ (-(s + 1).re - (k : ℝ))) :=
          mul_le_mul hn htN (norm_nonneg _) hC
        _ ≤ C * (C ^ k * u ^ (-s.re - ((k + 1 : ℕ) : ℝ))) := by
          gcongr
        _ = _ := by rw [pow_succ]; ring
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (ht : t ∈ Icc u (u + 1)) =>
        (hasDerivAt_powerDiff s hs k (hu.trans_le ht.1)).hasDerivWithinAt)
      hb (convex_Icc u (u + 1))
      (left_mem_Icc.mpr (by linarith : u ≤ u + 1))
      (right_mem_Icc.mpr (by linarith : u ≤ u + 1))
    simpa only [powerDiff, norm_sub_rev (powerDiff s k u), add_sub_cancel_left,
      norm_one, mul_one] using hm

noncomputable def alternatingTail (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑' j : ℕ, (-1 : ℂ) ^ j * f (N + j)

def diff (f : ℕ → ℂ) (n : ℕ) : ℂ := f n - f (n + 1)

theorem summable_signed_shift (f : ℕ → ℂ) (hf : Summable f) (N : ℕ) :
    Summable (fun j : ℕ => (-1 : ℂ) ^ j * f (N + j)) := by
  apply Summable.of_norm
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Nat.add_comm N]
  exact ((summable_nat_add_iff N).mpr hf).norm

theorem summable_diff (f : ℕ → ℂ) (hf : Summable f) : Summable (diff f) :=
  hf.sub ((summable_nat_add_iff 1).mpr hf)

theorem summable_iterate_diff (f : ℕ → ℂ) (hf : Summable f) (k : ℕ) :
    Summable ((diff^[k]) f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact summable_diff _ ih

theorem alternatingTail_half (f : ℕ → ℂ) (hf : Summable f) (N : ℕ) :
    alternatingTail f N = f N / 2 + alternatingTail (diff f) N / 2 := by
  have hA := summable_signed_shift f hf N
  have hB := summable_signed_shift f hf (N + 1)
  have hshift := hA.sum_add_tsum_nat_add 1
  have hshift' : f N - alternatingTail f (N + 1) = alternatingTail f N := by
    rw [alternatingTail, alternatingTail]
    convert hshift using 1
    simp only [sum_range_one, pow_zero, Nat.add_zero, one_mul]
    have hx (j : ℕ) :
        (-1 : ℂ) ^ (j + 1) * f (N + (j + 1)) =
          -((-1 : ℂ) ^ j * f (N + 1 + j)) := by
      rw [pow_succ, show N + (j + 1) = N + 1 + j by omega]
      ring
    simp_rw [hx, tsum_neg]
    ring
  have hD : alternatingTail (diff f) N = alternatingTail f N - alternatingTail f (N + 1) := by
    unfold alternatingTail
    simp_rw [diff, mul_sub, show ∀ j : ℕ, N + j + 1 = N + 1 + j by omega]
    exact hA.tsum_sub hB
  rw [hD, ← hshift']
  ring

theorem alternatingTail_accel (f : ℕ → ℂ) (hf : Summable f) (N M : ℕ) :
    alternatingTail f N =
      (∑ k ∈ range M, (diff^[k]) f N / (2 : ℂ) ^ (k + 1)) +
        alternatingTail ((diff^[M]) f) N / (2 : ℂ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hs := summable_iterate_diff f hf M
    rw [ih, sum_range_succ, alternatingTail_half _ hs, Function.iterate_succ_apply']
    simp only [pow_succ]
    ring

noncomputable def natPower (s : ℂ) (n : ℕ) : ℂ := (n : ℂ) ^ (-s)

theorem summable_natPower (s : ℂ) (hs : 1 < s.re) : Summable (natPower s) := by
  change Summable (fun n : ℕ => (n : ℂ) ^ (-s))
  simpa only [natPower, cpow_neg, one_div] using summable_one_div_nat_cpow.mpr hs

theorem powerDiff_nat (s : ℂ) (k n : ℕ) :
    (diff^[k]) (natPower s) n = powerDiff s k n := by
  induction k generalizing n with
  | zero => simp [powerDiff, natPower]
  | succ k ih =>
    rw [Function.iterate_succ_apply', diff, ih, ih, Nat.cast_add, Nat.cast_one]
    rfl

noncomputable def etaDenominator (s : ℂ) : ℂ := 1 - 2 * natPower s 2

theorem eta_eq (s : ℂ) (hs : 1 < s.re) :
    alternatingTail (natPower s) 1 = etaDenominator s * riemannZeta s := by
  let f : ℕ → ℂ := fun n => natPower s (n + 1)
  let g : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * f n
  have hf : Summable f := (summable_nat_add_iff 1).mpr (summable_natPower s hs)
  have hfg : (∑' n : ℕ, f n) = riemannZeta s := by
    unfold f
    simp_rw [natPower, cpow_neg, ← one_div, Nat.cast_add, Nat.cast_one]
    exact (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm
  have hfe : Summable (fun j : ℕ => f (2 * j)) :=
    hf.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hfo : Summable (fun j : ℕ => f (2 * j + 1)) :=
    hf.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hEg : ∀ j : ℕ, g (2 * j) = f (2 * j) := by
    intro j
    simp only [g, even_two, Even.mul_right, Even.neg_pow, one_pow, one_mul]
  have hOg : ∀ j : ℕ, g (2 * j + 1) = -f (2 * j + 1) := by
    intro j
    simp only [g, pow_add, even_two, Even.mul_right, Even.neg_pow, one_pow, pow_one, one_mul,
      neg_mul, one_mul]
  have hT : (∑' j : ℕ, f (2 * j)) + (∑' j : ℕ, f (2 * j + 1)) = riemannZeta s := by
    exact (hfe.hasSum.even_add_odd hfo.hasSum).tsum_eq.symm.trans hfg
  have hg : (∑' j : ℕ, g j) =
      (∑' j : ℕ, f (2 * j)) - (∑' j : ℕ, f (2 * j + 1)) := by
    have he : HasSum (fun j : ℕ => g (2 * j)) (∑' j : ℕ, f (2 * j)) := by
      simpa only [hEg] using hfe.hasSum
    have ho : HasSum (fun j : ℕ => g (2 * j + 1)) (-(∑' j : ℕ, f (2 * j + 1))) := by
      simpa only [hOg] using hfo.hasSum.neg
    exact (he.even_add_odd ho).tsum_eq.trans (sub_eq_add_neg _ _).symm
  have hPair : (∑' j : ℕ, f (2 * j + 1)) = natPower s 2 * riemannZeta s := by
    have hh (j : ℕ) : f (2 * j + 1) = natPower s 2 * f j := by
      simp only [f, natPower]
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, Nat.cast_mul, natCast_mul_natCast_cpow]
    simp_rw [hh, tsum_mul_left, hfg]
  have hA : alternatingTail (natPower s) 1 = ∑' j : ℕ, g j := by
    unfold alternatingTail g f
    simp only [Nat.add_comm 1]
  rw [hA, hg, etaDenominator]
  rw [hPair] at hT ⊢
  linear_combination hT

private theorem diff_eq_smul (f : ℕ → ℂ) :
    diff f = (-1 : ℂ) • fwdDiff (1 : ℕ) f := by
  ext n
  simp only [diff, fwdDiff, Pi.smul_apply, smul_eq_mul]
  ring

private theorem diff_iter_eq_smul (f : ℕ → ℂ) (k : ℕ) :
    (diff^[k]) f = ((-1 : ℂ) ^ k) • ((fwdDiff (1 : ℕ))^[k]) f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, diff_eq_smul, fwdDiff_iter_const_smul, smul_smul,
      pow_succ, ← Function.iterate_succ_apply]

theorem diff_iter_eq_sum (f : ℕ → ℂ) (k n : ℕ) :
    (diff^[k]) f n = ∑ j ∈ range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) * f (n + j) := by
  rw [diff_iter_eq_smul, Pi.smul_apply, fwdDiff_iter_eq_sum_shift, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hkj : j ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
  rw [zsmul_eq_mul]
  push_cast
  simp only [nsmul_eq_mul, mul_one, Nat.cast_id]
  rw [show (-1 : ℂ) ^ k * (((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) * f (n + j)) =
      ((-1 : ℂ) ^ (k + (k - j))) * (k.choose j : ℂ) * f (n + j) by rw [pow_add]; ring]
  rw [show k + (k - j) = 2 * (k - j) + j by omega, pow_add, pow_mul]
  simp


set_option maxHeartbeats 1000000 in
theorem hasDerivAt_natPower (n : ℕ) (hn : n ≠ 0) (s : ℂ) :
    HasDerivAt (fun z => natPower z n)
      (-Complex.log (n : ℂ) * natPower s n) s := by
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hh := ((hasDerivAt_id s).neg.const_mul (Complex.log (n : ℂ))).cexp
  change HasDerivAt (fun z : ℂ => (n : ℂ) ^ (-z)) (-Complex.log (n : ℂ) * (n : ℂ) ^ (-s)) s
  simp_rw [cpow_def_of_ne_zero h0]
  convert hh using 1
  · ext z
    simp only [Pi.neg_apply, id_eq]
  · simp only [Pi.neg_apply, id_eq, mul_neg, mul_one]
    ring

end GoldbachChebyshevEndpoint.Accelerated

namespace GoldbachChebyshevEndpoint.Rounded

def scale : ℤ := 10 ^ 42

private theorem scale_pos : 0 < scale := by decide +kernel

private theorem scale_real_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast scale_pos

structure Bounds where
  lo : ℤ
  hi : ℤ
  deriving Inhabited, DecidableEq

def Bounds.Has (b : Bounds) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x * (scale : ℝ) ∧ x * (scale : ℝ) ≤ (b.hi : ℝ)

def ceilDiv (a b : ℤ) : ℤ := -((-a) / b)

def rat (num den : ℤ) : Bounds :=
  ⟨(num * scale) / den, ceilDiv (num * scale) den⟩

def exactInt (x : ℤ) : Bounds := ⟨x * scale, x * scale⟩

def plus (a b : Bounds) : Bounds := ⟨a.lo + b.lo, a.hi + b.hi⟩

def neg (a : Bounds) : Bounds := ⟨-a.hi, -a.lo⟩

def minus (a b : Bounds) : Bounds := plus a (neg b)

def widen (a : Bounds) (r : ℤ) : Bounds := ⟨a.lo - r, a.hi + r⟩

def fourMin (a b c d : ℤ) : ℤ := min (min a b) (min c d)

def fourMax (a b c d : ℤ) : ℤ := max (max a b) (max c d)

def times (a b : Bounds) : Bounds :=
  ⟨fourMin (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi) / scale,
    ceilDiv (fourMax (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)) scale⟩

def inverse (a : Bounds) : Bounds :=
  ⟨scale * scale / a.hi, ceilDiv (scale * scale) a.lo⟩

def divide (a b : Bounds) : Bounds := times a (inverse b)

def divideInt (a : Bounds) (d : ℤ) : Bounds :=
  ⟨a.lo / d, ceilDiv a.hi d⟩

def natTimes (n : ℕ) (a : Bounds) : Bounds := ⟨(n : ℤ) * a.lo, (n : ℤ) * a.hi⟩

def sqrt (a : Bounds) : Bounds :=
  ⟨Int.ofNat (Nat.sqrt (a.lo * scale).toNat),
    Int.ofNat (Nat.sqrt (a.hi * scale).toNat + 1)⟩

def sqrtNat (n : ℕ) : Bounds :=
  let r := (n * scale.toNat ^ (2 : ℕ)).sqrt
  ⟨r, Int.ofNat (r + 1)⟩

private theorem floor_le_real (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private theorem real_le_ceil (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have h := floor_le_real (-a) b hb
  simpa only [ceilDiv, Int.cast_neg, neg_div, neg_neg] using neg_le_neg h

theorem rat_has (a b : ℤ) (hb : 0 < b) : (rat a b).Has ((a : ℝ) / b) := by
  have hp := floor_le_real (a * scale) b hb
  have hq := real_le_ceil (a * scale) b hb
  unfold Bounds.Has rat
  constructor
  · exact hp.trans_eq (by push_cast; ring)
  · exact (by push_cast at hq; exact (by ring : (a : ℝ) / b * scale = (a : ℝ) * scale / b) ▸ hq)

theorem exactInt_has (x : ℤ) : (exactInt x).Has (x : ℝ) := by
  unfold exactInt Bounds.Has
  push_cast
  exact ⟨le_rfl, le_rfl⟩

theorem plus_has {a b : Bounds} {x y : ℝ} (ha : a.Has x) (hb : b.Has y) :
    (plus a b).Has (x + y) := by
  unfold Bounds.Has plus at *
  push_cast
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

theorem neg_has {a : Bounds} {x : ℝ} (ha : a.Has x) : (neg a).Has (-x) := by
  unfold Bounds.Has neg at *
  push_cast
  constructor <;> linarith only [ha.1, ha.2]

theorem minus_has {a b : Bounds} {x y : ℝ} (ha : a.Has x) (hb : b.Has y) :
    (minus a b).Has (x - y) := by
  simpa only [minus, sub_eq_add_neg] using plus_has ha (neg_has hb)

theorem widen_has {a : Bounds} {x y : ℝ} {r : ℤ} (ha : a.Has x)
    (hxy : |y - x| ≤ (r : ℝ) / (scale : ℝ)) : (widen a r).Has y := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hxy
  have h₁' := mul_le_mul_of_nonneg_right h₁ scale_real_pos.le
  have h₂' := mul_le_mul_of_nonneg_right h₂ scale_real_pos.le
  have hh : (r : ℝ) / (scale : ℝ) * (scale : ℝ) = r := div_mul_cancel₀ _ scale_real_pos.ne'
  rw [neg_mul, hh] at h₁'
  rw [hh] at h₂'
  unfold Bounds.Has widen at *
  push_cast
  constructor <;> linarith only [ha.1, ha.2, h₁', h₂']

private theorem real_mul_rectangle {a b c d x y : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  let lo := min (min (a*c) (a*d)) (min (b*c) (b*d))
  let hi := max (max (a*c) (a*d)) (max (b*c) (b*d))
  have l₁ : lo ≤ a*c := (min_le_left _ _).trans (min_le_left _ _)
  have l₂ : lo ≤ a*d := (min_le_left _ _).trans (min_le_right _ _)
  have l₃ : lo ≤ b*c := (min_le_right _ _).trans (min_le_left _ _)
  have l₄ : lo ≤ b*d := (min_le_right _ _).trans (min_le_right _ _)
  have h₁ : a*c ≤ hi := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : a*d ≤ hi := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : b*c ≤ hi := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : b*d ≤ hi := (le_max_right _ _).trans (le_max_right _ _)
  change lo ≤ x*y ∧ x*y ≤ hi
  by_cases hx : 0 ≤ x
  · constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hx)
      by_cases h : 0 ≤ c
      · exact l₁.trans (mul_le_mul_of_nonneg_right ha h)
      · exact l₃.trans (mul_le_mul_of_nonpos_right hb (le_of_not_ge h))
    · refine (mul_le_mul_of_nonneg_left hd hx).trans ?_
      by_cases h : 0 ≤ d
      · exact (mul_le_mul_of_nonneg_right hb h).trans h₄
      · exact (mul_le_mul_of_nonpos_right ha (le_of_not_ge h)).trans h₂
  · have hx' := le_of_not_ge hx
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonpos_left hd hx')
      by_cases h : 0 ≤ d
      · exact l₂.trans (mul_le_mul_of_nonneg_right ha h)
      · exact l₄.trans (mul_le_mul_of_nonpos_right hb (le_of_not_ge h))
    · refine (mul_le_mul_of_nonpos_left hc hx').trans ?_
      by_cases h : 0 ≤ c
      · exact (mul_le_mul_of_nonneg_right hb h).trans h₃
      · exact (mul_le_mul_of_nonpos_right ha (le_of_not_ge h)).trans h₁

theorem times_has {a b : Bounds} {x y : ℝ} (ha : a.Has x) (hb : b.Has y) :
    (times a b).Has (x * y) := by
  have hm := real_mul_rectangle ha.1 ha.2 hb.1 hb.2
  unfold Bounds.Has times
  constructor
  · refine (floor_le_real _ _ scale_pos).trans ?_
    apply (div_le_iff₀ scale_real_pos).2
    unfold fourMin
    push_cast
    exact hm.1.trans_eq (by ring)
  · refine le_trans ?_ (real_le_ceil _ _ scale_pos)
    apply (le_div_iff₀ scale_real_pos).2
    unfold fourMax
    push_cast
    exact (by ring : x * y * (scale : ℝ) * scale = (x * scale) * (y * scale)) ▸ hm.2

theorem inverse_has {a : Bounds} {x : ℝ} (ha : a.Has x) (ha0 : 0 < a.lo) :
    (inverse a).Has x⁻¹ := by
  have hxS : (0 : ℝ) < x * scale := (show (0 : ℝ) < a.lo by exact_mod_cast ha0).trans_le ha.1
  have hx : 0 < x := pos_of_mul_pos_left hxS scale_real_pos.le
  have hl : (0 : ℝ) < a.lo := by exact_mod_cast ha0
  have hh := hxS.trans_le ha.2
  unfold Bounds.Has inverse
  constructor
  · refine (floor_le_real _ _ (by exact_mod_cast hh)).trans ?_
    push_cast
    apply (div_le_iff₀ hh).2
    have h := mul_le_mul_of_nonneg_left ha.2 (mul_nonneg (inv_nonneg.mpr hx.le) scale_real_pos.le)
    have he : x⁻¹ * (scale : ℝ) * (x * scale) = (scale : ℝ) * scale := by
      field_simp
    linarith only [he, h]
  · refine le_trans ?_ (real_le_ceil _ _ ha0)
    push_cast
    apply (le_div_iff₀ hl).2
    have h := mul_le_mul_of_nonneg_left ha.1 (mul_nonneg (inv_nonneg.mpr hx.le) scale_real_pos.le)
    have he : x⁻¹ * (scale : ℝ) * (x * scale) = (scale : ℝ) * scale := by
      field_simp
    linarith only [he, h]

theorem divide_has {a b : Bounds} {x y : ℝ} (ha : a.Has x) (hb : b.Has y) (hb0 : 0 < b.lo) :
    (divide a b).Has (x / y) := by
  simpa only [divide, div_eq_mul_inv] using times_has ha (inverse_has hb hb0)

theorem divideInt_has {a : Bounds} {x : ℝ} {d : ℤ} (ha : a.Has x) (hd : 0 < d) :
    (divideInt a d).Has (x / (d : ℝ)) := by
  unfold Bounds.Has divideInt
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_mul_eq_mul_div]
  exact ⟨(floor_le_real _ _ hd).trans (div_le_div_of_nonneg_right ha.1 hdR.le),
    (div_le_div_of_nonneg_right ha.2 hdR.le).trans (real_le_ceil _ _ hd)⟩

theorem natTimes_has (n : ℕ) {a : Bounds} {x : ℝ} (ha : a.Has x) :
    (natTimes n a).Has ((n : ℝ) * x) := by
  unfold natTimes Bounds.Has
  push_cast
  rw [mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg n)⟩

theorem sqrtNat_has (n : ℕ) : (sqrtNat n).Has (Real.sqrt (n : ℝ)) := by
  let N := n * scale.toNat ^ (2 : ℕ)
  let r := Nat.sqrt N
  have hS : (scale.toNat : ℝ) = (scale : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg scale_pos.le
  have hSquare : (Real.sqrt (n : ℝ) * (scale : ℝ)) ^ 2 = (n : ℝ) * (scale : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hlo : (r : ℝ) ^ 2 ≤ (n : ℝ) * (scale : ℝ) ^ 2 := by
    rw [← hS]
    exact_mod_cast Nat.sqrt_le' N
  have hhi : (n : ℝ) * (scale : ℝ) ^ 2 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← hS]
    exact_mod_cast (Nat.lt_succ_sqrt' N).le
  rw [← hSquare] at hlo hhi
  have h0 := mul_nonneg (Real.sqrt_nonneg (n : ℝ)) scale_real_pos.le
  unfold sqrtNat Bounds.Has
  push_cast
  exact ⟨(pow_le_pow_iff_left₀ (Nat.cast_nonneg _) h0 (by decide : (2 : ℕ) ≠ 0)).mp hlo,
    (pow_le_pow_iff_left₀ h0 (Nat.cast_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp hhi⟩

structure Rectangle where
  re : Bounds
  im : Bounds
  deriving Inhabited, DecidableEq

def Rectangle.Has (a : Rectangle) (z : ℂ) : Prop := a.re.Has z.re ∧ a.im.Has z.im

def rPlus (a b : Rectangle) : Rectangle := ⟨plus a.re b.re, plus a.im b.im⟩

def rNeg (a : Rectangle) : Rectangle := ⟨neg a.re, neg a.im⟩

def rMinus (a b : Rectangle) : Rectangle := rPlus a (rNeg b)

def rScale (a : Rectangle) (b : Bounds) : Rectangle := ⟨times a.re b, times a.im b⟩

def rTimes (a b : Rectangle) : Rectangle :=
  ⟨minus (times a.re b.re) (times a.im b.im), plus (times a.re b.im) (times a.im b.re)⟩

def rConj (a : Rectangle) : Rectangle := ⟨a.re, neg a.im⟩

def rAbsSq (a : Rectangle) : Bounds := plus (times a.re a.re) (times a.im a.im)

def rQuot (a b : Rectangle) : Rectangle :=
  rScale (rTimes a (rConj b)) (inverse (rAbsSq b))

theorem rPlus_has {a b : Rectangle} {x y : ℂ} (ha : a.Has x) (hb : b.Has y) :
    (rPlus a b).Has (x + y) :=
  ⟨plus_has ha.1 hb.1, plus_has ha.2 hb.2⟩

theorem rNeg_has {a : Rectangle} {x : ℂ} (ha : a.Has x) :
    (rNeg a).Has (-x) := ⟨neg_has ha.1, neg_has ha.2⟩

theorem rMinus_has {a b : Rectangle} {x y : ℂ} (ha : a.Has x) (hb : b.Has y) :
    (rMinus a b).Has (x - y) := by
  simpa only [rMinus, sub_eq_add_neg] using rPlus_has ha (rNeg_has hb)

theorem rTimes_has {a b : Rectangle} {x y : ℂ} (ha : a.Has x) (hb : b.Has y) :
    (rTimes a b).Has (x * y) :=
  ⟨minus_has (times_has ha.1 hb.1) (times_has ha.2 hb.2),
    plus_has (times_has ha.1 hb.2) (times_has ha.2 hb.1)⟩

theorem rScale_has {a : Rectangle} {b : Bounds} {x : ℂ} {y : ℝ} (ha : a.Has x) (hb : b.Has y) :
    (rScale a b).Has (x * (y : ℂ)) := by
  unfold rScale Rectangle.Has
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add]
  exact ⟨times_has ha.1 hb, times_has ha.2 hb⟩

theorem rAbsSq_has {a : Rectangle} {x : ℂ} (ha : a.Has x) :
    (rAbsSq a).Has (Complex.normSq x) := by
  simpa only [rAbsSq, Complex.normSq_apply] using plus_has (times_has ha.1 ha.1) (times_has ha.2 ha.2)

theorem rQuot_has {a b : Rectangle} {x y : ℂ} (ha : a.Has x) (hb : b.Has y)
    (hb0 : 0 < (rAbsSq b).lo) : (rQuot a b).Has (x / y) := by
  have hc : (rConj b).Has (star y) := ⟨hb.1, neg_has hb.2⟩
  have h := rScale_has (rTimes_has ha hc) (inverse_has (rAbsSq_has hb) hb0)
  unfold rQuot
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc]
  exact h

def rWiden (a : Rectangle) (r : ℤ) : Rectangle := ⟨widen a.re r, widen a.im r⟩

theorem rWiden_has {a : Rectangle} {x y : ℂ} {r : ℤ} (ha : a.Has x)
    (hxy : ‖y - x‖ ≤ (r : ℝ) / (scale : ℝ)) : (rWiden a r).Has y := by
  have hr := (Complex.abs_re_le_norm (y - x)).trans hxy
  have hi := (Complex.abs_im_le_norm (y - x)).trans hxy
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  exact ⟨widen_has ha.1 hr, widen_has ha.2 hi⟩

end GoldbachChebyshevEndpoint.Rounded

open Finset

namespace GoldbachChebyshevEndpoint.Rounded

def sumBounds (f : ℕ → Bounds) : ℕ → Bounds
  | 0 => exactInt 0
  | k + 1 => plus (sumBounds f k) (f k)

theorem sumBounds_has (f : ℕ → Bounds) (g : ℕ → ℝ) (k : ℕ)
    (h : ∀ j < k, (f j).Has (g j)) : (sumBounds f k).Has (∑ j ∈ range k, g j) := by
  induction k with
  | zero => simpa [sumBounds] using exactInt_has 0
  | succ k hk =>
    rw [sumBounds, sum_range_succ]
    exact plus_has (hk (fun j hj => h j (by omega))) (h k (by omega))

def rZero : Rectangle := ⟨exactInt 0, exactInt 0⟩
def rOne : Rectangle := ⟨exactInt 1, exactInt 0⟩
def realRect (c : Bounds) : Rectangle := ⟨c, exactInt 0⟩
def imaginaryRect (c : Bounds) : Rectangle := ⟨exactInt 0, c⟩

theorem rZero_has : rZero.Has 0 := by
  exact ⟨exactInt_has 0, exactInt_has 0⟩

theorem rOne_has : rOne.Has 1 := by
  exact ⟨exactInt_has 1, exactInt_has 0⟩

theorem realRect_has {a : Bounds} {x : ℝ} (h : a.Has x) :
    (realRect a).Has (x : ℂ) := ⟨h, exactInt_has 0⟩

theorem imaginaryRect_has {a : Bounds} {x : ℝ} (h : a.Has x) :
    (imaginaryRect a).Has (Complex.I * (x : ℂ)) := by
  constructor
  · simpa [imaginaryRect, Complex.mul_re] using exactInt_has 0
  · simpa [imaginaryRect, Complex.mul_im] using h

def sumRects (f : ℕ → Rectangle) : ℕ → Rectangle
  | 0 => rZero
  | k + 1 => rPlus (sumRects f k) (f k)

theorem sumRects_has (f : ℕ → Rectangle) (g : ℕ → ℂ) (k : ℕ)
    (h : ∀ j < k, (f j).Has (g j)) : (sumRects f k).Has (∑ j ∈ range k, g j) := by
  induction k with
  | zero => simpa [sumRects] using rZero_has
  | succ k hk =>
    rw [sumRects, sum_range_succ]
    exact rPlus_has (hk (fun j hj => h j (by omega))) (h k (by omega))

def logTerm (u v i : ℕ) : Bounds :=
  let k := 2 * i + 1
  rat (2 * (u - v : ℕ) ^ k : ℤ) ((k * (u + v) ^ k : ℕ) : ℤ)

def logRatio (u v : ℕ) : Bounds := widen (sumBounds (logTerm u v) 48) 1

set_option maxRecDepth 3500 in
theorem logRatio_has (u v : ℕ) (hv : 0 < v) (hlo : v ≤ u) (hhi : u ≤ 2 * v) :
    (logRatio u v).Has (Real.log ((u : ℝ) / (v : ℝ))) := by
  let t : ℝ := ((u : ℝ) - (v : ℝ)) / ((u : ℝ) + (v : ℝ))
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hloR : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hlo
  have hhiR : (u : ℝ) ≤ 2 * (v : ℝ) := by exact_mod_cast hhi
  have hh : (0 : ℝ) < (u : ℝ) + (v : ℝ) := by positivity
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hloR) hh.le
  have hT : t ≤ 1 / 3 := by
    unfold t
    apply (div_le_iff₀ hh).2
    linarith only [hhiR]
  have ht1 : t < 1 := hT.trans_lt (by norm_num)
  have hRatio : (1 + t) / (1 - t) = (u : ℝ) / (v : ℝ) := by
    apply (div_eq_div_iff (sub_ne_zero.mpr ht1.ne') hvR.ne').2
    unfold t
    field_simp [hh.ne']
    ring
  have hTerm (i : ℕ) : (logTerm u v i).Has (2 * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))) := by
    let k := 2 * i + 1
    have hk : 0 < k := by dsimp [k]; omega
    have hden : (0 : ℤ) < ((k * (u + v) ^ k : ℕ) : ℤ) := by
      exact_mod_cast (mul_pos hk (pow_pos (by omega : 0 < u + v) k))
    unfold logTerm
    convert rat_has (2 * (u - v : ℕ) ^ k) (k * (u + v) ^ k : ℕ) hden using 1
    change (2 * (t ^ k / (k : ℝ))) =
      ((2 * (u - v : ℕ) ^ k : ℤ) : ℝ) / ((k * (u + v) ^ k : ℕ) : ℝ)
    unfold t
    push_cast [Nat.cast_sub hlo]
    rw [div_pow]
    field_simp [pow_ne_zero _ hh.ne', (show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne')]
    <;> ring
  have hSeries := sumBounds_has (logTerm u v)
    (fun i => 2 * (t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))) 48 (fun i _ => hTerm i)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hSeries
  rw [← mul_sum] at hSeries
  have hLow := Real.sum_range_le_log_div ht ht1 48
  have hHigh := Real.log_div_le_sum_range_add ht ht1 48
  rw [hRatio] at hLow hHigh
  have hSq : t ^ (2 : ℕ) ≤ (1 / 3 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ ht hT 2
  have hRest :
      2 * (t ^ (2 * 48 + 1 : ℕ) / (1 - t ^ (2 : ℕ))) ≤ 1 / (scale : ℝ) := by
    calc
      _ ≤ 2 * ((1 / 3 : ℝ) ^ (2 * 48 + 1 : ℕ) / (1 - (1 / 3 : ℝ) ^ (2 : ℕ))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ (by positivity) (pow_le_pow_left₀ ht hT _)
            (by norm_num) (sub_le_sub_left hSq 1)) (by norm_num)
      _ ≤ _ := by norm_num [scale]
  apply widen_has hSeries
  rw [Int.cast_one]
  apply abs_le.mpr
  constructor
  · have hPos : 0 ≤ (1 : ℝ) / (scale : ℝ) := (one_div_pos.mpr scale_real_pos).le
    linarith only [hPos, hLow]
  · linarith only [hHigh, hRest]

def natLog (n : ℕ) : Bounds :=
  let k := Nat.log 2 n
  plus (times (exactInt k) (logRatio 2 1)) (logRatio n (2 ^ k))

theorem natLog_has {n : ℕ} (hn : 0 < n) : (natLog n).Has (Real.log (n : ℝ)) := by
  let k := Nat.log 2 n
  have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hhi : n ≤ 2 * 2 ^ k := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    simpa only [k, pow_succ', Nat.succ_eq_add_one] using h.le
  have hp := logRatio_has n (2 ^ k) (by positivity) hlo hhi
  have hTwo := logRatio_has 2 1 (by decide) (by decide) (by decide)
  norm_num at hTwo
  have hs := plus_has (times_has (exactInt_has (k : ℤ)) hTwo) hp
  have hEq : (k : ℝ) * Real.log 2 + Real.log ((n : ℝ) / ((2 ^ k : ℕ) : ℝ)) =
      Real.log (n : ℝ) := by
    push_cast
    rw [Real.log_div (by exact_mod_cast hn.ne') (by positivity), Real.log_pow]
    ring
  rw [Int.cast_natCast, hEq] at hs
  exact hs

def intervalPow (a : Rectangle) : ℕ → ℕ → Rectangle
  | 0, _ => rOne
  | fuel + 1, k =>
    let half := intervalPow a fuel (k / 2)
    let sq := rTimes half half
    if Nat.mod k 2 = 0 then sq else rTimes sq a

theorem intervalPow_has {a : Rectangle} {x : ℂ} (ha : a.Has x) (fuel k : ℕ)
    (hk : k < 2 ^ fuel) : (intervalPow a fuel k).Has (x ^ k) := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hk
    simpa [intervalPow, hk0] using rOne_has
  | succ fuel ih =>
    have hHalf : k / 2 < 2 ^ fuel := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      simpa only [pow_succ] using hk
    have h := ih (k / 2) hHalf
    have hsq := rTimes_has h h
    rw [← pow_add] at hsq
    have hD := Nat.mod_add_div k 2
    have hr := Nat.mod_lt k (by decide : 0 < 2)
    change Nat.mod k 2 + 2 * (k / 2) = k at hD
    change Nat.mod k 2 < 2 at hr
    unfold intervalPow
    split_ifs with hK
    · rw [hK, zero_add, two_mul] at hD
      rw [hD] at hsq
      exact hsq
    · have ht := rTimes_has hsq ha
      have h1 : Nat.mod k 2 = 1 := by omega
      rw [h1, two_mul, add_comm 1] at hD
      rw [← pow_succ, hD] at ht
      exact ht

def imagTaylorStep (a : Bounds) (term : Rectangle) (k : ℕ) : Rectangle :=
  ⟨divideInt (neg (times term.im a)) (k + 1 : ℕ),
    divideInt (times term.re a) (k + 1 : ℕ)⟩

theorem imagTaylorStep_has {a : Bounds} {term : Rectangle} {x : ℝ} {z : ℂ}
    (ha : a.Has x) (hz : term.Has z) (k : ℕ) :
    (imagTaylorStep a term k).Has (z * (Complex.I * (x : ℂ)) / ((k + 1 : ℕ) : ℂ)) := by
  have hk : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by positivity
  rw [← Complex.ofReal_natCast]
  constructor
  · simpa only [imagTaylorStep, Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, zero_sub, one_mul, zero_add, Int.cast_natCast] using
      divideInt_has (neg_has (times_has hz.2 ha)) hk
  · simpa only [imagTaylorStep, Complex.div_ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, zero_sub, one_mul, zero_add, add_zero, Int.cast_natCast] using
      divideInt_has (times_has hz.1 ha) hk

def imagTaylor (a : Bounds) : ℕ → Rectangle × Rectangle
  | 0 => (rOne, rZero)
  | k + 1 =>
    let partialSum := imagTaylor a k
    (imagTaylorStep a partialSum.1 k, rPlus partialSum.2 partialSum.1)

theorem imagTaylor_has {a : Bounds} {x : ℝ} (ha : a.Has x) (k : ℕ) :
    (imagTaylor a k).1.Has ((Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)) ∧
      (imagTaylor a k).2.Has (∑ j ∈ range k, (Complex.I * (x : ℂ)) ^ j / (j.factorial : ℂ)) := by
  induction k with
  | zero =>
    simpa only [imagTaylor, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      sum_range_zero] using And.intro rOne_has rZero_has
  | succ k hk =>
    constructor
    · have h := imagTaylorStep_has ha hk.1 k
      rw [div_mul_eq_mul_div, div_div, ← pow_succ] at h
      change (imagTaylorStep a (imagTaylor a k).1 k).Has _
      simpa only [Nat.factorial_succ, Nat.cast_mul, mul_comm ((k.factorial : ℕ) : ℂ)] using h
    · rw [sum_range_succ]
      exact rPlus_has hk.2 hk.1

def smallImagExp (a : Bounds) : Rectangle := rWiden (imagTaylor a 22).2 1

theorem smallImagExp_has {a : Bounds} {x : ℝ} (ha : a.Has x) (hx : |x| ≤ 3 / 256) :
    (smallImagExp a).Has (Complex.exp (Complex.I * (x : ℂ))) := by
  let w : ℂ := Complex.I * (x : ℂ)
  have hw : ‖w‖ ≤ 3 / 256 := by
    simpa only [w, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] using hx
  have hSum := (imagTaylor_has ha 22).2
  apply rWiden_has hSum
  have hE := Complex.norm_exp_sub_sum_le_norm_mul_exp w 22
  refine hE.trans ?_
  calc
    _ ≤ (3 / 256 : ℝ) ^ (22 : ℕ) * 2 := by
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw 22) ?_ (Real.exp_pos _).le (by positivity)
      exact (Real.exp_le_exp.mpr (hw.trans (by norm_num : (3 : ℝ) / 256 ≤ 1 / 2))).trans
        ((Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).trans_eq (by norm_num))
    _ ≤ _ := by norm_num [scale]

def expImag (a : Bounds) : Rectangle := intervalPow (smallImagExp (divideInt a 256)) 9 256

theorem expImag_has {a : Bounds} {x : ℝ} (ha : a.Has x) (hx : |x| ≤ 3) :
    (expImag a).Has (Complex.exp (Complex.I * (x : ℂ))) := by
  have hA := divideInt_has ha (show (0 : ℤ) < 256 by decide)
  have hx' : |x / (256 : ℤ)| ≤ 3 / 256 := by
    norm_cast
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 256)]
    exact div_le_div_of_nonneg_right hx (by norm_num)
  have hE := smallImagExp_has hA hx'
  have hi := intervalPow_has hE 9 256 (by decide)
  unfold expImag
  convert hi using 1
  rw [← Complex.exp_nat_mul]
  apply congrArg Complex.exp
  push_cast
  ring

end GoldbachChebyshevEndpoint.Rounded

end

section

open Complex Finset Set Filter
open GoldbachChebyshevEndpoint.Accelerated
open scoped Topology

namespace CriticalEtaSmall

noncomputable def etaApprox (s : ℂ) : ℂ :=
  (∑ j ∈ range 639, (-1 : ℂ) ^ j * natPower s (j + 1)) -
    ∑ k ∈ range 128, (diff^[k]) (natPower s) 640 / (2 : ℂ) ^ (k + 1)

noncomputable def etaContinuation (s : ℂ) : ℂ :=
  etaApprox s - alternatingTail ((diff^[128]) (natPower s)) 640 / (2 : ℂ) ^ 128

theorem differentiable_powerDiff (k : ℕ) {u : ℝ} (hu : 0 < u) :
    Differentiable ℂ (fun s => powerDiff s k u) := by
  induction k generalizing u with
  | zero =>
    change Differentiable ℂ (fun s : ℂ => (u : ℂ) ^ (-s))
    exact differentiable_id.neg.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
  | succ k ih =>
    exact (ih hu).sub (ih (by positivity : 0 < u + 1))

theorem differentiable_natPower {n : ℕ} (hn : 0 < n) :
    Differentiable ℂ (fun s => natPower s n) := by
  simpa only [powerDiff, natPower, Complex.ofReal_natCast] using
    differentiable_powerDiff 0 (u := (n : ℝ)) (by exact_mod_cast hn)

theorem differentiable_etaApprox : Differentiable ℂ etaApprox := by
  have hA (J : Finset ℕ) : Differentiable ℂ
      (fun s => ∑ j ∈ J, (-1 : ℂ) ^ j * natPower s (j + 1)) :=
    Differentiable.fun_sum fun j _ =>
      (differentiable_natPower (by omega : 0 < j + 1)).const_mul ((-1 : ℂ) ^ j)
  have hB (J : Finset ℕ) : Differentiable ℂ
      (fun s => ∑ k ∈ J, (diff^[k]) (natPower s) 640 / (2 : ℂ) ^ (k + 1)) := by
    apply Differentiable.fun_sum
    intro k _
    simp only [powerDiff_nat]
    exact (differentiable_powerDiff k (u := 640) (by norm_num)).div_const ((2 : ℂ) ^ (k + 1))
  exact (hA (range 639)).sub (hB (range 128))

theorem differentiable_etaDenominator : Differentiable ℂ etaDenominator := by
  exact (differentiable_const (1 : ℂ)).sub
    ((differentiable_const (2 : ℂ)).mul (differentiable_natPower (by decide : 0 < 2)))

theorem summable_power_majorant :
    Summable (fun j : ℕ => ((640 + j : ℕ) : ℝ) ^ (-128 : ℝ)) := by
  have h : Summable (fun j : ℕ => (j : ℝ) ^ (-128 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  simpa only [Nat.add_comm 640] using (summable_nat_add_iff 640).mpr h

theorem diff_norm_majorant (s : ℂ) (hs : 0 < s.re) (C : ℝ) (hC : 0 ≤ C)
    (hFactors : ∀ k : ℕ, k < 128 → ‖s + k‖ ≤ C) (j : ℕ) :
    ‖(-1 : ℂ) ^ j * (diff^[128]) (natPower s) (640 + j)‖ ≤
      C ^ 128 * ((640 + j : ℕ) : ℝ) ^ (-128 : ℝ) := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, powerDiff_nat]
  refine (norm_powerDiff_le s hs 128 C hC hFactors (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC _)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega)
  norm_num
  linarith

theorem differentiableAt_tail (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => alternatingTail ((diff^[128]) (natPower z)) 640) s := by
  let U : Set ℂ := {z | 0 < z.re} ∩ Metric.ball s 1
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hsU : s ∈ U := ⟨hs, Metric.mem_ball_self (by norm_num)⟩
  have hD (j : ℕ) :
      DifferentiableOn ℂ (fun z => (-1 : ℂ) ^ j *
        (diff^[128]) (natPower z) (640 + j)) U := by
    simp only [powerDiff_nat]
    exact ((differentiable_powerDiff 128 (u := ((640 + j : ℕ) : ℝ))
      (by positivity)).const_mul ((-1 : ℂ) ^ j)).differentiableOn
  have hbound (j : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖(-1 : ℂ) ^ j * (diff^[128]) (natPower z) (640 + j)‖ ≤
        (‖s‖ + 129) ^ 128 * ((640 + j : ℕ) : ℝ) ^ (-128 : ℝ) := by
    refine diff_norm_majorant z hz.1 (‖s‖ + 129) (by positivity) ?_ j
    intro k hk
    have hkR : (k : ℝ) < 128 := by exact_mod_cast hk
    have hzN : ‖z‖ < ‖s‖ + 1 := norm_lt_of_mem_ball hz.2
    calc
      ‖z + k‖ ≤ ‖z‖ + ‖(k : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖s‖ + 129 := by simpa only [Complex.norm_natCast] using (by linarith : ‖z‖ + (k : ℝ) ≤ ‖s‖ + 129)
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (summable_power_majorant.mul_left ((‖s‖ + 129) ^ 128)) hD hU hbound).differentiableAt
      (hU.mem_nhds hsU)

theorem analyticOnNhd_etaContinuation :
    AnalyticOnNhd ℂ etaContinuation zetaAbelContinuationDomain := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_zetaAbelContinuationDomain
  intro s hs
  exact ((differentiable_etaApprox s).sub
    ((differentiableAt_tail s (zetaAbelContinuationDomain_re_pos hs)).div_const
      ((2 : ℂ) ^ 128))).differentiableWithinAt

theorem etaApprox_error_eq_of_one_lt (s : ℂ) (hs : 1 < s.re) :
    etaDenominator s * riemannZeta s - etaApprox s =
      -alternatingTail ((diff^[128]) (natPower s)) 640 / (2 : ℂ) ^ 128 := by
  rw [← eta_eq s hs]
  let f : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * natPower s (n + 1)
  have hf : Summable f :=
    ((summable_nat_add_iff 1).mpr (summable_natPower s hs)).alternating
  have hA : alternatingTail (natPower s) 1 = ∑' j : ℕ, f j := by
    unfold alternatingTail f
    simp only [Nat.add_comm 1]
  have hB : (∑' j : ℕ, f (j + 639)) = -alternatingTail (natPower s) 640 := by
    rw [alternatingTail, ← tsum_neg]
    apply tsum_congr
    intro j
    unfold f
    rw [pow_add, show (-1 : ℂ) ^ (639 : ℕ) = -1 by norm_num,
      show j + 639 + 1 = 640 + j by omega]
    ring
  rw [hA, ← hf.sum_add_tsum_nat_add 639, hB,
    alternatingTail_accel _ (summable_natPower s hs) 640 128, etaApprox]
  dsimp [f]
  ring

theorem etaContinuation_eq (s : ℂ) (hs : s ∈ zetaAbelContinuationDomain) :
    etaDenominator s * riemannZeta s = etaContinuation s := by
  have hZ : AnalyticOnNhd ℂ (fun z => etaDenominator z * riemannZeta z)
      zetaAbelContinuationDomain := by
    intro z hz
    exact (differentiable_etaDenominator.analyticAt z).mul (analyticOn_riemannZeta z hz.1)
  have hEq : (fun z => etaDenominator z * riemannZeta z) =ᶠ[𝓝 (2 : ℂ)] etaContinuation := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have h := etaApprox_error_eq_of_one_lt z hz
    unfold etaContinuation
    linear_combination h
  exact (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hZ analyticOnNhd_etaContinuation
    isPreconnected_zetaAbelContinuationDomain two_mem_zetaAbelContinuationDomain hEq) hs

theorem etaApprox_error_eq (s : ℂ) (hs : s ∈ zetaAbelContinuationDomain) :
    etaDenominator s * riemannZeta s - etaApprox s =
      -alternatingTail ((diff^[128]) (natPower s)) 640 / (2 : ℂ) ^ 128 := by
  rw [etaContinuation_eq s hs, etaContinuation]
  ring

theorem decreasing_power_tail :
    (∑' j : ℕ, ((640 + j : ℕ) : ℝ) ^ (-128 : ℝ)) ≤ (640 : ℝ) ^ (-127 : ℝ) := by
  let f : ℝ → ℝ := fun x => x ^ (-128 : ℝ)
  have hm : AntitoneOn f (Ici (640 : ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (show 0 < a from lt_of_lt_of_le (by norm_num) ha)
      hab (by norm_num)
  have hi : MeasureTheory.IntegrableOn f (Ioi (640 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hn (x : ℝ) (hx : x ∈ Ioi (640 : ℝ)) : 0 ≤ f x :=
    Real.rpow_nonneg (by have : (640 : ℝ) < x := hx; linarith) _
  have hRest := hm.tsum_comp_add_le_integral 640 hi hn
  have hS : Summable (fun j : ℕ => f ((640 + j : ℕ) : ℝ)) := summable_power_majorant
  have hSplit := hS.tsum_eq_zero_add
  change (∑' j : ℕ, f ((640 + j : ℕ) : ℝ)) ≤ _
  rw [hSplit]
  rw [show (fun j : ℕ => f ((640 + (j + 1) : ℕ) : ℝ)) =
      fun j : ℕ => f ((j + 640 + 1 : ℕ) : ℝ) by
    ext j; rw [← Nat.add_assoc, Nat.add_comm 640 j]]
  have he : (∫ x in Ioi (640 : ℝ), f x) = (640 : ℝ) ^ (-127 : ℝ) / 127 := by
    unfold f
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-128 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 640)]
    norm_num1
  change (∑' j : ℕ, f ((j + 640 + 1 : ℕ) : ℝ)) ≤ ∫ x in Ioi (640 : ℝ), f x at hRest
  rw [he] at hRest
  simp only [Nat.add_zero, Nat.cast_ofNat]
  refine add_le_add_right hRest _ |>.trans ?_
  unfold f
  rw [show (-128 : ℝ) = -127 - 1 by norm_num,
    Real.rpow_sub (by norm_num : (0 : ℝ) < 640), Real.rpow_one]
  linarith only [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 640) (-127 : ℝ)]

theorem remainder_bound (s : ℂ) (hs : 0 < s.re)
    (hFactors : ∀ k : ℕ, k < 128 → ‖s + k‖ ≤ (960 : ℝ)) :
    ‖alternatingTail ((diff^[128]) (natPower s)) 640 / (2 : ℂ) ^ 128‖ ≤
      (1 / 1000000000000 : ℝ) := by
  have hnorm := diff_norm_majorant s hs 960 (by norm_num) hFactors
  have hm := summable_power_majorant.mul_left ((960 : ℝ) ^ 128)
  have hn := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  have hb : ‖alternatingTail ((diff^[128]) (natPower s)) 640‖ ≤
      (960 : ℝ) ^ 128 * (640 : ℝ) ^ (-127 : ℝ) := by
    refine (norm_tsum_le_tsum_norm hn).trans ?_
    refine (hn.tsum_le_tsum hnorm hm).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left decreasing_power_tail (by positivity)
  rw [norm_div, norm_pow, Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
  rw [show (-127 : ℝ) = -(127 : ℕ) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 640), Real.rpow_natCast]
  norm_num

theorem critical_factors (s : ℂ) (hs : s.re = 1 / 2) (ht : |s.im| ≤ 813) :
    ∀ k : ℕ, k < 128 → ‖s + k‖ ≤ (960 : ℝ) := by
  intro k hk
  have hkR : (k : ℝ) < 128 := by exact_mod_cast hk
  have hsN : ‖s‖ ≤ (1 / 2 : ℝ) + 813 := by
    calc
      ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ (1 / 2 : ℝ) + 813 := by rw [hs]; norm_num; linarith
  calc
    ‖s + k‖ ≤ ‖s‖ + ‖(k : ℂ)‖ := norm_add_le _ _
    _ ≤ 960 := by simp only [Complex.norm_natCast]; linarith

theorem etaApprox_error (s : ℂ) (hs : s.re = 1 / 2) (ht : |s.im| ≤ 813) :
    ‖etaDenominator s * riemannZeta s - etaApprox s‖ ≤ (1 / 1000000000000 : ℝ) := by
  have hD : s ∈ zetaAbelContinuationDomain := by
    refine ⟨?_, ?_⟩
    · intro h
      have := congrArg Complex.re h
      simp only [Complex.one_re, hs] at this
      norm_num at this
    · change (1 / 10 : ℝ) < s.re
      rw [hs]
      norm_num
  rw [etaApprox_error_eq s hD, neg_div, norm_neg]
  exact remainder_bound s (by rw [hs]; norm_num) (critical_factors s hs ht)

end CriticalEtaSmall

end

section

namespace G6Fast

open Complex
open GoldbachChebyshevEndpoint.Rounded

def F : ℤ := 10 ^ 20

def P : ℤ := 628318530717958647693

noncomputable def value (a : ℤ × ℤ) : ℂ :=
  ⟨(a.1 : ℝ) / (F : ℝ), (a.2 : ℝ) / (F : ℝ)⟩

def rot (k : ℕ) : ℤ × ℤ :=
  if k < 512 then
    if k < 256 then
      if k < 128 then
        if k < 64 then
          if k < 32 then
            if k < 16 then
              if k < 8 then
                if k < 4 then
                  if k < 2 then
                    if k < 1 then (100000000000000000000, 0) else (99998117528260114266, 613588464915447536)
                  else
                    if k < 3 then (99992470183914454092, 1227153828571992608) else (99983058179582342201, 1840672990580482093)
                else
                  if k < 6 then
                    if k < 5 then (99969881869620422011, 2454122852291228803) else (99952941750109316307, 3067480317663662593)
                  else
                    if k < 7 then (99932238458834950089, 3680722294135883232) else (99907772775264538288, 4293825693494082307)
              else
                if k < 12 then
                  if k < 10 then
                    if k < 9 then (99879545620517239271, 4906767432741801425) else (99847558057329475220, 5519524434968993980)
                  else
                    if k < 11 then (99811811290014920712, 6132073630220857777) else (99772306664419160984, 6744391956366405789)
                else
                  if k < 14 then
                    if k < 13 then (99729045667869021613, 7356456359966742352) else (99682029929116571497, 7968243797143012114)
                  else
                    if k < 15 then (99631261218277801262, 8579731234443989045) else (99576741446765979398, 9190895649713272861)
            else
              if k < 24 then
                if k < 20 then
                  if k < 18 then
                    if k < 17 then (99518472667219688624, 9801714032956060198) else (99456457073425545211, 10412163387205457911)
                  else
                    if k < 19 then (99390697000235604154, 11022220729388305880) else (99321194923479453310, 11631863091190476724)
                else
                  if k < 22 then
                    if k < 21 then (99247953459870999815, 12241067519921619849) else (99170975366909952285, 12849811079379317262)
                  else
                    if k < 23 then (99090263542778002510, 13458070850712618631) else (99005821026229710550, 14065823933284923071)
              else
                if k < 28 then
                  if k < 26 then
                    if k < 25 then (98917650996478097345, 14673047445536175165) else (98825756773074949140, 15279718525844342771)
                  else
                    if k < 27 then (98730141815785838240, 15885814333386144167) else (98630809724459864786, 16491312048996992140)
                else
                  if k < 30 then
                    if k < 29 then (98527764238894124477, 17096188876030122635) else (98421009238692907319, 17700422041214875618)
                  else
                    if k < 31 then (98310548743121632718, 18303988795514095850) else (98196386910955526407, 18906866414980621274)
          else
            if k < 48 then
              if k < 40 then
                if k < 36 then
                  if k < 34 then
                    if k < 33 then (98078528040323044912, 19509032201612826783) else (97956976568544053443, 20110463484209191154)
                  else
                    if k < 35 then (97831737071962763310, 20711137619221854969) else (97702814265775435148, 21311031991609137395)
                else
                  if k < 38 then
                    if k < 37 then (97570213003852854445, 21910124015686979721) else (97433938278557586051, 22508391135979283597)
                  else
                    if k < 39 then (97293995220556014546, 23105810828067111962) else (97150389098625177553, 23702360599436720684)
              else
                if k < 44 then
                  if k < 42 then
                    if k < 41 then (97003125319454399260, 24298017990326388992) else (96852209427441731622, 24892760574572016808)
                  else
                    if k < 43 then (96697647104485210909, 25486565960451457152) else (96539444169768937455, 26079411791527551825)
                else
                  if k < 46 then
                    if k < 45 then (96377606579543986669, 26671275747489838630) else (96212140426904159543, 27262135544994898447)
                  else
                    if k < 47 then (96043051941556581120, 27851968938505310518) else (95870347489587155538, 28440753721127184359)
            else
              if k < 56 then
                if k < 52 then
                  if k < 50 then
                    if k < 49 then (95694033573220886494, 29028467725446236761) else (95514116830577072150, 29615088824362382410)
                  else
                    if k < 51 then (95330604035419383692, 30200594931922806698) else (95143502096900836955, 30784964004153489366)
                else
                  if k < 54 then
                    if k < 53 then (94952818059303666720, 31368174039889147663) else (94758559101774113466, 31950203081601567788)
                  else
                    if k < 55 then (94560732538052132574, 32531029216226293411) else (94359345816196036150, 33110630575987640171)
              else
                if k < 60 then
                  if k < 58 then
                    if k < 57 then (94154406518302077842, 33688985339222005066) else (93945922360218991197, 34266071731199439756)
                  else
                    if k < 59 then (93733901191257492321, 34841868024943456839) else (93518350993894757765, 35416352542049038233)
                else
                  if k < 62 then
                    if k < 61 then (93299279883473888772, 35989503653498814875) else (93076696107898373195, 36561299780477386999)
                  else
                    if k < 63 then (92850608047321556594, 37131719395183754339) else (92621024213831134198, 37700741021641825670)
        else
          if k < 96 then
            if k < 80 then
              if k < 72 then
                if k < 68 then
                  if k < 66 then
                    if k < 65 then (92387953251128675613, 38268343236508977170) else (92151403934204194347, 38834504669882629160)
                  else
                    if k < 67 then (91911385169005774391, 39399204006104810857) else (91667905992104266312, 39962419984564682852)
                else
                  if k < 70 then
                    if k < 69 then (91420975570353065464, 40524131400498987088) else (91170603200542985141, 41084317105790394216)
                  else
                    if k < 71 then (90916798309052237657, 41642956009763718254) else (90659570451491536534, 42200027079979968592)
              else
                if k < 76 then
                  if k < 74 then
                    if k < 73 then (90398929312344333159, 42755509343028209430) else (90134884704602201457, 43309381885315196846)
                  else
                    if k < 75 then (89867446569395384304, 43861623853852763762) else (89596624975618515591, 44412214457042923162)
                else
                  if k < 78 then
                    if k < 77 then (89322430119551532034, 44961132965460660002) else (89044872324475788995, 45508358712634382351)
                  else
                    if k < 79 then (88763962040285394776, 46053871095824002361) else (88479709843093778010, 46597649576796617788)
            else
              if k < 88 then
                if k < 84 then
                  if k < 82 then
                    if k < 81 then (88192126434835502971, 47139673682599764853) else (87901222642863347783, 47679923006332213332)
                  else
                    if k < 83 then (87607009419540660709, 48218377207912274850) else (87309497841829009863, 48755016014843595462)
                else
                  if k < 86 then
                    if k < 85 then (87008699110871141865, 49289819222978403685) else (86704624551569265148, 49822766697278185239)
                  else
                    if k < 87 then (86397285612158673792, 50353838372571755867) else (86086693863776727935, 50883014254310703691)
              else
                if k < 92 then
                  if k < 90 then
                    if k < 89 then (85772861000027206991, 51410274419322172657) else (85455798836540052078, 51935599016558958734)
                  else
                    if k < 91 then (85135519310526514227, 52458968267846890619) else (84812034480329725129, 52980362468629466819)
                else
                  if k < 94 then
                    if k < 93 then (84485356524970707327, 53499761988709721064) else (84155497743689840961, 54017147272989288127)
                  else
                    if k < 95 then (83822470555483804319, 54532498842204642229) else (83486287498638005631, 55045797293660480295)
          else
            if k < 112 then
              if k < 104 then
                if k < 100 then
                  if k < 98 then
                    if k < 97 then (83146961230254523708, 55557023301960222472) else (82804504525775575207, 56066157619733602382)
                  else
                    if k < 99 then (82458930278502526448, 56573181078361319737) else (82110251499110467907, 57078074588696728021)
                else
                  if k < 102 then
                    if k < 101 then (81758481315158369651, 57580819141784530072) else (81403632970594836166, 58081395809576454505)
                  else
                    if k < 103 then (81045719825259479173, 58579785745643886030) else (80684755354379927221, 59075970185887422840)
              else
                if k < 108 then
                  if k < 106 then
                    if k < 105 then (80320753148064490981, 59569930449243334344) else (79953726910790503350, 60061647938386892663)
                  else
                    if k < 107 then (79583690460888353626, 60551104140432551390) else (79210657730021235178, 61038280627630945270)
                else
                  if k < 110 then
                    if k < 109 then (78834642762660626201, 61523159058062684547) else (78455659715557523302, 62005721176328917863)
                  else
                    if k < 111 then (78073722857209447830, 62485948814238637707) else (77688846567323245004, 62963823891492702536)
            else
              if k < 120 then
                if k < 116 then
                  if k < 114 then
                    if k < 113 then (77301045336273696081, 63439328416364549820) else (76910333764557963935, 63912444486377574379)
                  else
                    if k < 115 then (76516726562245892589, 64383154288979146506) else (76120238548426181403, 64851440102211244508)
                else
                  if k < 118 then
                    if k < 117 then (75720884650648454758, 65317284295377676408) else (75318679904361248249, 65780669329707865693)
                  else
                    if k < 119 then (74913639452345932548, 66241577759017176111) else (74505778544146596242, 66699992230363750665)
              else
                if k < 124 then
                  if k < 122 then
                    if k < 121 then (74095112535495909119, 67155895484701840063) else (73681656887736987510, 67609270357531596037)
                  else
                    if k < 123 then (73265427167241283463, 68060099779545305060) else (72846439044822519651, 68508366777270038137)
                else
                  if k < 126 then
                    if k < 125 then (72424708295146692096, 68954054473706692462) else (72000250796138162910, 69397146088965400901)
                  else
                    if k < 127 then (71573082528381865415, 69837624940897285356) else (71143219574521644155, 70275474445722530246)
      else
        if k < 192 then
          if k < 160 then
            if k < 144 then
              if k < 136 then
                if k < 132 then
                  if k < 130 then
                    if k < 129 then (70710678118654752443, 70710678118654752441) else (70275474445722530248, 71143219574521644153)
                  else
                    if k < 131 then (69837624940897285358, 71573082528381865413) else (69397146088965400903, 72000250796138162908)
                else
                  if k < 134 then
                    if k < 133 then (68954054473706692464, 72424708295146692094) else (68508366777270038139, 72846439044822519649)
                  else
                    if k < 135 then (68060099779545305062, 73265427167241283461) else (67609270357531596039, 73681656887736987508)
              else
                if k < 140 then
                  if k < 138 then
                    if k < 137 then (67155895484701840066, 74095112535495909117) else (66699992230363750668, 74505778544146596240)
                  else
                    if k < 139 then (66241577759017176114, 74913639452345932546) else (65780669329707865696, 75318679904361248247)
                else
                  if k < 142 then
                    if k < 141 then (65317284295377676411, 75720884650648454756) else (64851440102211244511, 76120238548426181401)
                  else
                    if k < 143 then (64383154288979146509, 76516726562245892587) else (63912444486377574382, 76910333764557963933)
            else
              if k < 152 then
                if k < 148 then
                  if k < 146 then
                    if k < 145 then (63439328416364549823, 77301045336273696079) else (62963823891492702539, 77688846567323245002)
                  else
                    if k < 147 then (62485948814238637710, 78073722857209447828) else (62005721176328917866, 78455659715557523300)
                else
                  if k < 150 then
                    if k < 149 then (61523159058062684550, 78834642762660626199) else (61038280627630945273, 79210657730021235176)
                  else
                    if k < 151 then (60551104140432551393, 79583690460888353624) else (60061647938386892666, 79953726910790503348)
              else
                if k < 156 then
                  if k < 154 then
                    if k < 153 then (59569930449243334347, 80320753148064490979) else (59075970185887422843, 80684755354379927219)
                  else
                    if k < 155 then (58579785745643886033, 81045719825259479171) else (58081395809576454508, 81403632970594836164)
                else
                  if k < 158 then
                    if k < 157 then (57580819141784530075, 81758481315158369649) else (57078074588696728024, 82110251499110467905)
                  else
                    if k < 159 then (56573181078361319740, 82458930278502526446) else (56066157619733602385, 82804504525775575205)
          else
            if k < 176 then
              if k < 168 then
                if k < 164 then
                  if k < 162 then
                    if k < 161 then (55557023301960222475, 83146961230254523706) else (55045797293660480298, 83486287498638005629)
                  else
                    if k < 163 then (54532498842204642232, 83822470555483804317) else (54017147272989288130, 84155497743689840959)
                else
                  if k < 166 then
                    if k < 165 then (53499761988709721067, 84485356524970707325) else (52980362468629466822, 84812034480329725127)
                  else
                    if k < 167 then (52458968267846890622, 85135519310526514225) else (51935599016558958737, 85455798836540052076)
              else
                if k < 172 then
                  if k < 170 then
                    if k < 169 then (51410274419322172660, 85772861000027206989) else (50883014254310703694, 86086693863776727933)
                  else
                    if k < 171 then (50353838372571755870, 86397285612158673790) else (49822766697278185242, 86704624551569265146)
                else
                  if k < 174 then
                    if k < 173 then (49289819222978403688, 87008699110871141863) else (48755016014843595465, 87309497841829009861)
                  else
                    if k < 175 then (48218377207912274853, 87607009419540660707) else (47679923006332213335, 87901222642863347781)
            else
              if k < 184 then
                if k < 180 then
                  if k < 178 then
                    if k < 177 then (47139673682599764856, 88192126434835502969) else (46597649576796617791, 88479709843093778008)
                  else
                    if k < 179 then (46053871095824002364, 88763962040285394774) else (45508358712634382354, 89044872324475788993)
                else
                  if k < 182 then
                    if k < 181 then (44961132965460660005, 89322430119551532032) else (44412214457042923165, 89596624975618515589)
                  else
                    if k < 183 then (43861623853852763766, 89867446569395384302) else (43309381885315196850, 90134884704602201455)
              else
                if k < 188 then
                  if k < 186 then
                    if k < 185 then (42755509343028209434, 90398929312344333157) else (42200027079979968596, 90659570451491536532)
                  else
                    if k < 187 then (41642956009763718258, 90916798309052237655) else (41084317105790394220, 91170603200542985139)
                else
                  if k < 190 then
                    if k < 189 then (40524131400498987093, 91420975570353065462) else (39962419984564682857, 91667905992104266310)
                  else
                    if k < 191 then (39399204006104810862, 91911385169005774389) else (38834504669882629165, 92151403934204194345)
        else
          if k < 224 then
            if k < 208 then
              if k < 200 then
                if k < 196 then
                  if k < 194 then
                    if k < 193 then (38268343236508977175, 92387953251128675611) else (37700741021641825675, 92621024213831134196)
                  else
                    if k < 195 then (37131719395183754344, 92850608047321556592) else (36561299780477387004, 93076696107898373193)
                else
                  if k < 198 then
                    if k < 197 then (35989503653498814880, 93299279883473888770) else (35416352542049038238, 93518350993894757763)
                  else
                    if k < 199 then (34841868024943456844, 93733901191257492319) else (34266071731199439761, 93945922360218991195)
              else
                if k < 204 then
                  if k < 202 then
                    if k < 201 then (33688985339222005071, 94154406518302077840) else (33110630575987640176, 94359345816196036148)
                  else
                    if k < 203 then (32531029216226293416, 94560732538052132572) else (31950203081601567793, 94758559101774113464)
                else
                  if k < 206 then
                    if k < 205 then (31368174039889147669, 94952818059303666718) else (30784964004153489372, 95143502096900836953)
                  else
                    if k < 207 then (30200594931922806704, 95330604035419383690) else (29615088824362382416, 95514116830577072148)
            else
              if k < 216 then
                if k < 212 then
                  if k < 210 then
                    if k < 209 then (29028467725446236767, 95694033573220886492) else (28440753721127184365, 95870347489587155536)
                  else
                    if k < 211 then (27851968938505310524, 96043051941556581118) else (27262135544994898453, 96212140426904159541)
                else
                  if k < 214 then
                    if k < 213 then (26671275747489838636, 96377606579543986667) else (26079411791527551831, 96539444169768937453)
                  else
                    if k < 215 then (25486565960451457158, 96697647104485210907) else (24892760574572016814, 96852209427441731620)
              else
                if k < 220 then
                  if k < 218 then
                    if k < 217 then (24298017990326388998, 97003125319454399258) else (23702360599436720690, 97150389098625177551)
                  else
                    if k < 219 then (23105810828067111968, 97293995220556014544) else (22508391135979283603, 97433938278557586049)
                else
                  if k < 222 then
                    if k < 221 then (21910124015686979727, 97570213003852854443) else (21311031991609137401, 97702814265775435146)
                  else
                    if k < 223 then (20711137619221854975, 97831737071962763308) else (20110463484209191160, 97956976568544053441)
          else
            if k < 240 then
              if k < 232 then
                if k < 228 then
                  if k < 226 then
                    if k < 225 then (19509032201612826789, 98078528040323044910) else (18906866414980621280, 98196386910955526405)
                  else
                    if k < 227 then (18303988795514095856, 98310548743121632716) else (17700422041214875624, 98421009238692907317)
                else
                  if k < 230 then
                    if k < 229 then (17096188876030122641, 98527764238894124475) else (16491312048996992146, 98630809724459864784)
                  else
                    if k < 231 then (15885814333386144173, 98730141815785838238) else (15279718525844342777, 98825756773074949139)
              else
                if k < 236 then
                  if k < 234 then
                    if k < 233 then (14673047445536175171, 98917650996478097344) else (14065823933284923077, 99005821026229710549)
                  else
                    if k < 235 then (13458070850712618637, 99090263542778002509) else (12849811079379317268, 99170975366909952284)
                else
                  if k < 238 then
                    if k < 237 then (12241067519921619855, 99247953459870999814) else (11631863091190476730, 99321194923479453309)
                  else
                    if k < 239 then (11022220729388305886, 99390697000235604153) else (10412163387205457917, 99456457073425545210)
            else
              if k < 248 then
                if k < 244 then
                  if k < 242 then
                    if k < 241 then (9801714032956060204, 99518472667219688623) else (9190895649713272867, 99576741446765979397)
                  else
                    if k < 243 then (8579731234443989051, 99631261218277801262) else (7968243797143012120, 99682029929116571497)
                else
                  if k < 246 then
                    if k < 245 then (7356456359966742358, 99729045667869021613) else (6744391956366405795, 99772306664419160984)
                  else
                    if k < 247 then (6132073630220857783, 99811811290014920712) else (5519524434968993986, 99847558057329475220)
              else
                if k < 252 then
                  if k < 250 then
                    if k < 249 then (4906767432741801431, 99879545620517239271) else (4293825693494082313, 99907772775264538288)
                  else
                    if k < 251 then (3680722294135883238, 99932238458834950089) else (3067480317663662599, 99952941750109316307)
                else
                  if k < 254 then
                    if k < 253 then (2454122852291228809, 99969881869620422011) else (1840672990580482099, 99983058179582342201)
                  else
                    if k < 255 then (1227153828571992614, 99992470183914454092) else (613588464915447542, 99998117528260114266)
    else
      if k < 384 then
        if k < 320 then
          if k < 288 then
            if k < 272 then
              if k < 264 then
                if k < 260 then
                  if k < 258 then
                    if k < 257 then (6, 100000000000000000000) else (-613588464915447530, 99998117528260114266)
                  else
                    if k < 259 then (-1227153828571992602, 99992470183914454093) else (-1840672990580482087, 99983058179582342202)
                else
                  if k < 262 then
                    if k < 261 then (-2454122852291228797, 99969881869620422012) else (-3067480317663662587, 99952941750109316308)
                  else
                    if k < 263 then (-3680722294135883226, 99932238458834950090) else (-4293825693494082301, 99907772775264538289)
              else
                if k < 268 then
                  if k < 266 then
                    if k < 265 then (-4906767432741801419, 99879545620517239272) else (-5519524434968993974, 99847558057329475221)
                  else
                    if k < 267 then (-6132073630220857771, 99811811290014920713) else (-6744391956366405783, 99772306664419160985)
                else
                  if k < 270 then
                    if k < 269 then (-7356456359966742346, 99729045667869021614) else (-7968243797143012108, 99682029929116571498)
                  else
                    if k < 271 then (-8579731234443989039, 99631261218277801264) else (-9190895649713272855, 99576741446765979400)
            else
              if k < 280 then
                if k < 276 then
                  if k < 274 then
                    if k < 273 then (-9801714032956060192, 99518472667219688626) else (-10412163387205457905, 99456457073425545213)
                  else
                    if k < 275 then (-11022220729388305874, 99390697000235604156) else (-11631863091190476718, 99321194923479453312)
                else
                  if k < 278 then
                    if k < 277 then (-12241067519921619843, 99247953459870999817) else (-12849811079379317256, 99170975366909952287)
                  else
                    if k < 279 then (-13458070850712618625, 99090263542778002512) else (-14065823933284923065, 99005821026229710552)
              else
                if k < 284 then
                  if k < 282 then
                    if k < 281 then (-14673047445536175159, 98917650996478097347) else (-15279718525844342765, 98825756773074949142)
                  else
                    if k < 283 then (-15885814333386144161, 98730141815785838242) else (-16491312048996992134, 98630809724459864788)
                else
                  if k < 286 then
                    if k < 285 then (-17096188876030122629, 98527764238894124479) else (-17700422041214875612, 98421009238692907321)
                  else
                    if k < 287 then (-18303988795514095844, 98310548743121632720) else (-18906866414980621268, 98196386910955526409)
          else
            if k < 304 then
              if k < 296 then
                if k < 292 then
                  if k < 290 then
                    if k < 289 then (-19509032201612826777, 98078528040323044914) else (-20110463484209191148, 97956976568544053445)
                  else
                    if k < 291 then (-20711137619221854963, 97831737071962763312) else (-21311031991609137389, 97702814265775435150)
                else
                  if k < 294 then
                    if k < 293 then (-21910124015686979715, 97570213003852854448) else (-22508391135979283591, 97433938278557586054)
                  else
                    if k < 295 then (-23105810828067111956, 97293995220556014549) else (-23702360599436720678, 97150389098625177556)
              else
                if k < 300 then
                  if k < 298 then
                    if k < 297 then (-24298017990326388986, 97003125319454399263) else (-24892760574572016802, 96852209427441731625)
                  else
                    if k < 299 then (-25486565960451457146, 96697647104485210912) else (-26079411791527551819, 96539444169768937458)
                else
                  if k < 302 then
                    if k < 301 then (-26671275747489838624, 96377606579543986672) else (-27262135544994898441, 96212140426904159546)
                  else
                    if k < 303 then (-27851968938505310512, 96043051941556581123) else (-28440753721127184353, 95870347489587155541)
            else
              if k < 312 then
                if k < 308 then
                  if k < 306 then
                    if k < 305 then (-29028467725446236755, 95694033573220886497) else (-29615088824362382404, 95514116830577072153)
                  else
                    if k < 307 then (-30200594931922806692, 95330604035419383695) else (-30784964004153489360, 95143502096900836958)
                else
                  if k < 310 then
                    if k < 309 then (-31368174039889147657, 94952818059303666723) else (-31950203081601567782, 94758559101774113469)
                  else
                    if k < 311 then (-32531029216226293405, 94560732538052132577) else (-33110630575987640165, 94359345816196036153)
              else
                if k < 316 then
                  if k < 314 then
                    if k < 313 then (-33688985339222005060, 94154406518302077845) else (-34266071731199439750, 93945922360218991200)
                  else
                    if k < 315 then (-34841868024943456833, 93733901191257492324) else (-35416352542049038227, 93518350993894757768)
                else
                  if k < 318 then
                    if k < 317 then (-35989503653498814869, 93299279883473888775) else (-36561299780477386993, 93076696107898373198)
                  else
                    if k < 319 then (-37131719395183754333, 92850608047321556597) else (-37700741021641825664, 92621024213831134201)
        else
          if k < 352 then
            if k < 336 then
              if k < 328 then
                if k < 324 then
                  if k < 322 then
                    if k < 321 then (-38268343236508977164, 92387953251128675616) else (-38834504669882629154, 92151403934204194350)
                  else
                    if k < 323 then (-39399204006104810851, 91911385169005774394) else (-39962419984564682846, 91667905992104266315)
                else
                  if k < 326 then
                    if k < 325 then (-40524131400498987082, 91420975570353065467) else (-41084317105790394210, 91170603200542985144)
                  else
                    if k < 327 then (-41642956009763718248, 90916798309052237660) else (-42200027079979968586, 90659570451491536537)
              else
                if k < 332 then
                  if k < 330 then
                    if k < 329 then (-42755509343028209424, 90398929312344333162) else (-43309381885315196840, 90134884704602201461)
                  else
                    if k < 331 then (-43861623853852763756, 89867446569395384308) else (-44412214457042923156, 89596624975618515595)
                else
                  if k < 334 then
                    if k < 333 then (-44961132965460659996, 89322430119551532038) else (-45508358712634382345, 89044872324475788999)
                  else
                    if k < 335 then (-46053871095824002355, 88763962040285394780) else (-46597649576796617782, 88479709843093778014)
            else
              if k < 344 then
                if k < 340 then
                  if k < 338 then
                    if k < 337 then (-47139673682599764847, 88192126434835502975) else (-47679923006332213326, 87901222642863347787)
                  else
                    if k < 339 then (-48218377207912274844, 87607009419540660714) else (-48755016014843595456, 87309497841829009868)
                else
                  if k < 342 then
                    if k < 341 then (-49289819222978403679, 87008699110871141870) else (-49822766697278185233, 86704624551569265153)
                  else
                    if k < 343 then (-50353838372571755861, 86397285612158673797) else (-50883014254310703685, 86086693863776727940)
              else
                if k < 348 then
                  if k < 346 then
                    if k < 345 then (-51410274419322172651, 85772861000027206996) else (-51935599016558958728, 85455798836540052083)
                  else
                    if k < 347 then (-52458968267846890613, 85135519310526514232) else (-52980362468629466813, 84812034480329725134)
                else
                  if k < 350 then
                    if k < 349 then (-53499761988709721058, 84485356524970707332) else (-54017147272989288122, 84155497743689840966)
                  else
                    if k < 351 then (-54532498842204642224, 83822470555483804324) else (-55045797293660480290, 83486287498638005636)
          else
            if k < 368 then
              if k < 360 then
                if k < 356 then
                  if k < 354 then
                    if k < 353 then (-55557023301960222467, 83146961230254523713) else (-56066157619733602377, 82804504525775575212)
                  else
                    if k < 355 then (-56573181078361319732, 82458930278502526453) else (-57078074588696728016, 82110251499110467912)
                else
                  if k < 358 then
                    if k < 357 then (-57580819141784530067, 81758481315158369656) else (-58081395809576454500, 81403632970594836171)
                  else
                    if k < 359 then (-58579785745643886025, 81045719825259479178) else (-59075970185887422835, 80684755354379927226)
              else
                if k < 364 then
                  if k < 362 then
                    if k < 361 then (-59569930449243334339, 80320753148064490986) else (-60061647938386892658, 79953726910790503355)
                  else
                    if k < 363 then (-60551104140432551385, 79583690460888353631) else (-61038280627630945265, 79210657730021235183)
                else
                  if k < 366 then
                    if k < 365 then (-61523159058062684542, 78834642762660626206) else (-62005721176328917858, 78455659715557523308)
                  else
                    if k < 367 then (-62485948814238637702, 78073722857209447836) else (-62963823891492702531, 77688846567323245010)
            else
              if k < 376 then
                if k < 372 then
                  if k < 370 then
                    if k < 369 then (-63439328416364549815, 77301045336273696087) else (-63912444486377574374, 76910333764557963941)
                  else
                    if k < 371 then (-64383154288979146501, 76516726562245892595) else (-64851440102211244503, 76120238548426181409)
                else
                  if k < 374 then
                    if k < 373 then (-65317284295377676403, 75720884650648454764) else (-65780669329707865688, 75318679904361248255)
                  else
                    if k < 375 then (-66241577759017176106, 74913639452345932554) else (-66699992230363750660, 74505778544146596248)
              else
                if k < 380 then
                  if k < 378 then
                    if k < 377 then (-67155895484701840058, 74095112535495909125) else (-67609270357531596032, 73681656887736987516)
                  else
                    if k < 379 then (-68060099779545305055, 73265427167241283469) else (-68508366777270038132, 72846439044822519657)
                else
                  if k < 382 then
                    if k < 381 then (-68954054473706692458, 72424708295146692102) else (-69397146088965400897, 72000250796138162916)
                  else
                    if k < 383 then (-69837624940897285352, 71573082528381865421) else (-70275474445722530242, 71143219574521644161)
      else
        if k < 448 then
          if k < 416 then
            if k < 400 then
              if k < 392 then
                if k < 388 then
                  if k < 386 then
                    if k < 385 then (-70710678118654752437, 70710678118654752449) else (-71143219574521644149, 70275474445722530254)
                  else
                    if k < 387 then (-71573082528381865409, 69837624940897285364) else (-72000250796138162904, 69397146088965400909)
                else
                  if k < 390 then
                    if k < 389 then (-72424708295146692090, 68954054473706692470) else (-72846439044822519645, 68508366777270038145)
                  else
                    if k < 391 then (-73265427167241283457, 68060099779545305068) else (-73681656887736987505, 67609270357531596045)
              else
                if k < 396 then
                  if k < 394 then
                    if k < 393 then (-74095112535495909114, 67155895484701840072) else (-74505778544146596237, 66699992230363750674)
                  else
                    if k < 395 then (-74913639452345932543, 66241577759017176120) else (-75318679904361248244, 65780669329707865702)
                else
                  if k < 398 then
                    if k < 397 then (-75720884650648454753, 65317284295377676417) else (-76120238548426181398, 64851440102211244517)
                  else
                    if k < 399 then (-76516726562245892584, 64383154288979146515) else (-76910333764557963930, 63912444486377574388)
            else
              if k < 408 then
                if k < 404 then
                  if k < 402 then
                    if k < 401 then (-77301045336273696076, 63439328416364549829) else (-77688846567323244999, 62963823891492702545)
                  else
                    if k < 403 then (-78073722857209447825, 62485948814238637716) else (-78455659715557523297, 62005721176328917872)
                else
                  if k < 406 then
                    if k < 405 then (-78834642762660626196, 61523159058062684556) else (-79210657730021235173, 61038280627630945279)
                  else
                    if k < 407 then (-79583690460888353621, 60551104140432551399) else (-79953726910790503345, 60061647938386892672)
              else
                if k < 412 then
                  if k < 410 then
                    if k < 409 then (-80320753148064490976, 59569930449243334353) else (-80684755354379927216, 59075970185887422849)
                  else
                    if k < 411 then (-81045719825259479168, 58579785745643886039) else (-81403632970594836161, 58081395809576454514)
                else
                  if k < 414 then
                    if k < 413 then (-81758481315158369646, 57580819141784530081) else (-82110251499110467902, 57078074588696728030)
                  else
                    if k < 415 then (-82458930278502526443, 56573181078361319746) else (-82804504525775575202, 56066157619733602391)
          else
            if k < 432 then
              if k < 424 then
                if k < 420 then
                  if k < 418 then
                    if k < 417 then (-83146961230254523703, 55557023301960222481) else (-83486287498638005626, 55045797293660480304)
                  else
                    if k < 419 then (-83822470555483804314, 54532498842204642238) else (-84155497743689840956, 54017147272989288136)
                else
                  if k < 422 then
                    if k < 421 then (-84485356524970707322, 53499761988709721073) else (-84812034480329725124, 52980362468629466828)
                  else
                    if k < 423 then (-85135519310526514222, 52458968267846890628) else (-85455798836540052073, 51935599016558958743)
              else
                if k < 428 then
                  if k < 426 then
                    if k < 425 then (-85772861000027206986, 51410274419322172666) else (-86086693863776727930, 50883014254310703700)
                  else
                    if k < 427 then (-86397285612158673787, 50353838372571755876) else (-86704624551569265143, 49822766697278185248)
                else
                  if k < 430 then
                    if k < 429 then (-87008699110871141860, 49289819222978403694) else (-87309497841829009858, 48755016014843595471)
                  else
                    if k < 431 then (-87607009419540660704, 48218377207912274859) else (-87901222642863347778, 47679923006332213342)
            else
              if k < 440 then
                if k < 436 then
                  if k < 434 then
                    if k < 433 then (-88192126434835502966, 47139673682599764863) else (-88479709843093778005, 46597649576796617798)
                  else
                    if k < 435 then (-88763962040285394771, 46053871095824002371) else (-89044872324475788990, 45508358712634382361)
                else
                  if k < 438 then
                    if k < 437 then (-89322430119551532029, 44961132965460660012) else (-89596624975618515586, 44412214457042923172)
                  else
                    if k < 439 then (-89867446569395384299, 43861623853852763773) else (-90134884704602201452, 43309381885315196857)
              else
                if k < 444 then
                  if k < 442 then
                    if k < 441 then (-90398929312344333154, 42755509343028209441) else (-90659570451491536529, 42200027079979968603)
                  else
                    if k < 443 then (-90916798309052237652, 41642956009763718265) else (-91170603200542985136, 41084317105790394227)
                else
                  if k < 446 then
                    if k < 445 then (-91420975570353065459, 40524131400498987100) else (-91667905992104266307, 39962419984564682864)
                  else
                    if k < 447 then (-91911385169005774386, 39399204006104810869) else (-92151403934204194342, 38834504669882629172)
        else
          if k < 480 then
            if k < 464 then
              if k < 456 then
                if k < 452 then
                  if k < 450 then
                    if k < 449 then (-92387953251128675608, 38268343236508977182) else (-92621024213831134193, 37700741021641825682)
                  else
                    if k < 451 then (-92850608047321556589, 37131719395183754351) else (-93076696107898373190, 36561299780477387011)
                else
                  if k < 454 then
                    if k < 453 then (-93299279883473888767, 35989503653498814887) else (-93518350993894757760, 35416352542049038245)
                  else
                    if k < 455 then (-93733901191257492316, 34841868024943456851) else (-93945922360218991192, 34266071731199439768)
              else
                if k < 460 then
                  if k < 458 then
                    if k < 457 then (-94154406518302077837, 33688985339222005078) else (-94359345816196036145, 33110630575987640183)
                  else
                    if k < 459 then (-94560732538052132569, 32531029216226293423) else (-94758559101774113461, 31950203081601567800)
                else
                  if k < 462 then
                    if k < 461 then (-94952818059303666715, 31368174039889147676) else (-95143502096900836950, 30784964004153489379)
                  else
                    if k < 463 then (-95330604035419383687, 30200594931922806711) else (-95514116830577072145, 29615088824362382423)
            else
              if k < 472 then
                if k < 468 then
                  if k < 466 then
                    if k < 465 then (-95694033573220886489, 29028467725446236774) else (-95870347489587155533, 28440753721127184372)
                  else
                    if k < 467 then (-96043051941556581116, 27851968938505310531) else (-96212140426904159539, 27262135544994898460)
                else
                  if k < 470 then
                    if k < 469 then (-96377606579543986665, 26671275747489838643) else (-96539444169768937452, 26079411791527551839)
                  else
                    if k < 471 then (-96697647104485210906, 25486565960451457166) else (-96852209427441731619, 24892760574572016822)
              else
                if k < 476 then
                  if k < 474 then
                    if k < 473 then (-97003125319454399257, 24298017990326389006) else (-97150389098625177550, 23702360599436720698)
                  else
                    if k < 475 then (-97293995220556014543, 23105810828067111976) else (-97433938278557586048, 22508391135979283611)
                else
                  if k < 478 then
                    if k < 477 then (-97570213003852854442, 21910124015686979735) else (-97702814265775435145, 21311031991609137409)
                  else
                    if k < 479 then (-97831737071962763307, 20711137619221854983) else (-97956976568544053440, 20110463484209191168)
          else
            if k < 496 then
              if k < 488 then
                if k < 484 then
                  if k < 482 then
                    if k < 481 then (-98078528040323044909, 19509032201612826797) else (-98196386910955526404, 18906866414980621288)
                  else
                    if k < 483 then (-98310548743121632715, 18303988795514095864) else (-98421009238692907316, 17700422041214875632)
                else
                  if k < 486 then
                    if k < 485 then (-98527764238894124474, 17096188876030122649) else (-98630809724459864783, 16491312048996992154)
                  else
                    if k < 487 then (-98730141815785838237, 15885814333386144181) else (-98825756773074949138, 15279718525844342785)
              else
                if k < 492 then
                  if k < 490 then
                    if k < 489 then (-98917650996478097343, 14673047445536175179) else (-99005821026229710549, 14065823933284923085)
                  else
                    if k < 491 then (-99090263542778002509, 13458070850712618645) else (-99170975366909952284, 12849811079379317276)
                else
                  if k < 494 then
                    if k < 493 then (-99247953459870999814, 12241067519921619863) else (-99321194923479453309, 11631863091190476738)
                  else
                    if k < 495 then (-99390697000235604153, 11022220729388305894) else (-99456457073425545210, 10412163387205457925)
            else
              if k < 504 then
                if k < 500 then
                  if k < 498 then
                    if k < 497 then (-99518472667219688623, 9801714032956060212) else (-99576741446765979397, 9190895649713272875)
                  else
                    if k < 499 then (-99631261218277801262, 8579731234443989059) else (-99682029929116571497, 7968243797143012128)
                else
                  if k < 502 then
                    if k < 501 then (-99729045667869021613, 7356456359966742366) else (-99772306664419160984, 6744391956366405803)
                  else
                    if k < 503 then (-99811811290014920712, 6132073630220857791) else (-99847558057329475220, 5519524434968993994)
              else
                if k < 508 then
                  if k < 506 then
                    if k < 505 then (-99879545620517239271, 4906767432741801439) else (-99907772775264538288, 4293825693494082321)
                  else
                    if k < 507 then (-99932238458834950089, 3680722294135883246) else (-99952941750109316307, 3067480317663662607)
                else
                  if k < 510 then
                    if k < 509 then (-99969881869620422011, 2454122852291228817) else (-99983058179582342201, 1840672990580482107)
                  else
                    if k < 511 then (-99992470183914454092, 1227153828571992622) else (-99998117528260114266, 613588464915447550)
  else
    if k < 768 then
      if k < 640 then
        if k < 576 then
          if k < 544 then
            if k < 528 then
              if k < 520 then
                if k < 516 then
                  if k < 514 then
                    if k < 513 then (-100000000000000000000, 14) else (-99998117528260114266, -613588464915447522)
                  else
                    if k < 515 then (-99992470183914454093, -1227153828571992594) else (-99983058179582342202, -1840672990580482079)
                else
                  if k < 518 then
                    if k < 517 then (-99969881869620422012, -2454122852291228789) else (-99952941750109316308, -3067480317663662579)
                  else
                    if k < 519 then (-99932238458834950090, -3680722294135883218) else (-99907772775264538289, -4293825693494082293)
              else
                if k < 524 then
                  if k < 522 then
                    if k < 521 then (-99879545620517239272, -4906767432741801411) else (-99847558057329475221, -5519524434968993966)
                  else
                    if k < 523 then (-99811811290014920713, -6132073630220857763) else (-99772306664419160985, -6744391956366405775)
                else
                  if k < 526 then
                    if k < 525 then (-99729045667869021614, -7356456359966742338) else (-99682029929116571498, -7968243797143012100)
                  else
                    if k < 527 then (-99631261218277801264, -8579731234443989031) else (-99576741446765979400, -9190895649713272847)
            else
              if k < 536 then
                if k < 532 then
                  if k < 530 then
                    if k < 529 then (-99518472667219688626, -9801714032956060184) else (-99456457073425545214, -10412163387205457897)
                  else
                    if k < 531 then (-99390697000235604157, -11022220729388305866) else (-99321194923479453313, -11631863091190476710)
                else
                  if k < 534 then
                    if k < 533 then (-99247953459870999818, -12241067519921619835) else (-99170975366909952288, -12849811079379317248)
                  else
                    if k < 535 then (-99090263542778002513, -13458070850712618617) else (-99005821026229710553, -14065823933284923057)
              else
                if k < 540 then
                  if k < 538 then
                    if k < 537 then (-98917650996478097348, -14673047445536175151) else (-98825756773074949143, -15279718525844342757)
                  else
                    if k < 539 then (-98730141815785838243, -15885814333386144153) else (-98630809724459864789, -16491312048996992126)
                else
                  if k < 542 then
                    if k < 541 then (-98527764238894124480, -17096188876030122621) else (-98421009238692907322, -17700422041214875604)
                  else
                    if k < 543 then (-98310548743121632721, -18303988795514095836) else (-98196386910955526410, -18906866414980621260)
          else
            if k < 560 then
              if k < 552 then
                if k < 548 then
                  if k < 546 then
                    if k < 545 then (-98078528040323044915, -19509032201612826769) else (-97956976568544053446, -20110463484209191140)
                  else
                    if k < 547 then (-97831737071962763313, -20711137619221854955) else (-97702814265775435151, -21311031991609137381)
                else
                  if k < 550 then
                    if k < 549 then (-97570213003852854449, -21910124015686979707) else (-97433938278557586055, -22508391135979283583)
                  else
                    if k < 551 then (-97293995220556014550, -23105810828067111948) else (-97150389098625177557, -23702360599436720670)
              else
                if k < 556 then
                  if k < 554 then
                    if k < 553 then (-97003125319454399264, -24298017990326388978) else (-96852209427441731626, -24892760574572016794)
                  else
                    if k < 555 then (-96697647104485210913, -25486565960451457138) else (-96539444169768937459, -26079411791527551811)
                else
                  if k < 558 then
                    if k < 557 then (-96377606579543986673, -26671275747489838616) else (-96212140426904159547, -27262135544994898433)
                  else
                    if k < 559 then (-96043051941556581124, -27851968938505310504) else (-95870347489587155542, -28440753721127184345)
            else
              if k < 568 then
                if k < 564 then
                  if k < 562 then
                    if k < 561 then (-95694033573220886498, -29028467725446236747) else (-95514116830577072154, -29615088824362382396)
                  else
                    if k < 563 then (-95330604035419383696, -30200594931922806684) else (-95143502096900836959, -30784964004153489352)
                else
                  if k < 566 then
                    if k < 565 then (-94952818059303666724, -31368174039889147649) else (-94758559101774113470, -31950203081601567774)
                  else
                    if k < 567 then (-94560732538052132578, -32531029216226293397) else (-94359345816196036155, -33110630575987640157)
              else
                if k < 572 then
                  if k < 570 then
                    if k < 569 then (-94154406518302077847, -33688985339222005052) else (-93945922360218991202, -34266071731199439742)
                  else
                    if k < 571 then (-93733901191257492326, -34841868024943456825) else (-93518350993894757770, -35416352542049038219)
                else
                  if k < 574 then
                    if k < 573 then (-93299279883473888777, -35989503653498814861) else (-93076696107898373200, -36561299780477386985)
                  else
                    if k < 575 then (-92850608047321556599, -37131719395183754325) else (-92621024213831134203, -37700741021641825656)
        else
          if k < 608 then
            if k < 592 then
              if k < 584 then
                if k < 580 then
                  if k < 578 then
                    if k < 577 then (-92387953251128675618, -38268343236508977156) else (-92151403934204194352, -38834504669882629146)
                  else
                    if k < 579 then (-91911385169005774396, -39399204006104810843) else (-91667905992104266317, -39962419984564682838)
                else
                  if k < 582 then
                    if k < 581 then (-91420975570353065469, -40524131400498987074) else (-91170603200542985146, -41084317105790394202)
                  else
                    if k < 583 then (-90916798309052237662, -41642956009763718240) else (-90659570451491536539, -42200027079979968578)
              else
                if k < 588 then
                  if k < 586 then
                    if k < 585 then (-90398929312344333164, -42755509343028209416) else (-90134884704602201463, -43309381885315196832)
                  else
                    if k < 587 then (-89867446569395384310, -43861623853852763748) else (-89596624975618515597, -44412214457042923148)
                else
                  if k < 590 then
                    if k < 589 then (-89322430119551532040, -44961132965460659988) else (-89044872324475789001, -45508358712634382337)
                  else
                    if k < 591 then (-88763962040285394782, -46053871095824002347) else (-88479709843093778016, -46597649576796617774)
            else
              if k < 600 then
                if k < 596 then
                  if k < 594 then
                    if k < 593 then (-88192126434835502977, -47139673682599764839) else (-87901222642863347789, -47679923006332213318)
                  else
                    if k < 595 then (-87607009419540660716, -48218377207912274836) else (-87309497841829009870, -48755016014843595448)
                else
                  if k < 598 then
                    if k < 597 then (-87008699110871141872, -49289819222978403671) else (-86704624551569265155, -49822766697278185225)
                  else
                    if k < 599 then (-86397285612158673799, -50353838372571755853) else (-86086693863776727942, -50883014254310703677)
              else
                if k < 604 then
                  if k < 602 then
                    if k < 601 then (-85772861000027206998, -51410274419322172643) else (-85455798836540052085, -51935599016558958720)
                  else
                    if k < 603 then (-85135519310526514234, -52458968267846890605) else (-84812034480329725136, -52980362468629466805)
                else
                  if k < 606 then
                    if k < 605 then (-84485356524970707334, -53499761988709721050) else (-84155497743689840968, -54017147272989288114)
                  else
                    if k < 607 then (-83822470555483804326, -54532498842204642216) else (-83486287498638005638, -55045797293660480282)
          else
            if k < 624 then
              if k < 616 then
                if k < 612 then
                  if k < 610 then
                    if k < 609 then (-83146961230254523716, -55557023301960222459) else (-82804504525775575215, -56066157619733602369)
                  else
                    if k < 611 then (-82458930278502526456, -56573181078361319724) else (-82110251499110467915, -57078074588696728008)
                else
                  if k < 614 then
                    if k < 613 then (-81758481315158369660, -57580819141784530059) else (-81403632970594836175, -58081395809576454492)
                  else
                    if k < 615 then (-81045719825259479182, -58579785745643886017) else (-80684755354379927230, -59075970185887422827)
              else
                if k < 620 then
                  if k < 618 then
                    if k < 617 then (-80320753148064490990, -59569930449243334331) else (-79953726910790503359, -60061647938386892650)
                  else
                    if k < 619 then (-79583690460888353635, -60551104140432551377) else (-79210657730021235187, -61038280627630945257)
                else
                  if k < 622 then
                    if k < 621 then (-78834642762660626210, -61523159058062684534) else (-78455659715557523312, -62005721176328917850)
                  else
                    if k < 623 then (-78073722857209447840, -62485948814238637694) else (-77688846567323245014, -62963823891492702523)
            else
              if k < 632 then
                if k < 628 then
                  if k < 626 then
                    if k < 625 then (-77301045336273696091, -63439328416364549807) else (-76910333764557963945, -63912444486377574366)
                  else
                    if k < 627 then (-76516726562245892599, -64383154288979146493) else (-76120238548426181413, -64851440102211244495)
                else
                  if k < 630 then
                    if k < 629 then (-75720884650648454768, -65317284295377676395) else (-75318679904361248259, -65780669329707865680)
                  else
                    if k < 631 then (-74913639452345932558, -66241577759017176098) else (-74505778544146596252, -66699992230363750652)
              else
                if k < 636 then
                  if k < 634 then
                    if k < 633 then (-74095112535495909129, -67155895484701840050) else (-73681656887736987521, -67609270357531596024)
                  else
                    if k < 635 then (-73265427167241283474, -68060099779545305047) else (-72846439044822519662, -68508366777270038124)
                else
                  if k < 638 then
                    if k < 637 then (-72424708295146692107, -68954054473706692450) else (-72000250796138162921, -69397146088965400889)
                  else
                    if k < 639 then (-71573082528381865426, -69837624940897285344) else (-71143219574521644166, -70275474445722530234)
      else
        if k < 704 then
          if k < 672 then
            if k < 656 then
              if k < 648 then
                if k < 644 then
                  if k < 642 then
                    if k < 641 then (-70710678118654752454, -70710678118654752429) else (-70275474445722530259, -71143219574521644141)
                  else
                    if k < 643 then (-69837624940897285369, -71573082528381865401) else (-69397146088965400914, -72000250796138162896)
                else
                  if k < 646 then
                    if k < 645 then (-68954054473706692475, -72424708295146692083) else (-68508366777270038150, -72846439044822519638)
                  else
                    if k < 647 then (-68060099779545305073, -73265427167241283450) else (-67609270357531596050, -73681656887736987498)
              else
                if k < 652 then
                  if k < 650 then
                    if k < 649 then (-67155895484701840077, -74095112535495909107) else (-66699992230363750680, -74505778544146596230)
                  else
                    if k < 651 then (-66241577759017176126, -74913639452345932536) else (-65780669329707865708, -75318679904361248238)
                else
                  if k < 654 then
                    if k < 653 then (-65317284295377676423, -75720884650648454747) else (-64851440102211244523, -76120238548426181393)
                  else
                    if k < 655 then (-64383154288979146521, -76516726562245892579) else (-63912444486377574394, -76910333764557963925)
            else
              if k < 664 then
                if k < 660 then
                  if k < 658 then
                    if k < 657 then (-63439328416364549835, -77301045336273696072) else (-62963823891492702551, -77688846567323244995)
                  else
                    if k < 659 then (-62485948814238637722, -78073722857209447821) else (-62005721176328917878, -78455659715557523293)
                else
                  if k < 662 then
                    if k < 661 then (-61523159058062684562, -78834642762660626192) else (-61038280627630945285, -79210657730021235169)
                  else
                    if k < 663 then (-60551104140432551405, -79583690460888353617) else (-60061647938386892678, -79953726910790503341)
              else
                if k < 668 then
                  if k < 666 then
                    if k < 665 then (-59569930449243334359, -80320753148064490972) else (-59075970185887422855, -80684755354379927212)
                  else
                    if k < 667 then (-58579785745643886045, -81045719825259479164) else (-58081395809576454520, -81403632970594836157)
                else
                  if k < 670 then
                    if k < 669 then (-57580819141784530087, -81758481315158369642) else (-57078074588696728036, -82110251499110467898)
                  else
                    if k < 671 then (-56573181078361319752, -82458930278502526440) else (-56066157619733602397, -82804504525775575199)
          else
            if k < 688 then
              if k < 680 then
                if k < 676 then
                  if k < 674 then
                    if k < 673 then (-55557023301960222487, -83146961230254523700) else (-55045797293660480310, -83486287498638005623)
                  else
                    if k < 675 then (-54532498842204642244, -83822470555483804311) else (-54017147272989288142, -84155497743689840953)
                else
                  if k < 678 then
                    if k < 677 then (-53499761988709721079, -84485356524970707319) else (-52980362468629466834, -84812034480329725121)
                  else
                    if k < 679 then (-52458968267846890634, -85135519310526514219) else (-51935599016558958749, -85455798836540052070)
              else
                if k < 684 then
                  if k < 682 then
                    if k < 681 then (-51410274419322172672, -85772861000027206984) else (-50883014254310703706, -86086693863776727928)
                  else
                    if k < 683 then (-50353838372571755882, -86397285612158673785) else (-49822766697278185254, -86704624551569265141)
                else
                  if k < 686 then
                    if k < 685 then (-49289819222978403700, -87008699110871141858) else (-48755016014843595477, -87309497841829009856)
                  else
                    if k < 687 then (-48218377207912274865, -87607009419540660702) else (-47679923006332213348, -87901222642863347776)
            else
              if k < 696 then
                if k < 692 then
                  if k < 690 then
                    if k < 689 then (-47139673682599764869, -88192126434835502964) else (-46597649576796617804, -88479709843093778003)
                  else
                    if k < 691 then (-46053871095824002377, -88763962040285394769) else (-45508358712634382367, -89044872324475788988)
                else
                  if k < 694 then
                    if k < 693 then (-44961132965460660018, -89322430119551532027) else (-44412214457042923178, -89596624975618515584)
                  else
                    if k < 695 then (-43861623853852763779, -89867446569395384297) else (-43309381885315196863, -90134884704602201450)
              else
                if k < 700 then
                  if k < 698 then
                    if k < 697 then (-42755509343028209447, -90398929312344333152) else (-42200027079979968609, -90659570451491536527)
                  else
                    if k < 699 then (-41642956009763718271, -90916798309052237650) else (-41084317105790394233, -91170603200542985134)
                else
                  if k < 702 then
                    if k < 701 then (-40524131400498987106, -91420975570353065457) else (-39962419984564682870, -91667905992104266305)
                  else
                    if k < 703 then (-39399204006104810875, -91911385169005774384) else (-38834504669882629178, -92151403934204194340)
        else
          if k < 736 then
            if k < 720 then
              if k < 712 then
                if k < 708 then
                  if k < 706 then
                    if k < 705 then (-38268343236508977188, -92387953251128675606) else (-37700741021641825688, -92621024213831134191)
                  else
                    if k < 707 then (-37131719395183754357, -92850608047321556587) else (-36561299780477387017, -93076696107898373188)
                else
                  if k < 710 then
                    if k < 709 then (-35989503653498814893, -93299279883473888765) else (-35416352542049038251, -93518350993894757758)
                  else
                    if k < 711 then (-34841868024943456857, -93733901191257492314) else (-34266071731199439774, -93945922360218991190)
              else
                if k < 716 then
                  if k < 714 then
                    if k < 713 then (-33688985339222005084, -94154406518302077835) else (-33110630575987640189, -94359345816196036143)
                  else
                    if k < 715 then (-32531029216226293429, -94560732538052132567) else (-31950203081601567806, -94758559101774113459)
                else
                  if k < 718 then
                    if k < 717 then (-31368174039889147682, -94952818059303666713) else (-30784964004153489385, -95143502096900836948)
                  else
                    if k < 719 then (-30200594931922806717, -95330604035419383685) else (-29615088824362382429, -95514116830577072143)
            else
              if k < 728 then
                if k < 724 then
                  if k < 722 then
                    if k < 721 then (-29028467725446236780, -95694033573220886487) else (-28440753721127184378, -95870347489587155531)
                  else
                    if k < 723 then (-27851968938505310537, -96043051941556581114) else (-27262135544994898466, -96212140426904159537)
                else
                  if k < 726 then
                    if k < 725 then (-26671275747489838649, -96377606579543986663) else (-26079411791527551845, -96539444169768937450)
                  else
                    if k < 727 then (-25486565960451457172, -96697647104485210904) else (-24892760574572016828, -96852209427441731617)
              else
                if k < 732 then
                  if k < 730 then
                    if k < 729 then (-24298017990326389012, -97003125319454399255) else (-23702360599436720704, -97150389098625177548)
                  else
                    if k < 731 then (-23105810828067111982, -97293995220556014541) else (-22508391135979283617, -97433938278557586046)
                else
                  if k < 734 then
                    if k < 733 then (-21910124015686979741, -97570213003852854440) else (-21311031991609137415, -97702814265775435143)
                  else
                    if k < 735 then (-20711137619221854989, -97831737071962763305) else (-20110463484209191174, -97956976568544053438)
          else
            if k < 752 then
              if k < 744 then
                if k < 740 then
                  if k < 738 then
                    if k < 737 then (-19509032201612826803, -98078528040323044907) else (-18906866414980621294, -98196386910955526402)
                  else
                    if k < 739 then (-18303988795514095870, -98310548743121632713) else (-17700422041214875638, -98421009238692907314)
                else
                  if k < 742 then
                    if k < 741 then (-17096188876030122655, -98527764238894124472) else (-16491312048996992160, -98630809724459864781)
                  else
                    if k < 743 then (-15885814333386144187, -98730141815785838235) else (-15279718525844342791, -98825756773074949136)
              else
                if k < 748 then
                  if k < 746 then
                    if k < 745 then (-14673047445536175185, -98917650996478097341) else (-14065823933284923091, -99005821026229710547)
                  else
                    if k < 747 then (-13458070850712618651, -99090263542778002507) else (-12849811079379317282, -99170975366909952282)
                else
                  if k < 750 then
                    if k < 749 then (-12241067519921619869, -99247953459870999812) else (-11631863091190476744, -99321194923479453307)
                  else
                    if k < 751 then (-11022220729388305900, -99390697000235604151) else (-10412163387205457931, -99456457073425545208)
            else
              if k < 760 then
                if k < 756 then
                  if k < 754 then
                    if k < 753 then (-9801714032956060218, -99518472667219688621) else (-9190895649713272881, -99576741446765979395)
                  else
                    if k < 755 then (-8579731234443989065, -99631261218277801260) else (-7968243797143012134, -99682029929116571495)
                else
                  if k < 758 then
                    if k < 757 then (-7356456359966742372, -99729045667869021611) else (-6744391956366405809, -99772306664419160982)
                  else
                    if k < 759 then (-6132073630220857797, -99811811290014920710) else (-5519524434968994000, -99847558057329475218)
              else
                if k < 764 then
                  if k < 762 then
                    if k < 761 then (-4906767432741801445, -99879545620517239269) else (-4293825693494082327, -99907772775264538287)
                  else
                    if k < 763 then (-3680722294135883252, -99932238458834950088) else (-3067480317663662613, -99952941750109316306)
                else
                  if k < 766 then
                    if k < 765 then (-2454122852291228823, -99969881869620422010) else (-1840672990580482113, -99983058179582342200)
                  else
                    if k < 767 then (-1227153828571992628, -99992470183914454091) else (-613588464915447556, -99998117528260114265)
    else
      if k < 896 then
        if k < 832 then
          if k < 800 then
            if k < 784 then
              if k < 776 then
                if k < 772 then
                  if k < 770 then
                    if k < 769 then (-20, -99999999999999999999) else (613588464915447516, -99998117528260114265)
                  else
                    if k < 771 then (1227153828571992588, -99992470183914454092) else (1840672990580482073, -99983058179582342202)
                else
                  if k < 774 then
                    if k < 773 then (2454122852291228783, -99969881869620422012) else (3067480317663662573, -99952941750109316309)
                  else
                    if k < 775 then (3680722294135883212, -99932238458834950091) else (4293825693494082287, -99907772775264538290)
              else
                if k < 780 then
                  if k < 778 then
                    if k < 777 then (4906767432741801405, -99879545620517239273) else (5519524434968993960, -99847558057329475223)
                  else
                    if k < 779 then (6132073630220857757, -99811811290014920715) else (6744391956366405769, -99772306664419160987)
                else
                  if k < 782 then
                    if k < 781 then (7356456359966742332, -99729045667869021616) else (7968243797143012094, -99682029929116571500)
                  else
                    if k < 783 then (8579731234443989025, -99631261218277801266) else (9190895649713272841, -99576741446765979402)
            else
              if k < 792 then
                if k < 788 then
                  if k < 786 then
                    if k < 785 then (9801714032956060178, -99518472667219688628) else (10412163387205457891, -99456457073425545216)
                  else
                    if k < 787 then (11022220729388305860, -99390697000235604159) else (11631863091190476704, -99321194923479453315)
                else
                  if k < 790 then
                    if k < 789 then (12241067519921619829, -99247953459870999820) else (12849811079379317242, -99170975366909952290)
                  else
                    if k < 791 then (13458070850712618611, -99090263542778002515) else (14065823933284923051, -99005821026229710555)
              else
                if k < 796 then
                  if k < 794 then
                    if k < 793 then (14673047445536175145, -98917650996478097350) else (15279718525844342751, -98825756773074949145)
                  else
                    if k < 795 then (15885814333386144147, -98730141815785838245) else (16491312048996992120, -98630809724459864791)
                else
                  if k < 798 then
                    if k < 797 then (17096188876030122615, -98527764238894124482) else (17700422041214875598, -98421009238692907324)
                  else
                    if k < 799 then (18303988795514095830, -98310548743121632723) else (18906866414980621254, -98196386910955526412)
          else
            if k < 816 then
              if k < 808 then
                if k < 804 then
                  if k < 802 then
                    if k < 801 then (19509032201612826763, -98078528040323044917) else (20110463484209191134, -97956976568544053448)
                  else
                    if k < 803 then (20711137619221854949, -97831737071962763315) else (21311031991609137375, -97702814265775435153)
                else
                  if k < 806 then
                    if k < 805 then (21910124015686979701, -97570213003852854451) else (22508391135979283577, -97433938278557586057)
                  else
                    if k < 807 then (23105810828067111942, -97293995220556014552) else (23702360599436720664, -97150389098625177559)
              else
                if k < 812 then
                  if k < 810 then
                    if k < 809 then (24298017990326388972, -97003125319454399266) else (24892760574572016788, -96852209427441731628)
                  else
                    if k < 811 then (25486565960451457132, -96697647104485210915) else (26079411791527551805, -96539444169768937462)
                else
                  if k < 814 then
                    if k < 813 then (26671275747489838610, -96377606579543986676) else (27262135544994898427, -96212140426904159550)
                  else
                    if k < 815 then (27851968938505310498, -96043051941556581127) else (28440753721127184339, -95870347489587155545)
            else
              if k < 824 then
                if k < 820 then
                  if k < 818 then
                    if k < 817 then (29028467725446236741, -95694033573220886501) else (29615088824362382390, -95514116830577072157)
                  else
                    if k < 819 then (30200594931922806678, -95330604035419383699) else (30784964004153489346, -95143502096900836962)
                else
                  if k < 822 then
                    if k < 821 then (31368174039889147643, -94952818059303666727) else (31950203081601567768, -94758559101774113473)
                  else
                    if k < 823 then (32531029216226293391, -94560732538052132581) else (33110630575987640151, -94359345816196036158)
              else
                if k < 828 then
                  if k < 826 then
                    if k < 825 then (33688985339222005046, -94154406518302077850) else (34266071731199439736, -93945922360218991205)
                  else
                    if k < 827 then (34841868024943456819, -93733901191257492329) else (35416352542049038213, -93518350993894757773)
                else
                  if k < 830 then
                    if k < 829 then (35989503653498814855, -93299279883473888780) else (36561299780477386979, -93076696107898373203)
                  else
                    if k < 831 then (37131719395183754319, -92850608047321556602) else (37700741021641825651, -92621024213831134206)
        else
          if k < 864 then
            if k < 848 then
              if k < 840 then
                if k < 836 then
                  if k < 834 then
                    if k < 833 then (38268343236508977151, -92387953251128675621) else (38834504669882629141, -92151403934204194355)
                  else
                    if k < 835 then (39399204006104810838, -91911385169005774399) else (39962419984564682833, -91667905992104266320)
                else
                  if k < 838 then
                    if k < 837 then (40524131400498987069, -91420975570353065472) else (41084317105790394197, -91170603200542985149)
                  else
                    if k < 839 then (41642956009763718235, -90916798309052237665) else (42200027079979968573, -90659570451491536542)
              else
                if k < 844 then
                  if k < 842 then
                    if k < 841 then (42755509343028209411, -90398929312344333167) else (43309381885315196827, -90134884704602201466)
                  else
                    if k < 843 then (43861623853852763743, -89867446569395384313) else (44412214457042923143, -89596624975618515600)
                else
                  if k < 846 then
                    if k < 845 then (44961132965460659983, -89322430119551532043) else (45508358712634382332, -89044872324475789004)
                  else
                    if k < 847 then (46053871095824002342, -88763962040285394785) else (46597649576796617769, -88479709843093778020)
            else
              if k < 856 then
                if k < 852 then
                  if k < 850 then
                    if k < 849 then (47139673682599764834, -88192126434835502981) else (47679923006332213313, -87901222642863347793)
                  else
                    if k < 851 then (48218377207912274831, -87607009419540660720) else (48755016014843595443, -87309497841829009874)
                else
                  if k < 854 then
                    if k < 853 then (49289819222978403666, -87008699110871141876) else (49822766697278185220, -86704624551569265159)
                  else
                    if k < 855 then (50353838372571755848, -86397285612158673803) else (50883014254310703672, -86086693863776727946)
              else
                if k < 860 then
                  if k < 858 then
                    if k < 857 then (51410274419322172638, -85772861000027207002) else (51935599016558958715, -85455798836540052089)
                  else
                    if k < 859 then (52458968267846890600, -85135519310526514238) else (52980362468629466800, -84812034480329725140)
                else
                  if k < 862 then
                    if k < 861 then (53499761988709721045, -84485356524970707338) else (54017147272989288109, -84155497743689840973)
                  else
                    if k < 863 then (54532498842204642211, -83822470555483804331) else (55045797293660480277, -83486287498638005643)
          else
            if k < 880 then
              if k < 872 then
                if k < 868 then
                  if k < 866 then
                    if k < 865 then (55557023301960222454, -83146961230254523721) else (56066157619733602364, -82804504525775575220)
                  else
                    if k < 867 then (56573181078361319719, -82458930278502526461) else (57078074588696728003, -82110251499110467920)
                else
                  if k < 870 then
                    if k < 869 then (57580819141784530054, -81758481315158369665) else (58081395809576454487, -81403632970594836180)
                  else
                    if k < 871 then (58579785745643886012, -81045719825259479187) else (59075970185887422822, -80684755354379927235)
              else
                if k < 876 then
                  if k < 874 then
                    if k < 873 then (59569930449243334326, -80320753148064490995) else (60061647938386892645, -79953726910790503364)
                  else
                    if k < 875 then (60551104140432551372, -79583690460888353640) else (61038280627630945252, -79210657730021235192)
                else
                  if k < 878 then
                    if k < 877 then (61523159058062684529, -78834642762660626215) else (62005721176328917845, -78455659715557523317)
                  else
                    if k < 879 then (62485948814238637689, -78073722857209447845) else (62963823891492702518, -77688846567323245019)
            else
              if k < 888 then
                if k < 884 then
                  if k < 882 then
                    if k < 881 then (63439328416364549802, -77301045336273696096) else (63912444486377574361, -76910333764557963950)
                  else
                    if k < 883 then (64383154288979146488, -76516726562245892604) else (64851440102211244490, -76120238548426181418)
                else
                  if k < 886 then
                    if k < 885 then (65317284295377676390, -75720884650648454773) else (65780669329707865675, -75318679904361248264)
                  else
                    if k < 887 then (66241577759017176093, -74913639452345932563) else (66699992230363750647, -74505778544146596257)
              else
                if k < 892 then
                  if k < 890 then
                    if k < 889 then (67155895484701840045, -74095112535495909134) else (67609270357531596019, -73681656887736987526)
                  else
                    if k < 891 then (68060099779545305043, -73265427167241283479) else (68508366777270038120, -72846439044822519667)
                else
                  if k < 894 then
                    if k < 893 then (68954054473706692446, -72424708295146692112) else (69397146088965400885, -72000250796138162926)
                  else
                    if k < 895 then (69837624940897285340, -71573082528381865431) else (70275474445722530230, -71143219574521644171)
      else
        if k < 960 then
          if k < 928 then
            if k < 912 then
              if k < 904 then
                if k < 900 then
                  if k < 898 then
                    if k < 897 then (70710678118654752425, -70710678118654752459) else (71143219574521644137, -70275474445722530264)
                  else
                    if k < 899 then (71573082528381865397, -69837624940897285374) else (72000250796138162892, -69397146088965400919)
                else
                  if k < 902 then
                    if k < 901 then (72424708295146692079, -68954054473706692480) else (72846439044822519634, -68508366777270038155)
                  else
                    if k < 903 then (73265427167241283446, -68060099779545305078) else (73681656887736987494, -67609270357531596055)
              else
                if k < 908 then
                  if k < 906 then
                    if k < 905 then (74095112535495909103, -67155895484701840082) else (74505778544146596226, -66699992230363750685)
                  else
                    if k < 907 then (74913639452345932532, -66241577759017176131) else (75318679904361248234, -65780669329707865713)
                else
                  if k < 910 then
                    if k < 909 then (75720884650648454743, -65317284295377676428) else (76120238548426181389, -64851440102211244528)
                  else
                    if k < 911 then (76516726562245892575, -64383154288979146526) else (76910333764557963921, -63912444486377574399)
            else
              if k < 920 then
                if k < 916 then
                  if k < 914 then
                    if k < 913 then (77301045336273696068, -63439328416364549840) else (77688846567323244991, -62963823891492702556)
                  else
                    if k < 915 then (78073722857209447817, -62485948814238637727) else (78455659715557523289, -62005721176328917883)
                else
                  if k < 918 then
                    if k < 917 then (78834642762660626188, -61523159058062684567) else (79210657730021235165, -61038280627630945290)
                  else
                    if k < 919 then (79583690460888353613, -60551104140432551411) else (79953726910790503337, -60061647938386892684)
              else
                if k < 924 then
                  if k < 922 then
                    if k < 921 then (80320753148064490968, -59569930449243334365) else (80684755354379927208, -59075970185887422861)
                  else
                    if k < 923 then (81045719825259479160, -58579785745643886051) else (81403632970594836153, -58081395809576454526)
                else
                  if k < 926 then
                    if k < 925 then (81758481315158369638, -57580819141784530093) else (82110251499110467894, -57078074588696728042)
                  else
                    if k < 927 then (82458930278502526436, -56573181078361319758) else (82804504525775575195, -56066157619733602403)
          else
            if k < 944 then
              if k < 936 then
                if k < 932 then
                  if k < 930 then
                    if k < 929 then (83146961230254523696, -55557023301960222493) else (83486287498638005619, -55045797293660480317)
                  else
                    if k < 931 then (83822470555483804307, -54532498842204642251) else (84155497743689840949, -54017147272989288149)
                else
                  if k < 934 then
                    if k < 933 then (84485356524970707315, -53499761988709721086) else (84812034480329725117, -52980362468629466841)
                  else
                    if k < 935 then (85135519310526514215, -52458968267846890641) else (85455798836540052066, -51935599016558958756)
              else
                if k < 940 then
                  if k < 938 then
                    if k < 937 then (85772861000027206980, -51410274419322172679) else (86086693863776727924, -50883014254310703713)
                  else
                    if k < 939 then (86397285612158673781, -50353838372571755889) else (86704624551569265137, -49822766697278185261)
                else
                  if k < 942 then
                    if k < 941 then (87008699110871141854, -49289819222978403707) else (87309497841829009853, -48755016014843595484)
                  else
                    if k < 943 then (87607009419540660699, -48218377207912274872) else (87901222642863347773, -47679923006332213355)
            else
              if k < 952 then
                if k < 948 then
                  if k < 946 then
                    if k < 945 then (88192126434835502961, -47139673682599764876) else (88479709843093778000, -46597649576796617811)
                  else
                    if k < 947 then (88763962040285394766, -46053871095824002384) else (89044872324475788985, -45508358712634382374)
                else
                  if k < 950 then
                    if k < 949 then (89322430119551532024, -44961132965460660025) else (89596624975618515581, -44412214457042923185)
                  else
                    if k < 951 then (89867446569395384294, -43861623853852763786) else (90134884704602201447, -43309381885315196870)
              else
                if k < 956 then
                  if k < 954 then
                    if k < 953 then (90398929312344333149, -42755509343028209454) else (90659570451491536524, -42200027079979968616)
                  else
                    if k < 955 then (90916798309052237647, -41642956009763718278) else (91170603200542985131, -41084317105790394240)
                else
                  if k < 958 then
                    if k < 957 then (91420975570353065454, -40524131400498987113) else (91667905992104266302, -39962419984564682877)
                  else
                    if k < 959 then (91911385169005774381, -39399204006104810882) else (92151403934204194337, -38834504669882629185)
        else
          if k < 992 then
            if k < 976 then
              if k < 968 then
                if k < 964 then
                  if k < 962 then
                    if k < 961 then (92387953251128675603, -38268343236508977195) else (92621024213831134188, -37700741021641825695)
                  else
                    if k < 963 then (92850608047321556584, -37131719395183754364) else (93076696107898373185, -36561299780477387024)
                else
                  if k < 966 then
                    if k < 965 then (93299279883473888762, -35989503653498814900) else (93518350993894757755, -35416352542049038258)
                  else
                    if k < 967 then (93733901191257492311, -34841868024943456864) else (93945922360218991187, -34266071731199439781)
              else
                if k < 972 then
                  if k < 970 then
                    if k < 969 then (94154406518302077832, -33688985339222005091) else (94359345816196036140, -33110630575987640196)
                  else
                    if k < 971 then (94560732538052132564, -32531029216226293436) else (94758559101774113456, -31950203081601567813)
                else
                  if k < 974 then
                    if k < 973 then (94952818059303666710, -31368174039889147689) else (95143502096900836945, -30784964004153489392)
                  else
                    if k < 975 then (95330604035419383682, -30200594931922806724) else (95514116830577072140, -29615088824362382436)
            else
              if k < 984 then
                if k < 980 then
                  if k < 978 then
                    if k < 977 then (95694033573220886484, -29028467725446236787) else (95870347489587155528, -28440753721127184385)
                  else
                    if k < 979 then (96043051941556581111, -27851968938505310544) else (96212140426904159534, -27262135544994898473)
                else
                  if k < 982 then
                    if k < 981 then (96377606579543986660, -26671275747489838656) else (96539444169768937447, -26079411791527551852)
                  else
                    if k < 983 then (96697647104485210901, -25486565960451457179) else (96852209427441731615, -24892760574572016835)
              else
                if k < 988 then
                  if k < 986 then
                    if k < 985 then (97003125319454399253, -24298017990326389019) else (97150389098625177546, -23702360599436720711)
                  else
                    if k < 987 then (97293995220556014539, -23105810828067111989) else (97433938278557586044, -22508391135979283624)
                else
                  if k < 990 then
                    if k < 989 then (97570213003852854438, -21910124015686979748) else (97702814265775435141, -21311031991609137422)
                  else
                    if k < 991 then (97831737071962763303, -20711137619221854996) else (97956976568544053436, -20110463484209191181)
          else
            if k < 1008 then
              if k < 1000 then
                if k < 996 then
                  if k < 994 then
                    if k < 993 then (98078528040323044905, -19509032201612826810) else (98196386910955526400, -18906866414980621301)
                  else
                    if k < 995 then (98310548743121632711, -18303988795514095877) else (98421009238692907313, -17700422041214875645)
                else
                  if k < 998 then
                    if k < 997 then (98527764238894124471, -17096188876030122662) else (98630809724459864780, -16491312048996992167)
                  else
                    if k < 999 then (98730141815785838234, -15885814333386144194) else (98825756773074949135, -15279718525844342798)
              else
                if k < 1004 then
                  if k < 1002 then
                    if k < 1001 then (98917650996478097340, -14673047445536175192) else (99005821026229710546, -14065823933284923098)
                  else
                    if k < 1003 then (99090263542778002506, -13458070850712618658) else (99170975366909952281, -12849811079379317289)
                else
                  if k < 1006 then
                    if k < 1005 then (99247953459870999811, -12241067519921619876) else (99321194923479453306, -11631863091190476751)
                  else
                    if k < 1007 then (99390697000235604150, -11022220729388305907) else (99456457073425545207, -10412163387205457938)
            else
              if k < 1016 then
                if k < 1012 then
                  if k < 1010 then
                    if k < 1009 then (99518472667219688620, -9801714032956060225) else (99576741446765979394, -9190895649713272888)
                  else
                    if k < 1011 then (99631261218277801259, -8579731234443989072) else (99682029929116571494, -7968243797143012141)
                else
                  if k < 1014 then
                    if k < 1013 then (99729045667869021610, -7356456359966742379) else (99772306664419160981, -6744391956366405816)
                  else
                    if k < 1015 then (99811811290014920709, -6132073630220857804) else (99847558057329475217, -5519524434968994007)
              else
                if k < 1020 then
                  if k < 1018 then
                    if k < 1017 then (99879545620517239268, -4906767432741801452) else (99907772775264538286, -4293825693494082334)
                  else
                    if k < 1019 then (99932238458834950087, -3680722294135883259) else (99952941750109316306, -3067480317663662620)
                else
                  if k < 1022 then
                    if k < 1021 then (99969881869620422010, -2454122852291228830) else (99983058179582342200, -1840672990580482120)
                  else
                    if k < 1023 then (99992470183914454091, -1227153828571992635) else (99998117528260114265, -613588464915447563)


private def stepRe : ℤ := 999981175282601142656990409486520139535215
private def stepIm : ℤ := 6135884649154475359644837270759013212024

private noncomputable def stepValue : ℂ :=
  ⟨(stepRe : ℝ) / (scale : ℝ), (stepIm : ℝ) / (scale : ℝ)⟩

private noncomputable def theta : ℝ := (P : ℝ) / (1024 * (F : ℝ))

private def stepBox : Rectangle := smallImagExp (rat P (1024 * F))

private theorem stepBox_has : stepBox.Has (Complex.exp (Complex.I * (theta : ℂ))) := by
  apply smallImagExp_has
  · simpa only [theta, Int.cast_mul, Int.cast_ofNat] using
      rat_has P (1024 * F) (by norm_num [F])
  · norm_num [theta, P, F]

set_option maxRecDepth 4000 in
private theorem stepBox_bounds :
    stepRe - 5000000 ≤ stepBox.re.lo ∧ stepBox.re.hi ≤ stepRe + 5000000 ∧
    stepIm - 5000000 ≤ stepBox.im.lo ∧ stepBox.im.hi ≤ stepIm + 5000000 := by
  decide +kernel

private theorem scaled_close {b : Bounds} {x : ℝ} (a : ℤ)
    (hx : b.Has x) (hlo : a - 5000000 ≤ b.lo) (hhi : b.hi ≤ a + 5000000) :
    |(a : ℝ) / (scale : ℝ) - x| ≤ 5e-36 := by
  have hlo' : (a : ℝ) - 5000000 ≤ (b.lo : ℝ) := by exact_mod_cast hlo
  have hhi' : (b.hi : ℝ) ≤ (a : ℝ) + 5000000 := by exact_mod_cast hhi
  dsimp [Bounds.Has] at hx
  norm_num [scale] at hx ⊢
  rw [abs_le]
  constructor <;> linarith

private theorem stepValue_ok :
    ‖stepValue - Complex.exp (Complex.I * (theta : ℂ))‖ ≤ 1e-35 := by
  have hb := stepBox_bounds
  have hr := scaled_close stepRe stepBox_has.1 hb.1 hb.2.1
  have hi := scaled_close stepIm stepBox_has.2 hb.2.2.1 hb.2.2.2
  have hn := Complex.norm_le_abs_re_add_abs_im
    (stepValue - Complex.exp (Complex.I * (theta : ℂ)))
  simp only [Complex.sub_re, Complex.sub_im, stepValue] at hn
  dsimp only [stepValue]
  linarith

private def edgeOK (k : ℕ) : Bool :=
  let a := rot k
  let b := rot (k + 1)
  decide (k < 1023 →
    |a.1| + |a.2| ≤ 2 * F ∧
    2 * |b.1 * scale - (a.1 * stepRe - a.2 * stepIm)| ≤ scale ∧
    2 * |b.2 * scale - (a.1 * stepIm + a.2 * stepRe)| ≤ scale)

set_option maxRecDepth 4000 in
private theorem edgeBlock0 : ∀ j : Fin 32, edgeOK (32 * 0 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock1 : ∀ j : Fin 32, edgeOK (32 * 1 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock2 : ∀ j : Fin 32, edgeOK (32 * 2 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock3 : ∀ j : Fin 32, edgeOK (32 * 3 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock4 : ∀ j : Fin 32, edgeOK (32 * 4 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock5 : ∀ j : Fin 32, edgeOK (32 * 5 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock6 : ∀ j : Fin 32, edgeOK (32 * 6 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock7 : ∀ j : Fin 32, edgeOK (32 * 7 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock8 : ∀ j : Fin 32, edgeOK (32 * 8 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock9 : ∀ j : Fin 32, edgeOK (32 * 9 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock10 : ∀ j : Fin 32, edgeOK (32 * 10 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock11 : ∀ j : Fin 32, edgeOK (32 * 11 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock12 : ∀ j : Fin 32, edgeOK (32 * 12 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock13 : ∀ j : Fin 32, edgeOK (32 * 13 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock14 : ∀ j : Fin 32, edgeOK (32 * 14 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock15 : ∀ j : Fin 32, edgeOK (32 * 15 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock16 : ∀ j : Fin 32, edgeOK (32 * 16 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock17 : ∀ j : Fin 32, edgeOK (32 * 17 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock18 : ∀ j : Fin 32, edgeOK (32 * 18 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock19 : ∀ j : Fin 32, edgeOK (32 * 19 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock20 : ∀ j : Fin 32, edgeOK (32 * 20 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock21 : ∀ j : Fin 32, edgeOK (32 * 21 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock22 : ∀ j : Fin 32, edgeOK (32 * 22 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock23 : ∀ j : Fin 32, edgeOK (32 * 23 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock24 : ∀ j : Fin 32, edgeOK (32 * 24 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock25 : ∀ j : Fin 32, edgeOK (32 * 25 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock26 : ∀ j : Fin 32, edgeOK (32 * 26 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock27 : ∀ j : Fin 32, edgeOK (32 * 27 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock28 : ∀ j : Fin 32, edgeOK (32 * 28 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock29 : ∀ j : Fin 32, edgeOK (32 * 29 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock30 : ∀ j : Fin 32, edgeOK (32 * 30 + j.val) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem edgeBlock31 : ∀ j : Fin 32, edgeOK (32 * 31 + j.val) = true := by
  decide +kernel

private theorem edgeOK_block (b j : Fin 32) : edgeOK (32 * b.val + j.val) = true := by
  fin_cases b
  · exact edgeBlock0 j
  · exact edgeBlock1 j
  · exact edgeBlock2 j
  · exact edgeBlock3 j
  · exact edgeBlock4 j
  · exact edgeBlock5 j
  · exact edgeBlock6 j
  · exact edgeBlock7 j
  · exact edgeBlock8 j
  · exact edgeBlock9 j
  · exact edgeBlock10 j
  · exact edgeBlock11 j
  · exact edgeBlock12 j
  · exact edgeBlock13 j
  · exact edgeBlock14 j
  · exact edgeBlock15 j
  · exact edgeBlock16 j
  · exact edgeBlock17 j
  · exact edgeBlock18 j
  · exact edgeBlock19 j
  · exact edgeBlock20 j
  · exact edgeBlock21 j
  · exact edgeBlock22 j
  · exact edgeBlock23 j
  · exact edgeBlock24 j
  · exact edgeBlock25 j
  · exact edgeBlock26 j
  · exact edgeBlock27 j
  · exact edgeBlock28 j
  · exact edgeBlock29 j
  · exact edgeBlock30 j
  · exact edgeBlock31 j

private theorem edgeOK_true (k : ℕ) (hk : k < 1024) : edgeOK k = true := by
  have hb : k / 32 < 32 := by omega
  have hj : k % 32 < 32 := Nat.mod_lt _ (by decide)
  have h := edgeOK_block ⟨k / 32, hb⟩ ⟨k % 32, hj⟩
  have he : 32 * (k / 32) + k % 32 = k := by omega
  simpa only [he] using h

private theorem edge_numbers (k : ℕ) (hk : k < 1023) :
    |(rot k).1| + |(rot k).2| ≤ 2 * F ∧
    2 * |(rot (k + 1)).1 * scale - ((rot k).1 * stepRe - (rot k).2 * stepIm)| ≤ scale ∧
    2 * |(rot (k + 1)).2 * scale - ((rot k).1 * stepIm + (rot k).2 * stepRe)| ≤ scale := by
  have h := edgeOK_true k (by omega)
  simp only [edgeOK, decide_eq_true_eq] at h
  exact h hk

private theorem norm_value_le_two (a : ℤ × ℤ) (ha : |a.1| + |a.2| ≤ 2 * F) :
    ‖value a‖ ≤ 2 := by
  have hr : |(a.1 : ℝ)| + |(a.2 : ℝ)| ≤ 2 * (F : ℝ) := by exact_mod_cast ha
  have hn := Complex.norm_le_abs_re_add_abs_im (value a)
  simp only [value, abs_div] at hn
  norm_num [value, F] at hr hn ⊢
  linarith

private theorem round_coord_bound (a : ℤ) (ha : 2 * |a| ≤ scale) :
    |(a : ℝ) / ((F : ℝ) * (scale : ℝ))| ≤ 1 / (2 * (F : ℝ)) := by
  have hr : 2 * |(a : ℝ)| ≤ (scale : ℝ) := by exact_mod_cast ha
  rw [abs_div]
  norm_num [F, scale] at hr ⊢
  linarith

private theorem round_error (a b : ℤ × ℤ)
    (hre : 2 * |b.1 * scale - (a.1 * stepRe - a.2 * stepIm)| ≤ scale)
    (him : 2 * |b.2 * scale - (a.1 * stepIm + a.2 * stepRe)| ≤ scale) :
    ‖value b - value a * stepValue‖ ≤ 3 / (4 * (F : ℝ)) := by
  have hr := round_coord_bound _ hre
  have hi := round_coord_bound _ him
  have er : (value b - value a * stepValue).re =
      ((b.1 * scale - (a.1 * stepRe - a.2 * stepIm) : ℤ) : ℝ) /
        ((F : ℝ) * (scale : ℝ)) := by
    simp only [value, stepValue, Complex.sub_re, Complex.mul_re]
    push_cast
    field_simp [show (F : ℝ) ≠ 0 by norm_num [F],
      show (scale : ℝ) ≠ 0 by norm_num [scale]]
  have ei : (value b - value a * stepValue).im =
      ((b.2 * scale - (a.1 * stepIm + a.2 * stepRe) : ℤ) : ℝ) /
        ((F : ℝ) * (scale : ℝ)) := by
    simp only [value, stepValue, Complex.sub_im, Complex.mul_im]
    push_cast
    field_simp [show (F : ℝ) ≠ 0 by norm_num [F],
      show (scale : ℝ) ≠ 0 by norm_num [scale]]
  rw [← er] at hr
  rw [← ei] at hi
  have hr2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num [F] :
    (0 : ℝ) ≤ 1 / (2 * (F : ℝ)))).mpr hr
  have hi2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num [F] :
    (0 : ℝ) ≤ 1 / (2 * (F : ℝ)))).mpr hi
  rw [sq_abs] at hr2 hi2
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num [F])).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  norm_num [F] at hr2 hi2 ⊢
  nlinarith

private theorem step_error (k : ℕ) (hk : k < 1023) :
    ‖value (rot (k + 1)) - value (rot k) * Complex.exp (Complex.I * (theta : ℂ))‖ ≤
      9 / (10 * (F : ℝ)) := by
  have h := edge_numbers k hk
  have hr := round_error (rot k) (rot (k + 1)) h.2.1 h.2.2
  have hn := norm_value_le_two (rot k) h.1
  calc
    _ = ‖(value (rot (k + 1)) - value (rot k) * stepValue) +
        value (rot k) * (stepValue - Complex.exp (Complex.I * (theta : ℂ)))‖ := by
      congr 1
      ring
    _ ≤ ‖value (rot (k + 1)) - value (rot k) * stepValue‖ +
        ‖value (rot k) * (stepValue - Complex.exp (Complex.I * (theta : ℂ)))‖ :=
      norm_add_le _ _
    _ ≤ 3 / (4 * (F : ℝ)) + 2 * 1e-35 := by
      rw [norm_mul]
      exact add_le_add hr (mul_le_mul hn stepValue_ok (norm_nonneg _) (by norm_num))
    _ ≤ _ := by norm_num [F]

private noncomputable def exactRot (k : ℕ) : ℂ :=
  Complex.exp (Complex.I * (((k : ℝ) * (P : ℝ) / (1024 * (F : ℝ)) : ℝ) : ℂ))

private theorem exactRot_succ (k : ℕ) : exactRot (k + 1) =
    exactRot k * Complex.exp (Complex.I * (theta : ℂ)) := by
  rw [exactRot, exactRot, ← Complex.exp_add]
  congr 1
  dsimp [theta]
  push_cast
  ring

private theorem rot_error (k : ℕ) : k < 1024 →
    ‖value (rot k) - exactRot k‖ ≤ (k : ℝ) * (9 / (10 * (F : ℝ))) := by
  induction k with
  | zero =>
    intro _
    have h : rot 0 = (F, 0) := by decide +kernel
    have hv : value (F, 0) = (1 : ℂ) := by
      apply Complex.ext <;> norm_num [value, F]
    rw [h, hv]
    simp [exactRot]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hstep := step_error k (by omega)
    rw [exactRot_succ]
    calc
      _ = ‖(value (rot (k + 1)) - value (rot k) * Complex.exp (Complex.I * (theta : ℂ))) +
          (value (rot k) - exactRot k) * Complex.exp (Complex.I * (theta : ℂ))‖ := by
        congr 1
        ring
      _ ≤ ‖value (rot (k + 1)) - value (rot k) * Complex.exp (Complex.I * (theta : ℂ))‖ +
          ‖(value (rot k) - exactRot k) * Complex.exp (Complex.I * (theta : ℂ))‖ :=
        norm_add_le _ _
      _ ≤ 9 / (10 * (F : ℝ)) + (k : ℝ) * (9 / (10 * (F : ℝ))) := by
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
        exact add_le_add hstep hprev
      _ = _ := by push_cast; ring

theorem rot_ok (k : ℕ) (hk : k < 1024) :
    ‖value (rot k) - Complex.exp (Complex.I *
      (((k : ℝ) * (P : ℝ) / (1024 * (F : ℝ)) : ℝ) : ℂ))‖ ≤ 1e-17 := by
  have h := rot_error k hk
  have hkR : (k : ℝ) < 1024 := by exact_mod_cast hk
  change ‖value (rot k) - exactRot k‖ ≤ _
  norm_num [F] at h
  linarith

end G6Fast

end

section

open Complex Finset

namespace G6Fast

def residual (r : ℤ) : ℤ × ℤ :=
  let r2 := r * r
  (F + r2 * (r2 - 12 * F ^ 2) / (24 * F ^ 3),
    r + (r * r2) * (r2 - 20 * F ^ 2) / (120 * F ^ 4))

def mulPoint (a b : ℤ × ℤ) : ℤ × ℤ :=
  let re := a.1 * b.1
  let im := a.2 * b.2
  ((re - im) / F, ((a.1 + a.2) * (b.1 + b.2) - re - im) / F)

def cis (a : ℤ) : ℤ × ℤ :=
  let b := a % P
  let k := b * 1024 / P
  let r := b - k * P / 1024
  mulPoint (rot k.toNat) (residual r)

lemma F_pos : (0 : ℤ) < F := by norm_num [F]

lemma P_pos : (0 : ℤ) < P := by norm_num [P]

lemma div_round (n d : ℤ) (hd : 0 < d) :
    |((n / d : ℤ) : ℝ) - (n : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have he : ((n / d : ℤ) : ℝ) * (d : ℝ) + ((n % d : ℤ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.ediv_mul_add_emod n d
  have hlo : (0 : ℝ) ≤ ((n % d : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg n hd.ne'
  have hhi : ((n % d : ℤ) : ℝ) < (d : ℝ) := by
    exact_mod_cast Int.emod_lt_of_pos n hd
  have hq0 : ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
    apply (le_div_iff₀ hdR).2
    linarith
  have hq1 : (n : ℝ) / (d : ℝ) < ((n / d : ℤ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hdR).2
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma div_round_scaled (n d : ℤ) (hd : 0 < d) :
    |((n / d : ℤ) : ℝ) / (F : ℝ) - (n : ℝ) / (d : ℝ) / (F : ℝ)| ≤
      (1e-20 : ℝ) := by
  rw [← sub_div, abs_div, abs_of_pos (by norm_num [F] : (0 : ℝ) < (F : ℝ))]
  have h := div_le_div_of_nonneg_right (div_round n d hd)
    (by norm_num [F] : (0 : ℝ) ≤ (F : ℝ))
  norm_num [F] at h ⊢
  exact h

noncomputable def expi (x : ℝ) : ℂ := Complex.exp (I * (x : ℂ))

noncomputable def polynomial (x : ℝ) : ℂ :=
  ⟨1 - x ^ 2 / 2 + x ^ 4 / 24, x - x ^ 3 / 6 + x ^ 5 / 120⟩

lemma polynomial_ok (x : ℝ) (hx : |x| ≤ (62e-4 : ℝ)) :
    ‖polynomial x - Complex.exp (I * (x : ℂ))‖ ≤ (1e-16 : ℝ) := by
  have hn : ‖I * (x : ℂ)‖ = |x| := by simp [norm_mul]
  have h := Complex.exp_bound (x := I * (x : ℂ))
    (by rw [hn]; linarith : ‖I * (x : ℂ)‖ ≤ 1) (n := 6) (by norm_num)
  have he : (∑ m ∈ Finset.range 6, (I * (x : ℂ)) ^ m / (m.factorial : ℂ)) =
      polynomial x := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
    apply Complex.ext <;> simp [polynomial, mul_re, mul_im, pow_succ] <;> ring
  rw [he, norm_sub_rev, hn] at h
  have hp : |x| ^ 6 ≤ (62e-4 : ℝ) ^ 6 := pow_le_pow_left₀ (abs_nonneg x) hx 6
  norm_num at h hp
  nlinarith

lemma residual_round (r : ℤ) :
    ‖value (residual r) - polynomial ((r : ℝ) / (F : ℝ))‖ ≤ (2e-20 : ℝ) := by
  have hc := div_round_scaled (r * r * (r * r - 12 * F ^ 2)) (24 * F ^ 3)
    (by norm_num [F])
  have hs := div_round_scaled ((r * (r * r)) * (r * r - 20 * F ^ 2)) (120 * F ^ 4)
    (by norm_num [F])
  have hc' : |(value (residual r) - polynomial ((r : ℝ) / (F : ℝ))).re| ≤
      (1e-20 : ℝ) := by
    convert hc using 1 <;>
      simp only [value, residual, polynomial, sub_re, Int.cast_add, Int.cast_mul,
        Int.cast_sub, Int.cast_pow, Int.cast_ofNat] <;> norm_num [F] <;> ring
  have hs' : |(value (residual r) - polynomial ((r : ℝ) / (F : ℝ))).im| ≤
      (1e-20 : ℝ) := by
    convert hs using 1 <;>
      simp only [value, residual, polynomial, sub_im, Int.cast_add, Int.cast_mul,
        Int.cast_sub, Int.cast_pow, Int.cast_ofNat] <;> norm_num [F] <;> ring
  have hn := Complex.norm_le_abs_re_add_abs_im
    (value (residual r) - polynomial ((r : ℝ) / (F : ℝ)))
  linarith

lemma residual_ok (r : ℤ) (hr : |(r : ℝ) / (F : ℝ)| ≤ (62e-4 : ℝ)) :
    ‖value (residual r) - expi ((r : ℝ) / (F : ℝ))‖ ≤ (11e-17 : ℝ) := by
  have hp : ‖polynomial ((r : ℝ) / (F : ℝ)) - expi ((r : ℝ) / (F : ℝ))‖ ≤
      (1e-16 : ℝ) := polynomial_ok _ hr
  have ht := norm_sub_le_norm_sub_add_norm_sub (value (residual r))
    (polynomial ((r : ℝ) / (F : ℝ))) (expi ((r : ℝ) / (F : ℝ)))
  linarith [residual_round r]

lemma mulPoint_round (a b : ℤ × ℤ) :
    ‖value (mulPoint a b) - value a * value b‖ ≤ (2e-20 : ℝ) := by
  have hc := div_round_scaled (a.1 * b.1 - a.2 * b.2) F F_pos
  have hs := div_round_scaled ((a.1 + a.2) * (b.1 + b.2) - a.1 * b.1 - a.2 * b.2) F F_pos
  have hc' : |(value (mulPoint a b) - value a * value b).re| ≤ (1e-20 : ℝ) := by
    convert hc using 1 <;>
      simp only [value, mulPoint, sub_re, mul_re, Int.cast_mul, Int.cast_sub] <;> ring
  have hs' : |(value (mulPoint a b) - value a * value b).im| ≤ (1e-20 : ℝ) := by
    convert hs using 1 <;>
      simp only [value, mulPoint, sub_im, mul_im, Int.cast_mul, Int.cast_add, Int.cast_sub] <;> ring
  have hn := Complex.norm_le_abs_re_add_abs_im (value (mulPoint a b) - value a * value b)
  linarith

lemma unit_exp_lipschitz (x y : ℝ) :
    ‖Complex.exp (I * (x : ℂ)) - Complex.exp (I * (y : ℂ))‖ ≤ |x - y| := by
  have he : Complex.exp (I * (x : ℂ)) - Complex.exp (I * (y : ℂ)) =
      Complex.exp (I * (y : ℂ)) * (Complex.exp (I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 1
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa only [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

lemma reduction (a : ℤ) :
    let b := a % P
    let k := b * 1024 / P
    let r := b - k * P / 1024
    0 ≤ k ∧ k < 1024 ∧
      |(r : ℝ) / (F : ℝ)| ≤ (62e-4 : ℝ) ∧
      |(k : ℝ) * (P : ℝ) / (1024 * (F : ℝ)) + (r : ℝ) / (F : ℝ) -
        (b : ℝ) / (F : ℝ)| ≤ (1e-20 : ℝ) := by
  dsimp only
  let b := a % P
  let k := b * 1024 / P
  let q := k * P / 1024
  have hb0 : 0 ≤ b := Int.emod_nonneg a P_pos.ne'
  have hb1 : b < P := Int.emod_lt_of_pos a P_pos
  have hk0 : 0 ≤ k := Int.ediv_nonneg (by positivity) P_pos.le
  have hm0 : 0 ≤ b * 1024 % P := Int.emod_nonneg _ P_pos.ne'
  have hm1 : b * 1024 % P < P := Int.emod_lt_of_pos _ P_pos
  have he : k * P + b * 1024 % P = b * 1024 := Int.ediv_mul_add_emod _ _
  have hk1 : k < 1024 := by
    have hp := P_pos
    nlinarith
  have ht0 : 0 ≤ k * P % 1024 := Int.emod_nonneg _ (by norm_num)
  have ht1 : k * P % 1024 < 1024 := Int.emod_lt_of_pos _ (by norm_num)
  have hq : q * 1024 + k * P % 1024 = k * P := Int.ediv_mul_add_emod _ _
  have hr0 : 0 ≤ b - q := by nlinarith
  have hr1 : (b - q) * 1024 < P + 1024 := by nlinarith
  have hr0R : (0 : ℝ) ≤ ((b - q : ℤ) : ℝ) := by exact_mod_cast hr0
  have hr1R : ((b - q : ℤ) : ℝ) * 1024 < (P : ℝ) + 1024 := by exact_mod_cast hr1
  have hr : |(((b - q : ℤ) : ℝ)) / (F : ℝ)| ≤ (62e-4 : ℝ) := by
    rw [abs_of_nonneg (div_nonneg hr0R (by norm_num [F]))]
    apply (div_le_iff₀ (by norm_num [F])).2
    norm_num [P, F] at hr1R ⊢
    linarith
  have hd := div_round_scaled (k * P) 1024 (by norm_num)
  have hd' : |(k : ℝ) * (P : ℝ) / (1024 * (F : ℝ)) +
      (((b - q : ℤ) : ℝ)) / (F : ℝ) - (b : ℝ) / (F : ℝ)| ≤ (1e-20 : ℝ) := by
    rw [← abs_neg] at hd
    convert hd using 1 <;> push_cast <;> dsimp [q] <;> ring
  exact ⟨hk0, hk1, hr, hd'⟩

lemma expi_periodic (x : ℝ) (n : ℤ) : expi (x + (n : ℝ) * (2 * Real.pi)) = expi x := by
  unfold expi
  have he : I * ((x + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      I * (x : ℂ) + (n : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma period_error (a : ℤ) (ha : a.natAbs ≤ 9000 * 10 ^ 20) :
    ‖expi (((a % P : ℤ) : ℝ) / (F : ℝ)) - expi ((a : ℝ) / (F : ℝ))‖ ≤ (2e-17 : ℝ) := by
  let q := a / P
  have haZ : |a| ≤ 9000 * F := by
    rw [← Int.natCast_natAbs]
    change (a.natAbs : ℤ) ≤ 9000 * 10 ^ 20
    exact_mod_cast ha
  have ha0 := (abs_le.mp haZ).1
  have ha1 := (abs_le.mp haZ).2
  have hb0 := Int.emod_nonneg a P_pos.ne'
  have hb1 := Int.emod_lt_of_pos a P_pos
  have he : q * P + a % P = a := Int.ediv_mul_add_emod _ _
  have hq0 : -1500 ≤ q := by norm_num [P, F] at he ha0 hb1; omega
  have hq1 : q ≤ 1500 := by norm_num [P, F] at he ha1; omega
  have hqR : |(q : ℝ)| ≤ 1500 := by exact_mod_cast abs_le.mpr ⟨hq0, hq1⟩
  have hp : |(P : ℝ) / (F : ℝ) - 2 * Real.pi| ≤ (1e-20 : ℝ) := by
    rw [abs_le]
    norm_num [P, F]
    constructor <;> linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
  have heR : (q : ℝ) * (P : ℝ) + ((a % P : ℤ) : ℝ) = (a : ℝ) := by exact_mod_cast he
  have hphase : |((a : ℝ) / (F : ℝ)) -
      ((((a % P : ℤ) : ℝ) / (F : ℝ)) + (q : ℝ) * (2 * Real.pi))| ≤
      (2e-17 : ℝ) := by
    have heq : ((a : ℝ) / (F : ℝ)) -
        ((((a % P : ℤ) : ℝ) / (F : ℝ)) + (q : ℝ) * (2 * Real.pi)) =
        (q : ℝ) * ((P : ℝ) / (F : ℝ) - 2 * Real.pi) := by
      rw [← heR]
      ring
    rw [heq, abs_mul]
    have hm := mul_le_mul hqR hp (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1500)
    linarith
  have hh : ‖expi ((a : ℝ) / (F : ℝ)) -
      expi ((((a % P : ℤ) : ℝ) / (F : ℝ)) + (q : ℝ) * (2 * Real.pi))‖ ≤
      |(a : ℝ) / (F : ℝ) - ((((a % P : ℤ) : ℝ) / (F : ℝ)) + (q : ℝ) * (2 * Real.pi))| :=
    unit_exp_lipschitz _ _
  rw [expi_periodic, norm_sub_rev] at hh
  exact hh.trans hphase

lemma mulPoint_ok (A B : ℤ × ℤ) (u v w y : ℝ)
    (hA : ‖value A - expi u‖ ≤ (1e-17 : ℝ))
    (hB : ‖value B - expi v‖ ≤ (11e-17 : ℝ))
    (hangle : ‖expi (u + v) - expi w‖ ≤ (1e-20 : ℝ))
    (hperiod : ‖expi w - expi y‖ ≤ (2e-17 : ℝ)) :
    ‖value (mulPoint A B) - expi y‖ ≤ (4e-16 : ℝ) := by
  have hu : ‖expi u‖ = 1 := Complex.norm_exp_I_mul_ofReal u
  have hv : ‖expi v‖ = 1 := Complex.norm_exp_I_mul_ofReal v
  have hnorm : ‖value A‖ ≤ (2 : ℝ) := by
    have hh := norm_le_norm_add_norm_sub (expi u) (value A)
    rw [norm_sub_rev, hu] at hh
    linarith
  have hmul : ‖value A * value B - expi u * expi v‖ ≤ (23e-17 : ℝ) := by
    have he : value A * value B - expi u * expi v =
        value A * (value B - expi v) + (value A - expi u) * expi v := by ring
    rw [he]
    have hh := norm_add_le (value A * (value B - expi v)) ((value A - expi u) * expi v)
    rw [norm_mul, norm_mul, hv, mul_one] at hh
    have hm := mul_le_mul hnorm hB (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hexp : expi u * expi v = expi (u + v) := by
    unfold expi
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp] at hmul
  have hround := mulPoint_round A B
  have h1 := norm_sub_le_norm_sub_add_norm_sub (value (mulPoint A B))
    (value A * value B) (expi (u + v))
  have h2 := norm_sub_le_norm_sub_add_norm_sub (value (mulPoint A B))
    (expi (u + v)) (expi w)
  have h3 := norm_sub_le_norm_sub_add_norm_sub (value (mulPoint A B)) (expi w) (expi y)
  linarith

lemma cis_ok_of_rot_ok
    (hrot : ∀ k : ℕ, k < 1024 →
      ‖value (rot k) - expi ((k : ℝ) * (P : ℝ) / (1024 * (F : ℝ)))‖ ≤ (1e-17 : ℝ))
    (a : ℤ) (ha : a.natAbs ≤ 9000 * 10 ^ 20) :
    ‖value (cis a) - expi ((a : ℝ) / (F : ℝ))‖ ≤ (4e-16 : ℝ) := by
  let b := a % P
  let k := b * 1024 / P
  let r := b - k * P / 1024
  let u : ℝ := (k : ℝ) * (P : ℝ) / (1024 * (F : ℝ))
  let v : ℝ := (r : ℝ) / (F : ℝ)
  obtain ⟨hk0, hk1, hr, hd⟩ := reduction a
  change 0 ≤ k at hk0
  change k < 1024 at hk1
  have hkn : k.toNat < 1024 := by omega
  have hkcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
  have hrot' := hrot k.toNat hkn
  have hu : (k.toNat : ℝ) * (P : ℝ) / (1024 * (F : ℝ)) = u := by rw [hkcast]
  rw [hu] at hrot'
  have hangle : ‖expi (u + v) - expi ((b : ℝ) / (F : ℝ))‖ ≤ (1e-20 : ℝ) :=
    (unit_exp_lipschitz (u + v) ((b : ℝ) / (F : ℝ))).trans hd
  exact mulPoint_ok (rot k.toNat) (residual r) u v ((b : ℝ) / (F : ℝ))
    ((a : ℝ) / (F : ℝ)) hrot' (residual_ok r hr) hangle (period_error a ha)

theorem cis_ok (a : ℤ) (ha : a.natAbs ≤ 9000 * 10 ^ 20) :
    ‖value (cis a) - Complex.exp (Complex.I * (((a : ℝ) / (F : ℝ) : ℝ) : ℂ))‖ ≤ (4e-16 : ℝ) :=
  cis_ok_of_rot_ok rot_ok a ha

end G6Fast

end

section

open Complex Metric Set Filter
open scoped Topology

namespace G6ZeroBall

noncomputable def eta (s : ℂ) : ℂ :=
  (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s

noncomputable def center (t : ℝ) : ℂ := 1 / 2 + t * I

lemma closedBall_small_subset {c : ℂ} :
    closedBall c (1e-8 : ℝ) ⊆ closedBall c (1 / 4 : ℝ) :=
  closedBall_subset_closedBall (by norm_num)

lemma linear_error {f : ℂ → ℂ} {c z : ℂ}
    (ha : AnalyticOnNhd ℂ f (closedBall c (1 / 4 : ℝ)))
    (hb : ∀ w ∈ closedBall c (1 / 4 : ℝ), ‖f w‖ ≤ 30000)
    (hz : z ∈ closedBall c (1e-8 : ℝ)) :
    ‖f z - f c - (z - c) * deriv f c‖ ≤ (15e-11 : ℝ) := by
  have hsub {w : ℂ} (hw : w ∈ closedBall c (1e-8 : ℝ)) :
      closedBall w (1 / 5 : ℝ) ⊆ closedBall c (1 / 4 : ℝ) := by
    intro v hv
    have hdist := dist_triangle v w c
    rw [mem_closedBall] at hw hv ⊢
    linarith
  have hsecond (w : ℂ) (hw : w ∈ closedBall c (1e-8 : ℝ)) :
      ‖deriv (deriv f) w‖ ≤ (1500000 : ℝ) := by
    have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (f := f) 2 (by norm_num : (0 : ℝ) < 1 / 5)
      (ha.differentiableOn.diffContOnCl_ball (hsub hw))
      (fun v hv => hb v (hsub hw (sphere_subset_closedBall hv)))
    norm_num [iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial] at hh
    exact hh
  have hderiv (w : ℂ) (hw : w ∈ closedBall c (1e-8 : ℝ)) :
      ‖deriv f w - deriv f c‖ ≤ (1500000 : ℝ) * 1e-8 := by
    have hh := (convex_closedBall c (1e-8 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun v hv => (ha.deriv v (closedBall_small_subset hv)).differentiableAt)
      hsecond (mem_closedBall_self (by norm_num)) hw
    exact hh.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hw) (by norm_num))
  let g : ℂ → ℂ := fun w => f w - f c - (w - c) * deriv f c
  have hg (w : ℂ) (hw : w ∈ closedBall c (1e-8 : ℝ)) :
      HasDerivAt g (deriv f w - deriv f c) w := by
    have hf : HasDerivAt f (deriv f w) w :=
      (ha w (closedBall_small_subset hw)).differentiableAt.hasDerivAt
    have hl : HasDerivAt (fun y : ℂ => (y - c) * deriv f c) (deriv f c) w := by
      convert! (((hasDerivAt_id w).sub_const c).smul_const (deriv f c)) using 1 <;>
        simp [smul_eq_mul]
    exact (hf.sub_const (f c)).sub hl
  have hh := (convex_closedBall c (1e-8 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hg w hw).hasDerivWithinAt) hderiv
    (mem_closedBall_self (by norm_num)) hz
  have hdist := mem_closedBall_iff_norm.mp hz
  dsimp [g] at hh
  simp only [sub_self, zero_mul, sub_zero] at hh
  nlinarith

lemma zero_of_two_samples {f : ℂ → ℂ} {c : ℂ}
    (ha : AnalyticOnNhd ℂ f (closedBall c (1 / 4 : ℝ)))
    (hb : ∀ w ∈ closedBall c (1 / 4 : ℝ), ‖f w‖ ≤ 30000)
    (hsmall : ‖f c‖ ≤ (1e-11 : ℝ))
    (hlarge : (1e-9 : ℝ) ≤ ‖f (c + (1e-8 : ℂ) * I)‖) :
    ∃ z ∈ closedBall c (1e-8 : ℝ), f z = 0 := by
  have hs : c + (1e-8 : ℂ) * I ∈ closedBall c (1e-8 : ℝ) := by
    rw [mem_closedBall_iff_norm]
    norm_num
  have herr := linear_error ha hb hs
  have hnorm : ‖(c + (1e-8 : ℂ) * I - c) * deriv f c‖ =
      (1e-8 : ℝ) * ‖deriv f c‖ := by
    rw [norm_mul]
    norm_num
  have htri := norm_add_le (f c) ((c + (1e-8 : ℂ) * I - c) * deriv f c)
  have hlinear : (84e-11 : ℝ) ≤ (1e-8 : ℝ) * ‖deriv f c‖ := by
    have hh := norm_le_norm_add_norm_sub
      (f c + (c + (1e-8 : ℂ) * I - c) * deriv f c) (f (c + (1e-8 : ℂ) * I))
    have he : f (c + (1e-8 : ℂ) * I) -
        (f c + (c + (1e-8 : ℂ) * I - c) * deriv f c) =
        f (c + (1e-8 : ℂ) * I) - f c -
          (c + (1e-8 : ℂ) * I - c) * deriv f c := by ring
    rw [norm_sub_rev (f c + (c + (1e-8 : ℂ) * I - c) * deriv f c), he] at hh
    linarith
  have hfreq : ∃ᶠ z in 𝓝 c, f z ≠ f c := by
    by_contra h
    have he : f =ᶠ[𝓝 c] fun _ => f c := by
      filter_upwards [not_frequently.mp h] with z hz
      exact not_not.mp hz
    have hd := he.deriv_eq
    simp only [deriv_const] at hd
    rw [hd, norm_zero, mul_zero] at hlinear
    norm_num at hlinear
  have hboundary (z : ℂ) (hz : z ∈ sphere c (1e-8 : ℝ)) :
      (6e-10 : ℝ) ≤ ‖f z - f c‖ := by
    have he := linear_error ha hb (sphere_subset_closedBall hz)
    have hn : ‖(z - c) * deriv f c‖ = (1e-8 : ℝ) * ‖deriv f c‖ := by
      rw [norm_mul, mem_sphere_iff_norm.mp hz]
    have hh := norm_le_norm_add_norm_sub (f z - f c) ((z - c) * deriv f c)
    rw [hn] at hh
    linarith
  have hi := (ha.differentiableOn.diffContOnCl_ball closedBall_small_subset).ball_subset_image_closedBall
    (by norm_num : (0 : ℝ) < 1e-8) hboundary hfreq
  have hzero : (0 : ℂ) ∈ ball (f c) ((6e-10 : ℝ) / 2) := by
    rw [mem_ball_iff_norm]
    simpa only [zero_sub, norm_neg] using (show ‖f c‖ < (6e-10 : ℝ) / 2 by linarith)
  exact hi hzero

lemma center_re (t : ℝ) : (center t).re = 1 / 2 := by simp [center]
lemma center_im (t : ℝ) : (center t).im = t := by simp [center]

lemma rectangle {t : ℝ} {s : ℂ} (ht0 : 10 ≤ t) (ht1 : t ≤ 1600)
    (hs : s ∈ closedBall (center t) (1 / 4 : ℝ)) :
    1 / 4 ≤ s.re ∧ s.re ≤ 3 / 4 ∧ 9 ≤ s.im ∧ s.im ≤ 1601 := by
  have hn := mem_closedBall_iff_norm.mp hs
  have hr := (abs_re_le_norm (s - center t)).trans hn
  have hi := (abs_im_le_norm (s - center t)).trans hn
  rw [sub_re, center_re] at hr
  rw [sub_im, center_im] at hi
  rcases abs_le.mp hr with ⟨hr0, hr1⟩
  rcases abs_le.mp hi with ⟨hi0, hi1⟩
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

lemma denominator_differentiable :
    Differentiable ℂ (fun s : ℂ => 1 - 2 * (2 : ℂ) ^ (-s)) := by
  exact (differentiable_const (1 : ℂ)).sub
    ((differentiable_const (2 : ℂ)).mul
      (differentiable_id.neg.const_cpow (Or.inl (by norm_num))))

lemma eta_analytic {t : ℝ} (ht0 : 10 ≤ t) (ht1 : t ≤ 1600) :
    AnalyticOnNhd ℂ eta (closedBall (center t) (1 / 4 : ℝ)) := by
  intro s hs
  have hr := rectangle ht0 ht1 hs
  have hs1 : s ≠ 1 := by
    intro he
    have hh := congrArg Complex.im he
    simp at hh
    linarith [hr.2.2.1]
  exact (denominator_differentiable.analyticAt s).mul (analyticOn_riemannZeta s hs1)

lemma eta_bound {t : ℝ} (ht0 : 10 ≤ t) (ht1 : t ≤ 1600) :
    ∀ s ∈ closedBall (center t) (1 / 4 : ℝ), ‖eta s‖ ≤ 30000 := by
  intro s hs
  have hr := rectangle ht0 ht1 hs
  have hs1 : s ≠ 1 := by
    intro he
    have hh := congrArg Complex.im he
    simp at hh
    linarith [hr.2.2.1]
  have hnorm : ‖s‖ ≤ (1602 : ℝ) := by
    have hh := norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith [hr.1]), abs_of_nonneg (by linarith [hr.2.2.1])] at hh
    linarith [hr.2.1, hr.2.2.2]
  have hinv : ‖1 / (s - 1)‖ ≤ (1 : ℝ) := by
    have hh := abs_im_le_norm (s - 1)
    simp only [sub_im, one_im, sub_zero] at hh
    rw [abs_of_nonneg (by linarith [hr.2.2.1])] at hh
    have hh1 : 1 ≤ ‖s - 1‖ := by linarith [hr.2.2.1]
    simpa only [norm_div, norm_one, div_one] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hh1)
  have hz := norm_riemannZeta_le s (mem_zetaAbelContinuationDomain_of_re hs1
    (by change (1 / 10 : ℝ) < s.re; linarith [hr.1]))
  have hdiv : ‖s‖ / s.re ≤ (6408 : ℝ) := by
    apply (div_le_iff₀ (by linarith [hr.1])).2
    nlinarith [hr.1]
  have hzeta : ‖riemannZeta s‖ ≤ (10000 : ℝ) := by linarith
  have hp : ‖(2 : ℂ) ^ (-s)‖ ≤ (1 : ℝ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [hr.1])
  have hden : ‖1 - 2 * (2 : ℂ) ^ (-s)‖ ≤ (3 : ℝ) := by
    have hh := norm_sub_le (1 : ℂ) (2 * (2 : ℂ) ^ (-s))
    norm_num only [norm_one, norm_mul, Complex.norm_ofNat] at hh
    linarith
  rw [eta, norm_mul]
  exact (mul_le_mul hden hzeta (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

lemma denominator_ne_zero {s : ℂ} (hs : s.re < 1) :
    1 - 2 * (2 : ℂ) ^ (-s) ≠ 0 := by
  intro he
  have heq : 2 * (2 : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp he).symm
  have hn := congrArg norm heq
  simp only [norm_mul, Complex.norm_ofNat, norm_one] at hn
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2), neg_re] at hn
  have hp : (1 : ℝ) < (2 : ℝ) ^ (1 - s.re) :=
    Real.one_lt_rpow (by norm_num) (by linarith)
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at hp
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hn
  rw [div_eq_mul_inv] at hp
  linarith

theorem xi_zero_of_eta_samples {t : ℝ} (ht0 : 10 ≤ t) (ht1 : t ≤ 1600)
    (hsmall : ‖eta (center t)‖ ≤ (1e-11 : ℝ))
    (hlarge : (1e-9 : ℝ) ≤ ‖eta (center t + (1e-8 : ℂ) * I)‖) :
    ∃ z : {ρ : ℂ // riemannXi ρ = 0}, |z.val.im - t| ≤ (1e-8 : ℝ) := by
  obtain ⟨s, hs, hzero⟩ := zero_of_two_samples (eta_analytic ht0 ht1)
    (eta_bound ht0 ht1) hsmall hlarge
  have hr := rectangle ht0 ht1 (closedBall_small_subset hs)
  have hs0 : s ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
    linarith [hr.1]
  have hs1 : s ≠ 1 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
    linarith [hr.2.1]
  have hzeta : riemannZeta s = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (denominator_ne_zero (by linarith [hr.2.1]))
  have hcomp : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hzeta
    exact (div_eq_zero_iff.mp hzeta).resolve_right
      (Gammaℝ_ne_zero_of_re_pos (by linarith [hr.1]))
  have hxi : riemannXi s = 0 := by
    rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1, hcomp]
    ring
  refine ⟨⟨s, hxi⟩, ?_⟩
  have hh := (abs_im_le_norm (s - center t)).trans (mem_closedBall_iff_norm.mp hs)
  simpa only [sub_im, center_im] using hh

theorem xi_zero_pair_of_eta_samples {t : ℝ} (ht0 : 10 ≤ t) (ht1 : t ≤ 1600)
    (hsmall : ‖eta (center t)‖ ≤ (1e-11 : ℝ))
    (hlarge : (1e-9 : ℝ) ≤ ‖eta (center t + (1e-8 : ℂ) * I)‖) :
    ∃ p n : {ρ : ℂ // riemannXi ρ = 0},
      |p.val.im - t| ≤ (1e-8 : ℝ) ∧ |n.val.im + t| ≤ (1e-8 : ℝ) := by
  obtain ⟨p, hp⟩ := xi_zero_of_eta_samples ht0 ht1 hsmall hlarge
  refine ⟨p, ⟨1 - p.val, by rw [riemannXi_one_sub, p.property]⟩, hp, ?_⟩
  change |(1 - p.val).im + t| ≤ (1e-8 : ℝ)
  rw [sub_im, one_im, zero_sub, show -p.val.im + t = -(p.val.im - t) by ring, abs_neg]
  exact hp

end G6ZeroBall

end

section

namespace G6PhaseGrid

open GoldbachChebyshevEndpoint.Rounded
open G6HeightData

noncomputable def G (L : ℝ) : ℝ :=
  2 * (ordinates.map (fun q => (1 - Real.sin (ordinate q * L)) / ordinate q)).sum

theorem ordinates_length : ordinates.length = 500 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem ordinates_separated : ordinates.Pairwise (fun q r => q + 10000000000 ≤ r) := by
  decide +kernel

private theorem height_checks : ordinates.all (fun q =>
    decide (140000000000000000 ≤ q ∧ q ≤ 8120000000000000000)) = true := by
  decide +kernel

theorem ordinate_bounds (q : ℕ) (hq : q ∈ ordinates) : 14 ≤ ordinate q ∧ ordinate q ≤ 812 := by
  have h := List.all_eq_true.mp height_checks q hq
  have hq' : 140000000000000000 ≤ q ∧ q ≤ 8120000000000000000 := of_decide_eq_true h
  have h1 : (140000000000000000 : ℝ) ≤ q := by exact_mod_cast hq'.1
  have h2 : (q : ℝ) ≤ 8120000000000000000 := by exact_mod_cast hq'.2
  unfold ordinate
  constructor <;> linarith

private def gainBinPart0 (k : ℕ) : ℕ :=
  (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 993799 else 987663) else (if k < 3 then 981527 else 975392)) else (if k < 6 then (if k < 5 then 969257 else 963124) else (if k < 7 then 956991 else 950860))) else (if k < 12 then (if k < 10 then (if k < 9 then 944731 else 938603) else (if k < 11 then 932478 else 926355)) else (if k < 14 then (if k < 13 then 920234 else 914116) else (if k < 15 then 908001 else 901890)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 895781 else 889677) else (if k < 19 then 883576 else 877480)) else (if k < 22 then (if k < 21 then 871388 else 865300) else (if k < 23 then 859218 else 853140))) else (if k < 28 then (if k < 26 then (if k < 25 then 847068 else 841001) else (if k < 27 then 834940 else 828885)) else (if k < 30 then (if k < 29 then 822837 else 816794) else (if k < 31 then 810759 else 804730)))))

private def gainBinPart1 (k : ℕ) : ℕ :=
  (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 798708 else 792694) else (if k < 35 then 786687 else 780688)) else (if k < 38 then (if k < 37 then 774697 else 768715) else (if k < 39 then 762740 else 756775))) else (if k < 44 then (if k < 42 then (if k < 41 then 750818 else 744871) else (if k < 43 then 738933 else 733004)) else (if k < 46 then (if k < 45 then 727086 else 721177) else (if k < 47 then 715279 else 709391)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 703514 else 697648) else (if k < 51 then 691793 else 685949)) else (if k < 54 then (if k < 53 then 680117 else 674296) else (if k < 55 then 668488 else 662692))) else (if k < 60 then (if k < 58 then (if k < 57 then 656909 else 651138) else (if k < 59 then 645380 else 639635)) else (if k < 62 then (if k < 61 then 633903 else 628185) else (if k < 63 then 622481 else 616791)))))

private def gainBinPart2 (k : ℕ) : ℕ :=
  (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then 611115 else 605453) else (if k < 67 then 599806 else 594174)) else (if k < 70 then (if k < 69 then 588557 else 582955) else (if k < 71 then 577369 else 571798))) else (if k < 76 then (if k < 74 then (if k < 73 then 566243 else 560705) else (if k < 75 then 555182 else 549676)) else (if k < 78 then (if k < 77 then 544187 else 538715) else (if k < 79 then 533260 else 527822)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then 522402 else 516999) else (if k < 83 then 511615 else 506248)) else (if k < 86 then (if k < 85 then 500900 else 495571) else (if k < 87 then 490260 else 484968))) else (if k < 92 then (if k < 90 then (if k < 89 then 479696 else 474443) else (if k < 91 then 469209 else 463995)) else (if k < 94 then (if k < 93 then 458801 else 453627) else (if k < 95 then 448474 else 443341)))))

private def gainBinPart3 (k : ℕ) : ℕ :=
  (if k < 112 then (if k < 104 then (if k < 100 then (if k < 98 then (if k < 97 then 438228 else 433137) else (if k < 99 then 428067 else 423018)) else (if k < 102 then (if k < 101 then 417990 else 412985) else (if k < 103 then 408001 else 403039))) else (if k < 108 then (if k < 106 then (if k < 105 then 398099 else 393182) else (if k < 107 then 388287 else 383416)) else (if k < 110 then (if k < 109 then 378567 else 373741) else (if k < 111 then 368939 else 364160)))) else (if k < 120 then (if k < 116 then (if k < 114 then (if k < 113 then 359405 else 354674) else (if k < 115 then 349967 else 345284)) else (if k < 118 then (if k < 117 then 340626 else 335992) else (if k < 119 then 331383 else 326799))) else (if k < 124 then (if k < 122 then (if k < 121 then 322240 else 317706) else (if k < 123 then 313197 else 308715)) else (if k < 126 then (if k < 125 then 304258 else 299827) else (if k < 127 then 295422 else 291044)))))

private def gainBinPart4 (k : ℕ) : ℕ :=
  (if k < 144 then (if k < 136 then (if k < 132 then (if k < 130 then (if k < 129 then 286692 else 282366) else (if k < 131 then 278068 else 273796)) else (if k < 134 then (if k < 133 then 269551 else 265334) else (if k < 135 then 261144 else 256982))) else (if k < 140 then (if k < 138 then (if k < 137 then 252847 else 248741) else (if k < 139 then 244662 else 240612)) else (if k < 142 then (if k < 141 then 236590 else 232596) else (if k < 143 then 228631 else 224695)))) else (if k < 152 then (if k < 148 then (if k < 146 then (if k < 145 then 220788 else 216910) else (if k < 147 then 213061 else 209242)) else (if k < 150 then (if k < 149 then 205452 else 201692) else (if k < 151 then 197962 else 194261))) else (if k < 156 then (if k < 154 then (if k < 153 then 190591 else 186951) else (if k < 155 then 183341 else 179762)) else (if k < 158 then (if k < 157 then 176214 else 172696) else (if k < 159 then 169209 else 165753)))))

private def gainBinPart5 (k : ℕ) : ℕ :=
  (if k < 176 then (if k < 168 then (if k < 164 then (if k < 162 then (if k < 161 then 162329 else 158936) else (if k < 163 then 155574 else 152244)) else (if k < 166 then (if k < 165 then 148945 else 145678) else (if k < 167 then 142443 else 139240))) else (if k < 172 then (if k < 170 then (if k < 169 then 136070 else 132932) else (if k < 171 then 129826 else 126752)) else (if k < 174 then (if k < 173 then 123711 else 120704) else (if k < 175 then 117728 else 114786)))) else (if k < 184 then (if k < 180 then (if k < 178 then (if k < 177 then 111877 else 109001) else (if k < 179 then 106159 else 103350)) else (if k < 182 then (if k < 181 then 100574 else 97832) else (if k < 183 then 95124 else 92450))) else (if k < 188 then (if k < 186 then (if k < 185 then 89809 else 87203) else (if k < 187 then 84630 else 82092)) else (if k < 190 then (if k < 189 then 79589 else 77119) else (if k < 191 then 74685 else 72284)))))

private def gainBinPart6 (k : ℕ) : ℕ :=
  (if k < 208 then (if k < 200 then (if k < 196 then (if k < 194 then (if k < 193 then 69919 else 67588) else (if k < 195 then 65292 else 63032)) else (if k < 198 then (if k < 197 then 60806 else 58615) else (if k < 199 then 56459 else 54339))) else (if k < 204 then (if k < 202 then (if k < 201 then 52254 else 50205) else (if k < 203 then 48191 else 46213)) else (if k < 206 then (if k < 205 then 44270 else 42363) else (if k < 207 then 40492 else 38657)))) else (if k < 216 then (if k < 212 then (if k < 210 then (if k < 209 then 36858 else 35095) else (if k < 211 then 33368 else 31677)) else (if k < 214 then (if k < 213 then 30022 else 28404) else (if k < 215 then 26822 else 25276))) else (if k < 220 then (if k < 218 then (if k < 217 then 23767 else 22295) else (if k < 219 then 20859 else 19459)) else (if k < 222 then (if k < 221 then 18096 else 16770) else (if k < 223 then 15481 else 14229)))))

private def gainBinPart7 (k : ℕ) : ℕ :=
  (if k < 240 then (if k < 232 then (if k < 228 then (if k < 226 then (if k < 225 then 13013 else 11835) else (if k < 227 then 10693 else 9588)) else (if k < 230 then (if k < 229 then 8521 else 7490) else (if k < 231 then 6497 else 5541))) else (if k < 236 then (if k < 234 then (if k < 233 then 4622 else 3740) else (if k < 235 then 2896 else 2089)) else (if k < 238 then (if k < 237 then 1319 else 587) else (if k < 239 then 0 else 0)))) else (if k < 248 then (if k < 244 then (if k < 242 then (if k < 241 then 0 else 0) else (if k < 243 then 0 else 0)) else (if k < 246 then (if k < 245 then 0 else 0) else (if k < 247 then 0 else 0))) else (if k < 252 then (if k < 250 then (if k < 249 then 0 else 0) else (if k < 251 then 0 else 0)) else (if k < 254 then (if k < 253 then 0 else 0) else (if k < 255 then 0 else 0)))))

private def gainBinPart8 (k : ℕ) : ℕ :=
  (if k < 272 then (if k < 264 then (if k < 260 then (if k < 258 then (if k < 257 then 0 else 0) else (if k < 259 then 0 else 0)) else (if k < 262 then (if k < 261 then 0 else 0) else (if k < 263 then 0 else 0))) else (if k < 268 then (if k < 266 then (if k < 265 then 0 else 0) else (if k < 267 then 0 else 0)) else (if k < 270 then (if k < 269 then 0 else 0) else (if k < 271 then 0 else 0)))) else (if k < 280 then (if k < 276 then (if k < 274 then (if k < 273 then 0 else 0) else (if k < 275 then 0 else 587)) else (if k < 278 then (if k < 277 then 1319 else 2089) else (if k < 279 then 2896 else 3740))) else (if k < 284 then (if k < 282 then (if k < 281 then 4622 else 5541) else (if k < 283 then 6497 else 7490)) else (if k < 286 then (if k < 285 then 8521 else 9588) else (if k < 287 then 10693 else 11835)))))

private def gainBinPart9 (k : ℕ) : ℕ :=
  (if k < 304 then (if k < 296 then (if k < 292 then (if k < 290 then (if k < 289 then 13013 else 14229) else (if k < 291 then 15481 else 16770)) else (if k < 294 then (if k < 293 then 18096 else 19459) else (if k < 295 then 20858 else 22295))) else (if k < 300 then (if k < 298 then (if k < 297 then 23767 else 25276) else (if k < 299 then 26822 else 28404)) else (if k < 302 then (if k < 301 then 30022 else 31677) else (if k < 303 then 33368 else 35095)))) else (if k < 312 then (if k < 308 then (if k < 306 then (if k < 305 then 36858 else 38657) else (if k < 307 then 40492 else 42363)) else (if k < 310 then (if k < 309 then 44270 else 46213) else (if k < 311 then 48191 else 50205))) else (if k < 316 then (if k < 314 then (if k < 313 then 52254 else 54339) else (if k < 315 then 56459 else 58615)) else (if k < 318 then (if k < 317 then 60806 else 63031) else (if k < 319 then 65292 else 67588)))))

private def gainBinPart10 (k : ℕ) : ℕ :=
  (if k < 336 then (if k < 328 then (if k < 324 then (if k < 322 then (if k < 321 then 69919 else 72284) else (if k < 323 then 74685 else 77119)) else (if k < 326 then (if k < 325 then 79589 else 82092) else (if k < 327 then 84630 else 87203))) else (if k < 332 then (if k < 330 then (if k < 329 then 89809 else 92450) else (if k < 331 then 95124 else 97832)) else (if k < 334 then (if k < 333 then 100574 else 103350) else (if k < 335 then 106159 else 109001)))) else (if k < 344 then (if k < 340 then (if k < 338 then (if k < 337 then 111877 else 114786) else (if k < 339 then 117728 else 120703)) else (if k < 342 then (if k < 341 then 123711 else 126752) else (if k < 343 then 129826 else 132931))) else (if k < 348 then (if k < 346 then (if k < 345 then 136070 else 139240) else (if k < 347 then 142443 else 145678)) else (if k < 350 then (if k < 349 then 148945 else 152243) else (if k < 351 then 155574 else 158936)))))

private def gainBinPart11 (k : ℕ) : ℕ :=
  (if k < 368 then (if k < 360 then (if k < 356 then (if k < 354 then (if k < 353 then 162329 else 165753) else (if k < 355 then 169209 else 172696)) else (if k < 358 then (if k < 357 then 176214 else 179762) else (if k < 359 then 183341 else 186951))) else (if k < 364 then (if k < 362 then (if k < 361 then 190591 else 194261) else (if k < 363 then 197961 else 201692)) else (if k < 366 then (if k < 365 then 205452 else 209242) else (if k < 367 then 213061 else 216910)))) else (if k < 376 then (if k < 372 then (if k < 370 then (if k < 369 then 220788 else 224695) else (if k < 371 then 228631 else 232596)) else (if k < 374 then (if k < 373 then 236590 else 240612) else (if k < 375 then 244662 else 248741))) else (if k < 380 then (if k < 378 then (if k < 377 then 252847 else 256982) else (if k < 379 then 261144 else 265334)) else (if k < 382 then (if k < 381 then 269551 else 273796) else (if k < 383 then 278068 else 282366)))))

private def gainBinPart12 (k : ℕ) : ℕ :=
  (if k < 400 then (if k < 392 then (if k < 388 then (if k < 386 then (if k < 385 then 286692 else 291044) else (if k < 387 then 295422 else 299827)) else (if k < 390 then (if k < 389 then 304258 else 308715) else (if k < 391 then 313197 else 317706))) else (if k < 396 then (if k < 394 then (if k < 393 then 322239 else 326798) else (if k < 395 then 331383 else 335992)) else (if k < 398 then (if k < 397 then 340626 else 345284) else (if k < 399 then 349967 else 354674)))) else (if k < 408 then (if k < 404 then (if k < 402 then (if k < 401 then 359405 else 364160) else (if k < 403 then 368939 else 373741)) else (if k < 406 then (if k < 405 then 378567 else 383416) else (if k < 407 then 388287 else 393182))) else (if k < 412 then (if k < 410 then (if k < 409 then 398099 else 403039) else (if k < 411 then 408000 else 412984)) else (if k < 414 then (if k < 413 then 417990 else 423018) else (if k < 415 then 428067 else 433137)))))

private def gainBinPart13 (k : ℕ) : ℕ :=
  (if k < 432 then (if k < 424 then (if k < 420 then (if k < 418 then (if k < 417 then 438228 else 443340) else (if k < 419 then 448473 else 453627)) else (if k < 422 then (if k < 421 then 458801 else 463995) else (if k < 423 then 469209 else 474442))) else (if k < 428 then (if k < 426 then (if k < 425 then 479696 else 484968) else (if k < 427 then 490260 else 495571)) else (if k < 430 then (if k < 429 then 500900 else 506248) else (if k < 431 then 511615 else 516999)))) else (if k < 440 then (if k < 436 then (if k < 434 then (if k < 433 then 522402 else 527822) else (if k < 435 then 533260 else 538715)) else (if k < 438 then (if k < 437 then 544187 else 549676) else (if k < 439 then 555182 else 560704))) else (if k < 444 then (if k < 442 then (if k < 441 then 566243 else 571798) else (if k < 443 then 577369 else 582955)) else (if k < 446 then (if k < 445 then 588557 else 594174) else (if k < 447 then 599806 else 605453)))))

private def gainBinPart14 (k : ℕ) : ℕ :=
  (if k < 464 then (if k < 456 then (if k < 452 then (if k < 450 then (if k < 449 then 611115 else 616791) else (if k < 451 then 622481 else 628185)) else (if k < 454 then (if k < 453 then 633903 else 639635) else (if k < 455 then 645380 else 651138))) else (if k < 460 then (if k < 458 then (if k < 457 then 656908 else 662692) else (if k < 459 then 668488 else 674296)) else (if k < 462 then (if k < 461 then 680117 else 685949) else (if k < 463 then 691792 else 697647)))) else (if k < 472 then (if k < 468 then (if k < 466 then (if k < 465 then 703514 else 709391) else (if k < 467 then 715279 else 721177)) else (if k < 470 then (if k < 469 then 727085 else 733004) else (if k < 471 then 738933 else 744871))) else (if k < 476 then (if k < 474 then (if k < 473 then 750818 else 756775) else (if k < 475 then 762740 else 768714)) else (if k < 478 then (if k < 477 then 774697 else 780688) else (if k < 479 then 786687 else 792694)))))

private def gainBinPart15 (k : ℕ) : ℕ :=
  (if k < 496 then (if k < 488 then (if k < 484 then (if k < 482 then (if k < 481 then 798708 else 804730) else (if k < 483 then 810758 else 816794)) else (if k < 486 then (if k < 485 then 822836 else 828885) else (if k < 487 then 834940 else 841001))) else (if k < 492 then (if k < 490 then (if k < 489 then 847068 else 853140) else (if k < 491 then 859218 else 865300)) else (if k < 494 then (if k < 493 then 871388 else 877480) else (if k < 495 then 883576 else 889677)))) else (if k < 504 then (if k < 500 then (if k < 498 then (if k < 497 then 895781 else 901889) else (if k < 499 then 908001 else 914116)) else (if k < 502 then (if k < 501 then 920234 else 926354) else (if k < 503 then 932477 else 938603))) else (if k < 508 then (if k < 506 then (if k < 505 then 944731 else 950860) else (if k < 507 then 956991 else 963123)) else (if k < 510 then (if k < 509 then 969257 else 975391) else (if k < 511 then 981527 else 987662)))))

private def gainBinPart16 (k : ℕ) : ℕ :=
  (if k < 528 then (if k < 520 then (if k < 516 then (if k < 514 then (if k < 513 then 993798 else 999934) else (if k < 515 then 1006070 else 1012205)) else (if k < 518 then (if k < 517 then 1018339 else 1024473) else (if k < 519 then 1030605 else 1036736))) else (if k < 524 then (if k < 522 then (if k < 521 then 1042866 else 1048993) else (if k < 523 then 1055119 else 1061242)) else (if k < 526 then (if k < 525 then 1067363 else 1073481) else (if k < 527 then 1079595 else 1085707)))) else (if k < 536 then (if k < 532 then (if k < 530 then (if k < 529 then 1091815 else 1097920) else (if k < 531 then 1104020 else 1110117)) else (if k < 534 then (if k < 533 then 1116209 else 1122296) else (if k < 535 then 1128379 else 1134456))) else (if k < 540 then (if k < 538 then (if k < 537 then 1140529 else 1146595) else (if k < 539 then 1152656 else 1158711)) else (if k < 542 then (if k < 541 then 1164760 else 1170802) else (if k < 543 then 1176838 else 1182867)))))

private def gainBinPart17 (k : ℕ) : ℕ :=
  (if k < 560 then (if k < 552 then (if k < 548 then (if k < 546 then (if k < 545 then 1188888 else 1194903) else (if k < 547 then 1200909 else 1206908)) else (if k < 550 then (if k < 549 then 1212899 else 1218882) else (if k < 551 then 1224856 else 1230822))) else (if k < 556 then (if k < 554 then (if k < 553 then 1236778 else 1242726) else (if k < 555 then 1248664 else 1254592)) else (if k < 558 then (if k < 557 then 1260511 else 1266419) else (if k < 559 then 1272318 else 1278206)))) else (if k < 568 then (if k < 564 then (if k < 562 then (if k < 561 then 1284083 else 1289949) else (if k < 563 then 1295804 else 1301648)) else (if k < 566 then (if k < 565 then 1307480 else 1313300) else (if k < 567 then 1319108 else 1324904))) else (if k < 572 then (if k < 570 then (if k < 569 then 1330688 else 1336459) else (if k < 571 then 1342217 else 1347962)) else (if k < 574 then (if k < 573 then 1353693 else 1359411) else (if k < 575 then 1365115 else 1370805)))))

private def gainBinPart18 (k : ℕ) : ℕ :=
  (if k < 592 then (if k < 584 then (if k < 580 then (if k < 578 then (if k < 577 then 1376481 else 1382143) else (if k < 579 then 1387790 else 1393422)) else (if k < 582 then (if k < 581 then 1399039 else 1404641) else (if k < 583 then 1410228 else 1415798))) else (if k < 588 then (if k < 586 then (if k < 585 then 1421353 else 1426892) else (if k < 587 then 1432414 else 1437920)) else (if k < 590 then (if k < 589 then 1443409 else 1448882) else (if k < 591 then 1454337 else 1459774)))) else (if k < 600 then (if k < 596 then (if k < 594 then (if k < 593 then 1465195 else 1470597) else (if k < 595 then 1475982 else 1481348)) else (if k < 598 then (if k < 597 then 1486696 else 1492026) else (if k < 599 then 1497336 else 1502628))) else (if k < 604 then (if k < 602 then (if k < 601 then 1507901 else 1513154) else (if k < 603 then 1518388 else 1523602)) else (if k < 606 then (if k < 605 then 1528795 else 1533969) else (if k < 607 then 1539123 else 1544256)))))

private def gainBinPart19 (k : ℕ) : ℕ :=
  (if k < 624 then (if k < 616 then (if k < 612 then (if k < 610 then (if k < 609 then 1549368 else 1554459) else (if k < 611 then 1559530 else 1564579)) else (if k < 614 then (if k < 613 then 1569606 else 1574612) else (if k < 615 then 1579596 else 1584558))) else (if k < 620 then (if k < 618 then (if k < 617 then 1589497 else 1594414) else (if k < 619 then 1599309 else 1604181)) else (if k < 622 then (if k < 621 then 1609029 else 1613855) else (if k < 623 then 1618657 else 1623436)))) else (if k < 632 then (if k < 628 then (if k < 626 then (if k < 625 then 1628191 else 1632922) else (if k < 627 then 1637629 else 1642312)) else (if k < 630 then (if k < 629 then 1646971 else 1651604) else (if k < 631 then 1656214 else 1660798))) else (if k < 636 then (if k < 634 then (if k < 633 then 1665357 else 1669890) else (if k < 635 then 1674399 else 1678881)) else (if k < 638 then (if k < 637 then 1683338 else 1687769) else (if k < 639 then 1692174 else 1696552)))))

private def gainBinPart20 (k : ℕ) : ℕ :=
  (if k < 656 then (if k < 648 then (if k < 644 then (if k < 642 then (if k < 641 then 1700904 else 1705230) else (if k < 643 then 1709529 else 1713800)) else (if k < 646 then (if k < 645 then 1718045 else 1722262) else (if k < 647 then 1726452 else 1730614))) else (if k < 652 then (if k < 650 then (if k < 649 then 1734749 else 1738855) else (if k < 651 then 1742934 else 1746984)) else (if k < 654 then (if k < 653 then 1751006 else 1755000) else (if k < 655 then 1758965 else 1762901)))) else (if k < 664 then (if k < 660 then (if k < 658 then (if k < 657 then 1766808 else 1770686) else (if k < 659 then 1774535 else 1778354)) else (if k < 662 then (if k < 661 then 1782144 else 1785904) else (if k < 663 then 1789635 else 1793335))) else (if k < 668 then (if k < 666 then (if k < 665 then 1797005 else 1800645) else (if k < 667 then 1804255 else 1807834)) else (if k < 670 then (if k < 669 then 1811382 else 1814900) else (if k < 671 then 1818387 else 1821843)))))

private def gainBinPart21 (k : ℕ) : ℕ :=
  (if k < 688 then (if k < 680 then (if k < 676 then (if k < 674 then (if k < 673 then 1825267 else 1828660) else (if k < 675 then 1832022 else 1835352)) else (if k < 678 then (if k < 677 then 1838651 else 1841918) else (if k < 679 then 1845153 else 1848355))) else (if k < 684 then (if k < 682 then (if k < 681 then 1851526 else 1854664) else (if k < 683 then 1857770 else 1860844)) else (if k < 686 then (if k < 685 then 1863884 else 1866892) else (if k < 687 then 1869868 else 1872810)))) else (if k < 696 then (if k < 692 then (if k < 690 then (if k < 689 then 1875719 else 1878595) else (if k < 691 then 1881437 else 1884246)) else (if k < 694 then (if k < 693 then 1887022 else 1889764) else (if k < 695 then 1892472 else 1895146))) else (if k < 700 then (if k < 698 then (if k < 697 then 1897787 else 1900393) else (if k < 699 then 1902965 else 1905503)) else (if k < 702 then (if k < 701 then 1908007 else 1910476) else (if k < 703 then 1912911 else 1915311)))))

private def gainBinPart22 (k : ℕ) : ℕ :=
  (if k < 720 then (if k < 712 then (if k < 708 then (if k < 706 then (if k < 705 then 1917677 else 1920008) else (if k < 707 then 1922303 else 1924564)) else (if k < 710 then (if k < 709 then 1926790 else 1928981) else (if k < 711 then 1931136 else 1933257))) else (if k < 716 then (if k < 714 then (if k < 713 then 1935341 else 1937391) else (if k < 715 then 1939405 else 1941383)) else (if k < 718 then (if k < 717 then 1943325 else 1945232) else (if k < 719 then 1947103 else 1948938)))) else (if k < 728 then (if k < 724 then (if k < 722 then (if k < 721 then 1950738 else 1952501) else (if k < 723 then 1954228 else 1955919)) else (if k < 726 then (if k < 725 then 1957573 else 1959192) else (if k < 727 then 1960774 else 1962319))) else (if k < 732 then (if k < 730 then (if k < 729 then 1963828 else 1965301) else (if k < 731 then 1966737 else 1968137)) else (if k < 734 then (if k < 733 then 1969499 else 1970825) else (if k < 735 then 1972114 else 1973367)))))

private def gainBinPart23 (k : ℕ) : ℕ :=
  (if k < 752 then (if k < 744 then (if k < 740 then (if k < 738 then (if k < 737 then 1974582 else 1975761) else (if k < 739 then 1976903 else 1978007)) else (if k < 742 then (if k < 741 then 1979075 else 1980105) else (if k < 743 then 1981098 else 1982055))) else (if k < 748 then (if k < 746 then (if k < 745 then 1982974 else 1983855) else (if k < 747 then 1984700 else 1985507)) else (if k < 750 then (if k < 749 then 1986277 else 1987009) else (if k < 751 then 1987704 else 1988362)))) else (if k < 760 then (if k < 756 then (if k < 754 then (if k < 753 then 1988982 else 1989564) else (if k < 755 then 1990110 else 1990617)) else (if k < 758 then (if k < 757 then 1991087 else 1991520) else (if k < 759 then 1991915 else 1992272))) else (if k < 764 then (if k < 762 then (if k < 761 then 1992592 else 1992875) else (if k < 763 then 1993119 else 1993326)) else (if k < 766 then (if k < 765 then 1993496 else 1993627) else (if k < 767 then 1993722 else 1993778)))))

private def gainBinPart24 (k : ℕ) : ℕ :=
  (if k < 784 then (if k < 776 then (if k < 772 then (if k < 770 then (if k < 769 then 1993797 else 1993778) else (if k < 771 then 1993721 else 1993627)) else (if k < 774 then (if k < 773 then 1993496 else 1993326) else (if k < 775 then 1993119 else 1992874))) else (if k < 780 then (if k < 778 then (if k < 777 then 1992592 else 1992272) else (if k < 779 then 1991915 else 1991520)) else (if k < 782 then (if k < 781 then 1991087 else 1990617) else (if k < 783 then 1990109 else 1989564)))) else (if k < 792 then (if k < 788 then (if k < 786 then (if k < 785 then 1988981 else 1988361) else (if k < 787 then 1987704 else 1987009)) else (if k < 790 then (if k < 789 then 1986276 else 1985506) else (if k < 791 then 1984699 else 1983855))) else (if k < 796 then (if k < 794 then (if k < 793 then 1982973 else 1982054) else (if k < 795 then 1981098 else 1980105)) else (if k < 798 then (if k < 797 then 1979074 else 1978007) else (if k < 799 then 1976902 else 1975760)))))

private def gainBinPart25 (k : ℕ) : ℕ :=
  (if k < 816 then (if k < 808 then (if k < 804 then (if k < 802 then (if k < 801 then 1974582 else 1973366) else (if k < 803 then 1972114 else 1970825)) else (if k < 806 then (if k < 805 then 1969498 else 1968136) else (if k < 807 then 1966736 else 1965300))) else (if k < 812 then (if k < 810 then (if k < 809 then 1963828 else 1962318) else (if k < 811 then 1960773 else 1959191)) else (if k < 814 then (if k < 813 then 1957572 else 1955918) else (if k < 815 then 1954227 else 1952500)))) else (if k < 824 then (if k < 820 then (if k < 818 then (if k < 817 then 1950737 else 1948937) else (if k < 819 then 1947102 else 1945231)) else (if k < 822 then (if k < 821 then 1943324 else 1941382) else (if k < 823 then 1939403 else 1937390))) else (if k < 828 then (if k < 826 then (if k < 825 then 1935340 else 1933255) else (if k < 827 then 1931135 else 1928980)) else (if k < 830 then (if k < 829 then 1926789 else 1924563) else (if k < 831 then 1922302 else 1920006)))))

private def gainBinPart26 (k : ℕ) : ℕ :=
  (if k < 848 then (if k < 840 then (if k < 836 then (if k < 834 then (if k < 833 then 1917676 else 1915310) else (if k < 835 then 1912910 else 1910475)) else (if k < 838 then (if k < 837 then 1908006 else 1905502) else (if k < 839 then 1902964 else 1900392))) else (if k < 844 then (if k < 842 then (if k < 841 then 1897785 else 1895145) else (if k < 843 then 1892470 else 1889762)) else (if k < 846 then (if k < 845 then 1887020 else 1884244) else (if k < 847 then 1881435 else 1878593)))) else (if k < 856 then (if k < 852 then (if k < 850 then (if k < 849 then 1875717 else 1872808) else (if k < 851 then 1869866 else 1866891)) else (if k < 854 then (if k < 853 then 1863883 else 1860842) else (if k < 855 then 1857768 else 1854663))) else (if k < 860 then (if k < 858 then (if k < 857 then 1851524 else 1848354) else (if k < 859 then 1845151 else 1841916)) else (if k < 862 then (if k < 861 then 1838649 else 1835350) else (if k < 863 then 1832020 else 1828658)))))

private def gainBinPart27 (k : ℕ) : ℕ :=
  (if k < 880 then (if k < 872 then (if k < 868 then (if k < 866 then (if k < 865 then 1825265 else 1821840) else (if k < 867 then 1818385 else 1814898)) else (if k < 870 then (if k < 869 then 1811380 else 1807832) else (if k < 871 then 1804253 else 1800643))) else (if k < 876 then (if k < 874 then (if k < 873 then 1797003 else 1793333) else (if k < 875 then 1789632 else 1785902)) else (if k < 878 then (if k < 877 then 1782142 else 1778352) else (if k < 879 then 1774532 else 1770684)))) else (if k < 888 then (if k < 884 then (if k < 882 then (if k < 881 then 1766806 else 1762898) else (if k < 883 then 1758962 else 1754997)) else (if k < 886 then (if k < 885 then 1751004 else 1746982) else (if k < 887 then 1742931 else 1738853))) else (if k < 892 then (if k < 890 then (if k < 889 then 1734746 else 1730612) else (if k < 891 then 1726449 else 1722259)) else (if k < 894 then (if k < 893 then 1718042 else 1713797) else (if k < 895 then 1709526 else 1705227)))))

private def gainBinPart28 (k : ℕ) : ℕ :=
  (if k < 912 then (if k < 904 then (if k < 900 then (if k < 898 then (if k < 897 then 1700902 else 1696550) else (if k < 899 then 1692171 else 1687766)) else (if k < 902 then (if k < 901 then 1683335 else 1678878) else (if k < 903 then 1674396 else 1669887))) else (if k < 908 then (if k < 906 then (if k < 905 then 1665354 else 1660795) else (if k < 907 then 1656210 else 1651601)) else (if k < 910 then (if k < 909 then 1646967 else 1642309) else (if k < 911 then 1637626 else 1632919)))) else (if k < 920 then (if k < 916 then (if k < 914 then (if k < 913 then 1628188 else 1623433) else (if k < 915 then 1618654 else 1613852)) else (if k < 918 then (if k < 917 then 1609026 else 1604177) else (if k < 919 then 1599305 else 1594411))) else (if k < 924 then (if k < 922 then (if k < 921 then 1589494 else 1584554) else (if k < 923 then 1579592 else 1574608)) else (if k < 926 then (if k < 925 then 1569602 else 1564575) else (if k < 927 then 1559526 else 1554456)))))

private def gainBinPart29 (k : ℕ) : ℕ :=
  (if k < 944 then (if k < 936 then (if k < 932 then (if k < 930 then (if k < 929 then 1549364 else 1544252) else (if k < 931 then 1539119 else 1533965)) else (if k < 934 then (if k < 933 then 1528792 else 1523598) else (if k < 935 then 1518384 else 1513150))) else (if k < 940 then (if k < 938 then (if k < 937 then 1507897 else 1502624) else (if k < 939 then 1497332 else 1492021)) else (if k < 942 then (if k < 941 then 1486692 else 1481344) else (if k < 943 then 1475977 else 1470593)))) else (if k < 952 then (if k < 948 then (if k < 946 then (if k < 945 then 1465190 else 1459770) else (if k < 947 then 1454332 else 1448877)) else (if k < 950 then (if k < 949 then 1443405 else 1437916) else (if k < 951 then 1432410 else 1426887))) else (if k < 956 then (if k < 954 then (if k < 953 then 1421348 else 1415794) else (if k < 955 then 1410223 else 1404636)) else (if k < 958 then (if k < 957 then 1399035 else 1393417) else (if k < 959 then 1387785 else 1382138)))))

private def gainBinPart30 (k : ℕ) : ℕ :=
  (if k < 976 then (if k < 968 then (if k < 964 then (if k < 962 then (if k < 961 then 1376477 else 1370800) else (if k < 963 then 1365110 else 1359406)) else (if k < 966 then (if k < 965 then 1353688 else 1347956) else (if k < 967 then 1342212 else 1336454))) else (if k < 972 then (if k < 970 then (if k < 969 then 1330683 else 1324899) else (if k < 971 then 1319103 else 1313295)) else (if k < 974 then (if k < 973 then 1307474 else 1301642) else (if k < 975 then 1295799 else 1289943)))) else (if k < 984 then (if k < 980 then (if k < 978 then (if k < 977 then 1284077 else 1278200) else (if k < 979 then 1272312 else 1266414)) else (if k < 982 then (if k < 981 then 1260505 else 1254586) else (if k < 983 then 1248658 else 1242720))) else (if k < 988 then (if k < 986 then (if k < 985 then 1236772 else 1230816) else (if k < 987 then 1224850 else 1218876)) else (if k < 990 then (if k < 989 then 1212893 else 1206902) else (if k < 991 then 1200903 else 1194897)))))

private def gainBinPart31 (k : ℕ) : ℕ :=
  (if k < 1008 then (if k < 1000 then (if k < 996 then (if k < 994 then (if k < 993 then 1188882 else 1182861) else (if k < 995 then 1176832 else 1170796)) else (if k < 998 then (if k < 997 then 1164754 else 1158705) else (if k < 999 then 1152650 else 1146589))) else (if k < 1004 then (if k < 1002 then (if k < 1001 then 1140522 else 1134450) else (if k < 1003 then 1128372 else 1122290)) else (if k < 1006 then (if k < 1005 then 1116202 else 1110110) else (if k < 1007 then 1104014 else 1097913)))) else (if k < 1016 then (if k < 1012 then (if k < 1010 then (if k < 1009 then 1091808 else 1085700) else (if k < 1011 then 1079588 else 1073474)) else (if k < 1014 then (if k < 1013 then 1067356 else 1061235) else (if k < 1015 then 1055112 else 1048986))) else (if k < 1020 then (if k < 1018 then (if k < 1017 then 1042859 else 1036729) else (if k < 1019 then 1030598 else 1024466)) else (if k < 1022 then (if k < 1021 then 1018332 else 1012197) else (if k < 1023 then 1006062 else 999926)))))

private def gainBin (k : ℕ) : ℕ :=
  (if k < 512 then (if k < 256 then (if k < 128 then (if k < 64 then (if k < 32 then gainBinPart0 k else gainBinPart1 k) else (if k < 96 then gainBinPart2 k else gainBinPart3 k)) else (if k < 192 then (if k < 160 then gainBinPart4 k else gainBinPart5 k) else (if k < 224 then gainBinPart6 k else gainBinPart7 k))) else (if k < 384 then (if k < 320 then (if k < 288 then gainBinPart8 k else gainBinPart9 k) else (if k < 352 then gainBinPart10 k else gainBinPart11 k)) else (if k < 448 then (if k < 416 then gainBinPart12 k else gainBinPart13 k) else (if k < 480 then gainBinPart14 k else gainBinPart15 k)))) else (if k < 768 then (if k < 640 then (if k < 576 then (if k < 544 then gainBinPart16 k else gainBinPart17 k) else (if k < 608 then gainBinPart18 k else gainBinPart19 k)) else (if k < 704 then (if k < 672 then gainBinPart20 k else gainBinPart21 k) else (if k < 736 then gainBinPart22 k else gainBinPart23 k))) else (if k < 896 then (if k < 832 then (if k < 800 then gainBinPart24 k else gainBinPart25 k) else (if k < 864 then gainBinPart26 k else gainBinPart27 k)) else (if k < 960 then (if k < 928 then gainBinPart28 k else gainBinPart29 k) else (if k < 992 then gainBinPart30 k else gainBinPart31 k)))))

set_option maxRecDepth 10000 in

private def trig (k : ℕ) : Rectangle :=
  (if k < 512 then (if k < 256 then (if k < 128 then (if k < 64 then (if k < 32 then (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then ⟨⟨1000000000000000000000000000000000000000000, 1000000000000000000000000000000000000000000⟩, ⟨0, 0⟩⟩ else ⟨⟨999981175100000000000000000000000000000000, 999981175300000000000000000000000000000000⟩, ⟨6135884600000000000000000000000000000000, 6135884700000000000000000000000000000000⟩⟩) else (if k < 3 then ⟨⟨999924701473325165920000000000000000000000, 999924701874544812930000000000000000000000⟩, ⟨12271538185171986920000000000000000000000, 12271538387622575820000000000000000000000⟩⟩ else ⟨⟨999830581246174324688735544638000000000000, 999830581849840726443366207197000000000000⟩, ⟨18406729751622578072224402524000000000000, 18406730058977971178418510417000000000000⟩⟩)) else (if k < 6 then (if k < 5 then ⟨⟨999698817962119510550700012551981283193900, 999698818769467234944837469361968165903700⟩, ⟨24541228312853126600127462928661842727200, 24541228727571165346625204169304055286000⟩⟩ else ⟨⟨999529416581972551065514318892418184438964, 999529417594243625873412230822237620562171⟩, ⟨30674802908456232459452105915422465615913, 30674803432998384271758237126067948619007⟩⟩) else (if k < 7 then ⟨⟨999322383483598294829259963682635654258791, 999322384702042207708906279297892051576370⟩, ⟨36807222612811271075427282875845296174198, 36807223249642629379143030802676557763467⟩⟩ else ⟨⟨999077726461674487949644378124931553201033, 999077727887548186734060681746438409683090⟩, ⟨42938256543778612294359530905344730072459, 42938257295367896672573057341742469199591⟩⟩))) else (if k < 12 then (if k < 10 then (if k < 9 then ⟨⟨998795454727398308315511752932302368888935, 998795456361966201592723537761777408717018⟩, ⟨49067673871392202297184059331824734441789, 49067674740211758800022831061709468817599⟩⟩ else ⟨⟨998475578908139568709516393806342365704506, 998475580752673526692933038925976474907873⟩, ⟨55195243826550181204174235577562537722154, 55195244815075982813996856258603943702315⟩⟩) else (if k < 11 then ⟨⟨998118111047040601820663527775015333508582, 998118113102819957511617200321601466997780⟩, ⟨61320735709703209173963448632199085169190, 61320736820414856429673387043654335845604⟩⟩ else ⟨⟨997723064602562842220818784404612984751026, 997723066870874392865021930335865371515822⟩, ⟨67443918899540173886307210989531317734270, 67443920134920895670275737422755404686679⟩⟩)) else (if k < 14 then (if k < 13 then ⟨⟨997290454447980122376116720571044944032589, 997290456930118131215808249590753761977260⟩, ⟨73564562861670952396602770423534145888259, 73564564224207606887693290410593444737357⟩⟩ else ⟨⟨996820296870818701770385190532468849133137, 996820299568084900093945903333838592271588⟩, ⟨79682437157305900461084729609595577778313, 79682438649488976257275581887507139708522⟩⟩) else (if k < 15 then ⟨⟨996312609572244050223170552701708442280619, 996312612485947639713998802138685422242323⟩, ⟨85797311451931742554824038962325391513895, 85797313076255359968931702782754561163459⟩⟩ else ⟨⟨995767411666394408489623146027921236753664, 995767414797852063876072168549056069780876⟩, ⟨91908955523983535940169597412770230859311, 91908957282945448472179133259990273804122⟩⟩)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then ⟨⟨995184723679661151233307687401730340295990, 995184727030197023241496487499151567662212⟩, ⟨98017139273512382291081465235632168287601, 98017141169613978280595892944556368803226⟩⟩ else ⟨⟨994564567549915979465863794861444430090878, 994564571120861698077183913820338591591037⟩, ⟨104121632730848560538906797502347145243970, 104121634766594865001231996913800240779951⟩⟩) else (if k < 19 then ⟨⟨993906966625684971549282323031078708769366, 993906970418379649564433274336686127550796⟩, ⟨110222206065259754777538018520362739321545, 110222208243159431426924620417724271677522⟩⟩ else ⟨⟨993211945665269523857308238999801459048376, 993211949681059760768704846795873113216835⟩, ⟨116318629593604051250560986391856516515538, 116318631916169404714129605781995669202167⟩⟩)) else (if k < 22 then (if k < 21 then ⟨⟨992479530835814214192055041835998332923765, 992479535076054100366460376259981032979144⟩, ⟨122410673788977378639941989927475789631432, 122410676258724356865823040014676346726822⟩⟩ else ⟨⟨991709749712321623050243954274907734067413, 991709754178372744223492018752446697899721⟩, ⟨128498109289355066085008962857063461789051, 128498111908803262948233176571544843291545⟩⟩) else (if k < 23 then ⟨⟨990902631276614149830488054897335163897492, 990902635969845591916170845996184661019954⟩, ⟨134580706906227193581946416077117084386974, 134580709677899851691627093024901087712543⟩⟩ else ⟨⟨990058205916242863068651987144553559749656, 990058210838031217282656017802427261512080⟩, ⟨140658237633227409647736939560557587678769, 140658240559651423359089830028897067576966⟩⟩))) else (if k < 28 then (if k < 26 then (if k < 25 then ⟨⟨989176505423343425782456744183760852168528, 989176510575072794085244596475388180089960⟩, ⟨146730472654754891378435912348123718299379, 146730475738460810013187546805570563655113⟩⟩ else ⟨⟨988257562993439138999091207747122432992560, 988257568376501139857634162284769107688080⟩, ⟨152797183354589122289851021716720633888097, 152797186598111153568591194369229221091699⟩⟩) else (if k < 27 then ⟨⟨987301413224191148530562594644960834458981, 987301418839984923001840870658508453895083⟩, ⟨158858141324497163599104610655832888024749, 158858144730373177289143629345133010473277⟩⟩ else ⟨⟨986308092114095862050791777785771629877340, 986308097964028080188789411350358447753187⟩, ⟨164913118372833094888174565525265810687975, 164913121943604626670470787873161898094971⟩⟩)) else (if k < 30 then (if k < 29 then ⟨⟨985277637061129625515961704186526110873840, 985277643146614493104093592407608431261810⟩, ⟨170961886533129300385327782815009592354496, 170961890271341555944055870322348092923273⟩⟩ else ⟨⟨984210086861340709955283002288384890207012, 984210093183799975566202148968432673748795⟩, ⟨177004218072679277407368115532938739171628, 177004221980881136745703353634827916554100⟩⟩) else (if k < 31 then ⟨⟨983105481707388661643075596083088481589974, 983105488268251624027819109936209408091816⟩, ⟨183039885501111643824806537231283708759849, 183039889581855665810505490395869273834856⟩⟩ else ⟨⟨981963863187031070644804037611513765837092, 981963869987734586453246957920033831583762⟩, ⟨189068661578955021743413057877343026501784, 189068665834797448887775755024189423997644⟩⟩))))) else (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then ⟨⟨980785274281557814709372720967702260834992, 980785281323546306543969278148756576557664⟩, ⟨195090319326193474939115205465268099405531, 195090323759694238412918982586356899549693⟩⟩ else ⟨⟨979569759364172837457510616629576122208015, 979569766648898302262313076963446035293725⟩, ⟨201104632030812177938853717669682557679728, 201104636644534902828853781881448405959092⟩⟩) else (if k < 35 then ⟨⟨978317364198323521791379212099185615612508, 978317371727245539578335007330563968418590⟩, ⟨207111373257332995007779079089246717705330, 207111378053845005817375801753210553244520⟩⟩ else ⟨⟨977028135935977721423547594388528011843680, 977028143710563464338085998515965581790286⟩, ⟨213110316855339647683058845269140297236171, 213110321837211974080736741621909284878010⟩⟩)) else (if k < 38 then (if k < 37 then ⟨⟨975702123115848515394120779109772680876838, 975702131137572757122050966898888617487949⟩, ⟨219101236967992149886551012216459605641529, 219101242137799532705699321482547610841329⟩⟩ else ⟨⟨974339375661566752413007286256032872114714, 974339383931911877930760191323078649618615⟩, ⟨225083908040530190052668261501389387913190, 225083913400851087546398005064945595442369⟩⟩) else (if k < 39 then ⟨⟨972939944879801453829995482575781308736091, 972939953400257469500252467767049902036061⟩, ⟨231058104828765140123896523274059634165203, 231058110382181734478473889503728000404111⟩⟩ else ⟨⟨971503883458328145998401347875865952679890, 971503892230392690013163307595269083563016⟩, ⟨237023602407560371694623285234004957185236, 237023608156658575805144168339409344233662⟩⟩))) else (if k < 44 then (if k < 42 then (if k < 41 then ⟨⟨970031245464045194758479168286524318088596, 970031254489223547931640301881283856487983⟩, ⟨242980176179299560024160313575173524176029, 242980182126669024536095820779658810716798⟩⟩ else ⟨⟨968522086340938216724477404447573390529062, 968522095620743313635978532236095953714451⟩, ⟨248927601882342657092095367807796595842838, 248927608030576777712343104510878130704966⟩⟩) else (if k < 43 then ⟨⟨966976462907992644014100920776763607298984, 966976472443945084507747860281956973986588⟩, ⟨254865655599469215333361058170704987927017, 254865661951165140414442005011114562727548⟩⟩ else ⟨⟨965394433357054521011134293370755055626364, 965394443150682582048177473297742191324576⟩, ⟨260794113766308744166648733204760994078555, 260794120324067382567694542392064627481983⟩⟩)) else (if k < 46 then (if k < 45 then ⟨⟨963776057250639613701015547211858809750339, 963776067303479261571597711175580001686900⟩, ⟨266712753179757781918003265798248785809506, 266712759946183811146183827133904734439284⟩⟩ else ⟨⟨962121395519690914065152028155985730318127, 962121405833285816959741569618785253314226⟩, ⟨272621351006383366241592447879068277764059, 272621357984085240877638607917771347168807⟩⟩) else (if k < 47 then ⟨⟨960430510461284623962666925769118944635160, 960430521037186164905605100591242172859587⟩, ⟨278519684790812586651733576251617278332114, 278519691982402547063214937447246766766925⟩⟩ else ⟨⟨958703465736284704867983080493014015054609, 958703476576051995015284064433079848719845⟩, ⟨284407532464107903304260434996973779349966, 284407539872201984650283215825973567383159⟩⟩)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then ⟨⟨956940326366946081769117103563668653040365, 956940337472145974072670599497664882862300⟩, ⟨290284672352127916701206525041368649920824, 290284679979345958232201527396629356996185⟩⟩ else ⟨⟨955141158734466591464698603711836168431174, 955141170106673694705035457777009670908209⟩, ⟨296150883183873273540544882890008318267819, 296150891032838928196820689892134123308012⟩⟩) else (if k < 51 then ⟨⟨953306030576487767427473669247338563068932, 953306042217284460617265727073494050500327⟩, ⟨302005944099817394492340545092799360533827, 302005952173158138805082161280024560502259⟩⟩ else ⟨⟨951435010984544555328326043882621313728805, 951435022895521002488802268062771096929686⟩, ⟨307849634660221710254117583535312281375264, 307849642960568854552515830580447740343921⟩⟩)) else (if k < 54 then (if k < 53 then ⟨⟨949528170401464055237581136446311466361710, 949528182584218220550052814939311959499137⟩, ⟨313681734853435092821497144513652287801638, 313681743383423791749699239593623468402598⟩⟩ else ⟨⟨947585580618713388439474728711351829735653, 947585593074851051774173431482121277870818⟩, ⟨319502025104177169505204112548427954001937, 319502033866446432852780983681725945999711⟩⟩) else (if k < 55 then ⟨⟨945607314773696788711097738253307659506940, 945607327504831561535540526665483090545230⟩, ⟨325310286281805207832345485051518802637801, 325310295278997911681976518548920078885729⟩⟩ else ⟨⟨943593447347002019828798539723571229902022, 943593460354755361497905800532123626397981⟩, ⟨331106299708564260088410440392240557668523, 331106308943327158284491510469348030743306⟩⟩))) else (if k < 60 then (if k < 58 then (if k < 57 then ⟨⟨941544054159596222972863174867572025245163, 941544067445597457403065338645118382533059⟩, ⟨336889847167820256886707121670933566745806, 336889856642803992828592921685537207625156⟩⟩ else ⟨⟨939459212369971299605229459984892874724996, 939459225935857632334809772988466982233226⟩, ⟨342660710912275739793910612470615865817597, 342660720630134858557507491616857254505958⟩⟩) else (if k < 59 then ⟨⟨937339000471238937294951847212884352425110, 937339014318655472932883296594098386395241⟩, ⟨348418673672167923694026279605714788143658, 348418683635560884485456988669070222485941⟩⟩ else ⟨⟨935183498288175387862048380564573133257086, 935183512418775147927593825984876992030785⟩, ⟨354163518663448780238347992627458928542968, 354163528875037969183414958033352914239102⟩⟩)) else (if k < 62 then (if k < 61 then ⟨⟨932992786974216109102157828955265850988128, 932992801389660050257513369631977235740095⟩, ⟨359895029595946834405886653333093619485309, 359895040058398577679065630666467492947282⟩⟩ else ⟨⟨930766949008400383242042851430849322310986, 930766963710357415920315456954515856848068⟩, ⟨365612990681510366887235496006889339155214, 365613001397494944183936702904460179648194⟩⟩) else (if k < 63 then ⟨⟨928506068192266027159322787097255498937515, 928506083182413034590144243575611291383392⟩, ⟨371317186642131715704898829292035195385781, 371317197614323374060737923582709736498593⟩⟩ else ⟨⟨926210229646694311278836456865699753955750, 926210244926716168913926727616058225915491⟩, ⟨377007402718052371194713926577842784470627, 377007413949129339155540479244468335678564⟩⟩)))))) else (if k < 96 then (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then ⟨⟨923879519808705205932650472150456102023926, 923879535380294801273654644836094355661752⟩, ⟨382683424675848559196114842129247160626513, 382683436168493061342551256566509141478191⟩⟩ else ⟨⟨921514026428203075840871388884450698929244, 921514042293061328671805479229849430773854⟩, ⟨388345038816497008033594809856206274241022, 388345050573395279863843959490203379278218⟩⟩) else (if k < 67 then ⟨⟨919113838564672945236020213830418729318479, 919113854724508828262672220416807948334737⟩, ⟨393992031983420595617792913042906924366549, 393992044007262898792478109148201764952254⟩⟩ else ⟨⟨916679046583827458014715025368488011826857, 916679063040358017913358781069931156313698⟩, ⟨399624191570513573752132807448428956240764, 399624203863994211704939068443911002311516⟩⟩)) else (if k < 70 then (if k < 69 then ⟨⟨914209742154204659156711747615109706249638, 914209758909155038034502291554507568653869⟩, ⟨405241305530146067499847917421089135227558, 405241318095963401417738890547806906432150⟩⟩ else ⟨⟨911706018243716725502904526065024763555196, 911706035298820182772334926120373609975172⟩, ⟨410843162381147548246509756132859113340583, 410843175222004013423300042721378253338017⟩⟩) else (if k < 71 then ⟨⟨909167969116149775830615985081968590882954, 909167986473147710500426775530684505990561⟩, ⟨416429551216768979884804469548103571926376, 416429564335371102451872526581521667000543⟩⟩ else ⟨⟨906595690327614892006344374196909119233159, 906595707988256865391288036628051795847754⟩, ⟨422000261712623338351247564923823056645926, 422000275111681752389179798812219589270454⟩⟩))) else (if k < 76 then (if k < 74 then (if k < 73 then ⟨⟨903989278722950484833009887191618323487835, 903989296688994243684884095923745097694715⟩, ⟨427555084134604205558757828071469574201568, 427555097816833670593719961996499991485302⟩⟩ else ⟨⟨901348832432076140040587108032894024240752, 901348850705287640102961784533711384110664⟩, ⟨433093809346782139594498003949698699714146, 433093823314901558483135288341783235883559⟩⟩) else (if k < 75 then ⟨⟨898674450866298081695755632960877579686260, 898674469448451511684830207761840376927756⟩, ⟨438616228819278523889100833295361717767863, 438616243076010961095774180503325884632660⟩⟩ else ⟨⟨895966234714566392127777662501857258867278, 895966253607444198141816328427764145395732⟩, ⟨444122134636116598911303002234732917056744, 444122149184189299181473661777013861286514⟩⟩)) else (if k < 78 then (if k < 77 then ⟨⟨893224285939684129284151169535387873491409, 893224305145077039643955327320580527973144⟩, ⟨449611319503049380801074549038415291859134, 449611334345193788234655499529583100608623⟩⟩ else ⟨⟨890448707774468484240621745628702060623825, 890448727294175534763510292765833559043158⟩, ⟨455083576755364172224524939075361274203088, 455083591894315949753022757550590948122338⟩⟩) else (if k < 79 then ⟨⟨887639604717864123395797223231596294395860, 887639624553692683105576819797636882574341⟩, ⟨460538700365663371615156603279263944726406, 460538715804162420886433182746761284330597⟩⟩ else ⟨⟨884797082531008861680828683884860525379700, 884797102684774658956247645717027692861536⟩, ⟨465976484951621287858389057004472386846772, 465976500692411769532878179201297008617392⟩⟩)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then ⟨⟨881921248233251814909331715086244164733463, 881921268706778964073522735646289099280749⟩, ⟨471396725783716668379658178453000567225361, 471396741829547022841877611528203128711700⟩⟩ else ⟨⟨879012210098124181181855201051792392499731, 879012230893245209535283689232413560578113⟩, ⟨476799218792940649510771817092646280577210, 476799235146563617999977297863483603642317⟩⟩) else (if k < 83 then ⟨⟨876070077649262803042694165443510220880831, 876070098767818678342140608050936082076320⟩, ⟨482183760578479838934540196891830289963778, 482183777242652485098373374989765234032948⟩⟩ else ⟨⟨873094961656286663864621079843628100189178, 873094983100126822250737495154442156277854⟩, ⟨487550148415374240943962738338332507481997, 487550165392857972818950905562681499726038⟩⟩)) else (if k < 86 then (if k < 85 then ⟨⟨870086974130626473709109678006768949569411, 870086995901608848085101921267173118428257⟩, ⟨492898180262149736199406697302827450274454, 492898197555710328622177900417804019679352⟩⟩ else ⟨⟨867046228321307501675779957928139712652662, 867046250421298550539779371565918559785859⟩, ⟨498227654768424828625221748044684086571406, 498227672380832446078304687682125876793639⟩⟩) else (if k < 87 then ⟨⟨863972838710685813515036216802922676584492, 863972861141560550248735888085770185640089⟩, ⟨503538371282491373056062253544639240567457, 503538389216520592952146206407238601811084⟩⟩ else ⟨⟨860866921010138075032135375857587765939294, 860866943773780097648278073389131890113323⟩, ⟨508830129858868998222798993069445802574462, 508830148117298834631334859870593237036363⟩⟩))) else (if k < 92 then (if k < 90 then (if k < 89 then ⟨⟨857728592155705083559144465705094167412303, 857728615254006604910461174138413442491681⟩, ⟨514102731265832940658257672658520954130348, 514102749851446868478287150793110482590683⟩⟩ else ⟨⟨854557970303689191513358138755683676109572, 854557993738551069965567999063451379318926⟩, ⟨519355976992915006104085342739954040182612, 519355995908500985687191151169322874247842⟩⟩) else (if k < 91 then ⟨⟨851355174826205787796683863769622178906479, 851355198599537558368178254983935603765882⟩, ⟨524589669258377376011780198841661157452512, 524589688506727878239056243714322502743089⟩⟩ else ⟨⟨848120326306689004520198681827308919530475, 848120350420408910491044149998081521138891⟩, ⟨529803611016658977753287055131368505740759, 529803630600571009570233418873880082953205⟩⟩)) else (if k < 94 then (if k < 93 then ⟨⟨844853546535351818261471940728846456592167, 844853570991386843254378692598311137262382⟩, ⟨534997605965794138189521564758648847900564, 534997625888069268602775229387837541257717⟩⟩ else ⟨⟨841554958504600716779268391438169607395017, 841554983304886617315183124645166085652077⟩, ⟨540171458554803241288702125288594664560635, 540171478818247627828520403152896864585323⟩⟩) else (if k < 95 then ⟨⟨838224686404405103820830780823283931363886, 838224711550886442351824719992854019236146⟩, ⟨545324973991055111540400064122248556041137, 545324994598479527192819806817072099761629⟩⟩ else ⟨⟨834862855617621616361026207063412182730481, 834862881112251794783161356566760852324706⟩, ⟨550457958247600845975726463992341024320177, 550457979201820706588328253458540647510438⟩⟩))))) else (if k < 112 then (if k < 104 then (if k < 100 then (if k < 98 then (if k < 97 then ⟨⟨831469592715273530310161859852192853059094, 831469618560014823959030670004948830212616⟩, ⟨555570218070478818679017784283345816935096, 555570239374314210844230479741056998962650⟩⟩ else ⟨⟨828045025451785432418169436202280509912091, 828045051648609024549815310874584884417766⟩, ⟨560661560985990582761721789020832889781741, 560661582642266292181609010070459131938547⟩⟩) else (if k < 99 then ⟨⟨824589282760173337787059843058187469492081, 824589309311059354546998193771564886012108⟩, ⟨565731795307947395864879344488111006970323, 565731817319492936201355715089148367577677⟩⟩ else ⟨⟨821102494747190434080997360783874818814136, 821102521654127979964069236043963899223840⟩, ⟨570780730144887096362605146291238102127396, 570780752514536738577036407076309109165541⟩⟩)) else (if k < 102 then (if k < 101 then ⟨⟨817584792688428635193972091955135301653659, 817584819953415828997774781496806987430851⟩, ⟨575808175407261058555249736744294105628336, 575808198137853860741397154914239666386054⟩⟩ else ⟨⟨814036309023376128798798359490439642446006, 814036336648420140073449791977034376147760⟩, ⟨580813941814590956267434251395382166554559, 580813964908970793981710118951049653391638⟩⟩) else (if k < 103 then ⟨⟨810457177350431103857972107792495145251593, 810457205337548189854978328002085892121864⟩, ⟨585797840902595065402845775924845726074124, 585797864363610662495853188907383503547208⟩⟩ else ⟨⟨806847532421871845826719922458100138153285, 806847560773087388949727450798882439607577⟩, ⟨590759685030283837154522205536832029403139, 590759708860788797107858759961477859118526⟩⟩))) else (if k < 108 then (if k < 106 then (if k < 105 then ⟨⟨803207510138783388921303904223223252078839, 803207538856131934681531348243227903503316⟩, ⟨595699287387024474726297900412488869876820, 595699311589877312498609425387206077824559⟩⟩ else ⟨⟨799537247545940916461248463224847490974769, 799537276631466211940404368317903305106653⟩, ⟨600616461999574247588081664564986545329885, 600616486577638421974358640386611985258026⟩⟩) else (if k < 107 then ⟨⟨795836882826650101922565560894791114978054, 795836912282405134746072156358644364429610⟩, ⟨605511023739082278464652704628734283971887, 605511048695226224972768584152889287029272⟩⟩ else ⟨⟨792106555297544584960212710118219450787716, 792106585125591622783567927799442760446528⟩, ⟨610382788328059539444643935805619629534474, 610382813665156703693141201805420197802756⟩⟩)) else (if k < 110 then (if k < 109 then ⟨⟨788346405403340778271862114014875256149607, 788346435605751408782985030690079224198078⟩, ⟨615231572347316794793290605108731129233017, 615231598068245666434427055389833876811509⟩⟩ else ⟨⟨784556574711550202781528919515332603304127, 784556605290405374221946601624560648002306⟩, ⟨620057193242870229259310634251126335135511, 620057219350514376431385090700984567359274⟩⟩) else (if k < 111 then ⟨⟨780737205907149550220641201133735335637607, 780737236864539612428387812219051327523064⟩, ⟨624859469332814501882905911116076389891855, 624859495830062606195889299363192785359389⟩⟩ else ⟨⟨776888442787208673775673770230331778828449, 776888474125233419752785738163736545614378⟩, ⟨629638219814162966538285174548752210051836, 629638246703908858596789718228560413153227⟩⟩)))) else (if k < 120 then (if k < 116 then (if k < 114 then (if k < 113 then ⟨⟨773010430255476709055452305047978634913652, 773010461976245417062956338585129334088155⟩, ⟨634393264769654801680262968525550078460960, 634393292054797497147889087034328753137085⟩⟩ else ⟨⟨769103314316926529207603980777450431049503, 769103346422558005390907773878416163171023⟩, ⟨639124425174528793010338848087772276200382, 639124452857972529219446239901324572737159⟩⟩) else (if k < 115 then ⟨⟨765167242072257739582326397427389626667291, 765167274564880361129934965878081732792433⟩, ⟨643831522903263514033159695228541962823199, 643831550987917787144116031120543935668309⟩⟩ else ⟨⟨761202361712358418902609095840813426409762, 761202394594110177741102854728036063557098⟩, ⟨648514380736283650739368379374743454672070, 648514409225063253453336021948619244534475⟩⟩)) else (if k < 118 then (if k < 117 then ⟨⟨757208822512725815453212549453811735672426, 757208855785754362481436462736394218704140⟩, ⟨653172822366632217925496443889928134218590, 653172851262457277754824652501458947505212⟩⟩ else ⟨⟨753186774827846208346029745336423003928207, 753186808494308898211456160861995170770034⟩, ⟨657806672406608415945719027114641932550667, 657806701712404434046016201279549364710679⟩⟩) else (if k < 119 then ⟨⟨749136370085534145456867142255686712928977, 749136404147598081877108267848804078101092⟩, ⟨662415756394370877983908485934080081856638, 662415786113068768551876146460518992557556⟩⟩ else ⟨⟨745057760781231271158127033274058406211680, 745057795241073352790586412722142066129533⟩, ⟨666999900800506059237450477717635898756790, 666999930935042189478567883858561696081796⟩⟩))) else (if k < 124 then (if k < 122 then (if k < 121 then ⟨⟨740951100472264958493294562991990599714593, 740951135332071925355960375640608210362193⟩, ⟨671558933034561520716673514464447894586933, 671558963587877751386829068135568100670227⟩⟩ else ⟨⟨736816543772066961952472574310483441956041, 736816579034035442398869109312694605520918⟩, ⟨676092681451543861685440820469531737845895, 676092712426587588210613715817108629658059⟩⟩) else (if k < 123 then ⟨⟨732654246344352308513409110133026959697337, 732654282010688866764736356946842162279319⟩, ⟨680600975358381056099411940615264531927936, 680601006758105250277514879742226877679028⟩⟩ else ⟨⟨728464364897258646109469101753236946635443, 728464400970179830346974053018866228893285⟩, ⟨685083645020348949738650850647788587708039, 685083676847712202027652064919994061717569⟩⟩)) else (if k < 126 then (if k < 125 then ⟨⟨724247057177446270174757176326277353837862, 724247093659178661195394158557143698622813⟩, ⟨689540521667461676080586856895013747733665, 689540553925428238477037148761383012410570⟩⟩ else ⟨⟨720002481964159050397046559997492135322613, 720002518856939310835497692366542589288323⟩, ⟨693971437500825750317773539322451274580107, 693971470192365579829871592808128876099859⟩⟩) else (if k < 127 then ⟨⟨715730799063246481281254002926428810526424, 715730836369321405401394735606916973624097⟩, ⟨698376225698957602292388244140322471398855, 698376258827046405011725043931832916381719⟩⟩ else ⟨⟨711432169301147081589867084430280959362125, 711432207022773645648775686246995949202854⟩, ⟨702754720424064310495918684866109983713868, 702754753991683586272049535028269439879249⟩⟩))))))) else (if k < 192 then (if k < 160 then (if k < 144 then (if k < 136 then (if k < 132 then (if k < 130 then (if k < 129 then ⟨⟨707106754518833369181923064561781195242460, 707106792658278782369546915918012838067234⟩, ⟨707106756828287300667942239205861908392258, 707106790838424388389942583884362336081201⟩⟩ else ⟨⟨702754717565718639218802845443948600740420, 702754756125260395176408447408951991937532⟩, ⟨711432171059908773922265371590232520946875, 711432205515556897411434392399517009553034⟩⟩) else (if k < 131 then ⟨⟨698376222293525775143185125508885410246098, 698376261275451704063732860382198267403273⟩, ⟨715730800269520630731902770746634576361165, 715730835173678945249786569763917749535550⟩⟩ else ⟨⟨693971433550118323266950329471536312497704, 693971472956726644580549202890499825036628⟩, ⟨720002482616155658516385438156724585191821, 720002517971829297892299512389584281214418⟩⟩)) else (if k < 134 then (if k < 133 then ⟨⟨689540517173294063224577558632390333143309, 689540557006893438872189419168270073475853⟩, ⟨724247057273380751995640935268059154465372, 724247093083580876377879608990566414658995⟩⟩ else ⟨⟨685083639984541307960587139371059635350486, 685083680247450896259164209382270175504428⟩, ⟨728464364435351936904133804310534907684917, 728464400703095781139062310632867525012718⟩⟩) else (if k < 135 then ⟨⟨680600969782758168322793191110060829926103, 680601010477307678425047153207569392325230⟩, ⟨732654245322830969097036001717507080798561, 732654282051141891740268995033724822492564⟩⟩ else ⟨⟨676092675337935018727492158460005694019642, 676092716466464765679507526113840380546229⟩, ⟨736816542189163282526861881494795428050921, 736816579381070815490740318916118892091456⟩⟩))) else (if k < 140 then (if k < 138 then (if k < 137 then ⟨⟨671558926384800401748171958778361365765087, 671558967949661362148091018183522605088090⟩, ⟨740951098326217061024195372304277985330314, 740951135984756959865781925709854155477385⟩⟩ else ⟨⟨666999893616430610855830124244554928238386, 666999935619984479116851368402219519925799⟩, ⟨745057758070283210279803719328833876845099, 745057796198497505133625171137516943330530⟩⟩) else (if k < 139 then ⟨⟨662415748677823191906486242184931465107744, 662415791122442437127432928077812244543111⟩, ⟨749136366807936007897517403931366134698282, 749136405408873055057290840007311073113682⟩⟩ else ⟨⟨657806664159434605329912633283419950089747, 657806707047502528776642879874156609228096⟩, ⟨753186770981854210867704187529523258452742, 753186810058568745021292230678104036045689⟩⟩)) else (if k < 142 then (if k < 141 then ⟨⟨653172813590682292322936410038643003857747, 653172856924593085523881119443317928385294⟩, ⟨757208818096602401299920912930872617837441, 757208857652155588421769741122232965404609⟩⟩ else ⟨⟨648514371433411389690835025891542797324801, 648514415215570193149964853327538261597938⟩, ⟨761202356724372352750333685794814180465765, 761202396761831843655656151478798388699722⟩⟩) else (if k < 143 then ⟨⟨643831513075326339311305702242944250213187, 643831557308149301841843323076634187598644⟩, ⟨765167236510684200984698989434720980388645, 765167277033124185549673800997513831871699⟩⟩ else ⟨⟨639124414823387639517186596278698607152951, 639124459509301978199395621563722199714190⟩, ⟨769103308180047204531038487838999437793202, 769103349190548466583305132318975270612253⟩⟩)))) else (if k < 152 then (if k < 148 then (if k < 146 then (if k < 145 then ⟨⟨634393253897173987006494485955914844396912, 634393299038618047772891562121426345183135⟩, ⟨773010423541579881897561768164002601504356, 773010465043229854781299646718450738718754⟩⟩ else ⟨⟨629638208422210059191370689049451025800148, 629638254021633378042722583738810604131685⟩, ⟨776888435494589313860836784369834905144428, 776888477490482136680725899597771117352720⟩⟩) else (if k < 147 then ⟨⟨624859457423260188191144842583131038836465, 624859503483123553046627667930660105444688⟩, ⟨780737198034109400766619705367282736626983, 780737240527345975314989183384836395972858⟩⟩ else ⟨⟨620057180817588178958886343289587383798918, 620057227340363692143799501034579963659887⟩, ⟨784556566256397866331076361323966426027172, 784556609250085914702556112402208349445054⟩⟩)) else (if k < 150 then (if k < 149 then ⟨⟨615231559408183525305467341049083401187803, 615231606396354666679910291705241076798069⟩, ⟨788346396364391800983298340191513031060204, 788346439861645923881298260752424924963487⟩⟩ else ⟨⟨610382774876954278850261195542647471712700, 610382822333015969582196757255186147288390⟩, ⟨792106545673121539350979537052334778532008, 792106589677063275090329833833302464422940⟩⟩) else (if k < 151 then ⟨⟨605511009777886827183098621315296197986383, 605511057704345494169242193939575295224086⟩, ⟨795836872615082668059814832173355441299945, 795836917128840552269910307376511213330837⟩⟩ else ⟨⟨600616447530172838767953089276655967373729, 600616495929546479705942976498462964718428⟩, ⟨799537236745565961593552509175931018786761, 799537281772275587626352984384336215498664⟩⟩))) else (if k < 156 then (if k < 154 then (if k < 153 then ⟨⟨595699272411303633354980517842862455748473, 595699321286121882470300385733369320273822⟩, ⟨803207498747945045545616673043316091292631, 803207544290749125592865150585880454163442⟩⟩ else ⟨⟨590759669550132237893949333963469015732298, 590759718902936432325089799128068286978885⟩, ⟨806847520438921588184755652656739763133689, 806847566500970015108785316918505699231375⟩⟩) else (if k < 155 then ⟨⟨585797824919903389158719439494987176557646, 585797874753246636004081824846227202232985⟩, ⟨810457164773727822856207253601500771769529, 810457211358177732738718002492146290979768⟩⟩ else ⟨⟨580813925331251745499216676628304505076561, 580813975647698989529278108705317276337384⟩, ⟨814036295851286205346341561350090372471487, 814036342961302040759536430753986822416391⟩⟩)) else (if k < 158 then (if k < 157 then ⟨⟨575808158425168571334257612459732647699416, 575808209227296663372532862051076356626197⟩, ⟨817584778919326011952586299923018906692043, 817584826558079585957067902457788700925181⟩⟩ else ⟨⟨570780712665937159185562794394052016392456, 570780763956334925161914582923839470834027⟩, ⟨821102480379456685621597766417905927526562, 821102528550127246495434711230151713825378⟩⟩) else (if k < 159 then ⟨⟨565731777334037255230310375628517821723112, 565731829115305565910176284268032278288183⟩, ⟨824589267792197739147051051694568317188247, 824589316497972035850434245332412487462758⟩⟩ else ⟨⟨560661542519018755516581859584436456242057, 560661594793770596909702487289027312219871⟩, ⟨828045009881965026054025313260264509932268, 828045059126037374433944063899817448352861⟩⟩))))) else (if k < 176 then (if k < 168 then (if k < 164 then (if k < 162 then (if k < 161 then ⟨⟨555570199112344941142993726940249252970069, 555570251883205485595243348524971009669008⟩, ⟨831469576542013191439691708516008422830428, 831469626327585541179069668006306440622274⟩⟩ else ⟨⟨550457938800205521850649330661485000279380, 550457992069812199822587007564476966712128⟩, ⟨834862838839334116689811377070594060334929, 834862889169616119005552558428518259491594⟩⟩) else (if k < 163 then ⟨⟨545324954056299758612241495214592829658312, 545325007827302331148017390705363416494913⟩, ⟨838224669019511173647356465768407957735147, 838224719897720249741761868937405268647467⟩⟩ else ⟨⟨540171438134589936929644940027013134224158, 540171492409650568819913488253369803685823⟩, ⟨841554940511529105473316241609643707870953, 841554991940890515743342008535714044269718⟩⟩)) else (if k < 166 then (if k < 165 then ⟨⟨534997585062025463667616551796940062496797, 534997639843818797310125127190104988436668⟩, ⟨844853527932539353110380196649706703963399, 844853579916286267119218699073303443515427⟩⟩ else ⟨⟨529803589631237861357228628190516353502290, 529803644922451091318767459328855265907928⟩, ⟨848120307092580647937637816972418739756264, 848120359633954215153113657840070317490037⟩⟩) else (if k < 167 then ⟨⟨524589647393206934998353866246811607342974, 524589703196539883281770137285524955236183⟩, ⟨851355154999254692888637209972671330830231, 851355208101504114192920793097949370812931⟩⟩ else ⟨⟨519355954649898387475859820192433324593400, 519356010968063579495856204375563315974857⟩, ⟨854557949862356755996038651179311587430292, 854558003528739355971190744796182691949713⟩⟩))) else (if k < 172 then (if k < 170 then (if k < 169 then ⟨⟨514102708446873160779113942947127682057367, 514102765282595902050569217510496897500188⟩, ⟨857728571098461002023620662493784522680488, 857728625332242302017492251719597219253764⟩⟩ else ⟨⟨508830106565868781278907682365368271405683, 508830163921887234821474583300910617600809⟩, ⟨860866899335460389550481557281349702794795, 860866954139914181527504249321219903354760⟩⟩) else (if k < 171 then ⟨⟨503538347517352988369939349103543452994180, 503538405396418252832692438778415701440113⟩, ⟨863972816417060962582864326374129391864620, 863972871795469383764277641639092639141051⟩⟩ else ⟨⟨498227630533049926830510924244405122252642, 498227688937926115340434965748975035024110⟩, ⟨867046205407230367486052890166570287594888, 867046261362883975784125943436678243306554⟩⟩)) else (if k < 174 then (if k < 173 then ⟨⟨492898155558439184284054343680101134298728, 492898214491903504022181504019316750231298⟩, ⟨870086950594600427752178460759721202951672, 870087007130798278002994810198714990827715⟩⟩ else ⟨⟨487550123245227956169469192375409091491003, 487550182710070788678491333225330760169786⟩, ⟨873094937496823610849471159848365087152384, 873094994616873331848856979173446557229826⟩⟩) else (if k < 175 then ⟨⟨482183734943796621638987673483810974275621, 482183794942821603866188034221672471612391⟩, ⟨876070052864883223134429000646398767727633, 876070110572101095481616212186090619514187⟩⟩ else ⟨⟨476799192695618014803346093657131821897320, 476799253231642120882712827756925030650257⟩, ⟨879012184687357170550488508559223643441838, 879012242985068205304116103411884916541080⟩⟩)))) else (if k < 184 then (if k < 180 then (if k < 178 then (if k < 177 then ⟨⟨471396699225650676734397237301304733298919, 471396760301504300511799530990610846321883⟩, ⟨881921222194635124585003035992639819738821, 881921281086173142736071503151800470445706⟩⟩ else ⟨⟨465976457934706374614907602672457125683384, 465976519553233412920233484998479322986603⟩, ⟨884797055863088934710600402067627183166433, 884797115351796647477005992338247553682992⟩⟩) else (if k < 179 then ⟨⟨460538672891792175394110659828131006555782, 460538735055850112064284107015393710321160⟩, ⟨887639577419196130297234810975779148813112, 887639637508425220244522274904573432675449⟩⟩ else ⟨⟨455083548826427362265595588748974641886816, 455083611538887352922409133987114183386979⟩, ⟨890448679843616356747402801088521278558121, 890448740536727559740387264114793953483587⟩⟩)) else (if k < 182 then (if k < 181 then ⟨⟨449611291120935483231264296952619178051246, 449611354384682440817982080574693695208734⟩, ⟨893224257375220592378992755988363834024847, 893224318675583780368913529739034955636849⟩⟩ else ⟨⟨444122105802711821951352239842606735113423, 444122169620644503032057275292440941343940⟩, ⟨895966205515072994358015553525833031618776, 895966267426067259009896930785584107477138⟩⟩) else (if k < 183 then ⟨⟨438616199536466582005845424105642697520262, 438616263911497673831523813202411109130072⟩, ⟨898674421030365223766953307476465220254377, 898674483555378960931859751023821724489636⟩⟩ else ⟨⟨433093779616444076607002126277265574152221, 433093844551500284952376034127820809894272⟩, ⟨901348801958303101683596721004897588345069, 901348865100734096720482334386680958680441⟩⟩))) else (if k < 188 then (if k < 186 then (if k < 185 then ⟨⟨427555053958618216706068879390755097677365, 427555119456640354481209275941666716268969⟩, ⟨903989247609945449939951962063776272415008, 903989311373200963891816724659332403279171⟩⟩ else ⟨⟨422000231092864591329632158618666144246231, 422000297156807667970401651352642988127780⟩, ⟨906595658573994972031017618225678609619267, 906595722961491828660095578810784259641334⟩⟩) else (if k < 187 then ⟨⟨416429520155109434862336335463680628384197, 416429586787942746503731857206677149324010⟩, ⟨909167936720541031448893415007850303909029, 909168001735705705135610868654931236686298⟩⟩ else ⟨⟨410843130879455776862891689314265655987999, 410843198084162997299376367613396713229818⟩, ⟨911705985204754186528717005374994154454862, 911706050851022891039171629116549103260624⟩⟩)) else (if k < 190 then (if k < 189 then ⟨⟨405241273590287070859360802764733175708955, 405241341369866343296294023912050757463302⟩, ⟨914209708470532342709265074358171057926288, 914209774751351120835990068795963089366458⟩⟩ else ⟨⟨399624159194348599417615179711080112541586, 399624227551812629017909672318866663602913⟩, ⟨916679012254098384932631867429600536507880, 916679079172923199013422345601738412388433⟩⟩) else (if k < 191 then ⟨⟨393991999172806953613564489782067750411598, 393992068111183100843719190961827635117521⟩, ⟨919113803587549154734143463077874809932650, 919113871147845978053735645614472510825884⟩⟩ else ⟨⟨388345005573287885865246957466133587986655, 388345075095618260644924490231883335353846⟩, ⟨921513990802355638405510893004557362113047, 921514059007600547484918111131983568535565⟩⟩)))))) else (if k < 224 then (if k < 208 then (if k < 200 then (if k < 196 then (if k < 194 then (if k < 193 then ⟨⟨382683391001892835895100000259836346109645, 382683461111234392554437784878313155971617⟩, ⟨923879483532814234451100599584060944725230, 923879552386493502229423676106286054694066⟩⟩ else ⟨⟨377007368615194430395674621967803138539592, 377007439314619063444538967731305551233750⟩, ⟨926210192719448970399037552367438160570965, 926210262225059160312580826595747189746508⟩⟩) else (if k < 195 then ⟨⟨371317152112211257763685054521189858575655, 371317223404805898477098032946206642375241⟩, ⟨928506030612364540875585279344961663757932, 928506100773412601839123366306117084227227⟩⟩ else ⟨⟨365612955726362220047566910001676803295167, 365613027615228933871556396887346391558819⟩, ⟨930766910774550040702798576104923252016017, 930766981594553402997852904481238106724941⟩⟩)) else (if k < 198 then (if k < 197 then ⟨⟨359894994217400765022623276789895722393401, 359895066705656849804767270039617779762976⟩, ⟨932992748085133268635749027062556809117806, 932992819567619940710747285460515315109520⟩⟩ else ⟨⟨354163482863329302065339821014548771909319, 354163555954107387114296994772571339408467⟩, ⟨935183458742585479216610818766353917790769, 935183530891094145403816657335387565675564⟩⟩) else (if k < 199 then ⟨⟨348418637452294106244518517249602807797343, 348418711148742252222857961878871982182453⟩, ⟨937338960267876462088494580790881649240408, 937339033085956581242609266189439224666392⟩⟩ else ⟨⟨342660674274461015781487041628477428309235, 342660748579742815436151264509138774449055⟩, ⟨939459171507579829982059916093654391196929, 939459244998791735045412123601351742178552⟩⟩))) else (if k < 204 then (if k < 202 then (if k < 201 then ⟨⟨336889810113872228754759458658667433330342, 336889885031166908489515983876993423127701⟩, ⟨941544012636928398462552470117767653336190, 941544086804843396961807018602535861428731⟩⟩ else ⟨⟨331106262240284505636126395017538214608434, 331106337772787027930384701907364163159126⟩, ⟨943593405162819542403928258152860987532585, 943593480011020017883259352909829064898871⟩⟩) else (if k < 203 then ⟨⟨325310248400989084945212628052113328314368, 325310324551910251623604710415761203421623⟩, ⟨945607271926770416040075779594635715200707, 945607347458849930435765226075035799825730⟩⟩ else ⟨⟨319501986812613619998030566735445656870070, 319502063585180176355175077585321320314187⟩, ⟨947585537107822925330754288780282914311489, 947585613327386322292190178226872504906239⟩⟩)) else (if k < 206 then (if k < 205 then ⟨⟨313681696152906445401953547165757378647418, 313681773550361185186845319174127409198363⟩, ⟨949528126225398343271663397648633347643780, 949528203136061852433729944958801523533296⟩⟩ else ⟨⟨307849595552503482614807718597222785582755, 307849673578105353879296419309031626433271⟩, ⟨951434966142101460673973730492308696232852, 951435043747492802885838266557893802588207⟩⟩) else (if k < 207 then ⟨⟨302005904586678094539410512236953862476012, 302005983243702306355254306683994752357952⟩, ⟨953305985066474166838609255416731384463702, 953306063370232660353927842064280401933191⟩⟩ else ⟨⟨296150843267074199766842654856975818508514, 296150922558812329815845007712518729477671⟩, ⟨955141112555698356454507648336471926792739, 955141191561475024088086395143823325609783⟩⟩)))) else (if k < 216 then (if k < 212 then (if k < 210 then (if k < 209 then ⟨⟨290284632033422957712005243256441261581315, 290284711963183060753765399294992069912406⟩, ⟨956940279518248060957923921312002790669722, 956940359229705738213888841344255287349492⟩⟩ else ⟨⟨284407491745243336503559804659832539949667, 284407572316350053725390041250730031756761⟩, ⟨958703418216490704501512738697192936136128, 958703498637304148678056885931907166775382⟩⟩) else (if k < 211 then ⟨⟨278519643673526876097154244324746564641647, 278519724889321545350739694210744568939067⟩, ⟨960430462269237386597354378620629510069280, 960430543403093386873147064870089287668227⟩⟩ else ⟨⟨272621309492406959675878279089626287372204, 272621391356247726605277977008702070082642⟩, ⟨962121346654242095417206058915764264425702, 962121428504839583924565153761927613874576⟩⟩)) else (if k < 214 then (if k < 213 then ⟨⟨266712711270812906985145971367489293977825, 266712793786074837050756785400440343721465⟩, ⟨963776007710649757655992082077566321011442, 963776090281699921545936757078652238514503⟩⟩ else ⟨⟨260794071464109203820648352998166379161692, 260794154634184395223776622105040540857555⟩, ⟨965394383141393032790820573386686237532788, 965394466436619427295138362965941005288013⟩⟩) else (if k < 215 then ⟨⟨254865612905720182447634347809280259943970, 254865696734017879960343362099655862170977⟩, ⟨966976412015537761497558966859651103417170, 966976496038676423993037684226591680385899⟩⟩ else ⟨⟨248927558798740468277542196504276809799176, 248927643288687177982467127621621301212439⟩, ⟨968522034770576979920142181363009873655187, 968522119525376545000134049932351258345455⟩⟩))) else (if k < 220 then (if k < 218 then (if k < 217 then ⟨⟨242980132707531508663895734585252886317551, 242980217862571113608741251432248263184523⟩, ⟨970031193214673413424253842367840699041999, 970031278704895228982756182825527950344027⟩⟩ else ⟨⟨237023558549304500203379997388409332670552, 237023644372898376974839588542936765260139⟩, ⟨971503830528850365406739036545530849249884, 971503916758268609740192988366135099832697⟩⟩) else (if k < 219 then ⟨⟨231058060585690031440098997647933449246508, 231058147081317167661958967489575761101678⟩, ⟨972939891269130918675003907417765364329028, 972939978241532718607029962671481904840312⟩⟩ else ⟨⟨225083863414294758371175860467915109717882, 225083950585451871131391072530135967819449⟩, ⟨974339321368625368856659761598852006710877, 974339409087810918890966349715190688316933⟩⟩)) else (if k < 222 then (if k < 221 then ⟨⟨219101191960245430640062977526027099360706, 219101279810447085851615687193978842363240⟩, ⟨975702068139566811248703990910642713597560, 975702156609349493755422977112601456340647⟩⟩ else ⟨⟨213110271467720586780169076017187808200004, 213110360000499319480546626696364969267262⟩, ⟨977028080275294804467523645749716315617690, 977028169499501310908244394567017725462993⟩⟩) else (if k < 223 then ⟨⟨207111327491470237335663158127864165054935, 207111416710376672929814911712189858410259⟩, ⟨978317307852187036215886428082767533790662, 978317397834657489412678038133146157084960⟩⟩ else ⟨⟨201104585888323855138564674842271535756692, 201104675796926831590223310015999289113866⟩, ⟨979569702331538918440774608245091645061367, 979569793076126995894504046783488388604212⟩⟩))))) else (if k < 240 then (if k < 232 then (if k < 228 then (if k < 226 then (if k < 225 then ⟨⟨195090272808686992461458026681377206862993, 195090363410573683437735268608453140081529⟩, ⟨980785216561391041116346202361637593380924, 980785308071964099379618359390669430263629⟩⟩ else ⟨⟨189068614688026845193360959196946422725298, 189068705986802884167552902802002910793696⟩, ⟨981963804778304415849400867655473407299773, 981963897058743615959465011126244406641700⟩⟩) else (if k < 227 then ⟨⟨183039838238347084602414521514270783305410, 183039930237636689919976979165799676543942⟩, ⟨983105422609083442470411471800857651700652, 983105515663283876447397219077992855218314⟩⟩ else ⟨⟨177004170439652277653131314569781524842297, 177004263143098378565811058869673757382909⟩, ⟨984210027072446533741382162937317930514957, 984210120904317352157246890730378526724784⟩⟩)) else (if k < 230 then (if k < 229 then ⟨⟨170961838531402217237923558947142778734729, 170961931942666580911056943849952073580179⟩, ⟨985277576580644335282435907367085329882290, 985277671194108875906024504224043825070050⟩⟩ else ⟨⟨164913070003956484062518302366644558788256, 164913164126719843560534532341800455964870⟩, ⟨986308030941025479792044678740693700827702, 986308126340021397315681702447156838736271⟩⟩) else (if k < 231 then ⟨⟨158858092590009562292639561437738874735798, 158858187427971745547831840200592511401602⟩, ⟨987301351357549816611119492967530513044795, 987301447546029213464173131294630490331137⟩⟩ else ⟨⟨152797134256016831424982504812796951027477, 152797229812896891194636433644891008532732⟩, ⟨988257500432249059658700918082563924399951, 988257597414178617913577666781145468822190⟩⟩))) else (if k < 236 then (if k < 234 then (if k < 233 then ⟨⟨146730423193611757189009545531777971875532, 146730519473148102006004457753149908040723⟩, ⟨989176442166634798746659095210201378637066, 989176539945995913122707763470905865765508⟩⟩ else ⟨⟨140658187811014604617449486357531940511498, 140658284816965130739474900477283833917573⟩, ⟨990058141963053821262551152187081391385383, 990058240543842733233374684494530203901411⟩⟩) else (if k < 235 then ⟨⟨134580656724432996742566178076738893496664, 134580754460575221105122228912707850164237⟩, ⟨990902566625990693193518563982515675124690, 990902666012218626203212229913979588292775⟩⟩ else ⟨⟨128498058749454642682270489930311147022749, 128498157219585836860648055941730804512515⟩, ⟨991709684363317550449762827291442480460184, 991709784559010846243617578880730508334613⟩⟩)) else (if k < 238 then (if k < 237 then ⟨⟨122410622892432559174967194881659940457523, 122410722100369884360430482494642096584999⟩, ⟨992479464787491053433640011743392853024858, 992479565796691309508870243091430962381941⟩⟩ else ⟨⟨116318578341863109904645540602843020754123, 116318678291443752900067113828938176337299⟩, ⟨993211878916696459789688498730115360879829, 993211980743460667971764066144718331393916⟩⟩) else (if k < 239 then ⟨⟨110222154459757187228128169475538561099131, 110222255154838497468353827037385246325766⟩, ⟨993906899175938772261874625864139275538433, 993907001824339458412057800510418517088178⟩⟩ else ⟨⟨104121580773004861174577486931893471863673, 104121682217464488776825990833126881786689⟩, ⟨994564499398080920576933061622405992836738, 994564602872206285436642092027446387073656⟩⟩)))) else (if k < 248 then (if k < 244 then (if k < 242 then (if k < 241 then ⟨⟨98017086964733820833311836596312527395738, 98017189162469855682942287028857473476684⟩, ⟨995184654824828938266817520828786363609011, 995184759128782999444459681182771921490768⟩⟩ else ⟨⟨91908902865661933479696662926783537335376, 91909005820593045356704296028123311858246⟩, ⟨995767342107664097338887819080807544242228, 995767447245566832444826212692574935194165⟩⟩) else (if k < 243 then ⟨⟨85797258445444247010339428232454290579502, 85797362161509826761968786926536358079059⟩, ⟨996312539308721965699466119418225971982557, 996312645284709456634806096504992093877728⟩⟩ else ⟨⟨79682383804014761468023063078740052988281, 79682488285175063232915858502353048409273⟩, ⟨996820225901618354234723361276938857322227, 996820332719842932639626198092247310816591⟩⟩)) else (if k < 246 then (if k < 245 then ⟨⟨73564509162923295633753290688786512551601, 73564614413159580123076833973472093694058⟩, ⟨997290382772222122452431044138324824754464, 997290490436852516319684517873528036672373⟩⟩ else ⟨⟨67443864856667774847962862304417567999140, 67443970879982453688993705212705325711928⟩, ⟨997722992219374813588858483425698673758523, 997723100734596295048456165970886690494717⟩⟩) else (if k < 247 then ⟨⟨61320681324022266395303618940929549279223, 61320788124439047542969998512871708361429⟩, ⟨998118037955557092086936037191819629591014, 998118147325571626367439522332310087197680⟩⟩ else ⟨⟨55195189099361088947558865246579218394858, 55195296680925123169474703673750389794196⟩, ⟨998475505107501958354665250817397015236775, 998475615336528353927146125399968190428380⟩⟩))) else (if k < 252 then (if k < 250 then (if k < 249 then ⟨⟨49067618803979322707017775520190891865592, 49067727170757351147570343412650538787357⟩, ⟨998795380216754717716561976728376863448531, 998795491309028777626943148393610172455544⟩⟩ else ⟨⟨42938201137410047028164885409270319589136, 42938310293490549857247795947253692685330⟩, ⟨999077651240179682475592854901561745709372, 999077763199954356871231858789244035489524⟩⟩) else (if k < 251 then ⟨⟨36807166868738632418746053475621495614369, 36807276818231978570759018140408797187295⟩, ⟨999322307550413588008533612800271015750869, 999322420381959127864913738846133361547297⟩⟩ else ⟨⟨30674746827914413932172965946033637039998, 30674857574953011940939711109756463632439⟩, ⟨999529339936265705823863955616695254339393, 999529453643869817877282468331268461531013⟩⟩)) else (if k < 254 then (if k < 253 then ⟨⟨24541171897060073061817130208154934866683, 24541283445798522997103049344213171885945⟩, ⟨999698740603064638518142837506401757837494, 999698855191032641410309203129007640607535⟩⟩ else ⟨⟨18406673001779055334017646145112009262662, 18406785356394301845359146321184348928921⟩, ⟨999830503172951783574204075896560396234304, 999830618645606765214684969226146000612317⟩⟩) else (if k < 255 then ⟨⟨12271481102461350870581611078330412058474, 12271594267152837344169706242311660401685⟩, ⟨999924622685121454952400016593362093217409, 999924739046804431104871953297923025514173⟩⟩ else ⟨⟨6135827185587965253189019552860183162269, 6135941164577789087580528455987605827376⟩, ⟨999981095596007653434424681458748441804401, 999981212851077727532719412949599472712286⟩⟩)))))))) else (if k < 384 then (if k < 320 then (if k < 288 then (if k < 272 then (if k < 264 then (if k < 260 then (if k < 258 then (if k < 257 then ⟨⟨-57744965591928576857000424426751138, 57052567477077883867965990940298152⟩, ⟨999999919779417478687891921363525942694676, 1000000037932252002887844240091037529361079⟩⟩ else ⟨⟨-6135942676626484975862358408422174644965, -6135827056282283493553744321217228924981⟩, ⟨999981094526611172254256371437252474321548, 999981213581605915501885265623400431537816⟩⟩) else (if k < 259 then ⟨⟨-12271596598049188223628143914777902289901, -12271480148148509467218045475289473766269⟩, ⟨999924620545715228754821628572221651214899, 999924740508511700048466786664787756463498⟩⟩ else ⟨⟨-18406788505362356087172967196811784993956, -18406671219129166254444363248808420806930⟩, ⟨999830499962915375656343061823809858164978, 999830620839188819310514026881994899470795⟩⟩)) else (if k < 262 then (if k < 261 then ⟨⟨-24541287412089459029246780558536816380289, -24541169282716886294395510244476261135331⟩, ⟨999698736321770435022016632255628811806454, 999698858117229989956115667398577884423832⟩⟩ else ⟨⟨-30674862357845294970560276491688058935077, -30674743378495467934269599393236635983841⟩, ⟨999529334583078909019065554121374879313619, 999529457303467774947950008030355582288967⟩⟩) else (if k < 263 then ⟨⟨-36807282417031518417482213936289521807801, -36807162580835403393370169001378828896299⟩, ⟨999322301124692207146534313363271981405660, 999322424775787812045259266708674283235349⟩⟩ else ⟨⟨-42938316707530859890632442400987809230228, -42938196007588097018555258984021669596300⟩, ⟨999077643741274522214928403240462543495306, 999077768328888691065617690554481314719580⟩⟩))) else (if k < 268 then (if k < 266 then (if k < 265 then ⟨⟨-49067734399399708321966809495971919770440, -49067612828778446498618631462672565504281⟩, ⟨998795371644009364118194384158112529748427, 998795497173988488947035528493292863566633⟩⟩ else ⟨⟨-55195304723558729149583795377011610682020, -55195182275295459766789761118359390475852⟩, ⟨998475495460252762446838576740356042881715, 998475621938477973659244849251514747806945⟩⟩) else (if k < 267 then ⟨⟨-61320796980481190913437936691014952844446, -61320673647580580394494212419492382314196⟩, ⟨998118027233133150998870416027411027079536, 998118154665520490020901141178317222655986⟩⟩ else ⟨⟨-67443980548878673241419098488256702113506, -67443856324313394365789787708491191110975⟩, ⟨997722980421097949252652634531574385393062, 997723108813598542486831005757830991139307⟩⟩)) else (if k < 270 then (if k < 269 then ⟨⟨-73564624894383829213846177065868477311284, -73564499771094391220483123961688273020238⟩, ⟨997290369897406857872569425418292704530243, 997290499256007091976285477584959101309476⟩⟩ else ⟨⟨-79682499578229875205325158000484808956811, -79682373549124452664832524988782957398686⟩, ⟨996820211949571887324610008300104194429762, 996820342280293585819345013998852793665457⟩⟩) else (if k < 271 then ⟨⟨-85797374265926481426130436351399843904633, -85797247323880741871951564533917777563387⟩, ⟨996312524278744140684433047253658688466451, 996312655587644741904090465723109980940228⟩⟩ else ⟨⟨-91909018735931736520780291429820964676461, -91908890873788666829539745427285379654833⟩, ⟨995767325999047373725151648945374564941209, 995767458292220110111828861014550310842753⟩⟩)))) else (if k < 280 then (if k < 276 then (if k < 274 then (if k < 273 then ⟨⟨-98017202888319859729287294694386491455429, -98017074098889591240376148659960215584543⟩, ⟨995184637636858357375883723315852553578663, 995184770920432436131468135120735169456688⟩⟩ else ⟨⟨-104121696753444334276666651298674909617066, -104121567029503966641113989052283707318853⟩, ⟨994564481130034069644972877988929827737118, 994564615410174854746995572163762001629927⟩⟩) else (if k < 275 then ⟨⟨-110222270500596135828674005834171580611738, -110222139834889559577302283295021150483783⟩, ⟨993906879827085746103625333866295199423809, 993907015109994941693855291343944214264807⟩⟩ else ⟨⟨-116318694446656730036412590560785303823946, -116318562831894447857228941227508409213325⟩, ⟨993211858486299820026453225076062095664658, 993211994778215655180765235436626494384230⟩⟩)) else (if k < 278 then (if k < 277 then ⟨⟨-122410739064745513389390807247099268535345, -122410606493604460104120559614777238731704⟩, ⟨992479443274805785284988754639436074337594, 992479580582003200173088480026146796577000⟩⟩ else ⟨⟨-128498174992861371805817996938308773794816, -128498041457984733035440614666419840872874⟩, ⟨991709661767591017088561735058120736896250, 991709800096381850532201993949153154779835⟩⟩) else (if k < 279 then ⟨⟨-134580773042518031610390389028243910634013, -134580638536515061119491738586685210120473⟩, ⟨990902542946462587663939814573916025630186, 990902682303195766102313009084531440517697⟩⟩ else ⟨⟨-140658304207372877783532693939340308123411, -140658168722818713493240988550226436533418⟩, ⟨990058117198956115960740988924235203439267, 990058257590017843831783714754208059392864⟩⟩))) else (if k < 284 then (if k < 282 then (if k < 281 then ⟨⟨-146730539671848914612014713340506217716159, -146730403201284393271240674476470062727332⟩, ⟨989176416317191692463766691402500622679277, 989176557749005644010163944989578815133971⟩⟩ else ⟨⟨-152797250819749544129047428141685194999988, -152797113355681014633702144797666666598236⟩, ⟨988257473496676922185995762725150741753765, 988257615975704434694723797578949784089401⟩⟩) else (if k < 283 then ⟨⟨-158858209242865838002369566982855231240961, -158858070777764973352186216554331571472008⟩, ⟨987301323335057130906949906633608101443349, 987301466867797399391248692180626526617888⟩⟩ else ⟨⟨-164913186749575978811453475940713765027179, -164913047275879586693991496949108151627689⟩, ⟨986308001830812781710414878402514987858513, 986308146423803055043133281958882845825025⟩⟩)) else (if k < 286 then (if k < 285 then ⟨⟨-170961955373436546949777563317297519155558, -170961814883546378941140037540578098676915⟩, ⟨985277546381904150863003736445684104656208, 985277692041719929370312984149128974751812⟩⟩ else ⟨⟨-177004287381765329695120581913253323019457, -177004145868047889066867489809684932882489⟩, ⟨984209995784363314060704183667484001204371, 984210142517618548585227861355507607612833⟩⟩) else (if k < 287 then ⟨⟨-183039955284215329310018976457339960989914, -183039812739001677431710633201596901148331⟩, ⟨983105390230833496054286576274080251392856, 983105538044180788496748408415622045878247⟩⟩ else ⟨⟨-189068731841339647365880448702060611054639, -189068588256925208692636806759444798800511⟩, ⟨981963771309055838646187896940356296990194, 981963920209186643994731792849940217196757⟩⟩))))) else (if k < 304 then (if k < 296 then (if k < 292 then (if k < 290 then (if k < 289 then ⟨⟨-195090390073146922827752301900729446948868, -195090245441791288462164917906363952249333⟩, ⟨980785182000303644031155265170595075915095, 980785331993948473887545648906370901681641⟩⟩ else ⟨⟨-201104703267647001792389087179648029235403, -201104557581573731610073394009770027437711⟩, ⟨979569666677764152430455856991221299247476, 979569817771692780042420102623352011104728⟩⟩) else (if k < 291 then ⟨⟨-207111444989386517140037196851457653982800, -207111298240782940468063294203027370023165⟩, ⟨978317271104867914944763976126286456711668, 978317423305889581753792855534471877129229⟩⟩ else ⟨⟨-213110389087974056740240487542481360661360, -213110241268991071577630964090068376178152⟩, ⟨977028042433565824523846090445320529789978, 977028195748529448237822508551378672443381⟩⟩)) else (if k < 294 then (if k < 293 then ⟨⟨-219101309706594599243956466628911543272642, -219101160809346470013389791904066126430779⟩, ⟨975702029202553869921806638013220053694618, 975702183638348254121887582476958541742948⟩⟩ else ⟨⟨-225083981290512896898342280874054552020329, -225083831307077050718150053396935603100230⟩, ⟨974339281335445679474857122944385719712409, 974339436898999724766088693961843323718940⟩⟩) else (if k < 295 then ⟨⟨-231058178595565485236708493346243239039409, -231058027517982306702204301201870174121238⟩, ⟨972939850138892923504254360849953789992966, 972940006837175840219454973918878665352670⟩⟩ else ⟨⟨-237023676696640999924330756296676290658202, -237023524516913624387457595243342553406126⟩, ⟨971503788300653646110146690089352960004963, 971503946140675168576649062587032817944870⟩⟩))) else (if k < 300 then (if k < 298 then (if k < 297 then ⟨⟨-242980250996148481481038862507885349702060, -242980097706242586817270962772318090458150⟩, ⟨970031149887608599082495628943626492231723, 970031308876419201461393972249617677002214⟩⟩ else ⟨⟨-248927677232473349053752711310608951197886, -248927522824316945905136245387373509909164⟩, ⟨968521990343725652612931021175093654010777, 968522150488416766320535966032006429746787⟩⟩) else (if k < 299 then ⟨⟨-254865731488420724876388431061719850340148, -254865575953903945359553909001758248196779⟩, ⟨966976366487972359446276467270998852578910, 966976527795676592167536653289632460881450⟩⟩ else ⟨⟨-260794190199645791530797778500030703267828, -260794033530620676398724982238247206884088⟩, ⟨965394336512176751062475185895721511167221, 965394498990068107366181148769281589729231⟩⟩)) else (if k < 302 then (if k < 301 then ⟨⟨-266712830163070864610612056899251632476261, -266712672351351148856876119011348764930502⟩, ⟨963775959978836446428680898238702215457633, 963776123634130549994323892540859418066376⟩⟩ else ⟨⟨-272621428545288863890019778569550024562221, -272621269582649760784194471325913008238949⟩, ⟨962121297818876155807280496986097314179135, 962121462658830473273496200609130002038123⟩⟩) else (if k < 303 then ⟨⟨-278519762890952866611596312367050077813691, -278519602769130850154437777912747085983333⟩, ⟨960430412329353664048511885669447310714209, 960430578361267730493096546245188584140381⟩⟩ else ⟨⟨-284407611131151427031304523603677356888134, -284407449841844012818285543369217778755036⟩, ⟨958703367171114379736058304182421368578938, 958703534402330025797602810467481437350262⟩⟩)))) else (if k < 312 then (if k < 308 then (if k < 306 then (if k < 305 then ⟨⟨-290284751591769346894678203786836293941966, -290284589126634871376389672639027442433446⟩, ⟨956940227366394538490466663011030372157049, 956940395804296119141712257469893414669740⟩⟩ else ⟨⟨-296150963001833582065964724910465447598487, -296150799352490980193847260885461750896394⟩, ⟨955141059296373150668378985323106724933992, 955141228948387775651456880283215371324173⟩⟩) else (if k < 307 then ⟨⟨-302006024501843971091619214548747938423289, -302005859659872552337433796053167984745157⟩, ⟨953305930698672785625310220809228082172406, 953306101572270551559086241880061816758559⟩⟩ else ⟨⟨-307849715652088472050988564562052193144477, -307849549609027694788380741449786605590449⟩, ⟨951434910664809286635979794270076690655152, 951435082767503510805784353516562122940068⟩⟩)) else (if k < 310 then (if k < 309 then ⟨⟨-313681816440942594630278243203862546607305, -313681649188291838866735813886739819309586⟩, ⟨949528069637590512488935762260876277635941, 949528242976937968329018962217444152406545⟩⟩ else ⟨⟨-319502107293152714950936218621297600503880, -319501938822371053398385300085762754755612⟩, ⟨947585479408464203691326982864827833685471, 947585653992065357970438473201489984684102⟩⟩) else (if k < 311 then ⟨⟨-325310369078102961290393918212271302577167, -325310199380608928762623057210051931266692⟩, ⟨945607213114815073135108003208993826546905, 945607388950314324855661357060700898229430⟩⟩ else ⟨⟨-331106383118065359451651197163049123646301, -331106212185236720576697576623489073561895⟩, ⟨943593345237211222987631321814612490721286, 943593522332297144008973170820012561042973⟩⟩))) else (if k < 316 then (if k < 314 then (if k < 313 then ⟨⟨-336889931196432927168457482806302889922576, -336889759019606442404033365367278818879218⟩, ⟨941543951596599991477420314983333026299479, 941544129959005568873785283323502438947780⟩⟩ else ⟨⟨-342660795565935407574800870095756149878118, -342660622136406597514782188238012498764922⟩, ⟨939459109351453335149851599102293789587750, 939459288988956215313645209673236199562751⟩⟩) else (if k < 315 then ⟨⟨-348418758956837332421046798085079160293708, -348418584265860240380989245334014275291641⟩, ⟨937338896994862854067436251896558611122421, 937339077915285588568549444595093741767487⟩⟩ else ⟨⟨-354163604585118106384343429043703781489217, -354163428623905059253934526709063601781293⟩, ⟨935183394351584569325303602809506057078286, 935183576562794862537224308179153472458385⟩⟩)) else (if k < 318 then (if k < 317 then ⟨⟨-359895116160633804497806933506979615129252, -359894938920355171848105340083795121279128⟩, ⟨932992682575033564144287845735898730743540, 932992866084944522647837199340876860313423⟩⟩ else ⟨⟨-365613077895260375411491071400324962701874, -365612899367044326844746864656196654533477⟩, ⟨930766844144228601691625301184772143459839, 930767028960798985467208567504552506914580⟩⟩) else (if k < 319 then ⟨⟨-371317274511017943898205830105413273912073, -371317094685950204627997622615454193246639⟩, ⟨928505962860686834662617692238448008729044, 928506148991921310081942794065689562617881⟩⟩ else ⟨⟨-377007491248175906728853078086506203921033, -377007310117299511378219623116501652247657⟩, ⟨926210123845268723535633392416258784474550, 926210311299218118163913115175731337125225⟩⟩)))))) else (if k < 352 then (if k < 336 then (if k < 328 then (if k < 324 then (if k < 322 then (if k < 321 then ⟨⟨-382683513873338516765066426021503256590475, -382683331427653561370251829753691125480975⟩, ⟨923879413534973282287433509820830988951463, 923879602319734841507150972399613742041624⟩⟩ else ⟨⟨-388345128687510650851550531267690241843824, -388344944917974043058923306946454780845216⟩, ⟨921513919679683772225952312535842939087065, 921514109803401417693333169634396115862820⟩⟩) else (if k < 323 then ⟨⟨-393992122534143457836584278371966482676392, -393991937431668665280231255535916910166575⟩, ⟨919113731338863966463261465330072390938051, 919113922809728556408660533533803874331874⟩⟩ else ⟨⟨-399624282807159583806654529139105318044260, -399624096362616380654091064201446797184773⟩, ⟨916678938878205109412434598505390608808331, 916679131704454700795909181776576763218111⟩⟩)) else (if k < 326 then (if k < 325 then ⟨⟨-405241397458957672390093940980643049308186, -405241209663171884043471961504048720622531⟩, ⟨914209633966223697548332801081786864187982, 914209828156143810081739933737171304992952⟩⟩ else ⟨⟨-410843255008395838764878752988029194228562, -410843065852149084705013904538553202416223⟩, ⟨911705909570810209523882833627613948976030, 911706105132734091570902962668316197481770⟩⟩) else (if k < 327 then ⟨⟨-416429644548753816797371058228789013006281, -416429454022783251557849607133361693170309⟩, ⟨909167859955728915580148481047844864890180, 909168056898037811945703777531670876528862⟩⟩ else ⟨⟨-422000355755673479541735113797117956618478, -422000163850671531800300288900867231519439⟩, ⟨906595580677068898030331984234295151710948, 906595779008192319650933507828244331924760⟩⟩))) else (if k < 332 then (if k < 330 then (if k < 329 then ⟨⟨-427555178895077434143988456747521914636200, -427554985601691543918344585782909355997129⟩, ⟨903989168579646416434717557541524644554035, 903989368308062411981341902082197135401161⟩⟩ else ⟨⟨-433093904831065393020135338870475231105906, -433093710139897746955246447704585106233832⟩, ⟨901348721793358752915413459258241949627822, 901348922927594182320576282713894276204089⟩⟩) else (if k < 331 then ⟨⟨-438616325033788024014541187237048654437603, -438616128935395288748438680433027086391460⟩, ⟨898674339729489674886493966673708094896672, 898674542278120484807254958993869802855779⟩⟩ else ⟨⟨-444122231587297983092610938855450886284933, -444122034072191036687662565027817921424232⟩, ⟨895966123076966654296719140065147216897236, 895966327048618155525420509688129898724130⟩⟩)) else (if k < 334 then (if k < 333 then ⟨⟨-449611417197377833980899263548771812095828, -449611218256021495407428786250848509059534⟩, ⟨893224173798569984298349859614231607902634, 893224379201917131132958326561910486029556⟩⟩ else ⟨⟨-455083675199344560037974535976094115685096, -455083474822157316697058377653709341125198⟩, ⟨890448595127093936066609901724509179288407, 890448801970861607652600474946147182929559⟩⟩) else (if k < 335 then ⟨⟨-460538799565830374520648183286281524329883, -460538597743184107792851783469654777127976⟩, ⟨887639491561460100300007602025484890125364, 887639699854423383955796093673240084913599⟩⟩ else ⟨⟨-465976584914539536302533539167915015702521, -465976381636759245109286265839267240768614⟩, ⟨884796968862783059731948949390468430049826, 884797178613767536269949241750241524956678⟩⟩)))) else (if k < 344 then (if k < 340 then (if k < 338 then (if k < 337 then ⟨⟨-471396826515980879005279981487032149647012, -471396621773344401369523153722792597773461⟩, ⟨881921134050388540778783991310473788944927, 881921345268270571834235525921195683247128⟩⟩ else ⟨⟨-476799320301175762417204907492660968711448, -476799114083913495009882825285384551515377⟩, ⟨879012095397784194238561636122093204591469, 879012308091491211618342441959419758745078⟩⟩) else (if k < 339 then ⟨⟨-482183862869341155999383581964418333335073, -482183655167635771658282412811419192093550⟩, ⟨876069962428583156738256952014500235998897, 876070176607093953801967773272979523581225⟩⟩ else ⟨⟨-487550251495547565215520241258221671731430, -487550042299533728422894179873534969383161⟩, ⟨873094845912380546405012739071197587837493, 873095061584725571490688465851017561998677⟩⟩)) else (if k < 342 then (if k < 341 then ⟨⟨-492898284138351512369077800204417789224026, -492898073438115592674436094761359047657484⟩, ⟨870086857860583048008936556496009215345235, 870087075035844699915812206402138803182179⟩⟩ else ⟨⟨-498227759447402284589152429430888406650192, -498227547232982067963514652248699667455441⟩, ⟨867046111522191744591148807838842889636049, 867046330209504670131978755964566581184259⟩⟩) else (if k < 343 then ⟨⟨-503538476771022662575407079442598116832824, -503538263032407060683267409148049266277408⟩, ⟨863972721379538354351020427743937386320762, 863972941588089747986521439587472023348175⟩⟩ else ⟨⟨-508830236163763344691988248884336477655796, -508830020890892102067162521944278233316864⟩, ⟨860866803143975033320803902324463627160534, 860867024883004938888864791743854806450586⟩⟩))) else (if k < 348 then (if k < 346 then (if k < 345 then ⟨⟨-514102838393930781990706046089177509712828, -514102621576694181102167925340411465046703⟩, ⟨857728473751517906104082744614173567102298, 857728697030319520656456159846714607037088⟩⟩ else ⟨⟨-519356084951088140744821588952495905275547, -519355866579326704938566382449237564867024⟩, ⟨854557851358444488696576317096518400628882, 854558076186364468455841255056732160122582⟩⟩) else (if k < 347 then ⟨⟨-524589778053529110086520338892061751719174, -524589558117033304389426781127741840182824⟩, ⟨851355055336845169143773455525123381727649, 851355281723283937593430620969710106600679⟩⟩ else ⟨⟨-529803720655724273363516978940357753730844, -529803499144234203135108655339175178026498⟩, ⟨848120206270128913519564345080553850178671, 848120434224540971640200409727150256308883⟩⟩)) else (if k < 350 then (if k < 349 then ⟨⟨-534997716455739762863198432341262847610525, -534997493358944870281137483895938139716471⟩, ⟨844853425948483366433430409264443779906852, 844853655480377605097961589528874912871899⟩⟩ else ⟨⟨-540171569902627918596227686008111456825903, -540171345210166676961303971084294944987280⟩, ⟨841554837364289516990771709126265677793807, 841555068483229531531851872773420673826289⟩⟩) else (if k < 351 then ⟨⟨-545325086203789672885562945069607438409357, -545324859905249278731871956705313213271253⟩, ⟨838224564707491102841535870611624971591216, 838224797423095509804289605289376305359326⟩⟩ else ⟨⟨-550458071332308383571354616796299509714809, -550457843417224446567287153277748893664705⟩, ⟨834862733360918926656397458457474750095945, 834862967682861682749714191810523616353704⟩⟩))))) else (if k < 368 then (if k < 360 then (if k < 356 then (if k < 354 then (if k < 353 then ⟨⟨-555570332034254839717126626355947761572003, -555570102492111070342722487410645514443558⟩, ⟨831469469895570261067257838289484256801244, 831469705833580984326959193158202261830480⟩⟩ else ⟨⟨-560661675835963164787988132073168356700048, -560661444656191059774134959628281994576062⟩, ⟨828044902065843519799729003672784164464829, 828045139629707812976998105816902142932229⟩⟩) else (if k < 355 then ⟨⟨-565731911051277343367315971762389429787900, -565731678223255868882202769792889667924205⟩, ⟨824589158804728374409466930630893591669811, 824589398004288150598005363543554774279483⟩⟩ else ⟨⟨-570780846788768098584355882010100629858716, -570780612301823371152518731447835962028860⟩, ⟨821102370218951497711667349305668680823359, 821102611064105308227122874082738139021009⟩⟩)) else (if k < 358 then (if k < 357 then ⟨⟨-575808292958919848541470048454032853798716, -575808056802324813680695077326895802813024⟩, ⟨817584667584078116663666236023203954840798, 817584910084781481188952267027268081317625⟩⟩ else ⟨⟨-580814060281287471156267839867094649869410, -580813822444261579717543612647289374121391⟩, ⟨814036183339569559124335930786860082787747, 814036427505835298134542083115261063981890⟩⟩) else (if k < 359 then ⟨⟨-585797960291622607970553239781182562471748, -585797720763331490166191390183477410827984⟩, ⟨810457051083796980570772935927654057129788, 810457296925695550051444741598238176024524⟩⟩ else ⟨⟨-590759805348969238624863720510477736815590, -590759564118524375729832865514831625127342⟩, ⟨806847405569011458502572773509703723201949, 806847653096671286975217902974731621450785⟩⟩))) else (if k < 364 then (if k < 362 then (if k < 361 then ⟨⟨-595699408642728258854317927848426983468005, -595699165699186652565761664325479073999239⟩, ⟨803207382696270643906718658085234363845312, 803207631919878471775476685350187166580220⟩⟩ else ⟨⟨-600616584199690796028490002198577542762126, -600616339532054635468325097969402168308727⟩, ⟨799537119510322160791712329594746908070007, 799537370440123382025205246050823378474092⟩⟩) else (if k < 363 then ⟨⟨-605511146891039997435042716566436137789839, -605510900488256323780458461787055935903972⟩, ⟨795836754194443946427985609120720301612539, 795837006840742952590446926413204099503508⟩⟩ else ⟨⟨-610382912439321027693835549779750394511597, -610382664290281396420439628942584087994255⟩, ⟨792106426065241726552788779086000732933541, 792106680438402253198650168170329563863846⟩⟩)) else (if k < 366 then (if k < 365 then ⟨⟨-615231697425379012885132645261205207809216, -615231447518919153607412821565259800715851⟩, ⟨788346275567403821411595713658303658062840, 788346531677849296857791708896050291871178⟩⟩ else ⟨⟨-620057319295264670182324268727100088075864, -620057067620164144076018637780497111934259⟩, ⟨784556444268413480114535034254624855324150, 784556702126627376604868391246783010887038⟩⟩) else (if k < 367 then ⟨⟨-624859596367107362996198437434803330835558, -624859342912089217787090002890086182982736⟩, ⟨780737074853218942385390956453137213530917, 780737334469745129661383793591907977161432⟩⟩ else ⟨⟨-629638347837955322864211043898006698094170, -629638092591685745367784890334170852649540⟩, ⟨776888311118861428372256725556500961863003, 776888572504304529664995605312861512268499⟩⟩)))) else (if k < 376 then (if k < 372 then (if k < 370 then (if k < 369 then ⟨⟨-634393393790582780554356864644575056953829, -634393136741670746750680249429977361598435⟩, ⟨773010297969061258772907687939043225628712, 773010561134087009230474308025376051455848⟩⟩ else ⟨⟨-639124555200263750099093789123261174347630, -639124296337260672727201041728996648284469⟩, ⟨769103181408762309104330478024995922903928, 769103446364097916669493648133668209287913⟩⟩) else (if k < 371 then ⟨⟨-643831653941512210730271519744739624013249, -643831393252911584386256720615530414993872⟩, ⟨765167108538635003514540166849633705504394, 765167375295069512267469247043541279516314⟩⟩ else ⟨⟨-648514512794788432951116612463116870384052, -648514250269025476674057620657244597664607⟩, ⟨761202227549538055095779457137599282070384, 761202496117922711076624432551535123370598⟩⟩)) else (if k < 374 then (if k < 373 then ⟨⟨-653172955453171196255980417961561382272906, -653172691078622493585737923885988442616606⟩, ⟨757208687716939161211364352328568344358356, 757208958108187780737633219045476241482119⟩⟩ else ⟨⟨-657806806528995647292717256389940267542678, -657806540293978783783572149602586917916967⟩, ⟨753186639395294863893760696985702244618530, 753186911620384204387510839214609667464687⟩⟩) else (if k < 375 then ⟨⟨-662415891560456548556178665804824987309193, -662415623453229746730190124531947701001435⟩, ⟨749136234012389786908887403095048546750815, 749136508082359920248834155553579295012272⟩⟩ else ⟨⟨-667000037018176669004337101996193438446758, -666999767026938420728222427195657300253418⟩, ⟨745057624063635462611087158214595783945618, 745057899989590151024819773385063585441538⟩⟩))) else (if k < 380 then (if k < 378 then (if k < 377 then ⟨⟨-671559070311740069300939977019320369566576, -671558798424628765570195305964634286490242⟩, ⟨740950963106328963234626374502170327224238, 740951240899436037746209155683871088819560⟩⟩ else ⟨⟨-676092819796190035710292994855895556617077, -676092546001283593824191633753080732423654⟩, ⟨736816405753871552780925801683521761858023, 736816685425363294229250223023517398988368⟩⟩) else (if k < 379 then ⟨⟨-680601114778491418000730614039276880988630, -680600839063806906111752822528287069306523⟩, ⟨732654107669947577165924615613744181478563, 732654389231121099809266833103849679911753⟩⟩ else ⟨⟨-685083785523957128053501028965146140575200, -685083507877450387074665667886283549026745⟩, ⟨728464225562663811788987237235942510092599, 728464509024881449511314503575738700179747⟩⟩)) else (if k < 382 then (if k < 381 then ⟨⟨-689540663262638557223122857363704650770279, -689540383672203820076607371251104722741724⟩, ⟨724246917178649487173517272985038770161220, 724247202553339182308176407811871076191732⟩⟩ else ⟨⟨-693971580195679671853709949548445456454118, -693971298649149180044060693288144553240663⟩, ⟨720002341297117214809890746213008316402894, 720002628595772909596401985093940803861027⟩⟩) else (if k < 383 then ⟨⟨-698376369501634547723258251130145731274051, -698376085986778165218408182407370379296550⟩, ⟨715730657723885036803405471983027852757596, 715730946958067067493175726376079956426774⟩⟩ else ⟨⟨-702754865342748105564392969404428057070320, -702754579847272929967618211258273770853002⟩, ⟨711432027285359824393609591418100100555275, 711432318466695318020470401188036269797598⟩⟩))))))) else (if k < 448 then (if k < 416 then (if k < 400 then (if k < 392 then (if k < 388 then (if k < 386 then (if k < 385 then ⟨⟨-707106902871199811195533589997549443104372, -707106615382749782191394317272603267543348⟩, ⟨707106611822482251866564820471146415735063, 707106904962665525698132074157735836718070⟩⟩ else ⟨⟨-711432318235310105190796402848781532942532, -711432028741465610248020918830550714550749⟩, ⟨702754574184633573828264094311855491785463, 702754869295426537514208933886998959197037⟩⟩) else (if k < 387 then ⟨⟨-715730948585709328420166628293777373927463, -715730657073986805734350369562576883026073⟩, ⟨698376078223504435245504536394051605515390, 698376375316736995678917756421750990468800⟩⟩ else ⟨⟨-720002632081468911203482154757236280706161, -720002338539320449862385689494395305250394⟩, ⟨693971288786925945089960907709706065439433, 693971587874496413998086607375058353700055⟩⟩)) else (if k < 390 then (if k < 389 then ⟨⟨-724247207896194595242525148010185149874424, -724246912311007532596667011818247148925668⟩, ⟨689540371712663245841958078964516562684651, 689540672806538750122666333122671458499267⟩⟩ else ⟨⟨-728464516224081458924962877523643905567367, -728464218583177975146114317431980332728335⟩, ⟨685083493822171812522450125842834933051528, 685083796934388707342913011836606723465777⟩⟩) else (if k < 391 then ⟨⟨-732654398285930518031961210377722540322369, -732654098576567227842060578225993220327821⟩, ⟨680600822914316716324925213803195653739776, 680601128056981000999055668111862403224100⟩⟩ else ⟨⟨-736816696335126675327959204505941397217313, -736816394544494216880873851435340909470615⟩, ⟨676092527759055089313316683816788181005903, 676092834944342825974625370454422930727606⟩⟩))) else (if k < 396 then (if k < 394 then (if k < 393 then ⟨⟨-740951253663577793966286624671107459930274, -740950949778800414864759695088329524142824⟩, ⟨671558778091082028037459177196394821471791, 671559087331239763124080832024646941170092⟩⟩ else ⟨⟨-745057914607614671107973219294067314922902, -745057608615749811538001721462033486008952⟩, ⟨666999744603440175294132084414995926263473, 667000055910785363862869660044415150031906⟩⟩) else (if k < 395 then ⟨⟨-749136524553851689623184127875766798133448, -749136216441889562587983065260555008887803⟩, ⟨662415598941093220629229244983643809968254, 662415912328014653515561623604433331178546⟩⟩ else ⟨⟨-753186929945007927225164414099696376515153, -753186619699871095860779592772314552771285⟩, ⟨657806513694463561535032177550514156374459, 657806829173421795376129247776344430335930⟩⟩)) else (if k < 398 then (if k < 397 then ⟨⟨-757208978285688503875331700743803654772804, -757208665894231455829871079481295238761240⟩, ⟨653172662392934368645893036939816194429211, 653172979976462158783780549508807898814228⟩⟩ else ⟨⟨-761202518148125949795163168469025349793718, -761202203597134668653523285679817360640727⟩, ⟨648514219498316299575802176377966222618207, 648514539199019035857918006298522904914608⟩⟩) else (if k < 399 then ⟨⟨-765167399177881377925725409929629481257082, -765167082454072911661595501076000813371577⟩, ⟨643831360398279107372273182040163509974150, 643831682228835252866756435485085545236512⟩⟩ else ⟨⟨-769103472099505246189036133477624652436195, -769103153189527272625868040191525843626197⟩, ⟨639124261399748390882675433455550480489376, 639124585372909923525830250408732952326295⟩⟩)))) else (if k < 408 then (if k < 404 then (if k < 402 then (if k < 401 then ⟨⟨-773010588722157496426868510617402889463966, -773010267612587885689405374087194279149100⟩, ⟨634393099722267735641530866059630708199908, 634393425850860592835007788442574718576681⟩⟩ else ⟨⟨-776888601945186858422054777659236701084115, -776888278622533232359915799961447575869644⟩, ⟨629638053491326495190318260642021112314591, 629638381788251021365657664453440769205738⟩⟩) else (if k < 403 then ⟨⟨-780737365763669108944757951973421300329115, -780737040214368397509480195667077045071098⟩, ⟨624859301731653464034946000366995140043492, 624859632209884861203230333343324605744805⟩⟩ else ⟨⟨-784556735273904077311501324181339991560687, -784556407484322071868342598478825071740499⟩, ⟨620057024360476694730214115449315780833336, 620057357033065476034678543006669912894235⟩⟩)) else (if k < 406 then (if k < 405 then ⟨⟨-788346566678871190497916559103815593006227, -788346236635302094053625906061931046486557⟩, ⟨615231402180749712855240230532539834928977, 615231737060822159144794776415971169051340⟩⟩ else ⟨⟨-792106717293643352407134304327216109740658, -792106384982309326734798446519437082212826⟩, ⟨610382616874344384908923750323842335111089, 610382953975103004350644128626577121964476⟩⟩) else (if k < 407 then ⟨⟨-795837045550758953464437396490062087771589, -795836710957809663106412734254347507658533⟩, ⟨605510850995210695410020634776368354690162, 605511190329934686158769710983946427644711⟩⟩ else ⟨⟨-799537411005551808285167011335854200130811, -799537074117063961415007358643872986023606⟩, ⟨600616287962503690732250157263689547367113, 600616629544549406675697351934412924793105⟩⟩))) else (if k < 412 then (if k < 410 then (if k < 409 then ⟨⟨-803207674341438820746857074795980785744971, -803207335143415706871047293735149101811901⟩, ⟨595699112053677848441008202225903679789738, 595699455896479268038420166073682347910822⟩⟩ else ⟨⟨-806847697375165177388112302744787840436681, -806847355853536201868317333193460875113479⟩, ⟨590759508397549132124672402192270183250809, 590759854514618330357954949950080882810217⟩⟩) else (if k < 411 then ⟨⟨-810457343062006871655780446047810327681620, -810456999202627087032217924979151798388298⟩, ⟨585797662967324992930106564206472642268954, 585798011372252616385685161002879732118312⟩⟩ else ⟨⟨-814036475500930363128439482356062217870790, -814036129289579997224882201923609265059627⟩, ⟨580813762573602580218759587337948176983986, 580814113280058325318993639725705868367426⟩⟩)) else (if k < 414 then (if k < 413 then ⟨⟨-817584959939709177458065134114728980540774, -817584611362093158248876994821695544522327⟩, ⟨575807994857335424956661991255928016728467, 575808347879068519359596809826538959406270⟩⟩ else ⟨⟨-821102662779997254392902443139582281057110, -821102311821744731612408313516708308962422⟩, ⟨570780548282768860638606197841590809412797, 570780903633608547824975773904652296320798⟩⟩) else (if k < 415 then ⟨⟨-824589451582358852872976160197933126646359, -824589098229022716347362153026247958567153⟩, ⟨565731612130344447723810144254324278367238, 565731969824200474790313823743382131057062⟩⟩ else ⟨⟨-828045195071254823825277104582915763758837, -828044839308311218507113217285907341574996⟩, ⟨560661376489573668727363342835916458294717, 560661736540436777405350090837367710766707⟩⟩))))) else (if k < 432 then (if k < 424 then (if k < 420 then (if k < 418 then (if k < 417 then ⟨⟨-831469763139985062928393834209517736469227, -831469404952832900613765673064214676221218⟩, ⟨555570032251881162268696203834453293734744, 555570394673823583187501437363111671916567⟩⟩ else ⟨⟨-834863026855586957266159093374851217812799, -834862666229547424974289503085982092600805⟩, ⟨550457771103417765525153742932385214061353, 550458135910593715739445672263440392905358⟩⟩) else (if k < 419 then ⟨⟨-838224858463689641446686458996688622527270, -838224495384005706441821306347406630572735⟩, ⟨545324785517843635675450529056885265250782, 545325152724489819476055593562566805321129⟩⟩ else ⟨⟨-841555131393323880426922009090993919716456, -841554765845159791862147117204798766100674⟩, ⟨540171268749081722044292092958765863221722, 540171638369517835072082410509265733475320⟩⟩)) else (if k < 422 then (if k < 421 then ⟨⟨-844853720261687397953466050272032307305482, -844853352230128185116014343842619557379529⟩, ⟨534997414824041861775726601140870433250441, 534997786872671098458266375260121299905652⟩⟩ else ⟨⟨-848120500878865471207868065900158788183143, -848120130348916438345367362889948763772599⟩, ⟨529803418535315772968797375615343022606320, 529803793026625337299559926307323906534435⟩⟩) else (if k < 423 then ⟨⟨-851355350252506613928800928214740873720053, -851354977209092831635803495281437695552242⟩, ⟨524589475433843220304760167116451425299469, 524589852382404839984842674198280100939671⟩⟩ else ⟨⟨-854558146592453171974414647112427821325199, -854557771020418965118439619660322632722909⟩, ⟨519355781821549629280467715532002847971508, 519356161242020073242846892055067574354257⟩⟩))) else (if k < 428 then (if k < 426 then (if k < 425 then ⟨⟨-857728769315326656985691843978423564692138, -857728391199435089151900892482856486197404⟩, ⟨514102534743955426237467194030631684522371, 514102916651077025573955946596875074450536⟩⟩ else ⟨⟨-860867099049067645515712830436366006899193, -860866718373999999949228027762603350553668⟩, ⟨508829931982757382440863161630068781003259, 508830316391358554752045848801455357378654⟩⟩) else (if k < 427 then ⟨⟨-863973017637430072700323481214406254705096, -863972634387785329725084186224056772252152⟩, ⟨503538172048382241516029564659269218616130, 503538558973378018704571738926528494267418⟩⟩ else ⟨⟨-867046408144429751262719614987901118483764, -867046022304724062155662330945697037251580⟩, ⟨498227454172512910594769447020883251581186, 498227843628905470122616964682959001948085⟩⟩)) else (if k < 430 then (if k < 429 then ⟨⟨-870087154858746948367852692227523464232360, -870086766413413105667084279508409171021197⟩, ⟨492897978300587496555481064579525874998045, 492898370303466696185583176156134128762625⟩⟩ else ⟨⟨-873095143298082854572258420082101916983226, -873094752231469758797778736523300971461095⟩, ⟨487549945084271469764255159997940601738325, 487550339648815385807566656250980198981525⟩⟩) else (if k < 431 then ⟨⟨-876070260213469780850847199079341946202204, -876069866509841903616262203085065693742557⟩, ⟨482183555873903238735561749386751214610032, 482183953015378707824200439487305491182621⟩⟩ else ⟨⟨-879012393593534921424307897902456870921444, -879011997237071764917858474121130063911134⟩, ⟨476799012710913420132247809999506395623321, 476799412444676584539805553699820547422719⟩⟩)))) else (if k < 440 then (if k < 436 then (if k < 434 then (if k < 433 then ⟨⟨-881921432668717521858998611171492983831263, -881921033643513074672113861227900278350299⟩, ⟨471396518320218089514922049408879088708677, 471396920661714946045050259145874473917111⟩⟩ else ⟨⟨-884797267915439293665464021476161470079920, -884796866205501482946930497824842429554018⟩, ⟨465976276102586299230412194817182758625071, 465976681067353251694926171397706320165637⟩⟩) else (if k < 435 then ⟨⟨-887639791060227918381962703778305151608093, -887639386649478058295683048190744878181798⟩, ⟨460538490126982150797807084622880494062365, 460538897730646566105677756462133825602545⟩⟩ else ⟨⟨-890448895083793485895542905574001669216974, -890448487956065722359738579991239421459697⟩, ⟨455083365122881710108603797274209242027668, 455083775381162477987330403048197103511355⟩⟩)) else (if k < 438 then (if k < 437 then ⟨⟨-893224474225057713525205515161375376277772, -893224064364098465210798776515641286842046⟩, ⟨449611106472565054704633046306080873206184, 449611519401273151075616039336564728014294⟩⟩ else ⟨⟨-895966423985135794169471378223953943599910, -895966011374603189735261345207233826062645⟩, ⟨444121920203383743333698445474613164662093, 444122335818422797363358410220787863953201⟩⟩) else (if k < 439 then ⟨⟨-898674641131270723604159907385990347010485, -898674225754734035146286490838568053014599⟩, ⟨438616012980003998908201754298014677440689, 438616431297370863756717416042690630845963⟩⟩ else ⟨⟨-901349023700719958805319903072301657946642, -901348605541659031498387517467896838124739⟩, ⟨433093592096625896906402013658727077579617, 433094013132411224196068496938024441205101⟩⟩))) else (if k < 444 then (if k < 442 then (if k < 441 then ⟨⟨-903989471004594260966964307057236313806639, -903989050046398938874074643229736829844473⟩, ⟨427554865469178852159337147659593334671474, 427555289239567670184674502314126632772965⟩⟩ else ⟨⟨-906595883631648578683480672697474617650098, -906595459857618126712300386212517919156097⟩, ⟨422000041627493697858788129856603759270737, 422000468148765993560659800929379083557047⟩⟩) else (if k < 443 then ⟨⟨-909168163452024828572250680773282912398962, -909167736845367350554115630889627442342331⟩, ⟨416429329707451651502954592753587879455551, 416429758995982956229085967006489087247240⟩⟩ else ⟨⟨-911706213620946432423047075005832380771279, -911705784164778285291979730658463519658988⟩, ⟨410842939443110463366703618986953381648118, 410843371515372442441122041765691030868915⟩⟩)) else (if k < 446 then (if k < 445 then ⟨⟨-914209938582364471777116752258462383059697, -914209506259709675825507558557738162004448⟩, ⟨405241081158808043942317628653088274833463, 405241516031369090066367355442731990095030⟩⟩ else ⟨⟨-916679244072555322660436035009576664127100, -916678808866344967848012900986460071527313⟩, ⟨399623965761243867644570426427664253530256, 399624403450769698152288858981437963499062⟩⟩) else (if k < 447 then ⟨⟨-919114037123669635022369796579153082133505, -919113599016741283314952416881533229622318⟩, ⟨393991804731538450910670671391299869586554, 393992245254792708901445934089590150462432⟩⟩ else ⟨⟨-921514226067232523262811326889300943183974, -921513785042329606977218781382042213891201⟩, ⟨388344810117271203651097780114405857770018, 388345253491116063022662223555838514386700⟩⟩)))))) else (if k < 480 then (if k < 464 then (if k < 456 then (if k < 452 then (if k < 450 then (if k < 449 then ⟨⟨-923879720537594836067755650335699899296606, -923879276577366052199106630578302744225568⟩, ⟨382683194524496953821585490464158221840207, 382683640765893728226535071574765903256655⟩⟩ else ⟨⟨-926210431475335375615096280335598035858587, -926209984562334076122611365174415246019590⟩, ⟨377007171109741445689452344441225412232210, 377007620235751201438618031011680732858525⟩⟩) else (if k < 451 then ⟨⟨-928506271130613938059164773198278299656274, -928505821247297516086449411650417784782069⟩, ⟨371316953571976113159105962714248433754372, 371317405599760286095240350671473676450178⟩⟩ else ⟨⟨-930767153066475049054084398849680004084551, -930766700195204321059739651475274937997559⟩, ⟨365612756144572430301829377033764648413828, 365613211091393446667209596386819532090451⟩⟩)) else (if k < 454 then (if k < 453 then ⟨⟨-932992992162102269932314067781260039761994, -932992536285140853706589702208678951280604⟩, ⟨359894793587236142003863482190514476360739, 359895251470458043325550207958833922355981⟩⟩ else ⟨⟨-935183704616022952015746453588724705170150, -935183245715536640558817680109068995161792⟩, ⟨354163281177921678404300917736754791720074, 354163742015010750420932900801533340531537⟩⟩) else (if k < 455 then ⟨⟨-937339207949263318402324963512214579664901, -937338746007319449639639926997029530529355⟩, ⟨348418434704727057540374871788754173073829, 348418898513252463194518867068366659139112⟩⟩ else ⟨⟨-939459421008453754441287596705780076116906, -939458956007020576751297705793403395331894⟩, ⟨342660470457769581352333325797787581252913, 342660937255403997872550627031443559515144⟩⟩))) else (if k < 460 then (if k < 458 then (if k < 457 then ⟨⟨-941544263968884189984761381741536009774451, -941543795889830223514210649517051032626197⟩, ⟨336889605221042630923207472645236004110863, 336890075025562891020140470004661806024566⟩⟩ else ⟨⟨-943593658337509458382448422905705553185789, -943593187162602852124261209367003763953201⟩, ⟨331106056264253867540385215761505454650734, 331106529093541604741310480160828438398962⟩⟩) else (if k < 459 then ⟨⟨-945607526955904519069492865262047360904960, -945607052666812403678161744885622249636051⟩, ⟨325310041334645146865960002737211017640202, 325310517206687445012398374772500180708476⟩⟩ else ⟨⟨-947585794003169432485226404277778112281563, -947585316581457268804463326103602163215851⟩, ⟨319501778648794454191315406218034932024063, 319502257581684501124434433870061782501366⟩⟩)) else (if k < 462 then (if k < 461 then ⟨⟨-949528384998783977952287249675221978271238, -949527904425914901229561706616690580297156⟩, ⟨313681486884400169428300916454600384869127, 313681968896337914886990749795270638231527⟩⟩ else ⟨⟨-951435226805411807041522480024143346361549, -951434743062745966803970052637959360859322⟩, ⟨307849385172047971154628868967390944156762, 307849870281340788911279387920123897365734⟩⟩) else (if k < 463 then ⟨⟨-953306247631654026848045114329678088914248, -953305760700447922414088496077927888534579⟩, ⟨302005693086960689684751250144509323129430, 302006181312024043943905778694187673191682⟩⟩ else ⟨⟨-955141377034752109507753447060545619145994, -955140886896157921108635887153990513680216⟩, ⟨296150630640731419779433694428775255214178, 296151122000089535864643147424953770585822⟩⟩)))) else (if k < 472 then (if k < 468 then (if k < 466 then (if k < 465 then ⟨⟨-956940545923240026191459561613475356732023, -956940052558304941676747571796645056409524⟩, ⟨290284418273040204237508139660229941124706, 290284912785326743591858862410100931837141⟩⟩ else ⟨⟨-958703686559545505725444625083087394975592, -958703189949211042826412782127796595874206⟩, ⟨284407276843354600231831612998478820506887, 284407774527313339757770515140699291676841⟩⟩) else (if k < 467 then ⟨⟨-960430732562540319902688601115616528511409, -960430232687641644027354331213804844334242⟩, ⟨278519427622614440858283190715802733267344, 278519928497099956622515050374981820190329⟩⟩ else ⟨⟨-962121618910039499468139282746622687578229, -962121115751304737001569631283607134547120⟩, ⟨272621092284901104961671465144116112964109, 272621596368879460291055493096274941818304⟩⟩)) else (if k < 470 then (if k < 469 then ⟨⟨-963776281941249386684117789812007156272620, -963775775479298933767483353968692402609320⟩, ⟨266712492899091608885678458212477945367309, 266713000211641046880204370787513289122090⟩⟩ else ⟨⟨-965394659359164432308232506031437511923277, -965394149574510259069935932083599964324528⟩, ⟨260793851920497834365410884124564630704771, 260794362480809474854488843911921676825370⟩⟩) else (if k < 471 then ⟨⟨-966976690232912646745918326070661070285979, -966976177105957596957976041863244384362805⟩, ⟨254865392182491207340744469183411119039637, 254865906009869748309198320407123281139722⟩⟩ else ⟨⟨-968522315000049617072860389025400053424290, -968521798511086703205566548601051579834377⟩, ⟨248927336888113143016410615358466607863608, 248927854001977566526719872199063476642044⟩⟩))) else (if k < 476 then (if k < 474 then (if k < 473 then ⟨⟨-970031475468801003559028410155446955916562, -970030955598012697206779365573385358637295⟩, ⟨242979909601671573030666422884016546166375, 242980430021555855668159470235648946999305⟩⟩ else ⟨⟨-971504114820253431265766380483913326442716, -971503591547710948916772359104417500927024⟩, ⟨237023334240323871118388789922934265244824, 237023857985877698986247733309250096586645⟩⟩) else (if k < 475 then ⟨⟨-972940177610493694230279754788752538955640, -972939650916156278352737802309335363722938⟩, ⟨231057835065646494166521255798017222623728, 231058362156635982457617816691610404810444⟩⟩ else ⟨⟨-974339609772696191697865143601338024026958, -974339079636410387115013787464504385302480⟩, ⟨225083636675191656059959168627900892093448, 225084167131500073232700969524468834957555⟩⟩)) else (if k < 478 then (if k < 477 then ⟨⟨-975702358619158517811262698217949626519101, -975701825020657443337584186180869484967999⟩, ⟨219100963994031352204165807745260635840788, 219101497835659848789693334371236702184669⟩⟩ else ⟨⟨-977028372843285128118505449389094938483781, -977027835762187743429185817527913754176472⟩, ⟨213110042266289053087050895266670177705114, 213110579513357395155287367621934434077697⟩⟩) else (if k < 479 then ⟨⟨-978317602521519008215519338842656526466754, -978317061937329375921119955495500347389501⟩, ⟨207111097046659385706895559468498700185794, 207111637719406693019114895435517225374177⟩⟩ else ⟨⟨-979569999115221271797418968050203505090201, -979569455007327814695555578581601285504601⟩, ⟨201104354191916122145356786316522489756509, 201104898310701611021098807753667594442224⟩⟩))))) else (if k < 496 then (if k < 488 then (if k < 484 then (if k < 482 then (if k < 481 then ⟨⟨-980785515472498617352873474729039620785903, -980784967820173370828540129884055085789011⟩, ⟨195090039852408795004812687644006727333521, 195090587437712525931139705711878336804792⟩⟩ else ⟨⟨-981964105829978574699010625465579905928816, -981963554612376434245026206794963502600968⟩, ⟨189068380463548259857500950691017346816404, 189068931535971889868755881162822649022222⟩⟩) else (if k < 483 then ⟨⟨-983105725814532474520011273219520685727710, -983105171010690438348905625878953580789190⟩, ⟨183039602737281525270040492819439001362534, 183040157317549065126433699865116891321530⟩⟩ else ⟨⟨-984210332444946076040746764467872473013830, -984209774033782482759241703866704178425026⟩, ⟨177003933653556171370994959818990547988386, 177004491762514747564515114831963007715107⟩⟩)) else (if k < 486 then (if k < 485 then ⟨⟨-985277884133537789937454590778271579544894, -985277322093851551254532258278184020996484⟩, ⟨170961600451774678321121063327298529124502, 170962162110395299937434440425847359839923⟩⟩ else ⟨⟨-986308340687724435560458370117098574115669, -986307774998194263999845567421080755814564⟩, ⟨164912830622238986425830094474892341385046, 164913395851617316891002913039964343540731⟩⟩) else (if k < 487 then ⟨⟨-987301663311534473519242831498195978474219, -987301093950718105106975056647163647715605⟩, ⟨158857851897585609997162974427758418634899, 158858420718942743738212648157909968998996⟩⟩ else ⟨⟨-988257814607068656657718493600844477347143, -988257241553402068555281426690901247218075⟩, ⟨152796892244211627428224061589106654743522, 152797464678894871476677529823606731731505⟩⟩))) else (if k < 492 then (if k < 490 then (if k < 489 then ⟨⟨-989176758575908044427179721109596451774160, -989176181807704667480558857998425984721784⟩, ⟨146730179853691870286523239972177176434023, 146730755923175530854333947257412331358937⟩⟩ else ⟨⟨-990058460620469327646199278375167843239412, -990057880115919253821000278761667436517817⟩, ⟨140657943134187634564026630885930384304278, 140658522860073808621376191780969265925129⟩⟩) else (if k < 491 then ⟨⟨-990902887545307412620437767235705329287275, -990902303282476597293070862531962640606215⟩, ⟨134580410701847237540901125375673386524121, 134580994105866609425587270193522424418938⟩⟩ else ⟨⟨-991710007558365215581002748000563647588263, -991709419515194674655754237287597826209704⟩, ⟨128497811372198744026944810662794576386504, 128498398476211387115233861148718625843085⟩⟩)) else (if k < 494 then (if k < 493 then ⟨⟨-992479790272170620387495140883677708418683, -992479198426475622209137582828452067943598⟩, ⟨122410374151535186039512701457313716268268, 122410964977531369508512580279894942286737⟩⟩ else ⟨⟨-993212206704980554431154861264996044544911, -993211611034449806462575039010745409405283⟩, ⟨116318328228292600259363886728387549952472, 116318922798393600971152528109366623862884⟩⟩) else (if k < 495 then ⟨⟨-993907229281872139664488661042671771967923, -993906629764066969898638748560266393574610⟩, ⟨110221902964421207876261623912589764854398, 110222501300880127414185631796160291476910⟩⟩ else ⟨⟨-994564831835780877676355871124072135435839, -994564228448134410751658456079424872700064⟩, ⟨104121327886750061694341874966530556970593, 104121930011952648582081376917643207562041⟩⟩)))) else (if k < 504 then (if k < 500 then (if k < 498 then (if k < 497 then ⟨⟨-995184989608485829725627146842488886232451, -995184382328302157713788859401897283494722⟩, ⟨98016832678345485613218561608783133511993, 98017438614810962747396438265229626550695⟩⟩ else ⟨⟨-995767679251541754642142330599523837439455, -995767068055995102477153782426607412372204⟩, ⟨91908647169863631834506160522467223463428, 91909256940245529161803199081442548329968⟩⟩) else (if k < 499 then ⟨⟨-996312878827158169500701030736447877969300, -996312263693292055017622576353323544320780⟩, ⟨85797001330897481364903364025898043928762, 85797614957984473834825397139337628846609⟩⟩ else ⟨⟨-996820567809025299972148286371233259083907, -996819948713751688524101772641900652449302⟩, ⟨79682125261318613596187059762790592533894, 79682742768035364420815815606825417863133⟩⟩)) else (if k < 502 then (if k < 501 then ⟨⟨-997290727083086889255192508795886747826213, -997290104003185342876798670077158632383462⟩, ⟨73564249182614070939405957804532795302723, 73564870592022080191652170279755224528597⟩⟩ else ⟨⟨-997723338948259836493338478192807762698883, -997722711860376657578657957179515379468815⟩, ⟨67443603429218644675230400471042423834384, 67444228764517103257295717828118440756224⟩⟩) else (if k < 503 then ⟨⟨-998118387117100637583159203002354395721017, -998117755997748007046012322917039372764100⟩, ⟨61320418439842908354802276506012063706673, 61321047724369557368745669565293793922668⟩⟩ else ⟨⟨-998475856716418603282991550117382579141360, -998475221541973713167347925064119873018722⟩, ⟨55194924748797325245530036657270725279491, 55195558006029320798024751635091039171650⟩⟩))) else (if k < 508 then (if k < 506 then (if k < 505 then ⟨⟨-998795734287835831534946320650128139539884, -998795095034540012042890160026928116389797⟩, ⟨49067352977312756464082544456289124852413, 49067990230867539937641177702306046931956⟩⟩ else ⟨⟨-999078007788293912917798436202479357900784, -999077364432251753822388968361612785285027⟩, ⟨42937933824857696574346329104599574350823, 42938575098493870397484329316027390516652⟩⟩) else (if k < 507 then ⟨⟨-999322666590507350153791639536997351017869, -999322019107685816563950441667341719077930⟩, ⟨36806898060452563551318634910010093980085, 36807543378070772500320470186593407975441⟩⟩ else ⟨⟨-999529701483363674598579096573635283540954, -999529049849591217042947264278309728858298⟩, ⟨30674476513981370122808844923816799401014, 30675125899625188187956214973648446033487⟩⟩)) else (if k < 510 then (if k < 509 then ⟨⟨-999699104672270244650350981965442734232028, -999698448863235903446868995400666251778148⟩, ⟨24540900067501103599409219939186001882486, 24541553545357926448727055496791020814254⟩⟩ else ⟨⟨-999830869779447713021596982177611340285901, -999830209770700216899368818038237598101510⟩, ⟨18406399646549141389468725980689832698218, 18407057240951084463242305757492991488300⟩⟩) else (if k < 511 then ⟨⟨-999924991844170151824840080697191064562535, -999924327611117010764650572868101444724378⟩, ⟨12271206211449029469757775678360340704779, 12271867946873831739273113679738774120652⟩⟩ else ⟨⟨-999981467322951826431982403917472833994026, -999980798840858418691643062299047365769272⟩, ⟨6135550748614951144144197104112313153175, 6136216649686884568303917710713125656229⟩⟩))))))))) else (if k < 768 then (if k < 640 then (if k < 576 then (if k < 544 then (if k < 528 then (if k < 520 then (if k < 516 then (if k < 514 then (if k < 513 then ⟨⟨-1000000294089680611075548691891945032436972, -999999621333669264366052140746754379771462⟩, ⟨-335738144786528090652718850193675479, 334353345998185577579945295831468559⟩⟩ else ⟨⟨-999981471435698041169022491243934141668602, -999980794380747074373474898695579429889972⟩, ⟨-6136222236324988363312807133424756714011, -6135547929495195947551452190178407440701⟩⟩) else (if k < 515 then ⟨⟨-999925000070439554125518333383041870020099, -999924318690155269967548396373354943653439⟩, ⟨-12271877734648042860933339496803851600667, -12271199184955570503580518408238838463136⟩⟩ else ⟨⟨-999830882120188226685306652790310305069762, -999830196388016062077531439166009710432022⟩, ⟨-18407071229310960414354485106342331966918, -18406388409074449526064068260399819656922⟩⟩)) else (if k < 518 then (if k < 517 then ⟨⟨-999699121128600720362895316083111187272088, -999698431017824338000415692498880170428145⟩, ⟨-24541571733905956505556477813130827913552, -24540884615285490920313354220515780282046⟩⟩ else ⟨⟨-999529722056573903624573310150318509748632, -999529027540314244529273959016310969352730⟩, ⟨-30675148288116965138580715481758964932038, -30674456843113127313517273854856128849508⟩⟩) else (if k < 519 then ⟨⟨-999322691282058082783868898632646928691559, -999321992333272412789447869095120305238348⟩, ⟨-36807569966415170172816365159143929508145, -36806874166868091445374715957836752194030⟩⟩ else ⟨⟨-999078036599816881672546850674915773925820, -999077333191297831813093068727039772205946⟩, ⟨-42938605886753226971827287524840627381677, -42937905704341631835479682145829882129012⟩⟩))) else (if k < 524 then (if k < 522 then (if k < 521 then ⟨⟨-998795767221133779127776239966924381310876, -998795059325508379892486908046764122079448⟩, ⟨-49068025219257847035411801598790558885340, -49067320625498091394929890263130440037928⟩⟩ else ⟨⟨-998475893773465315344404750485794643934657, -998475181363194024760806746338339378020756⟩, ⟨-55195597194920418344222015658085581950050, -55194888161165521711262449922224981690206⟩⟩) else (if k < 523 then ⟨⟨-998118428300040980149163885756652122533336, -998117711347416705656974115428140625662220⟩, ⟨-61321091114285334220225219521020528109457, -61320377611724005809774640376164963776319⟩⟩ else ⟨⟨-997723384259409798261026365045897270475831, -997722662736556912338555527101101931270942⟩, ⟨-67444276356135703592564382451737400436197, -67443558355791362280561032306991496980127⟩⟩)) else (if k < 526 then (if k < 525 then ⟨⟨-997290776524933628608766725385390619374833, -997290050403806978113539094199109241733441⟩, ⟨-73564922386176115656964881784588797074841, -73564199858905903759186929818598955079010⟩⟩ else ⟨⟨-996820621384227196782963176743220034889996, -996819890636611105967991803370435485826113⟩, ⟨-79682798765712132027736488153939986631059, -79682071682205922859818655080158076665609⟩⟩) else (if k < 527 then ⟨⟨-996312936538544881705147547251807743087628, -996312201136052148872069698228240726106447⟩, ⟨-85797675160326179604629178599713554797808, -85796943491105578782839380279184941390604⟩⟩ else ⟨⟨-995767741102114279601485201463046397399977, -995767001016185167351526900177234999472335⟩, ⟨-91909321348549517512313900083240062948206, -91908585063966857954490391037620433318409⟩⟩)))) else (if k < 536 then (if k < 532 then (if k < 530 then (if k < 529 then ⟨⟨-995185055601416570372172642293358702753017, -995184310803317789415673835497373771612522⟩, ⟨-98017507230529951618069861172698689984191, -98016766300767282203886740244741422721356⟩⟩ else ⟨⟨-994564901974413713450601674545407413836788, -994564152435237399935594809274287231151423⟩, ⟨-104122002836694970293362723914589464858997, -104121257231763038142857656383096258554228⟩⟩) else (if k < 531 then ⟨⟨-993907303569722502248180108110271466872665, -993906549260385188568274762846344270017515⟩, ⟨-110222578336409975257387173469958134692526, -110221828026147201586449778084066648603068⟩⟩ else ⟨⟨-993212285145735508281444644032170881390846, -993211526036977087323029303411090601842965⟩, ⟨-116319004046631281525316269661831875378059, -116318249000702731036598806491556729829512⟩⟩)) else (if k < 534 then (if k < 533 then ⟨⟨-992479872869688948077676489668050446015069, -992479108932071630866205575355077710025389⟩, ⟨-122411050440553560680941779525864315910467, -122410290628449904448415546350833245216280⟩⟩ else ⟨⟨-991710094316677507953559107386180727959348, -991709325520584774658448969875158684112733⟩, ⟨-128498488156251401902596938585651174183013, -128497723547287873707738130823270106268270⟩⟩) else (if k < 535 then ⟨⟨-990902978468616163758425078724300626956308, -990902204784251708015836806593411144558813⟩, ⟨-134581088005314665392717914406617904195476, -134580318568630011470065617317874021383249⟩⟩ else ⟨⟨-990058555713149034669250176517430929101751, -990057777110535701181789781924687227876257⟩, ⟨-140658620981477303095114311046335305670557, -140657846686032725244700764097324264039949⟩⟩))) else (if k < 540 then (if k < 538 then (if k < 537 then ⟨⟨-989176857842505312118692247633600036566811, -989176074291484027490810030304321224038526⟩, ⟨-146730858269239321829973558166529755443512, -146730079083817413853882850853259255041752⟩⟩ else ⟨⟨-988257918052302306930065340452891398013385, -988257129522531003697686007797623178243394⟩, ⟨-152797571252481564234809713809552955641115, -152796787145685241654875630800450045433632⟩⟩) else (if k < 539 then ⟨⟨-987301770940295659724110644153933207361840, -987300977401248193536774063097919574072466⟩, ⟨-158858531523072983169974354679618592349423, -158857742463324406183381176563068706017557⟩⟩ else ⟨⟨-986308452505076761651700282351086988613397, -986307653926041821565239549537588116923643⟩, ⟨-164913510889470085529965651585955318145182, -164912716845009575159267326538199976912062⟩⟩)) else (if k < 542 then (if k < 541 then ⟨⟨-985278000144717434494112926652592901556108, -985277196494797446331641758426500232809609⟩, ⟨-170962281385308221696590790133017622693908, -170961482324193169090414012094023251999090⟩⟩ else ⟨⟨-984210452655361921158176737980550613466532, -984209643903471943896901990432223935989458⟩, ⟨-177004615277984397177045498067090472677054, -177003811168088166017490849117533066231165⟩⟩) else (if k < 543 then ⟨⟨-983105850229766239577310546219169956264321, -983105036344632854718427968979150508412270⟩, ⟨-183040285077231283289161022265173778525778, -183039475886242105261663451364849943775535⟩⟩ else ⟨⟨-981964234455784955011233755479718112504323, -981963415405945148889905851252124033671366⟩, ⟨-189069063543682104087421443043372791090292, -189068249239101967368576950587612792937477⟩⟩))))) else (if k < 560 then (if k < 552 then (if k < 548 then (if k < 546 then (if k < 545 then ⟨⟨-980785648314805427716784601672615839167823, -980784824068605466708938696968643045016396⟩, ⟨-195090723697426077066860246089305476037341, -195089904246569607785469714271523474760905⟩⟩ else ⟨⟨-979570136180129594939810557793959691569113, -979569306705723893522232879207548875703893⟩, ⟨-201105038826554085537591660135829516625075, -201104214196547422163915303215773248301457⟩⟩) else (if k < 547 then ⟨⟨-978317743815303348153399427757446394064764, -978316909080653329773337112583546045264193⟩, ⟨-207111782495694260930506021656571380699090, -207110952653473921548462918207725001041813⟩⟩ else ⟨⟨-977028518372393568440730622685736849028703, -977027678345266519150948162828194946278955⟩, ⟨-213110728554537153674545499961631172880233, -213109893466848896091332101227845878831967⟩⟩)) else (if k < 550 then (if k < 549 then ⟨⟨-975702508390212884891468991630574396219144, -975701663038180799706438605631456098491191⟩, ⟨-219101651146350171677962604629516930802075, -219100810779747846325301979417869288572752⟩⟩ else ⟨⟨-974339763792492222848824188188388027012742, -974338913082930644777461027822430544789182⟩, ⟨-225084324716480965850034244233144031024681, -225083479037325361431004111401776469875489⟩⟩) else (if k < 551 then ⟨⟨-972940335886001210810082793838005792410499, -972939479786088062520165708982661678623558⟩, ⟨-231058524020849442515843497842801666170852, -231057672995307124350965802440195565687962⟩⟩ else ⟨⟨-971504277358616516746514281210117191710366, -971503415835330924815661079489198521167131⟩, ⟨-237024024134428083004934031464151698802490, -237023167728470224030941929907256004711333⟩⟩))) else (if k < 556 then (if k < 554 then (if k < 553 then ⟨⟨-970031642277338186568981476591515484069703, -970030775297459298276774212402773037946727⟩, ⟨-242980600459710251134872119238898251147829, -242979738639111455509301742484976842680141⟩⟩ else ⟨⟨-968522486086254059423277661767446356627814, -968521613616359852038858462483007445560489⟩, ⟨-248928028735166169763001939548516502668438, -248927161465503289027486190858164041320407⟩⟩) else (if k < 555 then ⟨⟨-966976865604452336454092134897247613454974, -966975987610918418973273409949390981877206⟩, ⟨-254866085043686248043934182194595732767535, -254865212290337189798804087574898918615044⟩⟩ else ⟨⟨-965394839023882381628500328449667939616539, -965393955472880788914154899298441193207537⟩, ⟨-260794545821011441506548545729702531864755, -260793667549153970549074300195528684805469⟩⟩)) else (if k < 558 then (if k < 557 then ⟨⟨-963776465907163835158909967876709451706521, -963775576764661814438126693052327257881097⟩, ⟨-266713187864150327552499493654573026164278, -266712304038760859430828324695354790118937⟩⟩ else ⟨⟨-962121807185344122011397867661495135865879, -962120912417102911682606706671270375409425⟩, ⟨-272621788339782579478373293857927019934505, -272620898925634966412944584523973934350340⟩⟩) else (if k < 559 then ⟨⟨-960430925155604439928269535783221718523814, -960430024727178040631256688093606501036401⟩, ⟨-278520124792648522635734056725978925399017, -278519229754312831759673824062785694152333⟩⟩ else ⟨⟨-958703883478914313333392644569601503936081, -958702977355648251234841404477644941522500⟩, ⟨-284407975153924456867297933965169648522939, -284407074455765740737014733570135658106088⟩⟩)))) else (if k < 568 then (if k < 564 then (if k < 562 then (if k < 561 then ⟨⟨-956940747177634801425322596099399176154166, -956939835324664883672228870388331295524963⟩, ⟨-290285117749583429893368114068659290346956, -290284211355760489220290727698654426300292⟩⟩ else ⟨⟨-955141582633070450696380956945515416659438, -955140665015321512989403989004487380938004⟩, ⟨-296151331308741146870428575491892965140571, -296150419183205285424542425221225729916491⟩⟩) else (if k < 563 then ⟨⟨-953306457582970084045592678453953633866057, -953305534165154730284111399194531269344662⟩, ⟨-302006394971986701903411111994181249681766, -302005477078480473538965220651836386315838⟩⟩ else ⟨⟨-951435441118976520579663101188126336880571, -951434511865593854530016672705957488994019⟩, ⟨-307850088299697817864596857069178926574545, -307849164601753765618066329744456314380839⟩⟩)) else (if k < 566 then (if k < 565 then ⟨⟨-949528603684025322118908242529687869323936, -949527668559359671057005764068136604797752⟩, ⟨-313682191280340281455368891346458432614139, -313681261741279668665469315747405232850139⟩⟩ else ⟨⟨-947586017069692664344169394991427679450499, -947585076037812294623358391327059901837116⟩, ⟨-319502484338751261042074559129731304031244, -319501548921682794441334402543940132265445⟩⟩) else (if k < 567 then ⟨⟨-945607754413492432436173365941798221240973, -945606807438248256930959564724055645443652⟩, ⟨-325310748344406195404062444913714212307863, -325309807012224740131167451421570163261808⟩⟩ else ⟨⟨-943593890196122642970470652363837516199421, -943592937241146920346382668029755019713059⟩, ⟨-331106764619668942150506721942037225908131, -331105817335054228632336474263826933630061⟩⟩))) else (if k < 572 then (if k < 570 then (if k < 569 then ⟨⟨-941544500238661295738923493710494250648205, -941543541267366321498515360118256325876507⟩, ⟨-336890314948024875192897494725786973088900, -336889361673440197844878689471403250681648⟩⟩ else ⟨⟨-939459661699711761072652252857806433360838, -939458696675288550327334273429897348729362⟩, ⟨-342661181582296621302036086847846776468859, -342660222279987528995139668735574883631392⟩⟩) else (if k < 571 then ⟨⟨-937339453072497810141310257532698345611452, -937338481957914772058394359090795883991081⟩, ⟨-348419147252842126432004804955853437577668, -348418181884835104674414903458215599629414⟩⟩ else ⟨⟨-935183954181908397599472559989353617983661, -935182976939910001473512233149770330384568⟩, ⟨-354163995175734743158856930842149528652015, -354163023703835887940038530313771573532896⟩⟩)) else (if k < 574 then (if k < 573 then ⟨⟨-932993246181492307842721661056694682232651, -932992262774597740739918634517889205865106⟩, ⟨-359895509060925031258669508716992011467259, -359894531446718714503258948901737555078144⟩⟩ else ⟨⟨-930767411550402778023621870939863429894822, -930766421940904593947761887642693162139409⟩, ⟨-365613473120383964138093419487527625441024, -365612489325231490716731155857141719561616⟩⟩) else (if k < 575 then ⟨⟨-928506534090292212861122576003665512570639, -928505538240254973389191004320130274607130⟩, ⟨-371317672076227234530596346796819081219316, -371316682061265490774514887835659555730555⟩⟩ else ⟨⟨-926210698922157108155948341256767465569616, -926209696793416014491262852332206552377601⟩, ⟨-377007891168820353583198183918695013501658, -377006894894960447249069753560213959044939⟩⟩)))))) else (if k < 608 then (if k < 592 then (if k < 584 then (if k < 580 then (if k < 578 then (if k < 577 then ⟨⟨-923879992483133301799149758510831897295099, -923878984037292818189531919844363177045161⟩, ⟨-382683916164864238181618414928949977507085, -382682913592790129812856651117187423641933⟩⟩ else ⟨⟨-921514502523241672931132672048775335329844, -921513487721674141399323035471524503138737⟩, ⟨-388345533365460982096363802893029772725329, -388344524455628107726761685860197270115239⟩⟩) else (if k < 579 then ⟨⟨-919114318102084411774084467319424196566128, -919113296905928658107286554771508898118007⟩, ⟨-393992529614159507278354674589443650541555, -393991514326793392423626869007912101424979⟩⟩ else ⟨⟨-916679529585491984521704254929860383460168, -916678501955651915466821755823857133863279⟩, ⟨-399624692304980792390191116485733811582187, -399623670600075657272672998193675272347185⟩⟩)) else (if k < 582 then (if k < 581 then ⟨⟨-914210228642120919526448956953320205396413, -914209194539264111137257434349265193472359⟩, ⟨-405241809390422376428067970810772332488915, -405240781227739732379505779274256141529821⟩⟩ else ⟨⟨-911706508240002542876059616542980338794275, -911705467624558819958229063679131447439915⟩, ⟨-410843669389441836069630694759943047005481, -410842634728509073056677494693571048907325⟩⟩) else (if k < 583 then ⟨⟨-909168462643042793297861995216659937834296, -909167415475202799897419676898202689443337⟩, ⟨-416430061395418936174693542980437339458814, -416429020195527901391403980400502393891408⟩⟩ else ⟨⟨-906596187407473248171173166698240438305024, -906595133647187009051667309324964590597033⟩, ⟨-422000775084096153668687349186060172517691, -421999727304301721139980536334928410123726⟩⟩))) else (if k < 588 then (if k < 586 then (if k < 585 then ⟨⟨-903989779378253494265022017797532066264466, -903988718985228967318316065018078975005280⟩, ⟨-427555600721497275852936186661912232713080, -427554546320615906992670434362940445356887⟩⟩ else ⟨⟨-901349336685424978650237168206470755973197, -901348269619126598185531483852171444828935⟩, ⟨-433094329171823775011349724238246182917025, -433093268108432070078325246882557635943615⟩⟩) else (if k < 587 then ⟨⟨-898674958740416477061701854410712536216160, -898673884960063687917044917941238402178109⟩, ⟨-438616751905328662019830084974861725556680, -438615684137761902414706219992201283929259⟩⟩ else ⟨⟨-895966746232301318808153012283039450897719, -895965665696867101228367301847365696212852⟩, ⟨-444122661006167522512596957643901417844222, -444121586492518203858378855378584461156162⟩⟩)) else (if k < 590 then (if k < 589 then ⟨⟨-893224801124006509143242557045346042799961, -893223713792215894367851438726071386980298⟩, ⟨-449611849180226440018700683063279272529462, -449610767878342795967116821793018647567499⟩⟩ else ⟨⟨-890449226648473891822614314033941703767188, -890448132478802468327015340124434988138904⟩, ⟨-455084109762926511352187695142694227206363, -455083021630411028057943946793527221212633⟩⟩) else (if k < 591 then ⟨⟨-887640127304773496377412014695470685968479, -887639026255445906710199066103204357837201⟩, ⟨-460539236727004660420673277898471332711183, -460538141721212581625231579993956510469468⟩⟩ else ⟨⟨-884797608854169216434854257404399062295798, -884796500883157644593845932547248793221713⟩, ⟨-465977024690270457509429924656782991099220, -465975922768308280175619890284623315867460⟩⟩)))) else (if k < 600 then (if k < 596 then (if k < 594 then (if k < 593 then ⟨⟨-881921778316136967211223564823208591884139, -881920663381159616500408106676529477011599⟩, ⟨-471397268923338652001482057676017818475484, -471396160042062612439912064770039999504698⟩⟩ else ⟨⟨-879012743964335472091751078839391173455016, -879011622022855033401008930008943306722535⟩, ⟨-476799765357337127408575473716404868546708, -476798649473351677836465904664883584378152⟩⟩) else (if k < 595 then ⟨⟨-876070615322529829995368660789999018221816, -876069486331751940444482430457965040593758⟩, ⟨-482184310591589988513228197946543913398498, -482183187661246263985943537295979211509155⟩⟩ else ⟨⟨-873095503160468017000079061406606320241479, -873094367077339708888187264473271142231565⟩, ⟨-487550701901275491358333616616286873982215, -487549571880669767013542045207501567070013⟩⟩)) else (if k < 598 then (if k < 597 then ⟨⟨-870087519489710477476695459391657846629623, -870086376270918617477990833781144618948760⟩, ⟨-492898737245058527767941568405129313565992, -492897600090030666321980503337852411887006⟩⟩ else ⟨⟨-867046777559412961744857325030712459276988, -867045627161382680290972834531426735922790⟩, ⟨-498228215272697377040852845511327302216973, -498227070938829266476526553483014012186917⟩⟩) else (if k < 599 then ⟨⟨-863973391852062769025473751074018451585195, -863972234230955879814639524747189548397262⟩, ⟨-503538935332624438427491219933105280742885, -503537783775238419812172163252717079321414⟩⟩ else ⟨⟨-860867478079168556218011835169245575874885, -860866313190881965790704266703828259313132⟩, ⟨-508830697479500658980128192238604084400507, -508829538653657944352677138607408662490958⟩⟩))) else (if k < 604 then (if k < 602 then (if k < 601 then ⟨⟨-857729153176903874779270349338298801119609, -857727980977067982099710367096282476865702⟩, ⟨-514103302481743372356892277703257546189754, -514102136342242452621553403028764404460991⟩⟩ else ⟨⟨-854558535301704599722391972854031823579808, -854557355745681685704883079992285356939877⟩, ⟨-519356551829027265161059511726865988415244, -519355378330402307926125736054034154641003⟩⟩) else (if k < 603 then ⟨⟨-851355743825820416490805205900342825349604, -851354556868703023409533266044998462569993⟩, ⟨-524590247739758188408857283483513452880689, -524589066836277425707537889764990742893897⟩⟩ else ⟨⟨-848120899332820533191484365597857808847555, -848119704929429833912030259172008439180659⟩, ⟨-529804193168519532741381502621373324051811, -529803004814183638571938682595282914893167⟩⟩)) else (if k < 606 then (if k < 605 then ⟨⟨-844854123613053787395307671307440054383525, -844852921717937944365750856774785057566954⟩, ⟨-534998191813490887029188977026162029567482, -534996995962031344651042313928764462284860⟩⟩ else ⟨⟨-841555539659063318429314467951136121855574, -841554330226495832368430136853937878818778⟩, ⟨-540172048123838701061643839844594155600985, -540170844728716159983771859971830193989768⟩⟩) else (if k < 607 then ⟨⟨-838225271660955977796248469629556772782305, -838224054644934026015923370199702921466541⟩, ⟨-545325567307078674067129623393192249547096, -545324356321481296664725413467841380163549⟩⟩ else ⟨⟨-834863445001726652060860128563264576745137, -834862220355969416359472235614756198670859⟩, ⟨-550458555336409591874747452600369171790853, -550457336713251389569710933240393845476752⟩⟩))))) else (if k < 624 then (if k < 616 then (if k < 612 then (if k < 610 then (if k < 609 then ⟨⟨-831470186252537674239963688547881051164065, -831468953930484658303088702975093394031350⟩, ⟨-555570818958018336603065743173689573719808, -555569592649937495543538496143682842478829⟩⟩ else ⟨⟨-828045623167953501424139257015438060927192, -828044383122762837668562412093935186897779⟩, ⟨-560662165698355793846827268767110560524948, -560660931657712990020596822690865637003685⟩⟩) else (if k < 611 then ⟨⟨-824589884681130838043173664294008709387567, -824588636865677583839798483591412858225745⟩, ⟨-565732403871383383428214644675614594360621, -565731162050260087144433815966244194393838⟩⟩ else ⟨⟨-821103100898964385864782563535623962089596, -821101845265838809075639041982358058185195⟩, ⟨-570781342585789940885283910789577513660165, -570780092935986710558567159096673914292531⟩⟩)) else (if k < 614 then (if k < 613 then ⟨⟨-817585403097188403486787005133733141647268, -817584139598694257250950155981586710907453⟩, ⟨-575808791752178677986456343185967086074283, -575807534225213443157029118958618939596665⟩⟩ else ⟨⟨-814036923715434259746667697061627842672258, -814035652303587046449503508286622648437631⟩, ⟨-580814562090223951686468854578202407837395, -580813296637330285209657575598612471274009⟩⟩) else (if k < 615 then ⟨⟨-810457796352244167129226698276842104602751, -810456516978769391488986257586196586487183⟩, ⟨-585798465135797572075880946506340306787476, -585797191707922951413840525569859445248657⟩⟩ else ⟨⟨-806848155760041282902887008415315045738920, -806846868376372694108270871430106380153651⟩, ⟨-590760313248064381023078354691075000717051, -590759031795868438571261097010884422009185⟩⟩))) else (if k < 620 then (if k < 618 then (if k < 617 then ⟨⟨-803208137840056367357893299470519538200393, -803206842397334190189807075818328655220602⟩, ⟨-595699919616546834364657105528735750472316, -595698630090399596745131286850495871525375⟩⟩ else ⟨⟨-799537879637211190155280036148560855390787, -799536576086280345025598637964547027663833⟩, ⟨-600617098268158321667073118088574982615930, -600615800618138437920401627742018754818949⟩⟩) else (if k < 619 then ⟨⟨-795837519334958877423884871674987183926649, -795836207626367189263636893133686228381855⟩, ⟨-605511664074204958759457805335268302098067, -605510358250097917366446877261884313543109⟩⟩ else ⟨⟨-792107196250081393863844176318534077668958, -792105876334077789792819435967484424906735⟩, ⟨-610383432757355589424485036768592224507413, -610382118708651924088710280588635377367054⟩⟩)) else (if k < 622 then (if k < 621 then ⟨⟨-788347050827444355728852821166542647413506, -788345722653977051438225185578396938138289⟩, ⟨-615232220898579733831084633029777562362963, -615230898574473217952696300994207898148463⟩⟩ else ⟨⟨-784557224634709372165941139469092708666685, -784555888153424046945085341548888416584461⟩, ⟨-620057845944053222499587208384833791891448, -620056515293439052270488877049133940149610⟩⟩) else (if k < 623 then ⟨⟨-780737860357004113990557839541767470450472, -780736515517242074328823092103598079539197⟩, ⟨-624860126212031255806509224504281081984756, -624858787183504221856593816515967942490538⟩⟩ else ⟨⟨-776889101791550310566288344080389895187951, -776887748542346642260073113330726855140259⟩, ⟨-629638880899688630262599763502191942277567, -629637533441541277786314069269994260106451⟩⟩)))) else (if k < 632 then (if k < 628 then (if k < 626 then (if k < 625 then ⟨⟨-773011093842249877042523660283801994049617, -773009732132331585737574988809278997585198⟩, ⟨-634393930089926874033925596126655142492831, -634392574150147651326019161497231721008764⟩⟩ else ⟨⟨-769103982514229375779765807336318472502651, -769102612292013515878203046187660239237997⟩, ⟨-639125094758148035421622071864009115360890, -639123730284419430750518480334298479109725⟩⟩) else (if k < 627 then ⟨⟨-765167914908343017360952693193426483618530, -765166536121934809222089401683203387141155⟩, ⟨-643832196778994869271437286041810961218254, -643830823718691536018245466445733987146257⟩⟩ else ⟨⟨-761203039215634408148149080790678729415577, -761201651812825343511758164581992169568480⟩, ⟨-648515058933057167549298616023921749640863, -648513677233244037540058832916263874590349⟩⟩)) else (if k < 630 then (if k < 629 then ⟨⟨-757209504711757252897122145452692692528065, -757208108640023188457358012211927373726468⟩, ⟨-653173504913543981593786434020407273639540, -653172114520974366552120051903723020405111⟩⟩ else ⟨⟨-753187461751355222487641624473613934460367, -753186056957854461545399225497509908936756⟩, ⟨-657807359332921484840561607915237121344621, -657805960194035165887465545682775715118390⟩⟩) else (if k < 631 then ⟨⟨-749137061762401198364757516191540166024487, -749135648193972560485811595602215338512740⟩, ⟨-662416447729516226107412945977827392674546, -662415039790437531234508938041206889822422⟩⟩ else ⟨⟨-745058457240496106815754816759235719617649, -745057034843656985421583490595702008731261⟩, ⟨-667000596574083524831619322424152917441374, -666999179780619394273734661421856218728305⟩⟩))) else (if k < 636 then (if k < 634 then (if k < 633 then ⟨⟨-740951801743127557728907305526032090357089, -740950370464071965546662224751963166903927⟩, ⟨-671559633276340760963709780338998377525646, -671558207573978800396230116441788831208736⟩⟩ else ⟨⟨-736817249883888503993493623895146375574933, -736815809668485106291134421293826012714521⟩, ⟨-676093386191465313543404035875191835737821, -676091951525371835029400032775727135793740⟩⟩) else (if k < 635 then ⟨⟨-732654957326656139205741861367376557226639, -732653508120446274737905325707813757874745⟩, ⟨-680601684626556903314475741783643479064222, -680600240941574953926163922635196835114475⟩⟩ else ⟨⟨-728465080779731252842376896288585979094616, -728463622527926942432101341121316432118089⟩, ⟨-685084358847064096075451499411460731407448, -685082906087711474114105440316238178334184⟩⟩)) else (if k < 638 then (if k < 637 then ⟨⟨-724247777989938263552201476182213790381764, -724246310637420206233174058155949116541892⟩, ⟨-689541240083174724812389479769190381976380, -689539778193641983550370606857360401409660⟩⟩ else ⟨⟨-720003207736686152696591412724176370978166, -720001731228001709340130688298265001819211⟩, ⟨-693972160536169990018421824669974430906730, -693970689460318428886549426198281964868412⟩⟩) else (if k < 639 then ⟨⟨-715731529825990521741871571428460387320543, -715730044105351686092399344079932277150386⟩, ⟨-698376953384741998972243603876137225153848, -698375473066101642115271263846305449261632⟩⟩ else ⟨⟨-711432905084456998570207132846032635609270, -711431410095738355612502618017823455738339⟩, ⟨-702755452791274506124236518206460185268543, -702753963173042068246746995388680826574589⟩⟩))))))) else (if k < 704 then (if k < 672 then (if k < 656 then (if k < 648 then (if k < 644 then (if k < 642 then (if k < 641 then ⟨⟨-707107495353226219230838784378717271200621, -707105991039962890811904289066045241521618⟩, ⟨-707107493908086618124375937113536743222030, -707105994933123457548948535582522579664479⟩⟩ else ⟨⟨-702755463481880613100156282542179624835891, -702753949787266190728056943039410889860926⟩, ⟨-711432912883639228420433080639069332336886, -711431404494469287279476767405189387615524⟩⟩) else (if k < 643 then ⟨⟨-698376973322313220857187738637028369543555, -698375450189197685598758365933396735516339⟩, ⟨-715731546868703947758197703014115663113109, -715730029007511679240379607367709260137990⟩⟩ else ⟨⟨-693972189722558776110527883404003275289049, -693970657093446405509367613281534419734805⟩, ⟨-720003234022494298327457678400346274516135, -720001706631122580899190138382290417403082⟩⟩)) else (if k < 646 then (if k < 645 then ⟨⟨-689541278520587282933483640627184795263722, -689539736337634544869183856828356950997000⟩, ⟨-724247813518758940718227267056489699133218, -724246276538706979240207253111927307134623⟩⟩ else ⟨⟨-685084406538060322976226095292517303857941, -685082854743073756385298971230115813679613⟩, ⟨-728465125551836704281162062031880182420911, -728463578924257917939484588376089920673183⟩⟩) else (if k < 647 then ⟨⟨-680601741574050327226951217511387061654979, -680600180108484409605445186820870439348882⟩, ⟨-732655011342673192924181864602257149835269, -732653455008373089895073876996628910295408⟩⟩ else ⟨⟨-676093452398723048888414668905076865464364, -676091881203678050495719169512742593913808⟩, ⟨-736817313144798739823988868159085063672488, -736815747044232778590732054418360138343230⟩⟩))) else (if k < 652 then (if k < 650 then (if k < 649 then ⟨⟨-671559708746983475221666176650027150133781, -671558127763203299904521098659840786277564⟩, ⟨-740951874250267485986363079090028856235017, -740950298323538923226493067364646944941220⟩⟩ else ⟨⟨-667000681312085417585314150226702066593787, -666999090479955430140549536414977226659215⟩, ⟨-745058538995557359052785082202788309013899, -745056953182415084013170553434945109917918⟩⟩) else (if k < 651 then ⟨⟨-662416541739205020266149612567423337193604, -662414940998749860260188293105732837271802⟩, ⟨-749137152767430730223022961278520888926691, -749135557007267085499941287636619550394126⟩⟩ else ⟨⟨-657807462618978430055398635333097934924187, -657805851909859812018058606911276382400717⟩, ⟨-753187562008755528643769989273845089727624, -753185956240604117284606101132641672082681⟩⟩)) else (if k < 654 then (if k < 653 then ⟨⟨-653173617481003869874203163077401561362442, -653171996742518369783837628132302588117715⟩, ⟨-757209614224286594102176869535869241398467, -757207998386820072944879130879292814537584⟩⟩ else ⟨⟨-648515180787308361092100581657093940961659, -648513549958385189068611627076857724155225⟩, ⟨-761203157986407050360130788399971522676879, -761201532017934909526061705455499447151250⟩⟩) else (if k < 655 then ⟨⟨-643832327925779340513232175874120285622266, -643830686944978099634989073375296842269824⟩, ⟨-765168042940829482970336969295769993091767, -765166406779295811425657550722462252245742⟩⟩ else ⟨⟨-639125235203561419326709620222027433062491, -639123584009069850486894653505743174768966⟩, ⟨-769104119812256706928600129048917814796889, -769102473395237944028824638938127410881001⟩⟩)))) else (if k < 664 then (if k < 660 then (if k < 658 then (if k < 657 then ⟨⟨-634394079840418532629957093653278623129410, -634392418370050245347350641238331114132905⟩, ⟨-773011240410001911038126252090131656363210, -773009583674704583969978930123450090083923⟩⟩ else ⟨⟨-629639039962061729436875093920308774748700, -629637368153253918535577401910376684822249⟩, ⟨-776889257633567967391112137167477554670316, -776887590516826414425309184117462809961230⟩⟩) else (if k < 659 then ⟨⟨-624860294593442854376291491104663348465395, -624858612383254002448361137640913235306898⟩, ⟨-780738025478185695910303651203425703685850, -780736347916459775378372373047092608016177⟩⟩ else ⟨⟨-620058023652014373570327099513385639900960, -620056330977121939134795562741560022516501⟩, ⟨-784557399040310875438525663513292184496506, -784555710969683660346258114124696593652995⟩⟩)) else (if k < 662 then (if k < 661 then ⟨⟨-615232407940955598456958714346752661961638, -615230704737653689728156688719262411161751⟩, ⟨-788347234523079794417359050323133806218190, -788345535879255252606979791267898279574223⟩⟩ else ⟨⟨-610383629142365562586164164482290787118798, -610381915346562596763768306331128693141160⟩, ⟨-792107389241723135757104478448111098474444, -792105679960023795529711164946725156467905⟩⟩) else (if k < 663 then ⟨⟨-605511869810422807674533845138298986631414, -605510145357639155667212447783527595643594⟩, ⟨-795837721628937992068870128811970827779083, -795836001644302593178181513475801405910369⟩⟩ else ⟨⟨-600617313364512336449084145336483549375298, -600615578189877952943086826506254914535941⟩, ⟨-799538091240217809005992044752473239207940, -799536360487198938933910645109911626404266⟩⟩))) else (if k < 668 then (if k < 666 then (if k < 665 then ⟨⟨-595700144082319991047163269517066861617613, -595698398120572029830663079395336201102184⟩, ⟨-803208358759140056045982037390411093087368, -803206617171901771469948119270631098162665⟩⟩ else ⟨⟨-590760547092894516965752629954835555101567, -590758790278374931419209036466234240484945⟩, ⟨-806848386002611425635739414676183576760741, -806846633514926858997319080840931061167470⟩⟩) else (if k < 667 then ⟨⟨-585798708369677573770091083161884420360814, -585796940636330702432359041750345117008953⟩, ⟨-810458035926070363221799301558548759181328, -810456272471319314305412323080000143820520⟩⟩ else ⟨⟨-580814814723501954978338994158434425384701, -580813036004872092097702741793716285451494⟩, ⟨-814037172628646732293861783348016144206563, -814035398139813244724014349509506094773952⟩⟩)) else (if k < 670 then (if k < 669 then ⟨⟨-575809053795558280735909002523036695103645, -575807264024787231714669309329012485887201⟩, ⟨-817585661358278420183692050153773279973726, -817583875767948342748535820360527853405339⟩⟩ else ⟨⟨-570781614050330428080075370644138370391191, -570779813160155049720765716610681128044195⟩, ⟨-821103368516784691982641386995210112492889, -821101571757143224691133084457767672549913⟩⟩) else (if k < 671 then ⟨⟨-565732684768499964772489228399833689667234, -565730872691249690233239726216091814930496⟩, ⟨-824590161664896101569451206207474541532652, -824588353667725326348836477007325506048331⟩⟩ else ⟨⟨-560662456039819853844228575754668328658228, -560660632707414202210236412858004781558659⟩, ⟨-828045909527240770375606047396806392705625, -828044090223917166315397398839727024885830⟩⟩))))) else (if k < 688 then (if k < 680 then (if k < 676 then (if k < 674 then (if k < 673 then ⟨⟨-555571118755957697154955628662577580833142, -555569284099903767532457330979106831730581⟩, ⟨-831470481997286846158234996026921822395714, -831468651318778789206296303683248280434451⟩⟩ else ⟨⟨-550458864603308787414596436056547730007063, -550457018554698737453170341331970732744250⟩, ⟨-834863750142240955700362446871681705641282, -834861908019106202716151759013272878184466⟩⟩) else (if k < 675 then ⟨⟨-545325886055779239252655478753625444064161, -545324028545287748001112427423397677887488⟩, ⟨-838225586207902467015116449087401979846049, -838223732570285624084574598846580211930557⟩⟩ else ⟨⟨-540172376367539471046788388911420641406216, -540170507325421186047334773593388956397653⟩, ⟨-841555863623473378294253637811238389661763, -841553998401103353210258475664510228434150⟩⟩)) else (if k < 678 then (if k < 677 then ⟨⟨-534998529565748310338536588891186557508877, -534996648921835278863316528126844219086708⟩, ⟨-844854457006323652511991343834441920011319, -844852580128511091323726204178067853554920⟩⟩ else ⟨⟨-529804540443247996770136513810628995388906, -529802648126947081103679009826367692546931⟩, ⟨-848121242166711818272586979827159261355573, -848119353562346525806597273554505792135876⟩⟩) else (if k < 679 then ⟨⟨-524590604551230357572011512232592385090680, -524588700491520634242523994300434937001540⟩, ⟨-851356096112460659174309073911042086180810, -851354195710009003429442631981227714118425⟩⟩ else ⟨⟨-519356918191874431715895262155320977588657, -519355002317304574577756884530812698446241⟩, ⟨-854558897053587815653339949881150259443866, -854556984781090115971184908708383457208078⟩⟩))) else (if k < 684 then (if k < 682 then (if k < 681 then ⟨⟨-514103678410955819923480732416683306371874, -514101750649641466992697166612862577654951⟩, ⟨-857729524406891124968673376938457054764554, -857727600191959023880521972719932104622214⟩⟩ else ⟨⟨-508831082990428038784997891856565930519840, -508829143270049142728784104835116795694275⟩, ⟨-860867858800488526693157619749518522516349, -860865922570302345343935223138931346824486⟩⟩) else (if k < 683 then ⟨⟨-503539330440976158296156442067695365711731, -503537378688774320477215062313512196569432⟩, ⟨-863973782078312362786421054219448981242637, -863971833759618439835427106458331857441676⟩⟩ else ⟨⟨-498228619994543003165407140694580134981016, -498226656137318791140867460473342663487244⟩, ⟨-867047177304557903042439473060719224740132, -867045216823665916940150657078333009849134⟩⟩)) else (if k < 686 then (if k < 685 then ⟨⟨-492899151596828199276437503316331877209546, -492897175560938447650813924944056669596859⟩, ⟨-870087928768085928427896743294229320242097, -870085956050866202967482715517588067897470⟩⟩ else ⟨⟨-487551125899760347713185932668352648601903, -487549137611115442244104716456642100940094⟩, ⟨-873095921986779206557188710613510709388906, -873093936958659999598787008291746514034356⟩⟩) else (if k < 687 then ⟨⟨-482184744253942609766394132874268546921232, -482182743638003754621223621525299108323182⟩, ⟨-876071043711852695285859051055704998424616, -876069046297817470551048352656687799570272⟩⟩ else ⟨⟨-476800208701071987341782932333713888921726, -476798195682848455402684987775017037572449⟩, ⟨-879013181932117312146369791678899581495479, -879011172056701993979669521079027183997266⟩⟩)))) else (if k < 696 then (if k < 692 then (if k < 690 then (if k < 689 then ⟨⟨-471397721966332584180293672545069408176612, -471395696470378950294592843205085924399283⟩, ⟨-881922225878197109098332869476709734059741, -881920203465487320091942174813399738724007⟩⟩ else ⟨⟨-465977487450763134280448835196243801678044, -465975449401176491352590751074942632713705⟩, ⟨-884798066026699693819596552076817797284080, -884796031000327975196966933701045395320463⟩⟩) else (if k < 691 then ⟨⟨-460539709223599084881714694655850417502304, -460537658544016242702456340645251822479094⟩, ⟨-887640594104339740524825757834617370652279, -887638546387482755178039043077838340456951⟩⟩ else ⟨⟨-455084592014589522325759021818617884640451, -455082528628184189033600842837221475823121⟩, ⟨-890449703092015435064372014651877865672903, -890447642607391153139668956253393859178646⟩⟩)) else (if k < 694 then (if k < 693 then ⟨⟨-449612341206289230059652159704986582626091, -449610265035769176128885380444904516190308⟩, ⟨-893225287228837700828230491565877472121158, -893223213898702567753404977593371212224878⟩⟩ else ⟨⟨-444123162826326168981324481571397272681997, -444121073793930373630426554989233632284018⟩, ⟨-895967242016112053757661510149398675633550, -895965155762258140604401191941045545540506⟩⟩) else (if k < 695 then ⟨⟨-438617263539644671252932078866576330128978, -438615161567140451166398786804474025411792⟩, ⟨-898675464221272936550545261770977934731373, -898673364965025072624161308539236866362348⟩⟩ else ⟨⟨-433094850640724639622160670835089538505473, -433092735649404759878215063015594271454955⟩, ⟨-901349851881770383935673974494445293648467, -901347739543983271484020624318432001465886⟩⟩))) else (if k < 700 then (if k < 698 then (if k < 697 then ⟨⟨-427556132045777045194880754252271416781497, -427554003956456812290846803880565852082069⟩, ⟨-903990304308908872685898130053696390186594, -903988178809964183618636702459226683865369⟩⟩ else ⟨⟨-422001316284916017494920908964922492910320, -421999175017930354361393459676612394958968⟩, ⟨-906596722091638211840264957165508540494635, -906594583351441666348976997610056543420043⟩⟩) else (if k < 699 then ⟨⟨-416430612494307821528017346141897718183968, -416428457969508324422299601286255329476953⟩, ⟨-909169007100296330410950545262797347706948, -909166855038274757379950761716744680841015⟩⟩ else ⟨⟨-410844230408297017437193051446185757552689, -410842062545048994605808487775356420124005⟩, ⟨-911707062490303821661823550497594613363687, -911704897025402200758865151901768913561877⟩⟩)) else (if k < 702 then (if k < 701 then ⟨⟨-405242380351510099195886472519119473950176, -405240199068689591195303621193557029641990⟩, ⟨-914210792705810104861820419223118525357495, -914208613756488590197223349711860975670006⟩⟩ else ⟨⟨-399625273230936909633055286000782821083861, -399623078446927691197091289197959704204234⟩, ⟨-916680103483291067237890949021939811555874, -916677910967521992479957305083630765055727⟩⟩) else (if k < 703 then ⟨⟨-393993120527990129921193430788020290424098, -393990912160680693262885626739777481078551⟩, ⟨-919114901855098050679020262439818085745416, -919112695690362915512930857141542203515384⟩⟩ else ⟨⟨-388346134290543142483687809750844146351737, -388343912257323661918741797204848202978338⟩, ⟨-921515096152958049574680108064796457545201, -921512876256244487391391681438123548551133⟩⟩)))))) else (if k < 736 then (if k < 720 then (if k < 712 then (if k < 708 then (if k < 706 then (if k < 705 then ⟨⟨-382684527124946567092173762682227641501484, -382682291342705844870411421899920870238935⟩, ⟨-923880596011424988007939859615592885581012, -923878362299223714708923801473705195153135⟩⟩ else ⟨⟨-377008512188023770727494943602761312358922, -377006262573146163958036719228809282150478⟩, ⟨-926211312371281946365306499030300891477026, -926209064759583690168287123893334660009123⟩⟩) else (if k < 707 then ⟨⟨-371318303179045652569503365356821069275050, -371316039647407981124725720825162883662211⟩, ⟨-928507157482894209272093900138828141786091, -928504895887186621402257267456806655124165⟩⟩ else ⟨⟨-365614114331685006261219299454192935605115, -365611836798653441543830606877115758582327⟩, ⟨-930768044909513008613675347138877626827574, -930765769244777554764128327333607523714916⟩⟩)) else (if k < 710 then (if k < 709 then ⟨⟨-359896160405950762361779062243136458792155, -359893868786377696818655269647047729560259⟩, ⟨-932993889530529837259279716987436042382341, -932991599711238669703843438540004249962144⟩⟩ else ⟨⟨-354164656680102414660102530945474791859983, -354162350888323311925817723794978611946771⟩, ⟨-935184607544681210965981238237345677672589, -935182303484794021206703186519394245835411⟩⟩) else (if k < 711 then ⟨⟨-348419818942544934767282995414425223826319, -348417498892375160319559414968722359541655⟩, ⟨-937340116473203757806135145750389846421021, -937337798086164609637199993766418999713045⟩⟩ else ⟨⟨-342661863483704480140311574713349979558323, -342659529088436112348898745087749427762417⟩, ⟨-939460335162939516331656642390245180947450, -939458002361673659200667350133347939259604⟩⟩))) else (if k < 716 then (if k < 714 then (if k < 713 then ⟨⟨-336891007087885201412869254286643455592019, -336888658260283822862642576186067348553189⟩, ⟨-941545183789391325563157945497965728324311, -941542836486301988110045741127491661360448⟩⟩ else ⟨⟨-331107467025107455620524404678512523093392, -331105103677408924588869869504370501660409⟩, ⟨-943594583859728191770977259559066937762389, -943592221966693355424081784825943927821222⟩⟩) else (if k < 715 then ⟨⟨-325311461042927732607735635100097748471518, -325309083086834934575559171216987661266459⟩, ⟨-945608458215740518898483533144092409604214, -945606081644109671406622669992448634503207⟩⟩ else ⟨⟨-319503207358240602592552657880270131968694, -319500814704920181667520013808924639083957⟩, ⟨-947586731036745091365650921046181504751182, -947584339697335960144273588516407371506061⟩⟩)) else (if k < 718 then (if k < 717 then ⟨⟨-313682924649062993541805571764286772409391, -313680517209142063671681541319428514370092⟩, ⟨-949529327842439699882695914264719970632824, -949526921645534965051480406953452877024448⟩⟩ else ⟨⟨-307850832046301107674850128500712556815227, -307848409729863943528064302626491923242660⟩, ⟨-951436175495707302799486896097105950772033, -951433754351051289788012099565426164071507⟩⟩) else (if k < 719 then ⟨⟨-302007149125500287067568081043161404358996, -302004711842084994457388142355188687677232⟩, ⟨-953307202205369617416399052074393547698103, -953304766022164969013776088638748686224359⟩⟩ else ⟨⟨-296152095898578138970283014304179458131434, -296149643557173304698225844996429890854605⟩, ⟨-955142337528890037586225572441839056962523, -955139886215794365309833074464157480643027⟩⟩)))) else (if k < 728 then (if k < 724 then (if k < 722 then (if k < 721 then ⟨⟨-290285892805541232083518961427344809106937, -290283425314582553076874484944025795652073⟩, ⟨-956941512375025775844597256323444406958031, -956939045840148290502314504997149581547143⟩⟩ else ⟨⟨-284408760706185675654077880972382994607799, -284406277973552567271660574206797172072917⟩, ⟨-958704659006429130218035127651055230189928, -958702177157327251537613704745125440447529⟩⟩) else (if k < 723 then ⟨⟨-278520920871781893860719425400802491674531, -278518422804794077240197792519837129811054⟩, ⟨-960431711042197777774192531167654603309692, -960429213785873722972648880454597627919070⟩⟩ else ⟨⟨-272622594976743908553769523029046542603521, -272620081482157976873154485513566838113736⟩, ⟨-962122603460373998897962277578822706938470, -962120090703271350063110632772764422003499⟩⟩)) else (if k < 726 then (if k < 725 then ⟨⟨-266714005090283443996240721324179717194672, -266711476074289407521339822467519442477848⟩, ⟨-963777272600392738199858496652016193211008, -963774744248392988355335974482497155843583⟩⟩ else ⟨⟨-260795373668049167825495039957819858640666, -260792829036266977614360556705723366287019⟩, ⟨-965395656165478409889359546075264266068562, -965393112123897487613722797306356306830173⟩⟩) else (if k < 727 then ⟨⟨-254866923543751383014097742900680171523982, -254864363201227433148713214198117277656593⟩, ⟨-966977693224990357375645089134220338557323, -966975133398575129845340717414807369138392⟩⟩ else ⟨⟨-248928877920772486156276890925160920741696, -248926301771976094370938180131682520696869⟩, ⟨-968523324216716878791304642053079730683764, -968520748509641633116533610781150836284115⟩⟩))) else (if k < 732 then (if k < 730 then (if k < 729 then ⟨⟨-242981460363763507942298156271797864478280, -242978868312583374517351936011322891279202⟩, ⟨-970032490949117732071063720564575737812375, -970029899264980634792773141614603258948570⟩⟩ else ⟨⟨-237024894790227052207066993980768831493329, -237022286739967696995871445117125416095270⟩, ⟨-971505136603515035157294278151261559401629, -971502528845334569772738283316441739757907⟩⟩) else (if k < 731 then ⟨⟨-231059405462086950451361141274295449916530, -231056781315465127907530663482052360632993⟩, ⟨-972941205736232478846975396233905236915549, -972938581806443861230490202359206051110687⟩⟩ else ⟨⟨-225085216977244949234256277653112567609738, -225082576636386041305444087033037320581069⟩, ⟨-974340644280682771740775010497083240474059, -974338004081134343325611772126282966748696⟩⟩)) else (if k < 734 then (if k < 733 then ⟨⟨-219102554261124748323517693490794262150672, -219099897627559135077177302425591939906960⟩, ⟨-975703399549403238703960571739673821342158, -975700742981352837290213140087020940071053⟩⟩ else ⟨⟨-213111642558203707966972603230292011549867, -213108969532863115812721308569050791397886⟩, ⟨-977029420236039496200842564158768447608353, -977026747200150804253695807575102848140517⟩⟩) else (if k < 735 then ⟨⟨-207112707423532544112133370762343345362517, -207110017906746371484517987655158554185120⟩, ⟨-978318656417277129819336247459230847370160, -978315966813616000121044105338235514374467⟩⟩ else ⟨⟨-201105974714243330853593910423413098393921, -201103268605734951218231049707552236160706⟩, ⟨-979571059554721301259920251634193391456185, -979568353282752059778101159753933210107914⟩⟩))))) else (if k < 752 then (if k < 744 then (if k < 740 then (if k < 738 then (if k < 737 then ⟨⟨-195091670581046129827952860450751252196039, -195088947779929171873183026234642199233137⟩, ⟨-980786582496724214023702028828412644208064, -980783859455305939857712738114553362560181⟩⟩ else ⟨⟨-189070021459714566704211222405518203925731, -189067281864489171579567872035444418648317⟩, ⟨-981965179480160368997395846433591557700417, -981962439567543151263712927541684166961370⟩⟩) else (if k < 739 then ⟨⟨-183041254062560675333732898949595851029076, -183038497571109730795684328314234714605736⟩, ⟨-983106806132149543098705080221127515612461, -983104049245970714615406531452871541573635⟩⟩ else ⟨⟨-177005595369899330527928276168811904454341, -177002821879484681852501737544781543028861⟩, ⟨-984211419471727426113803029116155348206831, -984208645509007773743400353103022251158286⟩⟩)) else (if k < 742 then (if k < 741 then ⟨⟨-170963272621502590823808472499152112976545, -170960482028761228344852267919654964146905⟩, ⟨-985278977911463852829251222640714732898968, -985276186768603804338275075848589388954945⟩⟩ else ⟨⟨-164914513308044272977446356323336666624352, -164911705508984496108426744620739148307510⟩, ⟨-986309441259028569533707034637361806449322, -986306632831804356826597050774117331776378⟩⟩) else (if k < 743 then ⟨⟨-158859545162535080293155616074662462093965, -158856720052532637889521193970000578998560⟩, ⟨-987302770718704475940079070005381978210215, -987299944902264274524070681359842740275736⟩⟩ else ⟨⟨-152798596151748607251847203885069175267036, -152795753625542814170123938240039960936904⟩, ⟨-988258928892848285556314885858304443354917, -988256085581708330093152882777127348786802⟩⟩))) else (if k < 748 then (if k < 746 then (if k < 745 then ⟨⟨-146731894467638543245529976698132419073674, -146729034419328372954435243577394769406719⟩, ⟨-989177879783298549512676692202528803042226, -989175018871339225312116837436162769941870⟩⟩ else ⟨⟨-140659668518747398556276394673754815117146, -140656790841787551654260188257645843524027⟩, ⟨-990059588792730990835102216645014525327037, -990056710173192901144288435080673503395065⟩⟩) else (if k < 747 then ⟨⟨-134582146921607076037162230550738395777769, -134579251508804024529898108060979682209555⟩, ⟨-990904022725961098137985301515366701583732, -990901126291441107079910763578835143187963⟩⟩ else ⟨⟨-128499558492131612259699378359279331851666, -128496645235639619450156672681692219713997⟩, ⟨-991711149791193929695369343745315413556541, -991708235433641180708745119007522349067258⟩⟩)) else (if k < 750 then (if k < 749 then ⟨⟨-122412132237002412187101466935348108260231, -122409201028319528029933793010208732583414⟩, ⟨-992480939601221080837051629168304424272811, -992478007211932990469016471747026380352671⟩⟩ else ⟨⟨-116320097345046301715341983460224576149699, -116317148075010333486425054025024821863205⟩, ⟨-993213363174564769605373125350816978039164, -993210412644182996507582330658398317160807⟩⟩) else (if k < 751 then ⟨⟨-110223683178606722694373354456069558365189, -110220715737391180825417571424394046145384⟩, ⟨-993908392936568997599441485714925431550159, -993905424155075386577171594869828223697414⟩⟩ else ⟨⟨-104123119264908395300062735785464711190144, -104120133542018414227312901280410259552814⟩, ⟨-994566002720437744926129923750483967818697, -994563015577150245889129313237344298160160⟩⟩)))) else (if k < 760 then (if k < 756 then (if k < 754 then (if k < 753 then ⟨⟨-98018635287415772873356408833980773528618, -98015631171684006748472170308422184761983⟩, ⟨-995186167768220160171336219682054517486931, -995183162151788721834239265097283326070753⟩⟩ else ⟨⟨-91910461077185614576900407302165658228477, -91907438456768107687186679705760388566783⟩, ⟨-995768864731742708300599344955731236183645, -995765840530145146479803854189865821155647⟩⟩) else (if k < 755 then ⟨⟨-85798826604214001440811508845124073982516, -85795785366586033185038068663689702128632⟩, ⟨-996314071673488241395180898845831374569034, -996311028774026081748164836895622790050046⟩⟩ else ⟨⟨-79683961968778121578501680299744153490484, -79680902000730025843615366509590530646359⟩, ⟨-996821768067421959128049560276671582922309, -996818706356716254180173699903311989863054⟩⟩)) else (if k < 758 then (if k < 757 then ⟨⟨-73566097392773150550402588048601261369122, -73563018580406109333494038396934167323000⟩, ⟨-997291934799764227883783830791189734228079, -997288854163751348186691825087118232294474⟩⟩ else ⟨⟨-67445463211044553038107461590504080445044, -67442365439766364157047023719551698891945⟩, ⟨-997724554169710229427156198744558054654726, -997721454493637628691942647766571706846953⟩⟩) else (if k < 759 then ⟨⟨-61322289862716132163838476092457745952044, -61319173017236950899042826240647987727350⟩, ⟨-998119609890096412027005163447792559625206, -998116491058518366074375501629738397899362⟩⟩ else ⟨⟨-55196807882514152950252408387229661525015, -55193671846842207459084449880127980537666⟩, ⟨-998477087088013718944864953082419231233393, -998473948984787038313558381150628236118912⟩⟩))) else (if k < 764 then (if k < 762 then (if k < 761 then ⟨⟨-49069247892087866563409592928614424368479, -49066092549525146907749356352082798116534⟩, ⟨-998796972305367571201630845296898294771629, -998793814813647287255419033651577862779239⟩⟩ else ⟨⟨-42939840591326762117245594796920822706597, -42936665824464682743799085342519100588721⟩, ⟨-999079253499384583540215312457808747688982, -999076076501619607912825176010111932210017⟩⟩) else (if k < 763 then ⟨⟨-36808816749674872941096424143799713862063, -36805622440389908453032622628701848110433⟩, ⟨-999323920043065994507621289817873149259807, -999320723420994751723959740420703308128412⟩⟩ else ⟨⟨-30676407197442464322731901863676743126076, -30673193226891758380255387629296371417927⟩, ⟨-999530962725587793586048199749507366007286, -999527746360233826697130384743470925618518⟩⟩)) else (if k < 766 then (if k < 765 then ⟨⟨-24542842817115429837943774540504191767440, -24539609065732377024421663877344242597042⟩, ⟨-999700373752647530309478427006808777069868, -999697137524315079377478523910712798366909⟩⟩ else ⟨⟨-18408354534662723464011656138637124703660, -18405100882152523953278701896712773208360⟩, ⟨-999832146746757792309591172853927231197235, -999828890535027345578446293526539404416600⟩⟩) else (if k < 767 then ⟨⟨-12273173310842154748327596454037238878527, -12269899636177341607792335679707970347258⟩, ⟨-999926276747486341242741442614498332485608, -999923000431210158828744567739384427360717⟩⟩ else ⟨⟨-6137530132504874365096257781006524842395, -6134236313920813328263986945973805096213⟩, ⟨-999982760211642897558048746029333648686114, -999979463668940507493865824738266340890560⟩⟩)))))))) else (if k < 896 then (if k < 832 then (if k < 800 then (if k < 784 then (if k < 776 then (if k < 772 then (if k < 770 then (if k < 769 then ⟨⟨-1656003898877442340001245004847257099, 1658081110761016644934953369628252240⟩, ⟨-1000001595013412567075287301371250004175359, -999998278121666233539826673205738627203212⟩⟩ else ⟨⟨6134218062028147921575213543608913859930, 6137552536716275996007004018050753475495⟩, ⟨-999982780444435904350181508356225086999117, -999979443080285902107619521220885320578690⟩⟩) else (if k < 771 then ⟨⟨12269861051099454878232654845290080213391, 12273216041923511538759204144348098536552⟩, ⟨-999926317214449031620014372133860792205747, -999922959252562376447416058857113093392544⟩⟩ else ⟨⟨18405041959056379032287620508719936942364, 18408417593236971573278602863714105213728⟩, ⟨-999832207450037783823073092227227353130778, -999828828764315309852914727836853232034987⟩⟩)) else (if k < 774 then (if k < 773 then ⟨⟨24539529799033003331128703341139961399326, 24542926204558217017441729059577509894309⟩, ⟨-999700454695163271230167981509738004417227, -999697055158735150936287462594244336493223⟩⟩ else ⟨⟨30673093610252323082852936999317534646591, 30676510915882389550316978720435966387872⟩, ⟨-999531063911028643490104833655087608816622, -999527643396249715428888001737911539071587⟩⟩) else (if k < 775 then ⟨⟨36805502466721759770550630886052240842684, 36808940801993754153951099718626944933034⟩, ⟨-999324041475892331917881423618426619217566, -999320599854337399626578794634286674437165⟩⟩ else ⟨⟨42936525485927365073667896824163956235519, 42939984981159932040389528118954594227314⟩, ⟨-999079395184827940629239747926417417122606, -999075932327287042504855774253823866077524⟩⟩))) else (if k < 780 then (if k < 778 then (if k < 777 then ⟨⟨49065931837526387763498211503838145382436, 49069412623824496632056307940138174698302⟩, ⟨-998797134249430795562631687963296850165714, -998793650025904445543749658706733801993912⟩⟩ else ⟨⟨55193490752037876201484634583470310631685, 55196992961297605325256138135667261283695⟩, ⟨-998477269297471162437962782972466504174355, -998473763577165561310782906344355231258744⟩⟩) else (if k < 779 then ⟨⟨61318971529530989242966117904354311821843, 61322495294444339840519482325653876532428⟩, ⟨-998119812372494146709369840987988539490592, -998116285023816363858145909325653862133149⟩⟩ else ⟨⟨67442143548310688435271912061065650059951, 67445689002370428049788864252514572559135⟩, ⟨-997724776933366290576687599652371781007882, -997721227823919415997648872183071497593247⟩⟩)) else (if k < 782 then (if k < 781 then ⟨⟨73562776273600484497654154261883768487976, 73566343551105020269037207011468391577860⟩, ⟨-997292177853768884127091997659286558023026, -997288606850347150523831507712420157388318⟩⟩ else ⟨⟨79680639266221911181446594053362624024670, 79684228502280193115813645110687614993120⟩, ⟨-996822031421638009684597275529296704269303, -996818438390221884461795636354438220221680⟩⟩) else (if k < 783 then ⟨⟨85795502191270399732042905572828626495717, 85799113521806854154424470102144395881462⟩, ⟨-996314355338551340450555559928789568614667, -996310740144302587421790465224677513614312⟩⟩ else ⟨⟨91907134826787227309796507658334442849858, 91910768388546720686972124274489057047436⟩, ⟨-995769168719061716522985294164697003781921, -995765531226318427147251244217943350346705⟩⟩)))) else (if k < 792 then (if k < 788 then (if k < 786 then (if k < 785 then ⟨⟨98015307072427212874750164311785143116868, 98018963002980046196288330895131390698926⟩, ⟨-995186492089977523386363384102955385240702, -995182832162249117346793674181333735979474⟩⟩ else ⟨⟨104119788958121834200202302592203653470783, 104123467395868768106902978903346336292118⟩, ⟨-994566347389589899966379791566110510278303, -994562664889552094903523433758768665785347⟩⟩) else (if k < 787 then ⟨⟨110220350652737439852501935126817134267580, 110224051736914750702582237164299060986868⟩, ⟨-993908757966846805345997119831088173240386, -993905052756336555556857090467843034777434⟩⟩ else ⟨⟨116316762472728230159128819608941010320017, 116320486343412797223641068198274754712872⟩, ⟨-993213748580473975239906130143891652653684, -993210020520484379152792099589292492684554⟩⟩)) else (if k < 790 then (if k < 789 then ⟨⟨122408794890783681384053075115696360097149, 122412541688898105364179891175644356240073⟩, ⟨-992481345398042801324045777409308853768960, -992477594348717977558134244484647483578469⟩⟩ else ⟨⟨128496218544470087538571489970428598055656, 128499988411787840598605194326152325921177⟩, ⟨-991711575994985168515187974695577812238385, -991707801815615100332515451040996183319960⟩⟩) else (if k < 791 then ⟨⟨134578804244865894477278321551291556184231, 134582597324016501988261541374509277457261⟩, ⟨-990904469353555287292597654125201953104534, -990900671902570635249038181017675516804418⟩⟩ else ⟨⟨140656322985190501162538166774334552807171, 140660139419664755352719317316674083280931⟩, ⟨-990060055861738560149392600059021924445628, -990056234996705442749989387827503408719022⟩⟩))) else (if k < 796 then (if k < 794 then (if k < 793 then ⟨⟨146728545949426203226778673644533048258653, 146732385883581408936219916750336763809487⟩, ⟨-989178367312107523255369855753720722317790, -989174522889722265418202169989758669187613⟩⟩ else ⟨⟨152795244520932954220102209113206299664456, 152799108099998206957968633182030375693153⟩, ⟨-988259436900624906405661168821573199046308, -988255568776708755537231703812705163910734⟩⟩) else (if k < 795 then ⟨⟨158856190291055620201118375849186103366765, 158860077661137116705375539869057721947899⟩, ⟨-987303299225393856320553924016444781386574, -987299407254887665804478757700182527620142⟩⟩ else ⟨⟨164911155067723403611513299636272261411700, 164915066375809785111965981304029814979506⟩, ⟨-986309990285355370351091355339841316084316, -986306074322314250250664126785179906174560⟩⟩)) else (if k < 798 then (if k < 797 then ⟨⟨170959910884041112669686249414871571444531, 170963846278008841056504279153553556641238⟩, ⟨-985279547478932989632571638312471061603291, -985275607376520924406555783206455705251267⟩⟩ else ⟨⟨177002230006871952825788303607412391611118, 177006189635490719926885797714625199747686⟩, ⟨-984212009602624802713724909296534851343094, -984208045213109235743502585792549603824435⟩⟩) else (if k < 799 then ⟨⟨183037884945411517139679880491400496342429, 183041868958349687311542053218510457200062⟩, ⟨-983107416849542812673085583304269970723943, -983103428024289197398059274245877853928030⟩⟩ else ⟨⟨189066648459752652774671989702350692314623, 189070657007582739012459071565208480264294⟩, ⟨-981965810807899722715819858442452918095087, -981961797397366040172722500502096058630893⟩⟩))))) else (if k < 816 then (if k < 808 then (if k < 804 then (if k < 802 then (if k < 801 then ⟨⟨195088293569440881143417561110516048006948, 195092326803645054917418225244297199374826⟩, ⟨-980787234459443197223940392816697684254868, -980783196313174439784462212291703188956434⟩⟩ else ⟨⟨201102593562020049597961233396952490958283, 201106651634995684624718379651428408278682⟩, ⟨-979571732177837657210367285101397453448954, -979567669144460278310252267517225381925175⟩⟩) else (if k < 803 then ⟨⟨207109322001567892923725147646903940123018, 207113405066633143081414962021381186617562⟩, ⟨-978319349726993671102602230576968238696111, -978315261654210000754104270101802606005579⟩⟩ else ⟨⟨213108252737221183277090744591083892963464, 213112360948620594876001686465928714311341⟩, ⟨-977030134259345003754796691312678932318229, -977026020993927629633114909244510292685866⟩⟩)) else (if k < 806 then (if k < 805 then ⟨⟨219099159911690147598218005107189828607719, 219103293424600306218449823766817588719897⟩, ⟨-975704134314073388557640829758865013574990, -975699995701859502450675271674494766634623⟩⟩ else ⟨⟨225081817969761831934809244072133834921287, 225085976940297044044593336749832850034996⟩, ⟨-974341399815281089483703615892557124450139, -974337235701166798893186486826204509027772⟩⟩) else (if k < 807 then ⟨⟨231056001666792092528659254491040112532451, 231060186252010102097990698409736353560334⟩, ⟨-972941982070111321871541827772459184543207, -972937792298045926552305556107223407298422⟩⟩ else ⟨⟨237021486077185893945021634489652992205037, 237025696435093634270590103230675067188214⟩, ⟨-971505933766816602714992617180734862466326, -971501718179796835937834302583245628805656⟩⟩))) else (if k < 812 then (if k < 810 then (if k < 809 then ⟨⟨242978046602865594965046392906458165008229, 242982282892424975923757951313531008876641⟩, ⟨-970033308972775103184496996765482329632547, -970029067412839337506789146971898409749586⟩⟩ else ⟨⟨248925458981726903413789845326968348309064, 248929721362860634363484355746874189563972⟩, ⟨-968524163132455078064996213864347032562119, -968519895440677495391876060636917538638870⟩⟩) else (if k < 811 then ⟨⟨254863499296082181560547354360079781179407, 254867787929679630107836969337130736214005⟩, ⟨-966978553065327448749825803190541773335459, -966974259081812174467469860212147052317325⟩⟩ else ⟨⟨260791943981090784204495156728428553944783, 260796259029013871060978168611996111980755⟩, ⟨-965396536963726618382029555865555695959629, -965392216527601819343186391328525475044043⟩⟩)) else (if k < 814 then (if k < 813 then ⟨⟨266710569833176112046831425021034929953127, 266714911458265242196272640923048700189383⟩, ⟨-963778174390659599683554214590830842486970, -963773827340071545824166609067206987504864⟩⟩ else ⟨⟨272619154018429063450760452828551747192317, 272623522384509093851174313896393511801221⟩, ⟨-962123526277563537958792024168224811570849, -962119152449670627323189720018739629843197⟩⟩) else (if k < 815 then ⟨⟨278517474080997568202748597634044591194695, 278521869352883812248674514906862547209758⟩, ⟨-960432654922011713701839067375207714883339, -960428254152978460652625139154909370737298⟩⟩ else ⟨⟨284405307951461887412477086252882455490972, 284409730294966156384097971979091586171441⟩, ⟨-958705623985368111176559449567421766167845, -958701196110359097563946885000630353655456⟩⟩)))) else (if k < 824 then (if k < 820 then (if k < 818 then (if k < 817 then ⟨⟨290282433955195364224805254319874792381322, 290286883537132045951930038375239636199536⟩, ⟨-956942498490390641275015832187359561159067, -956938043343564430338996159387347368505622⟩⟩ else ⟨⟨296148630820710310564818078097286716323606, 296153107808902485535127165214822420890672⟩, ⟨-955143344818783108892972648898842980559037, -955138862233286121670315326360609471887553⟩⟩) else (if k < 819 then ⟨⟨302003677687988715696643340541608380416067, 302008182251274310838982536920372283915161⟩, ⟨-953308230708696016990926786809420515645107, -953303720516656370997616536756026264944744⟩⟩ else ⟨⟨307847354116797462948165384744973654208735, 307851886425035443323068854035813604140841⟩, ⟨-951437225252176301435398925565015053826102, -951432687284697611393718186612626589010729⟩⟩)) else (if k < 822 then (if k < 821 then ⟨⟨313679440094987741537012631784398710207252, 313684000319064340168038982567327850884530⟩, ⟨-949530398892566092637954576028351211314954, -949525832979721233016009725668610543030753⟩⟩ else ⟨⟨319499716046778341028232917304486884214352, 319504304358613327109110629406240062671670⟩, ⟨-947587823421850601928544758187472487845687, -947583229392675431058617656764987370324014⟩⟩) else (if k < 823 then ⟨⟨325307962841022516560871828700074290803970, 325312579413575502274870946806402391194207⟩, ⟨-945609571977955232515189951388461361548594, -945604949660442278055870634251879416628191⟩⟩ else ⟨⟨331103961799458113599211756508284534208998, 331108606806734899788588169583608248535982⟩, ⟨-943595719041992016793705324275888835320202, -943591068263084122299327264455792770129188⟩⟩))) else (if k < 828 then (if k < 826 then (if k < 825 then ⟨⟨336887494704940641594690021459223867642496, 336892168321999602519486758903425252869329⟩, ⟨-941546340435455483679008333822372806149773, -941541661021039416038464560465623049052883⟩⟩ else ⟨⟨342658343809658986586469473283245685195198, 342663046212617494013406337267708113378923⟩, ⟨-939461513317368061533489743649745778870990, -939456805092268079039056177718310623958871⟩⟩) else (if k < 827 then ⟨⟨348416291843333453422260209253454720719063, 348421023209374340285898781353098347237467⟩, ⟨-937341316181375124167894269555879716863822, -937336578969346504973225873849946724516258⟩⟩ else ⟨⟨354161122021395828946261920598918976177069, 354165882528773892826097584074094607716756⟩, ⟨-935185828852789789286075882481472557977259, -935181062476512320011071563411940965207753⟩⟩)) else (if k < 830 then (if k < 829 then ⟨⟨359892618053151158177987795948327145611761, 359897407881199704836593957565260753609958⟩, ⟨-932995132485587580636793906142638279278225, -932990336766659004875547495064039690990435⟩⟩ else ⟨⟨365610564149920926194217407937399215101813, 365615383479058353423049640120741625081308⟩, ⟨-930769309559351067023328213312246033026889, -930764484318280493509895240505662727240070⟩⟩) else (if k < 831 then ⟨⟨371314745033167339126381660567948526496194, 371319594044903761147341071365322190913125⟩, ⟨-928508443876164593205043984063213888380997, -928503588932365863390257283164592367499805⟩⟩ else ⟨⟨377004945942598398397281323799633962494996, 377009824819542311069637154358496578063023⟩, ⟨-926212620557459219604057734386925790981193, -926207735729244234395119123384790433823151⟩⟩)))))) else (if k < 864 then (if k < 848 then (if k < 840 then (if k < 836 then (if k < 834 then (if k < 833 then ⟨⟨382680952644253463044155136562783802262737, 382685861570118450127936439670298327513407⟩, ⟨-923881926040807989604775910724723489903146, -923877011145379995017836231456824790013373⟩⟩ else ⟨⟨388342551438568995709716694704671488307878, 388347490598180476438202019862746862821910⟩, ⟨-921516448076671645104224697077190388135433, -921511502930118476578640301948805781880157⟩⟩) else (if k < 835 then ⟨⟨393989529168424188628843698576532369723006, 393994498747726206844306055865341619792590⟩, ⟨-919116275725094912836694386841134023816367, -919111300142382197958114682433800701230631⟩⟩ else ⟨⟨399621673227166166696100526781770484600949, 399626673413228221804502580543926167083585⟩, ⟨-916681499352353485857213492754407268631925, -916676493147317805235111327910413858270651⟩⟩)) else (if k < 838 then (if k < 837 then ⟨⟨405238771566614465468177008335174929022342, 405243802547638385470058519979023530253836⟩, ⟨-914212210627551826424676640365238061664219, -914207173612893832468381103688107083274272⟩⟩ else ⟨⟨410840612705044482735603736050861579643233, 410845674670371339591959790868466947764011⟩, ⟨-911708502519171918377006324659368306681986, -911703434506449411712735835279824330227015⟩⟩) else (if k < 839 then ⟨⟨416426985735149603089727922019652406577627, 416432078875266670683242496042272436838895⟩, ⟨-909170469291573098937462096192671545088160, -909165370091194062207284473875193745004739⟩⟩ else ⟨⟨421997680331981695713873837011563082445028, 422002804838529450667448845140115731458586⟩, ⟨-906598206501443101733052154175038960805254, -906593075922658690515117581787845901871576⟩⟩))) else (if k < 844 then (if k < 842 then (if k < 841 then ⟨⟨427552486760869686441838068945250007607623, 427557642826648852057943243812945285003486⟩, ⟨-903991810994200444642882315505290102009827, -903986648845097935230684699593952598378370⟩⟩ else ⟨⟨433091195885315905952351525683480080172273, 433096383704294539538315367212372961758364⟩, ⟨-901351380900348297926126743635630511810415, -901346186987843991702948878014370991543909⟩⟩) else (if k < 843 then ⟨⟨438613599174869916804846215056439898773812, 438618818942190540650812883103614486633342⟩, ⟨-898677015631779969906054691617291824258385, -898671789761612054049142774846583977904683⟩⟩ else ⟨⟨444119488712979522869763858302308504790993, 444124740624966299147655315165991685181619⟩, ⟨-895968815878036149308129064013205438519270, -895963557854757513555522454326763411802725⟩⟩)) else (if k < 846 then (if k < 845 then ⟨⟨449608657204818665565703408757110140649944, 449613941458984615419150415008484227786111⟩, ⟨-893226883602514045166537251412220392231856, -893221593229485054377849801682912269572740⟩⟩ else ⟨⟨455080897985091912185893212126269864405279, 455086214780146179282732999000587114070793⟩, ⟨-890451322038628567024554055064463475354122, -890445999118009789265363894979731360174091⟩⟩) else (if k < 847 then ⟨⟨460536005025815242477758095541743059552737, 460541354561670401298340741087493826670682⟩, ⟨-887642235685925689959802413444212990832090, -887636880018670579837657575048191938464963⟩⟩ else ⟨⟨465973772944072840531698929608181840966886, 465979155421852249667898715456220497719632⟩, ⟨-884799730306148150765702085410760717659536, -884794341691995687744089840039481999024126⟩⟩)))) else (if k < 856 then (if k < 852 then (if k < 850 then (if k < 849 then ⟨⟨471393997009749599938578574019516580894336, 471399412631794800680070956873901628908478⟩, ⟨-881923912919253623415111659024694158720267, -881918491156720904830069786513334762907657⟩⟩ else ⟨⟨476796473153239051089779581091710979363021, 476801922123117211575818940119561002583157⟩, ⟨-879014891799385523721307671354030204671984, -879009436685760312223676053953413695197953⟩⟩) else (if k < 851 then ⟨⟨482180997973126420419031166754916406222799, 482186480495637825635649247605412756099337⟩, ⟨-876072776470796594894938883104494185873667, -876067287802129820039559744149415797054015⟩⟩ else ⟨⟨487547368743846532321460926560011702085083, 487552885025032120225700957799297312862170⟩, ⟨-873097677703725427473376705465489885150738, -873092155274823641174851433448239594949242⟩⟩)) else (if k < 854 then (if k < 853 then ⟨⟨492895383423316265432475325107998280748551, 492900933670465209486982196830879134194347⟩, ⟨-870089707510226068870887493042241202164655, -870084151114643854443787241933754021130948⟩⟩ else ⟨⟨498224840660541275907076461006708450710160, 498230425082198614310079192081097696189982⟩, ⟨-867048979139950879564212181559240769899026, -867043388569983214063918254172596362637822⟩⟩) else (if k < 855 then ⟨⟨503535539803196701309044937314474165287771, 503541158609171013206493981325713494733821⟩, ⟨-863975607075886794688387067646073008779903, -863969982122561364267005406347374620415296⟩⟩ else ⟨⟨508827280905181559699023373435357312226893, 508832934306552688667382188514510636964653⟩, ⟨-860869707030045151571910128494464844361448, -860864047483114619561961992036642140573883⟩⟩))) else (if k < 860 then (if k < 858 then (if k < 857 then ⟨⟨514099864734146559500885296622977684115084, 514105552943273384590823095952230728729472⟩, ⟨-857731395939105245488584114605766916581503, -857725701587039472925422146298779548443911⟩⟩ else ⟨⟨519353092778995036726832563103330914652569, 519358816009523291359823336378168928526892⟩, ⟨-854560791960011777645484899878469336622924, -854555062589989995937620225324557764089507⟩⟩) else (if k < 859 then ⟨⟨524586767257356737153393390654231234744920, 524592525724226876164995207933053942272268⟩, ⟨-851358014465526361162445650588150338033283, -851352249863429296617197317013192291679489⟩⟩ else ⟨⟨529800691123034162062854444851614072486703, 529806485042489277188222789229788542572160⟩, ⟨-848123184039733252528148921554054629921505, -848117383990135202438241839163489505727253⟩⟩)) else (if k < 862 then (if k < 861 then ⟨⟨534994668073421197197615718374974117477402, 535000497663014981296595209379333152598483⟩, ⟨-844856422473499477741314682088844483236800, -844850586759660337736256184272065052651052⟩⟩ else ⟨⟨540168502556893745618467286161567006593896, 540174368035498505939407718679209454371059⟩, ⟨-841557852759889524062497631719253624653229, -841551981163746766426755768315697802666410⟩⟩) else (if k < 863 then ⟨⟨545321999780172086211813120823521201796787, 545327901367986806995068322172980036867774⟩, ⟨-838227599089534770012597341523323247111894, -838221691391695372670785990332929170987673⟩⟩ else ⟨⟨550454965715654680655369328690682580065669, 550460903634213135379260996945449260975583⟩, ⟨-834865786845957827958275348916009289948887, -834859842825690153825722107360263893667699⟩⟩))))) else (if k < 880 then (if k < 872 then (if k < 868 then (if k < 866 then (if k < 865 then ⟨⟨555567207108723152726802338791038300712258, 555573181580902066300665836922760964964136⟩, ⟨-831472542600851975322000184198823053342294, -831466562036077601717232717275700718580880⟩⟩ else ⟨⟨560658531485018164925106273794238919288699, 560664542735045426135881385282203385196810⟩, ⟨-828047994109315852145340505664123651230612, -828041976776601349959175509432934211155741⟩⟩) else (if k < 867 then ⟨⟨565728747157685918470207090798172065879510, 565734795411148842990894062140884622953240⟩, ⟨-824592270305043604418334405533969221648531, -824586215979592266732390528236918810178991⟩⟩ else ⟨⟨570777663234595003852282848360103274649014, 570783748718448648122452721935832516519864⟩, ⟨-821105501295470654265216112467046060650945, -821099409751114174110797988543252699803636⟩⟩)) else (if k < 870 then (if k < 869 then ⟨⟨575805089625523330218562993592324701215512, 575811212568098856508991340486757918231235⟩, ⟨-817587818356875279747416603049196809311640, -817581689366065376693831528799198742806010⟩⟩ else ⟨⟨580810837049314863011872841958380085120566, 580816997680327955987257609076646197208997⟩, ⟨-814039353929436188708509146549356345284077, -814033187263236183967980789711527062306517⟩⟩) else (if k < 871 then ⟨⟨585794717041005900411880029974004300155390, 585800915591565235507507389780454865461206⟩, ⟨-810460241612246272742581905289094639410447, -810454037040322612477016723511466847251953⟩⟩ else ⟨⟨590756541958920620276834861141364509873303, 590762778661536384206971766957254670207312⟩, ⟨-806850616158282729017325019674537112404932, -806844373448896455530266693591257586871676⟩⟩))) else (if k < 876 then (if k < 874 then (if k < 873 then ⟨⟨595696124991735630440532959991886525922460, 595702400080328094158251636598981421222910⟩, ⟨-803210613469333739325857008475018808227035, -803204332389331909821032102175572416321799⟩⟩ else ⟨⟨600613280165513256386222939634812695943291, 600619593875421400816300850092087574614963⟩, ⟨-799540370590881897376922963609584735881121, -799534050905688949962837136632594521250552⟩⟩) else (if k < 875 then ⟨⟨605507822350703301496189937585568397138756, 605514174918693496364678935218965553848245⟩, ⟨-795840025706944576961513335260399697686422, -795833667180553643579601673323104092581807⟩⟩ else ⟨⟨610379567269113016262723568741089807798105, 610385958933387752348744041210083994408303⟩, ⟨-792109718134871435255115779063611170929983, -792103320529835601206983112580541610587889⟩⟩)) else (if k < 878 then (if k < 877 then ⟨⟨615228331500845014043081393689123625184647, 615234762501051689180371307313616419050593⟩, ⟨-788349588320099247128662536986109537829889, -788343151397522756875969903617468469283118⟩⟩ else ⟨⟨620053932491202872147841341927865475872974, 620060403068442631305576272970023886041285⟩, ⟨-784559777830864267947711387192365904574407, -784553301350393676856272993326765243713608⟩⟩) else (if k < 879 then ⟨⟨624856188557564158268653227902537419624894, 624862698954400788043051797589047521143318⟩, ⟨-780740429352872323938438843296636900359684, -780733913072687595636089915195293373569575⟩⟩ else ⟨⟨629634918896220623477804747647249583751590, 629641469356689501328044434192342978518820⟩, ⟨-776891686683926830790569807363116024505026, -776885130360732379806349520900114680118789⟩⟩)))) else (if k < 888 then (if k < 884 then (if k < 882 then (if k < 881 then ⟨⟨634389943589185304268164971328163990846874, 634396534358802402832156130339563928879039⟩, ⟨-773013694728514942751358363530767711101503, -773007098117530622101523526826337733410900⟩⟩ else ⟨⟨639121083610966277347911811394186647865396, 639127714936737224175512971537062601267750⟩, ⟨-769106599492352036041110204317149830480861, -769099962347304069425454464387935844169821⟩⟩) else (if k < 883 then ⟨⟨643828160835306812159942341585167517413197, 643834832965736005203247531431710781117856⟩, ⟨-765170548076884731989438960304194927048286, -765163870149996590259338936993483389818287⟩⟩ else ⟨⟨648510998041891667360958899676260095825139, 648517711226991446563347980936020255590609⟩, ⟨-761205688673752666852417395761978519711528, -761198969715735888409961237045503777916135⟩⟩)) else (if k < 886 then (if k < 885 then ⟨⟨653169418923019278769871996002054036326618, 653176173414319154097587804935953298130931⟩, ⟨-757212170559209216823961268706472009886921, -757205410319254171609436593909211301646897⟩⟩ else ⟨⟨657803248090239587579315180249960480683510, 657810044140795523841416790616850350687324⟩, ⟨-753190144088501388300110158158536726233413, -753183342314267985023037132107061519813147⟩⟩) else (if k < 887 then ⟨⟨662412311080957258917678842583747677533131, 662419148945361017722318538025951571337412⟩, ⟨-749139760690209084992287553781800482563069, -749132917127817421259078837423484281961770⟩⟩ else ⟨⟨666996434365000042152090737620036583625507, 667003314299388581349173397515418970926280⟩, ⟨-745061172860543965015074101188331364718664, -745054287254564920004286574224277864162999⟩⟩))) else (if k < 892 then (if k < 890 then (if k < 889 then ⟨⟨671555445351152025635151762651879463691661, 671562367613216956597559402177810496658087⟩, ⟨-740954534157608102595455517508133301612319, -740947606251053871929468887122484872276836⟩⟩ else ⟨⟨676089172393651539919926783914136711567480, 676096137242648643017628025900741057279755⟩, ⟨-736819999195612670563853055917534343893036, -736813028729927243023667673270467706105419⟩⟩) else (if k < 891 then ⟨⟨680597444798653464798642325196360300767987, 680604452495412263422156698297294527041993⟩, ⟨-732657723639056861292452528566366333913472, -732650710354106437020142851394469596105873⟩⟩ else ⟨⟨685080092830655696860705601646124126324875, 685087143637589090352555836919602770084565⟩, ⟨-728467864196867265243361124991171291491613, -728460807830930615074552209981221494815302⟩⟩)) else (if k < 894 then (if k < 893 then ⟨⟨689536947718889535614982241306363441462035, 689544041900003491469944258465147625200842⟩, ⟨-724250578616497927777883226444727482512998, -724243478906256693344435328077673133551744⟩⟩ else ⟨⟨693967841663673747579702286052416815484878, 693974979484577053276852402892994135091964⟩, ⟨-720006025677991306358661065062649429129089, -719998882358520240599551776931696459366060⟩⟩) else (if k < 895 then ⟨⟨698372607842732069110854557429829938900466, 698379789570646143942616703271169010518927⟩, ⟨-715734365188000351748517672646124125141467, -715727177992757499464701990906381539422681⟩⟩ else ⟨⟨702751080417473910116426725693463584624316, 702758306321242677382039174529783903277412⟩, ⟨-711435757973771938273512684153718354545931, -711428526634588756360318818330306919998081⟩⟩))))))) else (if k < 960 then (if k < 928 then (if k < 912 then (if k < 904 then (if k < 900 then (if k < 898 then (if k < 897 then ⟨⟨707103094539238022189300607260478205685370, 707110364889337842122352051750889865354136⟩, ⟨-707110365877091869672921099806282018514466, -707103090124163286661303720738785803056915⟩⟩ else ⟨⟨711428486355498896085967174811480404340870, 711435801424048559887895921690829809178977⟩, ⟨-702758351748191688505516280087594278786453, -702751031310066103041239094880021374151839⟩⟩) else (if k < 899 then ⟨⟨715727093016035654881430998215203557700735, 715734453076806440235138763225063140210083⟩, ⟨-698379879439617518519626784031245243334238, -698372514043186736407182779557089006481026⟩⟩ else ⟨⟨719998752679063210542676512911274793570977, 720006158007488998982679813442234579374511⟩, ⟨-693975113800061170823888020325012595356345, -693967703170550280259688335642332534657637⟩⟩)) else (if k < 902 then (if k < 901 then ⟨⟨724243304517325453083815473739654309421599, 724250755390512909601643045087976007152380⟩, ⟨-689544220668153746116370245421842390919502, -689536764529110930733441334403083839822510⟩⟩ else ⟨⟨728460588724150242895472705610510040128464, 728468085420889058161316787646564267302694⟩, ⟨-685087366866221966641780722712322549076543, -685079864939508255985904165788091113073279⟩⟩) else (if k < 903 then ⟨⟨732650446519465978279041989814309187962112, 732657989320239173862984831023677339454676⟩, ⟨-680604720194007472949656690798675844264885, -680597172199786430004566622931586866141574⟩⟩ else ⟨⟨736812720155779511663101482948075063278599, 736820309342773808641566074852452993928949⟩, ⟨-676096449422349321920834347148313589825665, -676088855079076667297753901444356574187080⟩⟩))) else (if k < 908 then (if k < 906 then (if k < 905 then ⟨⟨740947252924115189434463988007431059320803, 740954888781231440769879962045465544943689⟩, ⟨-671562724286829923914944839240520570586416, -671555083311243096319395174894211053236088⟩⟩ else ⟨⟨745053889159914791779996896701250914462555, 745061571972778478864028775426583897457543⟩, ⟨-667003715481384658268199107285135938636383, -666996027588492310854652409232031834460833⟩⟩) else (if k < 907 then ⟨⟨749132474248898150407424591993829925043992, 749140204304869944160480275143039648786949⟩, ⟨-662419594651875407738227516370884031851093, -662411859554946839960798733942393570275075⟩⟩ else ⟨⟨753182854632884223493767116821924730390025, 753190632221070610415889689172823270464983⟩, ⟨-657810534389628253851186066279680380538363, -657802751800182778416167010637405010817867⟩⟩)) else (if k < 910 then (if k < 909 then ⟨⟨757204877815572408698817240556925358929007, 757212703226836382269463001835130175586600⟩, ⟨-653176708224935576455677430009244436543545, -653168877852731820979311085954363180771227⟩⟩ else ⟨⟨761198392368283876578057638003170252208518, 761206265895255694404677765245888573608332⟩, ⟨-648518290620522802128211346073780007786600, -648510412173547945100683783210924951312894⟩⟩) else (if k < 911 then ⟨⟨765163247935662708234614374800814259289353, 765171169872750715352386924945101661150645⟩, ⟨-643835456964980047405894518574717545598384, -643827530149438988060086519440571944535069⟩⟩ else ⟨⟨769099295241336622563175597757973077450667, 769107265884738141290678733733292122290264⟩, ⟨-639128383566158904143745053302894787831971, -639120408086463365824835421076601430089671⟩⟩)))) else (if k < 920 then (if k < 916 then (if k < 914 then (if k < 913 then ⟨⟨773006386093537079960218282191381277518506, 773014405741249366718294750966595129780418⟩, ⟨-634397247644534615606420816868010935295315, -634389223203292182235968191237353724161617⟩⟩ else ⟨⟨776884373390678550904323809868943986645929, 776892442342509820407860907795378539134391⟩, ⟨-629642227326533893207185538707723089416408, -629634153624536978432835343387204258833580⟩⟩) else (if k < 915 then ⟨⟨780733111126896739347767457581480843211105, 780741229684477256582606079613165539348193⟩, ⟨-624863501637828625100561924863724396715644, -624855378374043373720029701601278755143143⟩⟩ else ⟨⟨784552454397545552405879684751466499246368, 784560622864338792805570662904672521501690⟩, ⟨-620061250496595729119288813928302053011940, -620053077368150850364760572484123676879251⟩⟩)) else (if k < 918 then (if k < 917 then ⟨⟨788342259404652609383840238086381539578124, 788350478085966487623486124586878355376930⟩, ⟨-615235654706743403820861131945047118784142, -615227431408918936087425369797537082816253⟩⟩ else ⟨⟨792102383462333084741521065812473600158660, 792110652665331252568476902107955140624881⟩, ⟨-610386895951104032674039104574762030897225, -610378622177320039273223729751178260438903⟩⟩) else (if k < 919 then ⟨⟨795832685002161681165682083828296603444465, 795841005035874894689439612929778011353270⟩, ⟨-605515156784593997671219231502535799123302, -605506832226399193188149662115840467787621⟩⟩ else ⟨⟨799533023578502530495185900393908533086088, 799541394753840087361332222348818659582183⟩, ⟨-600620620627340659898416651355210579164338, -600612244974400966728538770744716356228139⟩⟩))) else (if k < 924 then (if k < 922 then (if k < 921 then ⟨⟨803203259873796821828874334992767643418891, 803211682503558068704598269763408280633535⟩, ⟨-595703471757776765830769820090909695429778, -595695044697863800469493140920483849540799⟩⟩ else ⟨⟨806843255703807957737281324349478464744226, 806851730102693868538498829640677030810945⟩, ⟨-590763895305702539347897351730860065987403, -590755416524682028003909589415967566035386⟩⟩) else (if k < 923 then ⟨⟨810452874022824041098383673391765476629611, 810461400507448866391167664299414596754778⟩, ⟨-585802077245315720680067254043639368136064, -585793546427135843780451432288577632696557⟩⟩ else ⟨⟨814031978928817496684052878153379670236056, 814040557817720484695682808744541839496083⟩, ⟨-580818204388209814702934828515146209283188, -580809621214889479855583939781900429208294⟩⟩)) else (if k < 926 then (if k < 925 then ⟨⟨817580435668561633237707438246468810881413, 817589067282218822915300130783755275463122⟩, ⟨-575812464376340812195521759057232861453789, -575803828527957855171693782097563768429430⟩⟩ else ⟨⟨821098110642703953404814927961202762154919, 821106795303540039962160472503299672044120⟩, ⟨-570785045674962648863100324809133177781275, -570776356829641962160287961010901116997986⟩⟩) else (if k < 927 then ⟨⟨824584871410796020506295571292197573904951, 824593609443196293902200766498614329864595⟩, ⟨-565736137565531668103668550122121489866161, -565727395399433256646273280783886115728337⟩⟩ else ⟨⟨828040586696279692780472858199650878160492, 828049378426602049574609723610410731780631⟩, ⟨-560665930138580354663710135793826008771871, -560657134325887318196309023374515566912780⟩⟩))))) else (if k < 944 then (if k < 936 then (if k < 932 then (if k < 930 then (if k < 929 then ⟨⟨831465126391429537361940267389507285652155, 831473972148016566396908729122198942243415⟩, ⟨-555574614286560607485883263258287509186723, -555565764499467049211159220365209096024835⟩⟩ else ⟨⟨834858361562251237915504576608554597784531, 834867261675442380276546613815458434060807⟩, ⟨-550462381696656821198131269838826490946229, -550453477605355682208803198815684298080055⟩⟩) else (if k < 931 then ⟨⟨838220164453335811500163430558494294928134, 838229119255479595206710871235612969132176⟩, ⟨-545329424843569046830412580744269205604380, -545320466116239865881750742179799832675672⟩⟩ else ⟨⟨841550408492669451901815420931909978553278, 841559418318135801787815295514351496120066⟩, ⟨-540175936982266503471764356585513434416429, -540166923285063101638508454238115104449381⟩⟩)) else (if k < 934 then (if k < 933 then ⟨⟨844848968296398818344022273238121932643540, 844858033481591441586762276225336423231338⟩, ⟨-535002112140711713696701661709691395015690, -534993043137749803455414330962142429380885⟩⟩ else ⟨⟨848115719673551590163581932433200365237414, 848124840556920437923534210068064235413171⟩, ⟨-529808145112555536695969551641501424088658, -529799020465900254971056104759675284634208⟩⟩) else (if k < 935 then ⟨⟨851350539630712109721865238618611381763845, 851359716552765915358879519037202915597453⟩, ⟨-524594231449803374142367677163427523667026, -524585050819456738851173986796125572922253⟩⟩ else ⟨⟨854553306376651937513754075635183860509003, 854562539679970831847761192190002510305756⟩, ⟨-519360567455452824907714556133699962442173, -519351330499341114537278743480937802437345⟩⟩))) else (if k < 940 then (if k < 938 then (if k < 937 then ⟨⟨857723899326915145133531697734117472391880, 857733189356163349220765932296835951919441⟩, ⟨-514107350176103065821970709958617952512626, -514098056550064121567150740033907252235360⟩⟩ else ⟨⟨860862199108358173461152481604913452390692, 860871546210296769359765979147473465199665⟩, ⟨-508834777394536236730055929018855568223816, -508825426752306686719884195971679796358934⟩⟩) else (if k < 939 then ⟨⟨863968087563644085142894454707408500154051, 863977492087143865144719340565856889648500⟩, ⟨-503543047622271109155935942524877195236545, -503533639615473514292163345956647547605160⟩⟩ else ⟨⟨867041447755691042157409213208727944614754, 867050910051745436965523088031605012913941⟩, ⟨-498232360092089318927078039893475361858804, -498222894370219239855963800723304117679157⟩⟩)) else (if k < 942 then (if k < 941 then ⟨⟨870082163972074840981565618699045802228853, 870091684393812927316233921709818109461712⟩, ⟨-492902914750534444145344435360272228772209, -492893390960947428880823868647002003236290⟩⟩ else ⟨⟨873090121729385339600171067235373916989356, 873099700632084927718675495298269332005106⟩, ⟨-487554912250384210912767495131214955082995, -487545330038282702626188038243916839510649⟩⟩) else (if k < 943 then ⟨⟨876065207777536612339582034715615378178140, 876074845518637413958397892655705937009717⟩, ⟨-482188553943096110232393865748134263108335, -482178912951516274721049743640850128869806⟩⟩ else ⟨⟨879007310104030670247318661735609900426847, 879017007043147547358075808968113892220718⟩, ⟨-476804041871226710505456962626081504426787, -476794341741025182849174847285472675803617⟩⟩)))) else (if k < 952 then (if k < 948 then (if k < 946 then (if k < 945 then ⟨⟨881916317938174586488010759054700877339216, 881926074437110881561662820041918655491098⟩, ⟨-471401578760824951036501509782561019170655, -471391819130665500948533287076202438689907⟩⟩ else ⟨⟨884792121755250867980258971689720998070709, 884801938178011816056893804963231928869330⟩, ⟨-465981368013799702937702579651471765723366, -465971548520139818313166762027872495849745⟩⟩) else (if k < 947 then ⟨⟨887634613280640916259228888024963523859940, 887644489993447139423980073066055634457023⟩, ⟨-460543613700261884792457984153317805612460, -460533733977339272954538289467495318497896⟩⟩ else ⟨⟨890443685493901422315941347657523289449442, 890453622865202507064505764088733373057218⟩, ⟨-455088520550841421396350439427596016549152, -455078580230660427537408481436219028988460⟩⟩)) else (if k < 950 then (if k < 949 then ⟨⟨893219232632793541936212592918401653561467, 893229231033281699936543146184198195033816⟩, ⟨-449616293948979334840738598699883880656546, -449606292661297277152427389644362971762739⟩⟩ else ⟨⟨895961150197264699839966508982698270177427, 895971209999888512599791815644896278753152⟩, ⟨-444127139923195258140508161216770845189756, -444117077295508679123884096852434170507555⟩⟩) else (if k < 951 then ⟨⟨898669334953382872705121073519225081080091, 898679456533361120658045572820539425886580⟩, ⟨-438621265139330662532860570625805687861199, -438611140796861495976383637821898593409649⟩⟩ else ⟨⟨901343684937223202949375141212531554141925, 901353868672058779475433763732580901623371⟩, ⟨-433098876892768090488402475549279747277934, -433088690458449743598587476235382676241772⟩⟩))) else (if k < 956 then (if k < 954 then (if k < 953 then ⟨⟨903984099458706796937922460997621292894929, 903994345728200707837603776811773714605016⟩, ⟨-427560183100626687379189713010609477061403, -427549934195090037545525219129251134740646⟩⟩ else ⟨⟨906590479105391563085329794292052056221039, 906600788291657012029240599530415555636348⟩, ⟨-422005392293934325640741080393589561113475, -421995080535493631313327505272751971385651⟩⟩) else (if k < 955 then ⟨⟨909162725746214947125467393281566985391129, 909173098233691507604990093576750071588754⟩, ⟨-416434713609776616146335987564255705793899, -416424338614415341301509461666520458364592⟩⟩ else ⟨⟨911700742535188423634404926933029092436849, 911711178710656297941896957866890424193751⟩, ⟨-410848356783423102382113047986952094619986, -410837918164779654048117602522226383243629⟩⟩)) else (if k < 958 then (if k < 957 then ⟨⟨914204433915043604707516024080025120880144, 914214934167637970477818032044041172498595⟩, ⟨-405246532140430933870561014202125156203256, -405236029509784312182107785080418664993800⟩⟩ else ⟨⟨916673705620829828513601553115638467463333, 916684270342055273361858265370392655490169⟩, ⟨-399629450588726316137906845975795250151008, -399618883554981676385215492767372162663968⟩⟩) else (if k < 959 then ⟨⟨919108464683463092275576994827513951116104, 919119094267208137069631756103352676105283⟩, ⟨-393997323610664035357626196060493481506488, -393986691780338161492280365030187634031928⟩⟩ else ⟨⟨921508619433226196059104012428815129487491, 921519314275777907368004979011160339549788⟩, ⟨-388350363255065356627797707515964079025909, -388339666232272045684463032674635283948717⟩⟩)))))) else (if k < 992 then (if k < 976 then (if k < 968 then (if k < 964 then (if k < 962 then (if k < 961 then ⟨⟨923874079503219965587411612583149149734956, 923884840003278657850864696076074227157990⟩, ⟨-382688782129234595654263159212799227907642, -382678019515669952544012868206253087350269⟩⟩ else ⟨⟨926204755832765424142378965498512011152901, 926215582391459452109299930711817482710178⟩, ⟨-377012793390954664414510017537595883638656, -377001964785882306542179566847987057570040⟩⟩) else (if k < 963 then ⟨⟨928500560670756785458670666483381632541685, 928511453691657427446326435248017478216814⟩, ⟨-371322610740461892168831122409102492485278, -371311715740698063323479304799293399897125⟩⟩ else ⟨⟨930761407578965141369256447038688839994100, 930772367468101573897843767087645703986565⟩, ⟨-365618448412400423965608250534925360338553, -365607486612299016929797772188484632528877⟩⟩)) else (if k < 966 then (if k < 965 then ⟨⟨932987211435292719816941370354484612534625, 932998238601167084177829701338734424516626⟩, ⟨-359900521167756499556482781602456109071612, -359889492159193986876708271504939512690406⟩⟩ else ⟨⟨935177888436977590707509484796701603577090, 935188983290580152026774358433403585164780⟩, ⟨-354169044285772916394688695307576298641108, -354157947658133188751874358815749349281818⟩⟩) else (if k < 967 then ⟨⟨937333356103748698945673694100793684818790, 937344519058573098307967049540939103077226⟩, ⟨-348424233555843981135902129659175726609376, -348413068896003092751464664879868241654754⟩⟩ else ⟨⟨939453533280931105865156995352750151181750, 939464764752989706066402202051694762316407⟩, ⟨-342666305269391254795579645186097360705620, -342655072161702075305104476925315954356887⟩⟩))) else (if k < 972 then (if k < 970 then (if k < 969 then ⟨⟨941538340142501322138834825220185436709901, 941549640550340647639696412622690603226279⟩, ⟨-336895476211720397439886508353583414758351, -336884174237997169662996731408432980475409⟩⟩ else ⟨⟨943587698194092617133874462702583489476104, 943599067958808888789436108425975079527271⟩, ⟨-331111963653859418998929506056017383626392, -331100592393362222030437038130407435720224⟩⟩) else (if k < 971 then ⟨⟨945601530275950191560144518582744539388733, 945612969821204956704733734800652467481320⟩, ⟨-325315985344378643491079240453714674502661, -325304544373797760534996434816889853040234⟩⟩ else ⟨⟨947579760565836102147764590403644529350218, 947591270317871960617388922897502534568263⟩, ⟨-319507759501192694635668173208990629415059, -319496248394632885000125401421566887545203⟩⟩)) else (if k < 974 then (if k < 973 then ⟨⟨949522314581883828981451109398658050155475, 949533894969540255659858657154515661457773⟩, ⟨-313687504803344811508256969471647391877644, -313675923132309486175817323314941401220632⟩⟩ else ⟨⟨951429119185402378015219026886210101251198, 951440770640131642493165834875901773162418⟩, ⟨-307855440382773803557947450438862037766372, -307843787716149103742233597032814791597198⟩⟩) else (if k < 975 then ⟨⟨953300102583629813190948901687187125009075, 953311825539512997131847409101561806637251⟩, ⟨-302011785816063954959860652152793678807539, -302000061720102733055810873758796236473376⟩⟩ else ⟨⟨955135194332436114488253624274016895822079, 955146989226199227296989999303316041262762⟩, ⟨-296156761116178188917868499038725772614713, -296144965154483891249318925024437900674654⟩⟩)))) else (if k < 984 then (if k < 980 then (if k < 978 then (if k < 977 then ⟨⟨956934325338975260140906765100911303019821, 956946192610005453536250760535539838304964⟩, ⟨-290290586724174803162943264545514791862448, -290278718457685253927591122427827980576768⟩⟩ else ⟨⟨958697427864286433166753534428350579192102, 958709367954648315261442591859740861593183⟩, ⟨-284413483500908088511046579437424202799981, -284401542487879174319184818980774006257720⟩⟩) else (if k < 979 then ⟨⟨960424435525844254273443615225078237856360, 960436448880296303769703466269139305302757⟩, ⟨-278525672718713142951295973294985780998326, -278513658514702397351022715659154646586514⟩⟩ else ⟨⟨962115283300057945121430564151629173126048, 962127370366069026233397662540010140476423⟩, ⟨-272627376053075194330198951166049411786038, -272615288210925281708095746569416856620631⟩⟩)) else (if k < 982 then (if k < 981 then ⟨⟨963769907524719327848402814120102862843544, 963782068752485306566639721191447933292754⟩, ⟨-266718815574283745281010012541306102747382, -266706653644105843523550716491202250646451⟩⟩ else ⟨⟨965388245901399568685574165300604667244387, 965400481743860031002617642705187428876710⟩, ⟨-260800213739071854618722855150366814715853, -260787977268228935915919915805648504268464⟩⟩) else (if k < 983 then ⟨⟨966970237497794575425994496141725475141939, 966982548410649648145647673629306248472721⟩, ⟨-254871793382240869980836757315209631057245, -254859481915330879149853704951000628360458⟩⟩ else ⟨⟨968515822750018960438171607778396845284189, 968528209191746235195046331807952486723883⟩, ⟨-248933777708270927041811730988943426670153, -248921390787109856744469533937777642587110⟩⟩))) else (if k < 988 then (if k < 986 then (if k < 985 then ⟨⟨970024943464848482854749851990155564936790, 970037405896720043974383324479725675401578⟩, ⟨-242986390282917531165030860575326373691162, -242973927446522393389311418670116678315149⟩⟩ else ⟨⟨971497542821910885505697577348088956863972, 971510081708010442339408805938389320203496⟩, ⟨-237029855024794537880100114565206626462277, -237017315809366231051902358388981071003797⟩⟩) else (if k < 987 then ⟨⟨972933565375825044108340430623307766587430, 972946181183065168480856975996869070297709⟩, ⟨-231064396196943849085416110067472522947245, -231051780135849920172948818732872002101552⟩⟩ else ⟨⟨974332957058288348172568021518986546712520, 974345650256427817584342188111449542657745⟩, ⟨-225090238398392142376101545055006413271179, -225077545022149443345401942426746781483056⟩⟩)) else (if k < 990 then (if k < 989 then ⟨⟨975695665180112235028564132002584616147277, 975708436241773482258610251261010375563133⟩, ⟨-219107606555694951385627459390560398132372, -219094835391952189361775753378123227073953⟩⟩ else ⟨⟨977021638433205800336392146459462304978041, 977034487833892470095413092928587873292444⟩, ⟨-213116725914468415505692763151658582543632, -213103876487988595990349908801767869972055⟩⟩) else (if k < 991 then ⟨⟨978310826892507410391634203664972592172232, 978323755110622023679165910794060406180560⟩, ⟨-207117822030909017813196649746078522234919, -207104893863551780305125597326689467047738⟩⟩ else ⟨⟨979563182017864243498961125643954654499521, 979576189534725970322248778380807703321212⟩, ⟨-201111120763301630485401113384004878342831, -201098113374005475846640499547029511754029⟩⟩))))) else (if k < 1008 then (if k < 1000 then (if k < 996 then (if k < 994 then (if k < 993 then ⟨⟨980778656655859689645926755453567444974462, 980791743955722230762255679409205198888190⟩, ⟨-195096848263516187424621789166828352018557, -195083761168280596330965293775429100117722⟩⟩ else ⟨⟨981957205041588539672361126296199838386471, 981970372611658118020599318414152392255760⟩, ⟨-189075230968493304241989155457518312724199, -189062063680360746052383429026095259823436⟩⟩) else (if k < 995 then ⟨⟨983098782800379897096407978340689835957016, 983112031130833359587575882394700749476237⟩, ⟨-183046495591719166165972661603784063952340, -183033247620756997541381677870594360555668⟩⟩ else ⟨⟨984203346949467747726439529870106711034703, 984216676533470778067206203469940370053148⟩, ⟨-177010869114690004845441902588603398880647, -176997539967972257443635655947771970714099⟩⟩)) else (if k < 998 then (if k < 997 then ⟨⟨985270855899609124158710993807941691702294, 985284267233334567385824394568154211456224⟩, ⟨-170968578778366485409036343274258511429651, -170955167959955541977646839135296025475005⟩⟩ else ⟨⟨986301269456649804233614915273843296779894, 986314763039296103641407805980114255027766⟩, ⟨-164919852074618325522513541045050431711637, -164906359085546483708560865231796486907540⟩⟩) else (if k < 999 then ⟨⟨987294548823037484498686707397563213701566, 987308125156847231645958797912630168125618⟩, ⟨-158864916737659468553531024823435241083252, -158851341075910391743456771501190633300176⟩⟩ else ⟨⟨988250656599282371704023411625184999802354, 988264316189560970190784974378236538733697⟩, ⟨-152804000735474133308975114679806833161393, -152790341895964187809029445696870301151262⟩⟩))) else (if k < 1004 then (if k < 1002 then (if k < 1001 then ⟨⟨989169556785365137335433252071661459606282, 989183300140499581044205724687173932890878⟩, ⟨-146737332261234063153467620206535086589263, -146723589735793541016079565893180688546531⟩⟩ else ⟨⟨990051214782092182172359457234973188418341, 990065042413569948672964637550439103725561⟩, ⟨-140665139724707297649045605198910558981808, -140651313002061524446563740367200263188323⟩⟩) else (if k < 1003 then ⟨⟨990895597392398159841343474762864188211579, 990909509814826219662374978491568843730091⟩, ⟨-134587651743658790175207776270793940481981, -134573740309409117018129957226257439905256⟩⟩ else ⟨⟨991702672822595710321435418981429376510672, 991716670553719652795894267895052221090336⟩, ⟨-128505097135243195295541527166860028642952, -128491100471847874388057796835436404984334⟩⟩)) else (if k < 1006 then (if k < 1005 then ⟨⟨992472410683572356345448607251323075972424, 992486494244295632742339306258985147897582⟩, ⟨-122417704907390149931975690549050870455652, -122403622494145092953327589225021805448463⟩⟩ else ⟨⟨993204781991934517630215531089317367771366, 993218951906337802288239937224658470215420⟩, ⟨-116325704250182372690334515696944150146248, -116311535563201791286146713337004282128964⟩⟩) else (if k < 1007 then ⟨⟨993899759171098599859959675856671303665698, 993914015966459270043813523187058986634753⟩, ⟨-110229324527226905951287663984894746220285, -110215069039423833614653894332994641986932⟩⟩ else ⟨⟨994557316052329117339476289266337118509723, 994571660259140852543647574333372703909892⟩, ⟨-104128795267019825598988914048296588512732, -104114452448086520216693478108322642322006⟩⟩)))) else (if k < 1016 then (if k < 1012 then (if k < 1010 then (if k < 1009 then ⟨⟨995177427875723810227940483534384602672954, 995191860027716311657330200344058708567271⟩, ⟨-98024346154304743505663075226311840320071, -98009915470692969840491527641722346685777⟩⟩ else ⟨⟨995760071291145719259757859998463434700752, 995774591925304550220891967026872367623749⟩, ⟨-91916207021425428124127061667984443513553, -91901687936326619499764933353624599460972⟩⟩) else (if k < 1011 then ⟨⟨996305224359102182855866034340909281160453, 996319834015688730796943204740405219086284⟩, ⟨-85804607839672868761708381760393134394157, -85789999812998167212244759587897620163893⟩⟩ else ⟨⟨996812866551570723527209828500185500331266, 996827565774142284469732645929164297679472⟩, ⟨-79689778710627109318244110808843553113251, -79675081198987283459787423184787234094391⟩⟩)) else (if k < 1014 then (if k < 1013 then ⟨⟨997282978752771792471673245497078186133196, 997297768088201778580941230023401562722560⟩, ⟨-73571949857494177467797863191267880567392, -73557162314179417345174140877277246295269⟩⟩ else ⟨⟨997715543259888343266482372390726144131522, 997730423258386614312783723030476734957138⟩, ⟨-67451351616438435448413949333555122519631, -67436473491398023605352974703692875348169⟩⟩) else (if k < 1015 then ⟨⟨998110543783732207559919736981762704627909, 998125514998865527026845129961708139214621⟩, ⟨-61328214427910678796629840690559381413924, -61313245167732536813251795633927635968429⟩⟩ else ⟨⟨998467965449357247669037007017458560462223, 998483028438069864269953363161246789790273⟩, ⟨-55202768827972309523583782681414885580557, -55187707875862419260378084327998450286801⟩⟩))) else (if k < 1020 then (if k < 1018 then (if k < 1017 then ⟨⟨998787794796619262993843859440510824546506, 998802950119253618362208862591494306838616⟩, ⟨-49075245439615910377377864005592526837483, -49060092235377609160216666125864146338375⟩⟩ else ⟨⟨999070019780682629163110919003586274351493, 999085268001000192486980403580189276635596⟩, ⟨-42945874964082546971882506548570385775376, -42930628944095695947933669544966441290937⟩⟩) else (if k < 1019 then ⟨⟨999314629772473650832378394961629572334869, 999329971457675881208158699122315023483474⟩, ⟨-36814888172176124685391081775943408536871, -36799548769376149575089101280903115646563⟩⟩ else ⟨⟨999521615559080611060933926281759592855719, 999537051279830048346160103349437115628360⟩, ⟨-30682515895575127343448548919428520451195, -30667082539431930808946806708963896592328⟩⟩)) else (if k < 1022 then (if k < 1021 then ⟨⟨999690969344100502201337647560195439614615, 999706499674541987151016218985891516470871⟩, ⟨-24548989018142064798781472563639892938422, -24533461134638809644545057284330051066474⟩⟩ else ⟨⟨999822684747932425242454053090110922273138, 999838310265714449718295949067020680554232⟩, ⟨-18414538467230956607544801170988493415609, -18398915478842719023949862680553798009921⟩⟩) else (if k < 1023 then ⟨⟨999916756808017646554823287410400631012717, 999932478094313834601508935111337888990652⟩, ⟨-12279395204993179075070126031806695888250, -12263676530665471131053097302831511384331⟩⟩ else ⟨⟨999973181979026302995493430799020204368975, 999988999618557023582957795023832733006953⟩, ⟨-6143790219682003005948008294262333825081, -6127975274809163591895873069517144361823⟩⟩))))))))))
private def step : Rectangle :=
  ⟨⟨9999811751 * 10 ^ 32, 9999811753 * 10 ^ 32⟩,
    ⟨61358846 * 10 ^ 32, 61358847 * 10 ^ 32⟩⟩

private theorem step_has : step.Has
    (Complex.exp (((6283185307 / 1024000000000 : ℝ) : ℂ) * Complex.I)) := by
  let a : ℝ := 6283185307 / 1024000000000
  have ha : |a| ≤ 1 := by norm_num [a]
  have hc := Real.cos_bound ha
  have hs := Real.sin_bound ha
  norm_num [a] at hc hs
  obtain ⟨hcl, hcu⟩ := abs_le.mp hc
  obtain ⟨hsl, hsu⟩ := abs_le.mp hs
  simp only [Rectangle.Has, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  constructor
  · change step.re.Has (Real.cos a)
    norm_num [step, Bounds.Has, scale]
    constructor <;> linarith only [hcl, hcu]
  · change step.im.Has (Real.sin a)
    norm_num [step, Bounds.Has, scale]
    constructor <;> linarith only [hsl, hsu]

private theorem trig_zero : trig 0 = rOne := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem trig_steps : (List.range 1023).all
    (fun k => decide (trig (k + 1) = rTimes (trig k) step)) = true := by
  decide +kernel

private theorem trig_has (k : ℕ) (hk : k < 1024) :
    (trig k).Has
      (Complex.exp ((((k : ℝ) * 6283185307 / 1024000000000 : ℝ) : ℂ) * Complex.I)) := by
  induction k with
  | zero => simpa [trig_zero] using rOne_has
  | succ k ih =>
    have heq : trig (k + 1) = rTimes (trig k) step :=
      of_decide_eq_true (List.all_eq_true.mp trig_steps k (List.mem_range.mpr (by omega)))
    rw [heq]
    have h := rTimes_has (ih (by omega)) step_has
    rw [← Complex.exp_add] at h
    convert h using 1
    congr 1
    push_cast
    ring

private def sinInterval (k : ℕ) : Bounds := (trig k).im

private theorem sinInterval_has (k : ℕ) (hk : k < 1024) :
    (sinInterval k).Has (Real.sin ((k : ℝ) * 6283185307 / 1024000000000)) := by
  have h := (trig_has k hk).2
  simpa only [sinInterval, Complex.exp_ofReal_mul_I_im] using h

private def binCheck (k : ℕ) : Bool :=
  gainBin k == 0 || decide
    (((gainBin k + 6200 : ℕ) : ℤ) * scale + (sinInterval k).hi * 1000000 ≤ 1000000 * scale)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem bin_checks : (List.range 1024).all binCheck = true := by
  decide +kernel

private theorem bin_lower (k : ℕ) (hk : k < 1024) {z : ℝ}
    (hz : Real.sin z ≤ Real.sin ((k : ℝ) * 6283185307 / 1024000000000) + 0.0062) :
    (gainBin k : ℝ) / 1000000 ≤ 1 - Real.sin z := by
  have h := List.all_eq_true.mp bin_checks k (List.mem_range.mpr hk)
  simp only [binCheck, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with hzero | hbound
  · rw [hzero]
    norm_num
    exact Real.sin_le_one z
  · have hh := (sinInterval_has k hk).2
    have hc : ((gainBin k : ℝ) + 6200) * (scale : ℝ) +
        ((sinInterval k).hi : ℝ) * 1000000 ≤ 1000000 * (scale : ℝ) := by
      exact_mod_cast hbound
    norm_num [scale] at hc hh
    nlinarith only [hc, hh, hz]

private def phase (q A : ℕ) : ℕ := 1024 * q * A / 6283185307000000000000
private def weight (q : ℕ) : ℕ := 10000000000000000000000 / q
private def row (A : ℕ) : ℕ :=
  2 * (ordinates.map (fun q => weight q * gainBin (Nat.mod (phase q A) 1024))).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem early_rows : (List.range 41).all
    (fun j => decide (3580000000000 ≤ row (3223600 + 65 * j))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem whole_rows : (List.range 201).all
    (fun j => decide (3350000000000 ≤ row (3223600 + 132 * j))) = true := by
  decide +kernel

end G6PhaseGrid

namespace G6PhaseGrid

open G6HeightData

private theorem grid_phase_le (q A : ℕ) (hq : q ∈ ordinates) (hA : A ≤ 3250000) :
    Real.sin (ordinate q * ((A : ℝ) / 100000)) ≤
      Real.sin ((Nat.mod (phase q A) 1024 : ℕ) * 6283185307 / 1024000000000 : ℝ) + 0.0062 := by
  let k := phase q A
  let r := Nat.mod k 1024
  let m := k / 1024
  let y := ordinate q * ((A : ℝ) / 100000)
  have hcast : (Nat.mod (1024 * q * A) 6283185307000000000000 : ℝ) +
      6283185307000000000000 * (k : ℝ) = 1024 * (q : ℝ) * (A : ℝ) := by
    exact_mod_cast Nat.mod_add_div (1024 * q * A) 6283185307000000000000
  have hrem : (Nat.mod (1024 * q * A) 6283185307000000000000 : ℝ) <
      6283185307000000000000 := by
    exact_mod_cast Nat.mod_lt (1024 * q * A) (by norm_num : 0 < 6283185307000000000000)
  have hrem0 := Nat.cast_nonneg (Nat.mod (1024 * q * A) 6283185307000000000000) (α := ℝ)
  have hbetween : 0 ≤ y - (k : ℝ) * 6283185307 / 1024000000000 ∧
      y - (k : ℝ) * 6283185307 / 1024000000000 ≤ 6283185307 / 1024000000000 := by
    dsimp only [y, ordinate]
    constructor <;> nlinarith only [hcast, hrem, hrem0]
  have hkm : (r : ℝ) + 1024 * (m : ℝ) = (k : ℝ) := by
    exact_mod_cast Nat.mod_add_div k 1024
  have hAR : (A : ℝ) / 100000 ≤ 32.5 := by
    have : (A : ℝ) ≤ 3250000 := by exact_mod_cast hA
    linarith
  have hy : y ≤ 26390 := by
    have h := mul_le_mul (ordinate_bounds q hq).2 hAR
      (by positivity : (0 : ℝ) ≤ (A : ℝ) / 100000) (by norm_num : (0 : ℝ) ≤ 812)
    norm_num at h
    exact h
  have hm : (m : ℝ) ≤ 5000 := by
    nlinarith only [hbetween.1, hkm, hy, Nat.cast_nonneg r (α := ℝ)]
  have hp : |(6.283185307 : ℝ) - 2 * Real.pi| ≤ 0.000000001 := by
    rw [abs_le]
    constructor <;> linarith only [Real.pi_gt_d20, Real.pi_lt_d20]
  have hp' : |(m : ℝ) * (6.283185307 - 2 * Real.pi)| ≤ 0.000005 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    have hh := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m (α := ℝ))
    linarith only [hh, hm]
  have he : |y - (k : ℝ) * 6283185307 / 1024000000000| ≤ 0.00614 := by
    rw [abs_of_nonneg hbetween.1]
    linarith only [hbetween.2]
  have hd : |(y - (m : ℝ) * (2 * Real.pi)) -
      (r : ℝ) * 6283185307 / 1024000000000| ≤ 0.0062 := by
    have heq : (y - (m : ℝ) * (2 * Real.pi)) -
        (r : ℝ) * 6283185307 / 1024000000000 =
        (y - (k : ℝ) * 6283185307 / 1024000000000) +
          (m : ℝ) * (6.283185307 - 2 * Real.pi) := by
      nlinarith only [hkm]
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith only [he, hp'])
  have hs := (Real.abs_sin_sub_sin_le (y - (m : ℝ) * (2 * Real.pi))
    ((r : ℝ) * 6283185307 / 1024000000000)).trans hd
  rw [Real.sin_sub_nat_mul_two_pi] at hs
  have hdiff := (abs_le.mp hs).2
  change Real.sin y ≤ Real.sin ((r : ℝ) * 6283185307 / 1024000000000) + 0.0062
  linarith only [hdiff]

private theorem grid_term_lower (q A : ℕ) (hq : q ∈ ordinates) (hA : A ≤ 3250000) :
    ((weight q * gainBin (Nat.mod (phase q A) 1024) : ℕ) : ℝ) / 1000000000000 ≤
      (1 - Real.sin (ordinate q * ((A : ℝ) / 100000))) / ordinate q := by
  have hb : 0 < ordinate q := lt_of_lt_of_le (by norm_num) (ordinate_bounds q hq).1
  have hraw : (weight q : ℝ) * (q : ℝ) ≤ 10000000000000000000000 := by
    exact_mod_cast Nat.div_mul_le_self 10000000000000000000000 q
  have hw : (weight q : ℝ) / 1000000 ≤ 1 / ordinate q := by
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000) hb).mpr
    dsimp only [ordinate]
    nlinarith only [hraw]
  have hc := bin_lower (Nat.mod (phase q A) 1024) (Nat.mod_lt _ (by norm_num))
    (grid_phase_le q A hq hA)
  have hmul := mul_le_mul hw hc (by positivity)
    (by positivity : (0 : ℝ) ≤ 1 / ordinate q)
  calc ((weight q * gainBin (Nat.mod (phase q A) 1024) : ℕ) : ℝ) / 1000000000000
      = ((weight q : ℝ) / 1000000) *
        ((gainBin (Nat.mod (phase q A) 1024) : ℝ) / 1000000) := by push_cast; ring
    _ ≤ _ := by convert hmul using 1; ring

private theorem grid_lower (A : ℕ) (hA : A ≤ 3250000) :
    (row A : ℝ) / 1000000000000 ≤ G ((A : ℝ) / 100000) := by
  have hs : ∀ l : List ℕ, (∀ q ∈ l, q ∈ ordinates) →
      (((l.map (fun q => weight q * gainBin (Nat.mod (phase q A) 1024))).sum : ℕ) : ℝ) /
        1000000000000 ≤
      (l.map (fun q => (1 - Real.sin (ordinate q * ((A : ℝ) / 100000))) / ordinate q)).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons q l ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      exact add_le_add (grid_term_lower q A (hl q (by simp)) hA)
        (ih (fun r hr => hl r (by simp [hr])))
  have h := mul_le_mul_of_nonneg_left (hs ordinates (fun _ h => h)) (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [row, G, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using h

private theorem height_sum_bounds :
    0 ≤ (ordinates.map ordinate).sum ∧ (ordinates.map ordinate).sum ≤ 230000 := by
  have heq : ∀ l : List ℕ, (l.map ordinate).sum = (l.sum : ℝ) / 10000000000000000 := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ordinate, ih]; ring
  rw [heq]
  have hn : ordinates.sum ≤ 2300000000000000000000 := by decide +kernel
  have hr : (ordinates.sum : ℝ) ≤ 2300000000000000000000 := by exact_mod_cast hn
  exact ⟨by positivity, by linarith only [hr]⟩

private theorem corrected_score_concave {b : ℝ} (hb : 0 < b) (K : ℝ) :
    ConcaveOn ℝ Set.univ (fun L : ℝ =>
      2 * ((1 - Real.sin (b * L)) / b) - b * (L - K) ^ 2) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos
    (f' := fun L : ℝ => -2 * Real.cos (b * L) - (2 * b) * (L - K))
    (f'' := fun L : ℝ => 2 * b * (Real.sin (b * L) - 1)) convex_univ (by fun_prop)
  · intro L _
    have hl : HasDerivAt (fun L : ℝ => b * L) b L := by
      simpa using (hasDerivAt_id L).const_mul b
    have hs := ((((hasDerivAt_const L (1 : ℝ)).sub hl.sin).div_const b).const_mul 2).sub
      ((((hasDerivAt_id L).sub_const K).pow 2).const_mul b)
    have hd : 2 * ((0 - Real.cos (b * L) * b) / b) -
        b * ((2 : ℕ) * (id L - K) ^ (2 - 1) * 1) =
        -2 * Real.cos (b * L) - (2 * b) * (L - K) := by
      norm_num only [Nat.cast_ofNat, id_eq, Nat.reduceSub, pow_one, mul_one, zero_sub]
      field_simp [hb.ne']
    convert (hs.congr_deriv hd).hasDerivWithinAt using 1; ext z; rfl
  · intro L _
    have hl : HasDerivAt (fun L : ℝ => b * L) b L := by
      simpa using (hasDerivAt_id L).const_mul b
    have hs := (hl.cos.const_mul (-2)).sub
      (((hasDerivAt_id L).sub_const K).const_mul (2 * b))
    have hd : -2 * (-Real.sin (b * L) * b) - 2 * b * 1 =
        2 * b * (Real.sin (b * L) - 1) := by ring
    convert (hs.congr_deriv hd).hasDerivWithinAt using 1; ext z; rfl
  · intro L _
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (Real.sin_le_one _))

private theorem corrected_G_concave (K : ℝ) :
    ConcaveOn ℝ Set.univ (fun L => G L - (ordinates.map ordinate).sum * (L - K) ^ 2) := by
  have hc : ∀ l : List ℕ, (∀ q ∈ l, q ∈ ordinates) →
      ConcaveOn ℝ Set.univ (fun L : ℝ => (l.map (fun q =>
        2 * ((1 - Real.sin (ordinate q * L)) / ordinate q) - ordinate q * (L - K) ^ 2)).sum) := by
    intro l
    induction l with
    | nil => intro _; simpa using concaveOn_const (c := (0 : ℝ)) convex_univ
    | cons q l ih =>
      intro hl
      have hb : 0 < ordinate q := lt_of_lt_of_le (by norm_num)
        (ordinate_bounds q (hl q (by simp))).1
      refine ⟨convex_univ, ?_⟩
      intro x hx y hy a b ha hb' hab
      have hq := (corrected_score_concave hb K).2 hx hy ha hb' hab
      have ht := (ih (fun r hr => hl r (by simp [hr]))).2 hx hy ha hb' hab
      simp only [List.map_cons, List.sum_cons, smul_eq_mul] at hq ht ⊢
      linarith only [hq, ht]
  have heq : ∀ (l : List ℕ) (L : ℝ),
      (l.map (fun q => 2 * ((1 - Real.sin (ordinate q * L)) / ordinate q) -
        ordinate q * (L - K) ^ 2)).sum =
      2 * (l.map (fun q => (1 - Real.sin (ordinate q * L)) / ordinate q)).sum -
        (l.map ordinate).sum * (L - K) ^ 2 := by
    intro l L
    induction l with
    | nil => simp
    | cons q l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  exact (hc ordinates (fun _ h => h)).congr (fun L _ => heq ordinates L)

private theorem G_chord_lower {a b L M : ℝ} (ha : a ≤ L) (hb : L ≤ b)
    (hga : M ≤ G a) (hgb : M ≤ G b) :
    M - 230000 * (b - a) ^ 2 / 4 ≤ G L := by
  let S := (ordinates.map ordinate).sum
  let K := (a + b) / 2
  have hsqA : (a - K) ^ 2 = (b - a) ^ 2 / 4 := by dsimp [K]; ring
  have hsqB : (b - K) ^ 2 = (b - a) ^ 2 / 4 := by dsimp [K]; ring
  have hS := mul_le_mul_of_nonneg_right height_sum_bounds.2 (sq_nonneg (b - a))
  have hga' : M - 230000 * (b - a) ^ 2 / 4 ≤ G a - S * (a - K) ^ 2 := by
    rw [hsqA]
    dsimp only [S]
    linarith only [hga, hS]
  have hgb' : M - 230000 * (b - a) ^ 2 / 4 ≤ G b - S * (b - K) ^ 2 := by
    rw [hsqB]
    dsimp only [S]
    linarith only [hgb, hS]
  have h := (corrected_G_concave K).ge_on_segment (Set.mem_univ a) (Set.mem_univ b)
    (by rw [segment_eq_Icc (ha.trans hb)]; exact ⟨ha, hb⟩ : L ∈ segment ℝ a b)
  have hn : 0 ≤ S * (L - K) ^ 2 := mul_nonneg height_sum_bounds.1 (sq_nonneg _)
  have hm := (le_min hga' hgb').trans h
  linarith only [hm, hn]

private theorem grid_cell {a h L : ℝ} (m : ℕ) (hh : 0 < h)
    (hlo : a ≤ L) (hhi : L ≤ a + ((m : ℝ) + 1) * h) :
    ∃ j : ℕ, j ≤ m ∧ a + (j : ℝ) * h ≤ L ∧ L ≤ a + ((j : ℝ) + 1) * h := by
  let u := (L - a) / h
  let n := ⌊u⌋₊
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hlo) hh.le
  have hnlo : (n : ℝ) * h ≤ L - a := (le_div_iff₀ hh).mp (Nat.floor_le hu)
  have hnhi : L - a < ((n : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one u)
  by_cases hnm : n ≤ m
  · exact ⟨n, hnm, by linarith only [hnlo], by linarith only [hnhi]⟩
  · have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
    have hh' := mul_le_mul_of_nonneg_right hmn hh.le
    exact ⟨m, le_rfl, by linarith only [hnlo, hh'], hhi⟩

theorem G_early_lower {L : ℝ} (hlo : 32.236 ≤ L) (hhi : L ≤ 32.262) : 3.55 ≤ G L := by
  obtain ⟨j, hj, hja, hjb⟩ := grid_cell (a := 32.236) (h := 0.00065) 39 (by norm_num) hlo
    (by norm_num at hhi ⊢; exact hhi)
  have hpoint (k : ℕ) (hk : k ≤ 40) : 3.58 ≤ G (32.236 + (k : ℝ) * 0.00065) := by
    have hc := List.all_eq_true.mp early_rows k (List.mem_range.mpr (by omega))
    have hc' : 3580000000000 ≤ row (3223600 + 65 * k) := of_decide_eq_true hc
    have hcR : (3580000000000 : ℝ) ≤ row (3223600 + 65 * k) := by exact_mod_cast hc'
    have hg := grid_lower (3223600 + 65 * k) (by omega)
    have heq : ((3223600 + 65 * k : ℕ) : ℝ) / 100000 = 32.236 + (k : ℝ) * 0.00065 := by
      push_cast
      ring
    rw [heq] at hg
    linarith only [hcR, hg]
  have hb : 3.58 ≤ G (32.236 + ((j : ℝ) + 1) * 0.00065) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hpoint (j + 1) (by omega)
  have h := G_chord_lower hja hjb (hpoint j (by omega)) hb
  have he : (32.236 + ((j : ℝ) + 1) * 0.00065 - (32.236 + (j : ℝ) * 0.00065)) = 0.00065 := by ring
  rw [he] at h
  linarith only [h]

theorem G_whole_lower {L : ℝ} (hlo : 32.236 ≤ L) (hhi : L ≤ 32.5) : 3.24 ≤ G L := by
  obtain ⟨j, hj, hja, hjb⟩ := grid_cell (a := 32.236) (h := 0.00132) 199 (by norm_num) hlo
    (by norm_num at hhi ⊢; exact hhi)
  have hpoint (k : ℕ) (hk : k ≤ 200) : 3.35 ≤ G (32.236 + (k : ℝ) * 0.00132) := by
    have hc := List.all_eq_true.mp whole_rows k (List.mem_range.mpr (by omega))
    have hc' : 3350000000000 ≤ row (3223600 + 132 * k) := of_decide_eq_true hc
    have hcR : (3350000000000 : ℝ) ≤ row (3223600 + 132 * k) := by exact_mod_cast hc'
    have hg := grid_lower (3223600 + 132 * k) (by omega)
    have heq : ((3223600 + 132 * k : ℕ) : ℝ) / 100000 = 32.236 + (k : ℝ) * 0.00132 := by
      push_cast
      ring
    rw [heq] at hg
    linarith only [hcR, hg]
  have hb : 3.35 ≤ G (32.236 + ((j : ℝ) + 1) * 0.00132) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hpoint (j + 1) (by omega)
  have h := G_chord_lower hja hjb (hpoint j (by omega)) hb
  have he : (32.236 + ((j : ℝ) + 1) * 0.00132 - (32.236 + (j : ℝ) * 0.00132)) = 0.00132 := by ring
  rw [he] at h
  linarith only [h]

end G6PhaseGrid

namespace G6PhaseGrid

open G6HeightData

private def squareUpper (q : ℕ) : ℕ := (10 ^ 40 + q ^ 2 - 1) / q ^ 2

set_option maxRecDepth 4000 in
private theorem square_checks : ordinates.all
    (fun q => decide (10 ^ 40 ≤ q ^ 2 * squareUpper q)) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
private theorem square_total : (ordinates.map squareUpper).sum ≤ 2500000 := by
  decide +kernel

private theorem square_term_upper (q : ℕ) (hq : q ∈ ordinates) :
    1 / ordinate q ^ 2 ≤ (squareUpper q : ℝ) / 100000000 := by
  have hb : 0 < ordinate q := lt_of_lt_of_le (by norm_num) (ordinate_bounds q hq).1
  have h := List.all_eq_true.mp square_checks q hq
  have hn : 10 ^ 40 ≤ q ^ 2 * squareUpper q := of_decide_eq_true h
  have hc : (10 : ℝ) ^ (40 : ℕ) ≤ (q : ℝ) ^ 2 * (squareUpper q : ℝ) := by
    exact_mod_cast hn
  apply (div_le_div_iff₀ (sq_pos_of_pos hb) (by norm_num : (0 : ℝ) < 100000000)).mpr
  dsimp only [ordinate]
  nlinarith only [hc]

theorem inverse_square_sum :
    2 * (ordinates.map (fun q => 1 / ordinate q ^ 2)).sum ≤ (0.05 : ℝ) := by
  have hs : ∀ l : List ℕ, (∀ q ∈ l, q ∈ ordinates) →
      (l.map (fun q => 1 / ordinate q ^ 2)).sum ≤
        (((l.map squareUpper).sum : ℕ) : ℝ) / 100000000 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons q l ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
      exact add_le_add (square_term_upper q (hl q (by simp)))
        (ih (fun r hr => hl r (by simp [hr])))
  have h := hs ordinates (fun _ h => h)
  have ht : (((ordinates.map squareUpper).sum : ℕ) : ℝ) ≤ 2500000 := by
    exact_mod_cast square_total
  linarith only [h, ht]

end G6PhaseGrid

end

section

namespace G6Interval

open G6HeightData

theorem of_eta_samples
    (data : ∀ q ∈ ordinates,
      ‖G6ZeroBall.eta (G6ZeroBall.center (ordinate q))‖ ≤ 1e-11 ∧
      1e-9 ≤ ‖G6ZeroBall.eta (G6ZeroBall.center (ordinate q) + (1e-8:ℂ)*Complex.I)‖) :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → (10 : ℝ) ^ (14 : ℕ) ≤ x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 := by
  apply of_roots_and_grid
  · intro q hq
    obtain ⟨hl,hu⟩ := G6PhaseGrid.ordinate_bounds q hq
    obtain ⟨hc,hd⟩ := data q hq
    exact G6ZeroBall.xi_zero_of_eta_samples (by linarith only [hl]) (by linarith only [hu]) hc hd
  · exact fun q hq => (G6PhaseGrid.ordinate_bounds q hq).1
  · apply G6PhaseGrid.ordinates_separated.imp
    intro a b hab
    have h : (a : ℝ) + 10000000000 ≤ b := by exact_mod_cast hab
    unfold ordinate
    linarith only [h]
  · exact G6PhaseGrid.inverse_square_sum
  · exact G6PhaseGrid.ordinates_length
  · intro L hl hu
    exact ⟨G6PhaseGrid.G_whole_lower hl hu, fun h => G6PhaseGrid.G_early_lower hl h⟩

end G6Interval

end

section

open Finset Complex
open GoldbachChebyshevEndpoint.Accelerated
open GoldbachChebyshevEndpoint.Rounded

namespace SmallSamples

def coefficientDen : ℤ := 2 ^ 128

def coefficientNum (j : ℕ) : ℤ :=
  if j < 639 then (-1 : ℤ) ^ j * coefficientDen
  else (-1 : ℤ) ^ (j - 639 + 1) *
    ∑ k ∈ range 128, (k.choose (j - 639) : ℤ) * 2 ^ (127 - k)

noncomputable def coefficient (j : ℕ) : ℂ :=
  (coefficientNum j : ℂ) / (coefficientDen : ℂ)

noncomputable def explicitApprox (s : ℂ) : ℂ :=
  (∑ j ∈ range 639, (-1 : ℂ) ^ j * natPower s (j + 1)) -
    ∑ k ∈ range 128, (diff^[k]) (natPower s) 640 / (2 : ℂ) ^ (k + 1)

theorem tail_weighted_swap (f : ℕ → ℂ) :
    (∑ k ∈ range 128, (diff^[k]) f 640 / (2 : ℂ) ^ (k + 1)) =
      ∑ j ∈ range 128, (-1 : ℂ) ^ j *
        (∑ k ∈ range 128, (k.choose j : ℂ) * 2 ^ (127 - k)) /
          (2 : ℂ) ^ (128 : ℕ) * f (640 + j) := by
  classical
  have hExpand (k : ℕ) (hk : k < 128) :
      (diff^[k]) f 640 / (2 : ℂ) ^ (k + 1) =
        ∑ j ∈ range 128, (-1 : ℂ) ^ j * (k.choose j : ℂ) *
          f (640 + j) / (2 : ℂ) ^ (k + 1) := by
    rw [diff_iter_eq_sum, sum_div]
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have hlt : k < j := by
      simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
    simp [Nat.choose_eq_zero_of_lt hlt]
  calc
    _ = ∑ k ∈ range 128, ∑ j ∈ range 128,
        (-1 : ℂ) ^ j * (k.choose j : ℂ) * f (640 + j) /
          (2 : ℂ) ^ (k + 1) := by
      exact sum_congr rfl fun k hk => hExpand k (mem_range.mp hk)
    _ = ∑ j ∈ range 128, ∑ k ∈ range 128,
        (-1 : ℂ) ^ j * (k.choose j : ℂ) * f (640 + j) /
          (2 : ℂ) ^ (k + 1) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, sum_div, sum_mul]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      rw [show (128 : ℕ) = k + 1 + (127 - k) by omega, pow_add]
      have h0 : (2 : ℂ) ^ (127 - k) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h0]
      ring

set_option maxRecDepth 5000 in
theorem explicitApprox_eq_sum (s : ℂ) :
    explicitApprox s = ∑ j ∈ range 767, coefficient j * natPower s (j + 1) := by
  unfold explicitApprox
  rw [tail_weighted_swap, show (767 : ℕ) = 639 + 128 by decide, sum_range_add]
  have hHead :
      (∑ j ∈ range 639, coefficient j * natPower s (j + 1)) =
        ∑ j ∈ range 639, (-1 : ℂ) ^ j * natPower s (j + 1) := by
    refine sum_congr rfl fun j hj => ?_
    unfold coefficient coefficientNum
    rw [ite_eq_left (mem_range.mp hj)]
    push_cast
    rw [mul_div_cancel_right₀]
    norm_num [coefficientDen]
  rw [hHead, sub_eq_add_neg, ← sum_neg_distrib]
  apply congrArg (fun t : ℂ =>
    (∑ j ∈ range 639, (-1 : ℂ) ^ j * natPower s (j + 1)) + t)
  refine sum_congr rfl fun j _ => ?_
  unfold coefficient coefficientNum coefficientDen
  rw [ite_eq_right (by omega), show 639 + j - 639 = j by omega,
    show 639 + j + 1 = 640 + j by omega, pow_succ]
  push_cast
  ring

structure SampleBasis where
  logarithm : Bounds
  weighted : Bounds
  deriving Inhabited, DecidableEq

def sampleBasis (j : ℕ) : SampleBasis :=
  ⟨natLog (j + 1), times (rat (coefficientNum j) coefficientDen)
    (inverse (sqrtNat (j + 1)))⟩

noncomputable def realCoefficient (j : ℕ) : ℝ :=
  (coefficientNum j : ℝ) / (coefficientDen : ℝ)

def SampleBasis.Sound (b : SampleBasis) (j : ℕ) : Prop :=
  b.logarithm.Has (Real.log (j + 1 : ℕ)) ∧
    b.weighted.Has (realCoefficient j * (Real.sqrt (j + 1 : ℕ))⁻¹)

theorem inverseSqrt_has {n : ℕ} (hn : 0 < n) :
    (inverse (sqrtNat n)).Has (Real.sqrt (n : ℝ))⁻¹ := by
  apply inverse_has (sqrtNat_has n)
  have hScale : 0 < scale.toNat := by decide +kernel
  have hs : 0 < Nat.sqrt (n * scale.toNat ^ (2 : ℕ)) :=
    Nat.sqrt_pos.mpr (Nat.mul_pos hn (pow_pos hScale _))
  change (0 : ℤ) < ((Nat.sqrt (n * scale.toNat ^ 2) : ℕ) : ℤ)
  exact_mod_cast hs

theorem sampleBasis_sound (j : ℕ) : (sampleBasis j).Sound j := by
  exact ⟨natLog_has (by omega),
    times_has (rat_has (coefficientNum j) coefficientDen (by decide +kernel))
      (inverseSqrt_has (by omega))⟩

noncomputable def samplePoint (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * I

theorem natPower_sample {n : ℕ} (hn : 0 < n) (t : ℝ) :
    natPower (samplePoint t) n =
      Complex.exp (I * ((-t * Real.log n : ℝ) : ℂ)) *
        ((Real.sqrt (n : ℝ))⁻¹ : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hnR.le).symm
  have hmag : Real.exp (-(Real.log (n : ℝ) / 2)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnR]
    congr 2
    ring
  rw [← hmag, Complex.ofReal_exp, ← Complex.exp_add]
  unfold natPower samplePoint
  rw [Complex.cpow_def_of_ne_zero hnC, hlog]
  congr 1
  push_cast
  ring

private def cache0 : List SampleBasis := [
  ⟨⟨-1, 1⟩, ⟨999999999999999999999999999999999999999999, 1000000000000000000000000000000000000000000⟩⟩,
  ⟨⟨693147180559945309417232121458176568075474, 693147180559945309417232121458176568075526⟩, ⟨-707106781186547524400844362104849039284837, -707106781186547524400844362104849039284835⟩⟩,
  ⟨⟨1098612288668109691395245236922525704647448, 1098612288668109691395245236922525704647545⟩, ⟨577350269189625764509148780501957455647601, 577350269189625764509148780501957455647602⟩⟩,
  ⟨⟨1386294361119890618834464242916353136150949, 1386294361119890618834464242916353136151051⟩, ⟨-500000000000000000000000000000000000000000, -499999999999999999999999999999999999999999⟩⟩,
  ⟨⟨1609437912434100374600759333226187639525538, 1609437912434100374600759333226187639525688⟩, ⟨447213595499957939281834733746255247088123, 447213595499957939281834733746255247088124⟩⟩,
  ⟨⟨1791759469228055000812477358380702272722923, 1791759469228055000812477358380702272723070⟩, ⟨-408248290463863016366214012450981898660992, -408248290463863016366214012450981898660991⟩⟩,
  ⟨⟨1945910149055313305105352743443179729637016, 1945910149055313305105352743443179729637166⟩, ⟨377964473009227227214516536234180060815751, 377964473009227227214516536234180060815752⟩⟩,
  ⟨⟨2079441541679835928251696364374529704226424, 2079441541679835928251696364374529704226576⟩, ⟨-353553390593273762200422181052424519642419, -353553390593273762200422181052424519642417⟩⟩,
  ⟨⟨2197224577336219382790490473845051409294898, 2197224577336219382790490473845051409295098⟩, ⟨333333333333333333333333333333333333333333, 333333333333333333333333333333333333333334⟩⟩,
  ⟨⟨2302585092994045684017991454684364207601013, 2302585092994045684017991454684364207601213⟩, ⟨-316227766016837933199889354443271853371956, -316227766016837933199889354443271853371955⟩⟩,
  ⟨⟨2397895272798370544061943577965129299821617, 2397895272798370544061943577965129299821817⟩, ⟨301511344577763622646812066970062425811553, 301511344577763622646812066970062425811554⟩⟩,
  ⟨⟨2484906649788000310229709479838878840798398, 2484906649788000310229709479838878840798595⟩, ⟨-288675134594812882254574390250978727823801, -288675134594812882254574390250978727823800⟩⟩,
  ⟨⟨2564949357461536736053487441565318604805173, 2564949357461536736053487441565318604805373⟩, ⟨277350098112614561009170866728499688173176, 277350098112614561009170866728499688173177⟩⟩,
  ⟨⟨2639057329615258614522584864901356297712491, 2639057329615258614522584864901356297712691⟩, ⟨-267261241912424384684553480879753521554002, -267261241912424384684553480879753521554001⟩⟩,
  ⟨⟨2708050201102210065996004570148713344172995, 2708050201102210065996004570148713344173195⟩, ⟨258198889747161125678617693318826640722194, 258198889747161125678617693318826640722195⟩⟩,
  ⟨⟨2772588722239781237668928485832706272301899, 2772588722239781237668928485832706272302101⟩, ⟨-250000000000000000000000000000000000000000, -249999999999999999999999999999999999999999⟩⟩,
  ⟨⟨2833213344056216080249534617873126535588095, 2833213344056216080249534617873126535588345⟩, ⟨242535625036332973518906462116122177949835, 242535625036332973518906462116122177949836⟩⟩,
  ⟨⟨2890371757896164692207722595303227977370373, 2890371757896164692207722595303227977370623⟩, ⟨-235702260395515841466948120701616346428279, -235702260395515841466948120701616346428278⟩⟩,
  ⟨⟨2944438979166440460009027431887853537237270, 2944438979166440460009027431887853537237520⟩, ⟨229415733870561765907209578097874508375631, 229415733870561765907209578097874508375632⟩⟩,
  ⟨⟨2995732273553990993435223576142540775676488, 2995732273553990993435223576142540775676738⟩, ⟨-223606797749978969640917366873127623544062, -223606797749978969640917366873127623544061⟩⟩,
  ⟨⟨3044522437723422996500597980365705434284461, 3044522437723422996500597980365705434284711⟩, ⟨218217890235992381266097485415619451856402, 218217890235992381266097485415619451856403⟩⟩,
  ⟨⟨3091042453358315853479175699423305867897092, 3091042453358315853479175699423305867897342⟩, ⟨-213200716355610434298437732433839376390375, -213200716355610434298437732433839376390373⟩⟩,
  ⟨⟨3135494215929149690806752831810196118442267, 3135494215929149690806752831810196118442517⟩, ⟨208514414057074762678149481050551909565074, 208514414057074762678149481050551909565075⟩⟩,
  ⟨⟨3178053830347945619646941601297055408873873, 3178053830347945619646941601297055408874120⟩, ⟨-204124145231931508183107006225490949330496, -204124145231931508183107006225490949330495⟩⟩,
  ⟨⟨3218875824868200749201518666452375279051085, 3218875824868200749201518666452375279051335⟩, ⟨199999999999999999999999999999999999999999, 200000000000000000000000000000000000000000⟩⟩,
  ⟨⟨3258096538021482045470719563023495172880648, 3258096538021482045470719563023495172880898⟩, ⟨-196116135138184031924162465731645461137069, -196116135138184031924162465731645461137068⟩⟩,
  ⟨⟨3295836866004329074185735710767577113942353, 3295836866004329074185735710767577113942603⟩, ⟨192450089729875254836382926833985818549200, 192450089729875254836382926833985818549201⟩⟩,
  ⟨⟨3332204510175203923939816986359532865787966, 3332204510175203923939816986359532865788216⟩, ⟨-188982236504613613607258268117090030407876, -188982236504613613607258268117090030407875⟩⟩,
  ⟨⟨3367295829986474027183272032361911605494393, 3367295829986474027183272032361911605494643⟩, ⟨185695338177051863146576223846218260561900, 185695338177051863146576223846218260561901⟩⟩,
  ⟨⟨3401197381662155375413236691606889912248470, 3401197381662155375413236691606889912248720⟩, ⟨-182574185835055371152323260933600711317582, -182574185835055371152323260933600711317581⟩⟩,
  ⟨⟨3433987204485146245929164324542357210449814, 3433987204485146245929164324542357210450064⟩, ⟨179605302026774900713531332223179016789561, 179605302026774900713531332223179016789562⟩⟩,
  ⟨⟨3465735902799726547086160607290882840377374, 3465735902799726547086160607290882840377626⟩, ⟨-176776695296636881100211090526212259821210, -176776695296636881100211090526212259821208⟩⟩]

private def cache1 : List SampleBasis := [
  ⟨⟨3496507561466480235457188814887655004469064, 3496507561466480235457188814887655004469364⟩, ⟨174077655955697838177291256612694827824856, 174077655955697838177291256612694827824857⟩⟩,
  ⟨⟨3526360524616161389666766739331303103663570, 3526360524616161389666766739331303103663870⟩, ⟨-171498585142508837378651555221928914015336, -171498585142508837378651555221928914015335⟩⟩,
  ⟨⟨3555348061489413679706112076669367369162553, 3555348061489413679706112076669367369162853⟩, ⟨169030850945703315501923665473189058526157, 169030850945703315501923665473189058526158⟩⟩,
  ⟨⟨3583518938456110001624954716761404545445848, 3583518938456110001624954716761404545446148⟩, ⟨-166666666666666666666666666666666666666667, -166666666666666666666666666666666666666666⟩⟩,
  ⟨⟨3610917912644224444368095671031447163899941, 3610917912644224444368095671031447163900241⟩, ⟨164398987305357288891883357978434244921215, 164398987305357288891883357978434244921216⟩⟩,
  ⟨⟨3637586159726385769426259553346030105312745, 3637586159726385769426259553346030105313045⟩, ⟨-162221421130762538164478746880374848032517, -162221421130762538164478746880374848032516⟩⟩,
  ⟨⟨3663561646129646427448732678487844309452623, 3663561646129646427448732678487844309452923⟩, ⟨160128153805087133483253669767687037463409, 160128153805087133483253669767687037463410⟩⟩,
  ⟨⟨3688879454113936302852455697600717343751963, 3688879454113936302852455697600717343752263⟩, ⟨-158113883008418966599944677221635926685978, -158113883008418966599944677221635926685977⟩⟩,
  ⟨⟨3713572066704307803866763373037407588376272, 3713572066704307803866763373037407588376572⟩, ⟨156173761888606065524102870112727152793180, 156173761888606065524102870112727152793181⟩⟩,
  ⟨⟨3737669618283368305917830101823882002359936, 3737669618283368305917830101823882002360236⟩, ⟨-154303349962091910261094462763999920421553, -154303349962091910261094462763999920421552⟩⟩,
  ⟨⟨3761200115693562423472842513345847035558997, 3761200115693562423472842513345847035559297⟩, ⟨152498570332604666333583953433395386695975, 152498570332604666333583953433395386695976⟩⟩,
  ⟨⟨3784189633918261162896407820881482435972567, 3784189633918261162896407820881482435972867⟩, ⟨-150755672288881811323406033485031212905777, -150755672288881811323406033485031212905776⟩⟩,
  ⟨⟨3806662489770319757391249807071239048820442, 3806662489770319757391249807071239048820742⟩, ⟨149071198499985979760611577915418415696041, 149071198499985979760611577915418415696042⟩⟩,
  ⟨⟨3828641396489095000223984953268372686517742, 3828641396489095000223984953268372686518042⟩, ⟨-147441956154897133457925137535347154460778, -147441956154897133457925137535347154460777⟩⟩,
  ⟨⟨3850147601710058586820950669772173708895909, 3850147601710058586820950669772173708896209⟩, ⟨145864991497894555849699392533720190648098, 145864991497894555849699392533720190648099⟩⟩,
  ⟨⟨3871201010907890929064173722755231976949348, 3871201010907890929064173722755231976949645⟩, ⟨-144337567297406441127287195125489363911901, -144337567297406441127287195125489363911900⟩⟩,
  ⟨⟨3891820298110626610210705486886359459274029, 3891820298110626610210705486886359459274329⟩, ⟨142857142857142857142857142857142857142857, 142857142857142857142857142857142857142858⟩⟩,
  ⟨⟨3912023005428146058618750787910551847126560, 3912023005428146058618750787910551847126860⟩, ⟨-141421356237309504880168872420969807856968, -141421356237309504880168872420969807856967⟩⟩,
  ⟨⟨3931825632724325771644779854795652240235550, 3931825632724325771644779854795652240235850⟩, ⟨140028008402800980352929408066024809387571, 140028008402800980352929408066024809387572⟩⟩,
  ⟨⟨3951243718581427354887951684481671740956123, 3951243718581427354887951684481671740956423⟩, ⟨-138675049056307280504585433364249844086589, -138675049056307280504585433364249844086588⟩⟩,
  ⟨⟨3970291913552121834144469139029057770359837, 3970291913552121834144469139029057770360137⟩, ⟨137360563948689023982967971538245901769389, 137360563948689023982967971538245901769391⟩⟩,
  ⟨⟨3988984046564274383602967832225753682017828, 3988984046564274383602967832225753682018128⟩, ⟨-136082763487954338788738004150327299553664, -136082763487954338788738004150327299553663⟩⟩,
  ⟨⟨4007333185232470918662702911191316939347163, 4007333185232470918662702911191316939347463⟩, ⟨134839972492648417249298135287285692017816, 134839972492648417249298135287285692017817⟩⟩,
  ⟨⟨4025351690735149233357049107817709433863441, 4025351690735149233357049107817709433863741⟩, ⟨-133630620956212192342276740439876760777001, -133630620956212192342276740439876760777000⟩⟩,
  ⟨⟨4043051267834550151404272668810379241884724, 4043051267834550151404272668810379241885024⟩, ⟨132453235706504380653275172051686264179336, 132453235706504380653275172051686264179337⟩⟩,
  ⟨⟨4060443010546419336600504153820088173569868, 4060443010546419336600504153820088173570168⟩, ⟨-131306432859722556649334672882040051816564, -131306432859722556649334672882040051816563⟩⟩,
  ⟨⟨4077537443905719450616050373719697624063198, 4077537443905719450616050373719697624063498⟩, ⟨130188910980823867385926898673413092763770, 130188910980823867385926898673413092763771⟩⟩,
  ⟨⟨4094344562222100684830468813065066480323945, 4094344562222100684830468813065066480324245⟩, ⟨-129099444873580562839308846659413320361098, -129099444873580562839308846659413320361097⟩⟩,
  ⟨⟨4110873864173311248751389103425614746315533, 4110873864173311248751389103425614746315833⟩, ⟨128036879932895973674257749766542646124070, 128036879932895973674257749766542646124071⟩⟩,
  ⟨⟨4127134385045091555346396446000533778525289, 4127134385045091555346396446000533778525589⟩, ⟨-127000127000190500317500555626000126833566, -127000127000190500317500555626000126833565⟩⟩,
  ⟨⟨4143134726391532687895843217288231138931916, 4143134726391532687895843217288231138932216⟩, ⟨125988157669742409071505512078060020271917, 125988157669742409071505512078060020271918⟩⟩,
  ⟨⟨4158883083359671856503392728749059408452849, 4158883083359671856503392728749059408453151⟩, ⟨-125000000000000000000000000000000000000000, -124999999999999999999999999999999999999999⟩⟩]

private def cache2 : List SampleBasis := [
  ⟨⟨4174387269895637110654246774791506244330713, 4174387269895637110654246774791506244331063⟩, ⟨124034734589208456190255588158519555863606, 124034734589208456190255588158519555863607⟩⟩,
  ⟨⟨4189654742026425544874420936345831572544539, 4189654742026425544874420936345831572544889⟩, ⟨-123091490979332732734240660125243035583398, -123091490979332732734240660125243035583397⟩⟩,
  ⟨⟨4204692619390966059670071996363722750566774, 4204692619390966059670071996363722750567124⟩, ⟨122169444356305223432144831712446708341499, 122169444356305223432144831712446708341500⟩⟩,
  ⟨⟨4219507705176106699083998860789479671739045, 4219507705176106699083998860789479671739395⟩, ⟨-121267812518166486759453231058061088974918, -121267812518166486759453231058061088974917⟩⟩,
  ⟨⟨4234106504597259382201998068732721823089709, 4234106504597259382201998068732721823090059⟩, ⟨120385853085769200762090764418949159568582, 120385853085769200762090764418949159568583⟩⟩,
  ⟨⟨4248495242049358989123344198127543937238028, 4248495242049358989123344198127543937238378⟩, ⟨-119522860933439363996881717969312498484688, -119522860933439363996881717969312498484687⟩⟩,
  ⟨⟨4262679877041315421329454532513034096759419, 4262679877041315421329454532513034096759769⟩, ⟨118678165819385332825832956425390648332507, 118678165819385332825832956425390648332508⟩⟩,
  ⟨⟨4276666119016055311042186838219581113521323, 4276666119016055311042186838219581113521673⟩, ⟨-117851130197757920733474060350808173214140, -117851130197757920733474060350808173214139⟩⟩,
  ⟨⟨4290459441148391129092108857438542570904593, 4290459441148391129092108857438542570904943⟩, ⟨117041147196130563943447237345749403213622, 117041147196130563943447237345749403213623⟩⟩,
  ⟨⟨4304065093204169753785327792489623731975416, 4304065093204169753785327792489623731975766⟩, ⟨-116247638743819280699046939662833968000373, -116247638743819280699046939662833968000372⟩⟩,
  ⟨⟨4317488113536310440596763903374900983698533, 4317488113536310440596763903374900983698883⟩, ⟨115470053837925152901829756100391491129520, 115470053837925152901829756100391491129521⟩⟩,
  ⟨⟨4330733340286331078843491674804206673388220, 4330733340286331078843491674804206673388570⟩, ⟨-114707866935280882953604789048937254187816, -114707866935280882953604789048937254187815⟩⟩,
  ⟨⟨4343805421853683849167296321408309029458629, 4343805421853683849167296321408309029458979⟩, ⟨113960576459637948836446601395017007284102, 113960576459637948836446601395017007284103⟩⟩,
  ⟨⟨4356708826689591736865964799946020877528098, 4356708826689591736865964799946020877528448⟩, ⟨-113227703414459575061077470858451973899675, -113227703414459575061077470858451973899674⟩⟩,
  ⟨⟨4369447852467021494172945541481410922173380, 4369447852467021494172945541481410922173730⟩, ⟨112508790092602390507486603486186428064258, 112508790092602390507486603486186428064259⟩⟩,
  ⟨⟨4382026634673881612269687819058893911827438, 4382026634673881612269687819058893911827788⟩, ⟨-111803398874989484820458683436563811772031, -111803398874989484820458683436563811772030⟩⟩,
  ⟨⟨4394449154672438765580980947690102818589800, 4394449154672438765580980947690102818590150⟩, ⟨111111111111111111111111111111111111111111, 111111111111111111111111111111111111111112⟩⟩,
  ⟨⟨4406719247264253113283995494495584156451747, 4406719247264253113283995494495584156452097⟩, ⟨-110431526074846544226509855694927639183563, -110431526074846544226509855694927639183562⟩⟩,
  ⟨⟨4418840607796597923475472223291370453029150, 4418840607796597923475472223291370453029500⟩, ⟨109764259989690347975248507285405652892760, 109764259989690347975248507285405652892761⟩⟩,
  ⟨⟨4430816798843313615335062223282058570435411, 4430816798843313615335062223282058570435761⟩, ⟨-109108945117996190633048742707809725928202, -109108945117996190633048742707809725928201⟩⟩,
  ⟨⟨4442651256490316454850293951099314175113641, 4442651256490316454850293951099314175113991⟩, ⟨108465228909328086000026756256032860673491, 108465228909328086000026756256032860673492⟩⟩,
  ⟨⟨4454347296253507732890074634804023603634472, 4454347296253507732890074634804023603634822⟩, ⟨-107832773203438415726935070627792728212366, -107832773203438415726935070627792728212365⟩⟩,
  ⟨⟨4465908118654583718578517269284437310141840, 4465908118654583718578517269284437310142190⟩, ⟨107211253483779483282235351061155827393979, 107211253483779483282235351061155827393980⟩⟩,
  ⟨⟨4477336814478206472313639942339659004048042, 4477336814478206472313639942339659004048392⟩, ⟨-106600358177805217149218866216919688195188, -106600358177805217149218866216919688195187⟩⟩,
  ⟨⟨4488636369732139838317815540669849219404495, 4488636369732139838317815540669849219404845⟩, ⟨105999788000635997880007419973288097943636, 105999788000635997880007419973288097943637⟩⟩,
  ⟨⟨4499809670330265066808481928529415616895917, 4499809670330265066808481928529415616896267⟩, ⟨-105409255338945977733296451481090617790652, -105409255338945977733296451481090617790651⟩⟩,
  ⟨⟨4510859506516850041158840185008498334442186, 4510859506516850041158840185008498334442536⟩, ⟨104828483672191829577211163299255663764244, 104828483672191829577211163299255663764245⟩⟩,
  ⟨⟨4521788577049040309641217074726549254593217, 4521788577049040309641217074726549254593567⟩, ⟨-104257207028537381339074740525275954782538, -104257207028537381339074740525275954782537⟩⟩,
  ⟨⟨4532599493153255937324409561464882915097264, 4532599493153255937324409561464882915097614⟩, ⟨103695169473042526836129366101426485848461, 103695169473042526836129366101426485848462⟩⟩,
  ⟨⟨4543294782270003896238182791230350276971384, 4543294782270003896238182791230350276971734⟩, ⟨-103142124625879340724988097349418227592045, -103142124625879340724988097349418227592044⟩⟩,
  ⟨⟨4553876891600540834609786765114041176762813, 4553876891600540834609786765114041176763163⟩, ⟨102597835208515409545667507367364213676342, 102597835208515409545667507367364213676343⟩⟩,
  ⟨⟨4564348191467836238481405844213408545024823, 4564348191467836238481405844213408545025170⟩, ⟨-102062072615965754091553503112745474665248, -102062072615965754091553503112745474665247⟩⟩]

private def cache3 : List SampleBasis := [
  ⟨⟨4574710978503382822116721621703961713808749, 4574710978503382822116721621703961713809099⟩, ⟨101534616513361904347899086751728087440166, 101534616513361904347899086751728087440167⟩⟩,
  ⟨⟨4584967478670571919627937608344536027349504, 4584967478670571919627937608344536027349854⟩, ⟨-101015254455221074914406337443549862754977, -101015254455221074914406337443549862754976⟩⟩,
  ⟨⟨4595119850134589926852434051810180709116519, 4595119850134589926852434051810180709116869⟩, ⟨100503781525921207548937355656687475270517, 100503781525921207548937355656687475270518⟩⟩,
  ⟨⟨4605170185988091368035982909368728415202035, 4605170185988091368035982909368728415202385⟩, ⟨-100000000000000000000000000000000000000000, -99999999999999999999999999999999999999999⟩⟩,
  ⟨⟨4615120516841259450884198266912989156890718, 4615120516841259450884198266912989156891068⟩, ⟨99503719020998913566527375373857189969752, 99503719020998913566527375373857189969753⟩⟩,
  ⟨⟨4624972813284271081062011976253828808311025, 4624972813284271081062011976253828808311375⟩, ⟨-99014754297667430915327312912447065790235, -99014754297667430915327312912447065790234⟩⟩,
  ⟨⟨4634728988229635770768602315053440820628096, 4634728988229635770768602315053440820628446⟩, ⟨98532927816429315229597282708115285277494, 98532927816429315229597282708115285277495⟩⟩,
  ⟨⟨4644390899141372664305183805939848309031598, 4644390899141372664305183805939848309031948⟩, ⟨-98058067569092015962081232865822730568535, -98058067569092015962081232865822730568534⟩⟩,
  ⟨⟨4653960350157523371101357313591893073810006, 4653960350157523371101357313591893073810356⟩, ⟨97590007294853317935438463624010018959381, 97590007294853317935438463624010018959382⟩⟩,
  ⟨⟨4663439094112067143561701260487234338435312, 4663439094112067143561701260487234338435662⟩, ⟨-97128586235726418073560089284882546968857, -97128586235726418073560089284882546968856⟩⟩,
  ⟨⟨4672828834461906173304398817023277001562978, 4672828834461906173304398817023277001563328⟩, ⟨96673648904566359530267284510532685685065, 96673648904566359530267284510532685685066⟩⟩,
  ⟨⟨4682131227124219693020199953683930250093303, 4682131227124219693020199953683930250093653⟩, ⟨-96225044864937627418191463416992909274601, -96225044864937627418191463416992909274600⟩⟩,
  ⟨⟨4691347882229143700377316452209201651060178, 4691347882229143700377316452209201651060528⟩, ⟨95782628522115139263832605711449978699906, 95782628522115139263832605711449978699907⟩⟩,
  ⟨⟨4700480365792416228079935032649493507422638, 4700480365792416228079935032649493507422988⟩, ⟨-95346258924559231544677592152721599861389, -95346258924559231544677592152721599861388⟩⟩,
  ⟨⟨4709530201312334135763340907953972868547395, 4709530201312334135763340907953972868547745⟩, ⟨94915799575249899535147789746843851141871, 94915799575249899535147789746843851141872⟩⟩,
  ⟨⟨4718498871295094542774281229275886001938916, 4718498871295094542774281229275886001939266⟩, ⟨-94491118252306806803629134058545015203938, -94491118252306806803629134058545015203937⟩⟩,
  ⟨⟨4727387818712340568582131493616021672029164, 4727387818712340568582131493616021672029514⟩, ⟨94072086838359729274328512521498355946612, 94072086838359729274328512521498355946613⟩⟩,
  ⟨⟨4736198448394495460821504790268555809960199, 4736198448394495460821504790268555809960549⟩, ⟨-93658581158169396586065999698207987949845, -93658581158169396586065999698207987949844⟩⟩,
  ⟨⟨4744932128363250065407512165036383757967812, 4744932128363250065407512165036383757968162⟩, ⟨93250480824031376563601388453515519174697, 93250480824031376563601388453515519174698⟩⟩,
  ⟨⟨4753590191106364646017736275278264741645343, 4753590191106364646017736275278264741645693⟩, ⟨-92847669088525931573288111923109130280951, -92847669088525931573288111923109130280950⟩⟩,
  ⟨⟨4762173934797756118843977915410370014100077, 4762173934797756118843977915410370014100427⟩, ⟨92450032704204853669723622242833229391058, 92450032704204853669723622242833229391059⟩⟩,
  ⟨⟨4770684624465664760033282495177874192138673, 4770684624465664760033282495177874192139023⟩, ⟨-92057461789832336643148248938452637298532, -92057461789832336643148248938452637298531⟩⟩,
  ⟨⟨4779123493111529385354887361316306265225117, 4779123493111529385354887361316306265225467⟩, ⟨91669849702821129508421466280444553552984, 91669849702821129508421466280444553552985⟩⟩,
  ⟨⟨4787491742782045994247700934523243048399420, 4787491742782045994247700934523243048399770⟩, ⟨-91287092917527685576161630466800355658791, -91287092917527685576161630466800355658790⟩⟩,
  ⟨⟨4795790545596741088123887155930258599643241, 4795790545596741088123887155930258599643591⟩, ⟨90909090909090909090909090909090909090909, 90909090909090909090909090909090909090910⟩⟩,
  ⟨⟨4804021044733256558168621224883791314391008, 4804021044733256558168621224883791314391358⟩, ⟨-90535746042518530936155031502822270990593, -90535746042518530936155031502822270990592⟩⟩,
  ⟨⟨4812184355372417495262008609959933293023728, 4812184355372417495262008609959933293024078⟩, ⟨90166963466743228959769106525284007467181, 90166963466743228959769106525284007467182⟩⟩,
  ⟨⟨4820281565605036864763628567458710346600764, 4820281565605036864763628567458710346601114⟩, ⟨-89802651013387450356765666111589508394781, -89802651013387450356765666111589508394780⟩⟩,
  ⟨⟨4828313737302301123802277999678562918576637, 4828313737302301123802277999678562918576987⟩, ⟨89442719099991587856366946749251049417624, 89442719099991587856366946749251049417625⟩⟩,
  ⟨⟨4836281906951477997313075338746407707007391, 4836281906951477997313075338746407707007741⟩, ⟨-89087080637474794894851160293251173851334, -89087080637474794894851160293251173851333⟩⟩,
  ⟨⟨4844187086458591273047440807716292394873736, 4844187086458591273047440807716292394874086⟩, ⟨88735650941611377030314989698762341375947, 88735650941611377030314989698762341375948⟩⟩,
  ⟨⟨4852030263919617165920624850207235976528324, 4852030263919617165920624850207235976528676⟩, ⟨-88388347648318440550105545263106129910605, -88388347648318440550105545263106129910604⟩⟩]

private def cache4 : List SampleBasis := [
  ⟨⟨4859812404361672114868087750268372740206445, 4859812404361672114868087750268372740206845⟩, ⟨88045090632562381564222294325462890560331, 88045090632562381564222294325462890560332⟩⟩,
  ⟨⟨4867534450455582420071478896249682812406188, 4867534450455582420071478896249682812406588⟩, ⟨-87705801930702921472003771197442652236616, -87705801930702921472003771197442652236615⟩⟩,
  ⟨⟨4875197323201151544149424011169525893107727, 4875197323201151544149424011169525893108127⟩, ⟨87370405666103794191171254108337283450756, 87370405666103794191171254108337283450757⟩⟩,
  ⟨⟨4882801922586370854291653057804008140620014, 4882801922586370854291653057804008140620414⟩, ⟨-87038827977848919088645628306347413912429, -87038827977848919088645628306347413912428⟩⟩,
  ⟨⟨4890349128221753765114380175331033266874282, 4890349128221753765114380175331033266874682⟩, ⟨86710996952411999168076565705397537598368, 86710996952411999168076565705397537598369⟩⟩,
  ⟨⟨4897839799950911369087304117821899318642249, 4897839799950911369087304117821899318642649⟩, ⟨-86386842558136010996685150089215326769404, -86386842558136010996685150089215326769403⟩⟩,
  ⟨⟨4905274778438429448786495043993764753467890, 4905274778438429448786495043993764753468290⟩, ⟨86066296582387041892872564439608880240731, 86066296582387041892872564439608880240732⟩⟩,
  ⟨⟨4912654885736052008501230982247656239814520, 4912654885736052008501230982247656239814920⟩, ⟨-85749292571254418689325777610964457007668, -85749292571254418689325777610964457007667⟩⟩,
  ⟨⟨4919980925828124915315190127979865390562952, 4919980925828124915315190127979865390563352⟩, ⟨85435765771676095686876629738895044443965, 85435765771676095686876629738895044443966⟩⟩,
  ⟨⟨4927253685157204691619230190190898391165184, 4927253685157204691619230190190898391165584⟩, ⟨-85125653075874859325858741782352648389077, -85125653075874859325858741782352648389076⟩⟩,
  ⟨⟨4934473933130691757188784918875543782442410, 4934473933130691757188784918875543782442810⟩, ⟨84818892967997093298339451448622226087108, 84818892967997093298339451448622226087109⟩⟩,
  ⟨⟨4941642422609304298540576319585720505313503, 4941642422609304298540576319585720505313903⟩, ⟨-84515425472851657750961832736594529263079, -84515425472851657750961832736594529263078⟩⟩,
  ⟨⟨4948759890378168278216195906694699413543354, 4948759890378168278216195906694699413543754⟩, ⟨84215192106651895281368209932001265800812, 84215192106651895281368209932001265800813⟩⟩,
  ⟨⟨4955827057601260730746686653971210664834894, 4955827057601260730746686653971210664835294⟩, ⟨-83918135829668908127127614175891321907637, -83918135829668908127127614175891321907636⟩⟩,
  ⟨⟨4962844630259907280115431019530447904626790, 4962844630259907280115431019530447904627190⟩, ⟨83624201000709077070838047246123193104832, 83624201000709077070838047246123193104833⟩⟩,
  ⟨⟨4969813299576000620459418959677757681596798, 4969813299576000620459418959677757681597198⟩, ⟨-83333333333333333333333333333333333333334, -83333333333333333333333333333333333333333⟩⟩,
  ⟨⟨4976733742420574401784031365588099245019930, 4976733742420574401784031365588099245020330⟩, ⟨83045479853739968828470627795714538292588, 83045479853739968828470627795714538292589⟩⟩,
  ⟨⟨4983606621708336438509340978896719138980068, 4983606621708336438509340978896719138980468⟩, ⟨-82760588860236794988238625115122299303467, -82760588860236794988238625115122299303466⟩⟩,
  ⟨⟨4990432586778736301605950723808885163921476, 4990432586778736301605950723808885163921876⟩, ⟨82478609884232252072735540071708207949657, 82478609884232252072735540071708207949658⟩⟩,
  ⟨⟨4997212273764115063202559913947800300050891, 4997212273764115063202559913947800300051291⟩, ⟨-82199493652678644445941678989217122460608, -82199493652678644445941678989217122460607⟩⟩,
  ⟨⟨5003946305945459140992428275104120487855900, 5003946305945459140992428275104120487856300⟩, ⟨81923192051904046657032585614919155275752, 81923192051904046657032585614919155275753⟩⟩,
  ⟨⟨5010635294096255750013996024833077551774008, 5010635294096255750013996024833077551774408⟩, ⟨-81649658092772603273242802490196379732199, -81649658092772603273242802490196379732198⟩⟩,
  ⟨⟨5017279836814924328796236299484476290257550, 5017279836814924328796236299484476290257950⟩, ⟨81378845877115944316636844732727492546349, 81378845877115944316636844732727492546350⟩⟩,
  ⟨⟨5023880520846276388260723796262383241463695, 5023880520846276388260723796262383241464095⟩, ⟨-81110710565381269082239373440187424016259, -81110710565381269082239373440187424016258⟩⟩,
  ⟨⟨5030437921392435463040025091718177944882997, 5030437921392435463040025091718177944883397⟩, ⟨80845208345444324506302154038707392649945, 80845208345444324506302154038707392649946⟩⟩,
  ⟨⟨5036952602413629158584528442866485597534104, 5036952602413629158584528442866485597534504⟩, ⟨-80582296402538029845021051658762829219844, -80582296402538029845021051658762829219843⟩⟩,
  ⟨⟨5043425116919246620529923657768544849975354, 5043425116919246620529923657768544849975754⟩, ⟨80321932890249886289264326882465846733277, 80321932890249886289264326882465846733278⟩⟩,
  ⟨⟨5049856007249537046283196921404197445603573, 5049856007249537046283196921404197445603973⟩, ⟨-80064076902543566741626834883843518731705, -80064076902543566741626834883843518731704⟩⟩,
  ⟨⟨5056245805348308057424445236403475248742056, 5056245805348308057424445236403475248742456⟩, ⟨79808688446762215213346272711801693382303, 79808688446762215213346272711801693382304⟩⟩,
  ⟨⟨5062595033026966803590177662939587490248855, 5062595033026966803590177662939587490249255⟩, ⟨-79555728417573004529763029453250957152881, -79555728417573004529763029453250957152880⟩⟩,
  ⟨⟨5068904202220231525539714375951583475007279, 5068904202220231525539714375951583475007679⟩, ⟨79305158571814412146091986380711398111497, 79305158571814412146091986380711398111498⟩⟩,
  ⟨⟨5075173815233826921686919940517070479902913, 5075173815233826921686919940517070479903313⟩, ⟨-79056941504209483299972338610817963342989, -79056941504209483299972338610817963342988⟩⟩]

private def cache5 : List SampleBasis := [
  ⟨⟨5081404364984462995912105575253375848079278, 5081404364984462995912105575253375848079678⟩, ⟨78811040623910064473253246870121054607077, 78811040623910064473253246870121054607078⟩⟩,
  ⟨⟨5087596335232384074998213069148279386665275, 5087596335232384074998213069148279386665675⟩, ⟨-78567420131838613822316040233872115476093, -78567420131838613822316040233872115476092⟩⟩,
  ⟨⟨5093750200806762334064932366120749876631699, 5093750200806762334064932366120749876632099⟩, ⟨78326044998795734120926085949576026671057, 78326044998795734120926085949576026671058⟩⟩,
  ⟨⟨5099866427824198422701227615953760724527222, 5099866427824198422701227615953760724527622⟩, ⟨-78086880944303032762051435056363576396591, -78086880944303032762051435056363576396590⟩⟩,
  ⟨⟨5105945473900580610057948148113842643994611, 5105945473900580610057948148113842643995011⟩, ⟨77849894416152297091617566531151154057377, 77849894416152297091617566531151154057378⟩⟩,
  ⟨⟨5111987788356543232892704344749547021104625, 5111987788356543232892704344749547021105025⟩, ⟨-77615052570633286112315224380597493134419, -77615052570633286112315224380597493134418⟩⟩,
  ⟨⟨5117993812416755107259750776744779365797132, 5117993812416755107259750776744779365797532⟩, ⟨77382323253413685442184495835963119458831, 77382323253413685442184495835963119458832⟩⟩,
  ⟨⟨5123963979403258924752294344740235138510886, 5123963979403258924752294344740235138511286⟩, ⟨-77151674981045955130547231381999960210777, -77151674981045955130547231381999960210776⟩⟩,
  ⟨⟨5129898714923073472106974883130637209610349, 5129898714923073472106974883130637209610749⟩, ⟨76923076923076923076923076923076923076923, 76923076923076923076923076923076923076924⟩⟩,
  ⟨⟨5135798437050261764267526072557490743189116, 5135798437050261764267526072557490743189516⟩, ⟨-76696498884737043700976135969755110782684, -76696498884737043700976135969755110782683⟩⟩,
  ⟨⟨5141663556502659842799517905732904946532170, 5141663556502659842799517905732904946532570⟩, ⟨76471911290187255302403192699291502791877, 76471911290187255302403192699291502791878⟩⟩,
  ⟨⟨5147494476813453042307306756262200171709947, 5147494476813453042307306756262200171710347⟩, ⟨-76249285166302333166791976716697693347988, -76249285166302333166791976716697693347987⟩⟩,
  ⟨⟨5153291594497778946933500388440991469185663, 5153291594497778946933500388440991469186063⟩, ⟨76028592126970551676083741000746203353174, 76028592126970551676083741000746203353175⟩⟩,
  ⟨⟨5159055299214529027995749390742613878217315, 5159055299214529027995749390742613878217715⟩, ⟨-75809804357890340062855216854726090426933, -75809804357890340062855216854726090426932⟩⟩,
  ⟨⟨5164785973923514054306871409895555008688098, 5164785973923514054306871409895555008688498⟩, ⟨75592894601845445442903307246836012163150, 75592894601845445442903307246836012163151⟩⟩,
  ⟨⟨5170483995038151781730872063797835572123517, 5170483995038151781730872063797835572123917⟩, ⟨-75377836144440905661703016742515606452889, -75377836144440905661703016742515606452888⟩⟩,
  ⟨⟨5176149732573829142011295610642223328710648, 5176149732573829142011295610642223328711048⟩, ⟨75164602800282885452237462226686233248274, 75164602800282885452237462226686233248275⟩⟩,
  ⟨⟨5181783550292085147735047662128025787479970, 5181783550292085147735047662128025787480370⟩, ⟨-74953168899586144452187844227575654320891, -74953168899586144452187844227575654320890⟩⟩,
  ⟨⟨5187385805840754996177804430021402175602742, 5187385805840754996177804430021402175603142⟩, ⟨74743509275193586676127828797688866245706, 74743509275193586676127828797688866245707⟩⟩,
  ⟨⟨5192956850890210376225714049987592184971392, 5192956850890210376225714049987592184971792⟩, ⟨-74535599249992989880305788957709207848021, -74535599249992989880305788957709207848020⟩⟩,
  ⟨⟨5198497031265825746839087038633008927240143, 5198497031265825746839087038633008927240543⟩, ⟨74329414624716631586536383768897260739618, 74329414624716631586536383768897260739619⟩⟩,
  ⟨⟨5204006687076795350576072306466674902517661, 5204006687076795350576072306466674902518061⟩, ⟨-74124931666110117942584096766459038310195, -74124931666110117942584096766459038310194⟩⟩,
  ⟨⟨5209486152841420940146634340348140450962981, 5209486152841420940146634340348140450963381⟩, ⟨73922127095457283592491119220662630215439, 73922127095457283592491119220662630215440⟩⟩,
  ⟨⟨5214935757608985619058449196184725822668692, 5214935757608985619058449196184725822669092⟩, ⟨-73720978077448566728962568767673577230389, -73720978077448566728962568767673577230388⟩⟩,
  ⟨⟨5220355825078324818968855004257634803425485, 5220355825078324818968855004257634803425885⟩, ⟨73521462209380774837999661470580476502668, 73521462209380774837999661470580476502669⟩⟩,
  ⟨⟨5225746673713201246741641682923059483172739, 5225746673713201246741641682923059483173139⟩, ⟨-73323557510676644584723642752309635672582, -73323557510676644584723642752309635672581⟩⟩,
  ⟨⟨5231108616854586624311478195838255835409719, 5231108616854586624311478195838255835410119⟩, ⟨73127242412713065019102486124857117407432, 73127242412713065019102486124857117407433⟩⟩,
  ⟨⟨5236441962829949205655414912688526845046859, 5236441962829949205655414912688526845047259⟩, ⟨-72932495748947277924849696266860095324050, -72932495748947277924849696266860095324049⟩⟩,
  ⟨⟨5241747015059642379291088454210756843579367, 5241747015059642379291088454210756843579767⟩, ⟨72739296745330793755365828471873150618800, 72739296745330793755365828471873150618801⟩⟩,
  ⟨⟨5247024072160486144027018886572217744838288, 5247024072160486144027018886572217744838688⟩, ⟨-72547625011001167199767960804916712774728, -72547625011001167199767960804916712774727⟩⟩,
  ⟨⟨5252273428046629872849949952202367146608249, 5252273428046629872849949952202367146608649⟩, ⟨72357460529242163947143877318080921493294, 72357460529242163947143877318080921493295⟩⟩,
  ⟨⟨5257495372027781547898637965671585113100298, 5257495372027781547898637965671585113100695⟩, ⟨-72168783648703220563643597562744681955951, -72168783648703220563643597562744681955950⟩⟩]

private def cache6 : List SampleBasis := [
  ⟨⟨5262690188904885551854931053383058764189876, 5262690188904885551854931053383058764190276⟩, ⟨71981575074869453411567601248852613623406, 71981575074869453411567601248852613623407⟩⟩,
  ⟨⟨5267858159063328131533953743162138281884224, 5267858159063328131533953743162138281884624⟩, ⟨-71795815861773811023029582105738627351518, -71795815861773811023029582105738627351517⟩⟩,
  ⟨⟨5272999558563746802049492011714031948978171, 5272999558563746802049492011714031948978571⟩, ⟨71611487403943288050686792518391671900718, 71611487403943288050686792518391671900719⟩⟩,
  ⟨⟨5278114659230517229045169729802712595424979, 5278114659230517229045169729802712595425379⟩, ⟨-71428571428571428571428571428571428571429, -71428571428571428571428571428571428571428⟩⟩,
  ⟨⟨5283203728737988506779797329162830975008452, 5283203728737988506779797329162830975008852⟩, ⟨71247049987909642794515032418309876693215, 71247049987909642794515032418309876693216⟩⟩,
  ⟨⟨5288267030694535236269666173268357277191994, 5288267030694535236269666173268357277192394⟩, ⟨-71066905451870144766145910811279792130125, -71066905451870144766145910811279792130124⟩⟩,
  ⟨⟨5293304824724492395410121291868537201890912, 5293304824724492395410121291868537201891312⟩, ⟨70888120500833590076543536135061942100194, 70888120500833590076543536135061942100195⟩⟩,
  ⟨⟨5298317366548036677453215030826904983277510, 5298317366548036677453215030826904983277910⟩, ⟨-70710678118654752440084436210484903928484, -70710678118654752440084436210484903928483⟩⟩,
  ⟨⟨5303304908059075751065317233286248455214231, 5303304908059075751065317233286248455214631⟩, ⟨70534561585859826880376211655266556846329, 70534561585859826880376211655266556846330⟩⟩,
  ⟨⟨5308267697401204760301430388371165724966193, 5308267697401204760301430388371165724966593⟩, ⟨-70359754473029185628568957859544963763317, -70359754473029185628568957859544963763316⟩⟩,
  ⟨⟨5313205979041787332288624775805091335131407, 5313205979041787332288624775805091335131807⟩, ⟨70186240634359641225899948672968176948540, 70186240634359641225899948672968176948541⟩⟩,
  ⟨⟨5318119993844216390479244097712005376386500, 5318119993844216390479244097712005376386900⟩, ⟨-70014004201400490176464704033012404693786, -70014004201400490176464704033012404693785⟩⟩,
  ⟨⟨5323009979138408178467522706263595227901819, 5323009979138408178467522706263595227902219⟩, ⟨69843029576957820265559030395286546506326, 69843029576957820265559030395286546506327⟩⟩,
  ⟨⟨5327876168789581080185834436511617388703571, 5327876168789581080185834436511617388703971⟩, ⟨-69673301429161765762156794376078971356573, -69673301429161765762156794376078971356572⟩⟩,
  ⟨⟨5332718793265369073597243305655247527737168, 5332718793265369073597243305655247527737568⟩, ⟨69504804685691587559383160350183969855024, 69504804685691587559383160350183969855025⟩⟩,
  ⟨⟨5337538079701317973722415927398024877107073, 5337538079701317973722415927398024877107473⟩, ⟨-69337524528153640252292716682124922043295, -69337524528153640252292716682124922043294⟩⟩,
  ⟨⟨5342334251964811004070971009852982837058891, 5342334251964811004070971009852982837059291⟩, ⟨69171446386607465566928849247500444023461, 69171446386607465566928849247500444023462⟩⟩,
  ⟨⟨5347107530717468680518589435050069641885481, 5347107530717468680518589435050069641885881⟩, ⟨-69006555934235421779612686462713198681620, -69006555934235421779612686462713198681619⟩⟩,
  ⟨⟨5351858133476066495741956265454280118040964, 5351858133476066495741956265454280118041364⟩, ⟨68842839082151422124780842869370973797055, 68842839082151422124780842869370973797056⟩⟩,
  ⟨⟨5356586274672012452978933381945410906510787, 5356586274672012452978933381945410906511187⟩, ⟨-68680281974344511991483985769122950884695, -68680281974344511991483985769122950884694⟩⟩,
  ⟨⟨5361292165709425112724699769435559801406876, 5361292165709425112724699769435559801407276⟩, ⟨68518870982753165245693660687906555257190, 68518870982753165245693660687906555257191⟩⟩,
  ⟨⟨5365976015021851482721630938481453569638453, 5365976015021851482721630938481453569638853⟩, ⟨-68358592702466324566279225411418133438071, -68358592702466324566279225411418133438070⟩⟩,
  ⟨⟨5370638028127662798073601846572034675084540, 5370638028127662798073601846572034675084940⟩, ⟨68199433947047349511732516497556879397578, 68199433947047349511732516497556879397579⟩⟩,
  ⟨⟨5375278407684165002437432075142106818168778, 5375278407684165002437432075142106818169178⟩, ⟨-68041381743977169394369002075163649776832, -68041381743977169394369002075163649776831⟩⟩,
  ⟨⟨5379897353540459551034517067985536940086827, 5379897353540459551034517067985536940087227⟩, ⟨67884423330213066168550113319585502543832, 67884423330213066168550113319585502543833⟩⟩,
  ⟨⟨5384495062789089009794548573667378219135653, 5384495062789089009794548573667378219136053⟩, ⟨-67728546147859635667621668650721727096422, -67728546147859635667621668650721727096421⟩⟩,
  ⟨⟨5389071729816500820487354094361068275552049, 5389071729816500820487354094361068275552449⟩, ⟨67573737839948593867965036663862272932515, 67573737839948593867965036663862272932516⟩⟩,
  ⟨⟨5393627546352361537497167154107670075498113, 5393627546352361537497167154107670075498513⟩, ⟨-67419986246324208624649067643642846008909, -67419986246324208624649067643642846008908⟩⟩,
  ⟨⟨5398162701517752816303022059438445140393276, 5398162701517752816303022059438445140393676⟩, ⟨67267279399631246708651620877517631907008, 67267279399631246708651620877517631907009⟩⟩,
  ⟨⟨5402677381872279445180573029412149436622870, 5402677381872279445180573029412149436623270⟩, ⟨-67115605521402431168161333541098879010066, -67115605521402431168161333541098879010065⟩⟩,
  ⟨⟨5407171771460118758636105209723140026698431, 5407171771460118758636105209723140026698831⟩, ⟨66964953018242505214898163737643968172473, 66964953018242505214898163737643968172474⟩⟩,
  ⟨⟨5411646051855039852191513350734062570014391, 5411646051855039852191513350734062570014791⟩, ⟨-66815310478106096171138370219938380388501, -66815310478106096171138370219938380388500⟩⟩]

private def cache7 : List SampleBasis := [
  ⟨⟨5416100402204420131992009140297426688345991, 5416100402204420131992009140297426688346391⟩, ⟨66666666666666666666666666666666666666666, 66666666666666666666666666666666666666667⟩⟩,
  ⟨⟨5420534999272285877999363615074198240104639, 5420534999272285877999363615074198240105039⟩, ⟨-66519010523773930402119161783625467279673, -66519010523773930402119161783625467279672⟩⟩,
  ⟨⟨5424950017481402675013381576833497045154704, 5424950017481402675013381576833497045155104⟩, ⟨66372331159997196543865633071923939513060, 66372331159997196543865633071923939513061⟩⟩,
  ⟨⟨5429345628954440770238736911726732378035674, 5429345628954440770238736911726732378036074⟩, ⟨-66226617853252190326637586025843132089669, -66226617853252190326637586025843132089668⟩⟩,
  ⟨⟨5433722003554239648441235603932608317238274, 5433722003554239648441235603932608317238674⟩, ⟨66081860045508977847999397595375830618885, 66081860045508977847999397595375830618886⟩⟩,
  ⟨⟨5438079308923195374824744286494560326043287, 5438079308923195374824744286494560326043687⟩, ⟨-65938047339578700471798482054626709169997, -65938047339578700471798482054626709169996⟩⟩,
  ⟨⟨5442417710521793540562541558330834734106088, 5442417710521793540562541558330834734106488⟩, ⟨65795169495976898838392832060777684145378, 65795169495976898838392832060777684145379⟩⟩,
  ⟨⟨5446737371666309955434968396736441309720818, 5446737371666309955434968396736441309721218⟩, ⟨-65653216429861278324667336441020025908282, -65653216429861278324667336441020025908281⟩⟩,
  ⟨⟨5451038453565700565302224874668887478588783, 5451038453565700565302224874668887478589183⟩, ⟨65512178208041837018265874251504204237462, 65512178208041837018265874251504204237463⟩⟩,
  ⟨⟨5455321115357701428261210036868546582175552, 5455321115357701428261210036868546582175952⟩, ⟨-65372045046061343974720821910548487045690, -65372045046061343974720821910548487045689⟩⟩,
  ⟨⟨5459585514144158961421710002998361348421455, 5459585514144158961421710002998361348421855⟩, ⟨65232807305344219815122051027966164726354, 65232807305344219815122051027966164726355⟩⟩,
  ⟨⟨5463831805025610069450514616636050760214148, 5463831805025610069450514616636050760214548⟩, ⟨-65094455490411933692963449336706546381886, -65094455490411933692963449336706546381885⟩⟩,
  ⟨⟨5468060141135131185568190778403936626820838, 5468060141135131185568190778403936626821238⟩, ⟨64956980246163090404849509356253787097725, 64956980246163090404849509356253787097726⟩⟩,
  ⟨⟨5472270673671474694772119482774482833300592, 5472270673671474694772119482774482833300992⟩, ⟨-64820372355216439029742775365919274125548, -64820372355216439029742775365919274125547⟩⟩,
  ⟨⟨5476463551931510666963163594261909096437608, 5476463551931510666963163594261909096438008⟩, ⟨64684622735315090040380095746142897493032, 64684622735315090040380095746142897493033⟩⟩,
  ⟨⟨5480638923341991303664933055981419616474895, 5480638923341991303664933055981419616475295⟩, ⟨-64549722436790281419654423329706660180549, -64549722436790281419654423329706660180548⟩⟩,
  ⟨⟨5484796933490654995466411318710815735017060, 5484796933490654995466411318710815735017460⟩, ⟨64415662640083086011877434718560085904366, 64415662640083086011877434718560085904367⟩⟩,
  ⟨⟨5488937726156686397541119277388435167718716, 5488937726156686397541119277388435167719116⟩, ⟨-64282434653322502218258578373168094480440, -64282434653322502218258578373168094480439⟩⟩,
  ⟨⟨5493061443340548456976226184612628523237255, 5493061443340548456976226184612628523237655⟩, ⟨64150029909958418278794308944661939516400, 64150029909958418278794308944661939516401⟩⟩,
  ⟨⟨5497168225293201867585853346341967882466483, 5497168225293201867585853346341967882466883⟩, ⟨-64018439966447986837128874883271323062036, -64018439966447986837128874883271323062035⟩⟩,
  ⟨⟨5501258210544726984811464820112547098799573, 5501258210544726984811464820112547098799973⟩, ⟨63887656499993991325976390535179321012589, 63887656499993991325976390535179321012590⟩⟩,
  ⟨⟨5505331535932362804679240731418109861099203, 5505331535932362804679240731418109861099603⟩, ⟨-63757671306333829000750636078307609389801, -63757671306333829000750636078307609389800⟩⟩,
  ⟨⟨5509388336627977196062514873453172142042448, 5509388336627977196062514873453172142042848⟩, ⟨63628476297577777247847720603757195748753, 63628476297577777247847720603757195748754⟩⟩,
  ⟨⟨5513428746164982174180860688916886914676239, 5513428746164982174180860688916886914676639⟩, ⟨-63500063500095250158750277813000063416783, -63500063500095250158750277813000063416782⟩⟩,
  ⟨⟨5517452896464707614870717460213896157676602, 5517452896464707614870717460213896157677002⟩, ⟨63372425052447791346539334497760406670450, 63372425052447791346539334497760406670451⟩⟩,
  ⟨⟨5521460917862246433219510121136739486652112, 5521460917862246433219510121136739486652512⟩, ⟨-63245553203367586639977870888654370674392, -63245553203367586639977870888654370674391⟩⟩,
  ⟨⟨5525452939131783886218585239008253241279149, 5525452939131783886218585239008253241279549⟩, ⟨63119440309780316672337832876683604855978, 63119440309780316672337832876683604855979⟩⟩,
  ⟨⟨5529429087511423306730307460204584275082866, 5529429087511423306730307460204584275083266⟩, ⟨-62994078834871204535752756039030010135959, -62994078834871204535752756039030010135958⟩⟩,
  ⟨⟨5533389488727520234868696409775325418263887, 5533389488727520234868696409775325418264287⟩, ⟨62869461346193147643262758223480470105113, 62869461346193147643262758223480470105114⟩⟩,
  ⟨⟨5537334267018536582464672929174468962949211, 5537334267018536582464672929174468962949611⟩, ⟨-62745580513815855774138428134824492591960, -62745580513815855774138428134824492591959⟩⟩,
  ⟨⟨5541263545158426146245539188021839879761096, 5541263545158426146245539188021839879761496⟩, ⟨62622429108514949015961745792080838594381, 62622429108514949015961745792080838594382⟩⟩,
  ⟨⟨5545177444479562475337856971665412544603799, 5545177444479562475337856971665412544604201⟩, ⟨-62500000000000000000000000000000000000000, -62499999999999999999999999999999999999999⟩⟩]

private def cache8 : List SampleBasis := [
  ⟨⟨5549076084895219798351794314761255451614519, 5549076084895219798351794314761255451614969⟩, ⟨62378286155180534493662858979332615595710, 62378286155180534493662858979332615595711⟩⟩,
  ⟨⟨5552959584921617424285319871726549308281920, 5552959584921617424285319871726549308282370⟩, ⟨-62257280636469033102723455556334634300968, -62257280636469033102723455556334634300967⟩⟩,
  ⟨⟨5556828061699537749473448414474626893536955, 5556828061699537749473448414474626893537405⟩, ⟨62136976600120004582432398713651415649043, 62136976600120004582432398713651415649044⟩⟩,
  ⟨⟨5560681631015527729488711017707859380481663, 5560681631015527729488711017707859380482113⟩, ⟨-62017367294604228095127794079259777931804, -62017367294604228095127794079259777931803⟩⟩,
  ⟨⟨5564520407322693409973762506206963014789286, 5564520407322693409973762506206963014789736⟩, ⟨61898446059017287715525407948739420187300, 61898446059017287715525407948739420187301⟩⟩,
  ⟨⟨5568344503761096853566656132627702461183202, 5568344503761096853566656132627702461183652⟩, ⟨-61780206321521547605314772171719245381391, -61780206321521547605314772171719245381390⟩⟩,
  ⟨⟨5572154032177764551085926264205072090385276, 5572154032177764551085926264205072090385726⟩, ⟨61662641597820740586474080506731687774140, 61662641597820740586474080506731687774141⟩⟩,
  ⟨⟨5575949103146316163708885179262184708695489, 5575949103146316163708885179262184708695939⟩, ⟨-61545745489666366367120330062621517791699, -61545745489666366367120330062621517791698⟩⟩,
  ⟨⟨5579729825986222208745228472255245409885369, 5579729825986222208745228472255245409885819⟩, ⟨61429511683395118442841569471637106241541, 61429511683395118442841569471637106241542⟩⟩,
  ⟨⟨5583496308781699074531612296789209834949757, 5583496308781699074531612296789209834950207⟩, ⟨-61313933948496580737314916871038487204838, -61313933948496580737314916871038487204837⟩⟩,
  ⟨⟨5587248658400249529713060777592374924051945, 5587248658400249529713060777592374924052395⟩, ⟨61199006136210456384534010021462484929033, 61199006136210456384534010021462484929034⟩⟩,
  ⟨⟨5590986980510856678504536239280075886717724, 5590986980510856678504536239280075886718174⟩, ⟨-61084722178152611716072415856223354170750, -61084722178152611716072415856223354170749⟩⟩,
  ⟨⟨5594711379601839106219953180495237117870840, 5594711379601839106219953180495237117871290⟩, ⟨60971076084969238524441313112983214164915, 60971076084969238524441313112983214164916⟩⟩,
  ⟨⟨5598421958998374758203727165451941321543365, 5598421958998374758203727165451941321543815⟩, ⟨-60858061945018457050774420311200237105861, -60858061945018457050774420311200237105860⟩⟩,
  ⟨⟨5602118820879700900096870073205862038905325, 5602118820879700900096870073205862038905775⟩, ⟨60745673923078700913912109329071764619268, 60745673923078700913912109329071764619269⟩⟩,
  ⟨⟨5605802066295997317918463103705832807889995, 5605802066295997317918463103705832807890445⟩, ⟨-60633906259083243379726615529030544487459, -60633906259083243379726615529030544487458⟩⟩,
  ⟨⟨5609471795184959732554085421931024039089634, 5609471795184959732554085421931024039090084⟩, ⟨60522753266880241984679217262330477702704, 60522753266880241984679217262330477702705⟩⟩,
  ⟨⟨5613128106388070224732422249438041958638427, 5613128106388070224732422249438041958638877⟩, ⟨-60412209333017695595791887610859660152862, -60412209333017695595791887610859660152861⟩⟩,
  ⟨⟨5616771097666571293263462244417504578872702, 5616771097666571293263462244417504578873152⟩, ⟨60302268915552724529362413394012485162310, 60302268915552724529362413394012485162311⟩⟩,
  ⟨⟨5620400865717150001036462311649074959240659, 5620400865717150001036462311649074959241109⟩, ⟨-60192926542884600381045382209474579784292, -60192926542884600381045382209474579784291⟩⟩,
  ⟨⟨5624017506187338499869397549524610839162811, 5624017506187338499869397549524610839163261⟩, ⟨60084176812610967757863591282837496563426, 60084176812610967757863591282837496563427⟩⟩,
  ⟨⟨5627621113690637066606017040333720350517885, 5627621113690637066606017040333720350518335⟩, ⟨-59976014390406715165145526199339527874694, -59976014390406715165145526199339527874693⟩⟩,
  ⟨⟨5631211781821365628719654798387408619744712, 5631211781821365628719654798387408619745162⟩, ⟨59868434008924966904510444074393005596520, 59868434008924966904510444074393005596521⟩⟩,
  ⟨⟨5634789603169249607957808441043897073388978, 5634789603169249607957808441043897073389428⟩, ⟨-59761430466719681998440858984656249242344, -59761430466719681998440858984656249242343⟩⟩,
  ⟨⟨5638354669333745765106638324693171940819678, 5638354669333745765106638324693171940820128⟩, ⟨59654998627189359887707101624612358571532, 59654998627189359887707101624612358571533⟩⟩,
  ⟨⟨5641907070938113587633428028152875981618829, 5641907070938113587633428028152875981619279⟩, ⟨-59549133417541365964394804154924363749186, -59549133417541365964394804154924363749185⟩⟩,
  ⟨⟨5645446897643237624645987146795140204800224, 5645446897643237624645987146795140204800674⟩, ⟨59443829827776402919451556683007778900671, 59443829827776402919451556683007778900672⟩⟩,
  ⟨⟨5648974238161206040163918775429387232910369, 5648974238161206040163918775429387232910819⟩, ⟨-59339082909692666412916478212695324166254, -59339082909692666412916478212695324166253⟩⟩,
  ⟨⟨5652489180268650526005032002036566881410260, 5652489180268650526005032002036566881410710⟩, ⟨59234887775909235730234699682533719259117, 59234887775909235730234699682533719259118⟩⟩,
  ⟨⟨5655991810819852589532663140988624472702265, 5655991810819852589532663140988624472702715⟩, ⟨-59131239598908261881722090639079004806515, -59131239598908261881722090639079004806514⟩⟩,
  ⟨⟨5659482215759621108972116116480587318013284, 5659482215759621108972116116480587318013734⟩, ⟨59028133610095527046312981431117512153864, 59028133610095527046312981431117512153865⟩⟩,
  ⟨⟨5662960480135945929876651081135934249672273, 5662960480135945929876651081135934249672723⟩, ⟨-58925565098878960366737030175404086607070, -58925565098878960366737030175404086607069⟩⟩]

private def cache9 : List SampleBasis := [
  ⟨⟨5666426688112432160499069235746253071176193, 5666426688112432160499069235746253071176643⟩, ⟨58823529411764705882352941176470588235294, 58823529411764705882352941176470588235295⟩⟩,
  ⟨⟨5669880922980519711201263487046275813095405, 5669880922980519711201263487046275813095855⟩, ⟨-58722021951470348848735592496128698987551, -58722021951470348848735592496128698987550⟩⟩,
  ⟨⟨5673323267171492513511966858626487418456197, 5673323267171492513511966858626487418456647⟩, ⟨58621038176054916850101300817941958681045, 58621038176054916850101300817941958681046⟩⟩,
  ⟨⟨5676753802268281747926573100354895707055543, 5676753802268281747926573100354895707055993⟩, ⟨-58520573598065281971723618672874701606812, -58520573598065281971723618672874701606811⟩⟩,
  ⟨⟨5680172609017067305939840262812498190229564, 5680172609017067305939840262812498190230014⟩, ⟨58420623783698599874242158001465220616867, 58420623783698599874242158001465220616868⟩⟩,
  ⟨⟨5683579767338681611023182845267061731996951, 5683579767338681611023182845267061731997401⟩, ⟨-58321184351980430909459144635854556951571, -58321184351980430909459144635854556951570⟩⟩,
  ⟨⟨5686975356339819825216809706945885263588735, 5686975356339819825216809706945885263589185⟩, ⟨58222250973958197446782547086210550717244, 58222250973958197446782547086210550717245⟩⟩,
  ⟨⟨5690359454324060372619792035405976868126366, 5690359454324060372619792035405976868126816⟩, ⟨-58123819371909640349523469831416984000187, -58123819371909640349523469831416984000186⟩⟩,
  ⟨⟨5693732138802699618247679288732706413763967, 5693732138802699618247679288732706413764417⟩, ⟨58025885318565946059097085537564942608285, 58025885318565946059097085537564942608286⟩⟩,
  ⟨⟨5697093486505404450409660396562297055931375, 5697093486505404450409660396562297055931825⟩, ⟨-57928444636349224020825751675360811945304, -57928444636349224020825751675360811945303⟩⟩,
  ⟨⟨5700443573390686426860240273375514723247437, 5700443573390686426860240273375514723247887⟩, ⟨57831493196624022225233462273487337793540, 57831493196624022225233462273487337793541⟩⟩,
  ⟨⟨5703782474656201059431228146291254119849483, 5703782474656201059431228146291254119849933⟩, ⟨-57735026918962576450914878050195745564761, -57735026918962576450914878050195745564760⟩⟩,
  ⟨⟨5707110264748875728578195256789026765196009, 5707110264748875728578195256789026765196459⟩, ⟨57639041770423496386461775006643910149183, 57639041770423496386461775006643910149184⟩⟩,
  ⟨⟨5710427017374869638213468420942652858333025, 5710427017374869638213468420942652858333475⟩, ⟨-57543533764843599186486163262587582904668, -57543533764843599186486163262587582904667⟩⟩,
  ⟨⟨5713732805509369142279443503835514861538164, 5713732805509369142279443503835514861538614⟩, ⟨57448498962142608187202777791134167429780, 57448498962142608187202777791134167429781⟩⟩,
  ⟨⟨5717027701406221697677955917720559809539170, 5717027701406221697677955917720559809539620⟩, ⟨-57353933467640441476802394524468627093908, -57353933467640441476802394524468627093907⟩⟩,
  ⟨⟨5720311776607411623352148436651802385841073, 5720311776607411623352148436651802385841523⟩, ⟨57259833431386821791216536494875097549991, 57259833431386821791216536494875097549992⟩⟩,
  ⟨⟨5723585101952380772457257213176354512958472, 5723585101952380772457257213176354512958922⟩, ⟨-57166195047502945792883851740642971338446, -57166195047502945792883851740642971338445⟩⟩,
  ⟨⟨5726847747587197153598462567282492283845497, 5726847747587197153598462567282492283845947⟩, ⟨57073014553534957194612256465121100821678, 57073014553534957194612256465121100821679⟩⟩,
  ⟨⟨5730099782973574468001760564324662165609579, 5730099782973574468001760564324662165610029⟩, ⟨-56980288229818974418223300697508503642052, -56980288229818974418223300697508503642051⟩⟩,
  ⟨⟨5733341276897745462163847551975966525275539, 5733341276897745462163847551975966525275989⟩, ⟨56888012398857429533808968622631016133452, 56888012398857429533808968622631016133453⟩⟩,
  ⟨⟨5736572297479191929947155779226721418050829, 5736572297479191929947155779226721418051279⟩, ⟨-56796183424706481115384607020956707374695, -56796183424706481115384607020956707374694⟩⟩,
  ⟨⟨5739792912179234134195995565432682276119711, 5739792912179234134195995565432682276120161⟩, ⟨56704797712374269377565542146717658304434, 56704797712374269377565542146717658304435⟩⟩,
  ⟨⟨5743003187809482355700429042862374013679048, 5743003187809482355700429042862374013679498⟩, ⟨-56613851707229787530538735429225986949838, -56613851707229787530538735429225986949837⟩⟩,
  ⟨⟨5746203190540153216678765309257210353572888, 5746203190540153216678765309257210353573338⟩, ⟨56523341894422148711789249747890736348531, 56523341894422148711789249747890736348532⟩⟩,
  ⟨⟨5749392985908253366841677357861651816817531, 5749392985908253366841677357861651816817981⟩, ⟨-56433264798310033127360271011262150480052, -56433264798310033127360271011262150480051⟩⟩,
  ⟨⟨5752572638825633062496602550514418778457456, 5752572638825633062496602550514418778457906⟩, ⟨56343616981901105167307888491063019508719, 56343616981901105167307888491063019508720⟩⟩,
  ⟨⟨5755742213586912113007409784397764058324330, 5755742213586912113007409784397764058324780⟩, ⟨-56254395046301195253743301743093214032130, -56254395046301195253743301743093214032129⟩⟩,
  ⟨⟨5758901773877280614199762169298611309377372, 5758901773877280614199762169298611309377822⟩, ⟨56165595630173046039579049783830397897673, 56165595630173046039579049783830397897674⟩⟩,
  ⟨⟨5762051382780176834956946497409760043082754, 5762051382780176834956946497409760043083204⟩, ⟨-56077215409204427305818786692272512449886, -56077215409204427305818786692272512449885⟩⟩,
  ⟨⟨5765191102784844571245215610327040905316006, 5765191102784844571245215610327040905316456⟩, ⟨55989251095585428508826613496735972652748, 55989251095585428508826613496735972652749⟩⟩,
  ⟨⟨5768320995793772231104152061975247047978388, 5768320995793772231104152061975247047978838⟩, ⟨-55901699437494742410229341718281905886016, -55901699437494742410229341718281905886015⟩⟩]

private def cache10 : List SampleBasis := [
  ⟨⟨5771441123130015864699644053945802706210423, 5771441123130015864699644053945802706210873⟩, ⟨55814557218594757584567959815115551579262, 55814557218594757584567959815115551579263⟩⟩,
  ⟨⟨5774551545544408305329337696711552416154753, 5774551545544408305329337696711552416155203⟩, ⟨-55727821257535281847029363024005955065734, -55727821257535281847029363024005955065733⟩⟩,
  ⟨⟨5777652323222656540258562049760980072825369, 5777652323222656540258562049760980072825819⟩, ⟨55641488407465722778948379982040297739214, 55641488407465722778948379982040297739215⟩⟩,
  ⟨⟨5780743515792329384415445190606455954740750, 5780743515792329384415445190606455954741200⟩, ⟨-55555555555555555555555555555555555555556, -55555555555555555555555555555555555555555⟩⟩,
  ⟨⟨5783825182329737485255006108017693883856258, 5783825182329737485255006108017693883856708⟩, ⟨55470019622522912201834173345699937634635, 55470019622522912201834173345699937634636⟩⟩,
  ⟨⟨5786897381366707643482164487578926444707174, 5786897381366707643482164487578926444707624⟩, ⟨-55384877562171130221414390100493087836175, -55384877562171130221414390100493087836174⟩⟩,
  ⟨⟨5789960170897253391772561689131727355707624, 5789960170897253391772561689131727355708074⟩, ⟨55300126360933102263148099562654167692490, 55300126360933102263148099562654167692491⟩⟩,
  ⟨⟨5793013608384143732118459737411937292602697, 5793013608384143732118459737411937292603147⟩, ⟨-55215763037423272113254927847463819591782, -55215763037423272113254927847463819591781⟩⟩,
  ⟨⟨5796057750765371891926303413215353438532920, 5796057750765371891926303413215353438533370⟩, ⟨55131784641997125830495293930273504758440, 55131784641997125830495293930273504758441⟩⟩,
  ⟨⟨5799092654460525919475180269572019212070086, 5799092654460525919475180269572019212070536⟩, ⟨-55048188256318030280409687449421703621723, -55048188256318030280409687449421703621722⟩⟩,
  ⟨⟨5802118375377062900784616839576636806696845, 5802118375377062900784616839576636806697295⟩, ⟨54964970992931274674877480994411678890046, 54964970992931274674877480994411678890047⟩⟩,
  ⟨⟨5805134968916488542309936466207723589180100, 5805134968916488542309936466207723589180550⟩, ⟨-54882129994845173987624253642702826446381, -54882129994845173987624253642702826446380⟩⟩,
  ⟨⟨5808142489980443827158586144876498573194845, 5808142489980443827158586144876498573195295⟩, ⟨54799662435119096297294452659478081640405, 54799662435119096297294452659478081640406⟩⟩,
  ⟨⟨5811140992976700416676982898202955933872607, 5811140992976700416676982898202955933873057⟩, ⟨-54717565516458279209679856028335983598531, -54717565516458279209679856028335983598530⟩⟩,
  ⟨⟨5814130531825066434270831329589910390092320, 5814130531825066434270831329589910390092770⟩, ⟨54635836470815303531952862734950163493012, 54635836470815303531952862734950163493013⟩⟩,
  ⟨⟨5817111159963204234169526466198411706586361, 5817111159963204234169526466198411706586811⟩, ⟨-54554472558998095316524371353904862964101, -54554472558998095316524371353904862964100⟩⟩,
  ⟨⟨5820082930352361724504866554648431212897143, 5820082930352361724504866554648431212897593⟩, ⟨54473471070284330262586704803285378490293, 54473471070284330262586704803285378490294⟩⟩,
  ⟨⟨5823045895483018781524207004588813777685824, 5823045895483018781524207004588813777686274⟩, ⟨-54392829322042117261603412469603772252680, -54392829322042117261603412469603772252679⟩⟩,
  ⟨⟨5826000107380450259977376730538547376676609, 5826000107380450259977376730538547376677059⟩, ⟨54312544659356840600995737962159752580705, 54312544659356840600995737962159752580706⟩⟩,
  ⟨⟨5828945617610207073684758194015667311264591, 5828945617610207073684758194015667311265041⟩, ⟨-54232614454664043000013378128016430336746, -54232614454664043000013378128016430336745⟩⟩,
  ⟨⟨5831882477283516789991107902507486510271432, 5831882477283516789991107902507486510271882⟩, ⟨54153036107388234245167675222382076040742, 54153036107388234245167675222382076040743⟩⟩,
  ⟨⟨5834810737062605152216750027191081514607645, 5834810737062605152216750027191081514608095⟩, ⟨-54073807043587512721492915626791616010839, -54073807043587512721492915626791616010838⟩⟩,
  ⟨⟨5837730447165939915316058230329539188911040, 5837730447165939915316058230329539188911490⟩, ⟨53994924715603889602073790890597151545107, 53994924715603889602073790890597151545108⟩⟩,
  ⟨⟨5840641657373398351724538877720376739785422, 5840641657373398351724538877720376739785872⟩, ⟨-53916386601719207863467535313896364106183, -53916386601719207863467535313896364106182⟩⟩,
  ⟨⟨5843544417031359756802757401958909462615257, 5843544417031359756802757401958909462615707⟩, ⟨53838190205816550640538225166032031019569, 53838190205816550640538225166032031019570⟩⟩,
  ⟨⟨5846438775057724256350732509899168037261138, 5846438775057724256350732509899168037261588⟩, ⟨-53760333057047035722437611334428096973461, -53760333057047035722437611334428096973460⟩⟩,
  ⟨⟨5849324779946859192353676846385859534593964, 5849324779946859192353676846385859534594414⟩, ⟨53682812709501895223591722654053413523269, 53682812709501895223591722654053413523270⟩⟩,
  ⟨⟨5852202479774474337412981512200790446292790, 5852202479774474337412981512200790446293240⟩, ⟨-53605626741889741641117675530577913696990, -53605626741889741641117675530577913696989⟩⟩,
  ⟨⟨5855071922202427163199481522498639709148671, 5855071922202427163199481522498639709149121⟩, ⟨53528772757218923634586875314278103642446, 53528772757218923634586875314278103642447⟩⟩,
  ⟨⟨5857933154483459363724103531353731576763573, 5857933154483459363724103531353731576764023⟩, ⟨-53452248382484876936910696175950704310801, -53452248382484876936910696175950704310800⟩⟩,
  ⟨⟨5860786223465865810239223152332895718747524, 5860786223465865810239223152332895718747974⟩, ⟨53376051268362377827751223255895679154469, 53376051268362377827751223255895679154470⟩⟩,
  ⟨⟨5863631175598097091148104185256012140198992, 5863631175598097091148104185256012140199442⟩, ⟨-53300179088902608574609433108459844097594, -53300179088902608574609433108459844097593⟩⟩]

private def cache11 : List SampleBasis := [
  ⟨⟨5866468056933296767395720117187970002491054, 5866468056933296767395720117187970002491504⟩, ⟨53224629541234946172932591611045222449723, 53224629541234946172932591611045222449724⟩⟩,
  ⟨⟨5869296913133774451428527732100399896786123, 5869296913133774451428527732100399896786573⟩, ⟨-53149400345273387596488907205755456558092, -53149400345273387596488907205755456558091⟩⟩,
  ⟨⟨5872117789475415795930213865739221736284963, 5872117789475415795930213865739221736285413⟩, ⟨53074489243427526604120031824110187431471, 53074489243427526604120031824110187431472⟩⟩,
  ⟨⟨5874930730852030457152279783586202355555445, 5874930730852030457152279783586202355555895⟩, ⟨-52999894000317998940003709986644048971819, -52999894000317998940003709986644048971818⟩⟩,
  ⟨⟨5877735781779639076750132598238831969872564, 5877735781779639076750132598238831969873014⟩, ⟨52925612402496314512907193145755562574690, 52925612402496314512907193145755562574691⟩⟩,
  ⟨⟨5880532986400700305595036551479578743678217, 5880532986400700305595036551479578743678667⟩, ⟨-52851642258168996846720151077656751638212, -52851642258168996846720151077656751638211⟩⟩,
  ⟨⟨5883322388488278873048092885604679977714729, 5883322388488278873048092885604679977715179⟩, ⟨52777981396925951760923748099587658399077, 52777981396925951760923748099587658399078⟩⟩,
  ⟨⟨5886104031450155685642946171445768753046867, 5886104031450155685642946171445768753047317⟩, ⟨-52704627669472988866648225740545308895326, -52704627669472988866648225740545308895325⟩⟩,
  ⟨⟨5888877958332880920018054863775707074474543, 5888877958332880920018054863775707074474993⟩, ⟨52631578947368421052631578947368421052631, 52631578947368421052631578947368421052632⟩⟩,
  ⟨⟨5891644211825771056256319160091185495315618, 5891644211825771056256319160091185495316068⟩, ⟨-52558833122763668686723468881165519422411, -52558833122763668686723468881165519422410⟩⟩,
  ⟨⟨5894402834264850779519132392852784304290688, 5894402834264850779519132392852784304291138⟩, ⟨52486388108147796773558980045632495967963, 52486388108147796773558980045632495967964⟩⟩,
  ⟨⟨5897153867636740659993304427924851470593136, 5897153867636740659993304427924851470593586⟩, ⟨-52414241836095914788605581649627831882123, -52414241836095914788605581649627831882122⟩⟩,
  ⟨⟨5899897353582491503692868190664730210430140, 5899897353582491503692868190664730210430590⟩, ⟨52342392259021370353885741787662168261360, 52342392259021370353885741787662168261361⟩⟩,
  ⟨⟨5902633333401366249563866461806317019038456, 5902633333401366249563866461806317019038906⟩, ⟨-52270837348931669332192646866167176368972, -52270837348931669332192646866167176368971⟩⟩,
  ⟨⟨5905361848054570271619431939158429165529451, 5905361848054570271619431939158429165529901⟩, ⟨52199575097188056295417335971983480478176, 52199575097188056295417335971983480478177⟩⟩,
  ⟨⟨5908082938168930928475681317642902390744167, 5908082938168930928475681317642902390744617⟩, ⟨-52128603514268690669537370262637977391269, -52128603514268690669537370262637977391268⟩⟩,
  ⟨⟨5910796644040527186657253846882458997671179, 5910796644040527186657253846882458997671627⟩, ⟨52057920629535355174700956704242384264393, 52057920629535355174700956704242384264394⟩⟩,
  ⟨⟨5913503005638270128386087125715811371500960, 5913503005638270128386087125715811371501410⟩, ⟨-51987524491003634464473953841117226685897, -51987524491003634464473953841117226685896⟩⟩,
  ⟨⟨5916202062607435139249821882472237499996848, 5916202062607435139249821882472237499997298⟩, ⟨51917413165116503124475532708477757599027, 51917413165116503124475532708477757599028⟩⟩,
  ⟨⟨5918893854273146556158873804381236051248214, 5918893854273146556158873804381236051248664⟩, ⟨-51847584736521263418064683050713242924231, -51847584736521263418064683050713242924230⟩⟩,
  ⟨⟨5921578419643815541335734605101664137918601, 5921578419643815541335734605101664137919051⟩, ⟨51778037307849774366186260288938883767455, 51778037307849774366186260288938883767456⟩⟩,
  ⟨⟨5924255797414531933728710317296432403485194, 5924255797414531933728710317296432403485644⟩, ⟨-51708768999501914920653313712020092212914, -51708768999501914920653313712020092212913⟩⟩,
  ⟨⟨5926926025970410815197523236601088623224078, 5926926025970410815197523236601088623224528⟩, ⟨51639777949432225135723538663765328144438, 51639777949432225135723538663765328144439⟩⟩,
  ⟨⟨5929589143389894515072647034146703413122334, 5929589143389894515072647034146703413122784⟩, ⟨-51571062312939670362494048674709113796023, -51571062312939670362494048674709113796022⟩⟩,
  ⟨⟨5932245187448010763236759473927230210299564, 5932245187448010763236759473927230210300014⟩, ⟨51502620262460474585043727089227754466874, 51502620262460474585043727089227754466875⟩⟩,
  ⟨⟨5934894195619587688708320575668933411654842, 5934894195619587688708320575668933411655292⟩, ⟨-51434449987363970087031487587999973473851, -51434449987363970087031487587999973473850⟩⟩,
  ⟨⟨5937536205082426347817236583653627908088584, 5937536205082426347817236583653627908089034⟩, ⟨51366549693751411683229532701379896641216, 51366549693751411683229532701379896641217⟩⟩,
  ⟨⟨5940171252720431453444251008030394312913763, 5940171252720431453444251008030394312914213⟩, ⟨-51298917604257704772833753683682106838172, -51298917604257704772833753683682106838171⟩⟩,
  ⟨⟨5942799375126700964442686044638818099521185, 5942799375126700964442686044638818099521635⟩, ⟨51231551957855997470932805681747003263742, 51231551957855997470932805681747003263743⟩⟩,
  ⟨⟨5945420608606575182267182073660543714683724, 5945420608606575182267182073660543714684174⟩, ⟨-51164451009665088051801096624359738452559, -51164451009665088051801096624359738452558⟩⟩,
  ⟨⟨5948034989180645989993054537152470252181129, 5948034989180645989993054537152470252181579⟩, ⟨51097613030759599893261342912173377024373, 51097613030759599893261342912173377024374⟩⟩,
  ⟨⟨5950642552587726857315870087129761681175773, 5950642552587726857315870087129761681176220⟩, ⟨-51031036307982877045776751556372737332624, -51031036307982877045776751556372737332623⟩⟩]

private def cache12 : List SampleBasis := [
  ⟨⟨5953243334287784223768055654634496668984179, 5953243334287784223768055654634496668984629⟩, ⟨50964719143762554463703905945926686561851, 50964719143762554463703905945926686561852⟩⟩,
  ⟨⟨5955837369464830861272163174841235332265351, 5955837369464830861272163174841235332265801⟩, ⟨-50898659855928757829773454384317387813135, -50898659855928757829773454384317387813134⟩⟩,
  ⟨⟨5958424693029781806263332987190898444853901, 5958424693029781806263332987190898444854351⟩, ⟨50832856777534888777861317811131795565325, 50832856777534888777861317811131795565326⟩⟩,
  ⟨⟨5961005339623273440951185864620314849959699, 5961005339623273440951185864620314849960149⟩, ⟨-50767308256680952173949543375864043720084, -50767308256680952173949543375864043720083⟩⟩,
  ⟨⟨5963579343618446292848620233632172651118577, 5963579343618446292848620233632172651119027⟩, ⟨50702012656339382951321334404235999485173, 50702012656339382951321334404235999485174⟩⟩,
  ⟨⟨5966146739123692111466724133172208517053646, 5966146739123692111466724133172208517054096⟩, ⟨-50636968354183330813944771906982305297655, -50636968354183330813944771906982305297654⟩⟩,
  ⟨⟨5968707559985365771056287449683322654030368, 5968707559985365771056287449683322654030818⟩, ⟨50572173742417361922117652939960755831331, 50572173742417361922117652939960755831332⟩⟩,
  ⟨⟨5971261839790462538462401851260889163500454, 5971261839790462538462401851260889163500904⟩, ⟨-50507627227610537457203168721774931377489, -50507627227610537457203168721774931377488⟩⟩,
  ⟨⟨5973809611869261235544669248092051597755180, 5973809611869261235544669248092051597755630⟩, ⟨50443327230531829728102757358173557551017, 50443327230531829728102757358173557551018⟩⟩,
  ⟨⟨5976350909297933816197029450621007543083927, 5976350909297933816197029450621007543084377⟩, ⟨-50379272185987837231397121132718895670189, -50379272185987837231397121132718895670188⟩⟩,
  ⟨⟨5978885764901121868773704874707598561698926, 5978885764901121868773704874707598561699376⟩, ⟨50315460542662760810236953563855046637870, 50315460542662760810236953563855046637871⟩⟩,
  ⟨⟨5981414211254480545686898294726533845267469, 5981414211254480545686898294726533845267919⟩, ⟨-50251890762960603774468677828343737635259, -50251890762960603774468677828343737635258⟩⟩,
  ⟨⟨5983936280687190413083432030176859283482070, 5983936280687190413083432030176859283482520⟩, ⟨50188561322849559546514506774526724741080, 50188561322849559546514506774526724741081⟩⟩,
  ⟨⟨5986452005284437704827353413326713769966387, 5986452005284437704827353413326713769966837⟩, ⟨-50125470711708551084557493050599310471899, -50125470711708551084557493050599310471898⟩⟩,
  ⟨⟨5988961416889863456509625412253558971521738, 5988961416889863456509625412253558971522188⟩, ⟨50062617432175887006968376762050845107425, 50062617432175887006968376762050845107426⟩⟩,
  ⟨⟨5991464547107981986870447152285081551352985, 5991464547107981986870447152285081551353435⟩, ⟨-50000000000000000000000000000000000000000, -49999999999999999999999999999999999999999⟩⟩,
  ⟨⟨5993961427306569185850679087349349730877720, 5993961427306569185850679087349349730878170⟩, ⟨49937616943892233734905765955916721749342, 49937616943892233734905765955916721749343⟩⟩,
  ⟨⟨5996452088619021060482549354744425023289706, 5996452088619021060482549354744425023290156⟩, ⟨-49875466805381645151141140553362214727302, -49875466805381645151141140553362214727301⟩⟩,
  ⟨⟨5998936561946682981982651766107675815254991, 5998936561946682981982651766107675815255441⟩, ⟨49813548138671789579502986896461663463548, 49813548138671789579502986896461663463549⟩⟩,
  ⟨⟨6001414877961150069718662509829342293041668, 6001414877961150069718662509829342293042118⟩, ⟨-49751859510499456783263687686928594984877, -49751859510499456783263687686928594984876⟩⟩,
  ⟨⟨6003887067106539140181740280916290458115343, 6003887067106539140181740280916290458115793⟩, ⟨49690399499995326586870525971806138565347, 49690399499995326586870525971806138565348⟩⟩,
  ⟨⟨6006353159601732641705856897263267903206882, 6006353159601732641705856897263267903207332⟩, ⟨-49629166698546513340902745786045034981462, -49629166698546513340902745786045034981461⟩⟩,
  ⟨⟨6008813185442594988430039248996576463721567, 6008813185442594988430039248996576463722017⟩, ⟨49568159709660969038998517976348928831679, 49568159709660969038998517976348928831680⟩⟩,
  ⟨⟨6011267174404161699896476219170181944461975, 6011267174404161699896476219170181944462425⟩, ⟨-49507377148833715457663656456223532895118, -49507377148833715457663656456223532895117⟩⟩,
  ⟨⟨6013715156042801745713522209128386087312571, 6013715156042801745713522209128386087313021⟩, ⟨49446817643414876233528086941907170120877, 49446817643414876233528086941907170120878⟩⟩,
  ⟨⟨6016157159698353487884754827721771795977294, 6016157159698353487884754827721771795977744⟩, ⟨-49386479832479480324992444609515048985922, -49386479832479480324992444609515048985921⟩⟩,
  ⟨⟨6018593214496234606710435364902391095210406, 6018593214496234606710435364902391095210856⟩, ⟨49326362366699008826566607108625301642665, 49326362366699008826566607108625301642666⟩⟩,
  ⟨⟨6021023349349526389603066557969793956779046, 6021023349349526389603066557969793956779496⟩, ⟨-49266463908214657614798641354057642638748, -49266463908214657614798641354057642638747⟩⟩,
  ⟨⟨6023447592961032755721403117162877353700210, 6023447592961032755721403117162877353700660⟩, ⟨49206783130512288804774276584715168366002, 49206783130512288804774276584715168366003⟩⟩,
  ⟨⟨6025865973825314383014475427113424095812643, 6025865973825314383014475427113424095813093⟩, ⟨-49147318718299044485975045845115718153593, -49147318718299044485975045845115718153592⟩⟩,
  ⟨⟨6028278520230698298076231556517558092554694, 6028278520230698298076231556517558092555144⟩, ⟨49088069367381596686052984572437136713064, 49088069367381596686052984572437136713065⟩⟩,
  ⟨⟨6030685260261263283139648048856201445182548, 6030685260261263283139648048856201445182998⟩, ⟨-49029033784546007981040616432911365284268, -49029033784546007981040616432911365284267⟩⟩]

private def cache13 : List SampleBasis := [
  ⟨⟨6033086221798801448584030155798069487089865, 6033086221798801448584030155798069487090315⟩, ⟨48970210687439177630890491831833155124514, 48970210687439177630890491831833155124515⟩⟩,
  ⟨⟨6035481432524756313488203131311159405134366, 6035481432524756313488203131311159405134816⟩, ⟨-48911598804451848570246752411569578959982, -48911598804451848570246752411569578959981⟩⟩,
  ⟨⟨6037870919922137731032933921685490389931969, 6037870919922137731032933921685490389932419⟩, ⟨48853196874603151026204588390078878050260, 48853196874603151026204588390078878050261⟩⟩,
  ⟨⟨6040254711277413989935821556508246209960956, 6040254711277413989935821556508246209961406⟩, ⟨-48795003647426658967719231812005009479691, -48795003647426658967719231812005009479690⟩⟩,
  ⟨⟨6042632833682381417588716228397097473521323, 6042632833682381417588716228397097473521773⟩, ⟨48737017882857936015486314012211541777970, 48737017882857936015486314012211541777971⟩⟩,
  ⟨⟨6045005314036011805159188386912456686116439, 6045005314036011805159188386912456686116889⟩, ⟨-48679238351123547856727006439656155984791, -48679238351123547856727006439656155984790⟩⟩,
  ⟨⟨6047372179046277969611441143617225118190812, 6047372179046277969611441143617225118191262⟩, ⟨48621663832631518616566464177906730216032, 48621663832631518616566464177906730216033⟩⟩,
  ⟨⟨6049733455231957762396165503403587474586262, 6049733455231957762396165503403587474586712⟩, ⟨-48564293117863209036780044642441273484429, -48564293117863209036780044642441273484428⟩⟩,
  ⟨⟨6052089168924416829451053284325501814639185, 6052089168924416829451053284325501814639635⟩, ⟨48507125007266594703781292423224435589967, 48507125007266594703781292423224435589968⟩⟩,
  ⟨⟨6054439346269370422141931890893736369482351, 6054439346269370422141931890893736369482801⟩, ⟨-48450158311150922951016971332104997302350, -48450158311150922951016971332104997302349⟩⟩,
  ⟨⟨6056784013228624553856741846868794475952548, 6056784013228624553856741846868794475952998⟩, ⟨48393391849582727436591307966592005638208, 48393391849582727436591307966592005638209⟩⟩,
  ⟨⟨6059123195581796792138863059939630137713928, 6059123195581796792138863059939630137714378⟩, ⟨-48336824452283179765133642255266342842533, -48336824452283179765133642255266342842532⟩⟩,
  ⟨⟨6061456918928016971510676256452973609274245, 6061456918928016971510676256452973609274695⟩, ⟨48280454958526757883816261874238078465951, 48280454958526757883816261874238078465952⟩⟩,
  ⟨⟨6063785208687608107490833968030211243160015, 6063785208687608107490833968030211243160465⟩, ⟨-48224282217041211336183690232209130986075, -48224282217041211336183690232209130986074⟩⟩,
  ⟨⟨6066108090103747787747666806325050253792258, 6066108090103747787747666806325050253792708⟩, ⟨48168305085908803804228529664364435580730, 48168305085908803804228529664364435580731⟩⟩,
  ⟨⟨6068425588244110311854664196600283386244253, 6068425588244110311854664196600283386244703⟩, ⟨-48112522432468813709095731708496454637301, -48112522432468813709095731708496454637300⟩⟩,
  ⟨⟨6070737728002489846720284573972543969526793, 6070737728002489846720284573972543969527243⟩, ⟨48056933133221273974066747164210976749362, 48056933133221273974066747164210976749363⟩⟩,
  ⟨⟨6073044534100404860451749189443713508162302, 6073044534100404860451749189443713508162752⟩, ⟨-48001536073731932380213644319443307668699, -48001536073731932380213644319443307668698⟩⟩,
  ⟨⟨6075346031088684093179276602510624949667384, 6075346031088684093179276602510624949667834⟩, ⟨47946330148538414265463686456621174814430, 47946330148538414265463686456621174814431⟩⟩,
  ⟨⟨6077642243349034319211780695125554787211128, 6077642243349034319211780695125554787211578⟩, ⟨-47891314261057569631916302855724989349954, -47891314261057569631916302855724989349953⟩⟩,
  ⟨⟨6079933195095590150815780263698049655679541, 6079933195095590150815780263698049655679991⟩, ⟨47836487323493987034242796016872224673386, 47836487323493987034242796016872224673387⟩⟩,
  ⟨⟨6082218910376446129904586215819244843627524, 6082218910376446129904586215819244843627974⟩, ⟨-47781848256749656924007166408775585064073, -47781848256749656924007166408775585064072⟩⟩,
  ⟨⟨6084499413075171349993212129742753700355931, 6084499413075171349993212129742753700356381⟩, ⟨47727395990334767420903594500200331607145, 47727395990334767420903594500200331607146⟩⟩,
  ⟨⟨6086774726912306846914399275565846643573588, 6086774726912306846914399275565846643574038⟩, ⟨-47673129462279615772338796076360799930695, -47673129462279615772338796076360799930694⟩⟩,
  ⟨⟨6089044875446845993001195960731410868568928, 6089044875446845993001195960731410868569378⟩, ⟨47619047619047619047619047619047619047619, 47619047619047619047619047619047619047620⟩⟩,
  ⟨⟨6091309882077698125720254180896621708468751, 6091309882077698125720254180896621708469201⟩, ⟨-47565149415449407892352617777139836964346, -47565149415449407892352617777139836964345⟩⟩,
  ⟨⟨6093569770045135638086007257845275703169518, 6093569770045135638086007257845275703169968⟩, ⟨47511433814557987442666235989784154064125, 47511433814557987442666235989784154064126⟩⟩,
  ⟨⟨6095824562432224754597805150870326004698345, 6095824562432224754597805150870326004698795⟩, ⟨-47457899787624949767573894873421925570936, -47457899787624949767573894873421925570935⟩⟩,
  ⟨⟨6098074282166240212918574873896036858930042, 6098074282166240212918574873896036858930492⟩, ⟨47404546313997722471439823130544601525042, 47404546313997722471439823130544601525043⟩⟩,
  ⟨⟨6100318952020064068053337331181316594773906, 6100318952020064068053337331181316594774356⟩, ⟨-47351372381037838347054343858711297569773, -47351372381037838347054343858711297569772⟩⟩,
  ⟨⟨6102558594613568832387673512026646192503356, 6102558594613568832387673512026646192503806⟩, ⟨47298376984040211223498439876625153805227, 47298376984040211223498439876625153805228⟩⟩,
  ⟨⟨6104793232414985161608745472192239138089866, 6104793232414985161608745472192239138090316⟩, ⟨-47245559126153403401814567029272507601969, -47245559126153403401814567029272507601968⟩⟩]

private def cache14 : List SampleBasis := [
  ⟨⟨6107022887742254293253521790826110001418354, 6107022887742254293253521790826110001418804⟩, ⟨47192917818300870315629529958841961878199, 47192917818300870315629529958841961878200⟩⟩,
  ⟨⟨6109247582764365441409241261755603256421466, 6109247582764365441409241261755603256421916⟩, ⟨-47140452079103168293389624140323269285656, -47140452079103168293389624140323269285655⟩⟩,
  ⟨⟨6111467339502678347928706951002536888197898, 6111467339502678347928706951002536888198348⟩, ⟨47088160934801111533865995443980447288443, 47088160934801111533865995443980447288444⟩⟩,
  ⟨⟨6113682179832231187416595736532374808180114, 6113682179832231187416595736532374808180564⟩, ⟨-47036043419179864637164256260749177973307, -47036043419179864637164256260749177973306⟩⟩,
  ⟨⟨6115892125483034020191481536407001994905006, 6115892125483034020191481536407001994905456⟩, ⟨46984098573493957259719604676365501905702, 46984098573493957259719604676365501905703⟩⟩,
  ⟨⟨6118097198041347984430613698291673613230179, 6118097198041347984430613698291673613230629⟩, ⟨-46932325446393207683767652705455640911814, -46932325446393207683767652705455640911813⟩⟩,
  ⟨⟨6120297418950950415759599518234685973967733, 6120297418950950415759599518234685973968183⟩, ⟨46880723093849542309640420926029770585346, 46880723093849542309640420926029770585347⟩⟩,
  ⟨⟨6122492809514386079655969033184908946111149, 6122492809514386079655969033184908946111599⟩, ⟨-46829290579084698293032999849103993974923, -46829290579084698293032999849103993974922⟩⟩,
  ⟨⟨6124683390894204699193131381153483534418098, 6124683390894204699193131381153483534418548⟩, ⟨46778026972498796759203724371624232828718, 46778026972498796759203724371624232828719⟩⟩,
  ⟨⟨6126869184114184957858467725390784885313749, 6126869184114184957858467725390784885314199⟩, ⟨-46726931351599774231991929497564436779711, -46726931351599774231991929497564436779710⟩⟩,
  ⟨⟨6129050210060545154435270328640703649530454, 6129050210060545154435270328640703649530904⟩, ⟨46676002800933660117643136022008269795857, 46676002800933660117643136022008269795858⟩⟩,
  ⟨⟨6131226489483140684241976407952736894118762, 6131226489483140684241976407952736894119212⟩, ⟨-46625240412015688281800694226757759587349, -46625240412015688281800694226757759587348⟩⟩,
  ⟨⟨6133398042996648518372725193274526539654403, 6133398042996648518372725193274526539654853⟩, ⟨46574643283262230952732535316787466736566, 46574643283262230952732535316787466736567⟩⟩,
  ⟨⟨6135564891081738849979773679789011302181563, 6135564891081738849979773679789011302182013⟩, ⟨-46524210519923543374987035877666045445810, -46524210519923543374987035877666045445809⟩⟩,
  ⟨⟨6137727054086234074079847181258709941564600, 6137727054086234074079847181258709941565050⟩, ⟨46473941234017307825286673195961215454859, 46473941234017307825286673195961215454860⟩⟩,
  ⟨⟨6139884552226255264852200518194617877796293, 6139884552226255264852200518194617877796743⟩, ⟨-46423834544262965786644055961554565140476, -46423834544262965786644055961554565140475⟩⟩,
  ⟨⟨6142037405587356311925168894691070554622812, 6142037405587356311925168894691070554623262⟩, ⟨46373889576016827257492347954841257543408, 46373889576016827257492347954841257543409⟩⟩,
  ⟨⟨6144185634125645874719456996127064046664258, 6144185634125645874719456996127064046664708⟩, ⟨-46324105461207946350129769412202686257097, -46324105461207946350129769412202686257096⟩⟩,
  ⟨⟨6146329257668897311529531288734268986150620, 6146329257668897311529531288734268986151070⟩, ⟨46274481338274752507052923810730523598133, 46274481338274752507052923810730523598134⟩⟩,
  ⟨⟨6148468295917646737678442158326723150251027, 6148468295917646737678442158326723150251477⟩, ⟨-46225016352102426834861811121416614695530, -46225016352102426834861811121416614695529⟩⟩,
  ⟨⟨6150602768446279364775424739806902480203796, 6150602768446279364775424739806902480204246⟩, ⟨46175709653961013223424735792731721316523, 46175709653961013223424735792731721316524⟩⟩,
  ⟨⟨6152732694704104270838942124456537916496930, 6152732694704104270838942124456537916497380⟩, ⟨-46126560401444254082956647831344892251636, -46126560401444254082956647831344892251635⟩⟩,
  ⟨⟨6154858094016417748819690473326000953389511, 6154858094016417748819690473326000953389961⟩, ⟨46077567758409140693651117722598920125737, 46077567758409140693651117722598920125738⟩⟩,
  ⟨⟨6156978985585555378867746738094227328289623, 6156978985585555378867746738094227328290073⟩, ⟨-46028730894916168321574124469226318649266, -46028730894916168321574124469226318649265⟩⟩,
  ⟨⟨6159095388491932967534786091310976335380620, 6159095388491932967534786091310976335381070⟩, ⟨45980048987170286410735782338340847164967, 45980048987170286410735782338340847164968⟩⟩,
  ⟨⟨6161207321695076494985422899862113194896313, 6161207321695076494985422899862113194896763⟩, ⟨-45931521217462534314661397676573355071691, -45931521217462534314661397676573355071690⟩⟩,
  ⟨⟨6163314804034641209210546098340228816288361, 6163314804034641209210546098340228816288811⟩, ⟨45883146774112353181441915619574901675126, 45883146774112353181441915619574901675127⟩⟩,
  ⟨⟨6165417854231420004189351604232659401376067, 6165417854231420004189351604232659401376517⟩, ⟨-45834924851410564754210733140222276776493, -45834924851410564754210733140222276776492⟩⟩,
  ⟨⟨6167516490888341216934959612874109179654738, 6167516490888341216934959612874109179655188⟩, ⟨45786854649563007994322657179415300589796, 45786854649563007994322657179415300589797⟩⟩,
  ⟨⟨6169610732491455976380395715720085664513083, 6169610732491455976380395715720085664513533⟩, ⟨-45738935374634824577253933264727056979146, -45738935374634824577253933264727056979145⟩⟩,
  ⟨⟨6171700597410915235116677831399616613886990, 6171700597410915235116677831399616613887440⟩, ⟨45691166238495384451451069193496316454326, 45691166238495384451451069193496316454327⟩⟩,
  ⟨⟨6173786103901936613082165177439596184550370, 6173786103901936613082165177439596184550820⟩, ⟨-45643546458763842788080815233400177829396, -45643546458763842788080815233400177829395⟩⟩]

private def cache15 : List SampleBasis := [
  ⟨⟨6175867270105761180421583112596765768705122, 6175867270105761180421583112596765768705572⟩, ⟨45596075258755319784923225979475184303891, 45596075258755319784923225979475184303892⟩⟩,
  ⟨⟨6177944114050600304883643440168992303092535, 6177944114050600304883643440168992303092985⟩, ⟨-45548751867427694920552238680698693919271, -45548751867427694920552238680698693919270⟩⟩,
  ⟨⟨6180016653652572687307350812175901552726734, 6180016653652572687307350812175901552727184⟩, ⟨45501575519329007385510633252371741027983, 45501575519329007385510633252371741027984⟩⟩,
  ⟨⟨6182084906716631706958351398846611735794191, 6182084906716631706958351398846611735794641⟩, ⟨-45454545454545454545454545454545454545455, -45454545454545454545454545454545454545454⟩⟩,
  ⟨⟨6184148890937483196717480954930149353334294, 6184148890937483196717480954930149353334744⟩, ⟨45407660918649980417261846553419440417405, 45407660918649980417261846553419440417406⟩⟩,
  ⟨⟨6186208623900493766393458306070805091312730, 6186208623900493766393458306070805091313180⟩, ⟨-45360921162651446262912668050109099851222, -45360921162651446262912668050109099851221⟩⟩,
  ⟨⟨6188264123082589790729910831250545505080272, 6188264123082589790729910831250545505080722⟩, ⟨45314325442944375527602177724964779849163, 45314325442944375527602177724964779849164⟩⟩,
  ⟨⟨6190315405853147177003085467800144450541958, 6190315405853147177003085467800144450542408⟩, ⟨-45267873021259265468077515751411135495297, -45267873021259265468077515751411135495296⟩⟩,
  ⟨⟨6192362489474872025460177603043275581279157, 6192362489474872025460177603043275581279607⟩, ⟨45221563164613457934643784707404608625613, 45221563164613457934643784707404608625614⟩⟩,
  ⟨⟨6194405391104672294228696941570723666875048, 6194405391104672294228696941570723666875498⟩, ⟨-45175395145262561885698479206181693338851, -45175395145262561885698479206181693338850⟩⟩,
  ⟨⟨6196444127794520578734190325015084653003324, 6196444127794520578734190325015084653003774⟩, ⟨45129368240652420327069201059828774025965, 45129368240652420327069201059828774025966⟩⟩,
  ⟨⟨6198478716492308114096472852876286429174678, 6198478716492308114096472852876286429175128⟩, ⟨-45083481733371614479884553262642003733591, -45083481733371614479884553262642003733590⟩⟩,
  ⟨⟨6200509174042690107432806650235038141082490, 6200509174042690107432806650235038141082940⟩, ⟨45037734911104498090240536588897557695388, 45037734911104498090240536588897557695389⟩⟩,
  ⟨⟨6202535517187922505479746994911348710117923, 6202535517187922505479746994911348710118373⟩, ⟨-44992127066584754901571578430525724676414, -44992127066584754901571578430525724676413⟩⟩,
  ⟨⟨6204557762568690301453193385036368348642067, 6204557762568690301453193385036368348642517⟩, ⟨44946657497549472416432711762428564005938, 44946657497549472416432711762428564005939⟩⟩,
  ⟨⟨6206575926724927483598092810375063482751714, 6206575926724927483598092810375063482752164⟩, ⟨-44901325506693725178382833055794754197391, -44901325506693725178382833055794754197390⟩⟩,
  ⟨⟨6208590026096628726434807275956213826396439, 6208590026096628726434807275956213826396889⟩, ⟨44856130401625660906863092686009455705232, 44856130401625660906863092686009455705233⟩⟩,
  ⟨⟨6210600077024652924287949581672072725752077, 6210600077024652924287949581672072725752527⟩, ⟨-44811071494822082918423269216744941033671, -44811071494822082918423269216744941033670⟩⟩,
  ⟨⟨6212606095751518665285091137984393023008233, 6212606095751518665285091137984393023008683⟩, ⟨44766148103584522366395694266321220750342, 44766148103584522366395694266321220750343⟩⟩,
  ⟨⟨6214608098422191742636742242594916054727587, 6214608098422191742636742242594916054728037⟩, ⟨-44721359549995793928183473374625524708813, -44721359549995793928183473374625524708812⟩⟩,
  ⟨⟨6216606101084864798654996013667305070444589, 6216606101084864798654996013667305070445039⟩, ⟨44676705160877028664749253845436442616060, 44676705160877028664749253845436442616061⟩⟩,
  ⟨⟨6218600119691729195635817360466429809354624, 6218600119691729195635817360466429809355074⟩, ⟨-44632184267745177870693819596497241873217, -44632184267745177870693819596497241873216⟩⟩,
  ⟨⟨6220590170099739206418761115635610031825487, 6220590170099739206418761115635610031825937⟩, ⟨44587796206770981825530890717175851854676, 44587796206770981825530890717175851854677⟩⟩,
  ⟨⟨6222576268071368616147539581662760843158341, 6222576268071368616147539581662760843158791⟩, ⟨-44543540318737397447425580146625586925667, -44543540318737397447425580146625586925666⟩⟩,
  ⟨⟨6224558429275359825484957600139176796416262, 6224558429275359825484957600139176796416712⟩, ⟨44499415948998478939798297911862731544479, 44499415948998478939798297911862731544480⟩⟩,
  ⟨⟨6226536669287465544285928531233501986339362, 6226536669287465544285928531233501986339812⟩, ⟨-44455422447438705608832172952393912678734, -44455422447438705608832172952393912678733⟩⟩,
  ⟨⟨6228511003591183163502220120053162914257804, 6228511003591183163502220120053162914258254⟩, ⟨44411559168432751116088367730919804280584, 44411559168432751116088367730919804280585⟩⟩,
  ⟨⟨6230481447578481891881905050632645531024686, 6230481447578481891881905050632645531025136⟩, ⟨-44367825470805688515157494849381170687974, -44367825470805688515157494849381170687973⟩⟩,
  ⟨⟨6232448016550522742834863856059758648526301, 6232448016550522742834863856059758648526751⟩, ⟨44324220717793625504583643381431475046841, 44324220717793625504583643381431475046842⟩⟩,
  ⟨⟨6234410725718371455662771309480016447836571, 6234410725718371455662771309480016447837021⟩, ⟨-44280744277004764411216666391551282261961, -44280744277004764411216666391551282261960⟩⟩,
  ⟨⟨6236369590203704434197461600881722300541616, 6236369590203704434197461600881722300542066⟩, ⟨44237395520380881498704208595225038946423, 44237395520380881498704208595225038946424⟩⟩,
  ⟨⟨6238324625039507784755089093123589112679274, 6238324625039507784755089093123589112679726⟩, ⟨-44194173824159220275052772631553064955303, -44194173824159220275052772631553064955302⟩⟩]

private def cache16 : List SampleBasis := [
  ⟨⟨6240275845170769534194763142655430651179620, 6240275845170769534194763142655430651180120⟩, ⟨44151078568834793551091724017228754726445, 44151078568834793551091724017228754726446⟩⟩,
  ⟨⟨6242223265455165107769026436219432019689994, 6242223265455165107769026436219432019690494⟩, ⟨-44108109139123089078289801917989309095086, -44108109139123089078289801917989309095085⟩⟩,
  ⟨⟨6244166900663736145369361648279628460153631, 6244166900663736145369361648279628460154131⟩, ⟨44065264923923173669724223459880685131220, 44065264923923173669724223459880685131221⟩⟩,
  ⟨⟨6246106765481562733702551993184725876357395, 6246106765481562733702551993184725876357895⟩, ⟨-44022545316281190782111147162731445280166, -44022545316281190782111147162731445280165⟩⟩,
  ⟨⟨6248042874508429130882894247737303008717528, 6248042874508429130882894247737303008718028⟩, ⟨43979949713354246609695926449952908456452, 43979949713354246609695926449952908456453⟩⟩,
  ⟨⟨6249975242259483058890680535932803461612430, 6249975242259483058890680535932803461612930⟩, ⟨-43937477516374679812494604310639045813971, -43937477516374679812494604310639045813970⟩⟩,
  ⟨⟨6251903883165888638328745625363517173833111, 6251903883165888638328745625363517173833611⟩, ⟨43895128130614710071896389565113789764256, 43895128130614710071896389565113789764257⟩⟩,
  ⟨⟨6253828811575473038905943139166035948557138, 6253828811575473038905943139166035948557638⟩, ⟨-43852900965351460736001885598721326118308, -43852900965351460736001885598721326118307⟩⟩,
  ⟨⟨6255750041753366918088895706517836463520974, 6255750041753366918088895706517836463521474⟩, ⟨43810795433832350885304652724699989304047, 43810795433832350885304652724699989304048⟩⟩,
  ⟨⟨6257667587882638719390994627665139582864761, 6257667587882638719390994627665139582865261⟩, ⟨-43768810953240852216444890960680017272188, -43768810953240852216444890960680017272187⟩⟩,
  ⟨⟨6259581464064922900810143176913095293718108, 6259581464064922900810143176913095293718608⟩, ⟨43726946944662606207793832315674679457067, 43726946944662606207793832315674679457068⟩⟩,
  ⟨⟨6261491684321042162983888254085879029258677, 6261491684321042162983888254085879029259177⟩, ⟨-43685202833051897095585627054168641725379, -43685202833051897095585627054168641725378⟩⟩,
  ⟨⟨6263398262591623745702116646818080713335545, 6263398262591623745702116646818080713336045⟩, ⟨43643578047198476253219497083123890371280, 43643578047198476253219497083123890371281⟩⟩,
  ⟨⟨6265301212737709860503158385663248658460751, 6265301212737709860503158385663248658461251⟩, ⟨-43602072019694733629227724396281324263427, -43602072019694733629227724396281324263426⟩⟩,
  ⟨⟨6267200548541362326178698942415483746037910, 6267200548541362326178698942415483746038410⟩, ⟨43560684186903211961263277214545128794607, 43560684186903211961263277214545128794608⟩⟩,
  ⟨⟨6269096283706261473126117300720361276770964, 6269096283706261473126117300720361276771464⟩, ⟨-43519413988924459544322814153173706956215, -43519413988924459544322814153173706956214⟩⟩,
  ⟨⟨6270988431858299381613505663620392236884526, 6270988431858299381613505663620392236885026⟩, ⟨43478260869565217391304347826086956521739, 43478260869565217391304347826086956521740⟩⟩,
  ⟨⟨6272877006546167518162460593713421977960844, 6272877006546167518162460593713421977961344⟩, ⟨-43437224276306936682921539366418902833695, -43437224276306936682921539366418902833694⟩⟩,
  ⟨⟨6274762021241938833406540847564749033358096, 6274762021241938833406540847564749033358596⟩, ⟨43396303660274622461975632891137697587923, 43396303660274622461975632891137697587924⟩⟩,
  ⟨⟨6276643489341644383948844418247386403025232, 6276643489341644383948844418247386403025732⟩, ⟨-43355498476205999584038282852698768799185, -43355498476205999584038282852698768799184⟩⟩,
  ⟨⟨6278521424165844539920250814602726193181446, 6278521424165844539920250814602726193181946⟩, ⟨43314808182420996992740504115549076501424, 43314808182420996992740504115549076501425⟩⟩,
  ⟨⟨6280395838960194839130292899050551492127420, 6280395838960194839130292899050551492127920⟩, ⟨-43274232240791546443110885968862912579481, -43274232240791546443110885968862912579480⟩⟩,
  ⟨⟨6282266746896006547905158150249464641088514, 6282266746896006547905158150249464641089014⟩, ⟨43233770116711691850775940515625997582418, 43233770116711691850775940515625997582419⟩⟩,
  ⟨⟨6284134161070801987921768360738252454793199, 6284134161070801987921768360738252454793699⟩, ⟨-43193421279068005498342575044607663384702, -43193421279068005498342575044607663384701⟩⟩,
  ⟨⟨6285998094508864687573049666943927880250193, 6285998094508864687573049666943927880250693⟩, ⟨43153185200210307382942454553994134264610, 43153185200210307382942454553994134264611⟩⟩,
  ⟨⟨6287858560161784415637185301953413685946315, 6287858560161784415637185301953413685946815⟩, ⟨-43113061355922684040745423901760301277351, -43113061355922684040745423901760301277350⟩⟩,
  ⟨⟨6289715570908997154272649064851488759095643, 6289715570908997154272649064851488759096143⟩, ⟨43073049225394803235258866710008917973079, 43073049225394803235258866710008917973080⟩⟩,
  ⟨⟨6291569139558320067620959286910117889618840, 6291569139558320067620959286910117889619340⟩, ⟨-43033148291193520946436282219804440120366, -43033148291193520946436282219804440120365⟩⟩,
  ⟨⟨6293419278846481521570185612584650136806452, 6293419278846481521570185612584650136806952⟩, ⟨42993358039234777147035574392615815228084, 42993358039234777147035574392615815228085⟩⟩,
  ⟨⟨6295266001439646209514102194664038606980800, 6295266001439646209514102194664038606981300⟩, ⟨-42953677958755776901309408771552490842048, -42953677958755776901309408771552490842047⟩⟩,
  ⟨⟨6297109319933935438234332275555534631887588, 6297109319933935438234332275555534631888088⟩, ⟨42914107542287453368990073306962395870149, 42914107542287453368990073306962395870150⟩⟩,
  ⟨⟨6298949246855942627335695225164009375965470, 6298949246855942627335695225164009375965970⟩, ⟨-42874646285627209344662888805482228503834, -42874646285627209344662888805482228503833⟩⟩]

private def cache17 : List SampleBasis := [
  ⟨⟨6300785794663244074978075785435389290585716, 6300785794663244074978075785435389290586216⟩, ⟨42835293687811934009018405632525598413756, 42835293687811934009018405632525598413757⟩⟩,
  ⟨⟨6302618975744905041971317543389200607165109, 6302618975744905041971317543389200607165609⟩, ⟨-42796049251091291614147197408820669424758, -42796049251091291614147197408820669424757⟩⟩,
  ⟨⟨6304448802421981205632732621597660752789660, 6304448802421981205632732621597660752790160⟩, ⟨42756912480901278870004575467563135378503, 42756912480901278870004575467563135378504⟩⟩,
  ⟨⟨6306275286948015534149654370896218526713902, 6306275286948015534149654370896218526714402⟩, ⟨-42717882885838047843438314869447522221983, -42717882885838047843438314869447522221982⟩⟩,
  ⟨⟨6308098441509530631541879577270666155610430, 6308098441509530631541879577270666155610930⟩, ⟨42678959977631991224752583255514215374690, 42678959977631991224752583255514215374691⟩⟩,
  ⟨⟨6309918278226516602680694365875681146948177, 6309918278226516602680694365875681146948677⟩, ⟨-42640143271122086859687546486767875278075, -42640143271122086859687546486767875278074⟩⟩,
  ⟨⟨6311734809152914487192299464249765142731658, 6311734809152914487192299464249765142732158⟩, ⟨42601432284230498486938212713819442644437, 42601432284230498486938212713819442644438⟩⟩,
  ⟨⟨6313548046277095310453694433107251527316134, 6313548046277095310453694433107251527316634⟩, ⟨-42562826537937429662929370891176324194539, -42562826537937429662929370891176324194538⟩⟩,
  ⟨⟨6315358001522334799278298284924590651810391, 6315358001522334799278298284924590651810891⟩, ⟨42524325556256227896517165865735139496063, 42524325556256227896517165865735139496064⟩⟩,
  ⟨⟨6317164686747283809286629670982787407238286, 6317164686747283809286629670982787407238786⟩, ⟨-42485928866208736056612903006626172364751, -42485928866208736056612903006626172364750⟩⟩,
  ⟨⟨6318968113746434510364100241180160508072936, 6318968113746434510364100241180160508073436⟩, ⟨42447635997800888155431856192143207903398, 42447635997800888155431856192143207903399⟩⟩,
  ⟨⟨6320768294250582376023249161791896918593360, 6320768294250582376023249161791896918593860⟩, ⟨-42409446483998546649169725724311113043555, -42409446483998546649169725724311113043554⟩⟩,
  ⟨⟨6322565239927284021911426936844781764250513, 6322565239927284021911426936844781764251013⟩, ⟨42371359860703578436412320106071570646395, 42371359860703578436412320106071570646396⟩⟩,
  ⟨⟨6324358962381310938136886919845585187820187, 6324358962381310938136886919845585187820687⟩, ⟨-42333375666730166772500185208666708944522, -42333375666730166772500185208666708944521⟩⟩,
  ⟨⟨6326149473155099159526329954911165640364170, 6326149473155099159526329954911165640364670⟩, ⟨42295493443781356355409252726494737205500, 42295493443781356355409252726494737205501⟩⟩,
  ⟨⟨6327936783729194917375040562502073641464453, 6327936783729194917375040562502073641464953⟩, ⟨-42257712736425828875480916368297264631540, -42257712736425828875480916368297264631539⟩⟩,
  ⟨⟨6329720905522696315706723432760781540057166, 6329720905522696315706723432760781540057666⟩, ⟨42220033092074906357549875065687885932018, 42220033092074906357549875065687885932019⟩⟩,
  ⟨⟨6331501849893691074523870446151348508895153, 6331501849893691074523870446151348508895653⟩, ⟨-42182454060959779659685034137897557199598, -42182454060959779659685034137897557199597⟩⟩,
  ⟨⟨6333279628139690382000836988617740982531741, 6333279628139690382000836988617740982532241⟩, ⟨42144975196108959527886978496071820650814, 42144975196108959527886978496071820650815⟩⟩,
  ⟨⟨6335054251498058897050660149611052549694304, 6335054251498058897050660149611052549694804⟩, ⟨-42107596053325947640684104966000632900407, -42107596053325947640684104966000632900406⟩⟩,
  ⟨⟨6336825731146440943182890826842209311554696, 6336825731146440943182890826842209311555196⟩, ⟨42070316191167125111647333231376760144296, 42070316191167125111647333231376760144297⟩⟩,
  ⟨⟨6338594078203182934063219268253316772875699, 6338594078203182934063219268253316772876199⟩, ⟨-42033135170919855951409150970194957829331, -42033135170919855951409150970194957829330⟩⟩,
  ⟨⟨6340359303727752070686333691133282548226812, 6340359303727752070686333691133282548227312⟩, ⟨41996052556580803023835170692686673423972, 41996052556580803023835170692686673423973⟩⟩,
  ⟨⟨6342121418721151349581150896887563800985844, 6342121418721151349581150896887563800986344⟩, ⟨-41959067914834454063563807087945660953819, -41959067914834454063563807087945660953818⟩⟩,
  ⟨⟨6343880434126330920982184809384138478093196, 6343880434126330920982184809384138478093696⟩, ⟨41922180815031855354210392334891037667712, 41922180815031855354210392334891037667713⟩⟩,
  ⟨⟨6345636360828595835422264123494743449485735, 6345636360828595835422264123494743449486235⟩, ⟨-41885390829169550698134148446112412955576, -41885390829169550698134148446112412955575⟩⟩,
  ⟨⟨6347389209656010216729966195939629164177721, 6347389209656010216729966195939629164178221⟩, ⟨41848697531868723339797896603186117720200, 41848697531868723339797896603186117720201⟩⟩,
  ⟨⟨6349138991379797898949895262446801040777740, 6349138991379797898949895262446801040778240⟩, ⟨-41812100500354538535419023623061596552417, -41812100500354538535419023623061596552416⟩⟩,
  ⟨⟨6350885716714739564245195189124892851255697, 6350885716714739564245195189124892851256197⟩, ⟨41775599314435684491823721819469600824913, 41775599314435684491823721819469600824914⟩⟩,
  ⟨⟨6352629396319566418389348237938763886088759, 6352629396319566418389348237938763886089259⟩, ⟨-41739193556484109427182406755413538664610, -41739193556484109427182406755413538664609⟩⟩,
  ⟨⟨6354370040797350440008271498262571397493346, 6354370040797350440008271498262571397493846⟩, ⟨41702882811414952535629896210110381913014, 41702882811414952535629896210110381913015⟩⟩,
  ⟨⟨6356107660695891239293883202594110817747748, 6356107660695891239293883202594110817748248⟩, ⟨-41666666666666666666666666666666666666667, -41666666666666666666666666666666666666666⟩⟩]

private def cache18 : List SampleBasis := [
  ⟨⟨6357842266508099561476575307270688407001856, 6357842266508099561476575307270688407002356⟩, ⟨41630544712181330558704422089064315069427, 41630544712181330558704422089064315069428⟩⟩,
  ⟨⟨6359573868672377469916301357204429639251668, 6359573868672377469916301357204429639252168⟩, ⟨-41594516540385148494167315417932296428520, -41594516540385148494167315417932296428519⟩⟩,
  ⟨⟨6361302477572995243250176290305584468837322, 6361302477572995243250176290305584468837822⟩, ⟨41558581746169135271196330764120584383142, 41558581746169135271196330764120584383143⟩⟩,
  ⟨⟨6363028103540465020618495608504452381170880, 6363028103540465020618495608504452381171380⟩, ⟨-41522739926869984414235313897857269146295, -41522739926869984414235313897857269146294⟩⟩,
  ⟨⟨6364750756851911228580824966734550182666159, 6364750756851911228580824966734550182666659⟩, ⟨41486990682251117572609558455937986785033, 41486990682251117572609558455937986785034⟩⟩,
  ⟨⟨6366470447731437822929198980084663986531672, 6366470447731437822929198980084663986532172⟩, ⟨-41451333614483913082648223825304618620937, -41451333614483913082648223825304618620936⟩⟩,
  ⟨⟨6368187186350492378206412716994187070181449, 6368187186350492378206412716994187070181949⟩, ⟨41415768328129111694956569143319698259765, 41415768328129111694956569143319698259766⟩⟩,
  ⟨⟨6369900982828227057343805221813072275131018, 6369900982828227057343805221813072275131518⟩, ⟨-41380294430118397494119312557561149651734, -41380294430118397494119312557561149651733⟩⟩,
  ⟨⟨6371611847231856493444737248636557653625614, 6371611847231856493444737248636557653626114⟩, ⟨41344911529736152063418529386173185287868, 41344911529736152063418529386173185287869⟩⟩,
  ⟨⟨6373319789577012615357072384270674758305039, 6373319789577012615357072384270674758305539⟩, ⟨-41309619238601379972084440202060088930464, -41309619238601379972084440202060088930463⟩⟩,
  ⟨⟨6375024819828096448300300497569672677766357, 6375024819828096448300300497569672677766857⟩, ⟨41274417170649803687171154897556872934394, 41274417170649803687171154897556872934395⟩⟩,
  ⟨⟨6376726947898626920440414966725238300072426, 6376726947898626920440414966725238300072926⟩, ⟨-41239304942116126036367770035854103974829, -41239304942116126036367770035854103974828⟩⟩,
  ⟨⟨6378426183651586705938191756430210747687082, 6378426183651586705938191756430210747687582⟩, ⟨41204282171516458371923898699170512704850, 41204282171516458371923898699170512704851⟩⟩,
  ⟨⟨6380122536899765134634041828404061831664210, 6380122536899765134634041828404061831664710⟩, ⟨-41169348479630912609393376942276377281100, -41169348479630912609393376942276377281099⟩⟩,
  ⟨⟨6381816017406098198175042566085356679655899, 6381816017406098198175042566085356679656399⟩, ⟨41134503489486355338086071084838133179383, 41134503489486355338086071084838133179384⟩⟩,
  ⟨⟨6383506634884005682037024156864153436201841, 6383506634884005682037024156864153436202341⟩, ⟨-41099746826339322222970839494608561230304, -41099746826339322222970839494608561230303⟩⟩,
  ⟨⟨6385194398997725452546619743650148639263594, 6385194398997725452546619743650148639264094⟩, ⟨41065078117659090940298119033709772468372, 41065078117659090940298119033709772468373⟩⟩,
  ⟨⟨6386879319362644927664911410190882981839442, 6386879319362644927664911410190882981839942⟩, ⟨-41030496993110910911413553375081011861133, -41030496993110910911413553375081011861132⟩⟩,
  ⟨⟨6388561405545629759955646694542493904750654, 6388561405545629759955646694542493904751154⟩, ⟨40996003084539388121119708788685195139803, 40996003084539388121119708788685195139804⟩⟩,
  ⟨⟨6390240667065349759826892518020473624006850, 6390240667065349759826892518020473624007350⟩, ⟨-40961596025952023328516292807459577637877, -40961596025952023328516292807459577637876⟩⟩,
  ⟨⟨6391917113392602086805366528791062906538358, 6391917113392602086805366528791062906538858⟩, ⟨40927275453502901999515373437991851094813, 40927275453502901999515373437991851094814⟩⟩,
  ⟨⟨6393590753950631736277472394833691291322912, 6393590753950631736277472394833691291323412⟩, ⟨-40893041005476534311191774986700519025338, -40893041005476534311191774986700519025337⟩⟩,
  ⟨⟨6395261598115449348810199172881456686923272, 6395261598115449348810199172881456686923772⟩, ⟨40858892322271843598794899191697418032846, 40858892322271843598794899191697418032847⟩⟩,
  ⟨⟨6396929655216146368848460267749430687924958, 6396929655216146368848460267749430687925458⟩, ⟨-40824829046386301636621401245098189866100, -40824829046386301636621401245098189866099⟩⟩,
  ⟨⟨6398594934535207579273080506579146132115629, 6398594934535207579273080506579146132116129⟩, ⟨40790850822400209164033071128714042762218, 40790850822400209164033071128714042762219⟩⟩,
  ⟨⟨6400257445308821037995427378247203333271484, 6400257445308821037995427378247203333271984⟩, ⟨-40756957296961120087705482317611775200746, -40756957296961120087705482317611775200745⟩⟩,
  ⟨⟨6401917196727185442460562470208774159861676, 6401917196727185442460562470208774159862176⟩, ⟨40723148118768407810714943904148902780499, 40723148118768407810714943904148902780500⟩⟩,
  ⟨⟨6403574197934814947630700542400829426408500, 6403574197934814947630700542400829426409000⟩, ⟨-40689422938557972158318422366363746273175, -40689422938557972158318422366363746273174⟩⟩,
  ⟨⟨6405228458030841462724646489156446239168778, 6405228458030841462724646489156446239169278⟩, ⟨40655781409087085389257703067841386098920, 40655781409087085389257703067841386098921⟩⟩,
  ⟨⟨6406879986069314451696675625293691429613639, 6406879986069314451696675625293691429614139⟩, ⟨-40622223185119375800129381810733114009598, -40622223185119375800129381810733114009597⟩⟩,
  ⟨⟨6408528791059498262149972234846691766524880, 6408528791059498262149972234846691766525380⟩, ⟨40588747923409947448810482627827245934790, 40588747923409947448810482627827245934791⟩⟩,
  ⟨⟨6410174881966167007095188039178736377614645, 6410174881966167007095188039178736377615145⟩, ⟨-40555355282690634541119686720093712008130, -40555355282690634541119686720093712008129⟩⟩]

private def cache19 : List SampleBasis := [
  ⟨⟨6411818267709897023683870012727617039778852, 6411818267709897023683870012727617039779352⟩, ⟨40522044923655389042830355578652688526049, 40522044923655389042830355578652688526050⟩⟩,
  ⟨⟨6413458957167356932769380558109978953916548, 6413458957167356932769380558109978953917048⟩, ⟨-40488816508945800096837696092275002937609, -40488816508945800096837696092275002937608⟩⟩,
  ⟨⟨6415096959171595322874438111337492313701080, 6415096959171595322874438111337492313701580⟩, ⟨40455669703136743842722436018452573328406, 40455669703136743842722436018452573328407⟩⟩,
  ⟨⟨6416732282512326081874489334634531081033947, 6416732282512326081874489334634531081034447⟩, ⟨-40422604172722162253151077019353696324973, -40422604172722162253151077019353696324972⟩⟩,
  ⟨⟨6418364935936211399439732593576050936686846, 6418364935936211399439732593576050936687346⟩, ⟨40389619586100969618511926464425784420107, 40389619586100969618511926464425784420108⟩⟩,
  ⟨⟨6419994928147142463015694688740668851920972, 6419994928147142463015694688740668851921472⟩, ⟨-40356715613563085327910371036411608467215, -40356715613563085327910371036411608467214⟩⟩,
  ⟨⟨6421622267806517869862767943186120932549264, 6421622267806517869862767943186120932549764⟩, ⟨40323891927275591611139874433399397704152, 40323891927275591611139874433399397704153⟩⟩,
  ⟨⟨6423246963533519777418992685782838733685054, 6423246963533519777418992685782838733685554⟩, ⟨-40291148201269014922510525829381414609922, -40291148201269014922510525829381414609921⟩⟩,
  ⟨⟨6424869023905387813997571678610190824714198, 6424869023905387813997571678610190824714698⟩, ⟨40258484111423729663458142193722108350122, 40258484111423729663458142193722108350123⟩⟩,
  ⟨⟨6426488457457690771581079673434143093351014, 6426488457457690771581079673434143093351514⟩, ⟨-40225899335456482956677383421647908271714, -40225899335456482956677383421647908271713⟩⟩,
  ⟨⟨6428105272684596102228035390149723729876759, 6428105272684596102228035390149723729877259⟩, ⟨40193393552907039200125463338592465063937, 40193393552907039200125463338592465063938⟩⟩,
  ⟨⟨6429719478039137239364387900684897986126304, 6429719478039137239364387900684897986126804⟩, ⟨-40160966445124943144632163441232923366639, -40160966445124943144632163441232923366638⟩⟩,
  ⟨⟨6431331081933478764992488542577773232384613, 6431331081933478764992488542577773232385113⟩, ⟨40128617695256400254030254806316386522860, 40128617695256400254030254806316386522861⟩⟩,
  ⟨⟨6432940092739179443613227686890858844195186, 6432940092739179443613227686890858844195686⟩, ⟨-40096346988231273121691326704880393191545, -40096346988231273121691326704880393191544⟩⟩,
  ⟨⟨6434546518787453143423168284113028949041509, 6434546518787453143423168284113028949042009⟩, ⟨40064154010750192732118573586557694104784, 40064154010750192732118573586557694104785⟩⟩,
  ⟨⟨6436150368369427665117661164320550581754523, 6436150368369427665117661164320550581755023⟩, ⟨-40032038451271783370813417441921759365853, -40032038451271783370813417441921759365852⟩⟩,
  ⟨⟨6437751649736401498403037332904750558102167, 6437751649736401498403037332904750558102667⟩, ⟨39999999999999999999999999999999999999999, 40000000000000000000000000000000000000000⟩⟩,
  ⟨⟨6439350371100098526095997430715386921648363, 6439350371100098526095997430715386921648863⟩, ⟨-39968038348871576931963577318284089923262, -39968038348871576931963577318284089923261⟩⟩,
  ⟨⟨6440946540632920695466216246775508541706339, 6440946540632920695466216246775508541706839⟩, ⟨39936153191543586645738646216435127770742, 39936153191543586645738646216435127770743⟩⟩,
  ⟨⟨6442540166468198676258909479319828384893006, 6442540166468198676258909479319828384893506⟩, ⟨-39904344223381107606673136355900846691152, -39904344223381107606673136355900846691151⟩⟩,
  ⟨⟨6444131256700440524617630288904573699488044, 6444131256700440524617630288904573699488544⟩, ⟨39872611141444999961999073665156516961394, 39872611141444999961999073665156516961395⟩⟩,
  ⟨⟨6445719819385578371913834671972595346532931, 6445719819385578371913834671972595346533431⟩, ⟨-39840953644479787998960572656437499494896, -39840953644479787998960572656437499494895⟩⟩,
  ⟨⟨6447305862541213157278738033665594083779474, 6447305862541213157278738033665594083779974⟩, ⟨39809371432901648265289612559145141831136, 39809371432901648265289612559145141831137⟩⟩,
  ⟨⟨6448889394146857422424641905855940626399805, 6448889394146857422424641905855940626400305⟩, ⟨-39777864208786502264881514726625478576441, -39777864208786502264881514726625478576440⟩⟩,
  ⟨⟨6450470422144176187137201502376805822688409, 6450470422144176187137201502376805822688909⟩, ⟨39746431675858212654408040945746026939521, 39746431675858212654408040945746026939522⟩⟩,
  ⟨⟨6452048954437225923616994290756787877452847, 6452048954437225923616994290756787877453347⟩, ⟨-39715073539476881879319204270520147578836, -39715073539476881879319204270520147578835⟩⟩,
  ⟨⟨6453624998892691647648200140942480034399274, 6453624998892691647648200140942480034399774⟩, ⟨39683789506627252200227812481529382662012, 39683789506627252200227812481529382662013⟩⟩,
  ⟨⟨6455198563340122144374178618867936611158229, 6455198563340122144374178618867936611158729⟩, ⟨-39652579285907206073045993190355699055749, -39652579285907206073045993190355699055748⟩⟩,
  ⟨⟨6456769655572163346264192928451678064079200, 6456769655572163346264192928451678064079700⟩, ⟨39621442587516365858452980961214241167596, 39621442587516365858452980961214241167597⟩⟩,
  ⟨⟨6458338283344789880662447731785217473391481, 6458338283344789880662447731785217473391981⟩, ⟨-39590379123244791848320741415746905817278, -39590379123244791848320741415746905817276⟩⟩,
  ⟨⟨6459904454377534804119945006358085506054318, 6459904454377534804119945006358085506054818⟩, ⟨39559388606461777608610985475130216110835, 39559388606461777608610985475130216110836⟩⟩,
  ⟨⟨6461468176353717540521384183433423616053863, 6461468176353717540521384183433423616054363⟩, ⟨-39528470752104741649986169305408981671379, -39528470752104741649986169305408981671377⟩⟩]

private def cache20 : List SampleBasis := [
  ⟨⟨6463029456920670039833406538001600185867994, 6463029456920670039833406538001600185868494⟩, ⟨39497625276668214448950523784905297698482, 39497625276668214448950523784905297698484⟩⟩,
  ⟨⟨6464588303689961174116876175403979274285898, 6464588303689961174116876175403979274286398⟩, ⟨-39466851898192919853757314711837298218835, -39466851898192919853757314711837298218833⟩⟩,
  ⟨⟨6466144724237619387264568503548033086874735, 6466144724237619387264568503548033086875235⟩, ⟨39436150336254949920587667194114239243911, 39436150336254949920587667194114239243913⟩⟩,
  ⟨⟨6467698726104353614746569818169728984230228, 6467698726104353614746569818169728984230728⟩, ⟨-39405520311955032236626623435059251435016, -39405520311955032236626623435059251435014⟩⟩,
  ⟨⟨6469250316795772489468847083494560379731991, 6469250316795772489468847083494560379732491⟩, ⟨39374961547907888797635834876279775965954, 39374961547907888797635834876279775965956⟩⟩,
  ⟨⟨6470799503782601849675794171219156640900844, 6470799503782601849675794171219156640901344⟩, ⟨-39344473768231685518451574160144564499034, -39344473768231685518451574160144564499032⟩⟩,
  ⟨⟨6472346294500900564655069215657540411813203, 6472346294500900564655069215657540411813703⟩, ⟨39314056698537571465523711386149459740194, 39314056698537571465523711386149459740196⟩⟩,
  ⟨⟨6473890696352274693832677312064632522816225, 6473890696352274693832677312064632522816725⟩, ⟨-39283710065919306911158019940314405294767, -39283710065919306911158019940314405294765⟩⟩,
  ⟨⟨6475432716704089994677993951684826923884814, 6475432716704089994677993951684826923885314⟩, ⟨39253433598942979319532712302328989201672, 39253433598942979319532712302328989201674⟩⟩,
  ⟨⟨6476972362889682794672238229475870451931733, 6476972362889682794672238229475870451932233⟩, ⟨-39223227027636806384832464624875916645160, -39223227027636806384832464624875916645158⟩⟩,
  ⟨⟨6478509642208569242429762304908062644734276, 6478509642208569242429762304908062644734776⟩, ⟨39193090083481025251981246794997018865183, 39193090083481025251981246794997018865185⟩⟩,
  ⟨⟨6480044561926652952899396609037103012782649, 6480044561926652952899396609037103012783149⟩, ⟨-39163022499397867060460003807637311715605, -39163022499397867060460003807637311715603⟩⟩,
  ⟨⟨6481577129276431061412951071198225081804058, 6481577129276431061412951071198225081804558⟩, ⟨39133024009741615961560637676149614572275, 39133024009741615961560637676149614572277⟩⟩,
  ⟨⟨6483107351457198701189793810589903923783099, 6483107351457198701189793810589903923783599⟩, ⟨-39103094350288751769097209661057702006329, -39103094350288751769097209661057702006327⟩⟩,
  ⟨⟨6484635235635251918750183344395713532633277, 6484635235635251918750183344395713532633777⟩, ⟨39073233258228175412672354160706560657035, 39073233258228175412672354160706560657037⟩⟩,
  ⟨⟨6486160788944089041535691858870113860678172, 6486160788944089041535691858870113860678672⟩, ⟨-39043440472151516368572372924238883159525, -39043440472151516368572372924238883159523⟩⟩,
  ⟨⟨6487684018484610511882599331283593980199494, 6487684018484610511882599331283593980199994⟩, ⟨39013715732043521231532102706672678485836, 39013715732043521231532102706672678485838⟩⟩,
  ⟨⟨6489204931325317201343535534673530006608395, 6489204931325317201343535534673530006608895⟩, ⟨-38984058779272522480672042126117156171252, -38984058779272522480672042126117156171250⟩⟩,
  ⟨⟨6490723534502507219203873850819824101042781, 6490723534502507219203873850819824101043281⟩, ⟨38954469356580985875113504726784061858365, 38954469356580985875113504726784061858367⟩⟩,
  ⟨⟨6492239835020471228892412391030195780145561, 6492239835020471228892412391030195780146061⟩, ⟨-38924947208076131830224025890491205546681, -38924947208076131830224025890491205546679⟩⟩,
  ⟨⟨6493753839851686285840689588478707276417027, 6493753839851686285840689588478707276417527⟩, ⟨38895492079220611782087656812301932618946, 38895492079220611782087656812301932618948⟩⟩,
  ⟨⟨6495265555937008210201848961034813374772320, 6495265555937008210201848961034813374772820⟩, ⟨-38866103716823157831220951677352816416716, -38866103716823157831220951677352816416713⟩⟩,
  ⟨⟨6496774990185862507698267296360970845040720, 6496774990185862507698267296360970845041220⟩, ⟨38836781869028865279564844582734005880118, 38836781869028865279564844582734005880120⟩⟩,
  ⟨⟨6498282149476433851727168587665900157255575, 6498282149476433851727168587665900157256075⟩, ⟨-38807526285307759448809321510890522021002, -38807526285307759448809321510890522021000⟩⟩,
  ⟨⟨6499787040655854139715139508557220906399828, 6499787040655854139715139508557220906400328⟩, ⟨38778336716436579556013998622048206958225, 38778336716436579556013998622048206958227⟩⟩,
  ⟨⟨6501289670540389136575818266334675141270320, 6501289670540389136575818266334675141270820⟩, ⟨-38749212914455718904455590364733058705661, -38749212914455718904455590364733058705659⟩⟩,
  ⟨⟨6502790045915623717990024864172107723936653, 6502790045915623717990024864172107723937153⟩, ⟨38720154632540206292677506120860969861952, 38720154632540206292677506120860969861954⟩⟩,
  ⟨⟨6504288173536645726094215019661132501948082, 6504288173536645726094215019661132501948582⟩, ⟨-38691161624588219196614297587269947972302, -38691161624588219196614297587269947972300⟩⟩,
  ⟨⟨6505784060128228450031350446645665731345882, 6505784060128228450031350446645665731346382⟩, ⟨38662233643926272728841893081415215176659, 38662233643926272728841893081415215176661⟩⟩,
  ⟨⟨6507277712385011743688063451048086958167795, 6507277712385011743688063451048086958168295⟩, ⟨-38633370439382921471125843928296694119328, -38633370439382921471125843928296694119326⟩⟩,
  ⟨⟨6508769136971681792813332681390744046137150, 6508769136971681792813332681390744046137650⟩, ⟨38604571743888934437285282624673016521248, 38604571743888934437285282624673016521250⟩⟩,
  ⟨⟨6510258340523149543586758587656588274661836, 6510258340523149543586758587656588274662336⟩, ⟨-38575837242832079570234551847071146353248, -38575837242832079570234551847071146353246⟩⟩]

private def cache21 : List SampleBasis := [
  ⟨⟨6511745329644727804578911164356338205468620, 6511745329644727804578911164356338205469120⟩, ⟨38547166490079239079778888303645207066946, 38547166490079239079778888303645207066948⟩⟩,
  ⟨⟨6513230110912307033922098676106607780972618, 6513230110912307033922098676106607780973118⟩, ⟨-38518558694884109801110812612968091743525, -38518558694884109801110812612968091743523⟩⟩,
  ⟨⟨6514712690872529823387254377219952392993435, 6514712690872529823387254377219952392993935⟩, ⟨38490012204723256444707350359905099866033, 38490012204723256444707350359905099866035⟩⟩,
  ⟨⟨6516193076042964090941439126046990345761299, 6516193076042964090941439126046990345761799⟩, ⟨-38461523304616303835630023767842006897300, -38461523304616303835630023767842006897298⟩⟩,
  ⟨⟨6517671272912274993240691935320512027490737, 6517671272912274993240691935320512027491237⟩, ⟨38433083550285830133097566238408108725797, 38433083550285830133097566238408108725799⟩⟩,
  ⟨⟨6519147287940395569394608851996723944752084, 6519147287940395569394608851996723944752584⟩, ⟨-38404674101717662119904219557353608355431, -38404674101717662119904219557353608355429⟩⟩,
  ⟨⟨6520621127558696127222074365147141443445761, 6520621127558696127222074365147141443446261⟩, ⟨38376254208027666946367576955849720194706, 38376254208027666946367576955849720194708⟩⟩,
  ⟨⟨6522092798170152383101990315473843879340066, 6522092798170152383101990315473843879340566⟩, ⟨-38347738836242146261309815806637543599133, -38347738836242146261309815806637543599131⟩⟩,
  ⟨⟨6523562306149512366408626813756022749802151, 6523562306149512366408626813756022749802651⟩, ⟨38318957148795765364776874204665889845460, 38318957148795765364776874204665889845462⟩⟩,
  ⟨⟨6525029657843462099408340023965663078346907, 6525029657843462099408340023965663078347407⟩, ⟨-38289578946017906488362257029669504651797, -38289578946017906488362257029669504651795⟩⟩,
  ⟨⟨6526494859570790063382845148810061954033087, 6526494859570790063382845148810061954033587⟩, ⟨38258990467006739884471573934766812859616, 38258990467006739884471573934766812859618⟩⟩,
  ⟨⟨6527957917622550461633982148649258082683120, 6527957917622550461633982148649258082683620⟩, ⟨-38226094904317073481774440140820447877779, -38226094904317073481774440140820447877777⟩⟩,
  ⟨⟨6529418838262225289915949461206053030088496, 6529418838262225289915949461206053030088996⟩, ⟨38189008452831951741349225606798297591810, 38189008452831951741349225606798297591812⟩⟩,
  ⟨⟨6530877627725885224733290351787715756986515, 6530877627725885224733290351787715756987015⟩, ⟨-38144622726715843301613759565934740463189, -38144622726715843301613759565934740463187⟩⟩,
  ⟨⟨6532334292222349339836480840855134021885720, 6532334292222349339836480840855134021886220⟩, ⟨38088013091817392173052915977050897267788, 38088013091817392173052915977050897267790⟩⟩,
  ⟨⟨6533788837933343661141770999178553307860897, 6533788837933343661141770999178553307861397⟩, ⟨-38011694391094462334318492065199593977620, -38011694391094462334318492065199593977618⟩⟩,
  ⟨⟨6535241271013658570197956580594376375165005, 6535241271013658570197956580594376375165505⟩, ⟨37904764031910437629250548192912764167723, 37904764031910437629250548192912764167725⟩⟩,
  ⟨⟨6536691597591305066219989523417086030690732, 6536691597591305066219989523417086030691232⟩, ⟨-37752027377665722743981773568317236213122, -37752027377665722743981773568317236213119⟩⟩,
  ⟨⟨6538139823767669896607758069822955176012852, 6538139823767669896607758069822955176013352⟩, ⟨37533265891689826337821695824875097281185, 37533265891689826337821695824875097281187⟩⟩,
  ⟨⟨6539585955617669565767964631357344605336613, 6539585955617669565767964631357344605337113⟩, ⟨-37222871038760130739579369215743822587180, -37222871038760130739579369215743822587178⟩⟩,
  ⟨⟨6541029999189903231957786795253360438753534, 6541029999189903231957786795253360438754034⟩, ⟨36790105955201687101365366146806188153646, 36790105955201687101365366146806188153648⟩⟩,
  ⟨⟨6542471960506804501770908967844036102669439, 6542471960506804501770908967844036102669939⟩, ⟨-36200248171299872322020129907969312724242, -36200248171299872322020129907969312724240⟩⟩,
  ⟨⟨6543911845564792131789544252101731421967956, 6543911845564792131789544252101731421968456⟩, ⟨35416789360001363190658152754486164841478, 35416789360001363190658152754486164841480⟩⟩,
  ⟨⟨6545349660334419646830213633658967014368265, 6545349660334419646830213633658967014368765⟩, ⟨-34404713722521603623134698324096024412089, -34404713722521603623134698324096024412087⟩⟩,
  ⟨⟨6546785410760523884116297990910534123964374, 6546785410760523884116297990910534123964874⟩, ⟨33134657501411577337723929090525932334726, 33134657501411577337723929090525932334728⟩⟩,
  ⟨⟨6548219102762372472616713643956816277224146, 6548219102762372472616713643956816277224646⟩, ⟨-31587505277437696483527737380513314164680, -31587505277437696483527737380513314164678⟩⟩,
  ⟨⟨6549650742233810256697470111591413183236226, 6549650742233810256697470111591413183236726⟩, ⟨29758762179381315379642637595050200235085, 29758762179381315379642637595050200235086⟩⟩,
  ⟨⟨6551080335043404673141335652811908144839048, 6551080335043404673141335652811908144839548⟩, ⟨-27661921205661645383026424916426610879797, -27661921205661645383026424916426610879795⟩⟩,
  ⟨⟨6552507887034590090500348424028000572984151, 6552507887034590090500348424028000572984651⟩, ⟨25330076652076008924653266988624140644823, 25330076652076008924653266988624140644825⟩⟩,
  ⟨⟨6553933404025811119656455273791072286822999, 6553933404025811119656455273791072286823499⟩, ⟨-22815241658216987429143397359324481491874, -22815241658216987429143397359324481491872⟩⟩,
  ⟨⟨6555356891810664904377123102919300701137218, 6555356891810664904377123102919300701137718⟩, ⟨20185188032318890121372690693280011678734, 20185188032318890121372690693280011678735⟩⟩,
  ⟨⟨6556778356158042400565336306714188708274467, 6556778356158042400565336306714188708274967⟩, ⟨-17518071205500497510683733267262962225481, -17518071205500497510683733267262962225479⟩⟩]

private def cache22 : List SampleBasis := [
  ⟨⟨6558197802812268652816955239920887053068900, 6558197802812268652816955239920887053069400⟩, ⟨14895532018606168995200655380181046632813, 14895532018606168995200655380181046632814⟩⟩,
  ⟨⟨6559615237493242076812952238646146570566529, 6559615237493242076812952238646146570567029⟩, ⟨-12395274936120969573599550259222276024122, -12395274936120969573599550259222276024121⟩⟩,
  ⟨⟨6561030665896572755989551010356168886527726, 6561030665896572755989551010356168886528226⟩, ⟨10084230369938395086320354044931915900584, 10084230369938395086320354044931915900586⟩⟩,
  ⟨⟨6562444093693719760845759853558576464861598, 6562444093693719760845759853558576464862098⟩, ⟨-8013288842141930404333577785264250302742, -8013288842141930404333577785264250302741⟩⟩,
  ⟨⟨6563855526532127499165197056799223103652343, 6563855526532127499165197056799223103652843⟩, ⟨6214277967880419569924183835958525906918, 6214277967880419569924183835958525906920⟩⟩,
  ⟨⟨6565264970035361105347445987197398304360438, 6565264970035361105347445987197398304360938⟩, ⟨-4699420619240779432356686411203772563698, -4699420619240779432356686411203772563697⟩⟩,
  ⟨⟨6566672429803240876963436015326462331468284, 6566672429803240876963436015326462331468784⟩, ⟨3463069820267663084119532255269483953603, 3463069820267663084119532255269483953604⟩⟩,
  ⟨⟨6568077911411975766569511905044378923630920, 6568077911411975766569511905044378923631420⟩, ⟨-2485162283496362590538513187660619391973, -2485162283496362590538513187660619391972⟩⟩,
  ⟨⟨6569481420414295936735917156352553328892080, 6569481420414295936735917156352553328892580⟩, ⟨1735634468543103315455306367935871272589, 1735634468543103315455306367935871272590⟩⟩,
  ⟨⟨6570882962339584386167364719697008537948039, 6570882962339584386167364719697008537948539⟩, ⟨-1179022212418180638354388391147479294100, -1179022212418180638354388391147479294099⟩⟩,
  ⟨⟨6572282542694007654716190352756635544152335, 6572282542694007654716190352756635544152835⟩, ⟨778591762897216761251029346221879443238, 778591762897216761251029346221879443239⟩⟩,
  ⟨⟨6573680166960645615012268672937755311753692, 6573680166960645615012268672937755311754192⟩, ⟨-499570160083626734954277126116194536323, -499570160083626734954277126116194536322⟩⟩,
  ⟨⟨6575075840599620358358408831184434801085055, 6575075840599620358358408831184434801085555⟩, ⟨311289989948282760964307419225218873328, 311289989948282760964307419225218873329⟩⟩,
  ⟨⟨6576469569048224182465325007062856545790204, 6576469569048224182465325007062856545790704⟩, ⟨-188280336620912080837582283716579859828, -188280336620912080837582283716579859827⟩⟩,
  ⟨⟨6577861357721046688526486061886693501407600, 6577861357721046688526486061886693501408100⟩, ⟨110486459646227212021614556670999002093, 110486459646227212021614556670999002094⟩⟩,
  ⟨⟨6579251212010100995060178292903945321122342, 6579251212010100995060178292903945321122842⟩, ⟨-62874225613230443830617972443161729846, -62874225613230443830617972443161729845⟩⟩,
  ⟨⟨6580639137284949075873955058496620550265105, 6580639137284949075873955058496620550265605⟩, ⟨34680976231149887867648550492459971514, 34680976231149887867648550492459971515⟩⟩,
  ⟨⟨6582025138892826229435286985233883642550018, 6582025138892826229435286985233883642550518⟩, ⟨-18533582732574050398197235369550469789, -18533582732574050398197235369550469788⟩⟩,
  ⟨⟨6583409222158764686861656555633341439664507, 6583409222158764686861656555633341439665007⟩, ⟨9591100554935438314608241331407665182, 9591100554935438314608241331407665183⟩⟩,
  ⟨⟨6584791392385716365673551281549362063391093, 6584791392385716365673551281549362063391593⟩, ⟨-4804032659967550550915955947785919975, -4804032659967550550915955947785919974⟩⟩,
  ⟨⟨6586171654854674776384790698814286884545474, 6586171654854674776384790698814286884545974⟩, ⟨2327843888993595207489611641927705887, 2327843888993595207489611641927705888⟩⟩,
  ⟨⟨6587550014824796088936364514310960872366163, 6587550014824796088936364514310960872366663⟩, ⟨-1090654721637823113100183352610362601, -1090654721637823113100183352610362600⟩⟩,
  ⟨⟨6588926477533519365912452968843267889028379, 6588926477533519365912452968843267889028879⟩, ⟨493825227171929173154562774599060605, 493825227171929173154562774599060606⟩⟩,
  ⟨⟨6590301048196685969410536549383028038668611, 6590301048196685969410536549383028038669111⟩, ⟨-215958065808011223428530613924718704, -215958065808011223428530613924718703⟩⟩,
  ⟨⟨6591673732008658148371471421535154227884700, 6591673732008658148371471421535154227885200⟩, ⟨91163843693287293742475850595066158, 91163843693287293742475850595066159⟩⟩,
  ⟨⟨6593044534142436813110100312122906778505615, 6593044534142436813110100312122906778506115⟩, ⟨-37125100232078320963954891687168412, -37125100232078320963954891687168410⟩⟩,
  ⟨⟨6594413459749778503722377131218973571147098, 6594413459749778503722377131218973571147598⟩, ⟨14575574435592099390908117825123263, 14575574435592099390908117825123264⟩⟩,
  ⟨⟨6595780513961311558981098583264493587113931, 6595780513961311558981098583264493587114431⟩, ⟨-5513189750098573071539338620854718, -5513189750098573071539338620854717⟩⟩,
  ⟨⟨6597145701886651492269148698785098306378104, 6597145701886651492269148698785098306378604⟩, ⟨2007654241443242833531951284888889, 2007654241443242833531951284888890⟩⟩,
  ⟨⟨6598509028614515581036664060616605733604926, 6598509028614515581036664060616605733605426⟩, ⟨-703322805047184352707769161568470, -703322805047184352707769161568469⟩⟩,
  ⟨⟨6599870499212836676206710057035072803447020, 6599870499212836676206710057035072803447520⟩, ⟨236837798044318152117237893438160, 236837798044318152117237893438161⟩⟩,
  ⟨⟨6601230118728876237892913439101078958819642, 6601230118728876237892913439101078958820142⟩, ⟨-76596011939727580938949850201437, -76596011939727580938949850201436⟩⟩]

private def cache23 : List SampleBasis := [
  ⟨⟨6602587892189336603732015574328852050388400, 6602587892189336603732015574328852050388900⟩, ⟨23769696771328901832636398616464, 23769696771328901832636398616465⟩⟩,
  ⟨⟨6603943824600472496074485968340635565746654, 6603943824600472496074485968340635565747152⟩, ⟨-7070979660864141233931695405083, -7070979660864141233931695405082⟩⟩,
  ⟨⟨6605297920948201774217158875080538335234480, 6605297920948201774217158875080538335234980⟩, ⟨2014279822243892169450346621083, 2014279822243892169450346621084⟩⟩,
  ⟨⟨6606650186198215437803319247173987939576435, 6606650186198215437803319247173987939576935⟩, ⟨-548853520128245321908063927567, -548853520128245321908063927566⟩⟩,
  ⟨⟨6608000625296086887457760110375697846689897, 6608000625296086887457760110375697846690397⟩, ⟨142877651592982662496744562177, 142877651592982662496744562178⟩⟩,
  ⟨⟨6609349243167380448667054003930414068072323, 6609349243167380448667054003930414068072823⟩, ⟨-35487579431851837652173037969, -35487579431851837652173037968⟩⟩,
  ⟨⟨6610696044717759164858618839634512883788855, 6610696044717759164858618839634512883789355⟩, ⟨8398060277254180468629789822, 8398060277254180468629789823⟩⟩,
  ⟨⟨6612041034833091865576105925839412619323689, 6612041034833091865576105925839412619324189⟩, ⟨-1890627393902587983707475631, -1890627393902587983707475630⟩⟩,
  ⟨⟨6613384218379559515593187608330308127381444, 6613384218379559515593187608330308127381944⟩, ⟨404233051036273674255906340, 404233051036273674255906341⟩⟩,
  ⟨⟨6614725600203760850752966726559840705994076, 6614725600203760850752966726559840705994576⟩, ⟨-81933967927488245838254020, -81933967927488245838254019⟩⟩,
  ⟨⟨6616065185132817306265962697136421862324054, 6616065185132817306265962697136421862324554⟩, ⟨15712064051367935458746806, 15712064051367935458746807⟩⟩,
  ⟨⟨6617402977974477243145942438754608971560669, 6617402977974477243145942438754608971561169⟩, ⟨-2844346828312008610240220, -2844346828312008610240219⟩⟩,
  ⟨⟨6618738983517219478409751560466456731199992, 6618738983517219478409751560466456731200492⟩, ⟨484901521268168907750512, 484901521268168907750513⟩⟩,
  ⟨⟨6620073206530356124614755358059265191299553, 6620073206530356124614755358059265191300053⟩, ⟨-77637235939852360168228, -77637235939852360168227⟩⟩,
  ⟨⟨6621405651764134744255513402866933928276123, 6621405651764134744255513402866933928276623⟩, ⟨11639061341762918350565, 11639061341762918350566⟩⟩,
  ⟨⟨6622736323949839824489879155604879981197809, 6622736323949839824489879155604879981198309⟩, ⟨-1628245879062658326711, -1628245879062658326710⟩⟩,
  ⟨⟨6624065227799893577613830475930778945926595, 6624065227799893577613830475930778945927095⟩, ⟨211740659310695152752, 211740659310695152753⟩⟩,
  ⟨⟨6625392368007956072653991595385406778375039, 6625392368007956072653991595385406778375539⟩, ⟨-25483784474529846272, -25483784474529846271⟩⟩,
  ⟨⟨6626717749249024703396995632710663929783095, 6626717749249024703396995632710663929783595⟩, ⟨2824261517349358829, 2824261517349358830⟩⟩,
  ⟨⟨6628041376179532998125552697127109979730317, 6628041376179532998125552697127109979730817⟩, ⟨-286534503853500409, -286534503853500408⟩⟩,
  ⟨⟨6629363253437448776282325771892941551865234, 6629363253437448776282325771892941551865734⟩, ⟨26428979113881571, 26428979113881572⟩⟩,
  ⟨⟨6630683385642371657234468705111804476164059, 6630683385642371657234468705111804476164559⟩, ⟨-2198050983845475, -2198050983845474⟩⟩,
  ⟨⟨6632001777395629926263941646697851122911337, 6632001777395629926263941646697851122911837⟩, ⟨163196394114475, 163196394114476⟩⟩,
  ⟨⟨6633318433280376762861483129488570880989238, 6633318433280376762861483129488570880989738⟩, ⟨-10683899210614, -10683899210613⟩⟩,
  ⟨⟨6634633357861685836355378747856769619159761, 6634633357861685836355378747856769619160261⟩, ⟨607130095111, 607130095112⟩⟩,
  ⟨⟨6635946555686646273859918166096994667596660, 6635946555686646273859918166096994667597160⟩, ⟨-29338446975, -29338446974⟩⟩,
  ⟨⟨6637258031284457005482669195652381380697189, 6637258031284457005482669195652381380697689⟩, ⟨1172159165, 1172159166⟩⟩,
  ⟨⟨6638567789166520491684414195118720282759199, 6638567789166520491684414195118720282759699⟩, ⟨-37172888, -37172887⟩⟩,
  ⟨⟨6639875833826535837640784424944365584408542, 6639875833826535837640784424944365584409042⟩, ⟨877308, 877309⟩⟩,
  ⟨⟨6641182169740591299410286658610646820256604, 6641182169740591299410286658610646820257104⟩, ⟨-13698, -13697⟩⟩,
  ⟨⟨6642486801367256186669537815285016228868372, 6642486801367256186669537815285016228868872⟩, ⟨106, 107⟩⟩]

def cachedBasis : List SampleBasis :=
  [cache0, cache1, cache2, cache3, cache4, cache5, cache6, cache7, cache8, cache9, cache10, cache11, cache12, cache13, cache14, cache15, cache16, cache17, cache18, cache19, cache20, cache21, cache22, cache23].flatten


def basisBlockAccept (start count : ℕ) : Bool :=
  (List.range count).all fun i => decide (cachedBasis.getD (start + i) default = sampleBasis (start + i))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock0 : basisBlockAccept 0 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock1 : basisBlockAccept 32 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock2 : basisBlockAccept 64 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock3 : basisBlockAccept 96 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock4 : basisBlockAccept 128 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock5 : basisBlockAccept 160 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock6 : basisBlockAccept 192 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock7 : basisBlockAccept 224 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock8 : basisBlockAccept 256 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock9 : basisBlockAccept 288 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock10 : basisBlockAccept 320 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock11 : basisBlockAccept 352 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock12 : basisBlockAccept 384 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock13 : basisBlockAccept 416 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock14 : basisBlockAccept 448 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock15 : basisBlockAccept 480 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock16 : basisBlockAccept 512 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock17 : basisBlockAccept 544 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock18 : basisBlockAccept 576 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock19 : basisBlockAccept 608 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock20 : basisBlockAccept 640 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock21 : basisBlockAccept 672 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock22 : basisBlockAccept 704 32 = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem basisBlock23 : basisBlockAccept 736 31 = true := by decide +kernel

def BasisChecked : Prop :=
  ∀ i : Fin 24, basisBlockAccept (32 * i.val) (min 32 (767 - 32 * i.val)) = true

set_option maxRecDepth 10000 in
theorem basis_checked : BasisChecked := by
  intro i
  fin_cases i
  · exact basisBlock0
  · exact basisBlock1
  · exact basisBlock2
  · exact basisBlock3
  · exact basisBlock4
  · exact basisBlock5
  · exact basisBlock6
  · exact basisBlock7
  · exact basisBlock8
  · exact basisBlock9
  · exact basisBlock10
  · exact basisBlock11
  · exact basisBlock12
  · exact basisBlock13
  · exact basisBlock14
  · exact basisBlock15
  · exact basisBlock16
  · exact basisBlock17
  · exact basisBlock18
  · exact basisBlock19
  · exact basisBlock20
  · exact basisBlock21
  · exact basisBlock22
  · exact basisBlock23

set_option maxRecDepth 10000 in
private theorem cached_length : cachedBasis.length = 767 := by decide +kernel

private theorem basis_row_agrees (j : ℕ) (hj : j < 767) :
    cachedBasis.getD j default = sampleBasis j := by
  let block : Fin 24 := ⟨j / 32, by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 32)).2
    omega⟩
  let offset := Nat.mod j 32
  have hIndex : 32 * block.val + offset = j := Nat.div_add_mod j 32
  have hOffset : offset < min 32 (767 - 32 * block.val) := by
    have hN : offset < 32 := Nat.mod_lt j (by decide)
    exact lt_min hN (by omega)
  have h := basis_checked block
  unfold basisBlockAccept at h
  rw [List.all_eq_true] at h
  have hRow := h offset (List.mem_range.mpr hOffset)
  exact of_decide_eq_true (by simpa only [hIndex] using hRow)

theorem cached_agrees : cachedBasis = (List.range 767).map sampleBasis := by
  apply List.ext_getElem
  · simp only [cached_length, List.length_map, List.length_range]
  · intro j hj _
    have hjB : j < 767 := by simpa only [cached_length] using hj
    have h := basis_row_agrees j hjB
    rw [List.getD_eq_getElem _ _ hj] at h
    simpa only [List.getElem_map, List.getElem_range] using h

structure FastRow where
  ell : ℤ
  weight : ℤ
  deriving Inhabited, DecidableEq

def F : ℤ := 10 ^ 20

def toFastRow (b : SampleBasis) : FastRow :=
  ⟨b.logarithm.lo, b.weighted.lo / 10 ^ 22⟩

def fastRows : List FastRow := cachedBasis.map toFastRow

def angle (q : ℕ) (r : FastRow) : ℤ := (-(q : ℤ) * r.ell) / 10 ^ 38

def fastSum (cis : ℤ → ℤ × ℤ) (rows : List FastRow) (q : ℕ) : ℤ × ℤ :=
  rows.foldl (fun acc r =>
    let z := cis (angle q r)
    (acc.1 + z.1 * r.weight, acc.2 + z.2 * r.weight)) (0, 0)

noncomputable def fastValue (z : ℤ × ℤ) : ℂ :=
  ⟨(z.1 : ℝ) / (F : ℝ), (z.2 : ℝ) / (F : ℝ)⟩

noncomputable def decode (z : ℤ × ℤ) : ℂ :=
  ⟨(z.1 : ℝ) / 10 ^ 40, (z.2 : ℝ) / 10 ^ 40⟩

noncomputable def rowWeight (j : ℕ) : ℝ :=
  realCoefficient j * (Real.sqrt (j + 1 : ℕ))⁻¹

def FastRow.Sound (r : FastRow) (j : ℕ) : Prop :=
  |(r.ell : ℝ) / 10 ^ 42 - Real.log (j + 1 : ℕ)| ≤ 1 / 10 ^ 37 ∧
  |(r.weight : ℝ) / (F : ℝ) - rowWeight j| ≤ 2 / 10 ^ 20 ∧
  |(r.ell : ℝ) / 10 ^ 42| ≤ 8 ∧ |(r.weight : ℝ) / (F : ℝ)| ≤ 2

def rowQuality (b : SampleBasis) : Bool :=
  decide (b.logarithm.hi - b.logarithm.lo ≤ 100000) &&
  decide (b.weighted.hi - b.weighted.lo ≤ 100000) &&
  decide (|b.logarithm.lo| ≤ 8 * 10 ^ 42) &&
  decide (|b.weighted.lo / 10 ^ 22| ≤ 2 * 10 ^ 20)

set_option maxRecDepth 30000 in
theorem cached_quality : cachedBasis.all rowQuality = true := by decide +kernel

theorem fastRows_eq : fastRows = (List.range 767).map (fun j => toFastRow (sampleBasis j)) := by
  rw [fastRows, cached_agrees, List.map_map]
  rfl

theorem fastRows_length : fastRows.length = 767 := by
  rw [fastRows_eq]
  simp only [List.length_map, List.length_range]

theorem fastRows_bounds (r : FastRow) (hr : r ∈ fastRows) :
    |(r.ell : ℝ) / 10 ^ 42| ≤ 8 ∧ |(r.weight : ℝ) / (F : ℝ)| ≤ 2 := by
  change r ∈ cachedBasis.map toFastRow at hr
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
  have hq := (List.all_eq_true.mp cached_quality) b hb
  simp only [rowQuality, Bool.and_eq_true, decide_eq_true_eq] at hq
  have hell : |(b.logarithm.lo : ℝ)| ≤ 8 * 10 ^ 42 := by exact_mod_cast hq.1.2
  have hweight : |((b.weighted.lo / 10 ^ 22 : ℤ) : ℝ)| ≤ 2 * 10 ^ 20 := by
    exact_mod_cast hq.2
  simp only [toFastRow, F, Int.cast_pow, Int.cast_ofNat]
  constructor
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 42)]
    exact (div_le_iff₀ (by positivity)).2 hell
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 20)]
    exact (div_le_iff₀ (by positivity)).2 hweight

end SmallSamples

end

section

open Finset Complex
open GoldbachChebyshevEndpoint.Accelerated
open GoldbachChebyshevEndpoint.Rounded

namespace SmallSamples

private theorem ediv_error (a b : ℤ) (hb : 0 < b) :
    |((a / b : ℤ) : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1 := by
  have hr0 : (0 : ℝ) ≤ ((a % b : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg a hb.ne'
  have hr1 : ((a % b : ℤ) : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast (Int.emod_lt_of_pos a hb).le
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have he := congrArg (fun z : ℤ => (z : ℝ)) (Int.mul_ediv_add_emod a b)
  push_cast at he
  have he' : ((a / b : ℤ) : ℝ) - (a : ℝ) / (b : ℝ) =
      -((a % b : ℤ) : ℝ) / (b : ℝ) := by
    apply (eq_div_iff hbR.ne').2
    field_simp
    nlinarith
  rw [he', abs_div, abs_neg, abs_of_nonneg hr0, abs_of_pos hbR]
  exact (div_le_one hbR).2 hr1

private theorem lower_error {b : Bounds} {x : ℝ} (h : b.Has x)
    (hw : b.hi - b.lo ≤ 100000) :
    |(b.lo : ℝ) / 10 ^ 42 - x| ≤ 1 / 10 ^ 37 := by
  have hwR : (b.hi : ℝ) - (b.lo : ℝ) ≤ 100000 := by exact_mod_cast hw
  unfold Bounds.Has at h
  norm_num [scale] at h
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

set_option maxHeartbeats 800000 in
theorem toFastRow_sound {b : SampleBasis} {j : ℕ}
    (hb : b.Sound j) (hq : rowQuality b = true) : (toFastRow b).Sound j := by
  simp only [rowQuality, Bool.and_eq_true, decide_eq_true_eq] at hq
  have hl := lower_error hb.1 hq.1.1.1
  have hw := lower_error hb.2 hq.1.1.2
  have hr := ediv_error b.weighted.lo (10 ^ 22) (by norm_num)
  simp only [Int.cast_pow, Int.cast_ofNat] at hr
  have hscaled : |(((b.weighted.lo / 10 ^ 22 : ℤ) : ℝ) / 10 ^ 20) -
      (b.weighted.lo : ℝ) / 10 ^ 42| ≤ 1 / 10 ^ 20 := by
    have he : (((b.weighted.lo / 10 ^ 22 : ℤ) : ℝ) / 10 ^ 20) -
        (b.weighted.lo : ℝ) / 10 ^ 42 =
        (((b.weighted.lo / 10 ^ 22 : ℤ) : ℝ) - (b.weighted.lo : ℝ) / 10 ^ 22) / 10 ^ 20 := by ring
    rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 20)]
    exact div_le_div_of_nonneg_right hr (by positivity)
  have hwt := abs_add_le
    ((((b.weighted.lo / 10 ^ 22 : ℤ) : ℝ) / 10 ^ 20) - (b.weighted.lo : ℝ) / 10 ^ 42)
    ((b.weighted.lo : ℝ) / 10 ^ 42 - rowWeight j)
  have hell : |(b.logarithm.lo : ℝ)| ≤ 8 * 10 ^ 42 := by exact_mod_cast hq.1.2
  have hweight : |((b.weighted.lo / 10 ^ 22 : ℤ) : ℝ)| ≤ 2 * 10 ^ 20 := by
    exact_mod_cast hq.2
  simp only [FastRow.Sound, toFastRow, F, Int.cast_pow, Int.cast_ofNat]
  refine ⟨hl, ?_, ?_, ?_⟩
  · change |(((b.weighted.lo / 10 ^ 22 : ℤ) : ℝ) / 10 ^ 20) - rowWeight j| ≤ _
    have he : (((b.weighted.lo / 10 ^ 22 : ℤ) : ℝ) / 10 ^ 20) -
        (b.weighted.lo : ℝ) / 10 ^ 42 +
        ((b.weighted.lo : ℝ) / 10 ^ 42 - rowWeight j) =
        (((b.weighted.lo / 10 ^ 22 : ℤ) : ℝ) / 10 ^ 20) - rowWeight j := by ring
    rw [he] at hwt
    change |(b.weighted.lo : ℝ) / 10 ^ 42 - rowWeight j| ≤ _ at hw
    linarith
  · change |(b.logarithm.lo : ℝ) / 10 ^ 42| ≤ 8
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 42)]
    exact (div_le_iff₀ (by positivity)).2 hell
  · change |((b.weighted.lo / 10 ^ 22 : ℤ) : ℝ) / 10 ^ 20| ≤ 2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 20)]
    exact (div_le_iff₀ (by positivity)).2 hweight

theorem fastRow_sound (j : ℕ) (hj : j < 767) :
    (toFastRow (sampleBasis j)).Sound j := by
  apply toFastRow_sound (sampleBasis_sound j)
  have hq := cached_quality
  rw [cached_agrees, List.all_eq_true] at hq
  exact hq _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

set_option maxHeartbeats 800000 in
private theorem angle_close {r : FastRow} {j q : ℕ} (hr : r.Sound j)
    (hq : q ≤ 8130000000000000000) :
    |((angle q r : ℤ) : ℝ) / (F : ℝ) -
      (-((q : ℝ) / 10000000000000000) * Real.log (j + 1 : ℕ))| ≤ 2 / 10 ^ 20 := by
  have hqr : (q : ℝ) / 10000000000000000 ≤ 1000 := by
    have hh : (q : ℝ) ≤ 8130000000000000000 := by exact_mod_cast hq
    linarith
  have hq0 : (0 : ℝ) ≤ (q : ℝ) / 10000000000000000 := by positivity
  have hround : |((angle q r : ℤ) : ℝ) - (-(q : ℝ) * r.ell) / 10 ^ 38| ≤ 1 := by
    have h := ediv_error (-(q : ℤ) * r.ell) (10 ^ 38) (by norm_num)
    norm_num [angle] at h ⊢
    exact h
  have hround' : |((angle q r : ℤ) : ℝ) / (F : ℝ) -
      (-((q : ℝ) / 10000000000000000) * ((r.ell : ℝ) / 10 ^ 42))| ≤ 1 / 10 ^ 20 := by
    have he : ((angle q r : ℤ) : ℝ) / (F : ℝ) -
        (-((q : ℝ) / 10000000000000000) * ((r.ell : ℝ) / 10 ^ 42)) =
        (((angle q r : ℤ) : ℝ) - (-(q : ℝ) * r.ell) / 10 ^ 38) / 10 ^ 20 := by
      unfold F
      ring
    rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 20)]
    exact div_le_div_of_nonneg_right hround (by positivity)
  have hlog : |(-((q : ℝ) / 10000000000000000) * ((r.ell : ℝ) / 10 ^ 42)) -
      (-((q : ℝ) / 10000000000000000) * Real.log (j + 1 : ℕ))| ≤ 1 / 10 ^ 34 := by
    rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg hq0]
    have hm := mul_le_mul hqr hr.1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1000)
    exact hm.trans_eq (by norm_num)
  have ht := abs_sub_le
    (((angle q r : ℤ) : ℝ) / (F : ℝ))
    (-((q : ℝ) / 10000000000000000) * ((r.ell : ℝ) / 10 ^ 42))
    (-((q : ℝ) / 10000000000000000) * Real.log (j + 1 : ℕ))
  linarith

set_option maxHeartbeats 800000 in
private theorem angle_bound {r : FastRow} {j q : ℕ} (hr : r.Sound j)
    (hq : q ≤ 8130000000000000000) : (angle q r).natAbs ≤ 9000 * 10 ^ 20 := by
  have hqr : (q : ℝ) ≤ 8130000000000000000 := by exact_mod_cast hq
  have hell := hr.2.2.1
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 42)] at hell
  have he : |((angle q r : ℤ) : ℝ) - (-(q : ℝ) * r.ell) / 10 ^ 38| ≤ 1 := by
    have h := ediv_error (-(q : ℤ) * r.ell) (10 ^ 38) (by norm_num)
    norm_num [angle] at h ⊢
    exact h
  have hp : |(-(q : ℝ) * r.ell) / 10 ^ 38| ≤ 8000 * 10 ^ 20 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg q),
      abs_of_pos (by norm_num : (0 : ℝ) < 10 ^ 38)]
    have hell' : |(r.ell : ℝ)| ≤ 8 * 10 ^ 42 := (div_le_iff₀ (by positivity)).1 hell
    have hh := mul_le_mul hqr hell' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 8130000000000000000)
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have ht := abs_sub_le (((angle q r : ℤ) : ℝ)) ((-(q : ℝ) * r.ell) / 10 ^ 38) 0
  simp only [sub_zero] at ht
  have hb : |((angle q r : ℤ) : ℝ)| ≤ (9000 * 10 ^ 20 : ℝ) := by linarith
  have hz : |angle q r| ≤ (9000 * 10 ^ 20 : ℤ) := by exact_mod_cast hb
  have hn : ((angle q r).natAbs : ℤ) ≤ (9000 * 10 ^ 20 : ℤ) := by
    simpa only [Int.natCast_natAbs] using hz
  exact_mod_cast hn

private theorem exp_phase_lipschitz (a b : ℝ) :
    ‖Complex.exp (I * (a : ℂ)) - Complex.exp (I * (b : ℂ))‖ ≤ |a - b| := by
  have he : Complex.exp (I * (a : ℂ)) - Complex.exp (I * (b : ℂ)) =
      Complex.exp (I * (b : ℂ)) * (Complex.exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa only [Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b))

def CisSound (cis : ℤ → ℤ × ℤ) : Prop :=
  ∀ a : ℤ, a.natAbs ≤ 9000 * 10 ^ 20 →
    ‖fastValue (cis a) - Complex.exp (I * (((a : ℝ) / (F : ℝ) : ℝ) : ℂ))‖ ≤
      4 / 10 ^ 16

private theorem norm_triangle (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

private theorem phase_error (cis : ℤ → ℤ × ℤ) (hc : CisSound cis)
    {r : FastRow} {j q : ℕ} (hr : r.Sound j) (hq : q ≤ 8130000000000000000) :
    ‖fastValue (cis (angle q r)) -
      Complex.exp (I * ((-((q : ℝ) / 10000000000000000) * Real.log (j + 1 : ℕ) : ℝ) : ℂ))‖ ≤
      401 / 10 ^ 18 := by
  have h₁ := hc (angle q r) (angle_bound hr hq)
  have h₂ := (exp_phase_lipschitz (((angle q r : ℤ) : ℝ) / (F : ℝ))
    (-((q : ℝ) / 10000000000000000) * Real.log (j + 1 : ℕ))).trans (angle_close hr hq)
  have ht := norm_triangle (fastValue (cis (angle q r)))
    (Complex.exp (I * ((((angle q r : ℤ) : ℝ) / (F : ℝ) : ℝ) : ℂ)))
    (Complex.exp (I * ((-((q : ℝ) / 10000000000000000) * Real.log (j + 1 : ℕ) : ℝ) : ℂ)))
  linarith

noncomputable def fastTerm (cis : ℤ → ℤ × ℤ) (q : ℕ) (r : FastRow) : ℂ :=
  fastValue (cis (angle q r)) * (((r.weight : ℝ) / (F : ℝ) : ℝ) : ℂ)

private theorem term_error (cis : ℤ → ℤ × ℤ) (hc : CisSound cis)
    {r : FastRow} {j q : ℕ} (hr : r.Sound j) (hq : q ≤ 8130000000000000000) :
    ‖fastTerm cis q r - coefficient j *
      natPower (samplePoint ((q : ℝ) / 10000000000000000)) (j + 1)‖ ≤ 1 / 10 ^ 15 := by
  let z := Complex.exp (I * ((-((q : ℝ) / 10000000000000000) * Real.log (j + 1 : ℕ) : ℝ) : ℂ))
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hp := phase_error cis hc hr hq
  have hrep : coefficient j * natPower (samplePoint ((q : ℝ) / 10000000000000000)) (j + 1) =
      z * (rowWeight j : ℂ) := by
    rw [natPower_sample (by omega)]
    unfold coefficient rowWeight realCoefficient z
    push_cast
    ring
  rw [hrep]
  have he : fastTerm cis q r - z * (rowWeight j : ℂ) =
      (fastValue (cis (angle q r)) - z) * (((r.weight : ℝ) / (F : ℝ) : ℝ) : ℂ) +
        z * ((((r.weight : ℝ) / (F : ℝ) - rowWeight j : ℝ)) : ℂ) := by
    unfold fastTerm
    push_cast
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hz, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hm := mul_le_mul hp hr.2.2.2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 401 / 10 ^ 18)
  linarith [hr.2.1]

end SmallSamples


namespace SmallSamples

private theorem decode_step (cis : ℤ → ℤ × ℤ) (q : ℕ) (r : FastRow) (a : ℤ × ℤ) :
    decode (a.1 + (cis (angle q r)).1 * r.weight,
      a.2 + (cis (angle q r)).2 * r.weight) = decode a + fastTerm cis q r := by
  apply Complex.ext <;> simp [decode, fastTerm, fastValue, F, Complex.mul_re, Complex.mul_im] <;> ring

private theorem decode_fold (cis : ℤ → ℤ × ℤ) (q : ℕ) (rows : List FastRow) (a : ℤ × ℤ) :
    decode (rows.foldl (fun acc r =>
      let z := cis (angle q r)
      (acc.1 + z.1 * r.weight, acc.2 + z.2 * r.weight)) a) =
      decode a + (rows.map (fastTerm cis q)).sum := by
  induction rows generalizing a with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, decode_step]
    exact add_assoc _ _ _

private theorem list_sum_range (g : ℕ → ℂ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ j ∈ range n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]
    simp

private theorem fastSum_map (cis : ℤ → ℤ × ℤ) (q n : ℕ) (f : ℕ → FastRow) :
    decode (fastSum cis ((List.range n).map f) q) =
      ∑ j ∈ range n, fastTerm cis q (f j) := by
  rw [fastSum, decode_fold, List.map_map]
  have hz : decode (0, 0) = 0 := by apply Complex.ext <;> simp [decode]
  rw [hz, zero_add]
  exact list_sum_range (fun j => fastTerm cis q (f j)) n

set_option maxRecDepth 10000 in
theorem fastSum_error (cis : ℤ → ℤ × ℤ) (hc : CisSound cis) (q : ℕ)
    (hq : q ≤ 8130000000000000000) :
    ‖decode (fastSum cis fastRows q) -
      explicitApprox (samplePoint ((q : ℝ) / 10000000000000000))‖ ≤ 3 / 10 ^ 12 := by
  rw [fastRows_eq, fastSum_map, explicitApprox_eq_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range 767, (1 / 10 ^ 15 : ℝ) := by
      exact sum_le_sum fun j hj => term_error cis hc (fastRow_sound j (mem_range.mp hj)) hq
    _ ≤ 3 / 10 ^ 12 := by norm_num

theorem fastSum_eta_error (cis : ℤ → ℤ × ℤ) (hc : CisSound cis) (q : ℕ)
    (hq : q ≤ 8130000000000000000) :
    ‖decode (fastSum cis fastRows q) -
      etaDenominator (samplePoint (G6HeightData.ordinate q)) *
        riemannZeta (samplePoint (G6HeightData.ordinate q))‖ ≤ 4 / 10 ^ 12 := by
  have ha := fastSum_error cis hc q hq
  have him : (samplePoint (G6HeightData.ordinate q)).im =
      (q : ℝ) / 10000000000000000 := by simp [samplePoint, G6HeightData.ordinate]
  have ht : |(samplePoint (G6HeightData.ordinate q)).im| ≤ 813 := by
    have hqr : (q : ℝ) ≤ 8130000000000000000 := by exact_mod_cast hq
    rw [him, abs_of_nonneg (by positivity)]
    linarith
  have he := CriticalEtaSmall.etaApprox_error (samplePoint (G6HeightData.ordinate q))
    (by norm_num [samplePoint]) ht
  have htri := norm_triangle (decode (fastSum cis fastRows q))
    (explicitApprox (samplePoint (G6HeightData.ordinate q)))
    (etaDenominator (samplePoint (G6HeightData.ordinate q)) *
      riemannZeta (samplePoint (G6HeightData.ordinate q)))
  rw [norm_sub_rev (explicitApprox _)] at htri
  change ‖etaDenominator (samplePoint (G6HeightData.ordinate q)) *
      riemannZeta (samplePoint (G6HeightData.ordinate q)) -
      explicitApprox (samplePoint (G6HeightData.ordinate q))‖ ≤ _ at he
  change ‖decode (fastSum cis fastRows q) -
      explicitApprox (samplePoint (G6HeightData.ordinate q))‖ ≤ _ at ha
  linarith

theorem samples_of_fast_bounds (cis : ℤ → ℤ × ℤ) (hc : CisSound cis) (q : ℕ)
    (hq : q + 100000000 ≤ 8130000000000000000)
    (hsmall : ‖decode (fastSum cis fastRows q)‖ ≤ (1 / 1000000000000 : ℝ))
    (hlarge : (1 / 100000000 : ℝ) ≤ ‖decode (fastSum cis fastRows (q + 100000000))‖) :
    let c := samplePoint (G6HeightData.ordinate q)
    ‖etaDenominator c * riemannZeta c‖ ≤ (1 / 100000000000 : ℝ) ∧
      (1 / 1000000000 : ℝ) ≤
        ‖etaDenominator (c + (1 / 100000000 : ℂ) * I) *
          riemannZeta (c + (1 / 100000000 : ℂ) * I)‖ := by
  have h₁ := fastSum_eta_error cis hc q (by omega)
  have h₂ := fastSum_eta_error cis hc (q + 100000000) hq
  have ht₁ := norm_sub_norm_le
    (etaDenominator (samplePoint (G6HeightData.ordinate q)) *
      riemannZeta (samplePoint (G6HeightData.ordinate q)))
    (decode (fastSum cis fastRows q))
  rw [norm_sub_rev] at ht₁
  have ht₂ := norm_sub_norm_le
    (decode (fastSum cis fastRows (q + 100000000)))
    (etaDenominator (samplePoint (G6HeightData.ordinate (q + 100000000))) *
      riemannZeta (samplePoint (G6HeightData.ordinate (q + 100000000))))
  have hshift : samplePoint (G6HeightData.ordinate (q + 100000000)) =
      samplePoint (G6HeightData.ordinate q) + (1 / 100000000 : ℂ) * I := by
    unfold samplePoint G6HeightData.ordinate
    push_cast
    ring
  dsimp only
  constructor
  · linarith
  · rw [hshift] at ht₂ h₂
    linarith

end SmallSamples

end

section

namespace G6SampleBound

noncomputable def decode (z : ℤ × ℤ) : ℂ :=
  ⟨(z.1 : ℝ) / 10^(40:ℕ), (z.2 : ℝ) / 10^(40:ℕ)⟩

def normSq (z : ℤ × ℤ) : ℤ := z.1*z.1 + z.2*z.2

def small (z : ℤ × ℤ) : Bool := decide (normSq z ≤ 10^(56:ℕ))
def large (z : ℤ × ℤ) : Bool := decide (10^(64:ℕ) ≤ normSq z)

private theorem norm_decode_sq (z : ℤ × ℤ) :
    ‖decode z‖^2 = (normSq z : ℝ) / 10^(80:ℕ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold decode normSq
  push_cast
  ring

theorem small_sound (z : ℤ × ℤ) (h : small z = true) : ‖decode z‖ ≤ 1e-12 := by
  have hh : normSq z ≤ 10^(56:ℕ) := of_decide_eq_true h
  have hr : (normSq z : ℝ) ≤ 10^(56:ℕ) := by exact_mod_cast hh
  have hn := norm_decode_sq z
  nlinarith only [hn, hr, norm_nonneg (decode z)]

theorem large_sound (z : ℤ × ℤ) (h : large z = true) : 1e-8 ≤ ‖decode z‖ := by
  have hh : 10^(64:ℕ) ≤ normSq z := of_decide_eq_true h
  have hr : (10:ℝ)^(64:ℕ) ≤ (normSq z : ℝ) := by exact_mod_cast hh
  have hn := norm_decode_sq z
  nlinarith only [hn, hr, norm_nonneg (decode z)]

end G6SampleBound

end

section

namespace G6Batch

private def packedBlock (k : ℕ) : ℕ :=
  (if k < 512 then (if k < 256 then (if k < 128 then 0xbcf44a3ac475531c6bdb4f7d4524fac47bbc93115de3f24b4ecbe146ab595feb0dc7bc31430afa2abe945be73446a01ad9eadebbcee0335a838df6ebed184078cd815e00bb6be9c9c6d5a6e79bf2f28a5ab2cacf63bb0860c26d1708fe4bf8c315d4ecaba787baa44612e50049505bfe89d48ea7c6ef76ba3f9ab22dae992bfc0446b8473ed39effb9da5f98ab4256109c09f9b2d65dc74192b97495c0247a28c2fc0fa2b62c24c49b04b90e3e23c04ab965dc1541b4514acdf5f9b8a759c00372fe878c1ad69f67403ac666b83fe992ce0d2d1dcc206169a850f04b1bb7d7ee9b591c4f70ac25e20567c65cd9edb76f69da341688febc2b5865120935829fb7065c51426c0d6bcc30c47b2cc2f5b551b69cc703b90ad0948c36263a56ff2099ccb632aaf61bdef5e8bc3b7d95494c43c596b5c8092e3b5005367c40ca7ed5dcbaff66b55ce2b331baeb183c460ce9e8a734bf19b4f1388d60e8cb3f6c4b44c98786f719eab4850bc66f82aaddec507210d25be4cb5ab4185d694681f9777c5594b3032a420bb6b3ab2e820e9dfe6c8c5aaca36e3a38e5e5b33d801e2db631978c5fb9d582371cbeb5b2cf534c4439855cec64bc3cc84e6cc085b260a91c2a8aa8969c69b3cce44e94dec6b1f1829eee6146c98c6ea07994c56d2573b181e0e6d0284d1d5c738236b31e770943b111c50740593a939c7858f833c0d86df0b0a13014dcd48204ec7d24b2262d1418a7b03023256e3704708c81e558b51a7f453cafbe9f4fe52caa327c869ae0269474157faf4ca5ac57c021bb5c8b453cdc1740929faeda3753fea7ca6bfc8fe46352acd1f941ae675561328fd23e8c94784823091c097fadf400ef69618cec3c9900e001a63c14c9ad803b1b33880b47bc9d7e1fbee0578433ad0c05023931f988eca1effc471135926eac975fc33790cb4f1ca6566aa2ab93f54fac224c7dfe153c24bcaab15ff65636337fabaccc536ba92b55bcaf00d18306af6380ab36e0656be6d9f17cb344b4a61be611fcaac089d6f44d91d65cb77cfed978520de9aa49c9cc0173bcac6cbba9a5b39bf3d9c7a9d2a169943671ba2cbfca9ee7be0581e5a95b11d5aee681854cc3dfe045e6649847a8e31c37527306375cc7e95fbb06b5177ba86ac1b67b917fc3cccbe71351133cee5aa7f2037c1fe382d39ccfd8f12f1b77f758a778e2b22b1a0180fcd3beef9962641ec3a6ff60837c1634f22cd79904f176857c02a6857e1be2082ee9acdb6727b649a22287a60b3ca8198b1a672cdf294e8448356ff0a5909d55c9bf327aece2df7015709a9d71a515a153816176716ce689834169ee5b67a49a49d0b3e122850cea277efd9aa73e96a41e97fdb672f446ecedb95a5d3ee4c759a3a28d0bbd2241f68cf13f0c917e74cbb5a3262a2cd7dfec050cf4b88ce9828f0df8a2a97093ef8f30064cf825d2d28b46ca48a22c6174c31064569cfb86d5d804b20637a1aefe03e449a3c28cfedb8da39bc66e2ba1314776b52d70812d0223f1fd52eb8d1da0b33f0364bf55d86d055ffacb96422bf6a034e5e0ec168fc63d088fa0134fa0a6729fb63d470b5ec00f7d0bb2d9f7fa44044b9f37466e46d6b819bd0ec9a0bbb635a6049eb8028fe3cd5ef99d11d3ecbf5b6555859e3872e5e59cbb247d14d1b6828c778b619db898ab0aa32738cd17c2f6a3c947ba5d9d38751ac93ab954ad1aa7a5e0811e73929cb809714caee476bd1d7fbd15249b36369c3756eb72305b6a3d204b353d3751bede9bb65ec6c5c73cc2cd230a0773611aaaba9b3522417f438f70fd25bc2cf17f1744209ab3a29a7f2c177d6d28619f10b4684e5b9a31e1114bab8a7aad2afa57497a97a78c99afdee60d7c2b44ad2d864f33b1b49816992d9d598cd1d4a59d30058086b022a7de98ab1dad2e427a7e7d3277e519521ad25298286122efad29136d34dd76e208def30097a568fd651f8a20fd37362ff6e99f45379722367fb5b9f7626d39820a8dbc11d1ed969ecaed989222351d3bc100fc08bba7ef961b278b519458080d3df30db726ebbb1d95974d9dae636b4a8d40182b544a67482695133e6a033748900d4230548890c79b1c948efb3627ba3fa2cd443b84290e8917d1940a854873e50841ad4639b52adbcb63d29385dde7bcd98a48dd482ae2a320c292839301065b51bc71089d4a0f07c721d934ad927bffeaf88d918f3d4be61fec4b832d8c91f6cbdeeaff2baf9d4db026883dc1302e91716b7fd34c0d8f2d4f6d1730d754c8c390ebe016c90ca189fd511ced9c40a4d63090662aed4e0aee3dad52bfa5a0f65259078fe04d4d4b15908ead54553b35d37d7dce8f5a48810cd1b77e2d55ddaa721bbac9378ed41dd3408c29a8bd5758ef8d84b84dbd8e4dce8ef1095c48cd58c706e03f92d2d28dc75bff8354a39a7d5a27ece301dad6a08d40c770b38e847f3d5b7b9e2f0e4954148cba122e91ba2f43dd5cc2177e3d2437c18c333d857e8a2b6bfd5dfb55ab04526ed68bac4ac2282c3c687d5f2755b07f1f7c4e8b253b3187148720ed604614aa75ae811d8a9e1020dac800389d61578fd5641ca5078a16cadda6a62afb4d625bc48e8152ce7e898f6cb5aeb230dd8d6352b053c58698ba8907f6f6f45b597f7d643c50c3f06a77fb88806aefb344eb226d6518a39e8f0cfcb087f8c9ee5e0d7b81dd65e7a6c401672706877115419b15b9035d66a958357f99bd2e86e94e384146b4312d675db6151ed997698661762154d7b1750d6804bea5d60ad5ad85d98e4c04138b09dd689e704b820af39885519807a41dab1b1d692ac98ae9a9b00884c994a3adb6a60bcd69a9c909c150be948441856fba007cdd1d6a1b6d8eae5a39e783b96bbb7f428fb03d6a7fb6014a15ceb0833148d6cdad485e0d6ad6a16a247c97c982a91e118c1d85201d6b202ef2c693a4d38220ecbbb4dfcb483d6b5c5de5b47d257b8198b62552734a02dd6b8b2dae6f38343981107b9e7c4cb5220d6bac9dd9760f3c4c80883e775398ffef0d6bc0ae1447b4f75a80000000000000000d6bc75e2d63100000 else 0xd6bc0ae1447b4f75a80883e775398ffef6d6bac9dd9760f3c4c81107b9e7c4cb5226d6b8b2dae6f3834398198b62552734a033d6b5c5de5b47d257b8220ecbbb4dfcb489d6b202ef2c693a4d382a91e118c1d85207d6ad6a16a247c97c9833148d6cdad485e6d6a7fb6014a15ceb083b96bbb7f428fb09d6a1b6d8eae5a39e78441856fba007cdd7d69a9c909c150be9484c994a3adb6a60c2d692ac98ae9a9b00885519807a41dab1b7d689e704b820af39885d98e4c04138b0a3d6804bea5d60ad5ad8661762154d7b1756d675db6151ed9976986e94e384146b4318d66a958357f99bd2e877115419b15b903bd65e7a6c40167270587f8c9ee5e0d7b823d6518a39e8f0cfcaf88806aefb344eb22cd643c50c3f06a77fa8907f6f6f45b597fdd6352b053c58698b9898f6cb5aeb230dded625bc48e8152ce7d8a16cadda6a62afbad61578fd5641ca5068a9e1020dac80038fd604614aa75ae811c8b253b31871487214d5f2755b07f1f7c4d8bac4ac2282c3c68dd5dfb55ab04526ed58c333d857e8a2b6c5d5cc2177e3d2437c08cba122e91ba2f443d5b7b9e2f0e4954138d40c770b38e847f9d5a27ece301dad69e8dc75bff8354a39add58c706e03f92d2d08e4dce8ef1095c492d5758ef8d84b84dbb8ed41dd3408c29a91d55ddaa721bbac9358f5a48810cd1b77e8d54553b35d37d7dcc8fe04d4d4b15908f0d52bfa5a0f652590590662aed4e0aee3e0d511ced9c40a4d62e90ebe016c90ca18a5d4f6d1730d754c8c191716b7fd34c0d8f8d4db026883dc1302c91f6cbdeeaff2baffd4be61fec4b832d8a927bffeaf88d918f9d4a0f07c721d934ab9301065b51bc7108fd482ae2a320c292819385dde7bcd98a493d4639b52adbcb63d0940a854873e508420d443b84290e8917cf948efb3627ba3fa32d4230548890c79b1a95133e6a033748906d40182b544a67482495974d9dae636b4aed3df30db726ebbb1b961b278b519458086d3bc100fc08bba7ed969ecaed989222357d39820a8dbc11d1eb9722367fb5b9f762cd37362ff6e99f453597a568fd651f8a215d34dd76e208def2fe98286122efad2913cd3277e519521ad25098ab1dad2e427a7edd30058086b022a7dc992d9d598cd1d4a5fd2d864f33b1b4981499afdee60d7c2b450d2afa57497a97a78a9a31e1114bab8a7b0d28619f10b4684e599ab3a29a7f2c177dcd25bc2cf17f17441e9b3522417f438f715d230a0773611aaab89bb65ec6c5c73cc31d204b353d3751bedc9c3756eb72305b6a8d1d7fbd15249b36349cb809714caee4770d1aa7a5e0811e73909d38751ac93ab954fd17c2f6a3c947ba5b9db898ab0aa327391d14d1b6828c778b5f9e3872e5e59cbb24cd11d3ecbf5b6555839eb8028fe3cd5ef9ed0ec9a0bbb635a6029f37466e46d6b81a0d0bb2d9f7fa4404499fb63d470b5ec00fcd088fa0134fa0a670a034e5e0ec168fc68d055ffacb96422bf4a0b33f0364bf55d8bd0223f1fd52eb8d1ba1314776b52d70817cfedb8da39bc66e29a1aefe03e449a3c2dcfb86d5d804b20635a22c6174c3106456ecf825d2d28b46ca46a2a97093ef8f30069cf4b88ce9828f0df6a3262a2cd7dfec055cf13f0c917e74cbb3a3a28d0bbd2241f6ccedb95a5d3ee4c757a41e97fdb672f4472cea277efd9aa73e94a49a49d0b3e122854ce689834169ee5b65a515a15381617671ace2df7015709a9d6fa5909d55c9bf327b2cdf294e8448356feea60b3ca8198b1a676cdb6727b649a22285a6857e1be2082ee9dcd79904f176857c00a6ff60837c1634f25cd3beef9962641ec1a778e2b22b1a01812ccfd8f12f1b77f756a7f2037c1fe382d3cccbe71351133cee58a86ac1b67b917fc3fcc7e95fbb06b51779a8e31c37527306378cc3dfe045e6649845a95b11d5aee681857cbfca9ee7be0581e3a9d2a169943671ba5cbba9a5b39bf3d9c5aa49c9cc0173bcac9cb77cfed978520de7aac089d6f44d91d68cb344b4a61be611faab36e0656be6d9f1acaf00d18306af637eabaccc536ba92b55ecaab15ff65636337dac224c7dfe153c24eca6566aa2ab93f54dac975fc33790cb4f4ca1effc471135926cad0c05023931f9891c9d7e1fbee0578431ad803b1b33880b47ec9900e001a63c14c7adf400ef69618cec6c94784823091c097dae675561328fd23ebc8fe46352acd1f93faeda3753fea7ca6c2c8b453cdc1740929daf4ca5ac57c021bb8c869ae0269474157dafbe9f4fe52caa32ac81e558b51a7f453ab03023256e370470bc7d24b2262d1418a5b0a13014dcd482051c7858f833c0d86deeb111c50740593a93cc738236b31e770941b181e0e6d0284d1d8c6ea07994c56d2571b1f1829eee6146c9bc69b3cce44e94dec4b260a91c2a8aa896cc64bc3cc84e6cc083b2cf534c4439855d1c5fb9d582371cbeb3b33d801e2db63197bc5aaca36e3a38e5e3b3ab2e820e9dfe6cbc5594b3032a420bb4b4185d694681f977ac507210d25be4cb58b4850bc66f82aade1c4b44c98786f719e8b4f1388d60e8cb3f9c460ce9e8a734bf17b55ce2b331baeb186c40ca7ed5dcbaff64b5c8092e3b500536ac3b7d95494c43c594b632aaf61bdef5e8ec36263a56ff2099cab69cc703b90ad094bc30c47b2cc2f5b54fb7065c51426c0d6bfc2b5865120935829db76f69da341688feec25e20567c65cd9ebb7d7ee9b591c4f70dc206169a850f04b19b83fe992ce0d2d1dfc1ad69f67403ac664b8a759c00372fe87bc1541b4514acdf5f7b90e3e23c04ab9660c0fa2b62c24c49b02b97495c0247a28c32c09f9b2d65dc74190b9da5f98ab425610cc0446b8473ed39efdba3f9ab22dae992c2bfe89d48ea7c6ef74baa44612e50049507bf8c315d4ecaba785bb0860c26d1708fe6bf2f28a5ab2cacf61bb6be9c9c6d5a6e7bbed184078cd815dfebbcee0335a838df70be73446a01ad9eadcbc31430afa2abe947be146ab595feb0dc5bc93115de3f24b4eebdb4f7d4524fac479bcf44a3ac475531c8bd54ecb1b916736b9bd54ecb1b916736bb) else (if k < 384 then 0xbdb4f7d4524fac481430bb5c53b8aace3ebe146ab595feb0dcd436ceea21c0db4b18be73446a01ad9eae443cebcf505d5416bfbed184078cd815e0644311fcca57c72096bf2f28a5ab2cacf6944941636392a5918cbf8c315d4ecaba78d44f79f3d92e8f7021bfe89d48ea7c6ef7c455bb9ed1affb6b00c0446b8473ed39f0545c0654dd25166d46c09f9b2d65dc741984625a06754bda9efcc0fa2b62c24c49b0a468b6a3fdb85d73d6c1541b4514acdf5ff46f1c1dc3fb5469a8c1ad69f67403ac66c4758a63ffc8d0178dc206169a850f04b2147c0166d31f2d2e29c25e20567c65cd9f348281164a6e3b08fbc2b586512093582a548909625cbe97701ac30c47b2cc2f5b55748f9a3aebd93f2949c36263a56ff2099d2496338fc46f52f6bdc3b7d95494c43c59c49cd5509e4210a17ac40ca7ed5dcbaff6c4a37f6d1c4affac9ec460ce9e8a734bf1e4aa31d4cce4514e82c4b44c98786f719ef4b0ec7729f1734c0fc507210d25be4cb5f4b7af439907d55227c5594b3032a420bbb4be7a296b97e0688ec5aaca36e3a38e5ea4c54d17df1620193dc5fb9d582371cbeba4cc27fe1d249ce68dc64bc3cc84e6cc08a4d30acb3bbc67aa37c69b3cce44e94decb4d9f56e3d5755769cc6ea07994c56d25784e0e7d61119eb936dc738236b31e7709484e7e1f192fd7b2e30c7858f833c0d86df54eee3af8bfa6c56ccc7d24b2262d1418ac4f5ecfeb232b7dfb7c81e558b51a7f45414fcfdcda91c8fb8fdc869ae02694741584504160b01ad355cdec8b453cdc174092a450b35a53a83fde450c8fe46352acd1f9465125c8ac015835946c94784823091c09845198aa9ecd702dc1ec9900e001a63c14ce520bff10969e73143c9d7e1fbee0578438527fc4e4cc77f4b8bca1effc471135927352f3fafdc6ce06778ca6566aa2ab93f5545368a03cc86f34b15caab15ff65636338453ddb38201eac3dbbcaf00d18306af6385545333ac9456d4aabcb344b4a61be6120154c91f9a9419260efcb77cfed978520dee553f76290bb26e2a1cbba9a5b39bf3d9cc55b63633fe8c43540cbfca9ee7be0581ea562d5e966bc98e464cc3dfe045e664984b56a4ee2a51197e7b2cc7e95fbb06b5177f571ce3c8ad8cf9c91ccbe71351133cee5e57953e49846e803caccfd8f12f1b77f75c580dfc83e01c7d2cdcd3beef9962641ec758871d4dd4e5fe7f7cd79904f176857c0659009f7c83e9cb0e4cdb6727b649a2228b597a81e41df7d116ccdf294e8448356ff459f4c357e674e5994ce2df7015709a9d755a6f62aa3640cd858ce689834169ee5b6a5aea5eac7e9e898f0cea277efd9aa73e995b65b62f4c1edd7b6cedb95a5d3ee4c75c5be16802498d0bb98cf13f0c917e74cbb85c5d72f442ddbe09ecf4b88ce9828f0dfb5cd9d5d3282013fb6cf825d2d28b46ca4b5d568f6c1070cffa2cfb86d5d804b2063a5dd39e8b3cef9ba9dcfedb8da39bc66e2e5e5101fc1bb65c3ded0223f1fd52eb8d205eceb8894ad28f7f4d055ffacb96422bf95f4cc0fc9b40aa280d088fa0134fa0a6755fcb1a1f13e9703a3d0bb2d9f7fa44044e6049c2b8f4a13ff0fd0ec9a0bbb635a60760c8b991b92947e6bd11d3ecbf5b6555886147fd701c32a106dd14d1b6828c778b6461c78d1a1a6344dbfd17c2f6a3c947ba6062476754f55cd8c7ad1aa7a5e0811e739562c78ae536c546abcd1d7fbd15249b36396347f68eb3511b89bd204b353d3751bee163c8a9148dcfa4963d230a0773611aaabd6449a1393a38c33dad25bc2cf17f17442364caddbe80bc708f7d28619f10b4684e5e654c5d6580d3e8830d2afa57497a97a78f65ce1eeeb4547585cd2d864f33b1b4981966502119f283d4bbcd30058086b022a7e166d262a6732e2b5add3277e519521ad2556754e252d1bd8581fd34dd76e208def30367d79edd1052d6ed0d37362ff6e99f453a685a97029ae075df7d39820a8dbc11d1f068ddc9804a46089e0d3bc100fc08bba7f269613512676dddcb5d3df30db726ebbb2069e4d874ae6ba7f86d40182b544a6748296a68b262519c94b5ed4230548890c79b1f6aecc195fcc8b7706d443b84290e8917d46b7104c9d845c05dad4639b52adbcb63d56bf57ab78c1af7becd482ae2a320c292866c7a2218432675b79d4a0f07c721d934b06cfef9a4ae438ef7dd4be61fec4b832d8e6d84001507726e713d4db026883dc130306e0934211500d450dd4f6d1730d754c8c56e8e94802cb3f2714d511ced9c40a4d6326f141fe936f35e767d52bfa5a0f65259096f99d512b1f511c2cd54553b35d37d7dd0701fb2b2b4ea6f71cd55ddaa721bbac93970a5b77ef32e48824d5758ef8d84b84dbf712be22cbf73d657bd58c706e03f92d2d471b231710ef6a3b7ad5a27ece301dad6a27238a4007cab5c65fd5b7b9e2f0e49541672bf388f4c717b813d5cc2177e3d2437c37345edd16e45d0bc9d5dfb55ab04526ed873ccc27a8175d4947d5f2755b07f1f7c507453b53dd7d3c397fd604614aa75ae811f74dac4ce78eb78df8d61578fd5641ca5097561efdf2537ffc7dd625bc48e8152ce8075e935225959d5052d6352b053c58698bc7670934a514dcf22ed643c50c3f06a77fd76f809090ba4a680fd6518a39e8f0cfcb2777f95104cbb14de0d65e7a6c40167270878073611a1f2847e9d66a958357f99bd30788eeabe64ea46fd1d675db6151ed9976a7916b1c7beb94bcf4d6804bea5d60ad5ae799e89deab284e8b6d689e704b820af3997a2671b3fbec74f69d692ac98ae9a9b0097aae67f85be254e55d69a9c909c150be957b366b5c524959f4ad6a1b6d8eae5a39e87bbe7a9045ff83235d6a7fb6014a15ceb17c46944480bd70503d6ad6a16a247c97ca7cceb7293252b7a26d6b202ef2c693a4d47d56e1ee73e27ae05d6b5c5de5b47d257c7ddf13444b2034b83d6b8b2dae6f38343a7e6749daad8cb5fd9d6bac9dd9760f3c4d7eef846183b34ade6d6bc0ae1447b4f75a7f77c188ac6700116d6bc75e2d6310000080000000000000006 else 0x80883e775398ffefe2943f51ebb84b08a681107b9e7c4cb522e29453622689f0c3b48198b62552734a03b29474d25190c7cbc78220ecbbb4dfcb491294a3a21a4b82da8582a91e118c1d8520f294dfd10d396c5b2d833148d6cdad485ee295295e95db83683783b96bbb7f428fb112958049feb5ea31508441856fba007cddf295e4927151a5c61984c994a3adb6a60ca2965636f63eaf416c85519807a41dab1bf296d5367516564ff885d98e4c04138b0ab297618fb47df50c688661762154d7b175e297fb415a29f52a5386e94e384146b4320298a249eae1266897877115419b15b904329956a7ca806642d287f8c9ee5e0d7b82b29a18593bfe98d8fb88806aefb344eb23429ae75c6170f303518907f6f6f45b5980529bc3af3c0f958806898f6cb5aeb230de629cad4fac3a7967478a16cadda6a62afc229da43b717ead31838a9e1020dac80039729ea8702a9be35afa8b253b3187148721c29fb9eb558a517ee48bac4ac2282c3c6952a0d8aa4f80e083b38c333d857e8a2b6cd2a204aa54fbad912b8cba122e91ba2f44b2a33de881c2dbc8418d40c770b38e848012a48461d0f1b6abee8dc75bff8354a39b52a5d8131cfe2529638e4dce8ef1095c49a2a738f91fc06d2d318ed41dd3408c29a992a8a710727b47b2468f5a48810cd1b77f02aa22558de44536cc8fe04d4d4b15908f82abaac4ca2c82823590662aed4e0aee3e82ad405a5f09ada6fc90ebe016c90ca18ad2aee31263bf5b29d391716b7fd34c0d9002b092e8cf28ab374091f6cbdeeaff2bb072b24fd977c23ecfd5927bffeaf88d919012b419e013b47cd2779301065b51bc710972b5f0f838de26cb569385dde7bcd98a49b2b7d51d5cdf3d6d80940a854873e5084282b9c64ad524349c31948efb3627ba3fa3a2bbc47bd6f176e83295133e6a03374890e2bdcfab776f3864e795974d9dae636b4b62bfe7d4abb598b7dd961b278b51945808e2c20cf248d91444e6969ecaed98922235f2c43eff03f74458149722367fb5b9f76332c67df57243ee2e1797a568fd651f8a21c2c8c9d0091660bacd98286122efad291432cb22891df7210d0498ab1dad2e427a7f42cd881ae6ade52db3992d9d598cd1d4a662cffa7f794fdd582799afdee60d7c2b4572d279b0cc4e4b67ef9a31e1114bab8a7b72d505a8b6856858799ab3a29a7f2c177e32d79e60ef4b97b1aa9b3522417f438f71c2da43d30e80e8bbe59bb65ec6c5c73cc382dcf5f88c9ee5554b9c3756eb72305b6af2dfb4cac2c8ae41279cb809714caee47772e28042eadb64c9cf9d38751ac93ab95562e5585a1f7ee18c739db898ab0aa3273982e83d095c36b845a89e3872e5e59cbb2532eb2e497d738874a49eb8028fe3cd5efa52ee2c1340a49aaa809f37466e46d6b81a72f1365f4449ca5a019fb63d470b5ec01032f44d260805bbfbbaa034e5e0ec168fc6f2f7705fecb05f5993a0b33f0364bf55d922faa0053469bdd40fa1314776b52d7081e2fddc0e02ad1472e8a1aefe03e449a3c3430124725c643991daa22c6174c31064575304792a27fb4df9cea2a97093ef8f30070307da2d2d74b935bda3262a2cd7dfec05c30b4773167d70f20da3a28d0bbd2241f7330ec0f36e818b3450a41e97fdb672f447931246a5a2c11b38aca49a49d0b3e12285b315d881026558c16fa515a153816176721319767cbe9611a49ea5909d55c9bf327b931d208fea8f656294a60b3ca8198b1a67d320d6b17bb7ca9015a6857e1be2082eea432498d849b65ddd7ea6ff60837c1634f2c32866fb0e897a8403a778e2b22b1a0181932c4110669d9be142a7f2037c1fe382d43330270ed0e48808ada86ac1b67b917fc4633418ecaeecc311aba8e31c3752730637f33816a044f94ae88aa95b11d5aee68185e33c201fba199b67bea9d2a169943671bab34035611841fa7e20aa49c9cc0173bcacf344565a4c640c263eaac089d6f44d91d6e34883012687adf21cab36e0656be6d9f2034cbb4b59e419ee09abaccc536ba92b564350ff2e7cf9509c85ac224c7dfe153c2543554ea009a9c9cc86ac975fc33790cb4fa359a9955d546c0ab6ad0c05023931f989735e1003b8eeca6d97ad803b1b33880b48436281e0411fa87bd2adf400ef69618cecc366ff1ffe59c3eb3cae675561328fd23f136b87b7dcf6e3f686aeda3753fea7ca6c83701b9cad532e06c4af4ca5ac57c021bbe374bac323e8bf6d66afbe9f4fe52caa330379651fd96b8bea86b03023256e370471137e1aa74ae580bac9b0a13014dcd482057382db4dd9d2ebe75eb111c50740593a942387a707cc3f279215b181e0e6d0284d1de38c7dc94ce188f6c2b1f1829eee6146ca13915f866b3a92da92b260a91c2a8aa89723964c331bb16b213fb2cf534c4439855d739b43c337b1933f80b33d801e2db6319813a0462a7dc8e34150b3ab2e820e9dfe6d13a5535c91c5c71a20b4185d694681f97803aa6b4cfcd5bdf44fb4850bc66f82aade73af8def2da41b34abb4f1388d60e8cb3ff3b4bb36787908e61bb55ce2b331baeb18c3b9f3161758cb40ecb5c8092e3b50053703bf35812a2345009fb632aaf61bdef5e943c4826ab6b3bc3a6fb69cc703b90ad09513c9d9c5a900df6639b7065c51426c0d6c53cf3b84d33d0a4ab4b76f69da341688ff43d4a79aedf6ca7d66b7d7ee9b591c4f7133da1dfa9839a32618b83fe992ce0d2d1e53df9e9657af0fb4eab8a759c00372fe8813e5296098bfc5399fb90e3e23c04ab96663eabe4baeb5320a0cb97495c0247a28c383f05d49d3db3b6501b9da5f98ab42561123f6064d29a238be73ba3f9ab22dae992c83fbb947b8c12c6106baa44612e5004950d401762b715839108fbb0860c26d1708fec4073cea2b1354587fbb6be9c9c6d5a6e8140d0d75a54d3530a3bbcee0335a838df76412e7bf87327ea206bc31430afa2abe94d418cbb95fe5261528bc93115de3f24b4f441eb954a6a014f23fbcf44a3ac475531ce424b082badb053b8bbd54ecb1b916736c142ab134e46e98c94b)) else (if k < 768 then (if k < 640 then 0x430bb5c53b8aace46424b082badb053b7a436ceea21c0db4b2041eb954a6a014f22e43cebcf505d5416c7418cbb95fe526151744311fcca57c7209e412e7bf87327ea1f544941636392a5919440d0d75a54d35309244f79f3d92e8f70294073cea2b1354586e455bb9ed1affb6b08401762b715839107f45c0654dd25166d4e3fbb947b8c12c60f74625a06754bda9f043f6064d29a238be64468b6a3fdb85d73de3f05d49d3db3b64f246f1c1dc3fb5469b03eabe4baeb53209fd4758a63ffc8d017953e5296098bfc5399047c0166d31f2d2e313df9e9657af0fb4db48281164a6e3b09033da1dfa9839a3260948909625cbe9770223d4a79aedf6ca7d5748f9a3aebd93f29513cf3b84d33d0a4aa5496338fc46f52f6c53c9d9c5a900df662a49cd5509e4210a1823c4826ab6b3bc3a604a37f6d1c4affaca63bf35812a234500904aa31d4cce4514e8a3b9f3161758cb40de4b0ec7729f1734c173b4bb36787908e60d4b7af439907d5522f3af8def2da41b349d4be7a296b97e068963aa6b4cfcd5bdf4414c54d17df162019453a5535c91c5c71a124cc27fe1d249ce6953a0462a7dc8e341424d30acb3bbc67aa3f39b43c337b1933f724d9f56e3d575576a43964c331bb16b21314e0e7d61119eb93753915f866b3a92da844e7e1f192fd7b2e3838c7dc94ce188f6b54eee3af8bfa6c56d4387a707cc3f2792084f5ecfeb232b7dfbf382db4dd9d2ebe7514fcfdcda91c8fb90537e1aa74ae580babc504160b01ad355ce6379651fd96b8bea7a50b35a53a83fde458374bac323e8bf6d5a5125c8ac01583594e3701b9cad532e06b85198aa9ecd702dc2636b87b7dcf6e3f67a520bff10969e7314b366ff1ffe59c3eb30527fc4e4cc77f4b9336281e0411fa87bc652f3fafdc6ce0678035e1003b8eeca6d8b5368a03cc86f34b1d359a9955d546c0aaa53ddb38201eac3dc33554ea009a9c9cc7a545333ac9456d4ab3350ff2e7cf9509c7954c91f9a9419260f734cbb4b59e419edfd553f76290bb26e2a934883012687adf21055b63633fe8c43548344565a4c640c2632562d5e966bc98e46c34035611841fa7e1456a4ee2a51197e7ba33c201fba199b67b3571ce3c8ad8cf9c9933816a044f94ae87f57953e49846e803d233418ecaeecc311a0580dfc83e01c7d2d5330270ed0e48808a258871d4dd4e5fe7ff32c4110669d9be13759009f7c83e9cb0ec32866fb0e897a83f8597a81e41df7d117432498d849b65ddd7359f4c357e674e599c320d6b17bb7ca900a5a6f62aa3640cd86031d208fea8f6562895aea5eac7e9e898f8319767cbe9611a4945b65b62f4c1edd7be315d881026558c1655be16802498d0bba031246a5a2c11b38a25c5d72f442ddbe0a630ec0f36e818b34465cd9d5d3282013fbe30b4773167d70f2035d568f6c1070cffaa307da2d2d74b935b35dd39e8b3cef9baa5304792a27fb4df9c45e5101fc1bb65c3e630124725c643991d05eceb8894ad28f7fc2fddc0e02ad1472de5f4cc0fc9b40aa2882faa0053469bdd4055fcb1a1f13e9703ab2f7705fecb05f59896049c2b8f4a13ff172f44d260805bbfbb060c8b991b92947e732f1365f4449ca59f76147fd701c32a10752ee2c1340a49aaa7661c78d1a1a6344dc72eb2e497d7388749a62476754f55cd8c822e83d095c36b8459e62c78ae536c546ac42e5585a1f7ee18c696347f68eb3511b8a32e28042eadb64c9c563c8a9148dcfa496b2dfb4cac2c8ae411e6449a1393a38c33e22dcf5f88c9ee5554264caddbe80bc708ff2da43d30e80e8bbdc654c5d6580d3e88382d79e60ef4b97b1a165ce1eeeb454758642d505a8b68568587066502119f283d4bc42d279b0cc4e4b67e666d262a6732e2b5b52cffa7f794fdd581e6754e252d1bd858272cd881ae6ade52daa67d79edd1052d6ed82cb22891df7210cfc685a97029ae075dff2c8c9d0091660bac568ddc9804a46089e82c67df57243ee2e0f69613512676dddcbd2c43eff03f744580d69e4d874ae6ba7f8e2c20cf248d91444df6a68b262519c94b662bfe7d4abb598b7d66aecc195fcc8b770e2bdcfab776f3864e06b7104c9d845c05e22bbc47bd6f176e82b6bf57ab78c1af7bf42b9c64ad524349c2a6c7a2218432675b812b7d51d5cdf3d6d796cfef9a4ae438ef852b5f0f838de26cb4f6d84001507726e71b2b419e013b47cd2716e0934211500d45152b24fd977c23ecfcf6e8e94802cb3f271c2b092e8cf28ab373a6f141fe936f35e76f2aee31263bf5b29cd6f99d512b1f511c342ad405a5f09ada6f6701fb2b2b4ea6f7242abaac4ca2c82822f70a5b77ef32e4882c2aa22558de44536c6712be22cbf73d65832a8a710727b47b24071b231710ef6a3b822a738f91fc06d2d2b7238a4007cab5c6672a5d8131cfe25295d72bf388f4c717b81b2a48461d0f1b6abe97345edd16e45d0bd12a33de881c2dbc83c73ccc27a8175d494f2a204aa54fbad91277453b53dd7d3c39872a0d8aa4f80e083af74dac4ce78eb78e0029fb9eb558a517ee07561efdf2537ffc8529ea8702a9be35af675e935225959d505a29da43b717ead317f7670934a514dcf23629cad4fac3a79674376f809090ba4a681729bc3af3c0f958802777f95104cbb14de829ae75c6170f3034e78073611a1f2847f129a18593bfe98d8f8788eeabe64ea46fd929956a7ca806642d07916b1c7beb94bcfc298a249eae1266896799e89deab284e8be297fb415a29f52a527a2671b3fbec74f71297618fb47df50c677aae67f85be254e5d296d5367516564ff77b366b5c524959f522965636f63eaf416b7bbe7a9045ff8323d295e4927151a5c6187c46944480bd7050b2958049feb5ea314f7cceb7293252b7a2e295295e95db8368367d56e1ee73e27ae0d294dfd10d396c5b2c7ddf13444b2034b8b294a3a21a4b82da847e6749daad8cb5fe129474d25190c7cbc67eef846183b34adee29453622689f0c3b37f77c188ac670011e2943f51ebb84b08a68000000000000000e29438a1d29cf00000 else 0x2943f51ebb84b08a77f77c188ac67000fc29453622689f0c3b57eef846183b34adcc29474d25190c7cbc87e6749daad8cb5fbf294a3a21a4b82da867ddf13444b2034b69294dfd10d396c5b2e7d56e1ee73e27adeb295295e95db8368387cceb7293252b7a0c2958049feb5ea31517c46944480bd704e9295e4927151a5c61b7bbe7a9045ff8321b2965636f63eaf416e7b366b5c524959f30296d5367516564ffa7aae67f85be254e3b297618fb47df50c6a7a2671b3fbec74f4f297fb415a29f52a55799e89deab284e89c298a249eae12668997916b1c7beb94bcda29956a7ca806642d4788eeabe64ea46fb729a18593bfe98d8fd78073611a1f2847cf29ae75c6170f30353777f95104cbb14dc629bc3af3c0f95880876f809090ba4a67f529cad4fac3a7967497670934a514dcf21429da43b717ead318575e935225959d503829ea8702a9be35afc7561efdf2537ffc6329fb9eb558a517ee674dac4ce78eb78dde2a0d8aa4f80e083b57453b53dd7d3c39652a204aa54fbad912d73ccc27a8175d492d2a33de881c2dbc8437345edd16e45d0baf2a48461d0f1b6abf072bf388f4c717b7f92a5d8131cfe2529657238a4007cab5c6452a738f91fc06d2d3371b231710ef6a3b602a8a710727b47b248712be22cbf73d65612aa22558de44536ce70a5b77ef32e4880a2abaac4ca2c828237701fb2b2b4ea6f7022ad405a5f09ada6fe6f99d512b1f511c122aee31263bf5b29d56f141fe936f35e74d2b092e8cf28ab37426e8e94802cb3f26fa2b24fd977c23ecfd76e0934211500d44f32b419e013b47cd2796d84001507726e6f92b5f0f838de26cb586cfef9a4ae438ef632b7d51d5cdf3d6d826c7a2218432675b5f2b9c64ad524349c336bf57ab78c1af7bd22bbc47bd6f176e8346b7104c9d845c05c02bdcfab776f3864e96aecc195fcc8b76ec2bfe7d4abb598b7df6a68b262519c94b442c20cf248d91444e869e4d874ae6ba7f6c2c43eff03f744581669613512676dddc9b2c67df57243ee2e1968ddc9804a46089c72c8c9d0091660bacf685a97029ae075dde2cb22891df7210d0667d79edd1052d6eb72cd881ae6ade52db56754e252d1bd858062cffa7f794fdd582966d262a6732e2b5942d279b0cc4e4b67f166502119f283d4ba32d505a8b68568587b65ce1eeeb454758432d79e60ef4b97b1ac654c5d6580d3e88172da43d30e80e8bbe764caddbe80bc708de2dcf5f88c9ee5554d6449a1393a38c33c22dfb4cac2c8ae412963c8a9148dcfa494b2e28042eadb64c9d16347f68eb3511b8832e5585a1f7ee18c7562c78ae536c546aa42e83d095c36b845aa62476754f55cd8c622eb2e497d738874a661c78d1a1a6344da72ee2c1340a49aaa826147fd701c32a10552f1365f4449ca5a0360c8b991b92947e532f44d260805bbfbbc6049c2b8f4a13fef72f7705fecb05f59955fcb1a1f13e97038b2faa0053469bdd4115f4cc0fc9b40aa2682fddc0e02ad1472ea5eceb8894ad28f7dc30124725c643991dc5e5101fc1bb65c3c6304792a27fb4df9d05dd39e8b3cef9ba85307da2d2d74b935bf5d568f6c1070cff8a30b4773167d70f20f5cd9d5d3282013f9e30ec0f36e818b34525c5d72f442ddbe08731246a5a2c11b38ae5be16802498d0bb81315d881026558c1715b65b62f4c1edd79f319767cbe9611a4a05aea5eac7e9e898d931d208fea8f6562965a6f62aa3640cd841320d6b17bb7ca901759f4c357e674e597d32498d849b65ddd80597a81e41df7d115632866fb0e897a840559009f7c83e9cb0ce32c4110669d9be14458871d4dd4e5fe7e1330270ed0e48808af580dfc83e01c7d2b733418ecaeecc311ad57953e49846e803b433816a044f94ae88c571ce3c8ad8cf9c7b33c201fba199b67c056a4ee2a51197e79c34035611841fa7e22562d5e966bc98e44f344565a4c640c264055b63633fe8c4352b34883012687adf21e553f76290bb26e28c34cbb4b59e419ee0b54c91f9a9419260da350ff2e7cf9509c87545333ac9456d4a963554ea009a9c9cc8853ddb38201eac3da6359a9955d546c0ab85368a03cc86f34b0035e1003b8eeca6d9a52f3fafdc6ce0676336281e0411fa87bd5527fc4e4cc77f4b76366ff1ffe59c3eb3f520bff10969e7312e36b87b7dcf6e3f6895198aa9ecd702dc093701b9cad532e06c75125c8ac015835932374bac323e8bf6d6950b35a53a83fde43c379651fd96b8bea89504160b01ad355cca37e1aa74ae580bacc4fcfdcda91c8fb8e9382db4dd9d2ebe7614f5ecfeb232b7dfa3387a707cc3f2792184eee3af8bfa6c56b838c7dc94ce188f6c64e7e1f192fd7b2e1c3915f866b3a92da964e0e7d61119eb93593964c331bb16b21434d9f56e3d5755768839b43c337b1933f844d30acb3bbc67aa233a0462a7dc8e341544cc27fe1d249ce6793a5535c91c5c71a244c54d17df162019293aa6b4cfcd5bdf4534be7a296b97e0687a3af8def2da41b34af4b7af439907d552133b4bb36787908e61f4b0ec7729f1734bfb3b9f3161758cb40f04aa31d4cce4514e6e3bf35812a234500a34a37f6d1c4affac8a3c4826ab6b3bc3a7349cd5509e4210a1663c9d9c5a900df663d496338fc46f52f6a93cf3b84d33d0a4ab848f9a3aebd93f29353d4a79aedf6ca7d6b48909625cbe9770063da1dfa9839a3261d48281164a6e3b08e73df9e9657af0fb4ef47c0166d31f2d2e153e5296098bfc539a54758a63ffc8d017793eabe4baeb5320a1246f1c1dc3fb5469943f05d49d3db3b6508468b6a3fdb85d73c23f6064d29a238be7a4625a06754bda9ee83fbb947b8c12c610d45c0654dd25166d33401762b7158391096455bb9ed1affb6aee4073cea2b1354588644f79f3d92e8f700f40d0d75a54d3530aa44941636392a5917a412e7bf87327ea20d44311fcca57c72085418cbb95fe526153043cebcf505d5416ae41eb954a6a014f247436ceea21c0db4b07424b082badb053b93430bb5c53b8aace2d42ab134e46e98c95342ab134e46e98c93a) else (if k < 896 then 0x424b082badb053b75bcf44a3ac475531b641eb954a6a014f229bc93115de3f24b4dc418cbb95fe5261512bc31430afa2abe935412e7bf87327ea1f0bbcee0335a838df5e40d0d75a54d35308dbb6be9c9c6d5a6e684073cea2b13545869bb0860c26d1708fd3401762b715839107abaa44612e500494f33fbb947b8c12c60f2ba3f9ab22dae992ad3f6064d29a238be5fb9da5f98ab42560f73f05d49d3db3b64edb97495c0247a28c1d3eabe4baeb53209f8b90e3e23c04ab964b3e5296098bfc5398bb8a759c00372fe8663df9e9657af0fb4d6b83fe992ce0d2d1ca3da1dfa9839a32604b7d7ee9b591c4f6f83d4a79aedf6ca7d52b76f69da341688fd93cf3b84d33d0a4aa0b7065c51426c0d6aa3c9d9c5a900df6625b69cc703b90ad09363c4826ab6b3bc3a5bb632aaf61bdef5e793bf35812a2345008bb5c8092e3b50053553b9f3161758cb40d9b55ce2b331baeb1713b4bb36787908e608b4f1388d60e8cb3e43af8def2da41b3498b4850bc66f82aadcc3aa6b4cfcd5bdf43cb4185d694681f97653a5535c91c5c71a0db3ab2e820e9dfe6b63a0462a7dc8e3413db33d801e2db63196639b43c337b1933f6db2cf534c4439855bc3964c331bb16b212cb260a91c2a8aa89573915f866b3a92da7fb1f1829eee6146c8638c7dc94ce188f6b0b181e0e6d0284d1c3387a707cc3f279203b111c50740593a927382db4dd9d2ebe74cb0a13014dcd48203c37e1aa74ae580bab7b03023256e37046f6379651fd96b8bea75afbe9f4fe52caa315374bac323e8bf6d55af4ca5ac57c021ba33701b9cad532e06b3aeda3753fea7ca6ad36b87b7dcf6e3f676ae675561328fd23d5366ff1ffe59c3eb2cadf400ef69618ceb036281e0411fa87bc2ad803b1b33880b46835e1003b8eeca6d87ad0c05023931f987b359a9955d546c0aa6ac975fc33790cb4de3554ea009a9c9cc76ac224c7dfe153c238350ff2e7cf9509c75abaccc536ba92b54834cbb4b59e419edf9ab36e0656be6d9f0434883012687adf20caac089d6f44d91d52344565a4c640c262eaa49c9cc0173bcab334035611841fa7e10a9d2a169943671b8f33c201fba199b67afa95b11d5aee68184133816a044f94ae87ba8e31c3752730636233418ecaeecc3119ca86ac1b67b917fc29330270ed0e488089fa7f2037c1fe382d2632c4110669d9be134a778e2b22b1a017fc32866fb0e897a83f5a6ff60837c1634f0f32498d849b65ddd70a6857e1be2082ee87320d6b17bb7ca9007a60b3ca8198b1a65f31d208fea8f656286a5909d55c9bf3279b319767cbe9611a491a515a153816176703315d881026558c162a49a49d0b3e12283d31246a5a2c11b389fa41e97fdb672f445b30ec0f36e818b3443a3a28d0bbd2241f5530b4773167d70f200a3262a2cd7dfec03d307da2d2d74b935b0a2a97093ef8f30051304792a27fb4df9c1a22c6174c3106455630124725c643991cda1aefe03e449a3c152fddc0e02ad1472dba1314776b52d707ff2faa0053469bdd402a0b33f0364bf55d732f7705fecb05f5986a034e5e0ec168fc4f2f44d260805bbfbad9fb63d470b5ec00e32f1365f4449ca59f49f37466e46d6b81872ee2c1340a49aaa739eb8028fe3cd5ef852eb2e497d738874979e3872e5e59cbb2332e83d095c36b8459b9db898ab0aa3273782e5585a1f7ee18c669d38751ac93ab95362e28042eadb64c9c29cb809714caee47572dfb4cac2c8ae411b9c3756eb72305b68f2dcf5f88c9ee5553f9bb65ec6c5c73cc182da43d30e80e8bbd99b3522417f438f6fb2d79e60ef4b97b19e9ab3a29a7f2c177c22d505a8b68568586d9a31e1114bab8a7962d279b0cc4e4b67e399afdee60d7c2b4362cffa7f794fdd581b992d9d598cd1d4a452cd881ae6ade52da798ab1dad2e427a7d32cb22891df7210cf998286122efad291222c8c9d0091660bac297a568fd651f8a1fb2c67df57243ee2e0c9722367fb5b9f76122c43eff03f744580a969ecaed98922233d2c20cf248d91444dd961b278b51945806c2bfe7d4abb598b7d495974d9dae636b4942bdcfab776f3864de95133e6a0337488ec2bbc47bd6f176e829948efb3627ba3fa182b9c64ad524349c28940a854873e5084062b7d51d5cdf3d6d779385dde7bcd98a4792b5f0f838de26cb4d9301065b51bc710752b419e013b47cd26f927bffeaf88d918df2b24fd977c23ecfcd91f6cbdeeaff2bae52b092e8cf28ab373891716b7fd34c0d8de2aee31263bf5b29cb90ebe016c90ca188b2ad405a5f09ada6f490662aed4e0aee3c62abaac4ca2c82822d8fe04d4d4b15908d62aa22558de44536c48f5a48810cd1b77ce2a8a710727b47b23e8ed41dd3408c29a772a738f91fc06d2d298e4dce8ef1095c4782a5d8131cfe25295b8dc75bff8354a39932a48461d0f1b6abe78d40c770b38e847df2a33de881c2dbc83a8cba122e91ba2f4292a204aa54fbad91258c333d857e8a2b6ab2a0d8aa4f80e083ad8bac4ac2282c3c67329fb9eb558a517ede8b253b318714871fa29ea8702a9be35af48a9e1020dac80037529da43b717ead317d8a16cadda6a62afa029cad4fac3a796741898f6cb5aeb230dc429bc3af3c0f9588008907f6f6f45b597e329ae75c6170f3034c88806aefb344eb21229a18593bfe98d8f687f8c9ee5e0d7b80929956a7ca806642ce877115419b15b9021298a249eae126689486e94e384146b42fe297fb415a29f52a508661762154d7b173c297618fb47df50c6585d98e4c04138b089296d5367516564ff585519807a41dab19d2965636f63eaf416984c994a3adb6a60a8295e4927151a5c6178441856fba007cdbd2958049feb5ea314e83b96bbb7f428faef295295e95db836835833148d6cdad485cc294dfd10d396c5b2b82a91e118c1d851ed294a3a21a4b82da848220ecbbb4dfcb46f29474d25190c7cbc68198b62552734a01929453622689f0c3b481107b9e7c4cb520c2943f51ebb84b08a780883e775398ffedc29438a1d29cf000017ffffffffffffffec else 0x7f77c188ac67000f5d6bc0ae1447b4f7597eef846183b34adc5d6bac9dd9760f3c4b7e6749daad8cb5fb8d6b8b2dae6f3834387ddf13444b2034b62d6b5c5de5b47d257a7d56e1ee73e27ade4d6b202ef2c693a4d27cceb7293252b7a05d6ad6a16a247c97c77c46944480bd704e2d6a7fb6014a15ceae7bbe7a9045ff83214d6a1b6d8eae5a39e47b366b5c524959f29d69a9c909c150be917aae67f85be254e34d692ac98ae9a9b0057a2671b3fbec74f48d689e704b820af395799e89deab284e895d6804bea5d60ad5aa7916b1c7beb94bcd3d675db6151ed99766788eeabe64ea46fb0d66a958357f99bd2b78073611a1f2847c8d65e7a6c401672702777f95104cbb14dbfd6518a39e8f0cfcac76f809090ba4a67eed643c50c3f06a77f77670934a514dcf20dd6352b053c58698b675e935225959d5031d625bc48e8152ce7a7561efdf2537ffc5cd61578fd5641ca50374dac4ce78eb78dd7d604614aa75ae81197453b53dd7d3c395ed5f2755b07f1f7c4a73ccc27a8175d4926d5dfb55ab04526ed27345edd16e45d0ba8d5cc2177e3d2437bc72bf388f4c717b7f2d5b7b9e2f0e49540f7238a4007cab5c63ed5a27ece301dad69a71b231710ef6a3b59d58c706e03f92d2cc712be22cbf73d655ad5758ef8d84b84db770a5b77ef32e48803d55ddaa721bbac931701fb2b2b4ea6f6fbd54553b35d37d7dc76f99d512b1f511c0bd52bfa5a0f65259006f141fe936f35e746d511ced9c40a4d6296e8e94802cb3f26f3d4f6d1730d754c8bc6e0934211500d44ecd4db026883dc130276d84001507726e6f2d4be61fec4b832d856cfef9a4ae438ef5cd4a0f07c721d934a66c7a2218432675b58d482ae2a320c2927c6bf57ab78c1af7bcbd4639b52adbcb63cb6b7104c9d845c05b9d443b84290e8917ca6aecc195fcc8b76e5d4230548890c79b156a68b262519c94b3dd40182b544a67481f69e4d874ae6ba7f65d3df30db726ebbb1569613512676dddc94d3bc100fc08bba7e768ddc9804a46089c0d39820a8dbc11d1e4685a97029ae075dd7d37362ff6e99f452e67d79edd1052d6eb0d34dd76e208def2f76754e252d1bd857ffd3277e519521ad24866d262a6732e2b58dd30058086b022a7d466502119f283d4b9cd2d864f33b1b4980c65ce1eeeb4547583cd2afa57497a97a782654c5d6580d3e8810d28619f10b4684e5164caddbe80bc708d7d25bc2cf17f1744166449a1393a38c33bbd230a0773611aaab063c8a9148dcfa4944d204b353d3751bed46347f68eb3511b87cd1d7fbd15249b362c62c78ae536c546a9dd1aa7a5e0811e738862476754f55cd8c5bd17c2f6a3c947ba5361c78d1a1a6344da0d14d1b6828c778b576147fd701c32a104ed11d3ecbf5b65557b60c8b991b92947e4cd0ec9a0bbb635a5fa6049c2b8f4a13fef0d0bb2d9f7fa4404415fcb1a1f13e970384d088fa0134fa0a6685f4cc0fc9b40aa261d055ffacb96422bec5eceb8894ad28f7d5d0223f1fd52eb8d135e5101fc1bb65c3bfcfedb8da39bc66e215dd39e8b3cef9ba7ecfb86d5d804b2062d5d568f6c1070cff83cf825d2d28b46ca3e5cd9d5d3282013f97cf4b88ce9828f0dee5c5d72f442ddbe080cf13f0c917e74cbab5be16802498d0bb7acedb95a5d3ee4c74f5b65b62f4c1edd798cea277efd9aa73e8c5aea5eac7e9e898d2ce689834169ee5b5d5a6f62aa3640cd83ace2df7015709a9d6759f4c357e674e5976cdf294e8448356fe6597a81e41df7d114fcdb6727b649a2227d59009f7c83e9cb0c7cd79904f176857bf858871d4dd4e5fe7dacd3beef9962641eb9580dfc83e01c7d2b0ccfd8f12f1b77f74e57953e49846e803adccbe71351133cee50571ce3c8ad8cf9c74cc7e95fbb06b5177156a4ee2a51197e795cc3dfe045e664983d562d5e966bc98e448cbfca9ee7be0581db55b63633fe8c43524cbba9a5b39bf3d9bd553f76290bb26e285cb77cfed978520dde54c91f9a9419260d3cb344b4a61be611f1545333ac9456d4a8fcaf00d18306af637553ddb38201eac3d9fcaab15ff6563633745368a03cc86f34af9ca6566aa2ab93f54452f3fafdc6ce0675cca1effc4711359262527fc4e4cc77f4b6fc9d7e1fbee0578427520bff10969e73127c9900e001a63c14bd5198aa9ecd702dc02c94784823091c09735125c8ac01583592bc8fe46352acd1f93550b35a53a83fde435c8b453cdc17409293504160b01ad355cc3c869ae026947415734fcfdcda91c8fb8e3c81e558b51a7f45304f5ecfeb232b7df9dc7d24b2262d14189b4eee3af8bfa6c56b2c7858f833c0d86de44e7e1f192fd7b2e16c738236b31e7709364e0e7d61119eb9353c6ea07994c56d25664d9f56e3d57557682c69b3cce44e94deb94d30acb3bbc67aa1dc64bc3cc84e6cc0784cc27fe1d249ce673c5fb9d582371cbea84c54d17df16201923c5aaca36e3a38e5d84be7a296b97e06874c5594b3032a420ba94b7af439907d5520dc507210d25be4cb4d4b0ec7729f1734bf6c4b44c98786f719dd4aa31d4cce4514e69c460ce9e8a734bf0c4a37f6d1c4affac85c40ca7ed5dcbaff5949cd5509e4210a161c3b7d95494c43c589496338fc46f52f6a4c36263a56ff2099bf48f9a3aebd93f2930c30c47b2cc2f5b54448909625cbe977001c2b5865120935829148281164a6e3b08e2c25e20567c65cd9df47c0166d31f2d2e10c206169a850f04b0d4758a63ffc8d01774c1ad69f67403ac65746f1c1dc3fb54698fc1541b4514acdf5ea468b6a3fdb85d73bdc0fa2b62c24c49af44625a06754bda9ee3c09f9b2d65dc7418245c0654dd25166d2ec0446b8473ed39eef455bb9ed1affb6ae9bfe89d48ea7c6ef6644f79f3d92e8f700abf8c315d4ecaba77644941636392a59175bf2f28a5ab2cacf5244311fcca57c72080bed184078cd815def43cebcf505d5416a9be73446a01ad9eacc436ceea21c0db4b02be146ab595feb0db5430bb5c53b8aace28bdb4f7d4524fac46942ab134e46e98c935bd54ecb1b916736a9)))

def fastRot (k : ℕ) : ℤ × ℤ :=
  let z := packedBlock k >>> (136 * (k &&& 127))
  (Int.ofNat (z &&& 295147905179352825855) - 147573952589676412928, Int.ofNat ((z >>> 68) &&& 295147905179352825855) - 147573952589676412928)

def cis (a : ℤ) : ℤ × ℤ :=
  let b := a % G6Fast.P
  let k := b * 1024 / G6Fast.P
  let r := b - k * G6Fast.P / 1024
  G6Fast.mulPoint (fastRot k.toNat) (G6Fast.residual r)

def centerOK (z : ℤ × ℤ) : Bool := decide (|z.1| + |z.2| ≤ 10^(28:ℕ))
def sideOK (b : Bool) (z : ℤ × ℤ) : Bool := decide ((10:ℤ)^(32:ℕ) ≤ |if b then z.1 else z.2|)

end G6Batch
namespace G6Batch

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem fastRot_table : ∀ k : Fin 1024, fastRot k.val = G6Fast.rot k.val := by decide +kernel

theorem cis_eq (a : ℤ) : cis a = G6Fast.cis a := by
  have hp : 0 < G6Fast.P := by decide +kernel
  have hb := Int.emod_nonneg a hp.ne'
  have hb' := Int.emod_lt_of_pos a hp
  have hk : ((a % G6Fast.P) * 1024 / G6Fast.P).toNat < 1024 := by
    apply (Int.toNat_lt (Int.ediv_nonneg (mul_nonneg hb (by norm_num)) hp.le)).2
    apply (Int.ediv_lt_iff_lt_mul hp).2
    omega
  exact congrArg (fun z => G6Fast.mulPoint z (G6Fast.residual _)) (fastRot_table ⟨_,hk⟩)

theorem center_sound (z : ℤ × ℤ) (h : centerOK z = true) : ‖G6SampleBound.decode z‖ ≤ 1e-12 := by
  apply G6SampleBound.small_sound
  apply decide_eq_true
  have hh : |z.1| + |z.2| ≤ 10^(28:ℕ) := of_decide_eq_true h
  have hm := mul_self_le_mul_self (add_nonneg (abs_nonneg _) (abs_nonneg _)) hh
  unfold G6SampleBound.normSq
  nlinarith only [hm, sq_abs z.1, sq_abs z.2, mul_nonneg (abs_nonneg z.1) (abs_nonneg z.2)]

theorem side_sound (b : Bool) (z : ℤ × ℤ) (h : sideOK b z = true) : 1e-8 ≤ ‖G6SampleBound.decode z‖ := by
  apply G6SampleBound.large_sound
  apply decide_eq_true
  have hh : (10:ℤ)^(32:ℕ) ≤ |if b then z.1 else z.2| := of_decide_eq_true h
  have hm := mul_self_le_mul_self (by positivity) hh
  unfold G6SampleBound.normSq
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hm <;>
    nlinarith only [hm, sq_abs z.1, sq_abs z.2, sq_nonneg z.1, sq_nonneg z.2]

end G6Batch

end

section

namespace G6Batch

private def r0 : List SmallSamples.FastRow := [
  ⟨-1, 99999999999999999999⟩,
  ⟨693147180559945309417232121458176568075474, -70710678118654752441⟩,
  ⟨1098612288668109691395245236922525704647448, 57735026918962576450⟩,
  ⟨1386294361119890618834464242916353136150949, -50000000000000000000⟩,
  ⟨1609437912434100374600759333226187639525538, 44721359549995793928⟩,
  ⟨1791759469228055000812477358380702272722923, -40824829046386301637⟩,
  ⟨1945910149055313305105352743443179729637016, 37796447300922722721⟩,
  ⟨2079441541679835928251696364374529704226424, -35355339059327376221⟩,
  ⟨2197224577336219382790490473845051409294898, 33333333333333333333⟩,
  ⟨2302585092994045684017991454684364207601013, -31622776601683793320⟩,
  ⟨2397895272798370544061943577965129299821617, 30151134457776362264⟩,
  ⟨2484906649788000310229709479838878840798398, -28867513459481288226⟩,
  ⟨2564949357461536736053487441565318604805173, 27735009811261456100⟩,
  ⟨2639057329615258614522584864901356297712491, -26726124191242438469⟩,
  ⟨2708050201102210065996004570148713344172995, 25819888974716112567⟩,
  ⟨2772588722239781237668928485832706272301899, -25000000000000000000⟩,
  ⟨2833213344056216080249534617873126535588095, 24253562503633297351⟩,
  ⟨2890371757896164692207722595303227977370373, -23570226039551584147⟩,
  ⟨2944438979166440460009027431887853537237270, 22941573387056176590⟩,
  ⟨2995732273553990993435223576142540775676488, -22360679774997896965⟩,
  ⟨3044522437723422996500597980365705434284461, 21821789023599238126⟩,
  ⟨3091042453358315853479175699423305867897092, -21320071635561043430⟩,
  ⟨3135494215929149690806752831810196118442267, 20851441405707476267⟩,
  ⟨3178053830347945619646941601297055408873873, -20412414523193150819⟩,
  ⟨3218875824868200749201518666452375279051085, 19999999999999999999⟩,
  ⟨3258096538021482045470719563023495172880648, -19611613513818403193⟩,
  ⟨3295836866004329074185735710767577113942353, 19245008972987525483⟩,
  ⟨3332204510175203923939816986359532865787966, -18898223650461361361⟩,
  ⟨3367295829986474027183272032361911605494393, 18569533817705186314⟩,
  ⟨3401197381662155375413236691606889912248470, -18257418583505537116⟩,
  ⟨3433987204485146245929164324542357210449814, 17960530202677490071⟩,
  ⟨3465735902799726547086160607290882840377374, -17677669529663688111⟩
]

private def r1 : List SmallSamples.FastRow := [
  ⟨3496507561466480235457188814887655004469064, 17407765595569783817⟩,
  ⟨3526360524616161389666766739331303103663570, -17149858514250883738⟩,
  ⟨3555348061489413679706112076669367369162553, 16903085094570331550⟩,
  ⟨3583518938456110001624954716761404545445848, -16666666666666666667⟩,
  ⟨3610917912644224444368095671031447163899941, 16439898730535728889⟩,
  ⟨3637586159726385769426259553346030105312745, -16222142113076253817⟩,
  ⟨3663561646129646427448732678487844309452623, 16012815380508713348⟩,
  ⟨3688879454113936302852455697600717343751963, -15811388300841896660⟩,
  ⟨3713572066704307803866763373037407588376272, 15617376188860606552⟩,
  ⟨3737669618283368305917830101823882002359936, -15430334996209191027⟩,
  ⟨3761200115693562423472842513345847035558997, 15249857033260466633⟩,
  ⟨3784189633918261162896407820881482435972567, -15075567228888181133⟩,
  ⟨3806662489770319757391249807071239048820442, 14907119849998597976⟩,
  ⟨3828641396489095000223984953268372686517742, -14744195615489713346⟩,
  ⟨3850147601710058586820950669772173708895909, 14586499149789455584⟩,
  ⟨3871201010907890929064173722755231976949348, -14433756729740644113⟩,
  ⟨3891820298110626610210705486886359459274029, 14285714285714285714⟩,
  ⟨3912023005428146058618750787910551847126560, -14142135623730950489⟩,
  ⟨3931825632724325771644779854795652240235550, 14002800840280098035⟩,
  ⟨3951243718581427354887951684481671740956123, -13867504905630728051⟩,
  ⟨3970291913552121834144469139029057770359837, 13736056394868902398⟩,
  ⟨3988984046564274383602967832225753682017828, -13608276348795433879⟩,
  ⟨4007333185232470918662702911191316939347163, 13483997249264841724⟩,
  ⟨4025351690735149233357049107817709433863441, -13363062095621219235⟩,
  ⟨4043051267834550151404272668810379241884724, 13245323570650438065⟩,
  ⟨4060443010546419336600504153820088173569868, -13130643285972255665⟩,
  ⟨4077537443905719450616050373719697624063198, 13018891098082386738⟩,
  ⟨4094344562222100684830468813065066480323945, -12909944487358056284⟩,
  ⟨4110873864173311248751389103425614746315533, 12803687993289597367⟩,
  ⟨4127134385045091555346396446000533778525289, -12700012700019050032⟩,
  ⟨4143134726391532687895843217288231138931916, 12598815766974240907⟩,
  ⟨4158883083359671856503392728749059408452849, -12500000000000000000⟩
]

private def r2 : List SmallSamples.FastRow := [
  ⟨4174387269895637110654246774791506244330713, 12403473458920845619⟩,
  ⟨4189654742026425544874420936345831572544539, -12309149097933273274⟩,
  ⟨4204692619390966059670071996363722750566774, 12216944435630522343⟩,
  ⟨4219507705176106699083998860789479671739045, -12126781251816648676⟩,
  ⟨4234106504597259382201998068732721823089709, 12038585308576920076⟩,
  ⟨4248495242049358989123344198127543937238028, -11952286093343936400⟩,
  ⟨4262679877041315421329454532513034096759419, 11867816581938533282⟩,
  ⟨4276666119016055311042186838219581113521323, -11785113019775792074⟩,
  ⟨4290459441148391129092108857438542570904593, 11704114719613056394⟩,
  ⟨4304065093204169753785327792489623731975416, -11624763874381928070⟩,
  ⟨4317488113536310440596763903374900983698533, 11547005383792515290⟩,
  ⟨4330733340286331078843491674804206673388220, -11470786693528088296⟩,
  ⟨4343805421853683849167296321408309029458629, 11396057645963794883⟩,
  ⟨4356708826689591736865964799946020877528098, -11322770341445957507⟩,
  ⟨4369447852467021494172945541481410922173380, 11250879009260239050⟩,
  ⟨4382026634673881612269687819058893911827438, -11180339887498948483⟩,
  ⟨4394449154672438765580980947690102818589800, 11111111111111111111⟩,
  ⟨4406719247264253113283995494495584156451747, -11043152607484654423⟩,
  ⟨4418840607796597923475472223291370453029150, 10976425998969034797⟩,
  ⟨4430816798843313615335062223282058570435411, -10910894511799619064⟩,
  ⟨4442651256490316454850293951099314175113641, 10846522890932808600⟩,
  ⟨4454347296253507732890074634804023603634472, -10783277320343841573⟩,
  ⟨4465908118654583718578517269284437310141840, 10721125348377948328⟩,
  ⟨4477336814478206472313639942339659004048042, -10660035817780521715⟩,
  ⟨4488636369732139838317815540669849219404495, 10599978800063599788⟩,
  ⟨4499809670330265066808481928529415616895917, -10540925533894597774⟩,
  ⟨4510859506516850041158840185008498334442186, 10482848367219182957⟩,
  ⟨4521788577049040309641217074726549254593217, -10425720702853738134⟩,
  ⟨4532599493153255937324409561464882915097264, 10369516947304252683⟩,
  ⟨4543294782270003896238182791230350276971384, -10314212462587934073⟩,
  ⟨4553876891600540834609786765114041176762813, 10259783520851540954⟩,
  ⟨4564348191467836238481405844213408545024823, -10206207261596575410⟩
]

private def r3 : List SmallSamples.FastRow := [
  ⟨4574710978503382822116721621703961713808749, 10153461651336190434⟩,
  ⟨4584967478670571919627937608344536027349504, -10101525445522107492⟩,
  ⟨4595119850134589926852434051810180709116519, 10050378152592120754⟩,
  ⟨4605170185988091368035982909368728415202035, -10000000000000000000⟩,
  ⟨4615120516841259450884198266912989156890718, 9950371902099891356⟩,
  ⟨4624972813284271081062011976253828808311025, -9901475429766743092⟩,
  ⟨4634728988229635770768602315053440820628096, 9853292781642931522⟩,
  ⟨4644390899141372664305183805939848309031598, -9805806756909201597⟩,
  ⟨4653960350157523371101357313591893073810006, 9759000729485331793⟩,
  ⟨4663439094112067143561701260487234338435312, -9712858623572641808⟩,
  ⟨4672828834461906173304398817023277001562978, 9667364890456635953⟩,
  ⟨4682131227124219693020199953683930250093303, -9622504486493762742⟩,
  ⟨4691347882229143700377316452209201651060178, 9578262852211513926⟩,
  ⟨4700480365792416228079935032649493507422638, -9534625892455923155⟩,
  ⟨4709530201312334135763340907953972868547395, 9491579957524989953⟩,
  ⟨4718498871295094542774281229275886001938916, -9449111825230680681⟩,
  ⟨4727387818712340568582131493616021672029164, 9407208683835972927⟩,
  ⟨4736198448394495460821504790268555809960199, -9365858115816939659⟩,
  ⟨4744932128363250065407512165036383757967812, 9325048082403137656⟩,
  ⟨4753590191106364646017736275278264741645343, -9284766908852593158⟩,
  ⟨4762173934797756118843977915410370014100077, 9245003270420485366⟩,
  ⟨4770684624465664760033282495177874192138673, -9205746178983233665⟩,
  ⟨4779123493111529385354887361316306265225117, 9166984970282112950⟩,
  ⟨4787491742782045994247700934523243048399420, -9128709291752768558⟩,
  ⟨4795790545596741088123887155930258599643241, 9090909090909090909⟩,
  ⟨4804021044733256558168621224883791314391008, -9053574604251853094⟩,
  ⟨4812184355372417495262008609959933293023728, 9016696346674322895⟩,
  ⟨4820281565605036864763628567458710346600764, -8980265101338745036⟩,
  ⟨4828313737302301123802277999678562918576637, 8944271909999158785⟩,
  ⟨4836281906951477997313075338746407707007391, -8908708063747479490⟩,
  ⟨4844187086458591273047440807716292394873736, 8873565094161137703⟩,
  ⟨4852030263919617165920624850207235976528324, -8838834764831844056⟩
]

private def r4 : List SmallSamples.FastRow := [
  ⟨4859812404361672114868087750268372740206445, 8804509063256238156⟩,
  ⟨4867534450455582420071478896249682812406188, -8770580193070292148⟩,
  ⟨4875197323201151544149424011169525893107727, 8737040566610379419⟩,
  ⟨4882801922586370854291653057804008140620014, -8703882797784891909⟩,
  ⟨4890349128221753765114380175331033266874282, 8671099695241199916⟩,
  ⟨4897839799950911369087304117821899318642249, -8638684255813601100⟩,
  ⟨4905274778438429448786495043993764753467890, 8606629658238704189⟩,
  ⟨4912654885736052008501230982247656239814520, -8574929257125441869⟩,
  ⟨4919980925828124915315190127979865390562952, 8543576577167609568⟩,
  ⟨4927253685157204691619230190190898391165184, -8512565307587485933⟩,
  ⟨4934473933130691757188784918875543782442410, 8481889296799709329⟩,
  ⟨4941642422609304298540576319585720505313503, -8451542547285165776⟩,
  ⟨4948759890378168278216195906694699413543354, 8421519210665189528⟩,
  ⟨4955827057601260730746686653971210664834894, -8391813582966890813⟩,
  ⟨4962844630259907280115431019530447904626790, 8362420100070907707⟩,
  ⟨4969813299576000620459418959677757681596798, -8333333333333333334⟩,
  ⟨4976733742420574401784031365588099245019930, 8304547985373996882⟩,
  ⟨4983606621708336438509340978896719138980068, -8276058886023679499⟩,
  ⟨4990432586778736301605950723808885163921476, 8247860988423225207⟩,
  ⟨4997212273764115063202559913947800300050891, -8219949365267864445⟩,
  ⟨5003946305945459140992428275104120487855900, 8192319205190404665⟩,
  ⟨5010635294096255750013996024833077551774008, -8164965809277260328⟩,
  ⟨5017279836814924328796236299484476290257550, 8137884587711594431⟩,
  ⟨5023880520846276388260723796262383241463695, -8111071056538126909⟩,
  ⟨5030437921392435463040025091718177944882997, 8084520834544432450⟩,
  ⟨5036952602413629158584528442866485597534104, -8058229640253802985⟩,
  ⟨5043425116919246620529923657768544849975354, 8032193289024988628⟩,
  ⟨5049856007249537046283196921404197445603573, -8006407690254356675⟩,
  ⟨5056245805348308057424445236403475248742056, 7980868844676221521⟩,
  ⟨5062595033026966803590177662939587490248855, -7955572841757300453⟩,
  ⟨5068904202220231525539714375951583475007279, 7930515857181441214⟩,
  ⟨5075173815233826921686919940517070479902913, -7905694150420948330⟩
]

private def r5 : List SmallSamples.FastRow := [
  ⟨5081404364984462995912105575253375848079278, 7881104062391006447⟩,
  ⟨5087596335232384074998213069148279386665275, -7856742013183861383⟩,
  ⟨5093750200806762334064932366120749876631699, 7832604499879573412⟩,
  ⟨5099866427824198422701227615953760724527222, -7808688094430303277⟩,
  ⟨5105945473900580610057948148113842643994611, 7784989441615229709⟩,
  ⟨5111987788356543232892704344749547021104625, -7761505257063328612⟩,
  ⟨5117993812416755107259750776744779365797132, 7738232325341368544⟩,
  ⟨5123963979403258924752294344740235138510886, -7715167498104595514⟩,
  ⟨5129898714923073472106974883130637209610349, 7692307692307692307⟩,
  ⟨5135798437050261764267526072557490743189116, -7669649888473704371⟩,
  ⟨5141663556502659842799517905732904946532170, 7647191129018725530⟩,
  ⟨5147494476813453042307306756262200171709947, -7624928516630233317⟩,
  ⟨5153291594497778946933500388440991469185663, 7602859212697055167⟩,
  ⟨5159055299214529027995749390742613878217315, -7580980435789034007⟩,
  ⟨5164785973923514054306871409895555008688098, 7559289460184544544⟩,
  ⟨5170483995038151781730872063797835572123517, -7537783614444090567⟩,
  ⟨5176149732573829142011295610642223328710648, 7516460280028288545⟩,
  ⟨5181783550292085147735047662128025787479970, -7495316889958614446⟩,
  ⟨5187385805840754996177804430021402175602742, 7474350927519358667⟩,
  ⟨5192956850890210376225714049987592184971392, -7453559924999298989⟩,
  ⟨5198497031265825746839087038633008927240143, 7432941462471663158⟩,
  ⟨5204006687076795350576072306466674902517661, -7412493166611011795⟩,
  ⟨5209486152841420940146634340348140450962981, 7392212709545728359⟩,
  ⟨5214935757608985619058449196184725822668692, -7372097807744856673⟩,
  ⟨5220355825078324818968855004257634803425485, 7352146220938077483⟩,
  ⟨5225746673713201246741641682923059483172739, -7332355751067664459⟩,
  ⟨5231108616854586624311478195838255835409719, 7312724241271306501⟩,
  ⟨5236441962829949205655414912688526845046859, -7293249574894727793⟩,
  ⟨5241747015059642379291088454210756843579367, 7273929674533079375⟩,
  ⟨5247024072160486144027018886572217744838288, -7254762501100116720⟩,
  ⟨5252273428046629872849949952202367146608249, 7235746052924216394⟩,
  ⟨5257495372027781547898637965671585113100298, -7216878364870322057⟩
]

private def r6 : List SmallSamples.FastRow := [
  ⟨5262690188904885551854931053383058764189876, 7198157507486945341⟩,
  ⟨5267858159063328131533953743162138281884224, -7179581586177381103⟩,
  ⟨5272999558563746802049492011714031948978171, 7161148740394328805⟩,
  ⟨5278114659230517229045169729802712595424979, -7142857142857142858⟩,
  ⟨5283203728737988506779797329162830975008452, 7124704998790964279⟩,
  ⟨5288267030694535236269666173268357277191994, -7106690545187014477⟩,
  ⟨5293304824724492395410121291868537201890912, 7088812050083359007⟩,
  ⟨5298317366548036677453215030826904983277510, -7071067811865475245⟩,
  ⟨5303304908059075751065317233286248455214231, 7053456158585982688⟩,
  ⟨5308267697401204760301430388371165724966193, -7035975447302918563⟩,
  ⟨5313205979041787332288624775805091335131407, 7018624063435964122⟩,
  ⟨5318119993844216390479244097712005376386500, -7001400420140049018⟩,
  ⟨5323009979138408178467522706263595227901819, 6984302957695782026⟩,
  ⟨5327876168789581080185834436511617388703571, -6967330142916176577⟩,
  ⟨5332718793265369073597243305655247527737168, 6950480468569158755⟩,
  ⟨5337538079701317973722415927398024877107073, -6933752452815364026⟩,
  ⟨5342334251964811004070971009852982837058891, 6917144638660746556⟩,
  ⟨5347107530717468680518589435050069641885481, -6900655593423542178⟩,
  ⟨5351858133476066495741956265454280118040964, 6884283908215142212⟩,
  ⟨5356586274672012452978933381945410906510787, -6868028197434451200⟩,
  ⟨5361292165709425112724699769435559801406876, 6851887098275316524⟩,
  ⟨5365976015021851482721630938481453569638453, -6835859270246632457⟩,
  ⟨5370638028127662798073601846572034675084540, 6819943394704734951⟩,
  ⟨5375278407684165002437432075142106818168778, -6804138174397716940⟩,
  ⟨5379897353540459551034517067985536940086827, 6788442333021306616⟩,
  ⟨5384495062789089009794548573667378219135653, -6772854614785963567⟩,
  ⟨5389071729816500820487354094361068275552049, 6757373783994859386⟩,
  ⟨5393627546352361537497167154107670075498113, -6741998624632420863⟩,
  ⟨5398162701517752816303022059438445140393276, 6726727939963124670⟩,
  ⟨5402677381872279445180573029412149436622870, -6711560552140243117⟩,
  ⟨5407171771460118758636105209723140026698431, 6696495301824250521⟩,
  ⟨5411646051855039852191513350734062570014391, -6681531047810609618⟩
]

private def r7 : List SmallSamples.FastRow := [
  ⟨5416100402204420131992009140297426688345991, 6666666666666666666⟩,
  ⟨5420534999272285877999363615074198240104639, -6651901052377393041⟩,
  ⟨5424950017481402675013381576833497045154704, 6637233115999719654⟩,
  ⟨5429345628954440770238736911726732378035674, -6622661785325219033⟩,
  ⟨5433722003554239648441235603932608317238274, 6608186004550897784⟩,
  ⟨5438079308923195374824744286494560326043287, -6593804733957870048⟩,
  ⟨5442417710521793540562541558330834734106088, 6579516949597689883⟩,
  ⟨5446737371666309955434968396736441309720818, -6565321642986127833⟩,
  ⟨5451038453565700565302224874668887478588783, 6551217820804183701⟩,
  ⟨5455321115357701428261210036868546582175552, -6537204504606134398⟩,
  ⟨5459585514144158961421710002998361348421455, 6523280730534421981⟩,
  ⟨5463831805025610069450514616636050760214148, -6509445549041193370⟩,
  ⟨5468060141135131185568190778403936626820838, 6495698024616309040⟩,
  ⟨5472270673671474694772119482774482833300592, -6482037235521643903⟩,
  ⟨5476463551931510666963163594261909096437608, 6468462273531509004⟩,
  ⟨5480638923341991303664933055981419616474895, -6454972243679028142⟩,
  ⟨5484796933490654995466411318710815735017060, 6441566264008308601⟩,
  ⟨5488937726156686397541119277388435167718716, -6428243465332250222⟩,
  ⟨5493061443340548456976226184612628523237255, 6415002990995841827⟩,
  ⟨5497168225293201867585853346341967882466483, -6401843996644798684⟩,
  ⟨5501258210544726984811464820112547098799573, 6388765649999399132⟩,
  ⟨5505331535932362804679240731418109861099203, -6375767130633382901⟩,
  ⟨5509388336627977196062514873453172142042448, 6362847629757777724⟩,
  ⟨5513428746164982174180860688916886914676239, -6350006350009525016⟩,
  ⟨5517452896464707614870717460213896157676602, 6337242505244779134⟩,
  ⟨5521460917862246433219510121136739486652112, -6324555320336758664⟩,
  ⟨5525452939131783886218585239008253241279149, 6311944030978031667⟩,
  ⟨5529429087511423306730307460204584275082866, -6299407883487120454⟩,
  ⟨5533389488727520234868696409775325418263887, 6286946134619314764⟩,
  ⟨5537334267018536582464672929174468962949211, -6274558051381585578⟩,
  ⟨5541263545158426146245539188021839879761096, 6262242910851494901⟩,
  ⟨5545177444479562475337856971665412544603799, -6250000000000000000⟩
]

private def r8 : List SmallSamples.FastRow := [
  ⟨5549076084895219798351794314761255451614519, 6237828615518053449⟩,
  ⟨5552959584921617424285319871726549308281920, -6225728063646903311⟩,
  ⟨5556828061699537749473448414474626893536955, 6213697660012000458⟩,
  ⟨5560681631015527729488711017707859380481663, -6201736729460422810⟩,
  ⟨5564520407322693409973762506206963014789286, 6189844605901728771⟩,
  ⟨5568344503761096853566656132627702461183202, -6178020632152154761⟩,
  ⟨5572154032177764551085926264205072090385276, 6166264159782074058⟩,
  ⟨5575949103146316163708885179262184708695489, -6154574548966636637⟩,
  ⟨5579729825986222208745228472255245409885369, 6142951168339511844⟩,
  ⟨5583496308781699074531612296789209834949757, -6131393394849658074⟩,
  ⟨5587248658400249529713060777592374924051945, 6119900613621045638⟩,
  ⟨5590986980510856678504536239280075886717724, -6108472217815261172⟩,
  ⟨5594711379601839106219953180495237117870840, 6097107608496923852⟩,
  ⟨5598421958998374758203727165451941321543365, -6085806194501845706⟩,
  ⟨5602118820879700900096870073205862038905325, 6074567392307870091⟩,
  ⟨5605802066295997317918463103705832807889995, -6063390625908324338⟩,
  ⟨5609471795184959732554085421931024039089634, 6052275326688024198⟩,
  ⟨5613128106388070224732422249438041958638427, -6041220933301769560⟩,
  ⟨5616771097666571293263462244417504578872702, 6030226891555272452⟩,
  ⟨5620400865717150001036462311649074959240659, -6019292654288460039⟩,
  ⟨5624017506187338499869397549524610839162811, 6008417681261096775⟩,
  ⟨5627621113690637066606017040333720350517885, -5997601439040671517⟩,
  ⟨5631211781821365628719654798387408619744712, 5986843400892496690⟩,
  ⟨5634789603169249607957808441043897073388978, -5976143046671968200⟩,
  ⟨5638354669333745765106638324693171940819678, 5965499862718935988⟩,
  ⟨5641907070938113587633428028152875981618829, -5954913341754136597⟩,
  ⟨5645446897643237624645987146795140204800224, 5944382982777640291⟩,
  ⟨5648974238161206040163918775429387232910369, -5933908290969266642⟩,
  ⟨5652489180268650526005032002036566881410260, 5923488777590923573⟩,
  ⟨5655991810819852589532663140988624472702265, -5913123959890826189⟩,
  ⟨5659482215759621108972116116480587318013284, 5902813361009552704⟩,
  ⟨5662960480135945929876651081135934249672273, -5892556509887896037⟩
]

private def r9 : List SmallSamples.FastRow := [
  ⟨5666426688112432160499069235746253071176193, 5882352941176470588⟩,
  ⟨5669880922980519711201263487046275813095405, -5872202195147034885⟩,
  ⟨5673323267171492513511966858626487418456197, 5862103817605491685⟩,
  ⟨5676753802268281747926573100354895707055543, -5852057359806528198⟩,
  ⟨5680172609017067305939840262812498190229564, 5842062378369859987⟩,
  ⟨5683579767338681611023182845267061731996951, -5832118435198043091⟩,
  ⟨5686975356339819825216809706945885263588735, 5822225097395819744⟩,
  ⟨5690359454324060372619792035405976868126366, -5812381937190964035⟩,
  ⟨5693732138802699618247679288732706413763967, 5802588531856594605⟩,
  ⟨5697093486505404450409660396562297055931375, -5792844463634922403⟩,
  ⟨5700443573390686426860240273375514723247437, 5783149319662402222⟩,
  ⟨5703782474656201059431228146291254119849483, -5773502691896257646⟩,
  ⟨5707110264748875728578195256789026765196009, 5763904177042349638⟩,
  ⟨5710427017374869638213468420942652858333025, -5754353376484359919⟩,
  ⟨5713732805509369142279443503835514861538164, 5744849896214260818⟩,
  ⟨5717027701406221697677955917720559809539170, -5735393346764044148⟩,
  ⟨5720311776607411623352148436651802385841073, 5725983343138682179⟩,
  ⟨5723585101952380772457257213176354512958472, -5716619504750294580⟩,
  ⟨5726847747587197153598462567282492283845497, 5707301455353495719⟩,
  ⟨5730099782973574468001760564324662165609579, -5698028822981897442⟩,
  ⟨5733341276897745462163847551975966525275539, 5688801239885742953⟩,
  ⟨5736572297479191929947155779226721418050829, -5679618342470648112⟩,
  ⟨5739792912179234134195995565432682276119711, 5670479771237426937⟩,
  ⟨5743003187809482355700429042862374013679048, -5661385170722978754⟩,
  ⟨5746203190540153216678765309257210353572888, 5652334189442214871⟩,
  ⟨5749392985908253366841677357861651816817531, -5643326479831003313⟩,
  ⟨5752572638825633062496602550514418778457456, 5634361698190110516⟩,
  ⟨5755742213586912113007409784397764058324330, -5625439504630119526⟩,
  ⟨5758901773877280614199762169298611309377372, 5616559563017304603⟩,
  ⟨5762051382780176834956946497409760043082754, -5607721540920442731⟩,
  ⟨5765191102784844571245215610327040905316006, 5598925109558542850⟩,
  ⟨5768320995793772231104152061975247047978388, -5590169943749474242⟩
]

private def r10 : List SmallSamples.FastRow := [
  ⟨5771441123130015864699644053945802706210423, 5581455721859475758⟩,
  ⟨5774551545544408305329337696711552416154753, -5572782125753528185⟩,
  ⟨5777652323222656540258562049760980072825369, 5564148840746572277⟩,
  ⟨5780743515792329384415445190606455954740750, -5555555555555555556⟩,
  ⟨5783825182329737485255006108017693883856258, 5547001962252291220⟩,
  ⟨5786897381366707643482164487578926444707174, -5538487756217113023⟩,
  ⟨5789960170897253391772561689131727355707624, 5530012636093310226⟩,
  ⟨5793013608384143732118459737411937292602697, -5521576303742327212⟩,
  ⟨5796057750765371891926303413215353438532920, 5513178464199712583⟩,
  ⟨5799092654460525919475180269572019212070086, -5504818825631803029⟩,
  ⟨5802118375377062900784616839576636806696845, 5496497099293127467⟩,
  ⟨5805134968916488542309936466207723589180100, -5488212999484517399⟩,
  ⟨5808142489980443827158586144876498573194845, 5479966243511909629⟩,
  ⟨5811140992976700416676982898202955933872607, -5471756551645827921⟩,
  ⟨5814130531825066434270831329589910390092320, 5463583647081530353⟩,
  ⟨5817111159963204234169526466198411706586361, -5455447255899809532⟩,
  ⟨5820082930352361724504866554648431212897143, 5447347107028433026⟩,
  ⟨5823045895483018781524207004588813777685824, -5439282932204211727⟩,
  ⟨5826000107380450259977376730538547376676609, 5431254465935684060⟩,
  ⟨5828945617610207073684758194015667311264591, -5423261445466404301⟩,
  ⟨5831882477283516789991107902507486510271432, 5415303610738823424⟩,
  ⟨5834810737062605152216750027191081514607645, -5407380704358751273⟩,
  ⟨5837730447165939915316058230329539188911040, 5399492471560388960⟩,
  ⟨5840641657373398351724538877720376739785422, -5391638660171920787⟩,
  ⟨5843544417031359756802757401958909462615257, 5383819020581655064⟩,
  ⟨5846438775057724256350732509899168037261138, -5376033305704703573⟩,
  ⟨5849324779946859192353676846385859534593964, 5368281270950189522⟩,
  ⟨5852202479774474337412981512200790446292790, -5360562674188974165⟩,
  ⟨5855071922202427163199481522498639709148671, 5352877275721892363⟩,
  ⟨5857933154483459363724103531353731576763573, -5345224838248487694⟩,
  ⟨5860786223465865810239223152332895718747524, 5337605126836237782⟩,
  ⟨5863631175598097091148104185256012140198992, -5330017908890260858⟩
]

private def r11 : List SmallSamples.FastRow := [
  ⟨5866468056933296767395720117187970002491054, 5322462954123494617⟩,
  ⟨5869296913133774451428527732100399896786123, -5314940034527338760⟩,
  ⟨5872117789475415795930213865739221736284963, 5307448924342752660⟩,
  ⟨5874930730852030457152279783586202355555445, -5299989400031799895⟩,
  ⟨5877735781779639076750132598238831969872564, 5292561240249631451⟩,
  ⟨5880532986400700305595036551479578743678217, -5285164225816899685⟩,
  ⟨5883322388488278873048092885604679977714729, 5277798139692595176⟩,
  ⟨5886104031450155685642946171445768753046867, -5270462766947298887⟩,
  ⟨5888877958332880920018054863775707074474543, 5263157894736842105⟩,
  ⟨5891644211825771056256319160091185495315618, -5255883312276366869⟩,
  ⟨5894402834264850779519132392852784304290688, 5248638810814779677⟩,
  ⟨5897153867636740659993304427924851470593136, -5241424183609591479⟩,
  ⟨5899897353582491503692868190664730210430140, 5234239225902137035⟩,
  ⟨5902633333401366249563866461806317019038456, -5227083734893166934⟩,
  ⟨5905361848054570271619431939158429165529451, 5219957509718805629⟩,
  ⟨5908082938168930928475681317642902390744167, -5212860351426869067⟩,
  ⟨5910796644040527186657253846882458997671179, 5205792062953535517⟩,
  ⟨5913503005638270128386087125715811371500960, -5198752449100363447⟩,
  ⟨5916202062607435139249821882472237499996848, 5191741316511650312⟩,
  ⟨5918893854273146556158873804381236051248214, -5184758473652126342⟩,
  ⟨5921578419643815541335734605101664137918601, 5177803730784977436⟩,
  ⟨5924255797414531933728710317296432403485194, -5170876899950191493⟩,
  ⟨5926926025970410815197523236601088623224078, 5163977794943222513⟩,
  ⟨5929589143389894515072647034146703413122334, -5157106231293967037⟩,
  ⟨5932245187448010763236759473927230210299564, 5150262026246047458⟩,
  ⟨5934894195619587688708320575668933411654842, -5143444998736397009⟩,
  ⟨5937536205082426347817236583653627908088584, 5136654969375141168⟩,
  ⟨5940171252720431453444251008030394312913763, -5129891760425770478⟩,
  ⟨5942799375126700964442686044638818099521185, 5123155195785599747⟩,
  ⟨5945420608606575182267182073660543714683724, -5116445100966508806⟩,
  ⟨5948034989180645989993054537152470252181129, 5109761303075959989⟩,
  ⟨5950642552587726857315870087129761681175773, -5103103630798287705⟩
]

private def r12 : List SmallSamples.FastRow := [
  ⟨5953243334287784223768055654634496668984179, 5096471914376255446⟩,
  ⟨5955837369464830861272163174841235332265351, -5089865985592875783⟩,
  ⟨5958424693029781806263332987190898444853901, 5083285677753488877⟩,
  ⟨5961005339623273440951185864620314849959699, -5076730825668095218⟩,
  ⟨5963579343618446292848620233632172651118577, 5070201265633938295⟩,
  ⟨5966146739123692111466724133172208517053646, -5063696835418333082⟩,
  ⟨5968707559985365771056287449683322654030368, 5057217374241736192⟩,
  ⟨5971261839790462538462401851260889163500454, -5050762722761053746⟩,
  ⟨5973809611869261235544669248092051597755180, 5044332723053182972⟩,
  ⟨5976350909297933816197029450621007543083927, -5037927218598783724⟩,
  ⟨5978885764901121868773704874707598561698926, 5031546054266276081⟩,
  ⟨5981414211254480545686898294726533845267469, -5025189076296060378⟩,
  ⟨5983936280687190413083432030176859283482070, 5018856132284955954⟩,
  ⟨5986452005284437704827353413326713769966387, -5012547071170855109⟩,
  ⟨5988961416889863456509625412253558971521738, 5006261743217588700⟩,
  ⟨5991464547107981986870447152285081551352985, -5000000000000000000⟩,
  ⟨5993961427306569185850679087349349730877720, 4993761694389223373⟩,
  ⟨5996452088619021060482549354744425023289706, -4987546680538164516⟩,
  ⟨5998936561946682981982651766107675815254991, 4981354813867178957⟩,
  ⟨6001414877961150069718662509829342293041668, -4975185951049945679⟩,
  ⟨6003887067106539140181740280916290458115343, 4969039949999532658⟩,
  ⟨6006353159601732641705856897263267903206882, -4962916669854651335⟩,
  ⟨6008813185442594988430039248996576463721567, 4956815970966096903⟩,
  ⟨6011267174404161699896476219170181944461975, -4950737714883371546⟩,
  ⟨6013715156042801745713522209128386087312571, 4944681764341487623⟩,
  ⟨6016157159698353487884754827721771795977294, -4938647983247948033⟩,
  ⟨6018593214496234606710435364902391095210406, 4932636236669900882⟩,
  ⟨6021023349349526389603066557969793956779046, -4926646390821465762⟩,
  ⟨6023447592961032755721403117162877353700210, 4920678313051228880⟩,
  ⟨6025865973825314383014475427113424095812643, -4914731871829904449⟩,
  ⟨6028278520230698298076231556517558092554694, 4908806936738159668⟩,
  ⟨6030685260261263283139648048856201445182548, -4902903378454600799⟩
]

private def r13 : List SmallSamples.FastRow := [
  ⟨6033086221798801448584030155798069487089865, 4897021068743917763⟩,
  ⟨6035481432524756313488203131311159405134366, -4891159880445184858⟩,
  ⟨6037870919922137731032933921685490389931969, 4885319687460315102⟩,
  ⟨6040254711277413989935821556508246209960956, -4879500364742665897⟩,
  ⟨6042632833682381417588716228397097473521323, 4873701788285793601⟩,
  ⟨6045005314036011805159188386912456686116439, -4867923835112354786⟩,
  ⟨6047372179046277969611441143617225118190812, 4862166383263151861⟩,
  ⟨6049733455231957762396165503403587474586262, -4856429311786320904⟩,
  ⟨6052089168924416829451053284325501814639185, 4850712500726659470⟩,
  ⟨6054439346269370422141931890893736369482351, -4845015831115092296⟩,
  ⟨6056784013228624553856741846868794475952548, 4839339184958272743⟩,
  ⟨6059123195581796792138863059939630137713928, -4833682445228317977⟩,
  ⟨6061456918928016971510676256452973609274245, 4828045495852675788⟩,
  ⟨6063785208687608107490833968030211243160015, -4822428221704121134⟩,
  ⟨6066108090103747787747666806325050253792258, 4816830508590880380⟩,
  ⟨6068425588244110311854664196600283386244253, -4811252243246881371⟩,
  ⟨6070737728002489846720284573972543969526793, 4805693313322127397⟩,
  ⟨6073044534100404860451749189443713508162302, -4800153607373193239⟩,
  ⟨6075346031088684093179276602510624949667384, 4794633014853841426⟩,
  ⟨6077642243349034319211780695125554787211128, -4789131426105756964⟩,
  ⟨6079933195095590150815780263698049655679541, 4783648732349398703⟩,
  ⟨6082218910376446129904586215819244843627524, -4778184825674965693⟩,
  ⟨6084499413075171349993212129742753700355931, 4772739599033476742⟩,
  ⟨6086774726912306846914399275565846643573588, -4767312946227961578⟩,
  ⟨6089044875446845993001195960731410868568928, 4761904761904761904⟩,
  ⟨6091309882077698125720254180896621708468751, -4756514941544940790⟩,
  ⟨6093569770045135638086007257845275703169518, 4751143381455798744⟩,
  ⟨6095824562432224754597805150870326004698345, -4745789978762494977⟩,
  ⟨6098074282166240212918574873896036858930042, 4740454631399772247⟩,
  ⟨6100318952020064068053337331181316594773906, -4735137238103783835⟩,
  ⟨6102558594613568832387673512026646192503356, 4729837698404021122⟩,
  ⟨6104793232414985161608745472192239138089866, -4724555912615340341⟩
]

private def r14 : List SmallSamples.FastRow := [
  ⟨6107022887742254293253521790826110001418354, 4719291781830087031⟩,
  ⟨6109247582764365441409241261755603256421466, -4714045207910316830⟩,
  ⟨6111467339502678347928706951002536888197898, 4708816093480111153⟩,
  ⟨6113682179832231187416595736532374808180114, -4703604341917986464⟩,
  ⟨6115892125483034020191481536407001994905006, 4698409857349395725⟩,
  ⟨6118097198041347984430613698291673613230179, -4693232544639320769⟩,
  ⟨6120297418950950415759599518234685973967733, 4688072309384954230⟩,
  ⟨6122492809514386079655969033184908946111149, -4682929057908469830⟩,
  ⟨6124683390894204699193131381153483534418098, 4677802697249879675⟩,
  ⟨6126869184114184957858467725390784885313749, -4672693135159977424⟩,
  ⟨6129050210060545154435270328640703649530454, 4667600280093366011⟩,
  ⟨6131226489483140684241976407952736894118762, -4662524041201568829⟩,
  ⟨6133398042996648518372725193274526539654403, 4657464328326223095⟩,
  ⟨6135564891081738849979773679789011302181563, -4652421051992354338⟩,
  ⟨6137727054086234074079847181258709941564600, 4647394123401730782⟩,
  ⟨6139884552226255264852200518194617877796293, -4642383454426296579⟩,
  ⟨6142037405587356311925168894691070554622812, 4637388957601682725⟩,
  ⟨6144185634125645874719456996127064046664258, -4632410546120794636⟩,
  ⟨6146329257668897311529531288734268986150620, 4627448133827475250⟩,
  ⟨6148468295917646737678442158326723150251027, -4622501635210242684⟩,
  ⟨6150602768446279364775424739806902480203796, 4617570965396101322⟩,
  ⟨6152732694704104270838942124456537916496930, -4612656040144425409⟩,
  ⟨6154858094016417748819690473326000953389511, 4607756775840914069⟩,
  ⟨6156978985585555378867746738094227328289623, -4602873089491616833⟩,
  ⟨6159095388491932967534786091310976335380620, 4598004898717028641⟩,
  ⟨6161207321695076494985422899862113194896313, -4593152121746253432⟩,
  ⟨6163314804034641209210546098340228816288361, 4588314677411235318⟩,
  ⟨6165417854231420004189351604232659401376067, -4583492485141056476⟩,
  ⟨6167516490888341216934959612874109179654738, 4578685464956300799⟩,
  ⟨6169610732491455976380395715720085664513083, -4573893537463482458⟩,
  ⟨6171700597410915235116677831399616613886990, 4569116623849538445⟩,
  ⟨6173786103901936613082165177439596184550370, -4564354645876384279⟩
]

private def r15 : List SmallSamples.FastRow := [
  ⟨6175867270105761180421583112596765768705122, 4559607525875531978⟩,
  ⟨6177944114050600304883643440168992303092535, -4554875186742769493⟩,
  ⟨6180016653652572687307350812175901552726734, 4550157551932900738⟩,
  ⟨6182084906716631706958351398846611735794191, -4545454545454545455⟩,
  ⟨6184148890937483196717480954930149353334294, 4540766091864998041⟩,
  ⟨6186208623900493766393458306070805091312730, -4536092116265144627⟩,
  ⟨6188264123082589790729910831250545505080272, 4531432544294437552⟩,
  ⟨6190315405853147177003085467800144450541958, -4526787302125926547⟩,
  ⟨6192362489474872025460177603043275581279157, 4522156316461345793⟩,
  ⟨6194405391104672294228696941570723666875048, -4517539514526256189⟩,
  ⟨6196444127794520578734190325015084653003324, 4512936824065242032⟩,
  ⟨6198478716492308114096472852876286429174678, -4508348173337161448⟩,
  ⟨6200509174042690107432806650235038141082490, 4503773491110449809⟩,
  ⟨6202535517187922505479746994911348710117923, -4499212706658475491⟩,
  ⟨6204557762568690301453193385036368348642067, 4494665749754947241⟩,
  ⟨6206575926724927483598092810375063482751714, -4490132550669372518⟩,
  ⟨6208590026096628726434807275956213826396439, 4485613040162566090⟩,
  ⟨6210600077024652924287949581672072725752077, -4481107149482208292⟩,
  ⟨6212606095751518665285091137984393023008233, 4476614810358452236⟩,
  ⟨6214608098422191742636742242594916054727587, -4472135954999579393⟩,
  ⟨6216606101084864798654996013667305070444589, 4467670516087702866⟩,
  ⟨6218600119691729195635817360466429809354624, -4463218426774517788⟩,
  ⟨6220590170099739206418761115635610031825487, 4458779620677098182⟩,
  ⟨6222576268071368616147539581662760843158341, -4454354031873739745⟩,
  ⟨6224558429275359825484957600139176796416262, 4449941594899847893⟩,
  ⟨6226536669287465544285928531233501986339362, -4445542244743870561⟩,
  ⟨6228511003591183163502220120053162914257804, 4441155916843275111⟩,
  ⟨6230481447578481891881905050632645531024686, -4436782547080568852⟩,
  ⟨6232448016550522742834863856059758648526301, 4432422071779362550⟩,
  ⟨6234410725718371455662771309480016447836571, -4428074427700476442⟩,
  ⟨6236369590203704434197461600881722300541616, 4423739552038088149⟩,
  ⟨6238324625039507784755089093123589112679274, -4419417382415922028⟩
]

private def r16 : List SmallSamples.FastRow := [
  ⟨6240275845170769534194763142655430651179620, 4415107856883479355⟩,
  ⟨6242223265455165107769026436219432019689994, -4410810913912308908⟩,
  ⟨6244166900663736145369361648279628460153631, 4406526492392317366⟩,
  ⟨6246106765481562733702551993184725876357395, -4402254531628119079⟩,
  ⟨6248042874508429130882894247737303008717528, 4397994971335424660⟩,
  ⟨6249975242259483058890680535932803461612430, -4393747751637467982⟩,
  ⟨6251903883165888638328745625363517173833111, 4389512813061471007⟩,
  ⟨6253828811575473038905943139166035948557138, -4385290096535146074⟩,
  ⟨6255750041753366918088895706517836463520974, 4381079543383235088⟩,
  ⟨6257667587882638719390994627665139582864761, -4376881095324085222⟩,
  ⟨6259581464064922900810143176913095293718108, 4372694694466260620⟩,
  ⟨6261491684321042162983888254085879029258677, -4368520283305189710⟩,
  ⟨6263398262591623745702116646818080713335545, 4364357804719847625⟩,
  ⟨6265301212737709860503158385663248658460751, -4360207201969473363⟩,
  ⟨6267200548541362326178698942415483746037910, 4356068418690321196⟩,
  ⟨6269096283706261473126117300720361276770964, -4351941398892445955⟩,
  ⟨6270988431858299381613505663620392236884526, 4347826086956521739⟩,
  ⟨6272877006546167518162460593713421977960844, -4343722427630693669⟩,
  ⟨6274762021241938833406540847564749033358096, 4339630366027462246⟩,
  ⟨6276643489341644383948844418247386403025232, -4335549847620599959⟩,
  ⟨6278521424165844539920250814602726193181446, 4331480818242099699⟩,
  ⟨6280395838960194839130292899050551492127420, -4327423224079154645⟩,
  ⟨6282266746896006547905158150249464641088514, 4323377011671169185⟩,
  ⟨6284134161070801987921768360738252454793199, -4319342127906800550⟩,
  ⟨6285998094508864687573049666943927880250193, 4315318520021030738⟩,
  ⟨6287858560161784415637185301953413685946315, -4311306135592268405⟩,
  ⟨6289715570908997154272649064851488759095643, 4307304922539480323⟩,
  ⟨6291569139558320067620959286910117889618840, -4303314829119352095⟩,
  ⟨6293419278846481521570185612584650136806452, 4299335803923477714⟩,
  ⟨6295266001439646209514102194664038606980800, -4295367795875577691⟩,
  ⟨6297109319933935438234332275555534631887588, 4291410754228745336⟩,
  ⟨6298949246855942627335695225164009375965470, -4287464628562720935⟩
]

private def r17 : List SmallSamples.FastRow := [
  ⟨6300785794663244074978075785435389290585716, 4283529368781193400⟩,
  ⟨6302618975744905041971317543389200607165109, -4279604925109129162⟩,
  ⟨6304448802421981205632732621597660752789660, 4275691248090127887⟩,
  ⟨6306275286948015534149654370896218526713902, -4271788288583804785⟩,
  ⟨6308098441509530631541879577270666155610430, 4267895997763199122⟩,
  ⟨6309918278226516602680694365875681146948177, -4264014327112208686⟩,
  ⟨6311734809152914487192299464249765142731658, 4260143228423049848⟩,
  ⟨6313548046277095310453694433107251527316134, -4256282653793742967⟩,
  ⟨6315358001522334799278298284924590651810391, 4252432555625622789⟩,
  ⟨6317164686747283809286629670982787407238286, -4248592886620873606⟩,
  ⟨6318968113746434510364100241180160508072936, 4244763599780088815⟩,
  ⟨6320768294250582376023249161791896918593360, -4240944648399854665⟩,
  ⟨6322565239927284021911426936844781764250513, 4237135986070357843⟩,
  ⟨6324358962381310938136886919845585187820187, -4233337566673016678⟩,
  ⟨6326149473155099159526329954911165640364170, 4229549344378135635⟩,
  ⟨6327936783729194917375040562502073641464453, -4225771273642582888⟩,
  ⟨6329720905522696315706723432760781540057166, 4222003309207490635⟩,
  ⟨6331501849893691074523870446151348508895153, -4218245406095977966⟩,
  ⟨6333279628139690382000836988617740982531741, 4214497519610895952⟩,
  ⟨6335054251498058897050660149611052549694304, -4210759605332594765⟩,
  ⟨6336825731146440943182890826842209311554696, 4207031619116712511⟩,
  ⟨6338594078203182934063219268253316772875699, -4203313517091985596⟩,
  ⟨6340359303727752070686333691133282548226812, 4199605255658080302⟩,
  ⟨6342121418721151349581150896887563800985844, -4195906791483445407⟩,
  ⟨6343880434126330920982184809384138478093196, 4192218081503185535⟩,
  ⟨6345636360828595835422264123494743449485735, -4188539082916955070⟩,
  ⟨6347389209656010216729966195939629164177721, 4184869753186872333⟩,
  ⟨6349138991379797898949895262446801040777740, -4181210050035453854⟩,
  ⟨6350885716714739564245195189124892851255697, 4177559931443568449⟩,
  ⟨6352629396319566418389348237938763886088759, -4173919355648410943⟩,
  ⟨6354370040797350440008271498262571397493346, 4170288281141495253⟩,
  ⟨6356107660695891239293883202594110817747748, -4166666666666666667⟩
]

private def r18 : List SmallSamples.FastRow := [
  ⟨6357842266508099561476575307270688407001856, 4163054471218133055⟩,
  ⟨6359573868672377469916301357204429639251668, -4159451654038514850⟩,
  ⟨6361302477572995243250176290305584468837322, 4155858174616913527⟩,
  ⟨6363028103540465020618495608504452381170880, -4152273992686998442⟩,
  ⟨6364750756851911228580824966734550182666159, 4148699068225111757⟩,
  ⟨6366470447731437822929198980084663986531672, -4145133361448391309⟩,
  ⟨6368187186350492378206412716994187070181449, 4141576832812911169⟩,
  ⟨6369900982828227057343805221813072275131018, -4138029443011839750⟩,
  ⟨6371611847231856493444737248636557653625614, 4134491152973615206⟩,
  ⟨6373319789577012615357072384270674758305039, -4130961923860137998⟩,
  ⟨6375024819828096448300300497569672677766357, 4127441717064980368⟩,
  ⟨6376726947898626920440414966725238300072426, -4123930494211612604⟩,
  ⟨6378426183651586705938191756430210747687082, 4120428217151645837⟩,
  ⟨6380122536899765134634041828404061831664210, -4116934847963091261⟩,
  ⟨6381816017406098198175042566085356679655899, 4113450348948635533⟩,
  ⟨6383506634884005682037024156864153436201841, -4109974682633932223⟩,
  ⟨6385194398997725452546619743650148639263594, 4106507811765909094⟩,
  ⟨6386879319362644927664911410190882981839442, -4103049699311091092⟩,
  ⟨6388561405545629759955646694542493904750654, 4099600308453938812⟩,
  ⟨6390240667065349759826892518020473624006850, -4096159602595202333⟩,
  ⟨6391917113392602086805366528791062906538358, 4092727545350290199⟩,
  ⟨6393590753950631736277472394833691291322912, -4089304100547653432⟩,
  ⟨6395261598115449348810199172881456686923272, 4085889232227184359⟩,
  ⟨6396929655216146368848460267749430687924958, -4082482904638630164⟩,
  ⟨6398594934535207579273080506579146132115629, 4079085082240020916⟩,
  ⟨6400257445308821037995427378247203333271484, -4075695729696112009⟩,
  ⟨6401917196727185442460562470208774159861676, 4072314811876840781⟩,
  ⟨6403574197934814947630700542400829426408500, -4068942293855797216⟩,
  ⟨6405228458030841462724646489156446239168778, 4065578140908708538⟩,
  ⟨6406879986069314451696675625293691429613639, -4062222318511937581⟩,
  ⟨6408528791059498262149972234846691766524880, 4058874792340994744⟩,
  ⟨6410174881966167007095188039178736377614645, -4055535528269063455⟩
]

private def r19 : List SmallSamples.FastRow := [
  ⟨6411818267709897023683870012727617039778852, 4052204492365538904⟩,
  ⟨6413458957167356932769380558109978953916548, -4048881650894580010⟩,
  ⟨6415096959171595322874438111337492313701080, 4045566970313674384⟩,
  ⟨6416732282512326081874489334634531081033947, -4042260417272216226⟩,
  ⟨6418364935936211399439732593576050936686846, 4038961958610096961⟩,
  ⟨6419994928147142463015694688740668851920972, -4035671561356308533⟩,
  ⟨6421622267806517869862767943186120932549264, 4032389192727559161⟩,
  ⟨6423246963533519777418992685782838733685054, -4029114820126901493⟩,
  ⟨6424869023905387813997571678610190824714198, 4025848411142372966⟩,
  ⟨6426488457457690771581079673434143093351014, -4022589933545648296⟩,
  ⟨6428105272684596102228035390149723729876759, 4019339355290703920⟩,
  ⟨6429719478039137239364387900684897986126304, -4016096644512494315⟩,
  ⟨6431331081933478764992488542577773232384613, 4012861769525640025⟩,
  ⟨6432940092739179443613227686890858844195186, -4009634698823127313⟩,
  ⟨6434546518787453143423168284113028949041509, 4006415401075019273⟩,
  ⟨6436150368369427665117661164320550581754523, -4003203845127178338⟩,
  ⟨6437751649736401498403037332904750558102167, 3999999999999999999⟩,
  ⟨6439350371100098526095997430715386921648363, -3996803834887157694⟩,
  ⟨6440946540632920695466216246775508541706339, 3993615319154358664⟩,
  ⟨6442540166468198676258909479319828384893006, -3990434422338110761⟩,
  ⟨6444131256700440524617630288904573699488044, 3987261114144499996⟩,
  ⟨6445719819385578371913834671972595346532931, -3984095364447978800⟩,
  ⟨6447305862541213157278738033665594083779474, 3980937143290164826⟩,
  ⟨6448889394146857422424641905855940626399805, -3977786420878650227⟩,
  ⟨6450470422144176187137201502376805822688409, 3974643167585821265⟩,
  ⟨6452048954437225923616994290756787877452847, -3971507353947688188⟩,
  ⟨6453624998892691647648200140942480034399274, 3968378950662725220⟩,
  ⟨6455198563340122144374178618867936611158229, -3965257928590720608⟩,
  ⟨6456769655572163346264192928451678064079200, 3962144258751636585⟩,
  ⟨6458338283344789880662447731785217473391481, -3959037912324479185⟩,
  ⟨6459904454377534804119945006358085506054318, 3955938860646177760⟩,
  ⟨6461468176353717540521384183433423616053863, -3952847075210474165⟩
]

private def r20 : List SmallSamples.FastRow := [
  ⟨6463029456920670039833406538001600185867994, 3949762527666821444⟩,
  ⟨6464588303689961174116876175403979274285898, -3946685189819291986⟩,
  ⟨6466144724237619387264568503548033086874735, 3943615033625494992⟩,
  ⟨6467698726104353614746569818169728984230228, -3940552031195503224⟩,
  ⟨6469250316795772489468847083494560379731991, 3937496154790788879⟩,
  ⟨6470799503782601849675794171219156640900844, -3934447376823168552⟩,
  ⟨6472346294500900564655069215657540411813203, 3931405669853757146⟩,
  ⟨6473890696352274693832677312064632522816225, -3928371006591930692⟩,
  ⟨6475432716704089994677993951684826923884814, 3925343359894297931⟩,
  ⟨6476972362889682794672238229475870451931733, -3922322702763680639⟩,
  ⟨6478509642208569242429762304908062644734276, 3919309008348102525⟩,
  ⟨6480044561926652952899396609037103012782649, -3916302249939786707⟩,
  ⟨6481577129276431061412951071198225081804058, 3913302400974161596⟩,
  ⟨6483107351457198701189793810589903923783099, -3910309435028875177⟩,
  ⟨6484635235635251918750183344395713532633277, 3907323325822817541⟩,
  ⟨6486160788944089041535691858870113860678172, -3904344047215151637⟩,
  ⟨6487684018484610511882599331283593980199494, 3901371573204352123⟩,
  ⟨6489204931325317201343535534673530006608395, -3898405877927252249⟩,
  ⟨6490723534502507219203873850819824101042781, 3895446935658098587⟩,
  ⟨6492239835020471228892412391030195780145561, -3892494720807613184⟩,
  ⟨6493753839851686285840689588478707276417027, 3889549207922061178⟩,
  ⟨6495265555937008210201848961034813374772320, -3886610371682315784⟩,
  ⟨6496774990185862507698267296360970845040720, 3883678186902886527⟩,
  ⟨6498282149476433851727168587665900157255575, -3880752628530775945⟩,
  ⟨6499787040655854139715139508557220906399828, 3877833671643657955⟩,
  ⟨6501289670540389136575818266334675141270320, -3874921291445571891⟩,
  ⟨6502790045915623717990024864172107723936653, 3872015463254020629⟩,
  ⟨6504288173536645726094215019661132501948082, -3869116162458821920⟩,
  ⟨6505784060128228450031350446645665731345882, 3866223364392627272⟩,
  ⟨6507277712385011743688063451048086958167795, -3863337043938292148⟩,
  ⟨6508769136971681792813332681390744046137150, 3860457174388893443⟩,
  ⟨6510258340523149543586758587656588274661836, -3857583724283207958⟩
]

private def r21 : List SmallSamples.FastRow := [
  ⟨6511745329644727804578911164356338205468620, 3854716649007923907⟩,
  ⟨6513230110912307033922098676106607780972618, -3851855869488410981⟩,
  ⟨6514712690872529823387254377219952392993435, 3849001220472325644⟩,
  ⟨6516193076042964090941439126046990345761299, -3846152330461630384⟩,
  ⟨6517671272912274993240691935320512027490737, 3843308355028583013⟩,
  ⟨6519147287940395569394608851996723944752084, -3840467410171766212⟩,
  ⟨6520621127558696127222074365147141443445761, 3837625420802766694⟩,
  ⟨6522092798170152383101990315473843879340066, -3834773883624214627⟩,
  ⟨6523562306149512366408626813756022749802151, 3831895714879576536⟩,
  ⟨6525029657843462099408340023965663078346907, -3828957894601790649⟩,
  ⟨6526494859570790063382845148810061954033087, 3825899046700673988⟩,
  ⟨6527957917622550461633982148649258082683120, -3822609490431707349⟩,
  ⟨6529418838262225289915949461206053030088496, 3818900845283195174⟩,
  ⟨6530877627725885224733290351787715756986515, -3814462272671584331⟩,
  ⟨6532334292222349339836480840855134021885720, 3808801309181739217⟩,
  ⟨6533788837933343661141770999178553307860897, -3801169439109446234⟩,
  ⟨6535241271013658570197956580594376375165005, 3790476403191043762⟩,
  ⟨6536691597591305066219989523417086030690732, -3775202737766572275⟩,
  ⟨6538139823767669896607758069822955176012852, 3753326589168982633⟩,
  ⟨6539585955617669565767964631357344605336613, -3722287103876013074⟩,
  ⟨6541029999189903231957786795253360438753534, 3679010595520168710⟩,
  ⟨6542471960506804501770908967844036102669439, -3620024817129987233⟩,
  ⟨6543911845564792131789544252101731421967956, 3541678936000136319⟩,
  ⟨6545349660334419646830213633658967014368265, -3440471372252160363⟩,
  ⟨6546785410760523884116297990910534123964374, 3313465750141157733⟩,
  ⟨6548219102762372472616713643956816277224146, -3158750527743769649⟩,
  ⟨6549650742233810256697470111591413183236226, 2975876217938131537⟩,
  ⟨6551080335043404673141335652811908144839048, -2766192120566164539⟩,
  ⟨6552507887034590090500348424028000572984151, 2533007665207600892⟩,
  ⟨6553933404025811119656455273791072286822999, -2281524165821698743⟩,
  ⟨6555356891810664904377123102919300701137218, 2018518803231889012⟩,
  ⟨6556778356158042400565336306714188708274467, -1751807120550049752⟩
]

private def r22 : List SmallSamples.FastRow := [
  ⟨6558197802812268652816955239920887053068900, 1489553201860616899⟩,
  ⟨6559615237493242076812952238646146570566529, -1239527493612096958⟩,
  ⟨6561030665896572755989551010356168886527726, 1008423036993839508⟩,
  ⟨6562444093693719760845759853558576464861598, -801328884214193041⟩,
  ⟨6563855526532127499165197056799223103652343, 621427796788041956⟩,
  ⟨6565264970035361105347445987197398304360438, -469942061924077944⟩,
  ⟨6566672429803240876963436015326462331468284, 346306982026766308⟩,
  ⟨6568077911411975766569511905044378923630920, -248516228349636260⟩,
  ⟨6569481420414295936735917156352553328892080, 173563446854310331⟩,
  ⟨6570882962339584386167364719697008537948039, -117902221241818064⟩,
  ⟨6572282542694007654716190352756635544152335, 77859176289721676⟩,
  ⟨6573680166960645615012268672937755311753692, -49957016008362674⟩,
  ⟨6575075840599620358358408831184434801085055, 31128998994828276⟩,
  ⟨6576469569048224182465325007062856545790204, -18828033662091209⟩,
  ⟨6577861357721046688526486061886693501407600, 11048645964622721⟩,
  ⟨6579251212010100995060178292903945321122342, -6287422561323045⟩,
  ⟨6580639137284949075873955058496620550265105, 3468097623114988⟩,
  ⟨6582025138892826229435286985233883642550018, -1853358273257406⟩,
  ⟨6583409222158764686861656555633341439664507, 959110055493543⟩,
  ⟨6584791392385716365673551281549362063391093, -480403265996756⟩,
  ⟨6586171654854674776384790698814286884545474, 232784388899359⟩,
  ⟨6587550014824796088936364514310960872366163, -109065472163783⟩,
  ⟨6588926477533519365912452968843267889028379, 49382522717192⟩,
  ⟨6590301048196685969410536549383028038668611, -21595806580802⟩,
  ⟨6591673732008658148371471421535154227884700, 9116384369328⟩,
  ⟨6593044534142436813110100312122906778505615, -3712510023208⟩,
  ⟨6594413459749778503722377131218973571147098, 1457557443559⟩,
  ⟨6595780513961311558981098583264493587113931, -551318975010⟩,
  ⟨6597145701886651492269148698785098306378104, 200765424144⟩,
  ⟨6598509028614515581036664060616605733604926, -70332280505⟩,
  ⟨6599870499212836676206710057035072803447020, 23683779804⟩,
  ⟨6601230118728876237892913439101078958819642, -7659601194⟩
]

private def r23 : List SmallSamples.FastRow := [
  ⟨6602587892189336603732015574328852050388400, 2376969677⟩,
  ⟨6603943824600472496074485968340635565746654, -707097967⟩,
  ⟨6605297920948201774217158875080538335234480, 201427982⟩,
  ⟨6606650186198215437803319247173987939576435, -54885353⟩,
  ⟨6608000625296086887457760110375697846689897, 14287765⟩,
  ⟨6609349243167380448667054003930414068072323, -3548758⟩,
  ⟨6610696044717759164858618839634512883788855, 839806⟩,
  ⟨6612041034833091865576105925839412619323689, -189063⟩,
  ⟨6613384218379559515593187608330308127381444, 40423⟩,
  ⟨6614725600203760850752966726559840705994076, -8194⟩,
  ⟨6616065185132817306265962697136421862324054, 1571⟩,
  ⟨6617402977974477243145942438754608971560669, -285⟩,
  ⟨6618738983517219478409751560466456731199992, 48⟩,
  ⟨6620073206530356124614755358059265191299553, -8⟩,
  ⟨6621405651764134744255513402866933928276123, 1⟩,
  ⟨6622736323949839824489879155604879981197809, -1⟩,
  ⟨6624065227799893577613830475930778945926595, 0⟩,
  ⟨6625392368007956072653991595385406778375039, -1⟩,
  ⟨6626717749249024703396995632710663929783095, 0⟩,
  ⟨6628041376179532998125552697127109979730317, -1⟩,
  ⟨6629363253437448776282325771892941551865234, 0⟩,
  ⟨6630683385642371657234468705111804476164059, -1⟩,
  ⟨6632001777395629926263941646697851122911337, 0⟩,
  ⟨6633318433280376762861483129488570880989238, -1⟩,
  ⟨6634633357861685836355378747856769619159761, 0⟩,
  ⟨6635946555686646273859918166096994667596660, -1⟩,
  ⟨6637258031284457005482669195652381380697189, 0⟩,
  ⟨6638567789166520491684414195118720282759199, -1⟩,
  ⟨6639875833826535837640784424944365584408542, 0⟩,
  ⟨6641182169740591299410286658610646820256604, -1⟩,
  ⟨6642486801367256186669537815285016228868372, 0⟩
]

def rows : List SmallSamples.FastRow := [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23].flatten

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rows_eq : rows = SmallSamples.fastRows := by decide +kernel

end G6Batch

end

section

namespace G6Batch

def pairOK (p : ℕ × Bool) : Bool :=
  centerOK (SmallSamples.fastSum cis rows p.1) &&
    sideOK p.2 (SmallSamples.fastSum cis rows (p.1+100000000))

theorem bounds_of_check {q : ℕ} {b : Bool} (hu : G6HeightData.ordinate q ≤ 812)
    (hc : pairOK (q,b) = true) :
    ‖G6ZeroBall.eta (G6ZeroBall.center (G6HeightData.ordinate q))‖ ≤ 1e-11 ∧
    1e-9 ≤ ‖G6ZeroBall.eta (G6ZeroBall.center (G6HeightData.ordinate q) + (1e-8:ℂ)*Complex.I)‖ := by
  have hqR : (q : ℝ) ≤ 8120000000000000000 := by
    unfold G6HeightData.ordinate at hu
    linarith only [hu]
  have hqN : q ≤ 8120000000000000000 := by exact_mod_cast hqR
  have hok : SmallSamples.CisSound cis := by
    intro a ha
    rw [cis_eq]
    exact (G6Fast.cis_ok a ha).trans_eq (by norm_num)
  change (centerOK (SmallSamples.fastSum cis rows q) &&
    sideOK b (SmallSamples.fastSum cis rows (q+100000000))) = true at hc
  obtain ⟨hc1,hc2⟩ := Bool.and_eq_true_iff.mp hc
  have ha := center_sound _ hc1
  have hb := side_sound _ _ hc2
  rw [rows_eq] at ha hb
  have hr := SmallSamples.samples_of_fast_bounds cis hok q (by omega)
    (show ‖SmallSamples.decode (SmallSamples.fastSum cis SmallSamples.fastRows q)‖ ≤ 1/1000000000000 from
      ha.trans_eq (by norm_num))
    (show (1/100000000 : ℝ) ≤ ‖SmallSamples.decode (SmallSamples.fastSum cis SmallSamples.fastRows (q+100000000))‖ from
      (by norm_num : (1/100000000:ℝ) = 1e-8).trans_le hb)
  dsimp only at hr
  convert hr using 1 <;> norm_num [G6ZeroBall.eta,G6ZeroBall.center,SmallSamples.samplePoint,
    GoldbachChebyshevEndpoint.Accelerated.etaDenominator,GoldbachChebyshevEndpoint.Accelerated.natPower]

end G6Batch

end

section

namespace G6Batch

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified0 : pairOK (141347251417346937, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified1 : pairOK (210220396387715549, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified2 : pairOK (250108575801456887, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified3 : pairOK (304248761258595132, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified4 : pairOK (329350615877391896, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified5 : pairOK (375861781588256712, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified6 : pairOK (409187190121474951, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified7 : pairOK (433270732809149995, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified8 : pairOK (480051508811671597, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified9 : pairOK (497738324776723021, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified10 : pairOK (529703214777144606, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified11 : pairOK (564462476970633948, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified12 : pairOK (593470440026023530, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified13 : pairOK (608317785246098098, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified14 : pairOK (651125440480816066, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified15 : pairOK (670798105294941737, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified16 : pairOK (695464017111739792, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified17 : pairOK (720671576744819075, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified18 : pairOK (757046906990839331, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified19 : pairOK (771448400688748053, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified20 : pairOK (793373750202493679, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified21 : pairOK (829103808540860301, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified22 : pairOK (847354929805170501, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified23 : pairOK (874252746131252294, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified24 : pairOK (888091112076344654, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified25 : pairOK (924918992705584842, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified26 : pairOK (946513440405198869, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified27 : pairOK (958706342282453097, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified28 : pairOK (988311942181936922, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified29 : pairOK (1013178510057313912, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified30 : pairOK (1037255380404783394, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified31 : pairOK (1054466230523260944, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified32 : pairOK (1071686111842764075, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified33 : pairOK (1110295355431696745, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified34 : pairOK (1118746591769926370, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified35 : pairOK (1143202209154527127, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified36 : pairOK (1162266803208575543, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified37 : pairOK (1187907828659762173, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified38 : pairOK (1213701250024206459, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified39 : pairOK (1229468292935525882, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified40 : pairOK (1242568185543457671, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified41 : pairOK (1275166838795964951, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified42 : pairOK (1295787041999560509, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified43 : pairOK (1310876885309326567, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified44 : pairOK (1334977372029975864, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified45 : pairOK (1347565097533738713, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified46 : pairOK (1381160420545334432, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified47 : pairOK (1397362089521213889, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified48 : pairOK (1411237074040211237, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified49 : pairOK (1431118458076206327, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified50 : pairOK (1460009824867655185, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified51 : pairOK (1474227653425596020, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified52 : pairOK (1500535204207848803, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified53 : pairOK (1509252576122414667, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified54 : pairOK (1530246938111988961, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified55 : pairOK (1561129092942378675, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified56 : pairOK (1575975918175940598, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified57 : pairOK (1588499881714204987, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified58 : pairOK (1611889641375960275, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified59 : pairOK (1630307096871819872, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified60 : pairOK (1655370691879004188, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified61 : pairOK (1671844399781745134, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified62 : pairOK (1690945154155688214, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified63 : pairOK (1699119764794116989, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified64 : pairOK (1734115365195915529, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified65 : pairOK (1747541915233657258, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified66 : pairOK (1764414342977104188, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified67 : pairOK (1783774077760999772, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified68 : pairOK (1799164840202569961, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified69 : pairOK (1822070784843664619, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified70 : pairOK (1848744678483875088, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified71 : pairOK (1855987836777074714, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified72 : pairOK (1872289225835018519, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified73 : pairOK (1894161586560169370, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified74 : pairOK (1920266563607137865, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified75 : pairOK (1930797266038457040, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified76 : pairOK (1952653966795292353, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified77 : pairOK (1968764818409583169, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified78 : pairOK (1980153096762519124, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified79 : pairOK (2012647519437037887, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified80 : pairOK (2024935945141405342, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified81 : pairOK (2041896718031045543, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified82 : pairOK (2053946972021632860, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified83 : pairOK (2079062588878062098, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified84 : pairOK (2095765097168562598, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified85 : pairOK (2116908625953653075, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified86 : pairOK (2133479193597126661, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified87 : pairOK (2145470447834914232, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified88 : pairOK (2161695385082637002, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified89 : pairOK (2190675963490213789, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified90 : pairOK (2207149188393140033, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified91 : pairOK (2214307055546933387, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified92 : pairOK (2240070002546043352, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified93 : pairOK (2249833246695822875, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified94 : pairOK (2274214442796792913, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified95 : pairOK (2293374133055253481, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified96 : pairOK (2312501887004991647, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified97 : pairOK (2319872352531802486, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified98 : pairOK (2336934041789083006, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified99 : pairOK (2365242296658162058, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified100 : pairOK (2377698204809252040, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified101 : pairOK (2395554775733276287, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified102 : pairOK (2410491577962165864, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified103 : pairOK (2428232719342226000, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified104 : pairOK (2440708984970781582, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified105 : pairOK (2471369900748974994, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified106 : pairOK (2481019900601484592, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified107 : pairOK (2495736896447072091, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified108 : pairOK (2510149477950160011, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified109 : pairOK (2530699867479994771, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified110 : pairOK (2553062564549140227, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified111 : pairOK (2563807136944344777, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified112 : pairOK (2586104394915313682, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified113 : pairOK (2598744069896780003, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified114 : pairOK (2608050845045968701, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified115 : pairOK (2635738939048701322, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified116 : pairOK (2655578518388763202, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified117 : pairOK (2666149737815010724, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified118 : pairOK (2679219150828240594, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified119 : pairOK (2699704490239976025, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified120 : pairOK (2714940556416449990, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified121 : pairOK (2734596091884032870, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified122 : pairOK (2755874926493438412, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified123 : pairOK (2764520495031329386, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified124 : pairOK (2782507435298419544, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified125 : pairOK (2792292509277451892, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified126 : pairOK (2824651147650520962, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified127 : pairOK (2832111857332338674, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified128 : pairOK (2848359639809047241, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified129 : pairOK (2866674453630028842, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified130 : pairOK (2879119205014221871, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified131 : pairOK (2895798549292188341, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified132 : pairOK (2918462913290673958, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified133 : pairOK (2935584341393562853, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified134 : pairOK (2949653696192655421, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified135 : pairOK (2955732548789582923, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified136 : pairOK (2979792770619434152, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified137 : pairOK (2998403260537213129, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified138 : pairOK (3016493254621941836, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified139 : pairOK (3026967495896069170, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified140 : pairOK (3048643713408572977, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified141 : pairOK (3057289126020368092, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified142 : pairOK (3072194961281700547, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified143 : pairOK (3101094631467018988, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified144 : pairOK (3111651415303560032, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified145 : pairOK (3124278011806008919, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified146 : pairOK (3139852857311589229, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified147 : pairOK (3154756160894757338, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified148 : pairOK (3177348059423701803, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified149 : pairOK (3188531042563165979, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified150 : pairOK (3211601343091135782, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified151 : pairOK (3221445586724829322, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified152 : pairOK (3234669695575120505, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified153 : pairOK (3248628660517396132, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified154 : pairOK (3274439012619054573, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified155 : pairOK (3290330716804809340, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified156 : pairOK (3299532397282338663, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified157 : pairOK (3314744675826634243, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified158 : pairOK (3336453785248698505, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified159 : pairOK (3342113548332443832, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified160 : pairOK (3368418504283906847, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified161 : pairOK (3383399928508066118, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified162 : pairOK (3398582167253635401, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified163 : pairOK (3410422611110465604, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified164 : pairOK (3420548775103635854, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified165 : pairOK (3446617029402523370, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified166 : pairOK (3463478705660099473, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified167 : pairOK (3472726775844204844, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified168 : pairOK (3493162608706961441, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified169 : pairOK (3504084193491920991, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified170 : pairOK (3518786490253592804, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified171 : pairOK (3534889004887188067, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified172 : pairOK (3560175749772649473, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified173 : pairOK (3571513022520396248, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified174 : pairOK (3579526851016322737, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified175 : pairOK (3597437549531144487, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified176 : pairOK (3612893616958046503, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified177 : pairOK (3633313305789738347, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified178 : pairOK (3647360241140889937, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified179 : pairOK (3662127102883313168, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified180 : pairOK (3679935754817403033, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified181 : pairOK (3689684380957343898, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified182 : pairOK (3700509192121060003, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified183 : pairOK (3730619283721128384, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified184 : pairOK (3738648739109085697, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified185 : pairOK (3758259127667393341, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified186 : pairOK (3763240922306680521, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified187 : pairOK (3784366802499654797, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified188 : pairOK (3798729753465323466, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified189 : pairOK (3814844686171865249, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified190 : pairOK (3834435294495364877, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified191 : pairOK (3849561168148636871, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified192 : pairOK (3858613008459742291, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified193 : pairOK (3872228902223879809, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified194 : pairOK (3888461283542322546, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified195 : pairOK (3914560835636380457, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified196 : pairOK (3922450833395190967, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified197 : pairOK (3934277438444340259, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified198 : pairOK (3955828700109937209, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified199 : pairOK (3963818542225921869, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified200 : pairOK (3979187362096142433, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified201 : pairOK (3999851198761948995, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified202 : pairOK (4018392286005332165, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified203 : pairOK (4028619177638861141, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified204 : pairOK (4042364418002080047, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified205 : pairOK (4051343874599099272, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified206 : pairOK (4075814603868961820, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified207 : pairOK (4089472455023511125, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified208 : pairOK (4105138691933666386, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified209 : pairOK (4119722678042787506, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified210 : pairOK (4132627360701850468, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified211 : pairOK (4150188097551551156, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified212 : pairOK (4154552149962945988, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified213 : pairOK (4183877057895347792, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified214 : pairOK (4198613648181523236, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified215 : pairOK (4206438276250417862, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified216 : pairOK (4220767100588267596, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified217 : pairOK (4237165796274818186, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified218 : pairOK (4250698824944613476, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified219 : pairOK (4272088250840745805, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified220 : pairOK (4281279140766166821, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified221 : pairOK (4303287454309386366, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified222 : pairOK (4313013069307035920, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified223 : pairOK (4321386417345885683, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified224 : pairOK (4338892184809272253, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified225 : pairOK (4361610064326469840, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified226 : pairOK (4375816981676685811, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified227 : pairOK (4386217386562721962, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified228 : pairOK (4399184422143706564, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified229 : pairOK (4416831992011890238, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified230 : pairOK (4429045463026094494, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified231 : pairOK (4443193362775591559, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified232 : pairOK (4468606226964295225, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified233 : pairOK (4474417041944932900, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified234 : pairOK (4491485456850233047, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified235 : pairOK (4501269457803135240, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified236 : pairOK (4514033084453887954, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified237 : pairOK (4539867378066779160, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified238 : pairOK (4549746837686167888, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified239 : pairOK (4563284266892460512, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified240 : pairOK (4579038930641029715, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified241 : pairOK (4595134152811060117, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified242 : pairOK (4600879444221758412, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified243 : pairOK (4620653672748825309, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified244 : pairOK (4640572869105482845, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified245 : pairOK (4656715392113710945, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified246 : pairOK (4665702869308262551, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified247 : pairOK (4674390462102616388, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified248 : pairOK (4695360045591120321, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified249 : pairOK (4707736554781016476, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified250 : pairOK (4727991746619088166, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified251 : pairOK (4738352323451396870, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified252 : pairOK (4756003393693757856, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified253 : pairOK (4767690152374845208, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified254 : pairOK (4780752637666709691, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified255 : pairOK (4789421815346348265, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified256 : pairOK (4818303393762865613, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified257 : pairOK (4828347827909823973, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified258 : pairOK (4838514272124825375, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified259 : pairOK (4855391481293560069, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified260 : pairOK (4865287182616512443, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified261 : pairOK (4883805670900174485, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified262 : pairOK (4896617615779561315, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified263 : pairOK (4913988215936630065, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified264 : pairOK (4933144415817853009, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified265 : pairOK (4939579978053694649, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified266 : pairOK (4953588288221312774, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified267 : pairOK (4964296962157591034, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified268 : pairOK (4985807824296865420, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified269 : pairOK (5003090849416904955, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified270 : pairOK (5016044469651454776, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified271 : pairOK (5022762703271182331, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified272 : pairOK (5044997733134277371, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified273 : pairOK (5054152317422444420, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified274 : pairOK (5064641527095235312, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified275 : pairOK (5088007003364678208, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified276 : pairOK (5102642279436728344, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified277 : pairOK (5115622897003745954, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified278 : pairOK (5126231445314074186, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified279 : pairOK (5136689855554736834, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified280 : pairOK (5154350571672993772, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified281 : pairOK (5175896685724674253, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified282 : pairOK (5182342231475501435, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified283 : pairOK (5201063104117232559, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified284 : pairOK (5215251934494920409, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified285 : pairOK (5224566961777302104, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified286 : pairOK (5239605308920158404, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified287 : pairOK (5250773856872796221, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified288 : pairOK (5279036416012723452, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified289 : pairOK (5284062138522926589, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified290 : pairOK (5298062263187069007, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified291 : pairOK (5308669178839610896, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified292 : pairOK (5326881830282937305, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified293 : pairOK (5337796307537687325, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified294 : pairOK (5356643140758732246, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified295 : pairOK (5370697590831223275, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified296 : pairOK (5384285261762479628, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified297 : pairOK (5402131663762281333, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified298 : pairOK (5406313902472951173, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified299 : pairOK (5418474371212012815, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified300 : pairOK (5443238901010052629, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified301 : pairOK (5456368332489348182, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified302 : pairOK (5470109120581222924, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified303 : pairOK (5479316133644893383, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified304 : pairOK (5494975675626613784, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified305 : pairOK (5509700100394838890, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified306 : pairOK (5520495722005648927, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified307 : pairOK (5537649721191588146, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified308 : pairOK (5557920205616825084, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified309 : pairOK (5568994764068553512, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified310 : pairOK (5575646591720585284, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified311 : pairOK (5593162370286821637, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified312 : pairOK (5602408074972956682, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified313 : pairOK (5625592076160458511, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified314 : pairOK (5641608791107861178, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified315 : pairOK (5645060559381498351, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified316 : pairOK (5666987876828079562, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified317 : pairOK (5677317579011769374, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified318 : pairOK (5689239551796293684, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified319 : pairOK (5700511147824635920, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified320 : pairOK (5724199841324527640, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified321 : pairOK (5736146105267581299, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified322 : pairOK (5750938860144948856, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified323 : pairOK (5758072471409287807, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified324 : pairOK (5770390034720982112, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified325 : pairOK (5790988346720366074, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified326 : pairOK (5801369593623846286, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified327 : pairOK (5819465762659016255, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified328 : pairOK (5832360882191672782, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified329 : pairOK (5845617059034655283, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified330 : pairOK (5859845632049883005, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified331 : pairOK (5867427718912501556, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified332 : pairOK (5881396632662479564, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified333 : pairOK (5906603975167652756, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified334 : pairOK (5917258580650480566, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified335 : pairOK (5925713583002255698, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified336 : pairOK (5939747146822310292, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified337 : pairOK (5957281536973889491, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified338 : pairOK (5963627683283936840, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified339 : pairOK (5984930773461647544, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified340 : pairOK (5995456403643648539, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified341 : pairOK (6016021367359326360, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified342 : pairOK (6025791678863873542, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified343 : pairOK (6036256189035791606, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified344 : pairOK (6046162184937532329, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified345 : pairOK (6063834604221090410, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified346 : pairOK (6084132173111873251, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified347 : pairOK (6093895751547200805, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified348 : pairOK (6108391629377394069, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified349 : pairOK (6117742096208872046, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified350 : pairOK (6135997786756371194, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified351 : pairOK (6146462378722326215, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified352 : pairOK (6155385633694070278, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified353 : pairOK (6181128313664423733, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified354 : pairOK (6191844825979536342, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified355 : pairOK (6202728936722275219, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified356 : pairOK (6217092945279486229, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified357 : pairOK (6223750027397790092, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified358 : pairOK (6242699000181778808, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified359 : pairOK (6260192834276543821, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified360 : pairOK (6272683968507830207, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified361 : pairOK (6283258623594603619, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified362 : pairOK (6304738874382920458, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified363 : pairOK (6308057809271975326, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified364 : pairOK (6322251411671159519, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified365 : pairOK (6335468582522517774, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified366 : pairOK (6355238003106054538, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified367 : pairOK (6373971931598373071, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified368 : pairOK (6379255139808225810, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified369 : pairOK (6389279382668567701, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified370 : pairOK (6406947946688256676, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified371 : pairOK (6419454996657052945, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified372 : pairOK (6432788837813978893, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified373 : pairOK (6449905782297480025, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified374 : pairOK (6463481915955015920, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified375 : pairOK (6477617530042888837, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified376 : pairOK (6487864008887824407, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified377 : pairOK (6501975193452564590, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified378 : pairOK (6506686838913959825, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified379 : pairOK (6536495716053946919, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified380 : pairOK (6543019205863193422, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified381 : pairOK (6557094630223556363, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified382 : pairOK (6569640845994606174, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified383 : pairOK (6581756144186053997, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified384 : pairOK (6596638459729641078, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified385 : pairOK (6607167325952792700, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified386 : pairOK (6622965864311004106, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified387 : pairOK (6642446046522730134, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified388 : pairOK (6653427630955990405, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified389 : pairOK (6665151477041729605, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified390 : pairOK (6671484948945554299, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified391 : pairOK (6689758488202351314, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified392 : pairOK (6703235852058625840, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified393 : pairOK (6724581835841697341, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified394 : pairOK (6730435782861476457, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified395 : pairOK (6743558978101231678, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified396 : pairOK (6761396743636267482, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified397 : pairOK (6772301806687639732, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified398 : pairOK (6778004447462213349, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified399 : pairOK (6797421978825282177, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified400 : pairOK (6818949915331518891, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified401 : pairOK (6826027350197505454, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified402 : pairOK (6840135498138695052, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified403 : pairOK (6849726298620984525, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified404 : pairOK (6861632235877279496, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified405 : pairOK (6879615431847036484, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified406 : pairOK (6893689413622723684, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified407 : pairOK (6904747350323503976, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified408 : pairOK (6924516844155208488, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified409 : pairOK (6931769700606018248, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified410 : pairOK (6945339086998731400, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified411 : pairOK (6957263359209267301, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified412 : pairOK (6966260699003456149, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified413 : pairOK (6991320954760135067, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified414 : pairOK (7002967391321434945, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified415 : pairOK (7013017429546461556, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified416 : pairOK (7022273431457605001, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified417 : pairOK (7040338392955253093, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified418 : pairOK (7051258139546192276, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified419 : pairOK (7061846547995179190, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified420 : pairOK (7082690708851098999, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified421 : pairOK (7092295885702843007, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified422 : pairOK (7111302741796854315, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified423 : pairOK (7119002899143753120, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified424 : pairOK (7127493834701012902, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified425 : pairOK (7140827718206693930, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified426 : pairOK (7161123964540521101, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified427 : pairOK (7174825697031001907, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified428 : pairOK (7187427865454858939, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified429 : pairOK (7196971009883656651, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified430 : pairOK (7213511622185364171, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified431 : pairOK (7222775049756742373, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified432 : pairOK (7238458210451284155, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified433 : pairOK (7245626138903790795, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified434 : pairOK (7270564032300493816, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified435 : pairOK (7284054815889340600, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified436 : pairOK (7287587497956142685, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified437 : pairOK (7304164821227564347, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified438 : pairOK (7314173549185985250, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified439 : pairOK (7328180527144998492, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified440 : pairOK (7347896432523779942, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified441 : pairOK (7357654592085783210, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified442 : pairOK (7370529289122653080, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified443 : pairOK (7385804211713738225, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified444 : pairOK (7399095236740419440, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified445 : pairOK (7405738074472950105, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified446 : pairOK (7417573355729416732, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified447 : pairOK (7438950131424736593, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified448 : pairOK (7453449895506118743, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified449 : pairOK (7464993058994323295, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified450 : pairOK (7476745636242695283, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified451 : pairOK (7482427544650845478, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified452 : pairOK (7506559503621242998, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified453 : pairOK (7509663810666508372, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified454 : pairOK (7528876215672023747, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified455 : pairOK (7543223704717126726, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified456 : pairOK (7558393089760378298, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified457 : pairOK (7567682484399509307, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified458 : pairOK (7581017292464125834, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified459 : pairOK (7589002382248923747, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified460 : pairOK (7602823669835120645, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified461 : pairOK (7627000332496910547, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified462 : pairOK (7635930661728372229, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified463 : pairOK (7643075227241802217, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified464 : pairOK (7660875400998362053, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified465 : pairOK (7672184721555395140, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified466 : pairOK (7682814618065092308, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified467 : pairOK (7696934072526244243, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified468 : pairOK (7710708393136783163, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified469 : pairOK (7729616175657570243, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified470 : pairOK (7741177446279405074, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified471 : pairOK (7750478470965805080, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified472 : pairOK (7759997119631714424, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified473 : pairOK (7772997485295925648, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified474 : pairOK (7791570769491890040, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified475 : pairOK (7803489250041816705, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified476 : pairOK (7821376643908120947, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified477 : pairOK (7825979439460735398, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified478 : pairOK (7842888226124655014, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified479 : pairOK (7857390897007150518, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified480 : pairOK (7864611474505062774, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified481 : pairOK (7874684638159100383, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified482 : pairOK (7900590923641195642, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified483 : pairOK (7908316204679210350, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified484 : pairOK (7924277076086045268, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified485 : pairOK (7928886525626225880, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified486 : pairOK (7944837918698931644, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified487 : pairOK (7956065961561624126, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified488 : pairOK (7972634700380355849, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified489 : pairOK (7987075701662962113, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified490 : pairOK (7996543362108976327, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified491 : pairOK (8016042464629820559, true) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified492 : pairOK (8025419848784181496, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified493 : pairOK (8032430962042701941, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified494 : pairOK (8047622391126617639, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified495 : pairOK (8058616356670948028, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified496 : pairOK (8081518149359937473, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified497 : pairOK (8091977833633007103, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified498 : pairOK (8100818048864070998, false) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certified499 : pairOK (8111843588465062603, false) = true := by decide +kernel

private def checked : List {p : ℕ × Bool // pairOK p = true} := [
  ⟨(141347251417346937, false), certified0⟩,
  ⟨(210220396387715549, false), certified1⟩,
  ⟨(250108575801456887, false), certified2⟩,
  ⟨(304248761258595132, false), certified3⟩,
  ⟨(329350615877391896, false), certified4⟩,
  ⟨(375861781588256712, true), certified5⟩,
  ⟨(409187190121474951, false), certified6⟩,
  ⟨(433270732809149995, false), certified7⟩,
  ⟨(480051508811671597, false), certified8⟩,
  ⟨(497738324776723021, false), certified9⟩,
  ⟨(529703214777144606, true), certified10⟩,
  ⟨(564462476970633948, false), certified11⟩,
  ⟨(593470440026023530, false), certified12⟩,
  ⟨(608317785246098098, false), certified13⟩,
  ⟨(651125440480816066, false), certified14⟩,
  ⟨(670798105294941737, false), certified15⟩,
  ⟨(695464017111739792, false), certified16⟩,
  ⟨(720671576744819075, true), certified17⟩,
  ⟨(757046906990839331, false), certified18⟩,
  ⟨(771448400688748053, false), certified19⟩,
  ⟨(793373750202493679, false), certified20⟩,
  ⟨(829103808540860301, false), certified21⟩,
  ⟨(847354929805170501, false), certified22⟩,
  ⟨(874252746131252294, true), certified23⟩,
  ⟨(888091112076344654, false), certified24⟩,
  ⟨(924918992705584842, false), certified25⟩,
  ⟨(946513440405198869, false), certified26⟩,
  ⟨(958706342282453097, false), certified27⟩,
  ⟨(988311942181936922, true), certified28⟩,
  ⟨(1013178510057313912, true), certified29⟩,
  ⟨(1037255380404783394, false), certified30⟩,
  ⟨(1054466230523260944, false), certified31⟩,
  ⟨(1071686111842764075, false), certified32⟩,
  ⟨(1110295355431696745, false), certified33⟩,
  ⟨(1118746591769926370, true), certified34⟩,
  ⟨(1143202209154527127, false), certified35⟩,
  ⟨(1162266803208575543, true), certified36⟩,
  ⟨(1187907828659762173, true), certified37⟩,
  ⟨(1213701250024206459, false), certified38⟩,
  ⟨(1229468292935525882, false), certified39⟩,
  ⟨(1242568185543457671, false), certified40⟩,
  ⟨(1275166838795964951, true), certified41⟩,
  ⟨(1295787041999560509, false), certified42⟩,
  ⟨(1310876885309326567, false), certified43⟩,
  ⟨(1334977372029975864, true), certified44⟩,
  ⟨(1347565097533738713, false), certified45⟩,
  ⟨(1381160420545334432, false), certified46⟩,
  ⟨(1397362089521213889, false), certified47⟩,
  ⟨(1411237074040211237, false), certified48⟩,
  ⟨(1431118458076206327, false), certified49⟩,
  ⟨(1460009824867655185, true), certified50⟩,
  ⟨(1474227653425596020, true), certified51⟩,
  ⟨(1500535204207848803, true), certified52⟩,
  ⟨(1509252576122414667, false), certified53⟩,
  ⟨(1530246938111988961, true), certified54⟩,
  ⟨(1561129092942378675, false), certified55⟩,
  ⟨(1575975918175940598, false), certified56⟩,
  ⟨(1588499881714204987, false), certified57⟩,
  ⟨(1611889641375960275, true), certified58⟩,
  ⟨(1630307096871819872, false), certified59⟩,
  ⟨(1655370691879004188, false), certified60⟩,
  ⟨(1671844399781745134, false), certified61⟩,
  ⟨(1690945154155688214, true), certified62⟩,
  ⟨(1699119764794116989, false), certified63⟩,
  ⟨(1734115365195915529, false), certified64⟩,
  ⟨(1747541915233657258, false), certified65⟩,
  ⟨(1764414342977104188, false), certified66⟩,
  ⟨(1783774077760999772, false), certified67⟩,
  ⟨(1799164840202569961, false), certified68⟩,
  ⟨(1822070784843664619, true), certified69⟩,
  ⟨(1848744678483875088, true), certified70⟩,
  ⟨(1855987836777074714, false), certified71⟩,
  ⟨(1872289225835018519, false), certified72⟩,
  ⟨(1894161586560169370, true), certified73⟩,
  ⟨(1920266563607137865, false), certified74⟩,
  ⟨(1930797266038457040, true), certified75⟩,
  ⟨(1952653966795292353, false), certified76⟩,
  ⟨(1968764818409583169, false), certified77⟩,
  ⟨(1980153096762519124, false), certified78⟩,
  ⟨(2012647519437037887, false), certified79⟩,
  ⟨(2024935945141405342, false), certified80⟩,
  ⟨(2041896718031045543, false), certified81⟩,
  ⟨(2053946972021632860, false), certified82⟩,
  ⟨(2079062588878062098, true), certified83⟩,
  ⟨(2095765097168562598, true), certified84⟩,
  ⟨(2116908625953653075, false), certified85⟩,
  ⟨(2133479193597126661, false), certified86⟩,
  ⟨(2145470447834914232, false), certified87⟩,
  ⟨(2161695385082637002, false), certified88⟩,
  ⟨(2190675963490213789, false), certified89⟩,
  ⟨(2207149188393140033, false), certified90⟩,
  ⟨(2214307055546933387, true), certified91⟩,
  ⟨(2240070002546043352, true), certified92⟩,
  ⟨(2249833246695822875, false), certified93⟩,
  ⟨(2274214442796792913, true), certified94⟩,
  ⟨(2293374133055253481, false), certified95⟩,
  ⟨(2312501887004991647, true), certified96⟩,
  ⟨(2319872352531802486, false), certified97⟩,
  ⟨(2336934041789083006, false), certified98⟩,
  ⟨(2365242296658162058, true), certified99⟩,
  ⟨(2377698204809252040, true), certified100⟩,
  ⟨(2395554775733276287, false), certified101⟩,
  ⟨(2410491577962165864, false), certified102⟩,
  ⟨(2428232719342226000, true), certified103⟩,
  ⟨(2440708984970781582, true), certified104⟩,
  ⟨(2471369900748974994, false), certified105⟩,
  ⟨(2481019900601484592, false), certified106⟩,
  ⟨(2495736896447072091, false), certified107⟩,
  ⟨(2510149477950160011, false), certified108⟩,
  ⟨(2530699867479994771, true), certified109⟩,
  ⟨(2553062564549140227, false), certified110⟩,
  ⟨(2563807136944344777, true), certified111⟩,
  ⟨(2586104394915313682, true), certified112⟩,
  ⟨(2598744069896780003, false), certified113⟩,
  ⟨(2608050845045968701, false), certified114⟩,
  ⟨(2635738939048701322, true), certified115⟩,
  ⟨(2655578518388763202, false), certified116⟩,
  ⟨(2666149737815010724, false), certified117⟩,
  ⟨(2679219150828240594, false), certified118⟩,
  ⟨(2699704490239976025, true), certified119⟩,
  ⟨(2714940556416449990, true), certified120⟩,
  ⟨(2734596091884032870, true), certified121⟩,
  ⟨(2755874926493438412, false), certified122⟩,
  ⟨(2764520495031329386, false), certified123⟩,
  ⟨(2782507435298419544, false), certified124⟩,
  ⟨(2792292509277451892, false), certified125⟩,
  ⟨(2824651147650520962, false), certified126⟩,
  ⟨(2832111857332338674, true), certified127⟩,
  ⟨(2848359639809047241, false), certified128⟩,
  ⟨(2866674453630028842, false), certified129⟩,
  ⟨(2879119205014221871, false), certified130⟩,
  ⟨(2895798549292188341, true), certified131⟩,
  ⟨(2918462913290673958, false), certified132⟩,
  ⟨(2935584341393562853, false), certified133⟩,
  ⟨(2949653696192655421, false), certified134⟩,
  ⟨(2955732548789582923, true), certified135⟩,
  ⟨(2979792770619434152, true), certified136⟩,
  ⟨(2998403260537213129, true), certified137⟩,
  ⟨(3016493254621941836, false), certified138⟩,
  ⟨(3026967495896069170, true), certified139⟩,
  ⟨(3048643713408572977, true), certified140⟩,
  ⟨(3057289126020368092, false), certified141⟩,
  ⟨(3072194961281700547, false), certified142⟩,
  ⟨(3101094631467018988, false), certified143⟩,
  ⟨(3111651415303560032, false), certified144⟩,
  ⟨(3124278011806008919, false), certified145⟩,
  ⟨(3139852857311589229, false), certified146⟩,
  ⟨(3154756160894757338, false), certified147⟩,
  ⟨(3177348059423701803, true), certified148⟩,
  ⟨(3188531042563165979, true), certified149⟩,
  ⟨(3211601343091135782, true), certified150⟩,
  ⟨(3221445586724829322, false), certified151⟩,
  ⟨(3234669695575120505, false), certified152⟩,
  ⟨(3248628660517396132, false), certified153⟩,
  ⟨(3274439012619054573, false), certified154⟩,
  ⟨(3290330716804809340, false), certified155⟩,
  ⟨(3299532397282338663, false), certified156⟩,
  ⟨(3314744675826634243, false), certified157⟩,
  ⟨(3336453785248698505, true), certified158⟩,
  ⟨(3342113548332443832, false), certified159⟩,
  ⟨(3368418504283906847, false), certified160⟩,
  ⟨(3383399928508066118, false), certified161⟩,
  ⟨(3398582167253635401, false), certified162⟩,
  ⟨(3410422611110465604, false), certified163⟩,
  ⟨(3420548775103635854, false), certified164⟩,
  ⟨(3446617029402523370, true), certified165⟩,
  ⟨(3463478705660099473, false), certified166⟩,
  ⟨(3472726775844204844, true), certified167⟩,
  ⟨(3493162608706961441, false), certified168⟩,
  ⟨(3504084193491920991, false), certified169⟩,
  ⟨(3518786490253592804, false), certified170⟩,
  ⟨(3534889004887188067, false), certified171⟩,
  ⟨(3560175749772649473, false), certified172⟩,
  ⟨(3571513022520396248, false), certified173⟩,
  ⟨(3579526851016322737, true), certified174⟩,
  ⟨(3597437549531144487, false), certified175⟩,
  ⟨(3612893616958046503, true), certified176⟩,
  ⟨(3633313305789738347, true), certified177⟩,
  ⟨(3647360241140889937, false), certified178⟩,
  ⟨(3662127102883313168, false), certified179⟩,
  ⟨(3679935754817403033, true), certified180⟩,
  ⟨(3689684380957343898, false), certified181⟩,
  ⟨(3700509192121060003, false), certified182⟩,
  ⟨(3730619283721128384, false), certified183⟩,
  ⟨(3738648739109085697, true), certified184⟩,
  ⟨(3758259127667393341, false), certified185⟩,
  ⟨(3763240922306680521, true), certified186⟩,
  ⟨(3784366802499654797, true), certified187⟩,
  ⟨(3798729753465323466, true), certified188⟩,
  ⟨(3814844686171865249, true), certified189⟩,
  ⟨(3834435294495364877, false), certified190⟩,
  ⟨(3849561168148636871, false), certified191⟩,
  ⟨(3858613008459742291, false), certified192⟩,
  ⟨(3872228902223879809, false), certified193⟩,
  ⟨(3888461283542322546, true), certified194⟩,
  ⟨(3914560835636380457, false), certified195⟩,
  ⟨(3922450833395190967, true), certified196⟩,
  ⟨(3934277438444340259, true), certified197⟩,
  ⟨(3955828700109937209, true), certified198⟩,
  ⟨(3963818542225921869, false), certified199⟩,
  ⟨(3979187362096142433, true), certified200⟩,
  ⟨(3999851198761948995, true), certified201⟩,
  ⟨(4018392286005332165, false), certified202⟩,
  ⟨(4028619177638861141, false), certified203⟩,
  ⟨(4042364418002080047, false), certified204⟩,
  ⟨(4051343874599099272, false), certified205⟩,
  ⟨(4075814603868961820, false), certified206⟩,
  ⟨(4089472455023511125, true), certified207⟩,
  ⟨(4105138691933666386, false), certified208⟩,
  ⟨(4119722678042787506, false), certified209⟩,
  ⟨(4132627360701850468, false), certified210⟩,
  ⟨(4150188097551551156, true), certified211⟩,
  ⟨(4154552149962945988, false), certified212⟩,
  ⟨(4183877057895347792, false), certified213⟩,
  ⟨(4198613648181523236, false), certified214⟩,
  ⟨(4206438276250417862, false), certified215⟩,
  ⟨(4220767100588267596, false), certified216⟩,
  ⟨(4237165796274818186, false), certified217⟩,
  ⟨(4250698824944613476, true), certified218⟩,
  ⟨(4272088250840745805, false), certified219⟩,
  ⟨(4281279140766166821, true), certified220⟩,
  ⟨(4303287454309386366, true), certified221⟩,
  ⟨(4313013069307035920, false), certified222⟩,
  ⟨(4321386417345885683, false), certified223⟩,
  ⟨(4338892184809272253, false), certified224⟩,
  ⟨(4361610064326469840, false), certified225⟩,
  ⟨(4375816981676685811, false), certified226⟩,
  ⟨(4386217386562721962, false), certified227⟩,
  ⟨(4399184422143706564, false), certified228⟩,
  ⟨(4416831992011890238, true), certified229⟩,
  ⟨(4429045463026094494, true), certified230⟩,
  ⟨(4443193362775591559, false), certified231⟩,
  ⟨(4468606226964295225, true), certified232⟩,
  ⟨(4474417041944932900, false), certified233⟩,
  ⟨(4491485456850233047, false), certified234⟩,
  ⟨(4501269457803135240, false), certified235⟩,
  ⟨(4514033084453887954, false), certified236⟩,
  ⟨(4539867378066779160, false), certified237⟩,
  ⟨(4549746837686167888, true), certified238⟩,
  ⟨(4563284266892460512, false), certified239⟩,
  ⟨(4579038930641029715, false), certified240⟩,
  ⟨(4595134152811060117, true), certified241⟩,
  ⟨(4600879444221758412, false), certified242⟩,
  ⟨(4620653672748825309, true), certified243⟩,
  ⟨(4640572869105482845, false), certified244⟩,
  ⟨(4656715392113710945, false), certified245⟩,
  ⟨(4665702869308262551, false), certified246⟩,
  ⟨(4674390462102616388, true), certified247⟩,
  ⟨(4695360045591120321, true), certified248⟩,
  ⟨(4707736554781016476, true), certified249⟩,
  ⟨(4727991746619088166, false), certified250⟩,
  ⟨(4738352323451396870, true), certified251⟩,
  ⟨(4756003393693757856, false), certified252⟩,
  ⟨(4767690152374845208, false), certified253⟩,
  ⟨(4780752637666709691, false), certified254⟩,
  ⟨(4789421815346348265, false), certified255⟩,
  ⟨(4818303393762865613, false), certified256⟩,
  ⟨(4828347827909823973, false), certified257⟩,
  ⟨(4838514272124825375, true), certified258⟩,
  ⟨(4855391481293560069, false), certified259⟩,
  ⟨(4865287182616512443, false), certified260⟩,
  ⟨(4883805670900174485, true), certified261⟩,
  ⟨(4896617615779561315, false), certified262⟩,
  ⟨(4913988215936630065, true), certified263⟩,
  ⟨(4933144415817853009, true), certified264⟩,
  ⟨(4939579978053694649, false), certified265⟩,
  ⟨(4953588288221312774, false), certified266⟩,
  ⟨(4964296962157591034, false), certified267⟩,
  ⟨(4985807824296865420, false), certified268⟩,
  ⟨(5003090849416904955, false), certified269⟩,
  ⟨(5016044469651454776, false), certified270⟩,
  ⟨(5022762703271182331, true), certified271⟩,
  ⟨(5044997733134277371, true), certified272⟩,
  ⟨(5054152317422444420, false), certified273⟩,
  ⟨(5064641527095235312, false), certified274⟩,
  ⟨(5088007003364678208, true), certified275⟩,
  ⟨(5102642279436728344, false), certified276⟩,
  ⟨(5115622897003745954, false), certified277⟩,
  ⟨(5126231445314074186, false), certified278⟩,
  ⟨(5136689855554736834, false), certified279⟩,
  ⟨(5154350571672993772, true), certified280⟩,
  ⟨(5175896685724674253, false), certified281⟩,
  ⟨(5182342231475501435, true), certified282⟩,
  ⟨(5201063104117232559, false), certified283⟩,
  ⟨(5215251934494920409, false), certified284⟩,
  ⟨(5224566961777302104, false), certified285⟩,
  ⟨(5239605308920158404, false), certified286⟩,
  ⟨(5250773856872796221, true), certified287⟩,
  ⟨(5279036416012723452, true), certified288⟩,
  ⟨(5284062138522926589, false), certified289⟩,
  ⟨(5298062263187069007, false), certified290⟩,
  ⟨(5308669178839610896, false), certified291⟩,
  ⟨(5326881830282937305, true), certified292⟩,
  ⟨(5337796307537687325, true), certified293⟩,
  ⟨(5356643140758732246, true), certified294⟩,
  ⟨(5370697590831223275, false), certified295⟩,
  ⟨(5384285261762479628, false), certified296⟩,
  ⟨(5402131663762281333, true), certified297⟩,
  ⟨(5406313902472951173, false), certified298⟩,
  ⟨(5418474371212012815, false), certified299⟩,
  ⟨(5443238901010052629, true), certified300⟩,
  ⟨(5456368332489348182, false), certified301⟩,
  ⟨(5470109120581222924, false), certified302⟩,
  ⟨(5479316133644893383, false), certified303⟩,
  ⟨(5494975675626613784, false), certified304⟩,
  ⟨(5509700100394838890, true), certified305⟩,
  ⟨(5520495722005648927, true), certified306⟩,
  ⟨(5537649721191588146, true), certified307⟩,
  ⟨(5557920205616825084, false), certified308⟩,
  ⟨(5568994764068553512, false), certified309⟩,
  ⟨(5575646591720585284, true), certified310⟩,
  ⟨(5593162370286821637, false), certified311⟩,
  ⟨(5602408074972956682, false), certified312⟩,
  ⟨(5625592076160458511, true), certified313⟩,
  ⟨(5641608791107861178, false), certified314⟩,
  ⟨(5645060559381498351, true), certified315⟩,
  ⟨(5666987876828079562, false), certified316⟩,
  ⟨(5677317579011769374, false), certified317⟩,
  ⟨(5689239551796293684, false), certified318⟩,
  ⟨(5700511147824635920, false), certified319⟩,
  ⟨(5724199841324527640, false), certified320⟩,
  ⟨(5736146105267581299, false), certified321⟩,
  ⟨(5750938860144948856, false), certified322⟩,
  ⟨(5758072471409287807, false), certified323⟩,
  ⟨(5770390034720982112, false), certified324⟩,
  ⟨(5790988346720366074, true), certified325⟩,
  ⟨(5801369593623846286, false), certified326⟩,
  ⟨(5819465762659016255, false), certified327⟩,
  ⟨(5832360882191672782, false), certified328⟩,
  ⟨(5845617059034655283, false), certified329⟩,
  ⟨(5859845632049883005, true), certified330⟩,
  ⟨(5867427718912501556, false), certified331⟩,
  ⟨(5881396632662479564, false), certified332⟩,
  ⟨(5906603975167652756, false), certified333⟩,
  ⟨(5917258580650480566, false), certified334⟩,
  ⟨(5925713583002255698, true), certified335⟩,
  ⟨(5939747146822310292, false), certified336⟩,
  ⟨(5957281536973889491, true), certified337⟩,
  ⟨(5963627683283936840, false), certified338⟩,
  ⟨(5984930773461647544, true), certified339⟩,
  ⟨(5995456403643648539, true), certified340⟩,
  ⟨(6016021367359326360, false), certified341⟩,
  ⟨(6025791678863873542, false), certified342⟩,
  ⟨(6036256189035791606, false), certified343⟩,
  ⟨(6046162184937532329, false), certified344⟩,
  ⟨(6063834604221090410, true), certified345⟩,
  ⟨(6084132173111873251, false), certified346⟩,
  ⟨(6093895751547200805, true), certified347⟩,
  ⟨(6108391629377394069, false), certified348⟩,
  ⟨(6117742096208872046, false), certified349⟩,
  ⟨(6135997786756371194, true), certified350⟩,
  ⟨(6146462378722326215, true), certified351⟩,
  ⟨(6155385633694070278, false), certified352⟩,
  ⟨(6181128313664423733, false), certified353⟩,
  ⟨(6191844825979536342, false), certified354⟩,
  ⟨(6202728936722275219, false), certified355⟩,
  ⟨(6217092945279486229, false), certified356⟩,
  ⟨(6223750027397790092, true), certified357⟩,
  ⟨(6242699000181778808, true), certified358⟩,
  ⟨(6260192834276543821, true), certified359⟩,
  ⟨(6272683968507830207, true), certified360⟩,
  ⟨(6283258623594603619, true), certified361⟩,
  ⟨(6304738874382920458, true), certified362⟩,
  ⟨(6308057809271975326, false), certified363⟩,
  ⟨(6322251411671159519, false), certified364⟩,
  ⟨(6335468582522517774, true), certified365⟩,
  ⟨(6355238003106054538, true), certified366⟩,
  ⟨(6373971931598373071, true), certified367⟩,
  ⟨(6379255139808225810, false), certified368⟩,
  ⟨(6389279382668567701, true), certified369⟩,
  ⟨(6406947946688256676, false), certified370⟩,
  ⟨(6419454996657052945, true), certified371⟩,
  ⟨(6432788837813978893, true), certified372⟩,
  ⟨(6449905782297480025, true), certified373⟩,
  ⟨(6463481915955015920, false), certified374⟩,
  ⟨(6477617530042888837, false), certified375⟩,
  ⟨(6487864008887824407, false), certified376⟩,
  ⟨(6501975193452564590, true), certified377⟩,
  ⟨(6506686838913959825, true), certified378⟩,
  ⟨(6536495716053946919, false), certified379⟩,
  ⟨(6543019205863193422, true), certified380⟩,
  ⟨(6557094630223556363, false), certified381⟩,
  ⟨(6569640845994606174, false), certified382⟩,
  ⟨(6581756144186053997, false), certified383⟩,
  ⟨(6596638459729641078, true), certified384⟩,
  ⟨(6607167325952792700, true), certified385⟩,
  ⟨(6622965864311004106, true), certified386⟩,
  ⟨(6642446046522730134, false), certified387⟩,
  ⟨(6653427630955990405, false), certified388⟩,
  ⟨(6665151477041729605, false), certified389⟩,
  ⟨(6671484948945554299, true), certified390⟩,
  ⟨(6689758488202351314, true), certified391⟩,
  ⟨(6703235852058625840, true), certified392⟩,
  ⟨(6724581835841697341, false), certified393⟩,
  ⟨(6730435782861476457, true), certified394⟩,
  ⟨(6743558978101231678, false), certified395⟩,
  ⟨(6761396743636267482, true), certified396⟩,
  ⟨(6772301806687639732, true), certified397⟩,
  ⟨(6778004447462213349, false), certified398⟩,
  ⟨(6797421978825282177, false), certified399⟩,
  ⟨(6818949915331518891, false), certified400⟩,
  ⟨(6826027350197505454, false), certified401⟩,
  ⟨(6840135498138695052, false), certified402⟩,
  ⟨(6849726298620984525, false), certified403⟩,
  ⟨(6861632235877279496, false), certified404⟩,
  ⟨(6879615431847036484, true), certified405⟩,
  ⟨(6893689413622723684, true), certified406⟩,
  ⟨(6904747350323503976, true), certified407⟩,
  ⟨(6924516844155208488, true), certified408⟩,
  ⟨(6931769700606018248, false), certified409⟩,
  ⟨(6945339086998731400, false), certified410⟩,
  ⟨(6957263359209267301, false), certified411⟩,
  ⟨(6966260699003456149, false), certified412⟩,
  ⟨(6991320954760135067, false), certified413⟩,
  ⟨(7002967391321434945, false), certified414⟩,
  ⟨(7013017429546461556, false), certified415⟩,
  ⟨(7022273431457605001, true), certified416⟩,
  ⟨(7040338392955253093, true), certified417⟩,
  ⟨(7051258139546192276, true), certified418⟩,
  ⟨(7061846547995179190, true), certified419⟩,
  ⟨(7082690708851098999, false), certified420⟩,
  ⟨(7092295885702843007, true), certified421⟩,
  ⟨(7111302741796854315, true), certified422⟩,
  ⟨(7119002899143753120, false), certified423⟩,
  ⟨(7127493834701012902, false), certified424⟩,
  ⟨(7140827718206693930, false), certified425⟩,
  ⟨(7161123964540521101, false), certified426⟩,
  ⟨(7174825697031001907, false), certified427⟩,
  ⟨(7187427865454858939, false), certified428⟩,
  ⟨(7196971009883656651, false), certified429⟩,
  ⟨(7213511622185364171, false), certified430⟩,
  ⟨(7222775049756742373, false), certified431⟩,
  ⟨(7238458210451284155, true), certified432⟩,
  ⟨(7245626138903790795, false), certified433⟩,
  ⟨(7270564032300493816, false), certified434⟩,
  ⟨(7284054815889340600, true), certified435⟩,
  ⟨(7287587497956142685, true), certified436⟩,
  ⟨(7304164821227564347, false), certified437⟩,
  ⟨(7314173549185985250, false), certified438⟩,
  ⟨(7328180527144998492, false), certified439⟩,
  ⟨(7347896432523779942, true), certified440⟩,
  ⟨(7357654592085783210, true), certified441⟩,
  ⟨(7370529289122653080, false), certified442⟩,
  ⟨(7385804211713738225, false), certified443⟩,
  ⟨(7399095236740419440, true), certified444⟩,
  ⟨(7405738074472950105, false), certified445⟩,
  ⟨(7417573355729416732, false), certified446⟩,
  ⟨(7438950131424736593, true), certified447⟩,
  ⟨(7453449895506118743, false), certified448⟩,
  ⟨(7464993058994323295, false), certified449⟩,
  ⟨(7476745636242695283, false), certified450⟩,
  ⟨(7482427544650845478, true), certified451⟩,
  ⟨(7506559503621242998, true), certified452⟩,
  ⟨(7509663810666508372, false), certified453⟩,
  ⟨(7528876215672023747, true), certified454⟩,
  ⟨(7543223704717126726, false), certified455⟩,
  ⟨(7558393089760378298, false), certified456⟩,
  ⟨(7567682484399509307, false), certified457⟩,
  ⟨(7581017292464125834, false), certified458⟩,
  ⟨(7589002382248923747, false), certified459⟩,
  ⟨(7602823669835120645, false), certified460⟩,
  ⟨(7627000332496910547, false), certified461⟩,
  ⟨(7635930661728372229, false), certified462⟩,
  ⟨(7643075227241802217, true), certified463⟩,
  ⟨(7660875400998362053, false), certified464⟩,
  ⟨(7672184721555395140, false), certified465⟩,
  ⟨(7682814618065092308, false), certified466⟩,
  ⟨(7696934072526244243, true), certified467⟩,
  ⟨(7710708393136783163, true), certified468⟩,
  ⟨(7729616175657570243, false), certified469⟩,
  ⟨(7741177446279405074, false), certified470⟩,
  ⟨(7750478470965805080, false), certified471⟩,
  ⟨(7759997119631714424, false), certified472⟩,
  ⟨(7772997485295925648, false), certified473⟩,
  ⟨(7791570769491890040, false), certified474⟩,
  ⟨(7803489250041816705, true), certified475⟩,
  ⟨(7821376643908120947, false), certified476⟩,
  ⟨(7825979439460735398, true), certified477⟩,
  ⟨(7842888226124655014, false), certified478⟩,
  ⟨(7857390897007150518, true), certified479⟩,
  ⟨(7864611474505062774, false), certified480⟩,
  ⟨(7874684638159100383, false), certified481⟩,
  ⟨(7900590923641195642, false), certified482⟩,
  ⟨(7908316204679210350, false), certified483⟩,
  ⟨(7924277076086045268, false), certified484⟩,
  ⟨(7928886525626225880, true), certified485⟩,
  ⟨(7944837918698931644, false), certified486⟩,
  ⟨(7956065961561624126, false), certified487⟩,
  ⟨(7972634700380355849, false), certified488⟩,
  ⟨(7987075701662962113, true), certified489⟩,
  ⟨(7996543362108976327, true), certified490⟩,
  ⟨(8016042464629820559, true), certified491⟩,
  ⟨(8025419848784181496, false), certified492⟩,
  ⟨(8032430962042701941, false), certified493⟩,
  ⟨(8047622391126617639, false), certified494⟩,
  ⟨(8058616356670948028, false), certified495⟩,
  ⟨(8081518149359937473, false), certified496⟩,
  ⟨(8091977833633007103, false), certified497⟩,
  ⟨(8100818048864070998, false), certified498⟩,
  ⟨(8111843588465062603, false), certified499⟩]

set_option maxRecDepth 30000 in
private theorem covers : checked.map (fun w => w.val.1) = G6HeightData.ordinates := by rfl

theorem all_checks (q : ℕ) (hq : q ∈ G6HeightData.ordinates) : ∃ b, pairOK (q,b) = true := by
  rw [← covers] at hq
  obtain ⟨w, _, hw⟩ := List.mem_map.mp hq
  subst q
  exact ⟨w.val.2, w.property⟩

end G6Batch

end

theorem Conjectures.Cuts.Task647b6b0fc8cb8af726d26c3b :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → (10 : ℝ) ^ (14 : ℕ) ≤ x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 := by
  apply G6Interval.of_eta_samples
  intro q hq
  obtain ⟨b, hb⟩ := G6Batch.all_checks q hq
  exact G6Batch.bounds_of_check (G6PhaseGrid.ordinate_bounds q hq).2 hb
