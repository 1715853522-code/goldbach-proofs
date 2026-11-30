import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Cuts.Taska94d632967570e9e5d4aeac8
import Conjectures.Cuts.Task7297637066adea8289a754b2
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184

namespace Goldbach8333

open Filter Finset MeasureTheory Real Set Topology Asymptotics
open scoped Interval
open GoldbachMertensSum (w g)
open MertensLowerTransfer (primeSum strictSum mertensConstant)

-- ============================================================
-- 1. Elementary log, rpow, and RH Schoenfeld helpers
-- ============================================================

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

private lemma log_two_pi_le_two : Real.log (2 * Real.pi) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [he]
  nlinarith only [Real.exp_one_gt_d9, Real.pi_lt_d2]

private lemma log_two_pi_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
  Real.log_nonneg (by linarith only [Real.pi_gt_three])

private lemma log_ten_bounds : (2.302585 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.302586 := by
  have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h10]
  constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma log_bounds_low {x : ℝ} (hlo : (10 : ℝ) ^ (8 : ℕ) ≤ x)
    (hhi : x ≤ (2 : ℝ) ^ (28 : ℕ)) :
    (18.42 : ℝ) ≤ Real.log x ∧ Real.log x ≤ 19.41 := by
  have h1 : Real.log ((10 : ℝ) ^ (8 : ℕ)) ≤ Real.log x :=
    Real.log_le_log (by positivity) hlo
  have h2 : Real.log x ≤ Real.log ((2 : ℝ) ^ (28 : ℕ)) :=
    Real.log_le_log (by linarith [show (0 : ℝ) < (10 : ℝ) ^ (8 : ℕ) by positivity]) hhi
  rw [Real.log_pow] at h1 h2
  norm_num only [Nat.cast_ofNat] at h1 h2
  constructor
  · linarith only [h1, log_ten_bounds.1]
  · linarith only [h2, Real.log_two_lt_d9]

private lemma log_bounds_high {x : ℝ} (hlo : (2 : ℝ) ^ (28 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (10 : ℕ)) :
    (19.40 : ℝ) ≤ Real.log x ∧ Real.log x ≤ 23.03 := by
  have h1 : Real.log ((2 : ℝ) ^ (28 : ℕ)) ≤ Real.log x :=
    Real.log_le_log (by positivity) hlo
  have h2 : Real.log x ≤ Real.log ((10 : ℝ) ^ (10 : ℕ)) :=
    Real.log_le_log (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (28 : ℕ) by positivity]) hhi
  rw [Real.log_pow] at h1 h2
  norm_num only [Nat.cast_ofNat] at h1 h2
  constructor
  · linarith only [h1, Real.log_two_gt_d9]
  · linarith only [h2, log_ten_bounds.2]

private lemma zeta_ne_zero_of_rh :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hre hs1 hzero
  have hntriv : ¬∃ n : ℕ, s = -2 * (↑n + 1) := by
    rintro ⟨n, rfl⟩
    have hre' : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hhalf := riemannHypothesis s hzero hntriv hs1
  linarith

private lemma schoenfeld_psi_all {t : ℝ} (ht : (73.2 : ℝ) ≤ t) :
    |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) := by
  have hraw := Conjectures.Goldbach.RhSchoenfeldPsi zeta_ne_zero_of_rh t ht
  rwa [Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev] at hraw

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
    -∫ t in x..b, (Chebyshev.psi t - t) * g t ≤
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 2.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) +
        (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) := by
  have hx3 : (3 : ℝ) ≤ x := (by norm_num : (3 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hx
  have hx1 : (1 : ℝ) < x := by linarith
  have hb1 : (1 : ℝ) < b := lt_of_lt_of_le hx1 hxb
  have hx0 : 0 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hLb : 0 < Real.log b := Real.log_pos hb1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hmain := Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.main_real hx3 hxb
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
  have htsum_re : (∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re ≤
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
    calc (∑' ρ, f ρ).re
        ≤ ‖∑' ρ, f ρ‖ := Complex.re_le_norm _
      _ ≤ ∑' ρ, ‖f ρ‖ := norm_tsum_le_tsum_norm hfn
      _ ≤ ∑' ρ, u ρ := Summable.tsum_le_tsum hpt hfn hu
      _ = (Ax + Ab) * ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := tsum_mul_left
      _ ≤ (Ax + Ab) * (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left (SchoenfeldRH.tsum_zero_inv_norm_sq_le riemannHypothesis)
            (add_nonneg hAxnn hAbnn)
      _ = (1 / 20 : ℝ) * (Ax + Ab) := mul_comm _ _
  have hlog_bd : Real.log (2 * Real.pi) * (gker x - gker b) ≤
      (2 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
    have hgb : 0 ≤ gker b := by unfold gker; positivity
    have hgx : gker x = (1 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
      unfold gker
      field_simp [hx0.ne', hLx.ne', hsx.ne']
      nlinarith only [Real.sq_sqrt hx0.le]
    calc Real.log (2 * Real.pi) * (gker x - gker b)
        ≤ Real.log (2 * Real.pi) * gker x :=
          mul_le_mul_of_nonneg_left (by linarith) log_two_pi_nonneg
      _ ≤ 2 * gker x := mul_le_mul_of_nonneg_right log_two_pi_le_two (by unfold gker; positivity)
      _ = (2 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by rw [hgx]; ring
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
        (2 / Real.sqrt x) / (Real.sqrt x * Real.log x) +
        (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) =
      ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 2.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
    ring
  linarith only [hmain, htsum_re, hlog_bd, hker_bd, hAx_eq, hAb_eq, hsum_eq]

end LaplaceTail

-- ============================================================
-- 3. Exact odd/even decomposition of psi - theta
-- ============================================================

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

private lemma oddTail_5_le {t : ℝ} (ht : 2 ≤ t) :
    oddTail 5 t ≤ Real.log 4 * (t ^ (1 / 5 : ℝ) + t ^ (1 / 7 : ℝ) + t ^ (1 / 9 : ℝ) +
        t ^ (1 / 11 : ℝ)) + t ^ (1 / 13 : ℝ) * Real.log t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  set N : ℕ := ⌊Real.log t / Real.log 2⌋₊
  have hNle : (N : ℝ) ≤ Real.log t / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg ht1) hlog2.le)
  have hsplit : (Finset.Icc 5 N).filter Odd =
      ((Finset.Icc 5 N).filter Odd).filter (fun k => k ≤ 11) ∪ (Finset.Icc 13 N).filter Odd := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
    constructor
    · rintro ⟨⟨hk5, hkN⟩, hodd⟩
      by_cases h11 : k ≤ 11
      · exact Or.inl ⟨⟨⟨hk5, hkN⟩, hodd⟩, h11⟩
      · refine Or.inr ⟨⟨?_, hkN⟩, hodd⟩
        by_contra h13
        have : k = 12 := by omega
        subst this
        exact absurd hodd (by decide)
    · rintro (⟨⟨⟨hk5, hkN⟩, hodd⟩, _⟩ | ⟨⟨hk13, hkN⟩, hodd⟩)
      · exact ⟨⟨hk5, hkN⟩, hodd⟩
      · exact ⟨⟨by omega, hkN⟩, hodd⟩
  have hdisj : Disjoint (((Finset.Icc 5 N).filter Odd).filter (fun k => k ≤ 11))
      ((Finset.Icc 13 N).filter Odd) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk2).1).1
    omega
  have hpart1 : (∑ k ∈ ((Finset.Icc 5 N).filter Odd).filter (fun k => k ≤ 11),
        Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) ≤
      Real.log 4 * (t ^ (1 / 5 : ℝ) + t ^ (1 / 7 : ℝ) + t ^ (1 / 9 : ℝ) + t ^ (1 / 11 : ℝ)) := by
    have hsub : ((Finset.Icc 5 N).filter Odd).filter (fun k => k ≤ 11) ⊆ ({5, 7, 9, 11} : Finset ℕ) := by
      intro k hk
      obtain ⟨hk1, hk11⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkI, hodd⟩ := Finset.mem_filter.mp hk1
      have hk5 := (Finset.mem_Icc.mp hkI).1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnone
      have : k = 6 ∨ k = 8 ∨ k = 10 := by omega
      have hne : ¬ Odd k := by rcases this with h | h | h <;> rw [h] <;> decide
      exact absurd hodd hne
    calc (∑ k ∈ ((Finset.Icc 5 N).filter Odd).filter (fun k => k ≤ 11),
            Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))))
        ≤ ∑ k ∈ ({5, 7, 9, 11} : Finset ℕ), Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Chebyshev.theta_nonneg _
      _ ≤ ∑ k ∈ ({5, 7, 9, 11} : Finset ℕ), Real.log 4 * t ^ ((1 : ℝ) / (k : ℝ)) :=
          Finset.sum_le_sum fun k _ => Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le _)
      _ = Real.log 4 * (t ^ (1 / 5 : ℝ) + t ^ (1 / 7 : ℝ) + t ^ (1 / 9 : ℝ) + t ^ (1 / 11 : ℝ)) := by
          norm_num [Finset.sum_insert, Finset.sum_singleton]
          ring
  have hpart2 : (∑ k ∈ (Finset.Icc 13 N).filter Odd,
        Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))) ≤ t ^ (1 / 13 : ℝ) * Real.log t := by
    have hterm : ∀ k ∈ (Finset.Icc 13 N).filter Odd,
        Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))) ≤ Real.log 4 * t ^ (1 / 13 : ℝ) := by
      intro k hk
      have hk13 : (13 : ℕ) ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hk13r : (13 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk13
      have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 / 13 :=
        one_div_le_one_div_of_le (by norm_num) hk13r
      calc Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ)))
          ≤ Real.log 4 * t ^ ((1 : ℝ) / (k : ℝ)) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le _)
        _ ≤ Real.log 4 * t ^ (1 / 13 : ℝ) := by
            gcongr
    have hcard : (((Finset.Icc 13 N).filter Odd).card : ℝ) ≤ Real.log t / (2 * Real.log 2) := by
      have hc := card_Icc_odd_mul_two_le 13 N (by decide)
      have hcr : (((Finset.Icc 13 N).filter Odd).card : ℝ) * 2 ≤ (N : ℝ) := by exact_mod_cast hc
      rw [le_div_iff₀ (by positivity)]
      calc (((Finset.Icc 13 N).filter Odd).card : ℝ) * (2 * Real.log 2)
          = ((((Finset.Icc 13 N).filter Odd).card : ℝ) * 2) * Real.log 2 := by ring
        _ ≤ (N : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hcr hlog2.le
        _ ≤ (Real.log t / Real.log 2) * Real.log 2 := mul_le_mul_of_nonneg_right hNle hlog2.le
        _ = Real.log t := div_mul_cancel₀ _ hlog2.ne'
    calc (∑ k ∈ (Finset.Icc 13 N).filter Odd, Chebyshev.theta (t ^ ((1 : ℝ) / (k : ℝ))))
        ≤ ∑ _k ∈ (Finset.Icc 13 N).filter Odd, Real.log 4 * t ^ (1 / 13 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Icc 13 N).filter Odd).card : ℝ) * (Real.log 4 * t ^ (1 / 13 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log t / (2 * Real.log 2)) * (Real.log 4 * t ^ (1 / 13 : ℝ)) := by
          gcongr
      _ = t ^ (1 / 13 : ℝ) * Real.log t := by
          rw [hlog4]
          field_simp [hlog2.ne']
  unfold oddTail
  rw [hsplit, Finset.sum_union hdisj]
  exact add_le_add hpart1 hpart2

-- ============================================================
-- 4. Smooth & error integral bounds
-- ============================================================

private lemma g_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ g t := by
  have hl := Real.log_pos ht
  unfold g
  positivity

private lemma integral_sqrt_mul_g {x b : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hxb : x ≤ b) :
    -Real.sqrt x * w x + ∫ t in x..b, Real.sqrt t * g t ≤
      (1 - 2 / Real.log x + 8 / (Real.log x) ^ 2 - 48 / (Real.log x) ^ 3 +
        384 / (Real.log x) ^ 4) / (Real.sqrt x * Real.log x) := by
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hx1 : 1 < x := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  let F : ℝ → ℝ := fun t =>
    (Real.sqrt t)⁻¹ * (2 / Real.log t - 2 / (Real.log t) ^ 2 + 8 / (Real.log t) ^ 3 -
      48 / (Real.log t) ^ 4 + 384 / (Real.log t) ^ 5)
  let D : ℝ → ℝ := fun t =>
    (1 / (t * Real.sqrt t)) * (1 / Real.log t + 1 / (Real.log t) ^ 2 + 1920 / (Real.log t) ^ 6)
  have hderiv : ∀ t ∈ Set.uIcc x b, HasDerivAt F (-D t) t := by
    intro t ht
    rw [Set.uIcc_of_le hxb] at ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have ht1 : 1 < t := hx1.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos ht1
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    have h_inv_sq : HasDerivAt (fun y : ℝ => (Real.sqrt y)⁻¹) (-(1 / (2 * t * Real.sqrt t))) t := by
      have h1 := (Real.hasDerivAt_sqrt ht0.ne').inv hst.ne'
      convert h1 using 1
      field_simp [ht0.ne', hst.ne']
      nlinarith only [hsq]
    have hlog := Real.hasDerivAt_log ht0.ne'
    have hpow : ∀ n : ℕ, HasDerivAt (fun y : ℝ => (Real.log y) ^ n)
        ((n : ℝ) * (Real.log t) ^ (n - 1) * t⁻¹) t := fun n => hlog.pow n
    have hp1 : HasDerivAt (fun y : ℝ => (2 : ℝ) / Real.log y)
        (-(2 / (t * (Real.log t) ^ 2))) t := by
      convert (hasDerivAt_const t (2 : ℝ)).div hlog hL.ne' using 1
      field_simp [ht0.ne', hL.ne']
      ring
    have hp2 : HasDerivAt (fun y : ℝ => (2 : ℝ) / (Real.log y) ^ 2)
        (-(4 / (t * (Real.log t) ^ 3))) t := by
      convert (hasDerivAt_const t (2 : ℝ)).div (hpow 2) (pow_ne_zero 2 hL.ne') using 1
      field_simp [ht0.ne', hL.ne']
      ring
    have hp3 : HasDerivAt (fun y : ℝ => (8 : ℝ) / (Real.log y) ^ 3)
        (-(24 / (t * (Real.log t) ^ 4))) t := by
      convert (hasDerivAt_const t (8 : ℝ)).div (hpow 3) (pow_ne_zero 3 hL.ne') using 1
      field_simp [ht0.ne', hL.ne']
      ring
    have hp4 : HasDerivAt (fun y : ℝ => (48 : ℝ) / (Real.log y) ^ 4)
        (-(192 / (t * (Real.log t) ^ 5))) t := by
      convert (hasDerivAt_const t (48 : ℝ)).div (hpow 4) (pow_ne_zero 4 hL.ne') using 1
      field_simp [ht0.ne', hL.ne']
      ring
    have hp5 : HasDerivAt (fun y : ℝ => (384 : ℝ) / (Real.log y) ^ 5)
        (-(1920 / (t * (Real.log t) ^ 6))) t := by
      convert (hasDerivAt_const t (384 : ℝ)).div (hpow 5) (pow_ne_zero 5 hL.ne') using 1
      field_simp [ht0.ne', hL.ne']
      ring
    have hpoly := (((hp1.sub hp2).add hp3).sub hp4).add hp5
    convert h_inv_sq.mul hpoly using 1
    dsimp only [D]
    simp only [Pi.add_apply, Pi.sub_apply]
    field_simp [ht0.ne', hL.ne', hst.ne']
    ring
  have hDcont : ContinuousOn D (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hl := Real.continuousAt_log ht0.ne'
    have hs := (Real.continuous_sqrt.continuousAt (x := t))
    dsimp only [D]
    exact ((continuousAt_const.div (continuousAt_id.mul hs) (mul_ne_zero ht0.ne' hst.ne')).mul
      (((continuousAt_const.div hl hL.ne').add
        (continuousAt_const.div (hl.pow 2) (pow_ne_zero 2 hL.ne'))).add
        (continuousAt_const.div (hl.pow 6) (pow_ne_zero 6 hL.ne')))).continuousWithinAt
  have hDint : IntervalIntegrable D volume x b := hDcont.intervalIntegrable
  have hftc : (∫ t in x..b, D t) = F x - F b := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hDint.neg
    rw [intervalIntegral.integral_neg] at h
    linarith only [h]
  have hscont : ContinuousOn (fun t => Real.sqrt t * g t) (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    exact Real.continuous_sqrt.continuousOn.mul
      (GoldbachMertensSum.g_continuousOn (by linarith : 2 ≤ x))
  have hmono : (∫ t in x..b, Real.sqrt t * g t) ≤ ∫ t in x..b, D t := by
    apply intervalIntegral.integral_mono_on hxb hscont.intervalIntegrable hDint
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    have hrew : Real.sqrt t * g t =
        (1 / (t * Real.sqrt t)) * (1 / Real.log t + 1 / (Real.log t) ^ 2) := by
      unfold g
      field_simp [ht0.ne', hL.ne', hst.ne']
      nlinarith only [hsq]
    rw [hrew]
    dsimp only [D]
    have hextra : 0 ≤ (1 / (t * Real.sqrt t)) * (1920 / (Real.log t) ^ 6) := by positivity
    linarith only [hextra]
  have hFb : 0 ≤ F b := by
    have hb0 : 0 < b := hx0.trans_le hxb
    have hLb : 18 ≤ Real.log b := by
      have h1 : Real.log ((10 : ℝ) ^ (8 : ℕ)) ≤ Real.log b :=
        Real.log_le_log (by positivity) (hx.trans hxb)
      rw [Real.log_pow] at h1
      norm_num only [Nat.cast_ofNat] at h1
      linarith only [h1, log_ten_bounds.1]
    have hLb0 : 0 < Real.log b := by linarith
    dsimp only [F]
    refine mul_nonneg (by positivity) ?_
    have hnum : 0 ≤ 2 * (Real.log b) ^ 4 - 2 * (Real.log b) ^ 3 + 8 * (Real.log b) ^ 2 -
        48 * Real.log b + 384 := by
      nlinarith [sq_nonneg (Real.log b), pow_pos hLb0 3]
    have hrw : 2 / Real.log b - 2 / (Real.log b) ^ 2 + 8 / (Real.log b) ^ 3 -
        48 / (Real.log b) ^ 4 + 384 / (Real.log b) ^ 5 =
        (2 * (Real.log b) ^ 4 - 2 * (Real.log b) ^ 3 + 8 * (Real.log b) ^ 2 -
          48 * Real.log b + 384) / (Real.log b) ^ 5 := by
      field_simp [hLb0.ne']
    rw [hrw]
    exact div_nonneg hnum (by positivity)
  have hFx : -Real.sqrt x * w x + F x =
      (1 - 2 / Real.log x + 8 / (Real.log x) ^ 2 - 48 / (Real.log x) ^ 3 +
        384 / (Real.log x) ^ 4) / (Real.sqrt x * Real.log x) := by
    dsimp only [F]
    unfold w
    field_simp [hx0.ne', hLx.ne', hsx.ne']
    rw [Real.sq_sqrt hx0.le]
    ring
  linarith only [hmono, hftc, hFb, hFx]

private lemma integral_rpow_mul_g {x b r : ℝ} (hx : 2 ≤ x) (hxb : x ≤ b)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ t in x..b, t ^ r * g t ≤ (1 / (1 - r)) / (x ^ (1 - r) * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have ha0 : 0 < 1 - r := by linarith
  let H : ℝ → ℝ := fun t => (1 / (1 - r)) * (t ^ (r - 1) / Real.log t)
  let D : ℝ → ℝ := fun t =>
    t ^ (r - 2) * (1 / Real.log t + (1 / (1 - r)) / (Real.log t) ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc x b, HasDerivAt H (-D t) t := by
    intro t ht
    rw [Set.uIcc_of_le hxb] at ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have h1 : HasDerivAt (fun y : ℝ => y ^ (r - 1)) ((r - 1) * t ^ ((r - 1) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hq := (h1.div h2 hL.ne').const_mul (1 / (1 - r))
    convert hq using 1
    dsimp only [D]
    have hexp1 : (r - 1 : ℝ) - 1 = r - 2 := by ring
    have hexp2 : t ^ (r - 1) * t⁻¹ = t ^ (r - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]
      exact congrArg (t ^ ·) hexp1
    rw [hexp1, hexp2]
    field_simp [ha0.ne', hL.ne']
    ring
  have hDcont : ContinuousOn D (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hl := Real.continuousAt_log ht0.ne'
    have hp := Real.continuousAt_rpow_const t (r - 2) (Or.inl ht0.ne')
    dsimp only [D]
    exact (hp.mul ((continuousAt_const.div hl hL.ne').add
      (continuousAt_const.div (hl.pow 2) (pow_ne_zero 2 hL.ne')))).continuousWithinAt
  have hDint : IntervalIntegrable D volume x b := hDcont.intervalIntegrable
  have hftc : (∫ t in x..b, D t) = H x - H b := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hDint.neg
    rw [intervalIntegral.integral_neg] at h
    linarith only [h]
  have hfcont : ContinuousOn (fun t => t ^ r * g t) (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    have hp : ContinuousOn (fun t : ℝ => t ^ r) (Set.Icc x b) := fun t ht =>
      (Real.continuousAt_rpow_const t r (Or.inl (hx0.trans_le ht.1).ne')).continuousWithinAt
    exact hp.mul (GoldbachMertensSum.g_continuousOn hx)
  have hmono : (∫ t in x..b, t ^ r * g t) ≤ ∫ t in x..b, D t := by
    apply intervalIntegral.integral_mono_on hxb hfcont.intervalIntegrable hDint
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hL : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hrw : t ^ r * g t = t ^ (r - 2) * (1 / Real.log t + 1 / (Real.log t) ^ 2) := by
      unfold g
      have hp : t ^ r / t ^ (2 : ℕ) = t ^ (r - 2) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]
        norm_num
      calc t ^ r * ((Real.log t + 1) / (t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ)))
          = (t ^ r / t ^ (2 : ℕ)) * ((Real.log t + 1) / Real.log t ^ (2 : ℕ)) := by ring
        _ = t ^ (r - 2) * (1 / Real.log t + 1 / (Real.log t) ^ 2) := by
            rw [hp]
            congr 1
            field_simp [hL.ne']
    rw [hrw]
    dsimp only [D]
    have h1le : (1 : ℝ) ≤ 1 / (1 - r) := (one_le_div ha0).mpr (by linarith)
    gcongr
  have hHb : 0 ≤ H b := by
    have hb0 : 0 < b := hx0.trans_le hxb
    have hLb : 0 < Real.log b := Real.log_pos (hx1.trans_le hxb)
    dsimp only [H]
    positivity
  have hHx : H x = (1 / (1 - r)) / (x ^ (1 - r) * Real.log x) := by
    dsimp only [H]
    have hneg : x ^ (r - 1) = (x ^ (1 - r))⁻¹ := by
      rw [show r - 1 = -(1 - r) by ring, Real.rpow_neg hx0.le]
    rw [hneg]
    ring
  linarith only [hmono, hftc, hHb, hHx]

private lemma integral_rpow_mul_log_mul_g {x b r : ℝ} (hx : 2 ≤ x) (hxb : x ≤ b)
    (hr1 : r < 1) :
    ∫ t in x..b, (t ^ r * Real.log t) * g t ≤
      (1 + 1 / Real.log x) * (1 / (1 - r)) / x ^ (1 - r) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have ha0 : 0 < 1 - r := by linarith
  have hzero : (0 : ℝ) ∉ Set.uIcc x b := by
    rw [Set.uIcc_of_le hxb]
    exact fun h => hx0.not_ge h.1
  let c : ℝ := 1 + 1 / Real.log x
  have hfc : ContinuousOn (fun t : ℝ => (t ^ r * Real.log t) * g t) (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    have hp : ContinuousOn (fun t : ℝ => t ^ r * Real.log t) (Set.Icc x b) := fun t ht =>
      ((Real.continuousAt_rpow_const t r (Or.inl (hx0.trans_le ht.1).ne')).mul
        (Real.continuousAt_log (hx0.trans_le ht.1).ne')).continuousWithinAt
    exact hp.mul (GoldbachMertensSum.g_continuousOn hx)
  have hgi : IntervalIntegrable (fun t : ℝ => c * t ^ (r - 2)) volume x b :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)).const_mul c
  have hmono : (∫ t in x..b, (t ^ r * Real.log t) * g t) ≤ ∫ t in x..b, c * t ^ (r - 2) := by
    apply intervalIntegral.integral_mono_on hxb hfc.intervalIntegrable hgi
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hLt : 0 < Real.log t := Real.log_pos (hx1.trans_le ht.1)
    have hLle : Real.log x ≤ Real.log t := Real.log_le_log hx0 ht.1
    have hp : t ^ r / t ^ (2 : ℕ) = t ^ (r - 2) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]
      norm_num
    have hrw : (t ^ r * Real.log t) * g t = (1 + 1 / Real.log t) * t ^ (r - 2) := by
      unfold g
      calc (t ^ r * Real.log t) * ((Real.log t + 1) / (t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ)))
          = ((Real.log t + 1) / Real.log t) * (t ^ r / t ^ (2 : ℕ)) := by
            field_simp [ht0.ne', hLt.ne']
        _ = (1 + 1 / Real.log t) * t ^ (r - 2) := by
            rw [hp]
            congr 1
            field_simp [hLt.ne']
    rw [hrw]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
    dsimp only [c]
    have hinv : 1 / Real.log t ≤ 1 / Real.log x := one_div_le_one_div_of_le hLx hLle
    linarith only [hinv]
  have hval : (∫ t in x..b, c * t ^ (r - 2)) ≤ c * (1 / (1 - r)) / x ^ (1 - r) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by linarith, hzero⟩),
      show r - 2 + 1 = -(1 - r) by ring,
      Real.rpow_neg (hx0.trans_le hxb).le, Real.rpow_neg hx0.le]
    have hb0 : 0 ≤ b := (hx0.trans_le hxb).le
    have hbnn : 0 ≤ (b ^ (1 - r))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hb0 _)
    have hnn : 0 ≤ c := by dsimp [c]; positivity
    have hstep : ((b ^ (1 - r))⁻¹ - (x ^ (1 - r))⁻¹) / -(1 - r) ≤
        (1 / (1 - r)) / x ^ (1 - r) := by
      rw [show ((b ^ (1 - r))⁻¹ - (x ^ (1 - r))⁻¹) / -(1 - r) =
          (1 / (1 - r)) / x ^ (1 - r) - (1 / (1 - r)) * (b ^ (1 - r))⁻¹ by
        field_simp [ha0.ne']
        ring]
      have hterm : 0 ≤ (1 / (1 - r)) * (b ^ (1 - r))⁻¹ := by positivity
      linarith only [hterm]
    calc c * (((b ^ (1 - r))⁻¹ - (x ^ (1 - r))⁻¹) / -(1 - r))
        ≤ c * ((1 / (1 - r)) / x ^ (1 - r)) := mul_le_mul_of_nonneg_left hstep hnn
      _ = c * (1 / (1 - r)) / x ^ (1 - r) := by ring
  exact hmono.trans hval

private lemma integral_log_add_one_div_rpow {x b : ℝ} (hx : 2 ≤ x) (hxb : x ≤ b) :
    ∫ t in x..b, (Real.log t + 1) / t ^ (11 / 6 : ℝ) ≤
      (6 / 5 : ℝ) * (Real.log x + 11 / 5) / x ^ (5 / 6 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  let J : ℝ → ℝ := fun t => (6 / 5 : ℝ) * (Real.log t + 11 / 5) * t ^ (-(5 / 6 : ℝ))
  let D : ℝ → ℝ := fun t => (Real.log t + 1) / t ^ (11 / 6 : ℝ)
  have hderiv : ∀ t ∈ Set.uIcc x b, HasDerivAt J (-D t) t := by
    intro t ht
    rw [Set.uIcc_of_le hxb] at ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    have h1 : HasDerivAt (fun y : ℝ => (6 / 5 : ℝ) * (Real.log y + 11 / 5))
        ((6 / 5 : ℝ) * t⁻¹) t :=
      ((Real.hasDerivAt_log ht0.ne').add_const _).const_mul _
    have h2 : HasDerivAt (fun y : ℝ => y ^ (-(5 / 6 : ℝ)))
        ((-(5 / 6 : ℝ)) * t ^ (-(5 / 6 : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    convert h1.mul h2 using 1
    dsimp only [D]
    have he1 : (-(5 / 6 : ℝ)) - 1 = -(11 / 6 : ℝ) := by norm_num
    have he2 : t⁻¹ * t ^ (-(5 / 6 : ℝ)) = t ^ (-(11 / 6 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]
      congr 1
      norm_num
    have he3 : (t ^ (11 / 6 : ℝ))⁻¹ = t ^ (-(11 / 6 : ℝ)) := (Real.rpow_neg ht0.le _).symm
    rw [he1, div_eq_mul_inv, he3]
    symm
    calc (6 / 5 : ℝ) * t⁻¹ * t ^ (-(5 / 6 : ℝ)) +
          (6 / 5 : ℝ) * (Real.log t + 11 / 5) * (-(5 / 6 : ℝ) * t ^ (-(11 / 6 : ℝ)))
        = (6 / 5 : ℝ) * (t⁻¹ * t ^ (-(5 / 6 : ℝ))) -
            (Real.log t + 11 / 5) * t ^ (-(11 / 6 : ℝ)) := by ring
      _ = (6 / 5 : ℝ) * t ^ (-(11 / 6 : ℝ)) - (Real.log t + 11 / 5) * t ^ (-(11 / 6 : ℝ)) := by
            rw [he2]
      _ = -((Real.log t + 1) * t ^ (-(11 / 6 : ℝ))) := by ring
  have hDcont : ContinuousOn D (Set.uIcc x b) := by
    rw [Set.uIcc_of_le hxb]
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht.1
    dsimp only [D]
    exact (((Real.continuousAt_log ht0.ne').add_const 1).div
      (Real.continuousAt_rpow_const t (11 / 6 : ℝ) (Or.inl ht0.ne'))
      (Real.rpow_pos_of_pos ht0 _).ne').continuousWithinAt
  have hftc : (∫ t in x..b, D t) = J x - J b := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hDcont.intervalIntegrable.neg
    rw [intervalIntegral.integral_neg] at h
    linarith only [h]
  have hJb : 0 ≤ J b := by
    have hb0 : 0 < b := hx0.trans_le hxb
    have hLb : 0 < Real.log b := Real.log_pos (hx1.trans_le hxb)
    dsimp only [J]
    positivity
  have hJx : J x = (6 / 5 : ℝ) * (Real.log x + 11 / 5) / x ^ (5 / 6 : ℝ) := by
    dsimp only [J]
    rw [Real.rpow_neg hx0.le]
    ring
  change (∫ t in x..b, D t) ≤ _
  linarith only [hftc, hJb, hJx]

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

private lemma psi_sqrt_part_bound {x b : ℝ} (hxlo : (10 : ℝ) ^ (8 : ℕ) ≤ x)
    (hxhi : x ≤ (10 : ℝ) ^ (10 : ℕ)) (hb : (10 : ℝ) ^ (16 : ℕ) ≤ b) :
    -Chebyshev.psi (Real.sqrt x) * w x + ∫ t in x..b, Chebyshev.psi (Real.sqrt t) * g t ≤
      ((1 - 2 / Real.log x + 8 / (Real.log x) ^ 2 - 48 / (Real.log x) ^ 3 +
          384 / (Real.log x) ^ 4) +
        (0.94 + 0.94 * (4 / 3 : ℝ)) / x ^ (1 / 4 : ℝ) + 0.0001) /
        (Real.sqrt x * Real.log x) := by
  let M : ℝ := (10 : ℝ) ^ (16 : ℕ)
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hx1 : 1 < x := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hx2 : 2 ≤ x := by linarith [show (2 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
  have hxM : x ≤ M := hxhi.trans (by dsimp [M]; norm_num)
  have hxb : x ≤ b := hxM.trans hb
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hpsi_mono_sqrt : MonotoneOn (fun t => Chebyshev.psi (Real.sqrt t)) (Set.Ici 0) :=
    fun _ _ _ _ h => Chebyshev.psi_mono (Real.sqrt_le_sqrt h)
  have hsqrt_mono : MonotoneOn Real.sqrt (Set.Ici 0) := fun _ _ _ _ h => Real.sqrt_le_sqrt h
  have hI1 : IntervalIntegrable (fun t => Chebyshev.psi (Real.sqrt t) * g t) volume x b :=
    integrable_mono_mul_g hpsi_mono_sqrt hx2 hxb
  have hI2 : IntervalIntegrable (fun t => Real.sqrt t * g t) volume x b :=
    integrable_mono_mul_g hsqrt_mono hx2 hxb
  have hIsub : IntervalIntegrable (fun t => (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) volume x b := by
    simpa only [sub_mul] using hI1.sub hI2
  have hsplit_int : (∫ t in x..b, Chebyshev.psi (Real.sqrt t) * g t) =
      (∫ t in x..b, Real.sqrt t * g t) +
        ∫ t in x..b, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t := by
    rw [← intervalIntegral.integral_add hI2 hIsub]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have hsmooth := integral_sqrt_mul_g hxlo hxb
  have hend : -(Chebyshev.psi (Real.sqrt x) - Real.sqrt x) * w x ≤
      (0.94 / x ^ (1 / 4 : ℝ)) / (Real.sqrt x * Real.log x) := by
    have hs_lo : (10000 : ℝ) ≤ Real.sqrt x :=
      (Real.le_sqrt (by norm_num) hx0.le).mpr (by linarith [show (10000 : ℝ) ^ 2 = 10 ^ (8 : ℕ) by norm_num])
    have hs_hi : Real.sqrt x ≤ (100005648 : ℝ) :=
      (Real.sqrt_le_left (by norm_num)).mpr (hxhi.trans (by norm_num))
    have hlr := PsiFinite.GoldbachChebyshev.lowerRange (Real.sqrt x) (by simpa using hs_lo) (by simpa using hs_hi)
    have h47 : ((47 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) = 0.94 := by norm_num
    rw [h47] at hlr
    have hlo_err := (abs_le.mp hlr).1
    have hss : Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      norm_num
    have hmul : -(Chebyshev.psi (Real.sqrt x) - Real.sqrt x) * w x ≤
        (0.94 * x ^ (1 / 4 : ℝ)) * w x := by
      refine mul_le_mul_of_nonneg_right ?_ (by unfold w; positivity)
      rw [← hss]
      linarith only [hlo_err]
    refine hmul.trans_eq ?_
    unfold w
    have hq : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = Real.sqrt x := by
      rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]
      norm_num
    have hqpos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
    field_simp [hx0.ne', hLx.ne', hsx.ne', hqpos.ne']
    nlinarith only [Real.sq_sqrt hx0.le, hq]
  have hM2 : 2 ≤ M := by dsimp [M]; norm_num
  have hIerr1 : IntervalIntegrable (fun t => (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) volume x M := by
    simpa only [sub_mul] using
      (integrable_mono_mul_g hpsi_mono_sqrt hx2 hxM).sub (integrable_mono_mul_g hsqrt_mono hx2 hxM)
  have hIerr2 : IntervalIntegrable (fun t => (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) volume M b := by
    simpa only [sub_mul] using
      (integrable_mono_mul_g hpsi_mono_sqrt hM2 hb).sub (integrable_mono_mul_g hsqrt_mono hM2 hb)
  have hsplit_err : (∫ t in x..b, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) =
      (∫ t in x..M, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) +
        ∫ t in M..b, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t :=
    (intervalIntegral.integral_add_adjacent_intervals hIerr1 hIerr2).symm
  have herr_low : (∫ t in x..M, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) ≤
      (0.94 * (4 / 3 : ℝ) / x ^ (1 / 4 : ℝ)) / (Real.sqrt x * Real.log x) := by
    have hdom_c : ContinuousOn (fun t : ℝ => 0.94 * (t ^ (1 / 4 : ℝ) * g t)) (Set.uIcc x M) := by
      rw [Set.uIcc_of_le hxM]
      refine continuousOn_const.mul (ContinuousOn.mul ?_ (GoldbachMertensSum.g_continuousOn hx2))
      intro t ht
      exact (Real.continuousAt_rpow_const t (1 / 4 : ℝ) (Or.inl (hx0.trans_le ht.1).ne')).continuousWithinAt
    have hle_int : (∫ t in x..M, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) ≤
        ∫ t in x..M, 0.94 * (t ^ (1 / 4 : ℝ) * g t) := by
      apply intervalIntegral.integral_mono_on hxM hIerr1 hdom_c.intervalIntegrable
      intro t ht
      have ht0 : 0 < t := hx0.trans_le ht.1
      have hs_lo : (10000 : ℝ) ≤ Real.sqrt t :=
        (Real.le_sqrt (by norm_num) ht0.le).mpr ((show (10000 : ℝ) ^ 2 ≤ 10 ^ (8 : ℕ) by norm_num).trans (hxlo.trans ht.1))
      have hs_hi : Real.sqrt t ≤ (100005648 : ℝ) :=
        (Real.sqrt_le_left (by norm_num)).mpr (ht.2.trans (by dsimp [M]; norm_num))
      have hlr := PsiFinite.GoldbachChebyshev.lowerRange (Real.sqrt t) (by simpa using hs_lo) (by simpa using hs_hi)
      have h47 : ((47 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) = 0.94 := by norm_num
      rw [h47] at hlr
      have hss : Real.sqrt (Real.sqrt t) = t ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
        norm_num
      have hup : Chebyshev.psi (Real.sqrt t) - Real.sqrt t ≤ 0.94 * t ^ (1 / 4 : ℝ) := by
        rw [← hss]
        exact (abs_le.mp hlr).2
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hup (g_nonneg (hx1.trans_le ht.1))
    have hbound := integral_rpow_mul_g hx2 hxM (r := 1 / 4) (by norm_num) (by norm_num)
    rw [intervalIntegral.integral_const_mul] at hle_int
    calc (∫ t in x..M, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t)
        ≤ 0.94 * ((1 / (1 - (1 / 4 : ℝ))) / (x ^ (1 - (1 / 4 : ℝ)) * Real.log x)) :=
          hle_int.trans (mul_le_mul_of_nonneg_left hbound (by norm_num))
      _ = (0.94 * (4 / 3 : ℝ) / x ^ (1 / 4 : ℝ)) / (Real.sqrt x * Real.log x) := by
          have hexp : x ^ (1 - (1 / 4 : ℝ)) = Real.sqrt x * x ^ (1 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
            congr 1
            norm_num
          rw [hexp]
          have hqpos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
          field_simp [hsx.ne', hLx.ne', hqpos.ne']
          ring
  have herr_high : (∫ t in M..b, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) ≤
      0.0001 / (Real.sqrt x * Real.log x) := by
    have hM0 : 0 < M := by dsimp [M]; positivity
    have hzero : (0 : ℝ) ∉ Set.uIcc M b := by
      rw [Set.uIcc_of_le hb]
      exact fun h => hM0.not_ge h.1
    have hgi : IntervalIntegrable (fun t : ℝ => (1 / 6 : ℝ) * t ^ (-(13 / 8 : ℝ))) volume M b :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)).const_mul _
    have hle_int : (∫ t in M..b, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) ≤
        ∫ t in M..b, (1 / 6 : ℝ) * t ^ (-(13 / 8 : ℝ)) := by
      apply intervalIntegral.integral_mono_on hb hIerr2 hgi
      intro t ht
      have htM : M ≤ t := ht.1
      have ht0 : 0 < t := hM0.trans_le htM
      have ht1 : 1 < t := (by dsimp [M]; norm_num : (1 : ℝ) < M).trans_le htM
      have hLt : 0 < Real.log t := Real.log_pos ht1
      have hst73 : (73.2 : ℝ) ≤ Real.sqrt t :=
        (Real.le_sqrt (by norm_num) ht0.le).mpr ((by dsimp [M]; norm_num : (73.2 : ℝ) ^ 2 ≤ M).trans htM)
      have hsch := (abs_le.mp (schoenfeld_psi_all hst73)).2
      have hss : Real.sqrt (Real.sqrt t) = t ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
        norm_num
      have hlogs : Real.log (Real.sqrt t) = Real.log t / 2 := Real.log_sqrt ht0.le
      rw [hss, hlogs] at hsch
      have hlog1 : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr
        (Real.exp_one_lt_d9.le.trans ((by dsimp [M]; norm_num : (2.7182818286 : ℝ) ≤ M).trans htM))
      have hlog_rpow : Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by
        have he := Real.add_one_le_exp (Real.log t / 8)
        rw [Real.rpow_def_of_pos ht0, mul_one_div]
        linarith only [he]
      have hmul : (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t ≤
          (t ^ (1 / 4 : ℝ) * (Real.log t / 2) ^ 2 / (8 * Real.pi)) * g t :=
        mul_le_mul_of_nonneg_right hsch (g_nonneg ht1)
      have hsimp : (t ^ (1 / 4 : ℝ) * (Real.log t / 2) ^ 2 / (8 * Real.pi)) * g t =
          (Real.log t + 1) / (32 * Real.pi) * t ^ (-(7 / 4 : ℝ)) := by
        unfold g
        have hp : t ^ (1 / 4 : ℝ) / t ^ (2 : ℕ) = t ^ (-(7 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]
          congr 1
          norm_num
        calc (t ^ (1 / 4 : ℝ) * (Real.log t / 2) ^ 2 / (8 * Real.pi)) *
              ((Real.log t + 1) / (t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ)))
            = ((Real.log t + 1) / (32 * Real.pi)) * (t ^ (1 / 4 : ℝ) / t ^ (2 : ℕ)) := by
              field_simp [ht0.ne', hLt.ne', Real.pi_ne_zero]
              ring
          _ = (Real.log t + 1) / (32 * Real.pi) * t ^ (-(7 / 4 : ℝ)) := by rw [hp]
      rw [hsimp] at hmul
      refine hmul.trans ?_
      have hnum : (Real.log t + 1) / (32 * Real.pi) ≤ (1 / 6 : ℝ) * t ^ (1 / 8 : ℝ) := by
        have h1 : Real.log t + 1 ≤ 16 * t ^ (1 / 8 : ℝ) := by linarith only [hlog1, hlog_rpow]
        have h2 : (96 : ℝ) ≤ 32 * Real.pi := by linarith only [Real.pi_gt_three]
        calc (Real.log t + 1) / (32 * Real.pi)
            ≤ (16 * t ^ (1 / 8 : ℝ)) / (32 * Real.pi) :=
              div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ (16 * t ^ (1 / 8 : ℝ)) / 96 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) h2
          _ = (1 / 6 : ℝ) * t ^ (1 / 8 : ℝ) := by ring
      calc (Real.log t + 1) / (32 * Real.pi) * t ^ (-(7 / 4 : ℝ))
          ≤ ((1 / 6 : ℝ) * t ^ (1 / 8 : ℝ)) * t ^ (-(7 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg ht0.le _)
        _ = (1 / 6 : ℝ) * t ^ (-(13 / 8 : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add ht0]
            congr 2
            norm_num
    have hint_val : (∫ t in M..b, (1 / 6 : ℝ) * t ^ (-(13 / 8 : ℝ))) ≤ (4 / 15 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by norm_num, hzero⟩),
        show -(13 / 8 : ℝ) + 1 = -(5 / 8 : ℝ) by norm_num]
      have hbnn : 0 ≤ b ^ (-(5 / 8 : ℝ)) := Real.rpow_nonneg (hM0.trans_le hb).le _
      have hMpow : M ^ (-(5 / 8 : ℝ)) = (10 : ℝ) ^ (-(10 : ℤ)) := by
        dsimp [M]
        rw [← Real.rpow_natCast (10 : ℝ) 16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
          ← Real.rpow_intCast (10 : ℝ) (-10)]
        congr 1
        norm_num
      rw [hMpow]
      have hstep : (b ^ (-(5 / 8 : ℝ)) - (10 : ℝ) ^ (-(10 : ℤ))) / -(5 / 8 : ℝ) ≤
          (8 / 5 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) := by
        linarith only [hbnn]
      calc (1 / 6 : ℝ) * ((b ^ (-(5 / 8 : ℝ)) - (10 : ℝ) ^ (-(10 : ℤ))) / -(5 / 8 : ℝ))
          ≤ (1 / 6 : ℝ) * ((8 / 5 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ))) :=
            mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = (4 / 15 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) := by ring
    refine (hle_int.trans hint_val).trans ?_
    rw [le_div_iff₀ (mul_pos hsx hLx)]
    have hsx_hi : Real.sqrt x ≤ 100000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (hxhi.trans (by norm_num))
    have hLx_hi : Real.log x ≤ 24 := by
      have h := Real.log_le_log hx0 hxhi
      rw [Real.log_pow] at h
      norm_num only [Nat.cast_ofNat] at h
      linarith only [h, log_ten_bounds.2]
    have hprod : Real.sqrt x * Real.log x ≤ 100000 * 24 :=
      mul_le_mul hsx_hi hLx_hi hLx.le (by norm_num)
    have hval1 : (4 / 15 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) * (100000 * 24) ≤ 0.0001 := by norm_num
    calc (4 / 15 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) * (Real.sqrt x * Real.log x)
        ≤ (4 / 15 : ℝ) * (10 : ℝ) ^ (-(10 : ℤ)) * (100000 * 24) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ 0.0001 := hval1
  have halg : -Chebyshev.psi (Real.sqrt x) * w x +
      ((∫ t in x..b, Real.sqrt t * g t) +
        ((∫ t in x..M, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) +
          ∫ t in M..b, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t)) =
      (-Real.sqrt x * w x + ∫ t in x..b, Real.sqrt t * g t) +
        (-(Chebyshev.psi (Real.sqrt x) - Real.sqrt x) * w x) +
        (∫ t in x..M, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) +
        (∫ t in M..b, (Chebyshev.psi (Real.sqrt t) - Real.sqrt t) * g t) := by ring
  rw [hsplit_int, hsplit_err, halg]
  have hsum_eq :
      (1 - 2 / Real.log x + 8 / (Real.log x) ^ 2 - 48 / (Real.log x) ^ 3 +
          384 / (Real.log x) ^ 4) / (Real.sqrt x * Real.log x) +
        (0.94 / x ^ (1 / 4 : ℝ)) / (Real.sqrt x * Real.log x) +
        (0.94 * (4 / 3 : ℝ) / x ^ (1 / 4 : ℝ)) / (Real.sqrt x * Real.log x) +
        0.0001 / (Real.sqrt x * Real.log x) =
      ((1 - 2 / Real.log x + 8 / (Real.log x) ^ 2 - 48 / (Real.log x) ^ 3 +
          384 / (Real.log x) ^ 4) +
        (0.94 + 0.94 * (4 / 3 : ℝ)) / x ^ (1 / 4 : ℝ) + 0.0001) /
        (Real.sqrt x * Real.log x) := by ring
  linarith only [hsmooth, hend, herr_low, herr_high, hsum_eq]

private lemma theta_cbrt_part_bound {x b : ℝ} (hxlo : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hxb : x ≤ b) :
    -Chebyshev.theta (x ^ (1 / 3 : ℝ)) * w x +
        ∫ t in x..b, Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t ≤
      ((1 / 2 : ℝ) / x ^ (1 / 6 : ℝ) +
        (Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ)) +
        ((Real.log x) ^ 2 / (72 * 3.14) + 1.39) / x ^ (1 / 3 : ℝ) +
        (2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ)) /
        (Real.sqrt x * Real.log x) := by
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hx1 : 1 < x := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hx2 : 2 ≤ x := by linarith [show (2 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hth_mono : MonotoneOn (fun t => Chebyshev.theta (t ^ (1 / 3 : ℝ))) (Set.Ici 0) :=
    fun _ ha _ _ h => Chebyshev.theta_mono (Real.rpow_le_rpow ha h (by norm_num))
  have hrp_mono : MonotoneOn (fun t : ℝ => t ^ (1 / 3 : ℝ)) (Set.Ici 0) :=
    fun _ ha _ _ h => Real.rpow_le_rpow ha h (by norm_num)
  have hI1 : IntervalIntegrable (fun t => Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t) volume x b :=
    integrable_mono_mul_g hth_mono hx2 hxb
  have hI2 : IntervalIntegrable (fun t => t ^ (1 / 3 : ℝ) * g t) volume x b :=
    integrable_mono_mul_g hrp_mono hx2 hxb
  have hIsub : IntervalIntegrable (fun t => (Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ)) * g t) volume x b := by
    simpa only [sub_mul] using hI1.sub hI2
  have hsplit : (∫ t in x..b, Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t) =
      (∫ t in x..b, t ^ (1 / 3 : ℝ) * g t) +
        ∫ t in x..b, (Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ)) * g t := by
    rw [← intervalIntegral.integral_add hI2 hIsub]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have hsmooth : -x ^ (1 / 3 : ℝ) * w x + ∫ t in x..b, t ^ (1 / 3 : ℝ) * g t ≤
      ((1 / 2 : ℝ) / x ^ (1 / 6 : ℝ)) / (Real.sqrt x * Real.log x) := by
    have h1 := integral_rpow_mul_g hx2 hxb (r := 1 / 3) (by norm_num) (by norm_num)
    have hwx : x ^ (1 / 3 : ℝ) * w x = 1 / (x ^ (2 / 3 : ℝ) * Real.log x) := by
      unfold w
      have hp : x ^ (1 / 3 : ℝ) * x ^ (2 / 3 : ℝ) = x := by
        rw [← Real.rpow_add hx0]
        norm_num
      have hp0 : 0 < x ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hx0 _
      field_simp [hx0.ne', hLx.ne', hp0.ne']
      linarith only [hp]
    have hcomb : (1 / (1 - (1 / 3 : ℝ))) / (x ^ (1 - (1 / 3 : ℝ)) * Real.log x) -
        1 / (x ^ (2 / 3 : ℝ) * Real.log x) =
        ((1 / 2 : ℝ) / x ^ (1 / 6 : ℝ)) / (Real.sqrt x * Real.log x) := by
      rw [show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num]
      have hp : x ^ (2 / 3 : ℝ) = Real.sqrt x * x ^ (1 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
        congr 1
        norm_num
      rw [hp]
      have hq0 : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hx0 _
      field_simp [hsx.ne', hLx.ne', hq0.ne']
      ring
    linarith only [h1, hwx, hcomb]
  have hpi314 : (3.14 : ℝ) ≤ Real.pi := Real.pi_gt_d2.le
  have hint_err : (∫ t in x..b, (Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ)) * g t) ≤
      ((Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ))) /
        (Real.sqrt x * Real.log x) := by
    have hdom_c : ContinuousOn (fun t : ℝ => (1 / (72 * 3.14 : ℝ)) *
        ((Real.log t + 1) / t ^ (11 / 6 : ℝ))) (Set.uIcc x b) := by
      rw [Set.uIcc_of_le hxb]
      refine continuousOn_const.mul fun t ht => ?_
      have ht0 : 0 < t := hx0.trans_le ht.1
      exact (((Real.continuousAt_log ht0.ne').add_const 1).div
        (Real.continuousAt_rpow_const t (11 / 6 : ℝ) (Or.inl ht0.ne'))
        (Real.rpow_pos_of_pos ht0 _).ne').continuousWithinAt
    have hle_int : (∫ t in x..b, (Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ)) * g t) ≤
        ∫ t in x..b, (1 / (72 * 3.14 : ℝ)) * ((Real.log t + 1) / t ^ (11 / 6 : ℝ)) := by
      apply intervalIntegral.integral_mono_on hxb hIsub hdom_c.intervalIntegrable
      intro t ht
      have ht0 : 0 < t := hx0.trans_le ht.1
      have ht1 : 1 < t := hx1.trans_le ht.1
      have hLt : 0 < Real.log t := Real.log_pos ht1
      have hu73 : (73.2 : ℝ) ≤ t ^ (1 / 3 : ℝ) :=
        rpow_lb (by positivity) (hxlo.trans ht.1) (by norm_num) (by norm_num) (by norm_num)
      have hsch := (abs_le.mp (schoenfeld_psi_all hu73)).2
      have hθle : Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ) ≤
          Real.sqrt (t ^ (1 / 3 : ℝ)) * (Real.log (t ^ (1 / 3 : ℝ))) ^ 2 / (8 * Real.pi) :=
        (sub_le_sub_right (Chebyshev.theta_le_psi _) _).trans hsch
      have hsu : Real.sqrt (t ^ (1 / 3 : ℝ)) = t ^ (1 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]
        norm_num
      have hlu : Real.log (t ^ (1 / 3 : ℝ)) = Real.log t / 3 := by
        rw [Real.log_rpow ht0]
        ring
      rw [hsu, hlu] at hθle
      have hmul := mul_le_mul_of_nonneg_right hθle (g_nonneg ht1)
      have hrw : (t ^ (1 / 6 : ℝ) * (Real.log t / 3) ^ 2 / (8 * Real.pi)) * g t =
          (1 / (72 * Real.pi)) * ((Real.log t + 1) / t ^ (11 / 6 : ℝ)) := by
        unfold g
        have hp : t ^ (1 / 6 : ℝ) / t ^ (2 : ℕ) = (t ^ (11 / 6 : ℝ))⁻¹ := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht0, ← Real.rpow_neg ht0.le]
          congr 1
          norm_num
        calc (t ^ (1 / 6 : ℝ) * (Real.log t / 3) ^ 2 / (8 * Real.pi)) *
              ((Real.log t + 1) / (t ^ (2 : ℕ) * Real.log t ^ (2 : ℕ)))
            = (1 / (72 * Real.pi)) * ((Real.log t + 1) * (t ^ (1 / 6 : ℝ) / t ^ (2 : ℕ))) := by
              field_simp [ht0.ne', hLt.ne', Real.pi_ne_zero]
              ring
          _ = (1 / (72 * Real.pi)) * ((Real.log t + 1) / t ^ (11 / 6 : ℝ)) := by
              rw [hp]
              ring
      rw [hrw] at hmul
      refine hmul.trans ?_
      have hpi_inv : 1 / (72 * Real.pi) ≤ 1 / (72 * 3.14 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [hpi314])
      exact mul_le_mul_of_nonneg_right hpi_inv (by positivity)
    rw [intervalIntegral.integral_const_mul] at hle_int
    have hJ := integral_log_add_one_div_rpow hx2 hxb
    calc (∫ t in x..b, (Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ)) * g t)
        ≤ (1 / (72 * 3.14 : ℝ)) * ((6 / 5 : ℝ) * (Real.log x + 11 / 5) / x ^ (5 / 6 : ℝ)) :=
          hle_int.trans (mul_le_mul_of_nonneg_left hJ (by norm_num))
      _ = ((Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ))) /
            (Real.sqrt x * Real.log x) := by
          have hp : x ^ (5 / 6 : ℝ) = Real.sqrt x * x ^ (1 / 3 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
            congr 1
            norm_num
          rw [hp]
          have hq0 : 0 < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx0 _
          field_simp [hsx.ne', hLx.ne', hq0.ne']
          ring
  have hend_err : -(Chebyshev.theta (x ^ (1 / 3 : ℝ)) - x ^ (1 / 3 : ℝ)) * w x ≤
      (((Real.log x) ^ 2 / (72 * 3.14) + 1.39) / x ^ (1 / 3 : ℝ) +
        (2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ)) / (Real.sqrt x * Real.log x) := by
    set u : ℝ := x ^ (1 / 3 : ℝ)
    have hu73 : (73.2 : ℝ) ≤ u :=
      rpow_lb (by positivity) hxlo (by norm_num) (by norm_num) (by norm_num)
    have hu2 : 2 ≤ u := (by norm_num : (2 : ℝ) ≤ 73.2).trans hu73
    have hsch := (abs_le.mp (schoenfeld_psi_all hu73)).1
    have hsub := (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hu2).2
    have hsu : Real.sqrt u = x ^ (1 / 6 : ℝ) := by
      dsimp [u]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      norm_num
    have hu13 : u ^ (1 / 3 : ℝ) = x ^ (1 / 9 : ℝ) := by
      dsimp [u]
      rw [← Real.rpow_mul hx0.le]
      norm_num
    have hlu : Real.log u = Real.log x / 3 := by
      dsimp [u]
      rw [Real.log_rpow hx0]
      ring
    have h1 : u - Chebyshev.psi u ≤ x ^ (1 / 6 : ℝ) * (Real.log x) ^ 2 / (72 * 3.14 : ℝ) := by
      have h0 : u - Chebyshev.psi u ≤ Real.sqrt u * (Real.log u) ^ 2 / (8 * Real.pi) := by
        linarith only [hsch]
      rw [hsu, hlu] at h0
      refine h0.trans ?_
      rw [show x ^ (1 / 6 : ℝ) * (Real.log x / 3) ^ 2 / (8 * Real.pi) =
          x ^ (1 / 6 : ℝ) * (Real.log x) ^ 2 / (72 * Real.pi) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi314])
    have h2 : Chebyshev.psi u - Chebyshev.theta u ≤
        1.39 * x ^ (1 / 6 : ℝ) + (2 / 3 : ℝ) * x ^ (1 / 9 : ℝ) * Real.log x := by
      rw [hsu, hu13, hlu] at hsub
      have hlog4 := mul_le_mul_of_nonneg_right log_four_le (Real.rpow_nonneg hx0.le (1 / 6 : ℝ))
      linarith only [hsub, hlog4]
    have htot : -(Chebyshev.theta u - u) ≤
        ((Real.log x) ^ 2 / (72 * 3.14 : ℝ) + 1.39) * x ^ (1 / 6 : ℝ) +
          (2 / 3 : ℝ) * Real.log x * x ^ (1 / 9 : ℝ) := by
      have hrearr :
          ((Real.log x) ^ 2 / (72 * 3.14 : ℝ) + 1.39) * x ^ (1 / 6 : ℝ) +
            (2 / 3 : ℝ) * Real.log x * x ^ (1 / 9 : ℝ) =
          x ^ (1 / 6 : ℝ) * (Real.log x) ^ 2 / (72 * 3.14 : ℝ) +
            (1.39 * x ^ (1 / 6 : ℝ) + (2 / 3 : ℝ) * x ^ (1 / 9 : ℝ) * Real.log x) := by ring
      linarith only [h1, h2, hrearr]
    have hmul := mul_le_mul_of_nonneg_right htot (show 0 ≤ w x by unfold w; positivity)
    refine hmul.trans_eq ?_
    unfold w
    have hp1 : Real.sqrt x * x ^ (1 / 6 : ℝ) * x ^ (1 / 3 : ℝ) = x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      norm_num
    have hp2 : Real.sqrt x * x ^ (1 / 9 : ℝ) * x ^ (7 / 18 : ℝ) = x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
      norm_num
    have hq1 : 0 < x ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hq2 : 0 < x ^ (7 / 18 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hterm1 : (((Real.log x) ^ 2 / (72 * 3.14 : ℝ) + 1.39) * x ^ (1 / 6 : ℝ)) *
        (1 / (x * Real.log x)) =
        (((Real.log x) ^ 2 / (72 * 3.14 : ℝ) + 1.39) / x ^ (1 / 3 : ℝ)) /
          (Real.sqrt x * Real.log x) := by
      field_simp [hx0.ne', hLx.ne', hsx.ne', hq1.ne']
      nlinarith only [hp1]
    have hterm2 : ((2 / 3 : ℝ) * Real.log x * x ^ (1 / 9 : ℝ)) * (1 / (x * Real.log x)) =
        ((2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ)) / (Real.sqrt x * Real.log x) := by
      field_simp [hx0.ne', hLx.ne', hsx.ne', hq2.ne']
      nlinarith only [hp2]
    rw [add_mul, hterm1, hterm2, ← add_div]
  have halg : -Chebyshev.theta (x ^ (1 / 3 : ℝ)) * w x +
      ((∫ t in x..b, t ^ (1 / 3 : ℝ) * g t) +
        ∫ t in x..b, (Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ)) * g t) =
      (-x ^ (1 / 3 : ℝ) * w x + ∫ t in x..b, t ^ (1 / 3 : ℝ) * g t) +
        (-(Chebyshev.theta (x ^ (1 / 3 : ℝ)) - x ^ (1 / 3 : ℝ)) * w x) +
        ∫ t in x..b, (Chebyshev.theta (t ^ (1 / 3 : ℝ)) - t ^ (1 / 3 : ℝ)) * g t := by ring
  rw [hsplit, halg]
  have hsum_eq :
      ((1 / 2 : ℝ) / x ^ (1 / 6 : ℝ)) / (Real.sqrt x * Real.log x) +
        (((Real.log x) ^ 2 / (72 * 3.14) + 1.39) / x ^ (1 / 3 : ℝ) +
          (2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ)) / (Real.sqrt x * Real.log x) +
        ((Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ))) /
          (Real.sqrt x * Real.log x) =
      ((1 / 2 : ℝ) / x ^ (1 / 6 : ℝ) +
        (Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ)) +
        ((Real.log x) ^ 2 / (72 * 3.14) + 1.39) / x ^ (1 / 3 : ℝ) +
        (2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ)) /
        (Real.sqrt x * Real.log x) := by ring
  linarith only [hsmooth, hint_err, hend_err, hsum_eq]

private lemma oddTail_part_bound {x b : ℝ} (hxlo : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hxb : x ≤ b) :
    -oddTail 5 x * w x + ∫ t in x..b, oddTail 5 t * g t ≤
      (1.39 * (5 / 4 : ℝ) / x ^ (3 / 10 : ℝ) +
        1.39 * (7 / 6 : ℝ) / x ^ (5 / 14 : ℝ) +
        1.39 * (9 / 8 : ℝ) / x ^ (7 / 18 : ℝ) +
        1.39 * (11 / 10 : ℝ) / x ^ (9 / 22 : ℝ) +
        (1 + 1 / Real.log x) * (13 / 12 : ℝ) * Real.log x / x ^ (11 / 26 : ℝ)) /
        (Real.sqrt x * Real.log x) := by
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hx1 : 1 < x := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hx2 : 2 ≤ x := by linarith [show (2 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hend_le : -oddTail 5 x * w x ≤ 0 := by
    have h1 : 0 ≤ oddTail 5 x := oddTail_nonneg 5 x
    have h2 : 0 ≤ w x := by unfold w; positivity
    nlinarith only [mul_nonneg h1 h2]
  have hIodd : IntervalIntegrable (fun t => oddTail 5 t * g t) volume x b := by
    have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
      integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono h) hx2 hxb
    have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
      integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.theta_mono h) hx2 hxb
    have hIψs : IntervalIntegrable (fun t => Chebyshev.psi (Real.sqrt t) * g t) volume x b :=
      integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono (Real.sqrt_le_sqrt h)) hx2 hxb
    have hIθc : IntervalIntegrable (fun t => Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t) volume x b :=
      integrable_mono_mul_g
        (fun _ ha _ _ h => Chebyshev.theta_mono (Real.rpow_le_rpow ha h (by norm_num))) hx2 hxb
    refine (((hIψ.sub hIθ).sub hIψs).sub hIθc).congr ?_
    intro t ht
    rw [Set.uIoc_of_le hxb] at ht
    have ht8 : 8 ≤ t := by linarith [ht.1, show (8 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
    have hsp := psi_sub_theta_split ht8
    change ((Chebyshev.psi t * g t - Chebyshev.theta t * g t) -
      Chebyshev.psi (Real.sqrt t) * g t) - Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t =
      oddTail 5 t * g t
    linear_combination congrArg (· * g t) hsp
  have hI_rp : ∀ r : ℝ, IntervalIntegrable (fun t : ℝ => t ^ r * g t) volume x b := by
    intro r
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxb]
    refine ContinuousOn.mul ?_ (GoldbachMertensSum.g_continuousOn hx2)
    intro t ht
    exact (Real.continuousAt_rpow_const t r (Or.inl (hx0.trans_le ht.1).ne')).continuousWithinAt
  have hI_log : IntervalIntegrable (fun t : ℝ => (t ^ (1 / 13 : ℝ) * Real.log t) * g t) volume x b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxb]
    refine ContinuousOn.mul ?_ (GoldbachMertensSum.g_continuousOn hx2)
    intro t ht
    exact ((Real.continuousAt_rpow_const t (1 / 13 : ℝ) (Or.inl (hx0.trans_le ht.1).ne')).mul
      (Real.continuousAt_log (hx0.trans_le ht.1).ne')).continuousWithinAt
  let dom : ℝ → ℝ := fun t =>
    1.39 * (t ^ (1 / 5 : ℝ) * g t) + 1.39 * (t ^ (1 / 7 : ℝ) * g t) +
      1.39 * (t ^ (1 / 9 : ℝ) * g t) + 1.39 * (t ^ (1 / 11 : ℝ) * g t) +
      (t ^ (1 / 13 : ℝ) * Real.log t) * g t
  have hIdom : IntervalIntegrable dom volume x b :=
    (((((hI_rp (1 / 5)).const_mul 1.39).add ((hI_rp (1 / 7)).const_mul 1.39)).add
      ((hI_rp (1 / 9)).const_mul 1.39)).add ((hI_rp (1 / 11)).const_mul 1.39)).add hI_log
  have hmono : (∫ t in x..b, oddTail 5 t * g t) ≤ ∫ t in x..b, dom t := by
    apply intervalIntegral.integral_mono_on hxb hIodd hIdom
    intro t ht
    have ht2 : 2 ≤ t := hx2.trans ht.1
    have ht0 : 0 < t := by linarith
    have hpt := oddTail_5_le ht2
    have hsum_nn : 0 ≤ t ^ (1 / 5 : ℝ) + t ^ (1 / 7 : ℝ) + t ^ (1 / 9 : ℝ) + t ^ (1 / 11 : ℝ) := by
      positivity
    have hpt' : oddTail 5 t ≤
        1.39 * (t ^ (1 / 5 : ℝ) + t ^ (1 / 7 : ℝ) + t ^ (1 / 9 : ℝ) + t ^ (1 / 11 : ℝ)) +
          t ^ (1 / 13 : ℝ) * Real.log t := by
      have hlog4 := mul_le_mul_of_nonneg_right log_four_le hsum_nn
      linarith only [hpt, hlog4]
    have hmul := mul_le_mul_of_nonneg_right hpt' (g_nonneg (hx1.trans_le ht.1))
    refine hmul.trans_eq ?_
    dsimp only [dom]
    ring
  have hsplit_dom : (∫ t in x..b, dom t) =
      1.39 * (∫ t in x..b, t ^ (1 / 5 : ℝ) * g t) +
        1.39 * (∫ t in x..b, t ^ (1 / 7 : ℝ) * g t) +
        1.39 * (∫ t in x..b, t ^ (1 / 9 : ℝ) * g t) +
        1.39 * (∫ t in x..b, t ^ (1 / 11 : ℝ) * g t) +
        (∫ t in x..b, (t ^ (1 / 13 : ℝ) * Real.log t) * g t) := by
    dsimp only [dom]
    rw [intervalIntegral.integral_add
          (((((hI_rp (1 / 5)).const_mul 1.39).add ((hI_rp (1 / 7)).const_mul 1.39)).add
            ((hI_rp (1 / 9)).const_mul 1.39)).add ((hI_rp (1 / 11)).const_mul 1.39)) hI_log,
        intervalIntegral.integral_add
          ((((hI_rp (1 / 5)).const_mul 1.39).add ((hI_rp (1 / 7)).const_mul 1.39)).add
            ((hI_rp (1 / 9)).const_mul 1.39)) ((hI_rp (1 / 11)).const_mul 1.39),
        intervalIntegral.integral_add
          (((hI_rp (1 / 5)).const_mul 1.39).add ((hI_rp (1 / 7)).const_mul 1.39))
          ((hI_rp (1 / 9)).const_mul 1.39),
        intervalIntegral.integral_add
          ((hI_rp (1 / 5)).const_mul 1.39) ((hI_rp (1 / 7)).const_mul 1.39),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hterm_rp : ∀ (r s : ℝ), 0 < r → r < 1 → s = 1 / 2 - r →
      (∫ t in x..b, t ^ r * g t) ≤ ((1 / (1 - r)) / x ^ s) / (Real.sqrt x * Real.log x) := by
    intro r s hr0 hr1 hs
    refine (integral_rpow_mul_g hx2 hxb hr0 hr1).trans_eq ?_
    have hp : x ^ (1 - r) = Real.sqrt x * x ^ s := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
      congr 1
      linarith only [hs]
    rw [hp]
    have hq0 : 0 < x ^ s := Real.rpow_pos_of_pos hx0 _
    field_simp [hsx.ne', hLx.ne', hq0.ne']
  have h5 := hterm_rp (1 / 5) (3 / 10) (by norm_num) (by norm_num) (by norm_num)
  have h7 := hterm_rp (1 / 7) (5 / 14) (by norm_num) (by norm_num) (by norm_num)
  have h9 := hterm_rp (1 / 9) (7 / 18) (by norm_num) (by norm_num) (by norm_num)
  have h11 := hterm_rp (1 / 11) (9 / 22) (by norm_num) (by norm_num) (by norm_num)
  have h13 : (∫ t in x..b, (t ^ (1 / 13 : ℝ) * Real.log t) * g t) ≤
      ((1 + 1 / Real.log x) * (13 / 12 : ℝ) * Real.log x / x ^ (11 / 26 : ℝ)) /
        (Real.sqrt x * Real.log x) := by
    refine (integral_rpow_mul_log_mul_g hx2 hxb (r := 1 / 13) (by norm_num)).trans_eq ?_
    have hp : x ^ (1 - (1 / 13 : ℝ)) = Real.sqrt x * x ^ (11 / 26 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
      congr 1
      norm_num
    rw [hp]
    have hq0 : 0 < x ^ (11 / 26 : ℝ) := Real.rpow_pos_of_pos hx0 _
    field_simp [hsx.ne', hLx.ne', hq0.ne']
    ring
  rw [hsplit_dom] at hmono
  have h5' : 1.39 * (∫ t in x..b, t ^ (1 / 5 : ℝ) * g t) ≤
      (1.39 * (5 / 4 : ℝ) / x ^ (3 / 10 : ℝ)) / (Real.sqrt x * Real.log x) := by
    calc 1.39 * (∫ t in x..b, t ^ (1 / 5 : ℝ) * g t)
        ≤ 1.39 * (((1 / (1 - (1 / 5 : ℝ))) / x ^ (3 / 10 : ℝ)) / (Real.sqrt x * Real.log x)) :=
          mul_le_mul_of_nonneg_left h5 (by norm_num)
      _ = _ := by ring
  have h7' : 1.39 * (∫ t in x..b, t ^ (1 / 7 : ℝ) * g t) ≤
      (1.39 * (7 / 6 : ℝ) / x ^ (5 / 14 : ℝ)) / (Real.sqrt x * Real.log x) := by
    calc 1.39 * (∫ t in x..b, t ^ (1 / 7 : ℝ) * g t)
        ≤ 1.39 * (((1 / (1 - (1 / 7 : ℝ))) / x ^ (5 / 14 : ℝ)) / (Real.sqrt x * Real.log x)) :=
          mul_le_mul_of_nonneg_left h7 (by norm_num)
      _ = _ := by ring
  have h9' : 1.39 * (∫ t in x..b, t ^ (1 / 9 : ℝ) * g t) ≤
      (1.39 * (9 / 8 : ℝ) / x ^ (7 / 18 : ℝ)) / (Real.sqrt x * Real.log x) := by
    calc 1.39 * (∫ t in x..b, t ^ (1 / 9 : ℝ) * g t)
        ≤ 1.39 * (((1 / (1 - (1 / 9 : ℝ))) / x ^ (7 / 18 : ℝ)) / (Real.sqrt x * Real.log x)) :=
          mul_le_mul_of_nonneg_left h9 (by norm_num)
      _ = _ := by ring
  have h11' : 1.39 * (∫ t in x..b, t ^ (1 / 11 : ℝ) * g t) ≤
      (1.39 * (11 / 10 : ℝ) / x ^ (9 / 22 : ℝ)) / (Real.sqrt x * Real.log x) := by
    calc 1.39 * (∫ t in x..b, t ^ (1 / 11 : ℝ) * g t)
        ≤ 1.39 * (((1 / (1 - (1 / 11 : ℝ))) / x ^ (9 / 22 : ℝ)) / (Real.sqrt x * Real.log x)) :=
          mul_le_mul_of_nonneg_left h11 (by norm_num)
      _ = _ := by ring
  have hsum_eq :
      (1.39 * (5 / 4 : ℝ) / x ^ (3 / 10 : ℝ)) / (Real.sqrt x * Real.log x) +
        (1.39 * (7 / 6 : ℝ) / x ^ (5 / 14 : ℝ)) / (Real.sqrt x * Real.log x) +
        (1.39 * (9 / 8 : ℝ) / x ^ (7 / 18 : ℝ)) / (Real.sqrt x * Real.log x) +
        (1.39 * (11 / 10 : ℝ) / x ^ (9 / 22 : ℝ)) / (Real.sqrt x * Real.log x) +
        ((1 + 1 / Real.log x) * (13 / 12 : ℝ) * Real.log x / x ^ (11 / 26 : ℝ)) /
          (Real.sqrt x * Real.log x) =
      (1.39 * (5 / 4 : ℝ) / x ^ (3 / 10 : ℝ) +
        1.39 * (7 / 6 : ℝ) / x ^ (5 / 14 : ℝ) +
        1.39 * (9 / 8 : ℝ) / x ^ (7 / 18 : ℝ) +
        1.39 * (11 / 10 : ℝ) / x ^ (9 / 22 : ℝ) +
        (1 + 1 / Real.log x) * (13 / 12 : ℝ) * Real.log x / x ^ (11 / 26 : ℝ)) /
        (Real.sqrt x * Real.log x) := by ring
  linarith only [hend_le, hmono, h5', h7', h9', h11', h13, hsum_eq]

-- ============================================================
-- 5. Numerical closure of the combined coefficient <= 2
-- ============================================================

private noncomputable def totalCoeff (x : ℝ) : ℝ :=
  0.94 +
    (1 - 2 / Real.log x + 8 / (Real.log x) ^ 2 - 48 / (Real.log x) ^ 3 +
      384 / (Real.log x) ^ 4) +
    ((0.94 + 0.94 * (4 / 3 : ℝ)) / x ^ (1 / 4 : ℝ) + 0.0001) +
    ((1 / 2 : ℝ) / x ^ (1 / 6 : ℝ) +
      (Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ)) +
      ((Real.log x) ^ 2 / (72 * 3.14) + 1.39) / x ^ (1 / 3 : ℝ) +
      (2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ)) +
    (1.39 * (5 / 4 : ℝ) / x ^ (3 / 10 : ℝ) +
      1.39 * (7 / 6 : ℝ) / x ^ (5 / 14 : ℝ) +
      1.39 * (9 / 8 : ℝ) / x ^ (7 / 18 : ℝ) +
      1.39 * (11 / 10 : ℝ) / x ^ (9 / 22 : ℝ) +
      (1 + 1 / Real.log x) * (13 / 12 : ℝ) * Real.log x / x ^ (11 / 26 : ℝ)) +
    ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 2.01 / Real.sqrt x)

private lemma totalCoeff_le_two_of_box {x Llo Lhi q2 q3 q4 q6 q5 q7 q9 q11 q13 : ℝ}
    (hLlo : 0 < Llo) (hL1 : Llo ≤ Real.log x) (hL2 : Real.log x ≤ Lhi)
    (hq2p : 0 < q2) (hq2 : q2 ≤ Real.sqrt x)
    (hq3p : 0 < q3) (hq3 : q3 ≤ x ^ (1 / 3 : ℝ))
    (hq4p : 0 < q4) (hq4 : q4 ≤ x ^ (1 / 4 : ℝ))
    (hq6p : 0 < q6) (hq6 : q6 ≤ x ^ (1 / 6 : ℝ))
    (hq5p : 0 < q5) (hq5 : q5 ≤ x ^ (3 / 10 : ℝ))
    (hq7p : 0 < q7) (hq7 : q7 ≤ x ^ (5 / 14 : ℝ))
    (hq9p : 0 < q9) (hq9 : q9 ≤ x ^ (7 / 18 : ℝ))
    (hq11p : 0 < q11) (hq11 : q11 ≤ x ^ (9 / 22 : ℝ))
    (hq13p : 0 < q13) (hq13 : q13 ≤ x ^ (11 / 26 : ℝ))
    (hnum :
      0.94 +
        (1 - 2 / Lhi + 8 / Llo ^ 2 - 48 / Lhi ^ 3 + 384 / Llo ^ 4) +
        ((0.94 + 0.94 * (4 / 3 : ℝ)) / q4 + 0.0001) +
        ((1 / 2 : ℝ) / q6 +
          (Lhi * (Lhi + 11 / 5)) / (60 * 3.14 * q3) +
          (Lhi ^ 2 / (72 * 3.14) + 1.39) / q3 +
          (2 / 3 : ℝ) * Lhi / q9) +
        (1.39 * (5 / 4 : ℝ) / q5 +
          1.39 * (7 / 6 : ℝ) / q7 +
          1.39 * (9 / 8 : ℝ) / q9 +
          1.39 * (11 / 10 : ℝ) / q11 +
          (1 + 1 / Llo) * (13 / 12 : ℝ) * Lhi / q13) +
        ((1 / 20 : ℝ) * (1 + 1 / Llo) + 2.01 / q2) ≤ 2) :
    totalCoeff x ≤ 2 := by
  have hLx : 0 < Real.log x := hLlo.trans_le hL1
  have hLhi : 0 < Lhi := hLx.trans_le hL2
  have hb_L1 : 2 / Lhi ≤ 2 / Real.log x := div_le_div_of_nonneg_left (by norm_num) hLx hL2
  have hb_L2 : 8 / (Real.log x) ^ 2 ≤ 8 / Llo ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hLlo.le hL1 2)
  have hb_L3 : 48 / Lhi ^ 3 ≤ 48 / (Real.log x) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hLx.le hL2 3)
  have hb_L4 : 384 / (Real.log x) ^ 4 ≤ 384 / Llo ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hLlo.le hL1 4)
  have hb_invL : 1 / Real.log x ≤ 1 / Llo := one_div_le_one_div_of_le hLlo hL1
  have hb_q4 : (0.94 + 0.94 * (4 / 3 : ℝ)) / x ^ (1 / 4 : ℝ) ≤ (0.94 + 0.94 * (4 / 3 : ℝ)) / q4 :=
    div_le_div_of_nonneg_left (by norm_num) hq4p hq4
  have hb_q6 : (1 / 2 : ℝ) / x ^ (1 / 6 : ℝ) ≤ (1 / 2 : ℝ) / q6 :=
    div_le_div_of_nonneg_left (by norm_num) hq6p hq6
  have hb_q3a : (Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ)) ≤
      (Lhi * (Lhi + 11 / 5)) / (60 * 3.14 * q3) :=
    div_le_div₀ (by positivity)
      (mul_le_mul hL2 (by linarith only [hL2]) (by positivity) hLhi.le)
      (by positivity) (mul_le_mul_of_nonneg_left hq3 (by norm_num))
  have hb_q3b : ((Real.log x) ^ 2 / (72 * 3.14) + 1.39) / x ^ (1 / 3 : ℝ) ≤
      (Lhi ^ 2 / (72 * 3.14) + 1.39) / q3 := by
    refine div_le_div₀ (by positivity) ?_ hq3p hq3
    gcongr
  have hb_q9a : (2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ) ≤ (2 / 3 : ℝ) * Lhi / q9 :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hL2 (by norm_num)) hq9p hq9
  have hb_q5 : 1.39 * (5 / 4 : ℝ) / x ^ (3 / 10 : ℝ) ≤ 1.39 * (5 / 4 : ℝ) / q5 :=
    div_le_div_of_nonneg_left (by norm_num) hq5p hq5
  have hb_q7 : 1.39 * (7 / 6 : ℝ) / x ^ (5 / 14 : ℝ) ≤ 1.39 * (7 / 6 : ℝ) / q7 :=
    div_le_div_of_nonneg_left (by norm_num) hq7p hq7
  have hb_q9b : 1.39 * (9 / 8 : ℝ) / x ^ (7 / 18 : ℝ) ≤ 1.39 * (9 / 8 : ℝ) / q9 :=
    div_le_div_of_nonneg_left (by norm_num) hq9p hq9
  have hb_q11 : 1.39 * (11 / 10 : ℝ) / x ^ (9 / 22 : ℝ) ≤ 1.39 * (11 / 10 : ℝ) / q11 :=
    div_le_div_of_nonneg_left (by norm_num) hq11p hq11
  have hb_q13 : (1 + 1 / Real.log x) * (13 / 12 : ℝ) * Real.log x / x ^ (11 / 26 : ℝ) ≤
      (1 + 1 / Llo) * (13 / 12 : ℝ) * Lhi / q13 := by
    refine div_le_div₀ (by positivity) ?_ hq13p hq13
    have h1 : (1 + 1 / Real.log x) * (13 / 12 : ℝ) ≤ (1 + 1 / Llo) * (13 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hb_invL]) (by norm_num)
    exact mul_le_mul h1 hL2 hLx.le (by positivity)
  have hb_q2 : 2.01 / Real.sqrt x ≤ 2.01 / q2 :=
    div_le_div_of_nonneg_left (by norm_num) hq2p hq2
  unfold totalCoeff
  linarith only [hb_L1, hb_L2, hb_L3, hb_L4, hb_invL, hb_q4, hb_q6, hb_q3a, hb_q3b,
    hb_q9a, hb_q5, hb_q7, hb_q9b, hb_q11, hb_q13, hb_q2, hnum]

private lemma totalCoeff_le_two {x : ℝ} (hlo : (10 : ℝ) ^ (8 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (10 : ℕ)) : totalCoeff x ≤ 2 := by
  by_cases hx28 : x ≤ (2 : ℝ) ^ (28 : ℕ)
  · obtain ⟨hL1, hL2⟩ := log_bounds_low hlo hx28
    have h0 : (0 : ℝ) ≤ (10 : ℝ) ^ (8 : ℕ) := by positivity
    refine totalCoeff_le_two_of_box (Llo := 18.42) (Lhi := 19.41)
      (q2 := 10000) (q3 := 464) (q4 := 100) (q6 := 21.5)
      (q5 := 251) (q7 := 719) (q9 := 1291) (q11 := 1873) (q13 := 2424)
      (by norm_num) hL1 hL2
      (by norm_num) ((Real.le_sqrt (by norm_num) (h0.trans hlo)).mpr (by linarith [show (10000 : ℝ) ^ 2 = 10 ^ (8 : ℕ) by norm_num]))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)
  · have hlo28 : (2 : ℝ) ^ (28 : ℕ) ≤ x := le_of_not_ge hx28
    obtain ⟨hL1, hL2⟩ := log_bounds_high hlo28 hhi
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (28 : ℕ) := by positivity
    refine totalCoeff_le_two_of_box (Llo := 19.40) (Lhi := 23.03)
      (q2 := 16384) (q3 := 645) (q4 := 128) (q6 := 25.3)
      (q5 := 337) (q7 := 1024) (q9 := 1896) (q11 := 2806) (q13 := 3681)
      (by norm_num) hL1 hL2
      (by norm_num) ((Real.le_sqrt (by norm_num) (h0.trans hlo28)).mpr (by linarith [show (16384 : ℝ) ^ 2 = (2 : ℝ) ^ (28 : ℕ) by norm_num]))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (rpow_lb h0 hlo28 (by norm_num) (by norm_num) (by norm_num))
      (by norm_num)

-- ============================================================
-- 6. Abel identity, b -> infinity limit, and main assembly
-- ============================================================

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
  have hb73 : (73.2 : ℝ) ≤ b := (by norm_num : (73.2 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hb
  have hLb : 0 < Real.log b := Real.log_pos hb1
  have hLb1 : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb0).mpr
    (Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 10 ^ (8 : ℕ)).trans hb))
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hsch := schoenfeld_psi_all hb73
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

private lemma mertens_E2p_upper {x : ℝ} (hlo : (10 : ℝ) ^ (8 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (10 : ℕ)) :
    Mertens.E₂p x ≤ 2 / (Real.sqrt x * Real.log x) := by
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hx1 : 1 < x := by linarith [show (1 : ℝ) < 10 ^ (8 : ℕ) by norm_num]
  have hx2 : 2 ≤ x := by linarith [show (2 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have htend : Tendsto (fun b : ℝ =>
      Mertens.E₂p b - (Chebyshev.theta b - b) * w b +
        (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) +
        2 / (Real.sqrt x * Real.log x)) atTop (𝓝 (2 / (Real.sqrt x * Real.log x))) := by
    have hE : Tendsto Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
    have h0 := ((hE.sub tendsto_theta_boundary).add tendsto_zero_tail_b).add
      (tendsto_const_nhds (x := 2 / (Real.sqrt x * Real.log x)))
    simpa using h0
  apply ge_of_tendsto htend
  filter_upwards [eventually_ge_atTop ((10 : ℝ) ^ (16 : ℕ))] with b hb
  have hxb : x ≤ b := hhi.trans ((by norm_num : (10 : ℝ) ^ (10 : ℕ) ≤ 10 ^ (16 : ℕ)).trans hb)
  have hA := abel_error hx2 hxb
  have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono h) hx2 hxb
  have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.theta_mono h) hx2 hxb
  have hIt : IntervalIntegrable (fun t => t * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => h) hx2 hxb
  have hIψs : IntervalIntegrable (fun t => Chebyshev.psi (Real.sqrt t) * g t) volume x b :=
    integrable_mono_mul_g (fun _ _ _ _ h => Chebyshev.psi_mono (Real.sqrt_le_sqrt h)) hx2 hxb
  have hIθc : IntervalIntegrable (fun t => Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t) volume x b :=
    integrable_mono_mul_g
      (fun _ ha _ _ h => Chebyshev.theta_mono (Real.rpow_le_rpow ha h (by norm_num))) hx2 hxb
  have hIodd : IntervalIntegrable (fun t => oddTail 5 t * g t) volume x b := by
    refine (((hIψ.sub hIθ).sub hIψs).sub hIθc).congr ?_
    intro t ht
    rw [Set.uIoc_of_le hxb] at ht
    have ht8 : 8 ≤ t := by linarith [ht.1, show (8 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
    have hsp := psi_sub_theta_split ht8
    change ((Chebyshev.psi t * g t - Chebyshev.theta t * g t) -
      Chebyshev.psi (Real.sqrt t) * g t) - Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t =
      oddTail 5 t * g t
    linear_combination congrArg (· * g t) hsp
  have hdecomp : -(∫ t in x..b, (Chebyshev.theta t - t) * g t) =
      -(∫ t in x..b, (Chebyshev.psi t - t) * g t) +
        (∫ t in x..b, Chebyshev.psi (Real.sqrt t) * g t) +
        (∫ t in x..b, Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t) +
        (∫ t in x..b, oddTail 5 t * g t) := by
    have h1 : (∫ t in x..b, (Chebyshev.psi t - t) * g t) -
        (∫ t in x..b, (Chebyshev.theta t - t) * g t) =
        ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
      have hL1 : IntervalIntegrable (fun t => (Chebyshev.psi t - t) * g t) volume x b := by
        simpa [sub_mul] using hIψ.sub hIt
      have hL2 : IntervalIntegrable (fun t => (Chebyshev.theta t - t) * g t) volume x b := by
        simpa [sub_mul] using hIθ.sub hIt
      rw [← intervalIntegral.integral_sub hL1 hL2]
      refine intervalIntegral.integral_congr fun t _ => by ring
    have h2 : (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t) =
        (∫ t in x..b, Chebyshev.psi (Real.sqrt t) * g t) +
          (∫ t in x..b, Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t) +
          (∫ t in x..b, oddTail 5 t * g t) := by
      rw [← intervalIntegral.integral_add hIψs hIθc,
        ← intervalIntegral.integral_add (hIψs.add hIθc) hIodd]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hxb] at ht
      have ht8 : 8 ≤ t := by linarith [ht.1, show (8 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num]
      rw [psi_sub_theta_split ht8]
      ring
    linarith only [h1, h2]
  have hsp_x := psi_sub_theta_split (t := x) (by linarith [show (8 : ℝ) ≤ 10 ^ (8 : ℕ) by norm_num])
  have hEndPsi : (Chebyshev.psi x - x) * w x ≤ 0.94 / (Real.sqrt x * Real.log x) := by
    have hp := (abs_le.mp (Conjectures.Cuts.Taska94d632967570e9e5d4aeac8 x hlo hhi).1).2
    have hmul := mul_le_mul_of_nonneg_right hp (show 0 ≤ w x by unfold w; positivity)
    refine hmul.trans_eq ?_
    unfold w
    field_simp [hx0.ne', hLx.ne', hsx.ne']
    nlinarith only [Real.sq_sqrt hx0.le]
  have hP2 := psi_tail_integral_bound hlo hxb
  have hP3A := psi_sqrt_part_bound hlo hhi hb
  have hP3B := theta_cbrt_part_bound hlo hxb
  have hP3C := oddTail_part_bound hlo hxb
  have hCoeff : totalCoeff x / (Real.sqrt x * Real.log x) ≤ 2 / (Real.sqrt x * Real.log x) :=
    div_le_div_of_nonneg_right (totalCoeff_le_two hlo hhi) (by positivity)
  have hE_eq : Mertens.E₂p x =
      Mertens.E₂p b - (Chebyshev.theta b - b) * w b +
        (Chebyshev.psi x - x) * w x +
        (-∫ t in x..b, (Chebyshev.psi t - t) * g t) +
        (-Chebyshev.psi (Real.sqrt x) * w x + ∫ t in x..b, Chebyshev.psi (Real.sqrt t) * g t) +
        (-Chebyshev.theta (x ^ (1 / 3 : ℝ)) * w x +
          ∫ t in x..b, Chebyshev.theta (t ^ (1 / 3 : ℝ)) * g t) +
        (-oddTail 5 x * w x + ∫ t in x..b, oddTail 5 t * g t) := by
    have hθx : (Chebyshev.theta x - x) * w x =
        (Chebyshev.psi x - x) * w x - Chebyshev.psi (Real.sqrt x) * w x -
          Chebyshev.theta (x ^ (1 / 3 : ℝ)) * w x - oddTail 5 x * w x := by
      linear_combination -congrArg (· * w x) hsp_x
    linarith only [hA, hdecomp, hθx]
  have htotal_eq :
      0.94 / (Real.sqrt x * Real.log x) +
        ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 2.01 / Real.sqrt x) /
          (Real.sqrt x * Real.log x) +
        ((1 - 2 / Real.log x + 8 / (Real.log x) ^ 2 - 48 / (Real.log x) ^ 3 +
            384 / (Real.log x) ^ 4) +
          (0.94 + 0.94 * (4 / 3 : ℝ)) / x ^ (1 / 4 : ℝ) + 0.0001) /
          (Real.sqrt x * Real.log x) +
        ((1 / 2 : ℝ) / x ^ (1 / 6 : ℝ) +
          (Real.log x * (Real.log x + 11 / 5)) / (60 * 3.14 * x ^ (1 / 3 : ℝ)) +
          ((Real.log x) ^ 2 / (72 * 3.14) + 1.39) / x ^ (1 / 3 : ℝ) +
          (2 / 3 : ℝ) * Real.log x / x ^ (7 / 18 : ℝ)) /
          (Real.sqrt x * Real.log x) +
        (1.39 * (5 / 4 : ℝ) / x ^ (3 / 10 : ℝ) +
          1.39 * (7 / 6 : ℝ) / x ^ (5 / 14 : ℝ) +
          1.39 * (9 / 8 : ℝ) / x ^ (7 / 18 : ℝ) +
          1.39 * (11 / 10 : ℝ) / x ^ (9 / 22 : ℝ) +
          (1 + 1 / Real.log x) * (13 / 12 : ℝ) * Real.log x / x ^ (11 / 26 : ℝ)) /
          (Real.sqrt x * Real.log x) =
      totalCoeff x / (Real.sqrt x * Real.log x) := by
    unfold totalCoeff
    ring
  linarith only [hE_eq, hEndPsi, hP2, hP3A, hP3B, hP3C, htotal_eq, hCoeff]

end Goldbach8333

theorem Conjectures.Cuts.Task8333e72e15ed08862b760de1 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → x2 ≤ (10 : ℝ) ^ (10 : ℕ) → ∑ x6 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2) := by
  dsimp only
  intro x2 hlo _ hhi
  have hx0 : 0 < x2 := by linarith [show (0 : ℝ) < 10 ^ (8 : ℕ) by positivity]
  have hstrict := (MertensLowerTransfer.strict_endpoints x2 hx0).1
  have hE := Goldbach8333.mertens_E2p_upper hlo.le hhi
  change MertensLowerTransfer.primeSum x2 - Real.log (Real.log x2) - Mertens.M ≤ _ at hE
  rw [← MertensLowerTransfer.constant_eq] at hE
  unfold MertensLowerTransfer.mertensConstant at hE
  unfold MertensLowerTransfer.strictSum at hstrict
  linarith only [hstrict, hE]

