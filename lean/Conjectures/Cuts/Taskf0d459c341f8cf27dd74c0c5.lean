import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Cuts.Task0591a6f08ab0a403450af054
import Conjectures.Cuts.Task6f12aa5e951b69594961b022
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task8333e72e15ed08862b760de1
import Conjectures.Cuts.Task7297637066adea8289a754b2
import Conjectures.Cuts.Task2c7def84245df769f4865821

namespace AxlerPartA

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

private lemma log_le_log_mul_rpow {x₀ x L₀ m : ℝ}
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hm : 0 < m)
    (hL₀ : Real.log x₀ ≤ L₀) (hmL : m ≤ L₀) :
    Real.log x ≤ L₀ * (x / x₀) ^ (1 / m) := by
  have hq : 1 ≤ x / x₀ := (one_le_div hx₀).mpr hx
  have hq0 : 0 < x / x₀ := lt_of_lt_of_le zero_lt_one hq
  set z : ℝ := (x / x₀) ^ (1 / m)
  have hz1 : 1 ≤ z := Real.one_le_rpow hq (by positivity)
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  have hlogz : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz0
  have hlog_eq : Real.log (x / x₀) = m * Real.log z := by
    dsimp only [z]
    rw [Real.log_rpow hq0]
    field_simp [hm.ne']
  have hsplit : Real.log x = Real.log x₀ + Real.log (x / x₀) := by
    rw [Real.log_div (lt_of_lt_of_le hx₀ hx).ne' hx₀.ne']
    ring
  rw [hsplit, hlog_eq]
  nlinarith only [hL₀, hmL, hz1, hlogz, hm]

private lemma log_pow_le_sqrt_mul {x₀ x L₀ : ℝ} {k : ℕ}
    (hx₀ : 1 ≤ x₀) (hx : x₀ ≤ x) (hk : 0 < k)
    (hL₀ : Real.log x₀ ≤ L₀) (hmL : (2 * k : ℝ) ≤ L₀) :
    (Real.log x) ^ k ≤ (L₀ ^ k / Real.sqrt x₀) * Real.sqrt x := by
  have hx₀p : 0 < x₀ := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le hx₀p hx
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := log_le_log_mul_rpow hx₀p hx (m := 2 * (k : ℝ)) (by positivity) hL₀ hmL
  have hLnn : 0 ≤ Real.log x := Real.log_nonneg (hx₀.trans hx)
  have hpow := pow_le_pow_left₀ hLnn h1 k
  rw [mul_pow, ← Real.rpow_natCast ((x / x₀) ^ (1 / (2 * (k : ℝ)))) k,
    ← Real.rpow_mul (div_nonneg hx0.le hx₀p.le)] at hpow
  have hexp : 1 / (2 * (k : ℝ)) * (k : ℝ) = 1 / 2 := by
    field_simp [hk0.ne']
  rw [hexp, ← Real.sqrt_eq_rpow, Real.sqrt_div hx0.le] at hpow
  exact hpow.trans_eq (by ring)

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

private lemma psi_bound_094 {x : ℝ} (hlo : (10 : ℝ) ^ (6 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (11 : ℕ)) :
    |Chebyshev.psi x - x| ≤ 0.94 * Real.sqrt x := by
  by_cases h10 : x ≤ (10 : ℝ) ^ (10 : ℕ)
  · exact Conjectures.Cuts.Task0591a6f08ab0a403450af054 x hlo h10
  · exact Conjectures.Cuts.Task6f12aa5e951b69594961b022 x hhi (le_of_not_ge h10)
      (hhi.trans (by norm_num))

private lemma log_46909074_lo {x : ℝ} (hx : (46909074 : ℝ) ≤ x) :
    (17.5 : ℝ) ≤ Real.log x := by
  have h1 : (4 * 10 ^ (7 : ℕ) : ℝ) ≤ x := by linarith
  have h2 : Real.log ((4 : ℝ) * (10 : ℝ) ^ (7 : ℕ)) ≤ Real.log x :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h2
  norm_num only [Nat.cast_ofNat] at h2
  linarith only [h2, Real.log_two_gt_d9, log_ten_bounds.1]

private lemma log_46909074_le : Real.log (46909074 : ℝ) ≤ 17.73 := by
  have h1 : Real.log (46909074 : ℝ) ≤ Real.log ((5 : ℝ) * (10 : ℝ) ^ (7 : ℕ)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
  norm_num only [Nat.cast_ofNat] at h1
  linarith only [h1, Real.log_five_lt_d9, log_ten_bounds.2]

-- ============================================================
-- 2. Two-sided Laplace tail bound on ∫_x^b (ψ(t) - t) g(t) dt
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

private lemma psi_tail_integral_abs_bound {x b : ℝ} (hx : (46909074 : ℝ) ≤ x) (hxb : x ≤ b) :
    |∫ t in x..b, (Chebyshev.psi t - t) * g t| ≤
      0.06 / (Real.sqrt x * Real.log x) +
        (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) := by
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) < x := by linarith
  have hb1 : (1 : ℝ) < b := lt_of_lt_of_le hx1 hxb
  have hx0 : 0 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hLb : 0 < Real.log b := Real.log_pos hb1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hid := congrArg Complex.re
    (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.main_identity hx3 hxb)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] at hid
  have hker_eq : (∫ t in x..b, (Chebyshev.psi t - t) * tker t) =
      ∫ t in x..b, (Chebyshev.psi t - t) * g t := rfl
  rw [hker_eq] at hid
  let Ax : ℝ := (1 / Real.sqrt x) * (1 / Real.log x + 1 / (Real.log x) ^ 2)
  let Ab : ℝ := (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2)
  have hAxnn : 0 ≤ Ax := by dsimp [Ax]; positivity
  have hAbnn : 0 ≤ Ab := by dsimp [Ab]; positivity
  let e : {ρ : ℂ // riemannXi ρ = 0} ≃ K :=
    XiZetaOrder.zeroEquiv riemannXi
      (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
      SchoenfeldRH.riemannXi_zero_re_mem
  have htsum_abs : |(∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re| ≤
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
  have hE_abs : |(Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf b * (tker b : ℂ) -
      Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf x * (tker x : ℂ) -
      ∫ t in x..b, Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf t *
        (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker' t : ℂ)).re| ≤ 2 * tker x := by
    exact (Complex.abs_re_le_norm _).trans
      (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.norm_E_le hx3 hxb)
  have hgb_le_gx : gker b ≤ gker x := by
    unfold gker
    have h1 : x * Real.log x ≤ b * Real.log b :=
      mul_le_mul hxb (Real.log_le_log hx0 hxb) hLx.le (by linarith)
    exact one_div_le_one_div_of_le (by positivity) h1
  have hlog_abs : |Real.log (2 * Real.pi) * (gker x - gker b)| ≤ 2 * gker x := by
    rw [abs_of_nonneg (mul_nonneg log_two_pi_nonneg (sub_nonneg.mpr hgb_le_gx))]
    calc Real.log (2 * Real.pi) * (gker x - gker b)
        ≤ Real.log (2 * Real.pi) * gker x :=
          mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ gker b by unfold gker; positivity])
            log_two_pi_nonneg
      _ ≤ 2 * gker x := mul_le_mul_of_nonneg_right log_two_pi_le_two (by unfold gker; positivity)
  have hLx_lo : (17.5 : ℝ) ≤ Real.log x := log_46909074_lo hx
  have hsx_lo : (6849 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    linarith
  have hgx_eq : gker x = (1 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
    unfold gker
    field_simp [hx0.ne', hLx.ne', hsx.ne']
    nlinarith only [Real.sq_sqrt hx0.le]
  have hker_le : 2 * tker x ≤ (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by
    dsimp only [tker]
    unfold Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker
    have h1 : 2 * (Real.log x + 1) ≤ 4 * Real.log x := by linarith
    have h2 : (4 : ℝ) ≤ 0.01 * x := by linarith
    have htarget : (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) = 0.01 / (x * Real.log x) := by
      field_simp [hx0.ne', hLx.ne', hsx.ne']
      nlinarith only [Real.sq_sqrt hx0.le]
    rw [htarget,
      show 2 * ((Real.log x + 1) / (x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ))) =
        (2 * (Real.log x + 1)) / (x ^ (2 : ℕ) * Real.log x ^ (2 : ℕ)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 2 * (Real.log x + 1) * (x * Real.log x) ≤ 4 * x * Real.log x ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hx0.le hLx.le)
      linarith
    have h4 : 4 * x * Real.log x ^ 2 ≤ 0.01 * (x ^ 2 * Real.log x ^ 2) := by
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hx0.le (sq_nonneg (Real.log x)))
      linarith
    linarith
  have hAx_le : (1 / 20 : ℝ) * Ax + 2 * gker x + 2 * tker x ≤
      0.06 / (Real.sqrt x * Real.log x) := by
    have hAx_eq : (1 / 20 : ℝ) * Ax =
        ((1 / 20 : ℝ) * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) := by
      dsimp [Ax]
      field_simp [hsx.ne', hLx.ne']
    have h1 : (1 / 20 : ℝ) * (1 + 1 / Real.log x) + 2.01 / Real.sqrt x ≤ 0.06 := by
      have hinvL : 1 / Real.log x ≤ 1 / 17.5 := one_div_le_one_div_of_le (by norm_num) hLx_lo
      have hinvS : 2.01 / Real.sqrt x ≤ 2.01 / 6849 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_lo
      linarith
    rw [hAx_eq, hgx_eq]
    calc ((1 / 20 : ℝ) * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) +
          2 * ((1 / Real.sqrt x) / (Real.sqrt x * Real.log x)) + 2 * tker x
        ≤ ((1 / 20 : ℝ) * (1 + 1 / Real.log x)) / (Real.sqrt x * Real.log x) +
          2 * ((1 / Real.sqrt x) / (Real.sqrt x * Real.log x)) +
          (0.01 / Real.sqrt x) / (Real.sqrt x * Real.log x) := by linarith
      _ = ((1 / 20 : ℝ) * (1 + 1 / Real.log x) + 2.01 / Real.sqrt x) /
            (Real.sqrt x * Real.log x) := by ring
      _ ≤ 0.06 / (Real.sqrt x * Real.log x) := div_le_div_of_nonneg_right h1 (by positivity)
  have htri : |∫ t in x..b, (Chebyshev.psi t - t) * g t| ≤
      |(∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re| +
        |Real.log (2 * Real.pi) * (gker x - gker b)| +
        |(Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf b * (tker b : ℂ) -
          Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf x * (tker x : ℂ) -
          ∫ t in x..b, Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf t *
            (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker' t : ℂ)).re| := by
    rw [← abs_neg, hid]
    calc |((∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re +
          Real.log (2 * Real.pi) * (gker x - gker b)) +
          (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf b * (tker b : ℂ) -
            Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf x * (tker x : ℂ) -
            ∫ t in x..b, Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.Tf t *
              (Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae_aux.ker' t : ℂ)).re|
        ≤ |(∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re +
            Real.log (2 * Real.pi) * (gker x - gker b)| + _ := abs_add_le _ _
      _ ≤ _ := by
        have hab := abs_add_le (∑' z : K, m z * (x1 x (z : ℂ) - x1 b (z : ℂ))).re (Real.log (2 * Real.pi) * (gker x - gker b))
        linarith only [hab]
  linarith only [htri, htsum_abs, hlog_abs, hE_abs, hAx_le]

end LaplaceTail

-- ============================================================
-- 3. Clean bounds on psi(t) - theta(t) for t >= 46909074, 10^10, 10^11
-- ============================================================

private lemma psi_sub_theta_lower {t : ℝ} (ht : (46909074 : ℝ) ≤ t) :
    0.85 * Real.sqrt t ≤ Chebyshev.psi t - Chebyshev.theta t := by
  have ht0 : 0 < t := by linarith
  have ht2 : 2 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLt : (17.5 : ℝ) ≤ Real.log t := log_46909074_lo ht
  have hN2 : 2 ≤ ⌊Real.log t / Real.log 2⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    have : (2 : ℝ) * Real.log 2 ≤ Real.log t := by linarith only [hLt, Real.log_two_lt_d9]
    exact (le_div_iff₀ hlog2).mpr (by simpa using this)
  have hdiff : Chebyshev.psi t - Chebyshev.theta t =
      ∑ n ∈ Finset.Icc 2 ⌊Real.log t / Real.log 2⌋₊, Chebyshev.theta (t ^ ((1 : ℝ) / n)) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta ht2]; ring
  have hge_theta : Chebyshev.theta (Real.sqrt t) ≤ Chebyshev.psi t - Chebyshev.theta t := by
    rw [hdiff, Real.sqrt_eq_rpow]
    have hmem : (2 : ℕ) ∈ Finset.Icc 2 ⌊Real.log t / Real.log 2⌋₊ :=
      Finset.mem_Icc.mpr ⟨le_rfl, hN2⟩
    have hterm := Finset.single_le_sum (f := fun n : ℕ => Chebyshev.theta (t ^ ((1 : ℝ) / n)))
      (fun n _ => Chebyshev.theta_nonneg _) hmem
    simpa only [Nat.cast_ofNat] using hterm
  set y : ℝ := Real.sqrt t
  have hy_lo : (6849 : ℝ) ≤ y := by
    dsimp only [y]
    rw [Real.le_sqrt (by norm_num) ht0.le]
    linarith
  have hy0 : 0 < y := by linarith
  have hy2 : 2 ≤ y := by linarith
  have hy73 : (73.2 : ℝ) ≤ y := by linarith
  have hsy_lo : (82.75 : ℝ) ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by norm_num) hy0.le]
    linarith
  have hlog6849 : Real.log (6849 : ℝ) ≤ 9.02 := by
    have h1 : Real.log (6849 : ℝ) ≤ Real.log ((2 : ℝ) ^ (13 : ℕ)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    norm_num only [Nat.cast_ofNat] at h1
    linarith only [h1, Real.log_two_lt_d9]
  have hsch := (abs_le.mp (schoenfeld_psi_all hy73)).1
  have hlog_sq : (Real.log y) ^ 2 ≤ (9.02 ^ 2 / Real.sqrt 6849) * Real.sqrt y :=
    log_pow_le_sqrt_mul (by norm_num) hy_lo (by norm_num) hlog6849 (by norm_num)
  have hs6849 : (82.75 : ℝ) ≤ Real.sqrt 6849 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsch_err : Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) ≤ 0.04 * y := by
    have h1 : Real.sqrt y * (Real.log y) ^ 2 ≤ (9.02 ^ 2 / 82.75) * y := by
      calc Real.sqrt y * (Real.log y) ^ 2
          ≤ Real.sqrt y * ((9.02 ^ 2 / Real.sqrt 6849) * Real.sqrt y) :=
            mul_le_mul_of_nonneg_left hlog_sq (Real.sqrt_nonneg y)
        _ = (9.02 ^ 2 / Real.sqrt 6849) * (Real.sqrt y * Real.sqrt y) := by ring
        _ = (9.02 ^ 2 / Real.sqrt 6849) * y := by rw [Real.mul_self_sqrt hy0.le]
        _ ≤ (9.02 ^ 2 / 82.75) * y := by
            gcongr
    have hpi : (25.13 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_d4]
    calc Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi)
        ≤ ((9.02 ^ 2 / 82.75) * y) / 25.13 :=
          div_le_div₀ (by positivity) h1 (by norm_num) hpi
      _ = (9.02 ^ 2 / 82.75 / 25.13) * y := by ring
      _ ≤ 0.04 * y := by nlinarith only [hy0]
  have hsub := (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound hy2).2
  have hterm1 : Real.log 4 * Real.sqrt y ≤ 0.02 * y := by
    have h1 : Real.sqrt y ≤ y / 82.75 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith only [hsy_lo, Real.sq_sqrt hy0.le]
    calc Real.log 4 * Real.sqrt y
        ≤ 1.39 * (y / 82.75) := mul_le_mul log_four_le h1 (Real.sqrt_nonneg y) (by norm_num)
      _ = (1.39 / 82.75) * y := by ring
      _ ≤ 0.02 * y := by nlinarith only [hy0]
  have hterm2 : 2 * y ^ (1 / 3 : ℝ) * Real.log y ≤ 0.06 * y := by
    have hly := log_le_log_mul_rpow (x₀ := 6849) (by norm_num) hy_lo (m := 3 / 2)
      (by norm_num) hlog6849 (by norm_num)
    have h1 : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
    rw [h1, Real.div_rpow hy0.le (by norm_num)] at hly
    have h6849 : (360 : ℝ) ≤ (6849 : ℝ) ^ (2 / 3 : ℝ) :=
      rpow_lb (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    have hpow : y ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ) = y := by
      rw [← Real.rpow_add hy0]; norm_num
    have h2 : 2 * y ^ (1 / 3 : ℝ) * Real.log y ≤ 2 * (9.02 / 360) * y := by
      calc 2 * y ^ (1 / 3 : ℝ) * Real.log y
          ≤ 2 * y ^ (1 / 3 : ℝ) * (9.02 * (y ^ (2 / 3 : ℝ) / (6849 : ℝ) ^ (2 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left hly (by positivity)
        _ = 2 * (9.02 / (6849 : ℝ) ^ (2 / 3 : ℝ)) * (y ^ (1 / 3 : ℝ) * y ^ (2 / 3 : ℝ)) := by ring
        _ = 2 * (9.02 / (6849 : ℝ) ^ (2 / 3 : ℝ)) * y := by rw [hpow]
        _ ≤ 2 * (9.02 / 360) * y := by gcongr
    linarith only [h2, hy0]
  linarith only [hge_theta, hsch, hsch_err, hsub, hterm1, hterm2, hy0]

private lemma psi_sub_theta_upper_gen {t T₀ L₀ y₀ Ly₀ sy₀ s4 s6 c1 c2 c3 : ℝ}
    (hT₀ : (46909074 : ℝ) ≤ T₀) (ht : T₀ ≤ t)
    (hL₀ : Real.log T₀ ≤ L₀) (hL₀4 : 4 ≤ L₀)
    (hy₀ : 1 ≤ y₀) (hy₀_le : y₀ ≤ Real.sqrt T₀)
    (hLy₀ : Real.log y₀ ≤ Ly₀) (hLy₀4 : 4 ≤ Ly₀)
    (hsy₀ : 0 < sy₀) (hsy₀_le : sy₀ ≤ Real.sqrt y₀)
    (hs4 : 0 < s4) (hs4_le : s4 ≤ T₀ ^ (1 / 4 : ℝ))
    (hs6 : 0 < s6) (hs6_le : s6 ≤ T₀ ^ (1 / 6 : ℝ))
    (hc1 : Ly₀ ^ 2 / sy₀ / 25.13 ≤ c1)
    (hc2 : 1.39 / s6 ≤ c2)
    (hc3 : 2 * L₀ / s4 ≤ c3) :
    Chebyshev.psi t - Chebyshev.theta t ≤ (1 + c1 + c2 + c3) * Real.sqrt t := by
  have ht0 : 0 < t := by linarith
  have hT₀0 : 0 < T₀ := by linarith
  have ht2 : 2 ≤ t := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  set N : ℕ := ⌊Real.log t / Real.log 2⌋₊
  have hLt : (17.5 : ℝ) ≤ Real.log t := log_46909074_lo (hT₀.trans ht)
  have hN3 : 3 ≤ N := by
    rw [Nat.le_floor_iff (by positivity)]
    have : (3 : ℝ) * Real.log 2 ≤ Real.log t := by linarith only [hLt, Real.log_two_lt_d9]
    exact (le_div_iff₀ hlog2).mpr (by simpa using this)
  have hdiff : Chebyshev.psi t - Chebyshev.theta t =
      ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / n)) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta ht2]; ring
  have hsplit : (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / n))) =
      Chebyshev.theta (Real.sqrt t) + Chebyshev.theta (t ^ (1 / 3 : ℝ)) +
        ∑ n ∈ Finset.Icc 4 N, Chebyshev.theta (t ^ ((1 : ℝ) / n)) := by
    let f : ℕ → ℝ := fun n => Chebyshev.theta (t ^ ((1 : ℝ) / n))
    have h2 : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h3 : Finset.Icc 3 N = insert 3 (Finset.Icc 4 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn2 : (2 : ℕ) ∉ Finset.Icc 3 N := by simp
    have hn3 : (3 : ℕ) ∉ Finset.Icc 4 N := by simp
    change ∑ n ∈ Finset.Icc 2 N, f n = _
    rw [h2, Finset.sum_insert hn2, h3, Finset.sum_insert hn3]
    dsimp only [f]
    rw [Real.sqrt_eq_rpow]
    norm_num
    ring
  -- Part 1: theta(sqrt t) <= psi(sqrt t) <= (1 + c1) * sqrt t
  set y : ℝ := Real.sqrt t
  have hy_ge : y₀ ≤ y := hy₀_le.trans (Real.sqrt_le_sqrt ht)
  have hy0 : 0 < y := by linarith
  have hy73 : (73.2 : ℝ) ≤ y := by
    have : (6849 : ℝ) ≤ y := by
      dsimp only [y]; rw [Real.le_sqrt (by norm_num) ht0.le]; linarith
    linarith
  have hpart1 : Chebyshev.theta y ≤ (1 + c1) * y := by
    have h1 : Chebyshev.theta y ≤ Chebyshev.psi y := Chebyshev.theta_le_psi y
    have h2 := (abs_le.mp (schoenfeld_psi_all hy73)).2
    have hlog_sq : (Real.log y) ^ 2 ≤ (Ly₀ ^ 2 / Real.sqrt y₀) * Real.sqrt y :=
      log_pow_le_sqrt_mul hy₀ hy_ge (by norm_num) hLy₀ (by norm_num; linarith)
    have hpi : (25.13 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_d4]
    have herr : Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi) ≤ c1 * y := by
      have ha : Real.sqrt y * (Real.log y) ^ 2 ≤ (Ly₀ ^ 2 / sy₀) * y := by
        calc Real.sqrt y * (Real.log y) ^ 2
            ≤ Real.sqrt y * ((Ly₀ ^ 2 / Real.sqrt y₀) * Real.sqrt y) :=
              mul_le_mul_of_nonneg_left hlog_sq (Real.sqrt_nonneg y)
          _ = (Ly₀ ^ 2 / Real.sqrt y₀) * (Real.sqrt y * Real.sqrt y) := by ring
          _ = (Ly₀ ^ 2 / Real.sqrt y₀) * y := by rw [Real.mul_self_sqrt hy0.le]
          _ ≤ (Ly₀ ^ 2 / sy₀) * y := by gcongr
      calc Real.sqrt y * (Real.log y) ^ 2 / (8 * Real.pi)
          ≤ ((Ly₀ ^ 2 / sy₀) * y) / 25.13 := div_le_div₀ (by positivity) ha (by norm_num) hpi
        _ = (Ly₀ ^ 2 / sy₀ / 25.13) * y := by ring
        _ ≤ c1 * y := mul_le_mul_of_nonneg_right hc1 hy0.le
    linarith only [h1, h2, herr]
  -- Part 2: theta(t^(1/3)) <= c2 * sqrt t
  have hpart2 : Chebyshev.theta (t ^ (1 / 3 : ℝ)) ≤ c2 * y := by
    have h1 := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le (1 / 3 : ℝ))
    have ht6 : s6 ≤ t ^ (1 / 6 : ℝ) := hs6_le.trans (Real.rpow_le_rpow hT₀0.le ht (by norm_num))
    have hprod : t ^ (1 / 3 : ℝ) * t ^ (1 / 6 : ℝ) = y := by
      dsimp only [y]; rw [← Real.rpow_add ht0, Real.sqrt_eq_rpow]; norm_num
    have h2 : t ^ (1 / 3 : ℝ) ≤ y / s6 := by
      rw [le_div_iff₀ hs6]
      calc t ^ (1 / 3 : ℝ) * s6 ≤ t ^ (1 / 3 : ℝ) * t ^ (1 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_left ht6 (Real.rpow_nonneg ht0.le _)
        _ = y := hprod
    calc Chebyshev.theta (t ^ (1 / 3 : ℝ))
        ≤ Real.log 4 * t ^ (1 / 3 : ℝ) := h1
      _ ≤ 1.39 * (y / s6) := mul_le_mul log_four_le h2 (Real.rpow_nonneg ht0.le _) (by norm_num)
      _ = (1.39 / s6) * y := by ring
      _ ≤ c2 * y := mul_le_mul_of_nonneg_right hc2 hy0.le
  -- Part 3: sum_{n=4}^N theta(t^(1/n)) <= c3 * sqrt t
  have hpart3 : (∑ n ∈ Finset.Icc 4 N, Chebyshev.theta (t ^ ((1 : ℝ) / n))) ≤ c3 * y := by
    have hterm : ∀ n ∈ Finset.Icc 4 N, Chebyshev.theta (t ^ ((1 : ℝ) / n)) ≤
        Real.log 4 * t ^ (1 / 4 : ℝ) := by
      intro n hn
      have hn4 : (4 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
      have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hexp : (1 : ℝ) / (n : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn4r
      calc Chebyshev.theta (t ^ ((1 : ℝ) / n))
          ≤ Real.log 4 * t ^ ((1 : ℝ) / n) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le _)
        _ ≤ Real.log 4 * t ^ (1 / 4 : ℝ) := by
            have h1t : (1 : ℝ) ≤ t := by linarith
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1t hexp)
              (Real.log_nonneg (by norm_num))
    have hNle : (N : ℝ) ≤ Real.log t / Real.log 2 := Nat.floor_le (by positivity)
    have hcard : ((Finset.Icc 4 N).card : ℝ) ≤ Real.log t / Real.log 2 := by
      rw [Nat.card_Icc]
      have : ((N + 1 - 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N + 1 - 4 ≤ N)
      linarith
    have hsum : (∑ n ∈ Finset.Icc 4 N, Chebyshev.theta (t ^ ((1 : ℝ) / n))) ≤
        2 * t ^ (1 / 4 : ℝ) * Real.log t := by
      calc (∑ n ∈ Finset.Icc 4 N, Chebyshev.theta (t ^ ((1 : ℝ) / n)))
          ≤ ∑ _n ∈ Finset.Icc 4 N, Real.log 4 * t ^ (1 / 4 : ℝ) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 4 N).card : ℝ) * (Real.log 4 * t ^ (1 / 4 : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.log t / Real.log 2) * (Real.log 4 * t ^ (1 / 4 : ℝ)) := by
            gcongr
        _ = 2 * t ^ (1 / 4 : ℝ) * Real.log t := by
            rw [hlog4]; field_simp [hlog2.ne']
    have hlogt := log_le_log_mul_rpow hT₀0 ht (m := 4) (by norm_num) hL₀ hL₀4
    rw [Real.div_rpow ht0.le hT₀0.le] at hlogt
    have hq : t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) = y := by
      dsimp only [y]; rw [← Real.rpow_add ht0, Real.sqrt_eq_rpow]; norm_num
    calc (∑ n ∈ Finset.Icc 4 N, Chebyshev.theta (t ^ ((1 : ℝ) / n)))
        ≤ 2 * t ^ (1 / 4 : ℝ) * Real.log t := hsum
      _ ≤ 2 * t ^ (1 / 4 : ℝ) * (L₀ * (t ^ (1 / 4 : ℝ) / T₀ ^ (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hlogt (by positivity)
      _ = (2 * L₀ / T₀ ^ (1 / 4 : ℝ)) * (t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ)) := by ring
      _ = (2 * L₀ / T₀ ^ (1 / 4 : ℝ)) * y := by rw [hq]
      _ ≤ (2 * L₀ / s4) * y := by gcongr
      _ ≤ c3 * y := mul_le_mul_of_nonneg_right hc3 hy0.le
  rw [hdiff, hsplit]
  linarith only [hpart1, hpart2, hpart3]

private lemma psi_sub_theta_upper_46M {t : ℝ} (ht : (46909074 : ℝ) ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t ≤ 1.55 * Real.sqrt t := by
  have h1 := psi_sub_theta_upper_gen (T₀ := 46909074) (L₀ := 17.73) (y₀ := 6849) (Ly₀ := 9.02)
    (sy₀ := 82.75) (s4 := 82.75) (s6 := 18.9) (c1 := 0.04) (c2 := 0.08) (c3 := 0.43)
    le_rfl ht log_46909074_le (by norm_num) (by norm_num)
    (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    (by
      have h : Real.log (6849 : ℝ) ≤ Real.log ((2 : ℝ) ^ (13 : ℕ)) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h; norm_num only [Nat.cast_ofNat] at h
      linarith only [h, Real.log_two_lt_d9])
    (by norm_num) (by norm_num)
    (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    (by norm_num) (rpow_lb (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (rpow_lb (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)
  have hst := Real.sqrt_nonneg t
  nlinarith only [h1, hst]

private lemma psi_sub_theta_upper_1e10 {t : ℝ} (ht : (10 : ℝ) ^ (10 : ℕ) ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t ≤ 1.21 * Real.sqrt t := by
  have h1 := psi_sub_theta_upper_gen (T₀ := (10 : ℝ) ^ (10 : ℕ)) (L₀ := 23.03)
    (y₀ := (10 : ℝ) ^ (5 : ℕ)) (Ly₀ := 11.52) (sy₀ := 316.2) (s4 := 316) (s6 := 46)
    (c1 := 0.02) (c2 := 0.031) (c3 := 0.15)
    (by norm_num) ht
    (by rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith only [log_ten_bounds.2])
    (by norm_num) (by norm_num)
    (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    (by rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith only [log_ten_bounds.2])
    (by norm_num) (by norm_num)
    (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    (by norm_num) (rpow_lb (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (rpow_lb (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)
  have hst := Real.sqrt_nonneg t
  nlinarith only [h1, hst]

private lemma psi_sub_theta_upper_1e11 {t : ℝ} (ht : (10 : ℝ) ^ (11 : ℕ) ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t ≤ 1.13 * Real.sqrt t := by
  have h1 := psi_sub_theta_upper_gen (T₀ := (10 : ℝ) ^ (11 : ℕ)) (L₀ := 25.33)
    (y₀ := 316227) (Ly₀ := 12.68) (sy₀ := 562.3) (s4 := 562) (s6 := 68)
    (c1 := 0.015) (c2 := 0.021) (c3 := 0.092)
    (by norm_num) ht
    (by rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith only [log_ten_bounds.2])
    (by norm_num) (by norm_num)
    (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    (by
      have h' : Real.log (316227 : ℝ) ≤ Real.log ((2 : ℝ) ^ (5 : ℕ) * (10 : ℝ) ^ (4 : ℕ)) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h'
      norm_num only [Nat.cast_ofNat] at h'
      linarith only [h', Real.log_two_lt_d9, log_ten_bounds.2])
    (by norm_num) (by norm_num)
    (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    (by norm_num) (rpow_lb (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (rpow_lb (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)
  have hst := Real.sqrt_nonneg t
  nlinarith only [h1, hst]

-- ============================================================
-- 4. FTC bounds on ∫_x^b sqrt(t) * g(t) dt and Abel error
-- ============================================================

private lemma hasDerivAt_F {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => -(2 / (Real.sqrt u * Real.log u)))
      ((Real.log t + 2) / (t * Real.sqrt t * (Real.log t) ^ 2)) t := by
  have ht0 : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos ht
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hd1 : HasDerivAt (fun u : ℝ => Real.sqrt u) (1 / (2 * Real.sqrt t)) t :=
    Real.hasDerivAt_sqrt ht0.ne'
  have hd2 : HasDerivAt (fun u : ℝ => Real.log u) (t⁻¹) t := Real.hasDerivAt_log ht0.ne'
  have hd3 := hd1.mul hd2
  have hne : Real.sqrt t * Real.log t ≠ 0 := mul_ne_zero hs.ne' hL.ne'
  have hd4 := ((hasDerivAt_const t (2 : ℝ)).div hd3 hne).neg
  convert hd4 using 1
  simp only [Pi.mul_apply]
  field_simp [ht0.ne', hL.ne', hs.ne']
  rw [Real.sq_sqrt ht0.le]
  ring

private lemma integral_sqrt_g_bounds {x b : ℝ} (hx : (46909074 : ℝ) ≤ x) (hxb : x ≤ b) :
    (17 / 9 : ℝ) * (1 / (Real.sqrt x * Real.log x) - 1 / (Real.sqrt b * Real.log b)) ≤
        (∫ t in x..b, Real.sqrt t * g t) ∧
      (∫ t in x..b, Real.sqrt t * g t) ≤
        2 / (Real.sqrt x * Real.log x) - 2 / (Real.sqrt b * Real.log b) := by
  have hx2 : 2 ≤ x := by linarith
  have hFcont : ContinuousOn
      (fun t : ℝ => (Real.log t + 2) / (t * Real.sqrt t * (Real.log t) ^ 2)) (Set.Icc x b) := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    have hL : 0 < Real.log t := Real.log_pos ht1
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    exact (((Real.continuousAt_log ht0.ne').add continuousAt_const).div
      ((continuousAt_id.mul (Real.continuous_sqrt.continuousAt)).mul
        ((Real.continuousAt_log ht0.ne').pow 2))
      (mul_ne_zero (mul_ne_zero ht0.ne' hs.ne') (pow_ne_zero 2 hL.ne'))).continuousWithinAt
  have hFint : IntervalIntegrable
      (fun t : ℝ => (Real.log t + 2) / (t * Real.sqrt t * (Real.log t) ^ 2)) volume x b :=
    hFcont.intervalIntegrable_of_Icc hxb
  have hFval : (∫ t in x..b, (Real.log t + 2) / (t * Real.sqrt t * (Real.log t) ^ 2)) =
      2 / (Real.sqrt x * Real.log x) - 2 / (Real.sqrt b * Real.log b) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => -(2 / (Real.sqrt u * Real.log u)))
      (fun t ht => by
        rw [Set.uIcc_of_le hxb] at ht
        exact hasDerivAt_F (by linarith [ht.1])) hFint
    linarith only [h]
  have hGint : IntervalIntegrable (fun t : ℝ => Real.sqrt t * g t) volume x b :=
    (Real.continuous_sqrt.continuousOn.mul (GoldbachMertensSum.g_continuousOn hx2)).intervalIntegrable_of_Icc hxb
  have hpt : ∀ t ∈ Set.Icc x b,
      (17 / 18 : ℝ) * ((Real.log t + 2) / (t * Real.sqrt t * (Real.log t) ^ 2)) ≤
        Real.sqrt t * g t ∧
      Real.sqrt t * g t ≤ (Real.log t + 2) / (t * Real.sqrt t * (Real.log t) ^ 2) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hLt : (17.5 : ℝ) ≤ Real.log t := log_46909074_lo (hx.trans ht.1)
    have hL : 0 < Real.log t := by linarith
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have heq : Real.sqrt t * g t =
        (Real.log t + 1) / (t * Real.sqrt t * (Real.log t) ^ 2) := by
      unfold g
      field_simp [ht0.ne', hL.ne', hs.ne']
      nlinarith only [Real.sq_sqrt ht0.le]
    rw [heq]
    constructor
    · rw [show (17 / 18 : ℝ) * ((Real.log t + 2) / (t * Real.sqrt t * (Real.log t) ^ 2)) =
          ((17 / 18 : ℝ) * (Real.log t + 2)) / (t * Real.sqrt t * (Real.log t) ^ 2) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  constructor
  · have h1 := intervalIntegral.integral_mono_on hxb (hFint.const_mul (17 / 18 : ℝ)) hGint
      (fun t ht => (hpt t ht).1)
    rw [intervalIntegral.integral_const_mul, hFval] at h1
    have heq : (17 / 18 : ℝ) * (2 / (Real.sqrt x * Real.log x) - 2 / (Real.sqrt b * Real.log b)) =
        (17 / 9 : ℝ) * (1 / (Real.sqrt x * Real.log x) - 1 / (Real.sqrt b * Real.log b)) := by ring
    linarith only [h1, heq]
  · have h2 := intervalIntegral.integral_mono_on hxb hGint hFint (fun t ht => (hpt t ht).2)
    rwa [hFval] at h2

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

private lemma tendsto_inv_sqrt_log :
    Tendsto (fun b : ℝ => 1 / (Real.sqrt b * Real.log b)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => 1 / Real.sqrt b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun b : ℝ => 1 / Real.log b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h := h1.mul h2
  simp only [mul_zero] at h
  refine h.congr fun b => by ring

-- ============================================================
-- 5. Master analytic bounds for Axler Proposition 7
-- ============================================================

noncomputable def axlerRHS (x : ℝ) : ℝ :=
  (1 : ℝ) / ((20 : ℝ) * Real.log x ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x ^ (4 : ℕ))

/-- Lower bound for ALL x in [46909074, 10^11]. -/
lemma mertens_E2p_lower_mid {x : ℝ} (hlo : (46909074 : ℝ) ≤ x) (hhi : x ≤ (10 : ℝ) ^ (11 : ℕ)) :
    -(axlerRHS x) ≤ Mertens.E₂p x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hbd : -(0.95 / (Real.sqrt x * Real.log x)) ≤ Mertens.E₂p x := by
    have htend : Tendsto (fun b : ℝ =>
        Mertens.E₂p b - (Chebyshev.theta b - b) * w b -
          (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) -
          (0.85 * (17 / 9 : ℝ)) * (1 / (Real.sqrt b * Real.log b)) -
          0.95 / (Real.sqrt x * Real.log x)) atTop (𝓝 (-(0.95 / (Real.sqrt x * Real.log x)))) := by
      have hE : Tendsto Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
      have h0 := (((hE.sub tendsto_theta_boundary).sub tendsto_zero_tail_b).sub
        (tendsto_inv_sqrt_log.const_mul (0.85 * (17 / 9 : ℝ)))).sub
        (tendsto_const_nhds (x := 0.95 / (Real.sqrt x * Real.log x)))
      simpa using h0
    apply le_of_tendsto htend
    filter_upwards [eventually_ge_atTop ((10 : ℝ) ^ (12 : ℕ))] with b hb
    have hxb : x ≤ b := hhi.trans ((by norm_num : (10 : ℝ) ^ (11 : ℕ) ≤ 10 ^ (12 : ℕ)).trans hb)
    have hA := abel_error hx2 hxb
    have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
      Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn
        (GoldbachMertensSum.g_continuousOn (le_min hx2 (hx2.trans hxb)))
    have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
      Chebyshev.theta_mono.intervalIntegrable.mul_continuousOn
        (GoldbachMertensSum.g_continuousOn (le_min hx2 (hx2.trans hxb)))
    have hIt : IntervalIntegrable (fun t => t * g t) volume x b :=
      (continuousOn_id.mul (GoldbachMertensSum.g_continuousOn hx2)).intervalIntegrable_of_Icc hxb
    have hIsq : IntervalIntegrable (fun t => (0.85 : ℝ) * (Real.sqrt t * g t)) volume x b :=
      ((Real.continuous_sqrt.continuousOn.mul
        (GoldbachMertensSum.g_continuousOn hx2)).intervalIntegrable_of_Icc hxb).const_mul _
    have hdecomp : -(∫ t in x..b, (Chebyshev.theta t - t) * g t) =
        -(∫ t in x..b, (Chebyshev.psi t - t) * g t) +
          ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
      have hL1 : IntervalIntegrable (fun t => (Chebyshev.psi t - t) * g t) volume x b := by
        simpa [sub_mul] using hIψ.sub hIt
      have hL2 : IntervalIntegrable (fun t => (Chebyshev.theta t - t) * g t) volume x b := by
        simpa [sub_mul] using hIθ.sub hIt
      have h1 := intervalIntegral.integral_sub hL1 hL2
      have h2 : (∫ t in x..b, ((Chebyshev.psi t - t) * g t - (Chebyshev.theta t - t) * g t)) =
          ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t :=
        intervalIntegral.integral_congr fun t _ => by ring
      linarith only [h1, h2]
    have hsub_int : (0.85 * (17 / 9 : ℝ)) *
          (1 / (Real.sqrt x * Real.log x) - 1 / (Real.sqrt b * Real.log b)) ≤
        ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
      have hIsub : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * g t)
          volume x b := by simpa [sub_mul] using hIψ.sub hIθ
      have hmono := intervalIntegral.integral_mono_on hxb hIsq hIsub (fun t ht => by
        have hg : 0 ≤ g t := by
          unfold g
          have ht1 : 1 < t := by linarith [ht.1]
          have hL : 0 < Real.log t := Real.log_pos ht1
          positivity
        have hpt := psi_sub_theta_lower (hlo.trans ht.1)
        have hm := mul_le_mul_of_nonneg_right hpt hg
        linarith only [hm])
      rw [intervalIntegral.integral_const_mul] at hmono
      have hsg := (integral_sqrt_g_bounds hlo hxb).1
      have hmul := mul_le_mul_of_nonneg_left hsg (by norm_num : (0 : ℝ) ≤ 0.85)
      linarith only [hmono, hmul]
    have hpsi_x := (abs_le.mp (psi_bound_094 (by linarith) hhi)).1
    have hsub_x := psi_sub_theta_upper_46M hlo
    have htail := (abs_le.mp (psi_tail_integral_abs_bound hlo hxb)).2
    have hwx : (Chebyshev.psi x - x) * w x ≥ -(0.94 / (Real.sqrt x * Real.log x)) := by
      have hm := mul_le_mul_of_nonneg_right hpsi_x (show 0 ≤ w x by unfold w; positivity)
      have heq : (-(0.94 * Real.sqrt x)) * w x = -(0.94 / (Real.sqrt x * Real.log x)) := by
        unfold w; field_simp [hx0.ne', hLx.ne', hsx.ne']; nlinarith only [Real.sq_sqrt hx0.le]
      linarith only [hm, heq]
    have hwx2 : -((Chebyshev.psi x - Chebyshev.theta x) * w x) ≥
        -(1.55 / (Real.sqrt x * Real.log x)) := by
      have hm := mul_le_mul_of_nonneg_right hsub_x (show 0 ≤ w x by unfold w; positivity)
      have heq : (1.55 * Real.sqrt x) * w x = 1.55 / (Real.sqrt x * Real.log x) := by
        unfold w; field_simp [hx0.ne', hLx.ne', hsx.ne']; nlinarith only [Real.sq_sqrt hx0.le]
      linarith only [hm, heq]
    have hEnd : (Chebyshev.theta x - x) * w x =
        (Chebyshev.psi x - x) * w x - (Chebyshev.psi x - Chebyshev.theta x) * w x := by ring
    have h095 : -(0.94 / (Real.sqrt x * Real.log x)) - 1.55 / (Real.sqrt x * Real.log x) +
        (0.85 * (17 / 9 : ℝ)) * (1 / (Real.sqrt x * Real.log x)) -
        0.06 / (Real.sqrt x * Real.log x) ≥ -(0.95 / (Real.sqrt x * Real.log x)) := by
      have heq : -(0.94 / (Real.sqrt x * Real.log x)) - 1.55 / (Real.sqrt x * Real.log x) +
          (0.85 * (17 / 9 : ℝ)) * (1 / (Real.sqrt x * Real.log x)) -
          0.06 / (Real.sqrt x * Real.log x) =
          (-0.94 - 1.55 + 0.85 * (17 / 9 : ℝ) - 0.06) / (Real.sqrt x * Real.log x) := by ring
      rw [heq, ← neg_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hA, hdecomp, hsub_int, htail, hwx, hwx2, hEnd, h095]
  -- Compare 0.95 / (sqrt x * log x) <= 1 / (20 * log^3 x) <= axlerRHS x
  have hcmp : 0.95 / (Real.sqrt x * Real.log x) ≤ axlerRHS x := by
    have hsq := log_pow_le_sqrt_mul (x₀ := 46909074) (by norm_num) hlo (k := 2) (by norm_num)
      log_46909074_le (by norm_num)
    have hs46 : (6849 : ℝ) ≤ Real.sqrt 46909074 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h1 : (Real.log x) ^ 2 ≤ (17.73 ^ 2 / 6849) * Real.sqrt x := by
      calc (Real.log x) ^ 2 ≤ (17.73 ^ 2 / Real.sqrt 46909074) * Real.sqrt x := hsq
        _ ≤ (17.73 ^ 2 / 6849) * Real.sqrt x := by gcongr
    have h2 : 0.95 / (Real.sqrt x * Real.log x) ≤ 1 / (20 * Real.log x ^ (3 : ℕ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0.95 * (20 * (Real.log x) ^ 2) ≤ Real.sqrt x := by nlinarith only [h1, hsx]
      nlinarith only [this, hLx]
    unfold axlerRHS
    have h3 : (0 : ℝ) ≤ 3 / (16 * Real.log x ^ (4 : ℕ)) := by positivity
    linarith only [h2, h3]
  linarith only [hbd, hcmp]

/-- Upper bound for ALL x in [1.6e8, 10^10] using Task8333e72e directly! -/
lemma mertens_E2p_upper_mid1 {x : ℝ} (hlo : (160000000 : ℝ) ≤ x) (hhi : x ≤ (10 : ℝ) ^ (10 : ℕ)) :
    Mertens.E₂p x ≤ axlerRHS x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have h8333 := Conjectures.Cuts.Task8333e72e15ed08862b760de1 x (by linarith)
    (hhi.trans (by norm_num)) hhi
  -- Relate primeSum x (<= floor x) to strictSum x (< ceil x):
  -- Every p <= floor x either has p < ceil x, or p = floor x = ceil x (in which case p = x!).
  have hdiff : primeSum x ≤ strictSum x + 1 / x := by
    unfold primeSum strictSum
    have hsub : (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime ⊆
        insert ⌊x⌋₊ ((Finset.range ⌈x⌉₊).filter Nat.Prime) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert, Finset.mem_range] at hp ⊢
      by_cases hpeq : p = ⌊x⌋₊
      · exact Or.inl hpeq
      · right
        refine ⟨?_, hp.2⟩
        have hlt : p < ⌊x⌋₊ := lt_of_le_of_ne hp.1.2 hpeq
        exact lt_of_lt_of_le hlt (Nat.floor_le_ceil x)
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hsub (fun p _ _ => by positivity)
    by_cases hmem : ⌊x⌋₊ ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime
    · rw [Finset.insert_eq_of_mem hmem] at hsum
      linarith only [hsum, show (0 : ℝ) ≤ 1 / x by positivity]
    · rw [Finset.sum_insert hmem] at hsum
      have hfloor_ge : (1 : ℝ) / (⌊x⌋₊ : ℝ) ≤ 1 / x ∨ ⌊x⌋₊ < ⌈x⌉₊ := by
        by_cases hlt : ⌊x⌋₊ < ⌈x⌉₊
        · exact Or.inr hlt
        · left
          have hge : ⌈x⌉₊ ≤ ⌊x⌋₊ := le_of_not_gt hlt
          have hxle : x ≤ (⌊x⌋₊ : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hge)
          exact one_div_le_one_div_of_le hx0 hxle
      rcases hfloor_ge with hle | hlt
      · linarith only [hsum, hle]
      · -- Wait: if floor x < ceil x and floor x is not prime, then floor x is NOT in Ioc.filter Prime!
        have hsub2 : (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime ⊆
            (Finset.range ⌈x⌉₊).filter Nat.Prime := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hp ⊢
          exact ⟨lt_of_le_of_lt hp.1.2 hlt, hp.2⟩
        have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hsub2 (fun p _ _ => by positivity)
        linarith only [hsum2, show (0 : ℝ) ≤ 1 / x by positivity]
  have hE : Mertens.E₂p x ≤ 2 / (Real.sqrt x * Real.log x) + 1 / x := by
    change primeSum x - Real.log (Real.log x) - Mertens.M ≤ _
    rw [← MertensLowerTransfer.constant_eq]
    unfold MertensLowerTransfer.mertensConstant
    change strictSum x ≤ _ at h8333
    linarith only [hdiff, h8333]
  -- Compare 2 / (sqrt x * log x) + 1 / x <= axlerRHS x on [1.6e8, 10^10]
  have hcmp : 2 / (Real.sqrt x * Real.log x) + 1 / x ≤ axlerRHS x := by
    by_cases h20 : x ≤ (200000000 : ℝ)
    · have hL_lo : (18.8906 : ℝ) ≤ Real.log x := by
        have h1 : Real.log ((2 : ℝ) ^ (4 : ℕ) * (10 : ℝ) ^ (7 : ℕ)) ≤ Real.log x :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
        norm_num only [Nat.cast_ofNat] at h1
        linarith only [h1, Real.log_two_gt_d9, log_ten_bounds.1]
      have hL_hi : Real.log x ≤ 19.114 := by
        have h1 : Real.log x ≤ Real.log ((2 : ℝ) * (10 : ℝ) ^ (8 : ℕ)) :=
          Real.log_le_log hx0 (by linarith)
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
        norm_num only [Nat.cast_ofNat] at h1
        linarith only [h1, Real.log_two_lt_d9, log_ten_bounds.2]
      have hs_lo : (12649 : ℝ) ≤ Real.sqrt x := by
        rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
      have hl1 : 2 / (Real.sqrt x * Real.log x) ≤ 2 / (12649 * 18.8906) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      have hl2 : 1 / x ≤ 1 / 160000000 := one_div_le_one_div_of_le (by norm_num) hlo
      have hr1 : 1 / (20 * (19.114 : ℝ) ^ (3 : ℕ)) ≤ 1 / (20 * Real.log x ^ (3 : ℕ)) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      have hr2 : 3 / (16 * (19.114 : ℝ) ^ (4 : ℕ)) ≤ 3 / (16 * Real.log x ^ (4 : ℕ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
      unfold axlerRHS
      have hnum : (2 : ℝ) / (12649 * 18.8906) + 1 / 160000000 ≤
          1 / (20 * (19.114 : ℝ) ^ (3 : ℕ)) + 3 / (16 * (19.114 : ℝ) ^ (4 : ℕ)) := by norm_num
      linarith only [hl1, hl2, hr1, hr2, hnum]
    · by_cases h25 : x ≤ (250000000 : ℝ)
      · have hL_lo : (19.113 : ℝ) ≤ Real.log x := by
          have h1 : Real.log ((2 : ℝ) * (10 : ℝ) ^ (8 : ℕ)) ≤ Real.log x :=
            Real.log_le_log (by positivity) (by linarith)
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
          norm_num only [Nat.cast_ofNat] at h1
          linarith only [h1, Real.log_two_gt_d9, log_ten_bounds.1]
        have hL_hi : Real.log x ≤ 19.337 := by
          have h1 : Real.log x ≤ Real.log ((5 : ℝ) ^ (2 : ℕ) * (10 : ℝ) ^ (7 : ℕ)) :=
            Real.log_le_log hx0 (by linarith)
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
          norm_num only [Nat.cast_ofNat] at h1
          linarith only [h1, Real.log_five_lt_d9, log_ten_bounds.2]
        have hs_lo : (14142 : ℝ) ≤ Real.sqrt x := by
          rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
        have hl1 : 2 / (Real.sqrt x * Real.log x) ≤ 2 / (14142 * 19.113) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        have hl2 : 1 / x ≤ 1 / 200000000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        have hr1 : 1 / (20 * (19.337 : ℝ) ^ (3 : ℕ)) ≤ 1 / (20 * Real.log x ^ (3 : ℕ)) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        have hr2 : 3 / (16 * (19.337 : ℝ) ^ (4 : ℕ)) ≤ 3 / (16 * Real.log x ^ (4 : ℕ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
        unfold axlerRHS
        have hnum : (2 : ℝ) / (14142 * 19.113) + 1 / 200000000 ≤
            1 / (20 * (19.337 : ℝ) ^ (3 : ℕ)) + 3 / (16 * (19.337 : ℝ) ^ (4 : ℕ)) := by norm_num
        linarith only [hl1, hl2, hr1, hr2, hnum]
      · -- x >= 2.5e8: 2.01 / (sqrt x * log x) <= 1 / (20 * log^3 x)
        have hx25 : (250000000 : ℝ) ≤ x := le_of_not_ge h25
        have hlog25 : Real.log (250000000 : ℝ) ≤ 19.337 := by
          have h1 : Real.log (250000000 : ℝ) = Real.log ((5 : ℝ) ^ (2 : ℕ) * (10 : ℝ) ^ (7 : ℕ)) := by
            norm_num
          rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          norm_num only [Nat.cast_ofNat]
          linarith only [Real.log_five_lt_d9, log_ten_bounds.2]
        have hsq := log_pow_le_sqrt_mul (x₀ := 250000000) (by norm_num) hx25 (k := 2) (by norm_num)
          hlog25 (by norm_num)
        have hs25 : (15811 : ℝ) ≤ Real.sqrt 250000000 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have h1 : (Real.log x) ^ 2 ≤ (19.337 ^ 2 / 15811) * Real.sqrt x := by
          calc (Real.log x) ^ 2 ≤ (19.337 ^ 2 / Real.sqrt 250000000) * Real.sqrt x := hsq
            _ ≤ (19.337 ^ 2 / 15811) * Real.sqrt x := by gcongr
        have h1x : 1 / x ≤ 0.01 / (Real.sqrt x * Real.log x) := by
          have hLx_hi : Real.log x ≤ 23.03 := by
            have h := Real.log_le_log hx0 hhi
            rw [Real.log_pow] at h; norm_num only [Nat.cast_ofNat] at h
            linarith only [h, log_ten_bounds.2]
          have hs_lo : (15811 : ℝ) ≤ Real.sqrt x := by
            rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
          rw [div_le_div_iff₀ hx0 (by positivity)]
          nlinarith only [hLx_hi, hs_lo, Real.sq_sqrt hx0.le]
        have h2 : 2.01 / (Real.sqrt x * Real.log x) ≤ 1 / (20 * Real.log x ^ (3 : ℕ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 2.01 * (20 * (Real.log x) ^ 2) ≤ Real.sqrt x := by nlinarith only [h1, hsx]
          nlinarith only [this, hLx]
        have hadd : 2 / (Real.sqrt x * Real.log x) + 0.01 / (Real.sqrt x * Real.log x) =
            2.01 / (Real.sqrt x * Real.log x) := by ring
        unfold axlerRHS
        have h3 : (0 : ℝ) ≤ 3 / (16 * Real.log x ^ (4 : ℕ)) := by positivity
        linarith only [h1x, h2, h3, hadd]
  linarith only [hE, hcmp]

/-- Upper bound for ALL x in [10^10, 10^11]. -/
lemma mertens_E2p_upper_mid2 {x : ℝ} (hlo : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (hhi : x ≤ (10 : ℝ) ^ (11 : ℕ)) :
    Mertens.E₂p x ≤ axlerRHS x := by
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ (10 : ℕ) by positivity]
  have hx1 : 1 < x := by linarith [show (1 : ℝ) < 10 ^ (10 : ℕ) by norm_num]
  have hx2 : 2 ≤ x := by linarith [show (2 : ℝ) ≤ 10 ^ (10 : ℕ) by norm_num]
  have hx46 : (46909074 : ℝ) ≤ x := by linarith [show (46909074 : ℝ) ≤ 10 ^ (10 : ℕ) by norm_num]
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hbd : Mertens.E₂p x ≤ 3.42 / (Real.sqrt x * Real.log x) := by
    have htend : Tendsto (fun b : ℝ =>
        Mertens.E₂p b - (Chebyshev.theta b - b) * w b +
          (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) +
          3.42 / (Real.sqrt x * Real.log x)) atTop (𝓝 (3.42 / (Real.sqrt x * Real.log x))) := by
      have hE : Tendsto Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
      have h0 := ((hE.sub tendsto_theta_boundary).add tendsto_zero_tail_b).add
        (tendsto_const_nhds (x := 3.42 / (Real.sqrt x * Real.log x)))
      simpa using h0
    apply ge_of_tendsto htend
    filter_upwards [eventually_ge_atTop ((10 : ℝ) ^ (12 : ℕ))] with b hb
    have hxb : x ≤ b := hhi.trans ((by norm_num : (10 : ℝ) ^ (11 : ℕ) ≤ 10 ^ (12 : ℕ)).trans hb)
    have hA := abel_error hx2 hxb
    have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
      Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn (GoldbachMertensSum.g_continuousOn (le_min hx2 (hx2.trans hxb)))
    have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
      Chebyshev.theta_mono.intervalIntegrable.mul_continuousOn (GoldbachMertensSum.g_continuousOn (le_min hx2 (hx2.trans hxb)))
    have hIt : IntervalIntegrable (fun t => t * g t) volume x b :=
      (continuousOn_id.mul (GoldbachMertensSum.g_continuousOn hx2)).intervalIntegrable_of_Icc hxb
    have hIsq : IntervalIntegrable (fun t => (1.21 : ℝ) * (Real.sqrt t * g t)) volume x b :=
      ((Real.continuous_sqrt.continuousOn.mul
        (GoldbachMertensSum.g_continuousOn hx2)).intervalIntegrable_of_Icc hxb).const_mul _
    have hdecomp : -(∫ t in x..b, (Chebyshev.theta t - t) * g t) =
        -(∫ t in x..b, (Chebyshev.psi t - t) * g t) +
          ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
      have hL1 : IntervalIntegrable (fun t => (Chebyshev.psi t - t) * g t) volume x b := by
        simpa [sub_mul] using hIψ.sub hIt
      have hL2 : IntervalIntegrable (fun t => (Chebyshev.theta t - t) * g t) volume x b := by
        simpa [sub_mul] using hIθ.sub hIt
      have h1 := intervalIntegral.integral_sub hL1 hL2
      have h2 : (∫ t in x..b, ((Chebyshev.psi t - t) * g t - (Chebyshev.theta t - t) * g t)) =
          ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t :=
        intervalIntegral.integral_congr fun t _ => by ring
      linarith only [h1, h2]
    have hsub_int : (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t) ≤
        2.42 / (Real.sqrt x * Real.log x) := by
      have hIsub : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * g t)
          volume x b := by simpa [sub_mul] using hIψ.sub hIθ
      have hmono := intervalIntegral.integral_mono_on hxb hIsub hIsq (fun t ht => by
        have hg : 0 ≤ g t := by
          unfold g
          have ht1 : 1 < t := by linarith [ht.1]
          have hL : 0 < Real.log t := Real.log_pos ht1
          positivity
        have hpt := psi_sub_theta_upper_1e10 (hlo.trans ht.1)
        have hm := mul_le_mul_of_nonneg_right hpt hg
        linarith only [hm])
      rw [intervalIntegral.integral_const_mul] at hmono
      have hsg := (integral_sqrt_g_bounds hx46 hxb).2
      have hb_nn : 0 ≤ 2 / (Real.sqrt b * Real.log b) := by
        have hb1 : 1 < b := by linarith
        have hLb : 0 < Real.log b := Real.log_pos hb1
        positivity
      have hsg2 : (∫ t in x..b, Real.sqrt t * g t) ≤ 2 / (Real.sqrt x * Real.log x) := by
        linarith only [hsg, hb_nn]
      have hmul := mul_le_mul_of_nonneg_left hsg2 (by norm_num : (0 : ℝ) ≤ 1.21)
      have heq : 1.21 * (2 / (Real.sqrt x * Real.log x)) = 2.42 / (Real.sqrt x * Real.log x) := by ring
      linarith only [hmono, hmul, heq]
    have hpsi_x := (abs_le.mp (psi_bound_094 (by linarith) hhi)).2
    have htail := (abs_le.mp (psi_tail_integral_abs_bound hx46 hxb)).1
    have hwx : (Chebyshev.psi x - x) * w x ≤ 0.94 / (Real.sqrt x * Real.log x) := by
      have hm := mul_le_mul_of_nonneg_right hpsi_x (show 0 ≤ w x by unfold w; positivity)
      have heq : (0.94 * Real.sqrt x) * w x = 0.94 / (Real.sqrt x * Real.log x) := by
        unfold w; field_simp [hx0.ne', hLx.ne', hsx.ne']; nlinarith only [Real.sq_sqrt hx0.le]
      linarith only [hm, heq]
    have hwx2 : 0 ≤ (Chebyshev.psi x - Chebyshev.theta x) * w x :=
      mul_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) (by unfold w; positivity)
    have hEnd : (Chebyshev.theta x - x) * w x =
        (Chebyshev.psi x - x) * w x - (Chebyshev.psi x - Chebyshev.theta x) * w x := by ring
    have hsum : 0.94 / (Real.sqrt x * Real.log x) + 2.42 / (Real.sqrt x * Real.log x) +
        0.06 / (Real.sqrt x * Real.log x) = 3.42 / (Real.sqrt x * Real.log x) := by ring
    linarith only [hA, hdecomp, hsub_int, htail, hwx, hwx2, hEnd, hsum]
  have hcmp : 3.42 / (Real.sqrt x * Real.log x) ≤ axlerRHS x := by
    have hlog10 : Real.log ((10 : ℝ) ^ (10 : ℕ)) ≤ 23.03 := by
      rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith only [log_ten_bounds.2]
    have hsq := log_pow_le_sqrt_mul (x₀ := (10 : ℝ) ^ (10 : ℕ)) (by norm_num) hlo (k := 2)
      (by norm_num) hlog10 (by norm_num)
    have hs10 : (100000 : ℝ) ≤ Real.sqrt ((10 : ℝ) ^ (10 : ℕ)) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h1 : (Real.log x) ^ 2 ≤ (23.03 ^ 2 / 100000) * Real.sqrt x := by
      calc (Real.log x) ^ 2 ≤ (23.03 ^ 2 / Real.sqrt ((10 : ℝ) ^ (10 : ℕ))) * Real.sqrt x := hsq
        _ ≤ (23.03 ^ 2 / 100000) * Real.sqrt x := by gcongr
    have h2 : 3.42 / (Real.sqrt x * Real.log x) ≤ 1 / (20 * Real.log x ^ (3 : ℕ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 3.42 * (20 * (Real.log x) ^ 2) ≤ Real.sqrt x := by nlinarith only [h1, hsx]
      nlinarith only [this, hLx]
    unfold axlerRHS
    have h3 : (0 : ℝ) ≤ 3 / (16 * Real.log x ^ (4 : ℕ)) := by positivity
    linarith only [h2, h3]
  linarith only [hbd, hcmp]

/-- BOTH sides for ALL x >= 10^11 via RhSchoenfeldPsi + Task7361982d! -/
lemma mertens_E2p_abs_high {x : ℝ} (hlo : (10 : ℝ) ^ (11 : ℕ) ≤ x) :
    |Mertens.E₂p x| ≤ axlerRHS x := by
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ (11 : ℕ) by positivity]
  have hx1 : 1 < x := by linarith [show (1 : ℝ) < 10 ^ (11 : ℕ) by norm_num]
  have hx2 : 2 ≤ x := by linarith [show (2 : ℝ) ≤ 10 ^ (11 : ℕ) by norm_num]
  have hx73 : (73.2 : ℝ) ≤ x := by linarith [show (73.2 : ℝ) ≤ 10 ^ (11 : ℕ) by norm_num]
  have hx46 : (46909074 : ℝ) ≤ x := by linarith [show (46909074 : ℝ) ≤ 10 ^ (11 : ℕ) by norm_num]
  have hLx : 0 < Real.log x := Real.log_pos hx1
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hpi : (25.1327 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_d6]
  have hbd : |Mertens.E₂p x| ≤
      Real.log x / (25.1327 * Real.sqrt x) + 1.47 / (Real.sqrt x * Real.log x) := by
    have hpsi_x := schoenfeld_psi_all hx73
    have hpsi_w : |(Chebyshev.psi x - x) * w x| ≤ Real.log x / (25.1327 * Real.sqrt x) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ w x by unfold w; positivity)]
      have h1 := mul_le_mul_of_nonneg_right hpsi_x (show 0 ≤ w x by unfold w; positivity)
      have heq : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) * w x =
          Real.log x / ((8 * Real.pi) * Real.sqrt x) := by
        unfold w; field_simp [hx0.ne', hLx.ne', hsx.ne']; nlinarith only [Real.sq_sqrt hx0.le]
      rw [heq] at h1
      exact h1.trans (div_le_div_of_nonneg_left hLx.le (by positivity) (by nlinarith))
    rw [abs_le]
    constructor
    · -- Lower bound: -(log x / (25.1327 sqrt x) + 1.47 / (sqrt x log x)) <= E₂p x
      have htend : Tendsto (fun b : ℝ =>
          Mertens.E₂p b - (Chebyshev.theta b - b) * w b -
            (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) -
            (Real.log x / (25.1327 * Real.sqrt x) + 1.47 / (Real.sqrt x * Real.log x)))
          atTop (𝓝 (-(Real.log x / (25.1327 * Real.sqrt x) + 1.47 / (Real.sqrt x * Real.log x)))) := by
        have hE : Tendsto Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
        have h0 := ((hE.sub tendsto_theta_boundary).sub tendsto_zero_tail_b).sub
          (tendsto_const_nhds (x := Real.log x / (25.1327 * Real.sqrt x) +
            1.47 / (Real.sqrt x * Real.log x)))
        simpa using h0
      apply le_of_tendsto htend
      filter_upwards [eventually_ge_atTop x] with b hxb
      have hA := abel_error hx2 hxb
      have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
        Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn (GoldbachMertensSum.g_continuousOn (le_min hx2 (hx2.trans hxb)))
      have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
        Chebyshev.theta_mono.intervalIntegrable.mul_continuousOn (GoldbachMertensSum.g_continuousOn (le_min hx2 (hx2.trans hxb)))
      have hIt : IntervalIntegrable (fun t => t * g t) volume x b :=
        (continuousOn_id.mul (GoldbachMertensSum.g_continuousOn hx2)).intervalIntegrable_of_Icc hxb
      have hdecomp : -(∫ t in x..b, (Chebyshev.theta t - t) * g t) =
          -(∫ t in x..b, (Chebyshev.psi t - t) * g t) +
            ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
        have hL1 : IntervalIntegrable (fun t => (Chebyshev.psi t - t) * g t) volume x b := by
          simpa [sub_mul] using hIψ.sub hIt
        have hL2 : IntervalIntegrable (fun t => (Chebyshev.theta t - t) * g t) volume x b := by
          simpa [sub_mul] using hIθ.sub hIt
        have h1 := intervalIntegral.integral_sub hL1 hL2
        have h2 : (∫ t in x..b, ((Chebyshev.psi t - t) * g t - (Chebyshev.theta t - t) * g t)) =
            ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t :=
          intervalIntegral.integral_congr fun t _ => by ring
        linarith only [h1, h2]
      have hsub_nn : 0 ≤ ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
        apply intervalIntegral.integral_nonneg hxb
        intro t ht
        have hg : 0 ≤ g t := by
          unfold g
          have ht1 : 1 < t := by linarith [ht.1]
          have hL : 0 < Real.log t := Real.log_pos ht1
          positivity
        exact mul_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi t)) hg
      have hsub_x := psi_sub_theta_upper_1e11 hlo
      have hwx2 : -((Chebyshev.psi x - Chebyshev.theta x) * w x) ≥
          -(1.13 / (Real.sqrt x * Real.log x)) := by
        have hm := mul_le_mul_of_nonneg_right hsub_x (show 0 ≤ w x by unfold w; positivity)
        have heq : (1.13 * Real.sqrt x) * w x = 1.13 / (Real.sqrt x * Real.log x) := by
          unfold w; field_simp [hx0.ne', hLx.ne', hsx.ne']; nlinarith only [Real.sq_sqrt hx0.le]
        linarith only [hm, heq]
      have htail := (abs_le.mp (psi_tail_integral_abs_bound hx46 hxb)).2
      have hpsi_lo := (abs_le.mp hpsi_w).1
      have hEnd : (Chebyshev.theta x - x) * w x =
          (Chebyshev.psi x - x) * w x - (Chebyshev.psi x - Chebyshev.theta x) * w x := by ring
      have h147 : 1.13 / (Real.sqrt x * Real.log x) + 0.06 / (Real.sqrt x * Real.log x) ≤
          1.47 / (Real.sqrt x * Real.log x) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [hA, hdecomp, hsub_nn, hwx2, htail, hpsi_lo, hEnd, h147]
    · -- Upper bound: E₂p x <= log x / (25.1327 sqrt x) + 1.47 / (sqrt x log x)
      have htend : Tendsto (fun b : ℝ =>
          Mertens.E₂p b - (Chebyshev.theta b - b) * w b +
            (1 / 20 : ℝ) * (1 / Real.sqrt b) * (1 / Real.log b + 1 / (Real.log b) ^ 2) +
            (Real.log x / (25.1327 * Real.sqrt x) + 1.47 / (Real.sqrt x * Real.log x)))
          atTop (𝓝 (Real.log x / (25.1327 * Real.sqrt x) + 1.47 / (Real.sqrt x * Real.log x))) := by
        have hE : Tendsto Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
        have h0 := ((hE.sub tendsto_theta_boundary).add tendsto_zero_tail_b).add
          (tendsto_const_nhds (x := Real.log x / (25.1327 * Real.sqrt x) +
            1.47 / (Real.sqrt x * Real.log x)))
        simpa using h0
      apply ge_of_tendsto htend
      filter_upwards [eventually_ge_atTop x] with b hxb
      have hA := abel_error hx2 hxb
      have hIψ : IntervalIntegrable (fun t => Chebyshev.psi t * g t) volume x b :=
        Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn (GoldbachMertensSum.g_continuousOn (le_min hx2 (hx2.trans hxb)))
      have hIθ : IntervalIntegrable (fun t => Chebyshev.theta t * g t) volume x b :=
        Chebyshev.theta_mono.intervalIntegrable.mul_continuousOn (GoldbachMertensSum.g_continuousOn (le_min hx2 (hx2.trans hxb)))
      have hIt : IntervalIntegrable (fun t => t * g t) volume x b :=
        (continuousOn_id.mul (GoldbachMertensSum.g_continuousOn hx2)).intervalIntegrable_of_Icc hxb
      have hIsq : IntervalIntegrable (fun t => (1.13 : ℝ) * (Real.sqrt t * g t)) volume x b :=
        ((Real.continuous_sqrt.continuousOn.mul
          (GoldbachMertensSum.g_continuousOn hx2)).intervalIntegrable_of_Icc hxb).const_mul _
      have hdecomp : -(∫ t in x..b, (Chebyshev.theta t - t) * g t) =
          -(∫ t in x..b, (Chebyshev.psi t - t) * g t) +
            ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
        have hL1 : IntervalIntegrable (fun t => (Chebyshev.psi t - t) * g t) volume x b := by
          simpa [sub_mul] using hIψ.sub hIt
        have hL2 : IntervalIntegrable (fun t => (Chebyshev.theta t - t) * g t) volume x b := by
          simpa [sub_mul] using hIθ.sub hIt
        have h1 := intervalIntegral.integral_sub hL1 hL2
        have h2 : (∫ t in x..b, ((Chebyshev.psi t - t) * g t - (Chebyshev.theta t - t) * g t)) =
            ∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t :=
          intervalIntegral.integral_congr fun t _ => by ring
        linarith only [h1, h2]
      have hsub_int : (∫ t in x..b, (Chebyshev.psi t - Chebyshev.theta t) * g t) ≤
          2.26 / (Real.sqrt x * Real.log x) := by
        have hIsub : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * g t)
            volume x b := by simpa [sub_mul] using hIψ.sub hIθ
        have hmono := intervalIntegral.integral_mono_on hxb hIsub hIsq (fun t ht => by
          have hg : 0 ≤ g t := by
            unfold g
            have ht1 : 1 < t := by linarith [ht.1]
            have hL : 0 < Real.log t := Real.log_pos ht1
            positivity
          have hpt := psi_sub_theta_upper_1e11 (hlo.trans ht.1)
          have hm := mul_le_mul_of_nonneg_right hpt hg
          linarith only [hm])
        rw [intervalIntegral.integral_const_mul] at hmono
        have hsg := (integral_sqrt_g_bounds hx46 hxb).2
        have hb_nn : 0 ≤ 2 / (Real.sqrt b * Real.log b) := by
          have hb1 : 1 < b := by linarith
          have hLb : 0 < Real.log b := Real.log_pos hb1
          positivity
        have hsg2 : (∫ t in x..b, Real.sqrt t * g t) ≤ 2 / (Real.sqrt x * Real.log x) := by
          linarith only [hsg, hb_nn]
        have hmul := mul_le_mul_of_nonneg_left hsg2 (by norm_num : (0 : ℝ) ≤ 1.13)
        have heq : 1.13 * (2 / (Real.sqrt x * Real.log x)) = 2.26 / (Real.sqrt x * Real.log x) := by ring
        linarith only [hmono, hmul, heq]
      have hsub_lo := psi_sub_theta_lower hx46
      have hwx2 : -((Chebyshev.psi x - Chebyshev.theta x) * w x) ≤
          -(0.85 / (Real.sqrt x * Real.log x)) := by
        have hm := mul_le_mul_of_nonneg_right hsub_lo (show 0 ≤ w x by unfold w; positivity)
        have heq : (0.85 * Real.sqrt x) * w x = 0.85 / (Real.sqrt x * Real.log x) := by
          unfold w; field_simp [hx0.ne', hLx.ne', hsx.ne']; nlinarith only [Real.sq_sqrt hx0.le]
        linarith only [hm, heq]
      have htail := (abs_le.mp (psi_tail_integral_abs_bound hx46 hxb)).1
      have hpsi_hi := (abs_le.mp hpsi_w).2
      have hEnd : (Chebyshev.theta x - x) * w x =
          (Chebyshev.psi x - x) * w x - (Chebyshev.psi x - Chebyshev.theta x) * w x := by ring
      have h147 : -(0.85 / (Real.sqrt x * Real.log x)) + 2.26 / (Real.sqrt x * Real.log x) +
          0.06 / (Real.sqrt x * Real.log x) = 1.47 / (Real.sqrt x * Real.log x) := by ring
      linarith only [hA, hdecomp, hsub_int, hwx2, htail, hpsi_hi, hEnd, h147]
  -- Compare log x / (25.1327 sqrt x) + 1.47 / (sqrt x log x) <= axlerRHS x
  have hcmp : Real.log x / (25.1327 * Real.sqrt x) + 1.47 / (Real.sqrt x * Real.log x) ≤
      axlerRHS x := by
    by_cases h125 : x ≤ (125 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
    · have hL_lo : (25.3284 : ℝ) ≤ Real.log x := by
        have h := Real.log_le_log (by positivity) hlo
        rw [Real.log_pow] at h; norm_num only [Nat.cast_ofNat] at h
        linarith only [h, log_ten_bounds.1]
      have hL_hi : Real.log x ≤ 25.5517 := by
        have h := Real.log_le_log hx0 (by linarith : x ≤ (5 : ℝ) ^ (3 : ℕ) * (10 : ℝ) ^ (9 : ℕ))
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
        norm_num only [Nat.cast_ofNat] at h
        linarith only [h, Real.log_five_lt_d9, log_ten_bounds.2]
      have hs_lo : (316227.7 : ℝ) ≤ Real.sqrt x := by
        rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
      have hl1 : Real.log x / (25.1327 * Real.sqrt x) ≤ 25.5517 / (25.1327 * 316227.7) :=
        div_le_div₀ (by positivity) hL_hi (by positivity) (by nlinarith)
      have hl2 : 1.47 / (Real.sqrt x * Real.log x) ≤ 1.47 / (316227.7 * 25.3284) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      have hr1 : 1 / (20 * (25.5517 : ℝ) ^ (3 : ℕ)) ≤ 1 / (20 * Real.log x ^ (3 : ℕ)) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      have hr2 : 3 / (16 * (25.5517 : ℝ) ^ (4 : ℕ)) ≤ 3 / (16 * Real.log x ^ (4 : ℕ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
      unfold axlerRHS
      have hnum : (25.5517 : ℝ) / (25.1327 * 316227.7) + 1.47 / (316227.7 * 25.3284) ≤
          1 / (20 * (25.5517 : ℝ) ^ (3 : ℕ)) + 3 / (16 * (25.5517 : ℝ) ^ (4 : ℕ)) := by norm_num
      linarith only [hl1, hl2, hr1, hr2, hnum]
    · by_cases h200 : x ≤ (2 : ℝ) * (10 : ℝ) ^ (11 : ℕ)
      · have hL_lo : (25.5515 : ℝ) ≤ Real.log x := by
          have h := Real.log_le_log (by positivity)
            (by linarith : (5 : ℝ) ^ (3 : ℕ) * (10 : ℝ) ^ (9 : ℕ) ≤ x)
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
          norm_num only [Nat.cast_ofNat] at h
          linarith only [h, Real.log_five_gt_d9, log_ten_bounds.1]
        have hL_hi : Real.log x ≤ 26.0216 := by
          have h := Real.log_le_log hx0 h200
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
          norm_num only [Nat.cast_ofNat] at h
          linarith only [h, Real.log_two_lt_d9, log_ten_bounds.2]
        have hs_lo : (353553 : ℝ) ≤ Real.sqrt x := by
          rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
        have hl1 : Real.log x / (25.1327 * Real.sqrt x) ≤ 26.0216 / (25.1327 * 353553) :=
          div_le_div₀ (by positivity) hL_hi (by positivity) (by nlinarith)
        have hl2 : 1.47 / (Real.sqrt x * Real.log x) ≤ 1.47 / (353553 * 25.5515) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        have hr1 : 1 / (20 * (26.0216 : ℝ) ^ (3 : ℕ)) ≤ 1 / (20 * Real.log x ^ (3 : ℕ)) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        have hr2 : 3 / (16 * (26.0216 : ℝ) ^ (4 : ℕ)) ≤ 3 / (16 * Real.log x ^ (4 : ℕ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
        unfold axlerRHS
        have hnum : (26.0216 : ℝ) / (25.1327 * 353553) + 1.47 / (353553 * 25.5515) ≤
            1 / (20 * (26.0216 : ℝ) ^ (3 : ℕ)) + 3 / (16 * (26.0216 : ℝ) ^ (4 : ℕ)) := by norm_num
        linarith only [hl1, hl2, hr1, hr2, hnum]
      · -- x >= 2e11: beats 1 / (20 * log^3 x) directly via k=4 and k=2!
        have hx200 : (2 : ℝ) * (10 : ℝ) ^ (11 : ℕ) ≤ x := le_of_not_ge h200
        have hlog200 : Real.log ((2 : ℝ) * (10 : ℝ) ^ (11 : ℕ)) ≤ 26.0216 := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          norm_num only [Nat.cast_ofNat]
          linarith only [Real.log_two_lt_d9, log_ten_bounds.2]
        have hs200 : (447213 : ℝ) ≤ Real.sqrt ((2 : ℝ) * (10 : ℝ) ^ (11 : ℕ)) := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have h4 := log_pow_le_sqrt_mul (x₀ := (2 : ℝ) * (10 : ℝ) ^ (11 : ℕ)) (by norm_num) hx200
          (k := 4) (by norm_num) hlog200 (by norm_num)
        have h2 := log_pow_le_sqrt_mul (x₀ := (2 : ℝ) * (10 : ℝ) ^ (11 : ℕ)) (by norm_num) hx200
          (k := 2) (by norm_num) hlog200 (by norm_num)
        have h4' : (Real.log x) ^ 4 ≤ (26.0216 ^ 4 / 447213) * Real.sqrt x :=
          h4.trans (by gcongr)
        have h2' : (Real.log x) ^ 2 ≤ (26.0216 ^ 2 / 447213) * Real.sqrt x :=
          h2.trans (by gcongr)
        have ht1 : Real.log x / (25.1327 * Real.sqrt x) ≤ 0.045 / Real.log x ^ (3 : ℕ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (Real.log x) ^ 4 ≤ 0.045 * 25.1327 * Real.sqrt x := by nlinarith only [h4', hsx]
          nlinarith only [this, show Real.log x * Real.log x ^ (3 : ℕ) = (Real.log x) ^ 4 by ring]
        have ht2 : 1.47 / (Real.sqrt x * Real.log x) ≤ 0.005 / Real.log x ^ (3 : ℕ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 1.47 * (Real.log x) ^ 2 ≤ 0.005 * Real.sqrt x := by nlinarith only [h2', hsx]
          nlinarith only [this, hLx]
        have hsum : 0.045 / Real.log x ^ (3 : ℕ) + 0.005 / Real.log x ^ (3 : ℕ) =
            1 / (20 * Real.log x ^ (3 : ℕ)) := by ring
        unfold axlerRHS
        have h3 : (0 : ℝ) ≤ 3 / (16 * Real.log x ^ (4 : ℕ)) := by positivity
        linarith only [ht1, ht2, hsum, h3]
  exact hbd.trans hcmp

/-- Combined analytic theorem:
    - Lower bound for ALL x >= 46909074
    - Upper bound for ALL x >= 160000000 -/
theorem axler_analytic_lower {x : ℝ} (hlo : (46909074 : ℝ) ≤ x) :
    -(axlerRHS x) ≤ Mertens.E₂p x := by
  by_cases h11 : x ≤ (10 : ℝ) ^ (11 : ℕ)
  · exact mertens_E2p_lower_mid hlo h11
  · exact (abs_le.mp (mertens_E2p_abs_high (le_of_not_ge h11))).1

theorem axler_analytic_upper {x : ℝ} (hlo : (160000000 : ℝ) ≤ x) :
    Mertens.E₂p x ≤ axlerRHS x := by
  by_cases h10 : x ≤ (10 : ℝ) ^ (10 : ℕ)
  · exact mertens_E2p_upper_mid1 hlo h10
  · by_cases h11 : x ≤ (10 : ℝ) ^ (11 : ℕ)
    · exact mertens_E2p_upper_mid2 (le_of_not_ge h10) h11
    · exact (abs_le.mp (mertens_E2p_abs_high (le_of_not_ge h11))).2

end AxlerPartA

namespace AxlerPartB

open Finset Real
open PsiFinite (brk repK combK swarK fld cnt)

-- ============================================================
-- 1. Core integer definitions for upper-bound sieve and tracker
-- ============================================================

def D : Nat := 1000000000000000000
def MLo : Nat := 261497212800000000

def oddPrimesChunks : List (List Nat) := [
  [
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
    61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
    139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
    229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
    317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419
  ],
  [
    421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
    521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
    619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727,
    733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
    839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947
  ],
  [
    953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051,
    1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171,
    1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289,
    1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
    1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523
  ],
  [
    1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621,
    1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
    1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879,
    1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011,
    2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131
  ],
  [
    2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269,
    2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381,
    2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
    2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659,
    2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749
  ],
  [
    2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879,
    2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019,
    3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169,
    3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307,
    3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433
  ],
  [
    3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547,
    3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673,
    3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803,
    3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929,
    3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073
  ],
  [
    4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217,
    4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339,
    4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483,
    4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637,
    4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759
  ],
  [
    4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919,
    4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021,
    5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171,
    5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323,
    5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449
  ],
  [
    5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581,
    5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717,
    5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851,
    5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011,
    6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143
  ],
  [
    6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277,
    6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389,
    6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569,
    6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703,
    6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841
  ],
  [
    6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977,
    6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127,
    7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283,
    7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459,
    7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573
  ],
  [
    7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699,
    7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867,
    7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011,
    8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167,
    8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293
  ],
  [
    8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447,
    8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623,
    8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737,
    8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863,
    8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013
  ],
  [
    9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173,
    9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319,
    9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437,
    9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601,
    9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739
  ],
  [
    9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859,
    9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039,
    10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169,
    10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313,
    10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463
  ],
  [
    10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631,
    10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781,
    10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939,
    10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093,
    11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257
  ],
  [
    11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411,
    11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579,
    11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743,
    11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897,
    11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037
  ],
  [
    12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163,
    12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329,
    12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479,
    12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601,
    12611, 12613, 12619, 12637, 12641, 12647, 12653
  ]
]

noncomputable def sieveOnlyK (lo L hi : Nat) (l : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun d _ ih acc =>
      Bool.rec acc
        (let acc' := Nat.lor acc (combK lo L d)
         Bool.rec (brk (ih acc')) (brk (ih 0)) (Nat.beq acc' 0))
        (Nat.ble (Nat.mul d d) hi)) l

noncomputable def sieveChunksK (lo L hi : Nat) (cs : List (List Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun c _ ih acc =>
      let acc' := sieveOnlyK lo L hi c acc
      Bool.rec (brk (ih acc')) (brk (ih 0)) (Nat.beq acc' 0)) cs

noncomputable def bitMaskK (L b : Nat) : Nat :=
  let s := Nat.shiftLeft 1 b
  Nat.shiftLeft (repK (Nat.succ (Nat.log2 (Nat.shiftRight L (Nat.succ b))))
    (Nat.sub (Nat.shiftLeft 1 s) 1) (Nat.add s s)) s

noncomputable def sumWeightedSwarAux (L w X : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun b ih =>
      let term := Nat.shiftLeft (swarK L w (Nat.land X (bitMaskK L b)) 0) b
      let res := Nat.add ih term
      Bool.rec (brk res) (brk 0) (Nat.beq res 0))

noncomputable def sumWeightedSwar (L w X : Nat) : Nat :=
  sumWeightedSwarAux L w X w

def blockAdd (A W c s : Nat) : Nat :=
  bif Nat.beq c 0 then 0
  else
    let wm1 := Nat.sub W 1
    let a2 := Nat.mul A A
    let num := Nat.sub (Nat.mul (Nat.mul D c) (Nat.add a2 (Nat.mul 4 (Nat.mul wm1 wm1))))
      (Nat.mul (Nat.mul 2 D) (Nat.mul s A))
    let den := Nat.mul a2 A
    Nat.div (Nat.add num (Nat.sub den 1)) den

structure St where
  acc : Nat
  lhi : Nat
  lllo : Nat
deriving Repr, DecidableEq

def guardOk (acc lhi lllo : Nat) : Bool :=
  let l9 := Nat.add (Nat.div lhi 1000000000) 1
  let l9_3 := Nat.mul l9 (Nat.mul l9 l9)
  let l9_4 := Nat.mul l9_3 l9
  let rhs := Nat.add (Nat.add lllo MLo)
    (Nat.add (Nat.div 1000000000000000000000000000000000000000000000 (Nat.mul 20 l9_3))
             (Nat.div 3000000000000000000000000000000000000000000000000000000 (Nat.mul 16 l9_4)))
  Nat.ble acc rhs

def stepLog (A h : Nat) (s : St) (acc' : Nat) : Option St :=
  bif guardOk acc' s.lhi s.lllo then
    let dh := Nat.mul D h
    let dllo := Nat.sub (Nat.sub (Nat.div dh A) (Nat.div (Nat.mul dh h) (Nat.mul 2 (Nat.mul A A)))) 1
    let dlhi := Nat.div (Nat.add dh (Nat.sub A 1)) A
    let ddll := Nat.mul D dllo
    let dlllo := Nat.sub (Nat.sub (Nat.div ddll s.lhi) (Nat.div (Nat.mul ddll dllo) (Nat.mul 2 (Nat.mul s.lhi s.lhi)))) 1
    some ⟨acc', Nat.add s.lhi dlhi, Nat.add s.lllo dlllo⟩
  else none

noncomputable def treeStep1 (W maskW : Nat) (d : Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat)
    (fun A yc ys acc =>
      let acc' := Nat.add acc (blockAdd A W (Nat.land yc maskW) (Nat.land ys maskW))
      Bool.rec (brk acc') (brk 0) (Nat.beq acc' 0))
    (fun k ih A yc ys acc =>
      let halfBlocks := Nat.shiftLeft 1 k
      let halfBits := Nat.mul W halfBlocks
      let halfMask := Nat.sub (Nat.shiftLeft 1 halfBits) 1
      let yc0 := Nat.land yc halfMask
      let ys0 := Nat.land ys halfMask
      let acc1 := brk (ih A yc0 ys0 acc)
      let A1 := Nat.add A (Nat.mul 2 halfBits)
      let yc1 := Nat.shiftRight yc halfBits
      let ys1 := Nat.shiftRight ys halfBits
      Bool.rec (brk (ih A1 yc1 ys1 acc1)) (brk (ih A1 yc1 ys1 0)) (Nat.beq acc1 0)) d

noncomputable def checkSeg1 (lo w d acc : Nat) : Nat :=
  let W := Nat.shiftLeft 1 w
  let B := Nat.shiftLeft 1 d
  let L := Nat.mul W B
  let hi := Nat.add lo (Nat.mul 2 L)
  let comp := sieveChunksK lo L hi oddPrimesChunks 0
  let mask := Nat.sub (Nat.shiftLeft 1 L) 1
  let X := Nat.xor mask (Nat.land comp mask)
  let yc := swarK L w X 0
  let ys := sumWeightedSwar L w X
  let maskW := Nat.sub (Nat.shiftLeft 1 W) 1
  treeStep1 W maskW d lo yc ys acc

noncomputable def treeStep2 (W maskW : Nat) (d : Nat) : Nat → Nat → Nat → St → Option St :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → St → Option St)
    (fun A yc ys s =>
      let acc' := Nat.add s.acc (blockAdd A W (Nat.land yc maskW) (Nat.land ys maskW))
      stepLog A (Nat.mul 2 W) s acc')
    (fun k ih A yc ys s =>
      let halfBlocks := Nat.shiftLeft 1 k
      let halfBits := Nat.mul W halfBlocks
      let halfMask := Nat.sub (Nat.shiftLeft 1 halfBits) 1
      let yc0 := Nat.land yc halfMask
      let ys0 := Nat.land ys halfMask
      Option.rec none
        (fun s1 =>
          let A1 := Nat.add A (Nat.mul 2 halfBits)
          let yc1 := Nat.shiftRight yc halfBits
          let ys1 := Nat.shiftRight ys halfBits
          brk (ih A1 yc1 ys1 s1))
        (brk (ih A yc0 ys0 s))) d

noncomputable def checkSeg2 (lo w d : Nat) (s : St) : Option St :=
  let W := Nat.shiftLeft 1 w
  let B := Nat.shiftLeft 1 d
  let L := Nat.mul W B
  let hi := Nat.add lo (Nat.mul 2 L)
  let comp := sieveChunksK lo L hi oddPrimesChunks 0
  let mask := Nat.sub (Nat.shiftLeft 1 L) 1
  let X := Nat.xor mask (Nat.land comp mask)
  let yc := swarK L w X 0
  let ys := sumWeightedSwar L w X
  let maskW := Nat.sub (Nat.shiftLeft 1 W) 1
  treeStep2 W maskW d lo yc ys s

-- ============================================================
-- 2. Soundness of oddPrimesChunks, sieveChunksK, bitMaskK, sumWeightedSwar
-- ============================================================

private lemma shiftLeft_one (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := Nat.one_shiftLeft n

private lemma oddPrimesChunks_check :
    oddPrimesChunks.all (fun c => c.all (fun d => Bool.and (Nat.beq (Nat.mod d 2) 1) (Nat.ble 3 d))) = true := by
  decide +kernel

private lemma oddPrimesChunks_spec : ∀ c ∈ oddPrimesChunks, ∀ d ∈ c, d % 2 = 1 ∧ 3 ≤ d := by
  intro c hc d hd
  have h1 := List.all_eq_true.mp oddPrimesChunks_check c hc
  have h2 := List.all_eq_true.mp h1 d hd
  simp only [Bool.and_eq_true] at h2
  exact ⟨Nat.eq_of_beq_eq_true h2.1, Nat.le_of_ble_eq_true h2.2⟩

private lemma sieveOnlyK_nil (lo L hi acc : ℕ) : sieveOnlyK lo L hi [] acc = acc := rfl

private lemma sieveOnlyK_cons_stop {lo L hi d acc : ℕ} {ds : List ℕ} (h : hi < d * d) :
    sieveOnlyK lo L hi (d :: ds) acc = acc := by
  show Bool.rec (motive := fun _ => ℕ) _ _ (Nat.ble (Nat.mul d d) hi) = _
  rw [show Nat.ble (Nat.mul d d) hi = false from by
    rw [Bool.eq_false_iff]; intro h'
    exact absurd (Nat.le_of_ble_eq_true h' : d * d ≤ hi) (by omega)]

private lemma sieveOnlyK_cons_go {lo L hi d acc : ℕ} {ds : List ℕ} (h : d * d ≤ hi) :
    sieveOnlyK lo L hi (d :: ds) acc = sieveOnlyK lo L hi ds (acc ||| combK lo L d) := by
  show Bool.rec (motive := fun _ => ℕ) _ _ (Nat.ble (Nat.mul d d) hi) = _
  rw [show Nat.ble (Nat.mul d d) hi = true from Nat.ble_eq_true_of_le h]
  show Bool.rec (motive := fun _ => ℕ)
    (brk (sieveOnlyK lo L hi ds (acc ||| combK lo L d)))
    (brk (sieveOnlyK lo L hi ds 0)) (Nat.beq (acc ||| combK lo L d) 0) = _
  cases hb : Nat.beq (acc ||| combK lo L d) 0
  · rfl
  · have : acc ||| combK lo L d = 0 := Nat.eq_of_beq_eq_true hb
    show brk (sieveOnlyK lo L hi ds 0) = _
    rw [PsiFinite.brk_eq, this]

private lemma sieveOnlyK_sound {lo L hi : ℕ} (hlo : lo % 2 = 1) :
    ∀ (l : List ℕ), (∀ d ∈ l, d % 2 = 1 ∧ 3 ≤ d) →
    ∀ (acc i : ℕ), i < L → (sieveOnlyK lo L hi l acc).testBit i = true →
      acc.testBit i = true ∨ ¬ (lo + 2 * i).Prime := by
  intro l
  induction l with
  | nil => intro _ acc i _ h; exact Or.inl h
  | cons d ds ih =>
    intro hl acc i hiL h
    by_cases hdd : d * d ≤ hi
    · rw [sieveOnlyK_cons_go hdd] at h
      rcases ih (fun e he => hl e (List.mem_cons_of_mem _ he)) (acc ||| combK lo L d) i hiL h with h1 | h2
      · rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with hacc | hcomb
        · exact Or.inl hacc
        · right
          have hd := hl d List.mem_cons_self
          have hspec := (PsiFinite.startPos_spec hlo hd.1 i).mpr
            ((PsiFinite.combK_testBit (by omega) hiL).mp hcomb)
          intro hp
          rcases hp.eq_one_or_self_of_dvd d hspec.1 with h1 | h1
          · omega
          · rw [← h1] at hspec; nlinarith [hd.2]
      · exact Or.inr h2
    · rw [sieveOnlyK_cons_stop (by omega)] at h
      exact Or.inl h

private lemma sieveChunksK_cons (lo L hi : ℕ) (c : List ℕ) (cs : List (List ℕ)) (acc : ℕ) :
    sieveChunksK lo L hi (c :: cs) acc = sieveChunksK lo L hi cs (sieveOnlyK lo L hi c acc) := by
  show Bool.rec (motive := fun _ => ℕ)
    (brk (sieveChunksK lo L hi cs (sieveOnlyK lo L hi c acc)))
    (brk (sieveChunksK lo L hi cs 0)) (Nat.beq (sieveOnlyK lo L hi c acc) 0) = _
  cases hb : Nat.beq (sieveOnlyK lo L hi c acc) 0
  · rfl
  · have : sieveOnlyK lo L hi c acc = 0 := Nat.eq_of_beq_eq_true hb
    show brk (sieveChunksK lo L hi cs 0) = _
    rw [PsiFinite.brk_eq, this]

private lemma sieveChunksK_sound {lo L hi : ℕ} (hlo : lo % 2 = 1) :
    ∀ (cs : List (List ℕ)), (∀ c ∈ cs, ∀ d ∈ c, d % 2 = 1 ∧ 3 ≤ d) →
    ∀ (acc i : ℕ), i < L → (sieveChunksK lo L hi cs acc).testBit i = true →
      acc.testBit i = true ∨ ¬ (lo + 2 * i).Prime := by
  intro cs
  induction cs with
  | nil => intro _ acc i _ h; exact Or.inl h
  | cons c cs ih =>
    intro hcs acc i hiL h
    rw [sieveChunksK_cons] at h
    rcases ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
      (sieveOnlyK lo L hi c acc) i hiL h with h1 | h2
    · exact sieveOnlyK_sound hlo c (hcs c List.mem_cons_self) acc i hiL h1
    · exact Or.inr h2

private lemma prime_implies_mask_bit {lo L hi : ℕ} (hlo : lo % 2 = 1) {i : ℕ} (hiL : i < L)
    (hp : (lo + 2 * i).Prime) :
    (Nat.xor (2 ^ L - 1) (Nat.land (sieveChunksK lo L hi oddPrimesChunks 0) (2 ^ L - 1))).testBit i = true := by
  change ((2 ^ L - 1) ^^^ (sieveChunksK lo L hi oddPrimesChunks 0 &&& (2 ^ L - 1))).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  have hcomp : (sieveChunksK lo L hi oddPrimesChunks 0).testBit i = false := by
    cases h : (sieveChunksK lo L hi oddPrimesChunks 0).testBit i
    · rfl
    · exfalso
      rcases sieveChunksK_sound hlo oddPrimesChunks oddPrimesChunks_spec 0 i hiL h with h0 | hnp
      · simp at h0
      · exact hnp hp
  simp [hiL, hcomp]

private lemma bitMaskK_eq (L b : ℕ) :
    bitMaskK L b =
      (repK (Nat.log2 (L >>> (b + 1)) + 1) (2 ^ (2 ^ b) - 1) (2 ^ b + 2 ^ b)) <<< (2 ^ b) := by
  unfold bitMaskK
  dsimp only
  rw [shiftLeft_one b, shiftLeft_one (2 ^ b)]
  rfl

private lemma bitMaskK_testBit {L b i : ℕ} (hiL : i < L) :
    (bitMaskK L b).testBit i = i.testBit b := by
  rw [bitMaskK_eq]
  set s := 2 ^ b
  have hs0 : 0 < s := by positivity
  set K := Nat.log2 (L >>> (b + 1)) + 1
  set M := repK K (2 ^ s - 1) (s + s)
  have hM : PsiFinite.HalfMask s (2 * s * 2 ^ K) M := PsiFinite.halfMask_repK K s hs0
  have hcov : L < 2 * s * 2 ^ K := PsiFinite.swar_cover L b
  rw [Nat.testBit_shiftLeft]
  have htb : i.testBit b = decide (s ≤ i % (2 * s)) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : (i / s) % 2 = 1 ↔ s ≤ i % (2 * s) := by
      have h1 : i = 2 * s * (i / (2 * s)) + i % (2 * s) := (Nat.div_add_mod i (2 * s)).symm
      have h2 : i % (2 * s) < 2 * s := Nat.mod_lt i (by omega)
      have h3 : i / s = 2 * (i / (2 * s)) + (i % (2 * s)) / s := by
        have e : i = s * (2 * (i / (2 * s))) + i % (2 * s) := by linarith
        conv_lhs => rw [e]
        rw [Nat.mul_add_div hs0]
      rw [h3, Nat.add_comm, Nat.add_mul_mod_self_left]
      by_cases hlt : i % (2 * s) < s
      · rw [Nat.div_eq_of_lt hlt]; simp; omega
      · have hq1 : (i % (2 * s)) / s = 1 := by
          have : i % (2 * s) = s + (i % (2 * s) - s) := by omega
          rw [this, Nat.add_div_left _ hs0, Nat.div_eq_of_lt (by omega)]
        rw [hq1]; simp; omega
    rw [Nat.and_comm 1, Nat.and_one_is_mod]
    have hbmod : ((i / s) % 2 != 0) = decide ((i / s) % 2 = 1) := by
      have := Nat.mod_lt (i / s) (by norm_num : 0 < 2)
      interval_cases ((i / s) % 2) <;> rfl
    rw [hbmod, decide_eq_decide]
    exact hdiv
  rw [htb]
  by_cases hsi : s ≤ i
  · have hlt : i - s < 2 * s * 2 ^ K := by omega
    rw [decide_eq_true hsi, Bool.true_and, hM (i - s) hlt]
    simp only [decide_eq_decide]
    have h1 : i = 2 * s * (i / (2 * s)) + i % (2 * s) := (Nat.div_add_mod i (2 * s)).symm
    have h2 : i % (2 * s) < 2 * s := Nat.mod_lt i (by omega)
    by_cases hr : i % (2 * s) < s
    · have hq : 1 ≤ i / (2 * s) := by
        by_contra hq0
        have hq0' : i / (2 * s) = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hq0)
        rw [hq0', mul_zero, zero_add] at h1
        omega
      have he : i - s = 2 * s * (i / (2 * s) - 1) + (i % (2 * s) + s) := by
        have : 2 * s * (i / (2 * s)) = 2 * s * (i / (2 * s) - 1) + 2 * s := by
          have : i / (2 * s) = (i / (2 * s) - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        omega
      rw [he, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have he : i - s = 2 * s * (i / (2 * s)) + (i % (2 * s) - s) := by omega
      rw [he, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [decide_eq_false hsi, Bool.false_and]
    have hlt : i % (2 * s) = i := Nat.mod_eq_of_lt (by omega)
    rw [hlt, decide_eq_false hsi]

private lemma fld_shiftLeft_eq {W b Y k : ℕ} (hb : b < W)
    (hsmall : ∀ j ≤ k, fld W Y j < 2 ^ (W - b)) :
    fld W (Y <<< b) k = fld W Y k * 2 ^ b := by
  have h1 : fld W Y k * 2 ^ b = fld W Y k <<< b := by rw [Nat.shiftLeft_eq]
  rw [h1]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [PsiFinite.testBit_fld, Nat.testBit_shiftLeft]
  by_cases hjW : j < W
  · simp only [hjW, decide_true, Bool.true_and]
    rw [Nat.testBit_shiftLeft]
    by_cases hbj : b ≤ j
    · simp only [hbj, decide_true, Bool.true_and]
      have hjbW : j - b < W := by omega
      rw [PsiFinite.testBit_fld, decide_eq_true hjbW, Bool.true_and]
      have hle : b ≤ W * k + j := by omega
      rw [decide_eq_true hle, Bool.true_and]
      congr 1; omega
    · simp only [hbj, decide_false, Bool.false_and]
      by_cases hk0 : k = 0
      · subst hk0; simp [hbj]
      · have hle : b ≤ W * k + j := by
          have : 1 ≤ k := by omega
          nlinarith
        rw [decide_eq_true hle, Bool.true_and]
        have hpos : W * k + j - b = W * (k - 1) + (W + j - b) := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this]
          have : W * ((k - 1) + 1) = W * (k - 1) + W := by ring
          omega
        rw [hpos]
        have hbit_fld : Y.testBit (W * (k - 1) + (W + j - b)) =
            (fld W Y (k - 1)).testBit (W + j - b) := by
          rw [PsiFinite.testBit_fld, decide_eq_true (by omega), Bool.true_and]
        rw [hbit_fld]
        exact Nat.testBit_lt_two_pow ((hsmall (k - 1) (by omega)).trans_le
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · simp only [hjW, decide_false, Bool.false_and]
    rw [Nat.testBit_shiftLeft]
    by_cases hbj : b ≤ j
    · rw [decide_eq_true hbj, Bool.true_and]
      exact (Nat.testBit_lt_two_pow ((hsmall k le_rfl).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
    · rw [decide_eq_false hbj, Bool.false_and]

private def bitSum (X a n : ℕ) : ℕ :=
  ∑ r ∈ Finset.range n, r * (X.testBit (a + r)).toNat

private lemma sumWeightedSwarAux_zero (L w X : ℕ) : sumWeightedSwarAux L w X 0 = 0 := rfl

private lemma sumWeightedSwarAux_succ (L w X b : ℕ) :
    sumWeightedSwarAux L w X (b + 1) =
      sumWeightedSwarAux L w X b + (swarK L w (X &&& bitMaskK L b) 0 <<< b) := by
  show Bool.rec (motive := fun _ => ℕ)
    (brk (sumWeightedSwarAux L w X b + (swarK L w (X &&& bitMaskK L b) 0 <<< b)))
    (brk 0)
    (Nat.beq (sumWeightedSwarAux L w X b + (swarK L w (X &&& bitMaskK L b) 0 <<< b)) 0) = _
  cases hb : Nat.beq (sumWeightedSwarAux L w X b + (swarK L w (X &&& bitMaskK L b) 0 <<< b)) 0
  · rfl
  · show brk 0 = _
    rw [PsiFinite.brk_eq, Nat.eq_of_beq_eq_true hb]

private lemma two_mul_le_two_pow {w : ℕ} (hw : 2 ≤ w) : 2 * w ≤ 2 ^ w := by
  induction w with
  | zero => omega
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · have := ih hn
      have h2 : 2 ≤ 2 ^ n := by
        have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      rw [pow_succ]; omega
    · have hn1 : n = 1 := by omega
      subst hn1; norm_num

private lemma sumWeightedSwarAux_fld {L w X : ℕ} (hw : 2 ≤ w) :
    ∀ m ≤ w, ∀ k, 2 ^ w * (k + 1) ≤ L →
      fld (2 ^ w) (sumWeightedSwarAux L w X m) k =
        ∑ b ∈ Finset.range m, 2 ^ b * cnt (X &&& bitMaskK L b) (2 ^ w * k) (2 ^ w) := by
  intro m
  induction m with
  | zero =>
    intro _ k _
    simp [sumWeightedSwarAux_zero, fld]
  | succ m ih =>
    intro hm k hk
    set W := 2 ^ w
    have hW_pos : 0 < W := by positivity
    have h2w : 2 * w ≤ W := two_mul_le_two_pow hw
    have hm_lt_W : m < W := by omega
    have hcnt_le : ∀ j ≤ k, fld W (swarK L w (X &&& bitMaskK L m) 0) j ≤ W := by
      intro j hj
      have hjL : W * (j + 1) ≤ L := le_trans (Nat.mul_le_mul_left W (by omega)) hk
      have hsw := PsiFinite.swarK_block L (X &&& bitMaskK L m) w j hjL
      rw [Nat.and_two_pow_sub_one_eq_mod] at hsw
      change fld W (swarK L w (X &&& bitMaskK L m) 0) j = _ at hsw
      rw [hsw]
      exact PsiFinite.cnt_le _ _ _
    have hlt_shift : ∀ j ≤ k, fld W (swarK L w (X &&& bitMaskK L m) 0) j < 2 ^ (W - m) := by
      intro j hj
      have h1 := hcnt_le j hj
      have h2 : w + 1 ≤ W - m := by omega
      have h3 : W < 2 ^ (w + 1) := by
        dsimp only [W]; rw [pow_succ]; omega
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) h2))
    have hterm_fld : ∀ j ≤ k,
        fld W (swarK L w (X &&& bitMaskK L m) 0 <<< m) j =
          2 ^ m * cnt (X &&& bitMaskK L m) (W * j) W := by
      intro j hj
      have hjL : W * (j + 1) ≤ L := le_trans (Nat.mul_le_mul_left W (by omega)) hk
      rw [fld_shiftLeft_eq hm_lt_W (fun j' hj' => hlt_shift j' (le_trans hj' hj))]
      have hsw := PsiFinite.swarK_block L (X &&& bitMaskK L m) w j hjL
      rw [Nat.and_two_pow_sub_one_eq_mod] at hsw
      change fld W (swarK L w (X &&& bitMaskK L m) 0) j = _ at hsw
      rw [hsw, mul_comm]
    rw [sumWeightedSwarAux_succ, PsiFinite.fld_add]
    · rw [ih (by omega) k hk, hterm_fld k le_rfl, Finset.sum_range_succ]
    · intro j hj
      have hjL : W * (j + 1) ≤ L := le_trans (Nat.mul_le_mul_left W (by omega)) hk
      rw [ih (by omega) j hjL, hterm_fld j hj]
      have hsum_le : (∑ b ∈ Finset.range m, 2 ^ b * cnt (X &&& bitMaskK L b) (W * j) W) +
          2 ^ m * cnt (X &&& bitMaskK L m) (W * j) W ≤ (2 ^ (m + 1) - 1) * W := by
        rw [← Finset.sum_range_succ]
        calc ∑ b ∈ Finset.range (m + 1), 2 ^ b * cnt (X &&& bitMaskK L b) (W * j) W
            ≤ ∑ b ∈ Finset.range (m + 1), 2 ^ b * W :=
              Finset.sum_le_sum fun b _ => Nat.mul_le_mul_left _ (PsiFinite.cnt_le _ _ _)
          _ = (∑ b ∈ Finset.range (m + 1), 2 ^ b) * W := (Finset.sum_mul _ _ _).symm
          _ = (2 ^ (m + 1) - 1) * W := by
              congr 1
              have hgeom : ∀ n : ℕ, ∑ b ∈ Finset.range n, 2 ^ b = 2 ^ n - 1 := by
                intro n; induction n with
                | zero => simp
                | succ n ihn =>
                  rw [Finset.sum_range_succ, ihn, pow_succ]
                  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
                  omega
              exact hgeom (m + 1)
      have hm1 : 2 ^ (m + 1) ≤ W := Nat.pow_le_pow_right (by norm_num) hm
      have hWW : (2 ^ (m + 1) - 1) * W < 2 ^ W := by
        have h1 : (2 ^ (m + 1) - 1) * W < W * W :=
          Nat.mul_lt_mul_of_pos_right (by omega) hW_pos
        have h2 : W * W ≤ 2 ^ W := by
          calc W * W = 2 ^ w * 2 ^ w := rfl
            _ = 2 ^ (2 * w) := by rw [← pow_add, two_mul]
            _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) h2w
        exact lt_of_lt_of_le h1 h2
      exact lt_of_le_of_lt hsum_le hWW

private lemma nat_eq_sum_testBit (w r : ℕ) (hr : r < 2 ^ w) :
    r = ∑ b ∈ Finset.range w, 2 ^ b * (r.testBit b).toNat := by
  induction w generalizing r with
  | zero => simp at hr; simp [hr]
  | succ w ih =>
    have hdiv : r / 2 < 2 ^ w := by rw [pow_succ'] at hr; omega
    have hrec := ih (r / 2) hdiv
    have hshift' : ∑ k ∈ Finset.range w, 2 ^ (k + 1) * (r.testBit (k + 1)).toNat =
        2 * (r / 2) := by
      have heq : (∑ k ∈ Finset.range w, 2 ^ (k + 1) * (r.testBit (k + 1)).toNat) =
          2 * ∑ k ∈ Finset.range w, 2 ^ k * ((r / 2).testBit k).toNat := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ', mul_assoc, Nat.testBit_succ]
      rw [heq, ← hrec]
    have hbit0 : (r.testBit 0).toNat = r % 2 := by
      rw [Nat.testBit_zero]
      have hlt := Nat.mod_lt r (by norm_num : 0 < 2)
      interval_cases r % 2
      · simp
      · simp
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul]
    rw [hshift', hbit0]
    omega

private lemma sumWeightedSwar_block {L w X k : ℕ} (hw : w = 0 ∨ 2 ≤ w)
    (hk : 2 ^ w * (k + 1) ≤ L) :
    fld (2 ^ w) (sumWeightedSwar L w X) k = bitSum X (2 ^ w * k) (2 ^ w) := by
  rcases hw with rfl | hw2
  · simp [sumWeightedSwar, sumWeightedSwarAux_zero, fld, bitSum]
  · unfold sumWeightedSwar
    rw [sumWeightedSwarAux_fld hw2 w le_rfl k hk]
    unfold cnt bitSum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrW : r < 2 ^ w := Finset.mem_range.mp hr
    have hidx_lt : 2 ^ w * k + r < L := by nlinarith
    have hterm : ∀ b ∈ Finset.range w,
        2 ^ b * ((X &&& bitMaskK L b).testBit (2 ^ w * k + r)).toNat =
          (2 ^ b * (r.testBit b).toNat) * (X.testBit (2 ^ w * k + r)).toNat := by
      intro b hb
      have hbw : b < w := Finset.mem_range.mp hb
      rw [Nat.testBit_and, bitMaskK_testBit hidx_lt]
      have htb_add : (2 ^ w * k + r).testBit b = r.testBit b := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hd : 2 ^ w = 2 ^ b * 2 ^ (w - b) := by
          rw [← pow_add]; congr 1; omega
        have he : 2 ^ w * k + r = 2 ^ b * (2 ^ (w - b) * k) + r := by rw [hd]; ring
        rw [he, Nat.mul_add_div (by positivity : 0 < 2 ^ b)]
        have h2 : 2 ∣ 2 ^ (w - b) := dvd_pow_self 2 (by omega)
        obtain ⟨t, ht⟩ := h2
        rw [ht, show 2 * t * k = 2 * (t * k) by ring]
        simp only [Nat.and_comm 1, Nat.and_one_is_mod, Nat.mul_add_mod]
      rw [htb_add]
      cases X.testBit (2 ^ w * k + r) <;> cases r.testBit b <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← nat_eq_sum_testBit w r hrW]

-- ============================================================
-- 3. Soundness of blockAdd, guardOk, stepLog, treeStep1, treeStep2
-- ============================================================

private lemma inv_le_linear_upper {A W r : ℕ} (hA : 0 < A) (hr : r < W) :
    (1 : ℝ) / ((A + 2 * r : ℕ) : ℝ) ≤
      (1 : ℝ) / (A : ℝ) - (2 * (r : ℝ)) / (A : ℝ) ^ 2 +
        (4 * ((W - 1 : ℕ) : ℝ) ^ 2) / (A : ℝ) ^ 3 := by
  have hAr : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hden : (0 : ℝ) < (A : ℝ) + 2 * (r : ℝ) := by positivity
  have hrW : (r : ℝ) ≤ ((W - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ W - 1)
  have hsq : (r : ℝ) ^ 2 ≤ ((W - 1 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg r) hrW 2
  push_cast
  rw [show (1 : ℝ) / (A : ℝ) - 2 * (r : ℝ) / (A : ℝ) ^ 2 +
        4 * ((W - 1 : ℕ) : ℝ) ^ 2 / (A : ℝ) ^ 3 =
      ((A : ℝ) ^ 2 - 2 * (r : ℝ) * (A : ℝ) + 4 * ((W - 1 : ℕ) : ℝ) ^ 2) / (A : ℝ) ^ 3 by
        field_simp [hAr.ne']]
  rw [div_le_div_iff₀ hden (by positivity)]
  have hdiff : ((A : ℝ) ^ 2 - 2 * (r : ℝ) * (A : ℝ) + 4 * ((W - 1 : ℕ) : ℝ) ^ 2) *
        ((A : ℝ) + 2 * (r : ℝ)) - 1 * (A : ℝ) ^ 3 =
      4 * (((W - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) * (A : ℝ) +
        8 * ((W - 1 : ℕ) : ℝ) ^ 2 * (r : ℝ) := by ring
  have hnn1 : 0 ≤ 4 * (((W - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2) * (A : ℝ) := by
    have : 0 ≤ ((W - 1 : ℕ) : ℝ) ^ 2 - (r : ℝ) ^ 2 := sub_nonneg.mpr hsq
    positivity
  have hnn2 : 0 ≤ 8 * ((W - 1 : ℕ) : ℝ) ^ 2 * (r : ℝ) := by positivity
  linarith only [hdiff, hnn1, hnn2]

private lemma bitSum_le_mul_cnt (X a W : ℕ) : bitSum X a W ≤ (W - 1) * cnt X a W := by
  unfold bitSum cnt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hrW : r ≤ W - 1 := by have := Finset.mem_range.mp hr; omega
  exact Nat.mul_le_mul_right _ hrW

private lemma blockAdd_sound {A W X a : ℕ} (hA : 3 ≤ A) (hAodd : A % 2 = 1)
    (hW : 1 ≤ W) (h2WA : 2 * W ≤ A)
    (hX : ∀ r < W, (A + 2 * r).Prime → X.testBit (a + r) = true) :
    (D : ℝ) * (∑ p ∈ (Finset.Ico A (A + 2 * W)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (blockAdd A W (cnt X a W) (bitSum X a W) : ℝ) := by
  set c := cnt X a W
  set s := bitSum X a W
  have hAr : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hDr : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hprime_le : (∑ p ∈ (Finset.Ico A (A + 2 * W)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      ∑ r ∈ Finset.range W, ((X.testBit (a + r)).toNat : ℝ) * (1 / ((A + 2 * r : ℕ) : ℝ)) := by
    have h1' : (∑ p ∈ (Finset.Ico A (A + 2 * W)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        ∑ r ∈ Finset.range W, if (A + 2 * r).Prime then (1 : ℝ) / ((A + 2 * r : ℕ) : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have heq : (Finset.Ico A (A + 2 * W)).filter Nat.Prime =
          ((Finset.range W).filter (fun r => (A + 2 * r).Prime)).image (fun r => A + 2 * r) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨⟨hlo, hhi⟩, hp⟩
          have hpodd : p % 2 = 1 := by
            rcases hp.eq_two_or_odd with h2 | hodd
            · omega
            · exact hodd
          refine ⟨(p - A) / 2, ⟨by omega, ?_⟩, by omega⟩
          rwa [show A + 2 * ((p - A) / 2) = p by omega]
        · rintro ⟨r, ⟨hr, hp⟩, rfl⟩
          exact ⟨⟨by omega, by omega⟩, hp⟩
      rw [heq, Finset.sum_image (fun r1 _ r2 _ h => by omega)]
    refine h1'.trans (Finset.sum_le_sum fun r hr => ?_)
    have hrW : r < W := Finset.mem_range.mp hr
    by_cases hp : (A + 2 * r).Prime
    · simp only [hp, ↓reduceIte, hX r hrW hp, Bool.toNat_true, Nat.cast_one, one_mul, le_refl]
    · simp only [hp, ↓reduceIte]; positivity
  by_cases hc0 : c = 0
  · have hzero : ∀ r ∈ Finset.range W, X.testBit (a + r) = false := by
      intro r hr
      by_contra hne
      have ht : X.testBit (a + r) = true := by cases h : X.testBit (a + r) <;> simp_all
      have hge : 1 ≤ cnt X a W := by
        unfold cnt
        calc 1 = (X.testBit (a + r)).toNat := by simp [ht]
          _ ≤ ∑ j ∈ Finset.range W, (X.testBit (a + j)).toNat :=
              Finset.single_le_sum (f := fun j => (X.testBit (a + j)).toNat)
                (fun _ _ => Nat.zero_le _) hr
      omega
    have hsum0 : (∑ r ∈ Finset.range W, ((X.testBit (a + r)).toNat : ℝ) * (1 / ((A + 2 * r : ℕ) : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [hzero r hr]; simp
    rw [hsum0] at hprime_le
    have : (D : ℝ) * (∑ p ∈ (Finset.Ico A (A + 2 * W)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hDr.le hprime_le
    exact this.trans (Nat.cast_nonneg _)
  · have hlin : (∑ r ∈ Finset.range W, ((X.testBit (a + r)).toNat : ℝ) * (1 / ((A + 2 * r : ℕ) : ℝ))) ≤
        ((c : ℝ) * ((A : ℝ) ^ 2 + 4 * ((W - 1 : ℕ) : ℝ) ^ 2) - 2 * (s : ℝ) * (A : ℝ)) / (A : ℝ) ^ 3 := by
      have h1 : (∑ r ∈ Finset.range W, ((X.testBit (a + r)).toNat : ℝ) * (1 / ((A + 2 * r : ℕ) : ℝ))) ≤
          ∑ r ∈ Finset.range W, ((X.testBit (a + r)).toNat : ℝ) *
            ((1 : ℝ) / (A : ℝ) - 2 * (r : ℝ) / (A : ℝ) ^ 2 + 4 * ((W - 1 : ℕ) : ℝ) ^ 2 / (A : ℝ) ^ 3) :=
        Finset.sum_le_sum fun r hr =>
          mul_le_mul_of_nonneg_left (inv_le_linear_upper (by omega) (Finset.mem_range.mp hr))
            (Nat.cast_nonneg _)
      have h2 : (∑ r ∈ Finset.range W, ((X.testBit (a + r)).toNat : ℝ) *
            ((1 : ℝ) / (A : ℝ) - 2 * (r : ℝ) / (A : ℝ) ^ 2 + 4 * ((W - 1 : ℕ) : ℝ) ^ 2 / (A : ℝ) ^ 3)) =
          ((c : ℝ) * ((A : ℝ) ^ 2 + 4 * ((W - 1 : ℕ) : ℝ) ^ 2) - 2 * (s : ℝ) * (A : ℝ)) / (A : ℝ) ^ 3 := by
        have hc_eq : (c : ℝ) = ∑ r ∈ Finset.range W, ((X.testBit (a + r)).toNat : ℝ) := by
          dsimp only [c, cnt]; push_cast; rfl
        have hs_eq : (s : ℝ) = ∑ r ∈ Finset.range W, (r : ℝ) * ((X.testBit (a + r)).toNat : ℝ) := by
          dsimp only [s, bitSum]; push_cast; rfl
        rw [hc_eq, hs_eq]
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul]
        have hswap : (∑ x ∈ Finset.range W, ((X.testBit (a + x)).toNat : ℝ) * (2 * (x : ℝ) / (A : ℝ) ^ 2)) =
            (∑ r ∈ Finset.range W, (r : ℝ) * ((X.testBit (a + r)).toNat : ℝ)) * (2 / (A : ℝ) ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hswap]
        field_simp [hAr.ne']
        ring
      linarith only [h1, h2]
    have hs_le : 2 * s * A ≤ c * (A * A + 4 * ((W - 1) * (W - 1))) := by
      have h1 := bitSum_le_mul_cnt X a W
      have h2 : 2 * s ≤ 2 * (W - 1) * c := by
        calc 2 * s ≤ 2 * ((W - 1) * c) := Nat.mul_le_mul_left 2 h1
          _ = 2 * (W - 1) * c := by ring
      have h3 : 2 * (W - 1) ≤ A := by omega
      calc 2 * s * A ≤ 2 * (W - 1) * c * A := Nat.mul_le_mul_right A h2
        _ = c * (2 * (W - 1) * A) := by ring
        _ ≤ c * (A * A) := Nat.mul_le_mul_left c (Nat.mul_le_mul_right A h3)
        _ ≤ c * (A * A + 4 * ((W - 1) * (W - 1))) := Nat.mul_le_mul_left c (Nat.le_add_right _ _)
    have hsub_le : 2 * D * (s * A) ≤ D * c * (A * A + 4 * ((W - 1) * (W - 1))) := by
      calc 2 * D * (s * A) = D * (2 * s * A) := by ring
        _ ≤ D * (c * (A * A + 4 * ((W - 1) * (W - 1)))) := Nat.mul_le_mul_left D hs_le
        _ = D * c * (A * A + 4 * ((W - 1) * (W - 1))) := by ring
    have hblk_eq : blockAdd A W c s =
        ((D * c * (A * A + 4 * ((W - 1) * (W - 1))) - 2 * D * (s * A)) + (A * A * A - 1)) / (A * A * A) := by
      unfold blockAdd
      have hb : Nat.beq c 0 = false := by
        rw [Bool.eq_false_iff]; intro h; exact hc0 (Nat.eq_of_beq_eq_true h)
      rw [hb]
      rfl
    have hden_pos : 0 < A * A * A := by positivity
    have hceil : (((D * c * (A * A + 4 * ((W - 1) * (W - 1))) - 2 * D * (s * A) : ℕ) : ℝ)) /
        ((A * A * A : ℕ) : ℝ) ≤ (blockAdd A W c s : ℝ) := by
      rw [hblk_eq, div_le_iff₀ (by exact_mod_cast hden_pos)]
      set N0 := D * c * (A * A + 4 * ((W - 1) * (W - 1))) - 2 * D * (s * A)
      set Q := A * A * A
      have hQ : 1 ≤ Q := hden_pos
      have hnat : N0 ≤ (N0 + (Q - 1)) / Q * Q := by
        have hdm := Nat.div_add_mod (N0 + (Q - 1)) Q
        have hml := Nat.mod_lt (N0 + (Q - 1)) hden_pos
        rw [mul_comm] at hdm
        omega
      exact_mod_cast hnat
    have hcast_num : (((D * c * (A * A + 4 * ((W - 1) * (W - 1))) - 2 * D * (s * A) : ℕ) : ℝ)) /
        ((A * A * A : ℕ) : ℝ) =
        (D : ℝ) * (((c : ℝ) * ((A : ℝ) ^ 2 + 4 * ((W - 1 : ℕ) : ℝ) ^ 2) - 2 * (s : ℝ) * (A : ℝ)) / (A : ℝ) ^ 3) := by
      rw [Nat.cast_sub hsub_le]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      ring
    calc (D : ℝ) * (∑ p ∈ (Finset.Ico A (A + 2 * W)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
        ≤ (D : ℝ) * (((c : ℝ) * ((A : ℝ) ^ 2 + 4 * ((W - 1 : ℕ) : ℝ) ^ 2) - 2 * (s : ℝ) * (A : ℝ)) / (A : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (hprime_le.trans hlin) hDr.le
      _ = _ := hcast_num.symm
      _ ≤ (blockAdd A W c s : ℝ) := hceil

-- Elementary log(1 + u) lower bound: u - u^2 / 2 <= log(1 + u) for u >= 0
private lemma sub_half_sq_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t ^ 2 / (1 + t)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have h0 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      simpa using (h0.log ht1.ne')
    have hd2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
      refine ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
      norm_num
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [ht1.ne']
    ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
        rw [(hderiv t (interior_subset ht)).deriv]
        positivity)
  have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [f] at h0
  simp only [add_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_self] at h0
  linarith only [h0]

-- Monotonicity of Axler's right-hand side function on [46909074, inf)
noncomputable def axlerRHS (x : ℝ) : ℝ :=
  (1 : ℝ) / ((20 : ℝ) * Real.log x ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x ^ (4 : ℕ))

private noncomputable def axlerH (u : ℝ) : ℝ :=
  Real.log u + 1 / (20 * u ^ 3) + 3 / (16 * u ^ 4)

private lemma axlerH_mono : MonotoneOn axlerH (Set.Ici (17 : ℝ)) := by
  have hderiv : ∀ u ∈ Set.Ici (17 : ℝ),
      HasDerivAt axlerH (1 / u - 3 / (20 * u ^ 4) - 3 / (4 * u ^ 5)) u := by
    intro u hu
    have hu0 : 0 < u := by linarith [Set.mem_Ici.mp hu]
    have hd1 : HasDerivAt Real.log (1 / u) u := by simpa [one_div] using Real.hasDerivAt_log hu0.ne'
    have hd2 : HasDerivAt (fun t : ℝ => 1 / (20 * t ^ 3)) (-(3 / (20 * u ^ 4))) u := by
      refine ((hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_pow 3 u).const_mul 20) (by positivity)).congr_deriv ?_
      norm_num; field_simp [hu0.ne']
    have hd3 : HasDerivAt (fun t : ℝ => 3 / (16 * t ^ 4)) (-(3 / (4 * u ^ 5))) u := by
      refine ((hasDerivAt_const u (3 : ℝ)).div ((hasDerivAt_pow 4 u).const_mul 16) (by positivity)).congr_deriv ?_
      norm_num; field_simp [hu0.ne']; ring
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici 17)
    (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => ?_)
  have hu17 : (17 : ℝ) ≤ u := Set.mem_Ici.mp (interior_subset hu)
  have hu0 : 0 < u := by linarith
  rw [(hderiv u (interior_subset hu)).deriv]
  rw [show 1 / u - 3 / (20 * u ^ 4) - 3 / (4 * u ^ 5) =
      (20 * u ^ 4 - 3 * u - 15) / (20 * u ^ 5) by field_simp [hu0.ne']; ring]
  apply div_nonneg _ (by positivity)
  have hu2 : (289 : ℝ) ≤ u ^ 2 := by nlinarith
  have hu4 : (289 : ℝ) * u ^ 2 ≤ u ^ 4 := by nlinarith
  nlinarith

private lemma axlerF_mono {a x : ℝ} (ha : (46909074 : ℝ) ≤ a) (hax : a ≤ x) :
    Real.log (Real.log a) + axlerRHS a ≤ Real.log (Real.log x) + axlerRHS x := by
  have hlog_lo : (17 : ℝ) ≤ Real.log a := by
    have h1 : Real.log ((2 : ℝ) ^ (25 : ℕ)) ≤ Real.log a :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_pow] at h1; norm_num only [Nat.cast_ofNat] at h1
    linarith only [h1, Real.log_two_gt_d9]
  have hlog_le : Real.log a ≤ Real.log x := Real.log_le_log (by linarith) hax
  have hm := axlerH_mono hlog_lo (hlog_lo.trans hlog_le) hlog_le
  unfold axlerH at hm
  unfold axlerRHS
  linarith only [hm]

private lemma mertens_M_ge : (MLo : ℝ) / (D : ℝ) ≤ Mertens.M := by
  have h := Conjectures.Cuts.Task2c7def84245df769f4865821
  rw [← MertensLowerTransfer.constant_eq]
  unfold MertensLowerTransfer.mertensConstant
  have heq : (MLo : ℝ) / (D : ℝ) = (0.2614972128 : ℝ) := by norm_num [MLo, D]
  linarith only [h, heq]

-- Invariant for Phase 1
private def AccOk (A acc : ℕ) : Prop :=
  (D : ℝ) * (∑ p ∈ (Finset.range A).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ (acc : ℝ)

-- Invariant for Phase 2
private def StOk (A : ℕ) (s : St) : Prop :=
  AccOk A s.acc ∧
  (D : ℝ) * Real.log (A : ℝ) ≤ (s.lhi : ℝ) ∧
  0 < s.lhi ∧
  (s.lllo : ℝ) ≤ (D : ℝ) * Real.log (Real.log (A : ℝ))

private def AxlerUpperOn (a b : ℕ) : Prop :=
  ∀ x : ℝ, (a : ℝ) ≤ x → x < (b : ℝ) →
    (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log x) + Mertens.M + axlerRHS x

private lemma AxlerUpperOn.trans {a b c : ℕ} (h1 : AxlerUpperOn a b) (h2 : AxlerUpperOn b c) :
    AxlerUpperOn a c := by
  intro x hax hxc
  by_cases hxb : x < (b : ℝ)
  · exact h1 x hax hxb
  · exact h2 x (le_of_not_gt hxb) hxc

private lemma guardOk_sound {A acc lhi lllo : ℕ} (hA : 46909074 ≤ A)
    (_hlhi_pos : 0 < lhi) (hlhi : (D : ℝ) * Real.log (A : ℝ) ≤ (lhi : ℝ))
    (hlllo : (lllo : ℝ) ≤ (D : ℝ) * Real.log (Real.log (A : ℝ)))
    (hguard : guardOk acc lhi lllo = true) :
    (acc : ℝ) / (D : ℝ) ≤ Real.log (Real.log (A : ℝ)) + Mertens.M + axlerRHS (A : ℝ) := by
  have hDr : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hAr : (46909074 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hLA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  set l9 := lhi / 1000000000 + 1
  have hl9_pos : (0 : ℝ) < (l9 : ℝ) := by exact_mod_cast (Nat.succ_pos _)
  have hLA_le : Real.log (A : ℝ) ≤ (l9 : ℝ) / (10 ^ 9 : ℝ) := by
    have h1 : (lhi : ℝ) ≤ (l9 : ℝ) * (10 ^ 9 : ℝ) := by
      have hnat : lhi ≤ l9 * 1000000000 := by
        dsimp only [l9]
        have := Nat.div_add_mod lhi 1000000000
        have := Nat.mod_lt lhi (by norm_num : 0 < 1000000000)
        omega
      exact_mod_cast hnat
    have hD_eq : (D : ℝ) = (10 ^ 9 : ℝ) * (10 ^ 9 : ℝ) := by norm_num [D]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hlhi, h1, hD_eq]
  have ht1 : ((1000000000000000000000000000000000000000000000 / (20 * (l9 * (l9 * l9))) : ℕ) : ℝ) ≤
      (D : ℝ) * (1 / (20 * Real.log (A : ℝ) ^ (3 : ℕ))) := by
    have hcast : ((1000000000000000000000000000000000000000000000 / (20 * (l9 * (l9 * l9))) : ℕ) : ℝ) ≤
        (1000000000000000000000000000000000000000000000 : ℝ) / ((20 * (l9 * (l9 * l9)) : ℕ) : ℝ) :=
      Nat.cast_div_le
    refine hcast.trans ?_
    have hpow : Real.log (A : ℝ) ^ (3 : ℕ) ≤ ((l9 : ℝ) / (10 ^ 9 : ℝ)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ hLA_pos.le hLA_le 3
    have heq : (1000000000000000000000000000000000000000000000 : ℝ) / ((20 * (l9 * (l9 * l9)) : ℕ) : ℝ) =
        (D : ℝ) * (1 / (20 * ((l9 : ℝ) / (10 ^ 9 : ℝ)) ^ (3 : ℕ))) := by
      push_cast; norm_num [D]; field_simp [hl9_pos.ne']; ring
    rw [heq]
    gcongr
  have ht2 : ((3000000000000000000000000000000000000000000000000000000 / (16 * (l9 * (l9 * l9) * l9)) : ℕ) : ℝ) ≤
      (D : ℝ) * (3 / (16 * Real.log (A : ℝ) ^ (4 : ℕ))) := by
    have hcast : ((3000000000000000000000000000000000000000000000000000000 / (16 * (l9 * (l9 * l9) * l9)) : ℕ) : ℝ) ≤
        (3000000000000000000000000000000000000000000000000000000 : ℝ) / ((16 * (l9 * (l9 * l9) * l9) : ℕ) : ℝ) :=
      Nat.cast_div_le
    refine hcast.trans ?_
    have hpow : Real.log (A : ℝ) ^ (4 : ℕ) ≤ ((l9 : ℝ) / (10 ^ 9 : ℝ)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ hLA_pos.le hLA_le 4
    have heq : (3000000000000000000000000000000000000000000000000000000 : ℝ) / ((16 * (l9 * (l9 * l9) * l9) : ℕ) : ℝ) =
        (D : ℝ) * (3 / (16 * ((l9 : ℝ) / (10 ^ 9 : ℝ)) ^ (4 : ℕ))) := by
      push_cast; norm_num [D]; field_simp [hl9_pos.ne']; ring
    rw [heq]
    gcongr
  have hle_nat : acc ≤ lllo + MLo +
      (1000000000000000000000000000000000000000000000 / (20 * (l9 * (l9 * l9))) +
       3000000000000000000000000000000000000000000000000000000 / (16 * (l9 * (l9 * l9) * l9))) := by
    unfold guardOk at hguard
    exact Nat.le_of_ble_eq_true hguard
  have hle_real : (acc : ℝ) ≤ (lllo : ℝ) + (MLo : ℝ) +
      ((1000000000000000000000000000000000000000000000 / (20 * (l9 * (l9 * l9))) : ℕ) : ℝ) +
      ((3000000000000000000000000000000000000000000000000000000 / (16 * (l9 * (l9 * l9) * l9)) : ℕ) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hle_nat
    push_cast at this
    linarith only [this]
  have hM : (MLo : ℝ) ≤ (D : ℝ) * Mertens.M := by
    have := (div_le_iff₀ hDr).mp mertens_M_ge
    linarith only [this]
  rw [div_le_iff₀ hDr]
  unfold axlerRHS
  linarith only [hle_real, hlllo, hM, ht1, ht2]

private lemma nat_sub_sub_one_le (a b : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : (a : ℝ) - (b : ℝ) - 1 ≤ r) : ((a - b - 1 : ℕ) : ℝ) ≤ r := by
  by_cases h : b + 1 ≤ a
  · have hcast : (a : ℝ) = ((a - b - 1 : ℕ) : ℝ) + (b : ℝ) + 1 := by
      have : a = (a - b - 1) + b + 1 := by omega
      exact_mod_cast this
    linarith only [hcast, hr]
  · have hz : a - b - 1 = 0 := by omega
    rw [hz]; simpa using hr0

private lemma stepLog_sound {A h acc' : ℕ} {s s' : St}
    (hA : 46909074 ≤ A) (hh : 1 ≤ h)
    (hs : StOk A s) (hacc' : AccOk (A + h) acc')
    (hstep : stepLog A h s acc' = some s') :
    StOk (A + h) s' ∧ AxlerUpperOn A (A + h) := by
  unfold stepLog at hstep
  cases hg : guardOk acc' s.lhi s.lllo
  · simp [hg] at hstep
  · simp only [hg, Bool.cond_true, Option.some.injEq] at hstep
    subst hstep
    obtain ⟨_, hlhi, hlhi_pos, hlllo⟩ := hs
    have hDr : (0 : ℝ) < (D : ℝ) := by norm_num [D]
    have hAr : (46909074 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hApos : (0 : ℝ) < (A : ℝ) := by linarith
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hLA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
    have hlhi_r : (0 : ℝ) < (s.lhi : ℝ) := by exact_mod_cast hlhi_pos
    have hAx : AxlerUpperOn A (A + h) := by
      intro x hAx hxAh
      have hfl : ⌊x⌋₊ + 1 ≤ A + h := by
        have hlt : ⌊x⌋₊ < A + h := (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hxAh)
        omega
      have hsub : (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime ⊆
          (Finset.range (A + h)).filter Nat.Prime :=
        Finset.filter_subset_filter Nat.Prime (Finset.range_mono hfl)
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        hsub (fun p _ _ => by positivity)
      have hacc_div : (∑ p ∈ (Finset.range (A + h)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
          (acc' : ℝ) / (D : ℝ) := (le_div_iff₀' hDr).mpr hacc'
      have hgrd := guardOk_sound hA hlhi_pos hlhi hlllo hg
      have hmono := axlerF_mono hAr hAx
      linarith only [hsum_le, hacc_div, hgrd, hmono]
    have hlog_add : Real.log ((A + h : ℕ) : ℝ) = Real.log (A : ℝ) + Real.log (1 + (h : ℝ) / (A : ℝ)) := by
      have heq : ((A + h : ℕ) : ℝ) = (A : ℝ) * (1 + (h : ℝ) / (A : ℝ)) := by
        push_cast; field_simp [hApos.ne']
      rw [heq, Real.log_mul hApos.ne' (by positivity)]
    set dh := D * h
    set dllo := (dh / A) - (dh * h / (2 * (A * A))) - 1
    set dlhi := (dh + (A - 1)) / A
    set ddll := D * dllo
    set dlllo := (ddll / s.lhi) - (ddll * dllo / (2 * (s.lhi * s.lhi))) - 1
    have hdllo_le : (dllo : ℝ) ≤ (D : ℝ) * Real.log (1 + (h : ℝ) / (A : ℝ)) := by
      have hlog_lb := sub_half_sq_le_log_one_add (u := (h : ℝ) / (A : ℝ)) (by positivity)
      have h1 : ((dh / A : ℕ) : ℝ) ≤ (D : ℝ) * ((h : ℝ) / (A : ℝ)) := by
        have h := Nat.cast_div_le (m := dh) (n := A) (α := ℝ)
        dsimp only [dh] at h; push_cast at h
        rwa [mul_div_assoc] at h
      have h2 : (D : ℝ) * (((h : ℝ) / (A : ℝ)) ^ 2 / 2) ≤ ((dh * h / (2 * (A * A)) : ℕ) : ℝ) + 1 := by
        set Q := 2 * (A * A)
        have hQpos : 0 < Q := by positivity
        have hnat : dh * h ≤ (dh * h / Q + 1) * Q := by
          have hdm := Nat.div_add_mod (dh * h) Q
          have hml := Nat.mod_lt (dh * h) hQpos
          rw [mul_comm] at hdm
          rw [add_mul, one_mul]
          omega
        have hr : ((dh * h : ℕ) : ℝ) ≤ (((dh * h / Q : ℕ) : ℝ) + 1) * (Q : ℝ) := by
          have := (Nat.cast_le (α := ℝ)).mpr hnat
          simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using this
        have hdiv : ((dh * h : ℕ) : ℝ) / (Q : ℝ) ≤ ((dh * h / Q : ℕ) : ℝ) + 1 :=
          (div_le_iff₀ (by exact_mod_cast hQpos)).mpr hr
        have heq : ((dh * h : ℕ) : ℝ) / (Q : ℝ) = (D : ℝ) * (((h : ℝ) / (A : ℝ)) ^ 2 / 2) := by
          dsimp only [dh, Q]; push_cast; ring
        linarith only [hdiv, heq]
      refine nat_sub_sub_one_le _ _ (mul_nonneg hDr.le (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (h : ℝ) / (A : ℝ) by positivity]))) ?_
      have h3 := mul_le_mul_of_nonneg_left hlog_lb hDr.le
      linarith only [h1, h2, h3]
    have hdlhi_ge : (D : ℝ) * Real.log (1 + (h : ℝ) / (A : ℝ)) ≤ (dlhi : ℝ) := by
      have hlog_ub : Real.log (1 + (h : ℝ) / (A : ℝ)) ≤ (h : ℝ) / (A : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (h : ℝ) / (A : ℝ))
        linarith
      have hnat : dh ≤ dlhi * A := by
        dsimp only [dlhi]
        have hdm := Nat.div_add_mod (dh + (A - 1)) A
        have hml := Nat.mod_lt (dh + (A - 1)) (by omega : 0 < A)
        rw [mul_comm] at hdm; omega
      have hceil : (D : ℝ) * ((h : ℝ) / (A : ℝ)) ≤ (dlhi : ℝ) := by
        have hr : (D : ℝ) * (h : ℝ) ≤ (dlhi : ℝ) * (A : ℝ) := by
          have := (Nat.cast_le (α := ℝ)).mpr hnat
          dsimp only [dh] at this; push_cast at this; exact this
        rw [mul_div_assoc', div_le_iff₀ hApos]; exact hr
      exact (mul_le_mul_of_nonneg_left hlog_ub hDr.le).trans hceil
    have hdlllo_le : (dlllo : ℝ) ≤
        (D : ℝ) * (Real.log (Real.log ((A + h : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ))) := by
      have hlog_ge : Real.log (A : ℝ) + (dllo : ℝ) / (D : ℝ) ≤ Real.log ((A + h : ℕ) : ℝ) := by
        rw [hlog_add]
        have : (dllo : ℝ) / (D : ℝ) ≤ Real.log (1 + (h : ℝ) / (A : ℝ)) := (div_le_iff₀' hDr).mpr hdllo_le
        linarith
      have hv_le : (dllo : ℝ) / (s.lhi : ℝ) ≤ ((dllo : ℝ) / (D : ℝ)) / Real.log (A : ℝ) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg dllo) (by positivity) hlhi
      have hdiff_ge : Real.log (1 + (dllo : ℝ) / (s.lhi : ℝ)) ≤
          Real.log (Real.log ((A + h : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ)) := by
        rw [← Real.log_div (Real.log_pos (by linarith [show (A : ℝ) ≤ ((A + h : ℕ) : ℝ) by exact_mod_cast (by omega : A ≤ A + h)])).ne' hLA_pos.ne']
        apply Real.log_le_log (by positivity)
        calc 1 + (dllo : ℝ) / (s.lhi : ℝ)
            ≤ 1 + ((dllo : ℝ) / (D : ℝ)) / Real.log (A : ℝ) := by linarith
          _ = (Real.log (A : ℝ) + (dllo : ℝ) / (D : ℝ)) / Real.log (A : ℝ) := by
              field_simp [hLA_pos.ne']
          _ ≤ Real.log ((A + h : ℕ) : ℝ) / Real.log (A : ℝ) :=
              div_le_div_of_nonneg_right hlog_ge hLA_pos.le
      have hlog_lb := sub_half_sq_le_log_one_add (u := (dllo : ℝ) / (s.lhi : ℝ)) (by positivity)
      have h1 : ((ddll / s.lhi : ℕ) : ℝ) ≤ (D : ℝ) * ((dllo : ℝ) / (s.lhi : ℝ)) := by
        have h := Nat.cast_div_le (m := ddll) (n := s.lhi) (α := ℝ)
        dsimp only [ddll] at h; push_cast at h
        rwa [mul_div_assoc] at h
      have h2 : (D : ℝ) * (((dllo : ℝ) / (s.lhi : ℝ)) ^ 2 / 2) ≤
          ((ddll * dllo / (2 * (s.lhi * s.lhi)) : ℕ) : ℝ) + 1 := by
        set Q := 2 * (s.lhi * s.lhi)
        have hQpos : 0 < Q := by positivity
        have hnat : ddll * dllo ≤ (ddll * dllo / Q + 1) * Q := by
          have hdm := Nat.div_add_mod (ddll * dllo) Q
          have hml := Nat.mod_lt (ddll * dllo) hQpos
          rw [mul_comm] at hdm
          rw [add_mul, one_mul]
          omega
        have hr : ((ddll * dllo : ℕ) : ℝ) ≤ (((ddll * dllo / Q : ℕ) : ℝ) + 1) * (Q : ℝ) := by
          have := (Nat.cast_le (α := ℝ)).mpr hnat
          simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using this
        have hdiv : ((ddll * dllo : ℕ) : ℝ) / (Q : ℝ) ≤ ((ddll * dllo / Q : ℕ) : ℝ) + 1 :=
          (div_le_iff₀ (by exact_mod_cast hQpos)).mpr hr
        have heq : ((ddll * dllo : ℕ) : ℝ) / (Q : ℝ) =
            (D : ℝ) * (((dllo : ℝ) / (s.lhi : ℝ)) ^ 2 / 2) := by
          dsimp only [ddll, Q]; push_cast; ring
        linarith only [hdiv, heq]
      refine nat_sub_sub_one_le _ _ ?_ ?_
      · exact mul_nonneg hDr.le (le_trans (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (dllo : ℝ) / (s.lhi : ℝ) by positivity])) hdiff_ge)
      · have h3 := mul_le_mul_of_nonneg_left (hlog_lb.trans hdiff_ge) hDr.le
        linarith only [h1, h2, h3]
    refine ⟨⟨hacc', ?_, Nat.add_pos_left hlhi_pos dlhi, ?_⟩, hAx⟩
    · show (D : ℝ) * Real.log ((A + h : ℕ) : ℝ) ≤ ((s.lhi + dlhi : ℕ) : ℝ)
      rw [hlog_add, Nat.cast_add]; linarith only [hlhi, hdlhi_ge]
    · show ((s.lllo + dlllo : ℕ) : ℝ) ≤ _
      rw [Nat.cast_add]; linarith only [hlllo, hdlllo_le]

-- Helper lemmas for tree splitting
private lemma fld_land_half {W halfBlocks Y j : ℕ} (hj : j < halfBlocks) :
    fld W (Y &&& (2 ^ (W * halfBlocks) - 1)) j = fld W Y j := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [PsiFinite.testBit_fld, PsiFinite.testBit_fld]
  by_cases hi : i < W
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    have hlt : W * j + i < W * halfBlocks := by
      have : W * j + W ≤ W * halfBlocks := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left W (by omega)
      omega
    simp [hlt]
  · simp [hi]

private lemma fld_shiftRight_half (W halfBlocks Y j : ℕ) :
    fld W (Y >>> (W * halfBlocks)) j = fld W Y (halfBlocks + j) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [PsiFinite.testBit_fld, PsiFinite.testBit_fld]
  by_cases hi : i < W
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_shiftRight]
    congr 1; ring
  · simp [hi]

private lemma treeStep1_succ (W maskW k A yc ys acc : ℕ) :
    treeStep1 W maskW (k + 1) A yc ys acc =
      treeStep1 W maskW k (A + 2 * (W * 2 ^ k)) (yc >>> (W * 2 ^ k)) (ys >>> (W * 2 ^ k))
        (treeStep1 W maskW k A (yc &&& (2 ^ (W * 2 ^ k) - 1)) (ys &&& (2 ^ (W * 2 ^ k) - 1)) acc) := by
  set acc1 := brk (treeStep1 W maskW k A
    (Nat.land yc (Nat.sub (Nat.shiftLeft 1 (Nat.mul W (Nat.shiftLeft 1 k))) 1))
    (Nat.land ys (Nat.sub (Nat.shiftLeft 1 (Nat.mul W (Nat.shiftLeft 1 k))) 1)) acc)
  show Bool.rec (motive := fun _ => ℕ)
    (brk (treeStep1 W maskW k _ _ _ acc1))
    (brk (treeStep1 W maskW k _ _ _ 0))
    (Nat.beq acc1 0) = _
  cases hb : Nat.beq acc1 0
  · show brk (treeStep1 W maskW k _ _ _ acc1) = _
    rw [PsiFinite.brk_eq]
    dsimp only [acc1]
    rw [PsiFinite.brk_eq]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.land_eq, Nat.shiftRight_eq, shiftLeft_one]
  · have h0 : acc1 = 0 := Nat.eq_of_beq_eq_true hb
    show brk (treeStep1 W maskW k _ _ _ 0) = _
    rw [PsiFinite.brk_eq, ← h0]
    dsimp only [acc1]
    rw [PsiFinite.brk_eq]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.land_eq, Nat.shiftRight_eq, shiftLeft_one]

private lemma treeStep1_sound {W X : ℕ} (hW : 1 ≤ W) :
    ∀ d k0 A yc ys acc,
    3 ≤ A → A % 2 = 1 → 2 * W ≤ A →
    (∀ j < 2 ^ d, fld W yc j = cnt X (W * (k0 + j)) W ∧ fld W ys j = bitSum X (W * (k0 + j)) W) →
    (∀ j < 2 ^ d, ∀ r < W, (A + 2 * (W * j + r)).Prime → X.testBit (W * (k0 + j) + r) = true) →
    AccOk A acc →
    AccOk (A + 2 * (W * 2 ^ d)) (treeStep1 W (2 ^ W - 1) d A yc ys acc) := by
  intro d
  induction d with
  | zero =>
    intro k0 A yc ys acc hA hAodd h2WA hfld hX hacc
    have h0 := hfld 0 (by norm_num)
    simp only [Nat.add_zero] at h0
    have hland_c : Nat.land yc (2 ^ W - 1) = cnt X (W * k0) W := by
      change yc &&& (2 ^ W - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod]
      simpa [fld] using h0.1
    have hland_s : Nat.land ys (2 ^ W - 1) = bitSum X (W * k0) W := by
      change ys &&& (2 ^ W - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod]
      simpa [fld] using h0.2
    have hstep_eq : treeStep1 W (2 ^ W - 1) 0 A yc ys acc =
        acc + blockAdd A W (cnt X (W * k0) W) (bitSum X (W * k0) W) := by
      show Bool.rec (motive := fun _ => ℕ)
        (brk (acc + blockAdd A W (Nat.land yc _) (Nat.land ys _))) (brk 0)
        (Nat.beq (acc + blockAdd A W (Nat.land yc _) (Nat.land ys _)) 0) = _
      rw [hland_c, hland_s]
      cases hb : Nat.beq (acc + blockAdd A W (cnt X (W * k0) W) (bitSum X (W * k0) W)) 0
      · rfl
      · show brk 0 = _; rw [PsiFinite.brk_eq, Nat.eq_of_beq_eq_true hb]
    rw [hstep_eq, pow_zero, mul_one]
    have hblk := blockAdd_sound hA hAodd hW h2WA (fun r hr hp => by
      have hp' : (A + 2 * (W * 0 + r)).Prime := by simpa using hp
      have := hX 0 (by norm_num) r hr hp'
      simpa using this)
    unfold AccOk at hacc ⊢
    have hsplit : (Finset.range (A + 2 * W)).filter Nat.Prime =
        (Finset.range A).filter Nat.Prime ∪ (Finset.Ico A (A + 2 * W)).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      constructor
      · rintro ⟨hp_lt, hp⟩
        by_cases hlt : p < A
        · exact Or.inl ⟨hlt, hp⟩
        · exact Or.inr ⟨⟨by omega, hp_lt⟩, hp⟩
      · rintro (⟨hlt, hp⟩ | ⟨⟨_, hlt⟩, hp⟩)
        · exact ⟨by omega, hp⟩
        · exact ⟨hlt, hp⟩
    have hdisj : Disjoint ((Finset.range A).filter Nat.Prime)
        ((Finset.Ico A (A + 2 * W)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, mul_add]
    push_cast
    linarith only [hacc, hblk]
  | succ k ih =>
    intro k0 A yc ys acc hA hAodd h2WA hfld hX hacc
    rw [treeStep1_succ]
    set halfBlocks := 2 ^ k
    set halfBits := W * halfBlocks
    have hleft := ih k0 A (yc &&& (2 ^ halfBits - 1)) (ys &&& (2 ^ halfBits - 1)) acc
      hA hAodd h2WA
      (fun j hj => by
        rw [fld_land_half hj, fld_land_half hj]
        exact hfld j (by rw [pow_succ]; omega))
      (fun j hj r hr hp => hX j (by rw [pow_succ]; omega) r hr hp)
      hacc
    have hright := ih (k0 + halfBlocks) (A + 2 * halfBits) (yc >>> halfBits) (ys >>> halfBits)
      (treeStep1 W (2 ^ W - 1) k A
        (yc &&& (2 ^ halfBits - 1)) (ys &&& (2 ^ halfBits - 1)) acc)
      (by omega) (by rw [Nat.add_mul_mod_self_left]; exact hAodd) (by omega)
      (fun j hj => by
        rw [fld_shiftRight_half, fld_shiftRight_half, show k0 + halfBlocks + j = k0 + (halfBlocks + j) by ring]
        exact hfld (halfBlocks + j) (by rw [pow_succ]; omega))
      (fun j hj r hr hp => by
        have heq1 : A + 2 * (W * (halfBlocks + j) + r) = A + 2 * halfBits + 2 * (W * j + r) := by
          dsimp only [halfBits]; ring
        have h1 := hX (halfBlocks + j) (by rw [pow_succ]; omega) r hr (by rwa [heq1])
        rwa [show W * (k0 + (halfBlocks + j)) + r = W * (k0 + halfBlocks + j) + r by ring] at h1)
      hleft
    rwa [show A + 2 * halfBits + 2 * (W * 2 ^ k) = A + 2 * (W * 2 ^ (k + 1)) by
      dsimp only [halfBits, halfBlocks]; rw [pow_succ]; ring] at hright

private lemma checkSeg1_sound {lo w d acc acc' : ℕ}
    (hlo : 3 ≤ lo) (hlo_odd : lo % 2 = 1) (hw : w = 0 ∨ 2 ≤ w)
    (h2W : 2 * 2 ^ w ≤ lo) (hacc : AccOk lo acc)
    (hchk : checkSeg1 lo w d acc = acc') :
    AccOk (lo + 2 * (2 ^ w * 2 ^ d)) acc' := by
  rw [← hchk]
  unfold checkSeg1
  dsimp only
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, shiftLeft_one]
  set W := 2 ^ w
  set B := 2 ^ d
  set L := W * B
  set hi := lo + 2 * L
  set comp := sieveChunksK lo L hi oddPrimesChunks 0
  set X := Nat.xor (2 ^ L - 1) (Nat.land comp (2 ^ L - 1))
  exact treeStep1_sound Nat.one_le_two_pow d 0 lo (swarK L w X 0) (sumWeightedSwar L w X) acc
    hlo hlo_odd h2W
    (fun j hj => by
      have hjL : W * (j + 1) ≤ L := Nat.mul_le_mul_left W (by omega)
      have hc := PsiFinite.swarK_block L X w j hjL
      rw [Nat.and_two_pow_sub_one_eq_mod] at hc
      have hs := sumWeightedSwar_block (L := L) (X := X) hw hjL
      simp only [Nat.zero_add]
      exact ⟨hc, hs⟩)
    (fun j hj r hr hp => by
      have hidx : W * j + r < L := by
        have : W * j + W ≤ W * B := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left W (by omega)
        omega
      simpa only [Nat.zero_add] using prime_implies_mask_bit (hi := hi) hlo_odd hidx hp)
    hacc

private lemma treeStep2_succ (W maskW k A yc ys : ℕ) (s : St) :
    treeStep2 W maskW (k + 1) A yc ys s =
      Option.rec none
        (fun s1 => treeStep2 W maskW k (A + 2 * (W * 2 ^ k)) (yc >>> (W * 2 ^ k)) (ys >>> (W * 2 ^ k)) s1)
        (treeStep2 W maskW k A (yc &&& (2 ^ (W * 2 ^ k) - 1)) (ys &&& (2 ^ (W * 2 ^ k) - 1)) s) := by
  show Option.rec (motive := fun _ => Option St) none (fun s1 => brk (treeStep2 W maskW k _ _ _ s1))
    (brk (treeStep2 W maskW k _ _ _ _)) = _
  rw [PsiFinite.brk_eq]
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.land_eq, Nat.shiftRight_eq, shiftLeft_one]
  cases treeStep2 W maskW k A (yc &&& (2 ^ (W * 2 ^ k) - 1)) (ys &&& (2 ^ (W * 2 ^ k) - 1)) s
  · rfl
  · exact PsiFinite.brk_eq _

private lemma treeStep2_sound {W X : ℕ} (hW : 1 ≤ W) :
    ∀ d k0 A yc ys s s',
    46909074 ≤ A → A % 2 = 1 → 2 * W ≤ A →
    (∀ j < 2 ^ d, fld W yc j = cnt X (W * (k0 + j)) W ∧ fld W ys j = bitSum X (W * (k0 + j)) W) →
    (∀ j < 2 ^ d, ∀ r < W, (A + 2 * (W * j + r)).Prime → X.testBit (W * (k0 + j) + r) = true) →
    StOk A s →
    treeStep2 W (2 ^ W - 1) d A yc ys s = some s' →
    StOk (A + 2 * (W * 2 ^ d)) s' ∧ AxlerUpperOn A (A + 2 * (W * 2 ^ d)) := by
  intro d
  induction d with
  | zero =>
    intro k0 A yc ys s s' hA hAodd h2WA hfld hX hs hstep
    have h0 := hfld 0 (by norm_num)
    simp only [Nat.add_zero] at h0
    have hland_c : Nat.land yc (2 ^ W - 1) = cnt X (W * k0) W := by
      change yc &&& (2 ^ W - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod]
      simpa [fld] using h0.1
    have hland_s : Nat.land ys (2 ^ W - 1) = bitSum X (W * k0) W := by
      change ys &&& (2 ^ W - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod]
      simpa [fld] using h0.2
    change stepLog A (2 * W) s (s.acc + blockAdd A W (Nat.land yc _) (Nat.land ys _)) = some s' at hstep
    rw [hland_c, hland_s] at hstep
    have hblk := blockAdd_sound (by omega) hAodd hW h2WA (fun r hr hp => by
      have hp' : (A + 2 * (W * 0 + r)).Prime := by simpa using hp
      have := hX 0 (by norm_num) r hr hp'
      simpa using this)
    have hacc' : AccOk (A + 2 * W) (s.acc + blockAdd A W (cnt X (W * k0) W) (bitSum X (W * k0) W)) := by
      unfold AccOk
      have hsplit : (Finset.range (A + 2 * W)).filter Nat.Prime =
          (Finset.range A).filter Nat.Prime ∪ (Finset.Ico A (A + 2 * W)).filter Nat.Prime := by
        ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        constructor
        · rintro ⟨hp_lt, hp⟩
          by_cases hlt : p < A
          · exact Or.inl ⟨hlt, hp⟩
          · exact Or.inr ⟨⟨by omega, hp_lt⟩, hp⟩
        · rintro (⟨hlt, hp⟩ | ⟨⟨_, hlt⟩, hp⟩)
          · exact ⟨by omega, hp⟩
          · exact ⟨hlt, hp⟩
      have hdisj : Disjoint ((Finset.range A).filter Nat.Prime)
          ((Finset.Ico A (A + 2 * W)).filter Nat.Prime) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, mul_add]
      push_cast
      have hs1 := hs.1
      unfold AccOk at hs1
      linarith only [hs1, hblk]
    rw [pow_zero, mul_one]
    exact stepLog_sound hA (by omega) hs hacc' hstep
  | succ k ih =>
    intro k0 A yc ys s s' hA hAodd h2WA hfld hX hs hstep
    rw [treeStep2_succ] at hstep
    set halfBlocks := 2 ^ k
    set halfBits := W * halfBlocks
    cases hL : treeStep2 W (2 ^ W - 1) k A
        (yc &&& (2 ^ halfBits - 1)) (ys &&& (2 ^ halfBits - 1)) s with
    | none =>
      rw [hL] at hstep
      simp at hstep
    | some s1 =>
      rw [hL] at hstep
      dsimp only at hstep
      have ⟨hs1, hax1⟩ := ih k0 A (yc &&& (2 ^ halfBits - 1)) (ys &&& (2 ^ halfBits - 1)) s s1
        hA hAodd h2WA
        (fun j hj => by
          rw [fld_land_half hj, fld_land_half hj]
          exact hfld j (by rw [pow_succ]; omega))
        (fun j hj r hr hp => hX j (by rw [pow_succ]; omega) r hr hp)
        hs hL
      have ⟨hs2, hax2⟩ := ih (k0 + halfBlocks) (A + 2 * halfBits) (yc >>> halfBits) (ys >>> halfBits) s1 s'
        (by omega) (by rw [Nat.add_mul_mod_self_left]; exact hAodd) (by omega)
        (fun j hj => by
          rw [fld_shiftRight_half, fld_shiftRight_half, show k0 + halfBlocks + j = k0 + (halfBlocks + j) by ring]
          exact hfld (halfBlocks + j) (by rw [pow_succ]; omega))
        (fun j hj r hr hp => by
          have heq1 : A + 2 * (W * (halfBlocks + j) + r) = A + 2 * halfBits + 2 * (W * j + r) := by
            dsimp only [halfBits]; ring
          have h1 := hX (halfBlocks + j) (by rw [pow_succ]; omega) r hr (by rwa [heq1])
          rwa [show W * (k0 + (halfBlocks + j)) + r = W * (k0 + halfBlocks + j) + r by ring] at h1)
        hs1 hstep
      have heq_end : A + 2 * halfBits + 2 * (W * 2 ^ k) = A + 2 * (W * 2 ^ (k + 1)) := by
        dsimp only [halfBits, halfBlocks]; rw [pow_succ]; ring
      rw [heq_end] at hs2 hax2
      exact ⟨hs2, hax1.trans hax2⟩

private lemma checkSeg2_sound {lo w d : ℕ} {s s' : St}
    (hlo : 46909074 ≤ lo) (hlo_odd : lo % 2 = 1) (hw : w = 0 ∨ 2 ≤ w)
    (h2W : 2 * 2 ^ w ≤ lo) (hs : StOk lo s)
    (hchk : checkSeg2 lo w d s = some s') :
    StOk (lo + 2 * (2 ^ w * 2 ^ d)) s' ∧ AxlerUpperOn lo (lo + 2 * (2 ^ w * 2 ^ d)) := by
  unfold checkSeg2 at hchk
  dsimp only at hchk
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, shiftLeft_one] at hchk
  set W := 2 ^ w
  set B := 2 ^ d
  set L := W * B
  set hi := lo + 2 * L
  set comp := sieveChunksK lo L hi oddPrimesChunks 0
  set X := Nat.xor (2 ^ L - 1) (Nat.land comp (2 ^ L - 1))
  exact treeStep2_sound Nat.one_le_two_pow d 0 lo (swarK L w X 0) (sumWeightedSwar L w X) s s'
    hlo hlo_odd h2W
    (fun j hj => by
      have hjL : W * (j + 1) ≤ L := Nat.mul_le_mul_left W (by omega)
      have hc := PsiFinite.swarK_block L X w j hjL
      rw [Nat.and_two_pow_sub_one_eq_mod] at hc
      have hs := sumWeightedSwar_block (L := L) (X := X) hw hjL
      simp only [Nat.zero_add]
      exact ⟨hc, hs⟩)
    (fun j hj r hr hp => by
      have hidx : W * j + r < L := by
        have : W * j + W ≤ W * B := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left W (by omega)
        omega
      simpa only [Nat.zero_add] using prime_implies_mask_bit (hi := hi) hlo_odd hidx hp)
    hs hchk

-- ============================================================
-- 4. 17-digit certified anchor for log 46909074 and log(log 46909074)
-- ============================================================

private noncomputable def QK (u : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, (2 : ℝ) * u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)

private lemma QK_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (K : ℕ) :
    QK u K ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤ QK u K + (8 / 3 : ℝ) * u ^ (2 * K + 1) / (2 * K + 1 : ℝ) := by
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - QK t K
  let g_up : ℝ → ℝ := fun t => QK t K + (8 / 3 : ℝ) * t ^ (2 * K + 1) / (2 * K + 1 : ℝ) -
    Real.log ((1 + t) / (1 - t))
  have hQ_deriv : ∀ t : ℝ, HasDerivAt (fun s => QK s K)
      (∑ k ∈ Finset.range K, (2 : ℝ) * t ^ (2 * k)) t := by
    intro t
    have hd := HasDerivAt.sum (u := Finset.range K)
      (A := fun k s => (2 : ℝ) * s ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
      (A' := fun k => (2 : ℝ) * t ^ (2 * k))
      (fun k _ => by
        have h1 := (hasDerivAt_pow (2 * k + 1) t).const_mul (2 : ℝ)
        have h2 := h1.div_const ((2 * k + 1 : ℕ) : ℝ)
        refine h2.congr_deriv ?_
        have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]; push_cast; ring)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [QK, Finset.sum_apply])
  have hgeom : ∀ t : ℝ, t ≠ 1 → t ≠ -1 →
      (∑ k ∈ Finset.range K, (2 : ℝ) * t ^ (2 * k)) = 2 * (1 - t ^ (2 * K)) / (1 - t ^ 2) := by
    intro t ht1 htm1
    have hne : 1 - t ^ 2 ≠ 0 := by
      intro h; have : (1 - t) * (1 + t) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact ht1 (by linarith)
      · exact htm1 (by linarith)
    rw [eq_div_iff hne, ← Finset.mul_sum]
    have h1 : ∀ n : ℕ, (∑ k ∈ Finset.range n, (t ^ 2) ^ k) * (1 - t ^ 2) = 1 - (t ^ 2) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
    have h2 : ∑ k ∈ Finset.range K, t ^ (2 * k) = ∑ k ∈ Finset.range K, (t ^ 2) ^ k :=
      Finset.sum_congr rfl fun k _ => by rw [pow_mul]
    rw [h2, mul_assoc, h1 K, ← pow_mul]
  have hlog_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log ht1.ne'
    have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-(1 / (1 - t))) t := by
      have h0 : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      refine (h0.log ht2.ne').congr_deriv ?_; ring
    have hsub := hd1.sub hd2
    have hcongr : ∀ᶠ s in nhds t, Real.log ((1 + s) / (1 - s)) = Real.log (1 + s) - Real.log (1 - s) := by
      have hopen : Set.Ioo (-1 : ℝ) 1 ∈ nhds t := Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
      filter_upwards [hopen] with s hs
      exact Real.log_div (by linarith [hs.1]) (by linarith [hs.2])
    refine (hsub.congr_of_eventuallyEq hcongr).congr_deriv ?_
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [ht1.ne', ht2.ne', h1t2]; ring
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt f (2 * t ^ (2 * K) / (1 - t ^ 2)) t := by
    intro t ht
    have hd := (hlog_deriv t ht).sub (hQ_deriv t)
    refine hd.congr_deriv ?_
    rw [hgeom t (by linarith [ht.2]) (by linarith [ht.1])]
    ring
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g_up ((8 / 3 : ℝ) * t ^ (2 * K) - 2 * t ^ (2 * K) / (1 - t ^ 2)) t := by
    intro t ht
    have hpow_d : HasDerivAt (fun s : ℝ => (8 / 3 : ℝ) * s ^ (2 * K + 1) / (2 * K + 1 : ℝ))
        ((8 / 3 : ℝ) * t ^ (2 * K)) t := by
      have h1 := ((hasDerivAt_pow (2 * K + 1) t).const_mul (8 / 3 : ℝ)).div_const (2 * K + 1 : ℝ)
      refine h1.congr_deriv ?_
      have hne : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]; push_cast; ring
    have hd := ((hQ_deriv t).add hpow_d).sub (hlog_deriv t ht)
    refine hd.congr_deriv ?_
    rw [hgeom t (by linarith [ht.2]) (by linarith [ht.1])]
    ring
  have hf_mono : MonotoneOn f (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        have ht0 : 0 ≤ t := ht'.1
        rw [(hf_deriv t ht').deriv]
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        exact div_nonneg (by positivity) h1t.le)
  have hg_mono : MonotoneOn g_up (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        have ht0 : 0 ≤ t := ht'.1
        rw [(hg_deriv t ht').deriv]
        have h1t : (3 / 4 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        have hdiv : 2 * t ^ (2 * K) / (1 - t ^ 2) ≤ 2 * t ^ (2 * K) / (3 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h1t
        linarith only [hdiv])
  have hf0 : f 0 ≤ f u := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu⟩ hu0
  have hg0 : g_up 0 ≤ g_up u := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu⟩ hu0
  have hQ0 : QK 0 K = 0 := by unfold QK; simp
  dsimp only [f, g_up] at hf0 hg0
  simp only [add_zero, sub_zero, div_one, Real.log_one, hQ0, zero_pow (Nat.succ_ne_zero _),
    mul_zero, zero_div, sub_self, add_zero] at hf0 hg0
  exact ⟨by linarith only [hf0], by linarith only [hg0]⟩

private lemma anchor_log2_bounds :
    (6931471805599453094 : ℝ) / 10 ^ 19 ≤ Real.log 2 ∧
      Real.log 2 ≤ (6931471805599453095 : ℝ) / 10 ^ 19 := by
  have h := QK_bounds (u := 1 / 3) (by norm_num) (by norm_num) 19
  have h2 : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
  rw [h2] at h
  have hlo : (6931471805599453094 : ℝ) / 10 ^ 19 ≤ QK (1 / 3) 19 := by
    simp only [QK, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hhi : QK (1 / 3) 19 + (8 / 3 : ℝ) * (1 / 3 : ℝ) ^ (2 * 19 + 1) / (2 * (19 : ℝ) + 1) ≤
      (6931471805599453095 : ℝ) / 10 ^ 19 := by
    simp only [QK, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  exact ⟨hlo.trans h.1, h.2.trans hhi⟩

private lemma anchor_46909074_bounds :
    (17663721690182285015 : ℝ) ≤ (D : ℝ) * Real.log (46909074 : ℝ) ∧
      (D : ℝ) * Real.log (46909074 : ℝ) ≤ (17663721690182285054 : ℝ) ∧
      (2871512914206424500 : ℝ) ≤ (D : ℝ) * Real.log (Real.log (46909074 : ℝ)) := by
  have hDval : (D : ℝ) = (10 : ℝ) ^ (18 : ℕ) := by norm_num [D]
  have hDpos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have h2 := anchor_log2_bounds
  have hr := QK_bounds (u := (13354642 : ℝ) / 80463506) (by norm_num) (by norm_num) 12
  have hratio : (1 + (13354642 : ℝ) / 80463506) / (1 - (13354642 : ℝ) / 80463506) =
      (46909074 : ℝ) / (2 : ℝ) ^ (25 : ℕ) := by norm_num
  rw [hratio, Real.log_div (by norm_num) (by positivity), Real.log_pow] at hr
  norm_num only [Nat.cast_ofNat] at hr
  have hr_lo : (3350421761836523116 : ℝ) / 10 ^ 19 ≤ QK ((13354642 : ℝ) / 80463506) 12 := by
    simp only [QK, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hr_hi : QK ((13354642 : ℝ) / 80463506) 12 +
      (8 / 3 : ℝ) * ((13354642 : ℝ) / 80463506) ^ (2 * 12 + 1) / (2 * (12 : ℝ) + 1) ≤
      (3350421761836523117 : ℝ) / 10 ^ 19 := by
    simp only [QK, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hL_lo : (17663721690182285015 : ℝ) ≤ (D : ℝ) * Real.log (46909074 : ℝ) := by
    have : (17663721690182285015 : ℝ) / (10 : ℝ) ^ (18 : ℕ) ≤ Real.log (46909074 : ℝ) := by
      linarith only [h2.1, hr.1, hr_lo]
    rw [← hDval] at this
    rwa [div_le_iff₀' hDpos] at this
  have hL_hi : (D : ℝ) * Real.log (46909074 : ℝ) ≤ (17663721690182285054 : ℝ) := by
    have : Real.log (46909074 : ℝ) ≤ (17663721690182285054 : ℝ) / (10 : ℝ) ^ (18 : ℕ) := by
      linarith only [h2.2, hr.2, hr_hi]
    rw [← hDval] at this
    rwa [le_div_iff₀' hDpos] at this
  have hll := QK_bounds (u := (1663721690182285015 : ℝ) / 33663721690182285015)
    (by norm_num) (by norm_num) 6
  have hll_ratio : (1 + (1663721690182285015 : ℝ) / 33663721690182285015) /
      (1 - (1663721690182285015 : ℝ) / 33663721690182285015) =
      ((17663721690182285015 : ℝ) / (D : ℝ)) / (2 : ℝ) ^ (4 : ℕ) := by norm_num [D]
  rw [hll_ratio, Real.log_div (by norm_num [D]) (by positivity), Real.log_pow] at hll
  norm_num only [Nat.cast_ofNat] at hll
  have hll_lo : (98924191966643266 : ℝ) / 10 ^ 18 ≤
      QK ((1663721690182285015 : ℝ) / 33663721690182285015) 6 := by
    simp only [QK, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hLL_lo : (2871512914206424500 : ℝ) ≤ (D : ℝ) * Real.log (Real.log (46909074 : ℝ)) := by
    have hmono : Real.log ((17663721690182285015 : ℝ) / (D : ℝ)) ≤ Real.log (Real.log (46909074 : ℝ)) :=
      Real.log_le_log (by norm_num [D]) ((div_le_iff₀' hDpos).mpr hL_lo)
    have h1 : (2871512914206424500 : ℝ) / (10 : ℝ) ^ (18 : ℕ) ≤
        Real.log ((17663721690182285015 : ℝ) / (D : ℝ)) := by
      linarith only [h2.1, hll.1, hll_lo]
    rw [← hDval] at h1
    exact (div_le_iff₀' hDpos).mp (h1.trans hmono)
  exact ⟨hL_lo, hL_hi, hLL_lo⟩

private lemma acc_seed_3 : AccOk 3 500000000000000000 := by
  unfold AccOk
  have hflt : (Finset.range 3).filter Nat.Prime = {2} := by decide
  rw [hflt, Finset.sum_singleton]
  norm_num [D]

-- ============================================================
-- 5. Parallel kernel verification of Phase 1 (54 segs) & Phase 2 (109 segs)
-- ============================================================

private lemma p1_chunk_0 (h0 : AccOk 3 500000000000000000) : AccOk 7471107 3023208917976196679 := by
  have c1 : checkSeg1 3 0 16 500000000000000000 = 2728427930291632678 := by decide +kernel
  have h1 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inl rfl) (by norm_num) h0 c1
  have c2 : checkSeg1 131075 2 16 2728427930291632678 = 2856301692395851122 := by decide +kernel
  have h2 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1 c2
  have c3 : checkSeg1 655363 2 16 2856301692395851122 = 2899255460197983574 := by decide +kernel
  have h3 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2 c3
  have c4 : checkSeg1 1179651 4 15 2899255460197983574 = 2943710438678485889 := by decide +kernel
  have h4 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3 c4
  have c5 : checkSeg1 2228227 4 15 2943710438678485889 = 2969756954617929350 := by decide +kernel
  have h5 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4 c5
  have c6 : checkSeg1 3276803 4 15 2969756954617929350 = 2988060682215755533 := by decide +kernel
  have h6 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5 c6
  have c7 : checkSeg1 4325379 4 15 2988060682215755533 = 3002180918460370906 := by decide +kernel
  have h7 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6 c7
  have c8 : checkSeg1 5373955 4 15 3002180918460370906 = 3013601909164031585 := by decide +kernel
  have h8 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7 c8
  have c9 : checkSeg1 6422531 4 15 3013601909164031585 = 3023208917976196679 := by decide +kernel
  have h9 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8 c9
  exact h9

private lemma p1_chunk_1 (h0 : AccOk 7471107 3023208917976196679) : AccOk 16908291 3073517344191382288 := by
  have c1 : checkSeg1 7471107 4 15 3023208917976196679 = 3031467192501962245 := by decide +kernel
  have h1 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg1 8519683 4 15 3031467192501962245 = 3038713715042698517 := by decide +kernel
  have h2 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1 c2
  have c3 : checkSeg1 9568259 4 15 3038713715042698517 = 3045160823796781992 := by decide +kernel
  have h3 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2 c3
  have c4 : checkSeg1 10616835 4 15 3045160823796781992 = 3050971605192750037 := by decide +kernel
  have h4 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3 c4
  have c5 : checkSeg1 11665411 4 15 3050971605192750037 = 3056247655940797122 := by decide +kernel
  have h5 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4 c5
  have c6 : checkSeg1 12713987 4 15 3056247655940797122 = 3061073603397050545 := by decide +kernel
  have h6 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5 c6
  have c7 : checkSeg1 13762563 4 15 3061073603397050545 = 3065534005570326511 := by decide +kernel
  have h7 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6 c7
  have c8 : checkSeg1 14811139 4 15 3065534005570326511 = 3069665030922490508 := by decide +kernel
  have h8 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7 c8
  have c9 : checkSeg1 15859715 4 15 3069665030922490508 = 3073517344191382288 := by decide +kernel
  have h9 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8 c9
  exact h9

private lemma p1_chunk_2 (h0 : AccOk 16908291 3073517344191382288) : AccOk 26345475 3099811138473431771 := by
  have c1 : checkSeg1 16908291 6 13 3073517344191382288 = 3077132178490018807 := by decide +kernel
  have h1 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg1 17956867 6 13 3077132178490018807 = 3080521031502159790 := by decide +kernel
  have h2 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1 c2
  have c3 : checkSeg1 19005443 6 13 3080521031502159790 = 3083720665158603136 := by decide +kernel
  have h3 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2 c3
  have c4 : checkSeg1 20054019 6 13 3083720665158603136 = 3086744058933895184 := by decide +kernel
  have h4 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3 c4
  have c5 : checkSeg1 21102595 6 13 3086744058933895184 = 3089616994536563675 := by decide +kernel
  have h5 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4 c5
  have c6 : checkSeg1 22151171 6 13 3089616994536563675 = 3092344608491024852 := by decide +kernel
  have h6 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5 c6
  have c7 : checkSeg1 23199747 6 13 3092344608491024852 = 3094947902010835111 := by decide +kernel
  have h7 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6 c7
  have c8 : checkSeg1 24248323 6 13 3094947902010835111 = 3097430725453236269 := by decide +kernel
  have h8 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7 c8
  have c9 : checkSeg1 25296899 6 13 3097430725453236269 = 3099811138473431771 := by decide +kernel
  have h9 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8 c9
  exact h9

private lemma p1_chunk_3 (h0 : AccOk 26345475 3099811138473431771) : AccOk 35782659 3117569871473373137 := by
  have c1 : checkSeg1 26345475 6 13 3099811138473431771 = 3102094268139371769 := by decide +kernel
  have h1 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg1 27394051 6 13 3102094268139371769 = 3104287064812688242 := by decide +kernel
  have h2 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1 c2
  have c3 : checkSeg1 28442627 6 13 3104287064812688242 = 3106391277204248733 := by decide +kernel
  have h3 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2 c3
  have c4 : checkSeg1 29491203 6 13 3106391277204248733 = 3108426186847628662 := by decide +kernel
  have h4 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3 c4
  have c5 : checkSeg1 30539779 6 13 3108426186847628662 = 3110380450325678054 := by decide +kernel
  have h5 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4 c5
  have c6 : checkSeg1 31588355 6 13 3110380450325678054 = 3112271697610395581 := by decide +kernel
  have h6 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5 c6
  have c7 : checkSeg1 32636931 6 13 3112271697610395581 = 3114097422257725293 := by decide +kernel
  have h7 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6 c7
  have c8 : checkSeg1 33685507 6 13 3114097422257725293 = 3115857877560571494 := by decide +kernel
  have h8 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7 c8
  have c9 : checkSeg1 34734083 6 13 3115857877560571494 = 3117569871473373137 := by decide +kernel
  have h9 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8 c9
  exact h9

private lemma p1_chunk_4 (h0 : AccOk 35782659 3117569871473373137) : AccOk 45219843 3130938364071031695 := by
  have c1 : checkSeg1 35782659 6 13 3117569871473373137 = 3119227937790241940 := by decide +kernel
  have h1 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg1 36831235 6 13 3119227937790241940 = 3120836969909293970 := by decide +kernel
  have h2 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1 c2
  have c3 : checkSeg1 37879811 6 13 3120836969909293970 = 3122405536215913825 := by decide +kernel
  have h3 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2 c3
  have c4 : checkSeg1 38928387 6 13 3122405536215913825 = 3123926531835008635 := by decide +kernel
  have h4 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3 c4
  have c5 : checkSeg1 39976963 6 13 3123926531835008635 = 3125405070767575053 := by decide +kernel
  have h5 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4 c5
  have c6 : checkSeg1 41025539 6 13 3125405070767575053 = 3126839613548517420 := by decide +kernel
  have h6 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5 c6
  have c7 : checkSeg1 42074115 6 13 3126839613548517420 = 3128240624495545582 := by decide +kernel
  have h7 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6 c7
  have c8 : checkSeg1 43122691 6 13 3128240624495545582 = 3129605269258522238 := by decide +kernel
  have h8 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7 c8
  have c9 : checkSeg1 44171267 6 13 3129605269258522238 = 3130938364071031695 := by decide +kernel
  have h9 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8 c9
  exact h9

private lemma p1_chunk_5 (h0 : AccOk 45219843 3130938364071031695) : AccOk 46909075 3133021124731242950 := by
  have c1 : checkSeg1 45219843 6 13 3130938364071031695 = 3132241212352389826 := by decide +kernel
  have h1 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg1 46268419 6 12 3132241212352389826 = 3132879548498844983 := by decide +kernel
  have h2 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1 c2
  have c3 : checkSeg1 46792707 6 9 3132879548498844983 = 3132958800552915455 := by decide +kernel
  have h3 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2 c3
  have c4 : checkSeg1 46858243 6 8 3132958800552915455 = 3132998374160606899 := by decide +kernel
  have h4 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3 c4
  have c5 : checkSeg1 46891011 6 7 3132998374160606899 = 3133019099502004123 := by decide +kernel
  have h5 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4 c5
  have c6 : checkSeg1 46907395 6 3 3133019099502004123 = 3133020250693817264 := by decide +kernel
  have h6 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5 c6
  have c7 : checkSeg1 46908419 6 2 3133020250693817264 = 3133020911552539781 := by decide +kernel
  have h7 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6 c7
  have c8 : checkSeg1 46908931 6 0 3133020911552539781 = 3133021082095565030 := by decide +kernel
  have h8 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7 c8
  have c9 : checkSeg1 46909059 2 1 3133021082095565030 = 3133021124731242950 := by decide +kernel
  have h9 := checkSeg1_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8 c9
  exact h9

private lemma acc_at_46909075 : AccOk 46909075 3133021124731242950 := by
  have h := acc_seed_3
  have h := p1_chunk_0 h
  have h := p1_chunk_1 h
  have h := p1_chunk_2 h
  have h := p1_chunk_3 h
  have h := p1_chunk_4 h
  have h := p1_chunk_5 h
  exact h

private lemma st_at_46909075 :
    StOk 46909075 ⟨3133021124731242950, 17663721711500122196, 2871512915413295694⟩ ∧ AxlerUpperOn 46909074 46909075 := by
  have hacc46 : AccOk 46909074 3133021124731242950 := by
    have h47 := acc_at_46909075
    unfold AccOk at h47 ⊢
    have hsub : (Finset.range 46909074).filter Nat.Prime ⊆ (Finset.range 46909075).filter Nat.Prime :=
      Finset.filter_subset_filter Nat.Prime (Finset.range_mono (by omega))
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      hsub (fun p _ _ => by positivity)
    have hDr : (0 : ℝ) < (D : ℝ) := by norm_num [D]
    linarith only [h47, mul_le_mul_of_nonneg_left hs hDr.le]
  have hanc := anchor_46909074_bounds
  have hst46 : StOk 46909074 ⟨3133021124731242950, 17663721690182285054, 2871512914206424500⟩ :=
    ⟨hacc46, hanc.2.1, by norm_num, hanc.2.2⟩
  have hchk : stepLog 46909074 1 ⟨3133021124731242950, 17663721690182285054, 2871512914206424500⟩ 3133021124731242950 =
      some ⟨3133021124731242950, 17663721711500122196, 2871512915413295694⟩ := by decide +kernel
  have heq47 : 46909074 + 1 = 46909075 := by norm_num
  have hacc47 : AccOk (46909074 + 1) 3133021124731242950 := by rw [heq47]; exact acc_at_46909075
  have hres := stepLog_sound (A := 46909074) (h := 1) le_rfl (by norm_num) hst46 hacc47 hchk
  rwa [heq47] at hres

private lemma p2_chunk_0 (h0 : StOk 46909075 ⟨3133021124731242950, 17663721711500122196, 2871512915413295694⟩) :
    StOk 56362643 ⟨3143357294814401976, 17847317409444189028, 2881853196527206698⟩ ∧ AxlerUpperOn 46909075 56362643 := by
  have c1 : checkSeg2 46909075 0 13 ⟨3133021124731242950, 17663721711500122196, 2871512915413295694⟩ = some ⟨3133040264780826569, 17664070921962784114, 2871532685142967532⟩ := by decide +kernel
  have h1 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inl rfl) (by norm_num) h0 c1
  have c2 : checkSeg2 46925459 4 15 ⟨3133040264780826569, 17664070921962784114, 2871532685142967532⟩ = some ⟨3134288753793445146, 17686170492472711574, 2872783005652898992⟩ := by decide +kernel
  have h2 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1.1 c2
  have c3 : checkSeg2 47974035 6 13 ⟨3134288753793445146, 17686170492472711574, 2872783005652898992⟩ = some ⟨3135507555552503068, 17707792234614657800, 2874004779912144423⟩ := by decide +kernel
  have h3 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2.1 c3
  have c4 : checkSeg2 49022611 6 13 ⟨3135507555552503068, 17707792234614657800, 2874004779912144423⟩ = some ⟨3136704118661393465, 17728956354170436964, 2875199251503069660⟩ := by decide +kernel
  have h4 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3.1 c4
  have c5 : checkSeg2 50071187 6 13 ⟨3136704118661393465, 17728956354170436964, 2875199251503069660⟩ = some ⟨3137872970775340841, 17749681821425661963, 2876367585151711156⟩ := by decide +kernel
  have h5 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4.1 c5
  have c6 : checkSeg2 51119763 6 13 ⟨3137872970775340841, 17749681821425661963, 2876367585151711156⟩ = some ⟨3139016435837118941, 17769986450987896894, 2877510873228260060⟩ := by decide +kernel
  have h6 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5.1 c6
  have c7 : checkSeg2 52168339 6 13 ⟨3139016435837118941, 17769986450987896894, 2877510873228260060⟩ = some ⟨3140135435159811506, 17789886993793925928, 2878630141593578415⟩ := by decide +kernel
  have h7 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6.1 c7
  have c8 : checkSeg2 53216915 6 13 ⟨3140135435159811506, 17789886993793925928, 2878630141593578415⟩ = some ⟨3141229407685087689, 17809399220139175235, 2879726354868377652⟩ := by decide +kernel
  have h8 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7.1 c8
  have c9 : checkSeg2 54265491 6 13 ⟨3141229407685087689, 17809399220139175235, 2879726354868377652⟩ = some ⟨3142302976402682576, 17828537994760440218, 2880800421192034552⟩ := by decide +kernel
  have h9 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8.1 c9
  have c10 : checkSeg2 55314067 8 11 ⟨3142302976402682576, 17828537994760440218, 2880800421192034552⟩ = some ⟨3143357294814401976, 17847317409444189028, 2881853196527206698⟩ := by decide +kernel
  have h10 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h9.1 c10
  exact ⟨h10.1, (((((((((h1.2).trans h2.2).trans h3.2).trans h4.2).trans h5.2).trans h6.2).trans h7.2).trans h8.2).trans h9.2).trans h10.2⟩

private lemma p2_chunk_1 (h0 : StOk 56362643 ⟨3143357294814401976, 17847317409444189028, 2881853196527206698⟩) :
    StOk 66848403 ⟨3152870979442631327, 18017938954967549703, 2891367815265968643⟩ ∧ AxlerUpperOn 56362643 66848403 := by
  have c1 : checkSeg2 56362643 8 11 ⟨3143357294814401976, 17847317409444189028, 2881853196527206698⟩ = some ⟨3144391449706591739, 17865750648698036072, 2882885488566809836⟩ := by decide +kernel
  have h1 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg2 57411219 8 11 ⟨3144391449706591739, 17865750648698036072, 2882885488566809836⟩ = some ⟨3145401420734358286, 17883850244496058872, 2883898060282891457⟩ := by decide +kernel
  have h2 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1.1 c2
  have c3 : checkSeg2 58459795 8 11 ⟨3145401420734358286, 17883850244496058872, 2883898060282891457⟩ = some ⟨3146394410905016501, 17901628060384181390, 2884891633152656017⟩ := by decide +kernel
  have h3 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2.1 c3
  have c4 : checkSeg2 59508371 8 11 ⟨3146394410905016501, 17901628060384181390, 2884891633152656017⟩ = some ⟨3147369795211996653, 17919095338187623780, 2885866890101144587⟩ := by decide +kernel
  have h4 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3.1 c4
  have c5 : checkSeg2 60556947 8 11 ⟨3147369795211996653, 17919095338187623780, 2885866890101144587⟩ = some ⟨3148326340075761251, 17936262740708604738, 2886824478188264324⟩ := by decide +kernel
  have h5 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4.1 c5
  have c6 : checkSeg2 61605523 8 11 ⟨3148326340075761251, 17936262740708604738, 2886824478188264324⟩ = some ⟨3149266165675746579, 17953140390820408515, 2887765011066320785⟩ := by decide +kernel
  have h6 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5.1 c6
  have c7 : checkSeg2 62654099 8 11 ⟨3149266165675746579, 17953140390820408515, 2887765011066320785⟩ = some ⟨3150191272749416085, 17969737907316737991, 2888689071231138419⟩ := by decide +kernel
  have h7 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6.1 c7
  have c8 : checkSeg2 63702675 8 11 ⟨3150191272749416085, 17969737907316737991, 2888689071231138419⟩ = some ⟨3151099127458440297, 17986064437834247812, 2889597212087195864⟩ := by decide +kernel
  have h8 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7.1 c8
  have c9 : checkSeg2 64751251 8 11 ⟨3151099127458440297, 17986064437834247812, 2889597212087195864⟩ = some ⟨3151990570831854665, 18002128689130399441, 2890489959844883280⟩ := by decide +kernel
  have h9 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8.1 c9
  have c10 : checkSeg2 65799827 8 11 ⟨3151990570831854665, 18002128689130399441, 2890489959844883280⟩ = some ⟨3152870979442631327, 18017938954967549703, 2891367815265968643⟩ := by decide +kernel
  have h10 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h9.1 c10
  exact ⟨h10.1, (((((((((h1.2).trans h2.2).trans h3.2).trans h4.2).trans h5.2).trans h6.2).trans h7.2).trans h8.2).trans h9.2).trans h10.2⟩

private lemma p2_chunk_2 (h0 : StOk 66848403 ⟨3152870979442631327, 18017938954967549703, 2891367815265968643⟩) :
    StOk 77334163 ⟨3160925872307480418, 18163647871650669945, 2899422143329701051⟩ ∧ AxlerUpperOn 66848403 77334163 := by
  have c1 : checkSeg2 66848403 8 11 ⟨3152870979442631327, 18017938954967549703, 2891367815265968643⟩ = some ⟨3153736039129108415, 18033503141826843634, 2892231255271591889⟩ := by decide +kernel
  have h1 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg2 67896979 8 11 ⟨3153736039129108415, 18033503141826843634, 2892231255271591889⟩ = some ⟨3154584030675000288, 18048828792651494388, 2893080734425555794⟩ := by decide +kernel
  have h2 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1.1 c2
  have c3 : checkSeg2 68945555 8 11 ⟨3154584030675000288, 18048828792651494388, 2893080734425555794⟩ = some ⟨3155420373953984840, 18063923108797942029, 2893916686304321851⟩ := by decide +kernel
  have h3 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2.1 c3
  have c4 : checkSeg2 69994131 8 11 ⟨3155420373953984840, 18063923108797942029, 2893916686304321851⟩ = some ⟨3156242934880282934, 18078792970354801271, 2894739524763921352⟩ := by decide +kernel
  have h4 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3.1 c4
  have c5 : checkSeg2 71042707 8 11 ⟨3156242934880282934, 18078792970354801271, 2894739524763921352⟩ = some ⟨3157053870643145879, 18093444954973105649, 2895549645112935981⟩ := by decide +kernel
  have h5 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4.1 c5
  have c6 : checkSeg2 72091283 8 11 ⟨3157053870643145879, 18093444954973105649, 2895549645112935981⟩ = some ⟨3157852880438380249, 18107885355336846410, 2896347425199768286⟩ := by decide +kernel
  have h6 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5.1 c6
  have c7 : checkSeg2 73139859 8 11 ⟨3157852880438380249, 18107885355336846410, 2896347425199768286⟩ = some ⟨3158637241100467592, 18122120195389950493, 2897133226421596195⟩ := by decide +kernel
  have h7 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6.1 c7
  have c8 : checkSeg2 74188435 8 11 ⟨3158637241100467592, 18122120195389950493, 2897133226421596195⟩ = some ⟨3159411588198431967, 18136155245424428281, 2897907394661673659⟩ := by decide +kernel
  have h8 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7.1 c8
  have c9 : checkSeg2 75237011 8 11 ⟨3159411588198431967, 18136155245424428281, 2897907394661673659⟩ = some ⟨3160175374838204757, 18149996036124275104, 2898670261160987293⟩ := by decide +kernel
  have h9 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8.1 c9
  have c10 : checkSeg2 76285587 8 11 ⟨3160175374838204757, 18149996036124275104, 2898670261160987293⟩ = some ⟨3160925872307480418, 18163647871650669945, 2899422143329701051⟩ := by decide +kernel
  have h10 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h9.1 c10
  exact ⟨h10.1, (((((((((h1.2).trans h2.2).trans h3.2).trans h4.2).trans h5.2).trans h6.2).trans h7.2).trans h8.2).trans h9.2).trans h10.2⟩

private lemma p2_chunk_3 (h0 : StOk 77334163 ⟨3160925872307480418, 18163647871650669945, 2899422143329701051⟩) :
    StOk 87819923 ⟨3167899299452006150, 18290800843855558247, 2906398141983074074⟩ ∧ AxlerUpperOn 77334163 87819923 := by
  have c1 : checkSeg2 77334163 8 11 ⟨3160925872307480418, 18163647871650669945, 2899422143329701051⟩ = some ⟨3161666153818002944, 18177115841845949228, 2900163345503302143⟩ := by decide +kernel
  have h1 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg2 78382739 8 11 ⟨3161666153818002944, 18177115841845949228, 2900163345503302143⟩ = some ⟨3162396741606994012, 18190404833626625987, 2900894159647903524⟩ := by decide +kernel
  have h2 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1.1 c2
  have c3 : checkSeg2 79431315 8 11 ⟨3162396741606994012, 18190404833626625987, 2900894159647903524⟩ = some ⟨3163116983455576258, 18203519541629272761, 2901614866018742706⟩ := by decide +kernel
  have h3 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2.1 c3
  have c4 : checkSeg2 80479891 8 11 ⟨3163116983455576258, 18203519541629272761, 2901614866018742706⟩ = some ⟨3163829919779377572, 18216464478167302930, 2902325733775549102⟩ := by decide +kernel
  have h4 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3.1 c4
  have c5 : checkSeg2 81528467 8 11 ⟨3163829919779377572, 18216464478167302930, 2902325733775549102⟩ = some ⟨3164530564905859272, 18229243982551493373, 2903027021558120587⟩ := by decide +kernel
  have h5 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4.1 c5
  have c6 : checkSeg2 82577043 8 11 ⟨3164530564905859272, 18229243982551493373, 2903027021558120587⟩ = some ⟨3165222252076201524, 18241862229822423271, 2903718978025151656⟩ := by decide +kernel
  have h6 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5.1 c6
  have c7 : checkSeg2 83625619 8 11 ⟨3165222252076201524, 18241862229822423271, 2903718978025151656⟩ = some ⟨3165904476289750028, 18254323238938801300, 2904401842359088643⟩ := by decide +kernel
  have h7 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6.1 c7
  have c8 : checkSeg2 84674195 8 11 ⟨3165904476289750028, 18254323238938801300, 2904401842359088643⟩ = some ⟨3166577594635482222, 18266630880461865019, 2905075844739545750⟩ := by decide +kernel
  have h8 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7.1 c8
  have c9 : checkSeg2 85722771 8 11 ⟨3166577594635482222, 18266630880461865019, 2905075844739545750⟩ = some ⟨3167243344506466559, 18278788883772615308, 2905741206787598404⟩ := by decide +kernel
  have h9 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8.1 c9
  have c10 : checkSeg2 86771347 8 11 ⟨3167243344506466559, 18278788883772615308, 2905741206787598404⟩ = some ⟨3167899299452006150, 18290800843855558247, 2906398141983074074⟩ := by decide +kernel
  have h10 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h9.1 c10
  exact ⟨h10.1, (((((((((h1.2).trans h2.2).trans h3.2).trans h4.2).trans h5.2).trans h6.2).trans h7.2).trans h8.2).trans h9.2).trans h10.2⟩

private lemma p2_chunk_4 (h0 : StOk 87819923 ⟨3167899299452006150, 18290800843855558247, 2906398141983074074⟩) :
    StOk 98305683 ⟨3174048075464797900, 18403594604750314709, 2912545882193160176⟩ ∧ AxlerUpperOn 87819923 98305683 := by
  have c1 : checkSeg2 87819923 8 11 ⟨3167899299452006150, 18290800843855558247, 2906398141983074074⟩ = some ⟨3168548896684250566, 18302670227679828438, 2907046856056782473⟩ := by decide +kernel
  have h1 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg2 88868499 8 11 ⟨3168548896684250566, 18302670227679828438, 2907046856056782473⟩ = some ⟨3169188034903155681, 18314400380206032095, 2907687547359466905⟩ := by decide +kernel
  have h2 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1.1 c2
  have c3 : checkSeg2 89917075 8 11 ⟨3169188034903155681, 18314400380206032095, 2907687547359466905⟩ = some ⟨3169822276414968014, 18325994530044848859, 2908320407209112323⟩ := by decide +kernel
  have h3 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2.1 c3
  have c4 : checkSeg2 90965651 8 11 ⟨3169822276414968014, 18325994530044848859, 2908320407209112323⟩ = some ⟨3170447151196051529, 18337455794791341554, 2908945620218113246⟩ := by decide +kernel
  have h4 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3.1 c4
  have c5 : checkSeg2 92014227 8 11 ⟨3170447151196051529, 18337455794791341554, 2908945620218113246⟩ = some ⟨3171063975599945033, 18348787186057023480, 2909563364601684694⟩ := by decide +kernel
  have h5 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4.1 c5
  have c6 : checkSeg2 93062803 8 11 ⟨3171063975599945033, 18348787186057023480, 2909563364601684694⟩ = some ⟨3171675343438345286, 18359991614220003060, 2910173812468789508⟩ := by decide +kernel
  have h6 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5.1 c6
  have c7 : checkSeg2 94111379 8 11 ⟨3171675343438345286, 18359991614220003060, 2910173812468789508⟩ = some ⟨3172278795862164332, 18371071892911950267, 2910777130096756215⟩ := by decide +kernel
  have h7 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6.1 c7
  have c8 : checkSeg2 95159955 8 11 ⟨3172278795862164332, 18371071892911950267, 2910777130096756215⟩ = some ⟨3172875299057787962, 18382030743259190017, 2911373478190670572⟩ := by decide +kernel
  have h8 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7.1 c8
  have c9 : checkSeg2 96208531 8 11 ⟨3172875299057787962, 18382030743259190017, 2911373478190670572⟩ = some ⟨3173464568892139898, 18392870797893915703, 2911963012128540593⟩ := by decide +kernel
  have h9 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8.1 c9
  have c10 : checkSeg2 97257107 8 11 ⟨3173464568892139898, 18392870797893915703, 2911963012128540593⟩ = some ⟨3174048075464797900, 18403594604750314709, 2912545882193160176⟩ := by decide +kernel
  have h10 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h9.1 c10
  exact ⟨h10.1, (((((((((h1.2).trans h2.2).trans h3.2).trans h4.2).trans h5.2).trans h6.2).trans h7.2).trans h8.2).trans h9.2).trans h10.2⟩

private lemma p2_chunk_5 (h0 : StOk 98305683 ⟨3174048075464797900, 18403594604750314709, 2912545882193160176⟩) :
    StOk 108791443 ⟨3179542332213274422, 18504945699878443657, 2918037895587934459⟩ ∧ AxlerUpperOn 98305683 108791443 := by
  have c1 : checkSeg2 98305683 8 11 ⟨3174048075464797900, 18403594604750314709, 2912545882193160176⟩ = some ⟨3174623032143234188, 18414204630659299025, 2913122233791526164⟩ := by decide +kernel
  have h1 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg2 99354259 8 11 ⟨3174623032143234188, 18414204630659299025, 2913122233791526164⟩ = some ⟨3175193431703040197, 18424703264754528283, 2913692207662600807⟩ := by decide +kernel
  have h2 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1.1 c2
  have c3 : checkSeg2 100402835 8 11 ⟨3175193431703040197, 18424703264754528283, 2913692207662600807⟩ = some ⟨3175757116788183337, 18435092821701489173, 2914255940074153217⟩ := by decide +kernel
  have h3 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2.1 c3
  have c4 : checkSeg2 101451411 8 11 ⟨3175757116788183337, 18435092821701489173, 2914255940074153217⟩ = some ⟨3176316260206002889, 18445375544760548622, 2914813563009360729⟩ := by decide +kernel
  have h4 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3.1 c4
  have c5 : checkSeg2 102499987 8 11 ⟨3176316260206002889, 18445375544760548622, 2914813563009360729⟩ = some ⟨3176867493131918872, 18455553608694120363, 2915365204343801264⟩ := by decide +kernel
  have h5 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4.1 c5
  have c6 : checkSeg2 103548563 8 11 ⟨3176867493131918872, 18455553608694120363, 2915365204343801264⟩ = some ⟨3177414362635628802, 18465629122527369005, 2915910988013423693⟩ := by decide +kernel
  have h6 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5.1 c6
  have c7 : checkSeg2 104597139 8 11 ⟨3177414362635628802, 18465629122527369005, 2915910988013423693⟩ = some ⟨3177953515437856309, 18475604132171218113, 2916451034174041399⟩ := by decide +kernel
  have h7 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6.1 c7
  have c8 : checkSeg2 105645715 8 11 ⟨3177953515437856309, 18475604132171218113, 2916451034174041399⟩ = some ⟨3178487963316406638, 18485480622915822095, 2916985459352856408⟩ := by decide +kernel
  have h8 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7.1 c8
  have c9 : checkSeg2 106694291 8 11 ⟨3178487963316406638, 18485480622915822095, 2916985459352856408⟩ = some ⟨3179017778356237153, 18495260521802103837, 2917514376592486390⟩ := by decide +kernel
  have h9 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8.1 c9
  have c10 : checkSeg2 107742867 8 11 ⟨3179017778356237153, 18495260521802103837, 2917514376592486390⟩ = some ⟨3179542332213274422, 18504945699878443657, 2918037895587934459⟩ := by decide +kernel
  have h10 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h9.1 c10
  exact ⟨h10.1, (((((((((h1.2).trans h2.2).trans h3.2).trans h4.2).trans h5.2).trans h6.2).trans h7.2).trans h8.2).trans h9.2).trans h10.2⟩

private lemma p2_chunk_6 (h0 : StOk 108791443 ⟨3179542332213274422, 18504945699878443657, 2918037895587934459⟩) :
    StOk 119277203 ⟨3184498601868293240, 18596963445466342025, 2922998164722462457⟩ ∧ AxlerUpperOn 108791443 119277203 := by
  have c1 : checkSeg2 108791443 8 11 ⟨3179542332213274422, 18504945699878443657, 2918037895587934459⟩ = some ⟨3180061031982163568, 18514537974349130198, 2918556122816912191⟩ := by decide +kernel
  have h1 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg2 109840019 8 11 ⟨3180061031982163568, 18514537974349130198, 2918556122816912191⟩ = some ⟨3180573158746467758, 18524039110620743719, 2919069161663898159⟩ := by decide +kernel
  have h2 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1.1 c2
  have c3 : checkSeg2 110888595 8 11 ⟨3180573158746467758, 18524039110620743719, 2919069161663898159⟩ = some ⟨3181080107299312508, 18533450824252235741, 2919577112538289609⟩ := by decide +kernel
  have h3 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2.1 c3
  have c4 : checkSeg2 111937171 8 11 ⟨3181080107299312508, 18533450824252235741, 2919577112538289609⟩ = some ⟨3181583886518940511, 18542774782814093312, 2920080072986980882⟩ := by decide +kernel
  have h4 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3.1 c4
  have c5 : checkSeg2 112985747 8 11 ⟨3181583886518940511, 18542774782814093312, 2920080072986980882⟩ = some ⟨3182080669868263633, 18552012607661626684, 2920578137801680466⟩ := by decide +kernel
  have h5 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4.1 c5
  have c6 : checkSeg2 114034323 8 11 ⟨3182080669868263633, 18552012607661626684, 2920578137801680466⟩ = some ⟨3182573808247294859, 18561165875627097171, 2921071399121258580⟩ := by decide +kernel
  have h6 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5.1 c6
  have c7 : checkSeg2 115082899 8 11 ⟨3182573808247294859, 18561165875627097171, 2921071399121258580⟩ = some ⟨3183062753962442086, 18570236120635102471, 2921559946529398564⟩ := by decide +kernel
  have h7 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6.1 c7
  have c8 : checkSeg2 116131475 8 11 ⟨3183062753962442086, 18570236120635102471, 2921559946529398564⟩ = some ⟨3183546265557288008, 18579224835245358071, 2922043867147807473⟩ := by decide +kernel
  have h8 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7.1 c8
  have c9 : checkSeg2 117180051 8 11 ⟨3183546265557288008, 18579224835245358071, 2922043867147807473⟩ = some ⟨3184025629908220267, 18588133472126756036, 2922523245725226033⟩ := by decide +kernel
  have h9 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8.1 c9
  have c10 : checkSeg2 118228627 8 11 ⟨3184025629908220267, 18588133472126756036, 2922523245725226033⟩ = some ⟨3184498601868293240, 18596963445466342025, 2922998164722462457⟩ := by decide +kernel
  have h10 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h9.1 c10
  exact ⟨h10.1, (((((((((h1.2).trans h2.2).trans h3.2).trans h4.2).trans h5.2).trans h6.2).trans h7.2).trans h8.2).trans h9.2).trans h10.2⟩

private lemma p2_chunk_7 (h0 : StOk 119277203 ⟨3184498601868293240, 18596963445466342025, 2922998164722462457⟩) :
    StOk 129762963 ⟨3189022136214753271, 18681222822315540937, 2927518735884119628⟩ ∧ AxlerUpperOn 119277203 129762963 := by
  have c1 : checkSeg2 119277203 8 11 ⟨3184498601868293240, 18596963445466342025, 2922998164722462457⟩ = some ⟨3184969911030284133, 18605716132316628706, 2923468704393660964⟩ := by decide +kernel
  have h1 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg2 120325779 8 11 ⟨3184969911030284133, 18605716132316628706, 2923468704393660964⟩ = some ⟨3185435513594016736, 18614392873884455832, 2923934942864003217⟩ := by decide +kernel
  have h2 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1.1 c2
  have c3 : checkSeg2 121374355 8 11 ⟨3185435513594016736, 18614392873884455832, 2923934942864003217⟩ = some ⟨3185896893547722285, 18622994976764413978, 2924396956204028315⟩ := by decide +kernel
  have h3 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2.1 c3
  have c4 : checkSeg2 122422931 8 11 ⟨3185896893547722285, 18622994976764413978, 2924396956204028315⟩ = some ⟨3186355464334886523, 18631523714119668865, 2924854818500746276⟩ := by decide +kernel
  have h4 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3.1 c4
  have c5 : checkSeg2 123471507 8 11 ⟨3186355464334886523, 18631523714119668865, 2924854818500746276⟩ = some ⟨3186810053320931467, 18639980326812855547, 2925308601925709198⟩ := by decide +kernel
  have h5 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4.1 c5
  have c6 : checkSeg2 124520083 8 11 ⟨3186810053320931467, 18639980326812855547, 2925308601925709198⟩ = some ⟨3187259328185359153, 18648366024489554008, 2925758376800194983⟩ := by decide +kernel
  have h6 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5.1 c6
  have c7 : checkSeg2 125568659 8 11 ⟨3187259328185359153, 18648366024489554008, 2925758376800194983⟩ = some ⟨3187706192422225974, 18656681986616713221, 2926204211657648476⟩ := by decide +kernel
  have h7 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6.1 c7
  have c8 : checkSeg2 126617235 8 11 ⟨3187706192422225974, 18656681986616713221, 2926204211657648476⟩ = some ⟨3188147421806655228, 18664929363478252283, 2926646173303517748⟩ := by decide +kernel
  have h8 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7.1 c8
  have c9 : checkSeg2 127665811 8 11 ⟨3188147421806655228, 18664929363478252283, 2926646173303517748⟩ = some ⟨3188586304279540936, 18673109277129940794, 2927084326872614492⟩ := by decide +kernel
  have h9 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8.1 c9
  have c10 : checkSeg2 128714387 8 11 ⟨3188586304279540936, 18673109277129940794, 2927084326872614492⟩ = some ⟨3189022136214753271, 18681222822315540937, 2927518735884119628⟩ := by decide +kernel
  have h10 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h9.1 c10
  exact ⟨h10.1, (((((((((h1.2).trans h2.2).trans h3.2).trans h4.2).trans h5.2).trans h6.2).trans h7.2).trans h8.2).trans h9.2).trans h10.2⟩

private lemma p2_chunk_8 (h0 : StOk 129762963 ⟨3189022136214753271, 18681222822315540937, 2927518735884119628⟩) :
    StOk 140248723 ⟨3193170602784296128, 18758930984437110214, 2931669793948827809⟩ ∧ AxlerUpperOn 129762963 140248723 := by
  have c1 : checkSeg2 129762963 8 11 ⟨3189022136214753271, 18681222822315540937, 2927518735884119628⟩ = some ⟨3189451339484010339, 18689271067346081690, 2927949462294350044⟩ := by decide +kernel
  have h1 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg2 130811539 8 11 ⟨3189451339484010339, 18689271067346081690, 2927949462294350044⟩ = some ⟨3189879049278453798, 18697255054944031558, 2928376566547393625⟩ := by decide +kernel
  have h2 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1.1 c2
  have c3 : checkSeg2 131860115 8 11 ⟨3189879049278453798, 18697255054944031558, 2928376566547393625⟩ = some ⟨3190301993484348195, 18705175803054038154, 2928800107623715924⟩ := by decide +kernel
  have h3 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2.1 c3
  have c4 : checkSeg2 132908691 8 11 ⟨3190301993484348195, 18705175803054038154, 2928800107623715924⟩ = some ⟨3190721061678985548, 18713034305621810755, 2929220143086834194⟩ := by decide +kernel
  have h4 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3.1 c4
  have c5 : checkSeg2 133957267 8 11 ⟨3190721061678985548, 18713034305621810755, 2929220143086834194⟩ = some ⟨3191138518373082130, 18720831533342636462, 2929636729128150572⟩ := by decide +kernel
  have h5 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4.1 c5
  have c6 : checkSeg2 135005843 8 11 ⟨3191138518373082130, 18720831533342636462, 2929636729128150572⟩ = some ⟨3191550622785893795, 18728568434380939837, 2930049920610030680⟩ := by decide +kernel
  have h6 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5.1 c6
  have c7 : checkSeg2 136054419 8 11 ⟨3191550622785893795, 18728568434380939837, 2930049920610030680⟩ = some ⟨3191961129363551025, 18736245935062219531, 2930459771107209097⟩ := by decide +kernel
  have h7 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6.1 c7
  have c8 : checkSeg2 137102995 8 11 ⟨3191961129363551025, 18736245935062219531, 2930459771107209097⟩ = some ⟨3192367063029804678, 18743864940538624990, 2930866332946599043⟩ := by decide +kernel
  have h8 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7.1 c8
  have c9 : checkSeg2 138151571 8 11 ⟨3192367063029804678, 18743864940538624990, 2930866332946599043⟩ = some ⟨3192769838482513027, 18751426335429369173, 2931269657245579305⟩ := by decide +kernel
  have h9 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8.1 c9
  have c10 : checkSeg2 139200147 8 11 ⟨3192769838482513027, 18751426335429369173, 2931269657245579305⟩ = some ⟨3193170602784296128, 18758930984437110214, 2931669793948827809⟩ := by decide +kernel
  have h10 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h9.1 c10
  exact ⟨h10.1, (((((((((h1.2).trans h2.2).trans h3.2).trans h4.2).trans h5.2).trans h6.2).trans h7.2).trans h8.2).trans h9.2).trans h10.2⟩

private lemma p2_chunk_9 (h0 : StOk 140248723 ⟨3193170602784296128, 18758930984437110214, 2931669793948827809⟩) :
    StOk 150734483 ⟨3197007080993848795, 18831033570526015910, 2935506059738825969⟩ ∧ AxlerUpperOn 140248723 150734483 := by
  have c1 : checkSeg2 140248723 8 11 ⟨3193170602784296128, 18758930984437110214, 2931669793948827809⟩ = some ⟨3193566312910443226, 18766379732941376341, 2932066791863767350⟩ := by decide +kernel
  have h1 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg2 141297299 8 11 ⟨3193566312910443226, 18766379732941376341, 2932066791863767350⟩ = some ⟨3193961437225802202, 18773773407570052021, 2932460698694685385⟩ := by decide +kernel
  have h2 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1.1 c2
  have c3 : checkSeg2 142345875 8 11 ⟨3193961437225802202, 18773773407570052021, 2932460698694685385⟩ = some ⟨3194353234700827658, 18781112816749892189, 2932851561075587413⟩ := by decide +kernel
  have h3 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2.1 c3
  have c4 : checkSeg2 143394451 8 11 ⟨3194353234700827658, 18781112816749892189, 2932851561075587413⟩ = some ⟨3194742218572322856, 18788398751236980649, 2933239424601839376⟩ := by decide +kernel
  have h4 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3.1 c4
  have c5 : checkSeg2 144443027 8 11 ⟨3194742218572322856, 18788398751236980649, 2933239424601839376⟩ = some ⟨3195125498985374251, 18795631984628003523, 2933624333860652296⟩ := by decide +kernel
  have h5 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4.1 c5
  have c6 : checkSeg2 145491603 8 11 ⟨3195125498985374251, 18795631984628003523, 2933624333860652296⟩ = some ⟨3195508069833988797, 18802813273853164285, 2934006332460459518⟩ := by decide +kernel
  have h6 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5.1 c6
  have c7 : checkSeg2 146540179 8 11 ⟨3195508069833988797, 18802813273853164285, 2934006332460459518⟩ = some ⟨3195887912107355798, 18809943359651525775, 2934385463059234592⟩ := by decide +kernel
  have h7 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6.1 c7
  have c8 : checkSeg2 147588755 8 11 ⟨3195887912107355798, 18809943359651525775, 2934385463059234592⟩ = some ⟨3196264023749656390, 18817022967029525685, 2934761767391794849⟩ := by decide +kernel
  have h8 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7.1 c8
  have c9 : checkSeg2 148637331 8 11 ⟨3196264023749656390, 18817022967029525685, 2934761767391794849⟩ = some ⟨3196636862747560210, 18824052805703375188, 2935135286296134173⟩ := by decide +kernel
  have h9 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8.1 c9
  have c10 : checkSeg2 149685907 8 11 ⟨3196636862747560210, 18824052805703375188, 2935135286296134173⟩ = some ⟨3197007080993848795, 18831033570526015910, 2935506059738825969⟩ := by decide +kernel
  have h10 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h9.1 c10
  exact ⟨h10.1, (((((((((h1.2).trans h2.2).trans h3.2).trans h4.2).trans h5.2).trans h6.2).trans h7.2).trans h8.2).trans h9.2).trans h10.2⟩

private lemma p2_chunk_10 (h0 : StOk 150734483 ⟨3197007080993848795, 18831033570526015910, 2935506059738825969⟩) :
    StOk 160171667 ⟨3200226215728200550, 18891759931106641117, 2938725668221276008⟩ ∧ AxlerUpperOn 150734483 160171667 := by
  have c1 : checkSeg2 150734483 8 11 ⟨3197007080993848795, 18831033570526015910, 2935506059738825969⟩ = some ⟨3197374592648957262, 18837965941899277491, 2935874126839535272⟩ := by decide +kernel
  have h1 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h0 c1
  have c2 : checkSeg2 151783059 8 11 ⟨3197374592648957262, 18837965941899277491, 2935874126839535272⟩ = some ⟨3197739964419284968, 18844850586171847096, 2936239525894677359⟩ := by decide +kernel
  have h2 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h1.1 c2
  have c3 : checkSeg2 152831635 8 11 ⟨3197739964419284968, 18844850586171847096, 2936239525894677359⟩ = some ⟨3198103014315175361, 18851688156023632756, 2936602294400257967⟩ := by decide +kernel
  have h3 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h2.1 c3
  have c4 : checkSeg2 153880211 8 11 ⟨3198103014315175361, 18851688156023632756, 2936602294400257967⟩ = some ⟨3198462816448435426, 18858479290837075407, 2936962469073928940⟩ := by decide +kernel
  have h4 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h3.1 c4
  have c5 : checkSeg2 154928787 8 11 ⟨3198462816448435426, 18858479290837075407, 2936962469073928940⟩ = some ⟨3198820751086043229, 18865224617055937281, 2937320085876291542⟩ := by decide +kernel
  have h5 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h4.1 c5
  have c6 : checkSeg2 155977363 8 11 ⟨3198820751086043229, 18865224617055937281, 2937320085876291542⟩ = some ⟨3199175976436312211, 18871924748532070716, 2937675180031477478⟩ := by decide +kernel
  have h6 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h5.1 c6
  have c7 : checkSeg2 157025939 8 11 ⟨3199175976436312211, 18871924748532070716, 2937675180031477478⟩ = some ⟨3199528766114425373, 18878580286860646870, 2938027786047037323⟩ := by decide +kernel
  have h7 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h6.1 c7
  have c8 : checkSeg2 158074515 8 11 ⟨3199528766114425373, 18878580286860646870, 2938027786047037323⟩ = some ⟨3199878268824735883, 18885191821704302466, 2938377937733163737⟩ := by decide +kernel
  have h8 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h7.1 c8
  have c9 : checkSeg2 159123091 8 11 ⟨3199878268824735883, 18885191821704302466, 2938377937733163737⟩ = some ⟨3200226215728200550, 18891759931106641117, 2938725668221276008⟩ := by decide +kernel
  have h9 := checkSeg2_sound (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num) h8.1 c9
  exact ⟨h9.1, ((((((((h1.2).trans h2.2).trans h3.2).trans h4.2).trans h5.2).trans h6.2).trans h7.2).trans h8.2).trans h9.2⟩

theorem axler_sieve_upper {x : ℝ} (hlo : (46909074 : ℝ) ≤ x) (hhi : x ≤ (160000000 : ℝ)) :
    (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log x) + Mertens.M + axlerRHS x := by
  have ⟨hs0, ha0⟩ := st_at_46909075
  have ⟨hs1, hc1⟩ := p2_chunk_0 hs0
  have ⟨hs2, hc2⟩ := p2_chunk_1 hs1
  have ⟨hs3, hc3⟩ := p2_chunk_2 hs2
  have ⟨hs4, hc4⟩ := p2_chunk_3 hs3
  have ⟨hs5, hc5⟩ := p2_chunk_4 hs4
  have ⟨hs6, hc6⟩ := p2_chunk_5 hs5
  have ⟨hs7, hc7⟩ := p2_chunk_6 hs6
  have ⟨hs8, hc8⟩ := p2_chunk_7 hs7
  have ⟨hs9, hc9⟩ := p2_chunk_8 hs8
  have ⟨hs10, hc10⟩ := p2_chunk_9 hs9
  have ⟨hs11, hc11⟩ := p2_chunk_10 hs10
  have hall : AxlerUpperOn 46909074 160171667 := (((((((((((ha0).trans hc1).trans hc2).trans hc3).trans hc4).trans hc5).trans hc6).trans hc7).trans hc8).trans hc9).trans hc10).trans hc11
  exact hall x hlo (by push_cast; linarith)

end AxlerPartB

-- ============================================================
-- Final Assembly: Axler (2018) Proposition 7
-- ============================================================

private lemma range_succ_filter_prime_eq_Ioc (n : ℕ) :
    (Finset.range (n + 1)).filter Nat.Prime = (Finset.Ioc 0 n).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hlt, hp⟩
    exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨by omega, hp⟩

theorem Conjectures.Cuts.Taskf0d459c341f8cf27dd74c0c5 :
    (∃ (x1 : ℝ), ∀ (x2 : ℝ), (46909074 : ℝ) ≤ x2 → |∑ x4 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / ↑x4 - Real.log (Real.log x2) - x1| ≤ (1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ))) := by
  refine ⟨Mertens.M, fun x hx => ?_⟩
  have hsum_eq : (∑ p ∈ (Finset.range (⌊x⌋₊ + (1 : ℕ))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      MertensLowerTransfer.primeSum x := by
    unfold MertensLowerTransfer.primeSum
    rw [range_succ_filter_prime_eq_Ioc]
  have hE2p_eq :
      (∑ p ∈ (Finset.range (⌊x⌋₊ + (1 : ℕ))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x) - Mertens.M = Mertens.E₂p x := by
    rw [hsum_eq]
    rfl
  rw [abs_le]
  constructor
  · have hlo := AxlerPartA.axler_analytic_lower hx
    unfold AxlerPartA.axlerRHS at hlo
    rw [hE2p_eq]
    exact hlo
  · by_cases h160 : x ≤ (160000000 : ℝ)
    · have hup := AxlerPartB.axler_sieve_upper hx h160
      unfold AxlerPartB.axlerRHS at hup
      linarith only [hup]
    · have hup := AxlerPartA.axler_analytic_upper (le_of_not_ge h160)
      unfold AxlerPartA.axlerRHS at hup
      rw [hE2p_eq]
      exact hup
