import Mathlib
import Main
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.FareyInitialSieveLower
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.UnitNonemptyEven

/- Short windows for the binary Goldbach exceptional set.
   Portions of the complex analytic estimates are adapted from
   calr3/ternary-goldbach, Copyright 2026 Charlie Reams, Apache-2.0.
   The sampling argument uses the Parseval proof of Clrs17 from
   CGandGameEngineLearner/goldbach-proofs, pull request 138, Apache-2.0. -/

section
open Complex MeasureTheory Set Filter Topology
open scoped Real
namespace TernaryGoldbach.Explicit
noncomputable def Jr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  (r : ℂ) ^ (s + 1) * cexp (θ * I * (s + 2)) *
    cexp (-(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I))
noncomputable def Dr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  Jr s δ θ r * (I * ((s + 2) - (r : ℂ) ^ 2 * cexp (2 * θ * I) + 2 * π * I * δ * r * cexp (θ * I)))
noncomputable def Pr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  (r : ℂ) ^ (s + 2) * cexp (θ * I * (s + 2)) *
    cexp (-(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I))
theorem re_exponent (δ θ r : ℝ) :
    (-(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I)).re =
      -r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ := by
  have h1 : cexp (2 * θ * I) = ((Real.cos (2 * θ) : ℝ) : ℂ) + ((Real.sin (2 * θ) : ℝ) : ℂ) * I := by
    rw [show (2 : ℂ) * θ * I = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : cexp (θ * I) = ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e : -(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I) =
      ((-r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ : ℝ) : ℂ) +
        ((-r ^ 2 * Real.sin (2 * θ) / 2 + 2 * π * δ * r * Real.cos θ : ℝ) : ℂ) * I := by
    rw [h1, h2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
theorem norm_Jr (s : ℂ) (δ θ : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖Jr s δ θ r‖ = r ^ (s.re + 1) *
      Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ) := by
  rw [Jr, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.norm_exp,
    Complex.norm_exp, re_exponent]
  have : (↑θ * I * (s + 2)).re = -θ * s.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this, Complex.add_re, Complex.one_re, mul_assoc, ← Real.exp_add]
  congr 2; ring
theorem norm_Pr (s : ℂ) (δ θ : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖Pr s δ θ r‖ = r ^ (s.re + 2) *
      Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ) := by
  rw [Pr, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.norm_exp,
    Complex.norm_exp, re_exponent]
  have : (↑θ * I * (s + 2)).re = -θ * s.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this, Complex.add_re, Complex.re_ofNat, mul_assoc, ← Real.exp_add]
  congr 2; ring
theorem hasDerivAt_Jr_theta (s : ℂ) (δ r θ : ℝ) :
    HasDerivAt (fun θ : ℝ => Jr s δ θ r) (Dr s δ θ r) θ := by
  have hθ : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θ := (hasDerivAt_id θ).ofReal_comp
  have h1 : HasDerivAt (fun θ : ℝ => cexp (θ * I * (s + 2)))
      (cexp (θ * I * (s + 2)) * (I * (s + 2))) θ := by
    have := ((hθ.mul_const I).mul_const (s + 2)).cexp
    convert this using 1; ring
  have h2 : HasDerivAt (fun θ : ℝ => cexp (2 * θ * I)) (cexp (2 * θ * I) * (2 * I)) θ := by
    have := ((hθ.const_mul 2).mul_const I).cexp
    convert this using 1; ring
  have h3 : HasDerivAt (fun θ : ℝ => cexp (θ * I)) (cexp (θ * I) * I) θ := by
    have := (hθ.mul_const I).cexp
    convert this using 1; ring
  have hE : HasDerivAt (fun θ : ℝ => -(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 +
      2 * π * I * δ * r * cexp (θ * I))
      (-(r : ℂ) ^ 2 * (cexp (2 * θ * I) * (2 * I)) / 2 + 2 * π * I * δ * r * (cexp (θ * I) * I)) θ :=
    ((h2.const_mul (-(r : ℂ) ^ 2)).div_const 2).add (h3.const_mul (2 * π * I * δ * r))
  refine ((h1.const_mul ((r : ℂ) ^ (s + 1))).mul hE.cexp).congr_deriv ?_
  simp only [Dr, Jr]; ring
theorem hasDerivAt_Pr_r (s : ℂ) (δ θ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => Pr s δ θ r) (-I * Dr s δ θ r) r := by
  have hr' : (r : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hr
  have hc : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (s + 2)) ((s + 2) * (r : ℂ) ^ (s + 2 - 1)) r :=
    ((hasDerivAt_id (r : ℂ)).cpow_const hr').comp_ofReal.congr_deriv (by simp)
  have hy : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
  have hE : HasDerivAt (fun y : ℝ => -(y : ℂ) ^ 2 * cexp (2 * θ * I) / 2 +
      2 * π * I * δ * y * cexp (θ * I))
      (-(2 * (r : ℂ)) * cexp (2 * θ * I) / 2 + 2 * π * I * δ * cexp (θ * I)) r := by
    have h1 := ((hy.pow 2).neg.mul_const (cexp (2 * θ * I))).div_const 2
    have h2 := (hy.const_mul (2 * π * I * δ)).mul_const (cexp (θ * I))
    exact (h1.add h2).congr_deriv (by simp)
  refine ((hc.mul_const (cexp (θ * I * (s + 2)))).mul hE.cexp).congr_deriv ?_
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e1 : (r : ℂ) ^ (s + 2 - 1) = (r : ℂ) ^ (s + 1) := by ring_nf
  have e2 : (r : ℂ) ^ (s + 2) = (r : ℂ) ^ (s + 1) * r := by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.cpow_add _ _ hr0, Complex.cpow_one]
  rw [e1, e2]
  have hII : -I * I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  simp only [Dr]
  rw [show -I * (Jr s δ θ r * (I * ((s + 2) - (r : ℂ) ^ 2 * cexp (2 * θ * I) +
      2 * π * I * δ * r * cexp (θ * I)))) = Jr s δ θ r * ((s + 2) - (r : ℂ) ^ 2 * cexp (2 * θ * I) +
      2 * π * I * δ * r * cexp (θ * I)) * (-I * I) by ring, hII, mul_one]
  simp only [Jr]
  ring
theorem exp_quad_le {a b r : ℝ} (ha : 0 < a) :
    Real.exp (-a * r ^ 2 + b * r) ≤ Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : 0 ≤ (a / 2) * (r - b / a) ^ 2 := by positivity
  have e : (a / 2) * (r - b / a) ^ 2 = a / 2 * r ^ 2 - b * r + b ^ 2 / (2 * a) := by
    field_simp; ring
  nlinarith
theorem integrableOn_rpow_mul_exp_quad {p a b : ℝ} (hp : -1 < p) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ p * Real.exp (-a * r ^ 2 + b * r)) (Ioi 0) := by
  have hi := (integrableOn_rpow_mul_exp_neg_mul_sq (half_pos ha) hp).const_mul
    (Real.exp (b ^ 2 / (2 * a)))
  refine hi.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioi
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hr))).mul
      (by fun_prop)).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := Real.rpow_nonneg (le_of_lt hr) p; positivity)]
    have h := exp_quad_le (b := b) (r := r) ha
    have hp0 : 0 ≤ r ^ p := Real.rpow_nonneg (le_of_lt hr) p
    calc r ^ p * Real.exp (-a * r ^ 2 + b * r)
        ≤ r ^ p * (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2)) :=
          mul_le_mul_of_nonneg_left h hp0
      _ = Real.exp (b ^ 2 / (2 * a)) * (r ^ p * Real.exp (-(a / 2) * r ^ 2)) := by ring
theorem tendsto_rpow_mul_exp_quad {p a b : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ => r ^ p * Real.exp (-a * r ^ 2 + b * r)) atTop (𝓝 0) := by
  have h1 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (half_pos ha) p).trans_tendsto
    (by
      have : Tendsto (fun x : ℝ => -(1 / 2) * x) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by norm_num)
      exact Real.tendsto_exp_atBot.comp this)
  have h2 := h1.const_mul (Real.exp (b ^ 2 / (2 * a)))
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have := Real.rpow_nonneg (le_of_lt hr) p; positivity
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h := exp_quad_le (b := b) (r := r) ha
    have hp0 : 0 ≤ r ^ p := Real.rpow_nonneg (le_of_lt hr) p
    calc r ^ p * Real.exp (-a * r ^ 2 + b * r)
        ≤ r ^ p * (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2)) :=
          mul_le_mul_of_nonneg_left h hp0
      _ = Real.exp (b ^ 2 / (2 * a)) * (r ^ p * Real.exp (-(a / 2) * r ^ 2)) := by ring
theorem norm_Jr_le (s : ℂ) (δ : ℝ) {θ θ₁ r : ℝ} (hr : 0 < r) (hθ : |θ| ≤ θ₁) (hθ₁ : θ₁ ≤ π / 2) :
    ‖Jr s δ θ r‖ ≤ Real.exp (θ₁ * |s.im|) *
      (r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ₁) / 2) * r ^ 2 + (2 * π * |δ|) * r)) := by
  rw [norm_Jr s δ θ hr]
  have hc : Real.cos (2 * θ₁) ≤ Real.cos (2 * θ) := by
    rw [← Real.cos_abs (2 * θ), abs_mul, abs_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith)
  have h1 : -θ * s.im ≤ θ₁ * |s.im| := by
    have := neg_abs_le (θ * s.im); rw [abs_mul] at this
    nlinarith [abs_nonneg s.im, abs_nonneg θ, neg_le_abs (θ * s.im)]
  have h2 : -(2 * π * δ * r * Real.sin θ) ≤ 2 * π * |δ| * r := by
    have hs := Real.abs_sin_le_one θ
    have : |2 * π * δ * r * Real.sin θ| ≤ 2 * π * |δ| * r := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), abs_of_pos hr]
      exact mul_le_of_le_one_right (by positivity) hs
    linarith [neg_abs_le (2 * π * δ * r * Real.sin θ)]
  have h3 : -(r ^ 2 * Real.cos (2 * θ) / 2) ≤ -(Real.cos (2 * θ₁) / 2) * r ^ 2 := by
    nlinarith [sq_nonneg r]
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.rpow_nonneg hr.le _)
theorem continuousOn_Jr (s : ℂ) (δ θ : ℝ) : ContinuousOn (Jr s δ θ) (Ioi 0) := by
  intro r hr
  refine ContinuousAt.continuousWithinAt ?_
  unfold Jr
  have h1 : ContinuousAt (fun r : ℝ => (r : ℂ) ^ (s + 1)) r :=
    Complex.continuousAt_ofReal_cpow_const r (s + 1) (Or.inr (ne_of_gt hr))
  exact (h1.mul continuousAt_const).mul (by fun_prop)
theorem continuousOn_Dr (s : ℂ) (δ θ : ℝ) : ContinuousOn (Dr s δ θ) (Ioi 0) := by
  refine (continuousOn_Jr s δ θ).mul ?_
  exact Continuous.continuousOn (by fun_prop)
theorem integrableOn_Jr (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re) :
    IntegrableOn (Jr s δ θ) (Ioi 0) := by
  have hc : 0 < Real.cos (2 * |θ|) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * |θ|) ⟨by linarith [abs_nonneg θ, Real.pi_pos],
      by linarith⟩
    positivity
  refine ((integrableOn_rpow_mul_exp_quad (p := s.re + 1) (b := 2 * π * |δ|) (by linarith)
    hc).const_mul (Real.exp (|θ| * |s.im|))).mono' ((continuousOn_Jr s δ θ).aestronglyMeasurable
    measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
  exact norm_Jr_le s δ hr le_rfl (by linarith [Real.pi_pos])
theorem norm_Dr_le (s : ℂ) (δ θ r : ℝ) (hr : 0 < r) :
    ‖Dr s δ θ r‖ ≤ ‖Jr s δ θ r‖ * (‖s + 2‖ + r ^ 2 + 2 * π * |δ| * r) := by
  rw [Dr, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_mul, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))) (le_of_eq ?_)
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      show (2 : ℂ) * θ * I = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_I, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos Real.pi_pos]
    norm_num
theorem integrableOn_Dr_bound (s : ℂ) (δ : ℝ) {θ₁ : ℝ} (hθ₁ : θ₁ < π / 4) (hθ₀ : 0 ≤ θ₁)
    (hs : -2 < s.re) :
    IntegrableOn (fun r => Real.exp (θ₁ * |s.im|) *
      (r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ₁) / 2) * r ^ 2 + (2 * π * |δ|) * r)) *
        (‖s + 2‖ + r ^ 2 + 2 * π * |δ| * r)) (Ioi 0) := by
  have hc : 0 < Real.cos (2 * θ₁) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * θ₁) ⟨by linarith [Real.pi_pos], by linarith⟩
    positivity
  have i0 := integrableOn_rpow_mul_exp_quad (p := s.re + 1) (b := 2 * π * |δ|) (by linarith) hc
  have i2 := integrableOn_rpow_mul_exp_quad (p := s.re + 3) (b := 2 * π * |δ|) (by linarith) hc
  have i1 := integrableOn_rpow_mul_exp_quad (p := s.re + 2) (b := 2 * π * |δ|) (by linarith) hc
  have i := ((i0.const_mul ‖s + 2‖).add (i2.add (i1.const_mul (2 * π * |δ|)))).const_mul
    (Real.exp (θ₁ * |s.im|))
  refine IntegrableOn.congr_fun (μ := volume) (s := Ioi (0:ℝ)) i (fun r hr => ?_) measurableSet_Ioi
  have hr : (0:ℝ) < r := hr
  have e2 : r ^ (s.re + 3) = r ^ (s.re + 1) * r ^ 2 := by
    rw [show s.re + 3 = (s.re + 1) + 2 by ring, Real.rpow_add hr, Real.rpow_two]
  have e1 : r ^ (s.re + 2) = r ^ (s.re + 1) * r := by
    rw [show s.re + 2 = (s.re + 1) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
  simp only [Pi.add_apply]
  rw [e2, e1]; ring
theorem integral_Dr_eq_zero (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re) :
    ∫ r in Ioi (0:ℝ), Dr s δ θ r = 0 := by
  have hc : 0 < Real.cos (2 * |θ|) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * |θ|) ⟨by linarith [abs_nonneg θ, Real.pi_pos],
      by linarith⟩
    positivity
  have hint : IntegrableOn (Dr s δ θ) (Ioi 0) := by
    refine (integrableOn_Dr_bound s δ (θ₁ := |θ|) hθ (abs_nonneg θ) hs).mono'
      ((continuousOn_Dr s δ θ).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    have hr' : (0:ℝ) < r := hr
    refine (norm_Dr_le s δ θ r hr').trans ?_
    exact mul_le_mul_of_nonneg_right (norm_Jr_le s δ hr' le_rfl (by linarith [Real.pi_pos]))
      (by positivity)
  have hs2 : (0:ℝ) < (s + 2).re := by simp; linarith
  have hcont : ContinuousWithinAt (Pr s δ θ) (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    unfold Pr
    exact ((Complex.continuousAt_ofReal_cpow_const 0 (s + 2) (Or.inl hs2)).mul
      continuousAt_const).mul (by fun_prop)
  have hlim : Tendsto (Pr s δ θ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (tendsto_rpow_mul_exp_quad (p := s.re + 2) (b := 2 * π * |δ|) hc).const_mul
      (Real.exp (|θ| * |s.im|))
    rw [mul_zero] at h
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [norm_Pr s δ θ hr]
    have hJ := norm_Jr_le s δ hr (le_refl |θ|) (by linarith [Real.pi_pos])
    rw [norm_Jr s δ θ hr] at hJ
    have e1 : r ^ (s.re + 2) = r ^ (s.re + 1) * r := by
      rw [show s.re + 2 = (s.re + 1) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
    rw [e1]
    calc r ^ (s.re + 1) * r * Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 -
          2 * π * δ * r * Real.sin θ)
        = r * (r ^ (s.re + 1) * Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 -
          2 * π * δ * r * Real.sin θ)) := by ring
      _ ≤ r * (Real.exp (|θ| * |s.im|) * (r ^ (s.re + 1) *
          Real.exp (-(Real.cos (2 * |θ|) / 2) * r ^ 2 + 2 * π * |δ| * r))) :=
          mul_le_mul_of_nonneg_left hJ hr.le
      _ = Real.exp (|θ| * |s.im|) * (r ^ (s.re + 1) * r *
          Real.exp (-(Real.cos (2 * |θ|) / 2) * r ^ 2 + 2 * π * |δ| * r)) := by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun r hr => hasDerivAt_Pr_r s δ θ hr)
    (hint.const_mul (-I)) hlim
  have hP0 : Pr s δ θ 0 = 0 := by
    unfold Pr
    rw [Complex.ofReal_zero, Complex.zero_cpow (by intro h; rw [h] at hs2; simp at hs2)]
    simp
  rw [hP0, sub_zero, integral_const_mul] at h
  have hI : (-I : ℂ) ≠ 0 := by simp
  exact (mul_eq_zero.1 h).resolve_left hI
noncomputable def Gr (s : ℂ) (δ θ : ℝ) : ℂ := ∫ r in Ioi (0:ℝ), Jr s δ θ r
theorem hasDerivAt_Gr (s : ℂ) (δ : ℝ) {θ₀ : ℝ} (hθ : |θ₀| < π / 4) (hs : -2 < s.re) :
    HasDerivAt (fun θ => Gr s δ θ) 0 θ₀ := by
  set ε := (π / 4 - |θ₀|) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set θ₁ := |θ₀| + ε with hθ₁def
  have hθ₁ : θ₁ < π / 4 := by rw [hθ₁def, hε]; linarith
  have hθ₁0 : 0 ≤ θ₁ := by rw [hθ₁def]; positivity
  have hball : ∀ θ ∈ Metric.ball θ₀ ε, |θ| ≤ θ₁ := fun θ hθ => by
    rw [Metric.mem_ball, Real.dist_eq] at hθ
    have := abs_sub_abs_le_abs_sub θ θ₀
    rw [hθ₁def]; linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun θ r => Jr s δ θ r) (F' := fun θ r => Dr s δ θ r) (x₀ := θ₀)
    (bound := fun r => Real.exp (θ₁ * |s.im|) * (r ^ (s.re + 1) *
      Real.exp (-(Real.cos (2 * θ₁) / 2) * r ^ 2 + (2 * π * |δ|) * r)) *
        (‖s + 2‖ + r ^ 2 + 2 * π * |δ| * r))
    (Metric.ball_mem_nhds θ₀ hε0)
    (Filter.Eventually.of_forall fun θ =>
      (continuousOn_Jr s δ θ).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_Jr s δ hθ hs)
    ((continuousOn_Dr s δ θ₀).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr θ hθ => by
      have hr' : (0:ℝ) < r := hr
      refine (norm_Dr_le s δ θ r hr').trans ?_
      exact mul_le_mul_of_nonneg_right
        (norm_Jr_le s δ hr' (hball θ hθ) (by linarith [Real.pi_pos])) (by positivity)))
    (integrableOn_Dr_bound s δ hθ₁ hθ₁0 hs)
    (Filter.Eventually.of_forall fun r θ _ => hasDerivAt_Jr_theta s δ r θ)
  have h2 := h.2
  rw [integral_Dr_eq_zero s δ hθ hs] at h2
  exact h2
theorem Gr_eq (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re) :
    Gr s δ θ = Gr s δ 0 := by
  have hmem : ∀ {t : ℝ}, |t| < π / 4 → t ∈ Ioo (-(π / 4)) (π / 4) := fun {t} h =>
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have h := (convex_Ioo (-(π / 4)) (π / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun θ => Gr s δ θ) (f' := fun _ => (0 : ℂ)) (C := 0)
    (fun t (ht : t ∈ Ioo (-(π / 4)) (π / 4)) =>
      (hasDerivAt_Gr s δ (abs_lt.2 ⟨ht.1, ht.2⟩) hs).hasDerivWithinAt)
    (fun _ _ => by simp) (hmem (by rw [abs_zero]; positivity)) (hmem hθ)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h
theorem norm_Gr_le (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re)
    (hsg : 0 ≤ θ * s.im) :
    ‖Gr s δ 0‖ ≤ Real.exp (-(|θ| * |s.im|)) * ∫ r in Ioi (0:ℝ),
      r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ) / 2) * r ^ 2 + (2 * π * |δ| * |Real.sin θ|) * r) := by
  rw [← Gr_eq s δ hθ hs, Gr]
  have hc : 0 < Real.cos (2 * θ) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * θ) ⟨by linarith [neg_abs_le θ, Real.pi_pos],
      by linarith [le_abs_self θ]⟩
    positivity
  have hi := integrableOn_rpow_mul_exp_quad (p := s.re + 1) (b := 2 * π * |δ| * |Real.sin θ|)
    (by linarith) hc
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_))
  have hr' : (0:ℝ) < r := hr
  rw [norm_Jr s δ θ hr', mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hr'.le _)
  have h1 : -θ * s.im = -(|θ| * |s.im|) := by
    rw [← abs_mul, abs_of_nonneg hsg]; ring
  have h2 : -(2 * π * δ * r * Real.sin θ) ≤ 2 * π * |δ| * |Real.sin θ| * r := by
    have : |2 * π * δ * r * Real.sin θ| = 2 * π * |δ| * |Real.sin θ| * r := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), abs_of_pos hr']
      ring
    linarith [neg_abs_le (2 * π * δ * r * Real.sin θ)]
  rw [h1]; nlinarith
theorem Gr_zero_eq (s : ℂ) (δ : ℝ) :
    Gr s δ 0 = ∫ t in Ioi (0:ℝ), (t : ℂ) ^ (s - 1) *
      (((t ^ 2 * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * cexp (2 * π * I * δ * t)) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show (0:ℝ) < t from ht))
  simp only [Jr, Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one]
  have e1 : (t : ℂ) ^ (s + 1) = (t : ℂ) ^ (s - 1) * (t : ℂ) ^ 2 := by
    rw [show s + 1 = (s - 1) + 2 by ring, Complex.cpow_add _ _ ht']
    norm_cast
  rw [e1]
  push_cast
  rw [Complex.exp_add]
  ring_nf
end TernaryGoldbach.Explicit
end
section
namespace TernaryGoldbach.Explicit
open Complex MeasureTheory Set
open scoped Real
noncomputable def fδ (δ t : ℝ) : ℂ :=
  ((t ^ 2 * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * cexp (2 * π * I * δ * t)
theorem mellin_fδ (δ : ℝ) (s : ℂ) : mellin (fδ δ) s = Gr s δ 0 := by
  rw [Gr_zero_eq, mellin]
  rfl
end TernaryGoldbach.Explicit
open Complex MeasureTheory Set
open scoped Real
namespace TernaryGoldbach.Explicit
theorem Gr_zero_zero_eq (s : ℂ) (hs : -2 < s.re) :
    Gr s 0 0 = (1 / 2 : ℂ) * (2 : ℂ) ^ ((s + 2) / 2) * Complex.Gamma ((s + 2) / 2) := by
  rw [← mellin_fδ]
  have e1 : fδ 0 = fun t : ℝ => (t : ℂ) ^ (2 : ℂ) • ((Real.exp (-(t ^ (2 : ℝ)) / 2) : ℝ) : ℂ) := by
    ext t
    simp only [fδ, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, smul_eq_mul,
      Real.rpow_two]
    push_cast
    rw [Complex.cpow_two]
  rw [e1, mellin_cpow_smul, mellin_comp_rpow (fun v : ℝ => ((Real.exp (-v / 2) : ℝ) : ℂ)) _ 2, abs_two]
  have e3 : (fun v : ℝ => ((Real.exp (-v / 2) : ℝ) : ℂ)) =
      fun v => ((Real.exp (-((1 / 2 : ℝ) * v)) : ℝ) : ℂ) := by
    ext v; congr 2; ring
  rw [e3, mellin_comp_mul_left (fun w : ℝ => ((Real.exp (-w) : ℝ) : ℂ)) _ (by norm_num),
    ← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral (by simp; linarith)]
  have h2 : ((1 / 2 : ℝ) : ℂ) ^ (-((s + 2) / ((2:ℝ) : ℂ))) = (2 : ℂ) ^ ((s + 2) / 2) := by
    rw [show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by push_cast; ring,
      Complex.inv_cpow _ _ (by
        have : (2:ℂ).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by norm_num, by norm_num⟩
        rw [this]; exact Real.pi_ne_zero.symm), Complex.cpow_neg, inv_inv]
    norm_num
  simp only [smul_eq_mul, Complex.real_smul]
  rw [h2]
  push_cast
  ring
theorem norm_Gamma_le_rot {a : ℂ} (ha : 0 < a.re) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < π / 2) :
    ‖Complex.Gamma a‖ ≤ Real.exp (-(φ * |a.im|)) * Real.Gamma a.re * (Real.cos φ) ^ (-a.re) := by
  set s := 2 * a - 2 with hs
  have hsre : s.re = 2 * a.re - 2 := by simp [hs]
  have hsim : s.im = 2 * a.im := by simp [hs]
  have hs2 : -2 < s.re := by rw [hsre]; linarith
  have hsa : (s + 2) / 2 = a := by rw [hs]; ring
  have hG := Gr_zero_zero_eq s hs2
  rw [hsa] at hG
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  set θ : ℝ := if 0 ≤ s.im then φ / 2 else -(φ / 2) with hθ
  have habs : |θ| = φ / 2 := by rw [hθ]; split_ifs <;> simp [abs_of_nonneg (by linarith : (0:ℝ) ≤ φ / 2)]
  have hsg : 0 ≤ θ * s.im := by
    rw [hθ]; split_ifs with h
    · exact mul_nonneg (by linarith) h
    · push Not at h; nlinarith
  have hcos2 : Real.cos (2 * θ) = Real.cos φ := by
    rw [hθ]; split_ifs
    · congr 1; ring
    · rw [show 2 * -(φ / 2) = -φ by ring, Real.cos_neg]
  have hrot := norm_Gr_le s 0 (θ := θ) (by rw [habs]; linarith) hs2 hsg
  rw [habs, hcos2] at hrot
  simp only [abs_zero, mul_zero, zero_mul, add_zero] at hrot
  have hint : (∫ x : ℝ in Ioi 0, x ^ (s.re + 1) * Real.exp (-(Real.cos φ / 2) * x ^ (2 : ℝ))) = _ := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := s.re + 1) (b := Real.cos φ / 2)
    (by norm_num) (by linarith) (by positivity)
  have e : ∫ r in Ioi (0:ℝ), r ^ (s.re + 1) * Real.exp (-(Real.cos φ / 2) * r ^ 2) =
      ∫ r in Ioi (0:ℝ), r ^ (s.re + 1) * Real.exp (-(Real.cos φ / 2) * r ^ (2:ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [Real.rpow_two]
  rw [e, hint] at hrot
  have hq : (s.re + 1 + 1) / 2 = a.re := by rw [hsre]; ring
  rw [hq, hsim, abs_mul, abs_two] at hrot
  have h2a : ‖(2:ℂ) ^ a‖ = (2:ℝ) ^ a.re := by
    have := Complex.norm_natCast_cpow_of_pos (by norm_num : 0 < 2) a
    simpa using this
  rw [hG, norm_mul, norm_mul, h2a] at hrot
  have h2x : 0 < (2:ℝ) ^ a.re := by positivity
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hnorm] at hrot
  have hrpow : (Real.cos φ / 2) ^ (-(s.re + 1 + 1) / 2) = (Real.cos φ) ^ (-a.re) * (2:ℝ) ^ a.re := by
    rw [show -(s.re + 1 + 1) / 2 = -a.re by rw [hsre]; ring, Real.div_rpow hcos.le (by norm_num),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
  rw [hrpow] at hrot
  have hφe : φ / 2 * (2 * |a.im|) = φ * |a.im| := by ring
  rw [hφe] at hrot
  have : (1 / 2) * (2:ℝ) ^ a.re * ‖Complex.Gamma a‖ ≤
      (1 / 2) * (2:ℝ) ^ a.re * (Real.exp (-(φ * |a.im|)) * Real.Gamma a.re * (Real.cos φ) ^ (-a.re)) := by
    calc (1 / 2) * (2:ℝ) ^ a.re * ‖Complex.Gamma a‖
        ≤ Real.exp (-(φ * |a.im|)) * ((Real.cos φ) ^ (-a.re) * (2:ℝ) ^ a.re * (1 / 2) * Real.Gamma a.re) :=
          hrot
      _ = _ := by ring
  exact le_of_mul_le_mul_left this (by positivity)
end TernaryGoldbach.Explicit
end
section
open Finset
namespace TernaryGoldbach
theorem sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (F : ZMod N → M) :
    ∑ x : ZMod N, F x = ∑ c ∈ range N, F (c : ZMod N) := by
  refine Finset.sum_nbij' (fun x : ZMod N => x.val) (fun c : ℕ => (c : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro c _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro c hc; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hc)
  · intro x _; rw [ZMod.natCast_zmod_val]
end TernaryGoldbach
open Complex MeasureTheory Set Filter
open Finset (range Icc)
namespace TernaryGoldbach.Explicit
variable {q : ℕ} [NeZero q]
theorem sum_range_shift_eq_zero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (m : ℕ) :
    ∑ k ∈ range q, χ ((m + k : ℕ) : ZMod q) = 0 := by
  induction m with
  | zero =>
    simp only [zero_add]
    rw [← TernaryGoldbach.sum_zmod_eq_sum_range]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  | succ m ih =>
    have h1 := Finset.sum_range_succ (fun k => χ ((m + k : ℕ) : ZMod q)) q
    have h2 := Finset.sum_range_succ' (fun k => χ ((m + k : ℕ) : ZMod q)) q
    have hper : ((m + q : ℕ) : ZMod q) = ((m + 0 : ℕ) : ZMod q) := by
      push_cast; simp [ZMod.natCast_self]
    rw [ih, zero_add, hper] at h1
    have e : ∀ k, ((m + (k + 1) : ℕ) : ZMod q) = ((m + 1 + k : ℕ) : ZMod q) := fun k => by
      congr 1; ring
    simp only [e] at h2
    rw [h1] at h2
    linear_combination -h2
theorem sum_range_mul_eq_zero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a : ℕ) :
    ∑ k ∈ range (q * a), χ (k : ZMod q) = 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show q * (a + 1) = q * a + q by ring, Finset.sum_range_add, ih, zero_add]
    exact sum_range_shift_eq_zero hχ (q * a)
theorem norm_sum_range_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ range n, χ (k : ZMod q)‖ ≤ q := by
  conv_lhs => rw [← Nat.div_add_mod n q]
  rw [Finset.sum_range_add, sum_range_mul_eq_zero hχ, zero_add]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range (n % q), ‖χ ((q * (n / q) + i : ℕ) : ZMod q)‖
      ≤ ∑ i ∈ range (n % q), (1 : ℝ) := Finset.sum_le_sum fun i _ => DirichletCharacter.norm_le_one _ _
    _ = (n % q : ℕ) := by simp
    _ ≤ q := by exact_mod_cast (Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne q))).le
noncomputable def psum (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := ∑ k ∈ Icc 1 n, χ (k : ZMod q)
theorem norm_psum_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) : ‖psum χ n‖ ≤ q + 1 := by
  have h : ∑ k ∈ range (n + 1), χ (k : ZMod q) = χ (0 : ℕ) + psum χ n := by
    rw [Finset.sum_range_succ', add_comm, psum]
    congr 1
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k : ℕ => χ (k : ZMod q)), zero_add,
      Finset.Ico_add_one_right_eq_Icc]
  have h2 : psum χ n = ∑ k ∈ range (n + 1), χ (k : ZMod q) - χ (0 : ℕ) := by rw [h]; ring
  rw [h2]
  refine (norm_sub_le _ _).trans (add_le_add (norm_sum_range_le hχ _) ?_)
  exact DirichletCharacter.norm_le_one _ _
omit [NeZero q] in
theorem measurable_psum_floor (χ : DirichletCharacter ℂ q) :
    Measurable fun t : ℝ => psum χ ⌊t⌋₊ :=
  (measurable_from_nat (f := psum χ)).comp Nat.measurable_floor
noncomputable def Iint (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))
theorem norm_cpow_neg {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖(t : ℂ) ^ (-(s + 1))‖ = t ^ (-(s.re + 1)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
omit [NeZero q] in
theorem aesm_integrand (χ : DirichletCharacter ℂ q) (s : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Ioi 1)) := by
  refine (measurable_psum_floor χ).aestronglyMeasurable.mul ?_
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  exact (Complex.continuousAt_ofReal_cpow_const t _
    (Or.inr (by have : (1:ℝ) < t := ht; positivity))).continuousWithinAt
theorem integrableOn_integrand {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  refine ((integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul
    ((q : ℝ) + 1)).mono' (aesm_integrand χ s) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' : (0:ℝ) < t := lt_trans one_pos ht
  rw [norm_mul, norm_cpow_neg ht']
  exact mul_le_mul_of_nonneg_right (norm_psum_le hχ _) (Real.rpow_nonneg ht'.le _)
theorem hasDerivAt_Iint {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s₀ : ℂ} (hs : 0 < s₀.re) :
    HasDerivAt (Iint χ) (∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s₀ + 1)) *
      (-(Real.log t : ℂ))) s₀ := by
  set σ₀ := s₀.re
  have hball : ∀ s ∈ Metric.ball s₀ (σ₀ / 2), σ₀ / 2 < s.re := fun s hs' => by
    rw [Metric.mem_ball, dist_eq_norm] at hs'
    have := Complex.abs_re_le_norm (s - s₀)
    rw [Complex.sub_re] at this
    linarith [neg_abs_le (s.re - s₀.re)]
  have hbd : IntegrableOn (fun t : ℝ => ((q : ℝ) + 1) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 1))
    (F := fun s t => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)))
    (F' := fun s t => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) * (-(Real.log t : ℂ))) (x₀ := s₀)
    (bound := fun t => ((q : ℝ) + 1) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1))
    (Metric.ball_mem_nhds s₀ (half_pos hs))
    (Filter.Eventually.of_forall fun s => aesm_integrand χ s)
    (integrableOn_integrand hχ hs)
    ((aesm_integrand χ s₀).mul
      (Complex.measurable_ofReal.comp Real.measurable_log).neg.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s hs' => by
      have ht' : (1:ℝ) < t := ht
      have ht0 : (0:ℝ) < t := by linarith
      have hσ := hball s hs'
      rw [norm_mul, norm_mul, norm_cpow_neg ht0, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht'.le)]
      have hlog : Real.log t ≤ t ^ (σ₀ / 4) / (σ₀ / 4) := Real.log_le_rpow_div ht0.le (by positivity)
      have hpow : t ^ (-(s.re + 1)) ≤ t ^ (-(σ₀ / 2) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith)
      have e : t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) = (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by
        rw [mul_div_assoc', ← Real.rpow_add ht0, show -(σ₀ / 2) - 1 + σ₀ / 4 = -(σ₀ / 4) - 1 by ring]
        field_simp
      calc ‖psum χ ⌊t⌋₊‖ * t ^ (-(s.re + 1)) * Real.log t
          ≤ ((q : ℝ) + 1) * t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) :=
            mul_le_mul (mul_le_mul (norm_psum_le hχ _) hpow (Real.rpow_nonneg ht0.le _)
              (by positivity)) hlog (Real.log_nonneg ht'.le) (by positivity)
          _ = ((q : ℝ) + 1) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by rw [mul_assoc, e]; ring))
    hbd
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s _ => by
      have ht0 : (0:ℝ) < t := lt_trans one_pos ht
      have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have h1 : HasDerivAt (fun s : ℂ => -(s + 1)) (-1) s := ((hasDerivAt_id s).add_const 1).neg
      refine ((h1.const_cpow (Or.inl ht0')).const_mul (psum χ ⌊t⌋₊)).congr_deriv ?_
      rw [← Complex.ofReal_log ht0.le]; ring))
  exact h.2
theorem differentiableOn_mul_Iint {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (fun s => s * Iint χ s) {s : ℂ | 0 < s.re} := fun _s hs =>
  (differentiableAt_id.mul (hasDerivAt_Iint hχ hs).differentiableAt).differentiableWithinAt
theorem LFunction_eq_mul_Iint {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = s * Iint χ s := by
  set U := {s : ℂ | 0 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ χ.LFunction U := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hg : AnalyticOnNhd ℂ (fun s => s * Iint χ s) U :=
    (differentiableOn_mul_Iint hχ).analyticOnNhd hUo
  have h2 : (2 : ℂ) ∈ U := by show (0:ℝ) < (2:ℂ).re; norm_num
  have hev : χ.LFunction =ᶠ[nhds (2 : ℂ)] fun s => s * Iint χ s := by
    have hopen : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1:ℝ) < (2:ℂ).re; norm_num)
    filter_upwards [hopen] with s hs1
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
    have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, χ (k : ZMod q)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound ((q : ℝ) + 1) (Filter.Eventually.of_forall fun n => ?_)
      simp only [Real.rpow_zero, norm_one, mul_one]
      exact norm_psum_le hχ n
    exact LSeries_eq_mul_integral _ le_rfl (by linarith) (χ.LSeriesSummable_of_one_lt_re hs1) hO
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h2 hev hs
theorem norm_LFunction_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ ((q : ℝ) + 1) * ‖s‖ / s.re := by
  rw [LFunction_eq_mul_Iint hχ hs, norm_mul, Iint]
  have hb : ‖∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))‖ ≤ ((q : ℝ) + 1) / s.re := by
    have hi := (integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul
      ((q : ℝ) + 1)
    refine (norm_integral_le_of_norm_le hi ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => ?_))).trans (le_of_eq ?_)
    · have ht' : (0:ℝ) < t := lt_trans one_pos ht
      rw [norm_mul, norm_cpow_neg ht']
      exact mul_le_mul_of_nonneg_right (norm_psum_le hχ _) (Real.rpow_nonneg ht'.le _)
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
      have : s.re ≠ 0 := hs.ne'
      field_simp
      ring_nf
      field_simp
  calc ‖s‖ * ‖∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * (((q : ℝ) + 1) / s.re) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring
end TernaryGoldbach.Explicit
end
section
open Complex MeasureTheory Set Filter
open scoped Real
namespace TernaryGoldbach.Explicit
theorem Gamma_le_one_of_mem {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 1) (y := 2) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [Real.Gamma_one, Real.Gamma_two, max_self] at h
  exact h
theorem Gamma_le_24 {x : ℝ} (h1 : 3 / 8 ≤ x) (h2 : x ≤ 5) : Real.Gamma x ≤ 24 := by
  have h38 : Real.Gamma (3 / 8) ≤ 8 / 3 := by
    have e := Real.Gamma_add_one (s := 3 / 8) (by norm_num)
    have h := Gamma_le_one_of_mem (x := 3 / 8 + 1) (by norm_num) (by norm_num)
    rw [e] at h
    nlinarith
  have h5 : Real.Gamma 5 = 24 := by
    rw [show (5:ℝ) = ((4:ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 8) (y := 5) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [h5] at h
  exact h.trans (max_le (by linarith) le_rfl)
theorem norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h : ‖Complex.sin w‖ ≤ (Real.exp w.im + Real.exp (-w.im)) / 2 := by
    rw [Complex.sin, norm_div, norm_mul]
    simp only [Complex.norm_I, mul_one, Complex.norm_ofNat]
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_exp, Complex.norm_exp]
    simp [Complex.mul_re]
  refine h.trans ?_
  rcases le_total 0 w.im with hw | hw
  · rw [abs_of_nonneg hw]
    have := Real.exp_le_exp.2 (show -w.im ≤ w.im by linarith); linarith
  · rw [abs_of_nonpos hw]
    have := Real.exp_le_exp.2 (show w.im ≤ -w.im by linarith); linarith
theorem norm_cpow_pi (s : ℂ) : ‖(π : ℂ) ^ s‖ = π ^ s.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
theorem norm_rootNumber {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) : ‖DirichletCharacter.rootNumber χ‖ = 1 :=
  DirichletCharacter.norm_rootNumber hχ
end TernaryGoldbach.Explicit
end
section
open Complex MeasureTheory Set
open scoped Real
namespace TernaryGoldbach.Explicit
theorem sin_ge_four_fifths {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : 4 / 5 * ε ≤ Real.sin ε := by
  have h := Real.sin_bound (x := ε) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at h
  have := (abs_le.1 h).1
  have h2 : ε ^ 2 ≤ 1 := by nlinarith
  have h3 : ε ^ 3 ≤ ε := by nlinarith
  have h5 : ε ^ 5 ≤ ε := by nlinarith [pow_nonneg h0 4]
  nlinarith
theorem angle_facts (t : ℝ) :
    0 ≤ π / 2 - 1 / (|t| + 1) ∧ π / 2 - 1 / (|t| + 1) < π / 2 ∧
      4 / (5 * (|t| + 1)) ≤ Real.cos (π / 2 - 1 / (|t| + 1)) ∧
      (π / 2 - (π / 2 - 1 / (|t| + 1))) * |t| ≤ 1 := by
  have ht : 0 < |t| + 1 := by positivity
  have hε0 : 0 < 1 / (|t| + 1) := by positivity
  have hε1 : 1 / (|t| + 1) ≤ 1 := by rw [div_le_one ht]; linarith [abs_nonneg t]
  refine ⟨by linarith [Real.pi_gt_three], by linarith, ?_, ?_⟩
  · rw [Real.cos_pi_div_two_sub]
    have := sin_ge_four_fifths hε0.le hε1
    calc 4 / (5 * (|t| + 1)) = 4 / 5 * (1 / (|t| + 1)) := by field_simp
      _ ≤ _ := this
  · rw [show π / 2 - (π / 2 - 1 / (|t| + 1)) = 1 / (|t| + 1) by ring]
    rw [div_mul_eq_mul_div, one_mul, div_le_one ht]; linarith
theorem cos_rpow_neg_le (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (Real.cos (π / 2 - 1 / (|t| + 1))) ^ (-a) ≤ (1.25 * (|t| + 1)) ^ a := by
  obtain ⟨-, -, hcos, -⟩ := angle_facts t
  have ht : 0 < |t| + 1 := by positivity
  have hc0 : 0 < 4 / (5 * (|t| + 1)) := by positivity
  rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
  refine Real.rpow_le_rpow (inv_nonneg.2 (by linarith)) ?_ ha
  rw [inv_le_comm₀ (by linarith) (by positivity)]
  calc (1.25 * (|t| + 1))⁻¹ = 4 / (5 * (|t| + 1)) := by field_simp; norm_num
    _ ≤ _ := hcos
theorem norm_inv_Gamma_le_refl {w : ℂ} (_h1 : -4 ≤ w.re) (h2 : w.re ≤ 5 / 8) :
    ‖(Complex.Gamma w)⁻¹‖ ≤ 1 / π * Real.exp (π * |w.im|) * ‖Complex.Gamma (1 - w)‖ := by
  by_cases hΓ : Complex.Gamma w = 0
  · rw [hΓ, inv_zero, norm_zero]; positivity
  have hre1 : 0 < (1 - w).re := by simp; linarith
  have hΓ1 : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre1
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hsin : Complex.sin (π * w) ≠ 0 := by
    intro h; rw [h, div_zero] at hrefl; exact mul_ne_zero hΓ hΓ1 hrefl
  have e : (Complex.Gamma w)⁻¹ = Complex.Gamma (1 - w) * Complex.sin (π * w) / π := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    rw [show Complex.Gamma w * Complex.Gamma (1 - w) * Complex.sin (w * π) =
      (Complex.Gamma w * Complex.Gamma (1 - w)) * Complex.sin (π * w) by ring, hrefl]
    field_simp
  have hsinb : ‖Complex.sin (π * w)‖ ≤ Real.exp (π * |w.im|) := by
    refine (norm_sin_le_exp _).trans (le_of_eq ?_)
    congr 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc ‖Complex.Gamma (1 - w)‖ * ‖Complex.sin (π * w)‖ / π
      ≤ ‖Complex.Gamma (1 - w)‖ * Real.exp (π * |w.im|) / π := by gcongr
    _ = 1 / π * Real.exp (π * |w.im|) * ‖Complex.Gamma (1 - w)‖ := by ring
theorem norm_Gammaℝ_le_poly {s' : ℂ} (h1 : 3 / 4 ≤ s'.re) (h2 : s'.re ≤ 10) :
    ‖Gammaℝ s'‖ ≤ 24 * Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2)) *
      (1.25 * (|s'.im| + 1)) ^ (5 : ℝ) := by
  obtain ⟨hφ0, hφ, -, -⟩ := angle_facts s'.im
  rw [Gammaℝ_def, norm_mul, norm_cpow_pi]
  have hre : (s' / 2).re = s'.re / 2 := by simp
  have him : (s' / 2).im = s'.im / 2 := by simp
  have hG := norm_Gamma_le_rot (a := s' / 2) (by rw [hre]; linarith) hφ0 hφ
  rw [hre, him, abs_div, abs_two] at hG
  have hpi : π ^ (-s' / 2).re ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp; linarith
  have hΓ : Real.Gamma (s'.re / 2) ≤ 24 := Gamma_le_24 (by linarith) (by linarith)
  have hc := cos_rpow_neg_le s'.im (a := s'.re / 2) (by linarith)
  have hc' : (1.25 * (|s'.im| + 1)) ^ (s'.re / 2) ≤ (1.25 * (|s'.im| + 1)) ^ (5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg s'.im]) (by linarith)
  have hexp : Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * (|s'.im| / 2))) =
      Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2)) := by ring_nf
  rw [hexp] at hG
  have hΓ0 : 0 ≤ Real.Gamma (s'.re / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  calc π ^ (-s' / 2).re * ‖Complex.Gamma (s' / 2)‖
      ≤ 1 * (Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2)) * Real.Gamma (s'.re / 2) *
          (Real.cos (π / 2 - 1 / (|s'.im| + 1))) ^ (-(s'.re / 2))) :=
        mul_le_mul hpi hG (norm_nonneg _) (by norm_num)
    _ ≤ 1 * (Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2)) * 24 *
          (1.25 * (|s'.im| + 1)) ^ (5 : ℝ)) := by
        have hcp : 0 ≤ (Real.cos (π / 2 - 1 / (|s'.im| + 1))) ^ (-(s'.re / 2)) :=
          Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts s'.im).2.2.1)) _
        have he := Real.exp_pos (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2))
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp (by positivity)
    _ = _ := by ring
theorem pi_rpow_le_208 {x : ℝ} (hx : x ≤ 5 / 8) : π ^ x ≤ 0.48⁻¹ := by
  have : π ^ x ≤ π ^ (5 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hx
  refine this.trans ?_
  have hx0 : 0 ≤ π ^ (5 / 8 : ℝ) := by positivity
  have h8 : (π ^ (5 / 8 : ℝ)) ^ 8 = π ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  have h5 : π ^ 5 ≤ (0.48⁻¹ : ℝ) ^ 8 := by
    have := Real.pi_lt_d2
    calc π ^ 5 ≤ 3.15 ^ 5 := pow_le_pow_left₀ Real.pi_pos.le this.le 5
      _ ≤ (0.48⁻¹ : ℝ) ^ 8 := by norm_num
  rw [← h8] at h5
  exact (pow_le_pow_iff_left₀ hx0 (by norm_num) (by norm_num : (8:ℕ) ≠ 0)).1 h5
theorem norm_inv_Gammaℝ_le_poly {w' : ℂ} (h1 : -8 ≤ w'.re) (h2 : w'.re ≤ 5 / 4) :
    ‖(Gammaℝ w')⁻¹‖ ≤ 24 / (0.48 * π) * Real.exp (π * |w'.im| / 2) *
      Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2)) * (1.25 * (|w'.im| + 1)) ^ (5 : ℝ) := by
  obtain ⟨hφ0, hφ, -, -⟩ := angle_facts w'.im
  rw [Gammaℝ_def, mul_inv, norm_mul, ← Complex.cpow_neg, norm_cpow_pi]
  have hre : (w' / 2).re = w'.re / 2 := by simp
  have him : (w' / 2).im = w'.im / 2 := by simp
  have hpi : π ^ (-(-w' / 2)).re ≤ 0.48⁻¹ := pi_rpow_le_208 (by simp; linarith)
  have hR := norm_inv_Gamma_le_refl (w := w' / 2) (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [him, abs_div, abs_two] at hR
  have hre1 : (1 - w' / 2).re = 1 - w'.re / 2 := by simp
  have him1 : (1 - w' / 2).im = -(w'.im / 2) := by simp
  have hG := norm_Gamma_le_rot (a := 1 - w' / 2) (by rw [hre1]; linarith) hφ0 hφ
  rw [hre1, him1, abs_neg, abs_div, abs_two] at hG
  have hΓ : Real.Gamma (1 - w'.re / 2) ≤ 24 := Gamma_le_24 (by linarith) (by linarith)
  have hc := cos_rpow_neg_le w'.im (a := 1 - w'.re / 2) (by linarith)
  have hc' : (1.25 * (|w'.im| + 1)) ^ (1 - w'.re / 2) ≤ (1.25 * (|w'.im| + 1)) ^ (5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg w'.im]) (by linarith)
  have hcp : 0 ≤ (Real.cos (π / 2 - 1 / (|w'.im| + 1))) ^ (-(1 - w'.re / 2)) :=
    Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts w'.im).2.2.1)) _
  have hΓ0 : 0 ≤ Real.Gamma (1 - w'.re / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hexp1 : Real.exp (π * (|w'.im| / 2)) = Real.exp (π * |w'.im| / 2) := by ring_nf
  have hexp2 : Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * (|w'.im| / 2))) =
      Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2)) := by ring_nf
  rw [hexp1] at hR; rw [hexp2] at hG
  have hGb : ‖Complex.Gamma (1 - w' / 2)‖ ≤ Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2)) * 24 *
      (1.25 * (|w'.im| + 1)) ^ (5 : ℝ) := by
    refine hG.trans ?_
    have he := Real.exp_pos (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp (by positivity)
  have hpos : 0 ≤ 1 / π * Real.exp (π * |w'.im| / 2) := by positivity
  calc π ^ (-(-w' / 2)).re * ‖(Complex.Gamma (w' / 2))⁻¹‖
      ≤ 0.48⁻¹ * (1 / π * Real.exp (π * |w'.im| / 2) * ‖Complex.Gamma (1 - w' / 2)‖) :=
        mul_le_mul hpi hR (norm_nonneg _) (by norm_num)
    _ ≤ 0.48⁻¹ * (1 / π * Real.exp (π * |w'.im| / 2) *
          (Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2)) * 24 *
            (1.25 * (|w'.im| + 1)) ^ (5 : ℝ))) := by
        gcongr
    _ = _ := by field_simp
theorem norm_LFunction_left_poly {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) {z : ℂ} (h1 : -8 ≤ z.re) (h2 : z.re ≤ 1 / 4) :
    ‖χ.LFunction z‖ ≤ 1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|z.im| + 9) *
      (1.25 * (|z.im| + 1)) ^ (10 : ℝ) := by
  have hN : N ≠ 1 := by
    rintro rfl; exact hχ1 (Subsingleton.elim _ _)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set s := 1 - z with hs
  have hz : z = 1 - s := by rw [hs]; ring
  have hsre : s.re = 1 - z.re := by simp [hs]
  have hsim : s.im = -z.im := by simp [hs]
  have hσ1 : 3 / 4 ≤ s.re := by rw [hsre]; linarith
  have hσ2 : s.re ≤ 9 := by rw [hsre]; linarith
  have hχi : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.1 h)
  set t := |z.im| with ht
  set φ := π / 2 - 1 / (t + 1) with hφ
  obtain ⟨-, -, -, hφt⟩ := angle_facts z.im
  set P := (1.25 * (t + 1)) ^ (5 : ℝ) with hP
  have hGs : ‖DirichletCharacter.gammaFactor χ⁻¹ s‖ ≤ 24 * Real.exp (-(φ * t / 2)) * P := by
    rcases χ⁻¹.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      have := norm_Gammaℝ_le_poly (s' := s) hσ1 (by linarith)
      rwa [hsim, abs_neg] at this
    · rw [ho.gammaFactor_def]
      have := norm_Gammaℝ_le_poly (s' := s + 1) (by simp; linarith) (by simp; linarith)
      have e : (s + 1).im = -z.im := by simp [hsim]
      rwa [e, abs_neg] at this
  have hΛ : DirichletCharacter.completedLFunction χ⁻¹ s =
      DirichletCharacter.gammaFactor χ⁻¹ s * χ⁻¹.LFunction s := by
    have hGs0 : DirichletCharacter.gammaFactor χ⁻¹ s ≠ 0 := by
      rcases χ⁻¹.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by linarith)
      · rw [ho.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ s (Or.inr hN)]
    field_simp
  have hG1 : ‖(DirichletCharacter.gammaFactor χ (1 - s))⁻¹‖ ≤
      24 / (0.48 * π) * Real.exp (π * t / 2) * Real.exp (-(φ * t / 2)) * P := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def, ← hz]; exact norm_inv_Gammaℝ_le_poly h1 (by linarith)
    · rw [ho.gammaFactor_def, ← hz]
      have := norm_inv_Gammaℝ_le_poly (w' := z + 1) (by simp; linarith) (by simp; linarith)
      have e : (z + 1).im = z.im := by simp
      rwa [e] at this
  have hL : χ.LFunction z = (N : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
      (DirichletCharacter.gammaFactor χ⁻¹ s * χ⁻¹.LFunction s) *
        (DirichletCharacter.gammaFactor χ (1 - s))⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hN), hz,
      hχ.completedLFunction_one_sub s, hΛ, div_eq_mul_inv]
  rw [hL, norm_mul, norm_mul, norm_mul, norm_mul, norm_rootNumber hχ, mul_one,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))]
  have hNp : (N : ℝ) ^ (s - 1 / 2).re ≤ (N : ℝ) ^ 9 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by simp; linarith)
  have hLs : ‖χ⁻¹.LFunction s‖ ≤ ((N : ℝ) + 1) * (t + 9) / (3 / 4) := by
    refine (norm_LFunction_le hχi (by linarith)).trans ?_
    have hsn : ‖s‖ ≤ t + 9 := by
      refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
      rw [hsim, abs_neg, abs_of_pos (by linarith : (0:ℝ) < s.re)]; linarith
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsn (by positivity)) (by norm_num) hσ1
  have hexp : Real.exp (-(φ * t / 2)) * (Real.exp (π * t / 2) * Real.exp (-(φ * t / 2))) ≤ Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have hφt' : (π / 2 - φ) * t ≤ 1 := hφt
    exact Real.exp_le_exp.2 (by linarith)
  have he1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have hP0 : 0 ≤ P := by positivity
  have hPP : P * P = (1.25 * (t + 1)) ^ (10 : ℝ) := by
    rw [hP, ← Real.rpow_add (by positivity)]; norm_num
  have hpi := Real.pi_gt_d2
  have hc : 24 * (24 / (0.48 * π)) * Real.exp 1 ≤ 1040 := by
    rw [div_eq_mul_inv]
    have : (0.48 * π)⁻¹ ≤ (0.48 * 3.14)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith [Real.exp_pos 1]
  calc (N : ℝ) ^ (s - 1 / 2).re * (‖DirichletCharacter.gammaFactor χ⁻¹ s‖ * ‖χ⁻¹.LFunction s‖) *
        ‖(DirichletCharacter.gammaFactor χ (1 - s))⁻¹‖
      ≤ (N : ℝ) ^ 9 * ((24 * Real.exp (-(φ * t / 2)) * P) * (((N : ℝ) + 1) * (t + 9) / (3 / 4))) *
          (24 / (0.48 * π) * Real.exp (π * t / 2) * Real.exp (-(φ * t / 2)) * P) := by
        gcongr
    _ = (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (t + 9) * (4 / 3) * (24 * (24 / (0.48 * π))) *
          (Real.exp (-(φ * t / 2)) * (Real.exp (π * t / 2) * Real.exp (-(φ * t / 2)))) * (P * P) := by
        ring
    _ ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (t + 9) * (4 / 3) * (24 * (24 / (0.48 * π))) *
          Real.exp 1 * (P * P) := by gcongr
    _ ≤ 1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (t + 9) * (1.25 * (t + 1)) ^ (10 : ℝ) := by
        rw [hPP]
        have hA : 0 ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (t + 9) * (1.25 * (t + 1)) ^ (10 : ℝ) := by positivity
        nlinarith
end TernaryGoldbach.Explicit
end
section
open Complex MeasureTheory Set Filter
open scoped Real
namespace TernaryGoldbach.Explicit
noncomputable def BP (N : ℕ) (T : ℝ) : ℝ :=
  1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) * (1.25 * (|T| + 11)) ^ (10 : ℝ)
theorem norm_L_le_BP {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {T : ℝ} {w : ℂ} (hw : w ∈ Metric.closedBall (2 + T * I) 10) :
    ‖χ.LFunction w‖ ≤ BP N T := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - (2 + T * I))
  have him := Complex.abs_im_le_norm (w - (2 + T * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, add_zero] at hre him
  have hwim1 : |w.im| ≤ |T| + 10 := by
    have := abs_sub_abs_le_abs_sub w.im T; linarith [abs_sub_comm w.im T]
  have hre1 : -8 ≤ w.re := by linarith [neg_abs_le (w.re - 2)]
  have hre2 : w.re ≤ 12 := by linarith [le_abs_self (w.re - 2)]
  rcases le_total w.re (1 / 4) with h | h
  · refine (norm_LFunction_left_poly hχ hχ1 hre1 h).trans ?_
    unfold BP
    have h1 : |w.im| + 9 ≤ |T| + 22 := by linarith
    have h2 : (1.25 * (|w.im| + 1)) ^ (10 : ℝ) ≤ (1.25 * (|T| + 11)) ^ (10 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hA : 0 ≤ 1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) h2 (by positivity) (by positivity)
  · refine (norm_LFunction_le hχ1 (by linarith)).trans ?_
    have hwn : ‖w‖ ≤ |T| + 22 := by
      refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
      rw [abs_of_pos (by linarith : (0:ℝ) < w.re)]; linarith
    have h4 : ((N : ℝ) + 1) * ‖w‖ / w.re ≤ 4 * ((N : ℝ) + 1) * (|T| + 22) := by
      rw [div_le_iff₀ (by linarith)]
      have hp : 0 ≤ 4 * ((N : ℝ) + 1) * (|T| + 22) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hwn (by positivity : (0:ℝ) ≤ (N : ℝ) + 1)
      have h2 := mul_le_mul_of_nonneg_left h hp
      nlinarith
    refine h4.trans ?_
    have h9 : (1:ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ hN1
    have hp : (1:ℝ) ≤ (1.25 * (|T| + 11)) ^ (10 : ℝ) :=
      Real.one_le_rpow (by nlinarith [abs_nonneg T]) (by norm_num)
    unfold BP
    have hq : 0 ≤ ((N : ℝ) + 1) * (|T| + 22) := by positivity
    calc 4 * ((N : ℝ) + 1) * (|T| + 22) = 4 * (((N : ℝ) + 1) * (|T| + 22)) := by ring
      _ ≤ 1400 * (N : ℝ) ^ 9 * (1.25 * (|T| + 11)) ^ (10 : ℝ) * (((N : ℝ) + 1) * (|T| + 22)) := by
        have : (4:ℝ) ≤ 1400 * (N : ℝ) ^ 9 * (1.25 * (|T| + 11)) ^ (10 : ℝ) := by nlinarith
        nlinarith
      _ = _ := by ring
end TernaryGoldbach.Explicit
end
section
open Complex MeasureTheory Set Filter Asymptotics
open scoped Real Topology
namespace TernaryGoldbach.Explicit
noncomputable def zetaF : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1
theorem zetaF_of_ne {s : ℂ} (hs : s ≠ 1) : zetaF s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _
theorem differentiableAt_zetaF_of_ne {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ zetaF s := by
  have : zetaF =ᶠ[𝓝 s] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using zetaF_of_ne ht
  exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
    this
theorem differentiable_zetaF : Differentiable ℂ zetaF := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact differentiableAt_zetaF_of_ne hs
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact differentiableAt_zetaF_of_ne ht
    · simpa only [zetaF, continuousAt_update_same] using riemannZeta_residue_one
noncomputable def saw (t : ℝ) : ℂ := ((⌊t⌋₊ : ℝ) : ℂ) - t
theorem norm_saw_le {t : ℝ} (ht : 0 ≤ t) : ‖saw t‖ ≤ 1 := by
  rw [saw, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (by linarith [Nat.floor_le ht])]
  linarith [Nat.lt_floor_add_one t]
theorem measurable_saw : Measurable saw := by
  unfold saw
  exact (Complex.measurable_ofReal.comp (measurable_from_nat.comp Nat.measurable_floor)).sub
    Complex.measurable_ofReal
noncomputable def Izeta (s : ℂ) : ℂ := ∫ t in Ioi (1:ℝ), saw t * (t : ℂ) ^ (-(s + 1))
theorem aesm_saw_integrand (s : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (volume.restrict (Ioi 1)) := by
  refine measurable_saw.aestronglyMeasurable.mul ?_
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  exact (Complex.continuousAt_ofReal_cpow_const t _
    (Or.inr (by have : (1:ℝ) < t := ht; positivity))).continuousWithinAt
theorem integrableOn_saw_integrand {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  refine ((integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul
    (1 : ℝ)).mono' (aesm_saw_integrand s) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' : (0:ℝ) < t := lt_trans one_pos ht
  rw [norm_mul, norm_cpow_neg ht']
  exact mul_le_mul_of_nonneg_right (norm_saw_le ht'.le) (Real.rpow_nonneg ht'.le _)
theorem hasDerivAt_Izeta {s₀ : ℂ} (hs : 0 < s₀.re) :
    HasDerivAt Izeta (∫ t in Ioi (1:ℝ), saw t * (t : ℂ) ^ (-(s₀ + 1)) * (-(Real.log t : ℂ))) s₀ := by
  set σ₀ := s₀.re
  have hball : ∀ s ∈ Metric.ball s₀ (σ₀ / 2), σ₀ / 2 < s.re := fun s hs' => by
    rw [Metric.mem_ball, dist_eq_norm] at hs'
    have := Complex.abs_re_le_norm (s - s₀)
    rw [Complex.sub_re] at this
    linarith [neg_abs_le (s.re - s₀.re)]
  have hbd : IntegrableOn (fun t : ℝ => (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 1))
    (F := fun s t => saw t * (t : ℂ) ^ (-(s + 1)))
    (F' := fun s t => saw t * (t : ℂ) ^ (-(s + 1)) * (-(Real.log t : ℂ))) (x₀ := s₀)
    (bound := fun t => (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1))
    (Metric.ball_mem_nhds s₀ (half_pos hs))
    (Filter.Eventually.of_forall fun s => aesm_saw_integrand s)
    (integrableOn_saw_integrand hs)
    ((aesm_saw_integrand s₀).mul
      (Complex.measurable_ofReal.comp Real.measurable_log).neg.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s hs' => by
      have ht' : (1:ℝ) < t := ht
      have ht0 : (0:ℝ) < t := by linarith
      have hσ := hball s hs'
      rw [norm_mul, norm_mul, norm_cpow_neg ht0, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht'.le)]
      have hlog : Real.log t ≤ t ^ (σ₀ / 4) / (σ₀ / 4) := Real.log_le_rpow_div ht0.le (by positivity)
      have hpow : t ^ (-(s.re + 1)) ≤ t ^ (-(σ₀ / 2) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith)
      have e : t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) = (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by
        rw [mul_div_assoc', ← Real.rpow_add ht0, show -(σ₀ / 2) - 1 + σ₀ / 4 = -(σ₀ / 4) - 1 by ring]
        field_simp
      calc ‖saw t‖ * t ^ (-(s.re + 1)) * Real.log t
          ≤ (1 : ℝ) * t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) :=
            mul_le_mul (mul_le_mul (norm_saw_le ht0.le) hpow (Real.rpow_nonneg ht0.le _)
              (by positivity)) hlog (Real.log_nonneg ht'.le) (by positivity)
          _ = (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by rw [mul_assoc, e]; ring))
    hbd
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s _ => by
      have ht0 : (0:ℝ) < t := lt_trans one_pos ht
      have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have h1 : HasDerivAt (fun s : ℂ => -(s + 1)) (-1) s := ((hasDerivAt_id s).add_const 1).neg
      refine ((h1.const_cpow (Or.inl ht0')).const_mul (saw t)).congr_deriv ?_
      rw [← Complex.ofReal_log ht0.le]; ring))
  exact h.2
theorem riemannZeta_eq_Izeta {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) + s * Izeta s := by
  have hs0 : 0 < s.re := by linarith
  rw [← LSeries_one_eq_riemannZeta hs]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
    simp
  have hsum : LSeriesSummable 1 s := by
    rw [show (1 : ℕ → ℂ) = fun _ => 1 from rfl]
    exact (LSeriesSummable_one_iff).2 hs
  rw [LSeries_eq_mul_integral _ zero_le_one hs hsum hO]
  have e1 : ∀ t : ℝ, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = ((⌊t⌋₊ : ℝ) : ℂ) := by
    intro t; simp
  simp_rw [e1]
  have hI1 : IntegrableOn (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    integrableOn_saw_integrand hs0
  have hI2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  have e2 : ∀ t ∈ Ioi (1:ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      saw t * (t : ℂ) ^ (-(s + 1)) + (t : ℂ) ^ (-s) := by
    intro t ht
    have ht' : (0:ℝ) < t := lt_trans one_pos ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht'.ne'
    rw [saw, sub_mul, show (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) by
      rw [show -s = 1 + -(s + 1) by ring, Complex.cpow_add _ _ ht0, Complex.cpow_one]]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_add hI1 hI2,
    integral_Ioi_cpow_of_lt (by simp; linarith) one_pos, Complex.ofReal_one, Complex.one_cpow]
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  rw [Izeta]
  field_simp
  ring
theorem zetaF_eq {s : ℂ} (hs : 0 < s.re) : zetaF s = s + s * (s - 1) * Izeta s := by
  set U := {s : ℂ | 0 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ zetaF U := fun z _ => differentiable_zetaF.analyticAt z
  have hg : AnalyticOnNhd ℂ (fun s => s + s * (s - 1) * Izeta s) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    exact (differentiableAt_id.add ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
      (hasDerivAt_Izeta hz).differentiableAt)).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ U := by show (0:ℝ) < (2:ℂ).re; norm_num
  have hev : zetaF =ᶠ[nhds (2 : ℂ)] fun s => s + s * (s - 1) * Izeta s := by
    have hopen : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1:ℝ) < (2:ℂ).re; norm_num)
    filter_upwards [hopen] with s hs1
    have hne : s ≠ 1 := by intro h; rw [h] at hs1; simp at hs1
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hne
    rw [zetaF_of_ne hne, riemannZeta_eq_Izeta hs1]
    field_simp
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h2 hev hs
theorem norm_zetaF_le {s : ℂ} (hs : 0 < s.re) : ‖zetaF s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by
  rw [zetaF_eq hs]
  have hb : ‖Izeta s‖ ≤ 1 / s.re := by
    have hi := (integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul (1 : ℝ)
    refine (norm_integral_le_of_norm_le hi ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => ?_))).trans (le_of_eq ?_)
    · have ht' : (0:ℝ) < t := lt_trans one_pos ht
      rw [norm_mul, norm_cpow_neg ht']
      exact mul_le_mul_of_nonneg_right (norm_saw_le ht'.le) (Real.rpow_nonneg ht'.le _)
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
        show -(s.re + 1) + 1 = -s.re by ring]
      have : s.re ≠ 0 := hs.ne'
      field_simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ ‖s‖ * ‖s - 1‖)
  rw [mul_one_div] at this
  linarith
end TernaryGoldbach.Explicit
end
section
open Complex MeasureTheory Set Filter Metric
open scoped Real Topology
namespace TernaryGoldbach.Explicit
theorem Gamma_le_40320 {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 9) : Real.Gamma x ≤ 40320 := by
  have h34 : Real.Gamma (3 / 4) ≤ 24 := Gamma_le_24 (by norm_num) (by norm_num)
  have h9 : Real.Gamma 9 = 40320 := by
    rw [show (9:ℝ) = ((8:ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 4) (y := 9) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [h9] at h
  exact h.trans (max_le (by linarith) le_rfl)
theorem norm_sin_le_mul (z : ℂ) : ‖Complex.sin z‖ ≤ 1.18 * ‖z‖ * Real.exp |z.im| := by
  have he : 1 ≤ Real.exp |z.im| := Real.one_le_exp (abs_nonneg _)
  by_cases h : ‖z‖ ≤ 1
  · have hb := Complex.sin_bound h
    have h1 : ‖Complex.sin z‖ ≤ ‖z - z ^ 3 / 6‖ + ‖z‖ ^ 5 / 100 := by
      have := norm_sub_norm_le (Complex.sin z) (z - z ^ 3 / 6); linarith
    have h2 : ‖z - z ^ 3 / 6‖ ≤ ‖z‖ + ‖z‖ ^ 3 / 6 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_pow]; norm_num
    have hz0 := norm_nonneg z
    have h3 : ‖z‖ ^ 3 ≤ ‖z‖ := by nlinarith [pow_le_one₀ hz0 h (n := 2)]
    have h5 : ‖z‖ ^ 5 ≤ ‖z‖ := by nlinarith [pow_le_one₀ hz0 h (n := 4)]
    nlinarith
  · push Not at h
    refine (norm_sin_le_exp z).trans ?_
    nlinarith [Real.exp_pos |z.im|]
theorem zetaF_left_eq {w : ℂ} (hw0 : w ≠ 0) (hre : w.re ≤ 1 / 4) :
    zetaF w = (w - 1) * (2 * (2 * π) ^ (-(1 - w)) * Complex.Gamma (1 - w) *
      Complex.sin (π * w / 2) * (zetaF (1 - w) / (-w))) := by
  have hw1 : w ≠ 1 := by intro h; rw [h] at hre; simp at hre; linarith
  have h1w : 1 - w ≠ 1 := by intro h; apply hw0; linear_combination -h
  have hFE := riemannZeta_one_sub (s := 1 - w) (fun n h => by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) h1w
  rw [show 1 - (1 - w) = w by ring] at hFE
  rw [zetaF_of_ne hw1, hFE, zetaF_of_ne h1w]
  have hcos : Complex.cos (π * (1 - w) / 2) = Complex.sin (π * w / 2) := by
    rw [show (π : ℂ) * (1 - w) / 2 = π / 2 - π * w / 2 by ring, Complex.cos_pi_div_two_sub]
  rw [hcos]
  field_simp
  ring
theorem norm_zetaF_left_poly {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ 1 / 4) :
    ‖zetaF w‖ ≤ 2 * 40320 * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) *
      ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
  have hpi := Real.pi_gt_three
  have hR0 : 0 < 1 - w.re := by linarith
  have hP1 : (1:ℝ) ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) :=
    Real.one_le_rpow (by nlinarith [abs_nonneg w.im]) (by norm_num)
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : zetaF 0 = 1 / 2 := by
      rw [zetaF_of_ne (by norm_num), riemannZeta_zero]; norm_num
    rw [h0]
    simp only [zero_sub, norm_neg, norm_one, Complex.zero_im, abs_zero, sub_zero, norm_zero,
      Complex.zero_re, mul_zero, zero_div, add_zero, mul_one, zero_add]
    norm_num
    have he := Real.exp_one_gt_d9
    nlinarith
  rw [zetaF_left_eq hw0 h2]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨hφ0, hφ, -, hφt⟩ := angle_facts w.im
  set φ := π / 2 - 1 / (|w.im| + 1) with hφdef
  have hcp : ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ ≤ 1 := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    simp; linarith
  have hre1 : (1 - w).re = 1 - w.re := by simp
  have him1 : |(1 - w).im| = |w.im| := by simp
  have hG : ‖Complex.Gamma (1 - w)‖ ≤ Real.exp (-(φ * |w.im|)) * 40320 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) := by
    have h := norm_Gamma_le_rot (a := 1 - w) (by rw [hre1]; linarith) hφ0 hφ
    rw [hre1, him1] at h
    refine h.trans ?_
    have hΓ := Gamma_le_40320 (x := 1 - w.re) (by linarith) (by linarith)
    have hc := cos_rpow_neg_le w.im (a := 1 - w.re) (by linarith)
    have hc' : (1.25 * (|w.im| + 1)) ^ (1 - w.re) ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg w.im]) (by linarith)
    have hcp0 : 0 ≤ (Real.cos φ) ^ (-(1 - w.re)) :=
      Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts w.im).2.2.1)) _
    have he := Real.exp_pos (-(φ * |w.im|))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp0 (by positivity)
  have hsin : ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := by
    refine (norm_sin_le_mul _).trans (le_of_eq ?_)
    have hn : ‖(π : ℂ) * w / 2‖ = π / 2 * ‖w‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num; ring
    have him : ((π : ℂ) * w / 2).im = π * w.im / 2 := by simp
    rw [hn, him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  have hZ : ‖zetaF (1 - w)‖ ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by
    have := norm_zetaF_le (s := 1 - w) (by rw [hre1]; linarith)
    rwa [hre1, show (1 - w - 1) = -w by ring, norm_neg] at this
  have hexp : Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2) ≤ Real.exp 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (π / 2 - φ) * |w.im| ≤ 1 := hφt
    nlinarith
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
  have hZ0 : 0 ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by positivity
  have hP0 : 0 ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) := by positivity
  have hsw : ‖Complex.sin (π * w / 2)‖ / ‖w‖ ≤ 1.18 * (π / 2) * Real.exp (π * |w.im| / 2) := by
    rw [div_le_iff₀ hwn]
    calc ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := hsin
      _ = _ := by ring
  calc ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
        ‖Complex.sin (π * w / 2)‖ * (‖zetaF (1 - w)‖ / ‖w‖))
      = ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
          (‖Complex.sin (π * w / 2)‖ / ‖w‖) * ‖zetaF (1 - w)‖) := by ring
    _ ≤ ‖w - 1‖ * (2 * 1 * (Real.exp (-(φ * |w.im|)) * 40320 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ)) *
          (1.18 * (π / 2) * Real.exp (π * |w.im| / 2)) *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))) := by gcongr
    _ = 2 * 40320 * 1.18 * (π / 2) * (Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2)) *
          (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by ring
    _ ≤ 2 * 40320 * 1.18 * (π / 2) * Real.exp 1 *
          (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
        gcongr
noncomputable def BPz (T : ℝ) : ℝ := 5.61e5 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ (9 : ℝ)
theorem BPz_ge (T : ℝ) : 5.61e5 * (|T| + 22) ^ 3 ≤ BPz T := by
  unfold BPz
  have : (1:ℝ) ≤ (1.25 * (|T| + 11)) ^ (9 : ℝ) := Real.one_le_rpow (by nlinarith [abs_nonneg T]) (by norm_num)
  have h0 : 0 ≤ 5.61e5 * (|T| + 22) ^ 3 := by positivity
  nlinarith
theorem norm_zetaF_le_BPz (T : ℝ) {w : ℂ} (hw : w ∈ closedBall (2 + T * I) 10) :
    ‖zetaF w‖ ≤ BPz T := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - (2 + T * I))
  have him := Complex.abs_im_le_norm (w - (2 + T * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, add_zero] at hre him
  have hwim1 : |w.im| ≤ |T| + 10 := by
    have := abs_sub_abs_le_abs_sub w.im T; linarith [abs_sub_comm w.im T]
  have hre1 : -8 ≤ w.re := by linarith [neg_abs_le (w.re - 2)]
  have hre2 : w.re ≤ 12 := by linarith [le_abs_self (w.re - 2)]
  have hT0 := abs_nonneg T
  have hwn : ‖w‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    have : |w.re| ≤ 12 := abs_le.2 ⟨by linarith, hre2⟩
    linarith
  have hw1 : ‖w - 1‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have : |(w - 1).re| ≤ 11 := by simp; rw [abs_le]; constructor <;> linarith
    have h2 : |(w - 1).im| = |w.im| := by simp
    linarith
  have h1w : ‖1 - w‖ ≤ |T| + 22 := by rw [norm_sub_rev]; exact hw1
  have hB := BPz_ge T
  rcases le_total w.re (1 / 4) with h | h
  · refine (norm_zetaF_left_poly hre1 h).trans ?_
    have hR : 3 / 4 ≤ 1 - w.re := by linarith
    have hX : ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ 1.38 * (|T| + 22) ^ 2 := by
      have h3 : ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ (|T| + 22) * (|T| + 22) / (3 / 4) := by
        apply div_le_div₀ (by positivity) (mul_le_mul h1w hwn (norm_nonneg _) (by positivity))
          (by norm_num) hR
      nlinarith
    have hP : (1.25 * (|w.im| + 1)) ^ (9 : ℝ) ≤ (1.25 * (|T| + 11)) ^ (9 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hpi := Real.pi_lt_d4
    have he := Real.exp_one_lt_d9
    calc 2 * 40320 * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) *
          ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))
        ≤ 2 * 40320 * 1.18 * (3.1416 / 2) * 2.7182818286 * (1.25 * (|T| + 11)) ^ (9 : ℝ) *
          (|T| + 22) * (1.38 * (|T| + 22) ^ 2) := by gcongr
      _ ≤ BPz T := by
          unfold BPz
          have hx : 0 ≤ (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ (9 : ℝ) := by positivity
          have : (2 * 40320 * 1.18 * (3.1416 / 2) * 2.7182818286 * 1.38 : ℝ) ≤ 5.61e5 := by norm_num
          calc 2 * 40320 * 1.18 * (3.1416 / 2) * 2.7182818286 * (1.25 * (|T| + 11)) ^ (9 : ℝ) *
                (|T| + 22) * (1.38 * (|T| + 22) ^ 2)
              = (2 * 40320 * 1.18 * (3.1416 / 2) * 2.7182818286 * 1.38) *
                ((|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ (9 : ℝ)) := by ring
            _ ≤ 5.61e5 * ((|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ (9 : ℝ)) :=
                mul_le_mul_of_nonneg_right this hx
            _ = _ := by ring
  · refine (norm_zetaF_le (by linarith)).trans ?_
    have h3 : ‖w‖ * ‖w - 1‖ / w.re ≤ (|T| + 22) * (|T| + 22) / (1 / 4) :=
      div_le_div₀ (by positivity) (mul_le_mul hwn hw1 (norm_nonneg _) (by positivity)) (by norm_num) h
    have : ‖w‖ + ‖w‖ * ‖w - 1‖ / w.re ≤ 5 * (|T| + 22) ^ 2 := by nlinarith
    refine this.trans ?_
    have : 5 * (|T| + 22) ^ 2 ≤ 5.61e5 * (|T| + 22) ^ 3 := by
      have h22 : (22:ℝ) ≤ |T| + 22 := by linarith
      nlinarith [sq_nonneg (|T| + 22)]
    linarith
end TernaryGoldbach.Explicit
end
section
namespace GoldbachGRHInterface
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
end GoldbachGRHInterface
end
section
open scoped BigOperators Topology
open Set Filter
namespace GoldbachGRHZeroFamily
variable {N : ℕ} [NeZero N]
noncomputable def poleRemovedL (χ : DirichletCharacter ℂ N) : ℂ → ℂ := by
  classical
  exact if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N
    else DirichletCharacter.LFunction χ
theorem differentiable_poleRemovedL (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (poleRemovedL χ) := by
  classical
  by_cases hχ : χ = 1
  · simpa only [poleRemovedL, ite_eq_left hχ] using
      DirichletCharacter.differentiable_LFunctionTrivChar₁ N
  · simpa only [poleRemovedL, ite_eq_right hχ] using
      DirichletCharacter.differentiable_LFunction hχ
theorem LFunction_two_ne_zero (χ : DirichletCharacter ℂ N) :
    DirichletCharacter.LFunction χ 2 ≠ 0 := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ (by norm_num)]
  exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ (by norm_num)
theorem poleRemovedL_eq_zero_iff (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : z ≠ 1) :
    poleRemovedL χ z = 0 ↔ DirichletCharacter.LFunction χ z = 0 := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    simp [poleRemovedL, DirichletCharacter.LFunctionTrivChar₁, hz, sub_eq_zero,
      DirichletCharacter.LFunctionTrivChar]
  · simp only [poleRemovedL, ite_eq_right hχ]
theorem poleRemovedL_two_ne_zero (χ : DirichletCharacter ℂ N) :
    poleRemovedL χ 2 ≠ 0 := by
  exact (poleRemovedL_eq_zero_iff χ (by norm_num)).not.mpr (LFunction_two_ne_zero χ)
theorem finite_zeros_in_compact {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {w : ℂ} (hw : f w ≠ 0) {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ f ⁻¹' {0}).Finite := by
  have hcod : (f ⁻¹' {0})ᶜ ∈ codiscrete ℂ := by
    simpa only [Set.preimage_compl] using
      (show AnalyticOnNhd ℂ f Set.univ from fun z _ ↦ hf.analyticAt z)
        |>.preimage_zero_mem_codiscrete hw
  have hclosed : IsClosed (f ⁻¹' {0}) := by
    simpa using (mem_codiscrete'.mp hcod).1
  have hdiscrete : IsDiscrete (f ⁻¹' {0}) := by
    simpa using (mem_codiscrete'.mp hcod).2
  exact (hK.inter_right hclosed).finite (hdiscrete.mono Set.inter_subset_right)
def truncatedZeros (χ : DirichletCharacter ℂ N) (T : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ DirichletCharacter.LFunction χ z = 0}
theorem finite_truncatedZeros (χ : DirichletCharacter ℂ N) (T : ℝ) :
    (truncatedZeros χ T).Finite := by
  have hfinite := finite_zeros_in_compact (differentiable_poleRemovedL χ)
    (poleRemovedL_two_ne_zero χ) (isCompact_closedBall (0 : ℂ) (|T| + 1))
  apply hfinite.subset
  intro z hz
  obtain ⟨hre0, hre1, him, hzero⟩ := hz
  have hne : z ≠ 1 := by
    intro heq
    subst z
    norm_num at hre1
  refine ⟨?_, (poleRemovedL_eq_zero_iff χ hne).mpr hzero⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hn := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hre0] at hn
  have hT := le_abs_self T
  linarith
noncomputable instance truncatedZerosFintype (χ : DirichletCharacter ℂ N) (T : ℝ) :
    Fintype (truncatedZeros χ T) := (finite_truncatedZeros χ T).fintype
theorem analyticOnNhd_LFunction_compl_one (χ : DirichletCharacter ℂ N) :
    AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
  apply DifferentiableOn.analyticOnNhd _ isClosed_singleton.isOpen_compl
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  exact DirichletCharacter.differentiableAt_LFunction χ z
    (Or.inl (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz))
theorem LFunction_order_ne_top (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : z ≠ 1) :
    analyticOrderAt (DirichletCharacter.LFunction χ) z ≠ ⊤ := by
  apply (analyticOnNhd_LFunction_compl_one χ).analyticOrderAt_ne_top_of_isPreconnected
    (x := 2) (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    (by norm_num) (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz)
  rw [analyticOrderAt_eq_zero.mpr (Or.inr (LFunction_two_ne_zero χ))]
  simp
theorem zeroMultiplicity_pos {χ : DirichletCharacter ℂ N} {T : ℝ}
    (z : truncatedZeros χ T) :
    0 < analyticOrderNatAt (DirichletCharacter.LFunction χ) z := by
  have hz : (z : ℂ) ≠ 1 := by
    intro heq
    have h := z.2.2.1
    rw [heq] at h
    norm_num at h
  have ha : AnalyticAt ℂ (DirichletCharacter.LFunction χ) z :=
    analyticOnNhd_LFunction_compl_one χ z
      (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz)
  have ho : analyticOrderAt (DirichletCharacter.LFunction χ) z ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨ha, z.2.2.2.2⟩
  apply Nat.pos_of_ne_zero
  intro hzero
  have heq := Nat.cast_analyticOrderNatAt (LFunction_order_ne_top χ hz)
  rw [hzero] at heq
  exact ho heq.symm
def ZeroOccurrence (χ : DirichletCharacter ℂ N) (T : ℝ) :=
  Σ z : truncatedZeros χ T, Fin (analyticOrderNatAt (DirichletCharacter.LFunction χ) z)
noncomputable instance zeroOccurrenceFintype (χ : DirichletCharacter ℂ N) (T : ℝ) :
    Fintype (ZeroOccurrence χ T) := inferInstanceAs (Fintype (Σ z : truncatedZeros χ T,
      Fin (analyticOrderNatAt (DirichletCharacter.LFunction χ) z)))
def zeroValue {χ : DirichletCharacter ℂ N} {T : ℝ} (i : ZeroOccurrence χ T) : ℂ :=
  i.1.1
noncomputable def zeroCount (χ : DirichletCharacter ℂ N) (T : ℝ) : ℕ :=
  Fintype.card (ZeroOccurrence χ T)
theorem zeroValue_zero {χ : DirichletCharacter ℂ N} {T : ℝ} (i : ZeroOccurrence χ T) :
    DirichletCharacter.LFunction χ (zeroValue i) = 0 := i.1.2.2.2.2
theorem zeroValue_height {χ : DirichletCharacter ℂ N} {T : ℝ} (i : ZeroOccurrence χ T) :
    |(zeroValue i).im| ≤ T := i.1.2.2.2.1
theorem zeroValue_re_of_grh (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {χ : DirichletCharacter ℂ N} {T : ℝ} (i : ZeroOccurrence χ T) :
    (zeroValue i).re = 1 / 2 :=
  hGRH N χ (zeroValue i) i.1.2.1 i.1.2.2.1 (zeroValue_zero i)
end GoldbachGRHZeroFamily
end
section
open scoped BigOperators Topology
open Set Filter MeromorphicOn
namespace GoldbachGRHZeroFamily
variable {N : ℕ} [NeZero N]
theorem poleRemovedL_order_eq (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : z ≠ 1) :
    analyticOrderAt (poleRemovedL χ) z =
      analyticOrderAt (DirichletCharacter.LFunction χ) z := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    have hevent : poleRemovedL (1 : DirichletCharacter ℂ N) =ᶠ[𝓝 z]
        (fun w ↦ (w - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) w) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [poleRemovedL, DirichletCharacter.LFunctionTrivChar₁,
        DirichletCharacter.LFunctionTrivChar, hw]
    rw [analyticOrderAt_congr hevent, analyticOrderAt_fun_mul]
    · have horder : analyticOrderAt (fun w : ℂ ↦ w - 1) z = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr (sub_ne_zero.mpr hz))
      rw [horder, zero_add]
    · exact analyticAt_id.sub analyticAt_const
    · exact analyticOnNhd_LFunction_compl_one 1 z
        (by simpa only [mem_compl_iff, mem_singleton_iff] using hz)
  · simp only [poleRemovedL, ite_eq_right hχ]
theorem poleRemovedL_divisor_eq_multiplicity (χ : DirichletCharacter ℂ N)
    {K : Set ℂ} {z : ℂ} (hz : z ≠ 1) (hzK : z ∈ K) :
    divisor (poleRemovedL χ) K z =
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℤ) := by
  have ha : AnalyticOnNhd ℂ (poleRemovedL χ) K :=
    fun w _ ↦ (differentiable_poleRemovedL χ).analyticAt w
  rw [ha.divisor_apply hzK, poleRemovedL_order_eq χ hz,
    ← Nat.cast_analyticOrderNatAt (LFunction_order_ne_top χ hz)]
  simp
end GoldbachGRHZeroFamily
end
section
namespace GoldbachGRHCenterBounds
open Finset
theorem inv_sq_le_telescoping {x : ℝ} (hx : 1 ≤ x) :
    1 / x ^ 2 ≤ 2 / x - 2 / (x + 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx1 : 0 < x + 1 := by linarith
  calc
    1 / x ^ 2 ≤ 2 / (x * (x + 1)) := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hx0) (mul_pos hx0 hx1)).mpr
      nlinarith
    _ = 2 / x - 2 / (x + 1) := by
      field_simp
      ring
theorem sum_inv_nat_succ_sq_le (N : ℕ) :
    (∑ n ∈ range N, 1 / ((n : ℝ) + 1) ^ 2) ≤
      2 - 2 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    calc
      _ ≤ (2 - 2 / ((N : ℝ) + 1)) + 1 / ((N : ℝ) + 1) ^ 2 := add_le_add ih le_rfl
      _ ≤ _ := by
        have h := inv_sq_le_telescoping (x := (N : ℝ) + 1)
          (by linarith [Nat.cast_nonneg (α := ℝ) N])
        simp only [Nat.cast_add, Nat.cast_one]
        linarith
theorem summable_inv_nat_succ_sq :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  apply summable_of_sum_range_le (c := 2) (fun n => by positivity)
  intro N
  exact (sum_inv_nat_succ_sq_le N).trans (sub_le_self _ (by positivity))
theorem tsum_inv_nat_succ_sq_le_two :
    (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) ≤ 2 := by
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro N
  exact (sum_inv_nat_succ_sq_le N).trans (sub_le_self _ (by positivity))
theorem norm_LSeries_le_two_of_bounded {f : ℕ → ℂ}
    (hf : ∀ n ≠ 0, ‖f n‖ ≤ 1) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖LSeries f s‖ ≤ 2 := by
  have hs1 : 1 < s.re := lt_of_lt_of_le (by norm_num) hs
  have hsum : Summable (LSeries.term f s) :=
    LSeriesSummable_of_bounded_of_one_lt_re hf hs1
  have hterm (n : ℕ) :
      ‖LSeries.term f s (n + 1)‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
    calc
      _ ≤ ‖LSeries.term f (2 : ℂ) (n + 1)‖ :=
        LSeries.norm_term_le_of_re_le_re f (by simpa using hs) _
      _ ≤ _ := by
        simp only [LSeries.norm_term_eq, Nat.succ_ne_zero, ite_false,
          show (2 : ℂ).re = (2 : ℝ) by norm_num,
          Real.rpow_two, Nat.cast_add, Nat.cast_one]
        exact div_le_div_of_nonneg_right (hf (n + 1) (by omega)) (sq_nonneg _)
  change ‖∑' n, LSeries.term f s n‖ ≤ 2
  rw [hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  exact (tsum_of_norm_bounded summable_inv_nat_succ_sq.hasSum hterm).trans
    tsum_inv_nat_succ_sq_le_two
theorem norm_LFunction_ge_half_of_two_le_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 2 ≤ s.re) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hs1 : 1 < s.re := lt_of_lt_of_le (by norm_num) hs
  let f : ℕ → ℂ := fun n => χ (n : ZMod q) * (ArithmeticFunction.moebius n : ℂ)
  have hf : ∀ n ≠ 0, ‖f n‖ ≤ 1 := by
    intro n hn
    dsimp only [f]
    rw [norm_mul]
    have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      norm_cast
      exact ArithmeticFunction.abs_moebius_le_one
    calc
      _ ≤ 1 * 1 := mul_le_mul (χ.norm_le_one _) hμ (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul _
  have hbound : ‖LSeries f s‖ ≤ 2 := norm_LSeries_le_two_of_bounded hf hs
  have hproduct : LSeries (fun n : ℕ => χ (n : ZMod q)) s * LSeries f s = 1 :=
    DirichletCharacter.LSeries.mul_mu_eq_one χ hs1
  have hnproduct := congrArg norm hproduct
  rw [norm_mul, norm_one] at hnproduct
  have h := mul_le_mul_of_nonneg_left hbound
    (norm_nonneg (LSeries (fun n : ℕ => χ (n : ZMod q)) s))
  rw [hnproduct] at h
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  linarith
theorem norm_LFunction_two_add_mul_I_ge_half {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ (2 + (t : ℂ) * Complex.I)‖ :=
  norm_LFunction_ge_half_of_two_le_re χ (by simp)
end GoldbachGRHCenterBounds
end
section
open scoped BigOperators Topology
open Set Filter Metric MeromorphicOn
namespace GoldbachGRHZeroFamily
variable {N : ℕ} [NeZero N]
theorem poleRemovedL_one_eq_zetaF :
    poleRemovedL (1 : DirichletCharacter ℂ 1) = TernaryGoldbach.Explicit.zetaF := by
  classical
  funext s
  simp only [poleRemovedL, ite_true, DirichletCharacter.LFunctionTrivChar₁,
    TernaryGoldbach.Explicit.zetaF, DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_modOne_eq]
  simp
theorem norm_poleRemovedL_center_ge_half (χ : DirichletCharacter ℂ N) (t : ℝ) :
    (1 / 2 : ℝ) ≤ ‖poleRemovedL χ (2 + (t : ℂ) * Complex.I)‖ := by
  classical
  have hc : (2 + (t : ℂ) * Complex.I : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hL := GoldbachGRHCenterBounds.norm_LFunction_two_add_mul_I_ge_half χ t
  by_cases hχ : χ = 1
  · subst χ
    rw [poleRemovedL, ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hc, DirichletCharacter.LFunctionTrivChar, norm_mul]
    have hn : 1 ≤ ‖(2 + (t : ℂ) * Complex.I : ℂ) - 1‖ := by
      have h := Complex.re_le_norm ((2 + (t : ℂ) * Complex.I : ℂ) - 1)
      norm_num at h
      linarith
    nlinarith [norm_nonneg (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)
      (2 + (t : ℂ) * Complex.I))]
  · simpa only [poleRemovedL, ite_eq_right hχ] using hL
end GoldbachGRHZeroFamily
end
section
open Complex Metric
namespace GoldbachGRHZeroFamily
variable {N : ℕ} [NeZero N]
noncomputable def polynomialDiskBound (N : ℕ) (t : ℝ) : ℝ :=
  1000000 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|t| + 22) ^ 3 *
    ((5 / 4 : ℝ) * (|t| + 11)) ^ 10
theorem polynomialDiskBound_pos (t : ℝ) : 0 < polynomialDiskBound N t := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  unfold polynomialDiskBound
  positivity
theorem norm_poleRemovedL_le_half_polynomialDiskBound
    (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall (2 + (t : ℂ) * I) 10) :
    ‖poleRemovedL χ z‖ ≤ polynomialDiskBound N t / 2 := by
  classical
  have ha : 1 ≤ |t| + 22 := by linarith [abs_nonneg t]
  have hp : 1 ≤ (5 / 4 : ℝ) * (|t| + 11) := by linarith [abs_nonneg t]
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le
  by_cases hχ : χ = 1
  · subst χ
    have hlevel : N = 1 := by
      simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one]
        using hprim.symm
    subst N
    rw [poleRemovedL_one_eq_zetaF]
    refine (TernaryGoldbach.Explicit.norm_zetaF_le_BPz t hz).trans ?_
    unfold TernaryGoldbach.Explicit.BPz polynomialDiskBound
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpow : ((5 / 4 : ℝ) * (|t| + 11)) ^ 9 ≤
        ((5 / 4 : ℝ) * (|t| + 11)) ^ 10 := pow_le_pow_right₀ hp (by norm_num)
    calc
      _ ≤ 1000000 * (|t| + 22) ^ 3 * ((5 / 4 : ℝ) * (|t| + 11)) ^ 10 := by
        gcongr
        · norm_num
        · simpa only [show (1.25 : ℝ) = 5 / 4 by norm_num] using hpow
      _ = _ := by norm_num; ring
  · rw [poleRemovedL, ite_eq_right hχ]
    refine (TernaryGoldbach.Explicit.norm_L_le_BP hprim hχ hz).trans ?_
    unfold TernaryGoldbach.Explicit.BP polynomialDiskBound
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have ha3 : |t| + 22 ≤ (|t| + 22) ^ 3 := by nlinarith [sq_nonneg (|t| + 22 - 1)]
    calc
      _ ≤ 500000 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|t| + 22) ^ 3 *
          ((5 / 4 : ℝ) * (|t| + 11)) ^ 10 := by
        gcongr <;> norm_num
      _ = _ := by ring
theorem norm_poleRemovedL_le_polynomialDiskBound
    (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall (2 + (t : ℂ) * I) 10) :
    ‖poleRemovedL χ z‖ ≤ polynomialDiskBound N t := by
  exact (norm_poleRemovedL_le_half_polynomialDiskBound χ hprim t hz).trans
    (by linarith [polynomialDiskBound_pos (N := N) t])
theorem norm_poleRemovedL_center_lt_polynomialDiskBound
    (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (t : ℝ) :
    ‖poleRemovedL χ (2 + (t : ℂ) * I)‖ < polynomialDiskBound N t := by
  exact (norm_poleRemovedL_le_half_polynomialDiskBound χ hprim t
    (mem_closedBall_self (by norm_num))).trans_lt
      (by linarith [polynomialDiskBound_pos (N := N) t])
theorem log_polynomialDiskBound_le {u t : ℝ} (hu : 2 ≤ u) (ht : |t| ≤ 2 * u) :
    Real.log (polynomialDiskBound N t) ≤ 95 * Real.log ((N : ℝ) * u) := by
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le
  have hN0 : 0 < (N : ℝ) := by linarith
  have hu0 : 0 < u := by linarith
  have hNu : 2 ≤ (N : ℝ) * u := by nlinarith
  have hNu0 : 0 < (N : ℝ) * u := by positivity
  have hL2 : Real.log 2 ≤ Real.log ((N : ℝ) * u) :=
    Real.log_le_log (by norm_num) hNu
  have hLN : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) * u) :=
    Real.log_le_log hN0 (by nlinarith)
  have hLN1 : Real.log ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) * u) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hC : Real.log (1000000 : ℝ) ≤ 20 * Real.log ((N : ℝ) * u) := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ 20) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 20 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hL2 (by norm_num)
  have ha : Real.log (|t| + 22) ≤ 5 * Real.log ((N : ℝ) * u) := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ 4 * ((N : ℝ) * u)) :=
        Real.log_le_log (by positivity) (by norm_num; nlinarith)
      _ = 4 * Real.log 2 + Real.log ((N : ℝ) * u) := by
        rw [Real.log_mul (by positivity) hNu0.ne', Real.log_pow]; norm_num
      _ ≤ _ := by linarith
  have hp : Real.log ((5 / 4 : ℝ) * (|t| + 11)) ≤
      5 * Real.log ((N : ℝ) * u) := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ 4 * ((N : ℝ) * u)) :=
        Real.log_le_log (by positivity) (by norm_num; nlinarith)
      _ = 4 * Real.log 2 + Real.log ((N : ℝ) * u) := by
        rw [Real.log_mul (by positivity) hNu0.ne', Real.log_pow]; norm_num
      _ ≤ _ := by linarith
  have heq : Real.log (polynomialDiskBound N t) = Real.log (1000000 : ℝ) +
      9 * Real.log (N : ℝ) + Real.log ((N : ℝ) + 1) +
      3 * Real.log (|t| + 22) + 10 * Real.log ((5 / 4 : ℝ) * (|t| + 11)) := by
    rw [polynomialDiskBound,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    norm_num
  rw [heq]
  linarith
theorem log_polynomialDiskBound_ratio_le
    (χ : DirichletCharacter ℂ N) {u t : ℝ} (hu : 2 ≤ u) (ht : |t| ≤ 2 * u) :
    Real.log (polynomialDiskBound N t /
      ‖poleRemovedL χ (2 + (t : ℂ) * I)‖) ≤ 96 * Real.log ((N : ℝ) * u) := by
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le
  have hcenter := norm_poleRemovedL_center_ge_half χ t
  have hcpos : 0 < ‖poleRemovedL χ (2 + (t : ℂ) * I)‖ := by linarith
  have hBpos := polynomialDiskBound_pos (N := N) t
  have hratio : polynomialDiskBound N t /
      ‖poleRemovedL χ (2 + (t : ℂ) * I)‖ ≤ 2 * polynomialDiskBound N t := by
    apply (div_le_iff₀ hcpos).mpr
    nlinarith
  have hL2 : Real.log 2 ≤ Real.log ((N : ℝ) * u) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  calc
    _ ≤ Real.log (2 * polynomialDiskBound N t) :=
      Real.log_le_log (div_pos hBpos hcpos) hratio
    _ = Real.log 2 + Real.log (polynomialDiskBound N t) :=
      Real.log_mul (by norm_num) hBpos.ne'
    _ ≤ _ := by linarith [log_polynomialDiskBound_le (N := N) hu ht]
end GoldbachGRHZeroFamily
end
section
open Complex Metric Set Filter Topology
namespace TernaryGoldbach.Explicit
variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
noncomputable abbrev divB (f : ℂ → ℂ) (c : ℂ) (R : ℝ) := MeromorphicOn.divisor f (closedBall c R)
theorem divB_finite (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : (divB f c R).support.Finite :=
  (divB f c R).finiteSupport (isCompact_closedBall c R)
noncomputable def zerosIn (f : ℂ → ℂ) (c : ℂ) (R r : ℝ) : Finset ℂ :=
  (divB_finite f c R).toFinset.filter fun u => ‖u - c‖ < r
theorem preperfect_closedBall (hR : 0 < R) : Preperfect (closedBall c R) := by
  rw [← closure_ball c hR.ne']
  exact (isOpen_ball.preperfect).perfect_closure.acc
theorem factor_ball (hf : Differentiable ℂ f) (hfc : f c ≠ 0) (hR : 0 < R) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c R) ∧ (∀ z ∈ ball c (R / 2), g z ≠ 0) ∧
      ∀ z ∈ closedBall c R,
        f z = (∏ u ∈ zerosIn f c R (R / 2), (z - u) ^ (divB f c R u).toNat) * g z := by
  have hfa : AnalyticOnNhd ℂ f (closedBall c R) := fun z _ => hf.analyticAt z
  have hfa' : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hc0 : analyticOrderAt f c ≠ ⊤ := by
    rw [(hf.analyticAt c).analyticOrderAt_eq_zero.2 hfc]; simp
  have h₂f : ∀ u : closedBall c R, meromorphicOrderAt f u ≠ ⊤ := fun u => by
    rw [(hf.analyticAt u).meromorphicOrderAt_eq]
    have := hfa'.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ c)
      (mem_univ (u : ℂ)) hc0
    intro h
    apply this
    cases hk : analyticOrderAt f u <;> simp_all
  obtain ⟨g, hg, hg0, hfg⟩ := hfa.meromorphicOn.extract_zeros_poles h₂f (divB_finite f c R)
  set D := divB f c R with hD
  set S := (divB_finite f c R).toFinset with hS
  have hDnn : ∀ u, 0 ≤ D u := fun u => (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa) u
  have hP : ∀ z, (∏ᶠ u, (· - u) ^ D u) z = ∏ u ∈ S, (z - u) ^ (D u).toNat := by
    intro z
    rw [Function.FactorizedRational.finprod_eq_fun (divB_finite f c R)]
    simp only
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    · refine Finset.prod_congr rfl fun u _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hDnn u)]
    · intro u hu
      rw [Function.mem_mulSupport] at hu
      simp only [hS, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0; apply hu; rw [h0, zpow_zero]
  have heq : ∀ z ∈ closedBall c R, f z = (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z := by
    intro z hz
    have hPa : AnalyticAt ℂ (fun z => (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z) z := by
      refine AnalyticAt.mul ?_ (hg z hz)
      exact Finset.analyticAt_fun_prod _ fun u _ => ((analyticAt_id.sub analyticAt_const).pow _)
    have hfg' : f =ᶠ[codiscreteWithin (closedBall c R)]
        (fun z => (∏ u ∈ S, (z - u) ^ (D u).toNat) * g z) := by
      refine hfg.trans (Filter.Eventually.of_forall fun w => ?_)
      simp only [Pi.smul_apply', smul_eq_mul]
      rw [hP w]
    have h := (hf.analyticAt z).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      hPa.meromorphicAt hz (preperfect_closedBall hR) hfg'
    exact tendsto_nhds_unique ((hf.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      (hPa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr' h.symm)
  set Sout := S.filter fun u => ¬ ‖u - c‖ < R / 2
  refine ⟨fun z => (∏ u ∈ Sout, (z - u) ^ (D u).toNat) * g z, ?_, ?_, ?_⟩
  · intro z hz
    refine AnalyticAt.mul ?_ (hg z hz)
    exact Finset.analyticAt_fun_prod _ fun u _ => ((analyticAt_id.sub analyticAt_const).pow _)
  · intro z hz
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ ?_)
      (hg0 ⟨z, ball_subset_closedBall (ball_subset_ball (by linarith) hz)⟩)
    intro h
    rw [sub_eq_zero] at h
    rw [Finset.mem_filter] at hu
    rw [mem_ball, dist_eq_norm, h] at hz
    exact hu.2 hz
  · intro z hz
    rw [heq z hz, zerosIn, ← mul_assoc, Finset.prod_filter_mul_prod_filter_not]
noncomputable def Pin (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  ∏ u ∈ zerosIn f c R (R / 2), (z - u) ^ (divB f c R u).toNat
theorem mem_zerosIn {f : ℂ → ℂ} {c u : ℂ} {R r : ℝ} (hu : u ∈ zerosIn f c R r) :
    ‖u - c‖ < r ∧ divB f c R u ≠ 0 := by
  rw [zerosIn, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support] at hu
  exact ⟨hu.2, hu.1⟩
theorem ne_of_mem_zerosIn (hf : Differentiable ℂ f) (hfc : f c ≠ 0) {u : ℂ} {r : ℝ}
    (hu : u ∈ zerosIn f c R r) : u ≠ c := by
  rintro rfl
  apply (mem_zerosIn hu).2
  by_cases hcR : u ∈ closedBall u R
  · rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (closedBall u R)) hcR,
      (hf.analyticAt u).analyticOrderAt_eq_zero.2 hfc]
    simp
  · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hcR
theorem logDeriv_Pin {z : ℂ} (hz : ∀ u ∈ zerosIn f c R (R / 2), z ≠ u) :
    logDeriv (Pin f c R) z = ∑ u ∈ zerosIn f c R (R / 2), ((divB f c R u).toNat : ℂ) / (z - u) := by
  have e : Pin f c R = ∏ u ∈ zerosIn f c R (R / 2), (fun z => (z - u) ^ (divB f c R u).toNat) := by
    ext w; simp [Pin, Finset.prod_apply]
  rw [e, logDeriv_prod (f := fun (u : ℂ) (w : ℂ) => (w - u) ^ (divB f c R u).toNat) (x := z)
    (fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hz u hu)))
    (fun u _ => (differentiableAt_id.sub_const u).pow _)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hd : DifferentiableAt ℂ (fun w : ℂ => w - u) z := differentiableAt_id.sub_const u
  rw [logDeriv_fun_pow hd, logDeriv_apply, deriv_sub_const, deriv_id'']
  ring
set_option maxHeartbeats 1000000 in
theorem landau (hf : Differentiable ℂ f) (hfc : f c ≠ 0) (hR : 0 < R) {B : ℝ}
    (hB : ∀ z ∈ closedBall c R, ‖f z‖ ≤ B) (hBc : ‖f c‖ < B) {z : ℂ} (hz : z ∈ closedBall c (R / 4))
    (hfz : f z ≠ 0) :
    ‖logDeriv f z - ∑ u ∈ zerosIn f c R (R / 2), ((divB f c R u).toNat : ℂ) / (z - u)‖ ≤
      48 * Real.log (B / ‖f c‖) / R := by
  obtain ⟨g, hg, hg0, hfg⟩ := factor_ball hf hfc hR
  set Z := zerosIn f c R (R / 2) with hZ
  set A := Real.log (B / ‖f c‖) with hA
  have hfc0 : 0 < ‖f c‖ := norm_pos_iff.2 hfc
  have hA0 : 0 < A := Real.log_pos (by rw [one_lt_div hfc0]; exact hBc)
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hfg' : ∀ w ∈ closedBall c R, f w = Pin f c R w * g w := hfg
  have hPc : Pin f c R c ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (ne_of_mem_zerosIn hf hfc hu).symm)
  have hgc : g c ≠ 0 := hg0 c (mem_ball_self (by linarith))
  have hgd : DifferentiableOn ℂ g (closedBall c R) := hg.differentiableOn
  have hmax : ∀ w ∈ closedBall c R, ‖g w‖ ≤ B / ‖Pin f c R c‖ := by
    intro w hw
    have hdc : DiffContOnCl ℂ g (ball c R) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball c hR.ne']; exact hgd
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (fun v hv => ?_)
      (by rw [closure_ball c hR.ne']; exact hw)
    rw [frontier_ball c hR.ne', mem_sphere, dist_eq_norm] at hv
    have hvR : v ∈ closedBall c R := by rw [mem_closedBall, dist_eq_norm, hv]
    have hPv : ‖Pin f c R c‖ ≤ ‖Pin f c R v‖ := by
      simp only [Pin, norm_prod, norm_pow]
      refine Finset.prod_le_prod₀ (fun u _ => by positivity) fun u hu => ?_
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have h1 := (mem_zerosIn hu).1
      have h2 : ‖v - c‖ ≤ ‖v - u‖ + ‖u - c‖ := by
        calc ‖v - c‖ = ‖(v - u) + (u - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_sub_rev c u]; linarith
    have hPv0 : 0 < ‖Pin f c R c‖ := norm_pos_iff.2 hPc
    have := hB v hvR
    rw [hfg' v hvR, norm_mul] at this
    rw [le_div_iff₀ hPv0]
    calc ‖g v‖ * ‖Pin f c R c‖ ≤ ‖g v‖ * ‖Pin f c R v‖ := mul_le_mul_of_nonneg_left hPv (norm_nonneg _)
      _ = ‖Pin f c R v‖ * ‖g v‖ := by ring
      _ ≤ B := this
  have hgc' : ‖g c‖ = ‖f c‖ / ‖Pin f c R c‖ := by
    rw [hfg' c hcR, norm_mul]; field_simp
  set r := R / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hball : ball c r ⊆ closedBall c R := fun w hw =>
    ball_subset_closedBall (ball_subset_ball (by rw [hr]; linarith) hw)
  have hqd : DifferentiableOn ℂ (fun w => deriv g w / g w) (ball c r) := by
    intro w hw
    have hga : AnalyticAt ℂ g w := hg w (hball hw)
    exact (hga.deriv.differentiableAt.div hga.differentiableAt (hg0 w hw)).differentiableWithinAt
  obtain ⟨H, hHc, hH⟩ := hqd.isExactOn_ball.with_val_at c 0
  have hexp : ∀ w ∈ ball c r, g w = g c * Complex.exp (H w) := by
    have hE : ∀ w ∈ ball c r, HasDerivAt (fun w => g w * Complex.exp (-H w)) 0 w := by
      intro w hw
      have hga : HasDerivAt g (deriv g w) w := (hg w (hball hw)).differentiableAt.hasDerivAt
      have := hga.mul (hH w hw).neg.cexp
      refine this.congr_deriv ?_
      have hgw := hg0 w hw
      field_simp
      ring
    intro w hw
    have h := isOpen_ball.is_const_of_deriv_eq_zero (isPreconnected_ball : IsPreconnected (ball c r))
      (f := fun w => g w * Complex.exp (-H w))
      (fun w hw => (hE w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hE w hw).deriv) hw (mem_ball_self hr0)
    simp only [hHc, neg_zero, Complex.exp_zero, mul_one] at h
    calc g w = g w * Complex.exp (-H w) * Complex.exp (H w) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = g c * Complex.exp (H w) := by rw [h]
  have hReH : ∀ w ∈ ball c r, (H w).re ≤ A := by
    intro w hw
    have h1 : ‖g w‖ = ‖g c‖ * Real.exp (H w).re := by
      rw [hexp w hw, norm_mul, Complex.norm_exp]
    have h2 := hmax w (hball hw)
    have hgc0 : 0 < ‖g c‖ := norm_pos_iff.2 hgc
    rw [hA, Real.le_log_iff_exp_le (div_pos (by linarith) hfc0)]
    rw [h1, hgc'] at h2
    have hPc0 : 0 < ‖Pin f c R c‖ := norm_pos_iff.2 hPc
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hPc0] at h2
    rw [le_div_iff₀ hfc0]; linarith
  have hBC : ∀ w ∈ closedBall c (3 * R / 8), ‖H w‖ ≤ 6 * A := by
    intro w hw
    have hFd : DifferentiableOn ℂ (fun v => H (c + v)) (ball 0 r) := by
      intro v hv
      have hv' : c + v ∈ ball c r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball, dist_zero_right] at hv
      exact ((hH _ hv').differentiableAt.comp v
        (differentiableAt_const _ |>.add differentiableAt_id)).differentiableWithinAt
    have hFre : Set.MapsTo (fun v => H (c + v)) (ball 0 r) {z | z.re ≤ A} := by
      intro v hv
      have hv' : c + v ∈ ball c r := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball, dist_zero_right] at hv
      exact hReH _ hv'
    have hwv : w - c ∈ ball (0:ℂ) r := by
      rw [mem_ball, dist_zero_right]
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [hr]; linarith
    have h := Complex.borelCaratheodory_zero hA0 hFd hFre hr0 hwv (by simp [hHc])
    simp only [add_sub_cancel] at h
    have hn : ‖w - c‖ ≤ 3 * R / 8 := by rwa [mem_closedBall, dist_eq_norm] at hw
    refine h.trans ?_
    rw [div_le_iff₀ (by rw [hr]; linarith)]
    rw [hr]; nlinarith [norm_nonneg (w - c)]
  have hzc : ‖z - c‖ ≤ R / 4 := by rwa [mem_closedBall, dist_eq_norm] at hz
  have hzr : z ∈ ball c r := by rw [mem_ball, dist_eq_norm, hr]; linarith
  have hderiv : ‖deriv H z‖ ≤ 6 * A / (R / 8) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ (fun w hw => ?_)
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball z (by linarith : R / 8 ≠ 0)]
      intro w hw
      refine (hH w ?_).differentiableAt.differentiableWithinAt
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball, dist_eq_norm, hr]
      have : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
        calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    · refine hBC w ?_
      rw [mem_sphere, dist_eq_norm] at hw
      rw [mem_closedBall, dist_eq_norm]
      have : ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := by
        calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
  have hzZ : ∀ u ∈ Z, z ≠ u := by
    intro u hu h
    rw [h] at hfz
    apply hfz
    have hu' := (mem_zerosIn hu).2
    have hucR : u ∈ closedBall c R := by
      rw [mem_closedBall, dist_eq_norm]; linarith [(mem_zerosIn hu).1]
    rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (closedBall c R)) hucR] at hu'
    by_contra hne
    exact hu' (by rw [(hf.analyticAt u).analyticOrderAt_eq_zero.2 hne]; simp)
  have hPz : Pin f c R z ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hzZ u hu))
  have hgz : g z ≠ 0 := hg0 z hzr
  have hloc : f =ᶠ[𝓝 z] fun w => Pin f c R w * g w := by
    have : ball c R ∈ 𝓝 z := isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; linarith)
    filter_upwards [this] with w hw
    exact hfg' w (ball_subset_closedBall hw)
  have hPd : DifferentiableAt ℂ (Pin f c R) z := by
    have : Pin f c R = fun w => ∏ u ∈ Z, (w - u) ^ (divB f c R u).toNat := rfl
    rw [this]
    exact DifferentiableAt.fun_finsetProd fun u _ => (differentiableAt_id.sub_const u).pow _
  have hgd' : DifferentiableAt ℂ g z := (hg z (hball hzr)).differentiableAt
  have hlog : logDeriv f z = logDeriv (Pin f c R) z + deriv H z := by
    rw [(logDeriv_congr_nhds hloc).eq_of_nhds]
    have := logDeriv_mul (f := Pin f c R) (g := g) z hPz hgz hPd hgd'
    rw [show (fun w => Pin f c R w * g w) = Pin f c R * g from rfl, this, (hH z hzr).deriv,
      logDeriv_apply g]
  rw [hlog, logDeriv_Pin hzZ, add_sub_cancel_left]
  refine hderiv.trans (le_of_eq ?_)
  field_simp
  ring
end TernaryGoldbach.Explicit
end
section
open Complex Metric Set Filter Topology
namespace TernaryGoldbach.Explicit
theorem divB_eq_of_mem {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c c' u : ℂ} {R R' : ℝ}
    (hu : u ∈ Metric.closedBall c R) (hu' : u ∈ Metric.closedBall c' R') :
    divB f c R u = divB f c' R' u := by
  rw [divB, divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c R)) hu,
    MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c' R')) hu']
theorem sum_zerosIn_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} {R r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) :
    ((∑ u ∈ zerosIn f c R r, (divB f c R u).toNat : ℕ) : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c |r|) u : ℤ) : ℝ) := by
  set D := MeromorphicOn.divisor f (Metric.closedBall c |r|)
  have hfa : AnalyticOnNhd ℂ f (Metric.closedBall c |r|) := fun z _ => hf.analyticAt z
  have hDnn : ∀ u, 0 ≤ D u := fun u => (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hfa) u
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c |r|)
  have hS : zerosIn f c R r ⊆ hfin.toFinset := by
    intro u hu
    obtain ⟨hur, hu0⟩ := mem_zerosIn hu
    have hu1 : u ∈ Metric.closedBall c R := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    have hu2 : u ∈ Metric.closedBall c |r| := by
      rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hr]; linarith
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    rw [divB_eq_of_mem hf hu1 hu2] at hu0
    exact hu0
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp)]
  push_cast
  have e : ∀ u ∈ zerosIn f c R r, ((divB f c R u).toNat : ℝ) = (D u : ℝ) := by
    intro u hu
    obtain ⟨hur, -⟩ := mem_zerosIn hu
    have hu1 : u ∈ Metric.closedBall c R := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    have hu2 : u ∈ Metric.closedBall c |r| := by
      rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hr]; linarith
    rw [divB_eq_of_mem hf hu1 hu2]
    have := hDnn u
    exact_mod_cast Int.toNat_of_nonneg this
  rw [Finset.sum_congr rfl e]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS fun u _ _ => by exact_mod_cast hDnn u
theorem eq_zero_of_mem_zerosIn {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c u : ℂ} {R r : ℝ}
    (hu : u ∈ zerosIn f c R r) : f u = 0 := by
  by_contra hfu
  apply (mem_zerosIn hu).2
  by_cases hcR : u ∈ Metric.closedBall c R
  · rw [divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hf.analyticAt z : AnalyticOnNhd ℂ f (Metric.closedBall c R)) hcR,
      (hf.analyticAt u).analyticOrderAt_eq_zero.2 hfu]
    simp
  · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hcR
end TernaryGoldbach.Explicit
end
section
open Complex Metric Set Filter MeromorphicOn
open scoped BigOperators Topology
namespace GoldbachGRHZeroFamily
variable {N : ℕ} [NeZero N]
theorem poleRemovedL_ne_zero_of_one_le_re (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 ≤ s.re) : poleRemovedL χ s ≠ 0 := by
  classical
  by_cases hs1 : s = 1
  · subst s
    by_cases hχ : χ = 1
    · subst χ
      simpa only [poleRemovedL, ite_true] using
        DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
    · simpa only [poleRemovedL, ite_eq_right hχ] using
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs
  · exact (poleRemovedL_eq_zero_iff χ hs1).not.mpr
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) hs)
theorem poleRemovedL_zero_re_cases
    (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : poleRemovedL χ s = 0) :
    s.re ≤ 0 ∨ s.re = 1 / 2 := by
  by_cases hre : s.re ≤ 0
  · exact Or.inl hre
  · have hs0 : 0 < s.re := lt_of_not_ge hre
    have hs1 : s.re < 1 := lt_of_not_ge fun h ↦ poleRemovedL_ne_zero_of_one_le_re χ h hs
    have hne : s ≠ 1 := by
      intro h
      rw [h] at hs1
      norm_num at hs1
    exact Or.inr (hGRH N χ s hs0 hs1 ((poleRemovedL_eq_zero_iff χ hne).mp hs))
theorem quarter_le_dist_zero_of_grh
    (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    (χ : DirichletCharacter ℂ N) (t : ℝ) {ρ : ℂ} (hρ : poleRemovedL χ ρ = 0) :
    (1 / 4 : ℝ) ≤ ‖((1 / 4 : ℝ) : ℂ) + (t : ℂ) * I - ρ‖ := by
  have hn := Complex.abs_re_le_norm (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * I - ρ)
  have heq : (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * I - ρ).re = 1 / 4 - ρ.re := by simp
  rw [heq] at hn
  rcases poleRemovedL_zero_re_cases hGRH χ hρ with h | h
  · rw [abs_of_nonneg (by linarith)] at hn
    linarith
  · rw [h] at hn
    norm_num at hn
    simpa using hn
theorem poleRemovedL_quarter_ne_zero_of_grh
    (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    (χ : DirichletCharacter ℂ N) (t : ℝ) :
    poleRemovedL χ (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := by
  intro h
  have := quarter_le_dist_zero_of_grh hGRH χ t h
  rw [sub_self, norm_zero] at this
  norm_num at this
theorem one_le_polynomialDiskBound (t : ℝ) : 1 ≤ polynomialDiskBound N t := by
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le
  have ha : 1 ≤ |t| + 22 := by linarith [abs_nonneg t]
  have hp : 1 ≤ (5 / 4 : ℝ) * (|t| + 11) := by linarith [abs_nonneg t]
  unfold polynomialDiskBound
  apply one_le_mul_of_one_le_of_one_le
  · apply one_le_mul_of_one_le_of_one_le
    · apply one_le_mul_of_one_le_of_one_le
      · exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hN)
      · linarith
    · exact one_le_pow₀ ha
  · exact one_le_pow₀ hp
end GoldbachGRHZeroFamily
end
section
namespace GoldbachGRHZeroFamily
variable {d : ℕ} [NeZero d]
omit [NeZero d] in
theorem gammaFactor_ne_zero_of_im_ne_zero (χ : DirichletCharacter ℂ d)
    {z : ℂ} (hz : z.im ≠ 0) : χ.gammaFactor z ≠ 0 := by
  intro h
  rcases χ.even_or_odd with he | ho
  · obtain ⟨n, hn⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_even he).mp h
    have hi := congrArg Complex.im hn
    simp at hi
    exact hz hi
  · obtain ⟨n, hn⟩ := (DirichletCharacter.gammaFactor_eq_zero_iff_of_odd ho).mp h
    have hi := congrArg Complex.im hn
    simp at hi
    exact hz hi
theorem primitive_nonreal_zero_reflects (χ : DirichletCharacter ℂ d)
    (hprim : χ.IsPrimitive) {z : ℂ} (hz : z.im ≠ 0)
    (hzero : DirichletCharacter.LFunction χ z = 0) :
    DirichletCharacter.LFunction χ⁻¹ (1 - z) = 0 := by
  have hz0 : z ≠ 0 := by intro h; apply hz; simp [h]
  have hz1 : 1 - z ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    exact hz hi
  have hcompleted : DirichletCharacter.completedLFunction χ z = 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inl hz0)] at hzero
    exact (div_eq_zero_iff.mp hzero).resolve_right (gammaFactor_ne_zero_of_im_ne_zero χ hz)
  have hi : χ⁻¹.IsPrimitive := χ.conductor_inv.trans hprim
  have hcompInv : DirichletCharacter.completedLFunction χ⁻¹ (1 - z) = 0 := by
    rw [hi.completedLFunction_one_sub, inv_inv, hcompleted, mul_zero]
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - z)
    (Or.inl hz1), hcompInv, zero_div]
theorem primitive_nonreal_zero_in_strip (χ : DirichletCharacter ℂ d)
    (hprim : χ.IsPrimitive) {z : ℂ} (hz : z.im ≠ 0)
    (hzero : DirichletCharacter.LFunction χ z = 0) :
    0 < z.re ∧ z.re < 1 := by
  have hz1 : z ≠ 1 := by intro h; apply hz; simp [h]
  have hreflect := primitive_nonreal_zero_reflects χ hprim hz hzero
  have hz1' : 1 - z ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    exact hz hi
  constructor
  · by_contra h
    have hre : 1 ≤ (1 - z).re := by simp; linarith
    exact (χ⁻¹.LFunction_ne_zero_of_one_le_re (Or.inr hz1') hre) hreflect
  · by_contra h
    exact (χ.LFunction_ne_zero_of_one_le_re (Or.inr hz1) (le_of_not_gt h)) hzero
end GoldbachGRHZeroFamily
end
section
namespace GoldbachLiInitialMass
open Finset Filter
noncomputable abbrev alpha : ℝ := 13 / 25
noncomputable abbrev sigma : ℝ := 209 / 3600
noncomputable def width (x : ℕ) : ℕ := ⌊(x : ℝ) ^ alpha⌋₊
noncomputable def shortWidth (x : ℕ) : ℕ := ⌊(x : ℝ) ^ sigma⌋₊
noncomputable def liPrimes (v q a : ℕ) : Finset ℕ :=
  (range (v + 1)).filter fun p : ℕ => p.Prime ∧ HMod.hMod p q = a ∧
    (v : ℝ) - (v : ℝ) ^ alpha < p
def PrimeCountLower (M : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ V : ℕ, ∀ v ≥ V, ∀ q a : ℕ, 0 < q → a < q → a.Coprime q →
    (q : ℝ) ≤ (Real.log (v : ℝ)) ^ K →
    (v : ℝ) ^ alpha / (M * ((q.totient : ℝ) * Real.log v)) ≤ ((liPrimes v q a).card : ℝ)
noncomputable def candidates (x W a : ℕ) : Finset ℕ :=
  (Ico (x - 2 * width x) (x - shortWidth x - width x)).filter fun p : ℕ => p.Prime ∧ HMod.hMod p W = a
theorem endpoint_loss (x W a : ℕ) :
    (liPrimes (x - width x) W a).card ≤ (candidates x W a).card + (shortWidth x + 1) := by
  let v := x - width x
  have hpow : (v : ℝ) ^ alpha < (width x : ℝ) + 1 :=
    (Real.rpow_le_rpow (Nat.cast_nonneg v) (by exact_mod_cast Nat.sub_le x (width x))
      (by norm_num [alpha])).trans_lt (Nat.lt_floor_add_one _)
  have hin : liPrimes v W a ⊆ candidates x W a ∪ Icc (v - shortWidth x) v := by
    intro p hp
    obtain ⟨hr, hpP, hpa, hleft⟩ := mem_filter.mp hp
    have hpv : p ≤ v := Nat.le_of_lt_succ (mem_range.mp hr)
    have hlo : x - 2 * width x ≤ p := by
      by_contra! h
      have hgap : p + width x + 1 ≤ v := by dsimp [v]; omega
      have hc : (p : ℝ) + (width x : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hgap
      linarith only [hc, hpow, hleft]
    by_cases hright : p < x - shortWidth x - width x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, hright⟩, hpP, hpa⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨by dsimp [v]; omega, hpv⟩)
  calc
    _ ≤ _ := (card_le_card hin).trans (card_union_le _ _)
    _ ≤ _ := by rw [Nat.card_Icc]; omega
theorem complement_in_band {x W a n p : ℕ} (hn : n ∈ Icc (x - shortWidth x) x)
    (hp : p ∈ candidates x W a) : width x < n - p ∧ n - p ≤ 2 * width x := by
  obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
  obtain ⟨hp₁, hp₂⟩ := mem_Ico.mp (mem_filter.mp hp).1
  omega
theorem reflected_coprime {W t a n p : ℕ} (ha : a < W) (hunit : (t + W - a).Coprime W)
    (hnt : HMod.hMod n W = HMod.hMod t W) (hpa : HMod.hMod p W = a) (hpn : p ≤ n) : (n - p).Coprime W := by
  have hn : (n : ZMod W) = t := (ZMod.natCast_eq_natCast_iff n t W).mpr hnt
  have hp : (p : ZMod W) = a := (ZMod.natCast_eq_natCast_iff p a W).mpr
    (hpa.trans (Nat.mod_eq_of_lt ha).symm)
  have hdiff : ((n - p : ℕ) : ZMod W) = ((t + W - a : ℕ) : ZMod W) := by
    rw [Nat.cast_sub hpn, Nat.cast_sub (by omega : a ≤ t + W), Nat.cast_add, ZMod.natCast_self, add_zero, hn, hp]
  exact Nat.coprime_iff_gcd_eq_one.mpr (((ZMod.natCast_eq_natCast_iff _ _ _).mp hdiff).gcd_eq.trans hunit.gcd_eq_one)
theorem common_class_mass_at_scale (M : ℝ) (hM : 0 < M) (li : PrimeCountLower M) (D : ℝ) (hD : 0 < D) :
    ∃ X₀ : ℕ, ∀ x ≥ X₀, ∀ W : ℕ, 0 < W → (W : ℝ) ≤ (Real.log x) ^ D →
      ∀ t : ℕ, Even t → ∃ a : ℕ, a < W ∧ a.Coprime W ∧ (t + W - a).Coprime W ∧
        (width x : ℝ) / (4 * M * ((W.totient : ℝ) * Real.log x)) ≤ ((candidates x W a).card : ℝ) := by
  obtain ⟨V, hLi⟩ := li (2 * D) (by positivity)
  have liftNat := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp liftNat).eventually_ge_atTop 2)
  have smallLog := ((isLittleO_log_rpow_rpow_atTop (D + 1) (by norm_num [alpha, sigma] :
    0 < alpha - sigma)).comp_tendsto liftNat).bound (by positivity : (0 : ℝ) < 1 / (16 * M))
  have start := ((tendsto_rpow_atTop (by norm_num [alpha] : 0 < 1 - alpha)).comp liftNat).eventually_ge_atTop 2
  have growth := ((tendsto_rpow_atTop (by norm_num [alpha] : 0 < alpha)).comp liftNat).eventually_ge_atTop 2
  apply eventually_atTop.mp
  filter_upwards [smallLog, start, growth, eventually_ge_atTop (2 * max (max V L) 2)] with x hlogsmall hstart hgrowth hx
  intro W hW hWlog t ht
  let v := x - width x
  have hx1 : 1 ≤ x := by omega
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx1
  have hylo : (width x : ℝ) ≤ (x : ℝ) ^ alpha := Nat.floor_le (Real.rpow_nonneg hxr.le _)
  have hroom : 2 * width x ≤ x := by
    exact_mod_cast (calc
      2 * (width x : ℝ) ≤ 2 * (x : ℝ) ^ alpha := by linarith only [hylo]
      _ ≤ (x : ℝ) ^ (1 - alpha) * (x : ℝ) ^ alpha :=
        mul_le_mul_of_nonneg_right hstart (Real.rpow_nonneg hxr.le _)
      _ = x := by rw [← Real.rpow_add hxr, sub_add_cancel, Real.rpow_one])
  have hxv : x ≤ 2 * v := by dsimp [v]; omega
  have hvx : v ≤ x := Nat.sub_le _ _
  have hvV : V ≤ v := by omega
  have hv2 : 2 ≤ v := by omega
  have hlv : 2 ≤ Real.log (v : ℝ) := hL v (by omega)
  have hlxv : Real.log (v : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < v)) (by exact_mod_cast hvx)
  have hlx : 0 < Real.log (x : ℝ) := by linarith only [hlv, hlxv]
  have hlogcomp : Real.log (x : ℝ) ≤ Real.log (v : ℝ) ^ (2 : ℕ) := by
    have hv2r : (2 : ℝ) ≤ v := by exact_mod_cast hv2
    have hxvr : (x : ℝ) ≤ 2 * v := by exact_mod_cast hxv
    have hxx : (x : ℝ) ≤ (v : ℝ) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hv2r) (Nat.cast_nonneg v)]
    have h := Real.log_le_log hxr hxx
    rw [Real.log_pow] at h
    push_cast at h
    nlinarith [mul_nonneg (show 0 ≤ Real.log (v : ℝ) - 2 by linarith) (show 0 ≤ Real.log (v : ℝ) by linarith)]
  have hmod : (W : ℝ) ≤ (Real.log (v : ℝ)) ^ (2 * D) := by
    apply hWlog.trans
    apply (Real.rpow_le_rpow hlx.le hlogcomp hD.le).trans_eq
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Real.log (v : ℝ))]
    norm_num
  obtain ⟨a, ha⟩ := Conjectures.Goldbach.UnitNonemptyEven W t hW ht
  obtain ⟨har, hunit, hcomp⟩ := mem_filter.mp ha
  have haW := mem_range.mp har
  refine ⟨a, haW, hunit, hcomp, ?_⟩
  let m := (W.totient : ℝ) * Real.log x
  let mv := (W.totient : ℝ) * Real.log v
  have hphi : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
  have hm : 0 < m := mul_pos hphi hlx
  have hmv : 0 < mv := mul_pos hphi (by linarith)
  have hmle : mv ≤ m := mul_le_mul_of_nonneg_left hlxv hphi.le
  have hpm : (width x : ℝ) ≤ 2 * (v : ℝ) ^ alpha := by
    apply hylo.trans
    calc
      _ ≤ (2 * (v : ℝ)) ^ alpha := Real.rpow_le_rpow hxr.le (by exact_mod_cast hxv) (by norm_num [alpha])
      _ = (2 : ℝ) ^ alpha * (v : ℝ) ^ alpha := Real.mul_rpow (by norm_num) (Nat.cast_nonneg v)
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num [alpha]))
        (Real.rpow_nonneg (Nat.cast_nonneg v) _)
  have hli : (width x : ℝ) / (2 * M * m) ≤ ((liPrimes v W a).card : ℝ) := by
    apply le_trans _ (hLi v hvV W a hW haW hunit hmod)
    calc
      _ ≤ (2 * (v : ℝ) ^ alpha) / (2 * M * m) := div_le_div_of_nonneg_right hpm (by positivity)
      _ = (v : ℝ) ^ alpha / (M * m) := by ring
      _ ≤ (v : ℝ) ^ alpha / (M * mv) := by
        apply div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg v) _) (by positivity)
        exact mul_le_mul_of_nonneg_left hmle hM.le
  have htiny : (Real.log (x : ℝ)) ^ (D + 1) ≤ (1 / (16 * M)) * (x : ℝ) ^ (alpha - sigma) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlx.le _),
      abs_of_nonneg (Real.rpow_nonneg hxr.le _)] using hlogsmall
  have hmb : m ≤ (1 / (16 * M)) * (x : ℝ) ^ (alpha - sigma) := by
    apply le_trans _ htiny
    rw [Real.rpow_add hlx, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right ((show (W.totient : ℝ) ≤ W by exact_mod_cast Nat.totient_le W).trans hWlog) hlx.le
  have hH : (shortWidth x : ℝ) + 1 ≤ 2 * (x : ℝ) ^ sigma := by
    have hf : (shortWidth x : ℝ) ≤ (x : ℝ) ^ sigma := Nat.floor_le (Real.rpow_nonneg hxr.le _)
    have hone := Real.one_le_rpow (by exact_mod_cast hx1 : 1 ≤ (x : ℝ)) (by norm_num [sigma] : 0 ≤ sigma)
    linarith only [hf, hone]
  have hfloor : (x : ℝ) ^ alpha < (width x : ℝ) + 1 := Nat.lt_floor_add_one _
  have htw : (x : ℝ) ^ alpha ≤ 2 * (width x : ℝ) := by
    change 2 ≤ (x : ℝ) ^ alpha at hgrowth
    linarith only [hfloor, hgrowth]
  have hprice : ((shortWidth x : ℝ) + 1) * m ≤ (width x : ℝ) / (4 * M) := by
    calc
      _ ≤ (2 * (x : ℝ) ^ sigma) * ((1 / (16 * M)) * (x : ℝ) ^ (alpha - sigma)) :=
        mul_le_mul hH hmb hm.le (by positivity)
      _ = ((x : ℝ) ^ sigma * (x : ℝ) ^ (alpha - sigma)) / (8 * M) := by ring
      _ = (x : ℝ) ^ alpha / (8 * M) := by rw [← Real.rpow_add hxr]; ring_nf
      _ ≤ (2 * (width x : ℝ)) / (8 * M) := div_le_div_of_nonneg_right htw (by positivity)
      _ = _ := by ring
  have loss : (shortWidth x : ℝ) + 1 ≤ (width x : ℝ) / (4 * M * m) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [(le_div_iff₀ (by positivity : 0 < 4 * M)).mp hprice]
  have hcount : ((liPrimes v W a).card : ℝ) ≤ ((candidates x W a).card : ℝ) + ((shortWidth x : ℝ) + 1) := by
    exact_mod_cast endpoint_loss x W a
  have hsplit : (width x : ℝ) / (2 * M * m) = 2 * ((width x : ℝ) / (4 * M * m)) := by ring
  change (width x : ℝ) / (4 * M * m) ≤ _
  linarith only [hli, hcount, loss, hsplit]
noncomputable def wheel (K : ℝ) (x : ℕ) : ℕ := primorial ⌊K * Real.log (Real.log x)⌋₊
theorem wheel_le {K : ℝ} (hK : 0 ≤ K) {x : ℕ} (hx : 1 ≤ Real.log (x : ℝ)) :
    (wheel K x : ℝ) ≤ (Real.log x) ^ (K * Real.log 4) := by
  have hpos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hx
  have h := Chebyshev.theta_le_log4_mul_x (mul_nonneg hK (Real.log_nonneg hx))
  rw [Chebyshev.theta_eq_log_primorial] at h
  apply (Real.log_le_log_iff (by exact_mod_cast primorial_pos _ : 0 < (wheel K x : ℝ))
    (Real.rpow_pos_of_pos hpos _)).mp
  rw [Real.log_rpow hpos]
  change Real.log (primorial ⌊K * Real.log (Real.log (x : ℝ))⌋₊ : ℝ) ≤ _
  linarith only [h]
theorem wheel_initial_mass_at_scale (M : ℝ) (hM : 0 < M) (li : PrimeCountLower M) (K : ℝ) (hK : 0 < K) :
    ∃ X₀ : ℕ, ∀ x ≥ X₀, ∀ t : ℕ, Even t →
      let W := wheel K x
      ∃ a : ℕ, a < W ∧ a.Coprime W ∧ (t + W - a).Coprime W ∧
        (width x : ℝ) / (4 * M * ((W.totient : ℝ) * Real.log x)) ≤ ((candidates x W a).card : ℝ) ∧
        ∀ n ∈ Icc (x - shortWidth x) x, HMod.hMod n W = HMod.hMod t W → ∀ p ∈ candidates x W a,
          width x < n - p ∧ n - p ≤ 2 * width x ∧ (n - p).Coprime W := by
  obtain ⟨N, hN⟩ := common_class_mass_at_scale M hM li (K * Real.log 4) (mul_pos hK (Real.log_pos (by norm_num)))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1] with x hx hlog
  intro t ht
  obtain ⟨a, ha, hau, hac, hmass⟩ := hN x hx (wheel K x) (primorial_pos _) (wheel_le hK.le hlog) t ht
  refine ⟨a, ha, hau, hac, hmass, ?_⟩
  intro n hn hnt p hp
  have hband := complement_in_band hn hp
  exact ⟨hband.1, hband.2, reflected_coprime ha hac hnt (mem_filter.mp hp).2.2 (by omega)⟩
end GoldbachLiInitialMass
end
section
namespace GoldbachGRH
open Finset
open GoldbachLiInitialMass
noncomputable def psiAP (u q a : ℕ) : ℝ :=
  ∑ n ∈ (range (u + 1)).filter (fun n => n % q = a),
    ArithmeticFunction.vonMangoldt n
theorem psiAP_sub_eq_sum (l v q a : ℕ) (hlv : l ≤ v) :
    psiAP v q a - psiAP l q a =
      ∑ n ∈ (Ioc l v).filter (fun n => n % q = a),
        ArithmeticFunction.vonMangoldt n := by
  let S := (range (v + 1)).filter (fun n => n % q = a)
  let T := (range (l + 1)).filter (fun n => n % q = a)
  have hsub : T ⊆ S := by
    intro n hn
    simp only [T, S, mem_filter, mem_range] at hn ⊢
    exact ⟨by omega, hn.2⟩
  have hdiff : S \ T = (Ioc l v).filter (fun n => n % q = a) := by
    ext n
    simp only [S, T, mem_sdiff, mem_filter, mem_range, mem_Ioc]
    omega
  have hsum := sum_sdiff (f := fun n => ArithmeticFunction.vonMangoldt n) hsub
  rw [hdiff] at hsum
  change (∑ n ∈ (Ioc l v).filter (fun n => n % q = a),
    ArithmeticFunction.vonMangoldt n) + psiAP l q a = psiAP v q a at hsum
  linarith
theorem prime_window_floor_le (v : ℕ) :
    ⌊(v : ℝ) - (v : ℝ) ^ alpha⌋₊ ≤ v := by
  apply Nat.floor_le_of_le
  exact sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg v) _)
theorem prime_window_length_le (v : ℕ)
    (hleft : 0 ≤ (v : ℝ) - (v : ℝ) ^ alpha) :
    (v : ℝ) ^ alpha ≤ (v : ℝ) - (⌊(v : ℝ) - (v : ℝ) ^ alpha⌋₊ : ℝ) := by
  have h := Nat.floor_le hleft
  linarith
theorem prime_window_psi_le (v q a : ℕ) (hv : 2 ≤ v)
    (hleft : 0 ≤ (v : ℝ) - (v : ℝ) ^ alpha) :
    psiAP v q a - psiAP ⌊(v : ℝ) - (v : ℝ) ^ alpha⌋₊ q a ≤
      ((liPrimes v q a).card : ℝ) * Real.log v +
        2 * Real.sqrt v * Real.log v := by
  classical
  let l := ⌊(v : ℝ) - (v : ℝ) ^ alpha⌋₊
  let S := (Ioc l v).filter (fun n => n % q = a)
  have hprime : S.filter Nat.Prime = liPrimes v q a := by
    ext p
    have hfloor : l < p ↔ (v : ℝ) - (v : ℝ) ^ alpha < (p : ℝ) :=
      Nat.floor_lt hleft
    simp only [S, mem_filter, mem_Ioc, liPrimes, mem_range,
      Nat.lt_add_one_iff, hfloor]
    aesop
  have hsum := sum_filter_add_sum_filter_not S Nat.Prime
    (fun n => ArithmeticFunction.vonMangoldt n)
  have hprimes :
      (∑ n ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt n) ≤
        ((liPrimes v q a).card : ℝ) * Real.log v := by
    rw [hprime]
    calc
      _ ≤ ∑ n ∈ liPrimes v q a, Real.log v := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hnr, hnP, hna, hnleft⟩ := mem_filter.mp hn
        rw [ArithmeticFunction.vonMangoldt_apply_prime hnP]
        exact Real.log_le_log (by exact_mod_cast hnP.pos)
          (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hnr))
      _ = _ := by simp
  have hnonprime :
      (∑ n ∈ S.filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n) ≤
        Chebyshev.psi (v : ℝ) - Chebyshev.theta (v : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    simp only [Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨hnS, hnP⟩ := mem_filter.mp hn
      obtain ⟨hnI, hna⟩ := mem_filter.mp hnS
      exact mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨lt_of_le_of_lt (Nat.zero_le l) (mem_Ioc.mp hnI).1,
          (mem_Ioc.mp hnI).2⟩, hnP⟩
    · intro n hn hnnot
      exact ArithmeticFunction.vonMangoldt_nonneg
  have hpower := (le_abs_self (Chebyshev.psi (v : ℝ) - Chebyshev.theta (v : ℝ))).trans
    (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
      (by exact_mod_cast (show 1 ≤ v by omega)))
  rw [psiAP_sub_eq_sum _ _ _ _ (prime_window_floor_le v)]
  change (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) ≤ _
  linarith
end GoldbachGRH
end
section
namespace GoldbachGRH
open Filter
open GoldbachLiInitialMass
theorem eventually_error_data (C B : ℝ) (hC : 0 < C) :
    ∀ᶠ v : ℕ in atTop,
      6 ≤ v ∧ 1 ≤ Real.log (v : ℝ) ∧
      (v : ℝ)^alpha ≤ (v : ℝ)/2 ∧
      (Real.log (v : ℝ))^B ≤ (v : ℝ) ∧
      (Real.log (v : ℝ))^(B+2) ≤
        (1/(2*(8*C+2))) * (v : ℝ)^(alpha-1/2) := by
  have liftNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have logLarge :=
    (Real.tendsto_log_atTop.comp liftNat).eventually_ge_atTop 1
  have room :=
    ((tendsto_rpow_atTop (by norm_num [alpha] : 0 < (1 : ℝ)-alpha)).comp
      liftNat).eventually_ge_atTop 2
  have logMod :=
    ((isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1)).comp_tendsto
      liftNat).bound (by norm_num : (0 : ℝ) < 1)
  have logError :=
    ((isLittleO_log_rpow_rpow_atTop (B+2)
      (by norm_num [alpha] : (0 : ℝ) < alpha-1/2)).comp_tendsto
      liftNat).bound (by positivity : (0 : ℝ) < 1/(2*(8*C+2)))
  filter_upwards [eventually_ge_atTop (6 : ℕ), logLarge, room, logMod, logError]
    with v hv hlog hroom hmod herr
  change 1 ≤ Real.log (v : ℝ) at hlog
  change 2 ≤ (v : ℝ)^(1-alpha) at hroom
  have hvpos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have hlog0 : 0 ≤ Real.log (v : ℝ) := by linarith only [hlog]
  refine ⟨hv, hlog, ?_, ?_, ?_⟩
  · have htw : 2*(v : ℝ)^alpha ≤ (v : ℝ) := by
      calc
        _ ≤ (v : ℝ)^(1-alpha) * (v : ℝ)^alpha :=
          mul_le_mul_of_nonneg_right hroom (Real.rpow_nonneg hvpos.le _)
        _ = v := by rw [← Real.rpow_add hvpos, sub_add_cancel, Real.rpow_one]
    linarith only [htw]
  · simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog0 _),
      abs_of_nonneg (Real.rpow_nonneg hvpos.le _), one_mul, Real.rpow_one,
      abs_of_nonneg hvpos.le] using hmod
  · simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog0 _),
      abs_of_nonneg (Real.rpow_nonneg hvpos.le _)] using herr
theorem absorb_AP_error (v q : ℕ) (C B : ℝ)
    (hv : 0 < v) (hq : 0 < q) (hC : 0 < C)
    (hlog : 1 ≤ Real.log (v : ℝ))
    (hmod : (q : ℝ) ≤ (Real.log (v : ℝ))^B)
    (herr : (Real.log (v : ℝ))^(B+2) ≤
      (1/(2*(8*C+2))) * (v : ℝ)^(alpha-1/2)) :
    (8*C+2) * Real.sqrt (v : ℝ) * (Real.log (v : ℝ))^2 ≤
      (v : ℝ)^alpha / (2*(q.totient : ℝ)) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hlogpos : 0 < Real.log (v : ℝ) := by linarith only [hlog]
  have hc : 0 < 8*C+2 := by positivity
  have hphiMod : (q.totient : ℝ) ≤ (Real.log (v : ℝ))^B :=
    (show (q.totient : ℝ) ≤ q by exact_mod_cast Nat.totient_le q).trans hmod
  have hproduct : (q.totient : ℝ) * (Real.log (v : ℝ))^2 ≤
      (Real.log (v : ℝ))^(B+2) := by
    rw [Real.rpow_add hlogpos, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right hphiMod (sq_nonneg _)
  have hpower : Real.sqrt (v : ℝ) * (v : ℝ)^(alpha-1/2) =
      (v : ℝ)^alpha := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hvpos]
    congr 1
    ring
  apply (le_div_iff₀ (by positivity : 0 < 2*(q.totient : ℝ))).mpr
  calc
    _ = (2*(8*C+2))*Real.sqrt (v : ℝ) *
        ((q.totient : ℝ)*(Real.log (v : ℝ))^2) := by ring
    _ ≤ (2*(8*C+2))*Real.sqrt (v : ℝ) *
        (Real.log (v : ℝ))^(B+2) :=
      mul_le_mul_of_nonneg_left hproduct (by positivity)
    _ ≤ (2*(8*C+2))*Real.sqrt (v : ℝ) *
        ((1/(2*(8*C+2))) * (v : ℝ)^(alpha-1/2)) :=
      mul_le_mul_of_nonneg_left herr (by positivity)
    _ = Real.sqrt (v : ℝ) * (v : ℝ)^(alpha-1/2) := by field_simp
    _ = _ := hpower
theorem endpoint_error_le (v u q : ℕ) (C : ℝ)
    (hu : 2 ≤ u) (huv : u ≤ v) (hq : 0 < q) (hqv : q ≤ v)
    (hC : 0 ≤ C) :
    C * Real.sqrt (u : ℝ) * (Real.log ((q : ℝ)*(u : ℝ)))^2 ≤
      4*C*Real.sqrt (v : ℝ)*(Real.log (v : ℝ))^2 := by
  have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hvR : (2 : ℝ) ≤ v := by exact_mod_cast hu.trans huv
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hup : (0 : ℝ) < u := by linarith only [huR]
  have hvp : (0 : ℝ) < v := by linarith only [hvR]
  have hqp : (0 : ℝ) < q := by linarith only [hqR]
  have hqu : (1 : ℝ) ≤ (q : ℝ)*(u : ℝ) := by nlinarith only [huR, hqR]
  have hprod : (q : ℝ)*(u : ℝ) ≤ (v : ℝ)^2 := by
    have hqvR : (q : ℝ) ≤ v := by exact_mod_cast hqv
    have huvR : (u : ℝ) ≤ v := by exact_mod_cast huv
    nlinarith only [hqvR, huvR, hqp, hup, hvp]
  have hlog0 := Real.log_nonneg hqu
  have hlogv : 0 ≤ Real.log (v : ℝ) := Real.log_nonneg (by linarith only [hvR])
  have hlogbound : Real.log ((q : ℝ)*(u : ℝ)) ≤ 2*Real.log (v : ℝ) := by
    have hh := Real.log_le_log (mul_pos hqp hup) hprod
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hsquare : (Real.log ((q : ℝ)*(u : ℝ)))^2 ≤
      4*(Real.log (v : ℝ))^2 := by nlinarith only [hlog0, hlogv, hlogbound]
  have hsqrt : Real.sqrt (u : ℝ) ≤ Real.sqrt (v : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast huv)
  calc
    _ ≤ C * Real.sqrt (v : ℝ) * (4*(Real.log (v : ℝ))^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hC) hsquare
        (sq_nonneg _) (by positivity)
    _ = _ := by ring
end GoldbachGRH
end
section
open Filter
namespace ActualScaleBudget
noncomputable def Y (x : ℕ) := ⌊(x : ℝ) ^ (13 / 25 : ℝ)⌋₊
noncomputable def H (x : ℕ) := ⌊(x : ℝ) ^ (209 / 3600 : ℝ)⌋₊
noncomputable def z (x : ℕ) := ⌊(x : ℝ) ^ (1 / 64 : ℝ)⌋₊
noncomputable def R (x : ℕ) := ⌊(x : ℝ) ^ (1 / 8 : ℝ)⌋₊
noncomputable def lower (x : ℕ) := x - 2 * Y x
noncomputable def upper (x : ℕ) := x - H x - Y x
private theorem root_eventually_large :
    ∀ᶠ x : ℕ in atTop, 16 ≤ (x : ℝ) ^ (1 / 64 : ℝ) :=
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 16
theorem eventually_logPower_le_z (B : ℝ) :
    ∀ᶠ x : ℕ in atTop, Real.log (x : ℝ) ^ B ≤ (z x : ℝ) := by
  have ho := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 64)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ho,
    root_eventually_large, eventually_ge_atTop (1 : ℕ)] with x hx hr hx1
  change ‖Real.log (x : ℝ) ^ B‖ ≤ (1 / 2 : ℝ) * ‖(x : ℝ) ^ (1 / 64 : ℝ)‖ at hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hx1)) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hx
  have hfloor := Nat.lt_floor_add_one ((x : ℝ) ^ (1 / 64 : ℝ))
  change Real.log (x : ℝ) ^ B ≤ (⌊(x : ℝ) ^ (1 / 64 : ℝ)⌋₊ : ℝ)
  linarith only [hx, hr, hfloor]
theorem eventually_window_budget (K : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      1 ≤ z x ∧ z x ^ 8 ≤ R x ∧ z x < lower x ∧
      ∀ W : ℕ, 0 < W → (W : ℝ) ≤ Real.log (x : ℝ) ^ K →
        W * z x ≤ upper x - lower x ∧
        (z x : ℝ) ^ 2 * (R x : ℝ) ^ 2 * (1 + Real.log (R x : ℝ)) ^ 4 ≤
          ((upper x - lower x : ℕ) : ℝ) /
            ((W.totient : ℝ) * Real.log ((z x : ℝ) + 1)) := by
  filter_upwards [root_eventually_large, eventually_logPower_le_z K,
    eventually_ge_atTop (1 : ℕ)] with x hlarge hlogK hx1
  let t := (x : ℝ) ^ (1 / 64 : ℝ)
  have ht : (16 : ℝ) ≤ t := hlarge
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hpower (m : ℕ) : t ^ m = (x : ℝ) ^ ((1 / 64 : ℝ) * m) :=
    (Real.rpow_mul_natCast (Nat.cast_nonneg _) _ m).symm
  have hpower8 : t ^ 8 = (x : ℝ) ^ (1 / 8 : ℝ) := by rw [hpower]; norm_num
  have hpower64 : t ^ 64 = (x : ℝ) := by rw [hpower]; norm_num
  have hzg : (z x : ℝ) ≤ t := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hRg : (R x : ℝ) ≤ t ^ 8 := by
    rw [hpower8]; exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hYg : (Y x : ℝ) ≤ t ^ 40 := by
    rw [hpower]
    exact (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have hlY : t ^ 32 ≤ (Y x : ℝ) + 1 := by
    rw [hpower]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/64:ℝ)*32 ≤ 13/25)).trans
      (Nat.lt_floor_add_one _).le
  have hHg : (H x : ℝ) ≤ t ^ 8 := by
    rw [hpower8]
    exact (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have hgap (k m : ℕ) (hm : k + 2 ≤ m) : 4 * t ^ k ≤ t ^ m := by
    calc
      _ ≤ t ^ 2 * t ^ k := mul_le_mul_of_nonneg_right
        (by nlinarith only [ht, sq_nonneg (t - 2)]) (pow_nonneg ht0.le k)
      _ = t ^ (k + 2) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ ht1 hm
  have hz1 : 1 ≤ z x := (Nat.one_le_floor_iff _).mpr ht1
  have hz8 : z x ^ 8 ≤ R x := by
    apply (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg x) (1 / 8 : ℝ))).mpr
    rw [Nat.cast_pow, ← hpower8]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hzg _
  have ht40 : t ≤ t ^ 40 := le_self_pow₀ ht1 (by decide : 40 ≠ 0)
  have hspace : z x + 2 * Y x < x := by
    have room := hgap 40 64 (by decide)
    rw [hpower64] at room
    have hpos : 0 < t ^ 40 := by positivity
    exact_mod_cast (show (z x : ℝ) + 2 * (Y x : ℝ) < x by linarith only [hzg, ht40, hYg, room, hpos])
  have hwidth : t ^ 28 ≤ (Y x : ℝ) - H x := by
    have h8 : t ^ 8 ≤ t ^ 28 := pow_le_pow_right₀ ht1 (by decide)
    have h28 : 1 ≤ t ^ 28 := one_le_pow₀ ht1
    linarith only [hgap 28 32 (by decide), hlY, hHg, h8, h28]
  have hHY : H x ≤ Y x := by
    exact_mod_cast (show (H x : ℝ) ≤ Y x by linarith only [hwidth, pow_nonneg ht0.le 28])
  have hwIdentity : ((upper x - lower x : ℕ) : ℝ) = (Y x : ℝ) - H x := by
    have : upper x - lower x = Y x - H x := by unfold upper lower; omega
    rw [this, Nat.cast_sub hHY]
  have hzlower : z x < lower x := by unfold lower; omega
  refine ⟨hz1, hz8, hzlower, ?_⟩
  intro W hW hWK
  have hWt : (W : ℝ) ≤ t := hWK.trans (hlogK.trans hzg)
  have hWz : (W : ℝ) * (z x : ℝ) ≤ t ^ 2 := by
    rw [sq]
    exact mul_le_mul hWt hzg (Nat.cast_nonneg _) ht0.le
  have hwindow : t ^ 28 ≤ ((upper x - lower x : ℕ) : ℝ) := hwIdentity.symm ▸ hwidth
  constructor
  · exact_mod_cast (hWz.trans ((pow_le_pow_right₀ ht1 (by decide : 2 ≤ 28)).trans hwindow))
  have hR1 : (1 : ℝ) ≤ R x := by
    exact_mod_cast (Nat.one_le_pow 8 _ hz1).trans hz8
  have hzpos : 0 < (z x : ℝ) := by exact_mod_cast (show 0 < z x by omega)
  have hRlog : Real.log (R x : ℝ) ≤ 8 * Real.log t := by
    simpa using (Real.log_le_log (lt_of_lt_of_le zero_lt_one hR1) hRg)
  have hlogR2 : 1 + Real.log (R x : ℝ) ≤ t ^ 2 := by
    nlinarith only [hRlog, Real.log_le_sub_one_of_pos ht0, ht,
      mul_nonneg ht0.le (show 0 ≤ t - 9 by linarith)]
  have hlogz : 0 < Real.log ((z x : ℝ) + 1) := Real.log_pos (by linarith)
  have hlogzt : Real.log ((z x : ℝ) + 1) ≤ t := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < (z x : ℝ) + 1 by positivity), hzg]
  have hphi : (W.totient : ℝ) ≤ t := (by exact_mod_cast Nat.totient_le W : (W.totient : ℝ) ≤ W).trans hWt
  have hphipos : 0 < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  apply (le_div_iff₀ (mul_pos hphipos hlogz)).mpr
  calc
    _ ≤ (t ^ 2 * (t ^ 8) ^ 2 * (t ^ 2) ^ 4) * (t * t) := by
      gcongr
    _ = t ^ 28 := by ring
    _ ≤ _ := hwindow
end ActualScaleBudget
end
namespace Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
namespace GoldbachMajorArc
noncomputable section
def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
end
end GoldbachMajorArc
namespace BulkCircle
open GoldbachMajorArc
theorem phase_add (a b : ℝ) : phase (a+b)=phase a*phase b := by
  unfold phase; rw [←Complex.exp_add]; congr 1; push_cast; ring
end BulkCircle
end Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
section
namespace GoldbachSieveTransfer
def exceptions (y h : ℕ) : Finset ℕ :=
  (Finset.Icc (y - h) y).filter fun n =>
    4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime (n - p))
noncomputable def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (n + 1), f p * g (n - p)
theorem exceptions_mul_sq_le_one_error (a ν Tplus : ℕ → ℝ) (y h : ℕ)
    (bad : Finset ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (apos : ∀ p, 0 ≤ a p) (asupp : ∀ p, ¬ Nat.Prime p → a p = 0)
    (hν : ∀ m, ¬ Nat.Prime m → ν m ≤ 0)
    (floor_on_good : ∀ n ∈ Finset.Icc (y - h) y, 4 ≤ n → Even n → n ∉ bad →
      τ ≤ conv a Tplus n) :
    ((exceptions y h).card : ℝ) * τ ^ 2 ≤
      (bad.card : ℝ) * τ ^ 2 +
        ∑ n ∈ Finset.Icc (y - h) y, (conv a Tplus n - conv a ν n) ^ 2 := by
  classical
  let E := exceptions y h
  have outside : E \ bad ⊆ Finset.Icc (y - h) y :=
    fun n hn => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).1
  have on_miss (n : ℕ) (hn : n ∈ E \ bad) :
      τ ^ 2 ≤ (conv a Tplus n - conv a ν n) ^ 2 := by
    obtain ⟨hm, hgood⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hi, h4, heven, hmiss⟩ := Finset.mem_filter.mp hm
    have hnonpos : conv a ν n ≤ 0 := by
      apply Finset.sum_nonpos
      intro p hp
      by_cases hprime : Nat.Prime p
      · exact mul_nonpos_of_nonneg_of_nonpos (apos p)
          (hν _ (fun h' => hmiss p hp ⟨hprime, h'⟩))
      · simp [asupp p hprime]
    exact pow_le_pow_left₀ hτ (by linarith only [floor_on_good n hi h4 heven hgood, hnonpos]) 2
  have hcount : ((E \ bad).card : ℝ) * τ ^ 2 ≤
      ∑ n ∈ Finset.Icc (y - h) y, (conv a Tplus n - conv a ν n) ^ 2 := by
    calc
      _ = ∑ n ∈ E \ bad, τ ^ 2 := by simp
      _ ≤ ∑ n ∈ E \ bad, (conv a Tplus n - conv a ν n) ^ 2 := Finset.sum_le_sum on_miss
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg outside (fun _ _ _ => sq_nonneg _)
  have hsplit : (E.card : ℝ) ≤ ((E \ bad).card : ℝ) + bad.card := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := E) (t := bad))
  calc
    _ ≤ (((E \ bad).card : ℝ) + bad.card) * τ ^ 2 :=
      mul_le_mul_of_nonneg_right hsplit (sq_nonneg _)
    _ ≤ _ := by linarith only [hcount]
theorem forward_of_backward_power {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (backward : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ x ≥ N,
      ((exceptions x ⌊(x : ℝ) ^ s⌋₊).card : ℝ) ≤ C * (x : ℝ) ^ s / (Real.log x) ^ A) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ Z : ℕ, ∀ z ≥ Z,
      let k := ⌊(z : ℝ) ^ s⌋₊
      (((Finset.Icc z (z + k)).filter fun n => 4 ≤ n ∧ Even n ∧
         ∀ p ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime (n - p))).card : ℝ)
        ≤ C * ((k + 1 : ℕ) : ℝ) / (Real.log z) ^ A := by
  intro A hA
  obtain ⟨C, hC, N, hback⟩ := backward A hA
  refine ⟨C * 2 ^ s, by positivity, max N 2, ?_⟩
  intro z hz
  let k := ⌊(z : ℝ) ^ s⌋₊
  let x := z + k
  have hzx : z ≤ x := Nat.le_add_right _ _
  have hz2 : 2 ≤ z := (le_max_right N 2).trans hz
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hz0 : (0 : ℝ) < z := by linarith
  have hlog : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hk : k ≤ z := by
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hz1 hs1).trans_eq (Real.rpow_one _)
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg z) (Nat.cast_le.mpr hzx) hs
  have hsub : (Finset.Icc z x).filter (fun n => 4 ≤ n ∧ Even n ∧
      ∀ p ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p))) ⊆
      exceptions x ⌊(x : ℝ) ^ s⌋₊ := by
    intro n hn
    obtain ⟨hi, hm⟩ := Finset.mem_filter.mp hn
    obtain ⟨hzn, hnx⟩ := Finset.mem_Icc.mp hi
    have hkk : k ≤ ⌊(x : ℝ) ^ s⌋₊ := Nat.floor_mono hrpow
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [x] at *; omega, hnx⟩, hm⟩
  have htop : (x : ℝ) ^ s ≤ 2 ^ s * (z : ℝ) ^ s := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hz0.le]
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hs
    exact_mod_cast (show x ≤ 2*z by dsimp [x]; omega)
  have hden := Real.rpow_le_rpow hlog.le (Real.log_le_log hz0 (Nat.cast_le.mpr hzx)) hA.le
  calc
    _ ≤ ((exceptions x ⌊(x : ℝ) ^ s⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ C * (x : ℝ) ^ s / (Real.log x) ^ A := hback x ((le_max_left N 2).trans (hz.trans hzx))
    _ ≤ (C * 2 ^ s * ((k + 1 : ℕ) : ℝ)) / (Real.log z) ^ A := by
      apply div_le_div₀ (by positivity) _ (Real.rpow_pos_of_pos hlog _) hden
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply htop.trans (mul_le_mul_of_nonneg_left _ (by positivity))
      push_cast
      exact (Nat.lt_floor_add_one _).le
end GoldbachSieveTransfer
end
section
open Finset
namespace GoldbachUpperModel
noncomputable section
def admissible (D : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ¬ Even ((s.filter fun q => p ≤ q).card) →
    (((s.filter fun q => p ≤ q).prod id * p ^ 10 : ℕ) : ℝ) < D
def weight (D : ℝ) (s : Finset ℕ) : ℝ := by
  classical
  exact if admissible D s then (-1 : ℝ) ^ s.card else 0
def theta (D : ℝ) (Q n : ℕ) : ℝ :=
  ∑ s ∈ ((Nat.primesLE Q).filter fun p => p ∣ n).powerset, weight D s
def normalizer (Q : ℕ) : ℝ := ∏ p ∈ Nat.primesLE Q, (1 - (p : ℝ)⁻¹)⁻¹
def model (c D : ℝ) (Q Y n : ℕ) : ℝ :=
  if Y < n ∧ n ≤ 2 * Y then c * normalizer Q * theta D Q n else 0
private theorem extend_min {D : ℝ} {p : ℕ} {s : Finset ℕ}
    (hmin : ∀ q ∈ s, p < q) :
    admissible D (insert p s) ↔ admissible D s ∧
      (¬ Even ((insert p s).card) → (((insert p s).prod id * p ^ 10 : ℕ) : ℝ) < D) := by
  classical
  have unchanged (q : ℕ) (hq : q ∈ s) :
      (insert p s).filter (fun k => q ≤ k) = s.filter (fun k => q ≤ k) := by
    simp [filter_insert, not_le.mpr (hmin q hq)]
  have allPrefix : (insert p s).filter (fun q => p ≤ q) = insert p s := by
    apply filter_eq_self.mpr
    intro q hq
    rcases mem_insert.mp hq with rfl | h
    · exact le_rfl
    · exact (hmin q h).le
  constructor
  · intro h
    refine ⟨fun q hq => ?_, ?_⟩
    · simpa only [unchanged q hq] using h q (mem_insert_of_mem hq)
    · simpa only [allPrefix] using h p (mem_insert_self p s)
  · rintro ⟨h, hlast⟩ q hq
    rcases mem_insert.mp hq with rfl | hq'
    · simpa only [allPrefix] using hlast
    · simpa only [unchanged q hq'] using h q hq'
private theorem pair_nonneg (D : ℝ) (p : ℕ) (s : Finset ℕ)
    (hmin : ∀ q ∈ s, p < q) : 0 ≤ weight D s + weight D (insert p s) := by
  classical
  have hp : p ∉ s := fun h => (lt_irrefl p) (hmin p h)
  by_cases ha : admissible D s
  · by_cases hb : admissible D (insert p s)
    · simp [weight, ha, hb, card_insert_of_notMem hp, pow_succ]
    · have he : Even s.card := by
        by_contra hodd
        apply hb
        exact (extend_min hmin).2 ⟨ha, fun h => False.elim (h (by
          simpa only [card_insert_of_notMem hp, Nat.even_add_one] using hodd))⟩
      simp [weight, ha, hb, he.neg_one_pow]
  · have hb : ¬ admissible D (insert p s) := fun h => ha ((extend_min hmin).mp h).1
    simp [weight, ha, hb]
theorem theta_nonneg (D : ℝ) (Q n : ℕ) : 0 ≤ theta D Q n := by
  classical
  let P := (Nat.primesLE Q).filter fun p => p ∣ n
  change 0 ≤ ∑ s ∈ P.powerset, weight D s
  by_cases hP : P.Nonempty
  · let p := P.min' hP
    have hp := min'_mem P hP
    change p ∈ P at hp
    have hs : insert p (P.erase p) = P := insert_erase hp
    rw [← hs, sum_powerset_insert (notMem_erase p P), ← sum_add_distrib]
    apply sum_nonneg
    intro s hs'
    apply pair_nonneg
    intro q hq
    obtain ⟨hqp, hmem⟩ := mem_erase.mp (mem_powerset.mp hs' hq)
    exact lt_of_le_of_ne (min'_le P q hmem) (Ne.symm hqp)
  · have hempty := not_nonempty_iff_eq_empty.mp hP
    simp [hempty, weight, admissible]
theorem theta_of_rough {D : ℝ} {Q n : ℕ} (rough : ∀ p ∈ Nat.primesLE Q, ¬ p ∣ n) :
    theta D Q n = 1 := by
  classical
  have hempty : ((Nat.primesLE Q).filter fun p => p ∣ n) = ∅ :=
    filter_eq_empty_iff.mpr (fun {_} hp => rough _ hp)
  simp [theta, hempty, weight, admissible]
theorem normalizer_pos (Q : ℕ) : 0 < normalizer Q := by
  apply prod_pos
  intro p hp
  have h : (1 : ℝ) < p := by exact_mod_cast Nat.one_lt_of_mem_primesLE hp
  exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ h))
theorem model_nonneg {c : ℝ} (hc : 0 ≤ c) (D : ℝ) (Q Y n : ℕ) :
    0 ≤ model c D Q Y n := by
  unfold model
  split
  · exact mul_nonneg (mul_nonneg hc (normalizer_pos Q).le) (theta_nonneg D Q n)
  · exact le_rfl
theorem model_eq_on_rough {Q Y n : ℕ} (c D : ℝ) (hn : n ∈ Ioc Y (2*Y))
    (rough : ∀ p ∈ Nat.primesLE Q, ¬ p ∣ n) :
    model c D Q Y n = c * normalizer Q := by
  simp [model, mem_Ioc.mp hn, theta_of_rough rough]
private theorem smallest_test {D : ℝ} {s : Finset ℕ} (ha : admissible D s)
    (hne : s.Nonempty) (hodd : ¬ Even s.card) :
    ((s.prod id * s.min' hne ^ 10 : ℕ) : ℝ) < D := by
  have hp := min'_mem s hne
  have entire : (s.filter fun p => s.min' hne ≤ p) = s :=
    filter_eq_self.mpr (fun p h => min'_le s p h)
  simpa only [entire] using ha _ hp (by simpa only [entire] using hodd)
theorem divisor_below_level {D : ℝ} (hD : 1 < D) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (hw : weight D s ≠ 0) : ((s.prod id : ℕ) : ℝ) < D := by
  classical
  have ha : admissible D s := by
    by_contra h
    exact hw (by simp [weight, h])
  by_cases hne : s.Nonempty
  · let p := s.min' hne
    have hp : p ∈ s := min'_mem s hne
    by_cases heven : Even s.card
    · let t := s.erase p
      have hpt : p ∉ t := notMem_erase p s
      have hins : insert p t = s := insert_erase hp
      have hmin (q : ℕ) (hq : q ∈ t) : p < q := by
        obtain ⟨hqp, hmem⟩ := mem_erase.mp hq
        exact lt_of_le_of_ne (min'_le s q hmem) hqp.symm
      have hata : admissible D t := ((extend_min hmin).mp (hins.symm ▸ ha)).1
      have htodd : ¬ Even t.card := by
        rw [← hins, card_insert_of_notMem hpt, Nat.even_add_one] at heven
        exact heven
      have htne : t.Nonempty := by
        by_contra h
        exact htodd (by simp [not_nonempty_iff_eq_empty.mp h])
      let q := t.min' htne
      have hqt : q ∈ t := min'_mem t htne
      have hq1 := (hs q (mem_of_mem_erase hqt)).one_lt.le
      have hpq : p ≤ q ^ 10 := (hmin q hqt).le.trans (le_self_pow₀ hq1 (by decide))
      have bound := smallest_test hata htne htodd
      have hprod : s.prod id ≤ t.prod id * q ^ 10 := by
        calc
          s.prod id = p * t.prod id := by calc
            _ = (insert p t).prod id := congrArg (fun b : Finset ℕ => b.prod id) hins.symm
            _ = _ := by simp [hpt]
          _ = t.prod id * p := Nat.mul_comm ..
          _ ≤ _ := Nat.mul_le_mul_left _ hpq
      exact (by exact_mod_cast hprod : ((s.prod id : ℕ) : ℝ) ≤ ((t.prod id * q^10 : ℕ) : ℝ)).trans_lt bound
    · have hprod : s.prod id ≤ s.prod id * p ^ 10 :=
        Nat.le_mul_of_pos_right _ (pow_pos (hs p hp).pos 10)
      exact (by exact_mod_cast hprod : ((s.prod id : ℕ) : ℝ) ≤ ((s.prod id * p^10 : ℕ) : ℝ)).trans_lt
        (smallest_test ha hne heven)
  · simpa [not_nonempty_iff_eq_empty.mp hne] using hD
private theorem admissible_of_small {Q m : ℕ} {D : ℝ} {P s : Finset ℕ}
    (hQ : 1 ≤ Q) (hP : ∀ p ∈ P, p ≤ Q) (hs : s ⊆ P) (hm : s.card ≤ m)
    (hD : (Q : ℝ) ^ (m + 10) < D) : admissible D s := by
  intro p hp _
  let t := s.filter fun q => p ≤ q
  have ht : t.card ≤ m := (card_filter_le ..).trans hm
  have hprod : t.prod id ≤ Q ^ t.card := by
    calc
      _ ≤ ∏ _q ∈ t, Q := Finset.prod_le_prod fun q hq => hP q (hs (mem_filter.mp hq).1)
      _ = _ := by simp
  have h := Nat.mul_le_mul hprod (Nat.pow_le_pow_left (hP p (hs hp)) 10)
  have h' : t.prod id * p ^ 10 ≤ Q ^ (m+10) := by
    rw [pow_add]
    exact h.trans (Nat.mul_le_mul_right _ (pow_le_pow_right₀ hQ ht))
  exact (by exact_mod_cast h' : ((t.prod id * p ^ 10 : ℕ) : ℝ) ≤ (Q : ℝ) ^ (m+10)).trans_lt hD
theorem restricted_density_error (P : Finset ℕ) (S : Finset (Finset ℕ))
    (hS : S ⊆ P.powerset) (g : ℕ → ℝ) {Q m : ℕ} {D : ℝ}
    (hQ : 1 ≤ Q) (hP : ∀ p ∈ P, p ≤ Q) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hD : (Q : ℝ) ^ (m + 10) < D) :
    (2 : ℝ) ^ m * |∑ s ∈ S, (weight D s - (-1 : ℝ)^s.card) * ∏ p ∈ s, g p| ≤
      ∏ p ∈ P, (1 + 2 * g p) := by
  classical
  calc
    _ ≤ 2 ^ m * ∑ s ∈ S, |(weight D s - (-1 : ℝ)^s.card) * ∏ p ∈ s, g p| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)
    _ = _ := mul_sum ..
    _ ≤ ∑ s ∈ S, ∏ p ∈ s, 2 * g p := by
      apply sum_le_sum
      intro s hs
      have hsub := mem_powerset.mp (hS hs)
      have hnn : 0 ≤ ∏ p ∈ s, g p := prod_nonneg fun p hp => hg p (hsub hp)
      rw [prod_mul_distrib, prod_const]
      by_cases ha : admissible D s
      · simp [weight, ha, hnn]
      · have hm : m < s.card := lt_of_not_ge fun h =>
          ha (admissible_of_small hQ hP hsub h hD)
        simp only [weight, ite_eq_right ha, zero_sub, abs_mul, abs_neg, abs_pow,
          abs_one, one_pow, one_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm.le) hnn
    _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, 2 * g p :=
      sum_le_sum_of_subset_of_nonneg hS (fun s hs _ =>
        prod_nonneg (fun p hp => mul_nonneg (by norm_num) (hg p (mem_powerset.mp hs hp))))
    _ = _ := (prod_one_add P).symm
theorem theta_divisor_expansion (D : ℝ) (Q n : ℕ) :
    theta D Q n = ∑ s ∈ (Nat.primesLE Q).powerset,
      if s.prod id ∣ n then weight D s else 0 := by
  classical
  rw [← sum_filter, theta]
  congr 1
  ext s
  simp only [mem_powerset, mem_filter]
  constructor
  · intro h
    have into : s ⊆ Nat.primesLE Q := fun p hp => (mem_filter.mp (h hp)).1
    exact ⟨into, Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primesLE (into hp)).prime)
      (fun p hp => (mem_filter.mp (h hp)).2)⟩
  · rintro ⟨hs, hd⟩ p hp
    exact mem_filter.mpr ⟨hs hp, (Finset.dvd_prod_of_mem id hp).trans hd⟩
def rationalDensity (D : ℝ) (Q q : ℕ) : ℝ :=
  ∑ s ∈ (Nat.primesLE Q).powerset.filter (fun s => weight D s ≠ 0),
    if q ∣ s.prod id then weight D s / (s.prod id : ℕ) else 0
private theorem forced_product (P T : Finset ℕ) (hT : T ⊆ P) (g : ℕ → ℝ) :
    (∑ s ∈ P.powerset.filter (fun s => T ⊆ s), ∏ p ∈ s, g p) =
      (∏ p ∈ T, g p) * ∏ p ∈ P \ T, (1 + g p) := by
  classical
  rw [prod_one_add, mul_sum]
  refine sum_bij' (fun s _ => s \ T) (fun u _ => T ∪ u) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hsp, _⟩ := mem_filter.mp hs
    exact mem_powerset.mpr fun p hp => mem_sdiff.mpr
      ⟨mem_powerset.mp hsp (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
  · intro u hu
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, subset_union_left⟩
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hT hp
    · exact (mem_sdiff.mp (mem_powerset.mp hu hp)).1
  · intro s hs
    exact union_sdiff_of_subset (mem_filter.mp hs).2
  · intro u hu
    ext p
    have sep (hp : p ∈ u) : p ∉ T := (mem_sdiff.mp (mem_powerset.mp hu hp)).2
    simp only [mem_sdiff, mem_union]
    tauto
  · intro s hs
    rw [← prod_union (show Disjoint T (s \ T) by exact disjoint_sdiff_self_right),
       union_sdiff_of_subset (mem_filter.mp hs).2]
private theorem product_dvd_iff {P T s : Finset ℕ} (hpp : ∀ p ∈ P, p.Prime)
    (hT : T ⊆ P) (hs : s ⊆ P) : T.prod id ∣ s.prod id ↔ T ⊆ s := by
  constructor
  · intro h
    have h1 : (T.prod id).primeFactors = T := Nat.primeFactors_prod (fun p hp => hpp p (hT hp))
    have h2 : (s.prod id).primeFactors = s := Nat.primeFactors_prod (fun p hp => hpp p (hs hp))
    have h0 : s.prod id ≠ 0 := (Finset.prod_pos fun p hp => (hpp p (hs hp)).pos).ne'
    calc
      T = (T.prod id).primeFactors := h1.symm
      _ ⊆ (s.prod id).primeFactors := Nat.primeFactors_mono h h0
      _ = s := h2
  · exact Finset.prod_dvd_prod_of_subset T s id
theorem rational_density_euler {Q m : ℕ} {D : ℝ} (hQ : 1 ≤ Q)
    (hD : (Q : ℝ) ^ (m + 10) < D) (T : Finset ℕ) (hT : T ⊆ Nat.primesLE Q) :
    (2 : ℝ)^m * |rationalDensity D Q (T.prod id) -
      (∏ p ∈ T, -(p : ℝ)⁻¹) * ∏ p ∈ Nat.primesLE Q \ T, (1 - (p : ℝ)⁻¹)| ≤
      ∏ p ∈ Nat.primesLE Q, (1 + 2 * (p : ℝ)⁻¹) := by
  classical
  let P := Nat.primesLE Q
  let S := P.powerset.filter fun s => T ⊆ s
  let g := fun p : ℕ => (p : ℝ)⁻¹
  have hSel : S ⊆ P.powerset := filter_subset _ _
  have weighted : rationalDensity D Q (T.prod id) =
      ∑ s ∈ S, weight D s * ∏ p ∈ s, g p := by
    unfold rationalDensity
    dsimp only [S, P, g]
    rw [sum_filter, sum_filter]
    apply sum_congr rfl
    intro s hs
    have hd := product_dvd_iff (fun p hp => Nat.prime_of_mem_primesLE hp) hT (mem_powerset.mp hs)
    by_cases hw : weight D s = 0
    · simp [hw]
    · rw [ite_eq_left hw]
      by_cases ht : T ⊆ s
      · rw [ite_eq_left (hd.mpr ht), ite_eq_left ht]
        simp only [div_eq_mul_inv, Nat.cast_prod, Finset.prod_inv_distrib, id_eq]
      · simp only [ite_eq_right (mt hd.mp ht), ite_eq_right ht]
  have full : (∏ p ∈ T, -(p : ℝ)⁻¹) * ∏ p ∈ P \ T, (1 - (p : ℝ)⁻¹) =
      ∑ s ∈ S, (-1 : ℝ)^s.card * ∏ p ∈ s, g p := by
    simpa only [g, S, sub_eq_add_neg, prod_neg] using (forced_product P T hT (fun p => -g p)).symm
  rw [weighted, full, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  exact restricted_density_error P S hSel g hQ (fun _ hp => Nat.le_of_mem_primesLE hp)
    (fun _ _ => by dsimp [g]; positivity) hD
theorem rational_density_zero {Q q : ℕ} {D : ℝ} (hq : ¬ q ∣ (Nat.primesLE Q).prod id) :
    rationalDensity D Q q = 0 := by
  classical
  apply sum_eq_zero
  intro s hs
  have hsub := mem_powerset.mp (mem_filter.mp hs).1
  exact ite_eq_right fun h => hq (h.trans (prod_dvd_prod_of_subset s (Nat.primesLE Q) id hsub))
private theorem target_euler {Q : ℕ} (T : Finset ℕ) (hT : T ⊆ Nat.primesLE Q) :
    normalizer Q * ((∏ p ∈ T, -(p : ℝ)⁻¹) *
      ∏ p ∈ Nat.primesLE Q \ T, (1 - (p : ℝ)⁻¹)) =
      (ArithmeticFunction.moebius (T.prod id) : ℝ) / (T.prod id).totient := by
  classical
  let P := Nat.primesLE Q
  let q := T.prod id
  have pp (p : ℕ) (hp : p ∈ T) := Nat.prime_of_mem_primesLE (hT hp)
  have hpf : q.primeFactors = T := Nat.primeFactors_prod pp
  have hq0 : q ≠ 0 := (Finset.prod_pos (s := T) (f := id) fun p hp => (pp p hp).pos).ne'
  have hsq : Squarefree q := by
    have sq := Nat.squarefree_prod_primeFactors q
    rwa [hpf] at sq
  have hΩ : ArithmeticFunction.cardFactors q = T.card := by
    rw [← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hq0).mpr hsq,
       ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hpf]
  have hmu : (ArithmeticFunction.moebius q : ℝ) = (-1 : ℝ)^T.card := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, hΩ]
    push_cast
    rfl
  let w := fun p : ℕ => 1 - (p : ℝ)⁻¹
  have pos (p : ℕ) (hp : p ∈ P) : 0 < w p := by
    apply sub_pos.mpr
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp)
  have wT : 0 < ∏ p ∈ T, w p := prod_pos fun p hp => pos p (hT hp)
  have wR : 0 < ∏ p ∈ P \ T, w p := prod_pos fun p hp => pos p (mem_sdiff.mp hp).1
  have norm_eq : normalizer Q = ((∏ p ∈ T, w p) * ∏ p ∈ P \ T, w p)⁻¹ := by
    change (∏ p ∈ P, (w p)⁻¹) = _
    rw [prod_inv_distrib, ← prod_union disjoint_sdiff_self_right, union_sdiff_of_subset hT]
  have tot : (q.totient : ℝ) = q * ∏ p ∈ T, w p := by
    have z := Nat.totient_eq_mul_prod_factors q
    rw [hpf] at z
    dsimp only [w]
    have zr := congrArg (fun t : ℚ => (t : ℝ)) z
    push_cast at zr
    exact zr
  have negprod : (∏ p ∈ T, -(p : ℝ)⁻¹) = (-1 : ℝ)^T.card * (q : ℝ)⁻¹ := by
    rw [prod_neg, prod_inv_distrib]
    simp [q]
  change normalizer Q * ((∏ p ∈ T, -(p : ℝ)⁻¹) *
    ∏ p ∈ P \ T, w p) = (ArithmeticFunction.moebius q : ℝ) / (q.totient : ℝ)
  rw [negprod, norm_eq, hmu, tot]
  field_simp [wT.ne', wR.ne', Nat.cast_ne_zero.mpr hq0]
theorem normalized_density_error {Q m : ℕ} {D : ℝ} (hQ : 1 ≤ Q)
    (hD : (Q : ℝ) ^ (m + 10) < D) (T : Finset ℕ) (hT : T ⊆ Nat.primesLE Q) :
    (2 : ℝ)^m * |normalizer Q * rationalDensity D Q (T.prod id) -
      (ArithmeticFunction.moebius (T.prod id) : ℝ) / (T.prod id).totient| ≤
      normalizer Q * ∏ p ∈ Nat.primesLE Q, (1 + 2 * (p : ℝ)⁻¹) := by
  rw [← target_euler T hT, ← mul_sub, abs_mul, abs_of_nonneg (normalizer_pos Q).le,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (rational_density_euler hQ hD T hT) (normalizer_pos Q).le
private theorem reciprocal_product_le (Q : ℕ) :
    (∏ p ∈ Nat.primesLE Q, (1 + (p:ℝ)⁻¹)) ≤ Q+1 := by
  have telescope (N : ℕ) : (∏ n ∈ Icc 1 N, (1 + (n:ℝ)⁻¹)) = N+1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      have he : insert (N+1) (Icc 1 N) = Icc 1 (N+1) := by
        ext n
        simp only [mem_insert,mem_Icc]
        omega
      rw [← he, prod_insert (by simp), ih, Nat.cast_add, Nat.cast_one]
      field_simp [show (N:ℝ)+1 ≠ 0 by positivity]
  refine le_trans ?_ (telescope Q).le
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
  · intro p _
    positivity
  · intro p _ _
    have hp : 0 ≤ (p:ℝ)⁻¹ := by positivity
    linarith
theorem double_reciprocal_product_le (Q : ℕ) :
    (∏ p ∈ Nat.primesLE Q, (1 + 2*(p:ℝ)⁻¹)) ≤ ((Q:ℝ)+1)^2 := by
  calc
    _ ≤ ∏ p ∈ Nat.primesLE Q, (1 + (p:ℝ)⁻¹)^2 := by
      apply prod_le_prod₀ (fun i _ => by positivity)
      intro p _
      nlinarith only [sq_nonneg (p:ℝ)⁻¹]
    _ = _ := Finset.prod_pow ..
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (reciprocal_product_le Q) _
theorem normalizer_le (Q : ℕ) : normalizer Q ≤ ((Q:ℝ)+1)^2 := by
  calc
    _ ≤ ∏ p ∈ Nat.primesLE Q, (1 + (p:ℝ)⁻¹)^2 := by
      apply prod_le_prod₀
      · intro p hp
        apply inv_nonneg.mpr
        exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos))
      · intro p hp
        have hp2 : (2:ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
        have hp0 : (0:ℝ) < p := by linarith
        have hpos : 0 < 1-(p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
        rw [← one_div, div_le_iff₀ hpos]
        field_simp [hp0.ne']
        nlinarith only [hp2, sq_nonneg ((p:ℝ)-1), sq_nonneg (p:ℝ)]
    _ = _ := Finset.prod_pow ..
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (reciprocal_product_le Q) _
theorem coefficient_tail {Q m : ℕ} {D : ℝ} (hQ : 1 ≤ Q)
    (hD : (Q : ℝ) ^ (m + 10) < D) (T : Finset ℕ) (hT : T ⊆ Nat.primesLE Q) :
    (2 : ℝ)^m * |normalizer Q * rationalDensity D Q (T.prod id) -
      (ArithmeticFunction.moebius (T.prod id) : ℝ) / (T.prod id).totient| ≤
      ((Q : ℝ)+1)^4 := by
  apply (normalized_density_error hQ hD T hT).trans
  calc
    _ ≤ (((Q:ℝ)+1)^2) * (((Q:ℝ)+1)^2) :=
      mul_le_mul (normalizer_le Q) (double_reciprocal_product_le Q) (by positivity) (by positivity)
    _ = _ := by ring
private theorem phi_square {q : ℕ} (hq : Squarefree q) :
    q ≤ 2*q.totient^2 := by
  let T := q.primeFactors
  have mult := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hq, Nat.mul_comm q.totient q] at mult
  have phi : q.totient = ∏ p ∈ T, (p - 1) := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq.ne_zero) mult
  have factor (p : ℕ) (hp : p ∈ T) : p ≤ (if p = 2 then 2 else 1) * (p-1)^2 := by
    by_cases he : p=2
    · subst p; decide
    rw [ite_eq_right he, one_mul]
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    calc
      p ≤ 2*(p-1) := by omega
      _ ≤ (p-1)*(p-1) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_two _).symm
  have bound : T.prod id ≤ ∏ p ∈ T, (if p=2 then 2 else 1)*(p-1)^2 := prod_le_prod factor
  have two : (∏ p ∈ T, if p=2 then 2 else 1 : ℕ) ≤ 2 := by
    simp only [Finset.prod_ite_eq']
    split <;> decide
  rw [prod_mul_distrib, prod_pow] at bound
  calc
    q = T.prod id := (Nat.prod_primeFactors_of_squarefree hq).symm
    _ ≤ _ := bound
    _ ≤ _ := by rw [phi]; exact Nat.mul_le_mul_right _ two
theorem uniform_coefficient {Q m q : ℕ} {D : ℝ} (hQ : 1 ≤ Q) (hq : 0 < q)
    (hD : (Q : ℝ) ^ (m + 10) < D) :
    |normalizer Q * rationalDensity D Q q -
      (if q ≤ Q then (ArithmeticFunction.moebius q : ℝ) / q.totient else 0)| ≤
      ((Q : ℝ)+1)^4 / 2^m + Real.sqrt (2 / (Q : ℝ)) := by
  classical
  let P := Nat.primesLE Q
  have hP0 : P.prod id ≠ 0 :=
    (Finset.prod_pos (s := P) (f := id) fun p hp => (Nat.prime_of_mem_primesLE hp).pos).ne'
  have pf : (P.prod id).primeFactors = P := Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primesLE h
  have sqP : Squarefree (P.prod id) := by
    have h := Nat.squarefree_prod_primeFactors (P.prod id)
    rwa [pf] at h
  by_cases hd : q ∣ P.prod id
  · have sq := Squarefree.squarefree_of_dvd hd sqP
    have ht : q.primeFactors ⊆ P := pf ▸ Nat.primeFactors_mono hd hP0
    have prodq : q.primeFactors.prod id = q := Nat.prod_primeFactors_of_squarefree sq
    have h := coefficient_tail hQ hD q.primeFactors ht
    rw [prodq] at h
    have small : |normalizer Q * rationalDensity D Q q - (ArithmeticFunction.moebius q : ℝ) / q.totient| ≤
        ((Q:ℝ)+1)^4 / 2^m := by apply (le_div_iff₀ (by positivity)).mpr; linarith only [h]
    by_cases hle : q ≤ Q
    · rw [ite_eq_left hle]
      linarith only [small,Real.sqrt_nonneg (2/(Q:ℝ))]
    · rw [ite_eq_right hle, sub_zero]
      have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
      have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
      have phisq : (Q:ℝ) ≤ 2*(q.totient:ℝ)^2 := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hle)).trans (phi_square sq)
      have hinv : 1/(q.totient : ℝ) ≤ Real.sqrt (2/(Q:ℝ)) := by
        apply (Real.le_sqrt (by positivity) (by positivity)).mpr
        rw [div_pow, one_pow]
        exact (div_le_div_iff₀ (sq_pos_of_pos hphi) hQR).mpr (by linarith)
      have hmu : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
      have hab : |(ArithmeticFunction.moebius q : ℝ) / q.totient| ≤ 1/(q.totient : ℝ) := by
        rw [abs_div, abs_of_pos hphi]
        exact div_le_div_of_nonneg_right hmu hphi.le
      calc
        _ ≤ |normalizer Q * rationalDensity D Q q - (ArithmeticFunction.moebius q : ℝ)/q.totient| +
            |(ArithmeticFunction.moebius q : ℝ)/q.totient| := by
              simpa only [sub_add_cancel] using abs_add_le
                (normalizer Q * rationalDensity D Q q - (ArithmeticFunction.moebius q : ℝ)/q.totient)
                ((ArithmeticFunction.moebius q : ℝ)/q.totient)
        _ ≤ _ := add_le_add small (hab.trans hinv)
  · rw [rational_density_zero hd, mul_zero]
    have zero : (if q ≤ Q then (ArithmeticFunction.moebius q : ℝ) / q.totient else 0) = 0 := by
      split
      · rename_i hqQ
        have ns : ¬ Squarefree q := by
          intro sq
          apply hd
          rw [← Nat.prod_primeFactors_of_squarefree sq]
          apply prod_dvd_prod_of_subset
          intro p hp
          exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hp)).trans hqQ,
            Nat.prime_of_mem_primeFactors hp⟩
        simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree ns]
      · rfl
    rw [zero, sub_zero, abs_zero]
    positivity
end
end GoldbachUpperModel
end
section
namespace GoldbachRealWindow
open Finset
private theorem tuple_class (D : Finset ℕ) (b : ℕ → ℕ) (hp : ∀ r ∈ D, Nat.Prime r) :
    ∃ c : ℕ, ∀ n : ℕ, (∀ r ∈ D, n ≡ b r [MOD r]) ↔ n ≡ c [MOD ∏ r ∈ D, r] := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨0, fun n => by simp [Nat.modEq_one]⟩
  | @insert p D hout ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hD : ∀ r ∈ D, Nat.Prime r := fun r hr => hp r (mem_insert_of_mem hr)
    obtain ⟨c, hc⟩ := ih hD
    have hcop : p.Coprime (∏ r ∈ D, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hp' (hD r hr)).mpr (fun e => hout (e ▸ hr))
    let t := Nat.chineseRemainder hcop (b p) c
    refine ⟨t.val, fun n => ?_⟩
    rw [Finset.prod_insert hout, ← Nat.modEq_and_modEq_iff_modEq_mul hcop, Finset.forall_mem_insert, hc n]
    exact and_congr ⟨fun h => h.trans t.prop.1.symm, fun h => h.trans t.prop.1⟩
      ⟨fun h => h.trans t.prop.2.symm, fun h => h.trans t.prop.2⟩
private theorem affine_class (a W c P : ℕ) (hP : 0 < P) (hcop : W.Coprime P) :
    ∃ v : ℕ, ∀ k : ℕ, a + W*k ≡ c [MOD P] ↔ k ≡ v [MOD P] := by
  let : NeZero P := ⟨hP.ne'⟩
  let u := ZMod.unitOfCoprime W hcop
  let z : ZMod P := (↑u⁻¹ : ZMod P) * ((c : ZMod P) - a)
  have hz : a + W*z.val ≡ c [MOD P] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    change (a : ZMod P) + (↑u : ZMod P) * ((↑u⁻¹ : ZMod P) * ((c : ZMod P)-a)) = c
    rw [← mul_assoc, Units.mul_inv, one_mul]
    abel
  refine ⟨z.val, fun k => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact Nat.ModEq.cancel_left_of_coprime hcop.symm
      (Nat.ModEq.add_left_cancel' a (h.trans hz.symm))
  · exact ((h.mul_left W).add_left a).trans hz
theorem residue_tuple_count (D : Finset ℕ) (hp : ∀ r ∈ D, Nat.Prime r)
    (a W N : ℕ) (hcop : ∀ r ∈ D, W.Coprime r) (b : ℕ → ℕ) :
    |(((range N).filter fun k => ∀ r ∈ D, a + W*k ≡ b r [MOD r]).card : ℝ)
      - (N : ℝ)/(∏ r ∈ D, r : ℕ)| ≤ 1 := by
  classical
  let P := ∏ r ∈ D, r
  have hP : 0 < P := Finset.prod_pos fun r hr => (hp r hr).pos
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  obtain ⟨c, hc⟩ := tuple_class D b hp
  obtain ⟨v, hv⟩ := affine_class a W c P hP (Nat.coprime_prod_right_iff.mpr hcop)
  have hfilter : ((range N).filter fun k => ∀ r ∈ D, a + W*k ≡ b r [MOD r]) =
      ((range N).filter fun k => k ≡ v [MOD P]) := by
    ext k
    simp only [mem_filter]
    exact and_congr_right fun _ => (hc _).trans (hv k)
  have hlow : ((N/P : ℕ) : ℝ) ≤ (N : ℝ)/P := (le_div_iff₀ hPr).2 (by
    exact_mod_cast Nat.div_mul_le_self N P)
  have hhigh : (N : ℝ)/P < ((N/P : ℕ) : ℝ) + 1 := (div_lt_iff₀ hPr).2 (by
    exact_mod_cast (show N < (N/P+1)*P by simpa only [mul_comm P] using Nat.lt_mul_div_succ N hP))
  change |(_ : ℝ) - (N : ℝ)/P| ≤ 1
  rw [hfilter, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hP]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
end GoldbachRealWindow
end
section
namespace GoldbachRealWindow
open Finset
noncomputable def sampleMean (N : ℕ) (f : ℕ → ℝ) : ℝ := (∑ k ∈ range N, f k) / N
noncomputable def coordMean (r : ℕ) (S : Finset (ZMod r)) (g : ZMod r → ℝ) : ℝ :=
  (∑ v ∈ S, g v) / r
theorem weighted_product_discrepancy (D : Finset ℕ) (hp : ∀ r ∈ D, Nat.Prime r)
    (a W N : ℕ) (hN : 0 < N) (hw : ∀ r ∈ D, W.Coprime r)
    (S : (r : ℕ) → Finset (ZMod r)) (g : (r : ℕ) → ZMod r → ℝ)
    (hunit : ∀ r ∈ D, ∀ v ∈ S r, 0 ≤ g r v ∧ g r v ≤ 1)
    (hoff : ∀ r ∈ D, ∀ v ∉ S r, g r v = 0) :
    |sampleMean N (fun k => ∏ r ∈ D, g r ((a+W*k : ℕ) : ZMod r)) -
      ∏ r ∈ D, coordMean r (S r) (g r)| ≤ (↑(∏ r ∈ D, (S r).card) : ℝ)/N := by
  classical
  let P := ∏ r ∈ D, r
  let obs (k r : ℕ) : ZMod r := (a+W*k : ℕ)
  let weight (b : (r : ℕ) → r ∈ D → ZMod r) := ∏ i ∈ D.attach, g i.1 (b i.1 i.2)
  let hit (b : (r : ℕ) → r ∈ D → ZMod r) (k : ℕ) := ∀ r (hr : r ∈ D), obs k r = b r hr
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc (b : (r : ℕ) → r ∈ D → ZMod r) :
      |(((range N).filter (hit b)).card : ℝ) - (N:ℝ)/P| ≤ 1 := by
    let v (r : ℕ) := if h : r ∈ D then (b r h).val else 0
    have eq : (range N).filter (hit b) =
        (range N).filter (fun k => ∀ r ∈ D, a+W*k ≡ v r [MOD r]) := by
      ext k
      simp only [mem_filter]
      apply and_congr_right
      intro _
      constructor
      · intro h r hr
        let : NeZero r := ⟨(hp r hr).ne_zero⟩
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        simpa only [v, dite_eq_left hr, ZMod.natCast_zmod_val, obs] using h r hr
      · intro h r hr
        let : NeZero r := ⟨(hp r hr).ne_zero⟩
        simpa only [v, dite_eq_left hr, ZMod.natCast_zmod_val, obs] using
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h r hr)
    rw [eq]
    exact residue_tuple_count D hp a W N hw v
  have row (k : ℕ) :
      ∏ r ∈ D, g r (obs k r) = ∑ b ∈ D.pi S, if hit b k then weight b else 0 := by
    calc
      _ = ∏ r ∈ D, ∑ v ∈ S r, if obs k r = v then g r v else 0 := by
        apply prod_congr rfl
        intro r hr
        by_cases hs : obs k r ∈ S r
        · simp [hs]
        · simp [hs, hoff r hr _ hs]
      _ = _ := by
        rw [prod_sum]
        apply sum_congr rfl
        intro b _
        by_cases he : hit b k
        · rw [ite_eq_left he]
          apply prod_congr rfl
          intro i _
          simp [he i.1 i.2]
        · rw [ite_eq_right he]
          have hex : ∃ r, ∃ hr : r ∈ D, obs k r ≠ b r hr := by
            by_contra! h
            exact he h
          obtain ⟨r, hr, hn⟩ := hex
          apply prod_eq_zero (mem_attach D ⟨r,hr⟩)
          exact (ite_eq_right hn : (if obs k r = b r hr then g r (b r hr) else 0) = 0)
  have rows : (∑ k ∈ range N, ∏ r ∈ D, g r (obs k r)) =
      ∑ b ∈ D.pi S, weight b * (((range N).filter (hit b)).card : ℝ) := by
    simp_rw [row]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp [Finset.sum_ite, mul_comm]
  have masses : ∏ r ∈ D, ∑ v ∈ S r, g r v = ∑ b ∈ D.pi S, weight b := prod_sum D S g
  have coord (b : (r : ℕ) → r ∈ D → ZMod r) (hb : b ∈ D.pi S) :
      0 ≤ weight b ∧ weight b ≤ 1 := by
    have hg (i : D) := hunit i.1 i.2 (b i.1 i.2) (Finset.mem_pi.mp hb i.1 i.2)
    exact ⟨prod_nonneg (fun i _ => (hg i).1), prod_le_one₀ (fun i _ => (hg i).1) (fun i _ => (hg i).2)⟩
  have raw :
      |(∑ k ∈ range N, ∏ r ∈ D, g r (obs k r)) -
        (N:ℝ)/P * (∏ r ∈ D, ∑ v ∈ S r, g r v)| ≤ (↑(∏ r ∈ D, (S r).card) : ℝ) := by
    rw [rows, masses, Finset.mul_sum, ← sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _b ∈ D.pi S, (1:ℝ) := by
        apply sum_le_sum
        intro b hb
        rw [show weight b * (((range N).filter (hit b)).card : ℝ) - (N:ℝ)/P * weight b =
          weight b * ((((range N).filter (hit b)).card : ℝ) - (N:ℝ)/P) by ring,
          abs_mul, abs_of_nonneg (coord b hb).1]
        exact (mul_le_mul_of_nonneg_left (hc b) (coord b hb).1).trans (by simpa using (coord b hb).2)
      _ = _ := by simp [Finset.card_pi]
  have den : (∏ r ∈ D, (r : ℝ)) = (P : ℝ) := by simp [P]
  unfold sampleMean coordMean
  rw [Finset.prod_div_distrib, den]
  change |(∑ k ∈ range N, ∏ r ∈ D, g r (obs k r)) / (N:ℝ) - _| ≤ _
  rw [show (∑ k ∈ range N, ∏ r ∈ D, g r (obs k r))/(N:ℝ) -
      (∏ r ∈ D, ∑ v ∈ S r, g r v)/(P:ℝ) =
      ((∑ k ∈ range N, ∏ r ∈ D, g r (obs k r)) -
      (N:ℝ)/P * (∏ r ∈ D, ∑ v ∈ S r, g r v))/(N:ℝ) by
        have hP : 0 < P := Finset.prod_pos fun r hr => (hp r hr).pos
        have hPr : (0:ℝ) < P := by exact_mod_cast hP
        field_simp,
      abs_div, abs_of_pos hNr]
  exact div_le_div_of_nonneg_right raw hNr.le
theorem weighted_product_discrepancy_pow (D : Finset ℕ) (hp : ∀ r ∈ D, Nat.Prime r)
    (a W N j : ℕ) (hN : 0 < N) (hw : ∀ r ∈ D, W.Coprime r)
    (S : (r : ℕ) → Finset (ZMod r)) (g : (r : ℕ) → ZMod r → ℝ)
    (hs : ∀ r ∈ D, (S r).card ≤ j+1)
    (hunit : ∀ r ∈ D, ∀ v ∈ S r, 0 ≤ g r v ∧ g r v ≤ 1)
    (hoff : ∀ r ∈ D, ∀ v ∉ S r, g r v = 0) :
    |sampleMean N (fun k => ∏ r ∈ D, g r ((a+W*k : ℕ) : ZMod r)) -
      ∏ r ∈ D, coordMean r (S r) (g r)| ≤ (j+1 : ℝ)^D.card/N := by
  apply (weighted_product_discrepancy D hp a W N hN hw S g hunit hoff).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast (show (∏ r ∈ D, (S r).card) ≤ (j+1)^D.card by
    simpa using (Finset.prod_le_prod hs))
end GoldbachRealWindow
end
section
namespace GoldbachRealWindow
open Finset ErdosStraus.RoughEstimates
private theorem mean_sum {ι : Type*} (N : ℕ) (T : Finset ι) (f : ι → ℕ → ℝ) :
    sampleMean N (fun k => ∑ i ∈ T, f i k) = ∑ i ∈ T, sampleMean N (f i) := by
  unfold sampleMean
  rw [Finset.sum_comm, Finset.sum_div]
private theorem mean_mul (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    sampleMean N (fun k => c * f k) = c * sampleMean N f := by
  unfold sampleMean
  rw [← Finset.mul_sum]
  ring
private theorem mean_mono {N : ℕ} {f g : ℕ → ℝ} (h : ∀ k ∈ range N, f k ≤ g k) :
    sampleMean N f ≤ sampleMean N g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)
theorem coordMean_bounds {r : ℕ} (hr : 0 < r) (S : Finset (ZMod r)) (g : ZMod r → ℝ)
    (hu : ∀ v ∈ S, 0 ≤ g v ∧ g v ≤ 1) :
    0 ≤ coordMean r S g ∧ coordMean r S g ≤ (S.card:ℝ)/r ∧ coordMean r S g ≤ 1 := by
  let : NeZero r := ⟨hr.ne'⟩
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have hs : ∑ v ∈ S, g v ≤ (S.card:ℝ) :=
    (sum_le_sum (fun v hv => (hu v hv).2)).trans_eq (by simp)
  have hc : (S.card:ℝ) ≤ r := by
    exact_mod_cast (show S.card ≤ r by simpa only [ZMod.card] using S.card_le_univ)
  exact ⟨div_nonneg (sum_nonneg fun v hv => (hu v hv).1) hp.le,
    div_le_div_of_nonneg_right hs hp.le, (div_le_one hp).2 (hs.trans hc)⟩
noncomputable def truncationBudget (v N j m : ℕ) : ℝ :=
  ∑ d ∈ range (m+1), (v.choose d : ℝ) * (j+1:ℝ)^d/N
private theorem elementary_mean_error (D : Finset ℕ) (N j d : ℕ)
    (v : ℕ → ℕ → ℝ) (u : ℕ → ℝ)
    (hsub : ∀ T ⊆ D, |sampleMean N (fun k => ∏ r ∈ T, v k r) - ∏ r ∈ T, u r| ≤
      (j+1:ℝ)^T.card/N) :
    |sampleMean N (fun k => elementary D (v k) d) - elementary D u d| ≤
      (D.card.choose d : ℝ) * (j+1:ℝ)^d/N := by
  unfold elementary
  rw [mean_sum, ← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _T ∈ D.powersetCard d, (j+1:ℝ)^d/N := by
      apply sum_le_sum
      intro T hT
      obtain ⟨hTD, hc⟩ := mem_powersetCard.mp hT
      simpa only [hc] using hsub T hTD
    _ = _ := by simp [mul_div_assoc]
private theorem truncation_mean_error (D : Finset ℕ) (N j m : ℕ)
    (v : ℕ → ℕ → ℝ) (u : ℕ → ℝ)
    (hsub : ∀ T ⊆ D, |sampleMean N (fun k => ∏ r ∈ T, v k r) - ∏ r ∈ T, u r| ≤
      (j+1:ℝ)^T.card/N) :
    |sampleMean N (fun k => truncation D (v k) m) - truncation D u m| ≤
      truncationBudget D.card N j m := by
  unfold truncation truncationBudget
  rw [mean_sum, ← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d _
  rw [mean_mul, ← mul_sub, abs_mul, abs_pow]
  simpa using elementary_mean_error D N j d v u hsub
theorem bonferroni_from_subsets (D : Finset ℕ) (N j t : ℕ)
    (v : ℕ → ℕ → ℝ) (u : ℕ → ℝ)
    (hv : ∀ k ∈ range N, ∀ r ∈ D, 0 ≤ v k r ∧ v k r ≤ 1)
    (hu : ∀ r ∈ D, 0 ≤ u r ∧ u r ≤ 1)
    (hsub : ∀ T ⊆ D, |sampleMean N (fun k => ∏ r ∈ T, v k r) - ∏ r ∈ T, u r| ≤
      (j+1:ℝ)^T.card/N) :
    let m := 2*t+2
    |sampleMean N (fun k => ∏ r ∈ D, (1 - v k r)) - ∏ r ∈ D, (1-u r)| ≤
      truncationBudget D.card N j m + elementary D u m := by
  let o := 2*t+1
  let m := o+1
  change |_ - _| ≤ truncationBudget D.card N j m + elementary D u m
  have hodd : (-1:ℝ)^o = -1 := by dsimp [o]; rw [pow_succ, pow_mul]; norm_num
  have heven : (-1:ℝ)^m = 1 := by rw [show m=o+1 by rfl, pow_succ, hodd]; norm_num
  have sandwich (w : ℕ → ℝ) (hw : ∀ r ∈ D, 0 ≤ w r ∧ w r ≤ 1) :
      truncation D w o ≤ ∏ r ∈ D, (1-w r) ∧ ∏ r ∈ D, (1-w r) ≤ truncation D w m := by
    have ho := (bonferroni D w hw o).1
    have he := (bonferroni D w hw m).1
    rw [hodd, neg_one_mul] at ho
    rw [heven, one_mul] at he
    constructor <;> linarith
  have hlow := mean_mono (N:=N) (fun k hk => (sandwich (v k) (hv k hk)).1)
  have hhigh := mean_mono (N:=N) (fun k hk => (sandwich (v k) (hv k hk)).2)
  have hind := sandwich u hu
  have step : truncation D u m = truncation D u o + elementary D u m := by
    unfold truncation
    rw [sum_range_succ, heven, one_mul]
  have budget : truncationBudget D.card N j o ≤ truncationBudget D.card N j m := by
    unfold truncationBudget
    rw [show m = o+1 by rfl, sum_range_succ _ (o+1)]
    exact le_add_of_nonneg_right (by positivity)
  have ho := (abs_le.mp (truncation_mean_error D N j o v u hsub)).1
  have he := (abs_le.mp (truncation_mean_error D N j m v u hsub)).2
  rw [abs_le]
  constructor <;> linarith only [hlow, hhigh, hind.1, hind.2, budget, ho, he, step]
theorem bonferroni_weighted_window (D : Finset ℕ) (hp : ∀ r ∈ D, Nat.Prime r)
    (a W N j t : ℕ) (hN : 0 < N) (hw : ∀ r ∈ D, W.Coprime r)
    (S : (r : ℕ) → Finset (ZMod r)) (g : (r : ℕ) → ZMod r → ℝ)
    (hs : ∀ r ∈ D, (S r).card ≤ j+1)
    (hunit : ∀ r ∈ D, ∀ v ∈ S r, 0 ≤ g r v ∧ g r v ≤ 1)
    (hoff : ∀ r ∈ D, ∀ v ∉ S r, g r v = 0) :
    let m := 2*t+2
    |sampleMean N (fun k => ∏ r ∈ D, (1 - g r ((a+W*k:ℕ) : ZMod r))) -
      ∏ r ∈ D, (1 - coordMean r (S r) (g r))| ≤
      truncationBudget D.card N j m +
      ((j+1:ℝ) * (∑ r ∈ D, (r:ℝ)⁻¹))^m / (m.factorial : ℝ) := by
  let u (r : ℕ) := coordMean r (S r) (g r)
  let v (k r : ℕ) := g r ((a+W*k:ℕ) : ZMod r)
  have hcoords r (hr : r ∈ D) := coordMean_bounds (hp r hr).pos (S r) (g r) (hunit r hr)
  have hu : ∀ r ∈ D, 0 ≤ u r ∧ u r ≤ 1 := fun r hr => ⟨(hcoords r hr).1,(hcoords r hr).2.2⟩
  have hv : ∀ k ∈ range N, ∀ r ∈ D, 0 ≤ v k r ∧ v k r ≤ 1 := by
    intro k _ r hr
    by_cases h : ((a+W*k:ℕ) : ZMod r) ∈ S r
    · exact hunit r hr _ h
    · change 0 ≤ g r ((a+W*k:ℕ) : ZMod r) ∧ g r ((a+W*k:ℕ) : ZMod r) ≤ 1
      rw [hoff r hr _ h]
      norm_num
  have hsub : ∀ T ⊆ D, |sampleMean N (fun k => ∏ r ∈ T, v k r) - ∏ r ∈ T, u r| ≤
      (j+1:ℝ)^T.card/N := fun T hT =>
    weighted_product_discrepancy_pow T (fun r hr => hp r (hT hr)) a W N j hN
      (fun r hr => hw r (hT hr)) S g (fun r hr => hs r (hT hr))
      (fun r hr => hunit r (hT hr)) (fun r hr => hoff r (hT hr))
  have hsum : (∑ r ∈ D, u r) ≤ (j+1:ℝ) * ∑ r ∈ D, (r:ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro r hr
    rw [← div_eq_mul_inv]
    exact (hcoords r hr).2.1.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hs r hr) (Nat.cast_nonneg _))
  apply (bonferroni_from_subsets D N j t v u hv hu hsub).trans
  apply add_le_add_right
  apply (elementary_le_sum_pow_div_factorial D u (fun r hr => (hu r hr).1) _).trans
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun r hr => (hu r hr).1) hsum _) (Nat.cast_nonneg _)
end GoldbachRealWindow
end
section
namespace GoldbachRealWindow
open Finset
theorem truncationBudget_le {v N j m : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) (hv : (v:ℝ) ≤ Q) :
    truncationBudget v N j m ≤ (m+1:ℝ) * (Q*(j+1:ℝ))^m/N := by
  have hbase : 1 ≤ Q*(j+1:ℝ) := one_le_mul_of_one_le_of_one_le hQ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  calc
    _ ≤ ∑ _d ∈ range (m+1), (Q*(j+1:ℝ))^m/N := by
      apply sum_le_sum
      intro d hd
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      calc
        _ ≤ Q^d * (j+1:ℝ)^d := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (show (v.choose d:ℝ) ≤ (v:ℝ)^d by exact_mod_cast Nat.choose_le_pow v d).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg v) hv d)
        _ = (Q*(j+1:ℝ))^d := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ hbase (Nat.le_of_lt_succ (mem_range.mp hd))
    _ = _ := by simp [mul_div_assoc]
theorem factorial_tail_le {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) :
    x^m / (m.factorial : ℝ) ≤ (Real.exp 1 * x / m)^m := by
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have he := Real.pow_div_factorial_le_exp (m:ℝ) (Nat.cast_nonneg m) m
  rw [show Real.exp (m:ℝ) = (Real.exp 1)^m by simp] at he
  calc
    _ = (x/(m:ℝ))^m * ((m:ℝ)^m/(m.factorial:ℝ)) := by rw [div_pow]; field_simp
    _ ≤ (x/(m:ℝ))^m * (Real.exp 1)^m :=
      mul_le_mul_of_nonneg_left he (pow_nonneg (div_nonneg hx hmp.le) _)
    _ = _ := by rw [← mul_pow]; congr 1; ring
noncomputable def finiteMean {α : Type*} (T : Finset α) (f : α → ℝ) : ℝ :=
  (∑ z ∈ T, f z) / T.card
private theorem finiteMean_sum {α β : Type*} (T : Finset α) (S : Finset β) (f : β → α → ℝ) :
    finiteMean T (fun z => ∑ i ∈ S, f i z) = ∑ i ∈ S, finiteMean T (f i) := by
  unfold finiteMean
  rw [Finset.sum_comm, Finset.sum_div]
private theorem finiteMean_mul {α : Type*} (T : Finset α) (c : ℝ) (f : α → ℝ) :
    finiteMean T (fun z => c*f z) = c*finiteMean T f := by
  unfold finiteMean
  rw [← Finset.mul_sum]
  ring
theorem independent_product_mean {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (w : (i : ι) → κ i → ℝ) :
    finiteMean (univ : Finset ((i : ι) → κ i)) (fun z => ∏ i, w i (z i)) =
      ∏ i, finiteMean univ (w i) := by
  classical
  unfold finiteMean
  rw [← Fintype.prod_sum, prod_div_distrib]
  simp [Fintype.card_pi]
private theorem raw_expansion {α η : Type*} (T : Finset α) (P : Finset η)
    (x : α → η → ℝ) (M : ℝ) (j : ℕ) :
    finiteMean T (fun n => ((∑ p ∈ P, x n p)/M)^j) =
      (M⁻¹)^j * ∑ τ ∈ Fintype.piFinset (fun _ : Fin j => P),
        finiteMean T (fun n => ∏ i, x n (τ i)) := by
  classical
  simp_rw [div_eq_inv_mul, mul_pow, Finset.sum_pow']
  rw [finiteMean_mul, finiteMean_sum]
theorem raw_moment_of_tuples {α β η : Type*} (T : Finset α) (U : Finset β)
    (P : Finset η) (x : α → η → ℝ) (y : β → η → ℝ) {M δ : ℝ} (hM : 0 < M) (j : ℕ)
    (h : ∀ τ ∈ Fintype.piFinset (fun _ : Fin j => P),
      |finiteMean T (fun n => ∏ i, x n (τ i)) - finiteMean U (fun n => ∏ i, y n (τ i))| ≤ δ) :
    |finiteMean T (fun n => ((∑ p ∈ P, x n p)/M)^j) -
      finiteMean U (fun n => ((∑ p ∈ P, y n p)/M)^j)| ≤ ((P.card:ℝ)/M)^j * δ := by
  classical
  rw [raw_expansion, raw_expansion, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (M⁻¹)^j),
    ← sum_sub_distrib]
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  calc
    _ ≤ (M⁻¹)^j * (∑ _τ ∈ Fintype.piFinset (fun _ : Fin j => P), δ) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by simp [div_eq_inv_mul, mul_pow]; ring
private theorem centered_expansion {α : Type*} (T : Finset α) (x : α → ℝ) (s : ℝ) (m : ℕ) :
    finiteMean T (fun n => (x n - s)^m) =
      ∑ j ∈ range (m+1), ((-s)^(m-j)*(m.choose j : ℝ)) * finiteMean T (fun n => (x n)^j) := by
  have expand n : (x n-s)^m =
      ∑ j ∈ range (m+1), ((-s)^(m-j)*(m.choose j : ℝ)) * (x n)^j := by
    rw [sub_eq_add_neg, add_pow]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [expand]
  rw [finiteMean_sum]
  exact sum_congr rfl fun j _ => finiteMean_mul _ _ _
theorem centered_moment_transfer {α β : Type*} (T : Finset α) (U : Finset β)
    (x : α → ℝ) (y : β → ℝ) (s δ : ℝ) (m : ℕ)
    (h : ∀ j ≤ m, |finiteMean T (fun n => (x n)^j) - finiteMean U (fun n => (y n)^j)| ≤ δ) :
    |finiteMean T (fun n => (x n-s)^m) - finiteMean U (fun n => (y n-s)^m)| ≤
      (1+|s|)^m * δ := by
  rw [centered_expansion, centered_expansion, ← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ range (m+1), (|s|^(m-j) * (m.choose j : ℝ)) * δ := by
      apply sum_le_sum
      intro j hj
      rw [← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg,
        abs_of_nonneg (show 0 ≤ (m.choose j : ℝ) from Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (h j (Nat.le_of_lt_succ (mem_range.mp hj))) (by positivity)
    _ = _ := by rw [← sum_mul, add_pow]; simp
end GoldbachRealWindow
end
section
namespace GoldbachRealWindow
open Finset
abbrev ResidueRow (D : Finset ℕ) := (r : D) → ZMod r.val
noncomputable def allRows (D : Finset ℕ) (hp : ∀ r ∈ D, Nat.Prime r) : Finset (ResidueRow D) := by
  classical
  let : ∀ i : D, NeZero i.val := fun i => ⟨(hp i.val i.prop).ne_zero⟩
  exact univ
def progressionRow (D : Finset ℕ) (a W k : ℕ) : ResidueRow D := fun _ => (a+W*k:ℕ)
noncomputable def survivorScore (D P : Finset ℕ) (v : ℕ → ℝ) (M : ℝ) (row : ResidueRow D) : ℝ := by
  classical
  exact ((P.filter (fun p => ∀ i : D, row i ≠ 0 → (p : ZMod i.val) ≠ row i)).card : ℝ) /
    (M * ∏ i : D, if row i = 0 then 1 else v i.val)
noncomputable def pointFactor (v : ℕ → ℝ) (p r : ℕ) (z : ZMod r) : ℝ :=
  if z = 0 then v r else if (p : ZMod r) = z then 0 else 1
theorem score_eq_factor_sum (D P : Finset ℕ) (v : ℕ → ℝ) (M : ℝ)
    (hv : ∀ r ∈ D, 0 < v r) (row : ResidueRow D) :
    survivorScore D P v M row =
      (∑ p ∈ P, ∏ i : D, pointFactor v p i.val (row i))/(M * ∏ r ∈ D, v r) := by
  classical
  let keep (p : ℕ) := ∀ i : D, row i ≠ 0 → (p : ZMod i.val) ≠ row i
  let zeroWeight := ∏ i : D, if row i = 0 then v i.val else 1
  let nonzeroWeight := ∏ i : D, if row i = 0 then 1 else v i.val
  have hzero : 0 < zeroWeight := prod_pos fun i _ => by
    by_cases h : row i = 0 <;> simp [h, hv i.val i.prop]
  have hfull : zeroWeight * nonzeroWeight = ∏ r ∈ D, v r := by
    dsimp only [zeroWeight, nonzeroWeight]
    rw [← prod_mul_distrib, ← prod_coe_sort D v]
    apply prod_congr rfl
    intro i _
    by_cases h : row i = 0 <;> simp [h]
  have one (p : ℕ) : (∏ i : D, pointFactor v p i.val (row i)) =
      if keep p then zeroWeight else 0 := by
    by_cases h : keep p
    · rw [ite_eq_left h]
      apply prod_congr rfl
      intro i _
      by_cases hz : row i = 0
      · simp [pointFactor, hz]
      · simp [pointFactor, hz, h i hz]
    · rw [ite_eq_right h]
      have hex : ∃ i : D, row i ≠ 0 ∧ (p : ZMod i.val) = row i := by
        by_contra! hall
        exact h hall
      obtain ⟨i, hi, he⟩ := hex
      apply prod_eq_zero (mem_univ i)
      simp [pointFactor, hi, he]
  change ((P.filter keep).card:ℝ)/(M*nonzeroWeight) = _
  simp_rw [one]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, ← hfull]
  rw [show M*(zeroWeight*nonzeroWeight) = (M*nonzeroWeight)*zeroWeight by ring]
  exact (mul_div_mul_right _ _ hzero.ne').symm
noncomputable def tupleLoss {j : ℕ} (τ : Fin j → ℕ) (v : ℕ → ℝ) (r : ℕ) (z : ZMod r) : ℝ :=
  1 - ∏ i, pointFactor v (τ i) r z
def tupleSupport {j : ℕ} (τ : Fin j → ℕ) (r : ℕ) : Finset (ZMod r) :=
  insert 0 (univ.image (fun i : Fin j => (τ i : ZMod r)))
private theorem support_bound {j : ℕ} (τ : Fin j → ℕ) (r : ℕ) :
    (tupleSupport τ r).card ≤ j+1 := by
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right (by simpa using (Finset.card_image_le
    (s := (univ : Finset (Fin j))) (f := fun i => (τ i : ZMod r)))) 1
private theorem loss_bounds {j : ℕ} (τ : Fin j → ℕ) (v : ℕ → ℝ) (r : ℕ) (z : ZMod r)
    (hvr : 0 ≤ v r ∧ v r ≤ 1) : 0 ≤ tupleLoss τ v r z ∧ tupleLoss τ v r z ≤ 1 := by
  have hf (i : Fin j) : 0 ≤ pointFactor v (τ i) r z ∧ pointFactor v (τ i) r z ≤ 1 := by
    unfold pointFactor
    split_ifs <;> first | exact hvr | norm_num
  have hn := prod_nonneg (s := (univ : Finset (Fin j))) fun i _ => (hf i).1
  have hu := prod_le_one₀ (s := (univ : Finset (Fin j))) (fun i _ => (hf i).1) (fun i _ => (hf i).2)
  unfold tupleLoss
  exact ⟨sub_nonneg.mpr hu, sub_le_self _ hn⟩
private theorem loss_off {j : ℕ} (τ : Fin j → ℕ) (v : ℕ → ℝ) (r : ℕ) {z : ZMod r}
    (h : z ∉ tupleSupport τ r) : tupleLoss τ v r z = 0 := by
  have hz : z ≠ 0 := by intro e; exact h (e ▸ mem_insert_self _ _)
  have hi (i : Fin j) : (τ i : ZMod r) ≠ z := by
    intro e
    exact h (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, e⟩))
  simp [tupleLoss, pointFactor, hz, hi]
private theorem product_on_rows (D : Finset ℕ) (hp : ∀ r ∈ D, Nat.Prime r)
    (S : (r : ℕ) → Finset (ZMod r)) (g : (r : ℕ) → ZMod r → ℝ)
    (hoff : ∀ r ∈ D, ∀ z ∉ S r, g r z = 0) :
    finiteMean (allRows D hp) (fun row => ∏ i : D, (1-g i.val (row i))) =
      ∏ r ∈ D, (1-coordMean r (S r) (g r)) := by
  classical
  let : ∀ i : D, NeZero i.val := fun i => ⟨(hp i.val i.prop).ne_zero⟩
  change finiteMean univ (fun row : ResidueRow D => ∏ i : D, (1-g i.val (row i))) = _
  rw [independent_product_mean (ι := ↥D) (κ := fun i => ZMod i.val) (fun i z => 1-g i.val z),
    ← prod_coe_sort D (fun r => 1-coordMean r (S r) (g r))]
  apply prod_congr rfl
  intro i _
  have hsum : ∑ z ∈ S i.val, g i.val z = ∑ z : ZMod i.val, g i.val z :=
    sum_subset (subset_univ _) fun z _ hz => hoff _ i.prop z hz
  have hpos : (0:ℝ) < i.val := by exact_mod_cast (hp i.val i.prop).pos
  unfold finiteMean coordMean
  rw [sum_sub_distrib, ← hsum]
  simp [ZMod.card, sub_div, hpos.ne']
private theorem tuple_product {j : ℕ} (D : Finset ℕ) (τ : Fin j → ℕ) (v : ℕ → ℝ)
    (row : ResidueRow D) :
    (∏ i, ∏ r : D, pointFactor v (τ i) r.val (row r)) =
      ∏ r : D, (1-tupleLoss τ v r.val (row r)) := by
  rw [prod_comm]
  simp [tupleLoss]
theorem survivor_raw_moment (D P : Finset ℕ) (hp : ∀ r ∈ D, Nat.Prime r)
    (a W N j t : ℕ) (hN : 0 < N) (hw : ∀ r ∈ D, W.Coprime r)
    (v : ℕ → ℝ) (hv : ∀ r ∈ D, 0 < v r ∧ v r ≤ 1) (M : ℝ) (hM : 0 < M) :
    let m := 2*t+2
    |finiteMean (range N) (fun k => (survivorScore D P v M (progressionRow D a W k))^j) -
      finiteMean (allRows D hp) (fun row => (survivorScore D P v M row)^j)| ≤
      ((P.card:ℝ)/(M * ∏ r ∈ D, v r))^j *
        (truncationBudget D.card N j m + ((j+1:ℝ) * (∑ r ∈ D, (r:ℝ)⁻¹))^m/(m.factorial:ℝ)) := by
  classical
  let x (k p : ℕ) := ∏ i : D, pointFactor v p i.val (progressionRow D a W k i)
  let y (row : ResidueRow D) (p : ℕ) := ∏ i : D, pointFactor v p i.val (row i)
  let m := 2*t+2
  let δ := truncationBudget D.card N j m + ((j+1:ℝ) * (∑ r ∈ D, (r:ℝ)⁻¹))^m/(m.factorial:ℝ)
  have htuples (τ : Fin j → ℕ) :
      |finiteMean (range N) (fun k => ∏ i, x k (τ i)) -
        finiteMean (allRows D hp) (fun row => ∏ i, y row (τ i))| ≤ δ := by
    let S := tupleSupport τ
    let g := tupleLoss τ v
    have hzero : ∀ r ∈ D, ∀ z ∉ S r, g r z = 0 := fun r _ z hz => loss_off τ v r hz
    have hactual (k : ℕ) : (∏ i, x k (τ i)) =
        ∏ r ∈ D, (1 - g r ((a+W*k:ℕ) : ZMod r)) := by
      exact (tuple_product D τ v (progressionRow D a W k)).trans
        (prod_coe_sort D (fun r => 1 - g r ((a+W*k:ℕ) : ZMod r)))
    have hind (row : ResidueRow D) : (∏ i, y row (τ i)) = ∏ r : D, (1-g r.val (row r)) :=
      tuple_product D τ v row
    simp_rw [hactual, hind]
    rw [product_on_rows D hp S g hzero]
    have h := bonferroni_weighted_window D hp a W N j t hN hw S g
      (fun r _ => support_bound τ r)
      (fun r hr z _ => loss_bounds τ v r z ⟨(hv r hr).1.le, (hv r hr).2⟩) hzero
    simpa only [sampleMean, finiteMean, card_range] using h
  simp_rw [score_eq_factor_sum D P v M (fun r hr => (hv r hr).1)]
  exact raw_moment_of_tuples (range N) (allRows D hp) P x y
    (mul_pos hM (prod_pos fun r hr => (hv r hr).1)) j (fun τ _ => htuples τ)
theorem survivor_centered_moment (D P : Finset ℕ) (hp : ∀ r ∈ D, Nat.Prime r)
    (a W N J t : ℕ) (hN : 0 < N) (hw : ∀ r ∈ D, W.Coprime r)
    (v : ℕ → ℝ) (hv : ∀ r ∈ D, 0 < v r ∧ v r ≤ 1) (M s : ℝ) (hM : 0 < M) :
    let m := 2*t+2
    let scale := (P.card:ℝ)/(M * ∏ r ∈ D, v r)
    |finiteMean (range N) (fun k => (survivorScore D P v M (progressionRow D a W k) - s)^J) -
      finiteMean (allRows D hp) (fun row => (survivorScore D P v M row - s)^J)| ≤
      (1+|s|)^J * ((max 1 scale)^J *
        (truncationBudget D.card N J m + ((J+1:ℝ) * (∑ r ∈ D, (r:ℝ)⁻¹))^m/(m.factorial:ℝ))) := by
  let m := 2*t+2
  let scale := (P.card:ℝ)/(M * ∏ r ∈ D, v r)
  let sumInv := ∑ r ∈ D, (r:ℝ)⁻¹
  let err (j : ℕ) := truncationBudget D.card N j m + ((j+1:ℝ)*sumInv)^m/(m.factorial:ℝ)
  have hscale : 0 ≤ scale := div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg hM.le (prod_nonneg fun r hr => (hv r hr).1.le))
  have hsum : 0 ≤ sumInv := sum_nonneg fun r _ => by positivity
  apply centered_moment_transfer (range N) (allRows D hp)
  intro j hj
  have hj' : (j+1:ℝ) ≤ (J+1:ℝ) := by exact_mod_cast Nat.add_le_add_right hj 1
  have hc : scale^j ≤ (max 1 scale)^J :=
    (pow_le_pow_left₀ hscale (le_max_right _ _) j).trans
      (pow_le_pow_right₀ (le_max_left 1 scale) hj)
  have he : err j ≤ err J := by
    apply add_le_add
    · unfold truncationBudget
      apply sum_le_sum
      intro d _
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj' d) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    · exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (by positivity) hsum) (mul_le_mul_of_nonneg_right hj' hsum) _)
        (Nat.cast_nonneg _)
  have he0 : 0 ≤ err j := by dsimp [err, truncationBudget]; positivity
  exact (survivor_raw_moment D P hp a W N j t hN hw v hv M hM).trans
    (mul_le_mul hc he he0 (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
end GoldbachRealWindow
end
section
open Finset
namespace RoughNormalizer
private theorem full_correction (n : ℕ) :
    (∏ p ∈ Icc 3 (n + 2), (1 - (((p : ℝ) - 1)⁻¹) ^ 2)) =
      ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hinterval : Icc 3 (n + 1 + 2) = insert (n + 3) (Icc 3 (n + 2)) := by
      ext p
      simp only [mem_insert, mem_Icc]
      omega
    have hnew : n + 3 ∉ Icc 3 (n + 2) := by simp
    rw [hinterval, prod_insert hnew, ih]
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h₁ : (n : ℝ) + 3 - 1 ≠ 0 := by linarith
    have h₂ : (n : ℝ) + 1 ≠ 0 := by linarith
    have h₃ : (n : ℝ) + 1 + 1 ≠ 0 := by linarith
    field_simp
    ring
theorem half_le_normalized_survival {Q : ℕ} {E : Finset ℕ} (hE : E ⊆ Q.primesLE)
    (h3 : ∀ p ∈ E, 3 ≤ p) :
    (1 / 2 : ℝ) ≤ (∏ p ∈ Q.primesLE, (1 - (p : ℝ)⁻¹)⁻¹) *
      ∏ p ∈ E, (1 - ((p : ℝ) - 1)⁻¹) := by
  have hfull : (1 / 2 : ℝ) ≤ ∏ p ∈ Icc 3 Q, (1 - (((p : ℝ) - 1)⁻¹) ^ 2) := by
    match Q with
    | 0 => norm_num
    | 1 => norm_num
    | n + 2 =>
      rw [full_correction n]
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
  have hinter : E ⊆ Icc 3 Q := fun p hp =>
    mem_Icc.mpr ⟨h3 p hp, Nat.le_of_mem_primesLE (hE hp)⟩
  have hbase {p : ℕ} (hp : 3 ≤ p) : 0 ≤ ((p : ℝ) - 1)⁻¹ ∧ ((p : ℝ) - 1)⁻¹ ≤ 1 := by
    have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
    exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  have hremove := prod_le_prod_of_subset_of_le_one₀ (f := fun p : ℕ =>
      1 - (((p : ℝ) - 1)⁻¹) ^ 2) hinter
    (fun p hp => by
      obtain ⟨hl, hu⟩ := hbase (mem_Icc.mp hp).1
      exact sub_nonneg.mpr (by simpa using pow_le_pow_left₀ hl hu 2))
    (fun p _ _ => sub_le_self _ (sq_nonneg _))
  have hprime {p : ℕ} (hp : p ∈ Q.primesLE) : 0 < 1 - (p : ℝ)⁻¹ := by
    have h : (1 : ℝ) < p := by exact_mod_cast Nat.one_lt_of_mem_primesLE hp
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  have hnorm := prod_le_prod_of_subset_of_one_le₀
    (f := fun p : ℕ => (1 - (p : ℝ)⁻¹)⁻¹) hE
    (fun p hp => (inv_pos.mpr (hprime (hE hp))).le)
    (fun p hp _ => by
      rw [← one_div, le_div_iff₀ (hprime hp), one_mul]
      exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _)))
  calc
    (1 / 2 : ℝ) ≤ ∏ p ∈ E, (1 - (((p : ℝ) - 1)⁻¹) ^ 2) := hfull.trans hremove
    _ = ∏ p ∈ E, (1 - (p : ℝ)⁻¹)⁻¹ * (1 - ((p : ℝ) - 1)⁻¹) := by
      apply prod_congr rfl
      intro p hp
      have h : (3 : ℝ) ≤ p := by exact_mod_cast h3 p hp
      have hp₀ : (p : ℝ) ≠ 0 := by linarith
      have hp₁ : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp₂ := (hprime (hE hp)).ne'
      field_simp
      ring
    _ = _ * _ := prod_mul_distrib
    _ ≤ _ := mul_le_mul_of_nonneg_right hnorm
      (prod_nonneg fun p hp => sub_nonneg.mpr (hbase (h3 p hp)).2)
end RoughNormalizer
end
section
namespace SieveStep
open Finset
open scoped BigOperators
variable {r : ℕ}
def fiber (S : Finset ℕ) (b : ZMod r) : Finset ℕ :=
  S.filter fun p : ℕ => (p : ZMod r) = b
def survive (S : Finset ℕ) (b : ZMod r) : Finset ℕ :=
  S.filter fun p : ℕ => (p : ZMod r) ≠ b
noncomputable def retention (b : ZMod r) : ℝ :=
  if b = 0 then 1 else 1 - 1 / ((r : ℝ) - 1)
@[simp] theorem retention_zero : retention (0 : ZMod r) = 1 := by simp [retention]
noncomputable def score (S : Finset ℕ) (M V : ℝ) : ℝ := (S.card : ℝ) / (M * V)
theorem survive_zero (S : Finset ℕ) (hzero : ∀ p ∈ S, (p : ZMod r) ≠ 0) :
    survive S (0 : ZMod r) = S := filter_eq_self.mpr hzero
theorem fiber_zero (S : Finset ℕ) (hzero : ∀ p ∈ S, (p : ZMod r) ≠ 0) :
    fiber S (0 : ZMod r) = ∅ := filter_eq_empty_iff.mpr hzero
theorem step_increment_exact (S : Finset ℕ) (hr : 3 ≤ r) (b : ZMod r) (hb : b ≠ 0)
    {M V : ℝ} (hM : 0 < M) (hV : 0 < V) :
    score (survive S b) M (V * retention b) - score S M V =
      ((S.card : ℝ) - ((r : ℝ) - 1) * (fiber S b).card) / ((M * V) * ((r : ℝ) - 2)) := by
  have hR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
  have hr2 : (r : ℝ) - 2 ≠ 0 := by linarith
  have hratio : retention b = ((r : ℝ) - 2) / ((r : ℝ) - 1) := by
    simp [retention, hb]
    field_simp
    ring
  have hcardN : (fiber S b).card + (survive S b).card = S.card :=
    S.card_filter_add_card_filter_not (fun p => (p : ZMod r) = b)
  have hcard : ((survive S b).card : ℝ) = S.card - (fiber S b).card := by
    have : ((fiber S b).card : ℝ) + (survive S b).card = S.card := by exact_mod_cast hcardN
    linarith
  rw [score, score, hcard, hratio]
  field_simp [hM.ne', hV.ne', hr1, hr2]
  ring
theorem sum_step_increment [NeZero r] (S : Finset ℕ) (hr : 3 ≤ r)
    (hzero : ∀ p ∈ S, (p : ZMod r) ≠ 0) {M V : ℝ} (hM : 0 < M) (hV : 0 < V) :
    (∑ b : ZMod r, (score (survive S b) M (V * retention b) - score S M V)) = 0 := by
  classical
  let U := (univ : Finset (ZMod r)).erase 0
  have hcast : (U.card : ℝ) = (r : ℝ) - 1 := by
    simp [U, card_erase_of_mem, ZMod.card, Nat.cast_sub (by omega : 1 ≤ r)]
  have hpart : (∑ b : ZMod r, (fiber S b).card) = S.card := by
    simpa [fiber] using (sum_card_fiberwise_eq_card_filter S (univ : Finset (ZMod r))
      (fun p : ℕ => (p : ZMod r)))
  have hsum : (∑ b ∈ U, ((fiber S b).card : ℝ)) = (S.card : ℝ) := by
    have h := sum_erase_add (univ : Finset (ZMod r)) (fun b => (fiber S b).card) (mem_univ 0)
    rw [fiber_zero S hzero, card_empty, add_zero, hpart] at h
    exact_mod_cast h
  rw [← sum_erase_add (univ : Finset (ZMod r)) _ (mem_univ 0)]
  simp only [survive_zero S hzero, retention_zero, mul_one, sub_self, add_zero]
  change (∑ b ∈ U, (score (survive S b) M (V * retention b) - score S M V)) = 0
  calc
    _ = ∑ b ∈ U, (((S.card : ℝ) - ((r : ℝ) - 1) * (fiber S b).card) /
        ((M * V) * ((r : ℝ) - 2))) :=
      sum_congr rfl fun b hb => step_increment_exact S hr b (mem_erase.mp hb).1 hM hV
    _ = 0 := by
      rw [← sum_div, sum_sub_distrib, ← mul_sum, hsum, sum_const, nsmul_eq_mul, hcast]
      ring
theorem step_increment_le (S : Finset ℕ) (hr : 3 ≤ r)
    (hzero : ∀ p ∈ S, (p : ZMod r) ≠ 0) {M V C : ℝ} (hM : 0 < M) (hV : 0 < V)
    (hS : (S.card : ℝ) ≤ C * M * V)
    (hclass : ∀ b : ZMod r, b ≠ 0 → ((fiber S b).card : ℝ) ≤ C * M * V / ((r : ℝ) - 1))
    (b : ZMod r) :
    |score (survive S b) M (V * retention b) - score S M V| ≤ 3 * C / r := by
  have hR : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 0 < (r : ℝ) - 1 := by linarith
  have h2 : 0 < (r : ℝ) - 2 := by linarith
  have h0 : (0 : ℝ) < r := by linarith
  have hmass := mul_pos hM hV
  have hC : 0 ≤ C := by
    by_contra! h
    have hm := mul_neg_of_neg_of_pos h hmass
    nlinarith only [hm, hS, (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  by_cases hb : b = 0
  · subst b
    simp only [survive_zero S hzero, retention_zero, mul_one, sub_self, abs_zero]
    positivity
  rw [step_increment_exact S hr b hb hM hV, abs_div, abs_of_pos (mul_pos hmass h2)]
  have hbin := (le_div_iff₀ h1).mp (hclass b hb)
  have hnum : |(S.card : ℝ) - ((r : ℝ) - 1) * (fiber S b).card| ≤ C * (M * V) := by
    apply abs_le.mpr
    constructor
    · nlinarith only [hbin, (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
    · nlinarith only [hS, mul_nonneg h1.le (Nat.cast_nonneg (fiber S b).card)]
  calc
    _ ≤ (C * (M * V)) / ((M * V) * ((r : ℝ) - 2)) :=
      div_le_div_of_nonneg_right hnum (mul_pos hmass h2).le
    _ = C / ((r : ℝ) - 2) := by field_simp [hmass.ne']
    _ ≤ 3 * C / r := by
      apply (div_le_div_iff₀ h2 h0).mpr
      nlinarith only [mul_nonneg hC (sub_nonneg.mpr hR)]
end SieveStep
end
section
open Finset
namespace OAI.Problem337.SelbergOptimal
private theorem sum_divisors_as_prime_subsets (s : BoundingSieve) (f : ℕ → ℝ) :
    (∑ d ∈ s.prodPrimes.divisors, f d) =
      ∑ t ∈ s.prodPrimes.primeFactors.powerset, f (∏ p ∈ t, p) := by
  classical
  rw [← Nat.divisors_filter_squarefree_of_squarefree s.prodPrimes_squarefree,
    Nat.sum_divisors_filter_squarefree s.prodPrimes_ne_zero, Nat.factors_eq]
  exact sum_congr rfl fun t _ => by rw [t.prod_val]; rfl
theorem half_eulerProduct_le_normalizer (s : BoundingSieve) {R : ℕ} (hR : 1 ≤ R)
    (hmean : (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log (p : ℝ)) ≤
      Real.log (R : ℝ) / 2) :
    (1 / 2 : ℝ) * (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) ≤
      normalizer s R := by
  classical
  let primes := s.prodPrimes.primeFactors
  have hprime {p} (hp : p ∈ primes) : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hdiv {p} (hp : p ∈ primes) : p ∣ s.prodPrimes := Nat.dvd_of_mem_primeFactors hp
  have hfactor {p} (hp : p ∈ primes) :
      1 + s.selbergTerms p = (1 - s.nu p)⁻¹ ∧
      s.selbergTerms p / (1 + s.selbergTerms p) = s.nu p := by
    have hgap : 1 - s.nu p ≠ 0 := (sub_pos.mpr (s.nu_lt_one_of_prime p (hprime hp) (hdiv hp))).ne'
    have hterm : s.selbergTerms p = s.nu p * (1 - s.nu p)⁻¹ := by
      simpa only [(hprime hp).primeFactors, prod_singleton] using s.selbergTerms_apply p
    have hone : 1 + s.selbergTerms p = (1 - s.nu p)⁻¹ := by
      rw [hterm]; field_simp; ring
    refine ⟨hone, ?_⟩
    rw [hone, hterm, div_inv_eq_mul]
    field_simp
  let mass := ∏ p ∈ primes, (1 + s.selbergTerms p)
  have heuler : mass = ∏ p ∈ primes, (1 - s.nu p)⁻¹ :=
    prod_congr rfl fun p hp => (hfactor hp).1
  have hweight {t : Finset ℕ} (ht : t ∈ primes.powerset) :
      s.selbergTerms (∏ p ∈ t, p) = ∏ p ∈ t, s.selbergTerms p :=
    s.selbergTerms_isMultiplicative.map_prod_of_subset_primeFactors _ t (mem_powerset.mp ht)
  have hfull : (∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d) = mass := by
    rw [sum_divisors_as_prime_subsets]
    exact (sum_congr rfl (fun t ht => hweight ht)).trans (prod_one_add primes).symm
  have hmass : 0 ≤ mass := by
    rw [← hfull]
    exact sum_nonneg fun d hd => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
  have hmoment : (∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d * Real.log (d : ℝ)) =
      mass * ∑ p ∈ primes, s.nu p * Real.log (p : ℝ) := by
    rw [sum_divisors_as_prime_subsets]
    calc
      _ = ∑ t ∈ primes.powerset,
            (∏ p ∈ t, s.selbergTerms p) * (∑ p ∈ t, Real.log (p : ℝ)) := by
        apply sum_congr rfl
        intro t ht
        rw [hweight ht, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (hprime (mem_powerset.mp ht hp)).ne_zero
      _ = mass * ∑ p ∈ primes, s.selbergTerms p / (1 + s.selbergTerms p) *
            Real.log (p : ℝ) :=
        CentralSelberg.powerset_moment primes s.selbergTerms (fun p => Real.log (p : ℝ))
          (fun p hp => (s.selbergTerms_pos (hdiv hp)).le)
      _ = _ := congrArg (mass * ·) (sum_congr rfl fun p hp => by rw [(hfactor hp).2])
  change (1 / 2 : ℝ) * (∏ p ∈ primes, (1 - s.nu p)⁻¹) ≤ normalizer s R
  rw [← heuler]
  rcases eq_or_lt_of_le hR with h | h
  · subst R
    have hempty : primes = ∅ := by
      by_contra hn
      have hsum : 0 < ∑ p ∈ primes, s.nu p * Real.log (p : ℝ) := by
        obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hn
        apply sum_pos'
        · intro q hq
          exact mul_nonneg (s.nu_pos_of_dvd_prodPrimes (hdiv hq)).le
            (Real.log_nonneg (by exact_mod_cast (hprime hq).one_le))
        · exact ⟨p, hp, mul_pos (s.nu_pos_of_dvd_prodPrimes (hdiv hp))
            (Real.log_pos (by exact_mod_cast (hprime hp).one_lt))⟩
      have : (∑ p ∈ primes, s.nu p * Real.log (p : ℝ)) ≤ 0 := by simpa using hmean
      exact hsum.not_ge this
    have hP : s.prodPrimes = 1 := by
      calc
        _ = ∏ p ∈ primes, p := (Nat.prod_primeFactors_of_squarefree s.prodPrimes_squarefree).symm
        _ = 1 := by rw [hempty]; rfl
    norm_num [mass, hempty, normalizer, hP, s.selbergTerms_isMultiplicative.map_one]
  · have hlog : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast h)
    have htail : (mass - normalizer s R) * Real.log (R : ℝ) ≤
        ∑ d ∈ s.prodPrimes.divisors, s.selbergTerms d * Real.log (d : ℝ) := by
      rw [← hfull, normalizer, ← sum_sub_distrib, sum_mul]
      apply sum_le_sum
      intro d hd
      have hnonneg := (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
      by_cases hsmall : d ≤ R
      · simp only [ite_eq_left hsmall, sub_self, zero_mul]
        exact mul_nonneg hnonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_mem_divisors hd))
      · simp only [ite_eq_right hsmall, sub_zero]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log
          (by exact_mod_cast (show 0 < R by omega))
          (by exact_mod_cast (Nat.le_of_not_ge hsmall))) hnonneg
    rw [hmoment] at htail
    have hmarkov := htail.trans (mul_le_mul_of_nonneg_left hmean hmass)
    apply le_of_mul_le_mul_right (a := Real.log (R : ℝ)) _ hlog
    linarith only [hmarkov]
end OAI.Problem337.SelbergOptimal
end
section
namespace SieveProgressionRemainder
open Finset
open OAI.Problem337.PrimePairSieve
open scoped BigOperators
noncomputable section
def hitProduct (P : ℕ) (bad : (p : ℕ) → Finset (ZMod p)) (start step k : ℕ) : ℕ := by
  classical
  exact ∏ p ∈ P.primeFactors.filter (fun p => ((start + step * k : ℕ) : ZMod p) ∈ bad p), p
theorem dvd_hitProduct_iff {P d : ℕ} (hP : Squarefree P) (hdP : d ∣ P)
    (bad : (p : ℕ) → Finset (ZMod p)) (start step k : ℕ) :
    d ∣ hitProduct P bad start step k ↔
      ∀ p ∈ d.primeFactors, ((start + step * k : ℕ) : ZMod p) ∈ bad p := by
  classical
  let S := P.primeFactors.filter (fun p => ((start + step * k : ℕ) : ZMod p) ∈ bad p)
  have hpr : ∀ p ∈ S, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hzero : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (hpr p hp).ne_zero)
  change d ∣ ∏ p ∈ S, p ↔ _
  constructor
  · intro h p hp
    have hs := Nat.primeFactors_mono h hzero hp
    rw [Nat.primeFactors_prod hpr] at hs
    exact (mem_filter.mp hs).2
  · intro h
    have hsub : d.primeFactors ⊆ S := fun p hp =>
      mem_filter.mpr ⟨Nat.primeFactors_mono hdP hP.ne_zero hp, h p hp⟩
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd hdP)]
    exact prod_dvd_prod_of_subset d.primeFactors S (fun p : ℕ => p) hsub
theorem coprime_hitProduct_iff {P : ℕ} (hP : Squarefree P)
    (bad : (p : ℕ) → Finset (ZMod p)) (start step k : ℕ) :
    P.Coprime (hitProduct P bad start step k) ↔
      ∀ p ∈ P.primeFactors, ((start + step * k : ℕ) : ZMod p) ∉ bad p := by
  classical
  constructor
  · intro hc p hp hit
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hd : p ∣ hitProduct P bad start step k :=
      (dvd_hitProduct_iff hP hdvd bad start step k).2 (by simpa [hprime.primeFactors] using hit)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hprime, hdvd, hd⟩) hc
  · intro h
    have hempty : P.primeFactors.filter (fun p => ((start + step * k : ℕ) : ZMod p) ∈ bad p) = ∅ :=
      filter_eq_empty_iff.mpr h
    rw [hitProduct, hempty, prod_empty]
    exact Nat.coprime_one_right _
private def crt {d : ℕ} (hd : Squarefree d) :
    ZMod d ≃+* ((p : d.primeFactors) → ZMod (p : ℕ)) := by
  have hprod : (∏ p : d.primeFactors, (p : ℕ)) = d :=
    (prod_coe_sort d.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree hd)
  refine (ZMod.ringEquivCongr hprod.symm).trans (ZMod.prodEquivPi (fun p : d.primeFactors => (p : ℕ)) ?_)
  intro p q hpq
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
    (Nat.prime_of_mem_primeFactors q.property)).mpr (fun h => hpq (Subtype.ext h))
theorem affine_count_discrepancy {d : ℕ} (hd : Squarefree d)
    (bad : (p : ℕ) → Finset (ZMod p)) (start step N : ℕ) (hstep : step.Coprime d) :
    |(((range N).filter (fun k => ∀ p ∈ d.primeFactors,
          ((start + step * k : ℕ) : ZMod p) ∈ bad p)).card : ℝ) -
      (N : ℝ) * (∏ p ∈ d.primeFactors, (bad p).card : ℕ) / d| ≤
      (∏ p ∈ d.primeFactors, (bad p).card : ℕ) := by
  classical
  let : NeZero d := ⟨hd.ne_zero⟩
  let e := ((((ZMod.unitOfCoprime step hstep).mulLeft).trans
    (Equiv.addLeft (start : ZMod d))).trans (crt hd).toEquiv)
  let T := Fintype.piFinset (fun p : d.primeFactors => bad (p : ℕ))
  let S := T.map e.symm.toEmbedding
  have hnat (k : ℕ) (p : d.primeFactors) :
      e (k : ZMod d) p = ((start + step * k : ℕ) : ZMod (p : ℕ)) := by
    change (crt hd) ((start : ZMod d) + (step : ZMod d) * (k : ZMod d)) p = _
    rw [← Nat.cast_mul, ← Nat.cast_add, map_natCast]
    rfl
  have hset : (range N).filter (fun k : ℕ => (k : ZMod d) ∈ S) =
      (range N).filter (fun k => ∀ p ∈ d.primeFactors, ((start + step * k : ℕ) : ZMod p) ∈ bad p) := by
    apply filter_congr
    intro k _
    simp only [S, mem_map_equiv, Equiv.symm_symm, T, Fintype.mem_piFinset, hnat, Subtype.forall]
  have hcard : S.card = ∏ p ∈ d.primeFactors, (bad p).card := by
    rw [show S.card = T.card from card_map _, Fintype.card_piFinset]
    exact prod_coe_sort d.primeFactors (fun p => (bad p).card)
  have h := OAI.Problem337.abs_card_range_zmod_mem_sub N S
  rwa [hset, hcard] at h
theorem imageSieve_rem_le {P d : ℕ} (hP : Squarefree P) (hdP : d ∣ P)
    (bad : (p : ℕ) → Finset (ZMod p)) (start step N : ℕ) (hstep : step.Coprime P)
    (ν : ArithmeticFunction ℝ) (hmul : ν.IsMultiplicative)
    (hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1)
    (hlocal : ∀ p ∈ P.primeFactors, ν p = ((bad p).card : ℝ) / p)
    (htwo : ∀ p ∈ P.primeFactors, (bad p).card ≤ 2) :
    |(imageSieve (range N) (hitProduct P bad start step) P hP ν hmul hpos hlt).rem d| ≤
      (2 : ℝ) ^ d.primeFactors.card := by
  classical
  have hd := hP.squarefree_of_dvd hdP
  have hsub := Nat.primeFactors_mono hdP hP.ne_zero
  have hcount := affine_count_discrepancy hd bad start step N (Nat.Coprime.of_dvd_right hdP hstep)
  have hset : (range N).filter (fun k => d ∣ hitProduct P bad start step k) =
      (range N).filter (fun k => ∀ p ∈ d.primeFactors, ((start + step * k : ℕ) : ZMod p) ∈ bad p) :=
    filter_congr (fun k _ => dvd_hitProduct_iff hP hdP bad start step k)
  have hprod : (∏ p ∈ d.primeFactors, (p : ℝ)) = d := by
    simpa only [Nat.cast_prod] using
      congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hd)
  have hnu : ν d = (↑(∏ p ∈ d.primeFactors, (bad p).card) : ℝ) / d := by
    have hfac : (∏ p ∈ d.primeFactors, ν p) = ν d := by
      rw [← hmul.map_prod_of_subset_primeFactors d d.primeFactors subset_rfl,
        Nat.prod_primeFactors_of_squarefree hd]
    rw [← hfac, Nat.cast_prod, ← hprod, ← Finset.prod_div_distrib]
    exact prod_congr rfl (fun p hp => hlocal p (hsub hp))
  have htwo' : (∏ p ∈ d.primeFactors, (bad p).card) ≤ 2 ^ d.primeFactors.card := by
    calc
      _ ≤ ∏ _p ∈ d.primeFactors, 2 := prod_le_prod (fun p hp => htwo p (hsub hp))
      _ = _ := by simp
  rw [imageSieve_rem, hset, card_range, hnu, div_mul_eq_mul_div, mul_comm _ (N : ℝ)]
  exact hcount.trans (by exact_mod_cast htwo')
theorem imageSieve_lcm_rem_le {P : ℕ} (hP : Squarefree P)
    (bad : (p : ℕ) → Finset (ZMod p)) (start step N : ℕ) (hstep : step.Coprime P)
    (ν : ArithmeticFunction ℝ) (hmul : ν.IsMultiplicative)
    (hpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1)
    (hlocal : ∀ p ∈ P.primeFactors, ν p = ((bad p).card : ℝ) / p)
    (htwo : ∀ p ∈ P.primeFactors, (bad p).card ≤ 2)
    (a : ℕ) (ha : a ∈ P.divisors) (b : ℕ) (hb : b ∈ P.divisors) :
    |(imageSieve (range N) (hitProduct P bad start step) P hP ν hmul hpos hlt).rem (Nat.lcm a b)| ≤
      (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
  have hbound := imageSieve_rem_le hP (Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha)
    (Nat.dvd_of_mem_divisors hb)) bad start step N hstep ν hmul hpos hlt hlocal htwo
  apply hbound.trans
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have ha0 := (Nat.pos_of_mem_divisors ha).ne'
  have hb0 := (Nat.pos_of_mem_divisors hb).ne'
  have hsub := Nat.primeFactors_mono (Nat.lcm_dvd_mul a b) (Nat.mul_ne_zero ha0 hb0)
  rw [Nat.primeFactors_mul ha0 hb0] at hsub
  exact (card_le_card hsub).trans (card_union_le _ _)
end
end SieveProgressionRemainder
end
section

/- Upper sieve for the surviving residue classes. -/
namespace GoldbachHistorySieve
open Finset
open OAI.Problem337.SelbergOptimal (normalizer normalizer_pos siftedSum_le_log_error)
theorem log_budget_of_two_classes (s : BoundingSieve) {z R : ℕ}
    (hz : 1 ≤ z) (hlevel : z ^ 8 ≤ R)
    (hpr : s.prodPrimes.primeFactors ⊆ z.primesLE)
    (htwo : ∀ p ∈ s.prodPrimes.primeFactors, s.nu p ≤ 2 / (p : ℝ)) :
    (∑ p ∈ s.prodPrimes.primeFactors, s.nu p * Real.log p) ≤ Real.log R / 2 := by
  have hscale := Real.log_le_log (show (0 : ℝ) < (z : ℝ) ^ 8 by
    exact pow_pos (by exact_mod_cast (show 0 < z by omega)) _)
    (by exact_mod_cast hlevel : (z : ℝ) ^ 8 ≤ R)
  rw [Real.log_pow] at hscale
  norm_num at hscale
  calc
    _ ≤ ∑ p ∈ s.prodPrimes.primeFactors, 2 * (Real.log p / (p : ℝ)) := by
      apply sum_le_sum
      intro p hp
      have hn := Real.log_natCast_nonneg p
      exact (mul_le_mul_of_nonneg_right (htwo p hp) hn).trans_eq (by ring)
    _ ≤ ∑ p ∈ z.primesLE, 2 * (Real.log p / (p : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hpr (fun p _ _ =>
        mul_nonneg (by norm_num) (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)))
    _ = 2 * ∑ p ∈ z.primesLE, Real.log p / (p : ℝ) := (mul_sum ..).symm
    _ ≤ _ := by linarith only [CentralSelberg.weighted_harmonic z hz, hscale]
theorem survival_product (primes exposed : Finset ℕ) (hsub : exposed ⊆ primes)
    (hprime : ∀ p ∈ primes, Nat.Prime p) :
    (∏ p ∈ primes, (1 - (if p ∈ exposed then 2 else 1 : ℝ) / p)) =
      (∏ p ∈ primes, (1 - (p : ℝ)⁻¹)) * ∏ p ∈ exposed, (1 - ((p : ℝ) - 1)⁻¹) := by
  classical
  have hloc (p : ℕ) (hp : p ∈ primes) :
      (1 - (if p ∈ exposed then 2 else 1 : ℝ) / p) =
        (1 - (p : ℝ)⁻¹) * (if p ∈ exposed then 1 - ((p : ℝ) - 1)⁻¹ else 1) := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
    by_cases h : p ∈ exposed
    · rw [ite_eq_left h, ite_eq_left h]
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < p), ne_of_gt (by linarith : (0 : ℝ) < p - 1)]
      ring
    · simp [h, one_div]
  rw [prod_congr rfl hloc, Finset.prod_mul_distrib, ← Finset.prod_filter]
  have hf : primes.filter (fun p => p ∈ exposed) = exposed := by
    ext p
    exact mem_filter.trans ⟨And.right, fun hp => ⟨hsub hp, hp⟩⟩
  rw [hf]
theorem product_omitting_progression {z d : ℕ} (hd : 0 < d)
    (hsmall : d.primeFactors ⊆ z.primesLE) :
    (∏ p ∈ z.primesLE \ d.primeFactors, (1 - (p : ℝ)⁻¹)) =
      ((d : ℝ) / d.totient) * ∏ p ∈ z.primesLE, (1 - (p : ℝ)⁻¹) := by
  have hphi : (d.totient : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := congrArg (fun t : ℚ => (t : ℝ)) (Nat.totient_eq_mul_prod_factors d)
    push_cast at hq
    exact hq
  have hpos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  let U := ∏ p ∈ z.primesLE \ d.primeFactors, (1 - (p : ℝ)⁻¹)
  let D := ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)
  have hc : (d : ℝ) / d.totient * D = 1 := by
    rw [div_mul_eq_mul_div, ← hphi, div_self hpos.ne']
  calc
    U = U * ((d : ℝ) / d.totient * D) := by rw [hc, mul_one]
    _ = ((d : ℝ) / d.totient) * (U * D) := by ring
    _ = _ := congrArg (((d : ℝ) / d.totient) * ·) (Finset.prod_sdiff hsmall)
theorem sifted_le_twice_survival (s : BoundingSieve) {R : ℕ} (hR : 1 ≤ R)
    (hT : 0 ≤ s.totalMass)
    (hhalf : (1 / 2 : ℝ) * (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) ≤ normalizer s R)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤ (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card) :
    s.siftedSum ≤ 2 * s.totalMass * (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) +
      (R : ℝ) ^ 2 * (1 + Real.log R) ^ 4 := by
  have hprod : 0 < ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p) := by
    apply Finset.prod_pos
    intro p hp
    exact sub_pos.mpr (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))
  rw [Finset.prod_inv_distrib] at hhalf
  have key := mul_le_mul_of_nonneg_right hhalf hprod.le
  rw [mul_assoc, inv_mul_cancel₀ hprod.ne', mul_one] at key
  apply (siftedSum_le_log_error s hR hrem).trans
  refine add_le_add ?_ le_rfl
  apply (div_le_iff₀ (normalizer_pos s hR)).mpr
  calc
    _ ≤ s.totalMass * (2 * (normalizer s R * ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p))) :=
      le_mul_of_one_le_right hT (by linarith only [key])
    _ = _ := by ring
theorem progression_two_class_upper {P z R : ℕ} (hP : Squarefree P)
    (hz : 1 ≤ z) (hlevel : z ^ 8 ≤ R) (hpr : P.primeFactors ⊆ z.primesLE)
    (bad : (p : ℕ) → Finset (ZMod p)) (start step N : ℕ) (hstep : step.Coprime P)
    (hclasses : ∀ p ∈ P.primeFactors,
      0 < (bad p).card ∧ (bad p).card ≤ 2 ∧ (bad p).card < p) :
    ((Finset.range N).filter (fun k => ∀ p ∈ P.primeFactors,
      ((start + step * k : ℕ) : ZMod p) ∉ bad p)).card ≤
      2 * (N : ℝ) * (∏ p ∈ P.primeFactors, (1 - ((bad p).card : ℝ) / p)) +
      (R : ℝ) ^ 2 * (1 + Real.log R) ^ 4 := by
  classical
  let ν := ArithmeticFunction.prodPrimeFactors (fun p => ((bad p).card : ℝ) / p)
  have hloc (p : ℕ) (hp : p ∈ P.primeFactors) : ν p = ((bad p).card : ℝ) / p := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    simp [ν, ArithmeticFunction.prodPrimeFactors_apply hprime.ne_zero, hprime.primeFactors]
  have hmul : ν.IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  have hpos (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : 0 < ν p := by
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, hP.ne_zero⟩
    rw [hloc p hmem]
    exact div_pos (by exact_mod_cast (hclasses p hmem).1) (by exact_mod_cast hp.pos)
  have hlt (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : ν p < 1 := by
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, hP.ne_zero⟩
    rw [hloc p hmem]
    exact (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast (hclasses p hmem).2.2)
  let f := SieveProgressionRemainder.hitProduct P bad start step
  let s := OAI.Problem337.PrimePairSieve.imageSieve (range N) f P hP ν hmul hpos hlt
  have hR : 1 ≤ R := (Nat.one_le_pow 8 z hz).trans hlevel
  have hmom := log_budget_of_two_classes s hz hlevel hpr (by
    intro p hp
    change ν p ≤ 2 / (p : ℝ)
    rw [hloc p hp]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hclasses p hp).2.1) (Nat.cast_nonneg _))
  have hcut := OAI.Problem337.SelbergOptimal.half_eulerProduct_le_normalizer s hR hmom
  have hbound := sifted_le_twice_survival s hR (Nat.cast_nonneg _) hcut
    (SieveProgressionRemainder.imageSieve_lcm_rem_le hP bad start step N hstep ν hmul
      hpos hlt hloc (fun p hp => (hclasses p hp).2.1))
  have heq : (range N).filter (fun k => P.Coprime (f k)) =
      (range N).filter (fun k => ∀ p ∈ P.primeFactors,
        ((start + step * k : ℕ) : ZMod p) ∉ bad p) :=
    filter_congr (fun k _ => SieveProgressionRemainder.coprime_hitProduct_iff hP bad start step k)
  have hprod : (∏ p ∈ P.primeFactors, (1 - ν p)) =
      ∏ p ∈ P.primeFactors, (1 - ((bad p).card : ℝ) / p) :=
    prod_congr rfl (fun p hp => by rw [hloc p hp])
  change s.siftedSum ≤ 2 * ((range N).card : ℝ) * (∏ p ∈ P.primeFactors, (1 - ν p)) + _ at hbound
  simpa only [s, OAI.Problem337.PrimePairSieve.imageSieve_siftedSum, heq, card_range, hprod]
    using hbound
private theorem prime_product_le_inv_log {z : ℕ} (hz : 1 ≤ z) :
    (∏ p ∈ z.primesLE, (1 - (p : ℝ)⁻¹)) ≤ 1 / Real.log ((z : ℝ) + 1) := by
  have hpos : 0 < ∏ p ∈ z.primesLE, (1 - (p : ℝ)⁻¹) := by
    apply prod_pos
    intro p hp
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt))
  have he := CentralSelberg.harmonic_product z
  rw [Finset.prod_inv_distrib] at he
  apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < z+1 by omega)))).mpr
  simpa only [mul_inv_cancel₀ hpos.ne'] using mul_le_mul_of_nonneg_left he hpos.le
theorem prime_survivors_upper {z R : ℕ} (hz : 1 ≤ z) (hlevel : z ^ 8 ≤ R)
    (start step N : ℕ) (hstart : z < start) (hstep : 0 < step)
    (hsmall : step.primeFactors ⊆ z.primesLE)
    (exposed : Finset ℕ) (hexposed : exposed ⊆ z.primesLE \ step.primeFactors)
    (hodd : ∀ p ∈ exposed, 2 < p) (digit : (p : ℕ) → ZMod p)
    (hnz : ∀ p ∈ exposed, digit p ≠ 0) :
    ((range N).filter (fun k => (start + step*k).Prime ∧
        ∀ p ∈ exposed, ((start + step*k : ℕ) : ZMod p) ≠ digit p)).card ≤
      2 * (N : ℝ) * (((step : ℝ) / step.totient) / Real.log ((z : ℝ) + 1)) *
        (∏ p ∈ exposed, (1 - ((p : ℝ) - 1)⁻¹)) + (R : ℝ)^2 * (1 + Real.log R)^4 := by
  classical
  let primes := z.primesLE \ step.primeFactors
  let P := ∏ p ∈ primes, p
  have hprime (p : ℕ) (hp : p ∈ primes) : Nat.Prime p :=
    Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hfac : P.primeFactors = primes := Nat.primeFactors_prod hprime
  have hP : Squarefree P := by simpa only [hfac] using Nat.squarefree_prod_primeFactors P
  have hcop : step.Coprime P := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply ((hprime p hp).coprime_iff_not_dvd.mpr _).symm
    intro hdiv
    exact (mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr ⟨hprime p hp, hdiv, hstep.ne'⟩)
  let bad (p : ℕ) : Finset (ZMod p) := if p ∈ exposed then {0, digit p} else {0}
  have hcard (p : ℕ) : (bad p).card = if p ∈ exposed then 2 else 1 := by
    by_cases hp : p ∈ exposed
    · simp [bad, hp, (hnz p hp).symm]
    · simp [bad, hp]
  have hclasses (p : ℕ) (hp : p ∈ P.primeFactors) :
      0 < (bad p).card ∧ (bad p).card ≤ 2 ∧ (bad p).card < p := by
    rw [hfac] at hp
    by_cases he : p ∈ exposed
    · simp [hcard, he, hodd p he]
    · simp [hcard, he, (hprime p hp).one_lt]
  have hsub : (range N).filter (fun k => (start + step*k).Prime ∧
        ∀ p ∈ exposed, ((start + step*k : ℕ) : ZMod p) ≠ digit p) ⊆
      (range N).filter (fun k => ∀ p ∈ P.primeFactors,
        ((start + step*k : ℕ) : ZMod p) ∉ bad p) := by
    intro k hk
    obtain ⟨hkN, hx, hdig⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hkN, ?_⟩
    intro p hp
    rw [hfac] at hp
    have hnot : ((start + step*k : ℕ) : ZMod p) ≠ 0 := by
      intro he
      have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp he
      have hpy := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).1
      rcases (Nat.dvd_prime hx).mp hdiv with h | h
      · exact (hprime p hp).ne_one h
      · omega
    by_cases he : p ∈ exposed
    · simp only [bad, ite_eq_left he, mem_insert, mem_singleton]
      exact fun h => h.elim hnot (hdig p he)
    · simpa only [bad, ite_eq_right he, mem_singleton] using hnot
  have hb := progression_two_class_upper hP hz hlevel (by rw [hfac]; exact sdiff_subset)
    bad start step N hcop hclasses
  rw [hfac] at hb
  have hf : (∏ p ∈ primes, (1 - ((bad p).card : ℝ) / p)) =
      (∏ p ∈ primes, (1 - (p : ℝ)⁻¹)) * (∏ p ∈ exposed, (1 - ((p : ℝ)-1)⁻¹)) := by
    rw [← survival_product primes exposed hexposed hprime]
    apply prod_congr rfl
    intro p _
    by_cases hp : p ∈ exposed <;> simp [hcard, hp]
  have hv : 0 ≤ ∏ p ∈ exposed, (1 - ((p : ℝ) - 1)⁻¹) := by
    apply prod_nonneg
    intro p hp
    have hp2 : (2 : ℝ) < p := by exact_mod_cast hodd p hp
    exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))).le
  have hm := mul_le_mul_of_nonneg_left (prime_product_le_inv_log hz)
    (div_nonneg (Nat.cast_nonneg step) (Nat.cast_nonneg step.totient))
  have hmain := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hv)
    (show 0 ≤ 2 * (N : ℝ) by positivity)
  rw [hf, product_omitting_progression hstep hsmall] at hb
  have hcount := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
  rw [hfac] at hcount
  apply hcount.trans (hb.trans ?_)
  refine add_le_add ?_ le_rfl
  exact hmain.trans_eq (by ring)
end GoldbachHistorySieve
end
section
open Finset
namespace GoldbachSieveClassBounds
noncomputable def classSurvivors (l b d a : ℕ) (exposed : Finset ℕ)
    (digit : (p : ℕ) → ZMod p) : Finset ℕ := by
  classical
  exact (Ico l b).filter (fun x ↦ x ≡ a [MOD d] ∧ x.Prime ∧
    ∀ p ∈ exposed, (x : ZMod p) ≠ digit p)
noncomputable def survival (exposed : Finset ℕ) : ℝ :=
  ∏ p ∈ exposed, (1 - ((p : ℝ) - 1)⁻¹)
noncomputable def sieveError (R : ℕ) : ℝ := (R : ℝ) ^ 2 * (1 + Real.log R) ^ 4
noncomputable def mainMass (Y W z : ℕ) (exposed : Finset ℕ) : ℝ :=
  (Y : ℝ) * survival exposed / ((W.totient : ℝ) * Real.log ((z : ℝ) + 1))
theorem survival_nonneg {exposed : Finset ℕ} (hodd : ∀ p ∈ exposed, 2 < p) :
    0 ≤ survival exposed := by
  apply prod_nonneg
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast hodd p hp
  exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))).le
theorem classSurvivors_progression_cover (l b d a : ℕ) (hd : 0 < d)
    (exposed : Finset ℕ) (digit : (p : ℕ) → ZMod p) :
    ∃ start, l ≤ start ∧ start < l + d ∧
      (classSurvivors l b d a exposed digit).card ≤
      ((range ((b-l)/d + 1)).filter (fun k ↦ (start + d*k).Prime ∧
        ∀ p ∈ exposed, ((start + d*k : ℕ) : ZMod p) ≠ digit p)).card := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  let offset := ((a : ZMod d) - (l : ZMod d)).val
  refine ⟨l + offset, Nat.le_add_right _ _, Nat.add_lt_add_left (ZMod.val_lt _) l, ?_⟩
  have hback (x : ℕ) (hx : x ∈ classSurvivors l b d a exposed digit) :
      l + offset + d * ((x-l)/d) = x := by
    obtain ⟨hxJ, ha, _, _⟩ := mem_filter.mp hx
    have hxl := (mem_Ico.mp hxJ).1
    have hcast := (ZMod.natCast_eq_natCast_iff x a d).mpr ha
    have hoff : offset = (x-l) % d := by
      dsimp only [offset]
      rw [← hcast, ← Nat.cast_sub hxl, ZMod.val_natCast]
    rw [hoff, Nat.add_assoc, Nat.mod_add_div]
    omega
  apply card_le_card_of_injOn (fun x ↦ (x-l)/d)
  · intro x hx
    obtain ⟨hxJ, _, hp, hh⟩ := mem_filter.mp hx
    have hxd : (x-l)/d ≤ (b-l)/d := Nat.div_le_div_right (Nat.sub_le_sub_right (mem_Ico.mp hxJ).2.le l)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hxd), by rw [hback x hx]; exact ⟨hp, hh⟩⟩
  · intro x hx y hy heq
    exact (hback x hx).symm.trans ((congrArg (fun k ↦ l + offset + d*k) heq).trans (hback y hy))
theorem class_fiber_eq {W r : ℕ} (hWr : W.Coprime r) (l b a u : ℕ)
    (exposed : Finset ℕ) (digit : (p : ℕ) → ZMod p) :
    (classSurvivors l b W a exposed digit).filter (fun x ↦ x ≡ u [MOD r]) =
      classSurvivors l b (W*r) (Nat.chineseRemainder hWr a u) exposed digit := by
  classical
  ext x
  simp only [classSurvivors, mem_filter]
  constructor
  · rintro ⟨⟨hx, hw, hp, hh⟩, hu⟩
    exact ⟨hx, Nat.chineseRemainder_modEq_unique hWr hw hu, hp, hh⟩
  · rintro ⟨hx, hc, hp, hh⟩
    obtain ⟨hw, hu⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hWr).mpr hc
    exact ⟨⟨hx, hw.trans (Nat.chineseRemainder hWr a u).property.1, hp, hh⟩,
      hu.trans (Nat.chineseRemainder hWr a u).property.2⟩
theorem interval_class_upper {l b d a z R : ℕ} (hz : 1 ≤ z) (hlevel : z ^ 8 ≤ R)
    (hl : z < l) (hd : 0 < d) (hsmall : d.primeFactors ⊆ z.primesLE)
    (exposed : Finset ℕ) (hexposed : exposed ⊆ z.primesLE \ d.primeFactors)
    (hodd : ∀ p ∈ exposed, 2 < p) (digit : (p : ℕ) → ZMod p)
    (hnz : ∀ p ∈ exposed, digit p ≠ 0) :
    ((classSurvivors l b d a exposed digit).card : ℝ) ≤
      2 * (((b-l : ℕ) : ℝ) + d) * survival exposed /
        ((d.totient : ℝ) * Real.log ((z : ℝ) + 1)) + sieveError R := by
  obtain ⟨start, hstart, _, hcover⟩ := classSurvivors_progression_cover l b d a hd exposed digit
  have hc := (Nat.cast_le (α := ℝ)).mpr hcover
  have h := hc.trans (GoldbachHistorySieve.prime_survivors_upper hz hlevel start d
    ((b-l)/d+1) (hl.trans_le hstart) hd hsmall exposed hexposed hodd digit hnz)
  let K : ℝ := 2 * survival exposed / ((d.totient : ℝ) * Real.log ((z : ℝ) + 1))
  have hlog : 0 < Real.log ((z : ℝ) + 1) := Real.log_pos (by exact_mod_cast (show 1 < z+1 by omega))
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) (survival_nonneg hodd))
    (mul_nonneg (Nat.cast_nonneg _) hlog.le)
  have hN : ((((b-l)/d+1 : ℕ) : ℝ) * d) ≤ ((b-l : ℕ) : ℝ) + d := by
    exact_mod_cast (show ((b-l)/d+1)*d ≤ b-l+d by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  apply h.trans
  calc
    _ = ((((b-l)/d+1 : ℕ) : ℝ) * d) * K + sieveError R := by
      simp only [K, sieveError, survival, div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ (((b-l : ℕ) : ℝ) + d) * K + sieveError R := by
      exact add_le_add (mul_le_mul_of_nonneg_right hN hK) le_rfl
    _ = _ := by dsimp only [K]; ring
theorem interval_class_le_four_main_add {l b d a z R : ℕ}
    (hz : 1 ≤ z) (hlevel : z ^ 8 ≤ R) (hl : z < l) (hd : 0 < d)
    (hsmall : d.primeFactors ⊆ z.primesLE) (exposed : Finset ℕ)
    (hexposed : exposed ⊆ z.primesLE \ d.primeFactors) (hodd : ∀ p ∈ exposed, 2 < p)
    (digit : (p : ℕ) → ZMod p) (hnz : ∀ p ∈ exposed, digit p ≠ 0) (hwidth : d ≤ b-l) :
    ((classSurvivors l b d a exposed digit).card : ℝ) ≤
      4 * mainMass (b-l) d z exposed + sieveError R := by
  apply (interval_class_upper hz hlevel hl hd hsmall exposed hexposed hodd digit hnz).trans
  apply add_le_add_left
  have hw : (d : ℝ) ≤ ((b-l : ℕ) : ℝ) := by exact_mod_cast hwidth
  have hlog : 0 < Real.log ((z : ℝ) + 1) := Real.log_pos (by exact_mod_cast (show 1 < z+1 by omega))
  calc
    _ ≤ (4 * ((b-l : ℕ) : ℝ)) * survival exposed / ((d.totient : ℝ) * Real.log ((z : ℝ)+1)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (survival_nonneg hodd))
        (mul_nonneg (Nat.cast_nonneg _) hlog.le)
    _ = _ := by dsimp [mainMass]; ring
theorem class_and_fiber_le {l b W a u z R r : ℕ} (hz : 1 ≤ z) (hlevel : z ^ 8 ≤ R)
    (hl : z < l) (hW : 0 < W) (hsmall : W.primeFactors ⊆ z.primesLE)
    (hr : r.Prime) (hrz : r ≤ z) (hWr : W.Coprime r)
    (exposed : Finset ℕ) (hexposed : exposed ⊆ z.primesLE \ W.primeFactors)
    (hfresh : r ∉ exposed) (hodd : ∀ p ∈ exposed, 2 < p)
    (digit : (p : ℕ) → ZMod p) (hnz : ∀ p ∈ exposed, digit p ≠ 0)
    (hwidth : W*z ≤ b-l) (hbudget : (z : ℝ) * sieveError R ≤ mainMass (b-l) W z exposed) :
    ((classSurvivors l b W a exposed digit).card : ℝ) ≤ 5 * mainMass (b-l) W z exposed ∧
    (((classSurvivors l b W a exposed digit).filter (fun x ↦ x ≡ u [MOD r])).card : ℝ) ≤
      (5 * mainMass (b-l) W z exposed) / ((r : ℝ)-1) := by
  have hWwidth : W ≤ b-l := (Nat.le_mul_of_pos_right W (by omega : 0 < z)).trans hwidth
  have hrwidth : W*r ≤ b-l := (Nat.mul_le_mul_left W hrz).trans hwidth
  have herr : 0 ≤ sieveError R := by unfold sieveError; positivity
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hbaseE := (le_mul_of_one_le_left herr hz').trans hbudget
  constructor
  · have hbase := interval_class_le_four_main_add (a := a) hz hlevel hl hW hsmall
      exposed hexposed hodd digit hnz hWwidth
    linarith only [hbase, hbaseE]
  · rw [class_fiber_eq hWr]
    have hfactors : (W*r).primeFactors = W.primeFactors ∪ {r} := by
      rw [Nat.primeFactors_mul hW.ne' hr.ne_zero, hr.primeFactors]
    have hsmall' : (W*r).primeFactors ⊆ z.primesLE := by
      rw [hfactors]
      intro p hp
      rcases mem_union.mp hp with h | h
      · exact hsmall h
      · obtain rfl := mem_singleton.mp h
        exact Nat.mem_primesLE.mpr ⟨hrz, hr⟩
    have hexposed' : exposed ⊆ z.primesLE \ (W*r).primeFactors := by
      intro p hp
      obtain ⟨hle, hnot⟩ := mem_sdiff.mp (hexposed hp)
      refine mem_sdiff.mpr ⟨hle, ?_⟩
      rw [hfactors, mem_union, mem_singleton]
      exact fun h ↦ h.elim hnot (fun heq ↦ hfresh (heq ▸ hp))
    have hf := interval_class_le_four_main_add (a := (Nat.chineseRemainder hWr a u).val)
      hz hlevel hl (Nat.mul_pos hW hr.pos) hsmall' exposed hexposed' hodd digit hnz hrwidth
    have hρ : 0 < (r : ℝ)-1 := sub_pos.mpr (by exact_mod_cast hr.one_lt)
    have hmain : mainMass (b-l) (W*r) z exposed * ((r : ℝ)-1) = mainMass (b-l) W z exposed := by
      unfold mainMass
      rw [Nat.totient_mul hWr, Nat.totient_prime hr, Nat.cast_mul, Nat.cast_sub hr.one_le, Nat.cast_one]
      have hφ : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
      have hlog : 0 < Real.log ((z : ℝ) + 1) := Real.log_pos (by exact_mod_cast (show 1 < z+1 by omega))
      field_simp [hρ.ne', hφ.ne', hlog.ne']
    have hrez : (r : ℝ)-1 ≤ z := by
      have h : (r : ℝ) ≤ z := by exact_mod_cast hrz
      linarith
    have hfE : sieveError R * ((r : ℝ)-1) ≤ mainMass (b-l) W z exposed := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hrez herr).trans hbudget
    apply (le_div_iff₀ hρ).mpr
    have hb := mul_le_mul_of_nonneg_right hf hρ.le
    rw [add_mul, mul_assoc, hmain] at hb
    linarith only [hb, hfE]
end GoldbachSieveClassBounds
end
section
open Finset
namespace SieveHistoryBudgets
private theorem full_survival (n : ℕ) :
    (∏ p ∈ Icc 3 (n + 2), (1 - ((p : ℝ) - 1)⁻¹)) = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hinterval : Icc 3 (n + 1 + 2) = insert (n + 3) (Icc 3 (n + 2)) := by
      ext p
      simp only [mem_insert, mem_Icc]
      omega
    have hnew : n + 3 ∉ Icc 3 (n + 2) := by simp
    rw [hinterval, prod_insert hnew, ih]
    push_cast
    have hx : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have d₁ : (n : ℝ) + 1 ≠ 0 := by linarith
    have d₂ : (n : ℝ) + 3 - 1 ≠ 0 := by linarith
    have d₃ : (n : ℝ) + 1 + 1 ≠ 0 := by linarith
    field_simp
    ring
theorem one_div_le_survivalProduct {E : Finset ℕ} {z : ℕ} (hz : 1 ≤ z)
    (hE : E ⊆ Icc 3 z) :
    1 / (z : ℝ) ≤ ∏ p ∈ E, (1 - ((p : ℝ) - 1)⁻¹) := by
  have hfull : 1 / (z : ℝ) ≤ ∏ p ∈ Icc 3 z, (1 - ((p : ℝ) - 1)⁻¹) := by
    cases z with
    | zero => omega
    | succ z =>
      cases z with
      | zero => norm_num
      | succ n =>
        rw [full_survival n]
        push_cast
        apply one_div_le_one_div_of_le (by positivity)
        linarith
  apply hfull.trans (prod_le_prod_of_subset_of_le_one₀ hE ?_ ?_)
  · intro p hp
    have hmin : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    have h1 : 1 ≤ (p : ℝ) - 1 := by linarith
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
  · intro p hp _
    have hmin : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    exact sub_le_self _ (inv_nonneg.mpr (by linarith))
theorem error_le_scaled_survival {E : Finset ℕ} {z : ℕ} {err M : ℝ} (hz : 1 ≤ z)
    (hE : E ⊆ Icc 3 z) (hM : 0 ≤ M) (hbudget : (z : ℝ) ^ 2 * err ≤ M) :
    (z : ℝ) * err ≤ M * ∏ p ∈ E, (1 - ((p : ℝ) - 1)⁻¹) := by
  have hpos : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  calc
    (z : ℝ) * err ≤ M / z := (le_div_iff₀ hpos).mpr (by nlinarith only [hbudget])
    _ = M * (1 / z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_survivalProduct hz hE) hM
private theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    (1 / (x + 1)) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
  have hx' : 0 < x + 1 := by linarith
  have hsmall : 1 / (x + 1) ≤ 1 / x := one_div_le_one_div_of_le hx (by linarith)
  calc
    _ = (1 / (x + 1)) * (1 / (x + 1)) := by ring
    _ ≤ (1 / x) * (1 / (x + 1)) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by field_simp; ring
private theorem full_reciprocal_square (w : ℕ) (hw : 1 ≤ w) (n : ℕ) :
    (∑ p ∈ Ioc w (w + n), (1 / (p : ℝ)) ^ 2) ≤
      1 / (w : ℝ) - 1 / ((w : ℝ) + n) := by
  induction n with
  | zero => simp [Finset.Ioc_self]
  | succ n ih =>
    have hinterval : Ioc w (w + (n + 1)) = insert (w+n+1) (Ioc w (w+n)) := by
      ext p
      simp only [mem_insert, mem_Ioc]
      omega
    have hnew : w+n+1 ∉ Ioc w (w+n) := by simp
    rw [hinterval, sum_insert hnew]
    push_cast
    have hpos : 0 < (w : ℝ) + n := by exact_mod_cast (show 0 < w+n by omega)
    have h := reciprocal_step hpos
    rw [← add_assoc]
    linarith only [h, ih]
theorem sum_squared_increment_le (C : ℝ) {E : Finset ℕ} {w : ℕ}
    (hw : 1 ≤ w) (hE : ∀ p ∈ E, w < p) :
    (∑ p ∈ E, (C / (p : ℝ)) ^ 2) ≤ C ^ 2 / (w : ℝ) := by
  let n := E.sup id
  have hsubset : E ⊆ Ioc w (w + n) := by
    intro p hp
    have hmax : p ≤ n := Finset.le_sup (f := id) hp
    exact mem_Ioc.mpr ⟨hE p hp, by omega⟩
  have hfull := full_reciprocal_square w hw n
  have hsum : (∑ p ∈ E, (1 / (p : ℝ)) ^ 2) ≤ 1 / (w : ℝ) := by
    apply (sum_le_sum_of_subset_of_nonneg hsubset (fun p _ _ => sq_nonneg (1 / (p:ℝ)))).trans
    exact hfull.trans (sub_le_self _ (by positivity))
  calc
    _ = C ^ 2 * ∑ p ∈ E, (1 / (p : ℝ)) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ => by ring
    _ ≤ C ^ 2 * (1 / (w : ℝ)) := mul_le_mul_of_nonneg_left hsum (sq_nonneg C)
    _ = _ := by ring
end SieveHistoryBudgets
end
section
namespace GoldbachSieveProcess
open Finset
open GoldbachSieveClassBounds (classSurvivors mainMass sieveError)
structure Exposure where
  primes : Finset ℕ
  digit : (p : ℕ) → ZMod p
def empty : Exposure := ⟨∅, fun _ => 0⟩
def record (e : Exposure) {r : ℕ} (a : ZMod r) : Exposure :=
  if a = 0 then e else ⟨insert r e.primes, Function.update e.digit r a⟩
noncomputable def weight (e : Exposure) : ℝ :=
  ∏ p ∈ e.primes, (1 - ((p : ℝ) - 1)⁻¹)
theorem weight_record (e : Exposure) {r : ℕ} (hr : r ∉ e.primes) (a : ZMod r) :
    weight (record e a) = weight e * SieveStep.retention a := by
  by_cases ha : a = 0
  · simp [record, SieveStep.retention, ha]
  · simp [record, SieveStep.retention, ha, weight, prod_insert hr, one_div, mul_comm]
abbrev History (r : ℕ → ℕ) (j : ℕ) := (i : Fin j) → ZMod (r i.val)
def extend {r : ℕ → ℕ} {j : ℕ} (h : History r j) (a : ZMod (r j)) : History r (j+1) :=
  Fin.snoc (α := fun i : Fin (j+1) => ZMod (r i.val)) h a
def past (r : ℕ → ℕ) : (j : ℕ) → History r j → Exposure
  | 0, _ => empty
  | j+1, h => record (past r j (Fin.init h)) (h (Fin.last j))
theorem past_extend (r : ℕ → ℕ) {j : ℕ} (h : History r j) (a : ZMod (r j)) :
    past r (j+1) (extend h a) = record (past r j h) a := by
  simp [past, extend, Fin.init_snoc, Fin.snoc_last]
theorem mem_past {r : ℕ → ℕ} {j p : ℕ} (h : History r j) (hp : p ∈ (past r j h).primes) :
    ∃ i < j, p = r i := by
  induction j with
  | zero => simp [past, empty] at hp
  | succ j ih =>
    change p ∈ (record (past r j (Fin.init h)) (h (Fin.last j))).primes at hp
    by_cases hz : h (Fin.last j) = 0
    · rw [record, ite_eq_left hz] at hp
      obtain ⟨i, hi, eq⟩ := ih (Fin.init h) hp
      exact ⟨i, by omega, eq⟩
    · rw [record, ite_eq_right hz] at hp
      rcases mem_insert.mp hp with eq | hp
      · exact ⟨j, by omega, eq⟩
      · obtain ⟨i, hi, eq⟩ := ih (Fin.init h) hp
        exact ⟨i, by omega, eq⟩
theorem past_digits_nonzero {r : ℕ → ℕ} {j : ℕ} (h : History r j) :
    ∀ p ∈ (past r j h).primes, (past r j h).digit p ≠ 0 := by
  induction j with
  | zero => simp [past, empty]
  | succ j ih =>
    intro p hp
    change p ∈ (record (past r j (Fin.init h)) (h (Fin.last j))).primes at hp
    change (record (past r j (Fin.init h)) (h (Fin.last j))).digit p ≠ 0
    by_cases hz : h (Fin.last j) = 0
    · simpa only [record, ite_eq_left hz] using ih (Fin.init h) p (by simpa [record, hz] using hp)
    · rw [record, ite_eq_right hz] at hp ⊢
      change p ∈ insert (r j) (past r j (Fin.init h)).primes at hp
      change Function.update (past r j (Fin.init h)).digit (r j) (h (Fin.last j)) p ≠ 0
      by_cases he : p = r j
      · subst p
        rw [Function.update_self]
        exact hz
      · rw [Function.update_of_ne he]
        exact ih (Fin.init h) p ((mem_insert.mp hp).resolve_left he)
noncomputable def stateScore (l u W a : ℕ) (M : ℝ) (e : Exposure) : ℝ :=
  SieveStep.score (classSurvivors l u W a e.primes e.digit) M (weight e)
private theorem nonzero_class {l u W a r : ℕ} (e : Exposure) (hr : Nat.Prime r) (hrl : r < l) :
    ∀ p ∈ classSurvivors l u W a e.primes e.digit, (p : ZMod r) ≠ 0 := by
  intro p hp hz
  obtain ⟨hin, _, hprime, _⟩ := Finset.mem_filter.mp hp
  have hl := (Finset.mem_Ico.mp hin).1
  rcases (Nat.dvd_prime hprime).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz) with he | he
  · exact hr.ne_one he
  · omega
theorem survivors_record {l u W a r : ℕ} (e : Exposure) (hr : Nat.Prime r) (hrl : r < l)
    (hfresh : r ∉ e.primes) (b : ZMod r) :
    classSurvivors l u W a (record e b).primes (record e b).digit =
      SieveStep.survive (classSurvivors l u W a e.primes e.digit) b := by
  by_cases hb : b = 0
  · subst b
    simpa [record] using (SieveStep.survive_zero _ (nonzero_class e hr hrl)).symm
  · simp only [record, ite_eq_right hb]
    ext x
    simp only [classSurvivors, SieveStep.survive, mem_filter]
    constructor
    · rintro ⟨hx, hxa, hprime, hrest⟩
      refine ⟨⟨hx, hxa, hprime, ?_⟩, ?_⟩
      · intro p hp
        have hne : p ≠ r := fun he => hfresh (he ▸ hp)
        simpa only [Function.update_of_ne hne] using hrest p (mem_insert_of_mem hp)
      · simpa only [Function.update_self] using hrest r (mem_insert_self r e.primes)
    · rintro ⟨⟨hx, hxa, hprime, hrest⟩, hv⟩
      refine ⟨hx, hxa, hprime, ?_⟩
      intro p hp
      rcases mem_insert.mp hp with he | hp
      · subst p
        simpa only [Function.update_self] using hv
      · have hne : p ≠ r := fun he => hfresh (he ▸ hp)
        simpa only [Function.update_of_ne hne] using hrest p hp
noncomputable def baseMass (l u W z : ℕ) : ℝ :=
  ((u-l : ℕ) : ℝ) / ((W.totient : ℝ) * Real.log ((z : ℝ)+1))
private theorem mainMass_eq (l u W z : ℕ) (e : Exposure) :
    mainMass (u-l) W z e.primes = baseMass l u W z * weight e := by
  unfold mainMass baseMass weight GoldbachSieveClassBounds.survival
  ring
private theorem sum_increments {l u W a r : ℕ} [NeZero r] (e : Exposure)
    (hp : Nat.Prime r) (hr : 3 ≤ r) (hrl : r < l) (hfresh : r ∉ e.primes)
    {M : ℝ} (hM : 0 < M) (hV : 0 < weight e) :
    (∑ b : ZMod r, (stateScore l u W a M (record e b) - stateScore l u W a M e)) = 0 := by
  simpa only [stateScore, survivors_record e hp hrl hfresh, weight_record e hfresh] using
    SieveStep.sum_step_increment _ hr (nonzero_class e hp hrl) hM hV
private theorem increment_le {l u W a r : ℕ} (e : Exposure)
    (hp : Nat.Prime r) (hr : 3 ≤ r) (hrl : r < l) (hfresh : r ∉ e.primes)
    {M C : ℝ} (hM : 0 < M) (hV : 0 < weight e)
    (hS : ((classSurvivors l u W a e.primes e.digit).card : ℝ) ≤ C*M*weight e)
    (hclasses : ∀ b : ZMod r, b ≠ 0 →
      ((SieveStep.fiber (classSurvivors l u W a e.primes e.digit) b).card : ℝ) ≤
        C*M*weight e/((r:ℝ)-1)) (b : ZMod r) :
    |stateScore l u W a M (record e b) - stateScore l u W a M e| ≤ 3*C/r := by
  simpa only [stateScore, survivors_record e hp hrl hfresh, weight_record e hfresh] using
    SieveStep.step_increment_le _ hr (nonzero_class e hp hrl) hM hV hS hclasses b
theorem actual_step {l u W a z R r : ℕ} [NeZero r] (hz : 1 ≤ z) (hlevel : z^8 ≤ R)
    (hl : z < l) (hW : 0 < W) (hsmall : W.primeFactors ⊆ z.primesLE)
    (hp : Nat.Prime r) (hr : 3 ≤ r) (hrz : r ≤ z) (hWr : W.Coprime r)
    (e : Exposure) (hE : e.primes ⊆ z.primesLE \ W.primeFactors) (hfresh : r ∉ e.primes)
    (hodd : ∀ p ∈ e.primes, 2 < p) (hdigit : ∀ p ∈ e.primes, e.digit p ≠ 0)
    (hwidth : W*z ≤ u-l) (hbudget : (z : ℝ)^2 * sieveError R ≤ baseMass l u W z) :
    let S := stateScore l u W a (baseMass l u W z)
    (∑ b : ZMod r, (S (record e b) - S e)) = 0 ∧
    ∀ b : ZMod r, |S (record e b) - S e| ≤ 15 / (r : ℝ) := by
  have hI : e.primes ⊆ Icc 3 z := fun p hp' => mem_Icc.mpr
    ⟨hodd p hp', (Nat.mem_primesLE.mp (mem_sdiff.mp (hE hp')).1).1⟩
  have hM : 0 < baseMass l u W z := by
    have hlen : 0 < u-l := lt_of_lt_of_le (Nat.mul_pos hW (by omega)) hwidth
    apply div_pos (by exact_mod_cast hlen) (mul_pos _ _)
    · exact_mod_cast Nat.totient_pos.mpr hW
    · apply Real.log_pos
      exact_mod_cast (show 1 < z+1 by omega)
  have hV : 0 < weight e :=
    lt_of_lt_of_le (one_div_pos.mpr (by exact_mod_cast (show 0 < z by omega)))
      (SieveHistoryBudgets.one_div_le_survivalProduct hz hI)
  have he : (z : ℝ) * sieveError R ≤ mainMass (u-l) W z e.primes := by
    rw [mainMass_eq l u W z e]
    exact SieveHistoryBudgets.error_le_scaled_survival hz hI hM.le hbudget
  let bound (b : ZMod r) := GoldbachSieveClassBounds.class_and_fiber_le (a := a) (u := b.val)
    hz hlevel hl hW hsmall hp hrz hWr e.primes hE hfresh hodd e.digit hdigit hwidth he
  refine ⟨sum_increments e hp hr (hrz.trans_lt hl) hfresh hM hV, ?_⟩
  intro b
  have hS := (bound b).1
  rw [mainMass_eq l u W z e, ← mul_assoc] at hS
  have hb := increment_le e hp hr (hrz.trans_lt hl) hfresh hM hV hS (by
    intro c _
    have hset : SieveStep.fiber (classSurvivors l u W a e.primes e.digit) c =
        (classSurvivors l u W a e.primes e.digit).filter (fun n => n ≡ c.val [MOD r]) := by
      apply filter_congr
      intro n _
      simpa only [ZMod.natCast_zmod_val] using ZMod.natCast_eq_natCast_iff n c.val r
    rw [hset]
    simpa only [mainMass_eq l u W z e, mul_assoc] using (bound c).2) b
  norm_num at hb ⊢
  exact hb
theorem prefix_conditions (r : ℕ → ℕ) [∀ i, NeZero (r i)] (hinj : Function.Injective r)
    {l u W a z R m : ℕ} (hz : 1 ≤ z) (hlevel : z^8 ≤ R) (hl : z < l) (hW : 0 < W)
    (hsmall : W.primeFactors ⊆ z.primesLE)
    (hpr : ∀ i < m, (r i).Prime ∧ 3 ≤ r i ∧ r i ≤ z ∧ W.Coprime (r i))
    (hwidth : W*z ≤ u-l) (hbudget : (z : ℝ)^2 * sieveError R ≤ baseMass l u W z)
    (j : ℕ) (hj : j < m) (h : History r j) :
    let S (k : ℕ) (v : History r k) := stateScore l u W a (baseMass l u W z) (past r k v)
    (∑ b : ZMod (r j), (S (j+1) (extend h b) - S j h)) = 0 ∧
    ∀ b : ZMod (r j), |S (j+1) (extend h b) - S j h| ≤ 15 / (r j : ℝ) := by
  let e := past r j h
  have hs : e.primes ⊆ z.primesLE \ W.primeFactors := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_past h hp
    obtain ⟨hpi, _, hzi, hwi⟩ := hpr i (hi.trans hj)
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hzi, hpi⟩, fun hd =>
      (hpi.coprime_iff_not_dvd.mp hwi.symm) (Nat.dvd_of_mem_primeFactors hd)⟩
  have hfresh : r j ∉ e.primes := by
    intro hmem
    obtain ⟨i, hi, hji⟩ := mem_past h hmem
    exact (Nat.ne_of_lt hi) (hinj hji).symm
  have hodd (p : ℕ) (hp : p ∈ e.primes) : 2 < p := by
    obtain ⟨i, hi, rfl⟩ := mem_past h hp
    exact (hpr i (hi.trans hj)).2.1
  obtain ⟨hp, hr, hrz, hWr⟩ := hpr j hj
  simpa only [past_extend] using actual_step (a := a) hz hlevel hl hW hsmall hp hr hrz hWr
    e hs hfresh hodd (past_digits_nonzero h) hwidth hbudget
theorem squared_prefix_bounds (r : ℕ → ℕ) (hinj : Function.Injective r) {w m : ℕ}
    (hw : 1 ≤ w) (hlarge : ∀ j < m, w < r j) :
    ∑ j ∈ range m, (15 / (r j : ℝ))^2 ≤ 225 / (w : ℝ) := by
  have h := SieveHistoryBudgets.sum_squared_increment_le 15 (E := (range m).image r) hw (by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    exact hlarge j (mem_range.mp hj))
  rw [sum_image (fun _ _ _ _ he => hinj he)] at h
  norm_num at h
  exact h
end GoldbachSieveProcess
end
section
namespace PositiveModelFloor
open Finset GoldbachRealWindow GoldbachUpperModel
open GoldbachSieveTransfer (conv)
open GoldbachSieveProcess (baseMass)
noncomputable def primeLogOn (l u k : ℕ) : ℝ :=
  if k ∈ Ico l u ∧ k.Prime then Real.log (k : ℝ) else 0
theorem primeLogOn_nonneg (l u p : ℕ) : 0 ≤ primeLogOn l u p := by
  unfold primeLogOn
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.2.one_le)
  · exact le_rfl
theorem rough_of_survival {D : Finset ℕ} {Q W l n p : ℕ}
    (hcover : ∀ r ∈ Q.primesLE, r ∣ W ∨ r ∈ D)
    (hQl : Q < l) (hpl : l ≤ p) (hp : p.Prime) (hpn : p ≤ n)
    (hW : (n-p).Coprime W)
    (hkeep : ∀ i : D, (n : ZMod i.val) ≠ 0 → (p : ZMod i.val) ≠ n) :
    ∀ r ∈ Q.primesLE, ¬r ∣ (n-p) := by
  intro r hr hdiv
  obtain ⟨hrQ, hprime⟩ := Nat.mem_primesLE.mp hr
  rcases hcover r hr with hrW | hrD
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r, hprime, hdiv, hrW⟩) hW
  · have heq : (p : ZMod r) = n :=
      (ZMod.natCast_eq_natCast_iff p n r).mpr ((Nat.modEq_iff_dvd' hpn).mpr hdiv)
    have hpnz : (p : ZMod r) ≠ 0 := by
      intro hz
      rcases (Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p r).mp hz) with h | h
      · exact hprime.ne_one h
      · omega
    exact (hkeep ⟨r, hrD⟩ (fun hn => hpnz (heq.trans hn))) heq
theorem half_le_row {Q : ℕ} {D : Finset ℕ} (hD : D ⊆ Q.primesLE)
    (h3 : ∀ r ∈ D, 3 ≤ r) (n : ℕ) :
    (1/2 : ℝ) ≤ normalizer Q *
      ∏ i : D, if (n : ZMod i.val) = 0 then 1 else 1 - 1 / ((i.val : ℝ) - 1) := by
  classical
  let E := D.filter fun r => (n : ZMod r) ≠ 0
  have hE : E ⊆ D := filter_subset _ _
  have h := RoughNormalizer.half_le_normalized_survival (hE.trans hD)
    (fun r hr => h3 r (hE hr))
  rw [prod_coe_sort D (fun r : ℕ => if (n : ZMod r) = 0 then (1 : ℝ) else 1 - 1 / ((r : ℝ) - 1))]
  simpa only [normalizer, E, prod_filter, ite_not, one_div] using h
theorem convolution_floor {P D : Finset ℕ} {l u Q Y W n : ℕ} {M η c level : ℝ}
    (hQ : Q < l) (hD : D ⊆ Q.primesLE) (h3 : ∀ r ∈ D, 3 ≤ r)
    (hcover : ∀ r ∈ Q.primesLE, r ∣ W ∨ r ∈ D)
    (hP : ∀ p ∈ P, p ∈ Ico l u ∧ p.Prime)
    (hband : ∀ p ∈ P, n-p ∈ Ioc Y (2*Y) ∧ (n-p).Coprime W)
    (hM : 0 < M) (hη : 0 < η) (hc : 0 ≤ c)
    (hscore : η ≤ survivorScore D P (fun r => 1 - 1 / ((r : ℝ) - 1)) M
      (fun i : D => (n : ZMod i.val))) :
    Real.log (l : ℝ) * c * M * η / 2 ≤ conv (primeLogOn l u) (model c level Q Y) n := by
  classical
  let S := P.filter fun p => ∀ i : D, (n : ZMod i.val) ≠ 0 → (p : ZMod i.val) ≠ n
  let V : ℝ := ∏ i : D, if (n : ZMod i.val) = 0 then 1 else 1 - 1 / ((i.val : ℝ) - 1)
  have hN := normalizer_pos Q
  have hNV : (1/2 : ℝ) ≤ normalizer Q * V := half_le_row hD h3 n
  have hV : 0 < V := by
    by_contra! h
    linarith only [hNV, mul_nonpos_of_nonneg_of_nonpos hN.le h]
  change η ≤ (S.card : ℝ) / (M * V) at hscore
  have hcount := (le_div_iff₀ (mul_pos hM hV)).mp hscore
  have hl : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hlog : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l))
  have hin (p : ℕ) (hp : p ∈ P) : p ≤ n := by
    have hlow := (mem_Ioc.mp (hband p hp).1).1
    omega
  have hsub : S ⊆ range (n+1) :=
    fun p hp => mem_range.mpr (Nat.lt_succ_of_le (hin p (mem_filter.mp hp).1))
  have hterm (p : ℕ) (hp : p ∈ S) :
      Real.log (l : ℝ) * (c * normalizer Q) ≤ primeLogOn l u p * model c level Q Y (n-p) := by
    obtain ⟨hpP, hkeep⟩ := mem_filter.mp hp
    obtain ⟨hpI, hpPrime⟩ := hP p hpP
    obtain ⟨hpBand, hpW⟩ := hband p hpP
    have hlo := (mem_Ico.mp hpI).1
    have hrough := rough_of_survival hcover hQ hlo hpPrime (hin p hpP) hpW hkeep
    rw [model_eq_on_rough c level hpBand hrough, primeLogOn, ite_eq_left ⟨hpI, hpPrime⟩]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log hl (by exact_mod_cast hlo)) (mul_nonneg hc hN.le)
  calc
    _ = (Real.log (l : ℝ) * c * (η * M)) * (1 / 2) := by ring
    _ ≤ (Real.log (l : ℝ) * c * (η * M)) * (normalizer Q * V) :=
      mul_le_mul_of_nonneg_left hNV (mul_nonneg (mul_nonneg hlog hc) (mul_pos hη hM).le)
    _ = (η * (M * V)) * (Real.log (l : ℝ) * (c * normalizer Q)) := by ring
    _ ≤ (S.card : ℝ) * (Real.log (l : ℝ) * (c * normalizer Q)) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg hlog (mul_nonneg hc hN.le))
    _ = ∑ _p ∈ S, Real.log (l : ℝ) * (c * normalizer Q) := by simp [nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, primeLogOn l u p * model c level Q Y (n-p) := sum_le_sum hterm
    _ ≤ conv (primeLogOn l u) (model c level Q Y) n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
        mul_nonneg (primeLogOn_nonneg l u p) (model_nonneg hc level Q Y (n-p)))
theorem baseMass_floor {l u W z : ℕ} {c η : ℝ} (hW : 0 < W) (hz : 0 < z)
    (hzl : z < l) (hc : 0 ≤ c) (hη : 0 ≤ η) :
    c * η * ((u-l : ℕ) : ℝ) / (2 * W.totient) ≤
      Real.log (l : ℝ) * c * baseMass l u W z * η / 2 := by
  have hphi : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hW
  have hzp : 0 < Real.log ((z : ℝ) + 1) := Real.log_pos (by exact_mod_cast (by omega : 1 < z+1))
  have hcmp : Real.log ((z : ℝ)+1) ≤ Real.log (l : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : z+1 ≤ l))
  unfold baseMass
  calc
    _ = Real.log ((z : ℝ)+1) *
        (c * η * ((u-l : ℕ) : ℝ) / (2 * (W.totient : ℝ) * Real.log ((z : ℝ)+1))) := by
      field_simp
    _ ≤ Real.log (l : ℝ) *
        (c * η * ((u-l : ℕ) : ℝ) / (2 * (W.totient : ℝ) * Real.log ((z : ℝ)+1))) :=
      mul_le_mul_of_nonneg_right hcmp (by positivity)
    _ = _ := by ring
theorem convolution_floor_baseMass {P D : Finset ℕ} {l u Q Y W n z : ℕ} {η c level : ℝ}
    (hQ : Q < l) (hD : D ⊆ Q.primesLE) (h3 : ∀ r ∈ D, 3 ≤ r)
    (hcover : ∀ r ∈ Q.primesLE, r ∣ W ∨ r ∈ D)
    (hP : ∀ p ∈ P, p ∈ Ico l u ∧ p.Prime)
    (hband : ∀ p ∈ P, n-p ∈ Ioc Y (2*Y) ∧ (n-p).Coprime W)
    (hW : 0 < W) (hz : 0 < z) (hzl : z < l) (hlen : l < u)
    (hη : 0 < η) (hc : 0 ≤ c)
    (hscore : η ≤ survivorScore D P (fun r => 1 - 1 / ((r : ℝ) - 1)) (baseMass l u W z)
      (fun i : D => (n : ZMod i.val))) :
    c * η * ((u-l : ℕ) : ℝ) / (2 * W.totient) ≤ conv (primeLogOn l u) (model c level Q Y) n := by
  have hM : 0 < baseMass l u W z := by
    apply div_pos (by exact_mod_cast Nat.sub_pos_of_lt hlen)
    exact mul_pos (by exact_mod_cast Nat.totient_pos.mpr hW)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < z+1)))
  exact (baseMass_floor hW hz hzl hc hη.le).trans
    (convolution_floor hQ hD h3 hcover hP hband hM hη hc hscore)
end PositiveModelFloor
end
section
section
section
open scoped BigOperators ComplexConjugate
private noncomputable def parsevalPhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
namespace GoldbachBeaumontSampling
private theorem continuous_parseval :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); ∀ n w, intervalIntegral (fun t => ‖S n w t‖^2) (0:ℝ) 1 MeasureTheory.volume = Finset.sum (Finset.range (n+1)) (fun k => (w k)^2) := by
  dsimp only
  intro n w
  let T := Finset.range (n + 1)
  let S : ℝ → ℂ := fun t => ∑ k ∈ T, (w k : ℂ) * parsevalPhase ((k : ℝ) * t)
  let z : ℝ → ℂ := fun t => ∑ k ∈ T, ∑ j ∈ T,
    ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t)
  change intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume = _
  have hphase_mul : ∀ x y : ℝ, parsevalPhase (x + y) = parsevalPhase x * parsevalPhase y := by
    intro x y
    unfold parsevalPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase_cont : Continuous parsevalPhase := by
    unfold parsevalPhase
    fun_prop
  have hphase_exp : ∀ m : ℤ, Complex.exp (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I) = 1 := by
    intro m
    have h : 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  have hphase_one : ∀ m : ℤ, parsevalPhase (m : ℝ) = 1 := by
    intro m
    unfold parsevalPhase
    have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, hphase_exp m]
  have hphase_conj : ∀ x : ℝ, conj (parsevalPhase x) = parsevalPhase (-x) := by
    intro x
    unfold parsevalPhase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have horth : ∀ m : ℤ, intervalIntegral (fun t : ℝ => parsevalPhase ((m : ℝ) * t))
      (0 : ℝ) 1 MeasureTheory.volume = if m = 0 then 1 else 0 := by
    intro m
    have hrewrite : intervalIntegral (fun t : ℝ => parsevalPhase ((m : ℝ) * t))
        (0 : ℝ) 1 MeasureTheory.volume =
        ∫ t in (0 : ℝ)..1, Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      unfold parsevalPhase
      congr 1
      push_cast
      ring
    rw [hrewrite]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hmr : (m : ℝ) ≠ 0 := by
        intro hzero
        exact hm (by exact_mod_cast hzero)
      have h1 : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
      have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
          simpa [Complex.ofReal_eq_zero] using h1
        exact mul_ne_zero h2 Complex.I_ne_zero
      have hval : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) * Complex.I) = 1 := by
        have hone := hphase_one m
        simpa only [parsevalPhase] using hone
      rw [integral_exp_mul_complex hc]
      simp [hphase_exp m, hm]
  have hint_single : ∀ (c : ℂ) (a : ℝ),
      IntervalIntegrable (fun t : ℝ => c * parsevalPhase (a * t)) MeasureTheory.volume (0 : ℝ) 1 := by
    intro c a
    exact (continuous_const.mul (hphase_cont.comp (by fun_prop))).intervalIntegrable (0 : ℝ) 1
  have hpoint : ∀ t : ℝ, (Complex.normSq (S t) : ℂ) = z t := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self]
    dsimp only [S, z]
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul, Complex.conj_ofReal, hphase_conj]
    have hmul : parsevalPhase (-((k : ℝ) * t)) * parsevalPhase ((j : ℝ) * t) =
        parsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
      rw [← hphase_mul]
      congr 1
      ring
    calc
      ((w k : ℂ) * parsevalPhase (-((k : ℝ) * t))) *
          ((w j : ℂ) * parsevalPhase ((j : ℝ) * t)) =
          ((w k : ℂ) * (w j : ℂ)) *
            (parsevalPhase (-((k : ℝ) * t)) * parsevalPhase ((j : ℝ) * t)) := by ring
      _ = ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
        rw [hmul]
  have hint_z : IntervalIntegrable z MeasureTheory.volume (0 : ℝ) 1 := by
    dsimp only [z]
    exact (continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun j _ => continuous_const.mul (hphase_cont.comp (by fun_prop))))).intervalIntegrable (0 : ℝ) 1
  have hmain : intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume =
      ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
    dsimp only [z]
    have houter (k : ℕ) (hk : k ∈ T) : IntervalIntegrable (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        MeasureTheory.volume (0 : ℝ) 1 := by
      exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
        (hphase_cont.comp (by fun_prop)))).intervalIntegrable (0 : ℝ) 1
    rw [intervalIntegral.integral_finsetSum houter]
    have hstep : ∀ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        (0 : ℝ) 1 MeasureTheory.volume = ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := by
      intro k hk
      rw [intervalIntegral.integral_finsetSum (fun j _ =>
        hint_single ((w k : ℂ) * (w j : ℂ)) (((j : ℝ) - (k : ℝ))))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hm : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      simp_rw [hm]
      rw [horth]
    calc
      (∑ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
          ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
          (0 : ℝ) 1 MeasureTheory.volume) =
          ∑ k ∈ T, ∑ j ∈ T, ((w k : ℂ) * (w j : ℂ)) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := Finset.sum_congr rfl hstep
      _ = ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
        push_cast
        simp only [sub_eq_zero, Int.ofNat_inj]
        apply Finset.sum_congr rfl
        intro k hk
        simp [hk, pow_two]
  have hre : intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume =
      (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc]
    simp only [show (0 : ℝ) ≤ 1 by norm_num, ite_true, one_smul]
    exact integral_re hint_z.def'
  calc
    intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume =
        intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hp := congrArg Complex.re (hpoint t)
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hp
    _ = (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := hre
    _ = ∑ k ∈ T, (w k) ^ 2 := by rw [hmain]; exact Complex.ofReal_re _
end GoldbachBeaumontSampling
end
section
open Set Finset MeasureTheory Filter intervalIntegral
noncomputable section
namespace GoldbachBeaumontSampling
private theorem variation_on_cell {F D : ℝ → ℝ} (dF : ∀ x, HasDerivAt F (D x) x) (cD : Continuous D)
    {l r x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) :
    F x ≤ F y + ∫ u in l..r, |D u| := by
  have step {a b : ℝ} (ha : l≤a) (hab : a≤b) (hb : b≤r) :
      |F b-F a| ≤ ∫ u in l..r, |D u| := by
    rw [← integral_eq_sub_of_hasDerivAt (fun t _ => dF t) (cD.intervalIntegrable ..)]
    exact (abs_integral_le_integral_abs hab).trans (integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) (cD.abs.intervalIntegrable ..))
  rcases le_total y x with h|h
  · linarith [(le_abs_self (F x-F y)).trans (step hy.1 h hx.2)]
  · linarith [(neg_le_abs (F y-F x)).trans (step hx.1 h hy.2)]
private theorem scaled_cell {F D : ℝ → ℝ} (dF : ∀ x, HasDerivAt F (D x) x) (cD : Continuous D)
    {l r x : ℝ} (hx : x ∈ Icc l r) :
    (r-l)*F x ≤ (∫ u in l..r, F u) + (r-l)*(∫ u in l..r, |D u|) := by
  let V := ∫ u in l..r, |D u|
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun t => (dF t).continuousAt)
  have h := integral_mono_on (μ:=volume) (hx.1.trans hx.2) (f:=fun _ : ℝ => F x) (g:=fun y => F y+V)
    (continuous_const.intervalIntegrable ..) ((hF.add continuous_const).intervalIntegrable ..)
    (fun _ hy => variation_on_cell dF cD hx hy)
  rw [intervalIntegral.integral_const,intervalIntegral.integral_add (hF.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const] at h
  exact h
theorem sample_mesh {F D : ℝ → ℝ} (dF : ∀ x, HasDerivAt F (D x) x) (cD : Continuous D)
    {n : ℕ} (hn : 0<n) (t : ℕ→ℝ)
    (h : ∀ j<n, t j ∈ Icc ((j:ℝ)/n) (((j:ℝ)+1)/n)) :
    (∑ j ∈ range n,F (t j)) ≤ (n:ℝ)*(∫ x in (0:ℝ)..1,F x) + ∫ x in (0:ℝ)..1, |D x| := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  let b := fun j : ℕ => (j:ℝ)/n
  have width (j : ℕ) : b (j+1)-b j = 1/(n:ℝ) := by dsimp [b];push_cast;ring
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun t => (dF t).continuousAt)
  have cell (j : ℕ) (hj : j∈range n) :
      F (t j) ≤ (n:ℝ)*(∫ x in (b j)..(b (j+1)), F x) + ∫ x in (b j)..(b (j+1)), |D x| := by
    have mem : t j ∈ Icc (b j) (b (j+1)) := by simpa [b] using h j (mem_range.mp hj)
    have z := scaled_cell dF cD mem
    rw [width] at z
    have zz := mul_le_mul_of_nonneg_left z hn0.le
    field_simp at zz
    linarith
  calc
    _ ≤ ∑ j ∈ range n, ((n:ℝ)*(∫ x in (b j)..(b (j+1)), F x) + ∫ x in (b j)..(b (j+1)), |D x|) :=
      sum_le_sum cell
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,sum_integral_adjacent_intervals (fun _ _ => hF.intervalIntegrable ..),
        sum_integral_adjacent_intervals (fun _ _ => cD.abs.intervalIntegrable ..)]
      simp [b,hn0.ne']
end GoldbachBeaumontSampling
end
end
section
open Set Finset MeasureTheory intervalIntegral Complex
noncomputable section
namespace GoldbachBeaumontSampling
def c : ℂ := (2*Real.pi:ℝ)*I
def wave (k : ℕ) (t : ℝ) : ℂ := Complex.exp (c * k * (t : ℂ))
def series (n : ℕ) (w : ℕ→ℝ) (t : ℝ) : ℂ := ∑ k ∈ range (n+1), (w k : ℂ)*wave k t
theorem wave_eq (k : ℕ) (t : ℝ) :
    wave k t = Complex.exp ((((2*Real.pi*((k:ℝ)*t):ℝ):ℂ))*I) := by
  unfold wave c
  apply congrArg Complex.exp
  push_cast
  ring
theorem energy (n : ℕ) (w : ℕ→ℝ) :
    (∫ t in (0:ℝ)..1, ‖series n w t‖^2) = ∑ k ∈ range (n+1), (w k)^2 := by
  simpa only [series,wave_eq] using continuous_parseval n w
private theorem wave_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (wave k) (wave k t * (c*k)) t := by
  let C := c*(k:ℂ)
  have hd := (Complex.hasDerivAt_exp (C*(t:ℂ))).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).const_mul C)
  change HasDerivAt (fun x : ℝ => Complex.exp (C*(x:ℂ))) (Complex.exp (C*(t:ℂ))*C) t
  simpa [C] using! hd.comp_ofReal
theorem series_deriv (n : ℕ) (w : ℕ→ℝ) (t : ℝ) :
    HasDerivAt (series n w) (c * series n (fun k => k*w k) t) t := by
  have h := HasDerivAt.fun_sum (u:=range (n+1)) (fun k _ => (wave_deriv k t).const_mul (w k:ℂ))
  apply h.congr_deriv
  unfold series
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  ring
theorem series_cont (n : ℕ) (w : ℕ→ℝ) : Continuous (series n w) :=
  continuous_iff_continuousAt.mpr (fun t => (series_deriv n w t).continuousAt)
private theorem energy_deriv_abs (n : ℕ) (w : ℕ→ℝ) (hn : 0<n) :
    (∫ t in (0:ℝ)..1, |2 * inner ℝ (series n w t) (c*series n (fun k => k*w k) t)|) ≤
      (4*Real.pi)*(n:ℝ)*(∑ k ∈ range (n+1),(w k)^2) := by
  let F := series n w
  let G := series n (fun k => k*w k)
  have cF : Continuous F := series_cont ..
  have cG : Continuous G := series_cont ..
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hc : ‖c‖ = 2*Real.pi := by simp [c]
  have major (t : ℝ) : |2 * inner ℝ (F t) (c*G t)| ≤
      (2*Real.pi)*((n:ℝ)*‖F t‖^2+(1/(n:ℝ))*‖G t‖^2) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hv := abs_real_inner_le_norm (F t) (c*G t)
    rw [norm_mul,hc] at hv
    have key : 2*‖F t‖*‖G t‖ ≤ (n:ℝ)*‖F t‖^2+(1/(n:ℝ))*‖G t‖^2 := by
      apply (mul_le_mul_iff_right₀ hn0).mp
      field_simp
      nlinarith [sq_nonneg ((n:ℝ)*‖F t‖-‖G t‖)]
    nlinarith only [hv,mul_le_mul_of_nonneg_left key (show (0:ℝ)≤Real.pi by positivity)]
  have ci : Continuous (fun t => |2 * inner ℝ (F t) (c*G t)|) := by fun_prop
  have cj : Continuous (fun t => (2*Real.pi)*((n:ℝ)*‖F t‖^2+(1/(n:ℝ))*‖G t‖^2)) := by fun_prop
  have ii := intervalIntegral.integral_mono (μ:=volume) (by norm_num : (0:ℝ)≤1)
    (ci.intervalIntegrable ..) (cj.intervalIntegrable ..) major
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (by exact (continuous_const.mul (cF.norm.pow 2)).intervalIntegrable ..)
    (by exact (continuous_const.mul (cG.norm.pow 2)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at ii
  dsimp only [F,G] at ii
  rw [energy,energy] at ii
  have edge : (∑ k ∈ range (n+1), ((k:ℝ)*w k)^2) ≤ (n:ℝ)^2 * ∑ k ∈ range (n+1),(w k)^2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' : (k:ℝ) ≤ n := by exact_mod_cast (show k≤n by have := mem_range.mp hk;omega)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2) (sq_nonneg _)
  apply ii.trans
  have e := mul_le_mul_of_nonneg_left edge (show 0≤1/(n:ℝ) by positivity)
  have simpN : 1/(n:ℝ)*((n:ℝ)^2*(∑ k ∈ range (n+1),(w k)^2)) = n*(∑ k ∈ range (n+1),(w k)^2) := by field_simp
  rw [simpN] at e
  nlinarith only [mul_le_mul_of_nonneg_left e Real.pi_pos.le]
theorem sample_series {n : ℕ} (hn : 0<n) (w : ℕ→ℝ) (t : ℕ→ℝ)
    (h : ∀ j<n,t j ∈ Icc ((j:ℝ)/n) (((j:ℝ)+1)/n)) :
    (∑ j ∈ range n, ‖series n w (t j)‖^2) ≤
      (1+4*Real.pi)*(n:ℝ)*(∑ k ∈ range (n+1),(w k)^2) := by
  have cF := series_cont n w
  have cG := series_cont n (fun k => k*w k)
  have ht := sample_mesh (fun x => (series_deriv n w x).norm_sq)
    (by fun_prop) hn t h
  rw [energy] at ht
  linarith only [ht,energy_deriv_abs n w hn]
end GoldbachBeaumontSampling
end
end
end
section
open Finset MeasureTheory Set Complex
open scoped BigOperators
namespace GoldbachBeaumontLocalBessel
noncomputable section
def poly (N : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (N+1), a k * GoldbachBeaumontSampling.wave k t
theorem poly_cont (N : ℕ) (a : ℕ → ℂ) : Continuous (poly N a) := by
  unfold poly GoldbachBeaumontSampling.wave
  fun_prop
theorem poly_decompose (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    poly N a t = GoldbachBeaumontSampling.series N (fun k => (a k).re) t +
      Complex.I * GoldbachBeaumontSampling.series N (fun k => (a k).im) t := by
  unfold poly GoldbachBeaumontSampling.series
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Complex.re_add_im (a k)]
  ring
theorem poly_norm_sq_le (N : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖poly N a t‖ ^ 2 ≤
      2 * (‖GoldbachBeaumontSampling.series N (fun k => (a k).re) t‖ ^ 2 +
        ‖GoldbachBeaumontSampling.series N (fun k => (a k).im) t‖ ^ 2) := by
  rw [poly_decompose]
  have h := norm_add_le (GoldbachBeaumontSampling.series N (fun k => (a k).re) t)
    (Complex.I * GoldbachBeaumontSampling.series N (fun k => (a k).im) t)
  rw [norm_mul, Complex.norm_I, one_mul] at h
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖GoldbachBeaumontSampling.series N (fun k => (a k).re) t‖ -
    ‖GoldbachBeaumontSampling.series N (fun k => (a k).im) t‖)]
theorem sample_poly {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ) (t : ℕ → ℝ)
    (ht : ∀ j < N, t j ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N)) :
    (∑ j ∈ range N, ‖poly N a (t j)‖ ^ 2) ≤
      2 * (1+4*Real.pi) * (N : ℝ) * ∑ k ∈ range (N+1), ‖a k‖ ^ 2 := by
  have hr := GoldbachBeaumontSampling.sample_series hN (fun k => (a k).re) t ht
  have hi := GoldbachBeaumontSampling.sample_series hN (fun k => (a k).im) t ht
  have hsum := Finset.sum_le_sum (s := range N) (fun j _ => poly_norm_sq_le N a (t j))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hnorm : (∑ k ∈ range (N+1), (a k).re ^ 2) +
      (∑ k ∈ range (N+1), (a k).im ^ 2) =
      ∑ k ∈ range (N+1), ‖a k‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simpa only [Complex.normSq_apply, pow_two] using (Complex.sq_norm (a k)).symm
  calc
    _ ≤ 2 * ((∑ j ∈ range N,
        ‖GoldbachBeaumontSampling.series N (fun k => (a k).re) (t j)‖ ^ 2) +
      (∑ j ∈ range N,
        ‖GoldbachBeaumontSampling.series N (fun k => (a k).im) (t j)‖ ^ 2)) := hsum
    _ ≤ 2 * ((1+4*Real.pi) * (N : ℝ) *
      (∑ k ∈ range (N+1), (a k).re ^ 2) +
      (1+4*Real.pi) * (N : ℝ) *
      (∑ k ∈ range (N+1), (a k).im ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hr hi) (by norm_num)
    _ = _ := by rw [← mul_add, hnorm]; ring
theorem weighted_poly_energy {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ)
    (w : ℝ → ℝ) (E : ℝ) (hw : ∀ t, 0 ≤ w t) (hE : 0 ≤ E)
    (hwi : ∀ l r : ℝ, IntervalIntegrable w volume l r)
    (hloc : ∀ j < N, (∫ t in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w t) ≤ E) :
    (∫ t in (0 : ℝ)..1, w t * ‖poly N a t‖ ^ 2) ≤
      E * (2 * (1+4*Real.pi) * (N : ℝ) * ∑ k ∈ range (N+1), ‖a k‖ ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hp := (poly_cont N a).norm.pow 2
  have hmax (j : ℕ) : ∃ t ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N),
      ∀ u ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N),
        ‖poly N a u‖ ^ 2 ≤ ‖poly N a t‖ ^ 2 := by
    have hab : (j : ℝ)/N ≤ ((j : ℝ)+1)/N :=
      div_le_div_of_nonneg_right (by linarith) hNr.le
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hab) hp.continuousOn
    exact ⟨t, ht, isMaxOn_iff.mp hm⟩
  choose t ht hbest using hmax
  have hi (l r : ℝ) : IntervalIntegrable (fun u => w u * ‖poly N a u‖ ^ 2)
      volume l r := (hwi l r).mul_continuousOn hp.continuousOn
  have hcell (j : ℕ) (hj : j ∈ range N) :
      (∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u * ‖poly N a u‖ ^ 2) ≤
      E * ‖poly N a (t j)‖ ^ 2 := by
    calc
      _ ≤ ∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u * ‖poly N a (t j)‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on
          (div_le_div_of_nonneg_right (by linarith) hNr.le)
          (hi _ _) ((hwi _ _).mul_const _)
        intro u hu
        exact mul_le_mul_of_nonneg_left (hbest j u hu) (hw u)
      _ = (∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N), w u) *
          ‖poly N a (t j)‖ ^ 2 := intervalIntegral.integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hloc j (mem_range.mp hj)) (sq_nonneg _)
  have hsplit : (∫ u in (0 : ℝ)..1, w u * ‖poly N a u‖ ^ 2) =
      ∑ j ∈ range N, ∫ u in ((j : ℝ)/N)..(((j : ℝ)+1)/N),
        w u * ‖poly N a u‖ ^ 2 := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => (j : ℝ)/N) (n := N) (fun _ _ => hi _ _)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div,
      div_self hNr.ne'] using h.symm
  rw [hsplit]
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sample_poly hN a t (fun j _ => ht j)) hE
def coeff (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (GoldbachBeaumontSampling.wave k t)
theorem coefficient_duality (N : ℕ) (f : ℝ → ℂ)
    (hf : IntervalIntegrable f volume 0 1) :
    (∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (poly N (coeff f) t)) =
      ((∑ k ∈ range (N+1), ‖coeff f k‖ ^ 2 : ℝ) : ℂ) := by
  have hw (k : ℕ) : Continuous (GoldbachBeaumontSampling.wave k) := by
    unfold GoldbachBeaumontSampling.wave
    fun_prop
  have hint (k : ℕ) : IntervalIntegrable
      (fun t => f t * (starRingEnd ℂ) (GoldbachBeaumontSampling.wave k t)) volume 0 1 :=
    hf.mul_continuousOn (Complex.continuous_conj.comp (hw k)).continuousOn
  have hpoint (t : ℝ) : f t * (starRingEnd ℂ) (poly N (coeff f) t) =
      ∑ k ∈ range (N+1), (starRingEnd ℂ) (coeff f k) *
        (f t * (starRingEnd ℂ) (GoldbachBeaumontSampling.wave k t)) := by
    simp only [poly, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => (hint k).const_mul ((starRingEnd ℂ) (coeff f k))), Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [intervalIntegral.integral_const_mul]
  change (starRingEnd ℂ) (coeff f k) * coeff f k = _
  rw [mul_comm, Complex.mul_conj']
  norm_cast
end
end GoldbachBeaumontLocalBessel
end
section
open Finset MeasureTheory Set Complex
open scoped BigOperators
namespace GoldbachBeaumontLocalBessel
noncomputable section
theorem wave_norm (n : ℕ) (t : ℝ) : ‖GoldbachBeaumontSampling.wave n t‖ = 1 := by
  rw [GoldbachBeaumontSampling.wave_eq, Complex.norm_exp]
  simp
theorem wave_add (m n : ℕ) (t : ℝ) :
    GoldbachBeaumontSampling.wave (m+n) t =
      GoldbachBeaumontSampling.wave m t * GoldbachBeaumontSampling.wave n t := by
  unfold GoldbachBeaumontSampling.wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem conj_wave (n : ℕ) (t : ℝ) :
    (starRingEnd ℂ) (GoldbachBeaumontSampling.wave n t) =
      Complex.exp (((2*Real.pi*(-(n:ℝ)*t):ℝ):ℂ)*Complex.I) := by
  rw [GoldbachBeaumontSampling.wave_eq, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring
end
end GoldbachBeaumontLocalBessel
end
end
section
section
open Finset MeasureTheory Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc
namespace ThinWindowMinor
noncomputable section
def poly (I : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ I, (w i : ℂ) * phase ((i : ℝ) * t)
def coeff (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) f (n : ℤ)
theorem coeff_integral (f : ℝ → ℂ) (n : ℕ) :
    coeff f n = ∫ t in (0 : ℝ)..1, f t * phase (-(n : ℝ)*t) := by
  rw [coeff, fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [smul_eq_mul, fourier_coe_apply]
  rw [mul_comm]
  congr 2
  dsimp [phase]
  push_cast
  ring
private theorem integral_mode (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm, phase]
  · let a : ℂ := (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have ha : a ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm)
      (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
    have hexp (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (a * (t : ℂ)) := by
      unfold phase a; push_cast; congr 1; ring
    have hend : Complex.exp a = 1 := Complex.exp_int_mul_two_pi_mul_I m
    simp_rw [hexp]
    rw [integral_exp_mul_complex ha]
    simp [hm, hend]
theorem product_coefficient (I : Finset ℕ) (u v : ℕ → ℝ) {N n : ℕ} (hn : n ≤ N) :
    coeff (fun t => poly I u t * poly (range (N+1)) v t) n =
      ((∑ i ∈ I.filter (fun i => i ≤ n), u i * v (n-i) : ℝ) : ℂ) := by
  rw [coeff_integral]
  let freq := fun i j : ℕ => (i : ℤ) + j - n
  let term := fun (i j : ℕ) (t : ℝ) => (u i : ℂ) * v j * phase ((freq i j : ℝ) * t)
  have expand (t : ℝ) :
      poly I u t * poly (range (N+1)) v t * phase (-(n:ℝ)*t) =
        ∑ i ∈ I, ∑ j ∈ range (N+1), term i j t := by
    unfold poly
    rw [sum_mul_sum, sum_mul]
    apply sum_congr rfl; intro i _
    rw [sum_mul]
    apply sum_congr rfl; intro j _
    have shift : (i:ℝ)*t+(j:ℝ)*t+(-(n:ℝ))*t = ((freq i j):ℝ)*t := by
      dsimp [freq]; push_cast; ring
    dsimp only [term]
    rw [← shift, BulkCircle.phase_add, BulkCircle.phase_add]
    ring
  have hc (i j : ℕ) : Continuous (term i j) := by dsimp [term, phase]; fun_prop
  have row (i : ℕ) :
      (∫ t in (0:ℝ)..1, ∑ j ∈ range (N+1), term i j t) =
        if i ≤ n then (u i : ℂ) * v (n-i) else 0 := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hc i j).intervalIntegrable 0 1)]
    by_cases hi : i ≤ n
    · have hm : n-i ∈ range (N+1) := mem_range.mpr (by omega)
      have hf (j : ℕ) : freq i j = 0 ↔ j = n-i := by dsimp [freq]; omega
      simp [hi, term, intervalIntegral.integral_const_mul, integral_mode, hf, mul_ite, hm]
    · have hf (j : ℕ) : freq i j ≠ 0 := by dsimp [freq]; omega
      simp only [term, intervalIntegral.integral_const_mul, integral_mode]
      simp [hi, hf]
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => hc i j)).intervalIntegrable 0 1)]
  simp_rw [row]
  rw [← sum_filter]
  push_cast
  rfl
end
end ThinWindowMinor
end
end
section
open Finset MeasureTheory
open GoldbachBeaumontLocalBessel (coeff poly poly_cont weighted_poly_energy coefficient_duality)
open GoldbachBeaumontSampling (wave series series_cont)
namespace GoldbachWindowFourier
theorem product_energy (H left : ℕ) (hH : 0 < H) (U V : ℝ → ℂ)
    (hU : Continuous U) (hV : Continuous V) {E : ℝ} (hE : 0 < E)
    (cells : ∀ j < H, (∫ t in ((j : ℝ)/H)..(((j : ℝ)+1)/H), ‖V t‖ ^ 2) ≤ E) :
    (∑ n ∈ Icc left (left + H), ‖coeff (fun t => U t * V t) n‖ ^ 2) ≤
      (2 * (1 + 4 * Real.pi) * (H : ℝ) * E) * (∫ t in (0 : ℝ)..1, ‖U t‖ ^ 2) := by
  let f : ℝ → ℂ := fun t => U t * V t * (starRingEnd ℂ) (wave left t)
  have hwave : Continuous (wave left) := by
    unfold GoldbachBeaumontSampling.wave
    fun_prop
  have hf : Continuous f := (hU.mul hV).mul (Complex.continuous_conj.comp hwave)
  let T := poly H (coeff f)
  let Z : ℝ := ∑ k ∈ range (H + 1), ‖coeff f k‖ ^ 2
  let D := 2 * (1 + 4 * Real.pi) * (H : ℝ) * E
  have hD : 0 < D := by dsimp [D]; positivity
  have hZ : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  have hT : Continuous T := poly_cont ..
  have norms (t : ℝ) : ‖f t‖ = ‖U t‖ * ‖V t‖ := by
    simp only [f, norm_mul, Complex.norm_conj, GoldbachBeaumontLocalBessel.wave_norm, mul_one]
  have first : Z ≤ ∫ t in (0 : ℝ)..1, ‖U t‖ * ‖V t‖ * ‖T t‖ := by
    have eq := coefficient_duality H f (hf.intervalIntegrable 0 1)
    calc
      Z = ‖(Z : ℂ)‖ := by simp [abs_of_nonneg hZ]
      _ = ‖∫ t in (0 : ℝ)..1, f t * (starRingEnd ℂ) (T t)‖ := by rw [eq]
      _ ≤ ∫ t in (0 : ℝ)..1, ‖f t * (starRingEnd ℂ) (T t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = _ := by simp only [norm_mul, Complex.norm_conj, norms]
  have sampling : (∫ t in (0 : ℝ)..1, ‖V t‖ ^ 2 * ‖T t‖ ^ 2) ≤ D * Z := by
    have h := weighted_poly_energy hH (coeff f) (fun t => ‖V t‖ ^ 2) E
      (fun _ => sq_nonneg _) hE.le ((hV.norm.pow 2).intervalIntegrable) cells
    exact h.trans_eq (by dsimp [D, Z]; ring)
  have young (t : ℝ) : 2 * D * (‖U t‖ * ‖V t‖ * ‖T t‖) ≤
      D ^ 2 * ‖U t‖ ^ 2 + ‖V t‖ ^ 2 * ‖T t‖ ^ 2 := by
    nlinarith only [sq_nonneg (D * ‖U t‖ - ‖V t‖ * ‖T t‖)]
  have iu := ((hU.norm.pow 2).intervalIntegrable (μ := volume) 0 1).const_mul (D^2)
  have iv := ((hV.norm.pow 2).mul (hT.norm.pow 2)).intervalIntegrable (μ := volume) 0 1
  have iuv := (((hU.norm.mul hV.norm).mul hT.norm).intervalIntegrable (μ := volume) 0 1).const_mul (2*D)
  have hyoung := intervalIntegral.integral_mono (by norm_num : (0 : ℝ) ≤ 1) iuv (iu.add iv) young
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add iu iv,
    intervalIntegral.integral_const_mul] at hyoung
  have h2 := mul_le_mul_of_nonneg_left first (by positivity : 0 ≤ 2 * D)
  simp only [Pi.mul_apply, Pi.pow_apply] at hyoung
  have total : Z ≤ D * (∫ t in (0 : ℝ)..1, ‖U t‖ ^ 2) := by
    apply (mul_le_mul_iff_right₀ hD).mp
    nlinarith only [h2, hyoung, sampling]
  have shift (k : ℕ) : coeff f k = coeff (fun t => U t * V t) (left + k) := by
    unfold GoldbachBeaumontLocalBessel.coeff
    apply intervalIntegral.integral_congr
    intro t _
    simp only [f, GoldbachBeaumontLocalBessel.wave_add, map_mul]
    ring
  have sumshift : (∑ n ∈ Icc left (left + H), ‖coeff (fun t => U t * V t) n‖ ^ 2) = Z := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [show left + H + 1 - left = H + 1 by omega, Z, shift]
  exact sumshift.trans_le total
private theorem series_eq_poly (N : ℕ) (b : ℕ → ℝ) :
    series N b = ThinWindowMinor.poly (range (N+1)) b := by
  funext t
  simp only [GoldbachBeaumontSampling.series, ThinWindowMinor.poly, GoldbachBeaumontSampling.wave_eq]
  rfl
private theorem product_coefficient (a d : ℕ → ℝ) {y n : ℕ} (hn : n ≤ y) :
    coeff (fun t => series y a t * series y d t) n =
      ((∑ p ∈ range (n + 1), a p * d (n-p) : ℝ) : ℂ) := by
  have h := ThinWindowMinor.product_coefficient (range (y+1)) a d hn
  have range_eq : (range (y+1)).filter (fun i => i ≤ n) = range (n+1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [range_eq, ThinWindowMinor.coeff_integral] at h
  simp only [series_eq_poly, GoldbachBeaumontLocalBessel.coeff, GoldbachBeaumontLocalBessel.conj_wave]
  exact h
theorem convolution_error_of_cells (a ν Tplus : ℕ → ℝ) {y H : ℕ} (hH : 0 < H)
    (hHy : H ≤ y) {E : ℝ} (hE : 0 < E)
    (cells : ∀ j < H, (∫ t in ((j : ℝ)/H)..(((j : ℝ)+1)/H),
      ‖series y (fun k => Tplus k - ν k) t‖ ^ 2) ≤ E) :
    (∑ n ∈ Icc (y-H) y,
      ((∑ p ∈ range (n+1), a p * Tplus (n-p)) -
       (∑ p ∈ range (n+1), a p * ν (n-p))) ^ 2)
      ≤ (2 * (1 + 4 * Real.pi) * (H : ℝ) * E) * ∑ k ∈ range (y+1), (a k) ^ 2 := by
  let d := fun k => Tplus k - ν k
  have h := product_energy H (y-H) hH (series y a) (series y d)
    (series_cont ..) (series_cont ..) hE cells
  rw [Nat.sub_add_cancel hHy, GoldbachBeaumontSampling.energy] at h
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro n hn
  rw [product_coefficient a d (mem_Icc.mp hn).2]
  simp only [d, mul_sub, sum_sub_distrib, Complex.norm_real, Real.norm_eq_abs, sq_abs]
theorem convolution_error_of_arcs (a ν Tplus : ℕ → ℝ) {y H : ℕ} (hH : 0 < H)
    (hHy : H ≤ y) {r E : ℝ} (hr : 1 / (H : ℝ) ≤ r) (hE : 0 < E)
    (arcs : ∀ α : ℝ, (∫ b in (-r)..r,
      ‖series y ν (α + b) - series y Tplus (α + b)‖ ^ 2) ≤ E) :
    (∑ n ∈ Icc (y-H) y,
      ((∑ p ∈ range (n+1), a p * Tplus (n-p)) -
       (∑ p ∈ range (n+1), a p * ν (n-p))) ^ 2)
      ≤ (2 * (1 + 4 * Real.pi) * (H : ℝ) * E) * ∑ k ∈ range (y+1), (a k) ^ 2 := by
  apply convolution_error_of_cells a ν Tplus hH hHy hE
  intro j _
  let F := fun t => ‖series y ν t - series y Tplus t‖ ^ 2
  have hF : Continuous F := ((series_cont y ν).sub (series_cont y Tplus)).norm.pow 2
  have eqF (t : ℝ) : ‖series y (fun k => Tplus k - ν k) t‖ ^ 2 = F t := by
    simp only [F, GoldbachBeaumontSampling.series, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
    rw [norm_sub_rev]
  simp_rw [eqF]
  let l := (j : ℝ) / H
  have hr0 : 0 ≤ r := (by positivity : 0 ≤ 1 / (H : ℝ)).trans hr
  calc
    _ ≤ ∫ t in (l + -r)..(l + r), F t :=
      intervalIntegral.integral_mono_interval (by dsimp [l]; linarith)
        (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg H))
        (by dsimp [l]; rw [add_div]; exact add_le_add le_rfl hr)
        (ae_of_all _ fun t => sq_nonneg _) (hF.intervalIntegrable _ _)
    _ = ∫ b in (-r)..r, F (l+b) := (intervalIntegral.integral_comp_add_left F l).symm
    _ ≤ E := arcs l
theorem convolution_error_of_supported_arcs (a ν Tplus : ℕ → ℝ)
    {M y H : ℕ} (hM : M ≤ y) (hH : 0 < H) (hHy : H ≤ y)
    (tail : ∀ k, M < k → ν k = Tplus k) {r E : ℝ} (hr : 1 / (H : ℝ) ≤ r) (hE : 0 < E)
    (arcs : ∀ α : ℝ, (∫ b in (-r)..r,
      ‖series M ν (α+b) - series M Tplus (α+b)‖ ^ 2) ≤ E) :
    (∑ n ∈ Icc (y-H) y,
      ((∑ p ∈ range (n+1), a p * Tplus (n-p)) -
       (∑ p ∈ range (n+1), a p * ν (n-p))) ^ 2)
      ≤ (2 * (1 + 4 * Real.pi) * (H : ℝ) * E) * ∑ k ∈ range (y+1), (a k) ^ 2 := by
  have trunc (t : ℝ) : series y ν t - series y Tplus t =
      series M ν t - series M Tplus t := by
    simp only [GoldbachBeaumontSampling.series, ← sum_sub_distrib]
    symm
    apply sum_subset (range_mono (by omega : M + 1 ≤ y + 1))
    intro k _ hk
    have hMk : M < k := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hk
    rw [tail k hMk, sub_self]
  apply convolution_error_of_arcs a ν Tplus hH hHy hr hE
  intro α
  simpa only [trunc] using arcs α
end GoldbachWindowFourier
end
section
open Finset Filter MeasureTheory
open ActualScaleBudget (Y H lower upper)
open GoldbachSieveTransfer (conv exceptions)
open GoldbachUpperModel (model)
open PositiveModelFloor (primeLogOn)
open GoldbachBeaumontSampling (series)
namespace GoldbachAnalyticClosure
noncomputable def cutoff (x : ℕ) (B : ℝ) : ℕ := ⌊Real.log (Y x : ℝ) ^ B⌋₊
def supportedArcs (x Q : ℕ) (B C c level : ℝ) (ν : ℕ → ℝ) : Prop :=
  ∀ α : ℝ, (∫ t in (-(1 / (H x : ℝ)))..(1 / (H x : ℝ)),
    ‖series (2*Y x) ν (α+t) - series (2*Y x) (model c level Q (Y x)) (α+t)‖ ^ 2) ≤
    C * c^2 * (Y x : ℝ) / Real.log (x : ℝ)^B
def SmallArcInput : Prop :=
  ∀ B₀ : ℝ, 0 < B₀ → ∃ B C : ℝ, B₀ ≤ B ∧ 0 < C ∧
    ∀ᶠ x : ℕ in atTop, ∃ (c level : ℝ) (ν : ℕ → ℝ), 0 < c ∧
      (∀ k, ¬k.Prime → ν k ≤ 0) ∧ (∀ k, 2*Y x < k → ν k = 0) ∧
      supportedArcs x (cutoff x B) B C c level ν
def goodFloor (x W Q : ℕ) (A η c level : ℝ) : Prop :=
  ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ 4 * (H x : ℝ) / Real.log (x : ℝ)^A ∧
    ∀ n ∈ Icc (x-H x) x, 4 ≤ n → Even n → n ∉ bad →
      c * η * ((upper x-lower x : ℕ) : ℝ) / (2 * (W.totient : ℝ)) ≤
        conv (primeLogOn (lower x) (upper x)) (model c level Q (Y x)) n
theorem eventually_block_geometry :
    ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) ∧ 0 < H x ∧ 2*Y x ≤ x ∧
      2*H x ≤ Y x ∧ Y x ≤ 2 * (upper x - lower x) := by
  have lift := tendsto_natCast_atTop_atTop (R := ℝ)
  have grow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13/25 - 209/3600)).comp lift).eventually_ge_atTop 4
  filter_upwards [grow, (Real.tendsto_log_atTop.comp lift).eventually_ge_atTop 1,
    ActualScaleBudget.eventually_window_budget 0, eventually_ge_atTop (1 : ℕ)] with x hg hlog hroom hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hab : (x : ℝ)^(13/25 : ℝ) =
      (x : ℝ)^(209/3600 : ℝ) * (x : ℝ)^(13/25-209/3600 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have hHpos : 1 ≤ H x := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hx1 (by norm_num))
  have hHreal : (H x : ℝ) ≤ (x : ℝ)^(209/3600 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hYreal : (x : ℝ)^(13/25 : ℝ) < (Y x : ℝ)+1 := Nat.lt_floor_add_one _
  have h4 : 4 * (x : ℝ)^(209/3600 : ℝ) ≤ (x : ℝ)^(13/25 : ℝ) := by
    rw [hab, mul_comm]
    exact mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hx0.le _)
  have hHy : 2 * H x ≤ Y x := by
    have hh : (1 : ℝ) ≤ H x := by exact_mod_cast hHpos
    exact_mod_cast (show 2 * (H x : ℝ) ≤ Y x by linarith only [hh, hHreal, hYreal, h4])
  have hspace : 2 * Y x ≤ x := by
    have hs := hroom.2.2.1
    unfold lower at hs
    omega
  refine ⟨hlog, hHpos, hspace, hHy, ?_⟩
  unfold upper lower
  omega
theorem primeLogOn_square_sum (l u x : ℕ) (hux : u ≤ x) :
    (∑ k ∈ range (x+1), (primeLogOn l u k)^2) ≤ ((u-l : ℕ) : ℝ) * (Real.log x)^2 := by
  classical
  calc
    _ = ∑ k ∈ Ico l u, (primeLogOn l u k)^2 := by
      symm
      apply sum_subset
      · intro k hk
        exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Ico.mp hk).2.le.trans hux))
      · intro k _ hk
        simp [primeLogOn, hk]
    _ ≤ ∑ _k ∈ Ico l u, (Real.log x)^2 := by
      refine sum_le_sum fun k hk ↦ ?_
      by_cases hp : k.Prime
      · simp only [primeLogOn, hk, hp, and_self, ite_true]
        exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hp.one_le))
          (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (mem_Ico.mp hk).2.le.trans hux)) _
      · simpa [primeLogOn, hp] using sq_nonneg (Real.log (x : ℝ))
    _ = _ := by simp
private theorem log_budget {L W d A B : ℝ} (hL : 1 ≤ L) (hW : 0 ≤ W)
    (hWd : W ≤ L^d) (hB : A+2+2*d ≤ B) : L^A * L^2 * W^2 ≤ L^B := by
  have hpos : 0 < L := by linarith
  calc
    _ ≤ L^A * L^2 * (L^d)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW hWd 2) (by positivity)
    _ = L^(A+2+2*d) := by
      rw [Real.rpow_add hpos, Real.rpow_add hpos, mul_comm (2:ℝ) d,
        Real.rpow_mul hpos.le, Real.rpow_two, Real.rpow_two]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL hB
private theorem absorb_energy {K T C c η y j L φ A B : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hη : 0 < η) (_hy : 0 ≤ y) (hj : 0 ≤ j) (hyj : y ≤ 2*j)
    (hL : 0 < L) (hφ : 0 < φ) (hloss : L^A * L^2 * φ^2 ≤ L^B) :
    (2*K*T*(C*c^2*y/L^B)) * (j*L^2) ≤
      (16*K*C/η^2)*T/L^A * (c*η*j/(2*φ))^2 := by
  have hP := Real.rpow_pos_of_pos hL A
  have hS := Real.rpow_pos_of_pos hL B
  have hratio : L^2 / L^B ≤ 1 / (L^A * φ^2) := by
    apply (div_le_div_iff₀ hS (mul_pos hP (sq_pos_of_pos hφ))).mpr
    linarith only [hloss, show L^2 * (L^A * φ^2) = L^A * L^2 * φ^2 by ring]
  calc
    _ = (2*K*T*C*c^2*j)*y*(L^2/L^B) := by ring
    _ ≤ (2*K*T*C*c^2*j)*(2*j)*(1/(L^A*φ^2)) := by gcongr
    _ = _ := by field_simp [hP.ne', hφ.ne', hη.ne']; ring
theorem backward_count_from_arcs (A d B C η : ℝ) (hA : 0 < A) (hd : 0 ≤ d)
    (hB : A+2+2*d ≤ B) (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, ∀ (W Q : ℕ), 0 < W → (W : ℝ) ≤ Real.log (x : ℝ)^d →
      ∀ (c level : ℝ) (ν : ℕ → ℝ), 0 < c → (∀ k, ¬k.Prime → ν k ≤ 0) →
      (∀ k, 2*Y x < k → ν k = 0) → supportedArcs x Q B C c level ν → goodFloor x W Q A η c level →
      ((exceptions x (H x)).card : ℝ) ≤
        (4 + 16*(1+4*Real.pi)*C/η^2) * (H x : ℝ) / Real.log (x : ℝ)^A := by
  filter_upwards [eventually_block_geometry] with x hgeo
  obtain ⟨hlog, hH, h2Y, hHY, hYJ⟩ := hgeo
  intro W Q hW hWd c level ν hc hν htail harc hfloor
  obtain ⟨bad, hbad, hgood⟩ := hfloor
  let L := Real.log (x : ℝ)
  let j : ℝ := ((upper x-lower x : ℕ) : ℝ)
  let φ : ℝ := W.totient
  let a := primeLogOn (lower x) (upper x)
  let Tplus := model c level Q (Y x)
  let τ := c*η*j/(2*φ)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hlog
  have hφ : 0 < φ := by dsimp only [φ]; exact_mod_cast Nat.totient_pos.mpr hW
  have hj : 0 < j := by
    have hj' : 0 < upper x - lower x := by omega
    dsimp only [j]
    exact_mod_cast hj'
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hY : 0 < (Y x : ℝ) := by exact_mod_cast (show 0 < Y x by omega)
  have hBpos : 0 < B := by linarith only [hA, hd, hB]
  have hE : 0 < C*c^2*(Y x : ℝ)/L^B :=
    div_pos (by positivity) (zero_lt_one.trans_le (Real.one_le_rpow hlog hBpos.le))
  have htailEq (k : ℕ) (hk : 2*Y x < k) : ν k = Tplus k := by
    simp [Tplus, model, htail k hk, not_le.mpr hk]
  have hf := GoldbachWindowFourier.convolution_error_of_supported_arcs a ν Tplus h2Y hH
    (by omega) htailEq le_rfl hE harc
  have ha := primeLogOn_square_sum (lower x) (upper x) x (by unfold upper; omega)
  have he := GoldbachSieveTransfer.exceptions_mul_sq_le_one_error a ν Tplus x (H x) bad hτ.le
    (PositiveModelFloor.primeLogOn_nonneg _ _) (fun k hk ↦ by simp [a, primeLogOn, hk]) hν hgood
  have hφd : φ ≤ L^d := (by dsimp only [φ]; exact_mod_cast Nat.totient_le W : φ ≤ (W : ℝ)).trans hWd
  have habs := absorb_energy (K := 1+4*Real.pi) (T := (H x : ℝ)) (C := C) (c := c)
    (η := η) (y := (Y x : ℝ)) (j := j) (A := A) (B := B) (by positivity) (Nat.cast_nonneg _)
    hC.le hη hY.le hj.le (by dsimp only [j]; exact_mod_cast hYJ) hL hφ (log_budget hlog hφ.le hφd hB)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hτ)
  calc
    _ ≤ (bad.card : ℝ)*τ^2 + ∑ n ∈ Icc (x-H x) x, (conv a Tplus n-conv a ν n)^2 := he
    _ ≤ (4*(H x : ℝ)/L^A)*τ^2 + (2*(1+4*Real.pi)*(H x : ℝ)*(C*c^2*(Y x : ℝ)/L^B))*(j*L^2) := by
      refine add_le_add (mul_le_mul_of_nonneg_right hbad (sq_nonneg τ)) ?_
      exact hf.trans (mul_le_mul_of_nonneg_left ha (by positivity))
    _ ≤ (4*(H x : ℝ)/L^A)*τ^2 + (16*(1+4*Real.pi)*C/η^2)*(H x : ℝ)/L^A*τ^2 := by
      exact add_le_add le_rfl habs
    _ = _ := by change _ = (4+16*(1+4*Real.pi)*C/η^2)*(H x : ℝ)/L^A*τ^2; ring
end GoldbachAnalyticClosure
end
section
namespace B13NondividingResidueReductionProof
noncomputable section
open Finset ArithmeticFunction
open scoped Classical ComplexConjugate ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace DyadicMixedB4Geometric
def phase (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
end DyadicMixedB4Geometric
namespace DyadicMixedB4ArcGeometry
def numSet (q : ℕ) := (range (q+1)).filter (fun a => a.Coprime q)
end DyadicMixedB4ArcGeometry
namespace DyadicMixedB4ArcCenters
open DyadicMixedB4Geometric DyadicMixedB4ArcGeometry
def ramanujan (q : ℕ) (k : ℤ) : ℂ := ∑ a ∈ numSet q, phase ((k : ℝ) * ((a : ℝ) / q))
end DyadicMixedB4ArcCenters
namespace BombieriVinogradov.LargeSieve
theorem ratAbsLowerBound {D : Nat} (hD : 0 < D) {z : Rat}
    (hzden : z.den <= D) (hz : Ne z 0) :
    (1 : Real) / (D : Real) <= |(z : Real)| := by
  have hnumNat : 1 <= z.num.natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz))
  have hnum : (1 : Real) <= |(z.num : Real)| := by
    calc
      (1 : Real) <= (z.num.natAbs : Real) := by exact_mod_cast hnumNat
      _ = |(z.num : Real)| := by simp
  have hDReal : 0 < (D : Real) := by exact_mod_cast hD
  have hdenReal : 0 < (z.den : Real) := by exact_mod_cast z.den_pos
  have hrecip : (1 : Real) / (D : Real) <= 1 / (z.den : Real) := by
    gcongr
  calc
    (1 : Real) / (D : Real) <= 1 / (z.den : Real) := hrecip
    _ <= |(z.num : Real)| / (z.den : Real) := by gcongr
    _ = |(z : Real)| := by
      rw [Rat.cast_def, abs_div, abs_of_pos hdenReal]
theorem ratAbsSubLowerBound {Q : Nat} (hQ : 0 < Q) {x y : Rat}
    (hx : x.den <= Q) (hy : y.den <= Q) (hxy : Ne x y) :
    (1 : Real) / (Q : Real) ^ 2 <= |(x : Real) - (y : Real)| := by
  let z : Rat := x - y
  have hz : Ne z 0 := sub_ne_zero.mpr hxy
  have hden : z.den <= x.den * y.den :=
    Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
  have hdenQ : z.den <= Q ^ 2 := by
    calc
      z.den <= x.den * y.den := hden
      _ <= Q * Q := Nat.mul_le_mul hx hy
      _ = Q ^ 2 := by ring
  simpa [z, Nat.cast_pow] using
    ratAbsLowerBound (D := Q ^ 2) (Nat.pow_pos hQ) hdenQ hz
def ratCircleDistance (x y : Rat) : Real :=
  min |(x : Real) - (y : Real)| (1 - |(x : Real) - (y : Real)|)
theorem ratCircleSeparation {Q : Nat} (hQ : 0 < Q) {x y : Rat}
    (hx0 : 0 <= x) (hx1 : x < 1) (hy0 : 0 <= y) (hy1 : y < 1)
    (hxden : x.den <= Q) (hyden : y.den <= Q) (hxy : Ne x y) :
    (1 : Real) / (Q : Real) ^ 2 <= ratCircleDistance x y := by
  have hlinear := ratAbsSubLowerBound hQ hxden hyden hxy
  have hsub_lt_one : |x - y| < (1 : Rat) := by
    rw [abs_lt]
    constructor <;> linarith
  let w : Rat := 1 - |x - y|
  have hwpos : 0 < w := sub_pos.mpr hsub_lt_one
  have hwden : w.den <= Q ^ 2 := by
    have hxyden : (x - y).den <= Q ^ 2 := by
      apply Nat.le_trans
      · exact Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
      · simpa [pow_two] using Nat.mul_le_mul hxden hyden
    simpa [w] using hxyden
  have hcircular : (1 : Real) / (Q : Real) ^ 2 <= |(w : Real)| := by
    simpa only [Nat.cast_pow] using
      ratAbsLowerBound (D := Q ^ 2) (Nat.pow_pos hQ) hwden hwpos.ne'
  have hwcast : |(w : Real)| = 1 - |(x : Real) - (y : Real)| := by
    rw [abs_of_pos]
    · simp [w]
    · exact_mod_cast hwpos
  rw [ratCircleDistance, le_min_iff]
  exact And.intro hlinear (hwcast ▸ hcircular)
end BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.LargeSieve
def additivePhase (x : ℝ) : ℂ := circleMap 0 1 (2 * Real.pi * x)
theorem additivePhase_add (x y : ℝ) : additivePhase (x + y) = additivePhase x * additivePhase y := by
  dsimp [additivePhase]
  rw [circleMap_zero_mul, one_mul, mul_add]
theorem norm_additivePhase (x : ℝ) : ‖additivePhase x‖ = 1 := by
  simp [additivePhase, norm_circleMap_zero]
end BombieriVinogradov.LargeSieve
namespace DyadicMixedB4DualCharacter
theorem sum_natCast_range_eq_zmod {R : Type*} [AddCommMonoid R] {q : ℕ} [NeZero q] (f : ZMod q → R) :
    ∑ u ∈ range q, f (u : ZMod q) = ∑ z : ZMod q, f z := by
  apply sum_bij (s := range q) (t := (univ : Finset (ZMod q))) (fun u _ => (u : ZMod q))
  · simp
  · intro u uMember v vMember equal
    have valEqual := congrArg ZMod.val equal
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp uMember),
      Nat.mod_eq_of_lt (mem_range.mp vMember)] using valEqual
  · intro z _
    exact ⟨z.val, mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
  · intro u _
    rfl
end DyadicMixedB4DualCharacter
namespace DyadicMixedB4GaussLift
open BombieriVinogradov.LargeSieve DyadicMixedB4DualCharacter
theorem stdAddChar_nat_fraction {q : ℕ} [NeZero q] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod q) = additivePhase ((k : ℝ) / q) := by
  rw [← Int.cast_natCast k, ZMod.stdAddChar_coe]
  unfold additivePhase
  rw [circleMap_zero, Complex.ofReal_one, one_mul]
  push_cast
  congr 1
  ring
theorem stdAddChar_mul_nat_fraction {q : ℕ} [NeZero q] (k a : ℕ) :
    ZMod.stdAddChar ((k : ZMod q) * (a : ZMod q)) = additivePhase ((k : ℝ) * a / q) := by
  rw [← Nat.cast_mul, stdAddChar_nat_fraction, Nat.cast_mul]
set_option maxHeartbeats 600000 in
theorem sum_phase_fraction_eq_if_dvd {q : ℕ} [NeZero q] (k : ℕ) :
    (∑ a ∈ range q, additivePhase ((k : ℝ) * a / q)) = if q ∣ k then (q : ℂ) else 0 := by
  simp_rw [← stdAddChar_mul_nat_fraction]
  rw [sum_natCast_range_eq_zmod (fun z => ZMod.stdAddChar ((k : ZMod q) * z))]
  simp_rw [mul_comm (k : ZMod q)]
  rw [AddChar.sum_mulShift (k : ZMod q) (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  have zeroIff : (k : ZMod q) = 0 ↔ q ∣ k := by rw [ZMod.natCast_eq_zero_iff]
  by_cases divides : q ∣ k
  · simp [divides, zeroIff.mpr divides]
  · have nonzero : (k : ZMod q) ≠ 0 := fun zero => divides (zeroIff.mp zero)
    simp [divides, nonzero]
theorem gaussSum_as_fraction_sum {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (k : ℕ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (k : ZMod d)) =
      ∑ a ∈ range d, χ (a : ZMod d) * additivePhase ((k : ℝ) * a / d) := by
  unfold gaussSum
  rw [← sum_natCast_range_eq_zmod]
  simp_rw [AddChar.mulShift_apply, stdAddChar_mul_nat_fraction]
end DyadicMixedB4GaussLift
namespace DyadicMixedB4MoebiusGauss
open BombieriVinogradov.LargeSieve DyadicMixedB4GaussLift
def moebiusComplex (m : ℕ) : ℂ := (μ m : ℂ)
theorem moebius_coprime_indicator {M : ℕ} (MPositive : 0 < M) (u : ℕ) :
    (∑ e ∈ M.divisors.filter (fun e => e ∣ u), moebiusComplex e) =
      if u.Coprime M then (1 : ℂ) else 0 := by
  let g := u.gcd M
  have gPositive : 0 < g := Nat.gcd_pos_of_pos_right u MPositive
  have divisorsEquality : M.divisors.filter (fun e => e ∣ u) = g.divisors := by
    ext e
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨eDividesM, _⟩, eDividesU⟩
      exact ⟨Nat.dvd_gcd eDividesU eDividesM, gPositive.ne'⟩
    · rintro ⟨eDividesG, _⟩
      exact ⟨⟨eDividesG.trans (Nat.gcd_dvd_right u M), MPositive.ne'⟩,
        eDividesG.trans (Nat.gcd_dvd_left u M)⟩
  have convolution : (∑ e ∈ g.divisors, μ e) = (1 : ArithmeticFunction ℤ) g := by
    rw [← coe_mul_zeta_apply (f := μ), moebius_mul_coe_zeta]
  rw [divisorsEquality]
  simp_rw [moebiusComplex, ← Int.cast_sum, convolution]
  change (((1 : ArithmeticFunction ℤ) g : ℤ) : ℂ) = if g = 1 then (1 : ℂ) else 0
  by_cases one : g = 1
  · simp [one]
  · simp [one]
theorem changeLevel_nat_indicator {d M : ℕ} (dDivides : d ∣ M) (χ : DirichletCharacter ℂ d)
    (u : ℕ) : DirichletCharacter.changeLevel dDivides χ (u : ZMod M) =
      (if u.Coprime M then (1 : ℂ) else 0) * χ (u : ZMod d) := by
  by_cases coprime : u.Coprime M
  · rw [ite_eq_left coprime, one_mul]
    have same := DirichletCharacter.changeLevel_eq_cast_of_dvd χ dDivides (ZMod.unitOfCoprime u coprime)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast dDivides] at same
    exact same
  · rw [ite_eq_right coprime, zero_mul]
    exact MulChar.map_nonunit _ (fun unit => coprime ((ZMod.isUnit_iff_coprime u M).mp unit))
theorem sum_filter_dvd_range {R : Type*} [AddCommMonoid R] {e M : ℕ}
    (ePositive : 0 < e) (eDivides : e ∣ M) (F : ℕ → R) :
    (∑ u ∈ (range M).filter (fun u => e ∣ u), F u) = ∑ v ∈ range (M / e), F (e * v) := by
  have quotient : e * (M / e) = M := Nat.mul_div_cancel' eDivides
  symm
  apply sum_bij (s := range (M / e)) (t := (range M).filter (fun u => e ∣ u)) (fun v _ => e * v)
  · intro v vMember
    refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right e v⟩
    rw [← quotient]
    exact Nat.mul_lt_mul_of_pos_left (mem_range.mp vMember) ePositive
  · intro v _ w _ eq
    exact Nat.eq_of_mul_eq_mul_left ePositive eq
  · intro u uMember
    obtain ⟨uRange, v, h⟩ := mem_filter.mp uMember
    refine ⟨v, mem_range.mpr ?_, h.symm⟩
    have prodLt : e * v < e * (M / e) := h ▸ quotient.symm ▸ mem_range.mp uRange
    exact Nat.lt_of_mul_lt_mul_left prodLt
  · intro v _
    rfl
theorem sum_inducedGauss_moebius {d M : ℕ} [NeZero M] (dDivides : d ∣ M)
    (χ : DirichletCharacter ℂ d) (k : ℕ) :
    gaussSum (DirichletCharacter.changeLevel dDivides χ) (ZMod.stdAddChar.mulShift (k : ZMod M)) =
      ∑ e ∈ M.divisors, moebiusComplex e * χ (e : ZMod d) *
        (∑ v ∈ range (M / e), χ (v : ZMod d) * additivePhase ((k : ℝ) * v / ((M / e : ℕ) : ℝ))) := by
  rw [gaussSum_as_fraction_sum]
  calc
    _ = ∑ u ∈ range M, ∑ e ∈ M.divisors.filter (fun e => e ∣ u),
        moebiusComplex e * (χ (u : ZMod d) * additivePhase ((k : ℝ) * u / M)) := by
      refine sum_congr rfl fun u _ => ?_
      rw [changeLevel_nat_indicator, ← moebius_coprime_indicator (NeZero.pos M), mul_assoc, sum_mul]
    _ = ∑ e ∈ M.divisors, ∑ u ∈ (range M).filter (fun u => e ∣ u),
        moebiusComplex e * (χ (u : ZMod d) * additivePhase ((k : ℝ) * u / M)) := by
      simp_rw [sum_filter]
      exact sum_comm
    _ = _ := by
      refine sum_congr rfl fun e eMember => ?_
      have eDivides := (Nat.mem_divisors.mp eMember).1
      have ePositive := Nat.pos_of_mem_divisors eMember
      have eNonzero : (e : ℝ) ≠ 0 := by exact_mod_cast ePositive.ne'
      have MNonzero : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
      have quotientPositive : 0 < M / e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) eDivides) ePositive
      have quotientNonzero : ((M / e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast quotientPositive.ne'
      have quotient : (M : ℝ) = e * ((M / e : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' eDivides).symm
      rw [sum_filter_dvd_range ePositive eDivides, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have scales : (k : ℝ) * (e * v : ℕ) / M = (k : ℝ) * v / ((M / e : ℕ) : ℝ) := by
        push_cast
        rw [quotient]
        field_simp
      rw [scales, Nat.cast_mul, map_mul]
      ring
end DyadicMixedB4MoebiusGauss
namespace DyadicMixedB4Ramanujan
open DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters DyadicMixedB4Geometric
open DyadicMixedB4GaussLift DyadicMixedB4MoebiusGauss BombieriVinogradov.LargeSieve
theorem phase_eq_additivePhase (x : ℝ) : phase x = additivePhase x := by
  simp only [phase, additivePhase, circleMap_zero, Complex.ofReal_one, one_mul]
theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  have conjTwo : (starRingEnd ℂ) 2 = 2 := by
    simpa only [Nat.cast_ofNat] using (map_natCast (starRingEnd ℂ) 2)
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, conjTwo]
  ring
theorem numSet_eq_coprime_filter {q : ℕ} (qLower : 1 < q) :
    numSet q = (range q).filter (fun a => a.Coprime q) := by
  ext a
  simp only [numSet, mem_filter, mem_range]
  constructor
  · rintro ⟨upper, coprime⟩
    refine ⟨?_, coprime⟩
    by_contra! lower
    have equality : a = q := by omega
    subst a
    change q.gcd q = 1 at coprime
    rw [Nat.gcd_self] at coprime
    omega
  · rintro ⟨upper, coprime⟩
    exact ⟨upper.trans (Nat.lt_succ_self q), coprime⟩
theorem ramanujan_natural_gauss {q : ℕ} [NeZero q] (qLower : 1 < q) (k : ℕ) :
    ramanujan q (k : ℤ) = gaussSum (1 : DirichletCharacter ℂ q) (ZMod.stdAddChar.mulShift (k : ZMod q)) := by
  rw [ramanujan, numSet_eq_coprime_filter qLower, sum_filter, gaussSum_as_fraction_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Int.cast_natCast, phase_eq_additivePhase, mul_div_assoc]
  by_cases coprime : a.Coprime q
  · rw [ite_eq_left coprime, MulChar.one_apply ((ZMod.isUnit_iff_coprime a q).mpr coprime), one_mul]
  · rw [ite_eq_right coprime, MulChar.map_nonunit _ (fun unit => coprime ((ZMod.isUnit_iff_coprime a q).mp unit)), zero_mul]
theorem ramanujan_moebius {q : ℕ} [NeZero q] (qLower : 1 < q) (k : ℕ) :
    ramanujan q (k : ℤ) = ∑ e ∈ q.divisors,
      moebiusComplex e * if (q / e) ∣ k then ((q / e : ℕ) : ℂ) else 0 := by
  rw [ramanujan_natural_gauss qLower]
  have lifted := sum_inducedGauss_moebius (one_dvd q) (1 : DirichletCharacter ℂ 1) k
  rw [DirichletCharacter.changeLevel_one] at lifted
  rw [lifted]
  have oneValue (m : ℕ) : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    rw [Subsingleton.elim (m : ZMod 1) (1 : ZMod 1), map_one]
  refine sum_congr rfl fun e eMember => ?_
  have positive : 0 < q / e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) (Nat.mem_divisors.mp eMember).1)
    (Nat.pos_of_mem_divisors eMember)
  let : NeZero (q / e) := ⟨positive.ne'⟩
  simp only [oneValue, mul_one, one_mul, sum_phase_fraction_eq_if_dvd]
end DyadicMixedB4Ramanujan
open DyadicMixedB4ArcCenters
def standardRamanujan (q : ℕ) (k : ℤ) : ℂ := if q=1 then 1 else ramanujan q k
open DyadicMixedB4Geometric DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4MoebiusGauss
private def divisorMass (n : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun d => if d∣n then (d : ℂ) else 0,by split_ifs <;> simp⟩
theorem standard_ramanujan_moebius {q : ℕ} (hq : 0 < q) (n : ℕ) :
    standardRamanujan q (-(n : ℤ)) =
      ∑ e ∈ q.divisors, moebiusComplex e * if (q/e)∣n then ((q/e : ℕ) : ℂ) else 0 := by
  by_cases q1 : q=1
  · subst q
    simp [standardRamanujan,moebiusComplex]
  have q2 : 1 < q := by omega
  let _ : NeZero q := ⟨hq.ne'⟩
  have conjEq :
      ramanujan q (-(n : ℤ)) = (starRingEnd ℂ) (ramanujan q (n : ℤ)) := by
    simp only [ramanujan,Int.cast_neg,neg_mul,phase_neg,map_sum]
  rw [standardRamanujan,ite_eq_right q1,conjEq,ramanujan_moebius q2,map_sum]
  refine sum_congr rfl fun e _ => ?_
  unfold moebiusComplex
  by_cases d : (q/e)∣n <;> simp [d]
private theorem standard_ramanujan_eq_mul {q : ℕ} (hq : 0 < q) (n : ℕ) :
    standardRamanujan q (-(n : ℤ)) = ((μ : ArithmeticFunction ℂ)*divisorMass n) q := by
  rw [standard_ramanujan_moebius hq,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b =>
    (μ : ArithmeticFunction ℂ) a*divisorMass n b)]
  rfl
theorem sum_standard_ramanujan_divisors (n g : ℕ) :
    (∑ q ∈ g.divisors, standardRamanujan q (-(n : ℤ))) = if g∣n then (g : ℂ) else 0 := by
  calc
    _ = ∑ q ∈ g.divisors, ((μ : ArithmeticFunction ℂ)*divisorMass n) q :=
      sum_congr rfl fun q hq => standard_ramanujan_eq_mul (Nat.pos_of_mem_divisors hq) n
    _ = ((((μ : ArithmeticFunction ℂ)*divisorMass n)*ζ : ArithmeticFunction ℂ) g) := by rw [coe_mul_zeta_apply]
    _ = divisorMass n g := by
      rw [mul_comm (μ : ArithmeticFunction ℂ) (divisorMass n),mul_assoc,coe_moebius_mul_coe_zeta,mul_one]
    _ = _ := rfl
end
end B13NondividingResidueReductionProof
end
section
open Finset
open GoldbachUpperModel
open B13NondividingResidueReductionProof (standardRamanujan sum_standard_ramanujan_divisors)
namespace GoldbachModelSpectrum
noncomputable section
theorem theta_ramanujan {D : ℝ} (hD : 1 < D) (Q n : ℕ) :
    (theta D Q n : ℂ) = ∑ q ∈ range ⌈D⌉₊,
      (rationalDensity D Q q : ℂ) * standardRamanujan q (-(n : ℤ)) := by
  classical
  let P := Nat.primesLE Q
  let S := P.powerset.filter fun s => weight D s ≠ 0
  have repr : (theta D Q n : ℂ) = ∑ s ∈ S,
      (weight D s : ℂ) * (if s.prod id ∣ n then (1 : ℂ) else 0) := by
    rw [theta_divisor_expansion, Complex.ofReal_sum]
    dsimp only [S, P]
    rw [sum_filter]
    apply sum_congr rfl
    intro s _
    by_cases hw : weight D s = 0
    · rw [hw]
      split <;> simp
    · rw [ite_eq_left hw]
      by_cases hd : s.prod id ∣ n
      · simp only [ite_eq_left hd, mul_one]
      · simp only [ite_eq_right hd, Complex.ofReal_zero, mul_zero]
  rw [repr]
  simp only [rationalDensity, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro s hs
  let d := s.prod id
  have hsp := mem_powerset.mp (mem_filter.mp hs).1
  have hp (p : ℕ) (h : p ∈ s) : p.Prime := Nat.prime_of_mem_primesLE (hsp h)
  have hpos : 0 < d := prod_pos fun p h => (hp p h).pos
  have hlev : d < ⌈D⌉₊ := Nat.lt_ceil.mpr (divisor_below_level hD s hp (mem_filter.mp hs).2)
  have hset : (range ⌈D⌉₊).filter (fun q => q ∣ d) = d.divisors := by
    ext q
    simp only [mem_filter, mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨h, hpos.ne'⟩
    · rintro ⟨h, _⟩
      exact ⟨(Nat.le_of_dvd hpos h).trans_lt hlev, h⟩
  let b : ℂ := (weight D s : ℂ) / d
  calc
    _ = b * (if d ∣ n then (d : ℂ) else 0) := by
      by_cases hd : d ∣ n
      · change (weight D s : ℂ) * (if d ∣ n then 1 else 0) = b * (if d ∣ n then (d : ℂ) else 0)
        simp only [ite_eq_left hd, mul_one, b]
        exact (div_mul_cancel₀ _ (by exact_mod_cast hpos.ne' : (d : ℂ) ≠ 0)).symm
      · change (weight D s : ℂ) * (if d ∣ n then 1 else 0) = b * (if d ∣ n then (d : ℂ) else 0)
        simp [hd]
    _ = ∑ q ∈ d.divisors, b * standardRamanujan q (-(n:ℤ)) := by
      rw [← sum_standard_ramanujan_divisors, mul_sum]
    _ = _ := by
      rw [← hset, sum_filter]
      apply sum_congr rfl
      intro q _
      change (if q ∣ d then b * standardRamanujan q (-(n:ℤ)) else 0) =
        (↑(if q ∣ d then weight D s / (d : ℝ) else 0) : ℂ) * standardRamanujan q (-(n:ℤ))
      by_cases hd : q ∣ d <;> simp [hd, b]
end
end GoldbachModelSpectrum
end
section
open scoped BigOperators
theorem goldbach_geometric_sum_le_inv_twice_round_distance (θ : ℝ) (K : ℕ)
    (hθ : 0 < |θ - (round θ : ℝ)|) :
    ‖∑ j ∈ Finset.range K, Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      1 / (2 * |θ - (round θ : ℝ)|) := by
  let k : ℤ := round θ
  let d : ℝ := θ - (k : ℝ)
  let z : ℂ := Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)
  have hpos : 0 < |d| := hθ
  have habs : |d| ≤ 1 / 2 := abs_sub_round θ
  have hphase : z = Complex.exp (Complex.I * ((2 * Real.pi * d : ℝ) : ℂ)) := by
    have hsplit :
        (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) =
          Complex.I * ((2 * Real.pi * d : ℝ) : ℂ) +
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp [d]
      push_cast
      ring
    dsimp only [z]
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have harg : |Real.pi * d| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, show Real.pi / 2 = Real.pi * (1 / 2) by ring]
    exact mul_le_mul_of_nonneg_left habs Real.pi_pos.le
  have hsin : 2 * |d| ≤ |Real.sin (Real.pi * d)| := calc
    _ = 2 / Real.pi * |Real.pi * d| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_pos.ne']
    _ ≤ _ := Real.mul_abs_le_abs_sin harg
  have hdenom : 4 * |d| ≤ ‖z - 1‖ := by
    rw [hphase, Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [show (2 * Real.pi * d) / 2 = Real.pi * d by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hsin]
  have hunit : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hprod : ‖∑ j ∈ Finset.range K, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    calc
      _ ≤ ‖z ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hunit]
  have hscaled : ‖∑ j ∈ Finset.range K, z ^ j‖ * (4 * |d|) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hdenom (norm_nonneg _)).trans hprod
  have hterm (j : ℕ) :
      Complex.exp (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I) = z^j := by
    have he : (((2 * Real.pi * (j : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
      (j : ℂ) * ((((2 * Real.pi * θ : ℝ) : ℂ)) * Complex.I) := by
      push_cast
      ring
    simpa only [z, he] using Complex.exp_nat_mul
      ((((2 * Real.pi * θ : ℝ) : ℂ)) * Complex.I) j
  simp_rw [hterm]
  change ‖∑ j ∈ Finset.range K, z ^ j‖ ≤ 1 / (2 * |d|)
  apply (le_div_iff₀ (mul_pos (by norm_num) hpos)).2
  nlinarith only [hscaled]
end
section
open Finset MeasureTheory
open GoldbachBeaumontSampling (wave series)
namespace GoldbachSeparatedArcs
noncomputable section
def kernel (Y : ℕ) (t : ℝ) : ℂ := ∑ n ∈ Ioc Y (2*Y), wave n t
private theorem wave_cont (n : ℕ) : Continuous (wave n) := by
  unfold GoldbachBeaumontSampling.wave
  fun_prop
theorem kernel_cont (Y : ℕ) : Continuous (kernel Y) :=
  continuous_finsetSum _ (fun n _ => wave_cont n)
private theorem wave_periodic (n : ℕ) : Function.Periodic (wave n) 1 := by
  intro t
  simp only [GoldbachBeaumontSampling.wave_eq]
  have e : (((2 * Real.pi * ((n:ℝ)*(t+1)) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * ((n:ℝ)*t) : ℝ) : ℂ) * Complex.I) +
      (n:ℂ) * (2 * (Real.pi:ℂ) * Complex.I) := by push_cast; ring
  rw [e, Complex.exp_add]
  have h := Complex.exp_int_mul_two_pi_mul_I (n:ℤ)
  simp only [Int.cast_natCast] at h
  rw [h, mul_one]
theorem kernel_periodic (Y : ℕ) : Function.Periodic (kernel Y) 1 := by
  intro t
  apply sum_congr rfl
  intro n _
  exact wave_periodic n t
private theorem kernel_norm (Y : ℕ) (t : ℝ) :
    ‖kernel Y t‖ = ‖∑ n ∈ range Y, wave n t‖ := by
  unfold kernel
  rw [← Finset.Ico_succ_succ_eq_Ioc]
  change ‖∑ n ∈ Ico (Y+1) (2*Y+1), wave n t‖ = _
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [show 2*Y+1-(Y+1) = Y by omega, GoldbachBeaumontLocalBessel.wave_add, ← mul_sum,
    norm_mul, GoldbachBeaumontLocalBessel.wave_norm, one_mul]
theorem kernel_far {g : ℝ} (hg : 0 < g) (Y : ℕ) (x : ℝ)
    (dist : g ≤ |x - (round x : ℝ)|) : ‖kernel Y x‖ ≤ 1 / g := by
  rw [kernel_norm]
  have h := goldbach_geometric_sum_le_inv_twice_round_distance x Y (hg.trans_le dist)
  calc
    _ ≤ 1 / (2*|x - (round x : ℝ)|) := by
      simpa only [GoldbachBeaumontSampling.wave_eq, mul_assoc] using h
    _ ≤ _ := one_div_le_one_div_of_le hg (by linarith)
theorem kernel_arc_energy (Y : ℕ) (a b : ℝ) (hab : a ≤ b) (hlen : b ≤ a+1) :
    (∫ t in a..b, ‖kernel Y t‖^2) ≤ Y := by
  have full : (∫ t in (0:ℝ)..1, ‖kernel Y t‖^2) = Y := by
    cases Y with
    | zero => simp [kernel, Finset.Ioc_self]
    | succ k =>
      have h := GoldbachBeaumontSampling.energy k (fun _ => 1)
      simpa only [kernel_norm, GoldbachBeaumontSampling.series, Complex.ofReal_one,
        one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] using h
  have per : Function.Periodic (fun t => ‖kernel Y t‖^2) 1 := by
    intro t
    simp only [(kernel_periodic Y) t]
  calc
    _ ≤ ∫ t in a..a+1, ‖kernel Y t‖^2 :=
      intervalIntegral.integral_mono_interval le_rfl hab hlen (ae_of_all _ fun _ => sq_nonneg _)
        ((kernel_cont Y).norm.pow 2 |>.intervalIntegrable a (a+1))
    _ = ∫ t in (0:ℝ)..1, ‖kernel Y t‖^2 := by simpa using per.intervalIntegral_add_eq a 0
    _ = _ := full
theorem separated_energy {ι : Type*} (S : Finset ι) (freq : ι → ℝ) (c : ι → ℂ)
    (Y : ℕ) {g E r : ℝ} (hg : 0 < g) (hE : 0 ≤ E) (hr : 0 ≤ r) (hrg : r ≤ g)
    (hlen : 2*r ≤ 1) (hb : ∀ j ∈ S, ‖c j‖ ≤ E)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k : ℤ, 4*g ≤ |freq i-freq j-k|)
    (α : ℝ) :
    (∫ t in (α-r)..(α+r), ‖∑ j ∈ S, c j * kernel Y (t-freq j)‖^2) ≤
      2*E^2*(Y:ℝ) + (2*r)*2*((S.card:ℝ)*E/g)^2 := by
  classical
  let near := S.filter fun j => ∃ m : ℤ, |α - freq j - m| < 2*g
  let far := S \ near
  have hnear : near ⊆ S := filter_subset _ _
  have unique (i : ι) (hi : i ∈ near) (j : ι) (hj : j ∈ near) : i = j := by
    by_contra neq
    obtain ⟨hiS, m, hm⟩ := mem_filter.mp hi
    obtain ⟨hjS, n, hn⟩ := mem_filter.mp hj
    have lower := sep i hiS j hjS neq (n-m)
    have tri := abs_sub (α - freq j - n) (α - freq i - m)
    rw [Int.cast_sub] at lower
    rw [show α - freq j - (n:ℝ) - (α - freq i - m) =
        freq i-freq j-((n:ℝ)-m) by ring] at tri
    linarith
  let U := fun t : ℝ => ∑ i ∈ near, c i * kernel Y (t-freq i)
  let V := fun t : ℝ => ∑ i ∈ far, c i * kernel Y (t-freq i)
  have ucont : Continuous U := continuous_finsetSum _ (fun i _ =>
    continuous_const.mul ((kernel_cont Y).comp (continuous_id.sub continuous_const)))
  have nearInt : (∫ t in (α-r)..(α+r), ‖U t‖^2) ≤ E^2*(Y:ℝ) := by
    by_cases hn : near.Nonempty
    · obtain ⟨j, hj⟩ := hn
      have eq : near = {j} := by
        ext i
        simp only [mem_singleton]
        exact ⟨fun hi => unique i hi j hj, fun h => h ▸ hj⟩
      have kern := kernel_arc_energy Y (α-r-freq j) (α+r-freq j) (by linarith) (by linarith)
      have trans : (∫ t in (α-r)..(α+r), ‖kernel Y (t-freq j)‖^2) ≤ Y := by
        convert kern using 1
        exact intervalIntegral.integral_comp_sub_right (fun t => ‖kernel Y t‖^2) (freq j)
      simp only [U, eq, sum_singleton, norm_mul, mul_pow, intervalIntegral.integral_const_mul]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hb j (hnear hj)) 2) trans
        (intervalIntegral.integral_nonneg_of_forall (by linarith) (fun t => sq_nonneg _)) (sq_nonneg _)
    · simp [U, not_nonempty_iff_eq_empty.mp hn]
      positivity
  have vbound (t : ℝ) (ht : t ∈ Set.Icc (α-r) (α+r)) :
      ‖V t‖ ≤ (S.card:ℝ)*E/g := by
    have tdist : |α-t| ≤ r := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    calc
      _ ≤ ∑ i ∈ far, ‖c i * kernel Y (t-freq i)‖ := norm_sum_le ..
      _ ≤ ∑ _i ∈ far, E/g := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hiS, hiN⟩ := mem_sdiff.mp hi
        have away : 2*g ≤ |α-freq i-(round (t-freq i):ℝ)| := by
          apply le_of_not_gt
          exact fun h => hiN (mem_filter.mpr ⟨hiS, _, h⟩)
        have tr := abs_add_le (α-t) (t-freq i-(round (t-freq i):ℝ))
        rw [show α-t+(t-freq i-(round (t-freq i):ℝ))=α-freq i-(round (t-freq i):ℝ) by ring] at tr
        have dist : g ≤ |t-freq i-(round (t-freq i):ℝ)| := by linarith
        rw [norm_mul]
        simpa only [one_div, div_eq_mul_inv, one_mul] using
          mul_le_mul (hb i hiS) (kernel_far hg Y _ dist) (norm_nonneg _) hE
      _ = (far.card:ℝ)*(E/g) := by simp
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (sdiff_subset : far ⊆ S))
          (div_nonneg hE hg.le)
  let T := fun t : ℝ => ∑ j ∈ S, c j * kernel Y (t-freq j)
  have tcont : Continuous T := continuous_finsetSum _ (fun i _ =>
    continuous_const.mul ((kernel_cont Y).comp (continuous_id.sub continuous_const)))
  have split (t : ℝ) : T t = U t + V t := by
    dsimp only [T, U, V, far]
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hnear]
  have ub (t : ℝ) (ht : t ∈ Set.Icc (α-r) (α+r)) : ‖T t‖^2 ≤ 2*‖U t‖^2 + 2*((S.card:ℝ)*E/g)^2 := by
    have hn := (norm_add_le (U t) (V t)).trans (add_le_add le_rfl (vbound t ht))
    rw [split]
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith only [hs, sq_nonneg (‖U t‖-(S.card:ℝ)*E/g)]
  have intU := ((ucont.norm.pow 2).intervalIntegrable (μ := volume) (α-r) (α+r)).const_mul 2
  have intC := intervalIntegrable_const (μ := volume) (a := α-r) (b := α+r)
    (c := 2*((S.card:ℝ)*E/g)^2)
  have hu := intervalIntegral.integral_mono_on (by linarith : α-r≤α+r)
    ((tcont.norm.pow 2).intervalIntegrable _ _) (intU.add intC) ub
  rw [intervalIntegral.integral_add intU intC, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hu
  simp only [Pi.pow_apply, smul_eq_mul] at hu
  change (∫ t in (α-r)..(α+r), ‖T t‖^2) ≤ _
  linarith only [hu, nearInt]
end
end GoldbachSeparatedArcs
end
section
open Finset MeasureTheory
open GoldbachUpperModel GoldbachModelSpectrum GoldbachSeparatedArcs
open GoldbachBeaumontSampling (wave)
open B13NondividingResidueReductionProof
open B13NondividingResidueReductionProof (standardRamanujan)
namespace GoldbachModelArcs
noncomputable section
def fractions (N : ℕ) : Finset (ℕ × ℕ) :=
  ((range N) ×ˢ (range N)).filter fun i => i.2 < i.1 ∧ i.2.Coprime i.1
def frequency (i : ℕ × ℕ) : ℝ := (i.2 : ℝ) / i.1
def coefficient (D : ℝ) (Q q : ℕ) : ℝ :=
  normalizer Q * rationalDensity D Q q -
    (if q ≤ Q then (ArithmeticFunction.moebius q : ℝ) / q.totient else 0)
def difference (D : ℝ) (Q n : ℕ) : ℂ :=
  (normalizer Q : ℂ) * (theta D Q n : ℂ) -
    ∑ q ∈ range (Q+1), (((ArithmeticFunction.moebius q : ℝ) / q.totient : ℝ) : ℂ) *
      standardRamanujan q (-(n:ℤ))
private theorem frac_mem {N : ℕ} {i : ℕ × ℕ} (hi : i ∈ fractions N) :
    0 < i.1 ∧ i.1 < N ∧ i.2 < i.1 ∧ i.2.Coprime i.1 := by
  obtain ⟨hp, ha, hc⟩ := mem_filter.mp hi
  exact ⟨Nat.zero_lt_of_lt ha, mem_range.mp (mem_product.mp hp).1, ha, hc⟩
private theorem rat_info {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    ((a:ℚ)/q).den = q ∧ ((a:ℚ)/q).num = (a:ℤ) := by
  have hqi : (0:ℤ) < q := by exact_mod_cast hq
  have hci : (a:ℤ).natAbs.Coprime (q:ℤ).natAbs := by exact ha
  constructor
  · apply Int.ofNat_inj.mp
    simpa using Rat.den_div_eq_of_coprime hqi hci
  · simpa using Rat.num_div_eq_of_coprime hqi hci
private theorem fraction_separation {N : ℕ} (hN : 0 < N) {i j : ℕ × ℕ}
    (hi : i ∈ fractions N) (hj : j ∈ fractions N) (hne : i ≠ j) (k : ℤ) :
    1 / (N:ℝ)^2 ≤ |frequency i-frequency j-k| := by
  have hi' := frac_mem hi
  have hj' := frac_mem hj
  let x : ℚ := (i.2:ℚ)/i.1
  let y : ℚ := (j.2:ℚ)/j.1
  have xi := rat_info hi'.1 hi'.2.2.2
  have yj := rat_info hj'.1 hj'.2.2.2
  have hxy : x ≠ y := by
    intro h
    apply hne
    have hd := congrArg Rat.den h
    have hn := congrArg Rat.num h
    exact Prod.ext (xi.1.symm.trans (hd.trans yj.1)) (Int.ofNat_inj.mp (xi.2.symm.trans (hn.trans yj.2)))
  have ylt : y < 1 := (div_lt_one (by exact_mod_cast hj'.1)).mpr (by exact_mod_cast hj'.2.2.1)
  have xlt : x < 1 := (div_lt_one (by exact_mod_cast hi'.1)).mpr (by exact_mod_cast hi'.2.2.1)
  have hc := BombieriVinogradov.LargeSieve.ratCircleSeparation hN
    (x := x) (y := y) (by dsimp [x]; positivity) xlt (by dsimp [y]; positivity) ylt
    (xi.1.trans_le hi'.2.1.le) (yj.1.trans_le hj'.2.1.le) hxy
  have hxR : (x:ℝ) = frequency i := by simp [frequency,x]
  have hyR : (y:ℝ) = frequency j := by simp [frequency,y]
  unfold BombieriVinogradov.LargeSieve.ratCircleDistance at hc
  rw [hxR,hyR] at hc
  by_cases h0 : k = 0
  · simpa [h0] using hc.trans (min_le_left _ _)
  · have hk : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have triangle := abs_sub (frequency i-frequency j) (frequency i-frequency j-k)
    rw [show frequency i - frequency j - (frequency i - frequency j - k) = k by ring] at triangle
    exact (hc.trans (min_le_right _ _)).trans (by linarith)
private theorem fraction_sum {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → ℕ → R) :
    (∑ i ∈ fractions N, f i.1 i.2) =
      ∑ q ∈ range N, ∑ a ∈ (range q).filter (fun a => a.Coprime q), f q a := by
  classical
  rw [fractions, sum_filter, sum_product]
  apply sum_congr rfl
  intro q hq
  have he : (range N).filter (fun a => a < q ∧ a.Coprime q) =
      (range q).filter (fun a => a.Coprime q) := by
    ext a
    simp only [mem_filter, mem_range]
    have := mem_range.mp hq
    omega
  rw [← he, sum_filter]
private theorem ramanujan_waves {q : ℕ} (hq : 0 < q) (n : ℕ) :
    standardRamanujan q (-(n:ℤ)) =
      ∑ a ∈ (range q).filter (fun a => a.Coprime q), wave n (-((a:ℝ)/q)) := by
  by_cases h1 : q = 1
  · subst q
    simp [standardRamanujan, GoldbachBeaumontSampling.wave_eq]
  · have h2 : 1 < q := by omega
    rw [standardRamanujan, ite_eq_right h1, DyadicMixedB4ArcCenters.ramanujan,
      DyadicMixedB4Ramanujan.numSet_eq_coprime_filter h2]
    apply sum_congr rfl
    intro a _
    simp only [DyadicMixedB4Geometric.phase, GoldbachBeaumontSampling.wave_eq, Int.cast_neg,
      Int.cast_natCast, neg_mul, mul_neg]
theorem difference_waves {D : ℝ} (hD : 1 < D) {Q : ℕ} (hQ : Q < ⌈D⌉₊) (n : ℕ) :
    difference D Q n = ∑ i ∈ fractions ⌈D⌉₊, (coefficient D Q i.1 : ℂ) * wave n (-frequency i) := by
  classical
  let N := ⌈D⌉₊
  have eq : (range N).filter (fun q => q ≤ Q) = range (Q+1) := by
    ext q
    simp only [mem_filter,mem_range]
    dsimp [N]
    omega
  unfold difference
  rw [theta_ramanujan hD, mul_sum, ← eq, sum_filter, ← sum_sub_distrib]
  change _ = ∑ i ∈ fractions N, (fun (q a : ℕ) => (coefficient D Q q : ℂ) * wave n (-((a:ℝ)/q))) i.1 i.2
  rw [fraction_sum N (fun (q a : ℕ) => (coefficient D Q q : ℂ) * wave n (-((a:ℝ)/q)))]
  apply sum_congr rfl
  intro q _
  by_cases h0 : q = 0
  · subst q
    have hz : ¬0 ∣ (Nat.primesLE Q).prod id := by
      simpa only [zero_dvd_iff] using
        (Finset.prod_pos (s := Nat.primesLE Q) (f := id)
          fun p hp => (Nat.prime_of_mem_primesLE hp).pos).ne'
    simp [rational_density_zero hz]
  · have hr := ramanujan_waves (Nat.pos_of_ne_zero h0) n
    by_cases hqQ : q ≤ Q
    · simp only [hqQ, ite_true, coefficient, Complex.ofReal_sub, Complex.ofReal_mul]
      rw [← mul_assoc, ← sub_mul, hr, mul_sum]
    · simp only [ite_eq_right hqQ, coefficient, sub_zero, Complex.ofReal_mul]
      rw [← mul_assoc, hr, mul_sum]
private theorem wave_translate (n : ℕ) (t x : ℝ) :
    wave n (-x) * wave n t = wave n (t-x) := by
  simp only [GoldbachBeaumontSampling.wave_eq, ← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem difference_polynomial {D : ℝ} (hD : 1 < D) {Q : ℕ} (hQ : Q < ⌈D⌉₊) (Y : ℕ) (t : ℝ) :
    (∑ n ∈ Ioc Y (2*Y), difference D Q n * wave n t) =
      ∑ i ∈ fractions ⌈D⌉₊, (coefficient D Q i.1 : ℂ) * kernel Y (t-frequency i) := by
  simp_rw [difference_waves hD hQ, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [kernel, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [mul_assoc, wave_translate]
theorem arc_bound {D : ℝ} (hD : 1 < D) {Q m Y : ℕ} (hQ : 1 ≤ Q) (hQN : Q < ⌈D⌉₊)
    (hdepth : (Q:ℝ)^(m+10) < D) {r : ℝ} (hr : 0 ≤ r)
    (hwidth : r ≤ 1 / (4 * (⌈D⌉₊:ℝ)^2)) (hlen : 2*r ≤ 1) (α : ℝ) :
    let N : ℝ := ⌈D⌉₊
    let E := ((Q:ℝ)+1)^4 / 2^m + Real.sqrt (2/(Q:ℝ))
    (∫ t in (α-r)..(α+r), ‖∑ n ∈ Ioc Y (2*Y), difference D Q n * wave n t‖^2) ≤
      2*E^2*(Y:ℝ) + 4*r*(4*N^4*E)^2 := by
  classical
  let n := ⌈D⌉₊
  let E := ((Q:ℝ)+1)^4 / 2^m + Real.sqrt (2/(Q:ℝ))
  let g := 1 / (4 * (n:ℝ)^2)
  have hn : 0 < n := Nat.ceil_pos.mpr (by linarith)
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hg : 0 < g := by dsimp [g]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have result := separated_energy (fractions n) frequency (fun i => (coefficient D Q i.1 : ℂ))
    Y hg hE hr hwidth hlen (fun i hi => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact uniform_coefficient hQ (frac_mem hi).1 hdepth)
    (fun i hi j hj hne k => by
      have hs := fraction_separation hn hi hj hne k
      exact (by dsimp [g]; field_simp : 4 * g = 1/(n:ℝ)^2).le.trans hs) α
  have hc : (fractions n).card ≤ n^2 := by
    apply (card_filter_le ..).trans
    simp [card_product, pow_two]
  have hbound : ((fractions n).card:ℝ) * E / g ≤ 4 * (n:ℝ)^4 * E := by
    calc
      _ ≤ (n:ℝ)^2 * E / g := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hE) hg.le
      _ = _ := by dsimp [g]; field_simp
  simp_rw [difference_polynomial hD hQN]
  refine result.trans ?_
  have hs := pow_le_pow_left₀ (by positivity) hbound 2
  nlinarith only [mul_le_mul_of_nonneg_left hs hr]
def sieveDepth (Q : ℕ) := 5 * (Nat.log 2 (Q+1) + 1)
theorem depth_dominates (Q : ℕ) : ((Q:ℝ)+1)^5 ≤ (2:ℝ)^sieveDepth Q := by
  have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Q+1)).le
  have h' := Nat.pow_le_pow_left h 5
  rw [← pow_mul, Nat.mul_comm _ 5] at h'
  exact_mod_cast h'
theorem arc_bound_div_cutoff {D : ℝ} (hD : 1 < D) {Q Y : ℕ} (hQ : 1 ≤ Q)
    (hQN : Q < ⌈D⌉₊) (hdepth : (Q:ℝ)^(sieveDepth Q+10) < D) {r : ℝ} (hr : 0 ≤ r)
    (hwidth : r ≤ 1 / (4*(⌈D⌉₊:ℝ)^2)) (hlen : 2*r ≤ 1)
    (hmass : r*(⌈D⌉₊:ℝ)^8 ≤ Y) (α : ℝ) :
    (∫ t in (α-r)..(α+r), ‖∑ n ∈ Ioc Y (2*Y), difference D Q n * wave n t‖^2) ≤
      396*(Y:ℝ)/Q := by
  let N : ℝ := ⌈D⌉₊
  let u : ℝ := ((Q:ℝ)+1)^4 / 2^sieveDepth Q
  let v := Real.sqrt (2/(Q:ℝ))
  have hqr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0:ℝ) < Q := by linarith
  have ub : u ≤ 1 / ((Q:ℝ)+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [depth_dominates Q]
  have u0 : 0 ≤ u := by dsimp [u]; positivity
  have usq : u^2 ≤ 1 / (Q:ℝ) := by
    apply (pow_le_pow_left₀ u0 ub 2).trans
    rw [div_pow, one_pow]
    apply one_div_le_one_div_of_le hq0
    nlinarith only [hqr, sq_nonneg (Q:ℝ)]
  have vsq : v^2 = 2 / (Q:ℝ) := Real.sq_sqrt (by positivity)
  have esq : (u+v)^2 ≤ 6 / (Q:ℝ) := by
    have h : (1 : ℝ)/Q + 1/Q + 2/Q + 2/Q = 6/Q := by ring
    nlinarith only [usq, vsq, sq_nonneg (u-v), h]
  have first := arc_bound (Y := Y) hD hQ hQN hdepth hr hwidth hlen α
  change _ ≤ 2*(u+v)^2*(Y:ℝ) + 4*r*(4*N^4*(u+v))^2 at first
  apply first.trans
  calc
    _ = 2*(u+v)^2*(Y:ℝ) + 64*(r*N^8)*(u+v)^2 := by ring
    _ ≤ 2*(u+v)^2*(Y:ℝ) + 64*(Y:ℝ)*(u+v)^2 := by gcongr
    _ = (66*(Y:ℝ))*(u+v)^2 := by ring
    _ ≤ (66*(Y:ℝ))*(6/(Q:ℝ)) := mul_le_mul_of_nonneg_left esq (by positivity)
    _ = _ := by ring
open Filter
theorem eventually_depth_below (b κ : ℝ) (hb : 0 < b) (hκ : 0 < κ) :
    ∀ᶠ y : ℕ in atTop, let Q := ⌊(Real.log (y:ℝ)) ^ b⌋₊
      (Q:ℝ)^(sieveDepth Q + 10) < (y:ℝ)^κ := by
  let C := (5*(b+1)/Real.log 2 + 15) * (b+1)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  have small := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).bound
    (div_pos hκ (mul_pos (by norm_num : (0:ℝ)<2) hC))
  have tz : Tendsto (fun y : ℕ => Real.log (y:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tz.eventually small, tz.eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (2:ℕ)] with y hsmall hlarge hy
  let z := Real.log (y:ℝ)
  let Q := ⌊z^b⌋₊
  have hyp : (0:ℝ)<y := by exact_mod_cast (show 0<y by omega)
  have hz1 : 1 ≤ z := (Real.one_le_exp (by norm_num)).trans hlarge
  have hz : 0 < z := by linarith
  have hlog : 1 ≤ Real.log z := (Real.le_log_iff_exp_le hz).mpr hlarge
  change (Q:ℝ)^(sieveDepth Q+10) < (y:ℝ)^κ
  have Q1 : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hz1 hb.le)
  have Qr : (1:ℝ) ≤ Q := by exact_mod_cast Q1
  have Qp : (0:ℝ)<Q := by linarith
  have qfloor : (Q:ℝ) ≤ z^b := Nat.floor_le (Real.rpow_nonneg hz.le _)
  have hqlog : Real.log ((Q:ℝ)+1) ≤ (b+1)*Real.log z := by
    have upper : (Q:ℝ)+1 ≤ 2*z^b := by linarith [Real.one_le_rpow hz1 hb.le]
    have h := Real.log_le_log (by linarith) upper
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hz b).ne', Real.log_rpow hz] at h
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hqlog' : Real.log (Q:ℝ) ≤ (b+1)*Real.log z :=
    (Real.log_le_log Qp (by linarith)).trans hqlog
  have bits := Real.natLog_le_logb (Q+1) 2
  simp only [Real.logb, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at bits
  have hu := bits.trans (div_le_div_of_nonneg_right hqlog hl2.le)
  have depth : ((sieveDepth Q + 10 : ℕ) : ℝ) ≤ (5*(b+1)/Real.log 2+15)*Real.log z := by
    dsimp only [sieveDepth]
    push_cast
    rw [show (5*(b+1)/Real.log 2+15)*Real.log z =
      5*((b+1)*Real.log z/Real.log 2) + 15*Real.log z by ring]
    linarith only [hu, hlog]
  have hzbound : (Real.log z)^2 ≤ κ/(2*C)*z := by
    change ‖(Real.log z)^(2:ℝ)‖ ≤ κ/(2*C)*‖z^(1:ℝ)‖ at hsmall
    simpa only [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log z)),
      abs_of_nonneg hz.le] using hsmall
  apply (Real.log_lt_log_iff (pow_pos Qp _) (Real.rpow_pos_of_pos hyp _)).mp
  rw [Real.log_pow, Real.log_rpow hyp]
  change ((sieveDepth Q + 10 : ℕ):ℝ)*Real.log (Q:ℝ) < κ*z
  calc
    _ ≤ ((5*(b+1)/Real.log 2+15)*Real.log z)*((b+1)*Real.log z) :=
      mul_le_mul depth hqlog' (Real.log_nonneg Qr) (by positivity)
    _ = C*(Real.log z)^2 := by dsimp [C]; ring
    _ ≤ C * (κ/(2*C)*z) := mul_le_mul_of_nonneg_left hzbound hC.le
    _ = κ*z/2 := by field_simp
    _ < _ := by nlinarith only [mul_pos hκ hz]
def modelLevel (Y : ℕ) : ℝ := (Y:ℝ) ^ ((1/9+2/10000:ℝ)/10)
theorem eventual_model_arc (b : ℝ) (hb : 0 < b) :
    ∀ᶠ Y : ℕ in atTop, ∀ H : ℕ, (Y:ℝ)^(1/16:ℝ) ≤ H → ∀ α : ℝ,
      let Q := ⌊(Real.log (Y:ℝ))^b⌋₊
      (∫ t in (α-1/(H:ℝ))..(α+1/(H:ℝ)),
        ‖∑ n ∈ Ioc Y (2*Y), difference (modelLevel Y) Q n * wave n t‖^2)
        ≤ 792*(Y:ℝ)/(Real.log (Y:ℝ))^b := by
  let κ := (1/9+2/10000:ℝ)/10
  have hκ : 0 < κ := by norm_num [κ]
  have natTop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have gap₁ := (tendsto_rpow_atTop (show 0 < 1/16-2*κ by norm_num [κ])).comp natTop
  have gap₂ := (tendsto_rpow_atTop (show 0 < 1-8*κ by norm_num [κ])).comp natTop
  have logTop := Real.tendsto_log_atTop.comp natTop
  filter_upwards [eventually_depth_below b κ hb hκ, gap₁.eventually_ge_atTop 16,
    gap₂.eventually_ge_atTop 256, logTop.eventually_ge_atTop 1, eventually_ge_atTop (2:ℕ)]
    with Y depth g₁ g₂ hl hy
  intro H hH α
  let D := modelLevel Y
  let Q := ⌊(Real.log (Y:ℝ))^b⌋₊
  let N : ℝ := ⌈D⌉₊
  have hY : (1:ℝ)<Y := by exact_mod_cast hy
  change 16 ≤ (Y:ℝ)^(1/16-2*κ) at g₁
  change 256 ≤ (Y:ℝ)^(1-8*κ) at g₂
  change 1 ≤ Real.log (Y:ℝ) at hl
  change (Q:ℝ)^(sieveDepth Q+10) < D at depth
  have y0 : (0:ℝ)<Y := by linarith
  have d1 : 1 < D := Real.one_lt_rpow hY hκ
  have nle : N ≤ 2*D := (Nat.ceil_lt_add_one (by linarith : 0 ≤ D)).le.trans (by linarith)
  have npos : 0 < N := by dsimp [N]; exact_mod_cast Nat.ceil_pos.mpr (lt_trans zero_lt_one d1)
  have hQ : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hl hb.le)
  have qr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have qp : (0:ℝ) < Q := by linarith
  have qdepth : Q < ⌈D⌉₊ := Nat.lt_ceil.mpr
    ((le_self_pow₀ qr (by omega : sieveDepth Q + 10 ≠ 0)).trans_lt depth)
  have geometry (k : ℕ) (a : ℝ) (C : ℝ) (hc : C ≤ (Y:ℝ)^(a-k*κ)) :
      C * D^k ≤ (Y:ℝ)^a := by
    calc
      _ ≤ (Y:ℝ)^(a-k*κ) * D^k := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (Y:ℝ)^(a-k*κ) * (Y:ℝ)^(κ*k) := by
        congr 1
        change ((Y:ℝ)^κ)^k = _
        rw [← Real.rpow_natCast, ← Real.rpow_mul y0.le]
      _ = _ := by rw [← Real.rpow_add y0]; congr 1; ring
  have dsquare : 16*D^2 ≤ (Y:ℝ)^(1/16:ℝ) := geometry 2 _ _ (by simpa only [Nat.cast_ofNat] using g₁)
  have deight : 256*D^8 ≤ (Y:ℝ) := by
    simpa only [Real.rpow_one] using geometry 8 1 _ (by simpa only [Nat.cast_ofNat] using g₂)
  have win : 4*N^2 ≤ H := by
    apply le_trans _ (dsquare.trans hH)
    nlinarith only [pow_le_pow_left₀ npos.le nle 2]
  have n8 : N^8 ≤ Y := by
    apply le_trans (pow_le_pow_left₀ npos.le nle 8) _
    calc
      (2*D)^8 = 256*D^8 := by ring
      _ ≤ _ := deight
  have n1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (Nat.one_le_ceil_iff.mpr (lt_trans zero_lt_one d1))
  have hh : (0:ℝ) < H := by nlinarith [sq_nonneg (N-1)]
  have hinv : 1/(H:ℝ) ≤ 1 := (div_le_one hh).mpr (by nlinarith [sq_nonneg (N-1)])
  have hr : 1/(H:ℝ) ≤ 1/(4*N^2) := one_div_le_one_div_of_le (by positivity) win
  have hlen : 2*(1/(H:ℝ)) ≤ 1 := by rw [← mul_div_assoc]; apply (div_le_one hh).mpr; nlinarith [sq_nonneg (N-1)]
  have hmass : (1/(H:ℝ))*N^8 ≤ Y :=
    (mul_le_of_le_one_left (pow_nonneg npos.le _) hinv).trans n8
  apply (arc_bound_div_cutoff (Y := Y) d1 hQ qdepth depth (by positivity) hr hlen hmass α).trans
  have hlogpos := Real.rpow_pos_of_pos (show 0 < Real.log (Y:ℝ) by linarith) b
  have hround := Nat.lt_floor_add_one ((Real.log (Y:ℝ))^b)
  change (Real.log (Y:ℝ))^b < (Q:ℝ)+1 at hround
  apply (div_le_div_iff₀ qp hlogpos).mpr
  nlinarith only [mul_le_mul_of_nonneg_left (by linarith only [hround,qr] :
    (Real.log (Y:ℝ))^b ≤ 2*Q) (Nat.cast_nonneg Y : 0 ≤ (Y:ℝ))]
end
end GoldbachModelArcs
end
section
open Finset Filter MeasureTheory
open ActualScaleBudget (Y H)
open GoldbachUpperModel (model)
open GoldbachBeaumontSampling (series wave)
open B13NondividingResidueReductionProof (standardRamanujan)
open GoldbachAnalyticClosure (cutoff)
open GoldbachModelArcs (modelLevel difference eventual_model_arc)
namespace GoldbachReferenceInput
noncomputable section
def reference (Y Q : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Ioc Y (2*Y), (∑ q ∈ range (Q+1),
    (((ArithmeticFunction.moebius q : ℝ) / q.totient : ℝ) : ℂ) * standardRamanujan q (-(n:ℤ))) * wave n t
theorem reference_cont (Y Q : ℕ) : Continuous (reference Y Q) := by
  unfold reference GoldbachBeaumontSampling.wave
  fun_prop
private theorem model_difference (c D : ℝ) (Q Y : ℕ) (t : ℝ) :
    series (2*Y) (model c D Q Y) t - (c:ℂ)*reference Y Q t =
      (c:ℂ) * ∑ n ∈ Ioc Y (2*Y), difference D Q n * wave n t := by
  classical
  have he : (range (2*Y+1)).filter (fun n => Y < n ∧ n ≤ 2*Y) = Ioc Y (2*Y) := by
    ext n
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  have weights : series (2*Y) (model c D Q Y) t =
      (c:ℂ)*∑ n ∈ Ioc Y (2*Y), (GoldbachUpperModel.normalizer Q:ℂ) *
        (GoldbachUpperModel.theta D Q n : ℂ) * wave n t := by
    rw [GoldbachBeaumontSampling.series, mul_sum, ← he, sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : Y<n ∧ n≤2*Y
    · simp only [model, ite_eq_left h, Complex.ofReal_mul]; ring
    · simp only [model, ite_eq_right h, Complex.ofReal_zero, zero_mul]
  rw [weights, reference, ← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro n _
  unfold difference
  ring
private theorem eventually_power_le_floor {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ)^a ≤ (⌊(x:ℝ)^b⌋₊ : ℝ) := by
  have gap := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [gap.eventually_ge_atTop 2, eventually_ge_atTop (1:ℕ)] with x hx hx1
  change 2 ≤ (x:ℝ)^(b-a) at hx
  have hxr : (1:ℝ) ≤ x := by exact_mod_cast hx1
  have xp : (0:ℝ)<x := by linarith
  have h1 := Real.one_le_rpow hxr ha
  have hxpow : 2*(x:ℝ)^a ≤ (x:ℝ)^b := by
    calc
      _ ≤ (x:ℝ)^(b-a) * (x:ℝ)^a := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg xp.le _)
      _ = _ := by rw [← Real.rpow_add xp, sub_add_cancel]
  linarith only [hxpow, h1, Nat.lt_floor_add_one ((x:ℝ)^b)]
private theorem scales :
    ∀ᶠ x : ℕ in atTop, (Y x:ℝ)^(1/16:ℝ) ≤ H x ∧
      0 < Real.log (Y x:ℝ) ∧ 0 < Real.log (x:ℝ) ∧
      Real.log (x:ℝ) ≤ 3 * Real.log (Y x:ℝ) := by
  filter_upwards [eventually_power_le_floor (a:=13/400) (b:=209/3600) (by norm_num) (by norm_num),
    eventually_power_le_floor (a:=1/3) (b:=13/25) (by norm_num) (by norm_num),
    eventually_ge_atTop (2:ℕ)] with x hh hy hx
  have hx1 : (1:ℝ)<x := by exact_mod_cast hx
  have xp : (0:ℝ)<x := by linarith
  have yUpper : (Y x:ℝ) ≤ (x:ℝ)^(13/25:ℝ) := Nat.floor_le (Real.rpow_nonneg xp.le _)
  have yLower : (x:ℝ)^(1/3:ℝ) ≤ Y x := hy
  have yOne : (1:ℝ)<Y x := (Real.one_lt_rpow hx1 (by norm_num : (0:ℝ)<1/3)).trans_le yLower
  refine ⟨?_, Real.log_pos yOne, Real.log_pos hx1, ?_⟩
  · apply le_trans _ hh
    calc
      _ ≤ ((x:ℝ)^(13/25:ℝ))^(1/16:ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) yUpper (by norm_num)
      _ = _ := by rw [← Real.rpow_mul xp.le]; norm_num
  · have h := Real.log_le_log (Real.rpow_pos_of_pos xp (1/3)) yLower
    rw [Real.log_rpow xp] at h
    linarith
theorem model_reference_at_actual_scale (b : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℕ in atTop, ∀ c α : ℝ, let y := Y x; let q := cutoff x b
      (∫ t in (-(1/(H x:ℝ)))..(1/(H x:ℝ)),
        ‖series (2*y) (model c (modelLevel y) q y) (α+t) - (c:ℂ)*reference y q (α+t)‖^2) ≤
        (792 * (3:ℝ)^b) * c^2 * (y:ℝ) / (Real.log (x:ℝ))^b := by
  have ytop : Tendsto Y atTop atTop := (tendsto_nat_floor_atTop (α:=ℝ)).comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<13/25)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ytop.eventually (eventual_model_arc b hb), scales] with x bound hx
  intro c α
  let y := Y x
  let q := cutoff x b
  let r := 1/(H x:ℝ)
  let F := fun t => ‖∑ n ∈ Ioc y (2*y), difference (modelLevel y) q n * wave n t‖^2
  have err : (∫ t in (α-r)..(α+r), F t) ≤ 792*(y:ℝ)/(Real.log (y:ℝ))^b :=
    bound (H x) hx.1 α
  have shift : (∫ t in (-r)..r, F (α+t)) = ∫ t in (α-r)..(α+r), F t := by
    simpa only [sub_eq_add_neg] using intervalIntegral.integral_comp_add_left F (a:=-r) (b:=r) α
  have hly := Real.rpow_pos_of_pos hx.2.1 b
  have hlx := Real.rpow_pos_of_pos hx.2.2.1 b
  have logComp : (Real.log (x:ℝ))^b ≤ (3:ℝ)^b*(Real.log (y:ℝ))^b := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ)≤3) hx.2.1.le]
    exact Real.rpow_le_rpow hx.2.2.1.le hx.2.2.2 hb.le
  simp_rw [model_difference, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [intervalIntegral.integral_const_mul]
  change c^2*(∫ t in (-r)..r, F (α+t)) ≤ _
  rw [shift]
  apply (mul_le_mul_of_nonneg_left err (sq_nonneg c)).trans
  rw [← mul_div_assoc, div_le_div_iff₀ hly hlx]
  calc
    _ = (c^2*792*(y:ℝ)) * (Real.log (x:ℝ))^b := by ring
    _ ≤ (c^2*792*(y:ℝ)) * ((3:ℝ)^b*(Real.log (y:ℝ))^b) :=
      mul_le_mul_of_nonneg_left logComp (by positivity)
    _ = _ := by ring
def RamanujanInput : Prop :=
  ∀ B₀ : ℝ, 0 < B₀ → ∃ B C : ℝ, B₀ ≤ B ∧ 0 < C ∧
    ∀ᶠ x : ℕ in atTop, ∃ (c : ℝ) (ν : ℕ → ℝ), 0 < c ∧
      (∀ k, ¬k.Prime → ν k ≤ 0) ∧ (∀ k, 2*Y x < k → ν k = 0) ∧
      ∀ α : ℝ, (∫ t in (-(1/(H x:ℝ)))..(1/(H x:ℝ)),
        ‖series (2*Y x) ν (α+t) - (c:ℂ)*reference (Y x) (cutoff x B) (α+t)‖^2) ≤
        C*c^2*(Y x:ℝ)/(Real.log (x:ℝ))^B
theorem smallArcInput_of_ramanujanInput (h : RamanujanInput) :
    GoldbachAnalyticClosure.SmallArcInput := by
  intro B₀ hB₀
  obtain ⟨b, C, hb, hC, hν⟩ := h B₀ hB₀
  let K := 792*(3:ℝ)^b
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨b, 2*(C+K), hb, by positivity, ?_⟩
  filter_upwards [hν, model_reference_at_actual_scale b (hB₀.trans_le hb), scales]
    with x hx hm hsc
  obtain ⟨c, ν, hc, hs, ht, he⟩ := hx
  refine ⟨c, modelLevel (Y x), ν, hc, hs, ht, ?_⟩
  intro α
  let r := 1/(H x:ℝ)
  let T := fun t => (c:ℂ)*reference (Y x) (cutoff x b) (α+t)
  let U := fun t => series (2*Y x) ν (α+t)
  let V := fun t => series (2*Y x) (model c (modelLevel (Y x)) (cutoff x b) (Y x)) (α+t)
  have tC : Continuous T := continuous_const.mul ((reference_cont ..).comp (continuous_const.add continuous_id))
  have uC : Continuous U := (GoldbachBeaumontSampling.series_cont ..).comp (continuous_const.add continuous_id)
  have vC : Continuous V := (GoldbachBeaumontSampling.series_cont ..).comp (continuous_const.add continuous_id)
  have hiU := (((uC.sub tC).norm.pow 2).intervalIntegrable (μ:=volume) (-r) r).const_mul 2
  have hiV := (((vC.sub tC).norm.pow 2).intervalIntegrable (μ:=volume) (-r) r).const_mul 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpoint (t : ℝ) : ‖U t-V t‖^2 ≤ 2*‖U t-T t‖^2 + 2*‖V t-T t‖^2 := by
    have hn := norm_sub_le (U t-T t) (V t-T t)
    rw [sub_sub_sub_cancel_right] at hn
    have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith only [hp, sq_nonneg (‖U t-T t‖-‖V t-T t‖)]
  have en := intervalIntegral.integral_mono (show -r ≤ r by linarith)
    (((uC.sub vC).norm.pow 2).intervalIntegrable (μ:=volume) (-r) r) (hiU.add hiV) hpoint
  rw [intervalIntegral.integral_add hiU hiV, intervalIntegral.integral_const_mul,
     intervalIntegral.integral_const_mul] at en
  simp only [Pi.pow_apply, Pi.sub_apply] at en
  change (∫ t in (-r)..r, ‖U t-V t‖^2) ≤ _
  refine en.trans ?_
  have h₁ : (∫ t in (-r)..r, ‖U t-T t‖^2) ≤ C*c^2*(Y x:ℝ)/(Real.log (x:ℝ))^b := he α
  have h₂ : (∫ t in (-r)..r, ‖V t-T t‖^2) ≤ K*c^2*(Y x:ℝ)/(Real.log (x:ℝ))^b := hm c α
  calc
    _ ≤ 2*(C*c^2*(Y x:ℝ)/(Real.log (x:ℝ))^b) +
        2*(K*c^2*(Y x:ℝ)/(Real.log (x:ℝ))^b) := add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    _ = _ := by ring
end
end GoldbachReferenceInput
end
section
namespace GoldbachSieveProcess
open Finset Filter
open ActualScaleBudget (lower upper z R)
theorem actual_windows (K B : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ (W a w m : ℕ), 0 < W → (W : ℝ) ≤ (Real.log x)^K → 2 ≤ w →
      ∀ (r : ℕ → ℕ) [∀ i, NeZero (r i)], Function.Injective r →
        (∀ j < m, (r j).Prime ∧ w < r j ∧ (r j : ℝ) ≤ (Real.log x)^B ∧ W.Coprime (r j)) →
        let M := baseMass (lower x) (upper x) W (z x)
        let S (j : ℕ) (h : History r j) := stateScore (lower x) (upper x) W a M (past r j h)
        (∀ j < m, ∀ h : History r j,
          (∑ b : ZMod (r j), (S (j+1) (extend h b) - S j h)) = 0 ∧
          ∀ b : ZMod (r j), |S (j+1) (extend h b) - S j h| ≤ 15 / (r j : ℝ)) ∧
        (∑ j ∈ range m, (15 / (r j : ℝ))^2) ≤ 225 / (w : ℝ) := by
  filter_upwards [ActualScaleBudget.eventually_window_budget K,
    ActualScaleBudget.eventually_logPower_le_z K, ActualScaleBudget.eventually_logPower_le_z B]
    with x hscale hK hB
  intro W a w m hW hWK hw r inst hinj hpr
  obtain ⟨hz, hlevel, hl, hscale⟩ := hscale
  obtain ⟨hwidth, hbudget⟩ := hscale W hW hWK
  have hWz : W ≤ z x := by exact_mod_cast hWK.trans hK
  have hsmall : W.primeFactors ⊆ (z x).primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hW (Nat.dvd_of_mem_primeFactors hp)).trans hWz,
      Nat.prime_of_mem_primeFactors hp⟩
  have hr (i : ℕ) (hi : i < m) : (r i).Prime ∧ 3 ≤ r i ∧ r i ≤ z x ∧ W.Coprime (r i) := by
    obtain ⟨hp, hwi, hBi, hcop⟩ := hpr i hi
    exact ⟨hp, by omega, by exact_mod_cast hBi.trans hB, hcop⟩
  have hb : (z x : ℝ)^2 * GoldbachSieveClassBounds.sieveError (R x) ≤
      baseMass (lower x) (upper x) W (z x) := by
    simpa only [GoldbachSieveClassBounds.sieveError, baseMass, mul_assoc] using hbudget
  constructor
  · intro j hj h
    exact prefix_conditions r hinj hz hlevel hl hW hsmall hr hwidth hb j hj h
  · exact squared_prefix_bounds r hinj (by omega) (fun j hj => (hpr j hj).2.1)
end GoldbachSieveProcess
end
section
namespace GoldbachAzuma
open Set MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal NNReal BigOperators
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
private theorem exp_tail_moment [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hm : AEMeasurable Y μ) (hnn : 0 ≤ᵐ[μ] Y) {D : ℝ} (hD : 0 < D)
    (tail : ∀ t : ℝ, 0 < t → μ.real {a | t ≤ Y a} ≤ 2 * exp (-(D⁻¹*t)))
    (n : ℕ) :
    Integrable (fun ω => (Y ω)^(n+1)) μ ∧
      (∫ ω, (Y ω)^(n+1) ∂μ) ≤ 2 * D^(n+1) * ((n+1).factorial : ℝ) := by
  let g := fun t : ℝ => t^n * exp (-(D⁻¹*t))
  have hint : IntegrableOn g (Ioi 0) := by
    simpa only [g, Real.rpow_natCast, Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n:ℝ)) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
        (p := (1:ℝ)) zero_lt_one (b := D⁻¹) (inv_pos.mpr hD))
  have hgamma : (∫ t in Ioi (0:ℝ), g t) = D^(n+1) * (n.factorial : ℝ) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := (n:ℝ)+1) (by positivity) (r := D⁻¹) (inv_pos.mpr hD)
    rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at h
    have hpow : (1 / D⁻¹)^((n:ℝ)+1) = D^(n+1) := by
      rw [one_div, inv_inv, ← Nat.cast_succ, Real.rpow_natCast]
    simpa only [g, Real.rpow_natCast, hpow] using h
  have hg : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ 2*g t := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    have ht' : 0 < t := ht
    dsimp [g]; positivity
  have he : ((n+1:ℕ):ℝ) - 1 = (n:ℝ) := by push_cast; ring
  have hl := lintegral_rpow_eq_lintegral_meas_le_mul μ hnn hm
    (show (0:ℝ) < ((n+1:ℕ):ℝ) by positivity)
  simp only [he, Real.rpow_natCast] at hl
  have hlb : (∫⁻ ω, ENNReal.ofReal ((Y ω)^(n+1)) ∂μ) ≤
      ENNReal.ofReal (2 * D^(n+1) * ((n+1).factorial : ℝ)) := by
    calc
      _ = _ := hl
      _ ≤ ENNReal.ofReal ((n+1:ℕ):ℝ) * ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*g t) := by
        apply mul_le_mul_right
        apply lintegral_mono_ae
        filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0:ℝ)))] with t ht
        have h := ENNReal.ofReal_le_ofReal (tail t ht)
        rw [ofReal_measureReal] at h
        calc
          _ ≤ ENNReal.ofReal (2 * exp (-(D⁻¹*t))) * ENNReal.ofReal (t^n) := by gcongr
          _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            apply congrArg ENNReal.ofReal
            dsimp [g]; ring
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul 2) hg,
          integral_const_mul, hgamma, ← ENNReal.ofReal_mul (by positivity),
          Nat.factorial_succ]
        apply congrArg ENNReal.ofReal
        push_cast
        ring
  have hp : 0 ≤ᵐ[μ] fun ω => (Y ω)^(n+1) := hnn.mono fun ω h => pow_nonneg h _
  have hInt := (lintegral_ofReal_ne_top_iff_integrable (hm.pow_const _).aestronglyMeasurable hp).1
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlb)
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hp] at hlb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlb
theorem even_moment_of_tail [IsFiniteMeasure μ] {Z : Ω → ℝ} (hm : AEMeasurable Z μ)
    {D : ℝ} (hD : 0 < D)
    (tail : ∀ t : ℝ, 0 < t → μ.real {a | t ≤ |Z a|} ≤ 2*exp (-(t^2)/D))
    {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω => |Z ω|^(2*k)) μ ∧
      (∫ ω, |Z ω|^(2*k) ∂μ) ≤ 2 * D^k * (k.factorial : ℝ) := by
  cases k with
  | zero => omega
  | succ n =>
    have he (t : ℝ) (ht : 0 < t) :
        μ.real {a | t ≤ |Z a|^2} ≤ 2 * exp (-(D⁻¹*t)) := by
      have hsub : {a | t ≤ |Z a|^2} ⊆ {a | Real.sqrt t ≤ |Z a|} :=
        fun a ha => Real.sqrt_le_iff.2 ⟨abs_nonneg _,ha⟩
      have h := (measureReal_mono hsub).trans (tail (Real.sqrt t) (Real.sqrt_pos.mpr ht))
      simpa only [Real.sq_sqrt ht.le, div_eq_mul_inv, mul_comm t D⁻¹, neg_mul] using h
    have h := exp_tail_moment (Y := fun a => |Z a|^2) (hm.abs.pow_const 2)
      (Eventually.of_forall fun a => sq_nonneg |Z a|) hD he n
    simpa only [pow_mul, Nat.succ_eq_add_one] using h
theorem absolute_tail_of_subgaussian [IsFiniteMeasure μ] {Z : Ω → ℝ} {v : ℝ≥0}
    (h : HasSubgaussianMGF Z v μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {a | t ≤ |Z a|} ≤ 2 * exp (-(t^2)/(2*(v:ℝ))) := by
  have hsub : {a | t ≤ |Z a|} ⊆ {a | t ≤ Z a} ∪ {a | t ≤ (-Z) a} := by
    intro a ha
    change t ≤ |Z a| at ha
    by_cases hz : 0 ≤ Z a
    · left; simpa only [Set.mem_ofPred_eq, abs_of_nonneg hz] using ha
    · right; simpa only [Set.mem_ofPred_eq, Pi.neg_apply, abs_of_neg (lt_of_not_ge hz)] using ha
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := (add_le_add (h.measure_ge_le ht) (h.neg.measure_ge_le ht)).trans_eq (by ring)
theorem even_moment_of_subgaussian [IsFiniteMeasure μ] {Z : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF Z c μ) {v : ℝ} (hv : 0 < v) (hc : (c:ℝ) ≤ v)
    {k : ℕ} (hk : 1 ≤ k) :
    (∫ ω, |Z ω|^(2*k) ∂μ) ≤ 2 * (2*v*(k:ℝ))^k := by
  let v' : ℝ≥0 := ⟨v,hv.le⟩
  have h' : HasSubgaussianMGF Z v' μ := by
    refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
    change (c:ℝ) * t^2 / 2 ≤ v * t^2 / 2
    gcongr
  have hf := (even_moment_of_tail h.aemeasurable (D := 2*v) (by positivity)
    (fun t ht => absolute_tail_of_subgaussian h' ht.le) hk).2
  calc
    _ ≤ _ := hf
    _ ≤ 2 * (2*v)^k * (k:ℝ)^k := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast k.factorial_le_pow
    _ = _ := by rw [mul_pow (2*v)]; ring
section Martingale
variable [StandardBorelSpace Ω] [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
end Martingale
theorem scaled_moment_floor {C c w : ℝ} (hC : 0 < C) (hc : 0 < c) (hw : 0 < w)
    (M : ℕ → ℝ) (bound : ∀ k : ℕ, 1 ≤ k → M k ≤ 2*(C*(k:ℝ)/w)^k)
    (hwlarge : 2 ≤ c^2/(8*C)*w) :
    let κ := c^2/(8*C)
    let k := ⌊κ*w⌋₊
    (2/c)^(2*k) * M k ≤ 2 * exp (-(Real.log 2)*κ*w/2) := by
  let κ := c^2/(8*C)
  let k := ⌊κ*w⌋₊
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hk : 1 ≤ k := Nat.le_floor (by norm_num only [Nat.cast_one]; change (1:ℝ) ≤ c^2/(8*C)*w; linarith)
  have hu : (k:ℝ) ≤ κ*w := Nat.floor_le (mul_nonneg hκ.le hw.le)
  have hf : κ*w < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hl : κ*w/2 ≤ (k:ℝ) := by change 2 ≤ κ*w at hwlarge; linarith
  have hb : (2/c)^2 * (C*(k:ℝ)/w) ≤ 1/2 := by
    calc
      _ ≤ (2/c)^2 * (C*(κ*w)/w) := by gcongr
      _ = _ := by dsimp [κ]; field_simp; ring
  have he : (1/2:ℝ)^k ≤ exp (-(Real.log 2)*κ*w/2) := by
    have hid : (1/2:ℝ) = exp (-(Real.log 2)) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [hid, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right hl hlog]
  change (2/c)^(2*k) * M k ≤ _
  calc
    _ ≤ (2/c)^(2*k) * (2*(C*(k:ℝ)/w)^k) :=
      mul_le_mul_of_nonneg_left (bound k hk) (by positivity)
    _ = 2*((2/c)^2*(C*(k:ℝ)/w))^k := by rw [pow_mul, mul_pow]; ring
    _ ≤ 2*(1/2:ℝ)^k := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by norm_num)
end GoldbachAzuma
end
section
namespace GoldbachAzuma
open Set MeasureTheory ProbabilityTheory Filter Real Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
def mean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / (Fintype.card α : ℝ)
private theorem uniform_probability (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (univ : Finset α)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp
  exact ENNReal.div_self (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)
private theorem integral_uniform {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) :
    (∫ a, f a ∂(Measure.uniformOfFinset (univ : Finset α))) = mean f := by
  let _ := uniform_probability α
  rw [integral_fintype (Integrable.of_finite)]
  simp only [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ _),
    card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, mean,
    div_eq_mul_inv, mul_comm]
  rw [Finset.sum_mul]
private theorem one_step {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hz : (∑ a, f a)=0) (hbd : ∀ a, |f a|≤b) (t : ℝ) :
    mean (fun a => exp (t*f a)) ≤ exp (b^2*t^2/2) := by
  let _ : MeasurableSpace α := ⊤
  let μ := Measure.uniformOfFinset (univ : Finset α)
  let _ : IsProbabilityMeasure μ := uniform_probability α
  have hzero : (∫ a, f a ∂μ)=0 := by rw [integral_uniform]; simp [mean,hz]
  have hg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    ((measurable_of_finite f).aemeasurable : AEMeasurable f μ)
    (Eventually.of_forall fun a => abs_le.mp (hbd a)) hzero
  have h := hg.mgf_le t
  rw [mgf, integral_uniform] at h
  have hwidth : (((‖b - -b‖₊/2)^2 : ℝ≥0) : ℝ) = b^2 := by
    push_cast
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - -b)]
    ring
  simpa only [hwidth] using h
variable {α : ℕ → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
abbrev History (α : ℕ → Type*) (j : ℕ) := (i : Fin j) → α i.val
def extendHistory {j : ℕ} (h : History α j) (a : α j) : History α (j+1) :=
  Fin.snoc (α := fun i : Fin (j+1) => α i.val) h a
omit [∀ i, Nonempty (α i)] in
private theorem mean_snoc (j : ℕ) (f : History α (j+1) → ℝ) :
    mean f = mean (fun h : History α j => mean (fun a : α j => f (extendHistory h a))) := by
  let e : (History α j × α j) ≃ History α (j+1) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun i : Fin (j+1) => α i.val))
  unfold mean
  rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, ← e.sum_comp f,
    Fintype.sum_prod_type, ← Finset.sum_div]
  change (∑ h : History α j, ∑ a : α j, f (extendHistory h a)) / _ = _
  ring
private theorem mean_mono {β : Type*} [Fintype β] {f g : β → ℝ} (h : ∀ a, f a ≤ g a) :
    mean f ≤ mean g := div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)
private theorem mean_const_mul {β : Type*} [Fintype β] (c : ℝ) (f : β → ℝ) :
    mean (fun i => c*f i) = c*mean f := by simp only [mean, ← Finset.mul_sum]; ring
private theorem mean_mul_const {β : Type*} [Fintype β] (c : ℝ) (f : β → ℝ) :
    mean (fun i => f i*c) = mean f*c := by simp only [mean, ← Finset.sum_mul]; ring
theorem history_mgf (S : (j : ℕ) → History α j → ℝ) (s₀ : ℝ)
    (initial : ∀ h, S 0 h = s₀) (b : ℕ → ℝ) (n : ℕ)
    (step : ∀ j<n, ∀ h : History α j,
      (∑ a : α j, (S (j+1) (extendHistory h a) - S j h))=0 ∧
      ∀ a : α j, |S (j+1) (extendHistory h a) - S j h| ≤ b j) (t : ℝ) :
    mean (fun h => exp (t*(S n h-s₀))) ≤ exp ((∑ j ∈ range n, (b j)^2)*t^2/2) := by
  induction n with
  | zero =>
    simp [initial,mean]
  | succ j ih =>
    have hprev := ih (fun i hi => step i (by omega))
    have hb : 0 ≤ b j := by
      classical
      let h : History α j := Classical.choice inferInstance
      let a : α j := Classical.choice inferInstance
      exact (abs_nonneg _).trans ((step j (by omega) h).2 a)
    rw [mean_snoc]
    have fiber (h : History α j) :
        mean (fun a => exp (t*(S (j+1) (extendHistory h a)-s₀))) ≤
        exp (t*(S j h-s₀)) * exp ((b j)^2*t^2/2) := by
      have he (a : α j) : exp (t*(S (j+1) (extendHistory h a)-s₀)) =
          exp (t*(S j h-s₀)) * exp (t*(S (j+1) (extendHistory h a) - S j h)) := by
        rw [← Real.exp_add]; congr 1; ring
      simp_rw [he]
      rw [mean_const_mul]
      obtain ⟨hz,ha⟩ := step j (by omega) h
      exact mul_le_mul_of_nonneg_left (one_step _ hb hz ha t) (Real.exp_pos _).le
    calc
      _ ≤ _ := mean_mono fiber
      _ = _ := mean_mul_const _ _
      _ ≤ exp ((∑ i ∈ range j,(b i)^2)*t^2/2) * exp ((b j)^2*t^2/2) :=
        mul_le_mul_of_nonneg_right hprev (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring
theorem history_even_moment (S : (j : ℕ) → History α j → ℝ) (s₀ : ℝ)
    (initial : ∀ h, S 0 h = s₀) (b : ℕ → ℝ) (n : ℕ)
    (step : ∀ j<n, ∀ h : History α j,
      (∑ a : α j, (S (j+1) (extendHistory h a) - S j h))=0 ∧
      ∀ a : α j, |S (j+1) (extendHistory h a) - S j h| ≤ b j)
    {V w : ℝ} (hV : 0 < V) (hw : 0 < w)
    (budget : (∑ j ∈ range n, (b j)^2) ≤ V/w) {k : ℕ} (hk : 1 ≤ k) :
    mean (fun h => |S n h - s₀|^(2*k)) ≤ 2*(2*V*(k:ℝ)/w)^k := by
  let _ : MeasurableSpace (History α n) := ⊤
  let μ := Measure.uniformOfFinset (univ : Finset (History α n))
  let _ : IsProbabilityMeasure μ := uniform_probability _
  let v : ℝ≥0 := ⟨∑ j ∈ range n, (b j)^2, sum_nonneg (fun _ _ => sq_nonneg _)⟩
  have hsg : HasSubgaussianMGF (fun h => S n h-s₀) v μ := by
    refine ⟨fun _ => Integrable.of_finite,fun t => ?_⟩
    rw [mgf, integral_uniform]
    exact history_mgf S s₀ initial b n step t
  have bound := even_moment_of_subgaussian hsg (v:=V/w) (by positivity) budget hk
  rw [integral_uniform] at bound
  convert bound using 1
  ring
end
end GoldbachAzuma
end
section
namespace GoldbachSieveProcess
open Filter
open ActualScaleBudget (lower upper z)
theorem independent_moment (K B : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ (W a w m : ℕ), 0 < W → (W : ℝ) ≤ (Real.log x)^K → 2 ≤ w →
      ∀ (r : ℕ → ℕ) [∀ i, NeZero (r i)], Function.Injective r →
        (∀ j < m, (r j).Prime ∧ w < r j ∧ (r j : ℝ) ≤ (Real.log x)^B ∧ W.Coprime (r j)) →
        ∀ k : ℕ, 1 ≤ k →
          let M := baseMass (lower x) (upper x) W (z x)
          let S := stateScore (lower x) (upper x) W a M
          GoldbachAzuma.mean (fun h : History r m => |S (past r m h) - S empty|^(2*k)) ≤
            2 * (450 * (k : ℝ) / w)^k := by
  filter_upwards [actual_windows K B] with x hwin
  intro W a w m hW hWK hw r inst hinj hpr k hk
  obtain ⟨hstep, hbudget⟩ := hwin W a w m hW hWK hw r hinj hpr
  let M := baseMass (lower x) (upper x) W (z x)
  let S := stateScore (lower x) (upper x) W a M
  have h := GoldbachAzuma.history_even_moment (α := fun j => ZMod (r j))
    (fun j h => S (past r j h)) (S empty) (fun _ => rfl) (fun j => 15 / (r j : ℝ)) m
    hstep (V := 225) (w := (w : ℝ)) (by norm_num)
    (by exact_mod_cast (show 0 < w by omega)) hbudget hk
  simpa only [show (2 : ℝ) * 225 = 450 by norm_num] using h
end GoldbachSieveProcess
end
section
open Finset GoldbachSieveProcess GoldbachRealWindow
open GoldbachSieveClassBounds (classSurvivors)
namespace GoldbachSurvivorHistory
def moduli (r : ℕ → ℕ) (m : ℕ) : Finset ℕ := (range m).image r
def coord (r : ℕ → ℕ) (m : ℕ) (i : Fin m) : moduli r m :=
  ⟨r i.val, mem_image.mpr ⟨i.val, mem_range.mpr i.isLt, rfl⟩⟩
noncomputable def indexEquiv (r : ℕ → ℕ) (hinj : Function.Injective r) (m : ℕ) :
    Fin m ≃ moduli r m := Equiv.ofBijective (coord r m) (by
  constructor
  · intro i j h
    exact Fin.ext (hinj (congrArg Subtype.val h))
  · intro p
    obtain ⟨i, hi, he⟩ := mem_image.mp p.prop
    exact ⟨⟨i, mem_range.mp hi⟩, Subtype.ext he⟩)
noncomputable def historyRowEquiv (r : ℕ → ℕ) (hinj : Function.Injective r) (m : ℕ) :
    History r m ≃ ResidueRow (moduli r m) :=
  Equiv.piCongrLeft (fun p : moduli r m ↦ ZMod p.val) (indexEquiv r hinj m)
theorem historyRowEquiv_at_index (r : ℕ → ℕ) (hinj : Function.Injective r) {m : ℕ}
    (h : History r m) (i : Fin m) :
    historyRowEquiv r hinj m h (indexEquiv r hinj m i) = h i :=
  Equiv.piCongrLeft_apply_apply _ _ _ _
theorem past_at_index (r : ℕ → ℕ) (hinj : Function.Injective r) {m : ℕ}
    (h : History r m) (i : Fin m) :
    (r i.val ∈ (past r m h).primes ↔ h i ≠ 0) ∧
      (h i ≠ 0 → (past r m h).digit (r i.val) = h i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    let old := past r m (Fin.init h)
    have hfresh : r m ∉ old.primes := by
      intro hp
      obtain ⟨j, hj, he⟩ := mem_past (Fin.init h) hp
      exact hj.ne (hinj he).symm
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · change (r m ∈ (record old (h (Fin.last m))).primes ↔ h (Fin.last m) ≠ 0) ∧ _
      by_cases hz : h (Fin.last m) = 0
      · simp [past, record, hz, old] at hfresh ⊢
        exact hfresh
      · simp [past, record, hz, old]
    · have hdiff : r k.val ≠ r m := fun he ↦ k.isLt.ne (hinj he)
      have hi := ih (Fin.init h) k
      by_cases hz : h (Fin.last m) = 0
      · simpa [past, record, hz, old, Fin.init] using hi
      · simpa [past, record, hz, hdiff, old, Fin.init] using hi
theorem past_subset_moduli (r : ℕ → ℕ) {m : ℕ} (h : History r m) :
    (past r m h).primes ⊆ moduli r m := by
  intro p hp
  obtain ⟨i, hi, he⟩ := mem_past h hp
  exact mem_image.mpr ⟨i, mem_range.mpr hi, he.symm⟩
theorem past_at_row (r : ℕ → ℕ) (hinj : Function.Injective r) {m : ℕ}
    (h : History r m) (p : moduli r m) :
    (p.val ∈ (past r m h).primes ↔ historyRowEquiv r hinj m h p ≠ 0) ∧
    (historyRowEquiv r hinj m h p ≠ 0 → (past r m h).digit p.val = historyRowEquiv r hinj m h p) := by
  obtain ⟨i, rfl⟩ := (indexEquiv r hinj m).surjective p
  simp only [historyRowEquiv_at_index]
  change (r i.val ∈ (past r m h).primes ↔ h i ≠ 0) ∧
    (h i ≠ 0 → (past r m h).digit (r i.val) = h i)
  exact past_at_index r hinj h i
theorem terminal_survivors_eq (r : ℕ → ℕ) (hinj : Function.Injective r) {m : ℕ}
    (h : History r m) (l u W a : ℕ) :
    classSurvivors l u W a (past r m h).primes (past r m h).digit =
      (classSurvivors l u W a ∅ (fun _ ↦ 0)).filter (fun x ↦ ∀ p : moduli r m,
        historyRowEquiv r hinj m h p ≠ 0 → (x : ZMod p.val) ≠ historyRowEquiv r hinj m h p) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxJ, hxa, hp, hrest⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hxJ, hxa, hp, by simp⟩, ?_⟩
    intro p hnz
    have facts := past_at_row r hinj h p
    rw [← facts.2 hnz]
    exact hrest p.val (facts.1.mpr hnz)
  · intro hx
    obtain ⟨hbase, hkeep⟩ := mem_filter.mp hx
    obtain ⟨hxJ, hxa, hp, _⟩ := mem_filter.mp hbase
    refine mem_filter.mpr ⟨hxJ, hxa, hp, ?_⟩
    intro p hp
    let q : moduli r m := ⟨p, past_subset_moduli r h hp⟩
    have facts := past_at_row r hinj h q
    have hnz := facts.1.mp hp
    change (x : ZMod q.val) ≠ (past r m h).digit q.val
    rw [facts.2 hnz]
    exact hkeep q hnz
theorem terminal_weight_eq (r : ℕ → ℕ) (hinj : Function.Injective r) {m : ℕ}
    (h : History r m) :
    weight (past r m h) = ∏ p : moduli r m,
      if historyRowEquiv r hinj m h p = 0 then 1 else 1 - 1 / ((p.val : ℝ)-1) := by
  classical
  let e := past r m h
  let v (p : ℕ) : ℝ := 1 - ((p : ℝ)-1)⁻¹
  have hset : (moduli r m).filter (fun p ↦ p ∈ e.primes) = e.primes := by
    ext p
    exact mem_filter.trans ⟨And.right, fun hp ↦ ⟨past_subset_moduli r h hp, hp⟩⟩
  calc
    _ = ∏ p ∈ moduli r m, if p ∈ e.primes then v p else 1 := by
      rw [← prod_filter, hset]
      rfl
    _ = ∏ p : moduli r m, if p.val ∈ e.primes then v p.val else 1 :=
      (prod_coe_sort (moduli r m) (fun p ↦ if p ∈ e.primes then v p else 1)).symm
    _ = _ := by
      refine prod_congr rfl fun p _ ↦ ?_
      have hm : p.val ∈ e.primes ↔ historyRowEquiv r hinj m h p ≠ 0 := (past_at_row r hinj h p).1
      by_cases hz : historyRowEquiv r hinj m h p = 0 <;> simp [hm, hz, v, one_div]
theorem stateScore_eq_survivorScore (r : ℕ → ℕ) (hinj : Function.Injective r) {m : ℕ}
    (h : History r m) (l u W a : ℕ) (M : ℝ) :
    stateScore l u W a M (past r m h) = survivorScore (moduli r m)
      (classSurvivors l u W a ∅ (fun _ ↦ 0)) (fun p : ℕ ↦ 1 - 1 / ((p : ℝ)-1)) M
      (historyRowEquiv r hinj m h) := by
  unfold stateScore SieveStep.score survivorScore
  rw [terminal_survivors_eq r hinj h, terminal_weight_eq r hinj h]
theorem mean_row_equiv (r : ℕ → ℕ) [∀ i, NeZero (r i)] (hinj : Function.Injective r)
    (m : ℕ) (hp : ∀ p ∈ moduli r m, p.Prime) (F : ResidueRow (moduli r m) → ℝ) :
    finiteMean (allRows (moduli r m) hp) F =
      finiteMean (univ : Finset (History r m)) (fun h ↦ F (historyRowEquiv r hinj m h)) := by
  classical
  let : ∀ p : moduli r m, NeZero p.val := fun p ↦ ⟨(hp _ p.prop).ne_zero⟩
  change finiteMean univ F = _
  simp only [finiteMean, card_univ, (historyRowEquiv r hinj m).sum_comp F,
    Fintype.card_congr (historyRowEquiv r hinj m)]
theorem score_function_mean_eq (r : ℕ → ℕ) [∀ i, NeZero (r i)] (hinj : Function.Injective r)
    (m l u W a : ℕ) (hp : ∀ p ∈ moduli r m, p.Prime) (M : ℝ) (g : ℝ → ℝ) :
    finiteMean (allRows (moduli r m) hp) (fun row ↦ g (survivorScore (moduli r m)
      (classSurvivors l u W a ∅ (fun _ ↦ 0)) (fun p : ℕ ↦ 1 - 1 / ((p : ℝ)-1)) M row)) =
    finiteMean (univ : Finset (History r m)) (fun h ↦ g (stateScore l u W a M (past r m h))) := by
  rw [mean_row_equiv r hinj]
  congr 1
  funext h
  rw [stateScore_eq_survivorScore r hinj h]
theorem centered_moment_eq (r : ℕ → ℕ) [∀ i, NeZero (r i)] (hinj : Function.Injective r)
    (m l u W a : ℕ) (hp : ∀ p ∈ moduli r m, p.Prime) (M s : ℝ) (J : ℕ) :
    finiteMean (allRows (moduli r m) hp) (fun row ↦ (survivorScore (moduli r m)
      (classSurvivors l u W a ∅ (fun _ ↦ 0)) (fun p : ℕ ↦ 1 - 1 / ((p : ℝ)-1)) M row - s)^J) =
    finiteMean (univ : Finset (History r m)) (fun h ↦ (stateScore l u W a M (past r m h)-s)^J) :=
  score_function_mean_eq r hinj m l u W a hp M (fun t ↦ (t-s)^J)
end GoldbachSurvivorHistory
end
section
namespace GoldbachSieveProcess
open Finset Filter
open ActualScaleBudget (lower upper z)
open GoldbachRealWindow (finiteMean survivorScore progressionRow truncationBudget)
open GoldbachSieveClassBounds (classSurvivors)
open GoldbachSurvivorHistory (moduli)
theorem actual_progression_moment (K B : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ (W a w m : ℕ), 0 < W → (W : ℝ) ≤ (Real.log x)^K → 2 ≤ w →
      ∀ (r : ℕ → ℕ) [∀ i, NeZero (r i)], Function.Injective r →
        (∀ j < m, (r j).Prime ∧ w < r j ∧ (r j : ℝ) ≤ (Real.log x)^B ∧ W.Coprime (r j)) →
        ∀ (start N k t : ℕ), 0 < N → 1 ≤ k →
          let D := moduli r m
          let P := classSurvivors (lower x) (upper x) W a ∅ (fun _ => 0)
          let v (p : ℕ) := 1 - 1 / ((p : ℝ)-1)
          let M := baseMass (lower x) (upper x) W (z x)
          let s₀ := stateScore (lower x) (upper x) W a M empty
          let j := 2*k
          let c := 2*t+2
          let scale := (P.card : ℝ)/(M * ∏ p ∈ D, v p)
          finiteMean (range N) (fun i => (survivorScore D P v M (progressionRow D start W i)-s₀)^j) ≤
            2*(450*(k : ℝ)/w)^k + (1+|s₀|)^j * ((max 1 scale)^j *
              (truncationBudget D.card N j c + ((j+1:ℝ)*(∑ p ∈ D, (p:ℝ)⁻¹))^c/(c.factorial:ℝ))) := by
  filter_upwards [independent_moment K B, ActualScaleBudget.eventually_window_budget K]
    with x hmoment hgeometry
  intro W a w m hW hWK hw r inst hinj hpr start N k t hN hk
  let D := moduli r m
  let P := classSurvivors (lower x) (upper x) W a ∅ (fun _ => 0)
  let v (p : ℕ) := 1 - 1 / ((p : ℝ)-1)
  let M := baseMass (lower x) (upper x) W (z x)
  let S := stateScore (lower x) (upper x) W a M
  have hD (p : ℕ) (hp : p ∈ D) : p.Prime ∧ 3 ≤ p ∧ W.Coprime p := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨hpi, hwi, _, hcop⟩ := hpr i (mem_range.mp hi)
    exact ⟨hpi, by omega, hcop⟩
  have hpD (p : ℕ) (hp : p ∈ D) := (hD p hp).1
  have hv (p : ℕ) (hp : p ∈ D) : 0 < v p ∧ v p ≤ 1 := by
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast (hD p hp).2.1
    change 0 < 1-1/((p:ℝ)-1) ∧ 1-1/((p:ℝ)-1) ≤ 1
    constructor
    · apply sub_pos.mpr
      apply (div_lt_one (by linarith)).mpr
      linarith
    · linarith only [one_div_nonneg.mpr (by linarith : 0 ≤ (p:ℝ)-1)]
  obtain ⟨hz, _, _, hgeom⟩ := hgeometry
  have hlen : 0 < upper x - lower x :=
    (Nat.mul_pos hW (by omega : 0 < z x)).trans_le (hgeom W hW hWK).1
  have hM : 0 < M := by
    apply div_pos (by exact_mod_cast hlen) (mul_pos _ _)
    · exact_mod_cast Nat.totient_pos.mpr hW
    · apply Real.log_pos
      exact_mod_cast (show 1 < z x+1 by omega)
  have htransfer := GoldbachRealWindow.survivor_centered_moment D P hpD start W N (2*k) t hN
    (fun p hp => (hD p hp).2.2) v hv M (S empty) hM
  have hi := hmoment W a w m hW hWK hw r hinj hpr k hk
  have heven : Even (2*k) := ⟨k, by omega⟩
  simp only [heven.pow_abs] at hi
  have hind : finiteMean (GoldbachRealWindow.allRows D hpD)
      (fun row => (survivorScore D P v M row - S empty)^(2*k)) ≤ 2*(450*(k : ℝ)/w)^k := by
    rw [GoldbachSurvivorHistory.centered_moment_eq r hinj m (lower x) (upper x) W a hpD M
      (S empty) (2*k)]
    simpa only [finiteMean, GoldbachAzuma.mean, card_univ] using hi
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans htransfer)).trans
    (add_le_add hind le_rfl)
end GoldbachSieveProcess
end
section
namespace GoldbachRealWindow
open Finset
def windowClass (lo hi W t : ℕ) : Finset ℕ := (Ico lo hi).filter (fun n => n ≡ t [MOD W])
def classStart (lo W t : ℕ) : ℕ := lo + ((t : ZMod W) - (lo : ZMod W)).val
theorem class_progression (lo hi W t : ℕ) (hW : 0 < W) :
    let I := windowClass lo hi W t
    let a := classStart lo W t
    (range I.card).image (fun k => a+W*k) = I ∧ (hi-lo)/W ≤ I.card := by
  classical
  let : NeZero W := ⟨hW.ne'⟩
  let a := classStart lo W t
  let offset := ((t : ZMod W) - (lo : ZMod W)).val
  have ha : a = lo+offset := rfl
  have hao : offset < W := ZMod.val_lt _
  have hc : a ≡ t [MOD W] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    change ((lo+offset : ℕ) : ZMod W) = t
    rw [Nat.cast_add, show (offset : ZMod W) = (t : ZMod W)-lo from ZMod.natCast_zmod_val _]
    abel
  let N := if a < hi then (hi-1-a)/W+1 else 0
  have inN (k : ℕ) : k < N ↔ a+W*k < hi := by
    by_cases h : a < hi
    · simp only [N, ite_eq_left h, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hW]
      rw [Nat.mul_comm k W]
      omega
    · rw [show N = 0 from ite_eq_right h]
      exact iff_of_false (Nat.not_lt_zero _) (not_lt_of_ge ((le_of_not_gt h).trans (Nat.le_add_right _ _)))
  have cover : (range N).image (fun k => a+W*k) = windowClass lo hi W t := by
    ext n
    simp only [mem_image, mem_range, windowClass, mem_filter, mem_Ico]
    constructor
    · rintro ⟨k,hk,rfl⟩
      have hz : W*k ≡ 0 [MOD W] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right W k)
      have hmove := hz.add_left a
      rw [Nat.add_zero] at hmove
      exact ⟨⟨by omega, (inN k).1 hk⟩, hmove.trans hc⟩
    · rintro ⟨⟨hn, hn'⟩, hr⟩
      have hmod : (n-lo) % W = offset := by
        rw [← ZMod.val_natCast]
        unfold offset
        rw [Nat.cast_sub hn, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr]
      have hrep := Nat.mod_add_div (n-lo) W
      rw [hmod] at hrep
      have heq : a+W*((n-lo)/W) = n := by omega
      exact ⟨(n-lo)/W, (inN _).2 (heq.le.trans_lt hn'), heq⟩
  have inj : Function.Injective (fun k => a+W*k) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left hW (Nat.add_left_cancel h)
  have hcard : (windowClass lo hi W t).card = N := by
    rw [← cover, card_image_of_injective _ inj, card_range]
  change (range (windowClass lo hi W t).card).image (fun k => a+W*k) = _ ∧ _
  rw [hcard]
  refine ⟨cover, ?_⟩
  by_contra! hlt
  have hdiv : W*((hi-lo)/W) ≤ hi-lo := by
    simpa only [Nat.mul_comm W] using Nat.div_mul_le_self (hi-lo) W
  have hm := Nat.mul_le_mul_left W (Nat.succ_le_of_lt hlt)
  rw [Nat.mul_succ] at hm
  have hlh : lo ≤ hi := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le, Nat.zero_div] at hlt
    omega
  have bad := (inN N).2 (by omega)
  omega
theorem class_mean_eq (lo hi W t : ℕ) (hW : 0 < W) (f : ℕ → ℝ) :
    finiteMean (windowClass lo hi W t) f =
      sampleMean (windowClass lo hi W t).card (fun k => f (classStart lo W t + W*k)) := by
  classical
  let I := windowClass lo hi W t
  let a := classStart lo W t
  have inj : Function.Injective (fun k => a+W*k) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left hW (Nat.add_left_cancel h)
  have h := (class_progression lo hi W t hW).1
  change (∑ n ∈ I, f n)/(I.card : ℝ) = (∑ k ∈ range I.card, f (a+W*k))/(I.card:ℝ)
  congr 1
  calc
    (∑ n ∈ I, f n) = ∑ n ∈ (range I.card).image (fun k => a+W*k), f n := by
      rw [show (range I.card).image (fun k => a+W*k) = I from h]
    _ = _ := sum_image (fun _ _ _ _ eq => inj eq)
end GoldbachRealWindow
end
section
namespace GoldbachRealWindow
open Finset Filter
theorem eventual_transfer_error (A G η : ℝ) (hA : 0 ≤ A) (hG : 1 ≤ G) (hη : 0 < η) :
    ∀ᶠ u : ℝ in atTop, ∀ v N J m : ℕ, ∀ S F : ℝ,
      (v:ℝ) ≤ Real.exp (G*u) → Real.exp (η*Real.exp u) ≤ N →
      (J+1:ℝ) ≤ G*u → u^3 ≤ m → (m:ℝ) ≤ G*u^3 →
      0 ≤ S → S ≤ G*u → 0 ≤ F → F ≤ Real.exp (G*u^2) →
      F * (truncationBudget v N J m + ((J+1:ℝ)*S)^m/(m.factorial:ℝ)) ≤ Real.exp (-A*u) := by
  have hratio := (Real.tendsto_exp_div_pow_atTop 4).eventually_ge_atTop
    ((3*G^2+G+A+1)/η)
  filter_upwards [hratio, eventually_ge_atTop (1:ℝ), eventually_ge_atTop (G+A+1),
    eventually_ge_atTop ((Real.exp 1)^2*G^2)] with u hratio hu hpoly hlarge
  intro v N J m S F hv hN hJ hm₁ hm₂ hS₀ hS hF₀ hF
  have hu₀ : 0 < u := by linarith
  have hG₀ : 0 < G := by linarith
  have hm : 0 < m := by exact_mod_cast (lt_of_lt_of_le (pow_pos hu₀ 3) hm₁)
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hNr : (0:ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hN
  have hu2 : u ≤ u^2 := by simpa only [pow_one] using pow_le_pow_right₀ hu (show 1 ≤ 2 by decide)
  have h24 : u^2 ≤ u^4 := pow_le_pow_right₀ hu (by decide)
  have h14 : 1 ≤ u^4 := one_le_pow₀ hu
  have hden : (3*G^2+G+A+1)*u^4 ≤ η*Real.exp u := by
    have hx := (le_div_iff₀ (pow_pos hu₀ 4)).mp hratio
    field_simp [hη.ne'] at hx
    nlinarith only [hx]
  have hden' : G*u^2 + (1+2*G*u)*m + A*u + 1 ≤ η*Real.exp u := by
    have hcoef : 1+2*G*u ≤ 3*G*u := by nlinarith [one_le_mul_of_one_le_of_one_le hG hu]
    have hmupper := mul_le_mul hcoef hm₂ hmr.le (by positivity : 0 ≤ 3*G*u)
    have h24' := mul_le_mul_of_nonneg_left h24 hG₀.le
    have h14' := mul_le_mul_of_nonneg_left (hu2.trans h24) hA
    nlinarith only [hmupper, h24', h14', h14, hden]
  have hdec : G*u^2 + A*u + 1 ≤ (m:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hu2 hA
    have h2 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg u)
    have h3 : 1 ≤ u^2 := one_le_pow₀ hu
    nlinarith only [h1,h2,h3,hm₁]
  have hposE : 0 < Real.exp 1 := Real.exp_pos _
  have hJexp := hJ.trans (by linarith [Real.add_one_le_exp (G*u)] : G*u ≤ Real.exp (G*u))
  have hterm₁ : F * truncationBudget v N J m ≤ Real.exp (-A*u-1) := by
    have hbudget := truncationBudget_le (N:=N) (j:=J) (m:=m)
      (Real.one_le_exp (by positivity : 0 ≤ G*u)) hv
    have hbase : Real.exp (G*u)*(J+1:ℝ) ≤ Real.exp (2*G*u) := by
      rw [show 2*G*u = G*u+G*u by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_left hJexp (Real.exp_pos _).le
    have hb := pow_le_pow_left₀ (by positivity) hbase m
    have he : (m+1:ℝ) ≤ Real.exp (m:ℝ) := Real.add_one_le_exp _
    have hnum : (m+1:ℝ) * (Real.exp (G*u)*(J+1:ℝ))^m ≤ Real.exp ((1+2*G*u)*m) := by
      have h := mul_le_mul he hb (by positivity) (Real.exp_pos _).le
      rw [← Real.exp_nat_mul, ← Real.exp_add] at h
      convert h using 2; ring
    calc
      _ ≤ F * (((m+1:ℝ) * (Real.exp (G*u)*(J+1:ℝ))^m)/N) :=
        mul_le_mul_of_nonneg_left hbudget hF₀
      _ = (F * ((m+1:ℝ) * (Real.exp (G*u)*(J+1:ℝ))^m))/N := by ring
      _ ≤ (Real.exp (G*u^2) * Real.exp ((1+2*G*u)*m))/Real.exp (η*Real.exp u) :=
        div_le_div₀ (by positivity) (mul_le_mul hF hnum (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _) hN
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_sub]; apply Real.exp_le_exp.mpr; linarith only [hden']
  have hterm₂ : F * (((J+1:ℝ)*S)^m/(m.factorial:ℝ)) ≤ Real.exp (-A*u-1) := by
    have hprod : (J+1:ℝ)*S ≤ (G*u)*(G*u) := mul_le_mul hJ hS hS₀ (by positivity)
    have hrat : Real.exp 1 * ((J+1:ℝ)*S) / m ≤ (Real.exp 1)⁻¹ := by
      apply (div_le_iff₀ hmr).2
      apply (le_inv_mul_iff₀ hposE).2
      have h1 := mul_le_mul_of_nonneg_right hlarge (sq_nonneg u)
      have h2 := mul_le_mul_of_nonneg_left hprod (sq_nonneg (Real.exp 1))
      nlinarith only [hm₁,h1,h2]
    have hfac := (factorial_tail_le (mul_nonneg (by positivity : 0 ≤ (J+1:ℝ)) hS₀) hm).trans
      (pow_le_pow_left₀ (by positivity) hrat m)
    calc
      _ ≤ Real.exp (G*u^2)*((Real.exp 1)⁻¹)^m :=
        mul_le_mul hF hfac (by positivity) (Real.exp_pos _).le
      _ = Real.exp (G*u^2 - m) := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hdec])
  have htwo : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [mul_add]
  calc
    _ ≤ 2 * Real.exp (-A*u-1) := by linarith only [hterm₁,hterm₂]
    _ ≤ Real.exp 1 * Real.exp (-A*u-1) := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
end GoldbachRealWindow
end
section
namespace GoldbachRealWindow
open Finset Filter
theorem eventual_class_size (K : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ W t : ℕ, 0 < W → (W:ℝ) ≤ (Real.log x)^K →
      (x:ℝ)^(1/100:ℝ) ≤ ((windowClass (x-ActualScaleBudget.H x) (x+1) W t).card : ℝ) := by
  have hw := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop K (by norm_num : (0:ℝ)<1/100)).bound (by norm_num : (0:ℝ)<1))
  have ht := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [hw, ht, eventually_ge_atTop (2:ℕ)] with x hw ht hx
  intro W t hW hWcap
  let H := ActualScaleBudget.H x
  let T := (x:ℝ)^(1/100:ℝ)
  let N := (windowClass (x-H) (x+1) W t).card
  have ht' : (2:ℝ) ≤ T := ht
  have hx' : (1:ℝ) < x := by exact_mod_cast (show 1<x by omega)
  have hl := Real.log_pos hx'
  change ‖(Real.log (x:ℝ))^K‖ ≤ 1 * ‖(x:ℝ)^(1/100:ℝ)‖ at hw
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hl K), one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) _)] at hw
  have hWle : (W:ℝ) ≤ T := hWcap.trans hw
  have hHle : H ≤ x := by
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) (209/3600))).trans
      ((Real.rpow_le_rpow_of_exponent_le hx'.le (by norm_num : (209/3600:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one (x:ℝ)))
  have hfloor : (x:ℝ)^(209/3600:ℝ) < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have hcube : T^3 ≤ (x:ℝ)^(209/3600:ℝ) := by
    change ((x:ℝ)^(1/100:ℝ))^3 ≤ _
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x)]
    apply Real.rpow_le_rpow_of_exponent_le hx'.le
    norm_num
  have hcount := (class_progression (x-H) (x+1) W t hW).2
  change (x+1-(x-H))/W ≤ N at hcount
  rw [show x+1-(x-H) = H+1 by omega] at hcount
  have hn := (Nat.lt_mul_div_succ (H+1) hW).trans_le
    (Nat.mul_le_mul_left W (Nat.add_le_add_right hcount 1))
  have hobs : (H:ℝ)+1 < (W:ℝ)*((N:ℝ)+1) := by exact_mod_cast hn
  change T ≤ (N:ℝ)
  by_contra! hsmall
  have h1 : T+1 ≤ T^2 := by nlinarith [mul_nonneg (show 0 ≤ T-2 by linarith) (show 0 ≤ T by linarith)]
  have h2 := mul_le_mul hWle (show (N:ℝ)+1 ≤ T+1 by linarith only [hsmall])
    (by positivity : 0 ≤ (N:ℝ)+1) (show 0 ≤ T by linarith)
  nlinarith only [hcube,hfloor,hobs,h2,mul_le_mul_of_nonneg_left h1 (show 0 ≤ T by linarith)]
noncomputable def retention (p : ℕ) : ℝ := 1 - ((p:ℝ)-1)⁻¹
private theorem coordinate_budgets {Q : ℝ} (hQ : 1 ≤ Q) (D : Finset ℕ)
    (hD : ∀ r ∈ D, 3 ≤ r ∧ (r:ℝ) ≤ Q) :
    (D.card:ℝ) ≤ Q ∧ (∑ r ∈ D, (r:ℝ)⁻¹) ≤ 1+Real.log Q ∧
      1/Q ≤ ∏ r ∈ D, retention r := by
  let q := ⌊Q⌋₊
  have hq : 1 ≤ q := Nat.le_floor (by simpa using hQ)
  have hqR : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hqQ : (q:ℝ) ≤ Q := Nat.floor_le (by linarith)
  have sub : D ⊆ Icc 3 q := fun r hr => mem_Icc.mpr ⟨(hD r hr).1,Nat.le_floor (hD r hr).2⟩
  have sub' : D ⊆ Icc 1 q := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (sub hr)
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  refine ⟨?_, ?_, ?_⟩
  · apply le_trans _ hqQ
    exact_mod_cast (show D.card ≤ q by have h := card_le_card sub'; rw [Nat.card_Icc] at h; omega)
  · calc
      _ ≤ ∑ r ∈ Icc 1 q, (r:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg sub' fun r _ _ => by positivity
      _ = (harmonic q : ℝ) := by simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      _ ≤ _ := harmonic_floor_le_one_add_log Q hQ
  · exact (one_div_le_one_div_of_le hqR hqQ).trans
      (SieveHistoryBudgets.one_div_le_survivalProduct hq sub)
theorem eventual_actual_error (A K B S₀ J₀ c : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hS : 0 ≤ S₀) (hJ₀ : 0 ≤ J₀) (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop,
      let L := Real.log (x:ℝ)
      let u := Real.log L
      let m := 2*⌊u^3⌋₊+2
      ∀ W t : ℕ, 0 < W → (W:ℝ) ≤ L^K → ∀ D : Finset ℕ,
      (∀ r ∈ D, 3 ≤ r ∧ (r:ℝ) ≤ L^B) → ∀ J : ℕ, (J+1:ℝ) ≤ J₀*u →
      ∀ s : ℝ, 0 ≤ s → s ≤ L^S₀ →
        let N := (windowClass (x-ActualScaleBudget.H x) (x+1) W t).card
        let scale := s / ∏ p ∈ D, retention p
        (2/c)^J * ((1+|s|)^J * ((max 1 scale)^J *
          (truncationBudget D.card N J m + ((J+1:ℝ)*(∑ p ∈ D, (p:ℝ)⁻¹))^m/(m.factorial:ℝ))))
          ≤ L^(-A) := by
  let T := 2*(2/c)
  let E := T+2*S₀+B
  let G := 5+B+J₀+E*J₀
  have hT : 0 < T := by dsimp [T]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hG : 1 ≤ G := by dsimp [G]; linarith [mul_nonneg hE hJ₀]
  have hBG : B ≤ G := by dsimp [G]; linarith [mul_nonneg hE hJ₀]
  have hJG : J₀ ≤ G := by dsimp [G]; linarith [mul_nonneg hE hJ₀]
  have hUG : 1+B ≤ G := by dsimp [G]; linarith [mul_nonneg hE hJ₀]
  have h4G : 4 ≤ G := by dsimp [G]; linarith [mul_nonneg hE hJ₀]
  have hEG : E*J₀ ≤ G := by dsimp [G]; linarith
  have huTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have henv := huTop.eventually (eventual_transfer_error A G (1/100) hA hG (by norm_num))
  filter_upwards [henv, huTop.eventually_ge_atTop 1, eventual_class_size K,
    eventually_ge_atTop (2:ℕ)] with x henv hu hslice hx
  intro L u m W t hW hWcap D hD J hJ s hs hsU N scale
  have hux : 1 ≤ u := hu
  have hu₀ : 0 ≤ u := by linarith
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hLone : 1 ≤ L := by
    rw [← Real.exp_log hL]
    exact Real.one_le_exp hu₀
  let Q := L^B
  have hQ : 1 ≤ Q := Real.one_le_rpow hLone hB
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have Qeq : Q = Real.exp (B*u) := by
    rw [show Q=L^B by rfl, Real.rpow_def_of_pos hL]; congr 1; ring
  have Seq : L^S₀ = Real.exp (S₀*u) := by rw [Real.rpow_def_of_pos hL]; congr 1; ring
  obtain ⟨hcard, hsum, hV⟩ := coordinate_budgets hQ D hD
  let V := ∏ p ∈ D, retention p
  have hVpos : 0 < V := (one_div_pos.mpr hQpos).trans_le hV
  have hsQ : scale ≤ s*Q := by
    apply (div_le_iff₀ hVpos).2
    have hvq := (div_le_iff₀ hQpos).1 hV
    nlinarith only [mul_le_mul_of_nonneg_left hvq hs]
  have h1 : 1 ≤ Real.exp (S₀*u) := Real.one_le_exp (mul_nonneg hS hu₀)
  have h2 : 1 ≤ Real.exp (B*u) := Real.one_le_exp (mul_nonneg hB hu₀)
  have hcent : 1+|s| ≤ 2 * Real.exp (S₀*u) := by rw [abs_of_nonneg hs]; linarith [hsU.trans_eq Seq]
  have hsc : max 1 scale ≤ Real.exp (S₀*u)*Real.exp (B*u) :=
    max_le (one_le_mul_of_one_le_of_one_le h1 h2)
      ((hsQ.trans (mul_le_mul_of_nonneg_right (hsU.trans_eq Seq) hQpos.le)).trans_eq (by rw [Qeq]))
  have hTexp : T ≤ Real.exp (T*u) :=
    (show T ≤ T*u by nlinarith only [mul_le_mul_of_nonneg_left hux hT.le]).trans
      (by linarith [Real.add_one_le_exp (T*u)])
  let base := (2/c)*(1+|s|)*max 1 scale
  have hb₀ : 0 ≤ base := by dsimp [base]; positivity
  have hb : base ≤ Real.exp (E*u) := by
    calc
      _ ≤ ((2/c)*(2*Real.exp (S₀*u)))*(Real.exp (S₀*u)*Real.exp (B*u)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcent (by positivity)) hsc
          (le_trans zero_le_one (le_max_left 1 scale)) (by positivity)
      _ = T * Real.exp (S₀*u + S₀*u + B*u) := by dsimp [T]; rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ Real.exp (T*u) * Real.exp (S₀*u + S₀*u + B*u) :=
        mul_le_mul_of_nonneg_right hTexp (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [E]; ring
  have hF : base^J ≤ Real.exp (G*u^2) := by
    have hJ' : (J:ℝ) ≤ J₀*u := by linarith
    calc
      _ ≤ (Real.exp (E*u))^J := pow_le_pow_left₀ hb₀ hb _
      _ = Real.exp ((J:ℝ)*(E*u)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right hJ' (mul_nonneg hE hu₀),
          mul_le_mul_of_nonneg_right hEG (sq_nonneg u)]
  have hNc : Real.exp ((1/100:ℝ)*Real.exp u) ≤ (N:ℝ) := by
    have hn := hslice W t hW hWcap
    rw [Real.rpow_def_of_pos (by exact_mod_cast (show 0 < x by omega) : (0:ℝ)<x)] at hn
    simpa only [u, Real.exp_log hL, L, mul_comm] using hn
  have hml : u^3 ≤ (m:ℝ) := by
    have ht := Nat.lt_floor_add_one (u^3)
    dsimp only [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊u^3⌋₊]
  have hmh : (m:ℝ) ≤ G*u^3 := by
    have ht := Nat.floor_le (pow_nonneg hu₀ 3)
    have h3 : 1 ≤ u^3 := one_le_pow₀ hux
    dsimp only [m]; push_cast
    nlinarith only [ht,h3,mul_le_mul_of_nonneg_right h4G (pow_nonneg hu₀ 3)]
  have hrec : (∑ r ∈ D, (r:ℝ)⁻¹) ≤ G*u := by
    rw [Qeq, Real.log_exp] at hsum
    have h1 := mul_le_mul_of_nonneg_right hUG hu₀
    linarith
  have hcount := hcard.trans (Qeq.le.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hBG hu₀)))
  have hall := henv D.card N J m _ (base^J) hcount hNc
    (hJ.trans (mul_le_mul_of_nonneg_right hJG hu₀)) hml hmh
    (sum_nonneg fun p _ => by positivity) hrec (pow_nonneg hb₀ J) hF
  change base^J * _ ≤ Real.exp (-A*u) at hall
  rw [Real.rpow_def_of_pos hL, show Real.log L * (-A) = -A*u by dsimp only [u]; ring]
  convert hall using 1
  simp only [base, mul_pow]; ring
end GoldbachRealWindow
end
section
open Finset Filter
namespace CanonicalWheelCoordinates
open ActualScaleBudget (Y z R lower upper)
open GoldbachLiInitialMass (wheel)
open GoldbachSieveClassBounds (classSurvivors mainMass sieveError)
open GoldbachSieveProcess (baseMass stateScore empty)
open GoldbachSurvivorHistory (moduli)
noncomputable def w (K : ℝ) (x : ℕ) : ℕ := ⌊K * Real.log (Real.log x)⌋₊
noncomputable def Q (B : ℝ) (x : ℕ) : ℕ := ⌊Real.log (Y x : ℝ) ^ B⌋₊
noncomputable def D (K B : ℝ) (x : ℕ) : Finset ℕ :=
  (Q B x).primesLE.filter (w K x < ·)
noncomputable def r (K B : ℝ) (x j : ℕ) : ℕ :=
  if hj : j < (D K B x).card then ((D K B x).orderIsoOfFin rfl ⟨j, hj⟩).val
  else Q B x + 1 + (j - (D K B x).card)
theorem coordinate_mem {K B : ℝ} {x j : ℕ} (hj : j < (D K B x).card) :
    r K B x j ∈ D K B x := by
  rw [r, dite_eq_left hj]
  exact ((D K B x).orderIsoOfFin rfl ⟨j, hj⟩).property
theorem r_injective (K B : ℝ) (x : ℕ) : Function.Injective (r K B x) := by
  intro i j hij
  by_cases hi : i < (D K B x).card <;> by_cases hj : j < (D K B x).card
  · simp only [r, dite_eq_left hi, dite_eq_left hj] at hij
    have h := ((D K B x).orderIsoOfFin rfl).injective (Subtype.ext hij)
    exact congrArg Fin.val h
  · have hle := Nat.le_of_mem_primesLE (mem_filter.mp (coordinate_mem hi)).1
    rw [show r K B x j = _ from dite_eq_right hj] at hij
    omega
  · have hle := Nat.le_of_mem_primesLE (mem_filter.mp (coordinate_mem hj)).1
    rw [show r K B x i = _ from dite_eq_right hi] at hij
    omega
  · simp only [r, dite_eq_right hi, dite_eq_right hj] at hij
    omega
instance (K B : ℝ) (x j : ℕ) : NeZero (r K B x j) := by
  constructor
  by_cases hj : j < (D K B x).card
  · exact (Nat.prime_of_mem_primesLE (mem_filter.mp (coordinate_mem hj)).1).ne_zero
  · rw [r, dite_eq_right hj]; omega
theorem moduli_r (K B : ℝ) (x : ℕ) :
    moduli (r K B x) (D K B x).card = D K B x := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact coordinate_mem (mem_range.mp hi)
  · intro hp
    obtain ⟨i, hi⟩ := ((D K B x).orderIsoOfFin rfl).surjective ⟨p, hp⟩
    refine mem_image.mpr ⟨i.val, mem_range.mpr i.isLt, ?_⟩
    rw [r, dite_eq_left i.isLt]
    exact congrArg Subtype.val hi
structure WindowFacts (K B : ℝ) (x : ℕ) : Prop where
  two_le_w : 2 ≤ w K x
  wheel_pos : 0 < wheel K x
  wheel_le : (wheel K x : ℝ) ≤ Real.log (x : ℝ) ^ (K * Real.log 4)
  cutoff_le_log : (Q B x : ℝ) ≤ Real.log (x : ℝ) ^ B
  cutoff_le_z : Q B x ≤ z x
  cutoff_lt_lower : Q B x < lower x
  z_pos : 0 < z x
  z_lt_lower : z x < lower x
  interval_nonempty : lower x < upper x
  injective : Function.Injective (r K B x)
  moduli_eq : moduli (r K B x) (D K B x).card = D K B x
  prime_prefix : ∀ j < (D K B x).card, (r K B x j).Prime ∧ w K x < r K B x j ∧
    (r K B x j : ℝ) ≤ Real.log (x : ℝ) ^ B ∧ (wheel K x).Coprime (r K B x j)
  moduli_subset : D K B x ⊆ (Q B x).primesLE
  covers : ∀ p ∈ (Q B x).primesLE, p ∣ wheel K x ∨ p ∈ D K B x
  three_le : ∀ p ∈ D K B x, 3 ≤ p
  baseMass_pos : 0 < baseMass (lower x) (upper x) (wheel K x) (z x)
  card_le_five_baseMass : ∀ a : ℕ,
    ((classSurvivors (lower x) (upper x) (wheel K x) a ∅ (fun _ => 0)).card : ℝ) ≤
       5 * baseMass (lower x) (upper x) (wheel K x) (z x)
  score_le_five : ∀ a : ℕ, stateScore (lower x) (upper x) (wheel K x) a
    (baseMass (lower x) (upper x) (wheel K x) (z x)) empty ≤ 5
theorem eventually_windowFacts {K B : ℝ} (hK : 0 < K) (hB : 2 ≤ B) :
    ∀ᶠ x : ℕ in atTop, WindowFacts K B x := by
  let d := K * Real.log 4
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hww : Tendsto (fun x : ℕ => K * Real.log (Real.log (x : ℝ))) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hK).mpr (Real.tendsto_log_atTop.comp hlog)
  filter_upwards [hww.eventually_ge_atTop 2, hlog.eventually_ge_atTop 1,
    ActualScaleBudget.eventually_window_budget d, ActualScaleBudget.eventually_logPower_le_z d,
    ActualScaleBudget.eventually_logPower_le_z B, eventually_ge_atTop (1 : ℕ)]
    with x hwlog hlx hg hzd hzB hx1
  change 2 ≤ K * Real.log (Real.log (x : ℝ)) at hwlog
  change 1 ≤ Real.log (x : ℝ) at hlx
  let W := wheel K x
  let M := baseMass (lower x) (upper x) W (z x)
  have hw : 2 ≤ w K x := (Nat.le_floor_iff (by linarith only [hwlog])).mpr (by exact_mod_cast hwlog)
  have hW : 0 < W := primorial_pos _
  have hWL : (W : ℝ) ≤ Real.log (x : ℝ) ^ d := GoldbachLiInitialMass.wheel_le hK.le hlx
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hY : 1 ≤ Y x := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hx (by norm_num))
  have hY' : (1 : ℝ) ≤ Y x := by exact_mod_cast hY
  have hYx : (Y x : ℝ) ≤ x := by
    calc
      _ ≤ (x : ℝ) ^ (13/25 : ℝ) := Nat.floor_le (by positivity)
      _ ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = _ := Real.rpow_one _
  have hQL : (Q B x : ℝ) ≤ Real.log (x : ℝ) ^ B := by
    apply (Nat.floor_le (Real.rpow_nonneg (Real.log_nonneg hY') B)).trans
    exact Real.rpow_le_rpow (Real.log_nonneg hY') (Real.log_le_log (by linarith only [hY']) hYx)
      (by linarith only [hB])
  have hQz : Q B x ≤ z x := by exact_mod_cast hQL.trans hzB
  obtain ⟨hz, hlevel, hl, hbudgets⟩ := hg
  obtain ⟨hwidth, herr⟩ := hbudgets W hW hWL
  have hWz : W ≤ z x := by exact_mod_cast hWL.trans hzd
  have hWwidth : W ≤ upper x - lower x :=
    (show W ≤ W * z x by simpa using Nat.mul_le_mul_left W hz).trans hwidth
  have hlen : 0 < upper x - lower x := hW.trans_le hWwidth
  have hM : 0 < M := by
    apply div_pos (by exact_mod_cast hlen) (mul_pos _ _)
    · exact_mod_cast Nat.totient_pos.mpr hW
    · exact Real.log_pos (by exact_mod_cast (show 1 < z x + 1 by omega))
  have hsmall : W.primeFactors ⊆ (z x).primesLE := fun p hp => Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd hW (Nat.dvd_of_mem_primeFactors hp)).trans hWz, Nat.prime_of_mem_primeFactors hp⟩
  have herrle : sieveError (R x) ≤ M := by
    have hs : (z x : ℝ)^2 * sieveError (R x) ≤ M := by simpa only [M, baseMass, sieveError, mul_assoc] using herr
    have hz' : (1 : ℝ) ≤ z x := by exact_mod_cast hz
    have he : 0 ≤ sieveError (R x) := by unfold sieveError; positivity
    exact (le_mul_of_one_le_left he (one_le_pow₀ hz')).trans hs
  have hcard (a : ℕ) : ((classSurvivors (lower x) (upper x) W a ∅ (fun _ => 0)).card : ℝ) ≤ 5*M := by
    have hh := GoldbachSieveClassBounds.interval_class_le_four_main_add (a := a) hz hlevel hl hW
      hsmall ∅ (by simp) (by simp) (fun _ => 0) (by simp) hWwidth
    have hmain : mainMass (upper x - lower x) W (z x) ∅ = M := by
      simp [mainMass, GoldbachSieveClassBounds.survival, M, baseMass]
    rw [hmain] at hh
    linarith only [hh, herrle]
  refine ⟨hw, hW, hWL, hQL, hQz, hQz.trans_lt hl, by omega, hl,
    Nat.sub_pos_iff_lt.mp hlen, r_injective K B x, moduli_r K B x, ?_, filter_subset _ _,
    ?_, ?_, hM, hcard, ?_⟩
  · intro j hj
    obtain ⟨hp, hwj⟩ := mem_filter.mp (coordinate_mem hj)
    have hpr := Nat.prime_of_mem_primesLE hp
    have hcop : W.Coprime (r K B x j) := by
      apply Nat.Coprime.symm
      apply hpr.coprime_iff_not_dvd.mpr
      change ¬r K B x j ∣ primorial (w K x)
      exact fun hh => (not_le_of_gt hwj) (hpr.dvd_primorial_iff.mp hh)
    exact ⟨hpr, hwj, (by exact_mod_cast Nat.le_of_mem_primesLE hp : (r K B x j : ℝ) ≤ Q B x).trans hQL, hcop⟩
  · intro p hp
    by_cases hpw : p ≤ w K x
    · exact Or.inl ((Nat.prime_of_mem_primesLE hp).dvd_primorial_iff.mpr hpw)
    · exact Or.inr (mem_filter.mpr ⟨hp, Nat.lt_of_not_ge hpw⟩)
  · intro p hp
    have hpw := (mem_filter.mp hp).2
    omega
  · intro a
    rw [stateScore, SieveStep.score, show GoldbachSieveProcess.weight empty = 1 from by
      simp [GoldbachSieveProcess.weight, empty], mul_one]
    exact (div_le_iff₀ hM).mpr (hcard a)
end CanonicalWheelCoordinates
end
section
namespace GoldbachEndpointParameters
open Finset Filter
noncomputable def wheelKappa (c : ℝ) : ℝ := c^2/(8*450)
noncomputable def wheelConstant (A c : ℝ) : ℝ :=
  4*(A+1)/(Real.log 2*wheelKappa c)
theorem choose_wheel_explicit (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    0 < wheelConstant A c ∧ 0 < wheelKappa c ∧ ∀ᶠ x : ℕ in atTop,
      let w := ⌊wheelConstant A c * Real.log (Real.log (x : ℝ))⌋₊
      let k := ⌊wheelKappa c * (w : ℝ)⌋₊
      2 ≤ w ∧ 1 ≤ k ∧
      (2/c)^(2*k) * (2*(450*(k : ℝ)/w)^k) ≤ 1/(Real.log x)^A := by
  let κ := c^2/(8*450)
  let K := 4*(A+1)/(Real.log 2*κ)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  have hKK : Real.log 2 * κ * K = 4*(A+1) := by
    dsimp [K]
    field_simp
  have hlim := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine ⟨hK, hκ, ?_⟩
  filter_upwards [hlim.eventually_ge_atTop (max (Real.log 2) ((4/κ + 4)/K)),
    eventually_ge_atTop (3 : ℕ)] with x hU hx
  let L := Real.log (x : ℝ)
  let u := Real.log L
  let w := ⌊K*u⌋₊
  let k := ⌊κ*(w:ℝ)⌋₊
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hu : Real.log 2 ≤ u := (le_max_left ..).trans hU
  have hKu : 4/κ + 4 ≤ K*u := by
    have hh : (4/κ+4)/K ≤ u := (le_max_right ..).trans hU
    simpa only [mul_comm K u] using (div_le_iff₀ hK).mp hh
  have hwnear : K*u < (w:ℝ)+1 := Nat.lt_floor_add_one _
  have hdiv : 0 < 4/κ := by positivity
  have hwR : (2:ℝ) ≤ w := by linarith only [hKu, hwnear, hdiv]
  have hw : 2 ≤ w := by exact_mod_cast hwR
  have hkw : 2 ≤ κ*(w:ℝ) := by
    have hh : 2/κ ≤ (w:ℝ) :=
      (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) hκ.le).trans (by linarith only [hKu,hwnear])
    simpa only [mul_comm κ (w:ℝ)] using (div_le_iff₀ hκ).mp hh
  have hk : 1 ≤ k := Nat.le_floor (by exact_mod_cast (show (1:ℝ) ≤ κ*(w:ℝ) by linarith only [hkw]))
  have hhalf : K*u/2 ≤ (w:ℝ) := by linarith only [hwnear, hwR]
  have hdec : (A+1)*u ≤ Real.log 2 * κ * (w:ℝ) / 2 := by
    have h := mul_le_mul_of_nonneg_left hhalf (mul_pos hlog2 hκ).le
    nlinarith only [h, congrArg (· * u) hKK]
  have hex (t : ℝ) : 1/L^t = Real.exp (-t*u) := by
    rw [Real.rpow_def_of_pos hL, one_div, ← Real.exp_neg]
    congr 1
    dsimp [u]
    ring
  have hg := GoldbachAzuma.scaled_moment_floor (C := 450) (c := c) (w := (w:ℝ))
    (by norm_num) hc (by linarith : (0:ℝ)<w) (fun j => 2*(450*(j:ℝ)/(w:ℝ))^j)
    (fun _ _ => le_rfl) hkw
  change (2/c)^(2*k)*(2*(450*(k:ℝ)/w)^k) ≤
    2*Real.exp (-(Real.log 2)*κ*(w:ℝ)/2) at hg
  change 2 ≤ w ∧ 1 ≤ k ∧ _ ≤ 1/L^A
  refine ⟨hw,hk,?_⟩
  rw [hex]
  apply hg.trans
  calc
    2*Real.exp (-(Real.log 2)*κ*(w:ℝ)/2) =
        Real.exp (Real.log 2 + (-(Real.log 2)*κ*(w:ℝ)/2)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hdec, hu])
theorem choose_wheel (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧ ∀ᶠ x : ℕ in atTop,
      let w := ⌊K * Real.log (Real.log (x : ℝ))⌋₊
      let k := ⌊κ * (w : ℝ)⌋₊
      2 ≤ w ∧ 1 ≤ k ∧
      (2/c)^(2*k) * (2*(450*(k : ℝ)/w)^k) ≤ 1/(Real.log x)^A := by
  exact ⟨wheelConstant A c, wheelKappa c, choose_wheel_explicit A c hA hc⟩
theorem low_count {T : Finset ℕ} (f : ℕ → ℝ) {c s : ℝ} (hc : 0 < c) (hs : c ≤ s)
    (k : ℕ) :
    ((T.filter (fun n => f n < c/2)).card : ℝ) ≤
      (T.card : ℝ) * ((2/c)^(2*k) * GoldbachRealWindow.finiteMean T (fun n => (f n - s)^(2*k))) := by
  classical
  by_cases ht : T.Nonempty
  · let bad := T.filter (fun n => f n < c/2)
    have hpow : Even (2*k) := ⟨k, by omega⟩
    have hsum : (bad.card : ℝ) * (c/2)^(2*k) ≤ ∑ n ∈ T, (f n - s)^(2*k) := by
      calc
        _ = ∑ n ∈ bad, (c/2)^(2*k) := by simp
        _ ≤ ∑ n ∈ bad, (f n - s)^(2*k) := by
          apply sum_le_sum
          intro n hn
          have hlow := (mem_filter.mp hn).2
          have hab : c/2 ≤ |f n-s| := (show c/2 ≤ -(f n-s) by linarith).trans (neg_le_abs _)
          exact (pow_le_pow_left₀ (by positivity) hab _).trans_eq (hpow.pow_abs _)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hpow.pow_nonneg _)
    have hprod : (c/2)^(2*k) * (2/c)^(2*k) = 1 := by
      rw [← mul_pow, show c / 2 * (2 / c) = 1 by field_simp, one_pow]
    have htc : (T.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ht).ne'
    have hh := mul_le_mul_of_nonneg_right hsum (by positivity : (0:ℝ) ≤ (2/c)^(2*k))
    rw [mul_assoc, hprod, mul_one] at hh
    apply hh.trans_eq
    unfold GoldbachRealWindow.finiteMean
    field_simp
  · have e := not_nonempty_iff_eq_empty.mp ht
    simp [e]
end GoldbachEndpointParameters
end
section
namespace ClassLowDensity
open Finset Filter
open ActualScaleBudget (H lower upper z)
open GoldbachLiInitialMass (wheel)
open GoldbachRealWindow (survivorScore windowClass classStart progressionRow finiteMean sampleMean truncationBudget)
open GoldbachSieveClassBounds (classSurvivors)
open GoldbachSieveProcess (stateScore baseMass empty)
theorem class_low_density_of_parameters (A c K κ : ℝ)
    (hA : 0 < A) (hc : 0 < c) (hK : 0 < K) (hκ : 0 < κ)
    (hpar : ∀ᶠ x : ℕ in atTop,
      let w := ⌊K * Real.log (Real.log (x : ℝ))⌋₊
      let k := ⌊κ * (w : ℝ)⌋₊
      2 ≤ w ∧ 1 ≤ k ∧
      (2/c)^(2*k) * (2*(450*(k : ℝ)/w)^k) ≤ 1/(Real.log x)^A) :
    ∀ B : ℝ, 2 ≤ B → ∀ᶠ x : ℕ in atTop, ∀ t a : ℕ,
      let W := wheel K x
      let P := classSurvivors (lower x) (upper x) W a ∅ (fun _ => 0)
      let M := baseMass (lower x) (upper x) W (z x)
      let J := windowClass (x-H x) (x+1) W t
      c ≤ stateScore (lower x) (upper x) W a M empty →
        ((J.filter (fun n => survivorScore (CanonicalWheelCoordinates.D K B x) P
          (fun p => 1 - 1 / ((p : ℝ) - 1)) M (fun i => (n : ZMod i.val)) < c/2)).card : ℝ) ≤
          (2 / (Real.log (x : ℝ)) ^ A) * J.card := by
  classical
  intro B hB
  let K' := K * Real.log 4
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcapt := GoldbachRealWindow.eventual_actual_error A K' B 1 (2*κ*K+1) c
    hA.le (by linarith) (by norm_num) (by positivity) hc
  filter_upwards [hpar, CanonicalWheelCoordinates.eventually_windowFacts hK hB,
    GoldbachSieveProcess.actual_progression_moment K' B, hcapt,
    GoldbachRealWindow.eventual_class_size K', hlog.eventually_ge_atTop 5,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1, eventually_ge_atTop (2 : ℕ)]
    with x hparx facts hmom herr hsize hL5 hu1 hx
  intro t a W P M J hs₀
  let L := Real.log (x : ℝ)
  let u := Real.log L
  let w := CanonicalWheelCoordinates.w K x
  let k := ⌊κ * (w : ℝ)⌋₊
  let m := ⌊u^3⌋₊
  let D := CanonicalWheelCoordinates.D K B x
  let r := CanonicalWheelCoordinates.r K B x
  let v (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1)
  let s := stateScore (lower x) (upper x) W a M empty
  let start := classStart (x-H x) W t
  let F (n : ℕ) := survivorScore D P v M (fun i => (n : ZMod i.val))
  let leading := 2 * (450 * (k : ℝ) / w)^k
  let scale := (P.card : ℝ) / (M * ∏ p ∈ D, v p)
  let err := (1+|s|)^(2*k) * ((max 1 scale)^(2*k) *
    (truncationBudget D.card J.card (2*k) (2*m+2) +
      ((((2*k : ℕ) : ℝ)+1) * (∑ p ∈ D, (p:ℝ)⁻¹))^(2*m+2) / ((2*m+2).factorial:ℝ)))
  change (5 : ℝ) ≤ L at hL5
  change 1 ≤ u at hu1
  have hL : 0 < L := by linarith
  have hs : c ≤ s := hs₀
  have hspos : 0 ≤ s := hc.le.trans hs
  have hssup : s ≤ L ^ (1 : ℝ) := by rw [Real.rpow_one]; exact (facts.score_le_five a).trans hL5
  have hwcap : (W : ℝ) ≤ L ^ K' := facts.wheel_le
  have hh : 2 ≤ w ∧ 1 ≤ k ∧ (2/c)^(2*k) * leading ≤ 1/L^A := hparx
  have hu0 : 0 ≤ u := by linarith
  have hwup : (w : ℝ) ≤ K*u := Nat.floor_le (mul_nonneg hK.le hu0)
  have hkup : (k : ℝ) ≤ κ * (K*u) :=
    (Nat.floor_le (mul_nonneg hκ.le (Nat.cast_nonneg _))).trans (mul_le_mul_of_nonneg_left hwup hκ.le)
  have horder : ((2*k : ℕ) : ℝ)+1 ≤ (2*κ*K+1)*u := by
    push_cast
    nlinarith only [hkup, hu1]
  have hD (p : ℕ) (hp : p ∈ D) : 3 ≤ p ∧ (p:ℝ) ≤ L^B := by
    refine ⟨facts.three_le p hp, ?_⟩
    exact (show (p : ℝ) ≤ CanonicalWheelCoordinates.Q B x by
      exact_mod_cast Nat.le_of_mem_primesLE (facts.moduli_subset hp)).trans facts.cutoff_le_log
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hN : 0 < J.card := by
    exact_mod_cast (Real.rpow_pos_of_pos hxpos (1/100 : ℝ)).trans_le (hsize W t facts.wheel_pos hwcap)
  have hsval : s = (P.card : ℝ) / M := by
    simp only [s, stateScore, SieveStep.score, GoldbachSieveProcess.weight, empty, Finset.prod_empty, mul_one]
    rfl
  have hscale : (s / ∏ p ∈ D, GoldbachRealWindow.retention p) = scale := by
    rw [hsval, div_div]
    simp only [scale, v, GoldbachRealWindow.retention, one_div]
  have he := herr W t facts.wheel_pos hwcap D hD (2*k) horder s hspos hssup
  dsimp only at he
  have he' : (2/c)^(2*k) * err ≤ 1/L^A := by
    rw [hscale, Real.rpow_neg hL.le, ← one_div] at he
    exact he
  have hm := hmom W a w D.card facts.wheel_pos hwcap hh.1 r
    facts.injective facts.prime_prefix start J.card k m hN hh.2.1
  dsimp only at hm
  rw [facts.moduli_eq] at hm
  have hmean_eq : finiteMean J (fun n => (F n - s)^(2*k)) =
      finiteMean (range J.card) (fun i => (survivorScore D P v M (progressionRow D start W i)-s)^(2*k)) := by
    calc
      _ = sampleMean J.card (fun i => (F (start + W*i) - s)^(2*k)) :=
        GoldbachRealWindow.class_mean_eq (x-H x) (x+1) W t facts.wheel_pos (fun n => (F n - s)^(2*k))
      _ = _ := by
        simp only [finiteMean, sampleMean, card_range]
        rfl
  have hactual : finiteMean J (fun n => (F n-s)^(2*k)) ≤ leading + err := by
    rw [hmean_eq]
    exact hm
  have hmult : 0 ≤ (2/c)^(2*k) := by positivity
  have hb := mul_le_mul_of_nonneg_left hactual hmult
  rw [mul_add] at hb
  have hh' : (2/c)^(2*k) * finiteMean J (fun n => (F n-s)^(2*k)) ≤ 2/L^A :=
    hb.trans ((add_le_add hh.2.2 he').trans_eq (by ring))
  exact (GoldbachEndpointParameters.low_count (T := J) F hc hs k).trans
    ((mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg J.card)).trans_eq (mul_comm _ _))
theorem class_low_density (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 2 ≤ B → ∀ᶠ x : ℕ in atTop, ∀ t a : ℕ,
      let W := wheel K x
      let P := classSurvivors (lower x) (upper x) W a ∅ (fun _ => 0)
      let M := baseMass (lower x) (upper x) W (z x)
      let J := windowClass (x-H x) (x+1) W t
      c ≤ stateScore (lower x) (upper x) W a M empty →
        ((J.filter (fun n => survivorScore (CanonicalWheelCoordinates.D K B x) P
          (fun p => 1 - 1 / ((p : ℝ) - 1)) M (fun i => (n : ZMod i.val)) < c/2)).card : ℝ) ≤
          (2 / (Real.log (x : ℝ)) ^ A) * J.card := by
  obtain ⟨K, κ, hK, hκ, hpar⟩ := GoldbachEndpointParameters.choose_wheel A c hA hc
  exact ⟨K, hK, class_low_density_of_parameters A c K κ hA hc hK hκ hpar⟩
end ClassLowDensity
end
section
namespace WindowBadUnion
open Finset GoldbachRealWindow
open GoldbachSieveTransfer (conv)
open GoldbachUpperModel (model)
open PositiveModelFloor (primeLogOn)
open GoldbachSieveClassBounds (classSurvivors)
open GoldbachSieveProcess (baseMass)
noncomputable def globalBad (x H : ℕ) (f : ℕ → ℝ) (τ : ℝ) : Finset ℕ :=
  (Icc (x-H) x).filter fun n => Even n ∧ f n < τ
theorem windowClass_eq_fiber (x H W t : ℕ) :
    windowClass (x-H) (x+1) W t = (Icc (x-H) x).filter (fun n => n % W = t % W) := by
  have hinterval : Ico (x-H) (x+1) = Icc (x-H) x := by
    ext n
    simp only [mem_Ico, mem_Icc, Nat.lt_succ_iff]
  unfold windowClass
  rw [hinterval]
  exact filter_congr (fun _ _ => Iff.rfl)
private theorem sum_card_fibers (s : Finset ℕ) {W : ℕ} (hW : 0 < W) :
    (∑ t ∈ range W, (((s.filter fun n => n % W = t).card) : ℝ)) = s.card := by
  have h := sum_card_fiberwise_eq_card_filter s (range W) (fun n => n % W)
  have heq : s.filter (fun n => n % W ∈ range W) = s :=
    filter_eq_self.mpr fun n _ => mem_range.mpr (Nat.mod_lt n hW)
  rw [heq] at h
  exact_mod_cast h
theorem globalBad_card_le_window {x H W : ℕ} {f : ℕ → ℝ} {τ ε : ℝ}
    (hW : 0 < W) (hε : 0 ≤ ε)
    (hlocal : ∀ t : ℕ, Even t →
      (((windowClass (x-H) (x+1) W t).filter (fun n => Even n ∧ f n < τ)).card : ℝ)
        ≤ ε * (windowClass (x-H) (x+1) W t).card) :
    ((globalBad x H f τ).card : ℝ) ≤ ε * (Icc (x-H) x).card := by
  classical
  let I := Icc (x-H) x
  let B := globalBad x H f τ
  have hfiber (s : ℕ) :
      (((B.filter fun n => n % W = s).card) : ℝ) ≤ ε * (I.filter fun n => n % W = s).card := by
    by_cases hne : (B.filter fun n => n % W = s).Nonempty
    · obtain ⟨n₀, hn₀⟩ := hne
      obtain ⟨hnB, hs⟩ := mem_filter.mp hn₀
      have heven : Even n₀ := (mem_filter.mp hnB).2.1
      have hclass : windowClass (x-H) (x+1) W n₀ = I.filter (fun n => n % W = s) := by
        rw [windowClass_eq_fiber, hs]
      have hbad : (windowClass (x-H) (x+1) W n₀).filter (fun n => Even n ∧ f n < τ)
          = B.filter (fun n => n % W = s) := by
        rw [hclass]
        ext n
        simp only [B, I, globalBad, mem_filter]
        tauto
      have h := hlocal n₀ heven
      rwa [hbad, hclass] at h
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
      exact mul_nonneg hε (Nat.cast_nonneg _)
  calc
    (B.card : ℝ) = ∑ s ∈ range W, (((B.filter fun n => n % W = s).card) : ℝ) :=
      (sum_card_fibers B hW).symm
    _ ≤ ∑ s ∈ range W, ε * ((I.filter fun n => n % W = s).card : ℝ) :=
      sum_le_sum fun s _ => hfiber s
    _ = ε * (I.card : ℝ) := by rw [← mul_sum, sum_card_fibers I hW]
theorem globalBad_card_le {x H W : ℕ} {f : ℕ → ℝ} {τ ε : ℝ}
    (hW : 0 < W) (hε : 0 ≤ ε)
    (hlocal : ∀ t : ℕ, Even t →
      (((windowClass (x-H) (x+1) W t).filter (fun n => Even n ∧ f n < τ)).card : ℝ)
        ≤ ε * (windowClass (x-H) (x+1) W t).card) :
    ((globalBad x H f τ).card : ℝ) ≤ ε * ((H : ℝ) + 1) := by
  apply (globalBad_card_le_window hW hε hlocal).trans
  apply mul_le_mul_of_nonneg_left _ hε
  exact_mod_cast (show (Icc (x-H) x).card ≤ H+1 by rw [Nat.card_Icc]; omega)
theorem globalBad_card_le_twice {x H W : ℕ} {f : ℕ → ℝ} {τ ε : ℝ}
    (hH : 0 < H) (hW : 0 < W) (hε : 0 ≤ ε)
    (hlocal : ∀ t : ℕ, Even t →
      (((windowClass (x-H) (x+1) W t).filter (fun n => Even n ∧ f n < τ)).card : ℝ)
        ≤ ε * (windowClass (x-H) (x+1) W t).card) :
    ((globalBad x H f τ).card : ℝ) ≤ 2 * ε * H := by
  apply (globalBad_card_le hW hε hlocal).trans
  have hone : (1 : ℝ) ≤ H := by exact_mod_cast hH
  nlinarith only [mul_nonneg hε (sub_nonneg.mpr hone)]
theorem floor_outside {x H n : ℕ} {f : ℕ → ℝ} {τ : ℝ} (hn : n ∈ Icc (x-H) x)
    (hev : Even n) (hgood : n ∉ globalBad x H f τ) : τ ≤ f n :=
  le_of_not_gt (fun hlt => hgood (mem_filter.mpr ⟨hn, hev, hlt⟩))
theorem actual_convolution_good_window {x H l u W Q Y z : ℕ} {D : Finset ℕ} {ε η c level : ℝ}
    (hH : 0 < H) (hW : 0 < W) (hε : 0 ≤ ε) (hη : 0 < η) (hc : 0 ≤ c)
    (hQ : Q < l) (hD : D ⊆ Q.primesLE) (h3 : ∀ r ∈ D, 3 ≤ r)
    (hcover : ∀ r ∈ Q.primesLE, r ∣ W ∨ r ∈ D) (hz : 0 < z) (hzl : z < l) (hlen : l < u)
    (hlocal : ∀ t : ℕ, Even t → ∃ a : ℕ,
      let J := windowClass (x-H) (x+1) W t
      let P := classSurvivors l u W a ∅ (fun _ => 0)
      (∀ n ∈ J, ∀ p ∈ P, n-p ∈ Ioc Y (2*Y) ∧ (n-p).Coprime W) ∧
      ((J.filter (fun n => survivorScore D P (fun r => 1 - 1 / ((r : ℝ) - 1))
        (baseMass l u W z) (fun i : D => (n : ZMod i.val)) < η)).card : ℝ) ≤ ε * J.card) :
    ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ 2 * ε * H ∧
      ∀ n ∈ Icc (x-H) x, Even n → n ∉ bad →
        c * η * ((u-l : ℕ) : ℝ) / (2 * W.totient) ≤
          conv (primeLogOn l u) (model c level Q Y) n := by
  classical
  let τ := c * η * ((u-l : ℕ) : ℝ) / (2 * W.totient)
  let f := conv (primeLogOn l u) (model c level Q Y)
  have hbad := globalBad_card_le_twice (x := x) (H := H) (f := f) (τ := τ) hH hW hε (by
    intro t ht
    obtain ⟨a, hband, hsmall⟩ := hlocal t ht
    let P := classSurvivors l u W a ∅ (fun _ => 0)
    have hP (p : ℕ) (hp : p ∈ P) : p ∈ Ico l u ∧ p.Prime :=
      ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1⟩
    apply le_trans _ hsmall
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hnJ, _, hnlow⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hnJ, lt_of_not_ge ?_⟩
    intro hscore
    exact (not_lt_of_ge (PositiveModelFloor.convolution_floor_baseMass hQ hD h3 hcover hP
      (hband n hnJ) hW hz hzl hlen hη hc hscore)) hnlow)
  exact ⟨globalBad x H f τ, hbad, fun n hn hev hgood => floor_outside hn hev hgood⟩
end WindowBadUnion
end
section
namespace SieveInitialScore
open Finset GoldbachLiInitialMass ActualScaleBudget
open GoldbachSieveClassBounds (classSurvivors)
open GoldbachSieveProcess (empty weight stateScore baseMass)
theorem candidates_eq_classSurvivors (x : ℕ) {W a : ℕ} (ha : a < W) :
    candidates x W a = classSurvivors (lower x) (upper x) W a empty.primes empty.digit := by
  classical
  apply filter_congr
  intro p _
  constructor
  · rintro ⟨hp, hres⟩
    refine ⟨hres.trans (Nat.mod_eq_of_lt ha).symm, hp, ?_⟩
    simp [empty]
  · rintro ⟨hres, hp, _⟩
    exact ⟨hp, (show Nat.mod p W = Nat.mod a W from hres).trans (Nat.mod_eq_of_lt ha)⟩
theorem log_cutoff_ge {x : ℕ} (hx : 0 < x) :
    Real.log (x : ℝ) / 64 ≤ Real.log ((z x : ℝ) + 1) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  calc
    _ = Real.log ((x : ℝ) ^ (1 / 64 : ℝ)) := by rw [Real.log_rpow hxR]; ring
    _ ≤ _ := Real.log_le_log (Real.rpow_pos_of_pos hxR _) (Nat.lt_floor_add_one _).le
end SieveInitialScore
end
section
open Finset Filter
namespace GoldbachEndpoint
def exception (n : ℕ) : Prop :=
  4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p))
instance (n : ℕ) : Decidable (exception n) := by
  unfold exception
  infer_instance
noncomputable def blockWidth (s : ℝ) (z : ℕ) : ℕ := ⌊(z : ℝ) ^ s⌋₊ + 1
def ForwardWindowEstimate (s : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ Z : ℕ, ∀ z ≥ Z,
    (((Icc z (z + ⌊(z : ℝ) ^ s⌋₊)).filter exception).card : ℝ)
      ≤ C * (blockWidth s z : ℝ) / (Real.log (z : ℝ)) ^ A
private theorem cover (P : ℕ → Prop) [DecidablePred P] (w : ℕ → ℕ)
    (U : ℕ) (d : ℝ) (hd : 0 ≤ d) (n l : ℕ)
    (hb : ∀ z, l ≤ z → z < l + n → 0 < w z ∧ w z ≤ U ∧
      (((Ico z (z + w z)).filter P).card : ℝ) ≤ d * (w z : ℝ)) :
    (((Ico l (l + n)).filter P).card : ℝ) ≤ d * ((n : ℝ) + U) := by
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simpa using mul_nonneg hd (Nat.cast_nonneg U : 0 ≤ (U : ℝ))
    obtain ⟨hw, hU, hfirst⟩ := hb l le_rfl (by omega)
    by_cases hshort : n ≤ w l
    · have hsub : (Ico l (l+n)).filter P ⊆ (Ico l (l+w l)).filter P := by
        intro z hz
        simp only [mem_filter, mem_Ico] at hz ⊢
        exact ⟨⟨hz.1.1, by omega⟩, hz.2⟩
      calc
        _ ≤ (((Ico l (l + w l)).filter P).card : ℝ) := by
          exact_mod_cast card_le_card hsub
        _ ≤ d * (w l : ℝ) := hfirst
        _ ≤ d * ((n : ℝ) + U) := by
          apply mul_le_mul_of_nonneg_left _ hd
          exact_mod_cast (show w l ≤ n + U by omega)
    have hend : l + w l + (n - w l) = l + n := by omega
    have htail := ih (n - w l) (by omega) (l + w l) (by
      intro z hz hzn
      exact hb z (by omega) (by omega))
    rw [hend] at htail
    have hsub : (Ico l (l+n)).filter P ⊆
        (Ico l (l+w l)).filter P ∪ (Ico (l+w l) (l+n)).filter P := by
      intro z hz
      simp only [mem_filter, mem_Ico] at hz
      simp only [mem_union, mem_filter, mem_Ico]
      by_cases hcut : z < l + w l
      · exact Or.inl ⟨⟨hz.1.1, hcut⟩, hz.2⟩
      · exact Or.inr ⟨⟨by omega, hz.1.2⟩, hz.2⟩
    calc
      _ ≤ (((Ico l (l+w l)).filter P).card : ℝ) +
          (((Ico (l+w l) (l+n)).filter P).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ d * (w l : ℝ) + d * (((n-w l : ℕ) : ℝ) + U) := add_le_add hfirst htail
      _ = d * ((n : ℝ) + U) := by
        rw [Nat.cast_sub (by omega : w l ≤ n)]
        ring
private noncomputable def width (X : ℕ) : ℕ :=
  max 1 ⌈(X : ℝ) ^ (7 / 120 : ℝ) * Real.log (X : ℝ)⌉₊
private theorem eventually_small_width : ∀ᶠ X : ℕ in atTop, 8 * width X ≤ X := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 7 / 120)).bound
    (by norm_num : (0 : ℝ) < 1 / 16)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog,
    eventually_ge_atTop (16 : ℕ)] with X h hX
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog0 := Real.log_natCast_nonneg X
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog0,
    abs_of_nonneg (Real.rpow_nonneg hx.le _)] at h
  have hraw : (X : ℝ) ^ (7/120 : ℝ) * Real.log X ≤ (X : ℝ) / 16 := by
    calc
      _ ≤ (X : ℝ) ^ (7/120 : ℝ) * (1/16 * (X : ℝ) ^ (1-7/120 : ℝ)) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le _)
      _ = (X : ℝ) ^ ((7/120 : ℝ) + (1-7/120)) / 16 := by
        rw [Real.rpow_add hx]
        ring
      _ = (X : ℝ) / 16 := by norm_num
  have hnat : (16 : ℝ) ≤ X := by exact_mod_cast hX
  have hceil := Nat.ceil_lt_add_one
    (mul_nonneg (Real.rpow_nonneg hx.le (7/120 : ℝ)) hlog0)
  have hbound : (8 : ℝ) * (⌈(X : ℝ) ^ (7/120 : ℝ) * Real.log X⌉₊ : ℕ) ≤ X := by
    linarith
  unfold width
  rcases le_total 1 ⌈(X : ℝ) ^ (7/120 : ℝ) * Real.log X⌉₊ with hmax | hmax
  · rw [max_eq_right hmax]
    exact_mod_cast hbound
  · rw [max_eq_left hmax]
    omega
theorem frozen_of_forward_estimate {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 7/120)
    (short : ForwardWindowEstimate s) :
    ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℝ) (x4 : ℝ),       (0 : ℝ) < x3 ∧         (0 : ℝ) < x4 ∧           ∃ (x5 : ℕ),             ∀ x6 ≥ x5,               ∀ (x8 : ℕ),                 x6 / (2 : ℕ) ≤ x8 →                   x8 ≤ x6 →                     have x11 : ℕ := Max.max (1 : ℕ) ⌈↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3⌉₊;                     ↑{x12 ∈ Finset.Icc (x8 - x11) x8 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x11 / Real.log ↑x6 ^ x1 := by
  intro A hA
  obtain ⟨C, hC, Z, hZ⟩ := short A hA
  let K : ℝ := C * (2 : ℝ) ^ A
  have hK : 0 < K := mul_pos hC (by positivity)
  refine ⟨1, 3*K, zero_lt_one, by positivity, ?_⟩
  apply Filter.eventually_atTop.1
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [eventually_small_width, hlog, eventually_ge_atTop (8 * Z + 64)] with X hsmall hlogX hX
  change 2 ≤ Real.log (X : ℝ) at hlogX
  intro r hr hrX
  simp only [Real.rpow_one]
  change (((Icc (r-width X) r).filter exception).card : ℝ) ≤
    3*K*(width X : ℝ) / (Real.log (X : ℝ)) ^ A
  have hW : 1 ≤ width X := le_max_left _ _
  have hWr : width X ≤ r := by omega
  have hlX : 0 < Real.log (X : ℝ) := by linarith
  let d := K / (Real.log (X : ℝ)) ^ A
  have hd : 0 < d := div_pos hK (Real.rpow_pos_of_pos hlX _)
  have hlen : r - width X + (width X + 1) = r + 1 := by omega
  have bound := cover exception (blockWidth s) (width X) d hd.le (width X + 1) (r-width X) (by
    intro z hz hzr
    rw [hlen] at hzr
    have hzX : z ≤ X := by omega
    have hzZ : Z ≤ z := by omega
    have hz8 : 8 ≤ z := by omega
    have hcomp : X ≤ 8 * z := by omega
    have h8r : (8 : ℝ) ≤ z := by exact_mod_cast hz8
    have hXz : (X : ℝ) ≤ (z : ℝ) ^ 2 := by
      have h := (show (X : ℝ) ≤ 8 * (z : ℝ) by exact_mod_cast hcomp)
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ z by positivity) (sub_nonneg.mpr h8r)]
    have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith)
    have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hlogs := Real.log_le_log hXpos hXz
    rw [Real.log_pow] at hlogs
    have hlogs' : Real.log (X : ℝ) ≤ 2 * Real.log (z : ℝ) := by simpa using hlogs
    have hpow := Real.rpow_le_rpow hlX.le hlogs' hA.le
    rw [Real.mul_rpow (by norm_num) hlogz.le] at hpow
    have hXone : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have hsm : (z : ℝ) ^ s ≤ (X : ℝ) ^ (7/120 : ℝ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg z) (by exact_mod_cast hzX) hs).trans
        (Real.rpow_le_rpow_of_exponent_le hXone hs')
    have hge := Real.one_le_rpow hXone (by norm_num : (0 : ℝ) ≤ 7/120)
    have hf := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg z) s)
    have hwreal : (blockWidth s z : ℝ) ≤ (X : ℝ) ^ (7/120 : ℝ) * Real.log X := by
      simp only [blockWidth, Nat.cast_add, Nat.cast_one]
      nlinarith [mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) (7/120 : ℝ))
        (sub_nonneg.mpr hlogX)]
    have hwu : blockWidth s z ≤ width X := by
      apply le_trans _ (le_max_right _ _)
      exact_mod_cast hwreal.trans (Nat.le_ceil _)
    refine ⟨by simp [blockWidth], hwu, ?_⟩
    have hI : Ico z (z + blockWidth s z) = Icc z (z + ⌊(z : ℝ) ^ s⌋₊) := by
      ext v
      simp only [mem_Ico, mem_Icc, blockWidth]
      omega
    rw [hI]
    refine (hZ z hzZ).trans ?_
    have hfrac : C / (Real.log (z : ℝ))^A ≤ d := by
      apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hlogz _) (Real.rpow_pos_of_pos hlX _)).2
      calc
        C * (Real.log (X : ℝ)) ^ A ≤ C * (2 ^ A * (Real.log (z : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_left hpow hC.le
        _ = K * (Real.log (z : ℝ)) ^ A := by dsimp [K]; ring
    calc
      C * (blockWidth s z : ℝ) / (Real.log (z : ℝ))^A =
          C / (Real.log (z : ℝ))^A * (blockWidth s z : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _))
  rw [hlen, Finset.Ico_add_one_right_eq_Icc] at bound
  refine bound.trans ?_
  push_cast
  have hone : (1 : ℝ) ≤ width X := by exact_mod_cast hW
  calc
    d * ((width X : ℝ) + 1 + (width X : ℝ)) ≤ d * (3 * (width X : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    _ = 3 * K * (width X : ℝ) / Real.log (X : ℝ) ^ A := by dsimp [d]; ring
end GoldbachEndpoint
end
section
namespace GoldbachConditionalEndpoint
open Finset Filter
open ActualScaleBudget (H Y z lower upper)
open GoldbachSieveProcess (stateScore baseMass empty)
open GoldbachLiInitialMass (wheel)
open GoldbachAnalyticClosure (SmallArcInput goodFloor)
open GoldbachSieveTransfer (exceptions)
abbrev FrozenStatement : Prop :=
  ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℝ) (x4 : ℝ),       (0 : ℝ) < x3 ∧         (0 : ℝ) < x4 ∧           ∃ (x5 : ℕ),             ∀ x6 ≥ x5,               ∀ (x8 : ℕ),                 x6 / (2 : ℕ) ≤ x8 →                   x8 ≤ x6 →                     have x11 : ℕ := Max.max (1 : ℕ) ⌈↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3⌉₊;                     ↑{x12 ∈ Finset.Icc (x8 - x11) x8 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x11 / Real.log ↑x6 ^ x1
def CompatibleStarts : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ K : ℝ, 0 < K → ∀ᶠ x : ℕ in atTop, ∀ t : ℕ, Even t →
    let W := wheel K x
    ∃ a : ℕ, a < W ∧ (t+W-a).Coprime W ∧
      s ≤ stateScore (lower x) (upper x) W a (baseMass (lower x) (upper x) W (z x)) empty
private theorem complements {x W a t : ℕ} (ha : a < W) (hc : (t+W-a).Coprime W) :
    ∀ n ∈ GoldbachRealWindow.windowClass (x-H x) (x+1) W t,
      ∀ p ∈ GoldbachSieveClassBounds.classSurvivors (lower x) (upper x) W a ∅ (fun _ => 0),
        n-p ∈ Ioc (Y x) (2*Y x) ∧ (n-p).Coprime W := by
  intro n hn p hp
  rw [WindowBadUnion.windowClass_eq_fiber] at hn
  obtain ⟨hin, hclass⟩ := mem_filter.mp hn
  have cand : p ∈ GoldbachLiInitialMass.candidates x W a := by
    rw [SieveInitialScore.candidates_eq_classSurvivors x ha]
    exact hp
  have hb := GoldbachLiInitialMass.complement_in_band hin cand
  have hpa := (mem_filter.mp cand).2.2
  have hpn : p ≤ n := by omega
  exact ⟨mem_Ioc.mpr hb, GoldbachLiInitialMass.reflected_coprime ha hc hclass hpa hpn⟩
theorem backward_of_inputs (starts : CompatibleStarts) (small : SmallArcInput) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ x ≥ N,
      ((exceptions x (H x)).card : ℝ) ≤ C * (x : ℝ)^(209/3600 : ℝ) / (Real.log x)^A := by
  intro A hA
  obtain ⟨s, hs, hstart⟩ := starts
  obtain ⟨K, hK, hlow⟩ := ClassLowDensity.class_low_density A s hA hs
  let d := K * Real.log 4
  have hd : 0 ≤ d := mul_nonneg hK.le (Real.log_nonneg (by norm_num))
  obtain ⟨B, C, hB, hC, hsmall⟩ := small (A+2+2*d) (by linarith)
  have hB2 : 2 ≤ B := by linarith
  let η := s/2
  have hη : 0 < η := by dsimp [η]; positivity
  let C' := 4+16*(1+4*Real.pi)*C/η^2
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨C', hC', eventually_atTop.mp ?_⟩
  filter_upwards [CanonicalWheelCoordinates.eventually_windowFacts hK hB2,
    hstart K hK, hlow B hB2, hsmall, GoldbachAnalyticClosure.eventually_block_geometry,
    GoldbachAnalyticClosure.backward_count_from_arcs A d B C η hA hd hB hC hη]
    with x hf hstartx hlowx hsmallx hgeom hcount
  let W := wheel K x
  let Q := CanonicalWheelCoordinates.Q B x
  obtain ⟨c, level, ν, hc, hν, htail, harcs⟩ := hsmallx
  have hden : 0 < (Real.log (x:ℝ))^A := Real.rpow_pos_of_pos
    (lt_of_lt_of_le zero_lt_one hgeom.1) _
  have hfloor : goodFloor x W Q A η c level := by
    obtain ⟨bad, hbad, hgood⟩ := WindowBadUnion.actual_convolution_good_window
      (x := x) (H := H x) (l := lower x) (u := upper x) (Y := Y x)
      (ε := 2/(Real.log (x:ℝ))^A) (η := η) (c := c) (level := level)
      hgeom.2.1 hf.wheel_pos (div_nonneg (by norm_num) hden.le) hη hc.le
      hf.cutoff_lt_lower hf.moduli_subset hf.three_le hf.covers hf.z_pos hf.z_lt_lower
      hf.interval_nonempty (by
        intro t ht
        obtain ⟨a, ha, hunit, hS⟩ := hstartx t ht
        exact ⟨a, complements ha hunit, hlowx t a hS⟩)
    refine ⟨bad, hbad.trans_eq (by ring), ?_⟩
    intro n hn _ he hn'
    exact hgood n hn he hn'
  have res := hcount W Q hf.wheel_pos hf.wheel_le c level ν hc hν htail harcs hfloor
  apply res.trans
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) _)) hC'.le) hden.le
theorem frozen_of_inputs (starts : CompatibleStarts) (small : SmallArcInput) : FrozenStatement := by
  apply GoldbachEndpoint.frozen_of_forward_estimate (s := (209/3600 : ℝ)) (by norm_num) (by norm_num)
  exact GoldbachSieveTransfer.forward_of_backward_power (s := (209/3600 : ℝ))
    (by norm_num) (by norm_num) (backward_of_inputs starts small)
end GoldbachConditionalEndpoint
end
section
public section
namespace GoldbachSparsePooling
open Finset
theorem sum_card_fibers {I S : Finset ℕ} (hSI : S ⊆ I) (q : ℕ → ℕ) :
    (∑ t ∈ I.image q, ((S.filter fun n => q n = t).card : ℝ)) = S.card := by
  have h := sum_card_fiberwise_eq_card_filter S (I.image q) q
  have heq : S.filter (fun n => q n ∈ I.image q) = S :=
    filter_eq_self.mpr fun n hn => mem_image_of_mem q (hSI hn)
  rw [heq] at h
  exact_mod_cast h
end GoldbachSparsePooling
end
section
namespace GoldbachSparseEndpoint
open Finset Filter
open ActualScaleBudget (H Y z lower upper)
open GoldbachSieveProcess (stateScore baseMass empty)
open GoldbachLiInitialMass (wheel)
open GoldbachRealWindow (windowClass survivorScore)
open GoldbachSieveClassBounds (classSurvivors)
open GoldbachAnalyticClosure (SmallArcInput goodFloor)
open GoldbachSieveTransfer (conv exceptions)
open GoldbachUpperModel (model)
open PositiveModelFloor (primeLogOn)
private theorem complements {x W a t : ℕ} (ha : a < W) (hc : (t+W-a).Coprime W) :
    ∀ n ∈ windowClass (x-H x) (x+1) W t,
      ∀ p ∈ classSurvivors (lower x) (upper x) W a ∅ (fun _ => 0),
        n-p ∈ Ioc (Y x) (2*Y x) ∧ (n-p).Coprime W := by
  intro n hn p hp
  rw [WindowBadUnion.windowClass_eq_fiber] at hn
  obtain ⟨hin, hclass⟩ := mem_filter.mp hn
  have cand : p ∈ GoldbachLiInitialMass.candidates x W a := by
    rw [SieveInitialScore.candidates_eq_classSurvivors x ha]
    exact hp
  have hb := GoldbachLiInitialMass.complement_in_band hin cand
  have hpa := (mem_filter.mp cand).2.2
  have hpn : p ≤ n := by omega
  exact ⟨mem_Ioc.mpr hb, GoldbachLiInitialMass.reflected_coprime ha hc hclass hpa hpn⟩
end GoldbachSparseEndpoint
end
section
namespace Role03HarmanAdapter
open Finset Filter MeasureTheory
noncomputable section
def smallScale (x : ℕ) : ℕ := ⌊(x : ℝ) ^ (13 / 25 : ℝ)⌋₊
def outputScale (x : ℕ) : ℕ := ⌊(x : ℝ) ^ (209 / 3600 : ℝ)⌋₊
def gamma : ℝ := 1 / 9 + 2 / 10000
def bandScale (y : ℕ) : ℝ := (y : ℝ) ^ gamma
def density : ℝ := 1 / 1000
def cutoff (y : ℕ) (B : ℝ) : ℕ := ⌊Real.log (y : ℝ) ^ B⌋₊
def wave (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I)
def series (N : ℕ) (v : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ range (N + 1), (v n : ℂ) * wave n t
theorem series_continuous (N : ℕ) (v : ℕ → ℝ) : Continuous (series N v) := by
  unfold series wave
  fun_prop
theorem series_smul (N : ℕ) (v : ℕ → ℝ) (c t : ℝ) :
    series N (fun n => c * v n) t = (c : ℂ) * series N v t := by
  simp only [series, Complex.ofReal_mul, mul_sum]
  apply sum_congr rfl
  intro n _
  ring
private theorem eventually_power_le_floor {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ x : ℕ in atTop, (x : ℝ)^a ≤ (⌊(x : ℝ)^b⌋₊ : ℝ) := by
  have gap := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [gap.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)] with x hx hx1
  change 2 ≤ (x : ℝ)^(b-a) at hx
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have xp : (0 : ℝ) < x := by linarith
  have h1 := Real.one_le_rpow hxr ha
  have hp : 2 * (x : ℝ)^a ≤ (x : ℝ)^b := by
    calc
      _ ≤ (x : ℝ)^(b-a) * (x : ℝ)^a :=
        mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg xp.le _)
      _ = _ := by rw [← Real.rpow_add xp, sub_add_cancel]
  linarith only [hp, h1, Nat.lt_floor_add_one ((x : ℝ)^b)]
theorem smallScale_tendsto : Tendsto smallScale atTop atTop :=
  (tendsto_nat_floor_atTop (α := ℝ)).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13/25)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
theorem eventual_scales :
    ∀ᶠ x : ℕ in atTop,
      0 < bandScale (smallScale x) ∧ bandScale (smallScale x) ≤ outputScale x ∧
      0 < Real.log (smallScale x : ℝ) ∧ 0 < Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≤ 3 * Real.log (smallScale x : ℝ) := by
  filter_upwards [eventually_power_le_floor (a := (13/25 : ℝ)*gamma)
      (b := 209/3600) (by norm_num [gamma]) (by norm_num [gamma]),
    eventually_power_le_floor (a := 1/3) (b := 13/25) (by norm_num) (by norm_num),
    eventually_ge_atTop (2 : ℕ)] with x hh hy hx
  have hx1 : (1 : ℝ) < x := by exact_mod_cast hx
  have xp : (0 : ℝ) < x := by linarith
  have yUpper : (smallScale x : ℝ) ≤ (x : ℝ)^(13/25 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg xp.le _)
  have yLower : (x : ℝ)^(1/3 : ℝ) ≤ smallScale x := hy
  have yOne : (1 : ℝ) < smallScale x :=
    (Real.one_lt_rpow hx1 (by norm_num : (0 : ℝ) < 1/3)).trans_le yLower
  refine ⟨Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < smallScale x) _,
    ?_, Real.log_pos yOne, Real.log_pos hx1, ?_⟩
  · apply le_trans _ hh
    calc
      bandScale (smallScale x) ≤ ((x : ℝ)^(13/25 : ℝ))^gamma :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) yUpper (by norm_num [gamma])
      _ = _ := by rw [← Real.rpow_mul xp.le]
  · have hl := Real.log_le_log (Real.rpow_pos_of_pos xp (1/3)) yLower
    rw [Real.log_rpow xp] at hl
    linarith
theorem normalize_error (N : ℕ) (v : ℕ → ℝ) (R : ℝ → ℂ)
    (a c t : ℝ) (ha : a ≠ 0) :
    series N (fun n => (c/a) * v n) t - (c : ℂ) * R t =
      ((c/a : ℝ) : ℂ) * (series N v t - (a : ℂ) * R t) := by
  rw [series_smul]
  have hca : ((c/a : ℝ) : ℂ) * (a : ℂ) = c := by
    norm_cast
    exact div_mul_cancel₀ c ha
  rw [mul_sub, ← mul_assoc, hca]
theorem normalize_arc_bound (N : ℕ) (v : ℕ → ℝ) (R : ℝ → ℂ) (α : ℝ)
    (hR : Continuous R) {a c r r₀ K : ℝ} (ha : 1/20 < a)
    (hr : 0 ≤ r) (hrr : r ≤ r₀) (hK : 0 ≤ K)
    (hbound : (∫ t in (-r₀)..r₀, ‖series N v (α+t) - (a : ℂ)*R (α+t)‖^2) ≤ K) :
    (∫ t in (-r)..r,
      ‖series N (fun n => (c/a)*v n) (α+t) - (c : ℂ)*R (α+t)‖^2) ≤ 400*c^2*K := by
  have ha0 : 0 < a := by linarith
  let F := fun t => ‖series N v (α+t) - (a : ℂ)*R (α+t)‖^2
  have hFC : Continuous F :=
    (((series_continuous N v).sub (continuous_const.mul hR)).comp
      (continuous_const.add continuous_id)).norm.pow 2
  have hmono : (∫ t in (-r)..r, F t) ≤ ∫ t in (-r₀)..r₀, F t :=
    intervalIntegral.integral_mono_interval (neg_le_neg hrr) (by linarith) hrr
      (Filter.Eventually.of_forall fun t => sq_nonneg _) (hFC.intervalIntegrable ..)
  have hsmall : (∫ t in (-r)..r, F t) ≤ K := hmono.trans hbound
  have hinv : (c/a)^2 ≤ 400*c^2 := by
    have hab : (1 : ℝ) / a ≤ 20 := (div_le_iff₀ ha0).mpr (by linarith)
    have hab0 : 0 ≤ (1 : ℝ) / a := by positivity
    have hs : ((1 : ℝ)/a)^2 ≤ 400 := by nlinarith
    calc
      (c/a)^2 = c^2*((1/a)^2) := by ring
      _ ≤ c^2*400 := mul_le_mul_of_nonneg_left hs (sq_nonneg c)
      _ = _ := by ring
  simp_rw [normalize_error N v R a c _ (ne_of_gt ha0), norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [intervalIntegral.integral_const_mul]
  change (c/a)^2 * (∫ t in (-r)..r, F t) ≤ _
  exact (mul_le_mul_of_nonneg_left hsmall (sq_nonneg (c/a))).trans
    (mul_le_mul_of_nonneg_right hinv hK)
def BandInput (reference : ℕ → ℕ → ℝ → ℂ) : Prop :=
  ∀ B₀ : ℝ, 0 < B₀ → ∃ B K : ℝ, B₀ ≤ B ∧ 0 < K ∧
    ∀ᶠ y : ℕ in atTop, ∃ (a : ℝ) (v : ℕ → ℝ), 1/20 < a ∧
      (∀ n, ¬n.Prime → v n ≤ 0) ∧ (∀ n, 2*y < n → v n = 0) ∧
      ∀ α : ℝ, (∫ t in (-(1/bandScale y))..(1/bandScale y),
        ‖series (2*y) v (α+t) - (a : ℂ)*reference y (cutoff y B) (α+t)‖^2) ≤
        K*(y : ℝ)/(Real.log (y : ℝ))^B
def FrozenRamanujanInput (reference : ℕ → ℕ → ℝ → ℂ) : Prop :=
  ∀ B₀ : ℝ, 0 < B₀ → ∃ B C : ℝ, B₀ ≤ B ∧ 0 < C ∧
    ∀ᶠ x : ℕ in atTop, ∃ (c : ℝ) (v : ℕ → ℝ), 0 < c ∧
      (∀ n, ¬n.Prime → v n ≤ 0) ∧ (∀ n, 2*smallScale x < n → v n = 0) ∧
      ∀ α : ℝ, (∫ t in (-(1/(outputScale x : ℝ)))..(1/(outputScale x : ℝ)),
        ‖series (2*smallScale x) v (α+t) -
          (c : ℂ)*reference (smallScale x) (cutoff (smallScale x) B) (α+t)‖^2) ≤
        C*c^2*(smallScale x : ℝ)/(Real.log (x : ℝ))^B
theorem frozen_of_band (reference : ℕ → ℕ → ℝ → ℂ)
    (hR : ∀ y q, Continuous (reference y q))
    (hband : BandInput reference) : FrozenRamanujanInput reference := by
  intro B₀ hB₀
  obtain ⟨B, K, hB, hK, hY⟩ := hband B₀ hB₀
  have hBp : 0 < B := hB₀.trans_le hB
  refine ⟨B, 400*K*3^B, hB, by positivity, ?_⟩
  filter_upwards [smallScale_tendsto.eventually hY, eventual_scales] with x hx hs
  obtain ⟨a, v, ha, hsign, htail, harc⟩ := hx
  have ha0 : 0 < a := by linarith
  have hc : 0 < density := by norm_num [density]
  refine ⟨density, fun n => (density/a)*v n, hc, ?_, ?_, ?_⟩
  · intro n hn
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc.le ha0.le) (hsign n hn)
  · intro n hn
    change (density/a)*v n = 0
    rw [htail n hn, mul_zero]
  · intro α
    have hh : (0 : ℝ) < outputScale x := hs.1.trans_le hs.2.1
    have hrad : 1/(outputScale x : ℝ) ≤ 1/bandScale (smallScale x) :=
      one_div_le_one_div_of_le hs.1 hs.2.1
    have hylog : 0 < Real.log (smallScale x : ℝ) := hs.2.2.1
    have hxlog : 0 < Real.log (x : ℝ) := hs.2.2.2.1
    have hbound := normalize_arc_bound (2*smallScale x) v
      (reference (smallScale x) (cutoff (smallScale x) B)) α
      (hR _ _) (c := density) ha (by positivity : 0 ≤ 1/(outputScale x : ℝ)) hrad
      (by positivity : 0 ≤ K*(smallScale x : ℝ)/(Real.log (smallScale x : ℝ))^B)
      (harc α)
    refine hbound.trans ?_
    have hly := Real.rpow_pos_of_pos hylog B
    have hlx := Real.rpow_pos_of_pos hxlog B
    have logComp : (Real.log (x : ℝ))^B ≤
        (3 : ℝ)^B*(Real.log (smallScale x : ℝ))^B := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hylog.le]
      exact Real.rpow_le_rpow hxlog.le hs.2.2.2.2 hBp.le
    rw [← mul_div_assoc, div_le_div_iff₀ hly hlx]
    calc
      _ = (400*density^2*K*(smallScale x : ℝ))*(Real.log (x : ℝ))^B := by ring
      _ ≤ (400*density^2*K*(smallScale x : ℝ))*
          ((3 : ℝ)^B*(Real.log (smallScale x : ℝ))^B) :=
        mul_le_mul_of_nonneg_left logComp (by positivity)
      _ = _ := by ring
end
end Role03HarmanAdapter
end
section
namespace GoldbachHarmanExactBridge
open Finset Filter MeasureTheory
theorem wave_eq_original (n : ℕ) (t : ℝ) :
    Role03HarmanAdapter.wave n t = GoldbachBeaumontSampling.wave n t := by
  rw [GoldbachBeaumontSampling.wave_eq]
  unfold Role03HarmanAdapter.wave
  congr 1
  push_cast
  ring
theorem series_eq_original (N : ℕ) (v : ℕ → ℝ) (t : ℝ) :
    Role03HarmanAdapter.series N v t = GoldbachBeaumontSampling.series N v t := by
  simp only [Role03HarmanAdapter.series, GoldbachBeaumontSampling.series, wave_eq_original]
theorem contract_iff :
    Role03HarmanAdapter.FrozenRamanujanInput GoldbachReferenceInput.reference ↔
      GoldbachReferenceInput.RamanujanInput := by
  simp only [Role03HarmanAdapter.FrozenRamanujanInput, GoldbachReferenceInput.RamanujanInput,
    Role03HarmanAdapter.smallScale, Role03HarmanAdapter.outputScale,
    Role03HarmanAdapter.cutoff, ActualScaleBudget.Y, ActualScaleBudget.H,
    GoldbachAnalyticClosure.cutoff, series_eq_original]
theorem ramanujanInput_of_band
    (hband : Role03HarmanAdapter.BandInput GoldbachReferenceInput.reference) :
    GoldbachReferenceInput.RamanujanInput :=
  contract_iff.mp (Role03HarmanAdapter.frozen_of_band GoldbachReferenceInput.reference
    GoldbachReferenceInput.reference_cont hband)
theorem frozen_of_compatible_and_band
    (starts : GoldbachConditionalEndpoint.CompatibleStarts)
    (hband : Role03HarmanAdapter.BandInput GoldbachReferenceInput.reference) :
    GoldbachConditionalEndpoint.FrozenStatement :=
  GoldbachConditionalEndpoint.frozen_of_inputs starts
    (GoldbachReferenceInput.smallArcInput_of_ramanujanInput (ramanujanInput_of_band hband))
end GoldbachHarmanExactBridge
end
section
namespace GoldbachPrimeCountStarts
open Finset Filter GoldbachLiInitialMass ActualScaleBudget
open GoldbachSieveClassBounds (classSurvivors)
open GoldbachSieveProcess (empty weight stateScore baseMass)
open SieveInitialScore (candidates_eq_classSurvivors log_cutoff_ge)
theorem initial_score_of_mass_at_scale (M : ℝ) (hM : 0 < M) {x W a : ℕ} (hx : 2 ≤ x) (ha : a < W)
    (hcount : (width x : ℝ) / (4 * M * ((W.totient : ℝ) * Real.log x)) ≤
      ((candidates x W a).card : ℝ)) :
    (1 / (256 * M) : ℝ) ≤
      stateScore (lower x) (upper x) W a (baseMass (lower x) (upper x) W (z x)) empty := by
  have hxR : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hlog := Real.log_pos hxR
  have hcomp := log_cutoff_ge (by omega : 0 < x)
  have hlogz : 0 < Real.log ((z x : ℝ) + 1) := by linarith only [hcomp, hlog]
  have hphi : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < W)
  have hY1 : 1 ≤ width x := (Nat.one_le_floor_iff _).mpr
    (Real.one_le_rpow hxR.le (by norm_num [alpha]))
  have hYpos : (0 : ℝ) < width x := by exact_mod_cast (by omega : 0 < width x)
  have hcardpos := lt_of_lt_of_le (div_pos hYpos (by positivity)) hcount
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (candidates x W a).card by exact_mod_cast hcardpos)
  have hmem : p ∈ Ico (lower x) (upper x) := (mem_filter.mp hp).1
  have hlenpos : 0 < upper x - lower x :=
    Nat.sub_pos_of_lt ((mem_Ico.mp hmem).1.trans_lt (mem_Ico.mp hmem).2)
  have hbase : 0 < baseMass (lower x) (upper x) W (z x) := by
    unfold baseMass
    exact div_pos (by exact_mod_cast hlenpos) (mul_pos hphi hlogz)
  have hlen : ((upper x - lower x : ℕ) : ℝ) ≤ (width x : ℝ) := by
    exact_mod_cast (show upper x - lower x ≤ width x by
      change x - shortWidth x - width x - (x - 2 * width x) ≤ width x
      omega)
  have hden : 4 * M * ((W.totient : ℝ) * Real.log x) ≤
      256 * M * ((W.totient : ℝ) * Real.log ((z x : ℝ) + 1)) := by
    nlinarith only [mul_nonneg (mul_nonneg hM.le hphi.le) (sub_nonneg.mpr hcomp)]
  rw [stateScore, ← candidates_eq_classSurvivors x ha, SieveStep.score,
    show weight empty = 1 from by simp [weight, empty], mul_one]
  apply (le_div_iff₀ hbase).mpr
  calc
    _ = ((upper x - lower x : ℕ) : ℝ) /
        (256 * M * ((W.totient : ℝ) * Real.log ((z x : ℝ) + 1))) := by unfold baseMass; ring
    _ ≤ (width x : ℝ) / (256 * M * ((W.totient : ℝ) * Real.log ((z x : ℝ) + 1))) :=
      div_le_div_of_nonneg_right hlen (by positivity)
    _ ≤ (width x : ℝ) / (4 * M * ((W.totient : ℝ) * Real.log x)) :=
      div_le_div_of_nonneg_left hYpos.le (by positivity) hden
    _ ≤ _ := hcount
theorem compatible_of_primeCountLower (M : ℝ) (hM : 0 < M)
    (li : GoldbachLiInitialMass.PrimeCountLower M) :
    GoldbachConditionalEndpoint.CompatibleStarts := by
  refine ⟨1 / (256 * M), by positivity, ?_⟩
  intro K hK
  obtain ⟨N, hN⟩ := GoldbachLiInitialMass.wheel_initial_mass_at_scale M hM li K hK
  filter_upwards [eventually_ge_atTop (max N 2)] with x hx
  intro t ht
  obtain ⟨a, ha, _, hc, hcount, _⟩ := hN x ((le_max_left N 2).trans hx) t ht
  exact ⟨a, ha, hc,
    initial_score_of_mass_at_scale M hM ((le_max_right N 2).trans hx) ha hcount⟩
theorem frozen_of_primeCountLower_and_band (M : ℝ) (hM : 0 < M)
    (li : GoldbachLiInitialMass.PrimeCountLower M)
    (hband : Role03HarmanAdapter.BandInput GoldbachReferenceInput.reference) :
    GoldbachConditionalEndpoint.FrozenStatement :=
  GoldbachHarmanExactBridge.frozen_of_compatible_and_band
    (compatible_of_primeCountLower M hM li) hband
end GoldbachPrimeCountStarts
end
section
namespace GoldbachGRH
open Filter
open GoldbachLiInitialMass
def APPsiErrorLocal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u q a : ℕ,
    2 ≤ u → 0 < q → q ≤ u → a < q → a.Coprime q →
      |psiAP u q a - (u : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (u : ℝ) * (Real.log ((q : ℝ) * (u : ℝ))) ^ 2
theorem eventually_log_modulus_le_half (B : ℝ) :
    ∀ᶠ v : ℕ in Filter.atTop,
      (Real.log (v : ℝ)) ^ B ≤ (v : ℝ) / 2 := by
  have hbound :=
    ((isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).bound
        (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hbound] with v hv hb
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hlog0 : 0 ≤ Real.log (v : ℝ) := Real.log_nonneg hv1
  simpa only [Function.comp_apply, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hlog0 _), Real.rpow_one,
    abs_of_nonneg hv0, one_div, inv_mul_eq_div] using hb
theorem modulus_le_left_endpoint
    (v q : ℕ) (B : ℝ)
    (hpow : (v : ℝ) ^ GoldbachLiInitialMass.alpha ≤ (v : ℝ) / 2)
    (hlog : (Real.log (v : ℝ)) ^ B ≤ (v : ℝ) / 2)
    (hq : (q : ℝ) ≤ (Real.log (v : ℝ)) ^ B) :
    q ≤ ⌊(v : ℝ) - (v : ℝ) ^ GoldbachLiInitialMass.alpha⌋₊ := by
  apply Nat.le_floor
  linarith only [hpow, hlog, hq]
theorem primeCountLower_two_of_local_AP_psi_error (herror : APPsiErrorLocal) :
    GoldbachLiInitialMass.PrimeCountLower 2 := by
  obtain ⟨C, hC, herror⟩ := herror
  intro B _hB
  apply eventually_atTop.mp
  filter_upwards [eventually_error_data C B hC, eventually_log_modulus_le_half B] with v hv hlogHalf
  obtain ⟨hv6, hlog, hroom, hmodulus, hsmall⟩ := hv
  intro q a hq ha hcop hqlog
  let l := ⌊(v : ℝ) - (v : ℝ)^alpha⌋₊
  let E := 4*C*Real.sqrt (v : ℝ)*(Real.log (v : ℝ))^2
  have hv2 : 2 ≤ v := by omega
  have hvpos : 0 < v := by omega
  have hv6R : (6 : ℝ) ≤ v := by exact_mod_cast hv6
  have hleft2 : (2 : ℝ) ≤ (v : ℝ)-(v : ℝ)^alpha := by
    linarith only [hv6R, hroom]
  have hleft : 0 ≤ (v : ℝ)-(v : ℝ)^alpha := by linarith only [hleft2]
  have hl2 : 2 ≤ l := Nat.le_floor (by norm_num only [Nat.cast_ofNat]; exact hleft2)
  have hlv : l ≤ v := prime_window_floor_le v
  have hqv : q ≤ v := by exact_mod_cast hqlog.trans hmodulus
  have hql : q ≤ l := modulus_le_left_endpoint v q B hroom hlogHalf hqlog
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hlogpos : 0 < Real.log (v : ℝ) := by linarith only [hlog]
  have herrV : |psiAP v q a - (v : ℝ)/(q.totient : ℝ)| ≤ E :=
    (herror v q a hv2 hq hqv ha hcop).trans
      (endpoint_error_le v v q C hv2 le_rfl hq hqv hC.le)
  have herrL : |psiAP l q a - (l : ℝ)/(q.totient : ℝ)| ≤ E :=
    (herror l q a hl2 hq hql ha hcop).trans
      (endpoint_error_le v l q C hl2 hlv hq hqv hC.le)
  have hmain : (v : ℝ)^alpha/(q.totient : ℝ) ≤
      psiAP v q a - psiAP l q a + 2*E := by
    have hlength := div_le_div_of_nonneg_right (prime_window_length_le v hleft) hphi.le
    change (v : ℝ)^alpha/(q.totient : ℝ) ≤
      ((v : ℝ)-(l : ℝ))/(q.totient : ℝ) at hlength
    rw [sub_div] at hlength
    have hright := (abs_le.mp herrV).1
    have hleft := (abs_le.mp herrL).2
    linarith only [hlength, hright, hleft]
  have hfinite := prime_window_psi_le v q a hv2 hleft
  change psiAP v q a - psiAP l q a ≤
    ((liPrimes v q a).card : ℝ)*Real.log v +
      2*Real.sqrt v*Real.log v at hfinite
  have hlogSq : Real.log (v : ℝ) ≤ (Real.log (v : ℝ))^2 := by
    nlinarith only [hlog]
  have hpower :
      2*Real.sqrt (v : ℝ)*Real.log v ≤
        2*Real.sqrt (v : ℝ)*(Real.log v)^2 :=
    mul_le_mul_of_nonneg_left hlogSq (by positivity)
  have hcombined : (v : ℝ)^alpha/(q.totient : ℝ) ≤
      ((liPrimes v q a).card : ℝ)*Real.log v +
        (8*C+2)*Real.sqrt (v : ℝ)*(Real.log v)^2 := by
    dsimp [E] at hmain
    linarith only [hmain, hfinite, hpower]
  have hbudget := absorb_AP_error v q C B hvpos hq hC hlog hqlog hsmall
  have hsplit : (v : ℝ)^alpha/(q.totient : ℝ) =
      2*((v : ℝ)^alpha/(2*(q.totient : ℝ))) := by ring
  have hmass : (v : ℝ)^alpha/(2*(q.totient : ℝ)) ≤
      ((liPrimes v q a).card : ℝ)*Real.log v := by
    linarith only [hcombined, hbudget, hsplit]
  have hcount := (div_le_iff₀ hlogpos).mpr hmass
  simpa only [div_div, mul_assoc] using hcount
theorem frozen_of_local_AP_psi_error_and_band (herror : APPsiErrorLocal)
    (hband : Role03HarmanAdapter.BandInput GoldbachReferenceInput.reference) :
    GoldbachConditionalEndpoint.FrozenStatement :=
  GoldbachPrimeCountStarts.frozen_of_primeCountLower_and_band 2 (by norm_num)
    (primeCountLower_two_of_local_AP_psi_error herror) hband
end GoldbachGRH
end
section
namespace GoldbachGRH
open Finset
open scoped ComplexConjugate
noncomputable def psiChar (u : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ range (u + 1), (ArithmeticFunction.vonMangoldt n : ℂ) * χ n
noncomputable def charMain (u : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ = 1 then (u : ℂ) else 0
theorem character_card_eq_totient (q : ℕ) (hq : 0 < q) :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  let : NeZero q := ⟨hq.ne'⟩
  simpa only [Nat.card_eq_fintype_card] using
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
noncomputable def psiCharHalf (u : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n ∈ range u, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) +
    (ArithmeticFunction.vonMangoldt u : ℂ) * χ u / 2
theorem psiChar_sub_half (u : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    psiChar u χ - psiCharHalf u χ =
      (ArithmeticFunction.vonMangoldt u : ℂ) * χ u / 2 := by
  rw [psiChar, psiCharHalf, sum_range_succ]
  ring
theorem norm_psiChar_sub_half_le (u : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖psiChar u χ - psiCharHalf u χ‖ ≤ Real.log (u : ℝ) / 2 := by
  rw [psiChar_sub_half, norm_div, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    ArithmeticFunction.vonMangoldt u * ‖χ (u : ZMod q)‖ ≤
        ArithmeticFunction.vonMangoldt u * 1 :=
      mul_le_mul_of_nonneg_left (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ Real.log (u : ℝ) := by simpa using ArithmeticFunction.vonMangoldt_le_log
end GoldbachGRH
end
section
namespace GoldbachGRH
open Finset
theorem prime_power_exponent_filter_eq (u p : ℕ) (hu : 0 < u) (hp : p.Prime) :
    (Icc 1 u).filter (fun k => p ^ k ≤ u) = Icc 1 (Nat.log p u) := by
  ext k
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hk, _⟩, hpow⟩
    exact ⟨hk, Nat.le_log_of_pow_le hp.one_lt hpow⟩
  · rintro ⟨hk, hlog⟩
    exact ⟨⟨hk, hlog.trans (Nat.log_le_self p u)⟩,
      Nat.pow_le_of_le_log hu.ne' hlog⟩
theorem prime_power_log_sum_le (u p : ℕ) (hu : 0 < u) (hp : p.Prime) :
    (∑ _k ∈ (Icc 1 u).filter (fun k => p ^ k ≤ u), Real.log (p : ℝ)) ≤
      Real.log (u : ℝ) := by
  rw [prime_power_exponent_filter_eq u p hu hp]
  have hpow : (p : ℝ) ^ Nat.log p u ≤ (u : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self p hu.ne'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog := Real.log_le_log (pow_pos hp0 _) hpow
  rw [Real.log_pow] at hlog
  simpa using hlog
theorem two_pow_card_primeFactors_le (q : ℕ) (hq : 0 < q) :
    2 ^ q.primeFactors.card ≤ q := by
  calc
    _ = ∏ p ∈ q.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ q.primeFactors, p := by
      apply Finset.prod_le_prod
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ q := Nat.le_of_dvd hq q.prod_primeFactors_dvd
theorem card_primeFactors_le_log (q : ℕ) (hq : 0 < q) :
    (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by
    exact_mod_cast two_pow_card_primeFactors_le q hq
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ h2).mpr hlog
theorem level_prime_power_log_sum_le (u q : ℕ) (hu : 0 < u) (hq : 0 < q) :
    (∑ p ∈ q.primeFactors,
      ∑ _k ∈ (Icc 1 u).filter (fun k => p ^ k ≤ u), Real.log (p : ℝ)) ≤
        (Real.log (q : ℝ) / Real.log 2) * Real.log (u : ℝ) := by
  calc
    _ ≤ ∑ p ∈ q.primeFactors, Real.log (u : ℝ) := by
      apply sum_le_sum
      intro p hp
      exact prime_power_log_sum_le u p hu (Nat.prime_of_mem_primeFactors hp)
    _ = (q.primeFactors.card : ℝ) * Real.log (u : ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_primeFactors_le_log q hq)
      (Real.log_nonneg (by exact_mod_cast hu))
end GoldbachGRH
end
section
namespace GoldbachGRH
open Finset
def inducedExceptionalSupport (u q : ℕ) : Finset ℕ :=
  (range (u + 1)).filter (fun n => IsPrimePow n ∧ ¬n.Coprime q)
theorem changeLevel_eval_nat_of_coprime {d q n : ℕ} (hd : d ∣ q)
    (χ : DirichletCharacter ℂ d) (hn : n.Coprime q) :
    DirichletCharacter.changeLevel hd χ (n : ZMod q) = χ (n : ZMod d) := by
  simpa only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hd] using
    χ.changeLevel_eq_cast_of_dvd hd (ZMod.unitOfCoprime n hn)
theorem psiChar_changeLevel_sub (u : ℕ) {d q : ℕ} (hd : d ∣ q)
    (χ : DirichletCharacter ℂ d) :
    psiChar u (DirichletCharacter.changeLevel hd χ) - psiChar u χ =
      -(∑ n ∈ inducedExceptionalSupport u q,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) := by
  classical
  rw [psiChar, psiChar, ← sum_sub_distrib, inducedExceptionalSupport,
    sum_filter, ← sum_neg_distrib]
  apply sum_congr rfl
  intro n hn
  by_cases hc : n.Coprime q
  · rw [changeLevel_eval_nat_of_coprime hd χ hc]
    simp [hc]
  · have hz : DirichletCharacter.changeLevel hd χ (n : ZMod q) = 0 :=
      MulChar.map_nonunit _ (by simpa only [ZMod.isUnit_iff_coprime] using hc)
    by_cases hp : IsPrimePow n
    · simp [hz, hp, hc]
    · have hl : ArithmeticFunction.vonMangoldt n = 0 :=
        ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp
      simp [hl, hp]
theorem mem_inducedExceptionalSupport_iff (u q n : ℕ) :
    n ∈ inducedExceptionalSupport u q ↔
      ∃ p k : ℕ, p.Prime ∧ p ∣ q ∧ 1 ≤ k ∧ p ^ k = n ∧ n ≤ u := by
  simp only [inducedExceptionalSupport, mem_filter, mem_range, Nat.lt_add_one_iff]
  constructor
  · rintro ⟨hnu, hp, hc⟩
    obtain ⟨p, k, hprime, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hp
    have hpn : ¬p.Coprime q := by
      simpa only [Nat.coprime_pow_left_iff hk] using hc
    have hpd : p ∣ q := by simpa only [hprime.coprime_iff_not_dvd, not_not] using hpn
    exact ⟨p, k, hprime, hpd, hk, rfl, hnu⟩
  · rintro ⟨p, k, hp, hpd, hk, rfl, hpow⟩
    refine ⟨hpow, (isPrimePow_nat_iff _).mpr ⟨p, k, hp, hk, rfl⟩, ?_⟩
    rw [Nat.coprime_pow_left_iff hk, hp.coprime_iff_not_dvd]
    exact not_not.mpr hpd
theorem norm_psiChar_changeLevel_sub_le_support (u : ℕ) {d q : ℕ}
    (hd : d ∣ q) (χ : DirichletCharacter ℂ d) :
    ‖psiChar u (DirichletCharacter.changeLevel hd χ) - psiChar u χ‖ ≤
      ∑ n ∈ inducedExceptionalSupport u q, ArithmeticFunction.vonMangoldt n := by
  rw [psiChar_changeLevel_sub, norm_neg]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
theorem induced_support_sum_le_prime_power_sum (u q : ℕ) (hq : 0 < q) :
    (∑ n ∈ inducedExceptionalSupport u q, ArithmeticFunction.vonMangoldt n) ≤
      ∑ p ∈ q.primeFactors,
        ∑ _k ∈ (Icc 1 u).filter (fun k => p ^ k ≤ u), Real.log (p : ℝ) := by
  classical
  let T : Finset (Σ _p : ℕ, ℕ) :=
    q.primeFactors.sigma (fun p => (Icc 1 u).filter (fun k => p ^ k ≤ u))
  let f : (Σ _p : ℕ, ℕ) → ℕ := fun t => t.1 ^ t.2
  have hsub : inducedExceptionalSupport u q ⊆ T.image f := by
    intro n hn
    obtain ⟨p, k, hp, hpd, hk, hpow, hnu⟩ :=
      (mem_inducedExceptionalSupport_iff u q n).mp hn
    have hku : k ≤ u := (Nat.lt_pow_self hp.one_lt).le.trans (hpow.trans_le hnu)
    refine mem_image.mpr ⟨⟨p, k⟩, ?_, hpow⟩
    simp only [T, mem_sigma, mem_filter, mem_Icc]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, hq.ne'⟩, ⟨hk, hku⟩, hpow.trans_le hnu⟩
  calc
    _ ≤ ∑ n ∈ T.image f, ArithmeticFunction.vonMangoldt n :=
      sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ t ∈ T, ArithmeticFunction.vonMangoldt (f t) :=
      sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = _ := by
      dsimp only [T]
      rw [sum_sigma]
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro k hk
      have hk0 : k ≠ 0 := by
        have := (mem_Icc.mp (mem_filter.mp hk).1).1
        omega
      exact (ArithmeticFunction.vonMangoldt_apply_pow hk0).trans
        (ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primeFactors hp))
theorem norm_psiChar_changeLevel_sub_le_prime_power_sum (u : ℕ) {d q : ℕ}
    (hd : d ∣ q) (hq : 0 < q) (χ : DirichletCharacter ℂ d) :
    ‖psiChar u (DirichletCharacter.changeLevel hd χ) - psiChar u χ‖ ≤
      ∑ p ∈ q.primeFactors,
        ∑ _k ∈ (Icc 1 u).filter (fun k => p ^ k ≤ u), Real.log (p : ℝ) :=
  (norm_psiChar_changeLevel_sub_le_support u hd χ).trans
    (induced_support_sum_le_prime_power_sum u q hq)
theorem charMain_changeLevel (u : ℕ) {d q : ℕ} (hd : d ∣ q)
    (hq : 0 < q) (χ : DirichletCharacter ℂ d) :
    charMain u (DirichletCharacter.changeLevel hd χ) = charMain u χ := by
  let : NeZero q := ⟨hq.ne'⟩
  by_cases hχ : χ = 1
  · simp only [charMain, hχ, map_one]
  · have hχq : DirichletCharacter.changeLevel hd χ ≠ 1 :=
      (DirichletCharacter.changeLevel_eq_one_iff hd).not.mpr hχ
    simp only [charMain, ite_eq_right hχ, ite_eq_right hχq]
end GoldbachGRH
end
section
open Finset Set GoldbachGRHZeroFamily
open scoped BigOperators
namespace GoldbachGRH
private theorem regularized_eq_removed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Goldbach.regularizedL χ = poleRemovedL χ := by
  classical
  by_cases hp : χ = 1 <;> simp [Goldbach.regularizedL, poleRemovedL, hp]
theorem regularized_order_off_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z ≠ 1) :
    analyticOrderNatAt (Goldbach.regularizedL χ) z =
      analyticOrderNatAt (DirichletCharacter.LFunction χ) z := by
  rw [regularized_eq_removed]
  change (analyticOrderAt (poleRemovedL χ) z).toNat = _
  rw [poleRemovedL_order_eq χ hz]
  rfl
theorem regularized_zero_off_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z ≠ 1) :
    Goldbach.regularizedL χ z = 0 ↔ DirichletCharacter.LFunction χ z = 0 :=
  by rw [regularized_eq_removed]; exact poleRemovedL_eq_zero_iff χ hz
private theorem card_slice_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T t : ℝ) (hfin : (Goldbach.criticalZeroSlice (Goldbach.regularizedL χ) t).Finite) :
    (((Finset.univ.filter (fun i : ZeroOccurrence χ T =>
      t ≤ (zeroValue i).im ∧ (zeroValue i).im ≤ t+1)).card:ℝ)) ≤
      ∑ᶠ z : ℂ, (Goldbach.criticalZeroSlice (Goldbach.regularizedL χ) t).indicator
        (fun z => (analyticOrderNatAt (Goldbach.regularizedL χ) z : ℝ)) z := by
  classical
  let S := Goldbach.criticalZeroSlice (Goldbach.regularizedL χ) t
  let f := S.indicator (fun z => (analyticOrderNatAt (Goldbach.regularizedL χ) z:ℝ))
  have nonneg (z : ℂ) : 0 ≤ f z := by
    by_cases h : z ∈ S <;> simp [f,h]
  have count :
      (Finset.univ.filter (fun i : ZeroOccurrence χ T =>
        t ≤ (zeroValue i).im ∧ (zeroValue i).im ≤ t+1)).card =
      ∑ z : truncatedZeros χ T, if t≤(z:ℂ).im ∧ (z:ℂ).im≤t+1 then
        analyticOrderNatAt (DirichletCharacter.LFunction χ) z else 0 := by
    rw [Finset.card_filter]
    change (∑ i : (Σ z : truncatedZeros χ T,
      Fin (analyticOrderNatAt (DirichletCharacter.LFunction χ) z)),
      if t≤(i.1:ℂ).im ∧ (i.1:ℂ).im≤t+1 then 1 else 0) = _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : t≤(z:ℂ).im ∧ (z:ℂ).im≤t+1 <;> simp [hz]
  let B := hfin.toFinset ∪ Finset.univ.image (fun z : truncatedZeros χ T => (z:ℂ))
  have sub : Function.support f ⊆ B := by
    intro z hz
    apply Finset.mem_union_left
    apply hfin.mem_toFinset.mpr
    by_contra h
    exact hz (Set.indicator_of_notMem (s:=S) h _)
  rw [count,Nat.cast_sum]
  change _ ≤ ∑ᶠ z : ℂ,f z
  rw [finsum_eq_sum_of_support_subset f sub]
  apply Finset.sum_le_sum_of_injOn (fun z : truncatedZeros χ T => (z:ℂ)) Subtype.val_injective.injOn
  · exact Finset.subset_union_right
  · intro z _
    by_cases hw : t≤(z:ℂ).im ∧ (z:ℂ).im≤t+1
    · have hz : (z:ℂ)≠1 := by
        intro he
        have h := z.2.2.1
        rw [he] at h
        norm_num at h
      have hslice : (z:ℂ)∈S := ⟨z.2.1,z.2.2.1,abs_le.mpr ⟨by linarith only [hw.1],by linarith only [hw.2]⟩,
        (regularized_zero_off_one χ hz).mpr z.2.2.2.2⟩
      simp only [ite_eq_left hw,f,Set.indicator_of_mem hslice,regularized_order_off_one χ hz,le_refl]
    · simpa only [ite_eq_right hw,Nat.cast_zero] using nonneg z
  · intro z _ _
    exact nonneg z
theorem zeroOccurrence_unit_count_of_grh (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine) :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ), 0≤T →
      ∀ t : ℝ, ((Finset.univ.filter (fun i : ZeroOccurrence χ T =>
        t≤(zeroValue i).im ∧ (zeroValue i).im≤t+1)).card:ℝ) ≤
        C * Real.log (2*(q:ℝ)*(T+3)) := by
  classical
  obtain ⟨C,hC,H⟩ := Goldbach.uniform_dirichlet_zero_slice hGRH
  refine ⟨C,hC,?_⟩
  intro q _ χ T hT t
  let I := Finset.univ.filter (fun i : ZeroOccurrence χ T => t≤(zeroValue i).im ∧ (zeroValue i).im≤t+1)
  change (I.card:ℝ) ≤ _
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1≤q)
  by_cases hI : I.Nonempty
  · obtain ⟨i,hi⟩ := hI
    obtain ⟨hlt,hut⟩ := (Finset.mem_filter.mp hi).2
    have hb := abs_le.mp (zeroValue_height i)
    have hmod : |t| ≤ T+1 := abs_le.mpr ⟨by linarith only [hb.1,hut],by linarith only [hb.2,hlt]⟩
    obtain ⟨hfin,hcount⟩ := H q χ t
    exact (card_slice_le χ T t hfin).trans (hcount.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith only [hmod]) (by positivity))) hC.le))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    simp only [Finset.card_empty,Nat.cast_zero]
    apply mul_nonneg hC.le (Real.log_nonneg _)
    nlinarith only [hq,hT,mul_nonneg (Nat.cast_nonneg q : (0:ℝ)≤q) hT]
end GoldbachGRH
end
namespace GoldbachGRHZeroFamily
open Finset

private noncomputable def unitCountConstant : ℝ :=
  (GoldbachGRH.zeroOccurrence_unit_count_of_grh LFunction_eq_zero_re).choose

noncomputable def primitiveZeroCountConstant : ℝ := 1 + unitCountConstant

theorem primitiveZeroCountConstant_pos : 0 < primitiveZeroCountConstant := by
  have h := (GoldbachGRH.zeroOccurrence_unit_count_of_grh LFunction_eq_zero_re).choose_spec.1
  change 0 < unitCountConstant at h
  unfold primitiveZeroCountConstant
  linarith

/- Only zeros with absolute ordinate between u and u+1 can approach the middle
   half of that interval. The positive and negative unit slices pay for them. -/
theorem uniform_primitive_good_heights_of_grh
    (_hGRH : GoldbachGRHInterface.DirichletLZerosOnLine) :
    ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ u : ℝ, 2 ≤ u →
        ∃ T : ℝ, u ≤ T ∧ T ≤ 2 * u ∧ ∀ z : ℂ,
          0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 →
          (1 / (40 * primitiveZeroCountConstant + 2)) /
            Real.log ((d : ℝ) * u) ≤ |T - abs z.im| := by
  classical
  intro d _ χ _ u hu
  let L := Real.log ((d : ℝ)*u)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  have hdu : 2 ≤ (d : ℝ)*u := by nlinarith only [hd, hu, mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ u by linarith)]
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hdu
  have hL : 1/2 ≤ L := by linarith [Real.log_two_gt_d9]
  have hlog : Real.log (2*(d:ℝ)*(u+1+3)) ≤ 4*L := by
    have hu' : 2*(u+1+3) ≤ 8*u := by linarith
    calc
      _ ≤ Real.log (2^3*((d:ℝ)*u)) := Real.log_le_log (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) d)])
      _ = 3 * Real.log 2 + L := by rw [Real.log_mul (by norm_num) (by linarith : (d:ℝ)*u ≠ 0),Real.log_pow]; norm_num [L]
      _ ≤ _ := by linarith
  let slice := fun t : ℝ => univ.filter (fun i : ZeroOccurrence χ (u+1) =>
    t ≤ (zeroValue i).im ∧ (zeroValue i).im ≤ t+1)
  let S := slice u ∪ slice (-u-1)
  have hC : 0 < unitCountConstant :=
    (GoldbachGRH.zeroOccurrence_unit_count_of_grh LFunction_eq_zero_re).choose_spec.1
  have hslice (t : ℝ) : ((slice t).card : ℝ) ≤ unitCountConstant*(4*L) :=
    ((GoldbachGRH.zeroOccurrence_unit_count_of_grh LFunction_eq_zero_re).choose_spec.2
      d χ (u+1) (by linarith) t).trans (mul_le_mul_of_nonneg_left hlog hC.le)
  have hcard : (S.card : ℝ) ≤ 8*unitCountConstant*L := by
    have h : (S.card : ℝ) ≤ (slice u).card + ((slice (-u-1)).card : ℝ) := by exact_mod_cast card_union_le (slice u) (slice (-u-1))
    linarith [hslice u, hslice (-u-1)]
  have hsep : (1 / (40 * primitiveZeroCountConstant + 2)) / L ≤ 1 / (4*(1+(S.card:ℝ))) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    unfold primitiveZeroCountConstant
    nlinarith only [hL,hcard,mul_nonneg hC.le (show 0≤L by linarith)]
  obtain ⟨v, hv, hav⟩ := Goldbach.exists_goodHeight S
    (fun i => 2*(|(zeroValue i).im|-u)) (1/2)
  obtain ⟨hv₁,hv₂⟩ := hv
  refine ⟨u+v/2, by linarith, by linarith, ?_⟩
  intro z hz₀ hz₁ hz
  apply hsep.trans
  by_cases near : u ≤ |z.im| ∧ |z.im| ≤ u+1
  · let z₀ : truncatedZeros χ (u+1) := ⟨z,hz₀,hz₁,near.2,hz⟩
    let i : ZeroOccurrence χ (u+1) := ⟨z₀,0,zeroMultiplicity_pos z₀⟩
    have hi : i ∈ S := by
      rcases le_total 0 z.im with h|h
      · apply mem_union_left; apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        change u ≤ z.im ∧ z.im ≤ u+1
        simpa only [abs_of_nonneg h] using near
      · apply mem_union_right; apply mem_filter.mpr
        rw [abs_of_nonpos h] at near
        change _ ∧ -u-1 ≤ z.im ∧ z.im ≤ -u-1+1
        exact ⟨mem_univ _,by linarith [near.2],by linarith [near.1]⟩
    have hb := hav i hi
    change 1 / (2*(1+(S.card:ℝ))) ≤ |v-2*(|z.im|-u)| at hb
    rw [show v-2*(|z.im|-u) = 2*(u+v/2-|z.im|) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
    have hdbl : (1:ℝ)/(4*(1+(S.card:ℝ))) = (1/(2*(1+(S.card:ℝ))))/2 := by
      rw [div_div]; congr 1; ring
    linarith
  · have hc : (1:ℝ)/(4*(1+(S.card:ℝ))) ≤ 1/4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) S.card])
    apply hc.trans
    push Not at near
    rcases lt_or_ge |z.im| u with h|h
    · linarith [le_abs_self (u+v/2-|z.im|)]
    · linarith [near h, neg_le_abs (u+v/2-|z.im|)]
end GoldbachGRHZeroFamily

section
namespace GoldbachGRHZeroFamily
open Finset Metric MeromorphicOn
open TernaryGoldbach.Explicit
variable {d : ℕ} [NeZero d]
end GoldbachGRHZeroFamily
end
section
namespace GoldbachGRHZeroFamily
open Finset Metric
open TernaryGoldbach.Explicit
variable {d : ℕ} [NeZero d]
theorem poleRemovedL_ne_zero_at_separated_height
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    {u T σ : ℝ} (hu : 2 ≤ u) (hTu : u ≤ |T|)
    (hsep : ∀ z : ℂ, 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 →
      (1 / (40 * primitiveZeroCountConstant + 2)) / Real.log ((d : ℝ) * u) ≤
        |abs T - abs z.im|) :
    poleRemovedL χ ((σ : ℂ) + (T : ℂ) * Complex.I) ≠ 0 := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from NeZero.one_le)
  have hlog : 0 < Real.log ((d : ℝ) * u) := Real.log_pos (by nlinarith)
  have hC : 0 < 40 * primitiveZeroCountConstant + 2 := by
    nlinarith [primitiveZeroCountConstant_pos]
  have hT0 : T ≠ 0 := by intro h; simp [h] at hTu; linarith
  have him : ((σ : ℂ) + (T : ℂ) * Complex.I).im ≠ 0 := by simpa using hT0
  have hz1 : (σ : ℂ) + (T : ℂ) * Complex.I ≠ 1 := by
    intro h
    apply him
    rw [h]
    norm_num
  intro hzero
  have hL := (poleRemovedL_eq_zero_iff χ hz1).mp hzero
  have hs := primitive_nonreal_zero_in_strip χ hprim him hL
  have h := hsep _ hs.1 hs.2 hL
  norm_num at h
  have hp : 0 < (40 * primitiveZeroCountConstant + 2)⁻¹ / Real.log ((d : ℝ) * u) :=
    div_pos (inv_pos.mpr hC) hlog
  exact (not_le_of_gt hp) h
end GoldbachGRHZeroFamily
end
section
namespace GoldbachGRHZeroFamily
open Finset Metric MeromorphicOn
open TernaryGoldbach.Explicit
variable {d : ℕ} [NeZero d]
noncomputable def allHeightLogDerivativeConstant : ℝ :=
  (96 / Real.log 2) * (40 * primitiveZeroCountConstant + 2) + 1000
theorem inverse_dist_zero_le_at_good_height
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    {u T σ : ℝ} (hu : 2 ≤ u) (hTu : u ≤ |T|)
    (hsep : ∀ z : ℂ, 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 →
      (1 / (40 * primitiveZeroCountConstant + 2)) / Real.log ((d : ℝ) * u) ≤
        |abs T - abs z.im|)
    {ρ : ℂ} (hρ : poleRemovedL χ ρ = 0) :
    ‖((σ : ℂ) + (T : ℂ) * Complex.I - ρ)⁻¹‖ ≤
      (40 * primitiveZeroCountConstant + 2) * Real.log ((d : ℝ) * u) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from NeZero.one_le)
  have hL : (1 / 2 : ℝ) ≤ Real.log ((d : ℝ) * u) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by nlinarith : 2 ≤ (d : ℝ) * u)
    norm_num at h
    linarith
  have hC : 2 ≤ 40 * primitiveZeroCountConstant + 2 := by
    nlinarith [primitiveZeroCountConstant_pos]
  have hB : 1 ≤ (40 * primitiveZeroCountConstant + 2) * Real.log ((d : ℝ) * u) := by
    nlinarith
  have him := Complex.abs_im_le_norm ((σ : ℂ) + (T : ℂ) * Complex.I - ρ)
  norm_num at him
  by_cases hr : ρ.im = 0
  · rw [hr, sub_zero] at him
    have hdist : 1 ≤ ‖(σ : ℂ) + (T : ℂ) * Complex.I - ρ‖ := by linarith
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hdist
    rw [norm_inv]
    have hi' : ‖(σ : ℂ) + (T : ℂ) * Complex.I - ρ‖⁻¹ ≤ 1 := by simpa using hi
    exact hi'.trans hB
  · have hρ1 : ρ ≠ 1 := by intro h; apply hr; simp [h]
    have hzero := (poleRemovedL_eq_zero_iff χ hρ1).mp hρ
    have hs := primitive_nonreal_zero_in_strip χ hprim hr hzero
    have hsep' := hsep ρ hs.1 hs.2 hzero
    have ha := abs_abs_sub_abs_le_abs_sub T ρ.im
    have hdist : 1 / ((40 * primitiveZeroCountConstant + 2) * Real.log ((d : ℝ) * u)) ≤
        ‖(σ : ℂ) + (T : ℂ) * Complex.I - ρ‖ := by
      rw [← div_div]
      exact hsep'.trans (ha.trans him)
    have hp : 0 < 1 / ((40 * primitiveZeroCountConstant + 2) * Real.log ((d : ℝ) * u)) :=
      div_pos (by norm_num) (by linarith)
    rw [norm_inv]
    simpa using one_div_le_one_div_of_le hp hdist
theorem norm_logDeriv_poleRemovedL_horizontal_all_le
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    {u T σ : ℝ} (hu : 2 ≤ u) (hTu : u ≤ |T|) (hT : |T| ≤ 2 * u)
    (hσlo : -(1 / 2 : ℝ) ≤ σ) (hσhi : σ ≤ 3)
    (hsep : ∀ z : ℂ, 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 →
      (1 / (40 * primitiveZeroCountConstant + 2)) / Real.log ((d : ℝ) * u) ≤
        |abs T - abs z.im|) :
    ‖logDeriv (poleRemovedL χ) ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤
      allHeightLogDerivativeConstant * (Real.log ((d : ℝ) * u)) ^ 2 := by
  classical
  let f := poleRemovedL χ
  let c : ℂ := 2 + (T : ℂ) * Complex.I
  let s : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I
  let B := polynomialDiskBound d T
  let L := Real.log ((d : ℝ) * u)
  let Z := zerosIn f c 10 5
  let m : ℂ → ℕ := fun ρ ↦ (divB f c 10 ρ).toNat
  have hf : Differentiable ℂ f := differentiable_poleRemovedL χ
  have hfc : f c ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (norm_poleRemovedL_center_ge_half χ T))
  have hfs : f s ≠ 0 := poleRemovedL_ne_zero_at_separated_height χ hprim hu hTu hsep
  have hbound : ∀ z ∈ closedBall c 10, ‖f z‖ ≤ B :=
    fun z hz ↦ norm_poleRemovedL_le_polynomialDiskBound χ hprim T hz
  have hj := AnalyticOnNhd.sum_divisor_le (c := c) (r := (5 : ℝ)) (R := (10 : ℝ))
    (M := B) (f := f) (by norm_num) (by norm_num) (one_le_polynomialDiskBound T)
    (fun z _ ↦ hf.analyticAt z) hfc
    (fun z hz ↦ hbound z (sphere_subset_closedBall (by simpa using hz)))
  rw [show (10 : ℝ) / 5 = 2 by norm_num] at hj
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcount : ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) ≤ (96 / Real.log 2) * L := by
    calc
      _ ≤ Real.log (B / ‖f c‖) / Real.log 2 :=
        (sum_zerosIn_le (c := c) (R := (10 : ℝ)) (r := (5 : ℝ))
          hf (by norm_num) (by norm_num)).trans hj
      _ ≤ (96 * L) / Real.log 2 :=
        div_le_div_of_nonneg_right (log_polynomialDiskBound_ratio_le χ hu hT) hlog2.le
      _ = _ := by ring
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from NeZero.one_le)
  have hL : 1 / 2 ≤ L := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by nlinarith : 2 ≤ (d : ℝ) * u)
    norm_num at h
    dsimp [L]
    linarith
  have hC : 0 ≤ 40 * primitiveZeroCountConstant + 2 := by
    nlinarith [primitiveZeroCountConstant_pos]
  have hsum : ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤
      (96 / Real.log 2) * (40 * primitiveZeroCountConstant + 2) * L ^ 2 := by
    calc
      _ ≤ ∑ ρ ∈ Z, ‖(m ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (m ρ : ℝ) * ((40 * primitiveZeroCountConstant + 2) * L) := by
        apply sum_le_sum
        intro ρ hρ
        rw [div_eq_mul_inv, norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left
          (inverse_dist_zero_le_at_good_height χ hprim hu hTu hsep (σ := σ)
            (eq_zero_of_mem_zerosIn hf hρ)) (Nat.cast_nonneg _)
      _ = ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) * ((40 * primitiveZeroCountConstant + 2) * L) := by
        rw [Nat.cast_sum, sum_mul]
      _ ≤ ((96 / Real.log 2) * L) * ((40 * primitiveZeroCountConstant + 2) * L) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := by ring
  have hs : s ∈ closedBall c (10 / 4 : ℝ) := by
    rw [mem_closedBall, dist_eq_norm]
    have heq : s - c = ((σ - 2 : ℝ) : ℂ) := by dsimp [s, c]; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hl := landau hf hfc (by norm_num : (0 : ℝ) < 10) hbound
    (norm_poleRemovedL_center_lt_polynomialDiskBound χ hprim T) hs hfs
  rw [show (10 : ℝ) / 2 = 5 by norm_num] at hl
  have hlogB := log_polynomialDiskBound_ratio_le χ hu hT
  have hn := norm_add_le (logDeriv f s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ))
    (∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ))
  rw [sub_add_cancel] at hn
  have hsq : L ≤ 2 * L ^ 2 := by nlinarith
  dsimp [allHeightLogDerivativeConstant]
  change ‖logDeriv f s‖ ≤ _
  change _ ≤ ((96 / Real.log 2) * (40 * primitiveZeroCountConstant + 2) + 1000) * L ^ 2
  change ‖logDeriv f s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤
    48 * Real.log (B / ‖f c‖) / 10 at hl
  change Real.log (B / ‖f c‖) ≤ 96 * L at hlogB
  nlinarith [sq_nonneg L]
end GoldbachGRHZeroFamily
end
section
open Filter Set
open scoped Topology Classical
namespace GoldbachGRHZeroFamily
variable {d : ℕ} [NeZero d]
theorem logDeriv_poleRemovedL_eq (χ : DirichletCharacter ℂ d) {z : ℂ}
    (hz : z ≠ 1) (hL : DirichletCharacter.LFunction χ z ≠ 0) :
    logDeriv (poleRemovedL χ) z = logDeriv (DirichletCharacter.LFunction χ) z +
      if χ = 1 then (z - 1)⁻¹ else 0 := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    have hevent : poleRemovedL (1 : DirichletCharacter ℂ d) =ᶠ[𝓝 z]
        (fun w ↦ (w - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d) w) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [poleRemovedL, DirichletCharacter.LFunctionTrivChar₁,
        DirichletCharacter.LFunctionTrivChar, hw]
    rw [(logDeriv_congr_nhds hevent).eq_of_nhds,
      logDeriv_fun_mul (f := fun w : ℂ ↦ w - 1)
        (g := DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d))
        z (sub_ne_zero.mpr hz) hL
        (show DifferentiableAt ℂ (fun w : ℂ ↦ w - 1) z from differentiableAt_id.sub_const 1)
        (DirichletCharacter.differentiableAt_LFunction 1 z (Or.inl hz))]
    simp only [ite_true, logDeriv_apply, deriv_sub_const, deriv_id'']
    ring
  · simp only [poleRemovedL, ite_eq_right hχ, add_zero]
theorem norm_logDeriv_LFunction_le_poleRemoved (χ : DirichletCharacter ℂ d) {z : ℂ}
    (hz : z ≠ 1) (hL : DirichletCharacter.LFunction χ z ≠ 0) :
    ‖logDeriv (DirichletCharacter.LFunction χ) z‖ ≤
      ‖logDeriv (poleRemovedL χ) z‖ + ‖(z - 1)⁻¹‖ := by
  classical
  have h := logDeriv_poleRemovedL_eq χ hz hL
  have heq : logDeriv (DirichletCharacter.LFunction χ) z =
      logDeriv (poleRemovedL χ) z - if χ = 1 then (z - 1)⁻¹ else 0 := by
    rw [h]; abel
  rw [heq]
  apply (norm_sub_le _ _).trans
  apply add_le_add le_rfl
  split_ifs <;> simp
end GoldbachGRHZeroFamily
end
section
open scoped Interval
open MeasureTheory Set
namespace GoldbachGRHContour
theorem integral_one_div_one_add_abs {T : ℝ} (hT : 0 ≤ T) :
    (∫ t : ℝ in (-T)..T, 1 / (1 + |t|)) = 2 * Real.log (T + 1) := by
  have hc : Continuous (fun t : ℝ ↦ 1 / (1 + |t|)) :=
    continuous_const.div (continuous_const.add continuous_abs) (fun t ↦ ne_of_gt (show 0 < 1 + |t| by positivity))
  have hp : (∫ t : ℝ in (0 : ℝ)..T, 1 / (1 + |t|)) = Real.log (T + 1) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun t : ℝ ↦ Real.log (t + 1)) (1 / (1 + |t|)) t := by
      intro t ht
      have ht0 : 0 ≤ t := (mem_Icc.mp (by simpa only [uIcc_of_le hT] using ht)).1
      have h := ((hasDerivAt_id t).add_const 1).log (by linarith : t + 1 ≠ 0)
      simpa [abs_of_nonneg ht0, add_comm, one_div] using h
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 T)
  have hm : (∫ t : ℝ in (-T)..(0 : ℝ), 1 / (1 + |t|)) =
      ∫ t : ℝ in (0 : ℝ)..T, 1 / (1 + |t|) := by
    simpa only [abs_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (fun t : ℝ ↦ 1 / (1 + |t|))
        (a := (0 : ℝ)) (b := T)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-T) 0)
    (hc.intervalIntegrable 0 T), hm, hp]
  ring
end GoldbachGRHContour
end
section
open scoped Interval
namespace GoldbachGRHContour
open GoldbachGRHZeroFamily
variable {d : ℕ} [NeZero d]
noncomputable def perronAbscissa (u : ℝ) : ℝ := 1 + 1 / Real.log u
theorem perronAbscissa_bounds {u : ℝ} (hu : 2 ≤ u) :
    1 < perronAbscissa u ∧ perronAbscissa u ≤ 3 := by
  have hlog : 1 / 2 ≤ Real.log u := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hu
    norm_num at h
    linarith
  have hinv : 1 / Real.log u ≤ 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hlog
    simpa using h
  unfold perronAbscissa
  constructor
  · have : 0 < 1 / Real.log u := by positivity
    linarith
  · linarith
theorem rpow_perronAbscissa {u : ℝ} (hu : 1 < u) :
    u ^ perronAbscissa u = Real.exp 1 * u := by
  have hu0 : 0 < u := by linarith
  have hlog : Real.log u ≠ 0 := (Real.log_pos hu).ne'
  rw [Real.rpow_def_of_pos hu0, perronAbscissa,
    show Real.log u * (1 + 1 / Real.log u) = Real.log u + 1 by field_simp]
  rw [Real.exp_add, Real.exp_log hu0, mul_comm]
end GoldbachGRHContour
end
section
open scoped Interval
namespace GoldbachGRH
noncomputable def perronIntegral (u : ℕ) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (T : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    ∫ t : ℝ in (-T)..T,
      -logDeriv (DirichletCharacter.LFunction χ)
        ((GoldbachGRHContour.perronAbscissa u : ℂ) + (t : ℂ) * Complex.I) *
      (u : ℂ)^((GoldbachGRHContour.perronAbscissa u : ℂ) + (t : ℂ) * Complex.I) /
        ((GoldbachGRHContour.perronAbscissa u : ℂ) + (t : ℂ) * Complex.I)
end GoldbachGRH
end
section
open Complex Set MeasureTheory intervalIntegral Metric
open scoped Real Interval
namespace TernaryGoldbach.Explicit
noncomputable def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))
theorem integral_inv_add_imag {c d σ : ℝ} {κ : ℂ}
    (h : ∀ y ∈ [[c, d]], (σ : ℂ) + y * I + κ ∈ slitPlane) :
    ∫ y : ℝ in c..d, ((σ : ℂ) + y * I + κ)⁻¹ =
      -I * (Complex.log (σ + d * I + κ) - Complex.log (σ + c * I + κ)) := by
  have hd : ∀ y ∈ [[c, d]], HasDerivAt (fun y : ℝ => -I * Complex.log ((σ : ℂ) + y * I + κ))
      ((σ : ℂ) + y * I + κ)⁻¹ y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ => (σ : ℂ) + y * I + κ) I y := by
      have := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (σ : ℂ) |>.add_const κ
      simpa using this
    have := (h1.clog_real (h y hy)).const_mul (-I)
    refine this.congr_deriv ?_
    have hne := slitPlane_ne_zero (h y hy)
    field_simp
    rw [I_sq]; ring
  have hc : ContinuousOn (fun y : ℝ => ((σ : ℂ) + y * I + κ)⁻¹) [[c, d]] := by
    refine ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_
    exact slitPlane_ne_zero (h y hy)
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring
theorem rectInt_inv_sub {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im)
    (h4 : ρ.im < w.im) : rectInt (fun s => (s - ρ)⁻¹) z w = 2 * π * I :=
  Goldbach.rectBoundaryIntegral_inv_sub h1 h2 h3 h4
theorem mem_rect_boundary_ne {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im)
    (h4 : ρ.im < w.im) :
    (∀ x : ℝ, (x : ℂ) + z.im * I ≠ ρ) ∧ (∀ x : ℝ, (x : ℂ) + w.im * I ≠ ρ) ∧
      (∀ y : ℝ, (w.re : ℂ) + y * I ≠ ρ) ∧ (∀ y : ℝ, (z.re : ℂ) + y * I ≠ ρ) := by
  refine ⟨fun x h => ?_, fun x h => ?_, fun y h => ?_, fun y h => ?_⟩
  · have := congrArg Complex.im h; simp at this; linarith
  · have := congrArg Complex.im h; simp at this; linarith
  · have := congrArg Complex.re h; simp at this; linarith
  · have := congrArg Complex.re h; simp at this; linarith
theorem rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectInt (fun s => c * f s) z w = c * rectInt f z w := by
  unfold rectInt
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring
theorem rectInt_add_of_integrable {f g : ℂ → ℂ} {z w : ℂ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re)
    (hf2 : IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re)
    (hf3 : IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im)
    (hf4 : IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im)
    (hg1 : IntervalIntegrable (fun x : ℝ => g (x + z.im * I)) volume z.re w.re)
    (hg2 : IntervalIntegrable (fun x : ℝ => g (x + w.im * I)) volume z.re w.re)
    (hg3 : IntervalIntegrable (fun y : ℝ => g (w.re + y * I)) volume z.im w.im)
    (hg4 : IntervalIntegrable (fun y : ℝ => g (z.re + y * I)) volume z.im w.im) :
    rectInt (fun s => f s + g s) z w = rectInt f z w + rectInt g z w := by
  unfold rectInt
  rw [integral_add hf1 hg1, integral_add hf2 hg2, integral_add hf3 hg3, integral_add hf4 hg4]
  simp only [smul_eq_mul]
  ring
theorem rectInt_congr {f g : ℂ → ℂ} {z w : ℂ}
    (h1 : ∀ x : ℝ, f (x + z.im * I) = g (x + z.im * I)) (h2 : ∀ x : ℝ, f (x + w.im * I) = g (x + w.im * I))
    (h3 : ∀ y : ℝ, f (w.re + y * I) = g (w.re + y * I)) (h4 : ∀ y : ℝ, f (z.re + y * I) = g (z.re + y * I)) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  simp only [h1, h2, h3, h4]
theorem rect_sides_integrable {f : ℂ → ℂ} {z w : ℂ}
    (hf : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) :
    IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
    refine hf.comp (by fun_prop) fun t ht => ?_ <;>
    simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add]
  · exact ⟨ht, left_mem_uIcc⟩
  · exact ⟨ht, right_mem_uIcc⟩
  · exact ⟨right_mem_uIcc, ht⟩
  · exact ⟨left_mem_uIcc, ht⟩
theorem rect_sides_integrable_inv {z w ρ : ℂ} (h1 : z.re < ρ.re) (h2 : ρ.re < w.re)
    (h3 : z.im < ρ.im) (h4 : ρ.im < w.im) :
    IntervalIntegrable (fun x : ℝ => ((x + z.im * I : ℂ) - ρ)⁻¹) volume z.re w.re ∧
    IntervalIntegrable (fun x : ℝ => ((x + w.im * I : ℂ) - ρ)⁻¹) volume z.re w.re ∧
    IntervalIntegrable (fun y : ℝ => ((w.re + y * I : ℂ) - ρ)⁻¹) volume z.im w.im ∧
    IntervalIntegrable (fun y : ℝ => ((z.re + y * I : ℂ) - ρ)⁻¹) volume z.im w.im := by
  obtain ⟨b1, b2, b3, b4⟩ := mem_rect_boundary_ne h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
    refine ContinuousOn.inv₀ (by fun_prop) fun t _ => sub_ne_zero.2 ?_
  exacts [b1 t, b2 t, b3 t, b4 t]
theorem rectInt_mul_inv_sub {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {z w ρ : ℂ}
    (hsub : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U) (hg : DifferentiableOn ℂ g U)
    (h1 : z.re < ρ.re) (h2 : ρ.re < w.re) (h3 : z.im < ρ.im) (h4 : ρ.im < w.im) :
    rectInt (fun s => g s * (s - ρ)⁻¹) z w = 2 * π * I * g ρ := by
  set R := [[z.re, w.re]] ×ℂ [[z.im, w.im]] with hR
  have hρU : ρ ∈ U := hsub (mem_reProdIm.2 ⟨Set.mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩),
    Set.mem_uIcc.2 (Or.inl ⟨h3.le, h4.le⟩)⟩)
  have hgρ : DifferentiableAt ℂ g ρ := hg.differentiableAt (hU.mem_nhds hρU)
  have hdc : ContinuousOn (dslope g ρ) R := by
    intro s hs
    by_cases hsρ : s = ρ
    · subst hsρ; exact (continuousAt_dslope_same.2 hgρ).continuousWithinAt
    · have hgs : DifferentiableAt ℂ g s := hg.differentiableAt (hU.mem_nhds (hsub hs))
      exact ((differentiableAt_dslope_of_ne hsρ).2 hgs).continuousAt.continuousWithinAt
  have hdd : ∀ s ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) \ {ρ},
      DifferentiableAt ℂ (dslope g ρ) s := by
    intro s hs
    have hsR : s ∈ R := ⟨Ioo_subset_Icc_self hs.1.1, Ioo_subset_Icc_self hs.1.2⟩
    have hgs : DifferentiableAt ℂ g s := hg.differentiableAt (hU.mem_nhds (hsub hsR))
    exact (differentiableAt_dslope_of_ne hs.2).2 hgs
  have h0 : rectInt (dslope g ρ) z w = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable (dslope g ρ)
      z w {ρ} (countable_singleton ρ) hdc hdd
  obtain ⟨b1, b2, b3, b4⟩ := mem_rect_boundary_ne h1 h2 h3 h4
  have hpt : ∀ s, s ≠ ρ → g s * (s - ρ)⁻¹ = dslope g ρ s + g ρ * (s - ρ)⁻¹ := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field]
    have : s - ρ ≠ 0 := sub_ne_zero.2 hs
    field_simp
    ring
  rw [rectInt_congr (g := fun s => dslope g ρ s + g ρ * (s - ρ)⁻¹)
    (fun x => hpt _ (b1 x)) (fun x => hpt _ (b2 x)) (fun y => hpt _ (b3 y)) (fun y => hpt _ (b4 y))]
  obtain ⟨d1, d2, d3, d4⟩ := rect_sides_integrable hdc
  obtain ⟨i1, i2, i3, i4⟩ := rect_sides_integrable_inv h1 h2 h3 h4
  rw [rectInt_add_of_integrable d1 d2 d3 d4 (i1.const_mul _) (i2.const_mul _) (i3.const_mul _)
    (i4.const_mul _), h0, zero_add, rectInt_const_mul, rectInt_inv_sub h1 h2 h3 h4]
  ring
theorem rectInt_congr' {f g : ℂ → ℂ} {z w : ℂ}
    (h1 : ∀ x ∈ [[z.re, w.re]], f (x + z.im * I) = g (x + z.im * I))
    (h2 : ∀ x ∈ [[z.re, w.re]], f (x + w.im * I) = g (x + w.im * I))
    (h3 : ∀ y ∈ [[z.im, w.im]], f (w.re + y * I) = g (w.re + y * I))
    (h4 : ∀ y ∈ [[z.im, w.im]], f (z.re + y * I) = g (z.re + y * I)) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  rw [integral_congr (fun x hx => h1 x hx), integral_congr (fun x hx => h2 x hx),
    integral_congr (fun y hy => h3 y hy), integral_congr (fun y hy => h4 y hy)]
def RectIntegrable (F : ℂ → ℂ) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => F (x + z.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun x : ℝ => F (x + w.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun y : ℝ => F (w.re + y * I)) volume z.im w.im ∧
  IntervalIntegrable (fun y : ℝ => F (z.re + y * I)) volume z.im w.im
theorem RectIntegrable.add {F G : ℂ → ℂ} {z w : ℂ} (hF : RectIntegrable F z w)
    (hG : RectIntegrable G z w) : RectIntegrable (fun s => F s + G s) z w :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, hF.2.2.1.add hG.2.2.1, hF.2.2.2.add hG.2.2.2⟩
theorem RectIntegrable.const_mul {F : ℂ → ℂ} {z w : ℂ} (hF : RectIntegrable F z w) (c : ℂ) :
    RectIntegrable (fun s => c * F s) z w :=
  ⟨hF.1.const_mul c, hF.2.1.const_mul c, hF.2.2.1.const_mul c, hF.2.2.2.const_mul c⟩
theorem rectIntegrable_of_continuousOn {F : ℂ → ℂ} {z w : ℂ}
    (hF : ContinuousOn F ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : RectIntegrable F z w :=
  rect_sides_integrable hF
theorem rectInt_add' {F G : ℂ → ℂ} {z w : ℂ} (hF : RectIntegrable F z w) (hG : RectIntegrable G z w) :
    rectInt (fun s => F s + G s) z w = rectInt F z w + rectInt G z w :=
  rectInt_add_of_integrable hF.1 hF.2.1 hF.2.2.1 hF.2.2.2 hG.1 hG.2.1 hG.2.2.1 hG.2.2.2
def NoZerosOnSides (F : ℂ → ℂ) (z w : ℂ) : Prop :=
  (∀ x ∈ [[z.re, w.re]], F (x + z.im * I) ≠ 0) ∧ (∀ x ∈ [[z.re, w.re]], F (x + w.im * I) ≠ 0) ∧
  (∀ y ∈ [[z.im, w.im]], F (w.re + y * I) ≠ 0) ∧ (∀ y ∈ [[z.im, w.im]], F (z.re + y * I) ≠ 0)
theorem rectIntegrable_mul_inv_sub {h : ℂ → ℂ} {z w u : ℂ}
    (hh : ContinuousOn h ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hu1 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + z.im * I ≠ u) (hu2 : ∀ x ∈ [[z.re, w.re]], (x : ℂ) + w.im * I ≠ u)
    (hu3 : ∀ y ∈ [[z.im, w.im]], (w.re : ℂ) + y * I ≠ u) (hu4 : ∀ y ∈ [[z.im, w.im]], (z.re : ℂ) + y * I ≠ u) :
    RectIntegrable (fun s => h s * (s - u)⁻¹) z w := by
  have hs := rect_sides_integrable hh
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun x hx => sub_ne_zero.2 (hu1 x hx))
    exact hh.comp (by fun_prop) fun x hx => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨hx, left_mem_uIcc⟩
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun x hx => sub_ne_zero.2 (hu2 x hx))
    exact hh.comp (by fun_prop) fun x hx => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨hx, right_mem_uIcc⟩
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun y hy => sub_ne_zero.2 (hu3 y hy))
    exact hh.comp (by fun_prop) fun y hy => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨right_mem_uIcc, hy⟩
  · refine ContinuousOn.mul ?_ (ContinuousOn.inv₀ (by fun_prop) fun y hy => sub_ne_zero.2 (hu4 y hy))
    exact hh.comp (by fun_prop) fun y hy => by
      simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add]; exact ⟨left_mem_uIcc, hy⟩
end TernaryGoldbach.Explicit
end
section
open Complex MeasureTheory Set Filter
open scoped Real Interval Topology
namespace GoldbachGRHPerronScalar
noncomputable def expKernel (a : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((a : ℂ) * s) / s
noncomputable def verticalIntegral (a c T : ℝ) : ℂ :=
  ∫ t : ℝ in (-T)..T, expKernel a ((c : ℂ) + (t : ℂ) * I)
noncomputable def horizontalIntegral (a l r t : ℝ) : ℂ :=
  ∫ σ : ℝ in l..r, expKernel a ((σ : ℂ) + (t : ℂ) * I)
theorem norm_expKernel (a σ t : ℝ) :
    ‖expKernel a ((σ : ℂ) + (t : ℂ) * I)‖ =
      Real.exp (a * σ) / ‖(σ : ℂ) + (t : ℂ) * I‖ := by
  simp [expKernel, Complex.norm_exp]
theorem norm_expKernel_le_height (a σ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ‖expKernel a ((σ : ℂ) + (t : ℂ) * I)‖ ≤ Real.exp (a * σ) / |t| := by
  rw [norm_expKernel]
  apply div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr ht)
  simpa using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I)
theorem integral_exp_div_height {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0)
    (l r : ℝ) :
    (∫ σ : ℝ in l..r, Real.exp (a * σ) / |t|) =
      (Real.exp (a * r) - Real.exp (a * l)) / (a * |t|) := by
  have hd : ∀ σ ∈ uIcc l r,
      HasDerivAt (fun σ : ℝ => Real.exp (a * σ) / (a * |t|))
        (Real.exp (a * σ) / |t|) σ := by
    intro σ _
    convert (((hasDerivAt_id σ).const_mul a).exp.div_const (a * |t|)) using 1 <;>
      simp only [id_eq, mul_one]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const |t|).intervalIntegrable l r)]
  ring
theorem norm_horizontalIntegral_le_pos {a l r t : ℝ}
    (ha : 0 < a) (hlr : l ≤ r) (ht : t ≠ 0) :
    ‖horizontalIntegral a l r t‖ ≤ Real.exp (a * r) / (a * |t|) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hlr
    (Filter.Eventually.of_forall (fun σ _ => norm_expKernel_le_height a σ ht))
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const |t|).intervalIntegrable l r)
  rw [integral_exp_div_height ha.ne' ht] at h
  exact h.trans (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (a * l)])
    (mul_pos ha (abs_pos.mpr ht)).le)
theorem norm_horizontalIntegral_le_neg {a l r t : ℝ}
    (ha : a < 0) (hlr : l ≤ r) (ht : t ≠ 0) :
    ‖horizontalIntegral a l r t‖ ≤ Real.exp (a * l) / ((-a) * |t|) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hlr
    (Filter.Eventually.of_forall (fun σ _ => norm_expKernel_le_height a σ ht))
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const |t|).intervalIntegrable l r)
  rw [integral_exp_div_height ha.ne ht] at h
  have he : (Real.exp (a * r) - Real.exp (a * l)) / (a * |t|) =
      (Real.exp (a * l) - Real.exp (a * r)) / ((-a) * |t|) := by ring
  rw [he] at h
  exact h.trans (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (a * r)])
    (mul_pos (neg_pos.mpr ha) (abs_pos.mpr ht)).le)
theorem norm_verticalIntegral_le {a c T : ℝ} (hc : c ≠ 0) (hT : 0 ≤ T) :
    ‖verticalIntegral a c T‖ ≤ (2 * T) * (Real.exp (a * c) / |c|) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -T) (b := T) (C := Real.exp (a * c) / |c|)
    (f := fun t : ℝ => expKernel a ((c : ℂ) + (t : ℂ) * I)) (fun t _ => ?_)
  · have he : |T - -T| = 2 * T := by
      rw [abs_of_nonneg (by linarith : 0 ≤ T - -T)]
      ring
    simpa only [verticalIntegral, Real.norm_eq_abs, he, mul_comm] using h
  · rw [norm_expKernel]
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le (abs_pos.mpr hc)
    simpa using Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
theorem rectangle_residue (a : ℝ) {l r T : ℝ}
    (hl : l < 0) (hr : 0 < r) (hT : 0 < T) :
    horizontalIntegral a l r (-T) - horizontalIntegral a l r T +
      I * verticalIntegral a r T - I * verticalIntegral a l T = 2 * π * I := by
  have hg : DifferentiableOn ℂ (fun s : ℂ => Complex.exp ((a : ℂ) * s)) univ := by
    exact (((differentiable_const (a : ℂ)).mul differentiable_id).cexp).differentiableOn
  have h := TernaryGoldbach.Explicit.rectInt_mul_inv_sub isOpen_univ
    (z := (l : ℂ) + ((-T : ℝ) : ℂ) * I)
    (w := (r : ℂ) + (T : ℂ) * I) (ρ := 0) (subset_univ _) hg
    (by simpa using hl) (by simpa using hr)
    (by simpa using (neg_neg_of_pos hT)) (by simpa using hT)
  simpa [TernaryGoldbach.Explicit.rectInt, expKernel, horizontalIntegral,
    verticalIntegral, div_eq_mul_inv, smul_eq_mul] using h
theorem rectangle_zero (a : ℝ) {l r T : ℝ}
    (hl : 0 < l) (hlr : l ≤ r) :
    horizontalIntegral a l r (-T) - horizontalIntegral a l r T +
      I * verticalIntegral a r T - I * verticalIntegral a l T = 0 := by
  let z : ℂ := (l : ℂ) + ((-T : ℝ) : ℂ) * I
  let w : ℂ := (r : ℂ) + (T : ℂ) * I
  have hg : DifferentiableOn ℂ (expKernel a) ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    intro s hs
    have hre : l ≤ s.re := by
      have hs' := (mem_reProdIm.mp hs).1
      simpa [z, w, uIcc_of_le hlr] using (mem_Icc.mp (by
        simpa [z, w, uIcc_of_le hlr] using hs' : s.re ∈ Icc l r)).1
    have hs0 : s ≠ 0 := by
      intro he
      simp [he] at hre
      linarith
    exact ((((differentiable_const (a : ℂ)).mul differentiable_id).cexp.differentiableAt).div
      differentiableAt_id hs0).differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (expKernel a) z w hg
  simpa [z, w, horizontalIntegral, verticalIntegral, smul_eq_mul] using h
theorem norm_vertical_sub_main_le_finite {a c T R : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hT : 0 < T) (hR : 1 ≤ R) :
    ‖verticalIntegral a c T - (2 * π : ℂ)‖ ≤
      (2 * T) * Real.exp ((-a) * R) + 2 * (Real.exp (a * c) / (a * T)) := by
  have hR0 : 0 < R := by linarith
  have hrect := rectangle_residue a (neg_neg_of_pos hR0) hc hT
  have he : I * (verticalIntegral a c T - (2 * π : ℂ)) =
      I * verticalIntegral a (-R) T - horizontalIntegral a (-R) c (-T) +
        horizontalIntegral a (-R) c T := by
    linear_combination hrect
  have hlr : -R ≤ c := by linarith
  have hb := norm_horizontalIntegral_le_pos ha hlr (neg_ne_zero.mpr hT.ne')
  have ht := norm_horizontalIntegral_le_pos ha hlr hT.ne'
  rw [abs_neg, abs_of_pos hT] at hb
  rw [abs_of_pos hT] at ht
  have hv := norm_verticalIntegral_le (a := a) (neg_ne_zero.mpr hR0.ne') hT.le
  rw [abs_neg, abs_of_pos hR0] at hv
  have hve : ‖verticalIntegral a (-R) T‖ ≤ (2 * T) * Real.exp ((-a) * R) := by
    calc
      _ ≤ (2 * T) * (Real.exp (a * -R) / R) := hv
      _ ≤ (2 * T) * Real.exp (a * -R) :=
        mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le hR) (by positivity)
      _ = _ := by congr 2; ring
  calc
    _ = ‖I * (verticalIntegral a c T - (2 * π : ℂ))‖ := by simp
    _ = ‖I * verticalIntegral a (-R) T - horizontalIntegral a (-R) c (-T) +
        horizontalIntegral a (-R) c T‖ := congrArg norm he
    _ ≤ ‖verticalIntegral a (-R) T‖ + ‖horizontalIntegral a (-R) c (-T)‖ +
        ‖horizontalIntegral a (-R) c T‖ := by
      calc
        _ ≤ ‖I * verticalIntegral a (-R) T - horizontalIntegral a (-R) c (-T)‖ +
            ‖horizontalIntegral a (-R) c T‖ := norm_add_le _ _
        _ ≤ (‖I * verticalIntegral a (-R) T‖ + ‖horizontalIntegral a (-R) c (-T)‖) +
            ‖horizontalIntegral a (-R) c T‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = _ := by simp
    _ ≤ _ := by linarith
theorem norm_vertical_le_finite {a c T R : ℝ}
    (ha : a < 0) (hc : 0 < c) (hT : 0 < T) (hR : 1 ≤ R) (hcR : c ≤ R) :
    ‖verticalIntegral a c T‖ ≤
      (2 * T) * Real.exp (a * R) + 2 * (Real.exp (a * c) / ((-a) * T)) := by
  have hR0 : 0 < R := by linarith
  have hrect := rectangle_zero a hc hcR (T := T)
  have he : I * verticalIntegral a c T =
      horizontalIntegral a c R (-T) - horizontalIntegral a c R T +
        I * verticalIntegral a R T := by
    linear_combination -hrect
  have hb := norm_horizontalIntegral_le_neg ha hcR (neg_ne_zero.mpr hT.ne')
  have ht := norm_horizontalIntegral_le_neg ha hcR hT.ne'
  rw [abs_neg, abs_of_pos hT] at hb
  rw [abs_of_pos hT] at ht
  have hv := norm_verticalIntegral_le (a := a) hR0.ne' hT.le
  rw [abs_of_pos hR0] at hv
  have hve : ‖verticalIntegral a R T‖ ≤ (2 * T) * Real.exp (a * R) :=
    hv.trans (mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le hR) (by positivity))
  calc
    _ = ‖I * verticalIntegral a c T‖ := by simp
    _ = ‖horizontalIntegral a c R (-T) - horizontalIntegral a c R T +
        I * verticalIntegral a R T‖ := congrArg norm he
    _ ≤ ‖horizontalIntegral a c R (-T)‖ + ‖horizontalIntegral a c R T‖ +
        ‖verticalIntegral a R T‖ := by
      calc
        _ ≤ ‖horizontalIntegral a c R (-T) - horizontalIntegral a c R T‖ +
            ‖I * verticalIntegral a R T‖ := norm_add_le _ _
        _ ≤ (‖horizontalIntegral a c R (-T)‖ + ‖horizontalIntegral a c R T‖) +
            ‖I * verticalIntegral a R T‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = _ := by simp
    _ ≤ _ := by linarith
theorem norm_vertical_sub_main_le {a c T : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hT : 0 < T) :
    ‖verticalIntegral a c T - (2 * π : ℂ)‖ ≤
      2 * (Real.exp (a * c) / (a * T)) := by
  have he : Tendsto (fun R : ℝ => Real.exp ((-a) * R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  have hl : Tendsto (fun R : ℝ => (2 * T) * Real.exp ((-a) * R) +
      2 * (Real.exp (a * c) / (a * T))) atTop
      (𝓝 (2 * (Real.exp (a * c) / (a * T)))) := by
    simpa only [mul_zero, zero_add] using (he.const_mul (2 * T)).add_const
      (2 * (Real.exp (a * c) / (a * T)))
  exact ge_of_tendsto hl ((eventually_ge_atTop (1 : ℝ)).mono fun R hR =>
    norm_vertical_sub_main_le_finite ha hc hT hR)
theorem norm_vertical_le {a c T : ℝ}
    (ha : a < 0) (hc : 0 < c) (hT : 0 < T) :
    ‖verticalIntegral a c T‖ ≤ 2 * (Real.exp (a * c) / ((-a) * T)) := by
  have he : Tendsto (fun R : ℝ => Real.exp (a * R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
  have hl : Tendsto (fun R : ℝ => (2 * T) * Real.exp (a * R) +
      2 * (Real.exp (a * c) / ((-a) * T))) atTop
      (𝓝 (2 * (Real.exp (a * c) / ((-a) * T)))) := by
    simpa only [mul_zero, zero_add] using (he.const_mul (2 * T)).add_const
      (2 * (Real.exp (a * c) / ((-a) * T)))
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop c] with R hR hcR
  exact norm_vertical_le_finite ha hc hT hR hcR
noncomputable def scalarPerron (c T y : ℝ) : ℂ :=
  (2 * (π : ℂ))⁻¹ *
    ∫ t : ℝ in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
      ((c : ℂ) + (t : ℂ) * I)
theorem expKernel_log_eq {y : ℝ} (hy : 0 < y) (s : ℂ) :
    expKernel (Real.log y) s = (y : ℂ) ^ s / s := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ← Complex.ofReal_log hy.le]
  rfl
theorem scalarPerron_eq_exp {y : ℝ} (hy : 0 < y) (c T : ℝ) :
    scalarPerron c T y = (2 * (π : ℂ))⁻¹ * verticalIntegral (Real.log y) c T := by
  simp only [scalarPerron, verticalIntegral, expKernel_log_eq hy]
theorem norm_normalizing_factor : ‖(2 * (π : ℂ))⁻¹‖ = 1 / (2 * π) := by
  rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, inv_eq_one_div]
theorem norm_scalarPerron_sub_one_le {y c T : ℝ}
    (hy : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖scalarPerron c T y - 1‖ ≤ y ^ c / (π * T * Real.log y) := by
  have hy0 : 0 < y := lt_trans zero_lt_one hy
  have hp : (2 * (π : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have he : scalarPerron c T y - 1 = (2 * (π : ℂ))⁻¹ *
      (verticalIntegral (Real.log y) c T - (2 * π : ℂ)) := by
    rw [scalarPerron_eq_exp hy0]
    field_simp
  rw [he, norm_mul, norm_normalizing_factor]
  calc
    _ ≤ (1 / (2 * π)) * (2 * (Real.exp (Real.log y * c) / (Real.log y * T))) :=
      mul_le_mul_of_nonneg_left (norm_vertical_sub_main_le (Real.log_pos hy) hc hT)
        (by positivity)
    _ = _ := by rw [Real.rpow_def_of_pos hy0]; field_simp
theorem norm_scalarPerron_le {y c T : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) (hc : 0 < c) (hT : 0 < T) :
    ‖scalarPerron c T y‖ ≤ y ^ c / (π * T * |Real.log y|) := by
  rw [scalarPerron_eq_exp hy0, norm_mul, norm_normalizing_factor]
  have ha := Real.log_neg hy0 hy1
  calc
    _ ≤ (1 / (2 * π)) * (2 * (Real.exp (Real.log y * c) / ((-Real.log y) * T))) :=
      mul_le_mul_of_nonneg_left (norm_vertical_le ha hc hT) (by positivity)
    _ = _ := by
      rw [Real.rpow_def_of_pos hy0, abs_of_neg ha]
      field_simp
noncomputable def halfStep (y : ℝ) : ℂ :=
  if 1 < y then 1 else if y = 1 then 1 / 2 else 0
theorem norm_scalarPerron_sub_halfStep_le {y c T : ℝ}
    (hy : 0 < y) (hy1 : y ≠ 1) (hc : 0 < c) (hT : 0 < T) :
    ‖scalarPerron c T y - halfStep y‖ ≤ y ^ c / (π * T * |Real.log y|) := by
  rcases lt_or_gt_of_ne hy1 with hlt | hgt
  · simpa [halfStep, not_lt_of_ge hlt.le, hy1] using norm_scalarPerron_le hy hlt hc hT
  · simpa [halfStep, hgt, abs_of_pos (Real.log_pos hgt)] using
      norm_scalarPerron_sub_one_le hgt hc hT
theorem arg_right_eq_arctan {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Complex.arg ((c : ℂ) + (t : ℂ) * I) = Real.arctan (t / c) := by
  have harg : |Complex.arg ((c : ℂ) + (t : ℂ) * I)| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa using hc))
  have h := Real.arctan_tan (abs_lt.mp harg).1 (abs_lt.mp harg).2
  simpa [Complex.tan_arg] using h.symm
theorem verticalIntegral_zero {c : ℝ} (hc : 0 < c) (T : ℝ) :
    verticalIntegral 0 c T = (2 * Real.arctan (T / c) : ℝ) := by
  have hslit : ∀ t ∈ uIcc (-T) T, (c : ℂ) + (t : ℂ) * I + 0 ∈ slitPlane := by
    intro t _
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hc))
  have h := TernaryGoldbach.Explicit.integral_inv_add_imag hslit
  have hv : verticalIntegral 0 c T = -I *
      (Complex.log ((c : ℂ) + (T : ℂ) * I) -
        Complex.log ((c : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
    simpa [verticalIntegral, expKernel, one_div] using h
  have hn : ‖(c : ℂ) + ((-T : ℝ) : ℂ) * I‖ = ‖(c : ℂ) + (T : ℂ) * I‖ := by
    calc
      _ = ‖star ((c : ℂ) + (T : ℂ) * I)‖ := by simp
      _ = _ := norm_star _
  rw [hv]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero,
      zero_mul, Complex.neg_im, Complex.I_im, Complex.sub_im, Complex.log_im,
      Complex.ofReal_re, neg_one_mul, zero_sub, neg_neg]
    rw [arg_right_eq_arctan hc, arg_right_eq_arctan hc, neg_div, Real.arctan_neg]
    ring
  · simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero,
      zero_mul, Complex.neg_im, Complex.I_im, Complex.sub_re, Complex.log_re,
      Complex.ofReal_im, neg_one_mul, zero_add]
    rw [hn]
    ring
theorem scalarPerron_one {c : ℝ} (hc : 0 < c) (T : ℝ) :
    scalarPerron c T 1 = ((Real.arctan (T / c) / π : ℝ) : ℂ) := by
  rw [scalarPerron_eq_exp zero_lt_one, Real.log_one, verticalIntegral_zero hc]
  push_cast
  field_simp
theorem norm_scalarPerron_one_sub_half_le {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖scalarPerron c T 1 - 1 / 2‖ ≤ c / T := by
  rw [scalarPerron_one hc]
  have he : Real.arctan (T / c) / π - 1 / 2 = -Real.arctan (c / T) / π := by
    have h := Real.arctan_inv_of_pos (div_pos hT hc)
    rw [inv_div] at h
    field_simp
    nlinarith
  have hn : 0 ≤ Real.arctan (c / T) := Real.arctan_nonneg.mpr (div_pos hc hT).le
  have hcast : ((Real.arctan (T / c) / π : ℝ) : ℂ) - 1 / 2 =
      ((Real.arctan (T / c) / π - 1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, he, abs_div, abs_neg,
    abs_of_nonneg hn, abs_of_pos Real.pi_pos]
  exact (div_le_div_of_nonneg_right (Real.arctan_le_self (div_pos hc hT).le)
    Real.pi_pos.le).trans (div_le_self (div_pos hc hT).le (by linarith [Real.two_le_pi]))
theorem norm_scalarPerron_sub_halfStep_le_two {y c T : ℝ}
    (hy : 0 < y) (hy1 : y ≠ 1) (hc : 0 < c) (hT : 0 < T) :
    ‖scalarPerron c T y - halfStep y‖ ≤ 2 * y ^ c / (T * |Real.log y|) := by
  have hn : 0 ≤ y ^ c / (T * |Real.log y|) :=
    div_nonneg (Real.rpow_nonneg hy.le c) (mul_nonneg hT.le (abs_nonneg _))
  calc
    _ ≤ y ^ c / (π * T * |Real.log y|) := norm_scalarPerron_sub_halfStep_le hy hy1 hc hT
    _ = (y ^ c / (T * |Real.log y|)) / π := by ring
    _ ≤ y ^ c / (T * |Real.log y|) := div_le_self hn (by linarith [Real.two_le_pi])
    _ ≤ 2 * (y ^ c / (T * |Real.log y|)) := by linarith
    _ = _ := by ring
end GoldbachGRHPerronScalar
end
section
namespace GoldbachGRH
open scoped Classical
variable {d : ℕ} [NeZero d]
theorem upstream_entireL_eq_poleRemovedL (χ : DirichletCharacter ℂ d) :
    New.entireL χ = GoldbachGRHZeroFamily.poleRemovedL χ := by
  classical
  rfl
theorem LSeriesHasSum_vonMangoldt_character (χ : DirichletCharacter ℂ d)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) s
      ((if χ = 1 then (1 : ℂ) else 0) / (s - 1) -
        logDeriv (GoldbachGRHZeroFamily.poleRemovedL χ) s) := by
  classical
  have h := New.LSeriesHasSum_mul_vonMangoldt χ hs
  rw [upstream_entireL_eq_poleRemovedL] at h
  by_cases hp : χ = 1
  · simpa only [ite_eq_left hp, mul_comm] using h
  · simpa only [ite_eq_right hp, mul_comm] using h
end GoldbachGRH
end
section
namespace GoldbachGRHRectKernel
open Complex Metric Set Finset MeromorphicOn
open TernaryGoldbach.Explicit GoldbachGRHZeroFamily
open scoped Real Interval Topology
noncomputable def perronKernel (x : ℝ) (s : ℂ) : ℂ := (x : ℂ) ^ s / s
noncomputable def leftCorner (T : ℝ) : ℂ := (1 / 4 : ℂ) - (T : ℂ) * I
noncomputable def rightCorner (c T : ℝ) : ℂ := (c : ℂ) + (T : ℂ) * I
lemma perronKernel_differentiableOn {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (perronKernel x) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  exact ((differentiableAt_id.const_cpow (Or.inl hx0)).div differentiableAt_id hs0).differentiableWithinAt
lemma perronKernel_apply_one (x : ℝ) : perronKernel x 1 = (x : ℂ) := by
  simp [perronKernel]
lemma quarter_rectangle_mem {c T : ℝ} (hc : 1 < c) (hT : 0 ≤ T) {z : ℂ} :
    z ∈ [[(leftCorner T).re, (rightCorner c T).re]] ×ℂ
      [[(leftCorner T).im, (rightCorner c T).im]] ↔
    1 / 4 ≤ z.re ∧ z.re ≤ c ∧ -T ≤ z.im ∧ z.im ≤ T := by
  simp only [leftCorner, rightCorner, sub_re, add_re, sub_im, add_im,
    mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  norm_num
  rw [Set.uIcc_of_le (by linarith : (1 / 4 : ℝ) ≤ c),
    Set.uIcc_of_le (by linarith : -T ≤ T), mem_reProdIm]
  simp only [Set.mem_Icc]
  tauto
lemma quarter_rectangle_re_pos {c T : ℝ} (hc : 1 < c) (hT : 0 ≤ T) :
    [[(leftCorner T).re, (rightCorner c T).re]] ×ℂ
      [[(leftCorner T).im, (rightCorner c T).im]] ⊆ {s : ℂ | 0 < s.re} := by
  intro z hz
  have h := (quarter_rectangle_mem hc hT).mp hz
  change 0 < z.re
  linarith
theorem rectInt_principal_perron {c T x : ℝ} (hc : 1 < c)
    (hT : 0 < T) (hx : 0 < x) :
    rectInt (fun s => (1 / (s - 1)) * perronKernel x s)
      (leftCorner T) (rightCorner c T) = 2 * π * I * (x : ℂ) := by
  have h := rectInt_mul_inv_sub
    (isOpen_lt continuous_const Complex.continuous_re)
    (quarter_rectangle_re_pos hc hT.le) (perronKernel_differentiableOn hx)
    (ρ := (1 : ℂ))
    (by norm_num [leftCorner])
    (by simp [rightCorner]; exact hc)
    (by simp [leftCorner]; exact hT)
    (by simp [rightCorner]; exact hT)
  rw [perronKernel_apply_one] at h
  convert h using 1
  congr 1
  funext s
  simp [one_div, mul_comm]
variable {d : ℕ} [NeZero d]
lemma poleRemovedL_one_ne_zero (χ : DirichletCharacter ℂ d) : poleRemovedL χ 1 ≠ 0 := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    simpa only [poleRemovedL, ite_true] using
      DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero d
  · simp only [poleRemovedL, ite_eq_right hχ]
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num)
lemma poleRemoved_zero_in_strip (χ : DirichletCharacter ℂ d) {z : ℂ}
    (hz : 0 < z.re) (hfzero : poleRemovedL χ z = 0) :
    0 < z.re ∧ z.re < 1 ∧ DirichletCharacter.LFunction χ z = 0 := by
  have hz1 : z ≠ 1 := by intro h; subst z; exact poleRemovedL_one_ne_zero χ hfzero
  have hL := (poleRemovedL_eq_zero_iff χ hz1).mp hfzero
  refine ⟨hz, ?_, hL⟩
  by_contra hn
  exact (χ.LFunction_ne_zero_of_one_le_re (Or.inr hz1) (le_of_not_gt hn)) hL
theorem quarter_rect_residue
    (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    (χ : DirichletCharacter ℂ d) {c T x : ℝ} (hc : 1 < c) (_hc3 : c ≤ 3)
    (hT : 0 < T) (hx : 0 < x)
    (hbd : NoZerosOnSides (poleRemovedL χ) (leftCorner T) (rightCorner c T)) :
    rectInt (fun s => logDeriv (poleRemovedL χ) s * perronKernel x s)
      (leftCorner T) (rightCorner c T) =
        2 * π * I * ∑ i : ZeroOccurrence χ T,
          (x : ℂ) ^ (zeroValue i) / zeroValue i := by
  classical
  let F := poleRemovedL χ
  let S := (Finset.univ : Finset (truncatedZeros χ T)).map (Function.Embedding.subtype _)
  have memS (z : ℂ) : z ∈ S ↔ z ∈ truncatedZeros χ T := by simp [S]
  have hR : Goldbach.regularizedL χ = F := by
    by_cases he : χ = 1 <;> simp [F,Goldbach.regularizedL,poleRemovedL,he]
  have hzF {z : ℂ} (hz : z ∈ truncatedZeros χ T) : F z = 0 := by
    have hn : z ≠ 1 := by intro he; have h := hz.2.1; norm_num [he] at h
    exact (poleRemovedL_eq_zero_iff χ hn).mpr hz.2.2.2
  have hzeros : ∀ z ∈ Icc (1/4 : ℝ) c ×ℂ Icc (-T) T, F z = 0 ↔ z ∈ S := by
    intro z hz
    rw [memS]
    obtain ⟨hr,hi⟩ := mem_reProdIm.mp hz
    refine ⟨fun h => ?_, hzF⟩
    obtain ⟨hp,hl,hz'⟩ := poleRemoved_zero_in_strip χ (by linarith [hr.1]) h
    exact ⟨hp,hl,abs_le.mpr hi,hz'⟩
  have hinterior : ∀ z ∈ S, 1/4 < z.re ∧ z.re < c ∧ -T < z.im ∧ z.im < T := by
    intro z hz
    have ha := (memS z).mp hz
    have hre := hGRH d χ z ha.1 ha.2.1 ha.2.2.2
    have him := abs_le.mp ha.2.2.1
    have hr : z.re ∈ [[(leftCorner T).re, (rightCorner c T).re]] := by
      norm_num [leftCorner,rightCorner,Set.uIcc_of_le (show (1/4 : ℝ) ≤ c by linarith)]
      constructor <;> linarith
    refine ⟨by linarith,by linarith,lt_of_le_of_ne him.1 ?_,lt_of_le_of_ne him.2 ?_⟩
    · intro he
      apply hbd.1 z.re hr
      rw [show (z.re : ℂ) + (leftCorner T).im * I = z by apply Complex.ext <;> simp [leftCorner,← he] ]
      exact hzF ha
    · intro he
      apply hbd.2.1 z.re hr
      rw [show (z.re : ℂ) + (rightCorner c T).im * I = z by apply Complex.ext <;> simp [rightCorner,he] ]
      exact hzF ha
  have hK := (perronKernel_differentiableOn hx).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have h := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul F (fun z => -perronKernel x z) S 0
    (by norm_num : (1/4 : ℝ) < 1) hc (neg_lt_zero.mpr hT) hT
    (fun z _ => (differentiable_poleRemovedL χ).analyticAt z)
    (fun z hz => (hK z (by change 0 < z.re; linarith [(mem_reProdIm.mp hz).1.1])).neg)
    hzeros hinterior (fun z _ => hR ▸ Goldbach.regularizedL_analyticOrder_ne_top χ z)
    (poleRemovedL_one_ne_zero χ)
  simp at h
  have side (f : ℂ → ℂ) : rectInt f (leftCorner T) (rightCorner c T) =
      Goldbach.rectBoundaryIntegral f (1/4) c (-T) T := by
    simp [rectInt, Goldbach.rectBoundaryIntegral,leftCorner,rightCorner,smul_eq_mul]
  rw [side,one_div (4 : ℝ),h]
  apply congrArg (fun a : ℂ => 2 * π * I * a)
  change (∑ p ∈ S, (analyticOrderNatAt F p : ℂ) * perronKernel x p) =
    ∑ i : (Σ z : truncatedZeros χ T, Fin (analyticOrderNatAt (DirichletCharacter.LFunction χ) z)),
      perronKernel x i.1
  rw [Finset.sum_map,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  have hn : (z:ℂ) ≠ 1 := by intro he; have hlt := z.2.2.1; norm_num [he] at hlt
  simp only [Function.Embedding.subtype_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change (analyticOrderNatAt (poleRemovedL χ) z : ℂ) * _ = _
  rw [show analyticOrderNatAt (poleRemovedL χ) z = analyticOrderNatAt (DirichletCharacter.LFunction χ) z by
    unfold analyticOrderNatAt; rw [poleRemovedL_order_eq χ hn] ]

theorem quarter_noZerosOnSides_of_separation
    (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    {u T c : ℝ} (hu : 2 ≤ u) (huT : u ≤ T) (hc : 1 < c)
    (hsep : ∀ z : ℂ, 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 →
      (1 / (40 * primitiveZeroCountConstant + 2)) / Real.log ((d : ℝ) * u) ≤
        |T - abs z.im|) :
    NoZerosOnSides (poleRemovedL χ) (leftCorner T) (rightCorner c T) := by
  have hT : 0 < T := by linarith
  have hbot (σ : ℝ) : poleRemovedL χ ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) ≠ 0 :=
    poleRemovedL_ne_zero_at_separated_height χ hprim hu
      (by simpa only [abs_neg, abs_of_pos hT] using huT)
      (by simpa only [abs_neg, abs_of_pos hT] using hsep)
  have htop (σ : ℝ) : poleRemovedL χ ((σ : ℂ) + (T : ℂ) * I) ≠ 0 :=
    poleRemovedL_ne_zero_at_separated_height χ hprim hu
      (by simpa only [abs_of_pos hT] using huT)
      (by simpa only [abs_of_pos hT] using hsep)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ _
    simpa [leftCorner] using hbot σ
  · intro σ _
    simpa [rightCorner] using htop σ
  · intro y _
    apply poleRemovedL_ne_zero_of_one_le_re χ
    simpa [rightCorner] using hc.le
  · intro y _
    simpa [leftCorner] using poleRemovedL_quarter_ne_zero_of_grh hGRH χ y
end GoldbachGRHRectKernel
end
section
namespace GoldbachGRHPerronSeries
open Complex Set MeasureTheory intervalIntegral
open GoldbachGRHRectKernel GoldbachGRHPerronScalar GoldbachGRHZeroFamily
open scoped Real Interval Classical
noncomputable def verticalPoint (c t : ℝ) : ℂ := (c : ℂ) + (t : ℂ) * I
lemma verticalPoint_re (c t : ℝ) : (verticalPoint c t).re = c := by
  simp [verticalPoint]
lemma verticalPoint_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : verticalPoint c t ≠ 0 := by
  intro h
  have h0 := congrArg Complex.re h
  simp only [verticalPoint_re, zero_re] at h0
  linarith
theorem continuous_perronKernel_vertical {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Continuous (fun t : ℝ => perronKernel x (verticalPoint c t)) := by
  have hv : Continuous (verticalPoint c) := by unfold verticalPoint; fun_prop
  exact (hv.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).div hv
    (verticalPoint_ne_zero hc)
theorem norm_perronKernel_vertical_le {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (t : ℝ) :
    ‖perronKernel x (verticalPoint c t)‖ ≤ x ^ c / c := by
  have hn : c ≤ ‖verticalPoint c t‖ := by
    simpa only [verticalPoint_re] using Complex.re_le_norm (verticalPoint c t)
  rw [perronKernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, verticalPoint_re]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le c) hc hn
theorem norm_LSeries_term_vertical (f : ℕ → ℂ) (c t : ℝ) (n : ℕ) :
    ‖LSeries.term f (verticalPoint c t) n‖ = ‖LSeries.term f (c : ℂ) n‖ := by
  simp only [LSeries.norm_term_eq, verticalPoint_re, ofReal_re]
theorem continuous_LSeries_term_vertical (f : ℕ → ℂ) (c : ℝ) (n : ℕ) :
    Continuous (fun t : ℝ => LSeries.term f (verticalPoint c t) n) := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    have hv : Continuous (verticalPoint c) := by unfold verticalPoint; fun_prop
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    exact continuous_const.div (hv.const_cpow (Or.inl hn0))
      (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))
theorem hasSum_integral_LSeries_kernel {f : ℕ → ℂ} {g : ℂ → ℂ}
    {x c T : ℝ} (hx : 0 < x) (hc : 0 < c) (hT : 0 ≤ T)
    (hf : LSeriesSummable f (c : ℂ))
    (hvalue : ∀ t : ℝ, LSeriesHasSum f (verticalPoint c t) (g (verticalPoint c t))) :
    HasSum (fun n : ℕ => ∫ t : ℝ in (-T)..T,
      LSeries.term f (verticalPoint c t) n * perronKernel x (verticalPoint c t))
      (∫ t : ℝ in (-T)..T, g (verticalPoint c t) * perronKernel x (verticalPoint c t)) := by
  have hle : -T ≤ T := by linarith
  simp only [intervalIntegral.integral_of_le hle]
  apply MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun n (_ : ℝ) => ‖LSeries.term f (c : ℂ) n‖ * (x ^ c / c))
  · intro n
    exact ((continuous_LSeries_term_vertical f c n).mul
      (continuous_perronKernel_vertical hx hc)).aestronglyMeasurable
  · intro n
    exact Filter.Eventually.of_forall fun t => by
      rw [norm_mul, norm_LSeries_term_vertical]
      exact mul_le_mul_of_nonneg_left (norm_perronKernel_vertical_le hx hc t) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun _ => hf.norm.mul_right (x ^ c / c)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun t => (hvalue t).mul_right (perronKernel x (verticalPoint c t))
theorem LSeries_term_mul_kernel {f : ℕ → ℂ} (hf0 : f 0 = 0)
    {x : ℝ} (hx : 0 < x) (s : ℂ) (n : ℕ) :
    LSeries.term f s n * perronKernel x s =
      f n * (((x / n : ℝ) : ℂ) ^ s / s) := by
  by_cases hn : n = 0
  · subst n
    simp [hf0]
  · rw [LSeries.term_of_ne_zero hn, perronKernel, Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n)]
    push_cast
    ring
theorem hasSum_scalarPerron_of_LSeries {f : ℕ → ℂ} {g : ℂ → ℂ}
    {x c T : ℝ} (hx : 0 < x) (hc : 0 < c) (hT : 0 ≤ T)
    (hf0 : f 0 = 0) (hf : LSeriesSummable f (c : ℂ))
    (hvalue : ∀ t : ℝ, LSeriesHasSum f (verticalPoint c t) (g (verticalPoint c t))) :
    HasSum (fun n : ℕ => f n * scalarPerron c T (x / n))
      ((2 * (π : ℂ))⁻¹ * ∫ t : ℝ in (-T)..T,
        g (verticalPoint c t) * perronKernel x (verticalPoint c t)) := by
  have h := (hasSum_integral_LSeries_kernel hx hc hT hf hvalue).mul_left (2 * (π : ℂ))⁻¹
  convert h using 1
  funext n
  simp only [LSeries_term_mul_kernel hf0 hx, scalarPerron, verticalPoint,
    intervalIntegral.integral_const_mul]
  ring
variable {d : ℕ} [NeZero d]
theorem LSeriesHasSum_neg_logDeriv (χ : DirichletCharacter ℂ d)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) s
      (-logDeriv (DirichletCharacter.LFunction χ) s) := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have hL := χ.LFunction_ne_zero_of_one_le_re (Or.inr hs1) hs.le
  have h := GoldbachGRH.LSeriesHasSum_vonMangoldt_character χ hs
  rw [logDeriv_poleRemovedL_eq χ hs1 hL] at h
  convert h using 1
  split_ifs <;> simp only [one_div, zero_div] <;> ring
theorem hasSum_perronIntegral (u : ℕ) (χ : DirichletCharacter ℂ d)
    (hu : 2 ≤ u) {T : ℝ} (hT : 0 ≤ T) :
    HasSum (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n *
      scalarPerron (GoldbachGRHContour.perronAbscissa u) T ((u : ℝ) / n))
      (GoldbachGRH.perronIntegral u χ T) := by
  have hx : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hc := (GoldbachGRHContour.perronAbscissa_bounds (u := (u : ℝ))
    (by exact_mod_cast hu)).1
  have hval : ∀ t : ℝ,
      LSeriesHasSum (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n)
        (verticalPoint (GoldbachGRHContour.perronAbscissa u) t)
        (-logDeriv (DirichletCharacter.LFunction χ)
          (verticalPoint (GoldbachGRHContour.perronAbscissa u) t)) :=
    fun t => LSeriesHasSum_neg_logDeriv χ (by simpa only [verticalPoint_re] using hc)
  have hf : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n)
      (GoldbachGRHContour.perronAbscissa u : ℂ) :=
    (LSeriesHasSum_neg_logDeriv χ (by simpa only [ofReal_re] using hc)).LSeriesSummable
  have h := hasSum_scalarPerron_of_LSeries
    (g := fun s => -logDeriv (DirichletCharacter.LFunction χ) s) hx (by linarith) hT
    (by simp) hf hval
  convert h using 1
  simp only [GoldbachGRH.perronIntegral, perronKernel, verticalPoint]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  push_cast
  ring
end GoldbachGRHPerronSeries
end
section
namespace GoldbachGRHPerronNear
open Finset
theorem abs_sub_div_le_abs_log_ratio {u n : ℝ}
    (hu : 0 < u) (hn : 0 < n) (hnu : n ≤ 2 * u) :
    |u - n| / (2 * u) ≤ |Real.log (u / n)| := by
  by_cases h : n ≤ u
  · have hratio : 1 ≤ u / n := (le_div_iff₀ hn).mpr (by simpa using h)
    have hl := Real.one_sub_inv_le_log_of_pos (x := u / n) (div_pos hu hn)
    rw [inv_div] at hl
    rw [abs_of_nonneg (by linarith : 0 ≤ u - n),
      abs_of_nonneg (Real.log_nonneg hratio)]
    calc
      (u - n) / (2 * u) ≤ (u - n) / u :=
        div_le_div_of_nonneg_left (by linarith) hu (by linarith)
      _ = 1 - n / u := by field_simp
      _ ≤ _ := hl
  · have h' : u < n := lt_of_not_ge h
    have hratio : 1 ≤ n / u := (le_div_iff₀ hu).mpr (by linarith)
    have hl := Real.one_sub_inv_le_log_of_pos (x := n / u) (div_pos hn hu)
    rw [inv_div] at hl
    have heq : Real.log (u / n) = -Real.log (n / u) := by
      rw [show u / n = (n / u)⁻¹ by rw [inv_div], Real.log_inv]
    rw [abs_of_nonpos (by linarith : u - n ≤ 0), heq, abs_neg,
      abs_of_nonneg (Real.log_nonneg hratio)]
    calc
      -(u - n) / (2 * u) ≤ (n - u) / n := by
        rw [neg_sub]
        exact div_le_div_of_nonneg_left (by linarith) hn hnu
      _ = 1 - u / n := by field_simp
      _ ≤ _ := hl
theorem sum_range_inverse_distance (u : ℕ) :
    ∑ n ∈ range (2 * u + 1), (|((n : ℝ) - (u : ℝ))|)⁻¹ = 2 * (harmonic u : ℝ) := by
  have hlo : ∑ n ∈ range (u + 1), (|((n : ℝ) - (u : ℝ))|)⁻¹ =
      (harmonic u : ℝ) := by
    calc
      _ = ∑ n ∈ range (u + 1), (|(((u + 1 - 1 - n : ℕ) : ℝ) - (u : ℝ))|)⁻¹ :=
        (sum_range_reflect (fun n : ℕ ↦ (|((n : ℝ) - (u : ℝ))|)⁻¹) (u + 1)).symm
      _ = ∑ n ∈ range (u + 1), (n : ℝ)⁻¹ := by
        apply sum_congr rfl
        intro n hn
        have hnu : n ≤ u := by have := mem_range.mp hn; omega
        simp only [Nat.add_sub_cancel, Nat.cast_sub hnu]
        rw [show (u : ℝ) - n - u = -(n : ℝ) by ring,
          abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
      _ = _ := by
        rw [sum_range_succ']
        simp [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hhi : ∑ n ∈ range u, (|((((u + 1) + n : ℕ) : ℝ) - (u : ℝ))|)⁻¹ =
      (harmonic u : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply sum_congr rfl
    intro n _
    push_cast
    rw [show ((u : ℝ) + 1) + (n : ℝ) - u = (n : ℝ) + 1 by ring,
      abs_of_nonneg (by positivity)]
  rw [show 2 * u + 1 = (u + 1) + u by omega, sum_range_add, hlo, hhi]
  ring
theorem sum_inverse_distance_subset_le {u : ℕ} (hu : 2 ≤ u) (S : Finset ℕ)
    (hS : S ⊆ range (2 * u + 1)) :
    ∑ n ∈ S, (|((n : ℝ) - (u : ℝ))|)⁻¹ ≤ 6 * Real.log (u : ℝ) := by
  have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hlog : 1 / 2 ≤ Real.log (u : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 2) huR
    norm_num at h
    linarith
  calc
    _ ≤ ∑ n ∈ range (2 * u + 1), (|((n : ℝ) - (u : ℝ))|)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ ↦ by positivity)
    _ = 2 * (harmonic u : ℝ) := sum_range_inverse_distance u
    _ ≤ 2 * (1 + Real.log (u : ℝ)) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log u) (by norm_num)
    _ ≤ _ := by linarith
end GoldbachGRHPerronNear
end
section
namespace GoldbachGRHPerronErrorCosts
open GoldbachGRHContour GoldbachGRHPerronScalar GoldbachGRHPerronNear Finset
noncomputable def coefficient {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * χ n
noncomputable def errorTerm (u : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d)
    (T : ℝ) (n : ℕ) : ℂ :=
  coefficient χ n * (scalarPerron (perronAbscissa u) T ((u : ℝ) / n) -
    halfStep ((u : ℝ) / n))
theorem norm_coefficient_le {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) :
    ‖coefficient χ n‖ ≤ ArithmeticFunction.vonMangoldt n := by
  rw [coefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
theorem norm_coefficient_le_log {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) :
    ‖coefficient χ n‖ ≤ Real.log (n : ℝ) :=
  (norm_coefficient_le χ n).trans ArithmeticFunction.vonMangoldt_le_log
theorem errorTerm_zero (u : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) (T : ℝ) :
    errorTerm u χ T 0 = 0 := by
  simp [errorTerm, coefficient]
theorem scalar_bound_relaxed {y c T : ℝ}
    (hy : 0 < y) (hy1 : y ≠ 1) (hc : 0 < c) (hT : 0 < T) :
    ‖scalarPerron c T y - halfStep y‖ ≤ 2 * y ^ c / (T * |Real.log y|) :=
  norm_scalarPerron_sub_halfStep_le_two hy hy1 hc hT
theorem near_rpow_le_eight {u n : ℝ}
    (hu : 2 ≤ u) (hn : 0 < n) (hlo : u ≤ 2 * n) :
    (u / n) ^ perronAbscissa u ≤ 8 := by
  have hc := perronAbscissa_bounds hu
  have hratio : u / n ≤ 2 := (div_le_iff₀ hn).mpr hlo
  calc
    _ ≤ (2 : ℝ) ^ perronAbscissa u :=
      Real.rpow_le_rpow (by positivity) hratio (by linarith)
    _ ≤ (2 : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hc.2
    _ = 8 := by norm_num
theorem near_log_le {u n : ℝ} (hu : 2 ≤ u) (hn : 0 < n) (hhi : n ≤ 2 * u) :
    Real.log n ≤ 2 * Real.log u := by
  have hl := Real.log_le_log hn hhi
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : u ≠ 0)] at hl
  have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hu
  linarith
theorem norm_errorTerm_near_le (u n : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d)
    {T : ℝ} (hu : 2 ≤ u) (hn : 0 < n) (hlo : u ≤ 2 * n)
    (hhi : n ≤ 2 * u) (hne : n ≠ u) (hT : 0 < T) :
    ‖errorTerm u χ T n‖ ≤ 64 * ((u : ℝ) / T) * Real.log (u : ℝ) *
      (|(n : ℝ) - (u : ℝ)|)⁻¹ := by
  have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hhiR : (n : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hhi
  have hloR : (u : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hlo
  have hu0 : (0 : ℝ) < u := by linarith
  have hratio0 : 0 < (u : ℝ) / n := div_pos hu0 hnR
  have hratio1 : (u : ℝ) / n ≠ 1 := by
    intro h
    have he : (u : ℝ) = n := (div_eq_one_iff_eq hnR.ne').mp h
    exact hne (by exact_mod_cast he.symm)
  have hd : 0 < |(n : ℝ) - (u : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  have hlower : |(n : ℝ) - (u : ℝ)| / (2 * (u : ℝ)) ≤
      |Real.log ((u : ℝ) / n)| := by
    simpa only [abs_sub_comm] using abs_sub_div_le_abs_log_ratio hu0 hnR hhiR
  have hlpos : 0 < |Real.log ((u : ℝ) / n)| :=
    lt_of_lt_of_le (div_pos hd (by positivity)) hlower
  have hls := (div_le_iff₀ (show (0 : ℝ) < 2 * u by positivity)).mp hlower
  have hs : ‖scalarPerron (perronAbscissa u) T ((u : ℝ) / n) - halfStep ((u : ℝ) / n)‖ ≤
      32 * (u : ℝ) / (T * |(n : ℝ) - (u : ℝ)|) := by
    calc
      _ ≤ 2 * ((u : ℝ) / n) ^ perronAbscissa u /
          (T * |Real.log ((u : ℝ) / n)|) :=
        scalar_bound_relaxed hratio0 hratio1 (by linarith [(perronAbscissa_bounds huR).1]) hT
      _ ≤ 16 / (T * |Real.log ((u : ℝ) / n)|) :=
        div_le_div_of_nonneg_right (by nlinarith [near_rpow_le_eight huR hnR hloR]) (by positivity)
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have h := mul_le_mul_of_nonneg_left hls (show 0 ≤ 16 * T by positivity)
        nlinarith only [h]
  have hc : ‖coefficient χ n‖ ≤ 2 * Real.log (u : ℝ) :=
    (norm_coefficient_le_log χ n).trans (near_log_le huR hnR hhiR)
  have hlog0 : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by linarith)
  rw [errorTerm, norm_mul]
  calc
    _ ≤ (2 * Real.log (u : ℝ)) * (32 * (u : ℝ) / (T * |(n : ℝ) - (u : ℝ)|)) :=
      mul_le_mul hc hs (norm_nonneg _) (by positivity)
    _ = _ := by ring
def nearIndices (u : ℕ) : Finset ℕ :=
  (range (2 * u + 1)).filter fun n ↦ 0 < n ∧ u ≤ 2 * n ∧ n ≠ u
theorem sum_norm_errorTerm_near_le (u : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d)
    {T : ℝ} (hu : 2 ≤ u) (hTu : (u : ℝ) ≤ T) :
    ∑ n ∈ nearIndices u, ‖errorTerm u χ T n‖ ≤ 384 * (Real.log (u : ℝ)) ^ 2 := by
  have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hT : 0 < T := by linarith
  have hlog0 : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by linarith)
  have hfactor : 0 ≤ 64 * ((u : ℝ) / T) * Real.log (u : ℝ) := by positivity
  have hdistance := sum_inverse_distance_subset_le hu (nearIndices u) (filter_subset ..)
  have hratio : (u : ℝ) / T ≤ 1 := (div_le_one hT).mpr hTu
  calc
    _ ≤ ∑ n ∈ nearIndices u, 64 * ((u : ℝ) / T) * Real.log (u : ℝ) *
        (|(n : ℝ) - (u : ℝ)|)⁻¹ := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hrange, hn, hlo, hne⟩ := mem_filter.mp hn
      exact norm_errorTerm_near_le u n χ hu hn hlo (by have := mem_range.mp hrange; omega) hne hT
    _ = (64 * ((u : ℝ) / T) * Real.log (u : ℝ)) *
        ∑ n ∈ nearIndices u, (|(n : ℝ) - (u : ℝ)|)⁻¹ := by rw [mul_sum]
    _ ≤ (64 * ((u : ℝ) / T) * Real.log (u : ℝ)) * (6 * Real.log (u : ℝ)) :=
      mul_le_mul_of_nonneg_left hdistance hfactor
    _ = 384 * ((u : ℝ) / T) * (Real.log (u : ℝ)) ^ 2 := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hratio
        (show 0 ≤ 384 * (Real.log (u : ℝ)) ^ 2 by positivity)
      nlinarith only [h]
theorem norm_errorTerm_endpoint_le (u : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d)
    {T : ℝ} (hu : 2 ≤ u) (hTu : (u : ℝ) ≤ T) :
    ‖errorTerm u χ T u‖ ≤ 3 * (Real.log (u : ℝ)) ^ 2 := by
  have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hu0 : (0 : ℝ) < u := by linarith
  have hT : 0 < T := by linarith
  have hc := perronAbscissa_bounds huR
  have hlog : 1 / 2 ≤ Real.log (u : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 2) huR
    norm_num at h
    linarith
  have hInv : 1 / T ≤ Real.log (u : ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (show 2 ≤ T by linarith)
    exact h.trans hlog
  have hs : ‖scalarPerron (perronAbscissa u) T 1 - halfStep 1‖ ≤ 3 / T := by
    have h := norm_scalarPerron_one_sub_half_le (by linarith : 0 < perronAbscissa u) hT
    simpa only [halfStep, lt_self_iff_false, ite_false, ite_true] using
      h.trans (div_le_div_of_nonneg_right hc.2 hT.le)
  rw [errorTerm, div_self hu0.ne', norm_mul]
  calc
    _ ≤ Real.log (u : ℝ) * (3 / T) :=
      mul_le_mul (norm_coefficient_le_log χ u) hs (norm_nonneg _) (by linarith)
    _ = 3 * Real.log (u : ℝ) * (1 / T) := by ring
    _ ≤ 3 * Real.log (u : ℝ) * Real.log (u : ℝ) :=
      mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by ring
theorem far_log_gap (u n : ℕ) (hu : 2 ≤ u) (hn : 0 < n)
    (hfar : 2 * n < u ∨ 2 * u < n) :
    (1 / 2 : ℝ) ≤ |Real.log ((u : ℝ) / n)| := by
  have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hu0 : (0 : ℝ) < u := by linarith
  have hl2 : 1 / 2 ≤ Real.log (2 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  rcases hfar with h | h
  · have hR : 2 * (n : ℝ) < u := by exact_mod_cast h
    have hy : 2 ≤ (u : ℝ) / n := (le_div_iff₀ hnR).mpr hR.le
    exact (hl2.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy)).trans (le_abs_self _)
  · have hR : 2 * (u : ℝ) < n := by exact_mod_cast h
    have hy : 2 ≤ (n : ℝ) / u := (le_div_iff₀ hu0).mpr hR.le
    have heq : Real.log ((u : ℝ) / n) = -Real.log ((n : ℝ) / u) := by
      rw [show (u : ℝ) / n = ((n : ℝ) / u)⁻¹ by rw [inv_div], Real.log_inv]
    rw [heq, abs_neg]
    exact (hl2.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy)).trans (le_abs_self _)
theorem norm_errorTerm_far_le (u n : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d)
    {T : ℝ} (hu : 2 ≤ u) (hn : 0 < n) (hfar : 2 * n < u ∨ 2 * u < n) (hT : 0 < T) :
    ‖errorTerm u χ T n‖ ≤ (4 * (u : ℝ) ^ perronAbscissa u / T) *
      (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ perronAbscissa u) := by
  have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hu0 : (0 : ℝ) < u := by linarith
  have hl := far_log_gap u n hu hn hfar
  have hy : (u : ℝ) / n ≠ 1 := by
    intro h
    have he : (u : ℝ) = n := (div_eq_one_iff_eq hnR.ne').mp h
    have h' : u = n := by exact_mod_cast he
    rcases hfar with hfar | hfar <;> omega
  have hs : ‖scalarPerron (perronAbscissa u) T ((u : ℝ) / n) - halfStep ((u : ℝ) / n)‖ ≤
      4 * ((u : ℝ) / n) ^ perronAbscissa u / T := by
    calc
      _ ≤ 2 * ((u : ℝ) / n) ^ perronAbscissa u /
          (T * |Real.log ((u : ℝ) / n)|) :=
        scalar_bound_relaxed (div_pos hu0 hnR) hy
          (by linarith [(perronAbscissa_bounds huR).1]) hT
      _ = (2 * ((u : ℝ) / n) ^ perronAbscissa u / T) / |Real.log ((u : ℝ) / n)| := by ring
      _ ≤ (2 * ((u : ℝ) / n) ^ perronAbscissa u / T) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hl
      _ = _ := by ring
  rw [errorTerm, norm_mul]
  calc
    _ ≤ ArithmeticFunction.vonMangoldt n *
        (4 * ((u : ℝ) / n) ^ perronAbscissa u / T) :=
      mul_le_mul (norm_coefficient_le χ n) hs (norm_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by
      rw [Real.div_rpow hu0.le hnR.le]
      ring
end GoldbachGRHPerronErrorCosts
end
section
namespace GoldbachGRHPerronHalfStep
open Finset GoldbachGRH GoldbachGRHPerronScalar GoldbachGRHPerronSeries
open GoldbachGRHPerronErrorCosts
open scoped Classical
theorem halfStep_nat_ratio (u n : ℕ) (hn : 0 < n) :
    halfStep ((u : ℝ) / n) = if n < u then 1 else if n = u then 1 / 2 else 0 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : 1 < (u : ℝ) / n ↔ n < u := by
    rw [lt_div_iff₀ hnR, one_mul]
    exact_mod_cast (Iff.rfl : n < u ↔ n < u)
  have heq : (u : ℝ) / n = 1 ↔ n = u := by
    rw [div_eq_one_iff_eq hnR.ne']
    constructor <;> intro h <;> exact_mod_cast h.symm
  simp only [halfStep, hlt, heq]
theorem coefficient_mul_halfStep (u : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) (n : ℕ) :
    coefficient χ n * halfStep ((u : ℝ) / n) =
      if n < u then coefficient χ n else if n = u then coefficient χ n / 2 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [coefficient]
  · rw [halfStep_nat_ratio u n (Nat.pos_of_ne_zero hn)]
    split_ifs <;> ring
theorem halfStep_coefficient_eq_zero_of_lt (u : ℕ) {d : ℕ}
    (χ : DirichletCharacter ℂ d) {n : ℕ} (hn : u < n) :
    coefficient χ n * halfStep ((u : ℝ) / n) = 0 := by
  rw [coefficient_mul_halfStep]
  simp only [not_lt_of_ge hn.le, ite_false, ne_of_gt hn]
theorem sum_halfStep_eq_psiCharHalf (u : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) :
    (∑ n ∈ range (u + 1), coefficient χ n * halfStep ((u : ℝ) / n)) = psiCharHalf u χ := by
  rw [sum_range_succ]
  have hsum : (∑ n ∈ range u, coefficient χ n * halfStep ((u : ℝ) / n)) =
      ∑ n ∈ range u, coefficient χ n := by
    apply sum_congr rfl
    intro n hn
    rw [coefficient_mul_halfStep, ite_eq_left (mem_range.mp hn)]
  rw [hsum, coefficient_mul_halfStep]
  simp only [lt_self_iff_false, ite_false, ite_true, psiCharHalf, coefficient]
theorem hasSum_halfStep (u : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) :
    HasSum (fun n : ℕ => coefficient χ n * halfStep ((u : ℝ) / n)) (psiCharHalf u χ) := by
  rw [← sum_halfStep_eq_psiCharHalf u χ]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  apply halfStep_coefficient_eq_zero_of_lt u χ
  have : ¬ n < u + 1 := by simpa only [mem_range] using hn
  omega
variable {d : ℕ} [NeZero d]
theorem hasSum_errorTerm (u : ℕ) (χ : DirichletCharacter ℂ d)
    (hu : 2 ≤ u) {T : ℝ} (hT : 0 ≤ T) :
    HasSum (errorTerm u χ T) (perronIntegral u χ T - psiCharHalf u χ) := by
  have h := (hasSum_perronIntegral u χ hu hT).sub (hasSum_halfStep u χ)
  convert h using 1
  funext n
  simp only [errorTerm, coefficient]
  ring
theorem tsum_errorTerm (u : ℕ) (χ : DirichletCharacter ℂ d)
    (hu : 2 ≤ u) {T : ℝ} (hT : 0 ≤ T) :
    (∑' n : ℕ, errorTerm u χ T n) = perronIntegral u χ T - psiCharHalf u χ :=
  (hasSum_errorTerm u χ hu hT).tsum_eq
theorem summable_norm_errorTerm (u : ℕ) (χ : DirichletCharacter ℂ d)
    (hu : 2 ≤ u) {T : ℝ} (hT : 0 ≤ T) :
    Summable (fun n : ℕ => ‖errorTerm u χ T n‖) :=
  (hasSum_errorTerm u χ hu hT).summable.norm
theorem norm_psiCharHalf_sub_perronIntegral_le (u : ℕ) (χ : DirichletCharacter ℂ d)
    (hu : 2 ≤ u) {T : ℝ} (hT : 0 ≤ T) :
    ‖psiCharHalf u χ - perronIntegral u χ T‖ ≤ ∑' n : ℕ, ‖errorTerm u χ T n‖ := by
  rw [norm_sub_rev, ← tsum_errorTerm u χ hu hT]
  exact norm_tsum_le_tsum_norm (summable_norm_errorTerm u χ hu hT)
end GoldbachGRHPerronHalfStep
end
section
open Set MeasureTheory Finset
open scoped ArithmeticFunction
namespace GoldbachGRHPerronDirichletBound
theorem tsum_nat_rpow_neg_le {p : ℝ} (hp : 1 < p) :
    (∑' n : ℕ, (n : ℝ) ^ (-p)) ≤ 1 + 1 / (p - 1) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hm : AntitoneOn (fun x : ℝ => x ^ (-p)) (Ici (1 : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) hxy (by linarith)
  have hi : IntegrableOn (fun x : ℝ => x ^ (-p)) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have ht := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-p)) 1
    (by simpa only [Nat.cast_one] using hm) (by simpa only [Nat.cast_one] using hi)
    (fun x hx => Real.rpow_nonneg (by
      have hx' : (1 : ℝ) < x := by simpa only [Nat.cast_one, Set.mem_Ioi] using hx
      linarith) (-p))
  simp only [Nat.cast_one] at ht
  have he : (∫ x : ℝ in Ioi (1 : ℝ), x ^ (-p)) = 1 / (p - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    rw [show -p + 1 = -(p - 1) by ring, neg_div_neg_eq]
  rw [he] at ht
  have hz : (0 : ℝ) ^ (-p) = 0 := Real.zero_rpow (by linarith)
  calc
    (∑' n : ℕ, (n : ℝ) ^ (-p)) =
        1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-p) := by
      rw [← hs.sum_add_tsum_nat_add 2]
      norm_num [sum_range_succ, hz]
    _ ≤ _ := add_le_add le_rfl (by simpa [Nat.add_assoc] using ht)
theorem delta_mul_log_le_rpow {x δ : ℝ} (hx : 0 < x) (_hδ : 0 < δ) :
    δ * Real.log x ≤ x ^ (δ / 2) := by
  have h := Real.add_one_le_exp ((δ / 2) * Real.log x - 1)
  have he : Real.exp ((δ / 2) * Real.log x - 1) =
      x ^ (δ / 2) / Real.exp 1 := by
    rw [Real.exp_sub, Real.rpow_def_of_pos hx]
    congr 2
    ring
  rw [he] at h
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hdiv : x ^ (δ / 2) / Real.exp 1 ≤ x ^ (δ / 2) / 2 :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (by norm_num) he2
  linarith
theorem log_le_rpow_div_delta {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ (δ / 2) / δ := by
  apply (le_div_iff₀ hδ).mpr
  simpa [mul_comm] using delta_mul_log_le_rpow hx hδ
theorem vonMangoldt_div_rpow_le {c : ℝ} (hc : 1 < c) (n : ℕ) :
    ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c ≤
      (1 / (c - 1)) * (n : ℝ) ^ (-(1 + (c - 1) / 2)) := by
  by_cases hn : n = 0
  · subst n
    simp
    positivity
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc
    ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c ≤
        ((n : ℝ) ^ ((c - 1) / 2) / (c - 1)) / (n : ℝ) ^ c :=
      div_le_div_of_nonneg_right
        (ArithmeticFunction.vonMangoldt_le_log.trans (log_le_rpow_div_delta hn0 (by linarith)))
        (Real.rpow_nonneg hn0.le _)
    _ = (1 / (c - 1)) * ((n : ℝ) ^ ((c - 1) / 2) / (n : ℝ) ^ c) := by ring
    _ = (1 / (c - 1)) * (n : ℝ) ^ (((c - 1) / 2) - c) := by
      rw [Real.rpow_sub hn0]
    _ = _ := by congr 2; ring
theorem summable_vonMangoldt_div_rpow {c : ℝ} (hc : 1 < c) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) := by
  have hs : Summable (fun n : ℕ => (1 / (c - 1)) *
      (n : ℝ) ^ (-(1 + (c - 1) / 2))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  apply hs.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) c))]
  exact vonMangoldt_div_rpow_le hc n
theorem tsum_vonMangoldt_div_rpow_le {c : ℝ} (hc : 1 < c) (hc3 : c ≤ 3) :
    (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ c) ≤ 4 / (c - 1) ^ 2 := by
  have hδ : 0 < c - 1 := by linarith
  have hs : Summable (fun n : ℕ => (1 / (c - 1)) *
      (n : ℝ) ^ (-(1 + (c - 1) / 2))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  calc
    _ ≤ ∑' n : ℕ, (1 / (c - 1)) * (n : ℝ) ^ (-(1 + (c - 1) / 2)) :=
      (summable_vonMangoldt_div_rpow hc).tsum_le_tsum (vonMangoldt_div_rpow_le hc) hs
    _ = (1 / (c - 1)) * ∑' n : ℕ, (n : ℝ) ^ (-(1 + (c - 1) / 2)) := by
      rw [tsum_mul_left]
    _ ≤ (1 / (c - 1)) * (1 + 1 / ((1 + (c - 1) / 2) - 1)) :=
      mul_le_mul_of_nonneg_left (tsum_nat_rpow_neg_le (by linarith)) (by positivity)
    _ = ((c - 1) + 2) / (c - 1) ^ 2 := by
      rw [show (1 + (c - 1) / 2) - 1 = (c - 1) / 2 by ring]
      field_simp [hδ.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
end GoldbachGRHPerronDirichletBound
end
section
open scoped Classical
namespace GoldbachGRH
open GoldbachGRHContour GoldbachGRHPerronErrorCosts GoldbachGRHPerronHalfStep
open GoldbachGRHPerronDirichletBound Finset
theorem perron_far_series_charge_le (u : ℕ) {T : ℝ}
    (hu : 2 ≤ u) (hTu : (u : ℝ) ≤ T) :
    (4 * (u : ℝ)^perronAbscissa u / T) *
      (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ)^perronAbscissa u) ≤
        48 * (Real.log (u : ℝ))^2 := by
  have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hu0 : (0 : ℝ) < u := by linarith
  have hT : 0 < T := by linarith
  have hc := perronAbscissa_bounds huR
  have hl : Real.log (u : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hweight : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ)^perronAbscissa u) ≤
      4 * (Real.log (u : ℝ))^2 := by
    have h := tsum_vonMangoldt_div_rpow_le hc.1 hc.2
    have heq : 4 / (perronAbscissa u - 1)^2 = 4 * (Real.log (u : ℝ))^2 := by
      dsimp [perronAbscissa]
      field_simp
      ring
    simpa only [heq] using h
  have hratio : (u : ℝ) / T ≤ 1 := (div_le_one hT).mpr hTu
  have he : Real.exp 1 * ((u : ℝ) / T) ≤ 3 := by
    calc
      _ ≤ Real.exp 1 * 1 := mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
      _ ≤ 3 := by simpa using Real.exp_one_lt_three.le
  calc
    _ ≤ (4 * (u : ℝ)^perronAbscissa u / T) * (4 * (Real.log (u : ℝ))^2) :=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = 16 * (Real.exp 1 * ((u : ℝ) / T)) * (Real.log (u : ℝ))^2 := by
      rw [rpow_perronAbscissa (by linarith)]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right he
        (show 0 ≤ 16 * (Real.log (u : ℝ))^2 by positivity)
      nlinarith only [h]
theorem tsum_norm_perron_error_le (u : ℕ) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) {T : ℝ} (hu : 2 ≤ u) (hTu : (u : ℝ) ≤ T) :
    (∑' n : ℕ, ‖errorTerm u χ T n‖) ≤ 435 * (Real.log (u : ℝ))^2 := by
  have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hT : 0 < T := by linarith
  have hc := perronAbscissa_bounds huR
  let w : ℕ → ℝ := fun n ↦ ArithmeticFunction.vonMangoldt n / (n : ℝ)^perronAbscissa u
  let F : ℝ := 4 * (u : ℝ)^perronAbscissa u / T
  let near : ℕ → ℝ := fun n ↦ if n ∈ nearIndices u then ‖errorTerm u χ T n‖ else 0
  let endpoint : ℕ → ℝ := fun n ↦ if n = u then ‖errorTerm u χ T u‖ else 0
  have hw : Summable w := summable_vonMangoldt_div_rpow hc.1
  have hw0 (n : ℕ) : 0 ≤ w n := by
    dsimp [w]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hN : HasSum near (∑ n ∈ nearIndices u, ‖errorTerm u χ T n‖) := by
    have h : HasSum near (∑ n ∈ nearIndices u, near n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn ↦ by simp only [near, ite_eq_right hn])
    simpa [near, Finset.inter_self] using h
  have hE : HasSum endpoint ‖errorTerm u χ T u‖ := hasSum_ite_eq u _
  have hW : HasSum (fun n ↦ F * w n) (F * ∑' n, w n) := hw.hasSum.mul_left F
  have hsum := (hN.add hE).add hW
  have hmajor (n : ℕ) : ‖errorTerm u χ T n‖ ≤ (near n + endpoint n) + F * w n := by
    by_cases hn0 : n = 0
    · subst n
      rw [errorTerm_zero, norm_zero]
      have hnN : 0 ≤ near 0 := by dsimp [near]; split_ifs <;> positivity
      have hnE : 0 ≤ endpoint 0 := by dsimp [endpoint]; split_ifs <;> positivity
      exact add_nonneg (add_nonneg hnN hnE) (mul_nonneg hF (hw0 0))
    by_cases hnN : n ∈ nearIndices u
    · have hnE : 0 ≤ endpoint n := by dsimp [endpoint]; split_ifs <;> positivity
      dsimp [near]
      rw [ite_eq_left hnN]
      nlinarith [mul_nonneg hF (hw0 n)]
    by_cases hnu : n = u
    · subst n
      dsimp [near, endpoint]
      rw [ite_eq_right hnN, ite_eq_left rfl]
      nlinarith [mul_nonneg hF (hw0 u)]
    have hfar : 2 * n < u ∨ 2 * u < n := by
      have hnot : ¬(n < 2 * u + 1 ∧ 0 < n ∧ u ≤ 2 * n ∧ n ≠ u) := by
        simpa only [nearIndices, mem_filter, mem_range] using hnN
      omega
    have hf := norm_errorTerm_far_le u n χ hu (Nat.pos_of_ne_zero hn0) hfar hT
    simpa only [near, endpoint, ite_eq_right hnN, ite_eq_right hnu, zero_add, F, w] using hf
  have htot : (∑' n : ℕ, ‖errorTerm u χ T n‖) ≤
      (∑ n ∈ nearIndices u, ‖errorTerm u χ T n‖) + ‖errorTerm u χ T u‖ +
        F * ∑' n, w n := by
    rw [← hsum.tsum_eq]
    exact (summable_norm_errorTerm u χ hu hT.le).tsum_le_tsum hmajor hsum.summable
  have hn := sum_norm_errorTerm_near_le u χ hu hTu
  have he := norm_errorTerm_endpoint_le u χ hu hTu
  have hf : F * (∑' n, w n) ≤ 48 * (Real.log (u : ℝ))^2 :=
    perron_far_series_charge_le u hu hTu
  nlinarith only [htot, hn, he, hf]
theorem norm_psiCharHalf_sub_perronIntegral_le_512 (u : ℕ) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) {T : ℝ} (hu : 2 ≤ u) (hTu : (u : ℝ) ≤ T) :
    ‖psiCharHalf u χ - perronIntegral u χ T‖ ≤ 512 * (Real.log (u : ℝ))^2 := by
  have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
  calc
    _ ≤ ∑' n : ℕ, ‖errorTerm u χ T n‖ :=
      GoldbachGRHPerronHalfStep.norm_psiCharHalf_sub_perronIntegral_le u χ hu (by linarith)
    _ ≤ 435 * (Real.log (u : ℝ))^2 := tsum_norm_perron_error_le u χ hu hTu
    _ ≤ _ := by nlinarith [sq_nonneg (Real.log (u : ℝ))]
end GoldbachGRH
end
section
namespace GoldbachGRHActualRectangle
open Complex Set MeasureTheory intervalIntegral
open TernaryGoldbach.Explicit GoldbachGRHZeroFamily GoldbachGRHRectKernel
open scoped Real Interval Classical
theorem rectIntegrable_logDeriv_mul {f h : ℂ → ℂ} {z w : ℂ}
    (hf : Differentiable ℂ f)
    (hh : ContinuousOn h ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (hbd : NoZerosOnSides f z w) :
    RectIntegrable (fun s => logDeriv f s * h s) z w := by
  have hd : Continuous (deriv f) :=
    continuous_iff_continuousAt.mpr fun s => (hf.analyticAt s).deriv.continuousAt
  have hside {a b : ℝ} {g : ℝ → ℂ} (hg : Continuous g)
      (hmap : MapsTo g [[a, b]] ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
      (hne : ∀ t ∈ [[a, b]], f (g t) ≠ 0) :
      IntervalIntegrable (fun t => logDeriv f (g t) * h (g t)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((hd.comp hg).continuousOn.div (hf.continuous.comp hg).continuousOn hne).mul
      (hh.comp hg.continuousOn hmap)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hside (by fun_prop) (hne := hbd.1)
    intro t ht
    simpa only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add] using
      And.intro ht (left_mem_uIcc : z.im ∈ [[z.im, w.im]])
  · apply hside (by fun_prop) (hne := hbd.2.1)
    intro t ht
    simpa only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add] using
      And.intro ht (right_mem_uIcc : w.im ∈ [[z.im, w.im]])
  · apply hside (by fun_prop) (hne := hbd.2.2.1)
    intro t ht
    simpa only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add] using
      And.intro (right_mem_uIcc : w.re ∈ [[z.re, w.re]]) ht
  · apply hside (by fun_prop) (hne := hbd.2.2.2)
    intro t ht
    simpa only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add] using
      And.intro (left_mem_uIcc : z.re ∈ [[z.re, w.re]]) ht
theorem rectInt_sub {f g : ℂ → ℂ} {z w : ℂ}
    (hf : RectIntegrable f z w) (hg : RectIntegrable g z w) :
    rectInt (fun s => f s - g s) z w = rectInt f z w - rectInt g z w := by
  have heq : (fun s => f s - g s) = (fun s => f s + (-1 : ℂ) * g s) := by
    funext s; ring
  rw [heq, rectInt_add' hf (hg.const_mul (-1)), rectInt_const_mul]
  ring
variable {d : ℕ} [NeZero d]
theorem neg_logDeriv_mul_eq (χ : DirichletCharacter ℂ d) {s : ℂ} {x : ℝ}
    (hs : s ≠ 1) (hF : poleRemovedL χ s ≠ 0) :
    -logDeriv (DirichletCharacter.LFunction χ) s * perronKernel x s =
      (if χ = 1 then (1 / (s - 1)) * perronKernel x s else 0) -
        logDeriv (poleRemovedL χ) s * perronKernel x s := by
  have hL : DirichletCharacter.LFunction χ s ≠ 0 := by
    intro hz
    exact hF ((poleRemovedL_eq_zero_iff χ hs).mpr hz)
  rw [logDeriv_poleRemovedL_eq χ hs hL]
  split_ifs <;> simp only [one_div, add_zero] <;> ring
theorem rectInt_neg_logDeriv_LFunction
    (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine) (χ : DirichletCharacter ℂ d)
    {c T x : ℝ} (hc : 1 < c) (hc3 : c ≤ 3) (hT : 0 < T) (hx : 0 < x)
    (hbd : NoZerosOnSides (poleRemovedL χ) (leftCorner T) (rightCorner c T)) :
    rectInt (fun s => -logDeriv (DirichletCharacter.LFunction χ) s * perronKernel x s)
      (leftCorner T) (rightCorner c T) = 2 * π * I *
        ((if χ = 1 then (x : ℂ) else 0) -
          ∑ i : ZeroOccurrence χ T, (x : ℂ) ^ zeroValue i / zeroValue i) := by
  have hk : ContinuousOn (perronKernel x)
      ([[(leftCorner T).re, (rightCorner c T).re]] ×ℂ
        [[(leftCorner T).im, (rightCorner c T).im]]) :=
    (perronKernel_differentiableOn hx).continuousOn.mono (quarter_rectangle_re_pos hc hT.le)
  have hFI : RectIntegrable (fun s => logDeriv (poleRemovedL χ) s * perronKernel x s)
      (leftCorner T) (rightCorner c T) :=
    rectIntegrable_logDeriv_mul (differentiable_poleRemovedL χ) hk hbd
  obtain ⟨h1, h2, h3, h4⟩ := mem_rect_boundary_ne
    (z := leftCorner T) (w := rightCorner c T) (ρ := (1 : ℂ))
    (by norm_num [leftCorner]) (by simpa [rightCorner] using hc)
    (by simpa [leftCorner] using hT) (by simpa [rightCorner] using hT)
  by_cases hχ : χ = 1
  · have hPI : RectIntegrable (fun s => (1 / (s - 1)) * perronKernel x s)
        (leftCorner T) (rightCorner c T) := by
      have h := rectIntegrable_mul_inv_sub hk (fun t _ => h1 t) (fun t _ => h2 t)
        (fun t _ => h3 t) (fun t _ => h4 t)
      simpa only [one_div, mul_comm] using h
    have heq : rectInt (fun s => -logDeriv (DirichletCharacter.LFunction χ) s * perronKernel x s)
        (leftCorner T) (rightCorner c T) =
      rectInt (fun s => (1 / (s - 1)) * perronKernel x s -
        logDeriv (poleRemovedL χ) s * perronKernel x s) (leftCorner T) (rightCorner c T) := by
      apply rectInt_congr'
      · intro t ht
        simpa only [hχ, ite_true] using neg_logDeriv_mul_eq χ (h1 t) (hbd.1 t ht)
      · intro t ht
        simpa only [hχ, ite_true] using neg_logDeriv_mul_eq χ (h2 t) (hbd.2.1 t ht)
      · intro t ht
        simpa only [hχ, ite_true] using neg_logDeriv_mul_eq χ (h3 t) (hbd.2.2.1 t ht)
      · intro t ht
        simpa only [hχ, ite_true] using neg_logDeriv_mul_eq χ (h4 t) (hbd.2.2.2 t ht)
    rw [heq, rectInt_sub hPI hFI, rectInt_principal_perron hc hT hx,
      quarter_rect_residue hGRH χ hc hc3 hT hx hbd, ite_eq_left hχ]
    ring
  · have hFL : poleRemovedL χ = DirichletCharacter.LFunction χ := by
      funext z
      simp only [poleRemovedL, ite_eq_right hχ]
    have heq : (fun s => -logDeriv (DirichletCharacter.LFunction χ) s * perronKernel x s) =
        (fun s => (-1 : ℂ) * (logDeriv (poleRemovedL χ) s * perronKernel x s)) := by
      rw [hFL]
      funext s
      ring
    rw [heq, rectInt_const_mul, quarter_rect_residue hGRH χ hc hc3 hT hx hbd, ite_eq_right hχ]
    ring
end GoldbachGRHActualRectangle
end
section
open scoped Interval
namespace GoldbachGRHContour
open GoldbachGRHZeroFamily Set
variable {d : ℕ} [NeZero d]
theorem allHeightLogDerivativeConstant_pos : 0 < allHeightLogDerivativeConstant := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC := primitiveZeroCountConstant_pos
  unfold allHeightLogDerivativeConstant
  positivity
theorem norm_logDeriv_LFunction_horizontal_le
    (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    {u T σ : ℝ} (hu : 2 ≤ u) (hTu : u ≤ |T|) (hT : |T| ≤ 2 * u)
    (hσlo : -(1 / 2 : ℝ) ≤ σ) (hσhi : σ ≤ 3)
    (hsep : ∀ z : ℂ, 0 < z.re → z.re < 1 → DirichletCharacter.LFunction χ z = 0 →
      (1 / (40 * primitiveZeroCountConstant + 2)) / Real.log ((d : ℝ) * u) ≤
        |abs T - abs z.im|) :
    ‖logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤
      (allHeightLogDerivativeConstant + 4) * (Real.log ((d : ℝ) * u)) ^ 2 := by
  let z : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I
  have hz1 : z ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    norm_num [z] at hi
    simp [hi] at hTu
    linarith
  have hf : poleRemovedL χ z ≠ 0 :=
    poleRemovedL_ne_zero_at_separated_height χ hprim hu hTu hsep
  have hL : DirichletCharacter.LFunction χ z ≠ 0 :=
    (poleRemovedL_eq_zero_iff χ hz1).not.mp hf
  have hp := norm_logDeriv_LFunction_le_poleRemoved χ hz1 hL
  have hq := norm_logDeriv_poleRemovedL_horizontal_all_le χ hprim hu hTu hT hσlo hσhi hsep
  have hi := Complex.abs_im_le_norm (z - 1)
  norm_num [z] at hi
  have hn : 1 ≤ ‖z - 1‖ := by linarith
  have hinv : ‖(z - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hn
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from NeZero.one_le)
  have hlog : 1 / 2 ≤ Real.log ((d : ℝ) * u) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by nlinarith : 2 ≤ (d : ℝ) * u)
    norm_num at h
    linarith
  change ‖logDeriv (DirichletCharacter.LFunction χ) z‖ ≤ _
  change ‖logDeriv (poleRemovedL χ) z‖ ≤ _ at hq
  nlinarith
theorem norm_horizontal_perron_kernel_le {u T σ : ℝ}
    (hu : 2 ≤ u) (hT : 0 < |T|) (hσ : σ ≤ perronAbscissa u) :
    ‖(u : ℂ)^((σ : ℂ) + (T : ℂ) * Complex.I) /
      ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤ Real.exp 1 * u / |T| := by
  have hp := Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < u)
    ((σ : ℂ) + (T : ℂ) * Complex.I)
  norm_num at hp
  have hi := Complex.abs_im_le_norm ((σ : ℂ) + (T : ℂ) * Complex.I)
  norm_num at hi
  rw [norm_div, hp]
  calc
    _ ≤ u ^ perronAbscissa u / ‖(σ : ℂ) + (T : ℂ) * Complex.I‖ :=
      div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ u) hσ) (norm_nonneg _)
    _ ≤ u ^ perronAbscissa u / |T| :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) hT hi
    _ = _ := by rw [rpow_perronAbscissa (by linarith)]
end GoldbachGRHContour
end
section
namespace GoldbachGRHContour
open Complex
theorem norm_right_minus_residue_le {bottom top right left residue : ℂ}
    (hrect : bottom - top + I * right - I * left =
      2 * (Real.pi : ℂ) * I * residue) :
    ‖(2 * (Real.pi : ℂ))⁻¹ * right - residue‖ ≤
      ‖bottom‖ + ‖top‖ + ‖left‖ := by
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hs : (2 * (Real.pi : ℂ)) * residue = -I * (bottom - top) + right - left := by
    have h := congrArg (fun z : ℂ ↦ -I * z) hrect
    ring_nf at h ⊢
    simp only [I_sq] at h
    linear_combination -h
  have heq : (2 * (Real.pi : ℂ))⁻¹ * right - residue =
      (2 * (Real.pi : ℂ))⁻¹ * (I * (bottom - top) + left) := by
    apply (mul_left_cancel₀ hp)
    simp only [mul_sub, mul_inv_cancel_left₀ hp]
    rw [hs]
    ring
  have hscale : ‖(2 * (Real.pi : ℂ))⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    have hp1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp1
  rw [heq, norm_mul]
  calc
    _ ≤ ‖I * (bottom - top) + left‖ := by
      simpa using mul_le_mul_of_nonneg_right hscale (norm_nonneg (I * (bottom - top) + left))
    _ ≤ ‖I * (bottom - top)‖ + ‖left‖ := norm_add_le _ _
    _ = ‖bottom - top‖ + ‖left‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
end GoldbachGRHContour
end
section
open MeasureTheory Set

/- From relative increments to fixed additive windows. -/
namespace GoldbachGRHMeanSquare
noncomputable section
private theorem swap (e : ℝ → ℝ → ℝ) (he : Continuous e.uncurry) (a b c d : ℝ) :
    (∫ u in a..b, ∫ s in c..d, e u s) = ∫ s in c..d, ∫ u in a..b, e u s := by
  apply intervalIntegral_intervalIntegral_swap
  exact (he.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
private def energy (F : ℝ → ℂ) (u s : ℝ) := ‖F (u+s)-F u‖^2
set_option maxHeartbeats 1200000 in
theorem average_additive (F : ℝ → ℂ) (hF : Continuous F) {Y W : ℝ}
    (hY : 0<Y) (hW : 0<W) (hWY : W≤Y) :
    W*(∫ u in Y..2*Y, ‖F (u+W)-F u‖^2) ≤
    4*(∫ s in 0..W,∫ u in Y..3*Y, ‖F (u+s)-F u‖^2) := by
  let e := energy F
  have cont : Continuous e.uncurry := by change Continuous (fun z : ℝ×ℝ => ‖F (z.1+z.2)-F z.1‖^2);fun_prop
  have eu (s : ℝ) : Continuous (fun u => e u s) := by change Continuous (fun u : ℝ => ‖F (u+s)-F u‖^2); fun_prop
  have nn (u s : ℝ) : 0≤e u s := sq_nonneg _
  let G := fun s => ∫ u in Y..3*Y,e u s
  have hG : Continuous G := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun s u => e u s) (show Continuous (fun z : ℝ × ℝ => e z.2 z.1) by dsimp [e, energy]; fun_prop) _ _
  have step (u s : ℝ) : e u W ≤ 2*(e u s+e (u+s) (W-s)) := by
    have he : F (u+W)-F u = (F (u+s)-F u)+(F ((u+s)+(W-s))-F (u+s)) := by
      rw [show u+s+(W-s)=u+W by ring];abel
    have h := norm_add_le (F (u+s)-F u) (F ((u+s)+(W-s))-F (u+s))
    rw [←he] at h
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    dsimp only [e,energy]
    nlinarith only [hs,sq_nonneg (‖F (u+s)-F u‖-‖F ((u+s)+(W-s))-F (u+s)‖)]
  have grow (s : ℝ) (hs : s∈Icc 0 W) :
      (∫ u in Y..2*Y,e u W) ≤ 2*(G s+G (W-s)) := by
    have hi := (eu s).intervalIntegrable (μ:=volume) Y (2*Y)
    have hj : IntervalIntegrable (fun u => e (u+s) (W-s)) volume Y (2*Y) :=
      ((eu (W-s)).comp (continuous_id.add_const s)).intervalIntegrable (μ:=volume) Y (2*Y)
    have hm := intervalIntegral.integral_mono_on (μ:=volume) (by linarith : Y≤2*Y)
      ((eu W).intervalIntegrable _ _) ((hi.add hj).const_mul 2) (fun u _ => step u s)
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi hj,
      intervalIntegral.integral_comp_add_right (fun v => e v (W-s))] at hm
    apply hm.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add
    · exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
        (Filter.Eventually.of_forall fun u => nn u s) ((eu s).intervalIntegrable ..)
    · exact intervalIntegral.integral_mono_interval (by linarith only [hs.1]) (by linarith)
        (by linarith only [hs.2,hWY]) (Filter.Eventually.of_forall fun u => nn u (W-s)) ((eu (W-s)).intervalIntegrable ..)
  have gi : Continuous (fun s : ℝ => 2*(G s+G (W-s))) := by fun_prop
  have gi' : IntervalIntegrable (fun s => G (W-s)) volume 0 W := (show Continuous (fun s => G (W-s)) by fun_prop).intervalIntegrable ..
  have one := intervalIntegral.integral_mono_on (μ:=volume) hW.le
    (intervalIntegrable_const (a:=0) (b:=W)) (gi.intervalIntegrable ..) grow
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hG.intervalIntegrable ..) gi',
    intervalIntegral.integral_comp_sub_left G,sub_self,sub_zero] at one
  change W*(∫ u in Y..2*Y,e u W) ≤ 4*(∫ s in 0..W,G s)
  linarith only [one]
set_option maxHeartbeats 1200000 in
theorem fixed_of_relative (F : ℝ → ℂ) (hF : Continuous F) {Y W B : ℝ}
    (hY : 0<Y) (hW : 0<W) (hWY : W≤Y)
    (relative : ∀ Z ∈ ({Y,2*Y}:Set ℝ), ∀ θ : ℝ, 0<θ → θ≤W/Y →
      (∫ u in Z..2*Z, ‖F (u+θ*u)-F u‖^2) ≤ B*Z^2*θ) :
    (∫ u in Y..2*Y, ‖F (u+W)-F u‖^2) ≤ 30*B*Y*W := by
  let e := energy F
  have cont : Continuous e.uncurry := by change Continuous (fun z : ℝ×ℝ => ‖F (z.1+z.2)-F z.1‖^2);fun_prop
  have es (u : ℝ) : Continuous (e u) := by change Continuous (fun s : ℝ => ‖F (u+s)-F u‖^2); fun_prop
  have nn (u s : ℝ) : 0≤e u s := sq_nonneg _
  let q := W/Y
  have hq : 0<q := div_pos hW hY
  let V := fun u => ∫ θ in 0..q,e u (θ*u)
  have hc : Continuous (fun z : ℝ×ℝ => e z.1 (z.2*z.1)) :=
    by dsimp [e, energy]; fun_prop
  have hV : Continuous V := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun u θ => e u (θ*u)) hc _ _
  have inner (u : ℝ) (hu : u∈Icc Y (3*Y)) :
      (∫ s in 0..W,e u s) ≤ 3*Y*V u := by
    have hlen : W≤q*u := calc
      W = q*Y := (div_mul_cancel₀ _ hY.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hu.1 hq.le
    have he := intervalIntegral.smul_integral_comp_mul_right (a:=0) (b:=q) (e u) u
    simp only [smul_eq_mul,zero_mul] at he
    have hpos : 0≤V u := intervalIntegral.integral_nonneg hq.le fun θ _ => nn ..
    calc
      _ ≤ ∫ s in 0..q*u,e u s := intervalIntegral.integral_mono_interval le_rfl hW.le hlen
        (Filter.Eventually.of_forall (nn u)) ((es u).intervalIntegrable ..)
      _ = u*V u := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hu.2 hpos
  have outer (θ : ℝ) (hθ : θ∈Icc 0 q) : (∫ u in Y..3*Y,e u (θ*u)) ≤ 5*B*Y^2*θ := by
    rcases hθ.1.eq_or_lt with hh|hh
    · subst θ;simp [e,energy]
    have hcont : Continuous (fun u => e u (θ*u)) := by dsimp [e, energy]; fun_prop
    have hb := relative Y (by simp) θ hh hθ.2
    have hc' := relative (2*Y) (by simp) θ hh hθ.2
    change (∫ u in Y..2*Y,e u (θ*u))≤_ at hb
    change (∫ u in 2*Y..2*(2*Y),e u (θ*u))≤_ at hc'
    have hsub : (∫ u in Y..3*Y,e u (θ*u)) ≤ ∫ u in Y..2*(2*Y),e u (θ*u) :=
      intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
        (Filter.Eventually.of_forall fun u => nn ..) (hcont.intervalIntegrable ..)
    rw [←intervalIntegral.integral_add_adjacent_intervals (a:=Y) (b:=2*Y) (c:=2*(2*Y))
      (hcont.intervalIntegrable ..) (hcont.intervalIntegrable ..)] at hsub
    linarith only [hsub,hb,hc']
  have double : (∫ s in 0..W,∫ u in Y..3*Y,e u s) ≤ 3*Y*(5*B*Y^2*(q^2/2)) := by
    rw [←swap e cont Y (3*Y) 0 W]
    have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) cont 0 W
    have h := intervalIntegral.integral_mono_on (μ:=volume) (by linarith : Y≤3*Y) (hi.intervalIntegrable ..)
      ((hV.const_mul (3*Y)).intervalIntegrable ..) inner
    rw [intervalIntegral.integral_const_mul] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change (∫ u in Y..3*Y,∫ θ in 0..q,e u (θ*u)) ≤ _
    rw [swap (fun u θ => e u (θ*u)) hc]
    have hi' := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) (f:=fun θ u => e u (θ*u))
      (show Continuous (fun z : ℝ × ℝ => e z.2 (z.1*z.2)) by dsimp [e, energy]; fun_prop) Y (3*Y)
    have h' := intervalIntegral.integral_mono_on (μ:=volume) hq.le (hi'.intervalIntegrable ..)
      ((continuous_const.mul continuous_id).intervalIntegrable ..) outer
    change _ ≤ ∫ θ in 0..q,(5*B*Y^2)*θ at h'
    rw [intervalIntegral.integral_const_mul,integral_id] at h'
    simpa only [zero_pow (by decide : 2≠0),sub_zero] using h'
  apply (mul_le_mul_iff_right₀ hW).mp
  calc
    _ ≤ _ := average_additive F hF hY hW hWY
    _ ≤ 4*(3*Y*(5*B*Y^2*(q^2/2))) := mul_le_mul_of_nonneg_left double (by norm_num)
    _ = _ := by dsimp only [q];field_simp;ring
end
end GoldbachGRHMeanSquare
end
section
open MeasureTheory Set
open scoped Interval
namespace GoldbachGRHMeanSquare
noncomputable def zeroIncrement (ρ : ℂ) (u W : ℝ) : ℂ :=
  (((u + W : ℝ) : ℂ) ^ ρ - (u : ℂ) ^ ρ) / ρ
theorem zeroIncrement_eq_integral {ρ : ℂ} (hρ : ρ.re = 1 / 2) (u W : ℝ) :
    zeroIncrement ρ u W = ∫ t : ℝ in u..u + W, (t : ℂ) ^ (ρ - 1) := by
  have hr : -1 < (ρ - 1).re := by
    simp only [Complex.sub_re, Complex.one_re, hρ]
    norm_num
  simpa only [zeroIncrement, sub_add_cancel] using
    (integral_cpow (a := u) (b := u + W) (r := ρ - 1) (Or.inl hr)).symm
theorem norm_zeroIncrement_le_width {ρ : ℂ} (hρ : ρ.re = 1 / 2)
    {u W : ℝ} (hu : 0 < u) (hW : 0 ≤ W) :
    ‖zeroIncrement ρ u W‖ ≤ W / Real.sqrt u := by
  rw [zeroIncrement_eq_integral hρ]
  have hub : u ≤ u + W := le_add_of_nonneg_right hW
  calc
    ‖∫ t : ℝ in u..u + W, (t : ℂ) ^ (ρ - 1)‖
        ≤ u ^ (-1 / 2 : ℝ) * |u + W - u| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le hub] at ht
      have hut : u ≤ t := ht.1.le
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (hu.trans_le hut),
        Complex.sub_re, Complex.one_re, hρ]
      convert Real.rpow_le_rpow_of_nonpos hu hut
        (show (-1 / 2 : ℝ) ≤ 0 by norm_num) using 1; norm_num
    _ = W / Real.sqrt u := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring,
        Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
      simp only [add_sub_cancel_left, abs_of_nonneg hW, div_eq_mul_inv]
      ring
theorem norm_zeroIncrement_le_inverse_norm {ρ : ℂ} (hρ : ρ.re = 1 / 2)
    {u W : ℝ} (hu : 0 < u) (hW : 0 ≤ W) :
    ‖zeroIncrement ρ u W‖ ≤ (Real.sqrt (u + W) + Real.sqrt u) / ‖ρ‖ := by
  have huW : 0 < u + W := lt_of_lt_of_le hu (le_add_of_nonneg_right hW)
  unfold zeroIncrement
  rw [norm_div]
  calc
    ‖((u + W : ℝ) : ℂ) ^ ρ - (u : ℂ) ^ ρ‖ / ‖ρ‖
        ≤ (‖((u + W : ℝ) : ℂ) ^ ρ‖ + ‖(u : ℂ) ^ ρ‖) / ‖ρ‖ :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ = (Real.sqrt (u + W) + Real.sqrt u) / ‖ρ‖ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos huW,
        Complex.norm_cpow_eq_rpow_re_of_pos hu, hρ,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
theorem zeroIncrement_relative {ρ : ℂ} {u θ : ℝ} (hu : 0 ≤ u) (hθ : 0 ≤ θ) :
    zeroIncrement ρ u (θ * u) = (u : ℂ) ^ ρ * zeroIncrement ρ 1 θ := by
  have hbase : ((u + θ * u : ℝ) : ℂ) = (u : ℂ) * ((1 + θ : ℝ) : ℂ) := by
    push_cast
    ring
  unfold zeroIncrement
  rw [hbase, Complex.mul_cpow_ofReal_nonneg hu (by linarith),
    Complex.ofReal_one, Complex.one_cpow]
  ring
theorem cpow_eq_sqrt_mul_phase {ρ : ℂ} (hρ : ρ.re = 1 / 2)
    {u : ℝ} (hu : 0 < u) :
    (u : ℂ) ^ ρ = (Real.sqrt u : ℂ) *
      Complex.exp ((ρ.im : ℂ) * Complex.I * (Real.log u : ℂ)) := by
  have hdecomp : ρ = ((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hρ]
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  conv_lhs => rw [hdecomp]
  rw [Complex.cpow_add _ _ hu0, ← Complex.ofReal_cpow hu.le,
    ← Real.sqrt_eq_rpow, Complex.cpow_def_of_ne_zero hu0, ← Complex.ofReal_log hu.le]
  congr 2
  ring
theorem zeroIncrement_relative_eq_phase {ρ : ℂ} (hρ : ρ.re = 1 / 2)
    {u θ : ℝ} (hu : 0 < u) (hθ : 0 ≤ θ) :
    zeroIncrement ρ u (θ * u) =
      (Real.sqrt u : ℂ) * zeroIncrement ρ 1 θ *
        Complex.exp ((ρ.im : ℂ) * Complex.I * (Real.log u : ℂ)) := by
  rw [zeroIncrement_relative hu.le hθ, cpow_eq_sqrt_mul_phase hρ hu]
  ring
end GoldbachGRHMeanSquare
end
section
open MeasureTheory Set
open scoped ComplexConjugate
namespace GoldbachGRHMeanSquare
noncomputable def zeroPhase (γ t : ℝ) : ℂ :=
  Complex.exp ((γ : ℂ) * Complex.I * (t : ℂ))
@[simp] theorem norm_zeroPhase (γ t : ℝ) : ‖zeroPhase γ t‖ = 1 := by
  simp [zeroPhase, Complex.norm_exp]
theorem continuous_zeroPhase (γ : ℝ) : Continuous (zeroPhase γ) := by
  unfold zeroPhase
  fun_prop
theorem zeroPhase_add (γ t u : ℝ) :
    zeroPhase γ (t + u) = zeroPhase γ t * zeroPhase γ u := by
  unfold zeroPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem zeroPhase_mul_conj (γ δ t : ℝ) :
    zeroPhase γ t * conj (zeroPhase δ t) = zeroPhase (γ - δ) t := by
  unfold zeroPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  ring
theorem norm_integral_zeroPhase_le_length (γ a b : ℝ) :
    ‖∫ t in a..b, zeroPhase γ t‖ ≤ |b - a| := by
  simpa only [one_mul] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (f := zeroPhase γ) (C := 1)
      (fun t _ => (norm_zeroPhase γ t).le))
theorem norm_integral_zeroPhase_le_inverse {γ : ℝ} (hγ : γ ≠ 0) (a b : ℝ) :
    ‖∫ t in a..b, zeroPhase γ t‖ ≤ 2 / |γ| := by
  have hc : (γ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hγ) Complex.I_ne_zero
  change ‖∫ t in a..b, Complex.exp (((γ : ℂ) * Complex.I) * t)‖ ≤ _
  rw [integral_exp_mul_complex hc, norm_div]
  have hb : ‖Complex.exp (((γ : ℂ) * Complex.I) * (b : ℂ))‖ = 1 :=
    norm_zeroPhase γ b
  have ha : ‖Complex.exp (((γ : ℂ) * Complex.I) * (a : ℂ))‖ = 1 :=
    norm_zeroPhase γ a
  calc
    _ ≤ (1 + 1) / ‖(γ : ℂ) * Complex.I‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      simpa only [hb, ha] using
        norm_sub_le (Complex.exp (((γ : ℂ) * Complex.I) * (b : ℂ)))
          (Complex.exp (((γ : ℂ) * Complex.I) * (a : ℂ)))
    _ = 2 / |γ| := by simp; ring
theorem integral_integral_zeroPhase (γ a b c d : ℝ) :
    (∫ t in a..b, ∫ u in c..d, zeroPhase γ (t + u)) =
      (∫ t in a..b, zeroPhase γ t) * (∫ u in c..d, zeroPhase γ u) := by
  simp_rw [zeroPhase_add, intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mul_const _ _
theorem norm_integral_integral_zeroPhase_le_inverse_sq {γ : ℝ} (hγ : γ ≠ 0)
    (a b c d : ℝ) :
    ‖∫ t in a..b, ∫ u in c..d, zeroPhase γ (t + u)‖ ≤ 4 / |γ| ^ 2 := by
  rw [integral_integral_zeroPhase, norm_mul]
  calc
    _ ≤ (2 / |γ|) * (2 / |γ|) :=
      mul_le_mul (norm_integral_zeroPhase_le_inverse hγ a b)
        (norm_integral_zeroPhase_le_inverse hγ c d) (norm_nonneg _) (by positivity)
    _ = 4 / |γ| ^ 2 := by ring
theorem norm_integral_integral_zeroPhase_le_length (γ a b c d : ℝ) :
    ‖∫ t in a..b, ∫ u in c..d, zeroPhase γ (t + u)‖ ≤
      |b - a| * |d - c| := by
  rw [integral_integral_zeroPhase, norm_mul]
  exact mul_le_mul (norm_integral_zeroPhase_le_length γ a b)
    (norm_integral_zeroPhase_le_length γ c d) (norm_nonneg _) (abs_nonneg _)
theorem norm_sum_zeroPhase_sq {ι : Type*} (s : Finset ι) (a : ι → ℂ) (γ : ι → ℝ)
    (t : ℝ) :
    ((‖∑ i ∈ s, a i * zeroPhase (γ i) t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, a i * conj (a j) * zeroPhase (γ i - γ j) t := by
  calc
    _ = (∑ i ∈ s, a i * zeroPhase (γ i) t) *
        conj (∑ i ∈ s, a i * zeroPhase (γ i) t) := by
      simpa only [Complex.ofReal_pow] using
        (Complex.mul_conj' (∑ i ∈ s, a i * zeroPhase (γ i) t)).symm
    _ = _ := by
      simp only [map_sum, map_mul]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      calc
        a i * zeroPhase (γ i) t * (conj (a j) * conj (zeroPhase (γ j) t)) =
            a i * conj (a j) * (zeroPhase (γ i) t * conj (zeroPhase (γ j) t)) := by
          ring
        _ = _ := by rw [zeroPhase_mul_conj]
theorem norm_integral_integral_zeroPhase_le_kernel (γ A B C D : ℝ) :
    ‖∫ t in A..B, ∫ u in C..D, zeroPhase γ (t + u)‖ ≤
      2 * (|B - A| * |D - C| + 4) / (1 + γ ^ 2) := by
  have hden : 0 < 1 + γ ^ 2 := by positivity
  have hlen : 0 ≤ |B - A| * |D - C| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  by_cases hsmall : γ ^ 2 ≤ 1
  · refine (norm_integral_integral_zeroPhase_le_length γ A B C D).trans ?_
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsmall hlen]
  · have hlarge : 1 ≤ γ ^ 2 := le_of_not_ge hsmall
    have hγ : γ ≠ 0 := by intro h; subst γ; norm_num at hlarge
    refine (norm_integral_integral_zeroPhase_le_inverse_sq hγ A B C D).trans ?_
    rw [sq_abs]
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero hγ) hden).mpr
    nlinarith [mul_nonneg hlen (sq_nonneg γ)]
theorem sum_mul_kernel_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (k : ι → ι → ℝ) (D : ℝ)
    (hk : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ k i j)
    (hsymm : ∀ i ∈ s, ∀ j ∈ s, k i j = k j i)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, k i j ≤ D) :
    (∑ i ∈ s, ∑ j ∈ s, x i * x j * k i j) ≤ D * ∑ i ∈ s, x i ^ 2 := by
  have hpoint : ∀ i ∈ s, ∀ j ∈ s,
      x i * x j * k i j ≤ (x i ^ 2 * k i j + x j ^ 2 * k j i) / 2 := by
    intro i hi j hj
    rw [← hsymm i hi j hj]
    nlinarith [mul_nonneg (sq_nonneg (x i - x j)) (hk i hi j hj)]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s,
        (x i ^ 2 * k i j + x j ^ 2 * k j i) / 2 :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpoint i hi j hj
    _ = ∑ i ∈ s, x i ^ 2 * ∑ j ∈ s, k i j := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => x j ^ 2 * k j i)]
      simp_rw [← Finset.mul_sum]
      ring
    _ ≤ ∑ i ∈ s, x i ^ 2 * D :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
    _ = D * ∑ i ∈ s, x i ^ 2 := by rw [← Finset.sum_mul]; ring
theorem integral_norm_sum_zeroPhase_shift_sq {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (γ : ι → ℝ) (t C D : ℝ) :
    ((∫ u in C..D, ‖∑ i ∈ s, a i * zeroPhase (γ i) (t + u)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s,
        a i * conj (a j) * zeroPhase (γ i - γ j) t *
          (∫ u in C..D, zeroPhase (γ i - γ j) u) := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [norm_sum_zeroPhase_sq, zeroPhase_add, ← mul_assoc]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum s fun j _ =>
      (continuous_zeroPhase (γ i - γ j)).const_mul
        (a i * conj (a j) * zeroPhase (γ i - γ j) t)).intervalIntegrable C D)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    ((continuous_zeroPhase (γ i - γ j)).const_mul
      (a i * conj (a j) * zeroPhase (γ i - γ j) t)).intervalIntegrable C D)]
  simp_rw [intervalIntegral.integral_const_mul]
theorem integral_integral_norm_sum_zeroPhase_sq {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (γ : ι → ℝ) (A B C D : ℝ) :
    ((∫ t in A..B, ∫ u in C..D,
      ‖∑ i ∈ s, a i * zeroPhase (γ i) (t + u)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s,
        a i * conj (a j) * (∫ t in A..B, zeroPhase (γ i - γ j) t) *
          (∫ u in C..D, zeroPhase (γ i - γ j) u) := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [integral_norm_sum_zeroPhase_shift_sq]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum s fun j _ =>
      ((continuous_zeroPhase (γ i - γ j)).const_mul (a i * conj (a j))).mul_const
        (∫ u in C..D, zeroPhase (γ i - γ j) u)).intervalIntegrable A B)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (((continuous_zeroPhase (γ i - γ j)).const_mul (a i * conj (a j))).mul_const
      (∫ u in C..D, zeroPhase (γ i - γ j) u)).intervalIntegrable A B)]
  simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
end GoldbachGRHMeanSquare
end
section
open MeasureTheory Set
open scoped ComplexConjugate
namespace GoldbachGRHMeanSquare
theorem integral_integral_norm_sum_zeroPhase_sq_le {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (γ : ι → ℝ) {A B C D M : ℝ} (hAB : A ≤ B) (hCD : C ≤ D)
    (hrow : ∀ i ∈ s, (∑ j ∈ s, 1 / (1 + (γ i - γ j) ^ 2)) ≤ M) :
    (∫ t in A..B, ∫ u in C..D,
      ‖∑ i ∈ s, a i * zeroPhase (γ i) (t + u)‖ ^ 2) ≤
      2 * (|B - A| * |D - C| + 4) * M * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  let K : ℝ := 2 * (|B - A| * |D - C| + 4)
  let k : ι → ι → ℝ := fun i j => 1 / (1 + (γ i - γ j) ^ 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hk : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ k i j := by
    intro i hi j hj
    dsimp [k]
    positivity
  have hsymm : ∀ i ∈ s, ∀ j ∈ s, k i j = k j i := by
    intro i hi j hj
    dsimp [k]
    rw [show γ j - γ i = -(γ i - γ j) by ring, neg_sq]
  have hschur := sum_mul_kernel_le s (fun i => ‖a i‖) k M hk hsymm hrow
  have hnonneg : 0 ≤ (∫ t in A..B, ∫ u in C..D,
      ‖∑ i ∈ s, a i * zeroPhase (γ i) (t + u)‖ ^ 2) := by
    apply intervalIntegral.integral_nonneg_of_forall hAB
    intro t
    exact intervalIntegral.integral_nonneg_of_forall hCD (fun u => sq_nonneg _)
  have hpair : ∀ i j,
      ‖a i * conj (a j) * (∫ t in A..B, zeroPhase (γ i - γ j) t) *
          (∫ u in C..D, zeroPhase (γ i - γ j) u)‖ ≤
        K * (‖a i‖ * ‖a j‖ * k i j) := by
    intro i j
    have hkernel := norm_integral_integral_zeroPhase_le_kernel (γ i - γ j) A B C D
    rw [integral_integral_zeroPhase] at hkernel
    calc
      _ = (‖a i‖ * ‖a j‖) *
          ‖(∫ t in A..B, zeroPhase (γ i - γ j) t) *
            (∫ u in C..D, zeroPhase (γ i - γ j) u)‖ := by
        simp only [norm_mul, RCLike.norm_conj]
        ring
      _ ≤ (‖a i‖ * ‖a j‖) * (K * k i j) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        simpa only [K, k, div_eq_mul_inv, one_mul] using hkernel
      _ = _ := by ring
  calc
    _ = ‖((∫ t in A..B, ∫ u in C..D,
        ‖∑ i ∈ s, a i * zeroPhase (γ i) (t + u)‖ ^ 2 : ℝ) : ℂ)‖ := by
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ = ‖∑ i ∈ s, ∑ j ∈ s,
        a i * conj (a j) * (∫ t in A..B, zeroPhase (γ i - γ j) t) *
          (∫ u in C..D, zeroPhase (γ i - γ j) u)‖ := by
      rw [integral_integral_norm_sum_zeroPhase_sq]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s,
        ‖a i * conj (a j) * (∫ t in A..B, zeroPhase (γ i - γ j) t) *
          (∫ u in C..D, zeroPhase (γ i - γ j) u)‖ :=
      (norm_sum_le s _).trans (Finset.sum_le_sum fun i _ => norm_sum_le s _)
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, K * (‖a i‖ * ‖a j‖ * k i j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = K * (∑ i ∈ s, ∑ j ∈ s, ‖a i‖ * ‖a j‖ * k i j) := by
      simp_rw [Finset.mul_sum]
    _ ≤ K * (M * ∑ i ∈ s, ‖a i‖ ^ 2) := mul_le_mul_of_nonneg_left hschur hK
    _ = _ := by dsimp [K]; ring
end GoldbachGRHMeanSquare
end
section
open MeasureTheory
open scoped ComplexConjugate
namespace GoldbachGRHMeanSquare
theorem sum_reciprocal_successor_product (m : ℕ) :
    (∑ n ∈ Finset.range m, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
      1 - 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
theorem sum_one_div_nat_square_le_four (m : ℕ) :
    (∑ n ∈ Finset.range m, 1 / (1 + (n : ℝ) ^ 2)) ≤ 4 := by
  calc
    _ ≤ ∑ n ∈ Finset.range m, 4 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      apply Finset.sum_le_sum
      intro n hn
      apply (div_le_div_iff₀ (by positivity)
        (mul_pos (by positivity) (by positivity))).mpr
      nlinarith [sq_nonneg ((n : ℝ) - 1 / 2)]
    _ = 4 * ∑ n ∈ Finset.range m, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      simp_rw [Finset.mul_sum, div_eq_mul_inv, one_mul]
    _ = 4 * (1 - 1 / ((m : ℝ) + 1)) := by rw [sum_reciprocal_successor_product]
    _ ≤ 4 := by
      have h : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
      linarith
theorem sum_kernel_le_of_shell_count {ι : Type*} (s : Finset ι) (x : ι → ℝ) (M : ℝ)
    (hcount : ∀ n : ℕ, ((s.filter fun j => ⌊|x j|⌋₊ = n).card : ℝ) ≤ M) :
    (∑ j ∈ s, 1 / (1 + (x j) ^ 2)) ≤ 4 * M := by
  classical
  let R : ℕ := s.sup (fun j => ⌊|x j|⌋₊) + 1
  have hmap : ∀ j ∈ s, ⌊|x j|⌋₊ ∈ Finset.range R := by
    intro j hj
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := fun j => ⌊|x j|⌋₊) hj))
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (hcount 0)
  have hround : ∀ j, 1 / (1 + (x j) ^ 2) ≤ 1 / (1 + (⌊|x j|⌋₊ : ℝ) ^ 2) := by
    intro j
    have hf : (⌊|x j|⌋₊ : ℝ) ≤ |x j| := Nat.floor_le (abs_nonneg _)
    have hs : (⌊|x j|⌋₊ : ℝ) ^ 2 ≤ (x j) ^ 2 := by
      nlinarith [sq_abs (x j),
        mul_nonneg (sub_nonneg.mpr hf)
          (add_nonneg (abs_nonneg (x j)) (Nat.cast_nonneg ⌊|x j|⌋₊))]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  calc
    _ ≤ ∑ j ∈ s, 1 / (1 + (⌊|x j|⌋₊ : ℝ) ^ 2) :=
      Finset.sum_le_sum fun j _ => hround j
    _ = ∑ n ∈ Finset.range R, ∑ j ∈ s with ⌊|x j|⌋₊ = n,
        1 / (1 + (n : ℝ) ^ 2) :=
      (Finset.sum_fiberwise_of_maps_to' hmap (fun n : ℕ => 1 / (1 + (n : ℝ) ^ 2))).symm
    _ = ∑ n ∈ Finset.range R,
        ((s.filter fun j => ⌊|x j|⌋₊ = n).card : ℝ) * (1 / (1 + (n : ℝ) ^ 2)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.range R, M * (1 / (1 + (n : ℝ) ^ 2)) :=
      Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hcount n) (by positivity)
    _ = M * ∑ n ∈ Finset.range R, 1 / (1 + (n : ℝ) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ M * 4 := mul_le_mul_of_nonneg_left (sum_one_div_nat_square_le_four R) hM
    _ = 4 * M := by ring
theorem integral_integral_norm_sum_zeroPhase_sq_le_of_shell_count {ι : Type*}
    (s : Finset ι) (a : ι → ℂ) (γ : ι → ℝ) {A B C D M : ℝ}
    (hAB : A ≤ B) (hCD : C ≤ D)
    (hcount : ∀ i ∈ s, ∀ n : ℕ,
      ((s.filter fun j => ⌊|γ i - γ j|⌋₊ = n).card : ℝ) ≤ M) :
    (∫ t in A..B, ∫ u in C..D,
      ‖∑ i ∈ s, a i * zeroPhase (γ i) (t + u)‖ ^ 2) ≤
      8 * (|B - A| * |D - C| + 4) * M * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  calc
    _ ≤ 2 * (|B - A| * |D - C| + 4) * (4 * M) * ∑ i ∈ s, ‖a i‖ ^ 2 := by
      apply integral_integral_norm_sum_zeroPhase_sq_le s a γ hAB hCD
      intro i hi
      exact sum_kernel_le_of_shell_count s (fun j => γ i - γ j) M (hcount i hi)
    _ = _ := by ring
theorem shell_count_le_of_unit_interval_count {ι : Type*} (s : Finset ι)
    (γ : ι → ℝ) (M : ℝ)
    (hlocal : ∀ t : ℝ, ((s.filter fun j => t ≤ γ j ∧ γ j ≤ t + 1).card : ℝ) ≤ M)
    (i : ι) (n : ℕ) :
    ((s.filter fun j => ⌊|γ i - γ j|⌋₊ = n).card : ℝ) ≤ 2 * M := by
  classical
  let L := s.filter fun j => γ i - ((n : ℝ) + 1) ≤ γ j ∧
    γ j ≤ (γ i - ((n : ℝ) + 1)) + 1
  let R := s.filter fun j => γ i + (n : ℝ) ≤ γ j ∧
    γ j ≤ (γ i + (n : ℝ)) + 1
  have hsub : (s.filter fun j => ⌊|γ i - γ j|⌋₊ = n) ⊆ L ∪ R := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjs, heq⟩
    have hlo := Nat.floor_le (abs_nonneg (γ i - γ j))
    have hhi := Nat.lt_floor_add_one |γ i - γ j|
    rw [heq] at hlo hhi
    by_cases hle : γ i ≤ γ j
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      refine ⟨hjs, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hlo hhi
      constructor <;> linarith
    · have hji : γ j ≤ γ i := le_of_not_ge hle
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_filter.mpr
      refine ⟨hjs, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hji)] at hlo hhi
      constructor <;> linarith
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le L R)
  have hcast : ((s.filter fun j => ⌊|γ i - γ j|⌋₊ = n).card : ℝ) ≤
      (L.card : ℝ) + (R.card : ℝ) := by exact_mod_cast hc
  have hL : (L.card : ℝ) ≤ M := hlocal (γ i - ((n : ℝ) + 1))
  have hR : (R.card : ℝ) ≤ M := hlocal (γ i + (n : ℝ))
  linarith
theorem integral_integral_norm_sum_zeroPhase_sq_le_of_local_count {ι : Type*}
    (s : Finset ι) (a : ι → ℂ) (γ : ι → ℝ) {A B C D M : ℝ}
    (hAB : A ≤ B) (hCD : C ≤ D)
    (hlocal : ∀ t : ℝ, ((s.filter fun j => t ≤ γ j ∧ γ j ≤ t + 1).card : ℝ) ≤ M) :
    (∫ t in A..B, ∫ u in C..D,
      ‖∑ i ∈ s, a i * zeroPhase (γ i) (t + u)‖ ^ 2) ≤
      16 * (|B - A| * |D - C| + 4) * M * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  calc
    _ ≤ 8 * (|B - A| * |D - C| + 4) * (2 * M) * ∑ i ∈ s, ‖a i‖ ^ 2 := by
      apply integral_integral_norm_sum_zeroPhase_sq_le_of_shell_count s a γ hAB hCD
      intro i hi n
      exact shell_count_le_of_unit_interval_count s γ M hlocal i n
    _ = _ := by ring
theorem integral_norm_sum_zeroPhase_sq_le_of_local_count {ι : Type*}
    (s : Finset ι) (a : ι → ℂ) (γ : ι → ℝ) {A B M : ℝ} (hAB : A ≤ B)
    (hlocal : ∀ t : ℝ, ((s.filter fun j => t ≤ γ j ∧ γ j ≤ t + 1).card : ℝ) ≤ M) :
    (∫ t in A..B, ‖∑ i ∈ s, a i * zeroPhase (γ i) t‖ ^ 2) ≤
      16 * (B - A + 5) * M * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  let f : ℝ → ℝ := fun t => ‖∑ i ∈ s, a i * zeroPhase (γ i) t‖ ^ 2
  let g : ℝ → ℝ := fun u => ∫ t in A - 1..B, f (u + t)
  have hf : Continuous f := by
    exact ((continuous_finsetSum s fun i _ =>
      (continuous_zeroPhase (γ i)).const_mul (a i)).norm).pow 2
  have hrep (u : ℝ) :
      g u = (∑ i ∈ s, ∑ j ∈ s,
        a i * conj (a j) * zeroPhase (γ i - γ j) u *
          (∫ t in A - 1..B, zeroPhase (γ i - γ j) t)).re := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re
      (integral_norm_sum_zeroPhase_shift_sq s a γ u (A - 1) B)
  have hg : Continuous g := by
    rw [show g = fun u => (∑ i ∈ s, ∑ j ∈ s,
        a i * conj (a j) * zeroPhase (γ i - γ j) u *
          (∫ t in A - 1..B, zeroPhase (γ i - γ j) t)).re from funext hrep]
    exact Complex.continuous_re.comp (continuous_finsetSum s fun i _ =>
      continuous_finsetSum s fun j _ =>
        ((continuous_zeroPhase (γ i - γ j)).const_mul (a i * conj (a j))).mul_const
          (∫ t in A - 1..B, zeroPhase (γ i - γ j) t))
  have hdom : ∀ u ∈ Set.Icc (0 : ℝ) 1, (∫ t in A..B, f t) ≤ g u := by
    intro u hu
    change (∫ t in A..B, f t) ≤ ∫ t in A - 1..B, f (u + t)
    rw [intervalIntegral.integral_comp_add_left]
    apply intervalIntegral.integral_mono_interval (by linarith [hu.2]) hAB
      (by linarith [hu.1])
    · exact Filter.Eventually.of_forall fun t => sq_nonneg _
    · exact hf.intervalIntegrable _ _
  have havg : (∫ t in A..B, f t) ≤ ∫ u in (0 : ℝ)..1, g u := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1)
      (f := fun _ => ∫ t in A..B, f t) (g := g) (by norm_num)
      intervalIntegrable_const (hg.intervalIntegrable 0 1) hdom
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hh
  calc
    _ ≤ ∫ u in (0 : ℝ)..1, ∫ t in A - 1..B,
        ‖∑ i ∈ s, a i * zeroPhase (γ i) (u + t)‖ ^ 2 := havg
    _ ≤ 16 * (|1 - (0 : ℝ)| * |B - (A - 1)| + 4) * M * ∑ i ∈ s, ‖a i‖ ^ 2 :=
      integral_integral_norm_sum_zeroPhase_sq_le_of_local_count s a γ
        (by norm_num) (by linarith) hlocal
    _ = _ := by
      rw [abs_of_nonneg (show 0 ≤ B - (A - 1) by linarith)]
      simp only [sub_zero, abs_one, one_mul]
      ring
end GoldbachGRHMeanSquare
end
section
open MeasureTheory
namespace GoldbachGRHMeanSquare
theorem interval_count_le_of_unit_interval_count {ι : Type*} (s : Finset ι)
    (γ : ι → ℝ) (M : ℝ)
    (hlocal : ∀ t : ℝ, ((s.filter fun j => t ≤ γ j ∧ γ j ≤ t + 1).card : ℝ) ≤ M)
    (L H : ℝ) :
    ((s.filter fun j => L ≤ γ j ∧ γ j ≤ L + H).card : ℝ) ≤
      ((⌊H⌋₊ : ℝ) + 1) * M := by
  classical
  let J := s.filter fun j => L ≤ γ j ∧ γ j ≤ L + H
  have hmap : ∀ j ∈ J, ⌊γ j - L⌋₊ ∈ Finset.range (⌊H⌋₊ + 1) := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.floor_mono (by linarith : γ j - L ≤ H)))
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  have hfiber (k : ℕ) :
      ((J.filter fun j => ⌊γ j - L⌋₊ = k).card : ℝ) ≤ M := by
    have hsub : (J.filter fun j => ⌊γ j - L⌋₊ = k) ⊆
        s.filter fun j => L + (k : ℝ) ≤ γ j ∧ γ j ≤ (L + (k : ℝ)) + 1 := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjJ, heq⟩
      rcases Finset.mem_filter.mp hjJ with ⟨hjs, hjL, hjH⟩
      have hlo := Nat.floor_le (by linarith : 0 ≤ γ j - L)
      have hhi := Nat.lt_floor_add_one (γ j - L)
      rw [heq] at hlo hhi
      exact Finset.mem_filter.mpr ⟨hjs, by constructor <;> linarith⟩
    have hle : ((J.filter fun j => ⌊γ j - L⌋₊ = k).card : ℝ) ≤
        ((s.filter fun j => L + (k : ℝ) ≤ γ j ∧
          γ j ≤ (L + (k : ℝ)) + 1).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle.trans (hlocal (L + (k : ℝ)))
  calc
    _ = ∑ k ∈ Finset.range (⌊H⌋₊ + 1),
        ((J.filter fun j => ⌊γ j - L⌋₊ = k).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ _k ∈ Finset.range (⌊H⌋₊ + 1), M :=
      Finset.sum_le_sum fun k _ => hfiber k
    _ = ((⌊H⌋₊ : ℝ) + 1) * M := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
theorem scaled_unit_interval_count_le {ι : Type*} (s : Finset ι)
    (γ : ι → ℝ) (M : ℝ)
    (hlocal : ∀ t : ℝ, ((s.filter fun j => t ≤ γ j ∧ γ j ≤ t + 1).card : ℝ) ≤ M)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (t : ℝ) :
    ((s.filter fun j => t ≤ θ * γ j ∧ θ * γ j ≤ t + 1).card : ℝ) ≤
      2 * M / θ := by
  classical
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (hlocal 0)
  have hsub : (s.filter fun j => t ≤ θ * γ j ∧ θ * γ j ≤ t + 1) ⊆
      s.filter fun j => t / θ ≤ γ j ∧ γ j ≤ t / θ + 1 / θ := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjs, hlo, hhi⟩
    apply Finset.mem_filter.mpr
    refine ⟨hjs, (div_le_iff₀ hθ).mpr (by nlinarith), ?_⟩
    calc
      γ j ≤ (t + 1) / θ := (le_div_iff₀ hθ).mpr (by nlinarith)
      _ = t / θ + 1 / θ := add_div _ _ _
  have hfloor : (⌊1 / θ⌋₊ : ℝ) ≤ 1 / θ := Nat.floor_le (by positivity)
  have hone : 1 ≤ 1 / θ := (le_div_iff₀ hθ).mpr (by simpa using hθ1)
  have htwo : (⌊1 / θ⌋₊ : ℝ) + 1 ≤ 2 / θ := by
    calc
      _ ≤ 1 / θ + 1 / θ := add_le_add hfloor hone
      _ = 2 / θ := by ring
  calc
    _ ≤ ((s.filter fun j => t / θ ≤ γ j ∧ γ j ≤ t / θ + 1 / θ).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((⌊1 / θ⌋₊ : ℝ) + 1) * M :=
      interval_count_le_of_unit_interval_count s γ M hlocal (t / θ) (1 / θ)
    _ ≤ (2 / θ) * M :=
      mul_le_mul_of_nonneg_right htwo hM
    _ = 2 * M / θ := by ring
theorem sum_kernel_le_of_unit_interval_count {ι : Type*} (s : Finset ι)
    (γ : ι → ℝ) (M : ℝ)
    (hlocal : ∀ t : ℝ, ((s.filter fun j => t ≤ γ j ∧ γ j ≤ t + 1).card : ℝ) ≤ M) :
    (∑ j ∈ s, 1 / (1 + (γ j) ^ 2)) ≤ 8 * M := by
  classical
  have hshell (n : ℕ) :
      ((s.filter fun j => ⌊|γ j|⌋₊ = n).card : ℝ) ≤ 2 * M := by
    let L := s.filter fun j => -((n : ℝ) + 1) ≤ γ j ∧
      γ j ≤ -((n : ℝ) + 1) + 1
    let R := s.filter fun j => (n : ℝ) ≤ γ j ∧ γ j ≤ (n : ℝ) + 1
    have hsub : (s.filter fun j => ⌊|γ j|⌋₊ = n) ⊆ L ∪ R := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjs, heq⟩
      have hlo := Nat.floor_le (abs_nonneg (γ j))
      have hhi := Nat.lt_floor_add_one |γ j|
      rw [heq] at hlo hhi
      by_cases hle : 0 ≤ γ j
      · apply Finset.mem_union.mpr
        right
        apply Finset.mem_filter.mpr
        rw [abs_of_nonneg hle] at hlo hhi
        exact ⟨hjs, by constructor <;> linarith⟩
      · apply Finset.mem_union.mpr
        left
        apply Finset.mem_filter.mpr
        rw [abs_of_nonpos (le_of_not_ge hle)] at hlo hhi
        exact ⟨hjs, by constructor <;> linarith⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le L R)
    have hcast : ((s.filter fun j => ⌊|γ j|⌋₊ = n).card : ℝ) ≤
        (L.card : ℝ) + (R.card : ℝ) := by exact_mod_cast hc
    have hL : (L.card : ℝ) ≤ M := hlocal (-((n : ℝ) + 1))
    have hR : (R.card : ℝ) ≤ M := hlocal (n : ℝ)
    linarith
  calc
    _ ≤ 4 * (2 * M) := sum_kernel_le_of_shell_count s γ (2 * M) hshell
    _ = 8 * M := by ring
end GoldbachGRHMeanSquare
end
section
namespace GoldbachGRHSmall
open Finset Filter MeasureTheory
noncomputable section
def primeBand (Y : ℕ) : Finset ℕ := Ioc Y (2 * Y)
def primeWeight (Y n : ℕ) : ℝ :=
  if Y < n ∧ n ≤ 2 * Y ∧ n.Prime then Real.log (n : ℝ) else 0
def primePowerRemainder (Y n : ℕ) : ℝ :=
  if Y < n ∧ n ≤ 2 * Y ∧ ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0
abbrev H (Y : ℕ) : ℝ := Role03HarmanAdapter.bandScale Y
def T (Y : ℕ) : ℝ := Real.sqrt (H Y)
def N (Y : ℕ) : ℕ := ⌊T Y⌋₊
abbrev Q (Y : ℕ) (B : ℝ) : ℕ := Role03HarmanAdapter.cutoff Y B
def windowWidth (Y q : ℕ) : ℕ := ⌊(q : ℝ) * T Y / 3⌋₊ + 1
def internalEndpoints (Y W : ℕ) : Finset ℕ := Icc (Y + W) (2 * Y)
def natWindow (t W : ℕ) : Finset ℕ := Icc (t - W + 1) t
def intWindow (t : ℤ) (W : ℕ) : Finset ℤ := Icc (t - (W : ℤ) + 1) t
def principalIndicator {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ = 1 then 1 else 0
def psiAPReal (q : ℕ) (b : (ZMod q)ˣ) (u : ℝ) : ℝ :=
  GoldbachGRH.psiAP ⌊u⌋₊ q (b : ZMod q).val
def apDelta (q W : ℕ) (b : (ZMod q)ˣ) (u : ℝ) : ℝ :=
  psiAPReal q b (u + (W : ℝ)) - psiAPReal q b u - (W : ℝ) / (q.totient : ℝ)
def APVariance (Y W q : ℕ) [NeZero q] : ℝ :=
  ∑ b : (ZMod q)ˣ, ∫ u in (Y : ℝ)..(2 * (Y : ℝ)), (apDelta q W b u) ^ 2
def lambdaWindowError (q W : ℕ) (χ : DirichletCharacter ℂ q) (u : ℝ) : ℂ :=
  (∑ n ∈ Ioc ⌊u⌋₊ ⌊u + (W : ℝ)⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
      principalIndicator χ * (W : ℂ)
def integerLambdaError (q W t : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n ∈ natWindow t W,
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
      principalIndicator χ * (W : ℂ)
def primeWindowError (Y q W t : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n ∈ natWindow t W, (primeWeight Y n : ℂ) * χ (n : ZMod q)) -
    principalIndicator χ * (W : ℂ)
def primeWindowEnergy (Y q : ℕ) [NeZero q] : ℝ :=
  ∑ χ : DirichletCharacter ℂ q,
    ∑ t ∈ internalEndpoints Y (windowWidth Y q),
      ‖primeWindowError Y q (windowWidth Y q) t χ‖ ^ 2
def JointPrimeWindowEstimate : Prop :=
  ∀ B : ℝ, 3 ≤ B → ∃ K₁ : ℝ, 0 < K₁ ∧
    ∀ᶠ Y : ℕ in atTop, ∀ q : ℕ, ∀ (hq : 1 ≤ q), q ≤ N Y →
      letI : NeZero q := ⟨by omega⟩
      primeWindowEnergy Y q ≤
        K₁ * (q : ℝ) ^ 2 * H Y * (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-B - 1)
theorem H_eq (Y : ℕ) : H Y = (Y : ℝ) ^ (5009 / 45000 : ℝ) := by
  norm_num [H, Role03HarmanAdapter.bandScale, Role03HarmanAdapter.gamma]
theorem Q_eq (Y : ℕ) (B : ℝ) : Q Y B = ⌊(Real.log (Y : ℝ)) ^ B⌋₊ := rfl
theorem natWindow_eq_Ioc {t W : ℕ} (hW : W ≤ t) :
    natWindow t W = Ioc (t - W) t := by
  ext n
  simp only [natWindow, mem_Icc, mem_Ioc]
  omega
theorem natWindow_card {t W : ℕ} (hW : W ≤ t) :
    (natWindow t W).card = W := by
  rw [natWindow_eq_Ioc hW, Nat.card_Ioc]
  omega
theorem internal_window_in_band {Y W t n : ℕ}
    (ht : t ∈ internalEndpoints Y W) (hn : n ∈ natWindow t W) :
    Y < n ∧ n ≤ 2 * Y := by
  simp only [internalEndpoints, mem_Icc] at ht
  simp only [natWindow, mem_Icc] at hn
  omega
end
end GoldbachGRHSmall
end
section
open scoped BigOperators
namespace GoldbachGRHMeanSquare
theorem dirichlet_sum_zeroIncrement_relative
    (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {ι : Type*} (s : Finset ι) (ρ : ι → ℂ)
    (hstrip : ∀ i ∈ s, 0 < (ρ i).re ∧ (ρ i).re < 1)
    (hzero : ∀ i ∈ s, DirichletCharacter.LFunction χ (ρ i) = 0)
    {u θ : ℝ} (hu : 0 < u) (hθ : 0 ≤ θ) :
    (∑ i ∈ s, zeroIncrement (ρ i) u (θ * u)) =
      (Real.sqrt u : ℂ) *
        ∑ i ∈ s, zeroIncrement (ρ i) 1 θ * zeroPhase (ρ i).im (Real.log u) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hline : (ρ i).re = 1 / 2 :=
    hGRH q χ (ρ i) (hstrip i hi).1 (hstrip i hi).2 (hzero i hi)
  simpa only [zeroPhase, mul_assoc] using zeroIncrement_relative_eq_phase hline hu hθ
theorem dirichlet_normalized_zero_sum_interval_mean_square
    (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {ι : Type*} (s : Finset ι) (ρ : ι → ℂ)
    (hstrip : ∀ i ∈ s, 0 < (ρ i).re ∧ (ρ i).re < 1)
    (hzero : ∀ i ∈ s, DirichletCharacter.LFunction χ (ρ i) = 0)
    {θ A B M : ℝ} (hθ : 0 ≤ θ) (hAB : A ≤ B)
    (hlocal : ∀ t : ℝ,
      ((s.filter fun j => t ≤ (ρ j).im ∧ (ρ j).im ≤ t + 1).card : ℝ) ≤ M) :
    (∫ t in A..B,
      ‖(∑ i ∈ s, zeroIncrement (ρ i) (Real.exp t) (θ * Real.exp t)) /
        (Real.sqrt (Real.exp t) : ℂ)‖ ^ 2) ≤
      16 * (B - A + 5) * M * ∑ i ∈ s, ‖zeroIncrement (ρ i) 1 θ‖ ^ 2 := by
  have hpoint : ∀ t : ℝ,
      (∑ i ∈ s, zeroIncrement (ρ i) (Real.exp t) (θ * Real.exp t)) /
        (Real.sqrt (Real.exp t) : ℂ) =
      ∑ i ∈ s, zeroIncrement (ρ i) 1 θ * zeroPhase (ρ i).im t := by
    intro t
    rw [dirichlet_sum_zeroIncrement_relative hGRH χ s ρ hstrip hzero
      (Real.exp_pos _) hθ, Real.log_exp]
    have hs : (Real.sqrt (Real.exp t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Real.exp_pos _)).ne'
    exact mul_div_cancel_left₀ _ hs
  simp_rw [hpoint]
  exact integral_norm_sum_zeroPhase_sq_le_of_local_count s
    (fun i => zeroIncrement (ρ i) 1 θ) (fun i => (ρ i).im) hAB hlocal
theorem zeroOccurrence_interval_mean_square
    (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    {θ A B M : ℝ} (hθ : 0 ≤ θ) (hAB : A ≤ B)
    (hlocal : ∀ t : ℝ,
      ((Finset.univ.filter fun i : GoldbachGRHZeroFamily.ZeroOccurrence χ T =>
        t ≤ (GoldbachGRHZeroFamily.zeroValue i).im ∧
          (GoldbachGRHZeroFamily.zeroValue i).im ≤ t + 1).card : ℝ) ≤ M) :
    (∫ t in A..B,
      ‖(∑ i : GoldbachGRHZeroFamily.ZeroOccurrence χ T,
        zeroIncrement (GoldbachGRHZeroFamily.zeroValue i) (Real.exp t) (θ * Real.exp t)) /
        (Real.sqrt (Real.exp t) : ℂ)‖ ^ 2) ≤
      16 * (B - A + 5) * M *
        ∑ i : GoldbachGRHZeroFamily.ZeroOccurrence χ T,
          ‖zeroIncrement (GoldbachGRHZeroFamily.zeroValue i) 1 θ‖ ^ 2 := by
  classical
  apply dirichlet_normalized_zero_sum_interval_mean_square hGRH χ Finset.univ
    GoldbachGRHZeroFamily.zeroValue ?_ ?_ hθ hAB hlocal
  · intro i hi
    exact ⟨i.1.2.1, i.1.2.2.1⟩
  · intro i hi
    exact GoldbachGRHZeroFamily.zeroValue_zero i
end GoldbachGRHMeanSquare
end
section
open MeasureTheory
namespace GoldbachGRHMeanSquare
theorem norm_zeroIncrement_one_sq_le_kernel {ρ : ℂ} (hρ : ρ.re = 1 / 2)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖zeroIncrement ρ 1 θ‖ ^ 2 ≤ 10 * θ ^ 2 / (1 + (θ * ρ.im) ^ 2) := by
  have hρne : ρ ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hρ
    norm_num at hρ
  have hρnorm : 0 < ‖ρ‖ := norm_pos_iff.mpr hρne
  have hwidth : ‖zeroIncrement ρ 1 θ‖ ≤ θ := by
    simpa only [Real.sqrt_one, div_one] using
      norm_zeroIncrement_le_width hρ (by norm_num : (0 : ℝ) < 1) hθ
  have hsqrt : Real.sqrt (1 + θ) ≤ 2 := by
    have hs := Real.sq_sqrt (by linarith : 0 ≤ 1 + θ)
    nlinarith [Real.sqrt_nonneg (1 + θ)]
  have hinverse : ‖zeroIncrement ρ 1 θ‖ * ‖ρ‖ ≤ 3 := by
    have hi := norm_zeroIncrement_le_inverse_norm hρ (by norm_num : (0 : ℝ) < 1) hθ
    rw [Real.sqrt_one] at hi
    have hi' := (le_div_iff₀ hρnorm).mp hi
    linarith
  have him : ‖zeroIncrement ρ 1 θ‖ * |ρ.im| ≤ 3 :=
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm ρ) (norm_nonneg _)).trans hinverse
  have himsq : ‖zeroIncrement ρ 1 θ‖ ^ 2 * ρ.im ^ 2 ≤ 9 := by
    have hs := (sq_le_sq₀ (mul_nonneg (norm_nonneg (zeroIncrement ρ 1 θ))
      (abs_nonneg ρ.im)) (by norm_num : (0 : ℝ) ≤ 3)).mpr him
    simpa only [mul_pow, sq_abs, show (3 : ℝ) ^ 2 = 9 by norm_num] using hs
  have hwidthsq : ‖zeroIncrement ρ 1 θ‖ ^ 2 ≤ θ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hθ).mpr hwidth
  apply (le_div_iff₀ (by positivity : 0 < 1 + (θ * ρ.im) ^ 2)).mpr
  calc
    ‖zeroIncrement ρ 1 θ‖ ^ 2 * (1 + (θ * ρ.im) ^ 2) =
        ‖zeroIncrement ρ 1 θ‖ ^ 2 +
          θ ^ 2 * (‖zeroIncrement ρ 1 θ‖ ^ 2 * ρ.im ^ 2) := by ring
    _ ≤ θ ^ 2 + θ ^ 2 * 9 := add_le_add hwidthsq (mul_le_mul_of_nonneg_left himsq (sq_nonneg θ))
    _ = 10 * θ ^ 2 := by ring
theorem sum_norm_zeroIncrement_one_sq_le_of_local_count {ι : Type*}
    (s : Finset ι) (ρ : ι → ℂ)
    (hline : ∀ i ∈ s, (ρ i).re = 1 / 2)
    {θ M : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hlocal : ∀ t : ℝ,
      ((s.filter fun j => t ≤ (ρ j).im ∧ (ρ j).im ≤ t + 1).card : ℝ) ≤ M) :
    (∑ i ∈ s, ‖zeroIncrement (ρ i) 1 θ‖ ^ 2) ≤ 160 * M * θ := by
  have hk : (∑ i ∈ s, 1 / (1 + (θ * (ρ i).im) ^ 2)) ≤ 16 * M / θ := by
    calc
      _ ≤ 8 * (2 * M / θ) :=
        sum_kernel_le_of_unit_interval_count s (fun i => θ * (ρ i).im) (2 * M / θ)
          (scaled_unit_interval_count_le s (fun i => (ρ i).im) M hlocal hθ hθ1)
      _ = 16 * M / θ := by ring
  calc
    _ ≤ ∑ i ∈ s, 10 * θ ^ 2 / (1 + (θ * (ρ i).im) ^ 2) :=
      Finset.sum_le_sum fun i hi => norm_zeroIncrement_one_sq_le_kernel (hline i hi) hθ.le hθ1
    _ = 10 * θ ^ 2 * ∑ i ∈ s, 1 / (1 + (θ * (ρ i).im) ^ 2) := by
      simp only [Finset.mul_sum, div_eq_mul_inv, one_mul]
    _ ≤ 10 * θ ^ 2 * (16 * M / θ) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ = 160 * M * θ := by
      field_simp [hθ.ne']
      ring
theorem zeroOccurrence_coefficient_sq_sum_le
    (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    {θ M : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hlocal : ∀ t : ℝ,
      ((Finset.univ.filter fun i : GoldbachGRHZeroFamily.ZeroOccurrence χ T =>
        t ≤ (GoldbachGRHZeroFamily.zeroValue i).im ∧
          (GoldbachGRHZeroFamily.zeroValue i).im ≤ t + 1).card : ℝ) ≤ M) :
    (∑ i : GoldbachGRHZeroFamily.ZeroOccurrence χ T,
      ‖zeroIncrement (GoldbachGRHZeroFamily.zeroValue i) 1 θ‖ ^ 2) ≤ 160 * M * θ := by
  classical
  apply sum_norm_zeroIncrement_one_sq_le_of_local_count Finset.univ
    GoldbachGRHZeroFamily.zeroValue ?_ hθ hθ1 hlocal
  intro i hi
  exact GoldbachGRHZeroFamily.zeroValue_re_of_grh hGRH i
theorem zeroOccurrence_relative_interval_mean_square
    (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    {θ A B M : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hAB : A ≤ B)
    (hlocal : ∀ t : ℝ,
      ((Finset.univ.filter fun i : GoldbachGRHZeroFamily.ZeroOccurrence χ T =>
        t ≤ (GoldbachGRHZeroFamily.zeroValue i).im ∧
          (GoldbachGRHZeroFamily.zeroValue i).im ≤ t + 1).card : ℝ) ≤ M) :
    (∫ t in A..B,
      ‖(∑ i : GoldbachGRHZeroFamily.ZeroOccurrence χ T,
        zeroIncrement (GoldbachGRHZeroFamily.zeroValue i) (Real.exp t) (θ * Real.exp t)) /
        (Real.sqrt (Real.exp t) : ℂ)‖ ^ 2) ≤
      2560 * (B - A + 5) * M ^ 2 * θ := by
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (hlocal 0)
  have hlen : 0 ≤ B - A + 5 := by linarith
  calc
    _ ≤ 16 * (B - A + 5) * M *
        ∑ i : GoldbachGRHZeroFamily.ZeroOccurrence χ T,
          ‖zeroIncrement (GoldbachGRHZeroFamily.zeroValue i) 1 θ‖ ^ 2 :=
      zeroOccurrence_interval_mean_square hGRH χ T hθ.le hAB hlocal
    _ ≤ 16 * (B - A + 5) * M * (160 * M * θ) :=
      mul_le_mul_of_nonneg_left
        (zeroOccurrence_coefficient_sq_sum_le hGRH χ T hθ hθ1 hlocal) (by positivity)
    _ = 2560 * (B - A + 5) * M ^ 2 * θ := by ring
end GoldbachGRHMeanSquare
end
section
open MeasureTheory
namespace GoldbachGRHMeanSquare
theorem integral_norm_sq_le_log_normalized (F : ℝ → ℂ)
    (hcont : Continuous fun t : ℝ =>
      F (Real.exp t) / (Real.sqrt (Real.exp t) : ℂ))
    {Y : ℝ} (hY : 0 < Y) :
    (∫ u in Y..2 * Y, ‖F u‖ ^ 2) ≤
      4 * Y ^ 2 * (∫ t in Real.log Y..Real.log (2 * Y),
        ‖F (Real.exp t) / (Real.sqrt (Real.exp t) : ℂ)‖ ^ 2) := by
  have h2Y : 0 < 2 * Y := by positivity
  have hlog : Real.log Y ≤ Real.log (2 * Y) :=
    Real.log_le_log hY (by linarith)
  have hsubst :
      (∫ t in Real.log Y..Real.log (2 * Y), ‖F (Real.exp t)‖ ^ 2 * Real.exp t) =
        ∫ u in Y..2 * Y, ‖F u‖ ^ 2 := by
    have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := Real.log Y) (b := Real.log (2 * Y))
      (f := Real.exp) (f' := Real.exp) (g := fun u => ‖F u‖ ^ 2)
      Real.continuous_exp.continuousOn
      (fun t _ => Real.hasDerivAt_exp t) (fun t _ => (Real.exp_pos t).le)
    simpa only [Function.comp_apply, Real.exp_log hY, Real.exp_log h2Y] using hs
  have hweight (t : ℝ) :
      ‖F (Real.exp t)‖ ^ 2 * Real.exp t =
        (Real.exp t) ^ 2 * ‖F (Real.exp t) / (Real.sqrt (Real.exp t) : ℂ)‖ ^ 2 := by
    rw [norm_div, div_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.exp_pos t).le]
    field_simp [(Real.exp_pos t).ne']
  have he := hcont.norm.pow 2
  calc
    _ = ∫ t in Real.log Y..Real.log (2 * Y),
        (Real.exp t) ^ 2 * ‖F (Real.exp t) / (Real.sqrt (Real.exp t) : ℂ)‖ ^ 2 := by
      rw [← hsubst]
      apply intervalIntegral.integral_congr
      intro t ht
      exact hweight t
    _ ≤ ∫ t in Real.log Y..Real.log (2 * Y),
        4 * Y ^ 2 * ‖F (Real.exp t) / (Real.sqrt (Real.exp t) : ℂ)‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on (μ := volume) hlog
        (((Real.continuous_exp.pow 2).mul he).intervalIntegrable _ _)
        ((he.const_mul (4 * Y ^ 2)).intervalIntegrable _ _)
      intro t ht
      have het : Real.exp t ≤ 2 * Y := by
        calc
          _ ≤ Real.exp (Real.log (2 * Y)) := Real.exp_le_exp.mpr ht.2
          _ = 2 * Y := Real.exp_log h2Y
      have hetsq : (Real.exp t) ^ 2 ≤ 4 * Y ^ 2 := by
        calc
          _ ≤ (2 * Y) ^ 2 := (sq_le_sq₀ (Real.exp_pos t).le h2Y.le).mpr het
          _ = 4 * Y ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right hetsq (sq_nonneg _)
    _ = _ := intervalIntegral.integral_const_mul _ _
theorem sum_zeroIncrement_relative_exp_div_eq {ι : Type*}
    (s : Finset ι) (ρ : ι → ℂ) (hline : ∀ i ∈ s, (ρ i).re = 1 / 2)
    {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) :
    (∑ i ∈ s, zeroIncrement (ρ i) (Real.exp t) (θ * Real.exp t)) /
      (Real.sqrt (Real.exp t) : ℂ) =
        ∑ i ∈ s, zeroIncrement (ρ i) 1 θ * zeroPhase (ρ i).im t := by
  have hsum : (∑ i ∈ s, zeroIncrement (ρ i) (Real.exp t) (θ * Real.exp t)) =
      (Real.sqrt (Real.exp t) : ℂ) *
        ∑ i ∈ s, zeroIncrement (ρ i) 1 θ * zeroPhase (ρ i).im t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simpa only [zeroPhase, Real.log_exp, mul_assoc] using
      zeroIncrement_relative_eq_phase (hline i hi) (Real.exp_pos t) hθ
  rw [hsum]
  exact mul_div_cancel_left₀ _
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Real.exp_pos t)).ne')
theorem zeroOccurrence_relative_real_mean_square
    (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    {Y θ M : ℝ} (hY : 0 < Y) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hlocal : ∀ t : ℝ,
      ((Finset.univ.filter fun i : GoldbachGRHZeroFamily.ZeroOccurrence χ T =>
        t ≤ (GoldbachGRHZeroFamily.zeroValue i).im ∧
          (GoldbachGRHZeroFamily.zeroValue i).im ≤ t + 1).card : ℝ) ≤ M) :
    (∫ u in Y..2 * Y,
      ‖∑ i : GoldbachGRHZeroFamily.ZeroOccurrence χ T,
        zeroIncrement (GoldbachGRHZeroFamily.zeroValue i) u (θ * u)‖ ^ 2) ≤
      10240 * (Real.log 2 + 5) * Y ^ 2 * M ^ 2 * θ := by
  classical
  let F : ℝ → ℂ := fun u => ∑ i : GoldbachGRHZeroFamily.ZeroOccurrence χ T,
    zeroIncrement (GoldbachGRHZeroFamily.zeroValue i) u (θ * u)
  have hpoint (t : ℝ) :
      F (Real.exp t) / (Real.sqrt (Real.exp t) : ℂ) =
        ∑ i : GoldbachGRHZeroFamily.ZeroOccurrence χ T,
          zeroIncrement (GoldbachGRHZeroFamily.zeroValue i) 1 θ *
            zeroPhase (GoldbachGRHZeroFamily.zeroValue i).im t := by
    apply sum_zeroIncrement_relative_exp_div_eq Finset.univ
      GoldbachGRHZeroFamily.zeroValue ?_ hθ.le t
    intro i hi
    exact GoldbachGRHZeroFamily.zeroValue_re_of_grh hGRH i
  have hcont : Continuous fun t : ℝ =>
      F (Real.exp t) / (Real.sqrt (Real.exp t) : ℂ) := by
    simp_rw [hpoint]
    exact continuous_finsetSum Finset.univ fun i _ =>
      (continuous_zeroPhase (GoldbachGRHZeroFamily.zeroValue i).im).const_mul
        (zeroIncrement (GoldbachGRHZeroFamily.zeroValue i) 1 θ)
  have hlog : Real.log Y ≤ Real.log (2 * Y) :=
    Real.log_le_log hY (by linarith)
  calc
    _ ≤ 4 * Y ^ 2 * (∫ t in Real.log Y..Real.log (2 * Y),
        ‖F (Real.exp t) / (Real.sqrt (Real.exp t) : ℂ)‖ ^ 2) :=
      integral_norm_sq_le_log_normalized F hcont hY
    _ ≤ 4 * Y ^ 2 * (2560 * (Real.log (2 * Y) - Real.log Y + 5) * M ^ 2 * θ) :=
      mul_le_mul_of_nonneg_left
        (zeroOccurrence_relative_interval_mean_square hGRH χ T hθ hθ1 hlog hlocal)
        (by positivity)
    _ = 10240 * (Real.log 2 + 5) * Y ^ 2 * M ^ 2 * θ := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY.ne']
      ring
end GoldbachGRHMeanSquare
end
section
open MeasureTheory Finset GoldbachGRHZeroFamily
open scoped Classical
namespace GoldbachGRHMeanSquare
noncomputable section
def zeroPrimitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T u : ℝ) : ℂ :=
  ∑ i : ZeroOccurrence χ T, (u:ℂ)^zeroValue i/zeroValue i
theorem zeroPrimitive_diff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T u s : ℝ) :
    zeroPrimitive χ T (u+s)-zeroPrimitive χ T u =
      ∑ i : ZeroOccurrence χ T,zeroIncrement (zeroValue i) u s := by
  unfold zeroPrimitive zeroIncrement
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun i _ => (sub_div ..).symm
theorem fixed_zero_mean_square (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine) :
    ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T Y W : ℝ), 0≤T → 0<Y → 0<W → W≤Y →
      (∫ u in Y..2*Y, ‖∑ i : ZeroOccurrence χ T,zeroIncrement (zeroValue i) u W‖^2) ≤
        C*W*Y*(Real.log (2*(q:ℝ)*(T+3)))^2 := by
  obtain ⟨D,hD,hcount⟩ := GoldbachGRH.zeroOccurrence_unit_count_of_grh hGRH
  refine ⟨30*10240*(Real.log 2+5)*D^2,by positivity,?_⟩
  intro q inst χ T Y W hT hY hW hWY
  let M := D*Real.log (2*(q:ℝ)*(T+3))
  let B := 10240*(Real.log 2+5)*M^2
  have hc : Continuous (zeroPrimitive χ T) := by
    apply continuous_finsetSum
    intro i _
    apply Continuous.div_const
    exact Complex.continuous_ofReal_cpow_const (by rw [zeroValue_re_of_grh hGRH i];norm_num)
  have hr (Z : ℝ) (hZ : Z∈({Y,2*Y}:Set ℝ)) (θ : ℝ) (hθ : 0<θ) (ht : θ≤W/Y) :
      (∫ u in Z..2*Z, ‖zeroPrimitive χ T (u+θ*u)-zeroPrimitive χ T u‖^2) ≤ B*Z^2*θ := by
    have hz : 0<Z := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hZ
      rcases hZ with rfl|rfl <;> positivity
    have hθ1 := ht.trans ((div_le_one₀ hY).2 hWY)
    simp_rw [zeroPrimitive_diff]
    apply (zeroOccurrence_relative_real_mean_square hGRH χ T hz hθ hθ1 (hcount q χ T hT)).trans_eq
    dsimp only [B,M];ring
  have h := fixed_of_relative (zeroPrimitive χ T) hc hY hW hWY hr
  simp_rw [zeroPrimitive_diff] at h
  apply h.trans_eq
  dsimp only [B,M];ring
end
end GoldbachGRHMeanSquare
end
section
open MeasureTheory Set
open scoped Interval
namespace GoldbachGRHSmall
theorem intervalIntegrable_nat_floor_cell (F : ℕ → ℝ) (s : ℕ) :
    IntervalIntegrable (fun u : ℝ => F ⌊u⌋₊) volume (s : ℝ) ((s + 1 : ℕ) : ℝ) := by
  apply IntervalIntegrable.congr_uIoo (f := fun _ : ℝ => F s) intervalIntegrable_const
  rw [Set.uIoo_of_le (Nat.cast_le.mpr (Nat.le_succ s))]
  intro u hu
  have hu' : u ∈ Set.Ico (s : ℝ) ((s : ℝ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, Set.mem_Ico] using And.intro hu.1.le hu.2
  change F s = F ⌊u⌋₊
  rw [Nat.floor_eq_on_Ico s u hu']
theorem integral_nat_floor_cell (F : ℕ → ℝ) (s : ℕ) :
    (∫ u in (s : ℝ)..((s + 1 : ℕ) : ℝ), F ⌊u⌋₊) = F s := by
  calc
    (∫ u in (s : ℝ)..((s + 1 : ℕ) : ℝ), F ⌊u⌋₊)
        = ∫ _ in (s : ℝ)..((s + 1 : ℕ) : ℝ), F s := by
      apply intervalIntegral.integral_congr_Ioo_of_le (Nat.cast_le.mpr (Nat.le_succ s))
      intro u hu
      have hu' : u ∈ Set.Ico (s : ℝ) ((s : ℝ) + 1) := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, Set.mem_Ico] using And.intro hu.1.le hu.2
      change F ⌊u⌋₊ = F s
      rw [Nat.floor_eq_on_Ico s u hu']
    _ = F s := by simp
theorem intervalIntegrable_nat_floor (F : ℕ → ℝ) (a b : ℕ) :
    IntervalIntegrable (fun u : ℝ => F ⌊u⌋₊) volume (a : ℝ) (b : ℝ) := by
  rcases le_total a b with hab | hba
  · exact IntervalIntegrable.trans_iterate_Ico hab (fun k _ =>
      intervalIntegrable_nat_floor_cell F k)
  · exact (IntervalIntegrable.trans_iterate_Ico hba (fun k _ =>
      intervalIntegrable_nat_floor_cell F k)).symm
theorem integral_nat_floor_eq_sum (F : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∫ u in (a : ℝ)..(b : ℝ), F ⌊u⌋₊) = ∑ s ∈ Finset.Ico a b, F s := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun n : ℕ => (n : ℝ)) hab
    (fun k _ => intervalIntegrable_nat_floor_cell F k)]
  exact Finset.sum_congr rfl (fun k _ => integral_nat_floor_cell F k)
theorem intervalIntegrable_of_nat_floor_eq (f : ℝ → ℝ) (F : ℕ → ℝ)
    (h : ∀ u : ℝ, 0 ≤ u → f u = F ⌊u⌋₊) (a b : ℕ) :
    IntervalIntegrable f volume (a : ℝ) (b : ℝ) := by
  apply (intervalIntegrable_nat_floor F a b).congr_uIoo
  intro u hu
  have hu0 : 0 ≤ u :=
    (le_min (Nat.cast_nonneg a) (Nat.cast_nonneg b)).trans hu.1.le
  exact (h u hu0).symm
theorem integral_of_nat_floor_eq_sum (f : ℝ → ℝ) (F : ℕ → ℝ)
    (h : ∀ u : ℝ, 0 ≤ u → f u = F ⌊u⌋₊) {a b : ℕ} (hab : a ≤ b) :
    (∫ u in (a : ℝ)..(b : ℝ), f u) = ∑ s ∈ Finset.Ico a b, F s := by
  calc
    (∫ u in (a : ℝ)..(b : ℝ), f u)
        = ∫ u in (a : ℝ)..(b : ℝ), F ⌊u⌋₊ := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (Nat.cast_le.mpr hab)]
      intro u hu
      exact h u ((Nat.cast_nonneg a).trans hu.1)
    _ = ∑ s ∈ Finset.Ico a b, F s := integral_nat_floor_eq_sum F hab
theorem natWindow_add_width (s W : ℕ) :
    natWindow (s + W) W = Finset.Ioc s (s + W) := by
  rw [natWindow_eq_Ioc (Nat.le_add_left W s), Nat.add_sub_cancel]
theorem lambdaWindowError_eq_integer_floor (q W : ℕ)
    (χ : DirichletCharacter ℂ q) {u : ℝ} (hu : 0 ≤ u) :
    lambdaWindowError q W χ u = integerLambdaError q W (⌊u⌋₊ + W) χ := by
  simp only [lambdaWindowError, integerLambdaError, natWindow_add_width,
    Nat.floor_add_natCast hu]
theorem apDelta_eq_nat_floor (q W : ℕ) (b : (ZMod q)ˣ)
    {u : ℝ} (hu : 0 ≤ u) :
    apDelta q W b u = apDelta q W b (⌊u⌋₊ : ℝ) := by
  simp only [apDelta, psiAPReal, Nat.floor_add_natCast hu,
    Nat.floor_add_natCast (Nat.cast_nonneg ⌊u⌋₊), Nat.floor_natCast]
theorem intervalIntegrable_lambdaWindowError_sq (q W : ℕ)
    (χ : DirichletCharacter ℂ q) (a b : ℕ) :
    IntervalIntegrable (fun u : ℝ => ‖lambdaWindowError q W χ u‖ ^ 2)
      volume (a : ℝ) (b : ℝ) := by
  apply intervalIntegrable_of_nat_floor_eq _
    (fun s => ‖integerLambdaError q W (s + W) χ‖ ^ 2) _ a b
  intro u hu
  rw [lambdaWindowError_eq_integer_floor q W χ hu]
theorem intervalIntegrable_apDelta_sq (q W : ℕ) (b : (ZMod q)ˣ) (a c : ℕ) :
    IntervalIntegrable (fun u : ℝ => (apDelta q W b u) ^ 2)
      volume (a : ℝ) (c : ℝ) := by
  apply intervalIntegrable_of_nat_floor_eq _
    (fun s => (apDelta q W b (s : ℝ)) ^ 2) _ a c
  intro u hu
  rw [apDelta_eq_nat_floor q W b hu]
theorem intervalIntegrable_lambdaWindowError_sq_band (Y q W : ℕ)
    (χ : DirichletCharacter ℂ q) :
    IntervalIntegrable (fun u : ℝ => ‖lambdaWindowError q W χ u‖ ^ 2)
      volume (Y : ℝ) (2 * (Y : ℝ)) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    intervalIntegrable_lambdaWindowError_sq q W χ Y (2 * Y)
theorem intervalIntegrable_apDelta_sq_band (Y q W : ℕ) (b : (ZMod q)ˣ) :
    IntervalIntegrable (fun u : ℝ => (apDelta q W b u) ^ 2)
      volume (Y : ℝ) (2 * (Y : ℝ)) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    intervalIntegrable_apDelta_sq q W b Y (2 * Y)
theorem internal_integral_endpoint_cast (Y W : ℕ) (hW : W ≤ Y) :
    ((2 * Y - W + 1 : ℕ) : ℝ) = 2 * (Y : ℝ) - (W : ℝ) + 1 := by
  rw [Nat.cast_add, Nat.cast_sub (by omega : W ≤ 2 * Y)]
  norm_num
theorem sum_internalEndpoints_eq_shift (F : ℕ → ℝ) (Y W : ℕ) (hW : W ≤ Y) :
    ∑ t ∈ internalEndpoints Y W, F t =
      ∑ s ∈ Finset.Ico Y (2 * Y - W + 1), F (s + W) := by
  rw [Finset.sum_Ico_add']
  have hend : 2 * Y - W + 1 + W = 2 * Y + 1 := by omega
  rw [hend, Finset.Ico_add_one_right_eq_Icc]
  rfl
theorem sum_integerLambdaError_sq_eq_integral (Y q W : ℕ) (hW : W ≤ Y)
    (χ : DirichletCharacter ℂ q) :
    (∑ t ∈ internalEndpoints Y W, ‖integerLambdaError q W t χ‖ ^ 2) =
      ∫ u in (Y : ℝ)..(2 * (Y : ℝ) - (W : ℝ) + 1),
        ‖lambdaWindowError q W χ u‖ ^ 2 := by
  rw [sum_internalEndpoints_eq_shift _ Y W hW,
    ← internal_integral_endpoint_cast Y W hW]
  symm
  apply integral_of_nat_floor_eq_sum _
    (fun s => ‖integerLambdaError q W (s + W) χ‖ ^ 2) _ (by omega)
  intro u hu
  rw [lambdaWindowError_eq_integer_floor q W χ hu]
theorem sum_integerLambdaError_sq_le_integral (Y q W : ℕ)
    (hWpos : 1 ≤ W) (hW : W ≤ Y) (χ : DirichletCharacter ℂ q) :
    (∑ t ∈ internalEndpoints Y W, ‖integerLambdaError q W t χ‖ ^ 2) ≤
      ∫ u in (Y : ℝ)..(2 * (Y : ℝ)), ‖lambdaWindowError q W χ u‖ ^ 2 := by
  rw [sum_integerLambdaError_sq_eq_integral Y q W hW χ]
  apply intervalIntegral.integral_mono_interval le_rfl
  · have hW' : (W : ℝ) ≤ (Y : ℝ) := Nat.cast_le.mpr hW
    have hY' : 0 ≤ (Y : ℝ) := Nat.cast_nonneg Y
    linarith
  · have hW' : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hWpos
    linarith
  · exact Filter.Eventually.of_forall (fun u => sq_nonneg ‖lambdaWindowError q W χ u‖)
  · exact intervalIntegrable_lambdaWindowError_sq_band Y q W χ
end GoldbachGRHSmall
end
section
open MeasureTheory Set
open scoped Classical Interval

/- Explicit formula and contour estimates on a common height. -/
namespace GoldbachC2Contour
noncomputable section
open Complex GoldbachGRH GoldbachGRHContour GoldbachGRHZeroFamily GoldbachGRHRectKernel
open GoldbachGRHActualRectangle TernaryGoldbach.Explicit GoldbachGRHMeanSquare
def integrand {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (u : ℝ) (s : ℂ) : ℂ :=
  -logDeriv (DirichletCharacter.LFunction χ) s * (u:ℂ)^s/s
def vertical {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (T σ u : ℝ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t in -T..T,integrand χ u ((σ:ℂ)+(t:ℂ)*I)
def margin (d : ℕ) (X : ℝ) := (1/(40*primitiveZeroCountConstant+2))/Real.log ((d:ℝ)*X)
def separated {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (X T : ℝ) :=
  ∀ z : ℂ, 0<z.re → z.re<1 → DirichletCharacter.LFunction χ z=0 → margin d X ≤ abs (T-abs z.im)
private def horizontalCost : ℝ := 3*Real.exp 1*(allHeightLogDerivativeConstant+4)
def endpointCost : ℝ := 513+2*horizontalCost
private theorem horizontal {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive)
    {X T u : ℝ} (hX : 2≤X) (hT : X≤|T|) (hT' : |T|≤2*X) (hu : 2≤u) (huX : u≤X)
    (hs : separated χ X |T|) :
    ‖∫ σ in (1/4:ℝ)..perronAbscissa u,integrand χ u ((σ:ℂ)+(T:ℂ)*I)‖ ≤
      horizontalCost*(Real.log ((d:ℝ)*X))^2 := by
  have hab := perronAbscissa_bounds hu
  have hpos : 0 < abs T := by linarith
  have hC : 0≤allHeightLogDerivativeConstant+4 := by linarith [allHeightLogDerivativeConstant_pos]
  let L := Real.log ((d:ℝ)*X)
  have hb (σ : ℝ) (hσ : σ∈Ι (1/4:ℝ) (perronAbscissa u)) :
      ‖integrand χ u ((σ:ℂ)+(T:ℂ)*I)‖ ≤ ((allHeightLogDerivativeConstant+4)*L^2)*Real.exp 1 := by
    rw [uIoc_of_le (by linarith),mem_Ioc] at hσ
    have h₁ := norm_logDeriv_LFunction_horizontal_le χ hp hX hT hT' (by linarith : -(1/2:ℝ)≤σ)
      (by linarith : σ≤3) hs
    have h₂ := norm_horizontal_perron_kernel_le hu hpos hσ.2
    have h₃ : Real.exp 1*u/|T| ≤ Real.exp 1 := (div_le_iff₀ hpos).mpr
      (mul_le_mul_of_nonneg_left (huX.trans hT) (Real.exp_pos _).le)
    rw [integrand,mul_div_assoc,norm_mul,norm_neg]
    exact mul_le_mul h₁ (h₂.trans h₃) (norm_nonneg _) (mul_nonneg hC (sq_nonneg _))
  have hlen : |perronAbscissa u-1/4|≤3 := by rw [abs_of_nonneg (by linarith)];linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  apply h.trans
  calc
    _ ≤ ((allHeightLogDerivativeConstant+4)*L^2*Real.exp 1)*3 :=
      mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = _ := by unfold horizontalCost;dsimp only [L];ring
theorem shared_height (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive)
    (Y : ℕ) (hY : 2≤Y) :
    ∃ T : ℝ, 3*(Y:ℝ)≤T ∧ T≤6*(Y:ℝ) ∧ separated χ (3*(Y:ℝ)) T ∧
      ∀ u : ℕ,Y≤u → u≤3*Y →
      ‖psiChar u χ-charMain u χ+zeroPrimitive χ T u-vertical χ T (1/4) u‖ ≤
        endpointCost*(Real.log ((d:ℝ)*(3*Y)))^2 := by
  let X := 3*(Y:ℝ)
  have hX : 2≤X := by
    dsimp [X]
    have h : (2:ℝ)≤Y := by exact_mod_cast hY
    linarith
  obtain ⟨T,hT,ht,hs⟩ := uniform_primitive_good_heights_of_grh hGRH d χ hp X hX
  have hs' : separated χ X T := hs
  have hpos : 0<T := by linarith
  refine ⟨T,hT,by dsimp only [X] at ht;linarith,hs,?_⟩
  intro u hlo hhi
  have hu : (2:ℝ)≤u := by exact_mod_cast hY.trans hlo
  have huX : (u:ℝ)≤X := by dsimp only [X];exact_mod_cast hhi
  have hc := perronAbscissa_bounds hu
  have hbd := quarter_noZerosOnSides_of_separation hGRH χ hp hX hT hc.1 hs
  have hrect := rectInt_neg_logDeriv_LFunction hGRH χ hc.1 hc.2 hpos (by linarith : (0:ℝ)<u) hbd
  let F := integrand χ (u:ℝ)
  let B := ∫ σ : ℝ in (1/4:ℝ)..perronAbscissa u,F ((σ:ℂ)+((-T:ℝ):ℂ)*I)
  let A := ∫ σ : ℝ in (1/4:ℝ)..perronAbscissa u,F ((σ:ℂ)+(T:ℂ)*I)
  let R := ∫ t : ℝ in -T..T,F ((perronAbscissa u:ℂ)+(t:ℂ)*I)
  let V := ∫ t : ℝ in -T..T,F ((1/4:ℂ)+(t:ℂ)*I)
  have rect : B-A+I*R-I*V=2*(Real.pi:ℂ)*I*(charMain u χ-zeroPrimitive χ T u) := by
    dsimp [rectInt,leftCorner,rightCorner] at hrect
    norm_num [perronKernel,←mul_div_assoc] at hrect
    simpa only [B,A,R,V,F,integrand,charMain,zeroPrimitive,ofReal_neg,neg_mul,ofReal_natCast] using hrect
  have hh : B-A+I*(R-V)-I*0=2*(Real.pi:ℂ)*I*(charMain u χ-zeroPrimitive χ T u) := by
    rw [mul_zero,sub_zero,mul_sub];linear_combination rect
  have hcst := norm_right_minus_residue_le hh
  let L := Real.log ((d:ℝ)*X)
  have hplus : ‖A‖ ≤ horizontalCost*L^2 := horizontal χ hp hX
    (by simpa only [abs_of_pos hpos] using hT) (by simpa only [abs_of_pos hpos] using ht) hu huX
    (by simpa only [abs_of_pos hpos] using hs')
  have hminus : ‖B‖ ≤ horizontalCost*L^2 := horizontal χ hp hX
    (by simpa only [abs_neg,abs_of_pos hpos] using hT) (by simpa only [abs_neg,abs_of_pos hpos] using ht)
    hu huX (by simpa only [abs_neg,abs_of_pos hpos] using hs')
  have hir : perronIntegral u χ T-vertical χ T (1/4) u-(charMain u χ-zeroPrimitive χ T u) =
      (2*(Real.pi:ℂ))⁻¹*(R-V)-(charMain u χ-zeroPrimitive χ T u) := by
    dsimp [perronIntegral,vertical,R,V,F,integrand];push_cast;ring
  have herr := norm_psiCharHalf_sub_perronIntegral_le_512 u χ (hY.trans hlo) (huX.trans hT)
  have hhalf := norm_psiChar_sub_half_le u χ
  have hlog : Real.log u ≤ L := by
    have hq : (1:ℝ)≤d := by exact_mod_cast (NeZero.one_le : 1≤d)
    exact Real.log_le_log (by linarith) (huX.trans (le_mul_of_one_le_left (by linarith) hq))
  have hloglo : 1/2≤Real.log (u:ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (x:=(2:ℝ)) (by norm_num)
    norm_num at h
    exact h.trans (Real.log_le_log (by norm_num) hu)
  have hsq := pow_le_pow_left₀ (Real.log_natCast_nonneg u) hlog 2
  have hsmall : Real.log (u:ℝ)/2 ≤ L^2 := by
    have := mul_le_mul_of_nonneg_right hloglo (Real.log_natCast_nonneg u)
    nlinarith only [this,hsq]
  calc
    _ = ‖(psiChar u χ-psiCharHalf u χ)+(psiCharHalf u χ-perronIntegral u χ T)+
        (perronIntegral u χ T-vertical χ T (1/4) u-(charMain u χ-zeroPrimitive χ T u))‖ := by congr 1;abel
    _ ≤ (‖psiChar u χ-psiCharHalf u χ‖+‖psiCharHalf u χ-perronIntegral u χ T‖)+
        ‖perronIntegral u χ T-vertical χ T (1/4) u-(charMain u χ-zeroPrimitive χ T u)‖ := by
      exact (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
    _ ≤ _ := by
      rw [hir];simp only [norm_zero,add_zero] at hcst
      change _ ≤ endpointCost*L^2
      unfold endpointCost
      linarith only [hcst,hplus,hminus,herr,hhalf,hsmall,hsq]
end
end GoldbachC2Contour
end
section
open MeasureTheory Finset GoldbachGRH GoldbachGRHSmall GoldbachGRHMeanSquare
open scoped Classical
namespace GoldbachC2Contour
noncomputable section
def arithmeticIncrement {q : ℕ} (χ : DirichletCharacter ℂ q) (W n : ℕ) :=
  (psiChar (n+W) χ-charMain (n+W) χ)-(psiChar n χ-charMain n χ)
theorem actual_floor {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℕ) {u : ℝ} (hu : 0≤u) :
    lambdaWindowError q W χ u=arithmeticIncrement χ W ⌊u⌋₊ := by
  let n := ⌊u⌋₊
  have hI : Ioc n (n+W)=Ico (n+1) (n+W+1) := by ext k;simp only [mem_Ioc,mem_Ico];omega
  have s := sum_range_add_sum_Ico (fun k : ℕ => (ArithmeticFunction.vonMangoldt k:ℂ)*χ k)
    (show n+1≤n+W+1 by omega)
  rw [←hI] at s
  unfold lambdaWindowError arithmeticIncrement psiChar charMain principalIndicator
  rw [Nat.floor_add_natCast hu]
  change (∑ k∈Ioc n (n+W),_)-_ = (_-_)-(_-_)
  by_cases h : χ=1
  · simp only [ite_eq_left h,one_mul,Nat.cast_add]
    linear_combination s
  · simp only [ite_eq_right h,zero_mul,sub_zero]
    linear_combination s
end
end GoldbachC2Contour
end
section
open Complex Metric Set Filter MeromorphicOn
open scoped BigOperators Topology
namespace GoldbachC2Contour
noncomputable section
open GoldbachGRHZeroFamily GoldbachGRHContour
theorem moving_log_ratio (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (t σ : ℝ) (hσ : 0<σ) (hσq : σ≤1/4) :
    ‖logDeriv (poleRemovedL χ) ((σ:ℂ)+(t:ℂ)*I)‖ ≤
      (σ⁻¹/Real.log 2+24/5)*Real.log (polynomialDiskBound N t/‖poleRemovedL χ (2+(t:ℂ)*I)‖) := by
  classical
  let f := poleRemovedL χ
  let c : ℂ := 2 + (t : ℂ) * I
  let s : ℂ := (σ:ℂ) + (t : ℂ) * I
  let B := polynomialDiskBound N t
  let L := Real.log (B / ‖f c‖)
  let Z := TernaryGoldbach.Explicit.zerosIn f c 10 5
  let m : ℂ → ℕ := fun ρ ↦ (TernaryGoldbach.Explicit.divB f c 10 ρ).toNat
  have hf : Differentiable ℂ f := differentiable_poleRemovedL χ
  have hcpos : 0 < ‖f c‖ := by
    have := norm_poleRemovedL_center_ge_half χ t
    dsimp only [f, c]
    linarith
  have hfc : f c ≠ 0 := norm_pos_iff.mp hcpos
  have hbound : ∀ z ∈ closedBall c 10, ‖f z‖ ≤ B :=
    fun z hz ↦ norm_poleRemovedL_le_polynomialDiskBound χ hprim t hz
  have hBc : ‖f c‖ < B := norm_poleRemovedL_center_lt_polynomialDiskBound χ hprim t
  have distZero (z : ℂ) (hz : f z=0) : σ ≤ ‖s-z‖ := by
    have hr := Complex.abs_re_le_norm (s-z)
    have he : (s-z).re=σ-z.re := by simp [s]
    rw [he] at hr
    rcases poleRemovedL_zero_re_cases hGRH χ hz with h|h
    · exact (by linarith : σ≤σ-z.re).trans ((le_abs_self _).trans hr)
    · exact (by linarith : σ ≤ -(σ-z.re)).trans ((neg_le_abs _).trans hr)
  have hfs : f s ≠ 0 := by
    intro hz
    have h:=distZero s hz
    rw [sub_self,norm_zero] at h
    linarith
  have hs : s ∈ closedBall c (10 / 4 : ℝ) := by
    rw [mem_closedBall, dist_eq_norm]
    have heq : s-c=((σ-2:ℝ):ℂ) := by dsimp [s,c];push_cast;ring
    rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    linarith
  have hland := TernaryGoldbach.Explicit.landau hf hfc (by norm_num : (0 : ℝ) < 10)
    hbound hBc hs hfs
  rw [show (10 : ℝ) / 2 = 5 by norm_num] at hland
  have hj := AnalyticOnNhd.sum_divisor_le (c := c) (r := (5 : ℝ)) (R := (10 : ℝ))
    (M := B) (f := f) (by norm_num) (by norm_num) (one_le_polynomialDiskBound t)
    (fun z _ ↦ hf.analyticAt z) hfc
    (fun z hz ↦ hbound z (sphere_subset_closedBall (by simpa using hz)))
  rw [show (10 : ℝ) / 5 = 2 by norm_num] at hj
  have hcount : ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) ≤ L / Real.log 2 :=
    (TernaryGoldbach.Explicit.sum_zerosIn_le (c := c) (R := (10 : ℝ)) (r := (5 : ℝ))
      hf (by norm_num) (by norm_num)).trans hj
  have hterm (ρ : ℂ) (hρ : ρ ∈ Z) : ‖(m ρ : ℂ) / (s - ρ)‖ ≤ σ⁻¹ * (m ρ : ℝ) := by
    have hzero : f ρ = 0 := TernaryGoldbach.Explicit.eq_zero_of_mem_zerosIn hf hρ
    have hinv : ‖s-ρ‖⁻¹ ≤ σ⁻¹ := inv_anti₀ hσ (distZero ρ hzero)
    rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
    calc (m ρ : ℝ) * ‖s - ρ‖⁻¹ ≤ (m ρ : ℝ) * σ⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
      _ = _ := by ring
  have hsum : ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ σ⁻¹ * (L / Real.log 2) := by
    calc
      _ ≤ ∑ ρ ∈ Z, ‖(m ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, σ⁻¹ * (m ρ : ℝ) := Finset.sum_le_sum hterm
      _ = σ⁻¹ * ((∑ ρ ∈ Z, m ρ : ℕ) : ℝ) := by rw [Nat.cast_sum, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount (inv_nonneg.mpr hσ.le)
  calc
    _ = ‖(logDeriv f s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)) +
        ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ := by rw [sub_add_cancel]
    _ ≤ ‖logDeriv f s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ +
        ‖∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ := norm_add_le _ _
    _ ≤ 48 * L / 10 + σ⁻¹ * (L / Real.log 2) := add_le_add hland hsum
    _ = _ := by dsimp [L, B, f, c]; ring
end
end GoldbachC2Contour
end
section
open MeasureTheory Set Complex GoldbachGRHContour GoldbachGRHZeroFamily GoldbachGRHRectKernel
open scoped Classical Interval
namespace GoldbachC2Contour
noncomputable section
def budgetLog (d : ℕ) (X : ℝ) := 4+Real.log ((d:ℝ)*X)
def verticalCost : ℝ := 12*(192*(1/Real.log 2+5)+2)*Real.exp 1
theorem budgetLog_four {d : ℕ} [NeZero d] {X : ℝ} (hX : 1≤X) : 4≤budgetLog d X := by
  have hq : (1:ℝ)≤d := by exact_mod_cast (NeZero.one_le : 1≤d)
  exact le_add_of_nonneg_right (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq hX))
theorem thin_logDeriv (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive)
    {X t : ℝ} (hX : 3≤X) (ht : |t|≤2*X) :
    let L := budgetLog d X
    ‖logDeriv (DirichletCharacter.LFunction χ) ((L⁻¹:ℝ)+(t:ℂ)*I)‖ ≤
        (192*(1/Real.log 2+5)+2)*L^2 := by
  intro L
  have hL : 4≤L := budgetLog_four (by linarith)
  have hl : 0<L := by linarith
  let σ := L⁻¹
  have hσ : 0<σ := inv_pos.mpr hl
  have hqtr : σ≤1/4 := by simpa only [σ,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hL
  let z : ℂ := (σ:ℂ)+(t:ℂ)*I
  have hzre : z.re=σ := by simp [z]
  have hz1 : z≠1 := by intro he;rw [he] at hzre;norm_num at hzre;linarith
  have hne : poleRemovedL χ z≠0 := by
    intro he
    rcases poleRemovedL_zero_re_cases hGRH χ he with h|h <;> rw [hzre] at h <;> linarith
  have hh := norm_logDeriv_LFunction_le_poleRemoved χ hz1 ((poleRemovedL_eq_zero_iff χ hz1).not.mp hne)
  have hnear : ‖(z-1)⁻¹‖ ≤ 2 := by
    have ha := Complex.abs_re_le_norm (z-1)
    rw [Complex.sub_re,hzre,Complex.one_re] at ha
    have hdist := (neg_le_abs (σ-1)).trans ha
    have hhalf : 1/2≤‖z-1‖ := by linarith
    simpa only [norm_inv] using (by convert inv_anti₀ (by norm_num : (0:ℝ)<1/2) hhalf using 1;norm_num : ‖z-1‖⁻¹≤2)
  have hratio := moving_log_ratio hGRH χ hp t σ hσ hqtr
  have hg := log_polynomialDiskBound_ratio_le χ (u:=X) (t:=t) (by linarith) ht
  have hlog : Real.log ((d:ℝ)*X)≤L := by dsimp [L,budgetLog];linarith
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : σ⁻¹/Real.log 2+24/5 ≤ (1/Real.log 2+5)*L := by
    dsimp only [σ];rw [inv_inv]; field_simp [hlog2.ne'];nlinarith only [hL,hlog2,mul_le_mul_of_nonneg_right hL hlog2.le]
  have hpos : 0 ≤ σ⁻¹/Real.log 2+24/5 := by positivity
  have hL2 : 2 ≤ 2*L^2 := by nlinarith only [hL,sq_nonneg (L-2)]
  apply hh.trans
  calc
    _ ≤ (σ⁻¹/Real.log 2+24/5)*(192*L)+2 := add_le_add
      (hratio.trans (mul_le_mul_of_nonneg_left (by linarith only [hg,hlog,hl] : _ ≤ 192*L) hpos)) hnear
    _ ≤ ((1/Real.log 2+5)*L)*(192*L)+2*L^2 := add_le_add
      (mul_le_mul_of_nonneg_right hcoef (by positivity)) hL2
    _ = _ := by ring
private theorem inv_weight_integral {T σ : ℝ} (hT : 0≤T) (hs : 0<σ) :
    (∫ t in -T..T,1/(σ+|t|)) = 2*Real.log (T/σ+1) := by
  have h := intervalIntegral.integral_comp_div (a:=-T) (b:=T) (fun t : ℝ => 1/(1+|t|)) hs.ne'
  rw [neg_div,integral_one_div_one_add_abs (div_nonneg hT hs.le),smul_eq_mul] at h
  have eqn : (fun t : ℝ => 1/(1+|t/σ|))=fun t => σ*(1/(σ+|t|)) := by
    funext t
    rw [abs_div,abs_of_pos hs]
    field_simp
  rw [eqn,intervalIntegral.integral_const_mul] at h
  exact mul_left_cancel₀ hs.ne' h
theorem thin_vertical_bound (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive)
    {X T u : ℝ} (hX : 3≤X) (hT : 0≤T) (ht : T≤2*X) (hu : 2≤u) (hux : u≤X) :
    ‖vertical χ T (budgetLog d X)⁻¹ u‖ ≤ verticalCost*(budgetLog d X)^3 := by
  let L := budgetLog d X
  let σ := L⁻¹
  let A := 192*(1/Real.log 2+5)+2
  have hL : 4≤L := budgetLog_four (by linarith)
  have hl : 0<L := by linarith
  have hs : 0<σ := inv_pos.mpr hl
  have hd : (1:ℝ)≤d := by exact_mod_cast (NeZero.one_le : 1≤d)
  have hx : 0<X := by linarith
  have hu' : 0<u := by linarith
  have hQP := le_mul_of_one_le_left hx.le hd
  have hlogD : Real.log ((d:ℝ)*X)≤L := by dsimp [L,budgetLog];linarith
  have hpow : u^σ≤Real.exp 1 := by
    rw [Real.rpow_def_of_pos hu']
    apply Real.exp_le_exp.mpr
    have h := (Real.log_le_log hu' (hux.trans hQP)).trans hlogD
    change Real.log u*L⁻¹≤1
    rwa [←div_eq_mul_inv,div_le_one₀ hl]
  have hA : 0<A := by dsimp [A];positivity
  let K := 2*A*L^2*Real.exp 1
  have hK : 0≤K := by dsimp [K];positivity
  have point (t : ℝ) (ht' : t∈Ioc (-T) T) :
      ‖integrand χ u ((σ:ℂ)+(t:ℂ)*I)‖ ≤ K*(1/(σ+|t|)) := by
    let z : ℂ := (σ:ℂ)+(t:ℂ)*I
    have hre : z.re=σ := by simp [z]
    have him : z.im=t := by simp [z]
    have h1 := Complex.abs_re_le_norm z
    have h2 := Complex.abs_im_le_norm z
    rw [hre,abs_of_pos hs] at h1
    rw [him] at h2
    have hn := hs.trans_le h1
    have hxpow := Complex.norm_cpow_eq_rpow_re_of_pos hu' z
    rw [hre] at hxpow
    have htT := (abs_le.mpr ⟨ht'.1.le,ht'.2⟩).trans ht
    have hh := thin_logDeriv hGRH χ hp hX htT
    change ‖logDeriv (DirichletCharacter.LFunction χ) z‖≤A*L^2 at hh
    change ‖-logDeriv (DirichletCharacter.LFunction χ) z*(u:ℂ)^z/z‖≤_
    rw [norm_div,norm_mul,norm_neg,hxpow]
    have hnum := mul_le_mul hh hpow (Real.rpow_nonneg hu'.le _) (by positivity)
    have hi : 1/‖z‖ ≤ 2*(1/(σ+|t|)) := by
      have hp' : 0<σ+|t| := by positivity
      rw [←div_eq_mul_one_div,div_le_div_iff₀ hn hp'];linarith
    calc
      _ ≤ (A*L^2*Real.exp 1)*(1/‖z‖) := by rw [←div_eq_mul_one_div];exact div_le_div_of_nonneg_right hnum hn.le
      _ ≤ _ := by dsimp only [K];nlinarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg (mul_nonneg hA.le (sq_nonneg L)) (Real.exp_pos 1).le)]
  have cont : Continuous (fun t : ℝ => K*(1/(σ+|t|))) :=
    continuous_const.mul (continuous_const.div (continuous_const.add continuous_abs) (fun t => (add_pos_of_pos_of_nonneg hs (abs_nonneg t)).ne'))
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (by linarith : -T≤T)
    (Filter.Eventually.of_forall point) (cont.intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul,inv_weight_integral hT hs] at hnorm
  have hlog : Real.log (T/σ+1) ≤ 3*L := by
    have htx : T+1 ≤ ((d:ℝ)*X)^2 := by nlinarith only [ht,hX,hQP,sq_nonneg ((d:ℝ)*X-2)]
    have hsum : T/σ+1 ≤ ((d:ℝ)*X)^2*L := by
      dsimp [σ];rw [div_inv_eq_mul]
      nlinarith only [mul_le_mul_of_nonneg_right htx hl.le,hL]
    have h := Real.log_le_log (by positivity : 0<T/σ+1) hsum
    rw [Real.log_mul (by positivity) hl.ne',Real.log_pow] at h
    nlinarith only [h,Real.log_le_sub_one_of_pos hl,hlogD]
  have hpi : ‖(2*(Real.pi:ℂ))⁻¹‖≤1 := by
    rw [norm_inv,norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg Real.pi_pos.le]
    apply inv_le_one_of_one_le₀;linarith [Real.pi_gt_three]
  rw [vertical,norm_mul]
  calc
    _ ≤ K*(2*Real.log (T/σ+1)) := (mul_le_of_le_one_left (norm_nonneg _) hpi).trans hnorm
    _ ≤ K*(2*(3*L)) := mul_le_mul_of_nonneg_left (by linarith only [hlog]) hK
    _ = _ := by dsimp [K,A,verticalCost,L];ring
end
end GoldbachC2Contour
end
section
open Set Complex GoldbachGRHContour GoldbachGRHZeroFamily
open scoped Interval Classical
namespace GoldbachC2Contour
noncomputable section
private theorem short_horizontal {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive)
    {X T u a : ℝ} (hX : 3≤X) (hT : X≤|T|) (ht : |T|≤2*X) (hu : 2≤u) (hux : u≤X)
    (hs : separated χ X |T|) (ha : 0<a) (ha' : a≤1/4) :
    ‖∫ v in a..(1/4:ℝ),integrand χ u ((v:ℂ)+(T:ℂ)*I)‖ ≤
      (allHeightLogDerivativeConstant+4)*(Real.log ((d:ℝ)*X))^2*Real.exp 1 := by
  let C := (allHeightLogDerivativeConstant+4)*(Real.log ((d:ℝ)*X))^2*Real.exp 1
  have hC₁ : 0≤allHeightLogDerivativeConstant+4 := by linarith [allHeightLogDerivativeConstant_pos]
  have hC : 0≤C := by dsimp [C];positivity
  have hpos : 0 < abs T := by linarith
  have hrow (v : ℝ) (hv : v∈Ι a (1/4:ℝ)) : ‖integrand χ u ((v:ℂ)+(T:ℂ)*I)‖≤C := by
    rw [uIoc_of_le ha',mem_Ioc] at hv
    obtain ⟨hc,_⟩ := perronAbscissa_bounds hu
    have hb := norm_logDeriv_LFunction_horizontal_le χ hp (by linarith : 2≤X) hT ht
      (by linarith only [hv.1,ha] : -(1/2:ℝ)≤v) (by linarith only [hv.2] : v≤3) hs
    have hk := norm_horizontal_perron_kernel_le hu hpos (by linarith only [hc,hv.2] : v≤perronAbscissa u)
    have hdiv : Real.exp 1*u/|T| ≤ Real.exp 1 := (div_le_iff₀ hpos).mpr
      (mul_le_mul_of_nonneg_left (hux.trans hT) (Real.exp_pos _).le)
    rw [integrand,mul_div_assoc,norm_mul,norm_neg]
    exact mul_le_mul hb (hk.trans hdiv) (norm_nonneg _) (mul_nonneg hC₁ (sq_nonneg _))
  have hlen : |1/4-a|≤1 := by rw [abs_of_nonneg (by linarith)];linarith
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hrow).trans (mul_le_of_le_one_right hC hlen)
theorem quarter_bound (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive)
    {X T u : ℝ} (hX : 3≤X) (hT : X≤T) (ht : T≤2*X) (hu : 2≤u) (hux : u≤X)
    (hs : separated χ X T) :
    ‖vertical χ T (1/4) u‖ ≤
      (verticalCost+2*(allHeightLogDerivativeConstant+4)*Real.exp 1)*(budgetLog d X)^3 := by
  let L := budgetLog d X
  let a := L⁻¹
  have hL : 4≤L := budgetLog_four (by linarith)
  have h₁ : 0<L := by linarith
  have ha : 0<a := inv_pos.mpr h₁
  have hlr : a≤1/4 := by simpa only [a,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) hL
  let z : ℂ := (a:ℂ)+((-T:ℝ):ℂ)*I
  let w : ℂ := (1/4:ℂ)+(T:ℂ)*I
  let F := integrand χ u
  have diff : DifferentiableOn ℂ F ([[z.re,w.re]] ×ℂ [[z.im,w.im]]) := by
    intro s h
    have hr : s.re∈Icc a (1/4:ℝ) := by
      rw [←uIcc_of_le hlr]
      simpa [z,w] using (mem_reProdIm.mp h).1
    have hs0 : 0<s.re := ha.trans_le hr.1
    have hs1 : s≠1 := by intro he;rw [he] at hr;norm_num at hr
    have hfn : DirichletCharacter.LFunction χ s≠0 := by
      intro he
      have hh := hGRH d χ s hs0 (by linarith only [hr.2]) he
      linarith only [hr.2,hh]
    have han := analyticOnNhd_LFunction_compl_one χ s hs1
    have hlog : DifferentiableAt ℂ (logDeriv (DirichletCharacter.LFunction χ)) s := (han.deriv.div han hfn).differentiableAt
    have hsn : s≠0 := by intro he;rw [he] at hs0;norm_num at hs0
    have hup : (u:ℂ)≠0 := ofReal_ne_zero.mpr (by linarith)
    exact ((hlog.neg.mul (differentiableAt_id.const_cpow (Or.inl hup))).div differentiableAt_id hsn).differentiableWithinAt
  let B := ∫ v in a..(1/4:ℝ),F ((v:ℂ)+((-T:ℝ):ℂ)*I)
  let A := ∫ v in a..(1/4:ℝ),F ((v:ℂ)+(T:ℂ)*I)
  let V := fun (s : ℝ) => ∫ t in -T..T,F ((s:ℂ)+(t:ℂ)*I)
  have hb := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w diff
  have rect : B-A+I*(V (1/4)-V a)-I*0=2*(Real.pi:ℂ)*I*0 := by
    have h : B-A+I*V (1/4)-I*V a=0 := by simpa [z,w,B,A,V,smul_eq_mul] using hb
    rw [mul_zero,mul_zero,sub_zero,mul_sub];linear_combination h
  have hdiff := norm_right_minus_residue_le rect
  simp only [sub_zero,norm_zero,add_zero] at hdiff
  have hd : ‖vertical χ T (1/4) u-vertical χ T a u‖ ≤ ‖B‖+‖A‖ := by
    simpa only [vertical,V,F,mul_sub] using hdiff
  have htpos : 0<T := by linarith
  let D := (allHeightLogDerivativeConstant+4)*Real.exp 1
  have hD : 0≤D := mul_nonneg (by linarith [allHeightLogDerivativeConstant_pos]) (Real.exp_pos _).le
  have hplus := short_horizontal χ hp hX (by simpa only [abs_of_pos htpos] using hT)
    (by simpa only [abs_of_pos htpos] using ht) hu hux (T:=T) (by simpa only [abs_of_pos htpos] using hs) ha hlr
  have hminus := short_horizontal χ hp hX (by simpa only [abs_neg,abs_of_pos htpos] using hT)
    (by simpa only [abs_neg,abs_of_pos htpos] using ht) hu hux (T:=-T) (by simpa only [abs_neg,abs_of_pos htpos] using hs) ha hlr
  have hthin := thin_vertical_bound hGRH χ hp hX htpos.le ht hu hux
  have hlog : 0≤Real.log ((d:ℝ)*X) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (NeZero.one_le : 1≤d)) (by linarith))
  have hsq := pow_le_pow_left₀ hlog (show Real.log ((d:ℝ)*X)≤L by dsimp [L,budgetLog];linarith) 2
  have hcube : (Real.log ((d:ℝ)*X))^2≤L^3 := hsq.trans (by nlinarith only [mul_le_mul_of_nonneg_right (show 1≤L by linarith) (sq_nonneg L)])
  have hbound : ‖B‖+‖A‖ ≤ 2*D*L^3 := by
    change ‖B‖≤(allHeightLogDerivativeConstant+4)*(Real.log ((d:ℝ)*X))^2*Real.exp 1 at hminus
    change ‖A‖≤(allHeightLogDerivativeConstant+4)*(Real.log ((d:ℝ)*X))^2*Real.exp 1 at hplus
    have hh := mul_le_mul_of_nonneg_left hcube hD
    dsimp only [D] at hh ⊢
    linarith only [hh,hminus,hplus]
  have triangle := norm_add_le (vertical χ T (1/4) u-vertical χ T a u) (vertical χ T a u)
  rw [sub_add_cancel] at triangle
  apply triangle.trans
  rw [show 2*(allHeightLogDerivativeConstant+4)*Real.exp 1 = 2*D by dsimp [D];ring]
  change ‖vertical χ T a u‖ ≤ verticalCost*L^3 at hthin
  linarith only [hd,hbound,hthin]
end
end GoldbachC2Contour
end
section
open Finset MeasureTheory
namespace GoldbachGRHMeanSquare
noncomputable section
private theorem unit_norm_sq (g : ℝ → ℂ) (hg : Continuous g) (a x : ℝ)
    (hax : a≤x) (hxa : x≤a+1) :
    ‖∫ v in a..x,g v‖^2 ≤ ∫ v in a..a+1,‖g v‖^2 := by
  let m := ∫ v in a..a+1,‖g v‖
  have hm := (intervalIntegral.norm_integral_le_integral_norm (μ:=volume) hax (f:=g)).trans
    (intervalIntegral.integral_mono_interval le_rfl hax hxa (Filter.Eventually.of_forall fun v => norm_nonneg _)
      (hg.norm.intervalIntegrable ..))
  have hnon := intervalIntegral.integral_nonneg (μ:=volume) (show a≤a+1 by linarith)
    (fun v _ => sq_nonneg (‖g v‖-m))
  have expand : (fun v => (‖g v‖-m)^2) = fun v => ‖g v‖^2-2*m*‖g v‖+m^2 := by funext v;ring
  have c₁ : Continuous (fun v => ‖g v‖^2) := hg.norm.pow 2
  have c₂ : Continuous (fun v => 2*m*‖g v‖) := hg.norm.const_mul _
  have c₃ : Continuous (fun v => ‖g v‖^2-2*m*‖g v‖) := c₁.sub c₂
  rw [expand,intervalIntegral.integral_add (c₃.intervalIntegrable ..)
    intervalIntegrable_const,intervalIntegral.integral_sub (c₁.intervalIntegrable ..)
    (c₂.intervalIntegrable ..),intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    smul_eq_mul,add_sub_cancel_left,one_mul] at hnon
  change 0≤(∫ v in a..a+1,‖g v‖^2)-2*m*m+m^2 at hnon
  exact (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans (by change m^2≤_;linarith only [hnon])
theorem sample_fixed_increment (F g : ℝ → ℂ) (hF : Continuous F) (hg : Continuous g)
    (Y W : ℕ) (hWY : W≤Y) (prim : ∀ a b : ℝ,(Y:ℝ)≤a → a≤b →
      F b-F a=∫ v in a..b,g v) :
    (∑ n∈Ico Y (2*Y), ‖F (n+(W:ℝ))-F n‖^2) ≤
      3*(∫ u in (Y:ℝ)..2*Y,‖F (u+W)-F u‖^2) +
      6*(∫ u in (Y:ℝ)..3*Y,‖g u‖^2) := by
  let E := fun u : ℝ => ‖F (u+W)-F u‖^2
  let G := fun u : ℝ => ‖g u‖^2
  have cE : Continuous E := by dsimp [E];fun_prop
  have cG : Continuous G := hg.norm.pow 2
  have cell (n : ℕ) (hn : n∈Ico Y (2*Y)) :
      E n ≤ 3*(∫ u in (n:ℝ)..((n+1:ℕ):ℝ),E u) +
        3*(∫ u in (n:ℝ)..((n+1:ℕ):ℝ),G u) +
        3*(∫ u in (n:ℝ)..((n+1:ℕ):ℝ),G (u+W)) := by
    have hnY : (Y:ℝ)≤n := by exact_mod_cast (mem_Ico.mp hn).1
    let A := ∫ u in (n:ℝ)..(n:ℝ)+1,G u
    let B := ∫ u in (n:ℝ)+(W:ℝ)..(n:ℝ)+(W:ℝ)+1,G u
    have each (v : ℝ) (hv : v∈Set.Icc (n:ℝ) ((n:ℝ)+1)) : E n ≤ 3*E v+3*A+3*B := by
      have ha : ‖F v-F n‖^2≤A := by rw [prim _ _ hnY hv.1];exact unit_norm_sq g hg _ _ hv.1 hv.2
      have hb : ‖F (v+W)-F (n+(W:ℝ))‖^2≤B := by
        rw [prim _ _ (by linarith [Nat.cast_nonneg W (α:=ℝ)]) (by linarith only [hv.1])]
        exact unit_norm_sq g hg _ _ (by linarith only [hv.1]) (by linarith only [hv.2])
      have htri := @norm_add₃_le ℂ _ (F (n+(W:ℝ))-F (v+W)) (F (v+W)-F v) (F v-F n)
      rw [sub_add_sub_cancel,sub_add_sub_cancel,norm_sub_rev (F (n+(W:ℝ))) (F (v+W))] at htri
      have hs := pow_le_pow_left₀ (norm_nonneg _) htri 2
      dsimp only [E]
      nlinarith only [hs,ha,hb,sq_nonneg (‖F (v+W)-F (n+(W:ℝ))‖-‖F (v+W)-F v‖),
        sq_nonneg (‖F (v+W)-F (n+(W:ℝ))‖-‖F v-F n‖),sq_nonneg (‖F (v+W)-F v‖-‖F v-F n‖)]
    have h := intervalIntegral.integral_mono_on (μ:=volume) (show (n:ℝ)≤n+1 by linarith)
      intervalIntegrable_const ((((cE.const_mul 3).add_const (3*A)).add_const (3*B)).intervalIntegrable ..) each
    change (∫ _ : ℝ in (n:ℝ)..n+1,E n) ≤ ∫ u in (n:ℝ)..n+1,3*E u+3*A+3*B at h
    have c₁ : Continuous (fun u => 3*E u) := cE.const_mul 3
    have c₂ : Continuous (fun u => 3*E u+3*A) := c₁.add_const _
    rw [intervalIntegral.integral_add (c₂.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_add (c₁.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const_mul] at h
    simp only [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,one_mul] at h
    have hshift := intervalIntegral.integral_comp_add_right (a:=(n:ℝ)) (b:=(n:ℝ)+1) G (W:ℝ)
    rw [show (n:ℝ)+1+W=(n:ℝ)+W+1 by ring] at hshift
    push_cast
    rw [hshift]
    exact h
  have s := sum_le_sum cell
  simp only [sum_add_distrib,←mul_sum] at s
  have sub := show Y≤2*Y by omega
  rw [intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun n : ℕ => (n:ℝ)) sub
    (fun n _ => cE.intervalIntegrable ..),
    intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun n : ℕ => (n:ℝ)) sub
    (fun n _ => cG.intervalIntegrable ..),
    intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun n : ℕ => (n:ℝ)) sub
    (f:=fun u => G (u+W)) (fun n _ => (cG.comp (continuous_id.add_const (W:ℝ))).intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right G] at s
  push_cast at s
  have h₁ : (∫ u in (Y:ℝ)..2*Y,G u) ≤ ∫ u in (Y:ℝ)..3*Y,G u :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith [Nat.cast_nonneg Y (α:=ℝ)]) (by linarith [Nat.cast_nonneg Y (α:=ℝ)])
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (cG.intervalIntegrable ..)
  have h₂ : (∫ u in (Y:ℝ)+W..2*Y+W,G u) ≤ ∫ u in (Y:ℝ)..3*Y,G u :=
    intervalIntegral.integral_mono_interval (by linarith [Nat.cast_nonneg W (α:=ℝ)])
      (by linarith [Nat.cast_nonneg Y (α:=ℝ)]) (by linarith [show (W:ℝ)≤Y by exact_mod_cast hWY])
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (cG.intervalIntegrable ..)
  change (∑ n∈Ico Y (2*Y),E n)≤3*(∫ u in (Y:ℝ)..2*Y,E u)+6*(∫ u in (Y:ℝ)..3*Y,G u)
  linarith only [s,h₁,h₂]
end
end GoldbachGRHMeanSquare
end
section
open MeasureTheory Finset GoldbachGRHZeroFamily
open scoped Classical
namespace GoldbachGRHMeanSquare
noncomputable section
def slope {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T u : ℝ) : ℂ :=
  ∑ i : ZeroOccurrence χ T, ((max u 1:ℝ):ℂ)^(zeroValue i-1)
private theorem slope_cont {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Continuous (slope χ T) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (Complex.continuousAt_ofReal_cpow_const (max x 1) (zeroValue i-1)
    (Or.inr (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right ..))))).comp
    (f:=fun x : ℝ => max x 1) ((continuous_id.max continuous_const).continuousAt)
private theorem primitive_eq (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T a b : ℝ) (ha : 1≤a) (hab : a≤b) :
    zeroPrimitive χ T b-zeroPrimitive χ T a = ∫ v in a..b,slope χ T v := by
  rw [←show a+(b-a)=b by ring,zeroPrimitive_diff]
  simp_rw [zeroIncrement_eq_integral (zeroValue_re_of_grh hGRH _),show a+(b-a)=b by ring]
  change (∑ i : ZeroOccurrence χ T,∫ v in a..b,(v:ℂ)^(zeroValue i-1))=_
  unfold slope
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hab] at hv
    change (v:ℂ)^_ = ((max v 1:ℝ):ℂ)^_
    rw [max_eq_left (ha.trans hv.1)]
  · intro i _
    apply Continuous.intervalIntegrable
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (Complex.continuousAt_ofReal_cpow_const (max x 1) (zeroValue i-1)
      (Or.inr (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right ..))))).comp
      (f:=fun x : ℝ => max x 1) ((continuous_id.max continuous_const).continuousAt)
theorem slope_energy (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T Y M : ℝ} (hT : 0≤T) (hY : 1≤Y)
    (hloc : ∀ t : ℝ,((univ.filter fun i : ZeroOccurrence χ T =>
       t≤(zeroValue i).im ∧ (zeroValue i).im≤t+1).card:ℝ)≤M) :
    (∫ u in Y..3*Y, ‖slope χ T u‖^2) ≤ 16*(Real.log 3+5)*M^2*(2*T+1) := by
  let γ := fun i : ZeroOccurrence χ T => (zeroValue i).im
  let P := fun t => ∑ i : ZeroOccurrence χ T,zeroPhase (γ i) t
  have hy : 0<Y := by linarith
  have h3 : 0<3*Y := by positivity
  have hAB : Real.log Y≤Real.log (3*Y) := Real.log_le_log hy (by linarith)
  have hM : 0≤M := (Nat.cast_nonneg _).trans (hloc 0)
  have hcard : (Fintype.card (ZeroOccurrence χ T):ℝ) ≤ (2*T+1)*M := by
    have h := interval_count_le_of_unit_interval_count univ γ M hloc (-T) (2*T)
    have hf : univ.filter (fun i => -T≤γ i ∧ γ i≤-T+2*T) = univ :=
      filter_true_of_mem fun i _ => by
        have ht := abs_le.mp (zeroValue_height i)
        exact ⟨ht.1,by dsimp only [γ];linarith only [ht.2]⟩
    rw [hf,card_univ] at h
    exact h.trans (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le (by positivity)) 1) hM)
  have he (t : ℝ) (ht : t∈Set.uIcc (Real.log Y) (Real.log (3*Y))) :
      ‖slope χ T (Real.exp t)‖^2*Real.exp t=‖P t‖^2 := by
    rw [Set.uIcc_of_le hAB] at ht
    have hx := Real.exp_pos t
    have hx1 : 1≤Real.exp t := hY.trans ((Real.exp_log hy) ▸ Real.exp_le_exp.mpr ht.1)
    have row (i : ZeroOccurrence χ T) : (((Real.exp t:ℝ):ℂ)^(zeroValue i-1)) =
        ((Real.sqrt (Real.exp t):ℂ)/(Real.exp t:ℂ))*zeroPhase (γ i) t := by
      rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),Complex.cpow_one,
        cpow_eq_sqrt_mul_phase (zeroValue_re_of_grh hGRH _) hx,Real.log_exp]
      dsimp only [γ,zeroPhase];ring
    rw [slope,max_eq_left hx1]
    simp_rw [row]
    rw [←mul_sum,norm_mul,norm_div,Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_of_nonneg hx.le,mul_pow,div_pow,Real.sq_sqrt hx.le]
    change (Real.exp t/(Real.exp t)^2*‖P t‖^2)*Real.exp t=_
    field_simp
  have hJ := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a:=Real.log Y) (b:=Real.log (3*Y)) (f:=Real.exp) (f':=Real.exp) (g:=fun u => ‖slope χ T u‖^2)
    Real.continuous_exp.continuousOn (fun t _ => Real.hasDerivAt_exp t) (fun t _ => (Real.exp_pos t).le)
  simp only [Function.comp_apply,Real.exp_log hy,Real.exp_log h3] at hJ
  rw [←hJ,intervalIntegral.integral_congr he]
  have hs := integral_norm_sum_zeroPhase_sq_le_of_local_count univ (fun _ => (1:ℂ)) γ hAB hloc
  simp only [one_mul,norm_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
  rw [Real.log_mul (by norm_num) hy.ne'] at hs
  have hl : 0≤Real.log 3+5 := by positivity
  change (∫ t in _.._,‖P t‖^2) ≤ _
  calc
    _ ≤ 16*(Real.log 3+5)*M*(Fintype.card (ZeroOccurrence χ T):ℝ) := by
      change (∫ t in _.._,‖P t‖^2) ≤ _ at hs
      rw [←Real.log_mul (by norm_num : (3:ℝ)≠0) hy.ne'] at hs
      apply hs.trans_eq
      rw [Real.log_mul (by norm_num) hy.ne'];ring
    _ ≤ 16*(Real.log 3+5)*M*((2*T+1)*M) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = _ := by ring
theorem sampled_zero_mean_square (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (Y W : ℕ),
    2≤Y → 1≤W → W≤Y → 0≤T → T≤6*(Y:ℝ) →
    (∑ n∈Ico Y (2*Y), ‖zeroPrimitive χ T ((n+W:ℕ):ℝ)-zeroPrimitive χ T n‖^2) ≤
      C*W*Y*(Real.log (2*(q:ℝ)*(T+3)))^2 := by
  obtain ⟨B,hB,hfixed⟩ := fixed_zero_mean_square hGRH
  obtain ⟨D,hD,hcount⟩ := GoldbachGRH.zeroOccurrence_unit_count_of_grh hGRH
  let K := 16*(Real.log 3+5)*D^2
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨3*B+78*K,by positivity,?_⟩
  intro q inst χ T Y W hY hW hWY hT hTY
  let L := Real.log (2*(q:ℝ)*(T+3))
  have hY1 : (1:ℝ)≤Y := by exact_mod_cast (show 1≤Y by omega)
  have hW1 : (1:ℝ)≤W := by exact_mod_cast hW
  have hc : Continuous (zeroPrimitive χ T) := by
    apply continuous_finsetSum
    intro i _
    apply Continuous.div_const
    exact Complex.continuous_ofReal_cpow_const (by rw [zeroValue_re_of_grh hGRH i];norm_num)
  have hs := sample_fixed_increment _ _ hc (slope_cont χ T) Y W hWY
    (fun a b ha hab => primitive_eq hGRH χ T a b (hY1.trans ha) hab)
  have hz := hfixed q χ T Y W hT (by linarith) (by linarith) (by exact_mod_cast hWY)
  simp_rw [←zeroPrimitive_diff] at hz
  have hsl := slope_energy hGRH χ hT hY1 (hcount q χ T hT)
  change _ ≤ 16*(Real.log 3+5)*(D*L)^2*(2*T+1) at hsl
  have hcoeff : 0≤K*L^2 := mul_nonneg hK.le (sq_nonneg _)
  have htime : 2*T+1≤13*((W:ℝ)*Y) := by
    have hprod := le_mul_of_one_le_left (Nat.cast_nonneg Y (α:=ℝ)) hW1
    linarith only [hprod,hTY,hY1]
  have tail : (∫ u in (Y:ℝ)..3*Y,‖slope χ T u‖^2) ≤ 13*K*W*Y*L^2 := by
    calc
      _ ≤ _ := hsl
      _ = (K*L^2)*(2*T+1) := by dsimp [K];ring
      _ ≤ (K*L^2)*(13*((W:ℝ)*Y)) := mul_le_mul_of_nonneg_left htime hcoeff
      _ = _ := by ring
  simp only [Nat.cast_add]
  apply hs.trans
  change _ ≤ (3*B+78*K)*W*Y*L^2
  change _ ≤ B*W*Y*L^2 at hz
  linarith only [hz,tail]
end
end GoldbachGRHMeanSquare
end
section
open Finset MeasureTheory Real GoldbachGRH GoldbachGRHMeanSquare GoldbachGRHSmall GoldbachGRHZeroFamily
open scoped Classical
namespace GoldbachC2Contour
noncomputable section
private def sideConstant := verticalCost+2*(GoldbachGRHZeroFamily.allHeightLogDerivativeConstant+4)*Real.exp 1
def hardErrorConstant := 1+|endpointCost|+|sideConstant|
theorem hardCost_pos : 0<hardErrorConstant := by
  dsimp [hardErrorConstant];linarith [abs_nonneg endpointCost,abs_nonneg sideConstant]
theorem common_hard_formula (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine)
    {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive) (Y : ℕ) (hY : 2≤Y) :
    ∃ T : ℝ,3*(Y:ℝ)≤T ∧ T≤6*(Y:ℝ) ∧ ∀ n : ℕ,Y≤n → n≤3*Y →
    ‖psiChar n χ-charMain n χ+zeroPrimitive χ T n‖ ≤ hardErrorConstant*(budgetLog d (3*Y))^3 := by
  obtain ⟨T,hT,htu,hs,per⟩ := shared_height hGRH χ hp Y hY
  refine ⟨T,hT,htu,?_⟩
  intro n hn hn'
  let X := 3*(Y:ℝ)
  let L := budgetLog d X
  have hy : (2:ℝ)≤Y := by exact_mod_cast hY
  have hX : 3≤X := by dsimp [X];linarith
  have hL : 4≤L := budgetLog_four (by linarith)
  have ht : T≤2*X := by dsimp [X];linarith only [htu]
  have hnX : (n:ℝ)≤X := by dsimp [X];exact_mod_cast hn'
  have h := quarter_bound hGRH χ hp hX hT ht (by exact_mod_cast hY.trans hn) hnX hs
  have hlog0 : 0≤log ((d:ℝ)*X) := log_nonneg (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (NeZero.one_le : 1≤d)) (by linarith))
  have hsq := pow_le_pow_left₀ hlog0 (show log ((d:ℝ)*X)≤L by dsimp [L,budgetLog];linarith) 2
  have hcube : (log ((d:ℝ)*X))^2≤L^3 := hsq.trans (by
    nlinarith only [mul_le_mul_of_nonneg_right (show 1≤L by linarith) (sq_nonneg L)])
  let z := psiChar n χ-charMain n χ+zeroPrimitive χ T n
  let v := vertical χ T (1/4) n
  have hz := norm_add_le (z-v) v
  rw [sub_add_cancel] at hz
  have hb := per n hn hn'
  change ‖z-v‖≤endpointCost*(log ((d:ℝ)*X))^2 at hb
  change ‖v‖ ≤ sideConstant*L^3 at h
  have hd := mul_le_mul (le_abs_self endpointCost) hcube (sq_nonneg _) (abs_nonneg _)
  have hside := mul_le_mul_of_nonneg_right (le_abs_self sideConstant) (show 0≤L^3 by positivity)
  change ‖z‖≤hardErrorConstant*L^3
  dsimp only [hardErrorConstant];nlinarith only [hz,hb,h,hd,hside,show 0≤L^3 by positivity]
theorem trivial_window {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {Y W n : ℕ}
    (hY : 2≤Y) (hW : W≤Y) (hn : n∈Ico Y (2*Y)) :
    ‖arithmeticIncrement χ W n‖ ≤ (W:ℝ)*budgetLog q (3*Y) := by
  have hnR : 0≤(n:ℝ) := Nat.cast_nonneg _
  have h := actual_floor χ W hnR
  rw [Nat.floor_natCast] at h
  rw [←h,lambdaWindowError,Nat.floor_add_natCast hnR,Nat.floor_natCast]
  have hi : ∀ m∈Ioc n (n+W), ‖(ArithmeticFunction.vonMangoldt m:ℂ)*χ m‖≤log (3*(Y:ℝ)) := by
    intro m hm
    have hy := mem_Ico.mp hn
    have hn' := mem_Ioc.mp hm
    have hmax : m≤3*Y := by omega
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ((mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
      ArithmeticFunction.vonMangoldt_le_log).trans (log_le_log (by exact_mod_cast (show 0 < m from by omega)) (by exact_mod_cast hmax))
  have hmass := (norm_sum_le _ _).trans (sum_le_sum hi)
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.add_sub_cancel_left] at hmass
  have hm : ‖principalIndicator χ*(W:ℂ)‖≤(W:ℝ) := by
    by_cases he : χ=1 <;> simp [principalIndicator,he]
  have hd : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hy : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
  have hlog := log_le_log (by positivity : 0<3*(Y:ℝ)) (le_mul_of_one_le_left (by positivity) hd)
  apply (norm_sub_le ..).trans
  apply (add_le_add hmass hm).trans
  dsimp [budgetLog];nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg W : (0:ℝ)≤W),Nat.cast_nonneg W (α:=ℝ)]
theorem primitive_sum_log_four (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀ Y W : ℕ,2≤Y → 1≤W → W≤Y →
      (∑ n∈Ico Y (2*Y),‖arithmeticIncrement χ W n‖^2) ≤
        C*(W:ℝ)*Y*(budgetLog q (3*Y))^4 := by
  obtain ⟨B,hB,hz⟩ := sampled_zero_mean_square hGRH
  let K := hardErrorConstant
  have hK : 0<K := hardCost_pos
  refine ⟨1+8*B+8*K^2,by positivity,?_⟩
  intro q inst χ hp Y W hY hW hWY
  let L := budgetLog q (3*Y)
  have hy : (2:ℝ)≤Y := by exact_mod_cast hY
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hL : 4≤L := budgetLog_four (by linarith)
  have hd : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hY0 : 0≤(Y:ℝ) := Nat.cast_nonneg _
  have hW0 : 0≤(W:ℝ) := Nat.cast_nonneg _
  have pad : 0≤(W:ℝ)*Y*L^4 := by positivity
  by_cases small : (W:ℝ)≤L^2
  · have h := sum_le_sum (s:=Ico Y (2*Y)) (fun n hn => pow_le_pow_left₀ (norm_nonneg _) (trivial_window χ hY hWY hn) 2)
    simp only [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*Y-Y=Y by omega] at h
    apply h.trans
    change (Y:ℝ)*((W:ℝ)*L)^2≤(1+8*B+8*K^2)*W*Y*L^4
    have hh := mul_le_mul_of_nonneg_left small (show 0≤(Y:ℝ)*W*L^2 by positivity)
    nlinarith only [hh,mul_nonneg hB.le pad,mul_nonneg (sq_nonneg K) pad]
  · obtain ⟨T,hT,ht,hform⟩ := common_hard_formula hGRH χ hp Y hY
    let Z := fun n : ℕ => zeroPrimitive χ T n
    let R := fun n => psiChar n χ-charMain n χ+Z n
    have hT0 : 0≤T := by linarith only [hT,hy]
    have hzr := hz q χ T Y W hY hW hWY hT0 ht
    change (∑ n∈Ico Y (2*Y),‖Z (n+W)-Z n‖^2) ≤ _ at hzr
    have hlog0 : 0≤log (2*(q:ℝ)*(T+3)) := log_nonneg (by nlinarith only [hd,hT0,mul_nonneg (Nat.cast_nonneg q : (0:ℝ)≤q) hT0])
    have hlog : log (2*(q:ℝ)*(T+3)) ≤ 2*L := by
      have h1 : 2*(q:ℝ)*(T+3)≤6*((q:ℝ)*(3*Y)) := by
        nlinarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg q : (0:ℝ)≤q),
          mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg q : (0:ℝ)≤q)]
      have h2 : (6:ℝ)≤(q:ℝ)*(3*Y) := by nlinarith only [hy,le_mul_of_one_le_left (show 0≤3*(Y:ℝ) by positivity) hd]
      have h3 := log_le_log (by positivity : 0<2*(q:ℝ)*(T+3)) (h1.trans (show _≤((q:ℝ)*(3*Y))^2 by
        nlinarith only [mul_le_mul_of_nonneg_right h2 (show 0≤(q:ℝ)*(3*Y) by positivity)]))
      rw [log_pow] at h3
      change _ ≤ 2*log ((q:ℝ)*(3*Y)) at h3
      dsimp only [L,budgetLog];linarith only [h3]
    have hlog4 : (log (2*(q:ℝ)*(T+3)))^2 ≤ 4*L^4 := by
      have hp2 := pow_le_pow_left₀ hlog0 hlog 2
      have h1 : (1:ℝ)≤L^2 := by nlinarith only [hL,sq_nonneg (L-2)]
      nlinarith only [hp2,mul_le_mul_of_nonneg_right h1 (sq_nonneg L)]
    have bound (n : ℕ) (hn : n∈Ico Y (2*Y)) :
        ‖arithmeticIncrement χ W n‖^2 ≤ 2*‖Z (n+W)-Z n‖^2 + 8*K^2*L^6 := by
      obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
      have h₁ : ‖R n‖≤K*L^3 := hform n hn₁ (by omega)
      have h₂ : ‖R (n+W)‖≤K*L^3 := hform _ (by omega) (by omega)
      have heq : arithmeticIncrement χ W n=(R (n+W)-R n)-(Z (n+W)-Z n) := by dsimp [arithmeticIncrement,R];abel
      rw [heq]
      have h' := (norm_sub_le (R (n+W)-R n) (Z (n+W)-Z n)).trans
        (add_le_add ((norm_sub_le ..).trans (add_le_add h₂ h₁)) le_rfl)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h' 2
      nlinarith only [hsq,sq_nonneg (‖Z (n+W)-Z n‖-2*K*L^3)]
    have h := sum_le_sum bound
    simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*Y-Y=Y by omega] at h
    have hmain := hzr.trans (mul_le_mul_of_nonneg_left hlog4 (show 0≤B*W*Y by positivity))
    have herr := mul_le_mul_of_nonneg_right (le_of_not_ge small) (show 0≤K^2*(Y:ℝ)*L^4 by positivity)
    apply h.trans
    change _ ≤ (1+8*B+8*K^2)*W*Y*L^4
    nlinarith only [hmain,herr,pad]
end
end GoldbachC2Contour
end
section
open scoped BigOperators ComplexConjugate
open Complex
noncomputable section
namespace GoldbachGRHSmall
variable {q : ℕ} [NeZero q]
theorem character_card_eq_totient :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
omit [NeZero q] in
theorem character_conj_eq_apply_inv (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    conj (χ (a : ZMod q)) = χ ((a : ZMod q)⁻¹) := by
  rw [ZMod.inv_coe_unit, map_units_inv]
  exact (Complex.inv_eq_conj (χ.unit_norm_eq_one a)).symm
theorem character_orthogonality (a b : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q,
      conj (χ (a : ZMod q)) * χ (b : ZMod q)) =
      if a = b then (q.totient : ℂ) else 0 := by
  simp_rw [character_conj_eq_apply_inv]
  simpa only [Units.val_inj] using
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (b : ZMod q)
theorem character_orthogonality_right (a b : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q) * conj (χ (b : ZMod q))) =
      if a = b then (q.totient : ℂ) else 0 := by
  simpa only [mul_comm, eq_comm] using character_orthogonality b a
theorem unit_character_parseval (F : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖∑ b : (ZMod q)ˣ, χ (b : ZMod q) * F b‖ ^ 2) =
      (q.totient : ℝ) * ∑ b : (ZMod q)ˣ, ‖F b‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul]
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext b
    rw [Finset.sum_comm]
  simp_rw [show ∀ (b c : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q),
    χ (b : ZMod q) * F b * (conj (χ (c : ZMod q)) * conj (F c)) =
      (χ (b : ZMod q) * conj (χ (c : ZMod q))) * (F b * conj (F c)) by
        intros; ring]
  simp_rw [← Finset.sum_mul, character_orthogonality_right]
  simp [Finset.mul_sum]
theorem character_unit_sum (χ : DirichletCharacter ℂ q) :
    (∑ b : (ZMod q)ˣ, χ (b : ZMod q)) =
      (q.totient : ℂ) * principalIndicator χ := by
  classical
  by_cases hχ : χ = 1
  · simp [hχ, principalIndicator, ZMod.card_units_eq_totient]
  · simp only [principalIndicator, hχ, ite_false, mul_zero]
    obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp hχ
    apply eq_zero_of_mul_eq_self_left ha
    simp only [Finset.mul_sum, ← map_mul, ← Units.val_mul]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective a) _ _ (fun _ => rfl)
theorem character_units_partition (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    (∑ b : (ZMod q)ˣ, if a = (b : ZMod q) then χ (b : ZMod q) else 0) =
      χ a := by
  classical
  by_cases ha : IsUnit a
  · let b : (ZMod q)ˣ := ha.unit
    have hb : (b : ZMod q) = a := ha.unit_spec
    rw [Finset.sum_eq_single b]
    · simp [hb]
    · intro c _ hcb
      have hac : a ≠ (c : ZMod q) := by
        intro hac
        apply hcb
        apply Units.ext
        exact hac.symm.trans hb.symm
      simp [hac]
    · simp
  · rw [χ.map_nonunit ha]
    apply Finset.sum_eq_zero
    intro b _
    have hab : a ≠ (b : ZMod q) := by
      intro hab
      exact ha (hab ▸ b.isUnit)
    simp [hab]
theorem nat_mod_eq_unit_val_iff (n : ℕ) (b : (ZMod q)ˣ) :
    n % q = (b : ZMod q).val ↔ (n : ZMod q) = (b : ZMod q) := by
  rw [← ZMod.val_natCast]
  exact (ZMod.val_injective q).eq_iff
theorem finite_character_sum_eq_ap_sum (s : Finset ℕ) (w : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ s, w n * χ (n : ZMod q)) =
      ∑ b : (ZMod q)ˣ, χ (b : ZMod q) *
        ∑ n ∈ s.filter (fun n => n % q = (b : ZMod q).val), w n := by
  classical
  simp_rw [Finset.sum_filter, nat_mod_eq_unit_val_iff, Finset.mul_sum,
    mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [← character_units_partition χ (n : ZMod q), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> ring
omit [NeZero q] in
theorem apDelta_eq_finite_sum (W : ℕ) (b : (ZMod q)ˣ) (u : ℝ) :
    apDelta q W b u =
      (∑ n ∈ (Finset.Ioc ⌊u⌋₊ ⌊u + (W : ℝ)⌋₊).filter
        (fun n => n % q = (b : ZMod q).val), ArithmeticFunction.vonMangoldt n) -
        (W : ℝ) / (q.totient : ℝ) := by
  unfold apDelta psiAPReal
  rw [GoldbachGRH.psiAP_sub_eq_sum _ _ _ _
    (Nat.floor_mono (le_add_of_nonneg_right (Nat.cast_nonneg W)))]
theorem lambdaWindowError_eq_ap_sum (W : ℕ)
    (χ : DirichletCharacter ℂ q) (u : ℝ) :
    lambdaWindowError q W χ u =
      ∑ b : (ZMod q)ˣ, χ (b : ZMod q) * (apDelta q W b u : ℂ) := by
  classical
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (NeZero.ne q.totient)
  rw [lambdaWindowError, finite_character_sum_eq_ap_sum]
  simp_rw [apDelta_eq_finite_sum, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_div, Complex.ofReal_natCast, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, character_unit_sum]
  congr 1
  field_simp
theorem lambdaWindowError_parseval (W : ℕ) (u : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, ‖lambdaWindowError q W χ u‖ ^ 2) =
      (q.totient : ℝ) * ∑ b : (ZMod q)ˣ, (apDelta q W b u) ^ 2 := by
  simp_rw [lambdaWindowError_eq_ap_sum]
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    unit_character_parseval (fun b => (apDelta q W b u : ℂ))
theorem lambdaWindow_integral_parseval (Y W : ℕ) :
    (∑ χ : DirichletCharacter ℂ q,
      ∫ u in (Y : ℝ)..(2 * (Y : ℝ)), ‖lambdaWindowError q W χ u‖ ^ 2) =
      (q.totient : ℝ) * APVariance Y W q := by
  unfold APVariance
  rw [← intervalIntegral.integral_finsetSum
    (fun χ _ => intervalIntegrable_lambdaWindowError_sq_band Y q W χ)]
  simp_rw [lambdaWindowError_parseval]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum
      (fun b _ => intervalIntegrable_apDelta_sq_band Y q W b)]
theorem integerLambdaEnergy_le_APVariance (Y W : ℕ)
    (hWpos : 1 ≤ W) (hWY : W ≤ Y) :
    (∑ χ : DirichletCharacter ℂ q,
      ∑ t ∈ internalEndpoints Y W, ‖integerLambdaError q W t χ‖ ^ 2) ≤
      (q.totient : ℝ) * APVariance Y W q := by
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q,
        ∫ u in (Y : ℝ)..(2 * (Y : ℝ)), ‖lambdaWindowError q W χ u‖ ^ 2 :=
      Finset.sum_le_sum (fun χ _ =>
        sum_integerLambdaError_sq_le_integral Y q W hWpos hWY χ)
    _ = _ := lambdaWindow_integral_parseval Y W
end GoldbachGRHSmall
end
end
section
namespace GoldbachGRHSmall
open Finset
noncomputable section
theorem primeWeight_nonneg (Y n : ℕ) : 0 ≤ primeWeight Y n := by
  unfold primeWeight
  split_ifs
  · exact Real.log_natCast_nonneg n
  · exact le_rfl
theorem primeWeight_ne_zero_iff (Y n : ℕ) :
    primeWeight Y n ≠ 0 ↔ Y < n ∧ n ≤ 2 * Y ∧ n.Prime := by
  constructor
  · intro h
    by_contra hc
    exact h (by simp [primeWeight, hc])
  · intro h
    rw [primeWeight, ite_eq_left h]
    exact (Real.log_pos (by exact_mod_cast h.2.2.one_lt)).ne'
theorem primeWeight_abs_le_log (Y n : ℕ) :
    |primeWeight Y n| ≤ Real.log (2 * (Y : ℝ)) := by
  rw [abs_of_nonneg (primeWeight_nonneg Y n)]
  unfold primeWeight
  split_ifs with h
  · exact Real.log_le_log (by exact_mod_cast h.2.2.pos)
      (by exact_mod_cast h.2.1)
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (2 * Y)
theorem primeWeight_isUnit {Y n q : ℕ} (hn : primeWeight Y n ≠ 0)
    (hq : 1 ≤ q) (hqY : q ≤ Y) : IsUnit (n : ZMod q) := by
  obtain ⟨hYn, _, hnprime⟩ := (primeWeight_ne_zero_iff Y n).mp hn
  apply (ZMod.isUnit_prime_iff_not_dvd hnprime).mpr
  intro hdiv
  have hle := Nat.le_of_dvd (show 0 < q by omega) hdiv
  omega
theorem log_two_mul_le_twice_log {Y : ℕ} (hY : 2 ≤ Y) :
    Real.log (2 * (Y : ℝ)) ≤ 2 * Real.log (Y : ℝ) := by
  rw [Real.log_mul (by norm_num) (by positivity)]
  have h : Real.log 2 ≤ Real.log (Y : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hY)
  linarith
theorem half_le_log_nat {Y : ℕ} (hY : 2 ≤ Y) :
    (1 / 2 : ℝ) ≤ Real.log (Y : ℝ) := by
  have h₂ := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
    (show (2 : ℝ) ≤ Y by exact_mod_cast hY)
  norm_num at h₂
  linarith
theorem primePowerRemainder_nonneg (Y n : ℕ) :
    0 ≤ primePowerRemainder Y n := by
  unfold primePowerRemainder
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl
theorem primeWeight_eq_mangoldt_sub_remainder {Y n : ℕ}
    (hYn : Y < n) (hnY : n ≤ 2 * Y) :
    primeWeight Y n = ArithmeticFunction.vonMangoldt n - primePowerRemainder Y n := by
  by_cases hp : n.Prime
  · simp [primeWeight, primePowerRemainder, hYn, hnY, hp,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [primeWeight, primePowerRemainder, hYn, hnY, hp]
theorem primePowerRemainder_le_log (Y n : ℕ) :
    primePowerRemainder Y n ≤ Real.log (2 * (Y : ℝ)) := by
  unfold primePowerRemainder
  split_ifs with h
  · exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
        (by exact_mod_cast h.2.1))
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (2 * Y)
theorem primePowerRemainder_sum_le_psi_sub_theta (Y : ℕ) :
    (∑ n ∈ primeBand Y, primePowerRemainder Y n) ≤
      Chebyshev.psi (2 * (Y : ℝ)) - Chebyshev.theta (2 * (Y : ℝ)) := by
  classical
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  have hfloor : ⌊2 * (Y : ℝ)⌋₊ = 2 * Y := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.floor_natCast (R := ℝ) (2 * Y))
  rw [hfloor]
  calc
    _ = ∑ n ∈ (primeBand Y).filter (fun n => ¬n.Prime),
        ArithmeticFunction.vonMangoldt n := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hn
      simp [primePowerRemainder, h₁, h₂]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hnI, hnp⟩ := mem_filter.mp hn
        obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hnI
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, h₂⟩, hnp⟩
      · intro n _ _
        exact ArithmeticFunction.vonMangoldt_nonneg
theorem primePowerRemainder_sq_mass_le_log_sq {Y : ℕ} (hY : 2 ≤ Y) :
    (∑ n ∈ primeBand Y, primePowerRemainder Y n ^ 2) ≤
      16 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) ^ 2 := by
  have hlog0 : 0 ≤ Real.log (2 * (Y : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (2 * Y)
  have hcheb := (le_abs_self
    (Chebyshev.psi (2 * (Y : ℝ)) - Chebyshev.theta (2 * (Y : ℝ)))).trans
      (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
        (show (1 : ℝ) ≤ 2 * (Y : ℝ) by exact_mod_cast (show 1 ≤ 2 * Y by omega)))
  have hsqrt : Real.sqrt (2 * (Y : ℝ)) ≤ 2 * Real.sqrt (Y : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt (2 : ℝ) ≤ 2)
      (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ n ∈ primeBand Y, Real.log (2 * (Y : ℝ)) * primePowerRemainder Y n := by
      apply sum_le_sum
      intro n _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (primePowerRemainder_le_log Y n)
        (primePowerRemainder_nonneg Y n)
    _ = Real.log (2 * (Y : ℝ)) * ∑ n ∈ primeBand Y, primePowerRemainder Y n := by
      rw [mul_sum]
    _ ≤ Real.log (2 * (Y : ℝ)) *
        (2 * Real.sqrt (2 * (Y : ℝ)) * Real.log (2 * (Y : ℝ))) := by
      exact mul_le_mul_of_nonneg_left
        ((primePowerRemainder_sum_le_psi_sub_theta Y).trans hcheb) hlog0
    _ ≤ (2 * Real.log (Y : ℝ)) *
        (2 * (2 * Real.sqrt (Y : ℝ)) * (2 * Real.log (Y : ℝ))) := by
      gcongr <;> exact log_two_mul_le_twice_log hY
    _ = _ := by ring
theorem primePowerRemainder_sq_mass_le {Y : ℕ} (hY : 2 ≤ Y) :
    (∑ n ∈ primeBand Y, primePowerRemainder Y n ^ 2) ≤
      32 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) ^ 3 := by
  refine (primePowerRemainder_sq_mass_le_log_sq hY).trans ?_
  have hlog := half_le_log_nat hY
  have h : Real.log (Y : ℝ) ^ 2 ≤ 2 * Real.log (Y : ℝ) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (Real.log (Y : ℝ)))
      (show 0 ≤ 2 * Real.log (Y : ℝ) - 1 by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h
    (show 0 ≤ 16 * Real.sqrt (Y : ℝ) by positivity)]
theorem internal_window_multiplicity_le (Y W n : ℕ) :
    ((internalEndpoints Y W).filter (fun t => n ∈ natWindow t W)).card ≤ W := by
  classical
  have hsub : (internalEndpoints Y W).filter (fun t => n ∈ natWindow t W) ⊆
      Ico n (n + W) := by
    intro t ht
    obtain ⟨ht, hn⟩ := mem_filter.mp ht
    simp only [internalEndpoints, mem_Icc] at ht
    simp only [natWindow, mem_Icc] at hn
    simp only [mem_Ico]
    omega
  simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using card_le_card hsub
theorem internal_window_doubleSum_le (Y W : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n ∈ primeBand Y, 0 ≤ f n) :
    (∑ t ∈ internalEndpoints Y W, ∑ n ∈ natWindow t W, f n) ≤
      (W : ℝ) * ∑ n ∈ primeBand Y, f n := by
  classical
  have hwindow (t : ℕ) (ht : t ∈ internalEndpoints Y W) :
      (∑ n ∈ natWindow t W, f n) =
        ∑ n ∈ primeBand Y, if n ∈ natWindow t W then f n else 0 := by
    rw [← sum_filter]
    apply sum_congr
    · ext n
      simp only [mem_filter]
      exact ⟨fun hn => ⟨mem_Ioc.mpr (internal_window_in_band ht hn), hn⟩,
        fun hn => hn.2⟩
    · intro n _
      rfl
  calc
    _ = ∑ t ∈ internalEndpoints Y W,
        ∑ n ∈ primeBand Y, if n ∈ natWindow t W then f n else 0 :=
      sum_congr rfl hwindow
    _ = ∑ n ∈ primeBand Y,
        ∑ t ∈ internalEndpoints Y W, if n ∈ natWindow t W then f n else 0 := sum_comm
    _ = ∑ n ∈ primeBand Y,
        (((internalEndpoints Y W).filter (fun t => n ∈ natWindow t W)).card : ℝ) * f n := by
      apply sum_congr rfl
      intro n _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ primeBand Y, (W : ℝ) * f n := by
      apply sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast internal_window_multiplicity_le Y W n)
        (hf n hn)
    _ = _ := (mul_sum _ _ _).symm
theorem norm_sum_sq_le_card_mul_sum_sq {ι : Type*} (S : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ S, z i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖z i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ S, ‖z i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖z i‖)
theorem internal_window_weighted_energy_le (Y W : ℕ) (f : ℕ → ℝ) (c : ℕ → ℂ)
    (hc : ∀ n ∈ primeBand Y, ‖c n‖ ≤ 1) :
    (∑ t ∈ internalEndpoints Y W,
      ‖∑ n ∈ natWindow t W, (f n : ℂ) * c n‖ ^ 2) ≤
        (W : ℝ) ^ 2 * ∑ n ∈ primeBand Y, f n ^ 2 := by
  have hwindow (t : ℕ) (ht : t ∈ internalEndpoints Y W) :
      ‖∑ n ∈ natWindow t W, (f n : ℂ) * c n‖ ^ 2 ≤
        (W : ℝ) * ∑ n ∈ natWindow t W, f n ^ 2 := by
    have hWt : W ≤ t := by
      simp only [internalEndpoints, mem_Icc] at ht
      omega
    refine (norm_sum_sq_le_card_mul_sum_sq _ _).trans ?_
    rw [natWindow_card hWt]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg W)
    apply sum_le_sum
    intro n hn
    have hcn := hc n (mem_Ioc.mpr (internal_window_in_band ht hn))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsq : ‖c n‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (c n)]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg (f n))]
  calc
    _ ≤ ∑ t ∈ internalEndpoints Y W, (W : ℝ) * ∑ n ∈ natWindow t W, f n ^ 2 :=
      sum_le_sum hwindow
    _ = (W : ℝ) * ∑ t ∈ internalEndpoints Y W, ∑ n ∈ natWindow t W, f n ^ 2 :=
      (mul_sum _ _ _).symm
    _ ≤ (W : ℝ) * ((W : ℝ) * ∑ n ∈ primeBand Y, f n ^ 2) :=
      mul_le_mul_of_nonneg_left
        (internal_window_doubleSum_le Y W (fun n => f n ^ 2) (fun n _ => sq_nonneg _))
        (Nat.cast_nonneg W)
    _ = _ := by ring
theorem primePowerRemainder_character_energy_le (Y W q : ℕ) [NeZero q] :
    (∑ χ : DirichletCharacter ℂ q,
      ∑ t ∈ internalEndpoints Y W,
        ‖∑ n ∈ natWindow t W,
          (primePowerRemainder Y n : ℂ) * χ (n : ZMod q)‖ ^ 2) ≤
      (q.totient : ℝ) * (W : ℝ) ^ 2 *
        ∑ n ∈ primeBand Y, primePowerRemainder Y n ^ 2 := by
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ q,
        (W : ℝ) ^ 2 * ∑ n ∈ primeBand Y, primePowerRemainder Y n ^ 2 := by
      apply sum_le_sum
      intro χ _
      exact internal_window_weighted_energy_le Y W (primePowerRemainder Y)
        (fun n => χ (n : ZMod q)) (fun n _ => χ.norm_le_one _)
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, hcard]
      ring
theorem primePowerRemainder_character_energy_bound {Y : ℕ} (hY : 2 ≤ Y)
    (W q : ℕ) [NeZero q] :
    (∑ χ : DirichletCharacter ℂ q,
      ∑ t ∈ internalEndpoints Y W,
        ‖∑ n ∈ natWindow t W,
          (primePowerRemainder Y n : ℂ) * χ (n : ZMod q)‖ ^ 2) ≤
      32 * (q.totient : ℝ) * (W : ℝ) ^ 2 * Real.sqrt (Y : ℝ) *
        Real.log (Y : ℝ) ^ 3 := by
  refine (primePowerRemainder_character_energy_le Y W q).trans ?_
  have h := mul_le_mul_of_nonneg_left (primePowerRemainder_sq_mass_le hY)
    (show 0 ≤ (q.totient : ℝ) * (W : ℝ) ^ 2 by positivity)
  convert h using 1; ring
theorem primeWindowError_eq_integerLambdaError_sub {Y W t q : ℕ}
    (χ : DirichletCharacter ℂ q) (ht : t ∈ internalEndpoints Y W) :
    primeWindowError Y q W t χ = integerLambdaError q W t χ -
      ∑ n ∈ natWindow t W, (primePowerRemainder Y n : ℂ) * χ (n : ZMod q) := by
  have hsum :
      (∑ n ∈ natWindow t W, (primeWeight Y n : ℂ) * χ (n : ZMod q)) =
        (∑ n ∈ natWindow t W, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
        ∑ n ∈ natWindow t W, (primePowerRemainder Y n : ℂ) * χ (n : ZMod q) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    obtain ⟨h₁, h₂⟩ := internal_window_in_band ht hn
    rw [primeWeight_eq_mangoldt_sub_remainder h₁ h₂, Complex.ofReal_sub, sub_mul]
  unfold primeWindowError integerLambdaError
  rw [hsum]
  ring
theorem norm_sub_sq_le_twice (z w : ℂ) :
    ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (z - w)) (norm_sub_le z w) 2
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
theorem prime_weight_energy_le_lambdaEnergy_add {Y : ℕ} (hY : 2 ≤ Y)
    (W q : ℕ) [NeZero q] :
    (∑ χ : DirichletCharacter ℂ q,
      ∑ t ∈ internalEndpoints Y W, ‖primeWindowError Y q W t χ‖ ^ 2) ≤
      2 * (∑ χ : DirichletCharacter ℂ q,
        ∑ t ∈ internalEndpoints Y W, ‖integerLambdaError q W t χ‖ ^ 2) +
      64 * (q.totient : ℝ) * (W : ℝ) ^ 2 * Real.sqrt (Y : ℝ) *
        Real.log (Y : ℝ) ^ 3 := by
  have htriangle :
      (∑ χ : DirichletCharacter ℂ q,
        ∑ t ∈ internalEndpoints Y W, ‖primeWindowError Y q W t χ‖ ^ 2) ≤
      2 * (∑ χ : DirichletCharacter ℂ q,
        ∑ t ∈ internalEndpoints Y W, ‖integerLambdaError q W t χ‖ ^ 2) +
      2 * (∑ χ : DirichletCharacter ℂ q,
        ∑ t ∈ internalEndpoints Y W,
          ‖∑ n ∈ natWindow t W,
            (primePowerRemainder Y n : ℂ) * χ (n : ZMod q)‖ ^ 2) := by
    simp_rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro χ _
    apply sum_le_sum
    intro t ht
    rw [primeWindowError_eq_integerLambdaError_sub χ ht]
    exact norm_sub_sq_le_twice _ _
  have hrem := primePowerRemainder_character_energy_bound hY W q
  nlinarith
end
end GoldbachGRHSmall
end
section
namespace GoldbachGRHSmall
open Filter
theorem H_nonneg (Y : ℕ) : 0 ≤ H Y := by
  rw [H_eq]
  exact Real.rpow_nonneg (Nat.cast_nonneg Y) _
theorem T_nonneg (Y : ℕ) : 0 ≤ T Y := Real.sqrt_nonneg _
theorem T_sq (Y : ℕ) : (T Y) ^ 2 = H Y := by
  exact Real.sq_sqrt (H_nonneg Y)
theorem T_eq (Y : ℕ) : T Y = (Y : ℝ) ^ (5009 / 90000 : ℝ) := by
  rw [T, H_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg Y)]
  norm_num
theorem N_le_T (Y : ℕ) : (N Y : ℝ) ≤ T Y :=
  Nat.floor_le (T_nonneg Y)
theorem windowWidth_pos (Y q : ℕ) : 1 ≤ windowWidth Y q := by
  simp only [windowWidth]
  omega
theorem windowWidth_strict_lower (Y q : ℕ) :
    (q : ℝ) * T Y / 3 < (windowWidth Y q : ℝ) := by
  simpa only [windowWidth, Nat.cast_add, Nat.cast_one] using
    Nat.lt_floor_add_one ((q : ℝ) * T Y / 3)
theorem windowWidth_le_half {Y q : ℕ} (hq : 1 ≤ q) (hT : 6 ≤ T Y) :
    (windowWidth Y q : ℝ) ≤ (q : ℝ) * T Y / 2 := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hf := Nat.floor_le (show 0 ≤ (q : ℝ) * T Y / 3 by positivity)
  have hqT : 6 ≤ (q : ℝ) * T Y := by nlinarith
  simp only [windowWidth, Nat.cast_add, Nat.cast_one]
  linarith
theorem windowWidth_le_H_half {Y q : ℕ} (hq : 1 ≤ q) (hqN : q ≤ N Y)
    (hT : 6 ≤ T Y) : (windowWidth Y q : ℝ) ≤ H Y / 2 := by
  have hqT : (q : ℝ) ≤ T Y :=
    (show (q : ℝ) ≤ N Y by exact_mod_cast hqN).trans (N_le_T Y)
  calc
    _ ≤ (q : ℝ) * T Y / 2 := windowWidth_le_half hq hT
    _ ≤ (T Y) ^ 2 / 2 := by nlinarith [T_nonneg Y]
    _ = _ := by rw [T_sq]
theorem H_lt_sqrt {Y : ℕ} (hY : 2 ≤ Y) : H Y < Real.sqrt (Y : ℝ) := by
  have hY1 : (1 : ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  rw [H_eq, Real.sqrt_eq_rpow]
  exact Real.rpow_lt_rpow_of_exponent_lt hY1 (by norm_num)
theorem H_half_lt_sqrt {Y : ℕ} (hY : 2 ≤ Y) : H Y / 2 < Real.sqrt (Y : ℝ) := by
  have := H_lt_sqrt hY
  linarith [H_nonneg Y]
theorem sqrt_lt_Y {Y : ℕ} (hY : 2 ≤ Y) : Real.sqrt (Y : ℝ) < Y := by
  have hY1 : (1 : ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  rw [Real.sqrt_eq_rpow]
  simpa only [Real.rpow_one] using
    (Real.rpow_lt_rpow_of_exponent_lt hY1 (by norm_num : (1 / 2 : ℝ) < 1))
theorem T_lt_Y {Y : ℕ} (hY : 2 ≤ Y) : T Y < Y := by
  have hY1 : (1 : ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  rw [T_eq]
  simpa only [Real.rpow_one] using
    (Real.rpow_lt_rpow_of_exponent_lt hY1
      (by norm_num : (5009 / 90000 : ℝ) < 1))
theorem windowWidth_le_Y {Y q : ℕ} (hY : 2 ≤ Y) (hq : 1 ≤ q)
    (hqN : q ≤ N Y) (hT : 6 ≤ T Y) : windowWidth Y q ≤ Y := by
  have h := (windowWidth_le_H_half hq hqN hT).trans_lt
    ((H_half_lt_sqrt hY).trans (sqrt_lt_Y hY))
  exact_mod_cast h.le
theorem modulus_le_Y {Y q : ℕ} (hY : 2 ≤ Y) (hqN : q ≤ N Y) : q ≤ Y := by
  have hqT : (q : ℝ) ≤ T Y :=
    (show (q : ℝ) ≤ N Y by exact_mod_cast hqN).trans (N_le_T Y)
  exact_mod_cast (hqT.trans_lt (T_lt_Y hY)).le
theorem twice_windowWidth_le_qN {Y q : ℕ} (hq : 1 ≤ q) (hT : 9 ≤ T Y) :
    2 * windowWidth Y q ≤ q * N Y := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  have hf := Nat.floor_le (show 0 ≤ (q : ℝ) * T Y / 3 by positivity)
  have hn : T Y < (N Y : ℝ) + 1 := Nat.lt_floor_add_one (T Y)
  have hnq := mul_lt_mul_of_pos_left hn hqp
  have hqt : 9 * (q : ℝ) ≤ (q : ℝ) * T Y := by nlinarith
  have hw : (windowWidth Y q : ℝ) ≤ (q : ℝ) * T Y / 3 + 1 := by
    simp only [windowWidth, Nat.cast_add, Nat.cast_one]
    linarith
  have hh : 2 * (windowWidth Y q : ℝ) ≤ (q : ℝ) * (N Y : ℝ) := by
    nlinarith
  exact_mod_cast hh
theorem eventually_log_rpow_le_const_rpow (k a C : ℝ) (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ Y : ℕ in atTop,
      (Real.log (Y : ℝ)) ^ k ≤ C * (Y : ℝ) ^ a := by
  have h := ((isLittleO_log_rpow_rpow_atTop k ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound hC
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with Y hb hY
  have hlog : 0 ≤ Real.log (Y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
  simpa only [Function.comp_apply, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg Y) _)] using hb
theorem eventually_scale_data (B : ℝ) :
    ∀ᶠ Y : ℕ in atTop, 2 ≤ Y ∧ 1 ≤ Real.log (Y : ℝ) ∧
      9 ≤ T Y ∧ Q Y B ≤ N Y ∧ (Real.log (Y : ℝ)) ^ (B + 4) ≤ T Y := by
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hT := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5009 / 90000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 9
  have hQ := eventually_log_rpow_le_const_rpow B (5009 / 90000) 1 (by norm_num) (by norm_num)
  have hA := eventually_log_rpow_le_const_rpow (B + 4) (5009 / 90000) 1 (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog, hT, hQ, hA] with Y hY hl ht hq ha
  have hq' : (Real.log (Y : ℝ)) ^ B ≤ T Y := by simpa only [one_mul, T_eq] using hq
  have ha' : (Real.log (Y : ℝ)) ^ (B + 4) ≤ T Y := by simpa only [one_mul, T_eq] using ha
  refine ⟨hY, hl, ?_, ?_, ha'⟩
  · simpa only [Function.comp_apply, T_eq] using ht
  · exact Nat.floor_mono hq'
end GoldbachGRHSmall
end
section
namespace GoldbachGRHSmall
open Finset Filter
theorem window_square_sqrt_le {Y W : ℕ}
    (hW : (W : ℝ) ≤ Real.sqrt (Y : ℝ)) :
    (W : ℝ) ^ 2 * Real.sqrt (Y : ℝ) ≤ (W : ℝ) * (Y : ℝ) := by
  calc
    _ = (W : ℝ) * ((W : ℝ) * Real.sqrt (Y : ℝ)) := by ring
    _ ≤ (W : ℝ) * (Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hW (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by rw [← sq, Real.sq_sqrt (Nat.cast_nonneg Y)]
theorem primeWeight_isUnit_at_scale {Y n q : ℕ}
    (hY : 2 ≤ Y) (hq : 1 ≤ q) (hqN : q ≤ N Y) (hn : primeWeight Y n ≠ 0) :
    IsUnit (n : ZMod q) := by
  have hqY : (q : ℝ) < Y :=
    ((show (q : ℝ) ≤ N Y by exact_mod_cast hqN).trans (N_le_T Y)).trans_lt (T_lt_Y hY)
  exact primeWeight_isUnit hn hq (by exact_mod_cast hqY.le)
end GoldbachGRHSmall
end
section
namespace GoldbachGRHSmall
open Finset Filter Real
def APMeanSquareLogFourInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y q W : ℕ, 2 ≤ Y →
    ∀ (hq : 1 ≤ q), q ≤ Y → 1 ≤ W → W ≤ Y →
      letI : NeZero q := ⟨by omega⟩
      APVariance Y W q ≤ C * (W : ℝ) * (Y : ℝ) * (log ((q : ℝ) * Y)) ^ 4
theorem primeWindowEnergy_le_logFour {Y q : ℕ} [NeZero q] {C : ℝ}
    (hC : 0 ≤ C) (hY : 2 ≤ Y) (hlog : 1 ≤ log (Y : ℝ))
    (hq : 1 ≤ q) (hqN : q ≤ N Y) (hT : 6 ≤ T Y)
    (hAP : APVariance Y (windowWidth Y q) q ≤
      C * (windowWidth Y q : ℝ) * Y * (log ((q : ℝ) * Y)) ^ 4) :
    primeWindowEnergy Y q ≤
      (32*C+64) * (q:ℝ)^2 * T Y * Y * (log (Y:ℝ))^4 := by
  let W := windowWidth Y q
  let L := log (Y:ℝ)
  have hL : 0 ≤ L := zero_le_one.trans hlog
  have hYr : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqY : (q:ℝ) ≤ Y := by exact_mod_cast modulus_le_Y hY hqN
  have hprod : 0 < (q:ℝ)*Y := by positivity
  have hlogq : log ((q:ℝ)*Y) ≤ 2*L := by
    have hh := log_le_log hprod (mul_le_mul_of_nonneg_right hqY (Nat.cast_nonneg Y))
    rwa [log_mul (zero_lt_one.trans_le hYr).ne' (zero_lt_one.trans_le hYr).ne', ←two_mul] at hh
  have hpow := pow_le_pow_left₀ (log_nonneg (one_le_mul_of_one_le_of_one_le hqr hYr)) hlogq 4
  have hLambda := (integerLambdaEnergy_le_APVariance (q:=q) Y W (windowWidth_pos Y q)
    (windowWidth_le_Y hY hq hqN hT)).trans (mul_le_mul_of_nonneg_left hAP (Nat.cast_nonneg q.totient))
  have hsqrt := window_square_sqrt_le ((windowWidth_le_H_half hq hqN hT).trans_lt (H_half_lt_sqrt hY)).le
  have hl34 : L^3 ≤ L^4 := pow_le_pow_right₀ hlog (by decide : 3 ≤ 4)
  have hmain := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ 2*(q.totient:ℝ)*C*(W:ℝ)*Y by positivity)
  have hrem := mul_le_mul_of_nonneg_left (mul_le_mul hsqrt hl34 (pow_nonneg hL _) (by positivity))
    (show 0 ≤ 64*(q.totient:ℝ) by positivity)
  have hphi : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hW : (W:ℝ) ≤ (q:ℝ)*T Y := by
    have half := windowWidth_le_half hq hT
    have := mul_nonneg (Nat.cast_nonneg q) (T_nonneg Y)
    linarith only [half,this]
  calc
    primeWindowEnergy Y q ≤ _ := prime_weight_energy_le_lambdaEnergy_add hY W q
    _ ≤ (32*C+64)*(q.totient:ℝ)*W*Y*L^4 := by
      change _ + 64*(q.totient:ℝ)*(W:ℝ)^2*sqrt Y*L^3 ≤ _
      linarith only [mul_le_mul_of_nonneg_left hLambda (by norm_num : (0:ℝ) ≤ 2), hmain, hrem]
    _ ≤ (32*C+64)*(q:ℝ)*((q:ℝ)*T Y)*Y*L^4 := by gcongr
    _ = _ := by ring
theorem jointPrimeWindowEstimate_of_APMeanSquareLogFourInput
    (hAP4 : APMeanSquareLogFourInput) : JointPrimeWindowEstimate := by
  obtain ⟨C,hC,ap⟩ := hAP4
  intro B _
  refine ⟨32*C+64, by positivity, ?_⟩
  filter_upwards [eventually_scale_data (B+1)] with Y hy
  obtain ⟨hY,hL,hT,_,habs⟩ := hy
  intro q hq hqN
  let : NeZero q := ⟨by omega⟩
  have ht : 6 ≤ T Y := by linarith
  have he := primeWindowEnergy_le_logFour hC.le hY hL hq hqN ht
    (ap Y q (windowWidth Y q) hY hq (modulus_le_Y hY hqN) (windowWidth_pos Y q)
      (windowWidth_le_Y hY hq hqN ht))
  let L := log (Y:ℝ)
  have hl : 0 < L := zero_lt_one.trans_le hL
  have split : L^4 = L^(B+1+4)*L^(-B-1) := by
    rw [←rpow_add hl, show B+1+4+(-B-1)=(4:ℝ) by ring, rpow_ofNat]
  have hsmall : L^4 ≤ T Y * L^(-B-1) := split.trans_le
    (mul_le_mul_of_nonneg_right habs (rpow_nonneg hl.le _))
  apply he.trans
  calc
    _ ≤ (32*C+64)*(q:ℝ)^2*T Y*Y*(T Y * L^(-B-1)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity [T_nonneg Y])
    _ = (32*C+64)*(q:ℝ)^2*(T Y)^2*Y*L^(-B-1) := by ring
    _ = _ := by rw [T_sq]
end GoldbachGRHSmall
end
section
namespace Goldbach03
open GoldbachGRHSmall
open scoped BigOperators
theorem apVariance_le_of_all_character_integrals
    (Y W q : ℕ) [NeZero q] (M : ℝ)
    (hchar : ∀ χ : DirichletCharacter ℂ q,
      (∫ u in (Y : ℝ)..(2 * (Y : ℝ)), ‖lambdaWindowError q W χ u‖ ^ 2) ≤ M) :
    APVariance Y W q ≤ M := by
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  apply le_of_mul_le_mul_left (a := (q.totient : ℝ)) ?_ hφ
  calc
    (q.totient : ℝ) * APVariance Y W q =
        ∑ χ : DirichletCharacter ℂ q,
          ∫ u in (Y : ℝ)..(2 * (Y : ℝ)), ‖lambdaWindowError q W χ u‖ ^ 2 :=
      (lambdaWindow_integral_parseval Y W).symm
    _ ≤ ∑ _χ : DirichletCharacter ℂ q, M :=
      Finset.sum_le_sum (fun χ _ => hchar χ)
    _ = (q.totient : ℝ) * M := by
      simp [character_card_eq_totient]
end Goldbach03
end
section
open Finset Filter Real MeasureTheory GoldbachGRH GoldbachGRHSmall
open scoped Classical
namespace GoldbachC2Contour
noncomputable section
private theorem loss {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {Y n : ℕ}
    (hY : 2≤Y) (hn : Y≤n) (hu : n≤3*Y) :
    ‖psiChar n χ-psiChar n χ.primitiveCharacter‖ ≤ (1/log 2)*(budgetLog q (3*Y))^2 := by
  have h := (norm_psiChar_changeLevel_sub_le_prime_power_sum n χ.conductor_dvd_level (NeZero.pos q)
    χ.primitiveCharacter).trans (level_prime_power_log_sum_le n q (by omega) (NeZero.pos q))
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at h
  apply h.trans
  let L := budgetLog q (3*Y)
  have hy : (2:ℝ)≤Y := by exact_mod_cast hY
  have hL : 4≤L := budgetLog_four (by linarith)
  have hlog : log ((q:ℝ)*(3*Y))≤L := by dsimp [L,budgetLog];linarith
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hn' : (n:ℝ)≤3*Y := by exact_mod_cast hu
  have h₁ := (log_le_log (by linarith : (0:ℝ)<q) (le_mul_of_one_le_right (Nat.cast_nonneg q) (show (1:ℝ)≤3*Y by linarith))).trans hlog
  have h₂ := (log_le_log (by exact_mod_cast (show 0<n by omega)) (hn'.trans (le_mul_of_one_le_left (by positivity) hq))).trans hlog
  have hp := mul_le_mul h₁ h₂ (log_natCast_nonneg n) (show 0≤L by linarith)
  have hlog2 : 0<log 2 := log_pos (by norm_num)
  calc
    _ = ((log q)*(log n))/log 2 := by ring
    _ ≤ (L*L)/log 2 := div_le_div_of_nonneg_right hp hlog2.le
    _ = _ := by dsimp only [L];ring
theorem uniform_character_log_four (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),∀ Y W : ℕ,2≤Y → 1≤W → W≤Y →
    (∫ u in (Y:ℝ)..2*Y,‖lambdaWindowError q W χ u‖^2) ≤ C*W*Y*(log ((q:ℝ)*Y))^4 := by
  obtain ⟨B,hB,prim⟩ := primitive_sum_log_four hGRH
  let J := (1/log 2:ℝ)
  let D := 2*B+8*J^2
  have hD : 0<D := by dsimp [D];positivity
  refine ⟨D*13^4,by positivity,?_⟩
  intro q inst χ Y W hY hW hWY
  let ψ := χ.primitiveCharacter
  have hcpos : 0<χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  let _ : NeZero χ.conductor := ⟨hcpos.ne'⟩
  have hbase := prim χ.conductor ψ χ.primitiveCharacter_isPrimitive Y W hY hW hWY
  let L := budgetLog q (3*Y)
  let l := log ((q:ℝ)*Y)
  have hy : (2:ℝ)≤Y := by exact_mod_cast hY
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hL : 4≤L := budgetLog_four (by linarith)
  have hsmall : 0≤budgetLog χ.conductor (3*Y) := by
    have h := budgetLog_four (d:=χ.conductor) (X:=3*Y) (by linarith);linarith
  have hcomp : budgetLog χ.conductor (3*Y)≤L := by
    dsimp only [L,budgetLog]
    apply add_le_add le_rfl
    exact log_le_log (by positivity) (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)
      (show (0:ℝ)≤3*Y by positivity))
  have main := hbase.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsmall hcomp 4)
    (show 0≤B*(W:ℝ)*Y by positivity))
  have same (n : ℕ) : charMain n χ=charMain n ψ := by
    simpa only [ψ,DirichletCharacter.changeLevel_primitiveCharacter] using
      charMain_changeLevel n χ.conductor_dvd_level (NeZero.pos q) ψ
  have row (n : ℕ) (hn : n∈Ico Y (2*Y)) :
      ‖arithmeticIncrement χ W n‖^2≤2*‖arithmeticIncrement ψ W n‖^2+8*J^2*L^4 := by
    obtain ⟨ha,hb⟩ := mem_Ico.mp hn
    let e := fun m => psiChar m χ-psiChar m ψ
    have h₁ : ‖e n‖≤J*L^2 := loss χ hY ha (by omega)
    have h₂ : ‖e (n+W)‖≤J*L^2 := loss χ hY (by omega) (by omega)
    have eqn : arithmeticIncrement χ W n=arithmeticIncrement ψ W n+(e (n+W)-e n) := by
      unfold arithmeticIncrement;rw [same,same];dsimp only [e];abel
    rw [eqn]
    have htri := (norm_add_le (arithmeticIncrement ψ W n) (e (n+W)-e n)).trans
      (add_le_add le_rfl ((norm_sub_le ..).trans (add_le_add h₂ h₁)))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hsq,sq_nonneg (‖arithmeticIncrement ψ W n‖-2*J*L^2)]
  have hsum := sum_le_sum row
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*Y-Y=Y by omega] at hsum
  have hW' : (1:ℝ)≤W := by exact_mod_cast hW
  have hweak : (∑ n∈Ico Y (2*Y),‖arithmeticIncrement χ W n‖^2)≤D*W*Y*L^4 := by
    apply hsum.trans
    dsimp only [D]
    nlinarith only [main,mul_le_mul_of_nonneg_right hW' (show 0≤J^2*(Y:ℝ)*L^4 by positivity)]
  have hqY : (2:ℝ)≤(q:ℝ)*Y := hy.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hq)
  have hl : 1/2≤l := by
    have h := Real.one_sub_inv_le_log_of_pos (x:=(2:ℝ)) (by norm_num)
    norm_num at h
    exact h.trans (log_le_log (by norm_num) hqY)
  have hlog : L≤13*l := by
    dsimp [L,budgetLog,l]
    rw [show (q:ℝ)*(3*Y)=3*((q:ℝ)*Y) by ring,log_mul (by norm_num) (by positivity)]
    change _≤13*l
    change 4+(log 3+l)≤_
    linarith only [hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hpow := pow_le_pow_left₀ (show 0≤L by linarith) hlog 4
  have hstep : (∫ u in (Y:ℝ)..2*Y,‖lambdaWindowError q W χ u‖^2)=
      ∑ n∈Ico Y (2*Y),‖arithmeticIncrement χ W n‖^2 := by
    rw [show 2*(Y:ℝ)=((2*Y:ℕ):ℝ) by norm_num,←integral_nat_floor_eq_sum
      (fun n => ‖arithmeticIncrement χ W n‖^2) (show Y≤2*Y by omega)]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by exact_mod_cast (show Y≤2*Y by omega))] at hu
    change ‖lambdaWindowError q W χ u‖^2=‖arithmeticIncrement χ W ⌊u⌋₊‖^2
    rw [actual_floor χ W ((Nat.cast_nonneg _).trans hu.1)]
  rw [hstep]
  apply hweak.trans
  calc
    _ ≤ D*W*Y*(13*l)^4 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by dsimp only [l];ring
theorem ap_log_four_of_grh (hGRH : GoldbachGRHInterface.DirichletLZerosOnLine) :
    GoldbachGRHSmall.APMeanSquareLogFourInput := by
  obtain ⟨C,hC,h⟩ := uniform_character_log_four hGRH
  refine ⟨C,hC,?_⟩
  intro Y q W hY hq _ hW hWY
  let _ : NeZero q := ⟨by omega⟩
  exact Goldbach03.apVariance_le_of_all_character_integrals Y W q _ (fun χ => h q χ Y W hY hW hWY)
end
end GoldbachC2Contour
end
section
namespace GoldbachC2
theorem dirichletZerosOnLine : GoldbachGRHInterface.DirichletLZerosOnLine :=
  LFunction_eq_zero_re
end GoldbachC2
end
section
namespace GoldbachC2
theorem apMeanSquareLogFour : GoldbachGRHSmall.APMeanSquareLogFourInput :=
  GoldbachC2Contour.ap_log_four_of_grh dirichletZerosOnLine
end GoldbachC2
end
section
namespace GoldbachC2.Trusted
theorem largeAP : GoldbachGRH.APPsiErrorLocal := by
  obtain ⟨C,hC,H⟩ := Conjectures.Goldbach.GrhProgressionError GoldbachC2.dirichletZerosOnLine
  refine ⟨4*C,by positivity,?_⟩
  intro u q a hu hq _ ha hcop
  have h := H q a u hq hcop hu
  rw [Nat.mod_eq_of_lt ha] at h
  change |GoldbachGRH.psiAP u q a - (u:ℝ)/q.totient| ≤ _ at h
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hu2 : (2:ℝ)≤u := by exact_mod_cast hu
  have hqu : (2:ℝ)≤(q:ℝ)*u := hu2.trans (le_mul_of_one_le_left (by positivity) hq1)
  have hp : (0:ℝ)<(q:ℝ)*u := by linarith
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hqu
  have hh : Real.log (2*(q:ℝ)*u) ≤ 2*Real.log ((q:ℝ)*u) := by
    rw [mul_assoc,Real.log_mul (by norm_num) hp.ne']; linarith only [hlog]
  have hn : 0≤Real.log (2*(q:ℝ)*u) := Real.log_nonneg (by rw [mul_assoc]; linarith only [hqu])
  apply h.trans
  calc _ ≤ C*Real.sqrt u*(2*Real.log ((q:ℝ)*u))^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hh _) (by positivity)
       _ = _ := by ring
theorem frozen_of_band (hband : Role03HarmanAdapter.BandInput GoldbachReferenceInput.reference) :
    GoldbachConditionalEndpoint.FrozenStatement :=
  GoldbachGRH.frozen_of_local_AP_psi_error_and_band largeAP hband
end GoldbachC2.Trusted
end
section
namespace Goldbach03
open Filter GoldbachGRHSmall
theorem eventually_actual_small_side_conditions :
    ∀ᶠ Y : ℕ in atTop,
      2 ≤ Y ∧ 1 ≤ Real.log (Y : ℝ) ∧ 0 < N Y ∧ (N Y : ℝ) ^ 2 ≤ H Y ∧
      (∀ n ∈ primeBand Y, ‖primeWeight Y n‖ ≤ (Y : ℝ) ^ (1 / 80 : ℝ)) ∧
      ∀ q : ℕ, 0 < q → q ≤ N Y →
        (∀ n : ℕ, primeWeight Y n ≠ 0 → n.Coprime q) ∧
        2 * windowWidth Y q ≤ q * N Y ∧
        (q : ℝ) ^ 2 * H Y ≤ 9 * (windowWidth Y q : ℝ) ^ 2 := by
  have hp := eventually_log_rpow_le_const_rpow 1 (1 / 80) (1 / 2)
    (by norm_num) (by norm_num)
  filter_upwards [eventually_scale_data 3, hp] with Y hdata hpoint
  obtain ⟨hY, hL, hT, _hQ, _habs⟩ := hdata
  have hN : 0 < N Y := by
    have hf : T Y < (N Y : ℝ) + 1 := Nat.lt_floor_add_one (T Y)
    have hn : (0 : ℝ) < N Y := by linarith
    exact_mod_cast hn
  have hNH : (N Y : ℝ) ^ 2 ≤ H Y := by
    calc
      (N Y : ℝ) ^ 2 ≤ (T Y) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (N_le_T Y) 2
      _ = H Y := T_sq Y
  refine ⟨hY, hL, hN, hNH, ?_, ?_⟩
  · intro n _hn
    rw [Real.norm_eq_abs]
    calc
      |primeWeight Y n| ≤ Real.log (2 * (Y : ℝ)) := primeWeight_abs_le_log Y n
      _ ≤ 2 * Real.log (Y : ℝ) := log_two_mul_le_twice_log hY
      _ ≤ (Y : ℝ) ^ (1 / 80 : ℝ) := by
        rw [Real.rpow_one] at hpoint
        linarith
  · intro q hq hqN
    have hq1 : 1 ≤ q := hq
    refine ⟨?_, twice_windowWidth_le_qN hq1 hT, ?_⟩
    · intro n hn
      exact (ZMod.isUnit_iff_coprime n q).mp (primeWeight_isUnit_at_scale hY hq1 hqN hn)
    · have hlow := windowWidth_strict_lower Y q
      have hqt : 0 ≤ (q : ℝ) * T Y := mul_nonneg (Nat.cast_nonneg q) (T_nonneg Y)
      calc
        (q : ℝ) ^ 2 * H Y = ((q : ℝ) * T Y) ^ 2 := by rw [mul_pow, T_sq]
        _ ≤ (3 * (windowWidth Y q : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hqt (by linarith) 2
        _ = 9 * (windowWidth Y q : ℝ) ^ 2 := by ring
theorem eventually_actual_log_costs :
    ∀ B : ℝ, 3 ≤ B → ∀ᶠ Y : ℕ in atTop,
      (Q Y B : ℝ) ^ 4 / H Y ≤ 1 / (Real.log (Y : ℝ)) ^ B ∧
      2 * H Y * ((Y : ℝ) ^ (1 / 80 : ℝ) + (Q Y B : ℝ)) ^ 2 ≤
        (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by
  intro B _hB
  have hQ := eventually_log_rpow_le_const_rpow B (1 / 80) 1
    (by norm_num) (by norm_num)
  have hR := eventually_log_rpow_le_const_rpow (5 * B) (5009 / 45000) 1
    (by norm_num) (by norm_num)
  have hE := eventually_log_rpow_le_const_rpow B (19433 / 22500) (1 / 8)
    (by norm_num) (by norm_num)
  filter_upwards [eventually_scale_data B, hQ, hR, hE] with Y hdata hq hr he
  obtain ⟨hY, hL, _hT, _hQN, _habs⟩ := hdata
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hLpos : 0 < Real.log (Y : ℝ) := by linarith
  have hLB : 0 < (Real.log (Y : ℝ)) ^ B := Real.rpow_pos_of_pos hLpos B
  have hH : 0 < H Y := by rw [H_eq]; exact Real.rpow_pos_of_pos hYpos _
  have hfloor : (Q Y B : ℝ) ≤ (Real.log (Y : ℝ)) ^ B := by
    rw [Q_eq]
    exact Nat.floor_le (Real.rpow_nonneg hLpos.le B)
  have hqpower : (Q Y B : ℝ) ≤ (Y : ℝ) ^ (1 / 80 : ℝ) :=
    hfloor.trans (by simpa only [one_mul] using hq)
  constructor
  · have hprod : (Q Y B : ℝ) ^ 4 * (Real.log (Y : ℝ)) ^ B ≤ H Y := by
      calc
        _ ≤ ((Real.log (Y : ℝ)) ^ B) ^ 4 * (Real.log (Y : ℝ)) ^ B :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor 4) hLB.le
        _ = (Real.log (Y : ℝ)) ^ (5 * B) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
          congr 1
          ring
        _ ≤ H Y := by simpa only [one_mul, H_eq] using hr
    apply (div_le_div_iff₀ hH hLB).mpr
    simpa only [one_mul] using hprod
  · have hp : 0 ≤ (Y : ℝ) ^ (1 / 80 : ℝ) := Real.rpow_nonneg hYpos.le _
    have hsq : ((Y : ℝ) ^ (1 / 80 : ℝ) + (Q Y B : ℝ)) ^ 2 ≤
        (2 * (Y : ℝ) ^ (1 / 80 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hpre : 2 * H Y * ((Y : ℝ) ^ (1 / 80 : ℝ) + (Q Y B : ℝ)) ^ 2 ≤
        8 * H Y * ((Y : ℝ) ^ (1 / 80 : ℝ)) ^ 2 := by
      calc
        _ ≤ 2 * H Y * (2 * (Y : ℝ) ^ (1 / 80 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = _ := by ring
    have hpower : H Y * ((Y : ℝ) ^ (1 / 80 : ℝ)) ^ 2 *
        (Y : ℝ) ^ (19433 / 22500 : ℝ) = (Y : ℝ) := by
      rw [H_eq, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le,
        ← Real.rpow_add hYpos, ← Real.rpow_add hYpos]
      norm_num
    apply (le_div_iff₀ hLB).mpr
    calc
      _ ≤ (8 * H Y * ((Y : ℝ) ^ (1 / 80 : ℝ)) ^ 2) *
          (Real.log (Y : ℝ)) ^ B := mul_le_mul_of_nonneg_right hpre hLB.le
      _ ≤ (8 * H Y * ((Y : ℝ) ^ (1 / 80 : ℝ)) ^ 2) *
          ((1 / 8 : ℝ) * (Y : ℝ) ^ (19433 / 22500 : ℝ)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = H Y * ((Y : ℝ) ^ (1 / 80 : ℝ)) ^ 2 * (Y : ℝ) ^ (19433 / 22500 : ℝ) := by ring
      _ = (Y : ℝ) := hpower
end Goldbach03
end
section
namespace Goldbach03
open Finset GoldbachGRHSmall
open scoped BigOperators
theorem norm_sum_mul_sq_le {ι : Type*} (s : Finset ι) (g z : ι → ℂ) :
    ‖∑ i ∈ s, g i * z i‖ ^ 2 ≤
      (∑ i ∈ s, ‖g i‖ ^ 2) * (∑ i ∈ s, ‖z i‖ ^ 2) := by
  have ht : ‖∑ i ∈ s, g i * z i‖ ≤ ∑ i ∈ s, ‖g i‖ * ‖z i‖ := by
    simpa only [norm_mul] using norm_sum_le s (fun i => g i * z i)
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (sum_mul_sq_le_sq_mul_sq s (fun i => ‖g i‖) (fun i => ‖z i‖))
theorem reconstructed_prime_window_energy_le (Y q : ℕ) [NeZero q]
    (g : DirichletCharacter ℂ q → ℂ)
    (hg : (∑ χ : DirichletCharacter ℂ q, ‖g χ‖ ^ 2) ≤ 1) :
    (∑ t ∈ internalEndpoints Y (windowWidth Y q),
      ‖∑ χ : DirichletCharacter ℂ q,
        g χ * primeWindowError Y q (windowWidth Y q) t χ‖ ^ 2) ≤
      primeWindowEnergy Y q := by
  classical
  unfold primeWindowEnergy
  rw [sum_comm]
  apply sum_le_sum
  intro t _ht
  calc
    _ ≤ (∑ χ : DirichletCharacter ℂ q, ‖g χ‖ ^ 2) *
        (∑ χ : DirichletCharacter ℂ q,
          ‖primeWindowError Y q (windowWidth Y q) t χ‖ ^ 2) :=
      norm_sum_mul_sq_le univ g (primeWindowError Y q (windowWidth Y q) t)
    _ ≤ 1 * (∑ χ : DirichletCharacter ℂ q,
          ‖primeWindowError Y q (windowWidth Y q) t χ‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hg (sum_nonneg (fun _ _ => sq_nonneg _))
    _ = _ := one_mul _
end Goldbach03
end
section
open Finset
open B13NondividingResidueReductionProof
open B13NondividingResidueReductionProof.DyadicMixedB4Geometric (phase)
open B13NondividingResidueReductionProof.DyadicMixedB4Ramanujan
open B13NondividingResidueReductionProof.BombieriVinogradov.LargeSieve
namespace GoldbachReferenceGeometry
noncomputable section
theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase_eq_additivePhase, additivePhase_add]
theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase_eq_additivePhase, norm_additivePhase]
theorem phase_zero : phase 0 = 1 := by
  simp [phase]
theorem phase_intCast (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  have he : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_int_mul_two_pi_mul_I]
theorem phase_add_intCast (x : ℝ) (k : ℤ) : phase (x + (k : ℝ)) = phase x := by
  rw [phase_add, phase_intCast, mul_one]
theorem phase_int_mul_add_int (n k : ℤ) (x : ℝ) :
    phase ((n : ℝ) * (x + (k : ℝ))) = phase ((n : ℝ) * x) := by
  rw [mul_add, ← Int.cast_mul, phase_add_intCast]
theorem rational_eq_normalized_add_int (x : ℚ) :
    ∃ r : ℕ, ∃ k : ℤ, r < x.den ∧ r.Coprime x.den ∧
      (x : ℝ) = (r : ℝ) / x.den + (k : ℝ) := by
  let r : ℕ := (Int.fract x).num.natAbs
  have hnum0 : 0 ≤ (Int.fract x).num := Rat.num_nonneg.mpr (Int.fract_nonneg x)
  have hnum : (r : ℝ) = ((Int.fract x).num : ℝ) := by
    have hz : (r : ℤ) = (Int.fract x).num := Int.natAbs_of_nonneg hnum0
    exact_mod_cast hz
  have hrepr : ((Int.fract x : ℚ) : ℝ) = (r : ℝ) / x.den := by
    rw [Rat.cast_def, Rat.den_intFract, ← hnum]
  have hden : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hlt : (r : ℝ) / x.den < 1 := by
    rw [← hrepr]
    exact_mod_cast Int.fract_lt_one x
  refine ⟨r, ⌊x⌋, ?_, ?_, ?_⟩
  · exact_mod_cast (div_lt_one hden).mp hlt
  · simpa only [Rat.den_intFract] using (Int.fract x).reduced
  · rw [← hrepr]
    exact_mod_cast (Int.fract_add_floor x).symm
theorem reduced_fraction_eq {q d r a : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hr : r.Coprime q) (ha : a.Coprime d)
    (h : (r : ℝ) / q = (a : ℝ) / d) : q = d ∧ r = a := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have heq : r * d = a * q := by
    exact_mod_cast (div_eq_div_iff hqr hdr).mp h
  have hqd : q ∣ d := hr.symm.dvd_of_dvd_mul_left (by rw [heq]; exact dvd_mul_left q a)
  have hdq : d ∣ q := ha.symm.dvd_of_dvd_mul_left (by rw [← heq]; exact dvd_mul_left d r)
  have hqd_eq : q = d := Nat.dvd_antisymm hqd hdq
  refine ⟨hqd_eq, ?_⟩
  rw [← hqd_eq] at heq
  exact Nat.eq_of_mul_eq_mul_right hq heq
theorem reduced_fraction_sub_ne_int {q d r a : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hrq : r < q) (had : a < d) (hr : r.Coprime q) (ha : a.Coprime d)
    (hne : ¬(q = d ∧ r = a)) (k : ℤ) :
    (r : ℝ) / q - (a : ℝ) / d ≠ (k : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hr0 : (0 : ℝ) ≤ (r : ℝ) / q := by positivity
  have ha0 : (0 : ℝ) ≤ (a : ℝ) / d := by positivity
  have hr1 : (r : ℝ) / q < 1 := (div_lt_one hqr).mpr (by exact_mod_cast hrq)
  have ha1 : (a : ℝ) / d < 1 := (div_lt_one hdr).mpr (by exact_mod_cast had)
  intro h
  have hk0 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
  have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have hk : k = 0 := by omega
  apply hne
  apply reduced_fraction_eq hq hd hr ha
  have hzero : (r : ℝ) / q - (a : ℝ) / d = 0 := by simpa [hk] using h
  exact sub_eq_zero.mp hzero
theorem rational_round_distance {m : ℤ} {D : ℕ} (hD : 0 < D)
    (hne : (m : ℝ) / D ≠ (round ((m : ℝ) / D) : ℝ)) :
    1 / (D : ℝ) ≤ |(m : ℝ) / D - (round ((m : ℝ) / D) : ℝ)| := by
  let k : ℤ := round ((m : ℝ) / D)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hnum : m - k * (D : ℤ) ≠ 0 := by
    intro hz
    apply hne
    have hzR : (m : ℝ) - (k : ℝ) * D = 0 := by exact_mod_cast hz
    apply (div_eq_iff hDr.ne').mpr
    linarith
  have hone : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ) * D| := by
    exact_mod_cast Int.one_le_abs hnum
  calc
    1 / (D : ℝ) ≤ |(m : ℝ) - (k : ℝ) * D| / D :=
      div_le_div_of_nonneg_right hone hDr.le
    _ = |(m : ℝ) / D - (k : ℝ)| := by
      rw [show (m : ℝ) / D - (k : ℝ) = ((m : ℝ) - (k : ℝ) * D) / D by
        field_simp, abs_div, abs_of_pos hDr]
theorem reduced_fraction_round_distance {q d r a : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hrq : r < q) (had : a < d) (hr : r.Coprime q) (ha : a.Coprime d)
    (hne : ¬(q = d ∧ r = a)) :
    1 / ((q : ℝ) * d) ≤
      |((r : ℝ) / q - (a : ℝ) / d) -
        (round ((r : ℝ) / q - (a : ℝ) / d) : ℝ)| := by
  let m : ℤ := (r : ℤ) * d - (a : ℤ) * q
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hrepr : (m : ℝ) / (q * d : ℕ) = (r : ℝ) / q - (a : ℝ) / d := by
    dsimp [m]
    push_cast
    field_simp [hqR, hdR]
  have hn : (m : ℝ) / (q * d : ℕ) ≠ (round ((m : ℝ) / (q * d : ℕ)) : ℝ) := by
    rw [hrepr]
    exact reduced_fraction_sub_ne_int hq hd hrq had hr ha hne _
  have h := rational_round_distance (Nat.mul_pos hq hd) hn
  rw [hrepr] at h
  simpa only [Nat.cast_mul] using h
theorem norm_phase_window_eq (s : ℤ) (K : ℕ) (θ : ℝ) :
    ‖∑ j ∈ range K, phase (((s : ℝ) + j) * θ)‖ =
      ‖∑ j ∈ range K, phase ((j : ℝ) * θ)‖ := by
  simp_rw [add_mul, phase_add, ← mul_sum, norm_mul, norm_phase, one_mul]
theorem phase_window_le_inv_round_distance (s : ℤ) (K : ℕ) (θ : ℝ)
    (hθ : 0 < |θ - (round θ : ℝ)|) :
    ‖∑ j ∈ range K, phase (((s : ℝ) + j) * θ)‖ ≤
      1 / (2 * |θ - (round θ : ℝ)|) := by
  rw [norm_phase_window_eq]
  simpa only [phase, mul_assoc] using
    goldbach_geometric_sum_le_inv_twice_round_distance θ K hθ
theorem nonresonant_phase_window_bound {q d r a : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hrq : r < q) (had : a < d) (hr : r.Coprime q) (ha : a.Coprime d)
    (hne : ¬(q = d ∧ r = a)) (s : ℤ) (K : ℕ) :
    ‖∑ j ∈ range K, phase (((s : ℝ) + j) * ((r : ℝ) / q - (a : ℝ) / d))‖ ≤
      (q : ℝ) * d / 2 := by
  have hdistance := reduced_fraction_round_distance hq hd hrq had hr ha hne
  have hqd : (0 : ℝ) < (q : ℝ) * d := by positivity
  have hpositive : 0 < |((r : ℝ) / q - (a : ℝ) / d) -
      (round ((r : ℝ) / q - (a : ℝ) / d) : ℝ)| :=
    (one_div_pos.mpr hqd).trans_le hdistance
  refine (phase_window_le_inv_round_distance s K _ hpositive).trans ?_
  calc
    _ ≤ 1 / (2 * (1 / ((q : ℝ) * d))) := by gcongr
    _ = (q : ℝ) * d / 2 := by field_simp
end
end GoldbachReferenceGeometry
end
section
open Finset
open B13NondividingResidueReductionProof
open B13NondividingResidueReductionProof.DyadicMixedB4Geometric (phase)
open B13NondividingResidueReductionProof.DyadicMixedB4ArcGeometry (numSet)
open B13NondividingResidueReductionProof.DyadicMixedB4ArcCenters (ramanujan)
open B13NondividingResidueReductionProof.DyadicMixedB4Ramanujan
open GoldbachReferenceGeometry
namespace GoldbachReferenceWindows
noncomputable section
def ramanujanCoefficient (Q : ℕ) (n : ℤ) : ℂ :=
  ∑ d ∈ range (Q + 1),
    (((ArithmeticFunction.moebius d : ℝ) / d.totient : ℝ) : ℂ) *
      standardRamanujan d (-n)
def bandedRamanujanCoefficient (Y Q : ℕ) (n : ℤ) : ℂ :=
  if (Y : ℤ) < n ∧ n ≤ ((2 * Y : ℕ) : ℤ) then ramanujanCoefficient Q n else 0
theorem reference_eq_sum_ramanujanCoefficient (Y Q : ℕ) (t : ℝ) :
    GoldbachReferenceInput.reference Y Q t =
      ∑ n ∈ Ioc Y (2 * Y), ramanujanCoefficient Q n * GoldbachBeaumontSampling.wave n t := rfl
theorem standardRamanujan_zero (k : ℤ) : standardRamanujan 0 k = 0 := by
  simp [standardRamanujan, ramanujan, numSet]
theorem standardRamanujan_eq_phase_sum {q : ℕ} (hq : 0 < q) (k : ℤ) :
    standardRamanujan q k =
      ∑ a ∈ (range q).filter (fun a => a.Coprime q), phase ((k : ℝ) * ((a : ℝ) / q)) := by
  by_cases hq1 : q = 1
  · subst q
    simp [standardRamanujan, phase_zero]
  · rw [standardRamanujan, ite_eq_right hq1, ramanujan,
      numSet_eq_coprime_filter (by omega)]
theorem coprime_residues_card (q : ℕ) :
    ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
  simp only [Nat.totient_eq_card_coprime, Nat.coprime_comm]
theorem norm_standardRamanujan_le_totient (q : ℕ) (k : ℤ) :
    ‖standardRamanujan q k‖ ≤ (q.totient : ℝ) := by
  by_cases hq : q = 0
  · subst q
    simp [standardRamanujan_zero]
  rw [standardRamanujan_eq_phase_sum (Nat.pos_of_ne_zero hq)]
  calc
    _ ≤ ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        ‖phase ((k : ℝ) * ((a : ℝ) / q))‖ := norm_sum_le _ _
    _ = (q.totient : ℝ) := by
      simp [norm_phase, coprime_residues_card]
theorem abs_moebius_real_le_one (q : ℕ) : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
theorem norm_weighted_standardRamanujan_le_one (q : ℕ) (k : ℤ) :
    ‖(((ArithmeticFunction.moebius q : ℝ) / q.totient : ℝ) : ℂ) *
      standardRamanujan q k‖ ≤ 1 := by
  by_cases hq : q = 0
  · subst q
    simp
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hφ]
  calc
    _ ≤ (|(ArithmeticFunction.moebius q : ℝ)| / q.totient) * q.totient :=
      mul_le_mul_of_nonneg_left (norm_standardRamanujan_le_totient q k) (by positivity)
    _ = |(ArithmeticFunction.moebius q : ℝ)| := div_mul_cancel₀ _ hφ.ne'
    _ ≤ 1 := abs_moebius_real_le_one q
theorem norm_ramanujanCoefficient_le (Q : ℕ) (n : ℤ) :
    ‖ramanujanCoefficient Q n‖ ≤ (Q : ℝ) := by
  unfold ramanujanCoefficient
  rw [sum_range_succ']
  simp only [Nat.totient_zero, Nat.cast_zero, div_zero, Complex.ofReal_zero, zero_mul, add_zero]
  calc
    _ ≤ ∑ d ∈ range Q,
        ‖(((ArithmeticFunction.moebius (d + 1) : ℝ) / (d + 1).totient : ℝ) : ℂ) *
          standardRamanujan (d + 1) (-n)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ range Q, (1 : ℝ) :=
      sum_le_sum (fun d _ => norm_weighted_standardRamanujan_le_one (d + 1) (-n))
    _ = (Q : ℝ) := by simp
theorem norm_bandedRamanujanCoefficient_le (Y Q : ℕ) (n : ℤ) :
    ‖bandedRamanujanCoefficient Y Q n‖ ≤ (Q : ℝ) := by
  unfold bandedRamanujanCoefficient
  split_ifs
  · exact norm_ramanujanCoefficient_le Q n
  · simpa only [norm_zero] using (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
theorem standardRamanujan_window_expansion {d : ℕ} (hd : 0 < d)
    (q r K : ℕ) (s : ℤ) :
    (∑ j ∈ range K, standardRamanujan d (-(s + (j : ℤ))) *
      phase (((s : ℝ) + j) * ((r : ℝ) / q))) =
    ∑ a ∈ (range d).filter (fun a => a.Coprime d),
      ∑ j ∈ range K, phase (((s : ℝ) + j) * ((r : ℝ) / q - (a : ℝ) / d)) := by
  simp_rw [standardRamanujan_eq_phase_sum hd, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun j _ => ?_))
  rw [← phase_add]
  congr 1
  push_cast
  ring
theorem standardRamanujan_window_error_le {q r d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (hrq : r < q) (hr : r.Coprime q)
    (s : ℤ) (K : ℕ) :
    ‖(∑ j ∈ range K, standardRamanujan d (-(s + (j : ℤ))) *
        phase (((s : ℝ) + j) * ((r : ℝ) / q))) -
      (if d = q then (K : ℂ) else 0)‖ ≤
      (d.totient : ℝ) * ((q : ℝ) * d / 2) := by
  classical
  have hmain :
      (∑ a ∈ (range d).filter (fun a => a.Coprime d),
        if d = q ∧ a = r then (K : ℂ) else 0) =
        if d = q then (K : ℂ) else 0 := by
    by_cases hdq : d = q
    · subst d
      simp [hrq, hr]
    · simp [hdq]
  rw [standardRamanujan_window_expansion hd, ← hmain, ← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ (range d).filter (fun a => a.Coprime d),
        ‖(∑ j ∈ range K,
          phase (((s : ℝ) + j) * ((r : ℝ) / q - (a : ℝ) / d))) -
            (if d = q ∧ a = r then (K : ℂ) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ (range d).filter (fun a => a.Coprime d), ((q : ℝ) * d / 2) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨had, hac⟩ := mem_filter.mp ha
      by_cases heq : d = q ∧ a = r
      · obtain ⟨rfl, rfl⟩ := heq
        simp [phase_zero]
        positivity
      · rw [ite_eq_right heq, sub_zero]
        apply nonresonant_phase_window_bound hq hd hrq (mem_range.mp had) hr hac
        rintro ⟨rfl, rfl⟩
        exact heq ⟨rfl, rfl⟩
    _ = (d.totient : ℝ) * ((q : ℝ) * d / 2) := by
      simp [coprime_residues_card, nsmul_eq_mul]
theorem weighted_standardRamanujan_window_error_le {q r d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (hrq : r < q) (hr : r.Coprime q)
    (s : ℤ) (K : ℕ) :
    ‖(((ArithmeticFunction.moebius d : ℝ) / d.totient : ℝ) : ℂ) *
      ((∑ j ∈ range K, standardRamanujan d (-(s + (j : ℤ))) *
        phase (((s : ℝ) + j) * ((r : ℝ) / q))) -
        (if d = q then (K : ℂ) else 0))‖ ≤ (q : ℝ) * d / 2 := by
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hφ]
  calc
    _ ≤ (|(ArithmeticFunction.moebius d : ℝ)| / d.totient) *
        ((d.totient : ℝ) * ((q : ℝ) * d / 2)) :=
      mul_le_mul_of_nonneg_left (standardRamanujan_window_error_le hq hd hrq hr s K)
        (by positivity)
    _ = |(ArithmeticFunction.moebius d : ℝ)| * ((q : ℝ) * d / 2) := by
      field_simp
    _ ≤ (q : ℝ) * d / 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (abs_moebius_real_le_one d) (show 0 ≤ (q : ℝ) * d / 2 by positivity)
theorem ramanujanCoefficient_window_error_le {q r : ℕ}
    (hq : 0 < q) (hrq : r < q) (hr : r.Coprime q)
    (Q K : ℕ) (s : ℤ) :
    ‖(∑ j ∈ range K, ramanujanCoefficient Q (s + (j : ℤ)) *
      phase (((s : ℝ) + j) * ((r : ℝ) / q))) -
      (if q ≤ Q then
        (((ArithmeticFunction.moebius q : ℝ) / q.totient : ℝ) : ℂ) * (K : ℂ)
       else 0)‖ ≤ (q : ℝ) * (Q : ℝ) ^ 2 / 2 := by
  classical
  let c : ℕ → ℂ := fun d => (((ArithmeticFunction.moebius d : ℝ) / d.totient : ℝ) : ℂ)
  have hc0 : c 0 = 0 := by simp [c]
  have hmain :
      (∑ d ∈ range (Q + 1), c d * (if d = q then (K : ℂ) else 0)) =
        if q ≤ Q then c q * (K : ℂ) else 0 := by
    simp [mul_ite]
  have hsum :
      (∑ j ∈ range K, ramanujanCoefficient Q (s + (j : ℤ)) *
        phase (((s : ℝ) + j) * ((r : ℝ) / q))) =
      ∑ d ∈ range (Q + 1), c d *
        (∑ j ∈ range K, standardRamanujan d (-(s + (j : ℤ))) *
          phase (((s : ℝ) + j) * ((r : ℝ) / q))) := by
    simp only [ramanujanCoefficient, c, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  change ‖_ - (if q ≤ Q then c q * (K : ℂ) else 0)‖ ≤ _
  rw [hsum, ← hmain, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [sum_range_succ']
  simp only [hc0, zero_mul, add_zero]
  calc
    _ ≤ ∑ d ∈ range Q, ‖c (d + 1) *
        ((∑ j ∈ range K, standardRamanujan (d + 1) (-(s + (j : ℤ))) *
          phase (((s : ℝ) + j) * ((r : ℝ) / q))) -
            (if d + 1 = q then (K : ℂ) else 0))‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ range Q, (q : ℝ) * (d + 1 : ℕ) / 2 := by
      apply sum_le_sum
      intro d _
      exact weighted_standardRamanujan_window_error_le hq (Nat.succ_pos d) hrq hr s K
    _ ≤ ∑ d ∈ range Q, (q : ℝ) * Q / 2 := by
      apply sum_le_sum
      intro d hd
      have hdQ : (d + 1 : ℕ) ≤ Q := mem_range.mp hd
      gcongr
    _ = (q : ℝ) * (Q : ℝ) ^ 2 / 2 := by simp; ring
theorem ramanujanCoefficient_window_rat_error_le (x : ℚ) (Q K : ℕ) (s : ℤ) :
    ‖(∑ j ∈ range K, ramanujanCoefficient Q (s + (j : ℤ)) *
      phase (((s : ℝ) + j) * (x : ℝ))) -
      (if x.den ≤ Q then
        (((ArithmeticFunction.moebius x.den : ℝ) / x.den.totient : ℝ) : ℂ) * (K : ℂ)
       else 0)‖ ≤ (x.den : ℝ) * (Q : ℝ) ^ 2 / 2 := by
  obtain ⟨r, k, hrq, hr, hx⟩ := rational_eq_normalized_add_int x
  have hphase (j : ℕ) :
      phase (((s : ℝ) + j) * (x : ℝ)) =
        phase (((s : ℝ) + j) * ((r : ℝ) / x.den)) := by
    rw [hx]
    simpa only [Int.cast_add, Int.cast_natCast] using
      phase_int_mul_add_int (s + (j : ℤ)) k ((r : ℝ) / x.den)
  simp_rw [hphase]
  exact ramanujanCoefficient_window_error_le x.den_pos hrq hr Q K s
theorem ramanujanCoefficient_Icc_rat_error_le (x : ℚ) (Q : ℕ) (lo hi : ℤ) :
    ‖(∑ n ∈ Icc lo hi, ramanujanCoefficient Q n * phase ((n : ℝ) * (x : ℝ))) -
      (if x.den ≤ Q then
        (((ArithmeticFunction.moebius x.den : ℝ) / x.den.totient : ℝ) : ℂ) *
          ((Icc lo hi).card : ℂ)
       else 0)‖ ≤ (x.den : ℝ) * (Q : ℝ) ^ 2 / 2 := by
  rw [Int.card_Icc, Int.Icc_eq_finset_map, sum_map]
  simpa only [Function.Embedding.trans_apply, Nat.castEmbedding_apply,
    addLeftEmbedding_apply, Int.cast_add, Int.cast_natCast] using
    ramanujanCoefficient_window_rat_error_le x Q (hi + 1 - lo).toNat lo
end
end GoldbachReferenceWindows
end
section
open Finset
open GoldbachGRHSmall
open B13NondividingResidueReductionProof.DyadicMixedB4Geometric (phase)
namespace GoldbachReferenceWindows
noncomputable section
theorem ramanujanCoefficient_intWindow_rat_error_le
    (x : ℚ) (Q W : ℕ) (t : ℤ) :
    ‖(∑ n ∈ intWindow t W,
        ramanujanCoefficient Q n * phase ((n : ℝ) * (x : ℝ))) -
      (if x.den ≤ Q then
        (((ArithmeticFunction.moebius x.den : ℝ) / x.den.totient : ℝ) : ℂ) * (W : ℂ)
       else 0)‖ ≤ (x.den : ℝ) * (Q : ℝ) ^ 2 / 2 := by
  have hlength : t + 1 - (t - (W : ℤ) + 1) = (W : ℤ) := by omega
  simpa only [intWindow, Int.card_Icc, hlength, Int.toNat_natCast] using
    ramanujanCoefficient_Icc_rat_error_le x Q (t - (W : ℤ) + 1) t
theorem ramanujanCoefficient_natWindow_eq_intWindow
    (x : ℝ) (Q t W : ℕ) (hW : W ≤ t) :
    (∑ n ∈ natWindow t W, ramanujanCoefficient Q n * phase ((n : ℝ) * x)) =
    ∑ n ∈ intWindow (t : ℤ) W, ramanujanCoefficient Q n * phase ((n : ℝ) * x) := by
  apply sum_bij (fun (n : ℕ) _ => (n : ℤ))
  · intro n hn
    simp only [natWindow, mem_Icc] at hn
    simp only [intWindow, mem_Icc]
    omega
  · intro n _ m _ hnm
    exact Int.ofNat_inj.mp hnm
  · intro n hn
    simp only [intWindow, mem_Icc] at hn
    refine ⟨n.toNat, ?_, ?_⟩
    · simp only [natWindow, mem_Icc]
      omega
    · omega
  · intro n _
    simp only [Int.cast_natCast]
theorem ramanujanCoefficient_natWindow_rat_error_le
    (x : ℚ) (Q t W : ℕ) (hW : W ≤ t) :
    ‖(∑ n ∈ natWindow t W,
        ramanujanCoefficient Q n * phase ((n : ℝ) * (x : ℝ))) -
      (if x.den ≤ Q then
        (((ArithmeticFunction.moebius x.den : ℝ) / x.den.totient : ℝ) : ℂ) * (W : ℂ)
       else 0)‖ ≤ (x.den : ℝ) * (Q : ℝ) ^ 2 / 2 := by
  rw [ramanujanCoefficient_natWindow_eq_intWindow (x : ℝ) Q t W hW]
  exact ramanujanCoefficient_intWindow_rat_error_le x Q W t
theorem internal_reference_window_rat_error_le
    (Y : ℕ) (B : ℝ) (x : ℚ) (t : ℕ)
    (ht : t ∈ internalEndpoints Y (windowWidth Y x.den)) :
    ‖(∑ n ∈ natWindow t (windowWidth Y x.den),
        ramanujanCoefficient (Q Y B) n * phase ((n : ℝ) * (x : ℝ))) -
      (if x.den ≤ Q Y B then
        (((ArithmeticFunction.moebius x.den : ℝ) / x.den.totient : ℝ) : ℂ) *
          (windowWidth Y x.den : ℂ)
       else 0)‖ ≤ (x.den : ℝ) * (Q Y B : ℝ) ^ 2 / 2 := by
  apply ramanujanCoefficient_natWindow_rat_error_le
  simp only [internalEndpoints, mem_Icc] at ht
  omega
theorem normalized_internal_reference_window_rat_error_le
    (Y : ℕ) (hY : 0 < Y) (B : ℝ) (x : ℚ) :
    (∑ t ∈ internalEndpoints Y (windowWidth Y x.den),
      ‖(∑ n ∈ natWindow t (windowWidth Y x.den),
        ramanujanCoefficient (Q Y B) n * phase ((n : ℝ) * (x : ℝ))) -
        (if x.den ≤ Q Y B then
          (((ArithmeticFunction.moebius x.den : ℝ) / x.den.totient : ℝ) : ℂ) *
            (windowWidth Y x.den : ℂ)
         else 0)‖ ^ 2) / ((x.den : ℝ) ^ 2 * H Y) ≤
      (Y : ℝ) * (Q Y B : ℝ) ^ 4 / (4 * H Y) := by
  have hden : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hH : 0 < H Y := by rw [H_eq]; exact Real.rpow_pos_of_pos (by exact_mod_cast hY) _
  have hcard : (internalEndpoints Y (windowWidth Y x.den)).card ≤ Y := by
    simp only [internalEndpoints, Nat.card_Icc, windowWidth]
    omega
  calc
    _ ≤ (∑ _t ∈ internalEndpoints Y (windowWidth Y x.den),
        ((x.den : ℝ) * (Q Y B : ℝ) ^ 2 / 2) ^ 2) /
        ((x.den : ℝ) ^ 2 * H Y) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro t ht
      exact pow_le_pow_left₀ (norm_nonneg _) (internal_reference_window_rat_error_le Y B x t ht) 2
    _ = ((internalEndpoints Y (windowWidth Y x.den)).card : ℝ) *
        (Q Y B : ℝ) ^ 4 / (4 * H Y) := by
      simp only [sum_const, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ (Y : ℝ) * (Q Y B : ℝ) ^ 4 / (4 * H Y) := by
      gcongr
theorem actualCutoff_lt_den {Y q : ℕ} {B : ℝ} (hq : Q Y B < q) :
    (Real.log (Y : ℝ)) ^ B < (q : ℝ) := by
  refine (Nat.lt_floor_add_one ((Real.log (Y : ℝ)) ^ B)).trans_le ?_
  exact_mod_cast hq
end
end GoldbachReferenceWindows
end
section
open Finset
open B13NondividingResidueReductionProof
open B13NondividingResidueReductionProof.DyadicMixedB4Geometric (phase)
open B13NondividingResidueReductionProof.DyadicMixedB4MoebiusGauss (moebiusComplex)
open B13NondividingResidueReductionProof.DyadicMixedB4Ramanujan
open scoped ComplexConjugate
namespace GoldbachGaussReconstruction
noncomputable section
variable {q : ℕ} [NeZero q]
def gaussCoefficient (r : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) : ℂ :=
  gaussSum χ⁻¹ ZMod.stdAddChar * χ r / (q.totient : ℂ)
private theorem totient_complex_ne_zero : (q.totient : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
theorem gaussSum_eq_sum_units (χ : DirichletCharacter ℂ q)
    (ψ : AddChar (ZMod q) ℂ) :
    gaussSum χ ψ = ∑ u : (ZMod q)ˣ, χ u * ψ u := by
  classical
  have hset : (univ : Finset (ZMod q)).filter IsUnit =
      (univ : Finset (ZMod q)ˣ).map
        ⟨fun (u : (ZMod q)ˣ) => (u : ZMod q), Units.val_injective⟩ := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact u.isUnit
  unfold gaussSum
  calc
    (∑ a : ZMod q, χ a * ψ a) =
        ∑ a ∈ (univ : Finset (ZMod q)).filter IsUnit, χ a * ψ a := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases ha : IsUnit a
      · simp [ha]
      · simp [ha, χ.map_nonunit ha]
    _ = ∑ u : (ZMod q)ˣ, χ u * ψ u := by rw [hset, sum_map]; rfl
theorem gaussCoefficient_eq_unit_sum (r : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) :
    gaussCoefficient r χ =
      (∑ u : (ZMod q)ˣ, conj (χ u) * ZMod.stdAddChar ((r : ZMod q) * (u : ZMod q))) /
        (q.totient : ℂ) := by
  have hshift := gaussSum_mulShift_eq (χ⁻¹) ZMod.stdAddChar r
  rw [inv_inv] at hshift
  unfold gaussCoefficient
  rw [mul_comm _ (χ r), ← hshift, gaussSum_eq_sum_units]
  congr 1
  apply sum_congr rfl
  intro u _
  rw [AddChar.mulShift_apply]
  congr 1
  exact (MulChar.star_apply' χ (u : ZMod q)).symm
theorem gaussCoefficient_reconstruction (r n : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, gaussCoefficient r χ * χ n) =
      ZMod.stdAddChar ((r : ZMod q) * (n : ZMod q)) := by
  classical
  have hinv (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
      conj (χ u) = χ ((u : ZMod q)⁻¹) := by
    rw [show conj (χ u) = χ⁻¹ u from MulChar.star_apply' χ (u : ZMod q),
      MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
  simp_rw [gaussCoefficient_eq_unit_sum, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  have hinner (u : (ZMod q)ˣ) :
      (∑ χ : DirichletCharacter ℂ q,
        (conj (χ u) * ZMod.stdAddChar ((r : ZMod q) * (u : ZMod q))) * χ n) =
        ZMod.stdAddChar ((r : ZMod q) * (u : ZMod q)) *
          (if u = n then (q.totient : ℂ) else 0) := by
    calc
      _ = ZMod.stdAddChar ((r : ZMod q) * (u : ZMod q)) *
          (∑ χ : DirichletCharacter ℂ q, χ ((u : ZMod q)⁻¹) * χ n) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro χ _
        rw [hinv]
        ring
      _ = _ := by
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
        simp only [Units.val_inj]
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  exact mul_div_cancel_right₀ _ totient_complex_ne_zero
theorem conj_gaussCoefficient (r : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) :
    conj (gaussCoefficient r χ) =
      (∑ u : (ZMod q)ˣ, χ u * conj (ZMod.stdAddChar ((r : ZMod q) * (u : ZMod q)))) /
        (q.totient : ℂ) := by
  rw [gaussCoefficient_eq_unit_sum, map_div₀, map_sum, map_natCast]
  simp only [map_mul, Complex.conj_conj]
theorem norm_stdAddChar (a : ZMod q) : ‖ZMod.stdAddChar a‖ = 1 := by
  simp [ZMod.stdAddChar_apply]
theorem gaussCoefficient_energy (r : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, ‖gaussCoefficient r χ‖ ^ 2) = 1 := by
  have hnorm (χ : DirichletCharacter ℂ q) :
      ((‖gaussCoefficient r χ‖ ^ 2 : ℝ) : ℂ) =
        gaussCoefficient r χ * conj (gaussCoefficient r χ) := by
    simpa only [Complex.ofReal_pow] using (Complex.mul_conj' (gaussCoefficient r χ)).symm
  have hcomplex : ((∑ χ : DirichletCharacter ℂ q,
      ‖gaussCoefficient r χ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    simp_rw [hnorm, conj_gaussCoefficient, ← mul_div_assoc, mul_sum]
    rw [← sum_div, sum_comm]
    have hinner (u : (ZMod q)ˣ) :
        (∑ χ : DirichletCharacter ℂ q, gaussCoefficient r χ *
          (χ u * conj (ZMod.stdAddChar ((r : ZMod q) * (u : ZMod q))))) = 1 := by
      calc
        _ = (∑ χ : DirichletCharacter ℂ q, gaussCoefficient r χ * χ u) *
            conj (ZMod.stdAddChar ((r : ZMod q) * (u : ZMod q))) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro χ _
          ring
        _ = 1 := by
          rw [gaussCoefficient_reconstruction, Complex.mul_conj', norm_stdAddChar]
          norm_num
    simp_rw [hinner]
    simp [ZMod.card_units_eq_totient]
  exact_mod_cast hcomplex
theorem gaussSum_principal_stdAddChar :
    gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar =
      (ArithmeticFunction.moebius q : ℂ) := by
  classical
  by_cases hq1 : q = 1
  · subst q
    rw [gaussSum_eq_sum_units]
    have hv (u : (ZMod 1)ˣ) :
        (1 : DirichletCharacter ℂ 1) u * ZMod.stdAddChar (u : ZMod 1) = 1 := by
      rw [MulChar.one_apply_coe, one_mul, Subsingleton.elim (u : ZMod 1) 0]
      exact AddChar.map_zero_eq_one _
    simp_rw [hv]
    simp
  have hq2 : 1 < q := by have := NeZero.pos q; omega
  have hexp := ramanujan_moebius (q := q) hq2 1
  rw [ramanujan_natural_gauss hq2] at hexp
  simp only [Nat.cast_one, AddChar.mulShift_one] at hexp
  rw [hexp]
  rw [sum_eq_single q]
  · simp [moebiusComplex, Nat.div_self (NeZero.pos q)]
  · intro e he heq
    have hdiv : ¬q / e ∣ 1 := by
      intro h
      have hquot : q / e = 1 := Nat.eq_one_of_dvd_one h
      have hmul : e * (q / e) = q := Nat.mul_div_cancel' (Nat.mem_divisors.mp he).1
      exact heq (by simpa only [hquot, mul_one] using hmul)
    simp [hdiv]
  · intro hnot
    exact False.elim (hnot (Nat.mem_divisors.mpr ⟨dvd_rfl, NeZero.ne q⟩))
theorem gaussCoefficient_principal (r : (ZMod q)ˣ) :
    gaussCoefficient r (1 : DirichletCharacter ℂ q) =
      (((ArithmeticFunction.moebius q : ℝ) / q.totient : ℝ) : ℂ) := by
  rw [gaussCoefficient, inv_one, gaussSum_principal_stdAddChar,
    MulChar.one_apply_coe, mul_one]
  norm_cast
theorem stdAddChar_int_fraction (k : ℤ) :
    ZMod.stdAddChar (k : ZMod q) = phase ((k : ℝ) / q) := by
  rw [ZMod.stdAddChar_coe]
  unfold phase
  congr 1
  push_cast
  ring
def rationalNumeratorUnit (x : ℚ) : (ZMod x.den)ˣ :=
  ZMod.unitOfIsCoprime x.num (by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact x.reduced)
theorem rationalNumeratorUnit_val (x : ℚ) :
    (rationalNumeratorUnit x : ZMod x.den) = (x.num : ZMod x.den) := rfl
def rationalGaussCoefficient (x : ℚ) (χ : DirichletCharacter ℂ x.den) : ℂ := by
  letI : NeZero x.den := ⟨x.den_ne_zero⟩
  exact gaussCoefficient (rationalNumeratorUnit x) χ
theorem rationalGaussCoefficient_energy (x : ℚ) :
    (∑ χ : DirichletCharacter ℂ x.den, ‖rationalGaussCoefficient x χ‖ ^ 2) = 1 := by
  let : NeZero x.den := ⟨x.den_ne_zero⟩
  exact gaussCoefficient_energy (rationalNumeratorUnit x)
theorem rationalGaussCoefficient_principal (x : ℚ) :
    rationalGaussCoefficient x (1 : DirichletCharacter ℂ x.den) =
      (((ArithmeticFunction.moebius x.den : ℝ) / x.den.totient : ℝ) : ℂ) := by
  let : NeZero x.den := ⟨x.den_ne_zero⟩
  exact gaussCoefficient_principal (rationalNumeratorUnit x)
theorem rationalGaussCoefficient_reconstruction (x : ℚ) (n : ℕ)
    (hn : n.Coprime x.den) :
    (∑ χ : DirichletCharacter ℂ x.den, rationalGaussCoefficient x χ * χ (n : ZMod x.den)) =
      phase ((n : ℝ) * (x : ℝ)) := by
  let : NeZero x.den := ⟨x.den_ne_zero⟩
  have h := gaussCoefficient_reconstruction (rationalNumeratorUnit x) (ZMod.unitOfCoprime n hn)
  rw [rationalNumeratorUnit_val, ZMod.coe_unitOfCoprime] at h
  change (∑ χ : DirichletCharacter ℂ x.den,
    gaussCoefficient (rationalNumeratorUnit x) χ * χ (n : ZMod x.den)) = _
  rw [h, ← Int.cast_natCast n, ← Int.cast_mul, stdAddChar_int_fraction]
  congr 1
  rw [Rat.cast_def]
  push_cast
  ring
open GoldbachGRHSmall
theorem primeWindowError_reconstruction (Y W t : ℕ) (x : ℚ)
    (hunit : ∀ n ∈ natWindow t W, primeWeight Y n ≠ 0 → n.Coprime x.den) :
    (∑ χ : DirichletCharacter ℂ x.den,
      rationalGaussCoefficient x χ * primeWindowError Y x.den W t χ) =
      (∑ n ∈ natWindow t W, (primeWeight Y n : ℂ) * phase ((n : ℝ) * (x : ℝ))) -
        (((ArithmeticFunction.moebius x.den : ℝ) / x.den.totient : ℝ) : ℂ) * (W : ℂ) := by
  classical
  have hterm (n : ℕ) (hn : n ∈ natWindow t W) :
      (∑ χ : DirichletCharacter ℂ x.den,
        rationalGaussCoefficient x χ * ((primeWeight Y n : ℂ) * χ (n : ZMod x.den))) =
        (primeWeight Y n : ℂ) * phase ((n : ℝ) * (x : ℝ)) := by
    by_cases hv : primeWeight Y n = 0
    · simp [hv]
    · calc
        _ = (primeWeight Y n : ℂ) *
            (∑ χ : DirichletCharacter ℂ x.den,
              rationalGaussCoefficient x χ * χ (n : ZMod x.den)) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro χ _
          ring
        _ = _ := by rw [rationalGaussCoefficient_reconstruction x n (hunit n hn hv)]
  simp only [primeWindowError, mul_sub, sum_sub_distrib, mul_sum]
  rw [sum_comm]
  have hsum := sum_congr rfl hterm
  rw [hsum]
  congr 1
  simp only [principalIndicator, mul_ite, one_mul, mul_zero, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true]
  rw [rationalGaussCoefficient_principal]
end
end GoldbachGaussReconstruction
end
section
namespace Goldbach03
open Finset GoldbachGRHSmall GoldbachGaussReconstruction
open B13NondividingResidueReductionProof.DyadicMixedB4Geometric (phase)
open scoped BigOperators
theorem prime_additive_window_energy_le (Y : ℕ) (x : ℚ) [NeZero x.den]
    (hunit : ∀ n : ℕ, primeWeight Y n ≠ 0 → n.Coprime x.den) :
    (∑ t ∈ internalEndpoints Y (windowWidth Y x.den),
      ‖(∑ n ∈ natWindow t (windowWidth Y x.den),
        (primeWeight Y n : ℂ) * phase ((n : ℝ) * (x : ℝ))) -
          (((ArithmeticFunction.moebius x.den : ℝ) / x.den.totient : ℝ) : ℂ) *
            (windowWidth Y x.den : ℂ)‖ ^ 2) ≤ primeWindowEnergy Y x.den := by
  classical
  calc
    _ = ∑ t ∈ internalEndpoints Y (windowWidth Y x.den),
        ‖∑ χ : DirichletCharacter ℂ x.den,
          rationalGaussCoefficient x χ * primeWindowError Y x.den (windowWidth Y x.den) t χ‖ ^ 2 := by
      apply sum_congr rfl
      intro t _ht
      rw [primeWindowError_reconstruction Y (windowWidth Y x.den) t x
        (fun n _hn hv => hunit n hv)]
    _ ≤ primeWindowEnergy Y x.den :=
      reconstructed_prime_window_energy_le Y x.den (rationalGaussCoefficient x)
        (rationalGaussCoefficient_energy x).le
theorem normalized_additive_bound_of_joint
    (hjoint : JointPrimeWindowEstimate) (B : ℝ) (hB : 3 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℕ in Filter.atTop,
      ∀ x : ℚ, x.den ≤ N Y → 0 < H Y →
        (∀ n : ℕ, primeWeight Y n ≠ 0 → n.Coprime x.den) →
        (∑ t ∈ internalEndpoints Y (windowWidth Y x.den),
          ‖(∑ n ∈ natWindow t (windowWidth Y x.den),
            (primeWeight Y n : ℂ) * phase ((n : ℝ) * (x : ℝ))) -
              (((ArithmeticFunction.moebius x.den : ℝ) / x.den.totient : ℝ) : ℂ) *
                (windowWidth Y x.den : ℂ)‖ ^ 2) /
          ((x.den : ℝ) ^ 2 * H Y) ≤
            K * (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-B - 1) := by
  obtain ⟨K, hK, hY⟩ := hjoint B hB
  refine ⟨K, hK, hY.mono ?_⟩
  intro Y hEY x hxN hH hunit
  let : NeZero x.den := ⟨x.den_ne_zero⟩
  have hdR : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ primeWindowEnergy Y x.den := prime_additive_window_energy_le Y x hunit
    _ ≤ K * (x.den : ℝ) ^ 2 * H Y * (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-B - 1) :=
      hEY x.den x.den_pos hxN
    _ = _ := by ring
end Goldbach03
end
section
noncomputable section
open Finset
namespace GoldbachWindowFourier
def windowEndpoints (s : Finset ℤ) (W : ℕ) : Finset ℤ :=
  (s ×ˢ range W).image (fun p => p.1 + (p.2 : ℤ))
def window (s : Finset ℤ) (W : ℕ) (c : ℤ → ℂ) (t : ℤ) : ℂ :=
  ∑ n ∈ s, if t - (W : ℤ) < n ∧ n ≤ t then c n else 0
theorem window_eq_rectangle (s : Finset ℤ) (W : ℕ) (c : ℤ → ℂ) (t : ℤ) :
    window s W c t =
      ∑ n ∈ s, ∑ j ∈ range W, if n + (j : ℤ) = t then c n else 0 := by
  unfold window
  apply Finset.sum_congr rfl
  intro n _
  symm
  by_cases hn : t - (W : ℤ) < n ∧ n ≤ t
  · have hmem : (t - n).toNat ∈ range W := by
      rw [mem_range]
      omega
    rw [Finset.sum_eq_single (t - n).toNat]
    · simp [hn]
    · intro j hj hne
      have hneq : n + (j : ℤ) ≠ t := by omega
      simp only [hneq, ite_false]
    · exact fun hnot => (hnot hmem).elim
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro j hj
    have hneq : n + (j : ℤ) ≠ t := by
      have hj' := mem_range.mp hj
      omega
    exact ite_eq_right hneq
theorem window_eq_sum_filter (s : Finset ℤ) (W : ℕ) (c : ℤ → ℂ) (t : ℤ) :
    window s W c t = ∑ n ∈ s.filter (fun n => t - (W : ℤ) < n ∧ n ≤ t), c n := by
  simp only [window, Finset.sum_filter]
theorem window_eq_sum_Ioc (s : Finset ℤ) (W : ℕ) (c : ℤ → ℂ) (t : ℤ)
    (hc : ∀ n ∉ s, c n = 0) :
    window s W c t = ∑ n ∈ Finset.Ioc (t - (W : ℤ)) t, c n := by
  rw [window_eq_sum_filter]
  apply Finset.sum_subset
  · intro n hn
    exact Finset.mem_Ioc.mpr (Finset.mem_filter.mp hn).2
  · intro n hn hnot
    apply hc n
    intro hs
    exact hnot (Finset.mem_filter.mpr ⟨hs, Finset.mem_Ioc.mp hn⟩)
theorem window_zero_of_not_mem_endpoints (s : Finset ℤ) (W : ℕ) (c : ℤ → ℂ)
    (t : ℤ) (ht : t ∉ windowEndpoints s W) : window s W c t = 0 := by
  rw [window_eq_rectangle]
  apply Finset.sum_eq_zero
  intro n hn
  apply Finset.sum_eq_zero
  intro j hj
  have hneq : n + (j : ℤ) ≠ t := by
    intro h
    exact ht (Finset.mem_image.mpr ⟨(n, j), Finset.mem_product.mpr ⟨hn, hj⟩, h⟩)
  exact ite_eq_right hneq
theorem windowEndpoints_subset_Icc (s : Finset ℤ) (W : ℕ) (A B : ℤ)
    (hs : s ⊆ Finset.Icc A B) :
    windowEndpoints s W ⊆ Finset.Icc A (B + (W : ℤ) - 1) := by
  intro t ht
  obtain ⟨⟨n, j⟩, hnj, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hn, hj⟩ := Finset.mem_product.mp hnj
  obtain ⟨hAn, hnB⟩ := Finset.mem_Icc.mp (hs hn)
  have hjW := Finset.mem_range.mp hj
  apply Finset.mem_Icc.mpr
  omega
end GoldbachWindowFourier
end
end
section
namespace Goldbach03
open scoped BigOperators
noncomputable def dirichletWindow (W : ℕ) (β : ℝ) : ℂ :=
  ∑ j ∈ Finset.range W, Complex.exp (Complex.I * (2 * Real.pi * β : ℝ)) ^ j
theorem dirichletWindow_exp (W : ℕ) (β : ℝ) :
    dirichletWindow W β =
      ∑ j ∈ Finset.range W, Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) * β : ℝ)) := by
  apply Finset.sum_congr rfl
  intro j _hj
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
theorem dirichletWindow_zero (W : ℕ) : dirichletWindow W 0 = W := by
  simp [dirichletWindow]
theorem dirichletWindow_norm_mul (W : ℕ) (β : ℝ) :
    ‖dirichletWindow W β‖ * (2 * |Real.sin (Real.pi * β)|) =
      2 * |Real.sin (Real.pi * (W : ℝ) * β)| := by
  let z : ℂ := Complex.exp (Complex.I * (2 * Real.pi * β : ℝ))
  have hpow : z ^ W = Complex.exp (Complex.I * (2 * Real.pi * (W : ℝ) * β : ℝ)) := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsmall : ‖z - 1‖ = 2 * |Real.sin (Real.pi * β)| := by
    dsimp [z]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one]
    have he : (2 * Real.pi * β) / 2 = Real.pi * β := by ring
    simp [he, Real.norm_eq_abs]
  have hlarge : ‖z ^ W - 1‖ = 2 * |Real.sin (Real.pi * (W : ℝ) * β)| := by
    rw [hpow, Complex.norm_exp_I_mul_ofReal_sub_one]
    have he : (2 * Real.pi * (W : ℝ) * β) / 2 = Real.pi * (W : ℝ) * β := by ring
    simp [he, Real.norm_eq_abs]
  have h := congrArg (fun w : ℂ => ‖w‖) (geom_sum_mul z W)
  rw [norm_mul, hsmall, hlarge] at h
  exact h
theorem dirichletWindow_lower (W : ℕ) (hW : 0 < W) (β : ℝ)
    (hβ : |β| ≤ 1 / (2 * (W : ℝ))) :
    2 * (W : ℝ) / Real.pi ≤ ‖dirichletWindow W β‖ := by
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  by_cases hz : β = 0
  · subst β
    rw [dirichletWindow_zero, Complex.norm_natCast]
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [Real.two_le_pi]
  have habs : 0 < |β| := abs_pos.mpr hz
  have hprod : |β| * (2 * (W : ℝ)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hβ
  have harg : |Real.pi * (W : ℝ) * β| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hWR]
    nlinarith [Real.pi_pos]
  have hj : 2 * (W : ℝ) * |β| ≤ |Real.sin (Real.pi * (W : ℝ) * β)| := by
    calc
      2 * (W : ℝ) * |β| = 2 / Real.pi * |Real.pi * (W : ℝ) * β| := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hWR]
        field_simp
      _ ≤ |Real.sin (Real.pi * (W : ℝ) * β)| := Real.mul_abs_le_abs_sin harg
  have hu : |Real.sin (Real.pi * β)| ≤ Real.pi * |β| := by
    simpa [abs_mul, abs_of_pos Real.pi_pos] using
      (Real.abs_sin_le_abs (x := Real.pi * β))
  have he := dirichletWindow_norm_mul W β
  have hm : ‖dirichletWindow W β‖ * (2 * |Real.sin (Real.pi * β)|) ≤
      ‖dirichletWindow W β‖ * (2 * (Real.pi * |β|)) :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  rw [he] at hm
  apply (div_le_iff₀ Real.pi_pos).mpr
  apply (mul_le_mul_iff_left₀ (show 0 < 2 * |β| by positivity)).mp
  nlinarith
theorem dirichletWindow_lower_sq (W : ℕ) (hW : 0 < W) (β : ℝ)
    (hβ : |β| ≤ 1 / (2 * (W : ℝ))) :
    4 * (W : ℝ) ^ 2 / Real.pi ^ 2 ≤ ‖dirichletWindow W β‖ ^ 2 := by
  have h := dirichletWindow_lower W hW β hβ
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (W : ℝ) / Real.pi) h 2
  convert hh using 1; ring
end Goldbach03
end
section
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate
namespace GoldbachWindowFourier
def monomial (n : ℤ) (x : ℝ) : ℂ := fourier (T := 1) n (x : AddCircle (1 : ℝ))
theorem monomial_continuous (n : ℤ) : Continuous (monomial n) :=
  (fourier n).continuous.comp (AddCircle.continuous_mk' 1)
theorem monomial_eq_exp (n : ℤ) (x : ℝ) :
    monomial n x = Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
  simp only [monomial, fourier_coe_apply, Complex.ofReal_one, div_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  congr 1
  ring
theorem monomial_add (m n : ℤ) (x : ℝ) :
    monomial (m + n) x = monomial m x * monomial n x :=
  fourier_add
theorem monomial_add_arg (n : ℤ) (x y : ℝ) :
    monomial n (x + y) = monomial n x * monomial n y := by
  simp only [monomial_eq_exp, Complex.ofReal_add, Complex.ofReal_mul]
  rw [← Complex.exp_add]
  congr 1
  ring
theorem integral_monomial_mul_conj (m n : ℤ) (a : ℝ) :
    (∫ x in a..a + 1, monomial m x * conj (monomial n x)) =
      if m = n then 1 else 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have h := congrFun (fourierCoeff_fourier (T := 1) m) n
  rw [fourierCoeff_eq_intervalIntegral _ _ a] at h
  simpa [monomial, fourier_neg, Pi.single_apply, mul_comm, eq_comm] using h
def polynomial (s : Finset ℤ) (f : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ s, f n * monomial n x
theorem polynomial_continuous (s : Finset ℤ) (f : ℤ → ℂ) :
    Continuous (polynomial s f) := by
  unfold polynomial
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (monomial_continuous n)
theorem integral_polynomial_mul_conj (s : Finset ℤ) (f : ℤ → ℂ) (a : ℝ) :
    (∫ x in a..a + 1, polynomial s f x * conj (polynomial s f x)) =
      ∑ n ∈ s, f n * conj (f n) := by
  classical
  have hcross : ∀ m n : ℤ,
      (∫ x in a..a + 1,
        (f m * monomial m x) * conj (f n * monomial n x)) =
      if m = n then f m * conj (f m) else 0 := by
    intro m n
    have hfun : (fun x => (f m * monomial m x) * conj (f n * monomial n x)) =
        (fun x => (f m * conj (f n)) * (monomial m x * conj (monomial n x))) := by
      funext x
      simp only [map_mul]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_monomial_mul_conj]
    split_ifs with h
    · simp [h]
    · simp
  have hcont : ∀ m n : ℤ,
      Continuous (fun x => (f m * monomial m x) * conj (f n * monomial n x)) := by
    intro m n
    exact (continuous_const.mul (monomial_continuous m)).mul
      (continuous_const.mul (monomial_continuous n)).star
  simp only [polynomial, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun m _ =>
    (continuous_finsetSum _ fun n _ => hcont n m).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hcont n m).intervalIntegrable _ _)]
  simp_rw [hcross]
  simp [hm]
theorem integral_norm_polynomial_sq (s : Finset ℤ) (f : ℤ → ℂ) (a : ℝ) :
    (∫ x in a..a + 1, ‖polynomial s f x‖ ^ 2) = ∑ n ∈ s, ‖f n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  push_cast
  simpa only [← Complex.mul_conj'] using integral_polynomial_mul_conj s f a
theorem polynomial_pushforward {ι : Type*} [DecidableEq ι] (u : Finset ι)
    (frequency : ι → ℤ) (c : ι → ℂ) (x : ℝ) :
    polynomial (u.image frequency)
        (fun k => ∑ i ∈ u, if frequency i = k then c i else 0) x =
      ∑ i ∈ u, c i * monomial (frequency i) x := by
  classical
  unfold polynomial
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hmem : frequency i ∈ u.image frequency := Finset.mem_image.mpr ⟨i, hi, rfl⟩
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, hmem, ite_true]
theorem polynomial_window (s : Finset ℤ) (W : ℕ) (f : ℤ → ℂ) (α β : ℝ) :
    polynomial (windowEndpoints s W) (window s W (fun n => f n * monomial n α)) β =
      polynomial s f (α + β) * (∑ j ∈ range W, monomial (j : ℤ) β) := by
  classical
  calc
    polynomial (windowEndpoints s W) (window s W (fun n => f n * monomial n α)) β =
        polynomial ((s ×ˢ range W).image (fun p => p.1 + (p.2 : ℤ)))
          (fun t => ∑ p ∈ s ×ˢ range W,
            if p.1 + (p.2 : ℤ) = t then f p.1 * monomial p.1 α else 0) β := by
      congr 1
      funext t
      rw [window_eq_rectangle, Finset.sum_product]
    _ = ∑ p ∈ s ×ˢ range W,
        (f p.1 * monomial p.1 α) * monomial (p.1 + (p.2 : ℤ)) β :=
      polynomial_pushforward _ _ _ _
    _ = polynomial s f (α + β) * (∑ j ∈ range W, monomial (j : ℤ) β) := by
      rw [Finset.sum_product]
      unfold polynomial
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [monomial_add, monomial_add_arg]
      ring
theorem window_parseval (s : Finset ℤ) (W : ℕ) (f : ℤ → ℂ) (α : ℝ) :
    (∑ t ∈ windowEndpoints s W, ‖window s W (fun n => f n * monomial n α) t‖ ^ 2) =
      ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ‖polynomial s f (α + β)‖ ^ 2 * ‖∑ j ∈ range W, monomial (j : ℤ) β‖ ^ 2 := by
  have h := (integral_norm_polynomial_sq (windowEndpoints s W)
    (window s W (fun n => f n * monomial n α)) (-1 / 2)).symm
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro β _
  dsimp only
  rw [polynomial_window, norm_mul, mul_pow]
theorem window_energy_eq_Icc (s : Finset ℤ) (W : ℕ) (c : ℤ → ℂ) (A B : ℤ)
    (hs : s ⊆ Finset.Icc A B) :
    (∑ t ∈ windowEndpoints s W, ‖window s W c t‖ ^ 2) =
      ∑ t ∈ Finset.Icc A (B + (W : ℤ) - 1), ‖window s W c t‖ ^ 2 := by
  apply Finset.sum_subset (windowEndpoints_subset_Icc s W A B hs)
  intro t _ ht
  rw [window_zero_of_not_mem_endpoints s W c t ht]
  simp
theorem local_energy_mul_le (s : Finset ℤ) (W : ℕ) (f : ℤ → ℂ)
    (α a b κ : ℝ) (ha : -1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (hkernel : ∀ β ∈ Set.Icc a b,
      κ ≤ ‖∑ j ∈ range W, monomial (j : ℤ) β‖ ^ 2) :
    (∫ β in a..b, ‖polynomial s f (α + β)‖ ^ 2) * κ ≤
      ∑ t ∈ windowEndpoints s W, ‖window s W (fun n => f n * monomial n α) t‖ ^ 2 := by
  have hp : Continuous (fun β => ‖polynomial s f (α + β)‖ ^ 2) :=
    ((polynomial_continuous s f).comp (continuous_const.add continuous_id)).norm.pow 2
  have hk : Continuous (fun β => ‖∑ j ∈ range W, monomial (j : ℤ) β‖ ^ 2) :=
    (continuous_finsetSum (range W) fun j _ => monomial_continuous (j : ℤ)).norm.pow 2
  rw [window_parseval]
  calc
    (∫ β in a..b, ‖polynomial s f (α + β)‖ ^ 2) * κ =
        ∫ β in a..b, ‖polynomial s f (α + β)‖ ^ 2 * κ :=
      (intervalIntegral.integral_mul_const κ _).symm
    _ ≤ ∫ β in a..b,
        ‖polynomial s f (α + β)‖ ^ 2 * ‖∑ j ∈ range W, monomial (j : ℤ) β‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on hab
        ((hp.mul continuous_const).intervalIntegrable _ _) ((hp.mul hk).intervalIntegrable _ _)
      intro β hβ
      exact mul_le_mul_of_nonneg_left (hkernel β hβ) (sq_nonneg _)
    _ ≤ ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ‖polynomial s f (α + β)‖ ^ 2 * ‖∑ j ∈ range W, monomial (j : ℤ) β‖ ^ 2 := by
      apply intervalIntegral.integral_mono_interval ha hab hb
      · exact Filter.Eventually.of_forall (fun β => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      · exact (hp.mul hk).intervalIntegrable _ _
theorem local_energy_le (s : Finset ℤ) (W : ℕ) (f : ℤ → ℂ)
    (α a b κ : ℝ) (ha : -1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) (hκ : 0 < κ)
    (hkernel : ∀ β ∈ Set.Icc a b,
      κ ≤ ‖∑ j ∈ range W, monomial (j : ℤ) β‖ ^ 2) :
    (∫ β in a..b, ‖polynomial s f (α + β)‖ ^ 2) ≤
      (∑ t ∈ windowEndpoints s W, ‖window s W (fun n => f n * monomial n α) t‖ ^ 2) / κ :=
  (le_div_iff₀ hκ).mpr (local_energy_mul_le s W f α a b κ ha hab hb hkernel)
theorem integral_polynomial_translate (s : Finset ℤ) (f : ℤ → ℂ) (α a b : ℝ) :
    (∫ β in a..b, ‖polynomial s f (α + β)‖ ^ 2) =
      ∫ x in (α + a)..(α + b), ‖polynomial s f x‖ ^ 2 :=
  intervalIntegral.integral_comp_add_left (a := a) (b := b)
    (fun x => ‖polynomial s f x‖ ^ 2) α
def zeroExtend (N : ℕ) (f : ℕ → ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n ∧ n ≤ (N : ℤ) then f n.toNat else 0
theorem polynomial_zeroExtend (N : ℕ) (f : ℕ → ℂ) (x : ℝ) :
    polynomial (Finset.Icc (0 : ℤ) N) (zeroExtend N f) x =
      ∑ n ∈ range (N + 1), f n * monomial (n : ℤ) x := by
  unfold polynomial
  rw [Int.Icc_eq_finset_map]
  simp only [sub_zero, ← Int.natCast_one, ← Int.natCast_add, Int.toNat_natCast,
    Finset.sum_map, Function.Embedding.trans_apply, Nat.castEmbedding_apply,
    addLeftEmbedding_apply, zero_add]
  apply Finset.sum_congr rfl
  intro n hn
  have hnN : (n : ℤ) ≤ N := by
    have h := Finset.mem_range.mp hn
    omega
  simp [zeroExtend, hnN]
theorem polynomial_zeroExtend_exp (N : ℕ) (f : ℕ → ℂ) (x : ℝ) :
    polynomial (Finset.Icc (0 : ℤ) N) (zeroExtend N f) x =
      ∑ n ∈ range (N + 1),
        f n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
  rw [polynomial_zeroExtend]
  apply Finset.sum_congr rfl
  intro n _
  rw [monomial_eq_exp, Int.cast_natCast]
theorem polynomial_zeroExtend_series (N : ℕ) (v : ℕ → ℝ) (x : ℝ) :
    polynomial (Finset.Icc (0 : ℤ) N) (zeroExtend N (fun n => (v n : ℂ))) x =
      Role03HarmanAdapter.series N v x := by
  rw [polynomial_zeroExtend_exp]
  rfl
theorem kernel_eq_dirichletWindow (W : ℕ) (β : ℝ) :
    (∑ j ∈ range W, monomial (j : ℤ) β) = Goldbach03.dirichletWindow W β := by
  rw [Goldbach03.dirichletWindow_exp]
  apply Finset.sum_congr rfl
  intro j _
  rw [monomial_eq_exp, Int.cast_natCast]
  congr 1
  exact mul_comm _ _
theorem local_arc_energy_le (s : Finset ℤ) (W : ℕ) (f : ℤ → ℂ) (α a b : ℝ)
    (hW : 0 < W) (ha : -(1 / (2 * (W : ℝ))) ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1 / (2 * (W : ℝ))) :
    (∫ β in a..b, ‖polynomial s f (α + β)‖ ^ 2) ≤
      Real.pi ^ 2 / (4 * (W : ℝ) ^ 2) *
        (∑ t ∈ windowEndpoints s W, ‖window s W (fun n => f n * monomial n α) t‖ ^ 2) := by
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hr : 1 / (2 * (W : ℝ)) ≤ (1 / 2 : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith
  have ha' : (-1 / 2 : ℝ) ≤ a := by linarith
  have hb' : b ≤ (1 / 2 : ℝ) := hb.trans hr
  have hk : ∀ β ∈ Set.Icc a b,
      4 * (W : ℝ) ^ 2 / Real.pi ^ 2 ≤ ‖∑ j ∈ range W, monomial (j : ℤ) β‖ ^ 2 := by
    intro β hβ
    rw [kernel_eq_dirichletWindow]
    apply Goldbach03.dirichletWindow_lower_sq W hW β
    exact abs_le.mpr ⟨ha.trans hβ.1, hβ.2.trans hb⟩
  have h := local_energy_le s W f α a b (4 * (W : ℝ) ^ 2 / Real.pi ^ 2)
    ha' hab hb' (by positivity) hk
  convert h using 1
  rw [div_div_eq_mul_div]
  ring
theorem rational_arc_energy_le (s : Finset ℤ) (W q D : ℕ) (f : ℤ → ℂ) (α H : ℝ)
    (hW : 0 < W) (hq : 0 < q) (hD : 0 < D) (hH : 0 < H)
    (hcover : 2 * W ≤ q * D) (hscale : (q : ℝ) ^ 2 * H ≤ 9 * (W : ℝ) ^ 2) :
    (∫ β in (-1 / ((q : ℝ) * (D : ℝ)))..(1 / ((q : ℝ) * (D : ℝ))),
      ‖polynomial s f (α + β)‖ ^ 2) ≤
      (9 * Real.pi ^ 2 / (4 * (q : ℝ) ^ 2 * H)) *
        (∑ t ∈ windowEndpoints s W, ‖window s W (fun n => f n * monomial n α) t‖ ^ 2) := by
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hcoverR : 2 * (W : ℝ) ≤ (q : ℝ) * (D : ℝ) := by exact_mod_cast hcover
  have hr : 1 / ((q : ℝ) * (D : ℝ)) ≤ 1 / (2 * (W : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hcoverR
  have hcoef : Real.pi ^ 2 / (4 * (W : ℝ) ^ 2) ≤
      9 * Real.pi ^ 2 / (4 * (q : ℝ) ^ 2 * H) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 4 * Real.pi ^ 2 by positivity)
    nlinarith
  have ha : -(1 / (2 * (W : ℝ))) ≤ -1 / ((q : ℝ) * (D : ℝ)) := by
    simpa only [neg_div] using neg_le_neg hr
  have hab : -1 / ((q : ℝ) * (D : ℝ)) ≤ 1 / ((q : ℝ) * (D : ℝ)) := by
    rw [neg_div]
    have hn : 0 ≤ 1 / ((q : ℝ) * (D : ℝ)) := by positivity
    linarith
  apply (local_arc_energy_le s W f α _ _ hW ha hab hr).trans
  apply mul_le_mul_of_nonneg_right hcoef
  exact Finset.sum_nonneg (fun t _ => sq_nonneg _)
theorem intWindow_eq_Ioc (t : ℤ) (W : ℕ) :
    GoldbachGRHSmall.intWindow t W = Finset.Ioc (t - (W : ℤ)) t := by
  ext n
  simp only [GoldbachGRHSmall.intWindow, Finset.mem_Icc, Finset.mem_Ioc]
  omega
end GoldbachWindowFourier
end
end
section
noncomputable section
open Finset MeasureTheory
open GoldbachWindowFourier
open GoldbachReferenceWindows
open B13NondividingResidueReductionProof.DyadicMixedB4Geometric (phase)

/- Compare the prime weights with the reference Fourier polynomial. -/
namespace GoldbachActualErrorFourier
def errorCoefficient (Y : ℕ) (B : ℝ) (n : ℕ) : ℂ :=
  (GoldbachGRHSmall.primeWeight Y n : ℂ) -
    if n ∈ GoldbachGRHSmall.primeBand Y then
      ramanujanCoefficient (GoldbachGRHSmall.Q Y B) (n : ℤ) else 0
theorem errorCoefficient_eq_zero_of_not_mem_band (Y : ℕ) (B : ℝ) (n : ℕ)
    (hn : n ∉ GoldbachGRHSmall.primeBand Y) : errorCoefficient Y B n = 0 := by
  have hp : ¬ (Y < n ∧ n ≤ 2 * Y ∧ n.Prime) := by
    intro h
    exact hn (Finset.mem_Ioc.mpr ⟨h.1, h.2.1⟩)
  simp only [errorCoefficient, ite_eq_right hn, sub_zero,
    GoldbachGRHSmall.primeWeight, ite_eq_right hp, Complex.ofReal_zero]
theorem errorCoefficient_eq_banded (Y : ℕ) (B : ℝ) (n : ℕ) :
    errorCoefficient Y B n = (GoldbachGRHSmall.primeWeight Y n : ℂ) -
      bandedRamanujanCoefficient Y (GoldbachGRHSmall.Q Y B) (n : ℤ) := by
  simp only [errorCoefficient, bandedRamanujanCoefficient,
    GoldbachGRHSmall.primeBand, Finset.mem_Ioc, Nat.cast_lt, Nat.cast_le]
theorem zeroExtend_errorCoefficient_eq (Y : ℕ) (B : ℝ) (n : ℤ) :
    zeroExtend (2 * Y) (errorCoefficient Y B) n =
      zeroExtend (2 * Y) (fun k => (GoldbachGRHSmall.primeWeight Y k : ℂ)) n -
        bandedRamanujanCoefficient Y (GoldbachGRHSmall.Q Y B) n := by
  unfold zeroExtend
  by_cases hN : 0 ≤ n ∧ n ≤ ((2 * Y : ℕ) : ℤ)
  · rw [ite_eq_left hN, ite_eq_left hN, errorCoefficient_eq_banded]
    rw [Int.toNat_of_nonneg hN.1]
  · have hband : ¬ ((Y : ℤ) < n ∧ n ≤ ((2 * Y : ℕ) : ℤ)) := by omega
    rw [ite_eq_right hN, ite_eq_right hN, bandedRamanujanCoefficient,
      ite_eq_right hband, sub_zero]
theorem monomial_eq_phase (n : ℤ) (x : ℝ) :
    monomial n x = phase ((n : ℝ) * x) := by
  rw [monomial_eq_exp]
  unfold phase
  congr 1
  push_cast
  ring
theorem monomial_nat_eq_original_wave (n : ℕ) (x : ℝ) :
    monomial (n : ℤ) x = GoldbachBeaumontSampling.wave n x := by
  rw [monomial_eq_exp, GoldbachBeaumontSampling.wave_eq, Int.cast_natCast]
  congr 1
  push_cast
  ring
theorem error_polynomial_eq_original (Y : ℕ) (B x : ℝ) :
    polynomial (Finset.Icc (0 : ℤ) (2 * Y : ℕ)) (zeroExtend (2 * Y) (errorCoefficient Y B)) x =
      Role03HarmanAdapter.series (2 * Y) (GoldbachGRHSmall.primeWeight Y) x -
        GoldbachReferenceInput.reference Y (GoldbachGRHSmall.Q Y B) x := by
  classical
  have hfilter : (range (2 * Y + 1)).filter (fun n => n ∈ GoldbachGRHSmall.primeBand Y) =
      GoldbachGRHSmall.primeBand Y := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, GoldbachGRHSmall.primeBand, Finset.mem_Ioc]
    omega
  rw [polynomial_zeroExtend]
  simp only [errorCoefficient, sub_mul, Finset.sum_sub_distrib]
  apply congrArg₂ (fun a b : ℂ => a - b)
  · simpa only [polynomial_zeroExtend] using
      polynomial_zeroExtend_series (2 * Y) (GoldbachGRHSmall.primeWeight Y) x
  · simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter, hfilter, reference_eq_sum_ramanujanCoefficient]
    apply Finset.sum_congr rfl
    intro n _
    rw [monomial_nat_eq_original_wave]
theorem error_zeroExtend_eq_zero_of_not_mem_band (Y : ℕ) (B : ℝ) (n : ℤ)
    (hn : n ∉ Finset.Ioc (Y : ℤ) (2 * Y : ℕ)) :
    zeroExtend (2 * Y) (errorCoefficient Y B) n = 0 := by
  unfold zeroExtend
  by_cases hN : 0 ≤ n ∧ n ≤ ((2 * Y : ℕ) : ℤ)
  · rw [ite_eq_left hN]
    apply errorCoefficient_eq_zero_of_not_mem_band
    intro hm
    have hm' : Y < n.toNat ∧ n.toNat ≤ 2 * Y := Finset.mem_Ioc.mp hm
    apply hn
    apply Finset.mem_Ioc.mpr
    omega
  · exact ite_eq_right hN
theorem error_band_polynomial_eq_original (Y : ℕ) (B x : ℝ) :
    polynomial (Finset.Ioc (Y : ℤ) (2 * Y : ℕ))
        (zeroExtend (2 * Y) (errorCoefficient Y B)) x =
      Role03HarmanAdapter.series (2 * Y) (GoldbachGRHSmall.primeWeight Y) x -
        GoldbachReferenceInput.reference Y (GoldbachGRHSmall.Q Y B) x := by
  rw [← error_polynomial_eq_original]
  unfold polynomial
  apply Finset.sum_subset
  · intro n hn
    obtain ⟨hYn, hnY⟩ := Finset.mem_Ioc.mp hn
    apply Finset.mem_Icc.mpr
    omega
  · intro n _ hn
    rw [error_zeroExtend_eq_zero_of_not_mem_band Y B n hn]
    exact zero_mul _
theorem error_window_eq_intWindow (Y W : ℕ) (B α : ℝ) (t : ℤ) :
    window (Finset.Ioc (Y : ℤ) (2 * Y : ℕ)) W
        (fun n => zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n α) t =
      ∑ n ∈ GoldbachGRHSmall.intWindow t W,
        zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n α := by
  rw [intWindow_eq_Ioc]
  apply window_eq_sum_Ioc
  intro n hn
  rw [error_zeroExtend_eq_zero_of_not_mem_band Y B n hn]
  exact zero_mul _
theorem error_window_energy_eq_band (Y W : ℕ) (B α : ℝ) :
    (∑ t ∈ windowEndpoints (Finset.Ioc (Y : ℤ) (2 * Y : ℕ)) W,
      ‖window (Finset.Ioc (Y : ℤ) (2 * Y : ℕ)) W
        (fun n => zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n α) t‖ ^ 2) =
      ∑ t ∈ Finset.Icc ((Y : ℤ) + 1) (((2 * Y : ℕ) : ℤ) + (W : ℤ) - 1),
        ‖∑ n ∈ GoldbachGRHSmall.intWindow t W,
          zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n α‖ ^ 2 := by
  have hs : Finset.Ioc (Y : ℤ) (2 * Y : ℕ) ⊆
      Finset.Icc ((Y : ℤ) + 1) (2 * Y : ℕ) := by
    intro n hn
    obtain ⟨hYn, hnY⟩ := Finset.mem_Ioc.mp hn
    apply Finset.mem_Icc.mpr
    omega
  rw [window_energy_eq_Icc _ _ _ _ _ hs]
  apply Finset.sum_congr rfl
  intro t _
  rw [error_window_eq_intWindow]
end GoldbachActualErrorFourier
end
end
section
namespace Goldbach03
open Finset GoldbachWindowFourier
open scoped BigOperators
theorem norm_window_le (s : Finset ℤ) (W : ℕ) (c : ℤ → ℂ) (t : ℤ)
    (C : ℝ) (hC : 0 ≤ C) (hc : ∀ n ∈ s, ‖c n‖ ≤ C) :
    ‖window s W c t‖ ≤ (W : ℝ) * C := by
  classical
  rw [window_eq_sum_filter]
  have hs : s.filter (fun n => t - (W : ℤ) < n ∧ n ≤ t) ⊆ Ioc (t - (W : ℤ)) t := by
    intro n hn
    exact mem_Ioc.mpr (mem_filter.mp hn).2
  have hcard : (s.filter (fun n => t - (W : ℤ) < n ∧ n ≤ t)).card ≤ W := by
    have hh := card_le_card hs
    simpa only [Int.card_Ioc, sub_sub_cancel, Int.toNat_natCast] using hh
  calc
    _ ≤ ∑ n ∈ s.filter (fun n => t - (W : ℤ) < n ∧ n ≤ t), ‖c n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ s.filter (fun n => t - (W : ℤ) < n ∧ n ≤ t), C :=
      sum_le_sum (fun n hn => hc n (mem_filter.mp hn).1)
    _ = ((s.filter (fun n => t - (W : ℤ) < n ∧ n ≤ t)).card : ℝ) * C := by simp
    _ ≤ (W : ℝ) * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC
theorem band_edge_card_le (Y W : ℕ) :
    ((Icc ((Y : ℤ) + 1) (2 * (Y : ℤ) + W - 1)) \
      Icc ((Y : ℤ) + W) (2 * (Y : ℤ))).card ≤ 2 * W := by
  have hsub : (Icc ((Y : ℤ) + 1) (2 * (Y : ℤ) + W - 1)) \
      Icc ((Y : ℤ) + W) (2 * (Y : ℤ)) ⊆
      Icc ((Y : ℤ) + 1) ((Y : ℤ) + W - 1) ∪
      Icc (2 * (Y : ℤ) + 1) (2 * (Y : ℤ) + W - 1) := by
    intro t ht
    simp only [mem_sdiff, mem_Icc, mem_union] at ht ⊢
    omega
  have hl : (Icc ((Y : ℤ) + 1) ((Y : ℤ) + W - 1)).card ≤ W := by
    rw [Int.card_Icc]
    omega
  have hr : (Icc (2 * (Y : ℤ) + 1) (2 * (Y : ℤ) + W - 1)).card ≤ W := by
    rw [Int.card_Icc]
    omega
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
theorem band_edge_energy_le (Y W : ℕ) (s : Finset ℤ) (c : ℤ → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hc : ∀ n ∈ s, ‖c n‖ ≤ C) :
    (∑ t ∈ (Icc ((Y : ℤ) + 1) (2 * (Y : ℤ) + W - 1)) \
      Icc ((Y : ℤ) + W) (2 * (Y : ℤ)), ‖window s W c t‖ ^ 2) ≤
      2 * (W : ℝ) ^ 3 * C ^ 2 := by
  have hnorm : ∀ t : ℤ, ‖window s W c t‖ ^ 2 ≤ ((W : ℝ) * C) ^ 2 := by
    intro t
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_window_le s W c t C hC hc) 2
  calc
    _ ≤ ∑ _t ∈ (Icc ((Y : ℤ) + 1) (2 * (Y : ℤ) + W - 1)) \
        Icc ((Y : ℤ) + W) (2 * (Y : ℤ)), ((W : ℝ) * C) ^ 2 :=
      sum_le_sum (fun t _ht => hnorm t)
    _ = (((Icc ((Y : ℤ) + 1) (2 * (Y : ℤ) + W - 1)) \
        Icc ((Y : ℤ) + W) (2 * (Y : ℤ))).card : ℝ) * ((W : ℝ) * C) ^ 2 := by simp
    _ ≤ (2 * (W : ℝ)) * ((W : ℝ) * C) ^ 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast band_edge_card_le Y W) (sq_nonneg _)
    _ = 2 * (W : ℝ) ^ 3 * C ^ 2 := by ring
theorem normalized_band_edge_energy_le (Y W q : ℕ) (s : Finset ℤ) (c : ℤ → ℂ)
    (C H : ℝ) (hC : 0 ≤ C) (hH : 0 < H) (hq : 0 < q)
    (hc : ∀ n ∈ s, ‖c n‖ ≤ C)
    (hwidth : (W : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 * H) (hWH : (W : ℝ) ≤ H) :
    (∑ t ∈ (Icc ((Y : ℤ) + 1) (2 * (Y : ℤ) + W - 1)) \
      Icc ((Y : ℤ) + W) (2 * (Y : ℤ)), ‖window s W c t‖ ^ 2) /
        ((q : ℝ) ^ 2 * H) ≤ 2 * H * C ^ 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ 2 * (W : ℝ) ^ 3 * C ^ 2 := band_edge_energy_le Y W s c C hC hc
    _ = (2 * (W : ℝ) * C ^ 2) * (W : ℝ) ^ 2 := by ring
    _ ≤ (2 * (W : ℝ) * C ^ 2) * ((q : ℝ) ^ 2 * H) :=
      mul_le_mul_of_nonneg_left hwidth (by positivity)
    _ ≤ (2 * H * C ^ 2) * ((q : ℝ) ^ 2 * H) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg C)
end Goldbach03
end
section
namespace Goldbach03
theorem totient_square_bounds (n : ℕ) :
    (Odd n → n ≤ n.totient ^ 2) ∧ n ≤ 2 * n.totient ^ 2 := by
  apply Nat.recOnPrimeCoprime
    (motive := fun n => (Odd n → n ≤ n.totient ^ 2) ∧ n ≤ 2 * n.totient ^ 2)
    ?_ ?_ ?_ n
  · simp
  · intro p k hp
    cases k with
    | zero => simp
    | succ k =>
      have hp1 : 1 ≤ p := hp.one_le
      have hd : p - 1 + 1 = p := Nat.sub_add_cancel hp1
      have ha : 1 ≤ p ^ k := one_le_pow₀ hp1
      have haa : p ^ k ≤ (p ^ k) ^ 2 := by nlinarith
      have htwo : p ≤ 2 * (p - 1) ^ 2 := by nlinarith [hp.two_le]
      constructor
      · intro hodd
        have hp3 : 3 ≤ p := hp.odd_iff.mp ((Nat.odd_pow_iff (by omega)).mp hodd)
        have hone : p ≤ (p - 1) ^ 2 := by nlinarith
        rw [Nat.totient_prime_pow_succ hp, pow_succ]
        calc
          p ^ k * p ≤ p ^ k * (p - 1) ^ 2 := Nat.mul_le_mul_left _ hone
          _ ≤ (p ^ k) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul_right _ haa
          _ = (p ^ k * (p - 1)) ^ 2 := by ring
      · rw [Nat.totient_prime_pow_succ hp, pow_succ]
        calc
          p ^ k * p ≤ p ^ k * (2 * (p - 1) ^ 2) := Nat.mul_le_mul_left _ htwo
          _ ≤ (p ^ k) ^ 2 * (2 * (p - 1) ^ 2) := Nat.mul_le_mul_right _ haa
          _ = 2 * (p ^ k * (p - 1)) ^ 2 := by ring
  · intro a b _ha _hb hab ia ib
    rw [Nat.totient_mul hab]
    constructor
    · intro hodd
      obtain ⟨hao, hbo⟩ := Nat.odd_mul.mp hodd
      calc
        a * b ≤ a.totient ^ 2 * b.totient ^ 2 := Nat.mul_le_mul (ia.1 hao) (ib.1 hbo)
        _ = (a.totient * b.totient) ^ 2 := by ring
    · have hor : Odd a ∨ Odd b := by
        by_cases ha : Odd a
        · exact Or.inl ha
        · right
          by_contra hb
          have ha2 : 2 ∣ a := (Nat.not_odd_iff_even.mp ha).two_dvd
          have hb2 : 2 ∣ b := (Nat.not_odd_iff_even.mp hb).two_dvd
          have := Nat.eq_one_of_dvd_coprimes hab ha2 hb2
          omega
      rcases hor with hao | hbo
      · calc
          a * b ≤ a.totient ^ 2 * (2 * b.totient ^ 2) :=
            Nat.mul_le_mul (ia.1 hao) ib.2
          _ = 2 * (a.totient * b.totient) ^ 2 := by ring
      · calc
          a * b ≤ (2 * a.totient ^ 2) * b.totient ^ 2 :=
            Nat.mul_le_mul ia.2 (ib.1 hbo)
          _ = 2 * (a.totient * b.totient) ^ 2 := by ring
theorem modulus_le_two_totient_sq (q : ℕ) : q ≤ 2 * q.totient ^ 2 :=
  (totient_square_bounds q).2
theorem modulus_le_two_totient_sq_real (q : ℕ) :
    (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
  exact_mod_cast modulus_le_two_totient_sq q
theorem inv_totient_sq_le_two_div (q : ℕ) (hq : 0 < q) :
    1 / (q.totient : ℝ) ^ 2 ≤ 2 / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (div_le_div_iff₀ (sq_pos_of_pos hφ) hqR).mpr
  simpa using modulus_le_two_totient_sq_real q
end Goldbach03
end
section
namespace Goldbach03
open Finset GoldbachGRHSmall GoldbachReferenceWindows
open scoped BigOperators
theorem internalEndpoints_card_le (Y W : ℕ) (hW : 0 < W) :
    (internalEndpoints Y W).card ≤ Y := by
  unfold internalEndpoints
  rw [Nat.card_Icc]
  omega
theorem norm_principal_main_sq_le (q W : ℕ) (hq : 0 < q) :
    ‖((((ArithmeticFunction.moebius q : ℝ) / q.totient : ℝ) : ℂ) * (W : ℂ))‖ ^ 2 ≤
      (W : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hm := abs_moebius_real_le_one q
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hφ, Complex.norm_natCast]
  calc
    (|(ArithmeticFunction.moebius q : ℝ)| / q.totient * W) ^ 2 ≤
        (1 / (q.totient : ℝ) * W) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg W)
      exact div_le_div_of_nonneg_right hm hφ.le
    _ = (W : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 := by ring
theorem normalized_principal_main_energy_le (Y q W : ℕ)
    (hq : 0 < q) (hW : 0 < W) (hH : 0 < H Y)
    (hwidth : (W : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 * H Y) :
    (∑ _t ∈ internalEndpoints Y W,
      ‖((((ArithmeticFunction.moebius q : ℝ) / q.totient : ℝ) : ℂ) * (W : ℂ))‖ ^ 2) /
        ((q : ℝ) ^ 2 * H Y) ≤ 2 * (Y : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hE : (∑ _t ∈ internalEndpoints Y W,
      ‖((((ArithmeticFunction.moebius q : ℝ) / q.totient : ℝ) : ℂ) * (W : ℂ))‖ ^ 2) ≤
      (Y : ℝ) * (W : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _t ∈ internalEndpoints Y W, (W : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 :=
        sum_le_sum (fun _ _ => norm_principal_main_sq_le q W hq)
      _ = ((internalEndpoints Y W).card : ℝ) *
          ((W : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) := by simp
      _ ≤ (Y : ℝ) * ((W : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast internalEndpoints_card_le Y W hW)
          (by positivity)
      _ = _ := by ring
  have hfirst : (∑ _t ∈ internalEndpoints Y W,
      ‖((((ArithmeticFunction.moebius q : ℝ) / q.totient : ℝ) : ℂ) * (W : ℂ))‖ ^ 2) /
        ((q : ℝ) ^ 2 * H Y) ≤ (Y : ℝ) / (q.totient : ℝ) ^ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ (Y : ℝ) * (W : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 := hE
      _ ≤ (Y : ℝ) * ((q : ℝ) ^ 2 * H Y) / (q.totient : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ (Y : ℝ) / (q.totient : ℝ) ^ 2 := hfirst
    _ = (Y : ℝ) * (1 / (q.totient : ℝ) ^ 2) := by ring
    _ ≤ (Y : ℝ) * (2 / (q : ℝ)) :=
      mul_le_mul_of_nonneg_left (inv_totient_sq_le_two_div q hq) (Nat.cast_nonneg Y)
    _ = 2 * (Y : ℝ) / (q : ℝ) := by ring
theorem normalized_principal_tail_energy_le (Y q W : ℕ) (B : ℝ)
    (hq : 0 < q) (hW : 0 < W) (hH : 0 < H Y)
    (hwidth : (W : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 * H Y)
    (hL : 0 < Real.log (Y : ℝ)) (hQ : Q Y B < q) :
    (∑ _t ∈ internalEndpoints Y W,
      ‖((((ArithmeticFunction.moebius q : ℝ) / q.totient : ℝ) : ℂ) * (W : ℂ))‖ ^ 2) /
        ((q : ℝ) ^ 2 * H Y) ≤ 2 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by
  have hcut : (Real.log (Y : ℝ)) ^ B < (q : ℝ) := actualCutoff_lt_den hQ
  apply (normalized_principal_main_energy_le Y q W hq hW hH hwidth).trans
  exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL B) hcut.le
end Goldbach03
end
section
noncomputable section
open Finset MeasureTheory
open GoldbachWindowFourier GoldbachActualErrorFourier GoldbachGRHSmall
open GoldbachReferenceWindows Goldbach03
open B13NondividingResidueReductionProof.DyadicMixedB4Geometric (phase)
namespace GoldbachActualWindowBudget
theorem zeroExtend_intWindow_eq_natWindow (N t W : ℕ) (c : ℕ → ℂ) (α : ℝ)
    (hW : W ≤ t) (htN : t ≤ N) :
    (∑ n ∈ intWindow (t : ℤ) W, zeroExtend N c n * monomial n α) =
      ∑ n ∈ natWindow t W, c n * phase ((n : ℝ) * α) := by
  symm
  apply Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ))
  · intro n hn
    simp only [natWindow, Finset.mem_Icc] at hn
    simp only [intWindow, Finset.mem_Icc]
    omega
  · intro n _ m _ hnm
    exact Int.ofNat_inj.mp hnm
  · intro n hn
    simp only [intWindow, Finset.mem_Icc] at hn
    refine ⟨n.toNat, ?_, ?_⟩
    · simp only [natWindow, Finset.mem_Icc]
      omega
    · omega
  · intro n hn
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2.trans htN
    simp [zeroExtend, hnN, monomial_eq_phase]
theorem sum_internalEndpoints_int (Y W : ℕ) (F : ℤ → ℝ) :
    (∑ t ∈ Finset.Icc ((Y : ℤ) + (W : ℤ)) (2 * (Y : ℤ)), F t) =
      ∑ t ∈ internalEndpoints Y W, F (t : ℤ) := by
  symm
  apply Finset.sum_bij (fun (t : ℕ) _ => (t : ℤ))
  · intro t ht
    simp only [internalEndpoints, Finset.mem_Icc] at ht
    apply Finset.mem_Icc.mpr
    omega
  · intro t _ u _ htu
    exact Int.ofNat_inj.mp htu
  · intro t ht
    obtain ⟨htlo, hthi⟩ := Finset.mem_Icc.mp ht
    refine ⟨t.toNat, ?_, ?_⟩
    · simp only [internalEndpoints, Finset.mem_Icc]
      omega
    · omega
  · intro t _
    rfl
theorem error_internal_window_eq (Y W t : ℕ) (B α : ℝ)
    (ht : t ∈ internalEndpoints Y W) :
    (∑ n ∈ intWindow (t : ℤ) W,
      zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n α) =
      (∑ n ∈ natWindow t W, (primeWeight Y n : ℂ) * phase ((n : ℝ) * α)) -
      (∑ n ∈ natWindow t W,
        ramanujanCoefficient (Q Y B) n * phase ((n : ℝ) * α)) := by
  have ht' := Finset.mem_Icc.mp ht
  have hWt : W ≤ t := by omega
  have htY : t ≤ 2 * Y := ht'.2
  rw [zeroExtend_intWindow_eq_natWindow (2 * Y) t W _ α hWt htY]
  calc
    _ = ∑ n ∈ natWindow t W,
        ((primeWeight Y n : ℂ) - ramanujanCoefficient (Q Y B) n) *
          phase ((n : ℝ) * α) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hband : n ∈ primeBand Y := Finset.mem_Ioc.mpr (internal_window_in_band ht hn)
      rw [errorCoefficient, ite_eq_left hband]
    _ = _ := by simp only [sub_mul, Finset.sum_sub_distrib]
theorem norm_add_three_sq_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have hnorm : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) (le_refl ‖c‖))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]
theorem norm_sub_sq_le_three (a b m : ℂ) (p : Prop) [Decidable p] :
    ‖a - b‖ ^ 2 ≤ 3 * ‖a - m‖ ^ 2 +
      3 * ‖b - (if p then m else 0)‖ ^ 2 + 3 * ‖if p then 0 else m‖ ^ 2 := by
  have heq : (a - m) + -(b - (if p then m else 0)) + (if p then 0 else m) = a - b := by
    split_ifs <;> ring
  have h := norm_add_three_sq_le (a - m) (-(b - (if p then m else 0))) (if p then 0 else m)
  rw [heq] at h
  simpa only [norm_neg, mul_add] using h
theorem normalized_sub_budget {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (m : ℂ)
    (p : Prop) [Decidable p] (D G R T : ℝ) (hD : 0 < D)
    (ha : (∑ t ∈ s, ‖a t - m‖ ^ 2) / D ≤ G)
    (hb : (∑ t ∈ s, ‖b t - (if p then m else 0)‖ ^ 2) / D ≤ R)
    (hm : (∑ _t ∈ s, ‖if p then (0 : ℂ) else m‖ ^ 2) / D ≤ T) :
    (∑ t ∈ s, ‖a t - b t‖ ^ 2) / D ≤ 3 * G + 3 * R + 3 * T := by
  have hsum := Finset.sum_le_sum (fun t (_ : t ∈ s) => norm_sub_sq_le_three (a t) (b t) m p)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hD.le
  simp only [add_div, mul_div_assoc] at hdiv
  linarith
theorem internal_actual_error_energy_le (Y : ℕ) (hY : 0 < Y) (B G : ℝ) (x : ℚ)
    (hL : 0 < Real.log (Y : ℝ))
    (hwidth : (windowWidth Y x.den : ℝ) ^ 2 ≤ (x.den : ℝ) ^ 2 * H Y)
    (hadd :
      (∑ t ∈ internalEndpoints Y (windowWidth Y x.den),
        ‖(∑ n ∈ natWindow t (windowWidth Y x.den),
            (primeWeight Y n : ℂ) * phase ((n : ℝ) * (x : ℝ))) -
          (((ArithmeticFunction.moebius x.den : ℝ) / x.den.totient : ℝ) : ℂ) *
            (windowWidth Y x.den : ℂ)‖ ^ 2) / ((x.den : ℝ) ^ 2 * H Y) ≤ G) :
    (∑ t ∈ Finset.Icc ((Y : ℤ) + (windowWidth Y x.den : ℤ)) (2 * (Y : ℤ)),
      ‖∑ n ∈ intWindow t (windowWidth Y x.den),
        zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n (x : ℝ)‖ ^ 2) /
        ((x.den : ℝ) ^ 2 * H Y) ≤
      3 * G + 3 * (Y : ℝ) * (Q Y B : ℝ) ^ 4 / (4 * H Y) +
        6 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by
  classical
  have hH : 0 < H Y := by
    rw [H_eq]
    exact Real.rpow_pos_of_pos (by exact_mod_cast hY) _
  have hden : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hW : 0 < windowWidth Y x.den := by unfold windowWidth; omega
  let W := windowWidth Y x.den
  let a : ℕ → ℂ := fun t => ∑ n ∈ natWindow t W,
    (primeWeight Y n : ℂ) * phase ((n : ℝ) * (x : ℝ))
  let b : ℕ → ℂ := fun t => ∑ n ∈ natWindow t W,
    ramanujanCoefficient (Q Y B) n * phase ((n : ℝ) * (x : ℝ))
  let m : ℂ := (((ArithmeticFunction.moebius x.den : ℝ) / x.den.totient : ℝ) : ℂ) * (W : ℂ)
  have htail : (∑ _t ∈ internalEndpoints Y W,
      ‖if x.den ≤ Q Y B then (0 : ℂ) else m‖ ^ 2) / ((x.den : ℝ) ^ 2 * H Y) ≤
      2 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by
    by_cases hcut : x.den ≤ Q Y B
    · calc
        _ = 0 := by simp [hcut]
        _ ≤ _ := div_nonneg (by positivity) (Real.rpow_nonneg hL.le _)
    · simp only [hcut, ite_false]
      exact normalized_principal_tail_energy_le Y x.den W B x.den_pos hW hH hwidth hL
        (Nat.lt_of_not_ge hcut)
  have h := normalized_sub_budget (internalEndpoints Y W) a b m (x.den ≤ Q Y B)
    ((x.den : ℝ) ^ 2 * H Y) G ((Y : ℝ) * (Q Y B : ℝ) ^ 4 / (4 * H Y))
    (2 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B) (by positivity) hadd
    (normalized_internal_reference_window_rat_error_le Y hY B x) htail
  have heq : (∑ t ∈ Finset.Icc ((Y : ℤ) + (W : ℤ)) (2 * (Y : ℤ)),
      ‖∑ n ∈ intWindow t W,
        zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n (x : ℝ)‖ ^ 2) =
      ∑ t ∈ internalEndpoints Y W, ‖a t - b t‖ ^ 2 := by
    rw [sum_internalEndpoints_int]
    apply Finset.sum_congr rfl
    intro t ht
    rw [error_internal_window_eq Y W t B (x : ℝ) ht]
  rw [show windowWidth Y x.den = W from rfl, heq]
  convert h using 1
  ring
theorem edge_actual_error_energy_le (Y : ℕ) (hY : 0 < Y) (B P : ℝ) (x : ℚ)
    (hpoint : ∀ n ∈ primeBand Y, ‖primeWeight Y n‖ ≤ P)
    (hwidth : (windowWidth Y x.den : ℝ) ^ 2 ≤ (x.den : ℝ) ^ 2 * H Y)
    (hWH : (windowWidth Y x.den : ℝ) ≤ H Y) :
    (∑ t ∈ (Finset.Icc ((Y : ℤ) + 1)
        (2 * (Y : ℤ) + (windowWidth Y x.den : ℤ) - 1)) \
        Finset.Icc ((Y : ℤ) + (windowWidth Y x.den : ℤ)) (2 * (Y : ℤ)),
      ‖∑ n ∈ intWindow t (windowWidth Y x.den),
        zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n (x : ℝ)‖ ^ 2) /
        ((x.den : ℝ) ^ 2 * H Y) ≤ 2 * H Y * (P + (Q Y B : ℝ)) ^ 2 := by
  have hH : 0 < H Y := by
    rw [H_eq]
    exact Real.rpow_pos_of_pos (by exact_mod_cast hY) _
  have hP : 0 ≤ P := by
    apply (norm_nonneg (primeWeight Y (Y + 1))).trans
    apply hpoint
    apply Finset.mem_Ioc.mpr
    omega
  have hc : ∀ n ∈ Finset.Ioc (Y : ℤ) (2 * Y : ℕ),
      ‖zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n (x : ℝ)‖ ≤
        P + (Q Y B : ℝ) := by
    intro n hn
    obtain ⟨hYn, hnY⟩ := Finset.mem_Ioc.mp hn
    have hN : 0 ≤ n ∧ n ≤ ((2 * Y : ℕ) : ℤ) := by omega
    have hnatBand : n.toNat ∈ primeBand Y := by
      apply Finset.mem_Ioc.mpr
      omega
    rw [norm_mul, monomial_eq_phase, GoldbachReferenceGeometry.norm_phase, mul_one,
      zeroExtend_errorCoefficient_eq]
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · simpa only [zeroExtend, ite_eq_left hN, Complex.norm_real] using hpoint n.toNat hnatBand
    · exact norm_bandedRamanujanCoefficient_le Y (Q Y B) n
  have h := normalized_band_edge_energy_le Y (windowWidth Y x.den) x.den
    (Finset.Ioc (Y : ℤ) (2 * Y : ℕ))
    (fun n => zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n (x : ℝ))
    (P + (Q Y B : ℝ)) (H Y) (by positivity) hH x.den_pos hc hwidth hWH
  simpa only [error_window_eq_intWindow] using h
theorem full_actual_error_energy_le (Y : ℕ) (hY : 0 < Y) (B G P : ℝ) (x : ℚ)
    (hL : 0 < Real.log (Y : ℝ))
    (hpoint : ∀ n ∈ primeBand Y, ‖primeWeight Y n‖ ≤ P)
    (hwidth : (windowWidth Y x.den : ℝ) ^ 2 ≤ (x.den : ℝ) ^ 2 * H Y)
    (hWH : (windowWidth Y x.den : ℝ) ≤ H Y)
    (hadd :
      (∑ t ∈ internalEndpoints Y (windowWidth Y x.den),
        ‖(∑ n ∈ natWindow t (windowWidth Y x.den),
            (primeWeight Y n : ℂ) * phase ((n : ℝ) * (x : ℝ))) -
          (((ArithmeticFunction.moebius x.den : ℝ) / x.den.totient : ℝ) : ℂ) *
            (windowWidth Y x.den : ℂ)‖ ^ 2) / ((x.den : ℝ) ^ 2 * H Y) ≤ G) :
    (∑ t ∈ Finset.Icc ((Y : ℤ) + 1)
        (((2 * Y : ℕ) : ℤ) + (windowWidth Y x.den : ℤ) - 1),
      ‖∑ n ∈ intWindow t (windowWidth Y x.den),
        zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n (x : ℝ)‖ ^ 2) /
        ((x.den : ℝ) ^ 2 * H Y) ≤
      3 * G + 3 * (Y : ℝ) * (Q Y B : ℝ) ^ 4 / (4 * H Y) +
        6 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B + 2 * H Y * (P + (Q Y B : ℝ)) ^ 2 := by
  classical
  let W := windowWidth Y x.den
  let K := Finset.Icc ((Y : ℤ) + 1) (2 * (Y : ℤ) + (W : ℤ) - 1)
  let J := Finset.Icc ((Y : ℤ) + (W : ℤ)) (2 * (Y : ℤ))
  let F : ℤ → ℝ := fun t => ‖∑ n ∈ intWindow t W,
    zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n (x : ℝ)‖ ^ 2
  have hW : 0 < W := by dsimp [W, windowWidth]; omega
  have hJK : J ⊆ K := by
    intro t ht
    obtain ⟨htlo, hthi⟩ := Finset.mem_Icc.mp ht
    apply Finset.mem_Icc.mpr
    omega
  have hs : (∑ t ∈ K, F t) / ((x.den : ℝ) ^ 2 * H Y) =
      (∑ t ∈ J, F t) / ((x.den : ℝ) ^ 2 * H Y) +
        (∑ t ∈ K \ J, F t) / ((x.den : ℝ) ^ 2 * H Y) := by
    rw [← Finset.sum_sdiff hJK, add_div, add_comm]
  have hi := internal_actual_error_energy_le Y hY B G x hL hwidth hadd
  have he := edge_actual_error_energy_le Y hY B P x hpoint hwidth hWH
  have hfull : (∑ t ∈ K, F t) / ((x.den : ℝ) ^ 2 * H Y) ≤
      3 * G + 3 * (Y : ℝ) * (Q Y B : ℝ) ^ 4 / (4 * H Y) +
        6 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B + 2 * H Y * (P + (Q Y B : ℝ)) ^ 2 := by
    rw [hs]
    exact add_le_add hi he
  simpa only [K, F, W, Nat.cast_mul, Nat.cast_ofNat] using hfull
end GoldbachActualWindowBudget
end
end
section
namespace Goldbach03
open Set
theorem finite_long_interval_cover {ι : Type*} (s : Finset ι)
    (lo hi : ι → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hlen : ∀ i ∈ s, b - a ≤ hi i - lo i)
    (hcover : ∀ x ∈ Icc a b, ∃ i ∈ s, x ∈ Ioo (lo i) (hi i)) :
    ∃ t : Finset ι, t ⊆ s ∧ t.card ≤ 4 ∧
      Icc a b ⊆ ⋃ i ∈ t, Icc (lo i) (hi i) := by
  classical
  let left := s.filter (fun i => lo i ≤ a ∧ a ≤ hi i)
  have hleft : left.Nonempty := by
    obtain ⟨i, his, hil, hir⟩ := hcover a ⟨le_rfl, hab⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨his, hil.le, hir.le⟩⟩
  obtain ⟨i, hil, hmax⟩ := left.exists_max_image hi hleft
  obtain ⟨his, hia, hai⟩ := Finset.mem_filter.mp hil
  by_cases hib : b ≤ hi i
  · refine ⟨{i}, ?_, by simp, ?_⟩
    · simpa using his
    · intro x hx
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨by simp,
        ⟨hia.trans hx.1, hx.2.trans hib⟩⟩⟩
  · have hirb : hi i < b := lt_of_not_ge hib
    obtain ⟨j, hjs, hji, hij⟩ := hcover (hi i) ⟨hai, hirb.le⟩
    have haj : a < lo j := by
      by_contra h
      have hjl : j ∈ left := Finset.mem_filter.mpr
        ⟨hjs, le_of_not_gt h, hai.trans hij.le⟩
      exact (not_lt_of_ge (hmax j hjl)) hij
    have hbj : b ≤ hi j := by linarith [hlen j hjs]
    refine ⟨{i, j}, ?_, ?_, ?_⟩
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact his
      · exact hjs
    · have hc : ({i, j} : Finset ι).card ≤ 2 := by
        by_cases h : i = j <;> simp [h]
      omega
    · intro x hx
      by_cases hxi : x ≤ hi i
      · exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨by simp,
          ⟨hia.trans hx.1, hxi⟩⟩⟩
      · exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨by simp,
          ⟨hji.le.trans (le_of_not_ge hxi), hx.2.trans hbj⟩⟩⟩
theorem exists_strict_dirichlet_arc (N : ℕ) (hN : 0 < N) (x : ℝ) :
    ∃ r : ℚ, r.den ≤ N ∧
      x ∈ Ioo ((r : ℝ) - 1 / ((r.den : ℝ) * N))
              ((r : ℝ) + 1 / ((r.den : ℝ) * N)) := by
  obtain ⟨r, hr, hrN⟩ := Real.exists_rat_abs_sub_le_and_den_le x hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hd : 1 / (((N : ℝ) + 1) * r.den) < 1 / ((r.den : ℝ) * N) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  have hh := abs_lt.mp (hr.trans_lt hd)
  refine ⟨r, hrN, ?_, ?_⟩ <;> linarith
theorem exists_dirichlet_arc_cover (N : ℕ) (hN : 0 < N)
    (a b : ℝ) (hab : a ≤ b) (hlen : b - a ≤ 2 / (N : ℝ) ^ 2) :
    ∃ S : Finset ℚ, S.card ≤ 4 ∧ (∀ r ∈ S, r.den ≤ N) ∧
      Icc a b ⊆ ⋃ r ∈ S,
        Icc ((r : ℝ) - 1 / ((r.den : ℝ) * N))
            ((r : ℝ) + 1 / ((r.den : ℝ) * N)) := by
  classical
  let ι := {r : ℚ // r.den ≤ N}
  let lo : ι → ℝ := fun r => (r.val : ℝ) - 1 / ((r.val.den : ℝ) * N)
  let hi : ι → ℝ := fun r => (r.val : ℝ) + 1 / ((r.val.den : ℝ) * N)
  have hcov : Icc a b ⊆ ⋃ r : ι, Ioo (lo r) (hi r) := by
    intro x _hx
    obtain ⟨r, hrN, hr⟩ := exists_strict_dirichlet_arc N hN x
    exact mem_iUnion.mpr ⟨⟨r, hrN⟩, hr⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun r : ι => Ioo (lo r) (hi r)) (fun _ => isOpen_Ioo) hcov
  have hlong : ∀ r ∈ s, b - a ≤ hi r - lo r := by
    intro r _hr
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hdR : (0 : ℝ) < r.val.den := by exact_mod_cast r.val.pos
    have hdN : (r.val.den : ℝ) ≤ N := by exact_mod_cast r.property
    have hden : (r.val.den : ℝ) * N ≤ (N : ℝ) ^ 2 := by nlinarith
    have hrec : 1 / (N : ℝ) ^ 2 ≤ 1 / ((r.val.den : ℝ) * N) :=
      one_div_le_one_div_of_le (by positivity) hden
    calc
      b - a ≤ 2 / (N : ℝ) ^ 2 := hlen
      _ ≤ 2 / ((r.val.den : ℝ) * N) := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hrec (by norm_num : (0 : ℝ) ≤ 2)
      _ = hi r - lo r := by dsimp [lo, hi]; ring
  have hs' : ∀ x ∈ Icc a b, ∃ r ∈ s, x ∈ Ioo (lo r) (hi r) := by
    intro x hx
    obtain ⟨r, hr⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hrs, hxr⟩ := mem_iUnion.mp hr
    exact ⟨r, hrs, hxr⟩
  obtain ⟨t, _hts, htcard, ht⟩ := finite_long_interval_cover s lo hi hab hlong hs'
  refine ⟨t.image Subtype.val, (Finset.card_image_le.trans htcard), ?_, ?_⟩
  · intro r hr
    obtain ⟨r', _hr', rfl⟩ := Finset.mem_image.mp hr
    exact r'.property
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := by simpa only [mem_iUnion] using ht hx
    exact mem_iUnion.mpr ⟨r.val, mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨r, hr, rfl⟩, hxr⟩⟩
end Goldbach03
end
section
namespace Goldbach03
open Set MeasureTheory
open scoped BigOperators
theorem integral_le_sum_of_interval_cover {ι : Type*} (S : Finset ι)
    (lo hi : ι → ℝ) (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (a b : ℝ) (hcov : Icc a b ⊆ ⋃ i ∈ S, Icc (lo i) (hi i)) :
    (∫ x in Icc a b, f x) ≤ ∑ i ∈ S, ∫ x in Icc (lo i) (hi i), f x := by
  classical
  have hfi : Integrable ((Icc a b).indicator f) :=
    hf.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hgi : ∀ i ∈ S, Integrable ((Icc (lo i) (hi i)).indicator f) := by
    intro i _hi
    exact hf.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hnon : ∀ i x, 0 ≤ (Icc (lo i) (hi i)).indicator f x := by
    intro i x
    exact Set.indicator_nonneg (fun y _hy => hf0 y) x
  have hpoint : ∀ x, (Icc a b).indicator f x ≤
      ∑ i ∈ S, (Icc (lo i) (hi i)).indicator f x := by
    intro x
    by_cases hx : x ∈ Icc a b
    · obtain ⟨i, hxcover⟩ := mem_iUnion.mp (hcov hx)
      obtain ⟨hiS, hxi⟩ := mem_iUnion.mp hxcover
      rw [Set.indicator_of_mem hx]
      calc
        f x = (Icc (lo i) (hi i)).indicator f x := (Set.indicator_of_mem hxi f).symm
        _ ≤ ∑ j ∈ S, (Icc (lo j) (hi j)).indicator f x :=
          Finset.single_le_sum (fun j _hj => hnon j x) hiS
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg (fun i _hi => hnon i x)
  have h := integral_mono hfi (integrable_finsetSum S hgi) hpoint
  rw [integral_indicator measurableSet_Icc, integral_finsetSum S hgi] at h
  simpa only [integral_indicator measurableSet_Icc] using h
theorem all_centers_integral_le (N : ℕ) (hN : 0 < N)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (C : ℝ) (hC : 0 ≤ C)
    (hlocal : ∀ r : ℚ, r.den ≤ N →
      (∫ x in ((r : ℝ) - 1 / ((r.den : ℝ) * N))..
              ((r : ℝ) + 1 / ((r.den : ℝ) * N)), f x) ≤ C)
    (a b : ℝ) (hab : a ≤ b) (hlen : b - a ≤ 2 / (N : ℝ) ^ 2) :
    (∫ x in a..b, f x) ≤ 4 * C := by
  classical
  obtain ⟨S, hScard, hSN, hcover⟩ := exists_dirichlet_arc_cover N hN a b hab hlen
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hmass := integral_le_sum_of_interval_cover S
    (fun r : ℚ => (r : ℝ) - 1 / ((r.den : ℝ) * N))
    (fun r : ℚ => (r : ℝ) + 1 / ((r.den : ℝ) * N)) f hf hf0 a b hcover
  have hlr (r : ℚ) : (r : ℝ) - 1 / ((r.den : ℝ) * N) ≤
      (r : ℝ) + 1 / ((r.den : ℝ) * N) := by
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have hh : 0 ≤ 1 / ((r.den : ℝ) * N) := by positivity
    linarith
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  calc
    (∫ x in Icc a b, f x) ≤
        ∑ r ∈ S, ∫ x in Icc ((r : ℝ) - 1 / ((r.den : ℝ) * N))
          ((r : ℝ) + 1 / ((r.den : ℝ) * N)), f x := hmass
    _ ≤ ∑ _r ∈ S, C := by
      apply Finset.sum_le_sum
      intro r hr
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hlr r)]
      exact hlocal r (hSN r hr)
    _ = (S.card : ℝ) * C := by simp
    _ ≤ 4 * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hC
end Goldbach03
end
section
namespace Goldbach03
open GoldbachWindowFourier
open scoped BigOperators
theorem all_centers_fourier_from_windows (s : Finset ℤ) (f : ℤ → ℂ)
    (W : ℕ → ℕ) (N : ℕ) (H C : ℝ) (hN : 0 < N) (hH : 0 < H) (hC : 0 ≤ C)
    (hNH : (N : ℝ) ^ 2 ≤ H)
    (hwidth : ∀ q : ℕ, 0 < q → q ≤ N →
      0 < W q ∧ 2 * W q ≤ q * N ∧ (q : ℝ) ^ 2 * H ≤ 9 * (W q : ℝ) ^ 2)
    (henergy : ∀ r : ℚ, r.den ≤ N →
      (∑ t ∈ windowEndpoints s (W r.den),
        ‖window s (W r.den) (fun n => f n * monomial n (r : ℝ)) t‖ ^ 2) /
          ((r.den : ℝ) ^ 2 * H) ≤ C)
    (α : ℝ) :
    (∫ β in (-(1 / H))..(1 / H), ‖polynomial s f (α + β)‖ ^ 2) ≤
      9 * Real.pi ^ 2 * C := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hlocal : ∀ r : ℚ, r.den ≤ N →
      (∫ x in ((r : ℝ) - 1 / ((r.den : ℝ) * N))..
          ((r : ℝ) + 1 / ((r.den : ℝ) * N)), ‖polynomial s f x‖ ^ 2) ≤
        (9 * Real.pi ^ 2 / 4) * C := by
    intro r hr
    obtain ⟨hW, hcover, hscale⟩ := hwidth r.den r.den_pos hr
    have hlocal := rational_arc_energy_le s (W r.den) r.den N f (r : ℝ) H
      hW r.den_pos hN hH hcover hscale
    rw [integral_polynomial_translate] at hlocal
    have he := mul_le_mul_of_nonneg_left (henergy r hr)
      (by positivity : 0 ≤ 9 * Real.pi ^ 2 / 4)
    have hrewrite :
        (9 * Real.pi ^ 2 / (4 * (r.den : ℝ) ^ 2 * H)) *
          (∑ t ∈ windowEndpoints s (W r.den),
            ‖window s (W r.den) (fun n => f n * monomial n (r : ℝ)) t‖ ^ 2) =
        (9 * Real.pi ^ 2 / 4) *
          ((∑ t ∈ windowEndpoints s (W r.den),
            ‖window s (W r.den) (fun n => f n * monomial n (r : ℝ)) t‖ ^ 2) /
              ((r.den : ℝ) ^ 2 * H)) := by ring
    rw [hrewrite] at hlocal
    simpa only [neg_div, sub_eq_add_neg] using hlocal.trans he
  have hab : α - 1 / H ≤ α + 1 / H := by
    have hh : 0 ≤ 1 / H := by positivity
    linarith
  have hlen : (α + 1 / H) - (α - 1 / H) ≤ 2 / (N : ℝ) ^ 2 := by
    have hh := one_div_le_one_div_of_le (by positivity : 0 < (N : ℝ) ^ 2) hNH
    calc
      (α + 1 / H) - (α - 1 / H) = 2 * (1 / H) := by ring
      _ ≤ 2 * (1 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = 2 / (N : ℝ) ^ 2 := by ring
  have h := all_centers_integral_le N hN (fun x => ‖polynomial s f x‖ ^ 2)
    ((polynomial_continuous s f).norm.pow 2) (fun _ => sq_nonneg _)
    ((9 * Real.pi ^ 2 / 4) * C) (by positivity) hlocal
    (α - 1 / H) (α + 1 / H) hab hlen
  rw [integral_polynomial_translate]
  convert h using 1; ring
end Goldbach03
end
section
namespace Goldbach03
open GoldbachWindowFourier GoldbachActualErrorFourier GoldbachGRHSmall
open scoped BigOperators
theorem actual_error_all_centers (Y : ℕ) (B C : ℝ)
    (hN : 0 < N Y) (hH : 0 < H Y) (hC : 0 ≤ C)
    (hNH : (N Y : ℝ) ^ 2 ≤ H Y)
    (hwidth : ∀ q : ℕ, 0 < q → q ≤ N Y →
      2 * windowWidth Y q ≤ q * N Y ∧
        (q : ℝ) ^ 2 * H Y ≤ 9 * (windowWidth Y q : ℝ) ^ 2)
    (henergy : ∀ r : ℚ, r.den ≤ N Y →
      (∑ t ∈ Finset.Icc ((Y : ℤ) + 1)
          (((2 * Y : ℕ) : ℤ) + (windowWidth Y r.den : ℤ) - 1),
        ‖∑ n ∈ intWindow t (windowWidth Y r.den),
          zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n (r : ℝ)‖ ^ 2) /
            ((r.den : ℝ) ^ 2 * H Y) ≤ C)
    (α : ℝ) :
    (∫ β in (-(1 / H Y))..(1 / H Y),
      ‖Role03HarmanAdapter.series (2 * Y) (primeWeight Y) (α + β) -
        GoldbachReferenceInput.reference Y (Q Y B) (α + β)‖ ^ 2) ≤
      9 * Real.pi ^ 2 * C := by
  have hw : ∀ q : ℕ, 0 < q → q ≤ N Y →
      0 < windowWidth Y q ∧ 2 * windowWidth Y q ≤ q * N Y ∧
        (q : ℝ) ^ 2 * H Y ≤ 9 * (windowWidth Y q : ℝ) ^ 2 := by
    intro q hq hqN
    exact ⟨by unfold windowWidth; omega, hwidth q hq hqN⟩
  have he : ∀ r : ℚ, r.den ≤ N Y →
      (∑ t ∈ windowEndpoints (Finset.Ioc (Y : ℤ) (2 * Y : ℕ)) (windowWidth Y r.den),
        ‖window (Finset.Ioc (Y : ℤ) (2 * Y : ℕ)) (windowWidth Y r.den)
          (fun n => zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n (r : ℝ)) t‖ ^ 2) /
            ((r.den : ℝ) ^ 2 * H Y) ≤ C := by
    intro r hr
    rw [error_window_energy_eq_band]
    exact henergy r hr
  have h := all_centers_fourier_from_windows
    (Finset.Ioc (Y : ℤ) (2 * Y : ℕ)) (zeroExtend (2 * Y) (errorCoefficient Y B))
    (windowWidth Y) (N Y) (H Y) C hN hH hC hNH hw he α
  simpa only [error_band_polynomial_eq_original] using h
end Goldbach03
end
section
namespace Goldbach03
open Filter GoldbachGRHSmall GoldbachWindowFourier GoldbachActualErrorFourier
open scoped BigOperators
section
variable
    (hgeometry : ∀ᶠ Y : ℕ in atTop,
      2 ≤ Y ∧ 0 < N Y ∧ 0 < H Y ∧ (N Y : ℝ) ^ 2 ≤ H Y ∧
      ∀ q : ℕ, 0 < q → q ≤ N Y →
        2 * windowWidth Y q ≤ q * N Y ∧
          (q : ℝ) ^ 2 * H Y ≤ 9 * (windowWidth Y q : ℝ) ^ 2)
    (henergy : ∀ B : ℝ, 3 ≤ B → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ Y : ℕ in atTop, ∀ r : ℚ, r.den ≤ N Y →
        (∑ t ∈ Finset.Icc ((Y : ℤ) + 1)
            (((2 * Y : ℕ) : ℤ) + (windowWidth Y r.den : ℤ) - 1),
          ‖∑ n ∈ intWindow t (windowWidth Y r.den),
            zeroExtend (2 * Y) (errorCoefficient Y B) n * monomial n (r : ℝ)‖ ^ 2) /
              ((r.den : ℝ) ^ 2 * H Y) ≤ K * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B)
include hgeometry henergy
theorem bandInput_of_actual_window_energy :
    Role03HarmanAdapter.BandInput GoldbachReferenceInput.reference := by
  intro B₀ _hB₀
  let B := max B₀ 3
  have hB : 3 ≤ B := le_max_right _ _
  obtain ⟨K, hK, hY⟩ := henergy B hB
  refine ⟨B, 9 * Real.pi ^ 2 * K, le_max_left _ _, by positivity, ?_⟩
  filter_upwards [hgeometry, hY] with Y hgeo hE
  obtain ⟨hY2, hN, hH, hNH, hw⟩ := hgeo
  have hYR : (1 : ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have hL : 0 < Real.log (Y : ℝ) := Real.log_pos hYR
  refine ⟨1, primeWeight Y, by norm_num, ?_, ?_, ?_⟩
  · intro n hnp
    simp [primeWeight, hnp]
  · intro n hn
    have hnot : ¬(Y < n ∧ n ≤ 2 * Y ∧ n.Prime) := by omega
    simp [primeWeight, hnot]
  · intro α
    have hC : 0 ≤ K * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by positivity
    have h := actual_error_all_centers Y B (K * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B)
      hN hH hC hNH hw hE α
    simpa only [Complex.ofReal_one, one_mul, mul_div_assoc, mul_assoc] using h
end
end Goldbach03
end
section
namespace Goldbach03
open Filter GoldbachGRHSmall GoldbachActualWindowBudget
theorem window_upper_bounds_from_geometry (W q N : ℕ) (H : ℝ)
    (hqN : q ≤ N) (hcover : 2 * W ≤ q * N) (hNH : (N : ℝ) ^ 2 ≤ H) :
    (W : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 * H ∧ (W : ℝ) ≤ H := by
  have hW : (W : ℝ) ≤ (q : ℝ) * N := by
    exact_mod_cast (show W ≤ q * N by omega)
  have hqR : (q : ℝ) ≤ N := by exact_mod_cast hqN
  constructor
  · calc
      (W : ℝ) ^ 2 ≤ ((q : ℝ) * N) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg W) hW 2
      _ = (q : ℝ) ^ 2 * (N : ℝ) ^ 2 := by ring
      _ ≤ (q : ℝ) ^ 2 * H := mul_le_mul_of_nonneg_left hNH (sq_nonneg _)
  · calc
      (W : ℝ) ≤ (q : ℝ) * N := hW
      _ ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_right hqR (Nat.cast_nonneg N)
      _ ≤ H := by nlinarith
theorem absorb_complete_window_budget (Y : ℕ) (B K : ℝ)
    (hK : 0 ≤ K) (hL : 1 ≤ Real.log (Y : ℝ))
    (href : (Q Y B : ℝ) ^ 4 / H Y ≤ 1 / (Real.log (Y : ℝ)) ^ B)
    (hedge : 2 * H Y * ((Y : ℝ) ^ (1 / 80 : ℝ) + (Q Y B : ℝ)) ^ 2 ≤
      (Y : ℝ) / (Real.log (Y : ℝ)) ^ B) :
    3 * (K * (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-B - 1)) +
      3 * (Y : ℝ) * (Q Y B : ℝ) ^ 4 / (4 * H Y) +
      6 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B +
      2 * H Y * ((Y : ℝ) ^ (1 / 80 : ℝ) + (Q Y B : ℝ)) ^ 2 ≤
      (3 * K + 8) * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by
  have hL0 : 0 < Real.log (Y : ℝ) := by linarith
  have hpow : (Real.log (Y : ℝ)) ^ (-B - 1) ≤ 1 / (Real.log (Y : ℝ)) ^ B := by
    calc
      _ ≤ (Real.log (Y : ℝ)) ^ (-B) :=
        Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      _ = _ := by rw [Real.rpow_neg hL0.le, one_div]
  have hgood : 3 * (K * (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-B - 1)) ≤
      3 * K * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by
    calc
      _ = (3 * K * (Y : ℝ)) * (Real.log (Y : ℝ)) ^ (-B - 1) := by ring
      _ ≤ (3 * K * (Y : ℝ)) * (1 / (Real.log (Y : ℝ)) ^ B) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  have hreference : 3 * (Y : ℝ) * (Q Y B : ℝ) ^ 4 / (4 * H Y) ≤
      (3 / 4 : ℝ) * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by
    have hh := mul_le_mul_of_nonneg_left href (by positivity : 0 ≤ (3 / 4 : ℝ) * (Y : ℝ))
    convert hh using 1 <;> ring
  calc
    _ ≤ 3 * K * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B +
        (3 / 4 : ℝ) * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B +
        6 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B +
        (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by linarith
    _ = (3 * K + 31 / 4) * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by ring
    _ ≤ (3 * K + 8) * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hL0.le B)
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg Y)
section
variable
    (hside : ∀ᶠ Y : ℕ in atTop,
      2 ≤ Y ∧ 1 ≤ Real.log (Y : ℝ) ∧ 0 < N Y ∧ (N Y : ℝ) ^ 2 ≤ H Y ∧
      (∀ n ∈ primeBand Y, ‖primeWeight Y n‖ ≤ (Y : ℝ) ^ (1 / 80 : ℝ)) ∧
      ∀ q : ℕ, 0 < q → q ≤ N Y →
        (∀ n : ℕ, primeWeight Y n ≠ 0 → n.Coprime q) ∧
        2 * windowWidth Y q ≤ q * N Y ∧
        (q : ℝ) ^ 2 * H Y ≤ 9 * (windowWidth Y q : ℝ) ^ 2)
    (hlogCosts : ∀ B : ℝ, 3 ≤ B → ∀ᶠ Y : ℕ in atTop,
      (Q Y B : ℝ) ^ 4 / H Y ≤ 1 / (Real.log (Y : ℝ)) ^ B ∧
      2 * H Y * ((Y : ℝ) ^ (1 / 80 : ℝ) + (Q Y B : ℝ)) ^ 2 ≤
        (Y : ℝ) / (Real.log (Y : ℝ)) ^ B)
include hside hlogCosts
theorem bandInput_of_joint_and_side_conditions
    (hjoint : JointPrimeWindowEstimate) :
    Role03HarmanAdapter.BandInput GoldbachReferenceInput.reference := by
  apply bandInput_of_actual_window_energy
  · filter_upwards [hside] with Y hs
    obtain ⟨hY, _hL, hN, hNH, _hp, hq⟩ := hs
    have hNR : (0 : ℝ) < N Y := by exact_mod_cast hN
    have hH : 0 < H Y := (sq_pos_of_pos hNR).trans_le hNH
    refine ⟨hY, hN, hH, hNH, ?_⟩
    intro q hq0 hqN
    obtain ⟨_hu, hc, hs⟩ := hq q hq0 hqN
    exact ⟨hc, hs⟩
  · intro B hB
    obtain ⟨K, hK, hA⟩ := normalized_additive_bound_of_joint hjoint B hB
    refine ⟨3 * K + 8, by positivity, ?_⟩
    filter_upwards [hside, hlogCosts B hB, hA] with Y hs hlog hA
    obtain ⟨hY2, hL, hN, hNH, hpoint, hqside⟩ := hs
    have hNR : (0 : ℝ) < N Y := by exact_mod_cast hN
    have hH : 0 < H Y := (sq_pos_of_pos hNR).trans_le hNH
    intro x hxN
    obtain ⟨hunit, hcover, _hscale⟩ := hqside x.den x.den_pos hxN
    obtain ⟨hwidth, hWH⟩ := window_upper_bounds_from_geometry
      (windowWidth Y x.den) x.den (N Y) (H Y) hxN hcover hNH
    have hY : 0 < Y := by omega
    have hL0 : 0 < Real.log (Y : ℝ) := by linarith
    have hfull := full_actual_error_energy_le Y hY B
      (K * (Y : ℝ) * (Real.log (Y : ℝ)) ^ (-B - 1)) ((Y : ℝ) ^ (1 / 80 : ℝ)) x
      hL0 hpoint hwidth hWH (hA x hxN hH hunit)
    exact hfull.trans (absorb_complete_window_budget Y B K hK.le hL hlog.1 hlog.2)
end
end Goldbach03
end
section
namespace Goldbach03
open GoldbachGRHSmall
theorem bandInput_of_jointPrimeWindowEstimate
    (hjoint : JointPrimeWindowEstimate) :
    Role03HarmanAdapter.BandInput GoldbachReferenceInput.reference :=
  bandInput_of_joint_and_side_conditions
    eventually_actual_small_side_conditions eventually_actual_log_costs hjoint
end Goldbach03
end
section
namespace GoldbachGRHSmall
theorem bandInput_of_APMeanSquareLogFourInput (hAP4 : APMeanSquareLogFourInput) :
    Role03HarmanAdapter.BandInput GoldbachReferenceInput.reference :=
  Goldbach03.bandInput_of_jointPrimeWindowEstimate (jointPrimeWindowEstimate_of_APMeanSquareLogFourInput hAP4)
end GoldbachGRHSmall
end
section
namespace GoldbachC2
theorem frozen_of_APMeanSquareLogFourInput (hAP4 : GoldbachGRHSmall.APMeanSquareLogFourInput) :
    GoldbachConditionalEndpoint.FrozenStatement :=
  Trusted.frozen_of_band (GoldbachGRHSmall.bandInput_of_APMeanSquareLogFourInput hAP4)
end GoldbachC2
end
section
open scoped Classical

/- Exceptional even integers in each prescribed short window. -/
theorem Conjectures.Cuts.Taskcec2d8d81f75593ed1335124 :
    ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℝ) (x4 : ℝ),       (0 : ℝ) < x3 ∧         (0 : ℝ) < x4 ∧           ∃ (x5 : ℕ),             ∀ x6 ≥ x5,               ∀ (x8 : ℕ),                 x6 / (2 : ℕ) ≤ x8 →                   x8 ≤ x6 →                     have x11 : ℕ := Max.max (1 : ℕ) ⌈↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3⌉₊;                     ↑{x12 ∈ Finset.Icc (x8 - x11) x8 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x11 / Real.log ↑x6 ^ x1 :=
  GoldbachC2.frozen_of_APMeanSquareLogFourInput GoldbachC2.apMeanSquareLogFour
end
