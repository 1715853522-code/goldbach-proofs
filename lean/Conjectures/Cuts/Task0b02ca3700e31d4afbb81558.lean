import Mathlib
import Main
import Conjectures.Goldbach.FrontierGrhMediumZones
import Conjectures.Goldbach.SqrtArcSeparationScale

/-!
Square-root modulus arc band under the imported GRH theorem.
Plan: PLAN.md in the same folder. Every block is one theorem; the only open proofs are inside blocks.
-/

namespace SqrtBandGRH

open MeasureTheory Filter

/-- GRH for Dirichlet L-functions in the form used by the verified medium-zones module. -/
theorem grh : Goldbach.GRH := fun q _ χ s h1 h2 h3 => LFunction_eq_zero_re q χ s h1 h2 h3

/-- The square-root level denominator cutoff of the frozen statement. -/
noncomputable def Q2 (n : ℕ) : ℕ := ⌊Real.sqrt (n : ℝ) / ((Nat.log 2 (n + 2) : ℝ) ^ 4)⌋₊

/-- The square-root level arc numerator of the frozen statement. -/
noncomputable def H2 (n : ℕ) : ℕ := 256 * Q2 n * GoldbachGRHBudget.narrow n

/-- Sharp twisted Chebyshev sum minus its main term. -/
noncomputable def errTw {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  (∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k) -
    Goldbach.principalFlag χ * (y : ℂ)

/-- Smoothed twisted Chebyshev sum minus its main term, relative smoothing width `η`. -/
noncomputable def smErr {q : ℕ} (χ : DirichletCharacter ℂ q) (η x : ℝ) : ℂ :=
  (∑' k : ℕ, GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff x (η * x) k) -
    Goldbach.principalFlag χ * GoldbachSmoothing.kernel x (η * x) 1

/-- The function on the line of real part `σ` whose Fourier integral is the multiplicative
difference of the smoothed error. -/
noncomputable def lineG {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ t : ℝ) : ℂ :=
  Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
    GoldbachSmoothing.kernel 1 η ((σ : ℂ) + (t : ℂ) * Complex.I) *
    (1 - ((1 - θ : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I))

/-- Fourier integral with the plain exponential. -/
noncomputable def fourierLine (G : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t : ℝ, G t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))

/-- Gaussian kernel, the Fourier integral of `exp (-(ε u^2))`. -/
noncomputable def gaussK (ε s : ℝ) : ℝ := Real.sqrt (Real.pi / ε) * Real.exp (-(s ^ 2) / (4 * ε))

/-- Convolution with the Gaussian kernel. -/
noncomputable def gaussSmooth (G : ℝ → ℂ) (ε t : ℝ) : ℂ :=
  ∫ r : ℝ, G r * ((gaussK ε (t - r) : ℝ) : ℂ)

open Classical in
/-- Character-twisted window sum minus its main term. -/
noncomputable def winErr {q : ℕ} (w : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (I : Finset ℕ) : ℂ :=
  (∑ k ∈ I, w k * χ (k : ZMod q)) - (if χ = 1 then (I.card : ℂ) else 0)

/-- The principal model summed over the cells of the square-root level. -/
noncomputable def signedModel2 (n : ℕ) : ℂ :=
  ∑ i ∈ GoldbachGRHArcs.centers (Q2 n),
    ∫ t in GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H2 n) i,
      GoldbachGRHModel.model n i t ^ 2 * GoldbachFourthMoment.phase (-(n : ℝ) * t)

/-- The sum over pairs with nonzero shift. -/
noncomputable def offdiagSum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter (fun p => p.1 + p.2 ≠ n),
    ((GoldbachFourthMoment.primeWeight p.1 * GoldbachFourthMoment.primeWeight p.2 : ℝ) : ℂ) *
      GoldbachFourthMoment.phase (((p.1 : ℝ) + (p.2 : ℝ) - (n : ℝ)) * t)

/-- The weighted number of representations, the zero shift. -/
noncomputable def diagMass (n : ℕ) : ℝ :=
  ∑ p ∈ ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter (fun p => p.1 + p.2 = n),
    GoldbachFourthMoment.primeWeight p.1 * GoldbachFourthMoment.primeWeight p.2

/-- The sum over pairs with nonzero even shift. -/
noncomputable def evenSum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
      (fun p => (p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ) ≠ 0 ∧ Even ((p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ))),
    ((GoldbachFourthMoment.primeWeight p.1 * GoldbachFourthMoment.primeWeight p.2 : ℝ) : ℂ) *
      GoldbachFourthMoment.phase (((p.1 : ℝ) + (p.2 : ℝ) - (n : ℝ)) * t)

/-! ### Part I. Contour shift to a line right of the critical line -/

theorem contourLog_line_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ : ℝ)
    (hσ : 1 / 2 < σ) (hσ1 : σ < 1) :
    Continuous (fun t : ℝ => Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  let z (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hcz : Continuous z := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hzr (t : ℝ) : (z t).re = σ := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hnz (t : ℝ) : Goldbach.regularizedL χ (z t) ≠ 0 := by
    intro hz
    have h := Goldbach.regularizedL_zero_line χ grh (by rw [hzr]; linarith) hz
    rw [hzr] at h
    linarith
  have ho (t : ℝ) : z t - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hh := congrArg Complex.re h
    rw [hzr, Complex.one_re] at hh
    linarith
  apply continuous_iff_continuousAt.mpr
  intro t
  have hF : AnalyticAt ℂ (Goldbach.regularizedL χ) (z t) :=
    Goldbach.analytic_regularizedL χ (z t) (Set.mem_univ _)
  have hLog : AnalyticAt ℂ (logDeriv (Goldbach.regularizedL χ)) (z t) := by
    simpa only [logDeriv, Pi.div_apply] using hF.deriv.div hF (hnz t)
  have hDen : AnalyticAt ℂ (fun w : ℂ => w - 1) (z t) := analyticAt_id.sub analyticAt_const
  have hFlag : AnalyticAt ℂ (fun _ : ℂ => Goldbach.principalFlag χ) (z t) := analyticAt_const
  have hPole : AnalyticAt ℂ (fun w : ℂ => Goldbach.principalFlag χ / (w - 1)) (z t) :=
    hFlag.div hDen (ho t)
  have hContour : AnalyticAt ℂ (Goldbach.contourLog χ) (z t) := hLog.neg.add hPole
  exact hContour.continuousAt.comp (hcz.continuousAt : ContinuousAt z t)

theorem contourLog_strip_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ₀ σ t : ℝ),
      1 / 2 < σ₀ → σ₀ ≤ σ → σ ≤ 2 → (σ ≤ 3 / 4 ∨ 1 ≤ |t|) →
      ‖Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * Goldbach.logHeight q t / (σ₀ - 1 / 2) := by
  obtain ⟨C, hC, hLog⟩ := Goldbach.uniform_dirichlet_log_control
  refine ⟨5 / 2 * C + 6, by positivity, ?_⟩
  intro q _ χ σ₀ σ t h0 h1 h2 h3
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hzr : z.re = σ := by simp [z]
  have hzi : z.im = t := by simp [z]
  have hd : 0 < σ₀ - 1 / 2 := by linarith
  have hDist (ρ : ℂ) (hρ : 0 < ρ.re) (hZ : Goldbach.regularizedL χ ρ = 0) :
      σ₀ - 1 / 2 ≤ ‖z - ρ‖ := by
    have h := Complex.re_le_norm (z - ρ)
    rw [Complex.sub_re, Goldbach.regularizedL_zero_line χ grh hρ hZ, hzr] at h
    linarith
  have hld := hLog q χ σ t (σ₀ - 1 / 2) ⟨by linarith, h2⟩ hd hDist
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hPole : (1 / 4 : ℝ) ≤ ‖z - 1‖ := by
    rcases h3 with h | h
    · have h' := Complex.re_le_norm (1 - z)
      rw [Complex.sub_re, Complex.one_re, hzr, norm_sub_rev] at h'
      linarith
    · have h' := Complex.abs_im_le_norm (z - 1)
      rw [Complex.sub_im, Complex.one_im, hzi, sub_zero] at h'
      linarith
  have hpd : ‖Goldbach.principalFlag χ / (z - 1)‖ ≤ 4 := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (Goldbach.principalFlag χ)]
  have hl := Goldbach.logHeight_ge_one q t
  have hinv : 1 + (σ₀ - 1 / 2)⁻¹ ≤ (5 / 2) / (σ₀ - 1 / 2) := by
    rw [le_div_iff₀ hd, add_mul, inv_mul_cancel₀ hd.ne']
    linarith
  have h4 : (4 : ℝ) ≤ 6 * Goldbach.logHeight q t / (σ₀ - 1 / 2) := by
    rw [le_div_iff₀ hd]
    linarith
  calc
    _ ≤ ‖logDeriv (Goldbach.regularizedL χ) z‖ + ‖Goldbach.principalFlag χ / (z - 1)‖ := by
      simpa only [Goldbach.contourLog, norm_neg, z] using
        norm_add_le (-logDeriv (Goldbach.regularizedL χ) z) (Goldbach.principalFlag χ / (z - 1))
    _ ≤ C * Goldbach.logHeight q t * (1 + (σ₀ - 1 / 2)⁻¹) + 4 := (add_le_add hld hpd)
    _ ≤ C * Goldbach.logHeight q t * ((5 / 2) / (σ₀ - 1 / 2)) +
        6 * Goldbach.logHeight q t / (σ₀ - 1 / 2) := (add_le_add
          (mul_le_mul_of_nonneg_left hinv (mul_nonneg hC.le (zero_le_one.trans hl))) h4)
    _ = _ := by ring

theorem line_integrand_integrable_aux1 (q : ℕ) [NeZero q] (t : ℝ) :
    Goldbach.logHeight q t ≤
      2 * (32 * (q : ℝ) ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h1 : (2 + |t|) ^ 2 ≤ 8 * (1 + t ^ 2) := by
    nlinarith [sq_nonneg (|t| - 2), sq_abs t, sq_nonneg t]
  have hu : 0 < 2 * (q : ℝ) * (2 + |t|) := by positivity
  have h2 : (2 * (q : ℝ) * (2 + |t|)) ^ 2 ≤ 32 * (q : ℝ) ^ 2 * (1 + t ^ 2) := by
    calc (2 * (q : ℝ) * (2 + |t|)) ^ 2 = 4 * (q : ℝ) ^ 2 * (2 + |t|) ^ 2 := by ring
      _ ≤ 4 * (q : ℝ) ^ 2 * (8 * (1 + t ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have h3 := Real.log_le_log (pow_pos hu 2) h2
  rw [Real.log_pow] at h3
  have h4 := Real.log_le_rpow_div (x := 32 * (q : ℝ) ^ 2 * (1 + t ^ 2)) (ε := 1 / 4)
    (by positivity) (by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity)] at h4
  have h5 : (32 * (q : ℝ) ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2) ^ (1 / 4 : ℝ) / (1 / 4) =
      4 * ((32 * (q : ℝ) ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2) ^ (1 / 4 : ℝ)) := by ring
  rw [h5] at h4
  unfold Goldbach.logHeight
  push_cast at h3
  linarith

theorem line_integrand_integrable_aux2 (x h σ t : ℝ) (hx : 0 < x) (hh : 0 < h)
    (hσ : 1 / 2 < σ) :
    ‖GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * ((x + h) ^ (σ + 1) + x ^ (σ + 1)) / (h * (1 + t ^ 2)) := by
  have hA : 0 ≤ (x + h) ^ (σ + 1) + x ^ (σ + 1) := by positivity
  have hzRe : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have hzIm : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  have hz2 : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hzRe, hzIm]
    ring
  have hz3 : ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero,
      hzRe, hzIm]
    ring
  have hn : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hz2, hz3]
    nlinarith
  have hs : (1 + t ^ 2) / 4 ≤ σ ^ 2 + t ^ 2 := by
    nlinarith [sq_nonneg t, mul_pos (sub_pos.mpr hσ) (sub_pos.mpr hσ)]
  have hden : h * (1 + t ^ 2) / 4 ≤
      h * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ * ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
    calc h * (1 + t ^ 2) / 4 = h * ((1 + t ^ 2) / 4) := by ring
      _ ≤ h * (σ ^ 2 + t ^ 2) := mul_le_mul_of_nonneg_left hs hh.le
      _ = h * (‖(σ : ℂ) + (t : ℂ) * Complex.I‖ * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) := by
        rw [← hz2, pow_two]
      _ ≤ h * (‖(σ : ℂ) + (t : ℂ) * Complex.I‖ * ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) hh.le
      _ = _ := by ring
  have hk := GoldbachSmoothing.norm_kernel_le_tail hx hh (s := (σ : ℂ) + (t : ℂ) * Complex.I)
  rw [hzRe] at hk
  calc _ ≤ _ := hk
    _ ≤ ((x + h) ^ (σ + 1) + x ^ (σ + 1)) / (h * (1 + t ^ 2) / 4) :=
      div_le_div_of_nonneg_left hA (by positivity) hden
    _ = _ := by field_simp

theorem line_integrand_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ x h : ℝ)
    (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 3 / 4) (hx : 0 < x) (hh : 0 < h) :
    Integrable (fun t : ℝ => Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
      GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨C, hC, hb⟩ := contourLog_strip_bound
  have hd : 0 < σ - 1 / 2 := by linarith
  have hk : Integrable (fun t : ℝ =>
      GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    GoldbachSmoothing.kernel_verticalIntegrable hx hh (by linarith)
  have hdom := (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2)
    (by rw [Module.finrank_self]; norm_num)).const_mul
    (C / (σ - 1 / 2) * (2 * (32 * (q : ℝ) ^ 2) ^ (1 / 4 : ℝ)) *
      (4 * ((x + h) ^ (σ + 1) + x ^ (σ + 1)) / h))
  refine hdom.mono' ((contourLog_line_continuous χ σ hσ (by linarith)).aestronglyMeasurable.mul
    hk.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  have hw : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hpw : ((1 : ℝ) + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) =
      (1 + t ^ 2) ^ (1 / 4 : ℝ) / (1 + t ^ 2) := by
    rw [Real.norm_eq_abs, sq_abs, show (-(3 / 2 : ℝ) / 2) = 1 / 4 - 1 by norm_num,
      Real.rpow_sub hw, Real.rpow_one]
  have hc := hb q χ σ σ t hσ le_rfl (by linarith) (Or.inl hσ1)
  have hl := line_integrand_integrable_aux1 q t
  have hkb := line_integrand_integrable_aux2 x h σ t hx hh hσ
  have hA : 0 ≤ (x + h) ^ (σ + 1) + x ^ (σ + 1) := by positivity
  rw [norm_mul, hpw]
  calc ‖Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
        ‖GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ (C * (2 * (32 * (q : ℝ) ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2) ^ (1 / 4 : ℝ)) /
          (σ - 1 / 2)) * (4 * ((x + h) ^ (σ + 1) + x ^ (σ + 1)) / (h * (1 + t ^ 2))) := by
        refine mul_le_mul (hc.trans ?_) hkb (norm_nonneg _) (by positivity)
        gcongr
    _ = _ := by field_simp

theorem smoothed_contour_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ x h : ℝ)
    (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 3 / 4) (hx : 2 ≤ x) (hh : 0 < h) :
    (∑' k : ℕ, GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff x h k) -
        Goldbach.principalFlag χ * GoldbachSmoothing.kernel x h 1 =
      (1 / (2 * Real.pi)) • ∫ t : ℝ, Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  classical
  obtain ⟨C, hC, hB⟩ := contourLog_strip_bound
  have hx0 : 0 < x := by linarith
  have hd0 : 0 < σ - 1 / 2 := by linarith
  have hq : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  let K := GoldbachSmoothing.kernel x h
  let F := Goldbach.regularizedL χ
  let δ := Goldbach.principalFlag χ
  let G (z : ℂ) : ℂ := Goldbach.contourLog χ z * K z
  let left (t : ℝ) : ℂ := G ((σ : ℂ) + (t : ℂ) * Complex.I)
  let right (t : ℝ) : ℂ :=
    (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * Complex.I)) *
      K (2 + (t : ℂ) * Complex.I)
  let horizontal (u : ℝ) : ℂ := ∫ s : ℝ in σ..2, G ((s : ℂ) + (u : ℂ) * Complex.I)
  let lo (n : ℕ) : ℝ := -((n : ℝ) + 1)
  let up (n : ℕ) : ℝ := (n : ℝ) + 1
  have hRight (t : ℝ) : G (2 + (t : ℂ) * Complex.I) = right t := by
    let s : ℂ := 2 + (t : ℂ) * Complex.I
    have hsr : s.re = 2 := by simp [s]
    have hne : s ≠ 1 := by
      intro hs
      have e := congrArg Complex.re hs
      rw [hsr, Complex.one_re] at e
      norm_num at e
    have hLne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne)
      (by rw [hsr]; norm_num)
    change (-logDeriv F s + δ / (s - 1)) * K s =
      (-logDeriv (DirichletCharacter.LFunction χ) s) * K s
    rw [Goldbach.logDeriv_regularizedL_eq χ hne hLne]
    ring
  have hRint : Integrable right := GoldbachSmoothing.integrable_twist_vertical χ hx0 hh
  have hLint : Integrable left := line_integrand_integrable χ σ x h hσ hσ1 hx0 hh
  have hup : Tendsto up atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hlo : Tendsto lo atTop atBot := tendsto_neg_atTop_atBot.comp hup
  have hup1 (n : ℕ) : 1 ≤ |up n| := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : up n ≤ |up n| := le_abs_self _
    have h2 : up n = (n : ℝ) + 1 := rfl
    linarith
  have hlo1 (n : ℕ) : 1 ≤ |lo n| := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : -lo n ≤ |lo n| := neg_le_abs _
    have h2 : lo n = -((n : ℝ) + 1) := rfl
    linarith
  have hHor (u : ℕ → ℝ) (hu1 : ∀ n, 1 ≤ |u n|) (hu : Tendsto (fun n => |u n|) atTop atTop) :
      Tendsto (fun n => horizontal (u n)) atTop (nhds 0) := by
    refine Goldbach.tendsto_horizontal_kernel_integral_zero hx hh (by linarith) hq
      (A := C / (σ - 1 / 2)) (div_pos hC hd0).le (Goldbach.contourLog χ) u hu
      (Eventually.of_forall fun n s hs => ?_)
    have hb := hB q χ σ s (u n) hσ hs.1 hs.2 (Or.inr (hu1 n))
    have h1 := Goldbach.logHeight_ge_one q (u n)
    have h2 : Goldbach.logHeight q (u n) ≤ Goldbach.logHeight q (u n) ^ 2 := by nlinarith
    have h3 : Goldbach.logHeight q (u n) = Real.log (2 * (q : ℝ) * (2 + |u n|)) := rfl
    rw [← h3]
    calc _ ≤ C * Goldbach.logHeight q (u n) / (σ - 1 / 2) := hb
      _ = C / (σ - 1 / 2) * Goldbach.logHeight q (u n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_pos hC hd0).le
  have hRect (c d : ℝ) (hc : c < 0) (hd : 0 < d) : (∫ t : ℝ in c..d, right t) =
      (∫ t : ℝ in c..d, left t) + (2 * Real.pi) • (δ * K 1) +
        Complex.I * (horizontal c - horizontal d) := by
    have hFa : AnalyticOnNhd ℂ F (Complex.reProdIm (Set.Icc σ 2) (Set.Icc c d)) :=
      (Goldbach.analytic_regularizedL χ).mono (Set.subset_univ _)
    have hKa : AnalyticOnNhd ℂ K (Complex.reProdIm (Set.Icc σ 2) (Set.Icc c d)) := by
      refine (GoldbachSmoothing.kernel_analytic hx0 hh).mono ?_
      intro z hz
      exact (by linarith : (0 : ℝ) < σ).trans_le hz.1.1
    have hr := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul F K ∅ δ
      (by linarith) (by norm_num) hc hd hFa hKa
      (fun z hz => ⟨fun hz0 => by
        have hre : σ ≤ z.re := hz.1.1
        have h12 := Goldbach.regularizedL_zero_line χ grh (by linarith) hz0
        linarith, fun hz0 => absurd hz0 (Finset.notMem_empty z)⟩)
      (fun z hz => absurd hz (Finset.notMem_empty z))
      (fun z _ => Goldbach.regularizedL_analyticOrder_ne_top χ z)
      (Goldbach.regularizedL_ne_zero_at_one χ)
    have hr' := Goldbach.right_vertical_integral_of_rect hr
    change (∫ t : ℝ in c..d, G (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) = _ at hr'
    have hI : (∫ t : ℝ in c..d, G (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ in c..d, right t := by
      simp only [Complex.ofReal_ofNat, hRight]
    rw [hI] at hr'
    simpa only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, left, horizontal,
      Finset.sum_empty, sub_zero, G, Goldbach.contourLog] using hr'
  have hR := intervalIntegral_tendsto_integral hRint hlo hup
  have hL := intervalIntegral_tendsto_integral hLint hlo hup
  have hErr : Tendsto (fun n : ℕ => Complex.I * (horizontal (lo n) - horizontal (up n))) atTop
      (nhds 0) := by
    simpa only [sub_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => Complex.I) atTop (nhds Complex.I)).mul
        ((hHor lo hlo1 (tendsto_abs_atBot_atTop.comp hlo)).sub
          (hHor up hup1 (tendsto_abs_atTop_atTop.comp hup)))
  have hlim : Tendsto (fun n : ℕ => (∫ t : ℝ in lo n..up n, left t) +
      (2 * Real.pi) • (δ * K 1) + Complex.I * (horizontal (lo n) - horizontal (up n))) atTop
      (nhds ((∫ t : ℝ, left t) + (2 * Real.pi) • (δ * K 1) + 0)) :=
    (hL.add tendsto_const_nhds).add hErr
  have hlo0 (n : ℕ) : lo n < 0 := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : lo n = -((n : ℝ) + 1) := rfl
    linarith
  have hup0 (n : ℕ) : 0 < up n := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : up n = (n : ℝ) + 1 := rfl
    linarith
  have hEq : (∫ t : ℝ, right t) = (∫ t : ℝ, left t) + (2 * Real.pi) • (δ * K 1) + 0 :=
    tendsto_nhds_unique (hR.congr fun n => hRect (lo n) (up n) (hlo0 n) (hup0 n)) hlim
  rw [GoldbachSmoothing.smoothed_twist_eq_vertical χ hx0 hh]
  change (1 / (2 * Real.pi)) • (∫ t : ℝ, right t) - δ * K 1 =
    (1 / (2 * Real.pi)) • ∫ t : ℝ, left t
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [hEq, add_zero, smul_add, smul_smul, one_div_mul_cancel hpi, one_smul, add_sub_cancel_right]

theorem kernel_scale (x η : ℝ) (hx : 0 < x) (hη : 0 < η) (s : ℂ) :
    GoldbachSmoothing.kernel x (η * x) s = (x : ℂ) ^ s * GoldbachSmoothing.kernel 1 η s := by
  unfold GoldbachSmoothing.kernel
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h1 : ((x + η * x : ℝ) : ℂ) ^ (s + 1) =
      (x : ℂ) ^ (s + 1) * ((1 + η : ℝ) : ℂ) ^ (s + 1) := by
    rw [show x + η * x = x * (1 + η) by ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hx.le (by positivity)]
  have h2 : (x : ℂ) ^ (s + 1) = (x : ℂ) ^ s * (x : ℂ) := by
    rw [Complex.cpow_add _ _ hx0, Complex.cpow_one]
  rw [h1, h2]
  simp only [Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_mul]
  by_cases hs : s = 0
  · subst hs; simp
  by_cases hs1 : s + 1 = 0
  · simp [hs1]
  have hη0 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  field_simp

theorem lineG_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ : ℝ)
    (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 3 / 4) (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1) :
    Continuous (lineG χ σ η θ) := by
  have _ := hθ
  have hz : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have h1 := contourLog_line_continuous χ σ hσ (by linarith)
  have h2 : Continuous (fun t : ℝ =>
      GoldbachSmoothing.kernel 1 η ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    have ha := (GoldbachSmoothing.kernel_analytic (x := 1) (h := η) one_pos hη).continuousOn
    refine ha.comp_continuous hz (fun t => ?_)
    have hr : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
    show 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re
    rw [hr]
    linarith
  have hb : ((1 - θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h3 : Continuous (fun t : ℝ =>
      (1 : ℂ) - ((1 - θ : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    simp_rw [Complex.cpow_def_of_ne_zero hb]
    exact continuous_const.sub (continuous_const.mul hz).cexp
  exact ((h1.mul h2).mul h3).congr (fun t => rfl)

theorem lineG_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ : ℝ)
    (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 3 / 4) (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1) :
    Integrable (lineG χ σ η θ) := by
  have h1 : (0 : ℝ) < 1 - θ := by linarith
  have hi := line_integrand_integrable χ σ 1 η hσ hσ1 one_pos hη
  have hs : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc : Continuous (fun t : ℝ =>
      (1 : ℂ) - ((1 - θ : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_const.sub (hs.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr h1.ne')))
  have hb : ∀ t : ℝ,
      ‖(1 : ℂ) - ((1 - θ : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 := by
    intro t
    have h2 : ‖((1 - θ : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos h1]
      have h3 : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
      rw [h3]
      exact Real.rpow_le_one h1.le (by linarith) (by linarith)
    calc _ ≤ ‖(1 : ℂ)‖ + ‖((1 - θ : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
          norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  exact hi.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hb)

theorem lineG_norm_le_aux1 (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖1 - ((1 - θ : ℝ) : ℂ) ^ s‖ ≤ 2 ∧ ‖1 - ((1 - θ : ℝ) : ℂ) ^ s‖ ≤ 4 * θ * ‖s‖ := by
  have h1 : (0 : ℝ) < 1 - θ := by linarith
  have hn : ‖((1 - θ : ℝ) : ℂ) ^ s‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos h1]
    exact Real.rpow_le_one h1.le (by linarith) hs
  have h2 : ‖1 - ((1 - θ : ℝ) : ℂ) ^ s‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) (((1 - θ : ℝ) : ℂ) ^ s)
    rw [norm_one] at h
    linarith
  refine ⟨h2, ?_⟩
  have hlog : |Real.log (1 - θ)| ≤ 2 * θ := by
    have ha : Real.log (1 - θ) ≤ 0 := Real.log_nonpos h1.le (by linarith)
    have hb := Real.one_sub_inv_le_log_of_pos h1
    have hc : (1 - θ)⁻¹ ≤ 1 + 2 * θ := by
      rw [inv_le_iff_one_le_mul₀ h1]
      nlinarith [mul_nonneg hθ.le (sub_nonneg.mpr hθ1)]
    rw [abs_of_nonpos ha]
    linarith
  have hcp : ((1 - θ : ℝ) : ℂ) ^ s = Complex.exp (((Real.log (1 - θ) : ℝ) : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1.ne'), Complex.ofReal_log h1.le]
  have hwn : ‖((Real.log (1 - θ) : ℝ) : ℂ) * s‖ ≤ 2 * θ * ‖s‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hlog (norm_nonneg _)
  by_cases hw1 : ‖((Real.log (1 - θ) : ℝ) : ℂ) * s‖ ≤ 1
  · have h3 := Complex.norm_exp_sub_one_le hw1
    rw [hcp, norm_sub_rev]
    linarith
  · rw [not_le] at hw1
    linarith

theorem lineG_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ t : ℝ),
      1 / 2 < σ → σ ≤ 3 / 4 → 0 < η → η ≤ 1 → 0 < θ → θ ≤ 1 / 2 →
      ‖lineG χ σ η θ t‖ ≤
        C * Goldbach.logHeight q t / (σ - 1 / 2) * (θ / (1 + θ * |t|)) := by
  obtain ⟨C0, hC0, hb⟩ := contourLog_strip_bound
  refine ⟨16 * C0, by positivity, ?_⟩
  intro q _ χ σ η θ t hσ hσ1 hη hη1 hθ hθ1
  have hd : 0 < σ - 1 / 2 := by linarith
  have hL := Goldbach.logHeight_ge_one q t
  have h1 := hb q χ σ σ t hσ le_rfl (by linarith) (Or.inl hσ1)
  unfold lineG
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (σ : ℂ) + (t : ℂ) * Complex.I := ⟨_, rfl⟩
  rw [← hs] at h1 ⊢
  have hre : s.re = σ := by simp [hs]
  have him : s.im = t := by simp [hs]
  have hsσ : σ ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    rw [hre] at h
    exact (le_abs_self σ).trans h
  have hst : |t| ≤ ‖s‖ := by
    have h := Complex.abs_im_le_norm s
    rwa [him] at h
  have hs0 : 0 < ‖s‖ := by linarith
  have h2 : ‖GoldbachSmoothing.kernel 1 η s‖ ≤ 2 / ‖s‖ := by
    have h := GoldbachSmoothing.norm_kernel_le (x := 1) (h := η) one_pos hη (s := s)
      (by rw [hre]; linarith)
    rw [hre] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ hs0.le)
    calc (1 + η) ^ σ ≤ (1 + η) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 + η := Real.rpow_one _
      _ ≤ 2 := by linarith
  obtain ⟨h3, h4⟩ := lineG_norm_le_aux1 θ hθ hθ1 s (by rw [hre]; linarith)
  have hθt : 0 ≤ θ * |t| := mul_nonneg hθ.le (abs_nonneg t)
  have hden : 0 < 1 + θ * |t| := by linarith
  have h5 : ‖GoldbachSmoothing.kernel 1 η s‖ * ‖1 - ((1 - θ : ℝ) : ℂ) ^ s‖ ≤
      16 * (θ / (1 + θ * |t|)) := by
    by_cases hc : θ * |t| ≤ 1
    · calc _ ≤ 2 / ‖s‖ * (4 * θ * ‖s‖) :=
            mul_le_mul h2 h4 (norm_nonneg _) (div_nonneg (by norm_num) hs0.le)
        _ = 8 * θ := by
            rw [div_mul_eq_mul_div, div_eq_iff hs0.ne']
            ring
        _ ≤ 16 * (θ / (1 + θ * |t|)) := by
            rw [← mul_div_assoc, le_div_iff₀ hden]
            nlinarith [mul_nonneg hθ.le (sub_nonneg.mpr hc)]
    · rw [not_le] at hc
      have ht0 : 0 < |t| := by
        rcases (abs_nonneg t).lt_or_eq with h | h
        · exact h
        · rw [← h] at hc
          linarith
      calc _ ≤ 2 / ‖s‖ * 2 :=
            mul_le_mul h2 h3 (norm_nonneg _) (div_nonneg (by norm_num) hs0.le)
        _ ≤ 2 / |t| * 2 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) ht0 hst)
              (by norm_num)
        _ = 4 / |t| := by ring
        _ ≤ 16 * (θ / (1 + θ * |t|)) := by
            rw [← mul_div_assoc, div_le_div_iff₀ ht0 hden]
            nlinarith
  have hA : 0 ≤ C0 * Goldbach.logHeight q t / (σ - 1 / 2) :=
    div_nonneg (mul_nonneg hC0.le (by linarith)) hd.le
  rw [norm_mul, norm_mul, mul_assoc]
  calc _ ≤ (C0 * Goldbach.logHeight q t / (σ - 1 / 2)) * (16 * (θ / (1 + θ * |t|))) :=
        mul_le_mul h1 h5 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hA
    _ = _ := by ring

theorem logHeight_weight_integral_aux1 (y : ℝ) (hy : 0 ≤ y) :
    ∃ a : ℝ, 1 ≤ a ∧ a ^ 4 = 1 + y ∧ 1 + Real.log (1 + y) ≤ 4 * a := by
  have h1 : (1 : ℝ) ≤ (1 + y) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
  have h4 : ((1 + y) ^ ((1 : ℝ) / 4)) ^ 4 = 1 + y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 + y) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← ha] at h1 h4
  refine ⟨a, h1, h4, ?_⟩
  have h := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h1)
  rw [← h4, Real.log_pow]
  push_cast
  linarith

theorem logHeight_weight_integral_aux2 (q : ℕ) [NeZero q] (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (t : ℝ) :
    (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2 ≤
      16 * (Real.log (4 * (q : ℝ) / θ)) ^ 2 * θ ^ 2 *
        (1 + ‖θ * t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq0 : (0 : ℝ) < q := by linarith
  have hy : 0 ≤ θ * |t| := by positivity
  obtain ⟨a, ha1, ha4, hal⟩ := logHeight_weight_integral_aux1 (θ * |t|) hy
  have ha : 0 < a := by linarith
  have hQ : (8 : ℝ) ≤ 4 * (q : ℝ) / θ := by
    rw [le_div_iff₀ hθ]; linarith
  have hL : 1 ≤ Real.log (4 * (q : ℝ) / θ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlu : 0 ≤ Real.log (1 + θ * |t|) := Real.log_nonneg (by linarith)
  have hA1 : 1 ≤ Goldbach.logHeight q t := Goldbach.logHeight_ge_one q t
  have hA : Goldbach.logHeight q t ≤
      Real.log (4 * (q : ℝ) / θ) + Real.log (1 + θ * |t|) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    unfold Goldbach.logHeight
    apply Real.log_le_log (by positivity)
    have h1 : 4 * (q : ℝ) / θ * (1 + θ * |t|) = 4 * q / θ + 4 * q * |t| := by field_simp
    rw [h1]
    have h2 : 4 * (q : ℝ) ≤ 4 * q / θ := by
      rw [le_div_iff₀ hθ]
      nlinarith [mul_nonneg hq0.le (by linarith : (0 : ℝ) ≤ 1 / 2 - θ)]
    nlinarith [mul_nonneg hq0.le (abs_nonneg t)]
  have hA2 : Goldbach.logHeight q t ≤ Real.log (4 * (q : ℝ) / θ) * (4 * a) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log (4 * (q : ℝ) / θ)) (sub_nonneg.2 hal),
      mul_nonneg (sub_nonneg.2 hL) hlu]
  have hw : (a ^ 6)⁻¹ ≤ (1 + ‖θ * t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
    have h8 : 1 + ‖θ * t‖ ^ 2 ≤ a ^ 8 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hθ, show a ^ 8 = (a ^ 4) ^ 2 by ring, ha4]
      nlinarith
    have h6 : (a ^ 8) ^ (-(3 / 2 : ℝ) / 2) = (a ^ 6)⁻¹ := by
      rw [← Real.rpow_natCast a 8, ← Real.rpow_mul ha.le, ← Real.rpow_natCast a 6,
        ← Real.rpow_neg ha.le]
      congr 1
      norm_num
    rw [← h6]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h8 (by norm_num)
  have hA0 : 0 ≤ Goldbach.logHeight q t := by linarith
  have hsq : Goldbach.logHeight q t ^ 2 ≤ (Real.log (4 * (q : ℝ) / θ) * (4 * a)) ^ 2 :=
    pow_le_pow_left₀ hA0 hA2 2
  have ha0 : a ≠ 0 := ha.ne'
  rw [← ha4]
  calc (Goldbach.logHeight q t * (θ / a ^ 4)) ^ 2
      = Goldbach.logHeight q t ^ 2 * (θ ^ 2 / a ^ 8) := by ring
    _ ≤ (Real.log (4 * (q : ℝ) / θ) * (4 * a)) ^ 2 * (θ ^ 2 / a ^ 8) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = 16 * (Real.log (4 * (q : ℝ) / θ)) ^ 2 * θ ^ 2 * (a ^ 6)⁻¹ := by
        field_simp
        norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

theorem logHeight_weight_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (θ : ℝ), 0 < θ → θ ≤ 1 / 2 →
      Integrable (fun t : ℝ => (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2) ∧
      ∫ t : ℝ, (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2 ≤
        C * θ * (Real.log (4 * (q : ℝ) / θ)) ^ 2 := by
  have hg : Integrable (fun x : ℝ => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by rw [Module.finrank_self]; norm_num)
  have hI : 0 ≤ ∫ x : ℝ, ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) :=
    integral_nonneg fun x => by positivity
  refine ⟨16 * (∫ x : ℝ, ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) + 1, by linarith, ?_⟩
  intro q _ θ hθ hθ1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hdom : Integrable (fun t : ℝ => 16 * (Real.log (4 * (q : ℝ) / θ)) ^ 2 * θ ^ 2 *
      (1 + ‖θ * t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) := (hg.comp_mul_left' hθ.ne').const_mul _
  have hpt := logHeight_weight_integral_aux2 q θ hθ hθ1
  have hcont : Continuous (fun t : ℝ => (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2) := by
    unfold Goldbach.logHeight
    have h1 : Continuous (fun t : ℝ => Real.log (2 * (q : ℝ) * (2 + |t|))) :=
      Continuous.log (by fun_prop) (fun t => by positivity)
    have h3 : Continuous (fun t : ℝ => 1 + θ * |t|) := by fun_prop
    have h2 : Continuous (fun t : ℝ => θ / (1 + θ * |t|)) :=
      continuous_const.div h3 (fun t => (by positivity : (0 : ℝ) < 1 + θ * |t|).ne')
    exact (h1.mul h2).pow 2
  have hint : Integrable (fun t : ℝ => (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2) := by
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt t
  have hsc : ∫ t : ℝ, (1 + ‖θ * t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) =
      |θ⁻¹| • ∫ x : ℝ, ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) :=
    MeasureTheory.Measure.integral_comp_mul_left
      (fun x : ℝ => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) θ
  refine ⟨hint, ?_⟩
  calc ∫ t : ℝ, (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2
      ≤ ∫ t : ℝ, 16 * (Real.log (4 * (q : ℝ) / θ)) ^ 2 * θ ^ 2 *
          (1 + ‖θ * t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := integral_mono hint hdom hpt
    _ = 16 * (∫ x : ℝ, ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) * θ *
          (Real.log (4 * (q : ℝ) / θ)) ^ 2 := by
        rw [integral_const_mul, hsc, smul_eq_mul, abs_of_pos (inv_pos.2 hθ)]
        field_simp
    _ ≤ _ := by
        nlinarith [mul_nonneg hθ.le (sq_nonneg (Real.log (4 * (q : ℝ) / θ)))]

theorem lineG_sq_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ : ℝ),
      1 / 2 < σ → σ ≤ 3 / 4 → 0 < η → η ≤ 1 → 0 < θ → θ ≤ 1 / 2 →
      Integrable (fun t : ℝ => ‖lineG χ σ η θ t‖ ^ 2) ∧
      ∫ t : ℝ, ‖lineG χ σ η θ t‖ ^ 2 ≤
        C * θ * (Real.log (4 * (q : ℝ) / θ)) ^ 2 / (σ - 1 / 2) ^ 2 := by
  obtain ⟨C1, hC1, hn⟩ := lineG_norm_le
  obtain ⟨C2, hC2, hw⟩ := logHeight_weight_integral
  refine ⟨C1 ^ 2 * C2, by positivity, ?_⟩
  intro q _ χ σ η θ hσ hσ1 hη hη1 hθ hθ1
  obtain ⟨hwi, hwb⟩ := hw q θ hθ hθ1
  have hd : 0 < σ - 1 / 2 := by linarith
  have hpt : ∀ t : ℝ, ‖lineG χ σ η θ t‖ ^ 2 ≤
      (C1 / (σ - 1 / 2)) ^ 2 * (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2 := by
    intro t
    have h := hn q χ σ η θ t hσ hσ1 hη hη1 hθ hθ1
    have h' : ‖lineG χ σ η θ t‖ ≤
        (C1 / (σ - 1 / 2)) * (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) := by
      calc _ ≤ _ := h
        _ = _ := by ring
    calc _ ≤ ((C1 / (σ - 1 / 2)) * (Goldbach.logHeight q t * (θ / (1 + θ * |t|)))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h' 2
      _ = _ := by ring
  have hcont := lineG_continuous χ σ η θ hσ hσ1 hη hθ (by linarith)
  have hdom : Integrable (fun t : ℝ => (C1 / (σ - 1 / 2)) ^ 2 *
      (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2) := hwi.const_mul _
  have hint : Integrable (fun t : ℝ => ‖lineG χ σ η θ t‖ ^ 2) := by
    refine hdom.mono' (hcont.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt t
  refine ⟨hint, ?_⟩
  calc ∫ t : ℝ, ‖lineG χ σ η θ t‖ ^ 2
      ≤ ∫ t : ℝ, (C1 / (σ - 1 / 2)) ^ 2 *
          (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2 := integral_mono hint hdom hpt
    _ = (C1 / (σ - 1 / 2)) ^ 2 *
          ∫ t : ℝ, (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2 := integral_const_mul _ _
    _ ≤ (C1 / (σ - 1 / 2)) ^ 2 * (C2 * θ * (Real.log (4 * (q : ℝ) / θ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hwb (by positivity)
    _ = _ := by
        rw [div_pow]
        field_simp

theorem smErr_diff_eq_fourier {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ u : ℝ)
    (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 3 / 4) (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hu : 2 ≤ (1 - θ) * Real.exp u) :
    smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u) =
      ((1 / (2 * Real.pi) * Real.exp (σ * u) : ℝ) : ℂ) * fourierLine (lineG χ σ η θ) u := by
  have he : 0 < Real.exp u := Real.exp_pos u
  have h1 : 0 < 1 - θ := by linarith
  have hx : 0 < (1 - θ) * Real.exp u := mul_pos h1 he
  have hx2 : 2 ≤ Real.exp u := by nlinarith [mul_pos hθ he]
  have hI1 := line_integrand_integrable χ σ (Real.exp u) (η * Real.exp u) hσ hσ1 he (mul_pos hη he)
  have hI2 := line_integrand_integrable χ σ ((1 - θ) * Real.exp u) (η * ((1 - θ) * Real.exp u))
    hσ hσ1 hx (mul_pos hη hx)
  have hpt : ∀ t : ℝ, Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        GoldbachSmoothing.kernel (Real.exp u) (η * Real.exp u) ((σ : ℂ) + (t : ℂ) * Complex.I) -
      Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        GoldbachSmoothing.kernel ((1 - θ) * Real.exp u) (η * ((1 - θ) * Real.exp u))
          ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ((Real.exp (σ * u) : ℝ) : ℂ) *
        (lineG χ σ η θ t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) := by
    intro t
    have hc : ((Real.exp u : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
        ((Real.exp (σ * u) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr he.ne'),
        ← Complex.ofReal_log he.le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [kernel_scale _ _ he hη, kernel_scale _ _ hx hη, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg h1.le he.le, hc]
    unfold lineG
    ring
  unfold smErr
  rw [smoothed_contour_identity χ σ (Real.exp u) (η * Real.exp u) hσ hσ1 hx2 (mul_pos hη he),
    smoothed_contour_identity χ σ ((1 - θ) * Real.exp u) (η * ((1 - θ) * Real.exp u)) hσ hσ1 hu
      (mul_pos hη hx), ← smul_sub, ← integral_sub hI1 hI2]
  unfold fourierLine
  simp_rw [hpt]
  rw [integral_const_mul, Complex.real_smul]
  push_cast
  ring

/-! ### Part I(b). A Fourier square-integral inequality by Gaussian regularisation -/

theorem gauss_fourier (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    ∫ u : ℝ, Complex.exp (Complex.I * (s : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) =
      ((gaussK ε s : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (ε : ℂ)) (by simpa using hε) (s : ℂ)
  have hL : ∀ u : ℝ, Complex.exp (Complex.I * (s : ℂ) * (u : ℂ)) *
      ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (s : ℂ) * (u : ℂ)) * Complex.exp (-(ε : ℂ) * (u : ℂ) ^ 2) := by
    intro u
    congr 1
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  simp_rw [hL]
  rw [h]
  unfold gaussK
  have hpos : (0 : ℝ) ≤ Real.pi / ε := by positivity
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Real.sqrt_eq_rpow, Complex.ofReal_cpow hpos]
  congr 1
  · push_cast
    rfl
  · congr 1
    push_cast
    ring

theorem gaussK_integral (ε : ℝ) (hε : 0 < ε) :
    Integrable (gaussK ε) ∧ ∫ s : ℝ, gaussK ε s = 2 * Real.pi := by
  have hb : (0 : ℝ) < 1 / (4 * ε) := by positivity
  have hp : (0 : ℝ) ≤ Real.pi / ε := by positivity
  have h3 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hf : gaussK ε =
      fun s : ℝ => Real.sqrt (Real.pi / ε) * Real.exp (-(1 / (4 * ε)) * s ^ 2) := by
    funext s
    simp only [gaussK]
    congr 2
    ring
  have h2 : Real.pi / ε * (Real.pi / (1 / (4 * ε))) = (2 * Real.pi) ^ 2 := by
    rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div, div_eq_iff hε.ne']
    ring
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  · rw [hf, integral_const_mul, integral_gaussian, ← Real.sqrt_mul hp, h2, Real.sqrt_sq h3]

theorem fourierLine_norm_le (G : ℝ → ℂ) (u : ℝ) :
    ‖fourierLine G u‖ ≤ ∫ t : ℝ, ‖G t‖ := by
  have h : ∀ t : ℝ, ‖G t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ = ‖G t‖ := by
    intro t
    have e : Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one]
  unfold fourierLine
  calc ‖∫ t : ℝ, G t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖
      ≤ ∫ t : ℝ, ‖G t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, ‖G t‖ := by simp_rw [h]

theorem fourierLine_continuous (G : ℝ → ℂ) (hG : Integrable G) :
    Continuous (fourierLine G) := by
  have hn : ∀ t u : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ = 1 := by
    intro t u
    have h : Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hc : ∀ u : ℝ, Continuous (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) :=
    fun u => ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp
  have hd : ∀ t : ℝ, Continuous (fun u : ℝ => G t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) :=
    fun t => continuous_const.mul (continuous_const.mul Complex.continuous_ofReal).cexp
  show Continuous (fun u : ℝ => ∫ t : ℝ, G t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)))
  refine MeasureTheory.continuous_of_dominated (bound := fun t => ‖G t‖) (fun u => ?_) (fun u => ?_)
    hG.norm ?_
  · exact hG.aestronglyMeasurable.mul (hc u).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => by rw [norm_mul, hn, mul_one])
  · exact Filter.Eventually.of_forall hd

theorem gauss_inner_swap_aux1 (G : ℝ → ℂ) (ε t u : ℝ) :
    (starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) =
      ∫ r : ℝ, (starRingEnd ℂ) (G r) *
        (Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (u : ℂ)) *
          ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) := by
  unfold fourierLine
  rw [← integral_conj, ← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  have e1 : (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))) *
      Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) =
      Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (u : ℂ)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
    ring
  simp only [map_mul]
  rw [← e1]
  ring

theorem gauss_inner_swap_aux2 (G : ℝ → ℂ) (hG : Integrable G) (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    Integrable (Function.uncurry (fun (u r : ℝ) => (starRingEnd ℂ) (G r) *
      (Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (u : ℂ)) *
        ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)))) (volume.prod volume) := by
  have h0 : Integrable (fun u : ℝ => ((Real.exp (-ε * u ^ 2) : ℝ) : ℂ)) :=
    (integrable_exp_neg_mul_sq hε).ofReal
  have hg : Integrable (fun u : ℝ => ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) := by
    simp only [neg_mul] at h0
    exact h0
  have hp := hg.mul_prod hG
  have e2 : ∀ a b : ℝ, ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
    intro a b
    rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have m1 : AEStronglyMeasurable (fun z : ℝ × ℝ => (starRingEnd ℂ) (G z.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    Complex.continuous_conj.comp_aestronglyMeasurable hG.aestronglyMeasurable.comp_snd
  have m2 : Continuous (fun z : ℝ × ℝ =>
      Complex.exp (Complex.I * ((t - z.2 : ℝ) : ℂ) * (z.1 : ℂ)) *
        ((Real.exp (-(ε * z.1 ^ 2)) : ℝ) : ℂ)) := by fun_prop
  refine hp.mono ?_ (Filter.Eventually.of_forall fun z => le_of_eq ?_)
  · exact m1.mul m2.aestronglyMeasurable
  · simp only [Function.uncurry, norm_mul, Complex.norm_conj, e2, one_mul]
    ring

theorem gauss_inner_swap (G : ℝ → ℂ) (hG : Integrable G) (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    ∫ u : ℝ, (starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) =
      (starRingEnd ℂ) (gaussSmooth G ε t) := by
  have h2 : ∀ r : ℝ, ∫ u : ℝ, (starRingEnd ℂ) (G r) *
      (Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (u : ℂ)) *
        ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) =
      (starRingEnd ℂ) (G r * ((gaussK ε (t - r) : ℝ) : ℂ)) := by
    intro r
    rw [integral_const_mul, gauss_fourier ε hε (t - r), map_mul, Complex.conj_ofReal]
  calc ∫ u : ℝ, (starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)
      = ∫ u : ℝ, ∫ r : ℝ, (starRingEnd ℂ) (G r) *
          (Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (u : ℂ)) *
            ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) :=
        integral_congr_ae (Filter.Eventually.of_forall (gauss_inner_swap_aux1 G ε t))
    _ = ∫ r : ℝ, ∫ u : ℝ, (starRingEnd ℂ) (G r) *
          (Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (u : ℂ)) *
            ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) :=
        integral_integral_swap (gauss_inner_swap_aux2 G hG ε hε t)
    _ = ∫ r : ℝ, (starRingEnd ℂ) (G r * ((gaussK ε (t - r) : ℝ) : ℂ)) :=
        integral_congr_ae (Filter.Eventually.of_forall h2)
    _ = (starRingEnd ℂ) (gaussSmooth G ε t) := by
        unfold gaussSmooth
        exact integral_conj

theorem gauss_outer_swap (G : ℝ → ℂ) (hG : Integrable G) (ε : ℝ) (hε : 0 < ε) :
    ∫ u : ℝ, ((‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) =
      ∫ t : ℝ, G t * ∫ u : ℝ, (starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) := by
  have hn : ∀ t u : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ = 1 := by
    intro t u
    have h : Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hF := fourierLine_continuous G hG
  have hint : Integrable (Function.uncurry (fun t u : ℝ => G t *
      ((starRingEnd ℂ) (fourierLine G u) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
        ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ))))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hdom : Integrable (fun z : ℝ × ℝ => ‖G z.1‖ *
        ((∫ t : ℝ, ‖G t‖) * Real.exp (-ε * z.2 ^ 2)))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      hG.norm.mul_prod ((integrable_exp_neg_mul_sq hε).const_mul _)
    refine hdom.mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => G z.1)
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := hG.aestronglyMeasurable.comp_fst
      have c1 : Continuous (fun z : ℝ × ℝ => (starRingEnd ℂ) (fourierLine G z.2)) :=
        Complex.continuous_conj.comp (hF.comp continuous_snd)
      have c2 : Continuous (fun z : ℝ × ℝ => Complex.exp (Complex.I * (z.1 : ℂ) * (z.2 : ℂ))) :=
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp continuous_snd)).cexp
      have c3 : Continuous (fun z : ℝ × ℝ => ((Real.exp (-(ε * z.2 ^ 2)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.pow 2)).neg)
      exact h1.mul ((c1.mul c2).mul c3).aestronglyMeasurable
    · filter_upwards with z
      show ‖G z.1 * ((starRingEnd ℂ) (fourierLine G z.2) *
          Complex.exp (Complex.I * (z.1 : ℂ) * (z.2 : ℂ)) *
          ((Real.exp (-(ε * z.2 ^ 2)) : ℝ) : ℂ))‖ ≤
        ‖G z.1‖ * ((∫ t : ℝ, ‖G t‖) * Real.exp (-ε * z.2 ^ 2))
      rw [norm_mul, norm_mul, norm_mul, hn, mul_one, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (fourierLine_norm_le G z.2)
        (Real.exp_pos _).le) (norm_nonneg _)
  have hL : ∀ u : ℝ, ((‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) =
      ∫ t : ℝ, G t * ((starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) := by
    intro u
    have h1 : ∀ t : ℝ, G t * ((starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) =
        G t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
          ((starRingEnd ℂ) (fourierLine G u) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) := by
      intro t
      ring
    simp_rw [h1]
    rw [integral_mul_const]
    show _ = fourierLine G u * _
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_mul _ _
  have hR : ∀ t : ℝ, G t * ∫ u : ℝ, (starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) =
      ∫ u : ℝ, G t * ((starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) :=
    fun t => (integral_const_mul _ _).symm
  simp_rw [hL, hR]
  exact (integral_integral_swap hint).symm

theorem gauss_schur_aux1 (ε : ℝ) (s : ℝ) : 0 ≤ gaussK ε s := by
  unfold gaussK; positivity

theorem gauss_schur_aux2 (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    gaussK ε s ≤ Real.sqrt (Real.pi / ε) := by
  unfold gaussK
  have h : Real.exp (-(s ^ 2) / (4 * ε)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    have : 0 ≤ s ^ 2 / (4 * ε) := by positivity
    linarith
  calc Real.sqrt (Real.pi / ε) * Real.exp (-(s ^ 2) / (4 * ε))
      ≤ Real.sqrt (Real.pi / ε) * 1 := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = _ := mul_one _

theorem gauss_schur_aux3 (ε t : ℝ) : Continuous (fun r : ℝ => gaussK ε (t - r)) := by
  unfold gaussK; fun_prop

theorem gauss_schur_aux4 (G : ℝ → ℂ) (hG2 : Integrable (fun t : ℝ => ‖G t‖ ^ 2))
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    ‖G t‖ * ‖gaussSmooth G ε t‖ ≤
      Real.pi * ‖G t‖ ^ 2 + (1 / 2) * ∫ r : ℝ, ‖G r‖ ^ 2 * gaussK ε (t - r) := by
  obtain ⟨hK, hKi⟩ := gaussK_integral ε hε
  have hK0 := gauss_schur_aux1 ε
  have hKt : Integrable (fun r : ℝ => gaussK ε (t - r)) := hK.comp_sub_left t
  have hKti : ∫ r : ℝ, gaussK ε (t - r) = 2 * Real.pi := by
    rw [integral_sub_left_eq_self (gaussK ε) volume t, hKi]
  have h2 : Integrable (fun r : ℝ => ‖G r‖ ^ 2 * gaussK ε (t - r)) := by
    refine (hG2.const_mul (Real.sqrt (Real.pi / ε))).mono'
      (hG2.aestronglyMeasurable.mul (gauss_schur_aux3 ε t).aestronglyMeasurable)
      (Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hK0 _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (gauss_schur_aux2 ε hε _) (by positivity)
  have h1 : ‖gaussSmooth G ε t‖ ≤ ∫ r : ℝ, ‖G r‖ * gaussK ε (t - r) := by
    unfold gaussSmooth
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK0 _)]
  have hR : Integrable (fun r : ℝ => (1 / 2) * (‖G t‖ ^ 2 * gaussK ε (t - r)) +
      (1 / 2) * (‖G r‖ ^ 2 * gaussK ε (t - r))) :=
    ((hKt.const_mul _).const_mul _).add (h2.const_mul _)
  calc ‖G t‖ * ‖gaussSmooth G ε t‖ ≤ ‖G t‖ * ∫ r : ℝ, ‖G r‖ * gaussK ε (t - r) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ∫ r : ℝ, ‖G t‖ * (‖G r‖ * gaussK ε (t - r)) := (integral_const_mul _ _).symm
    _ ≤ ∫ r : ℝ, ((1 / 2) * (‖G t‖ ^ 2 * gaussK ε (t - r)) +
          (1 / 2) * (‖G r‖ ^ 2 * gaussK ε (t - r))) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun r => ?_) hR
          (Eventually.of_forall fun r => ?_)
        · exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hK0 _))
        · have h3 := mul_nonneg (hK0 (t - r)) (sq_nonneg (‖G t‖ - ‖G r‖))
          show ‖G t‖ * (‖G r‖ * gaussK ε (t - r)) ≤
            (1 / 2) * (‖G t‖ ^ 2 * gaussK ε (t - r)) + (1 / 2) * (‖G r‖ ^ 2 * gaussK ε (t - r))
          nlinarith
    _ = Real.pi * ‖G t‖ ^ 2 + (1 / 2) * ∫ r : ℝ, ‖G r‖ ^ 2 * gaussK ε (t - r) := by
        rw [integral_add ((hKt.const_mul _).const_mul _) (h2.const_mul _), integral_const_mul,
          integral_const_mul, integral_const_mul, hKti]
        ring

theorem gauss_schur_aux5 (f g : ℝ → ℝ) (c : ℝ) (hf : Integrable f) (hg : Integrable g)
    (hc : ∫ r : ℝ, g r = c) :
    Integrable (fun t : ℝ => ∫ r : ℝ, f r * g (t - r)) ∧
      ∫ t : ℝ, ∫ r : ℝ, f r * g (t - r) = (∫ r : ℝ, f r) * c := by
  have h := hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg
  simp only [ContinuousLinearMap.mul_apply'] at h
  refine ⟨h.integral_prod_left, ?_⟩
  rw [integral_integral_swap h]
  simp only [integral_const_mul, integral_sub_right_eq_self, integral_mul_const, hc]

theorem gauss_schur (G : ℝ → ℂ) (hG : Integrable G) (hG2 : Integrable (fun t : ℝ => ‖G t‖ ^ 2))
    (ε : ℝ) (hε : 0 < ε) :
    ‖∫ t : ℝ, G t * (starRingEnd ℂ) (gaussSmooth G ε t)‖ ≤
      2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2 := by
  have _ := hG
  obtain ⟨hK, hKi⟩ := gaussK_integral ε hε
  obtain ⟨hB, hBi⟩ := gauss_schur_aux5 (fun t : ℝ => ‖G t‖ ^ 2) (gaussK ε) (2 * Real.pi) hG2 hK hKi
  have hR : Integrable (fun t : ℝ => Real.pi * ‖G t‖ ^ 2 +
      (1 / 2) * ∫ r : ℝ, ‖G r‖ ^ 2 * gaussK ε (t - r)) :=
    (hG2.const_mul _).add (hB.const_mul _)
  calc ‖∫ t : ℝ, G t * (starRingEnd ℂ) (gaussSmooth G ε t)‖
      ≤ ∫ t : ℝ, ‖G t * (starRingEnd ℂ) (gaussSmooth G ε t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (Real.pi * ‖G t‖ ^ 2 +
          (1 / 2) * ∫ r : ℝ, ‖G r‖ ^ 2 * gaussK ε (t - r)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) hR
          (Eventually.of_forall fun t => ?_)
        have h4 := gauss_schur_aux4 G hG2 ε hε t
        rw [← Complex.norm_conj (gaussSmooth G ε t), ← norm_mul] at h4
        exact h4
    _ = 2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2 := by
        rw [integral_add (hG2.const_mul _) (hB.const_mul _), integral_const_mul,
          integral_const_mul, hBi]
        ring

theorem fourier_gauss_weighted_le (G : ℝ → ℂ) (hG : Integrable G)
    (hG2 : Integrable (fun t : ℝ => ‖G t‖ ^ 2)) (ε : ℝ) (hε : 0 < ε) :
    ∫ u : ℝ, ‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) ≤
      2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2 := by
  have h1 := gauss_outer_swap G hG ε hε
  simp_rw [gauss_inner_swap G hG ε hε] at h1
  have h2 := gauss_schur G hG hG2 ε hε
  rw [← h1] at h2
  have h3 : (∫ u : ℝ, ((‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) =
      ((∫ u : ℝ, ‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) := integral_ofReal
  rw [h3, Complex.norm_real] at h2
  exact (Real.le_norm_self _).trans h2

theorem fourier_sq_interval_le (G : ℝ → ℂ) (hG : Integrable G)
    (hG2 : Integrable (fun t : ℝ => ‖G t‖ ^ 2)) (a b : ℝ) (hab : a ≤ b) :
    ∫ u in a..b, ‖fourierLine G u‖ ^ 2 ≤ 2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2 := by
  have hc : Continuous (fun u : ℝ => ‖fourierLine G u‖ ^ 2) :=
    (fourierLine_continuous G hG).norm.pow 2
  have hK : ∀ u : ℝ, ‖fourierLine G u‖ ^ 2 ≤ (∫ t : ℝ, ‖G t‖) ^ 2 := fun u =>
    pow_le_pow_left₀ (norm_nonneg _) (fourierLine_norm_le G u) 2
  obtain ⟨M, hMa, hMb⟩ : ∃ M : ℝ, a ^ 2 ≤ M ∧ b ^ 2 ≤ M :=
    ⟨max (a ^ 2) (b ^ 2), le_max_left _ _, le_max_right _ _⟩
  have key : ∀ ε : ℝ, 0 < ε → ∫ u in a..b, ‖fourierLine G u‖ ^ 2 ≤
      Real.exp (ε * M) * (2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2) := by
    intro ε hε
    have hgi : Integrable (fun u : ℝ => Real.exp (-(ε * u ^ 2))) := by
      simpa only [neg_mul] using integrable_exp_neg_mul_sq hε
    have hce : Continuous (fun u : ℝ => Real.exp (-(ε * u ^ 2))) := by fun_prop
    have hnn : ∀ u : ℝ, 0 ≤ ‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) :=
      fun u => by positivity
    have hint : Integrable (fun u : ℝ => ‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2))) :=
      Integrable.mono' (hgi.const_mul ((∫ t : ℝ, ‖G t‖) ^ 2)) (hc.mul hce).aestronglyMeasurable
        (Eventually.of_forall fun u => (Real.norm_of_nonneg (hnn u)).le.trans
          (mul_le_mul_of_nonneg_right (hK u) (Real.exp_pos _).le))
    have hpt : ∀ u ∈ Set.Ioc a b, ‖fourierLine G u‖ ^ 2 ≤
        Real.exp (ε * M) * (‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2))) := by
      intro u hu
      have hu2 : u ^ 2 ≤ M := by
        rcases le_total 0 u with h | h
        · exact (pow_le_pow_left₀ h hu.2 2).trans hMb
        · nlinarith [mul_nonneg (sub_nonneg.2 hu.1.le) (neg_nonneg.2 (add_nonpos (hu.1.le.trans h) h))]
      have h1 : 1 ≤ Real.exp (ε * M) * Real.exp (-(ε * u ^ 2)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc ‖fourierLine G u‖ ^ 2 = ‖fourierLine G u‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖fourierLine G u‖ ^ 2 * (Real.exp (ε * M) * Real.exp (-(ε * u ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    calc ∫ u in a..b, ‖fourierLine G u‖ ^ 2
        = ∫ u in Set.Ioc a b, ‖fourierLine G u‖ ^ 2 := intervalIntegral.integral_of_le hab
      _ ≤ ∫ u in Set.Ioc a b,
            Real.exp (ε * M) * (‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2))) :=
          setIntegral_mono_on hc.integrableOn_Ioc (hint.const_mul _).integrableOn
            measurableSet_Ioc hpt
      _ = Real.exp (ε * M) *
            ∫ u in Set.Ioc a b, ‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) :=
          integral_const_mul _ _
      _ ≤ Real.exp (ε * M) * ∫ u : ℝ, ‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint (Eventually.of_forall hnn)) (Real.exp_pos _).le
      _ ≤ Real.exp (ε * M) * (2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (fourier_gauss_weighted_le G hG hG2 ε hε) (Real.exp_pos _).le
  have hlim : Tendsto (fun ε : ℝ => Real.exp (ε * M) * (2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2)) := by
    have h : Tendsto (fun ε : ℝ => Real.exp (ε * M) * (2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2))
        (nhds 0) (nhds (Real.exp (0 * M) * (2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2))) :=
      Continuous.tendsto (by fun_prop) 0
    rw [zero_mul, Real.exp_zero, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

theorem smErr_mult_L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ a b : ℝ),
      1 / 2 < σ → σ ≤ 3 / 4 → 0 < η → η ≤ 1 → 0 < θ → θ ≤ 1 / 2 → a ≤ b → 4 ≤ Real.exp a →
      ∫ u in a..b, ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
          Real.exp (-(2 * σ * u)) ≤
        C * θ * (Real.log (4 * (q : ℝ) / θ)) ^ 2 / (σ - 1 / 2) ^ 2 := by
  obtain ⟨C, hC, hsq⟩ := lineG_sq_integral_le
  refine ⟨C, hC, ?_⟩
  intro q _ χ σ η θ a b hσ hσ1 hη hη1 hθ hθ1 hab ha
  obtain ⟨hint2, hbound⟩ := hsq q χ σ η θ hσ hσ1 hη hη1 hθ hθ1
  have hint := lineG_integrable χ σ η θ hσ hσ1 hη hθ (by linarith)
  have hF := fourier_sq_interval_le (lineG χ σ η θ) hint hint2 a b hab
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcongr : ∀ u ∈ Set.uIcc a b,
      ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
          Real.exp (-(2 * σ * u)) =
        (1 / (2 * Real.pi)) ^ 2 * ‖fourierLine (lineG χ σ η θ) u‖ ^ 2 := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu2 : 2 ≤ (1 - θ) * Real.exp u := by
      have h1 : Real.exp a ≤ Real.exp u := Real.exp_le_exp.mpr hu.1
      nlinarith
    rw [smErr_diff_eq_fourier χ σ η θ u hσ hσ1 hη hθ (by linarith) hu2, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, mul_pow]
    have hexp : Real.exp (σ * u) ^ 2 * Real.exp (-(2 * σ * u)) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have h0 : ((2 : ℕ) : ℝ) * (σ * u) + -(2 * σ * u) = 0 := by push_cast; ring
      rw [h0, Real.exp_zero]
    calc _ = (1 / (2 * Real.pi)) ^ 2 * ‖fourierLine (lineG χ σ η θ) u‖ ^ 2 *
          (Real.exp (σ * u) ^ 2 * Real.exp (-(2 * σ * u))) := by ring
      _ = _ := by rw [hexp, mul_one]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hI : 0 ≤ ∫ t : ℝ, ‖lineG χ σ η θ t‖ ^ 2 := integral_nonneg (fun t => by positivity)
  calc (1 / (2 * Real.pi)) ^ 2 * ∫ u in a..b, ‖fourierLine (lineG χ σ η θ) u‖ ^ 2
      ≤ (1 / (2 * Real.pi)) ^ 2 * (2 * Real.pi * ∫ t : ℝ, ‖lineG χ σ η θ t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hF (by positivity)
    _ = (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖lineG χ σ η θ t‖ ^ 2 := by field_simp
    _ ≤ 1 * ∫ t : ℝ, ‖lineG χ σ η θ t‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hI
        rw [div_le_one (by positivity)]
        linarith [Real.pi_gt_three]
    _ ≤ _ := by rw [one_mul]; exact hbound

/-! ### Part II. From the smoothed line integral to sharp sums at integers -/

theorem smErr_continuousOn_aux1 (η : ℝ) (hη : 0 < η) (t : ℝ) :
    ContinuousOn (fun x : ℝ => GoldbachSmoothing.cutoff x (η * x) t) (Set.Ioi 0) := by
  unfold GoldbachSmoothing.cutoff GoldbachSmoothing.triangle
  refine ContinuousOn.div₀ (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
  exact Complex.ofReal_ne_zero.mpr (mul_pos hη (Set.mem_Ioi.mp hx)).ne'

theorem smErr_continuousOn {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℝ) (hη : 0 < η) :
    ContinuousOn (fun x : ℝ => smErr χ η x) (Set.Ioi 0) := by
  intro x0 hx0
  have h0 : (0 : ℝ) < x0 := hx0
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * x0 * (1 + η))
  have hF : ContinuousOn (fun x : ℝ => (∑ k ∈ Finset.range N,
      GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff x (η * x) k) -
      Goldbach.principalFlag χ * ((x + η * x / 2 : ℝ) : ℂ)) (Set.Ioi 0) := by
    refine ContinuousOn.sub (continuousOn_finsetSum _ fun k _ => ?_)
      (Continuous.continuousOn (by fun_prop))
    exact ContinuousOn.mul continuousOn_const (smErr_continuousOn_aux1 η hη k)
  refine ((hF.continuousAt (Ioi_mem_nhds h0)).congr ?_).continuousWithinAt
  filter_upwards [Ioo_mem_nhds h0 (by linarith : x0 < 2 * x0)] with x hx
  have hp : 0 < η * x := mul_pos hη hx.1
  have hm : x * (1 + η) ≤ 2 * x0 * (1 + η) :=
    mul_le_mul_of_nonneg_right hx.2.le (by linarith)
  have hs : (∑' k : ℕ, GoldbachSmoothing.twistedCoefficient χ k *
      GoldbachSmoothing.cutoff x (η * x) k) = ∑ k ∈ Finset.range N,
      GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff x (η * x) k := by
    refine tsum_eq_sum fun k hk => ?_
    rw [Finset.mem_range, not_lt] at hk
    have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hz : GoldbachSmoothing.cutoff x (η * x) (k : ℝ) = 0 :=
      GoldbachSmoothing.cutoff_eq_zero hp.le (by linarith)
    rw [hz, mul_zero]
  simp only [smErr, hs, GoldbachSmoothing.kernel_at_one hp]

theorem smErr_sub_errTw {q : ℕ} (χ : DirichletCharacter ℂ q) (η x : ℝ) (hη : 0 < η) (hx : 1 ≤ x)
    (hηx : η * x ≤ 1) :
    ‖smErr χ η x - errTw χ x‖ ≤ Real.log (x + 1) + 1 := by
  have hx0 : 0 < x := by linarith
  have hh : 0 < η * x := mul_pos hη hx0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ⌊x⌋₊ = N := ⟨_, rfl⟩
  have hNx : (N : ℝ) ≤ x := by rw [← hN]; exact Nat.floor_le hx0.le
  have hxN : x < (N : ℝ) + 1 := by rw [← hN]; exact Nat.lt_floor_add_one x
  have hfin : (∑' k : ℕ, GoldbachSmoothing.twistedCoefficient χ k *
        GoldbachSmoothing.cutoff x (η * x) k) =
      ∑ k ∈ Finset.range (N + 1 + 1), GoldbachSmoothing.twistedCoefficient χ k *
        GoldbachSmoothing.cutoff x (η * x) k := by
    apply tsum_eq_sum
    intro k hk
    have hk2 : N + 2 ≤ k := by
      rw [Finset.mem_range] at hk
      omega
    have hkR : (N : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk2
    have hle : x + η * x ≤ (k : ℝ) := by linarith
    rw [GoldbachSmoothing.cutoff_eq_zero hh.le hle, mul_zero]
  have hbelow : (∑ k ∈ Finset.range (N + 1), GoldbachSmoothing.twistedCoefficient χ k *
        GoldbachSmoothing.cutoff x (η * x) k) =
      ∑ k ∈ Finset.range (N + 1), GoldbachSmoothing.twistedCoefficient χ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
    rw [GoldbachSmoothing.cutoff_eq_one hh (hkR.trans hNx), mul_one]
  have hflag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hcoef : ‖GoldbachSmoothing.twistedCoefficient χ (N + 1)‖ ≤ Real.log (x + 1) := by
    change ‖χ ((N + 1 : ℕ) : ZMod q) * (ArithmeticFunction.vonMangoldt (N + 1) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc _ ≤ 1 * ArithmeticFunction.vonMangoldt (N + 1) :=
          mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
          simpa only [one_mul] using ArithmeticFunction.vonMangoldt_le_log
      _ ≤ _ := Real.log_le_log (by positivity) (by push_cast; linarith)
  have hker : GoldbachSmoothing.kernel x (η * x) 1 = ((x + η * x / 2 : ℝ) : ℂ) :=
    GoldbachSmoothing.kernel_at_one hh
  have hdecomp : smErr χ η x - errTw χ x =
      GoldbachSmoothing.twistedCoefficient χ (N + 1) *
          GoldbachSmoothing.cutoff x (η * x) ((N + 1 : ℕ) : ℝ) -
        Goldbach.principalFlag χ * ((η * x / 2 : ℝ) : ℂ) := by
    unfold smErr errTw
    rw [hN, hfin, Finset.sum_range_succ, hbelow, hker]
    push_cast
    ring
  rw [hdecomp]
  calc _ ≤ ‖GoldbachSmoothing.twistedCoefficient χ (N + 1) *
          GoldbachSmoothing.cutoff x (η * x) ((N + 1 : ℕ) : ℝ)‖ +
        ‖Goldbach.principalFlag χ * ((η * x / 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ Real.log (x + 1) * 1 + 1 * 1 := by
        apply add_le_add
        · rw [norm_mul]
          exact mul_le_mul hcoef (GoldbachSmoothing.norm_cutoff_le_one x hh _) (norm_nonneg _)
            (Real.log_nonneg (by linarith))
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul hflag (by linarith) (by positivity) zero_le_one
    _ = _ := by ring

theorem errTw_step_aux {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ a + 1) (hbm : b ≤ (m : ℝ) + 1) :
    ‖errTw χ b - errTw χ a‖ ≤ Real.log ((m : ℝ) + 1) + 1 := by
  have hF : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have h1 : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
  have h2 : ⌊b⌋₊ ≤ ⌊a⌋₊ + 1 := by
    rw [← Nat.floor_add_one ha]
    exact Nat.floor_le_floor hb
  have h3 : ⌊b⌋₊ ≤ m + 1 := by
    have h := Nat.floor_le_floor hbm
    rwa [Nat.floor_add_one (Nat.cast_nonneg m), Nat.floor_natCast] at h
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hlog : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hP : ‖Goldbach.principalFlag χ * ((b : ℂ) - (a : ℂ))‖ ≤ 1 := by
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    calc ‖Goldbach.principalFlag χ‖ * (b - a) ≤ 1 * (b - a) :=
          mul_le_mul_of_nonneg_right hF (sub_nonneg.mpr hab)
      _ ≤ 1 := by linarith
  have hT : ∀ k : ℕ, ‖GoldbachSmoothing.twistedCoefficient χ k‖ ≤ Real.log (k : ℝ) := by
    intro k
    have h0 : GoldbachSmoothing.twistedCoefficient χ k =
        χ (k : ZMod q) * ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) := rfl
    rw [h0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ‖χ (k : ZMod q)‖ * ArithmeticFunction.vonMangoldt k ≤ 1 * Real.log (k : ℝ) :=
          mul_le_mul (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_le_log
            ArithmeticFunction.vonMangoldt_nonneg zero_le_one
      _ = Real.log (k : ℝ) := one_mul _
  rcases Nat.lt_or_ge ⌊a⌋₊ ⌊b⌋₊ with h | h
  · have he : ⌊b⌋₊ = ⌊a⌋₊ + 1 := by omega
    have hc : ((⌊a⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
      have hc' : ⌊a⌋₊ + 1 ≤ m + 1 := by omega
      exact_mod_cast hc'
    have hpos : (0 : ℝ) < ((⌊a⌋₊ + 1 : ℕ) : ℝ) := by positivity
    have hT' := (hT (⌊a⌋₊ + 1)).trans (Real.log_le_log hpos hc)
    have hs : ∑ k ∈ Finset.range (⌊b⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k =
        (∑ k ∈ Finset.range (⌊a⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k) +
          GoldbachSmoothing.twistedCoefficient χ (⌊a⌋₊ + 1) := by
      rw [he, Finset.sum_range_succ _ (⌊a⌋₊ + 1)]
    have hE : errTw χ b - errTw χ a = GoldbachSmoothing.twistedCoefficient χ (⌊a⌋₊ + 1) -
        Goldbach.principalFlag χ * ((b : ℂ) - (a : ℂ)) := by
      unfold errTw
      rw [hs]
      ring
    rw [hE]
    exact (norm_sub_le _ _).trans (by linarith)
  · have he : ⌊b⌋₊ = ⌊a⌋₊ := by omega
    have hE : errTw χ b - errTw χ a = -(Goldbach.principalFlag χ * ((b : ℂ) - (a : ℂ))) := by
      unfold errTw
      rw [he]
      ring
    rw [hE, norm_neg]
    linarith

theorem errTw_step {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) (x θ : ℝ) (hm : 1 ≤ m)
    (hx : (m : ℝ) ≤ x) (hx1 : x ≤ (m : ℝ) + 1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖(errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))) - (errTw χ x - errTw χ ((1 - θ) * x))‖ ≤
      2 * Real.log ((m : ℝ) + 1) + 2 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
  have h1 := errTw_step_aux χ m (m : ℝ) x hm0 hx hx1 hx1
  have h2 := errTw_step_aux χ m ((1 - θ) * (m : ℝ)) ((1 - θ) * x)
    (mul_nonneg (by linarith) hm0) (mul_le_mul_of_nonneg_left hx (by linarith))
    (by nlinarith [mul_nonneg hθ (sub_nonneg.mpr hx)])
    (by nlinarith [mul_nonneg hθ (hm0.trans hx)])
  have hE : (errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))) -
      (errTw χ x - errTw χ ((1 - θ) * x)) =
      (errTw χ ((1 - θ) * x) - errTw χ ((1 - θ) * (m : ℝ))) - (errTw χ x - errTw χ (m : ℝ)) := by
    ring
  rw [hE]
  exact (norm_sub_le _ _).trans (by linarith)

theorem mult_window_single_aux1 (A X Y S T : ℂ) (c1 c2 c3 : ℝ)
    (h1 : ‖A - (X - Y)‖ ≤ c1) (h2 : ‖S - X‖ ≤ c2) (h3 : ‖T - Y‖ ≤ c3) :
    ‖A‖ ≤ ‖S - T‖ + (c1 + c2 + c3) := by
  have h4 : ‖A‖ ≤ ‖A - (X - Y)‖ + ‖S - X‖ + ‖T - Y‖ + ‖S - T‖ := by
    calc ‖A‖ = ‖(A - (X - Y)) - (S - X) + (T - Y) + (S - T)‖ := by congr 1; ring
      _ ≤ ‖(A - (X - Y)) - (S - X) + (T - Y)‖ + ‖S - T‖ := norm_add_le _ _
      _ ≤ (‖(A - (X - Y)) - (S - X)‖ + ‖T - Y‖) + ‖S - T‖ := by
          have := norm_add_le ((A - (X - Y)) - (S - X)) (T - Y); linarith
      _ ≤ ((‖A - (X - Y)‖ + ‖S - X‖) + ‖T - Y‖) + ‖S - T‖ := by
          have := norm_sub_le (A - (X - Y)) (S - X); linarith
  linarith

theorem mult_window_single {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ : ℝ) (m : ℕ)
    (hσ : 0 ≤ σ) (hη : 0 < η) (hηm : η * ((m : ℝ) + 1) ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hm : 4 ≤ m) :
    ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 ≤
      2 * ((m : ℝ) + 1) ^ (2 * σ + 1) *
          (∫ u in Real.log (m : ℝ)..Real.log ((m : ℝ) + 1),
            ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
              Real.exp (-(2 * σ * u))) +
        2 * (4 * Real.log ((m : ℝ) + 2) + 4) ^ 2 := by
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hab : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) := Real.log_le_log hm0 (by linarith)
  have hθ0 : (0 : ℝ) < 1 - θ := by linarith
  have hc1 : Continuous (fun u : ℝ => smErr χ η (Real.exp u)) :=
    (smErr_continuousOn χ η hη).comp_continuous Real.continuous_exp (fun u => Real.exp_pos u)
  have hc2 : Continuous (fun u : ℝ => smErr χ η ((1 - θ) * Real.exp u)) :=
    (smErr_continuousOn χ η hη).comp_continuous (continuous_const.mul Real.continuous_exp)
      (fun u => mul_pos hθ0 (Real.exp_pos u))
  have hcF : Continuous (fun u : ℝ =>
      ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
        Real.exp (-(2 * σ * u))) :=
    ((hc1.sub hc2).norm.pow 2).mul (Real.continuous_exp.comp (by fun_prop))
  have hl1 : Real.log ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 2) :=
    Real.log_le_log hm1 (by linarith)
  have hpt : ∀ u ∈ Set.Icc (Real.log (m : ℝ)) (Real.log ((m : ℝ) + 1)),
      ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 * Real.exp u ≤
        2 * ((m : ℝ) + 1) ^ (2 * σ + 1) *
          (‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
            Real.exp (-(2 * σ * u))) +
          2 * (4 * Real.log ((m : ℝ) + 2) + 4) ^ 2 * Real.exp u := by
    intro u hu
    have hx : (m : ℝ) ≤ Real.exp u := by
      have h := Real.exp_le_exp.mpr hu.1
      rwa [Real.exp_log hm0] at h
    have hx1 : Real.exp u ≤ (m : ℝ) + 1 := by
      have h := Real.exp_le_exp.mpr hu.2
      rwa [Real.exp_log hm1] at h
    have hx2 : 2 ≤ (1 - θ) * Real.exp u := by
      have h : (1 / 2 : ℝ) * 4 ≤ (1 - θ) * Real.exp u :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      linarith
    have hx3 : (1 - θ) * Real.exp u ≤ Real.exp u := by
      nlinarith [mul_pos hθ (Real.exp_pos u)]
    have hηx : η * Real.exp u ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hx1 hη.le) hηm
    have hηx2 : η * ((1 - θ) * Real.exp u) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hx3 hη.le) hηx
    have h1 := errTw_step χ m (Real.exp u) θ (by omega) hx hx1 hθ.le (by linarith)
    have h2 := smErr_sub_errTw χ η (Real.exp u) hη (by linarith) hηx
    have h3 := smErr_sub_errTw χ η ((1 - θ) * Real.exp u) hη (by linarith) hηx2
    have hl2 : Real.log (Real.exp u + 1) ≤ Real.log ((m : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hl3 : Real.log ((1 - θ) * Real.exp u + 1) ≤ Real.log ((m : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have h4 := mult_window_single_aux1 _ _ _ _ _ _ _ _ h1 h2 h3
    have hd : 0 ≤ ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ := norm_nonneg _
    have hK : 0 ≤ 4 * Real.log ((m : ℝ) + 2) + 4 := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (m : ℝ) + 2)
      linarith
    have h5 : ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ≤
        ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ +
          (4 * Real.log ((m : ℝ) + 2) + 4) := by linarith
    have h6 : ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 ≤
        2 * ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 +
          2 * (4 * Real.log ((m : ℝ) + 2) + 4) ^ 2 := by
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      nlinarith [sq_nonneg (‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ -
        (4 * Real.log ((m : ℝ) + 2) + 4))]
    have hexp : Real.exp u ≤ ((m : ℝ) + 1) ^ (2 * σ + 1) * Real.exp (-(2 * σ * u)) := by
      rw [Real.rpow_def_of_pos hm1, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * σ + 1) (sub_nonneg.mpr hu.2)]
    have h8 : ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 * Real.exp u ≤
        (2 * ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 +
          2 * (4 * Real.log ((m : ℝ) + 2) + 4) ^ 2) * Real.exp u :=
      mul_le_mul_of_nonneg_right h6 (Real.exp_pos u).le
    have h9 : ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 * Real.exp u ≤
        ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
          (((m : ℝ) + 1) ^ (2 * σ + 1) * Real.exp (-(2 * σ * u))) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    linarith
  have hint1 : IntervalIntegrable (fun u : ℝ =>
      ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 * Real.exp u) volume
      (Real.log (m : ℝ)) (Real.log ((m : ℝ) + 1)) :=
    (continuous_const.mul Real.continuous_exp).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u : ℝ => 2 * ((m : ℝ) + 1) ^ (2 * σ + 1) *
      (‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
        Real.exp (-(2 * σ * u)))) volume (Real.log (m : ℝ)) (Real.log ((m : ℝ) + 1)) :=
    (continuous_const.mul hcF).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun u : ℝ =>
      2 * (4 * Real.log ((m : ℝ) + 2) + 4) ^ 2 * Real.exp u) volume
      (Real.log (m : ℝ)) (Real.log ((m : ℝ) + 1)) :=
    (continuous_const.mul Real.continuous_exp).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hab hint1 (hint2.add hint3) hpt
  have hI : ∫ u in Real.log (m : ℝ)..Real.log ((m : ℝ) + 1), Real.exp u = 1 := by
    rw [integral_exp, Real.exp_log hm1, Real.exp_log hm0]; ring
  rw [intervalIntegral.integral_add hint2 hint3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI] at hmono
  linarith

theorem mult_window_discrete_aux1 {q : ℕ} (χ : DirichletCharacter ℂ q) (σ η θ : ℝ) (hη : 0 < η)
    (hθ1 : θ < 1) :
    Continuous (fun u : ℝ => ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
      Real.exp (-(2 * σ * u))) := by
  have hc := smErr_continuousOn χ η hη
  have h1 : Continuous (fun u : ℝ => smErr χ η (Real.exp u)) :=
    hc.comp_continuous Real.continuous_exp (fun u => Real.exp_pos u)
  have h2 : Continuous (fun u : ℝ => smErr χ η ((1 - θ) * Real.exp u)) :=
    hc.comp_continuous (continuous_const.mul Real.continuous_exp)
      (fun u => mul_pos (sub_pos.mpr hθ1) (Real.exp_pos u))
  exact ((h1.sub h2).norm.pow 2).mul (Real.continuous_exp.comp (by fun_prop))

theorem mult_window_discrete_aux2 (x : ℝ) (hx : 2 ≤ x) :
    0 < Real.log x ∧ 1 ≤ Real.log (4 * x) ∧ Real.log (4 * x) ≤ 3 * Real.log x ∧
      Real.log (8 * x) ≤ 4 * Real.log x ∧ Real.log (16 * x ^ 2) ≤ 6 * Real.log x ∧
      4 ≤ 6 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLl : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h4 : Real.log (4 * x) = 2 * Real.log 2 + Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne', hlog4]
  have h8 : Real.log (8 * x) = 3 * Real.log 2 + Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne', hlog8]
  have h16 : Real.log (16 * x ^ 2) = 4 * Real.log 2 + 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hx0.ne'), Real.log_pow, hlog16]; norm_num
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem mult_window_discrete_aux3 (x B N σ : ℝ) (hx : 0 ≤ x) (hxB : x ≤ B) (hB : 0 < B)
    (hBN : B ≤ N) (hN : 1 ≤ Real.log N) (hσ : σ = 1 / 2 + 1 / (4 * Real.log N)) :
    x ^ (2 * σ + 1) ≤ 3 * B ^ 2 := by
  have hM : 0 < Real.log N := by linarith
  have hd : 0 < 1 / (4 * Real.log N) := one_div_pos.mpr (by linarith)
  have hlogB : Real.log B ≤ Real.log N := Real.log_le_log hB hBN
  calc x ^ (2 * σ + 1) ≤ B ^ (2 * σ + 1) := Real.rpow_le_rpow hx hxB (by linarith)
    _ = B ^ (2 : ℝ) * B ^ (1 / (2 * Real.log N)) := by
        rw [← Real.rpow_add hB]; congr 1; rw [hσ]; ring
    _ ≤ B ^ 2 * 3 := by
        rw [Real.rpow_two]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.rpow_def_of_pos hB]
        have h7 : Real.log B * (1 / (2 * Real.log N)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith)]; linarith
        calc Real.exp _ ≤ Real.exp 1 := Real.exp_le_exp.mpr h7
          _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    _ = 3 * B ^ 2 := by ring

theorem mult_window_discrete_aux4 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n B m : ℕ)
    (σ η θ : ℝ) (hn : 2 ≤ n) (hB : B ≤ 4 * n) (hm : 4 ≤ m) (hmB : m < B)
    (hσ : σ = 1 / 2 + 1 / (4 * Real.log (4 * (n : ℝ)))) (hη : η = 1 / (8 * (n : ℝ)))
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 ≤
      6 * (B : ℝ) ^ 2 * (∫ u in Real.log (m : ℝ)..Real.log ((m + 1 : ℕ) : ℝ),
        ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
          Real.exp (-(2 * σ * u))) + 968 * (Real.log (n : ℝ)) ^ 2 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  obtain ⟨hL0, hM1, -, hL8, -, hL6⟩ := mult_window_discrete_aux2 (n : ℝ) hnR
  have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmBR : (m : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hmB
  have hBR : (B : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hB
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη8 : η * (8 * (n : ℝ)) = 1 := by rw [hη]; field_simp
  have hηm : η * ((m : ℝ) + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) hη0.le).trans hη8.le
  have hd : 0 < 1 / (4 * Real.log (4 * (n : ℝ))) := one_div_pos.mpr (by linarith)
  have hs := mult_window_single χ σ η θ m (by linarith) hη0 hηm hθ hθ1 hm
  have hint0 : 0 ≤ ∫ u in Real.log (m : ℝ)..Real.log ((m : ℝ) + 1),
      ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
        Real.exp (-(2 * σ * u)) :=
    intervalIntegral.integral_nonneg (Real.log_le_log (by linarith) (by linarith))
      (fun u _ => by positivity)
  have hrp := mult_window_discrete_aux3 ((m : ℝ) + 1) (B : ℝ) (4 * (n : ℝ)) σ (by linarith) hmBR
    (by linarith) hBR hM1 hσ
  have hlm : Real.log ((m : ℝ) + 2) ≤ 4 * Real.log (n : ℝ) :=
    (Real.log_le_log (by linarith) (by linarith)).trans hL8
  have hlm0 : 0 ≤ Real.log ((m : ℝ) + 2) := Real.log_nonneg (by linarith)
  have h9 : (4 * Real.log ((m : ℝ) + 2) + 4) ^ 2 ≤ (22 * Real.log (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h13 := mul_le_mul_of_nonneg_right hrp hint0
  rw [Nat.cast_add_one]
  refine hs.trans ?_
  linarith only [h13, h9]

theorem mult_window_discrete_aux5 (C0 θ σ : ℝ) (n q : ℕ) (hC0 : 0 < C0) (hq0 : q ≠ 0)
    (hn : 2 ≤ n) (hq : q ≤ n) (hθ : 1 / (4 * (n : ℝ)) ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (hσ : σ = 1 / 2 + 1 / (4 * Real.log (4 * (n : ℝ)))) :
    C0 * θ * (Real.log (4 * (q : ℝ) / θ)) ^ 2 / (σ - 1 / 2) ^ 2 ≤
      5184 * C0 * θ * (Real.log (n : ℝ)) ^ 4 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq0
  have hqn : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq
  obtain ⟨hL0, hM1, hM3, -, hL16, -⟩ := mult_window_discrete_aux2 (n : ℝ) hnR
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.log (4 * (n : ℝ)) := ⟨_, rfl⟩
  rw [← hM] at hσ hM1 hM3
  rw [← hL] at hL0 hM3 hL16 ⊢
  have hMne : M ≠ 0 := by intro h; linarith
  have hσd : σ - 1 / 2 = 1 / (4 * M) := by rw [hσ]; ring
  have hlq0 : 0 ≤ Real.log (4 * (q : ℝ) / θ) := by
    apply Real.log_nonneg
    rw [one_le_div hθ0]; linarith
  have hlq : Real.log (4 * (q : ℝ) / θ) ≤ 6 * L := by
    have h1 : 4 * (q : ℝ) / θ ≤ 16 * (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hθ0]
      have h2 : 1 ≤ θ * (4 * (n : ℝ)) := by rwa [div_le_iff₀ (by positivity)] at hθ
      have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
      linarith only [h2', hqn]
    exact (Real.log_le_log (div_pos (by linarith) hθ0) h1).trans hL16
  have h4 : (Real.log (4 * (q : ℝ) / θ)) ^ 2 ≤ (6 * L) ^ 2 := pow_le_pow_left₀ hlq0 hlq 2
  have h5 : M ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ (by linarith) hM3 2
  have h6 : C0 * θ * Real.log (4 * (q : ℝ) / θ) ^ 2 / (σ - 1 / 2) ^ 2 =
      C0 * θ * Real.log (4 * (q : ℝ) / θ) ^ 2 * (16 * M ^ 2) := by
    rw [hσd]; field_simp; ring
  rw [h6]
  calc C0 * θ * Real.log (4 * (q : ℝ) / θ) ^ 2 * (16 * M ^ 2)
      ≤ C0 * θ * (6 * L) ^ 2 * (16 * (3 * L) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) (by linarith)
          (by positivity) (by positivity)
    _ = 5184 * C0 * θ * L ^ 4 := by ring

theorem mult_window_discrete :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (A B : ℕ) (θ : ℝ),
      2 ≤ n → q ≤ n → 4 ≤ A → A ≤ B → B ≤ 4 * n → 1 / (4 * (n : ℝ)) ≤ θ → θ ≤ 1 / 2 →
      (∑ m ∈ Finset.Ico A B, ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) ≤
        C * ((B : ℝ) ^ 2 * θ * (Real.log (n : ℝ)) ^ 4 +
          ((B : ℝ) - (A : ℝ)) * (Real.log (n : ℝ)) ^ 2) := by
  obtain ⟨C0, hC0, hL2⟩ := smErr_mult_L2
  refine ⟨31104 * C0 + 968, by positivity, ?_⟩
  intro n q _ χ A B θ hn hq hA hAB hB hθ hθ1
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ
  have hAR : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hABR : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  obtain ⟨hL0, hM1, -, -, -, -⟩ := mult_window_discrete_aux2 (n : ℝ) hnR
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 1 / 2 + 1 / (4 * Real.log (4 * (n : ℝ))) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (8 * (n : ℝ)) := ⟨_, rfl⟩
  have hd : 0 < 1 / (4 * Real.log (4 * (n : ℝ))) := one_div_pos.mpr (by linarith)
  have hd1 : 1 / (4 * Real.log (4 * (n : ℝ))) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith
  have hcont := mult_window_discrete_aux1 χ σ η θ hη0 (by linarith)
  have hIb := (hL2 q χ σ η θ (Real.log (A : ℝ)) (Real.log (B : ℝ)) (by linarith) (by linarith)
    hη0 hη1 hθ0 hθ1 (Real.log_le_log (by linarith) hABR)
    (by rw [Real.exp_log (by linarith)]; exact hAR)).trans
    (mult_window_discrete_aux5 C0 θ σ n q hC0 (NeZero.ne q) hn hq hθ hθ1 hσ)
  have hsum : (∑ m ∈ Finset.Ico A B, ∫ u in Real.log (m : ℝ)..Real.log ((m + 1 : ℕ) : ℝ),
      ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
        Real.exp (-(2 * σ * u))) = ∫ u in Real.log (A : ℝ)..Real.log (B : ℝ),
      ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
        Real.exp (-(2 * σ * u)) :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ => Real.log (k : ℝ)) hAB
      (fun k _ => hcont.intervalIntegrable _ _)
  have hpt := fun m (hm : m ∈ Finset.Ico A B) =>
    mult_window_discrete_aux4 χ n B m σ η θ hn hB (hA.trans (Finset.mem_Ico.mp hm).1)
      (Finset.mem_Ico.mp hm).2 hσ hη hθ0 hθ1
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (n : ℝ) := ⟨_, rfl⟩
  rw [← hL] at hIb hpt hL0 ⊢
  calc (∑ m ∈ Finset.Ico A B, ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2)
      ≤ ∑ m ∈ Finset.Ico A B, (6 * (B : ℝ) ^ 2 *
          (∫ u in Real.log (m : ℝ)..Real.log ((m + 1 : ℕ) : ℝ),
            ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
              Real.exp (-(2 * σ * u))) + 968 * L ^ 2) := Finset.sum_le_sum hpt
    _ = 6 * (B : ℝ) ^ 2 * (∫ u in Real.log (A : ℝ)..Real.log (B : ℝ),
          ‖smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u)‖ ^ 2 *
            Real.exp (-(2 * σ * u))) + ((B : ℝ) - (A : ℝ)) * (968 * L ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const, Nat.card_Ico,
          nsmul_eq_mul, Nat.cast_sub hAB]
    _ ≤ 6 * (B : ℝ) ^ 2 * (5184 * C0 * θ * L ^ 4) + ((B : ℝ) - (A : ℝ)) * (968 * L ^ 2) := by
        have h14 := mul_le_mul_of_nonneg_left hIb (by positivity : (0 : ℝ) ≤ 6 * (B : ℝ) ^ 2)
        linarith only [h14]
    _ ≤ (31104 * C0 + 968) * ((B : ℝ) ^ 2 * θ * L ^ 4 + ((B : ℝ) - (A : ℝ)) * L ^ 2) := by
        have h10 : 0 ≤ (B : ℝ) ^ 2 * θ * L ^ 4 := by positivity
        have h11 : 0 ≤ ((B : ℝ) - (A : ℝ)) * L ^ 2 := mul_nonneg (by linarith) (by positivity)
        have h12 : 0 ≤ C0 * (((B : ℝ) - (A : ℝ)) * L ^ 2) := mul_nonneg hC0.le h11
        linarith only [h10, h12]

/-! ### Part III. Additive windows (Saffari and Vaughan) and the mean square bound -/

theorem errTw_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) :
    ‖errTw χ y‖ ≤ (|y| + 2) ^ 2 := by
  have hF : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hT : ∀ k : ℕ, ‖GoldbachSmoothing.twistedCoefficient χ k‖ ≤ (k : ℝ) := by
    intro k
    change ‖χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 : ‖χ (k : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have h2 : ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have h3 : Real.log (k : ℝ) ≤ (k : ℝ) := Real.log_le_self (Nat.cast_nonneg k)
    have h4 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
    calc ‖χ (k : ZMod q)‖ * ArithmeticFunction.vonMangoldt k
        ≤ 1 * ArithmeticFunction.vonMangoldt k := mul_le_mul_of_nonneg_right h1 h4
      _ ≤ (k : ℝ) := by linarith
  have hN : ((⌊y⌋₊ : ℕ) : ℝ) ≤ |y| := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; exact Nat.floor_le h
    · rw [Nat.floor_of_nonpos h, Nat.cast_zero]; exact abs_nonneg y
  have hS : ‖∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k‖ ≤
      ((⌊y⌋₊ : ℕ) + 1 : ℝ) * (⌊y⌋₊ : ℕ) := by
    calc ‖∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k‖
        ≤ ∑ k ∈ Finset.range (⌊y⌋₊ + 1), ‖GoldbachSmoothing.twistedCoefficient χ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (⌊y⌋₊ + 1), ((⌊y⌋₊ : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' : k ≤ ⌊y⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact (hT k).trans (by exact_mod_cast hk')
      _ = ((⌊y⌋₊ : ℕ) + 1 : ℝ) * (⌊y⌋₊ : ℕ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hM : ‖Goldbach.principalFlag χ * (y : ℂ)‖ ≤ |y| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖Goldbach.principalFlag χ‖ * |y| ≤ 1 * |y| := mul_le_mul_of_nonneg_right hF (abs_nonneg y)
      _ = |y| := one_mul _
  have h0 : (0 : ℝ) ≤ ((⌊y⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ |y| := abs_nonneg y
  unfold errTw
  calc ‖(∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k) -
        Goldbach.principalFlag χ * (y : ℂ)‖
      ≤ ‖∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k‖ +
        ‖Goldbach.principalFlag χ * (y : ℂ)‖ := norm_sub_le _ _
    _ ≤ ((⌊y⌋₊ : ℕ) + 1 : ℝ) * (⌊y⌋₊ : ℕ) + |y| := by linarith
    _ ≤ (|y| + 2) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hN) (h0.trans hN)]

theorem errTw_sq_intervalIntegrable_aux1 {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (fun y : ℝ => errTw χ y) := by
  show Measurable (fun y : ℝ =>
    (∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k) -
      Goldbach.principalFlag χ * (y : ℂ))
  exact ((measurable_from_nat (f := fun n : ℕ =>
    ∑ k ∈ Finset.range (n + 1), GoldbachSmoothing.twistedCoefficient χ k)).comp
      Nat.measurable_floor).sub (continuous_const.mul Complex.continuous_ofReal).measurable

theorem errTw_sq_intervalIntegrable {q : ℕ} (χ : DirichletCharacter ℂ q) (c : ℂ)
    (α β a b : ℝ) :
    IntervalIntegrable (fun v : ℝ => ‖c - errTw χ (α + β * v)‖ ^ 2) MeasureTheory.volume a b := by
  have hm : Measurable (fun v : ℝ => ‖c - errTw χ (α + β * v)‖ ^ 2) :=
    ((measurable_const.sub ((errTw_sq_intervalIntegrable_aux1 χ).comp
      (measurable_const.add (measurable_const.mul measurable_id)))).norm).pow_const 2
  obtain ⟨R, hR⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun v : ℝ => α + β * v) (by fun_prop)
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := (‖c‖ + (R + 2) ^ 2) ^ 2) ?_
    hm.aestronglyMeasurable ?_
  · exact (measure_Ioc_lt_top (a := min a b) (b := max a b)).ne
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall ?_)
    intro v hv
    have h1 : |α + β * v| ≤ R := by
      have h := hR v (Set.uIoc_subset_uIcc hv)
      rwa [Real.norm_eq_abs] at h
    have h2 : ‖errTw χ (α + β * v)‖ ≤ (R + 2) ^ 2 :=
      (errTw_norm_le χ _).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have h3 : ‖c - errTw χ (α + β * v)‖ ≤ ‖c‖ + (R + 2) ^ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    have h4 : ‖c - errTw χ (α + β * v)‖ ^ 2 ≤ (‖c‖ + (R + 2) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h3 2
    show ‖‖c - errTw χ (α + β * v)‖ ^ 2‖ ≤ (‖c‖ + (R + 2) ^ 2) ^ 2
    rw [norm_pow, norm_norm]
    exact h4

theorem sv_average_aux0 (A B C : ℂ) : ‖A - B‖ ^ 2 ≤ 2 * ‖A - C‖ ^ 2 + 2 * ‖B - C‖ ^ 2 := by
  have t := norm_sub_le (A - C) (B - C)
  rw [sub_sub_sub_cancel_right] at t
  have t2 := pow_le_pow_left₀ (norm_nonneg _) t 2
  nlinarith [sq_nonneg (‖A - C‖ - ‖B - C‖)]

theorem sv_average_aux1 {q : ℕ} (χ : DirichletCharacter ℂ q) (c : ℂ) (x a b : ℝ) :
    IntervalIntegrable (fun v : ℝ => ‖c - errTw χ (x - v)‖ ^ 2) MeasureTheory.volume a b := by
  have h := errTw_sq_intervalIntegrable χ c x (-1) a b
  have e : (fun v : ℝ => ‖c - errTw χ (x + -1 * v)‖ ^ 2) =
      fun v : ℝ => ‖c - errTw χ (x - v)‖ ^ 2 := by
    funext v
    rw [show x + -1 * v = x - v by ring]
  rwa [e] at h

theorem sv_average_aux2 {q : ℕ} (χ : DirichletCharacter ℂ q) (h x : ℝ) (hh : 0 ≤ h) :
    h * ‖errTw χ x - errTw χ (x - h)‖ ^ 2 ≤
      2 * (∫ v in (2 * h)..(3 * h), ‖errTw χ x - errTw χ (x - v)‖ ^ 2) +
      2 * (∫ v in h..(2 * h), ‖errTw χ (x - h) - errTw χ (x - h - v)‖ ^ 2) := by
  have h1 : h * ‖errTw χ x - errTw χ (x - h)‖ ^ 2 =
      ∫ v in (2 * h)..(3 * h), ‖errTw χ x - errTw χ (x - h)‖ ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h2 : (∫ v in h..(2 * h), ‖errTw χ (x - h) - errTw χ (x - h - v)‖ ^ 2) =
      ∫ v in (2 * h)..(3 * h), ‖errTw χ (x - h) - errTw χ (x - v)‖ ^ 2 := by
    have e := intervalIntegral.integral_comp_sub_right (a := 2 * h) (b := 3 * h)
      (fun v : ℝ => ‖errTw χ (x - h) - errTw χ (x - h - v)‖ ^ 2) h
    rw [show 2 * h - h = h by ring, show 3 * h - h = 2 * h by ring] at e
    rw [← e]
    refine intervalIntegral.integral_congr (fun v _ => ?_)
    show ‖errTw χ (x - h) - errTw χ (x - h - (v - h))‖ ^ 2 =
      ‖errTw χ (x - h) - errTw χ (x - v)‖ ^ 2
    rw [show x - h - (v - h) = x - v by ring]
  have i1 : IntervalIntegrable (fun v : ℝ => 2 * ‖errTw χ x - errTw χ (x - v)‖ ^ 2)
      MeasureTheory.volume (2 * h) (3 * h) := (sv_average_aux1 χ _ _ _ _).const_mul 2
  have i2 : IntervalIntegrable (fun v : ℝ => 2 * ‖errTw χ (x - h) - errTw χ (x - v)‖ ^ 2)
      MeasureTheory.volume (2 * h) (3 * h) := (sv_average_aux1 χ _ _ _ _).const_mul 2
  rw [h1, h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i1 i2]
  exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (i1.add i2)
    (fun v _ => sv_average_aux0 _ _ _)

theorem sv_average {q : ℕ} (χ : DirichletCharacter ℂ q) (h Y : ℕ) (hh : 1 ≤ h) (hY : 2 * h ≤ Y) :
    (h : ℝ) * (∑ m ∈ Finset.Ioc Y (2 * Y), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2) ≤
      2 * ∑ m ∈ Finset.Ioc (Y - h) (2 * Y),
        ∫ v in (h : ℝ)..(3 * (h : ℝ)), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2 := by
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hI0 : ∀ (m : ℕ) (a b : ℝ), a ≤ b →
      0 ≤ ∫ v in a..b, ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2 :=
    fun m a b hab => intervalIntegral.integral_nonneg hab (fun v _ => by positivity)
  have h1 : (∑ m ∈ Finset.Ioc Y (2 * Y), ∫ v in (2 * (h : ℝ))..(3 * (h : ℝ)),
        ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) ≤
      ∑ m ∈ Finset.Ioc (Y - h) (2 * Y), ∫ v in (2 * (h : ℝ))..(3 * (h : ℝ)),
        ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (Nat.sub_le _ _))
      (fun m _ _ => hI0 m _ _ (by linarith))
  have h2 : (∑ m ∈ Finset.Ioc Y (2 * Y), ∫ v in (h : ℝ)..(2 * (h : ℝ)),
        ‖errTw χ ((m - h : ℕ) : ℝ) - errTw χ (((m - h : ℕ) : ℝ) - v)‖ ^ 2) ≤
      ∑ m ∈ Finset.Ioc (Y - h) (2 * Y), ∫ v in (h : ℝ)..(2 * (h : ℝ)),
        ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2 := by
    have inj : Set.InjOn (fun m : ℕ => m - h) (Finset.Ioc Y (2 * Y) : Set ℕ) := by
      intro a ha b hb hab
      have ha' := Finset.mem_Ioc.mp (Finset.mem_coe.mp ha)
      have hb' := Finset.mem_Ioc.mp (Finset.mem_coe.mp hb)
      have hab' : a - h = b - h := hab
      omega
    rw [← Finset.sum_image (f := fun m : ℕ => ∫ v in (h : ℝ)..(2 * (h : ℝ)),
        ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => hI0 m _ _ (by linarith))
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_Ioc] at hm ⊢
    omega
  have h3 : ∀ m ∈ Finset.Ioc Y (2 * Y),
      (h : ℝ) * ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2 ≤
        2 * (∫ v in (2 * (h : ℝ))..(3 * (h : ℝ)),
          ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) +
        2 * (∫ v in (h : ℝ)..(2 * (h : ℝ)),
          ‖errTw χ ((m - h : ℕ) : ℝ) - errTw χ (((m - h : ℕ) : ℝ) - v)‖ ^ 2) := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [Nat.cast_sub (by omega : h ≤ m)]
    exact sv_average_aux2 χ (h : ℝ) (m : ℝ) hh0
  have h4 : ∀ m ∈ Finset.Ioc (Y - h) (2 * Y),
      (∫ v in (h : ℝ)..(3 * (h : ℝ)), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) =
      (∫ v in (h : ℝ)..(2 * (h : ℝ)), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) +
        ∫ v in (2 * (h : ℝ))..(3 * (h : ℝ)), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2 :=
    fun m _ => (intervalIntegral.integral_add_adjacent_intervals (sv_average_aux1 χ _ _ _ _)
      (sv_average_aux1 χ _ _ _ _)).symm
  rw [Finset.sum_congr rfl h4, Finset.sum_add_distrib]
  have h5 := Finset.sum_le_sum h3
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h5
  linarith

theorem sv_theta {q : ℕ} (χ : DirichletCharacter ℂ q) (h Y : ℕ) (hh : 1 ≤ h) (hY : 2 * h ≤ Y) :
    (∑ m ∈ Finset.Ioc (Y - h) (2 * Y),
        ∫ v in (h : ℝ)..(3 * (h : ℝ)), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) ≤
      2 * (Y : ℝ) * ∫ θ in (h : ℝ) / (2 * (Y : ℝ))..(3 * (h : ℝ)) / ((Y : ℝ) - (h : ℝ)),
        ∑ m ∈ Finset.Ioc (Y - h) (2 * Y),
          ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 := by
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hYR : 2 * (h : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hint : ∀ m : ℕ, IntervalIntegrable
      (fun θ : ℝ => ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) MeasureTheory.volume
      ((h : ℝ) / (2 * (Y : ℝ))) ((3 * (h : ℝ)) / ((Y : ℝ) - (h : ℝ))) := by
    intro m
    have e := errTw_sq_intervalIntegrable χ (errTw χ (m : ℝ)) (m : ℝ) (-(m : ℝ))
      ((h : ℝ) / (2 * (Y : ℝ))) ((3 * (h : ℝ)) / ((Y : ℝ) - (h : ℝ)))
    have e2 : ∀ θ : ℝ, (m : ℝ) + -(m : ℝ) * θ = (1 - θ) * (m : ℝ) := fun θ => by ring
    simp only [e2] at e
    exact e
  rw [intervalIntegral.integral_finsetSum (fun m _ => hint m), Finset.mul_sum]
  refine Finset.sum_le_sum (fun m hm => ?_)
  rw [Finset.mem_Ioc] at hm
  obtain ⟨hm1, hm2⟩ := hm
  have hm1R : (Y : ℝ) - (h : ℝ) < (m : ℝ) := by
    have h1 : Y < m + h := by omega
    have h2 : (Y : ℝ) < (m : ℝ) + (h : ℝ) := by exact_mod_cast h1
    linarith
  have hm2R : (m : ℝ) ≤ 2 * (Y : ℝ) := by exact_mod_cast hm2
  have hYh : (0 : ℝ) < (Y : ℝ) - (h : ℝ) := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := by linarith
  have hA : (h : ℝ) / (2 * (Y : ℝ)) ≤ (h : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_left hh0 hmpos hm2R
  have hB : (h : ℝ) / (m : ℝ) ≤ (3 * (h : ℝ)) / (m : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hmpos.le
  have hC : (3 * (h : ℝ)) / (m : ℝ) ≤ (3 * (h : ℝ)) / ((Y : ℝ) - (h : ℝ)) :=
    div_le_div_of_nonneg_left (by linarith) hYh hm1R.le
  have key : (∫ v in (h : ℝ)..(3 * (h : ℝ)), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) =
      (m : ℝ) * ∫ θ in (h : ℝ) / (m : ℝ)..(3 * (h : ℝ)) / (m : ℝ),
        ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 := by
    have e : (m : ℝ) • (∫ θ in (h : ℝ) / (m : ℝ)..(3 * (h : ℝ)) / (m : ℝ),
        ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - θ * (m : ℝ))‖ ^ 2) =
        ∫ v in (h : ℝ) / (m : ℝ) * (m : ℝ)..(3 * (h : ℝ)) / (m : ℝ) * (m : ℝ),
          ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2 :=
      intervalIntegral.smul_integral_comp_mul_right
        (fun v : ℝ => ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - v)‖ ^ 2) (m : ℝ)
    have e2 : ∀ θ : ℝ, (m : ℝ) - θ * (m : ℝ) = (1 - θ) * (m : ℝ) := fun θ => by ring
    rw [div_mul_cancel₀ _ hmpos.ne', div_mul_cancel₀ _ hmpos.ne', smul_eq_mul] at e
    simp only [e2] at e
    exact e.symm
  have hle : (∫ θ in (h : ℝ) / (m : ℝ)..(3 * (h : ℝ)) / (m : ℝ),
        ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) ≤
      ∫ θ in (h : ℝ) / (2 * (Y : ℝ))..(3 * (h : ℝ)) / ((Y : ℝ) - (h : ℝ)),
        ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hA hB hC
      (Filter.Eventually.of_forall (fun θ => by positivity)) (hint m)
  have hnn : 0 ≤ ∫ θ in (h : ℝ) / (2 * (Y : ℝ))..(3 * (h : ℝ)) / ((Y : ℝ) - (h : ℝ)),
        ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (hA.trans (hB.trans hC)) (fun θ => by positivity)
  rw [key]
  exact (mul_le_mul_of_nonneg_left hle hmpos.le).trans (mul_le_mul_of_nonneg_right hm2R hnn)

theorem ms_interior :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (h Y : ℕ),
      2 ≤ n → q ≤ n → 1 ≤ h → 8 * h ≤ Y → Y ≤ n →
      (∑ m ∈ Finset.Ioc Y (2 * Y), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2) ≤
        C * (Y : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨C, hC, hmw⟩ := mult_window_discrete
  refine ⟨1000 * C, by positivity, ?_⟩
  intro n q _ χ h Y hn hq hh hY hYn
  have h1 := sv_average χ h Y hh (by omega)
  have h2 := sv_theta χ h Y hh (by omega)
  have hk : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hy : 8 * (h : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hyn : (Y : ℝ) ≤ (n : ℝ) := by exact_mod_cast hYn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hy0 : (0 : ℝ) < (Y : ℝ) := by linarith
  have hyk : (0 : ℝ) < (Y : ℝ) - (h : ℝ) := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (n : ℝ) := ⟨_, rfl⟩
  have hL2 : 1 / 2 < L := by
    have h3 := Real.log_two_gt_d9
    have h4 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
    rw [hL]; linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (h : ℝ) / (2 * (Y : ℝ)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (3 * (h : ℝ)) / ((Y : ℝ) - (h : ℝ)) := ⟨_, rfl⟩
  rw [← ha, ← hb] at h2
  rw [← hL]
  have ha0 : 0 < a := by rw [ha]; exact div_pos (by linarith) (by linarith)
  have hkk : 8 * (h : ℝ) * (h : ℝ) ≤ (Y : ℝ) * (h : ℝ) :=
    mul_le_mul_of_nonneg_right hy (by linarith)
  have hab : a ≤ b := by
    rw [ha, hb, div_le_div_iff₀ (by linarith) hyk]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < (h : ℝ)) hy0, sq_nonneg (h : ℝ)]
  have hb2 : b ≤ 3 / 7 := by
    rw [hb, div_le_div_iff₀ hyk (by norm_num)]
    linarith
  have ha1 : 1 / (4 * (n : ℝ)) ≤ a := by
    rw [ha, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hk (by linarith : (0 : ℝ) ≤ (n : ℝ))]
  have hw : (Y : ℝ) * b ≤ 24 * (h : ℝ) / 7 := by
    rw [hb, mul_div_assoc', div_le_div_iff₀ hyk (by norm_num)]
    nlinarith
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hw0 : 0 ≤ (Y : ℝ) * b := mul_nonneg hy0.le hb0.le
  have hIco : Finset.Ioc (Y - h) (2 * Y) = Finset.Ico (Y - h + 1) (2 * Y + 1) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C * ((3 * (Y : ℝ)) ^ 2 * b * L ^ 4 +
      ((Y : ℝ) + (h : ℝ)) * L ^ 2) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg hC.le (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hb0.le)
      (by positivity)) (mul_nonneg (by positivity) (sq_nonneg _)))
  have hFle : ∀ θ ∈ Set.Icc a b, (∑ m ∈ Finset.Ioc (Y - h) (2 * Y),
      ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) ≤ K := by
    intro θ hθ
    have h3 := hmw n q χ (Y - h + 1) (2 * Y + 1) θ hn hq (by omega) (by omega) (by omega)
      (ha1.trans hθ.1) (by linarith [hθ.2])
    rw [← hIco, ← hL] at h3
    refine h3.trans ?_
    rw [hK]
    apply mul_le_mul_of_nonneg_left _ hC.le
    push_cast [Nat.cast_sub (show h ≤ Y by omega)]
    have hθ0 : 0 ≤ θ := ha0.le.trans hθ.1
    have h4 : (2 * (Y : ℝ) + 1) ^ 2 ≤ (3 * (Y : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h5 : (2 * (Y : ℝ) + 1) ^ 2 * θ * L ^ 4 ≤ (3 * (Y : ℝ)) ^ 2 * b * L ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul h4 hθ.2 hθ0 (by positivity)) (by positivity)
    linarith
  have hFint : IntervalIntegrable (fun θ : ℝ => ∑ m ∈ Finset.Ioc (Y - h) (2 * Y),
      ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) MeasureTheory.volume a b := by
    have h3 : ∀ m ∈ Finset.Ioc (Y - h) (2 * Y), IntervalIntegrable (fun θ : ℝ =>
        ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) MeasureTheory.volume a b := by
      intro m _
      have h4 := errTw_sq_intervalIntegrable χ (errTw χ (m : ℝ)) (m : ℝ) (-(m : ℝ)) a b
      have h5 : (fun θ : ℝ => ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) =
          (fun v : ℝ => ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) + -(m : ℝ) * v)‖ ^ 2) := by
        funext θ
        rw [show (1 - θ) * (m : ℝ) = (m : ℝ) + -(m : ℝ) * θ by ring]
      rw [h5]; exact h4
    have h6 := IntervalIntegrable.sum (Finset.Ioc (Y - h) (2 * Y)) h3
    convert h6 using 1
    funext θ
    rw [Finset.sum_apply]
  have h6 : (∫ θ in a..b, ∑ m ∈ Finset.Ioc (Y - h) (2 * Y),
      ‖errTw χ (m : ℝ) - errTw χ ((1 - θ) * (m : ℝ))‖ ^ 2) ≤ (b - a) * K := by
    have h8 := intervalIntegral.integral_mono_on hab hFint (intervalIntegrable_const (c := K)) hFle
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h8
  have h7 : (b - a) * K ≤ b * K := mul_le_mul_of_nonneg_right (by linarith) hK0
  have e1 : (Y : ℝ) * (b * K) = C * (9 * (Y : ℝ) * ((Y : ℝ) * b) ^ 2 * L ^ 4 +
      ((Y : ℝ) * b) * ((Y : ℝ) + (h : ℝ)) * L ^ 2) := by
    rw [hK]; ring
  have hL4 : L ^ 2 ≤ 4 * L ^ 4 := by
    have h8 : 1 / 4 ≤ L ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg L) (by linarith : (0 : ℝ) ≤ 4 * L ^ 2 - 1)]
  have e2 : 9 * (Y : ℝ) * ((Y : ℝ) * b) ^ 2 * L ^ 4 ≤
      9 * (Y : ℝ) * (24 * (h : ℝ) / 7) ^ 2 * L ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 hw 2)
      (by positivity)) (by positivity)
  have e3 : ((Y : ℝ) * b) * ((Y : ℝ) + (h : ℝ)) * L ^ 2 ≤
      (24 * (h : ℝ) / 7) * (9 / 8 * (Y : ℝ)) * L ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul hw (by linarith) (by positivity) (by positivity))
      (sq_nonneg L)
  have e4 : (h : ℝ) * (Y : ℝ) * L ^ 2 ≤ (h : ℝ) ^ 2 * (Y : ℝ) * (4 * L ^ 4) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith) hy0.le) hL4 (sq_nonneg L)
      (by positivity)
  have e0 : (0 : ℝ) ≤ (Y : ℝ) * (h : ℝ) ^ 2 * L ^ 4 := by positivity
  have e5 : (Y : ℝ) * (b * K) ≤ C * (122 * (Y : ℝ) * (h : ℝ) ^ 2 * L ^ 4) := by
    rw [e1]
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith
  have e6 : 0 ≤ C * ((Y : ℝ) * (h : ℝ) ^ 2 * L ^ 4) := mul_nonneg hC.le e0
  have e7 := mul_le_mul_of_nonneg_left (h6.trans h7) hy0.le
  have hfin : (h : ℝ) * (∑ m ∈ Finset.Ioc Y (2 * Y),
      ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2) ≤
      (h : ℝ) * (1000 * C * (Y : ℝ) * (h : ℝ) * L ^ 4) := by
    linarith
  exact le_of_mul_le_mul_left hfin (by linarith)

theorem dyadic_sum_le (c : ℕ → ℝ) (hc : ∀ m, 0 ≤ c m) (K : ℝ) (hK : 0 ≤ K) (Y0 n : ℕ)
    (hY0 : 1 ≤ Y0)
    (hblock : ∀ Y : ℕ, Y0 ≤ Y → Y ≤ n → (∑ m ∈ Finset.Ioc Y (2 * Y), c m) ≤ K * (Y : ℝ)) :
    (∑ m ∈ Finset.Ioc Y0 n, c m) ≤ 3 * K * (n : ℝ) := by
  have key : ∀ N : ℕ, N ≤ n → (∑ m ∈ Finset.Ioc Y0 N, c m) ≤ 3 * K * (N : ℝ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN
      rcases Nat.lt_or_ge Y0 N with h | h
      · obtain ⟨Y, hY1, hY2, hY3⟩ : ∃ Y, Y < N ∧ N ≤ 2 * Y ∧ 2 * Y ≤ N + 1 :=
          ⟨(N + 1) / 2, by omega, by omega, by omega⟩
        rcases Nat.lt_or_ge Y Y0 with h2 | h2
        · have h3 : (∑ m ∈ Finset.Ioc Y0 N, c m) ≤ ∑ m ∈ Finset.Ioc Y0 (2 * Y0), c m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right (by omega))
              (fun m _ _ => hc m)
          have h4 := hblock Y0 le_rfl (by omega)
          have h5 : (Y0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.le
          have h6 : K * (Y0 : ℝ) ≤ K * (N : ℝ) := mul_le_mul_of_nonneg_left h5 hK
          have h7 : 0 ≤ K * (N : ℝ) := mul_nonneg hK (Nat.cast_nonneg N)
          linarith
        · have h3 := Finset.sum_Ioc_consecutive c h2 hY1.le
          have h4 : (∑ m ∈ Finset.Ioc Y N, c m) ≤ ∑ m ∈ Finset.Ioc Y (2 * Y), c m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hY2)
              (fun m _ _ => hc m)
          have h5 := hblock Y h2 (by omega)
          have h6 := ih Y hY1 (by omega)
          have h7 : (4 : ℝ) * (Y : ℝ) ≤ 3 * (N : ℝ) := by
            have h8 : 4 * Y ≤ 3 * N := by omega
            exact_mod_cast h8
          have h9 : K * ((4 : ℝ) * (Y : ℝ)) ≤ K * (3 * (N : ℝ)) := mul_le_mul_of_nonneg_left h7 hK
          linarith
      · rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (by norm_num) hK) (Nat.cast_nonneg N)
  exact key n le_rfl

theorem ms_vonMangoldt_aux1 {q : ℕ} (χ : DirichletCharacter ℂ q) (m h n : ℕ) (hmh : h ≤ m)
    (hmn : m ≤ n) :
    winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
        (Finset.Icc (m + 1 - h) (min m n)) =
      errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ)) := by
  rw [min_eq_left hmn, show (m : ℝ) - (h : ℝ) = ((m - h : ℕ) : ℝ) by rw [Nat.cast_sub hmh],
    show m + 1 - h = m - h + 1 by omega]
  unfold winErr errTw
  rw [Nat.floor_natCast, Nat.floor_natCast, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sub _ (by omega : m - h + 1 ≤ m + 1), Nat.card_Ico,
    show m + 1 - (m - h + 1) = h by omega]
  have e4 : ∀ k : ℕ, GoldbachSmoothing.twistedCoefficient χ k =
      (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q) := fun k => mul_comm _ _
  simp only [e4]
  by_cases hχ : χ = 1
  · have hfl : Goldbach.principalFlag χ = 1 := by simp [Goldbach.principalFlag, hχ]
    rw [ite_eq_left hχ, hfl]
    push_cast [Nat.cast_sub hmh]
    ring
  · have hfl : Goldbach.principalFlag χ = 0 := by simp [Goldbach.principalFlag, hχ]
    rw [ite_eq_right hχ, hfl]
    ring

theorem ms_vonMangoldt :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q h : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ n → q ≤ n → 1 ≤ h → h ≤ n →
      (∑ m ∈ Finset.range (n + 1 + h),
        ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
          (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) ≤
        C * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨C1, hC1, hb1⟩ := GoldbachGRHCharacter.twistedMangoldtInterval grh
  obtain ⟨C2, hC2, hb2⟩ := ms_interior
  refine ⟨810 * C1 ^ 2 + 3 * C2, by positivity, ?_⟩
  intro n q h _ χ hn hq hh hhn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqn : (q : ℝ) ≤ n := by exact_mod_cast hq
  have hL0 : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog0 : 0 ≤ Real.log (2 * (q : ℝ) * (n : ℝ)) := by
    apply Real.log_nonneg
    nlinarith
  have hlog : Real.log (2 * (q : ℝ) * (n : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
    have h1 : Real.log (2 * (q : ℝ) * (n : ℝ)) ≤ Real.log ((n : ℝ) ^ 3) := by
      apply Real.log_le_log (by positivity)
      calc 2 * (q : ℝ) * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) := by gcongr
        _ = (n : ℝ) ^ 3 := by ring
    rw [Real.log_pow] at h1
    exact_mod_cast h1
  have hpt : ∀ m : ℕ, ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
      (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2 ≤ 81 * C1 ^ 2 * n * Real.log (n : ℝ) ^ 4 := by
    intro m
    have h1 : ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
        (Finset.Icc (m + 1 - h) (min m n))‖ ≤
        C1 * Real.sqrt (n : ℝ) * (3 * Real.log (n : ℝ)) ^ 2 := by
      by_cases hab : m + 1 - h ≤ min m n
      · refine (hb1 q χ n (m + 1 - h) (min m n) hn hab (min_le_right _ _)).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog 2)
          (mul_nonneg hC1.le (Real.sqrt_nonneg _))
      · have h0 : winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
            (Finset.Icc (m + 1 - h) (min m n)) = 0 := by
          rw [Finset.Icc_eq_empty hab]
          simp [winErr]
        rw [h0, norm_zero]
        positivity
    calc ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
          (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2
        ≤ (C1 * Real.sqrt (n : ℝ) * (3 * Real.log (n : ℝ)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 81 * C1 ^ 2 * Real.sqrt (n : ℝ) ^ 2 * Real.log (n : ℝ) ^ 4 := by ring
      _ = 81 * C1 ^ 2 * n * Real.log (n : ℝ) ^ 4 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hdy : (∑ m ∈ Finset.Ioc (8 * h) n,
      ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2) ≤
      3 * (C2 * h * Real.log (n : ℝ) ^ 4) * n := by
    apply dyadic_sum_le (fun m : ℕ => ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2)
      (fun m => by positivity) (C2 * h * Real.log (n : ℝ) ^ 4) (by positivity) (8 * h) n
      (by omega)
    intro Y hY hYn
    calc (∑ m ∈ Finset.Ioc Y (2 * Y), ‖errTw χ (m : ℝ) - errTw χ ((m : ℝ) - (h : ℝ))‖ ^ 2)
        ≤ C2 * (Y : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := hb2 n q χ h Y hn hq hh hY hYn
      _ = C2 * h * Real.log (n : ℝ) ^ 4 * Y := by ring
  have hA : (∑ m ∈ (Finset.range (n + 1 + h)).filter (fun m => 8 * h < m ∧ m ≤ n),
      ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
        (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) ≤
      3 * (C2 * h * Real.log (n : ℝ) ^ 4) * n := by
    have hs : (Finset.range (n + 1 + h)).filter (fun m => 8 * h < m ∧ m ≤ n) =
        Finset.Ioc (8 * h) n := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      omega
    rw [hs]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_)) hdy
    rw [ms_vonMangoldt_aux1 χ m h n (by have := (Finset.mem_Ioc.mp hm).1; omega)
      (Finset.mem_Ioc.mp hm).2]
  have hB : (∑ m ∈ (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)),
      ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
        (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) ≤
      10 * h * (81 * C1 ^ 2 * n * Real.log (n : ℝ) ^ 4) := by
    have hcard : ((Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n))).card ≤
        10 * h := by
      have hsub : (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)) ⊆
          Finset.range (8 * h + 1) ∪ Finset.Ico (n + 1) (n + 1 + h) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hm ⊢
        omega
      calc ((Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n))).card
          ≤ (Finset.range (8 * h + 1) ∪ Finset.Ico (n + 1) (n + 1 + h)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.range (8 * h + 1)).card + (Finset.Ico (n + 1) (n + 1 + h)).card :=
            Finset.card_union_le _ _
        _ ≤ 10 * h := by rw [Finset.card_range, Nat.card_Ico]; omega
    calc (∑ m ∈ (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)),
          ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
            (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2)
        ≤ ∑ _m ∈ (Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n)),
            81 * C1 ^ 2 * n * Real.log (n : ℝ) ^ 4 := Finset.sum_le_sum fun m _ => hpt m
      _ = (((Finset.range (n + 1 + h)).filter (fun m => ¬ (8 * h < m ∧ m ≤ n))).card : ℝ) *
            (81 * C1 ^ 2 * n * Real.log (n : ℝ) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 10 * h * (81 * C1 ^ 2 * n * Real.log (n : ℝ) ^ 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1 + h))
    (fun m => 8 * h < m ∧ m ≤ n)]
  calc _ ≤ 3 * (C2 * h * Real.log (n : ℝ) ^ 4) * n +
        10 * h * (81 * C1 ^ 2 * n * Real.log (n : ℝ) ^ 4) := add_le_add hA hB
    _ = (810 * C1 ^ 2 + 3 * C2) * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by ring

theorem ms_prime_aux1 (k : ℕ) :
    0 ≤ (ArithmeticFunction.vonMangoldt k : ℝ) - GoldbachFourthMoment.primeWeight k := by
  unfold GoldbachFourthMoment.primeWeight
  by_cases hk : Nat.Prime k
  · simp [hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
  · simp [hk, ArithmeticFunction.vonMangoldt_nonneg]

theorem ms_prime_aux2 (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range (n + 1),
      ((ArithmeticFunction.vonMangoldt k : ℝ) - GoldbachFourthMoment.primeWeight k)) ≤
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have hp : Chebyshev.psi (n : ℝ) =
      ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
  have ht : Chebyshev.theta (n : ℝ) =
      ∑ k ∈ Finset.range (n + 1), GoldbachFourthMoment.primeWeight k :=
    GoldbachFourthMoment.theta_eq_prime_log_sum n
  rw [Finset.sum_sub_distrib, ← hp, ← ht]
  exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

theorem ms_prime_aux3 (g : ℕ → ℝ) (n h : ℕ) :
    (∑ m ∈ Finset.range (n + 1 + h), ∑ k ∈ Finset.Icc (m + 1 - h) (min m n), g k) =
      (h : ℝ) * ∑ k ∈ Finset.range (n + 1), g k := by
  rw [Finset.sum_comm' (s' := fun k => Finset.Ico k (k + h)) (t' := Finset.range (n + 1))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  · intro m k
    simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_Ico, le_min_iff]
    omega

theorem ms_prime_aux4 {q : ℕ} (χ : DirichletCharacter ℂ q) (w v : ℕ → ℂ) (g : ℕ → ℝ)
    (hg : ∀ k, 0 ≤ g k) (hw : ∀ k, w k = v k - (g k : ℂ)) (I : Finset ℕ) :
    ‖winErr w χ I‖ ^ 2 ≤ 2 * ‖winErr v χ I‖ ^ 2 + 2 * (∑ k ∈ I, g k) ^ 2 := by
  have hsplit : winErr w χ I = winErr v χ I - ∑ k ∈ I, (g k : ℂ) * χ (k : ZMod q) := by
    simp only [winErr, hw, sub_mul, Finset.sum_sub_distrib]
    ring
  have hb : ‖∑ k ∈ I, (g k : ℂ) * χ (k : ZMod q)‖ ≤ ∑ k ∈ I, g k := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg k)]
    exact mul_le_of_le_one_right (hg k) (χ.norm_le_one _)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have h1 : ‖winErr v χ I - ∑ k ∈ I, (g k : ℂ) * χ (k : ZMod q)‖ ^ 2 ≤
      (‖winErr v χ I‖ + ‖∑ k ∈ I, (g k : ℂ) * χ (k : ZMod q)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  rw [hsplit]
  nlinarith [sq_nonneg (‖winErr v χ I‖ - ‖∑ k ∈ I, (g k : ℂ) * χ (k : ZMod q)‖)]

theorem ms_prime :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q h : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      2 ≤ n → q ≤ n → 1 ≤ h → h ≤ n →
      (∑ m ∈ Finset.range (n + 1 + h),
        ‖winErr GoldbachGRHWindow.primeLog χ (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) ≤
        C * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨C, hC, hms⟩ := ms_vonMangoldt
  refine ⟨2 * C + 32, by positivity, ?_⟩
  intro n q h _ χ hn hqn hh hhn
  have hV := hms n q h χ hn hqn hh hhn
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hnR
    linarith [Real.log_two_gt_d9]
  have hL1 : (1 / 4 : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
  have hL2 : Real.log (n : ℝ) ^ 2 ≤ 4 * Real.log (n : ℝ) ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hL1 (sq_nonneg (Real.log (n : ℝ)))]
  let g : ℕ → ℝ := fun k =>
    (ArithmeticFunction.vonMangoldt k : ℝ) - GoldbachFourthMoment.primeWeight k
  have hg : ∀ k, 0 ≤ g k := ms_prime_aux1
  have hw : ∀ k, GoldbachGRHWindow.primeLog k =
      (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) k - ((g k : ℝ) : ℂ) := by
    intro k
    simp only [g, Complex.ofReal_sub, GoldbachGRHWindow.primeLog,
      GoldbachFourthMoment.primeWeight]
    ring
  have hG0 : 0 ≤ ∑ k ∈ Finset.range (n + 1), g k := Finset.sum_nonneg fun k _ => hg k
  have hGle : ∑ k ∈ Finset.range (n + 1), g k ≤ 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
    ms_prime_aux2 n (by omega)
  have hG2 : (∑ k ∈ Finset.range (n + 1), g k) ^ 2 ≤ 4 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ hG0 hGle 2
    have h2 : (2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ^ 2 =
        4 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      norm_num
    linarith
  have hpt : ∀ m ∈ Finset.range (n + 1 + h),
      ‖winErr GoldbachGRHWindow.primeLog χ (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2 ≤
        2 * ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
            (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2 +
          2 * ((∑ k ∈ Finset.range (n + 1), g k) *
            ∑ k ∈ Finset.Icc (m + 1 - h) (min m n), g k) := by
    intro m _
    have h1 := ms_prime_aux4 χ GoldbachGRHWindow.primeLog
      (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) g hg hw
      (Finset.Icc (m + 1 - h) (min m n))
    have h2 : (∑ k ∈ Finset.Icc (m + 1 - h) (min m n), g k) ≤
        ∑ k ∈ Finset.range (n + 1), g k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hg k
      have h3 := (Finset.mem_Icc.mp hk).2
      exact Finset.mem_range.mpr (by omega)
    have h3 : 0 ≤ ∑ k ∈ Finset.Icc (m + 1 - h) (min m n), g k :=
      Finset.sum_nonneg fun k _ => hg k
    nlinarith [mul_le_mul_of_nonneg_right h2 h3]
  calc _ ≤ ∑ m ∈ Finset.range (n + 1 + h),
          (2 * ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
              (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2 +
            2 * ((∑ k ∈ Finset.range (n + 1), g k) *
              ∑ k ∈ Finset.Icc (m + 1 - h) (min m n), g k)) := Finset.sum_le_sum hpt
    _ = 2 * (∑ m ∈ Finset.range (n + 1 + h),
          ‖winErr (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) χ
            (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) +
          2 * ((h : ℝ) * (∑ k ∈ Finset.range (n + 1), g k) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          ms_prime_aux3]
        ring
    _ ≤ 2 * (C * (n : ℝ) * (h : ℝ) * Real.log (n : ℝ) ^ 4) +
          2 * ((h : ℝ) * (4 * (n : ℝ) * Real.log (n : ℝ) ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_left hG2 (Nat.cast_nonneg (α := ℝ) h)
        linarith
    _ ≤ (2 * C + 32) * (n : ℝ) * (h : ℝ) * Real.log (n : ℝ) ^ 4 := by
        have h1 : 0 ≤ (n : ℝ) * (h : ℝ) := by positivity
        have h2 := mul_le_mul_of_nonneg_left hL2 h1
        nlinarith

/-! ### Part IV. Energy at one denominator in mean square form -/

noncomputable def additive_window_l2_rs {q : ℕ} [NeZero q] (I : Finset ℕ) (w : ℕ → ℂ)
    (r : ZMod q) : ℂ :=
  ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), w k

noncomputable def additive_window_l2_re {q : ℕ} [NeZero q] (I : Finset ℕ) (w : ℕ → ℂ)
    (r : ZMod q) : ℂ :=
  additive_window_l2_rs I w r - if IsUnit r then (I.card : ℂ) / (q.totient : ℂ) else 0

theorem additive_window_l2_aux1 {q : ℕ} [NeZero q] (I : Finset ℕ) (w : ℕ → ℂ)
    (K : ZMod q → ℂ) :
    (∑ r : ZMod q, additive_window_l2_rs I w r * K r) =
      ∑ k ∈ I, w k * K (k : ZMod q) := by
  calc
    _ = ∑ r : ZMod q, ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r),
        w k * K (k : ZMod q) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [additive_window_l2_rs, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    _ = _ := Finset.sum_fiberwise I (fun k => (k : ZMod q)) _

theorem additive_window_l2_aux2 {q : ℕ} [NeZero q] (F : ZMod q → ℂ) :
    (∑ r : ZMod q, if IsUnit r then F r else 0) = ∑ u : (ZMod q)ˣ, F (u : ZMod q) := by
  classical
  rw [← Finset.sum_filter]
  have hs : (Finset.univ : Finset (ZMod q)).filter IsUnit =
      (Finset.univ : Finset (ZMod q)ˣ).map ⟨(↑), Units.val_injective⟩ := by
    ext r
    rw [Finset.mem_filter, Finset.mem_map]
    exact ⟨fun h => ⟨h.2.unit, Finset.mem_univ _, h.2.unit_spec⟩,
      fun ⟨u, _, hu⟩ => ⟨Finset.mem_univ _, ⟨u, hu⟩⟩⟩
  rw [hs, Finset.sum_map]
  rfl

theorem additive_window_l2_aux3 {q : ℕ} [NeZero q] (I : Finset ℕ) (w : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) :
    (∑ r : ZMod q, additive_window_l2_re I w r * χ r) = winErr w χ I := by
  classical
  unfold additive_window_l2_re winErr
  simp only [sub_mul, Finset.sum_sub_distrib, additive_window_l2_aux1]
  congr 1
  have hs : (∑ r : ZMod q, (if IsUnit r then (I.card : ℂ) / (q.totient : ℂ) else 0) * χ r) =
      ((I.card : ℂ) / (q.totient : ℂ)) * (∑ r : ZMod q, χ r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : IsUnit r
    · rw [ite_eq_left hr]
    · rw [ite_eq_right hr, MulChar.map_nonunit χ hr, zero_mul, mul_zero]
  rw [hs]
  by_cases hχ : χ = 1
  · subst χ
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient, ite_eq_left rfl]
    exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne')
  · rw [MulChar.sum_eq_zero_of_ne_one hχ, mul_zero, ite_eq_right hχ]

theorem additive_window_l2_aux4 {q : ℕ} [NeZero q] (I : Finset ℕ) (w : ℕ → ℂ) (a : ZMod q) :
    (∑ r : ZMod q, additive_window_l2_re I w r * ZMod.stdAddChar (a * r)) =
      ∑ k ∈ I, (w k * ZMod.stdAddChar (a * (k : ZMod q)) -
        GoldbachGRHWindow.additiveModel q a) := by
  classical
  simp only [additive_window_l2_re, sub_mul, Finset.sum_sub_distrib, additive_window_l2_aux1]
  congr 1
  calc
    _ = ((I.card : ℂ) / (q.totient : ℂ)) *
        (∑ r : ZMod q, if IsUnit r then ZMod.stdAddChar (a * r) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : IsUnit r
      · rw [ite_eq_left hr, ite_eq_left hr]
      · rw [ite_eq_right hr, ite_eq_right hr, zero_mul, mul_zero]
    _ = _ := by
      rw [additive_window_l2_aux2, Finset.sum_const, nsmul_eq_mul]
      unfold GoldbachGRHWindow.additiveModel
      simp only [div_eq_mul_inv]
      ring

theorem additive_window_l2 {q : ℕ} [NeZero q] (I : Finset ℕ) (w : ℕ → ℂ) (P : ℝ) (hP : 0 ≤ P)
    (hnon : (∑ k ∈ I.filter (fun k : ℕ => ¬ IsUnit (k : ZMod q)), ‖w k‖) ≤ P) :
    (∑ a : ZMod q, ‖∑ k ∈ I, (w k * ZMod.stdAddChar (a * (k : ZMod q)) -
        GoldbachGRHWindow.additiveModel q a)‖ ^ 2) ≤
      (q : ℝ) / (q.totient : ℝ) * (∑ χ : DirichletCharacter ℂ q, ‖winErr w χ I‖ ^ 2) +
        (q : ℝ) * P ^ 2 := by
  classical
  have _ := hP
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hU : (∑ r ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
      ‖additive_window_l2_re I w r‖ ^ 2) =
      1 / (q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖winErr w χ I‖ ^ 2 := by
    have h := GoldbachGRHWindow.multiplicative_energy (q := q) (additive_window_l2_re I w)
    simp only [additive_window_l2_aux3] at h
    rw [h, ← mul_assoc, one_div, inv_mul_cancel₀ hφ.ne', one_mul]
  have hV : (∑ r ∈ (Finset.univ : Finset (ZMod q)).filter (fun r => ¬ IsUnit r),
      ‖additive_window_l2_re I w r‖) ≤ P := by
    calc
      _ ≤ ∑ r ∈ (Finset.univ : Finset (ZMod q)).filter (fun r => ¬ IsUnit r),
          ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), ‖w k‖ := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr' : ¬ IsUnit r := (Finset.mem_filter.mp hr).2
        rw [additive_window_l2_re, additive_window_l2_rs, ite_eq_right hr', sub_zero]
        exact norm_sum_le _ _
      _ = ∑ k ∈ I.filter (fun k : ℕ => ¬ IsUnit (k : ZMod q)), ‖w k‖ := by
        rw [Finset.sum_fiberwise_eq_sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      _ ≤ _ := hnon
  have hN : (∑ r ∈ (Finset.univ : Finset (ZMod q)).filter (fun r => ¬ IsUnit r),
      ‖additive_window_l2_re I w r‖ ^ 2) ≤ P ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hV 2)
  have h1 := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))
  have h2 : (q : ℝ) * (1 / (q.totient : ℝ) *
      ∑ χ : DirichletCharacter ℂ q, ‖winErr w χ I‖ ^ 2) =
      (q : ℝ) / (q.totient : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖winErr w χ I‖ ^ 2 := by ring
  simp_rw [← additive_window_l2_aux4]
  rw [GoldbachGRHWindow.additive_energy,
    ← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ZMod q))) (p := IsUnit),
    hU, mul_add, h2]
  exact add_le_add le_rfl h1

theorem per_denominator_energy_l2_aux1 (n h m : ℕ) :
    (Finset.range (n + 1)).filter (fun k => m + 1 - h ≤ k ∧ k ≤ m) =
      Finset.Icc (m + 1 - h) (min m n) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, le_min_iff]
  omega

theorem per_denominator_energy_l2_aux2 {q : ℕ} [NeZero q] (n h m : ℕ) :
    (∑ a : ZMod q,
        ‖GoldbachWindow.moving (n + 1) h (GoldbachGRHAnalytic.errorCoeff a) m‖ ^ 2) ≤
      (q : ℝ) / (q.totient : ℝ) * (∑ χ : DirichletCharacter ℂ q,
          ‖winErr GoldbachGRHWindow.primeLog χ (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) +
        (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have ht := additive_window_l2 (q := q) (Finset.Icc (m + 1 - h) (min m n))
    GoldbachGRHWindow.primeLog (Real.log (q : ℝ)) (Real.log_nonneg hq)
    (GoldbachGRHWindow.primeLog_nonunit_mass_le (q := q) _)
  have hm : ∀ a : ZMod q,
      GoldbachWindow.moving (n + 1) h (GoldbachGRHAnalytic.errorCoeff a) m =
        ∑ k ∈ Finset.Icc (m + 1 - h) (min m n),
          (GoldbachGRHWindow.primeLog k * ZMod.stdAddChar (a * (k : ZMod q)) -
            GoldbachGRHWindow.additiveModel q a) := by
    intro a
    rw [GoldbachWindow.moving_eq_sum, per_denominator_energy_l2_aux1]
    rfl
  simp_rw [hm]
  exact ht

theorem per_denominator_energy_l2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q H : ℕ) [NeZero q], 2 ≤ n → q ≤ n →
      0 < GoldbachGRHArcs.radius n H q → GoldbachGRHArcs.radius n H q ≤ 1 / 24 →
      1 ≤ ((n + 1 : ℕ) : ℝ) * GoldbachGRHArcs.radius n H q →
      (∑ a : ZMod q, ∫ β in (-(GoldbachGRHArcs.radius n H q))..(GoldbachGRHArcs.radius n H q),
          ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2) ≤
        C * (H : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨C, hC, hms⟩ := ms_prime
  refine ⟨96 * (C + 12), by positivity, ?_⟩
  intro n q H _ hn hqn hr0 hr24 hrn
  have hrdef : GoldbachGRHArcs.radius n H q = (H : ℝ) / ((q : ℝ) * (n : ℝ)) := rfl
  set r := GoldbachGRHArcs.radius n H q with hr
  set h := ⌊1 / (12 * r)⌋₊ with hh
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hqnR : (q : ℝ) ≤ n := by exact_mod_cast hqn
  have hqn0 : 0 < (q : ℝ) * (n : ℝ) := by positivity
  have hz : 0 < 12 * r := by positivity
  have hrec : 2 ≤ 1 / (12 * r) := (le_div_iff₀ hz).2 (by linarith)
  have hh2 : 2 ≤ h := Nat.le_floor (by exact_mod_cast hrec)
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh2
  have hh0 : (0 : ℝ) < h := by linarith
  have hhhi : (h : ℝ) ≤ 1 / (12 * r) := Nat.floor_le (by positivity)
  have hhr : (h : ℝ) * (12 * r) ≤ 1 := (le_div_iff₀ hz).1 hhhi
  have hwidth : 6 * (h : ℝ) * r ≤ 1 := by nlinarith only [hhr, hr0, hhR]
  have hfl : 1 / (12 * r) < (h : ℝ) + 1 := Nat.lt_floor_add_one (1 / (12 * r))
  have hhlo : 1 ≤ 24 * r * (h : ℝ) := by
    have h1 : 1 < ((h : ℝ) + 1) * (12 * r) := (div_lt_iff₀ hz).1 hfl
    nlinarith only [h1, hhR, hr0]
  have hhn12 : (h : ℝ) * 12 ≤ (n : ℝ) + 1 := by
    refine le_of_mul_le_mul_right ?_ hr0
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * r := by
      have h2 := hrn
      push_cast at h2
      exact h2
    calc (h : ℝ) * 12 * r = (h : ℝ) * (12 * r) := by ring
      _ ≤ 1 := hhr
      _ ≤ _ := h1
  have hhn : h ≤ n := by
    have h1 : (h : ℝ) ≤ n := by linarith
    exact_mod_cast h1
  have hscale : (q : ℝ) * (n : ℝ) ≤ 24 * (H : ℝ) * (h : ℝ) := by
    have h1 : r * ((q : ℝ) * (n : ℝ)) = (H : ℝ) := by
      rw [hrdef]
      field_simp
    calc (q : ℝ) * (n : ℝ) = 1 * ((q : ℝ) * (n : ℝ)) := by ring
      _ ≤ 24 * r * (h : ℝ) * ((q : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_right hhlo hqn0.le
      _ = 24 * (r * ((q : ℝ) * (n : ℝ))) * (h : ℝ) := by ring
      _ = _ := by rw [h1]
  have hL : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have ht := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hnR
    linarith [Real.log_two_gt_d9]
  have hlq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR
  have hlq : Real.log (q : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) hqnR
  have hl2 : (Real.log (q : ℝ)) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 4 := by
    have h1 := pow_le_pow_left₀ hlq0 hlq 2
    have h2 : 1 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hL]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.log (n : ℝ)))
    nlinarith only [h1, h3]
  have hcnt : ((n + 1 + h : ℕ) : ℝ) ≤ 3 * (n : ℝ) * (h : ℝ) := by
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.2 hnR) (sub_nonneg.2 hhR), hnR, hhR]
  have hCard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hlf : (h : ℝ) ^ 2 / 4 * (∑ a : ZMod q, ∫ β in (-r)..r,
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2) ≤
      ∑ m ∈ Finset.range (n + 1 + h), ∑ a : ZMod q,
        ‖GoldbachWindow.moving (n + 1) h (GoldbachGRHAnalytic.errorCoeff a) m‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ a : ZMod q, ∑ m ∈ Finset.range (n + 1 + h),
          ‖GoldbachWindow.moving (n + 1) h (GoldbachGRHAnalytic.errorCoeff a) m‖ ^ 2 :=
        Finset.sum_le_sum fun a _ =>
          GoldbachWindow.low_frequency_le (n + 1) h _ r (by omega) hr0.le hwidth
      _ = _ := Finset.sum_comm
  have hwin : (∑ m ∈ Finset.range (n + 1 + h), ∑ a : ZMod q,
        ‖GoldbachWindow.moving (n + 1) h (GoldbachGRHAnalytic.errorCoeff a) m‖ ^ 2) ≤
      (C + 12) * ((q : ℝ) * (n : ℝ)) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
    calc
      _ ≤ ∑ m ∈ Finset.range (n + 1 + h),
          ((q : ℝ) / (q.totient : ℝ) * (∑ χ : DirichletCharacter ℂ q,
            ‖winErr GoldbachGRHWindow.primeLog χ (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) +
          (q : ℝ) * (Real.log (q : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun m _ => per_denominator_energy_l2_aux2 n h m
      _ = (q : ℝ) / (q.totient : ℝ) * (∑ χ : DirichletCharacter ℂ q,
            ∑ m ∈ Finset.range (n + 1 + h),
              ‖winErr GoldbachGRHWindow.primeLog χ (Finset.Icc (m + 1 - h) (min m n))‖ ^ 2) +
          ((n + 1 + h : ℕ) : ℝ) * ((q : ℝ) * (Real.log (q : ℝ)) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      _ ≤ (q : ℝ) / (q.totient : ℝ) * (∑ _χ : DirichletCharacter ℂ q,
            C * (n : ℝ) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4) +
          (3 * (n : ℝ) * (h : ℝ)) * ((q : ℝ) * (4 * (Real.log (n : ℝ)) ^ 4)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ =>
          hms n q h χ hn hqn (by omega) hhn) (by positivity)) ?_
        exact mul_le_mul hcnt (mul_le_mul_of_nonneg_left hl2 (by positivity))
          (by positivity) (by positivity)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul]
        field_simp
        ring
  have hfin : (h : ℝ) ^ 2 / 4 * (∑ a : ZMod q, ∫ β in (-r)..r,
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2) ≤
      (h : ℝ) ^ 2 / 4 * (96 * (C + 12) * (H : ℝ) * (Real.log (n : ℝ)) ^ 4) := by
    calc
      _ ≤ (C + 12) * ((q : ℝ) * (n : ℝ)) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := hlf.trans hwin
      _ ≤ (C + 12) * (24 * (H : ℝ) * (h : ℝ)) * (h : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
        gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left hfin (div_pos (pow_pos hh0 2) (by norm_num))

/-! ### Part V. The square-root level cells -/

theorem sqrt_geometry :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 ≤ GoldbachGRHBudget.narrow n ∧
      GoldbachGRHBudget.narrow n ≤ GoldbachGRHBudget.cutoff n ∧
      GoldbachGRHBudget.cutoff n < Q2 n ∧ Q2 n ≤ H2 n ∧ GoldbachGRHBudget.width n ≤ H2 n ∧
      24 * H2 n ≤ n ∧ 2 * H2 n * Q2 n < n ∧ 24 * GoldbachGRHBudget.width n ≤ n := by
  have hS := Conjectures.Goldbach.SqrtArcSeparationScale
  dsimp only at hS
  obtain ⟨N, hN⟩ := hS
  have hroot : ∀ᶠ n : ℕ in atTop, (12 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (12 : ℝ))
  filter_upwards [GoldbachGRHBudget.eventual_geometry, eventually_ge_atTop N, hroot]
    with n hg hn h12
  obtain ⟨h2, hQ0, hQ, -, hW, -⟩ := hg
  obtain ⟨hU, hB⟩ := hN n hn
  change GoldbachGRHBudget.cutoff n < Q2 n at hU
  change 2 * H2 n * Q2 n < n at hB
  have hc : 12 ≤ GoldbachGRHBudget.cutoff n := Nat.le_floor (by exact_mod_cast h12)
  have hQH : Q2 n ≤ H2 n := by
    have h := Nat.mul_le_mul_left (256 * Q2 n) hQ0
    unfold H2
    omega
  have hWH : GoldbachGRHBudget.width n ≤ H2 n := by
    unfold GoldbachGRHBudget.width H2
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 256 hU.le)
  have h24 : 24 * H2 n ≤ n := by
    have h := Nat.mul_le_mul_left (2 * H2 n) (show 12 ≤ Q2 n by omega)
    omega
  exact ⟨h2, hQ0, hQ, hU, hQH, hWH, h24, hB, hW⟩

theorem sqrt_size_aux1 (n : ℕ) (hn : 6 ≤ n) :
    (3 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) ∧ Real.log (n : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by
  have hL3 : 3 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hL3' : (3 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by exact_mod_cast hL3
  refine ⟨hL3', ?_⟩
  have hlt : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc : ((n + 2 : ℕ) : ℝ) < ((2 ^ (Nat.log 2 (n + 2) + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
  push_cast at hc
  have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 (n + 2) + 1)) :=
    Real.log_le_log hn0 (by linarith)
  rw [Real.log_pow] at h1
  push_cast at h1
  have h2 : Real.log 2 ≤ 0.7 := by have := Real.log_two_lt_d9; linarith
  have h3 : ((Nat.log 2 (n + 2) : ℝ) + 1) * Real.log 2 ≤ ((Nat.log 2 (n + 2) : ℝ) + 1) * 0.7 :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

theorem sqrt_size :
    ∀ᶠ n : ℕ in atTop, (Q2 n : ℝ) * (H2 n : ℝ) * (Real.log (n : ℝ)) ^ 6 ≤ 256 * (n : ℝ) ∧
      Real.log (n : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by
  filter_upwards [eventually_ge_atTop 6] with n hn
  obtain ⟨hL3, hlog⟩ := sqrt_size_aux1 n hn
  refine ⟨?_, hlog⟩
  have hLp : (0 : ℝ) < (Nat.log 2 (n + 2) : ℝ) := by linarith
  have hQ : (Q2 n : ℝ) ≤ Real.sqrt (n : ℝ) / (Nat.log 2 (n + 2) : ℝ) ^ 4 := by
    unfold Q2
    exact Nat.floor_le (by positivity)
  have hQ' : (Q2 n : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 4 ≤ Real.sqrt (n : ℝ) := by
    rwa [le_div_iff₀ (by positivity)] at hQ
  have hsq : ((Q2 n : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 4) ^ 2 ≤ (n : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hQ' 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg n))
  have hH : (H2 n : ℝ) = 256 * (Q2 n : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 2 := by
    simp [H2, GoldbachGRHBudget.narrow]
  have hlog0 : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hpow : Real.log (n : ℝ) ^ 6 ≤ (Nat.log 2 (n + 2) : ℝ) ^ 6 := pow_le_pow_left₀ hlog0 hlog 6
  calc (Q2 n : ℝ) * (H2 n : ℝ) * Real.log (n : ℝ) ^ 6
      ≤ (Q2 n : ℝ) * (H2 n : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 256 * ((Q2 n : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 4) ^ 2 := by rw [hH]; ring
    _ ≤ 256 * (n : ℝ) := by linarith

theorem prime_energy_sharp (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, ‖GoldbachFourthMoment.primeSum n t‖ ^ 2) ≤
      Real.log 4 * (n : ℝ) * Real.log (n : ℝ) := by
  change (∫ t in (0 : ℝ)..1, ‖GoldbachWindow.poly (n + 1)
    (fun k => (GoldbachFourthMoment.primeWeight k : ℂ)) t‖ ^ 2) ≤ _
  rw [GoldbachWindow.parseval]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hθ : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (by linarith)
  have hs : (∑ k ∈ Finset.range (n + 1), ‖(GoldbachFourthMoment.primeWeight k : ℂ)‖ ^ 2) ≤
      Real.log (n : ℝ) * Chebyshev.theta (n : ℝ) := by
    rw [GoldbachFourthMoment.theta_eq_prime_log_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    by_cases hp : k.Prime
    · have h0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      have h1 : Real.log (k : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp.pos)
          (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      have h2 : GoldbachFourthMoment.primeWeight k = Real.log (k : ℝ) := by
        unfold GoldbachFourthMoment.primeWeight
        exact ite_eq_left hp
      rw [h2, ite_eq_left hp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, sq]
      exact mul_le_mul_of_nonneg_right h1 h0
    · have h2 : GoldbachFourthMoment.primeWeight k = 0 := by
        unfold GoldbachFourthMoment.primeWeight
        exact ite_eq_right hp
      rw [h2, ite_eq_right hp]
      simp
  calc
    _ ≤ Real.log (n : ℝ) * Chebyshev.theta (n : ℝ) := hs
    _ ≤ Real.log (n : ℝ) * (Real.log 4 * (n : ℝ)) := mul_le_mul_of_nonneg_left hθ hL
    _ = _ := by ring

theorem sqrt_cell_l2 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ GoldbachGRHArcs.centers (Q2 n),
        ∫ t in GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H2 n) i,
          ‖GoldbachFourthMoment.primeSum n t - GoldbachGRHModel.model n i t‖ ^ 2) ≤
        C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hfreq⟩ := per_denominator_energy_l2
  refine ⟨512 * C, by positivity, ?_⟩
  filter_upwards [sqrt_geometry, sqrt_size] with n hgeo hsize
  obtain ⟨hn, hQ, hQU, hU2, hQ2H2, hWH, h24, hbudget, _⟩ := hgeo
  obtain ⟨hsz, _⟩ := hsize
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hU₀ : 1 ≤ Q2 n := by omega
  have hH : 0 < H2 n := by omega
  have hHnR : 24 * (H2 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h24
  have hQ2n : Q2 n ≤ n := by
    have h1 : Q2 n ≤ 2 * H2 n * Q2 n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  let L := Real.log (n : ℝ)
  let D (i : ℕ × ℕ) := ∫ t in GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H2 n) i,
    ‖GoldbachFourthMoment.primeSum n t - GoldbachGRHModel.model n i t‖ ^ 2
  have hq (q : ℕ) (hq : q ∈ Finset.Icc 1 (Q2 n)) :
      (∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), D (q, a)) ≤
        2 * (C * (H2 n : ℝ) * L ^ 4) := by
    obtain ⟨hq1, hqU⟩ := Finset.mem_Icc.mp hq
    let : NeZero q := ⟨(show 0 < q by omega).ne'⟩
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqpos : 0 < (q : ℝ) := by linarith
    let r := GoldbachGRHArcs.radius n (H2 n) q
    have hr : 0 < r := by unfold r GoldbachGRHArcs.radius; positivity
    have hr₁ : r ≤ 1 / 24 := by
      apply (div_le_iff₀ (by positivity : 0 < (q : ℝ) * (n : ℝ))).2
      have hqn := mul_le_mul_of_nonneg_right hqR hnpos.le
      nlinarith only [hqn, hHnR]
    have hr₂ : 1 ≤ ((n + 1 : ℕ) : ℝ) * r := by
      have hqH : (q : ℝ) ≤ (H2 n : ℝ) := by exact_mod_cast hqU.trans hQ2H2
      have hprod := mul_le_mul_of_nonneg_right hqH hnpos.le
      have hnon : 0 ≤ (H2 n : ℝ) := by positivity
      dsimp only [r, GoldbachGRHArcs.radius]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by positivity : 0 < (q : ℝ) * (n : ℝ))).2
      push_cast
      nlinarith only [hprod, hnon]
    let E (a : ZMod q) := ∫ β in (-r)..r,
      ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2
    have hE (a : ZMod q) : 0 ≤ E a :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)
    have hcell (a : ℕ) (ha : a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q)) :
        D (q, a) ≤ E (a : ZMod q) := by
      have hunit := (ZMod.isUnit_iff_coprime a q).2 (Finset.mem_filter.mp ha).2
      let G (β : ℝ) := ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff (a : ZMod q)) β‖ ^ 2
      have hGc : Continuous G := by
        unfold G GoldbachWindow.poly GoldbachFourthMoment.phase; fun_prop
      have hG₀ (t : ℝ) : 0 ≤ G t := by unfold G; positivity
      have ht (t : ℝ) : G (t - GoldbachGRHArcs.center (q, a)) =
          ‖GoldbachFourthMoment.primeSum n t - GoldbachGRHModel.model n (q, a) t‖ ^ 2 := by
        unfold G
        rw [GoldbachGRHAnalytic.shifted_error_eq]
        rw [GoldbachGRHWindow.additiveModel_eq_moebius _ hunit]
        unfold GoldbachGRHModel.model
        change ‖GoldbachFourthMoment.primeSum n ((a : ℝ) / q + (t - GoldbachGRHArcs.center (q, a))) -
          (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) *
             GoldbachGRHKernel.kernel n (t - GoldbachGRHArcs.center (q, a))‖ ^ 2 =
          ‖GoldbachFourthMoment.primeSum n t -
          (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) *
             GoldbachGRHKernel.kernel n (t - GoldbachGRHArcs.center (q, a))‖ ^ 2
        have ha' : ((a : ℝ) / q) + (t - GoldbachGRHArcs.center (q, a)) = t := by
          unfold GoldbachGRHArcs.center; ring
        rw [ha']
      have hc := GoldbachGRHArcTransport.cell_l2_le n (GoldbachGRHBudget.narrow n) (H2 n) (q, a) G
        hGc hG₀
      simpa only [ht, D, G, E, r] using hc
    calc
      _ ≤ ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), E (a : ZMod q) :=
        Finset.sum_le_sum hcell
      _ ≤ 2 * (∑ a : ZMod q, E a) := GoldbachGRHArcs.sum_numerators_le_real q E hE
      _ ≤ 2 * (C * (H2 n : ℝ) * L ^ 4) :=
        mul_le_mul_of_nonneg_left (hfreq n q (H2 n) hn (hqU.trans hQ2n) hr hr₁ hr₂) (by norm_num)
  have hL2 : 0 < L ^ 2 := by positivity
  have hmain : (Q2 n : ℝ) * (H2 n : ℝ) * L ^ 4 ≤ 256 * (n : ℝ) / L ^ 2 := by
    rw [le_div_iff₀ hL2]
    calc (Q2 n : ℝ) * (H2 n : ℝ) * L ^ 4 * L ^ 2 = (Q2 n : ℝ) * (H2 n : ℝ) * L ^ 6 := by ring
      _ ≤ 256 * (n : ℝ) := hsz
  calc
    (∑ i ∈ GoldbachGRHArcs.centers (Q2 n), D i) =
        ∑ q ∈ Finset.Icc 1 (Q2 n), ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          D (q, a) := GoldbachGRHArcs.sum_centers_eq (Q2 n) D
    _ ≤ ∑ q ∈ Finset.Icc 1 (Q2 n), 2 * (C * (H2 n : ℝ) * L ^ 4) := Finset.sum_le_sum hq
    _ = 2 * C * ((Q2 n : ℝ) * (H2 n : ℝ) * L ^ 4) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      simp only [Nat.add_sub_cancel]
      ring
    _ ≤ 2 * C * (256 * (n : ℝ) / L ^ 2) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 512 * C * (n : ℝ) / L ^ 2 := by ring

theorem young_budget_sqrt_aux1 (C ε L x : ℝ) (hε : 0 < ε) (hx : 0 ≤ x) (h1 : 1 ≤ L)
    (h2 : 10 * C / ε ≤ L) (h3 : 10 * C / ε ^ 2 ≤ L) :
    0 < ε / (4 * L) ∧
      (1 + 1 / (ε / (4 * L))) * (C * x / L ^ 2) + ε / (4 * L) * (Real.log 4 * x * L) ≤ ε * x := by
  have hL : 0 < L := by linarith
  have h4 : Real.log 4 ≤ 1.4 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h]; linarith [Real.log_two_lt_d9]
  have h2' : 10 * C ≤ L * ε := (div_le_iff₀ hε).1 h2
  have h3' : 10 * C ≤ L * ε ^ 2 := (div_le_iff₀ (pow_pos hε 2)).1 h3
  refine ⟨by positivity, ?_⟩
  have e : (1 + 1 / (ε / (4 * L))) * (C * x / L ^ 2) + ε / (4 * L) * (Real.log 4 * x * L)
      = (C / L ^ 2 + 4 * C / (ε * L) + Real.log 4 / 4 * ε) * x := by
    rw [one_div_div]
    have hM : L * L⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
    linear_combination (4 * C * x * ε⁻¹ * L⁻¹ + ε / 4 * Real.log 4 * x) * hM
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hx
  have a1 : C / L ^ 2 ≤ ε / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (mul_pos hε hL).le (sub_nonneg.2 h1)]
  have a2 : 4 * C / (ε * L) ≤ 4 * ε / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have a3 : Real.log 4 / 4 * ε ≤ 0.35 * ε :=
    mul_le_mul_of_nonneg_right (by linarith) hε.le
  linarith

theorem young_budget_sqrt (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < ε / (4 * Real.log (n : ℝ)) ∧
      (1 + 1 / (ε / (4 * Real.log (n : ℝ)))) * (C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) +
        ε / (4 * Real.log (n : ℝ)) * (Real.log 4 * (n : ℝ) * Real.log (n : ℝ)) ≤ ε * (n : ℝ) := by
  have _ := hC
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max 1 (max (10 * C / ε) (10 * C / ε ^ 2)))] with n hn
  exact young_budget_sqrt_aux1 C ε _ _ hε (Nat.cast_nonneg n) ((le_max_left _ _).trans hn)
    (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hn)

theorem sqrt_signed_model_error (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖(∫ t in (0 : ℝ)..1,
          (GoldbachGRHArcs.cap n (Q2 n) (H2 n) \
            GoldbachGRHArcs.cap n (GoldbachGRHBudget.narrow n) (GoldbachGRHBudget.narrow n)).indicator
            (GoldbachGRHApproximation.integrand n) t) - signedModel2 n‖ ≤ ε * (n : ℝ) := by
  obtain ⟨C, hC, hcell⟩ := sqrt_cell_l2
  filter_upwards [sqrt_geometry, hcell, young_budget_sqrt C ε hC hε] with n hgeo hErr hYoung
  obtain ⟨hn, hQ, hQU, hU2, hQ2H2, hWH, h24, hbudget, _⟩ := hgeo
  obtain ⟨hη, hYoung⟩ := hYoung
  have hNQ : GoldbachGRHBudget.narrow n ≤ Q2 n := hQU.trans hU2.le
  have hNH : GoldbachGRHBudget.narrow n ≤ H2 n := hNQ.trans hQ2H2
  let osc (t : ℝ) := GoldbachFourthMoment.phase (-(n : ℝ) * t)
  have hOsc : Continuous osc := by unfold osc GoldbachFourthMoment.phase; fun_prop
  have hS : Continuous (GoldbachFourthMoment.primeSum n) := by
    unfold GoldbachFourthMoment.primeSum GoldbachFourthMoment.phase; fun_prop
  have hF : Continuous (GoldbachGRHApproximation.integrand n) := (hS.pow 2).mul hOsc
  rw [GoldbachGRHArcs.integrate_difference_eq_sum hNQ hNH hbudget _ hF, signedModel2,
    ← Finset.sum_sub_distrib]
  have hsplit (i : ℕ × ℕ) :
      (∫ t in GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H2 n) i,
          GoldbachGRHApproximation.integrand n t) -
        (∫ t in GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H2 n) i,
          GoldbachGRHModel.model n i t ^ 2 * osc t) =
      ∫ t in GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H2 n) i,
        (GoldbachFourthMoment.primeSum n t ^ 2 - GoldbachGRHModel.model n i t ^ 2) * osc t := by
    have hpart : GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H2 n) i ⊆ Set.Ioc (0 : ℝ) 1 :=
      Set.inter_subset_right
    have h₁ : IntegrableOn (GoldbachGRHApproximation.integrand n)
        (GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H2 n) i) volume :=
      (hF.intervalIntegrable 0 1).1.mono_set hpart
    have hm : Continuous (fun t => GoldbachGRHModel.model n i t ^ 2 * osc t) :=
      ((GoldbachGRHModel.model_continuous n i).pow 2).mul hOsc
    have h₂ : IntegrableOn (fun t => GoldbachGRHModel.model n i t ^ 2 * osc t)
        (GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H2 n) i) volume :=
      (hm.intervalIntegrable 0 1).1.mono_set hpart
    rw [← integral_sub h₁ h₂]
    simp [GoldbachGRHApproximation.integrand, osc, sub_mul]
  dsimp only [osc] at hsplit
  simp_rw [hsplit]
  apply (norm_sum_le _ _).trans
  apply (GoldbachGRHWindowEnergy.sum_setIntegral_square_difference_le
    (GoldbachGRHArcs.centers (Q2 n))
    (GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H2 n))
    (fun i _ => GoldbachGRHArcs.measurable_cell _ _ _ i)
    (fun _ _ => Set.inter_subset_right) (GoldbachGRHArcs.cell_disjoint hbudget)
    (GoldbachFourthMoment.primeSum n) (GoldbachGRHModel.model n) osc hS
    (fun i _ => GoldbachGRHModel.model_continuous n i) hOsc
    (fun t => le_of_eq (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (-(n : ℝ) * t)))) hη).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left hErr
      (add_nonneg zero_le_one (one_div_nonneg.mpr hη.le)))
    (mul_le_mul_of_nonneg_left (prime_energy_sharp n (by omega)) hη.le)).trans hYoung

/-! ### Part VI. The two principal models differ by little -/

theorem model_diff_formula :
    ∀ᶠ n : ℕ in atTop,
      signedModel2 n - GoldbachGRHApproximation.signedModel n =
        (∑ q ∈ Finset.Icc 1 (GoldbachGRHBudget.cutoff n),
          GoldbachExplicitModeledMajor.coefficient q n *
            ((GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n (H2 n) q) -
              GoldbachGRHKernel.mass n
                (GoldbachGRHArcs.radius n (GoldbachGRHBudget.width n) q) : ℝ) : ℂ)) +
        ∑ q ∈ Finset.Ioc (GoldbachGRHBudget.cutoff n) (Q2 n),
          GoldbachExplicitModeledMajor.coefficient q n *
            ((GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n (H2 n) q) : ℝ) : ℂ) := by
  filter_upwards [sqrt_geometry] with n hgeo
  obtain ⟨_, hN, hNU, hU2, hQ2H2, hWH, h24, _, h24w⟩ := hgeo
  have hNW : GoldbachGRHBudget.narrow n ≤ GoldbachGRHBudget.width n := by
    unfold GoldbachGRHBudget.width
    exact Nat.le_mul_of_pos_left _ (by omega)
  rw [signedModel2, GoldbachGRHApproximation.signedModel,
    GoldbachGRHModelAssembly.sum_cell_model (by omega : 1 ≤ Q2 n)
      (by omega : GoldbachGRHBudget.narrow n ≤ H2 n) (by omega : H2 n ≤ n),
    GoldbachGRHModelAssembly.sum_cell_model (by omega : 1 ≤ GoldbachGRHBudget.cutoff n) hNW
      (by omega : GoldbachGRHBudget.width n ≤ n)]
  have hsplit : Finset.Icc 1 (Q2 n) =
      Finset.Icc 1 (GoldbachGRHBudget.cutoff n) ∪
        Finset.Ioc (GoldbachGRHBudget.cutoff n) (Q2 n) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (GoldbachGRHBudget.cutoff n))
      (Finset.Ioc (GoldbachGRHBudget.cutoff n) (Q2 n)) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun q _ => ?_
    unfold GoldbachGRHModelAssembly.massDifference
    split_ifs <;> push_cast <;> ring
  · refine Finset.sum_congr rfl fun q hq => ?_
    have hq' : ¬ q ≤ GoldbachGRHBudget.narrow n := by
      have := (Finset.mem_Ioc.mp hq).1
      omega
    rw [GoldbachGRHModelAssembly.massDifference, ite_eq_right hq', sub_zero]

theorem ratio_totient_le_divisor_sum (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (q.totient : ℝ) ≤ ∑ e ∈ q.divisors, 1 / (e.totient : ℝ) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hN : ∑ e ∈ q.divisors, (q / e).totient = q :=
    (Nat.sum_div_divisors q Nat.totient).trans (Nat.sum_totient q)
  have hR : (∑ e ∈ q.divisors, ((q / e).totient : ℝ)) = (q : ℝ) := by exact_mod_cast hN
  calc (q : ℝ) / (q.totient : ℝ)
      = (∑ e ∈ q.divisors, ((q / e).totient : ℝ)) / (q.totient : ℝ) := by rw [hR]
    _ = ∑ e ∈ q.divisors, ((q / e).totient : ℝ) / (q.totient : ℝ) := Finset.sum_div _ _ _
    _ ≤ ∑ e ∈ q.divisors, 1 / (e.totient : ℝ) := by
      apply Finset.sum_le_sum
      intro e he
      have hφe : (0 : ℝ) < e.totient := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors he)
      have hs := Nat.totient_super_multiplicative (q / e) e
      rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors he)] at hs
      have hs' : ((q / e).totient : ℝ) * e.totient ≤ q.totient := by exact_mod_cast hs
      rw [div_le_div_iff₀ hφ hφe, one_mul]
      exact hs'

theorem sum_inv_totient_le (U : ℕ) :
    (∑ d ∈ Finset.Icc 1 U, 1 / (d.totient : ℝ)) ≤ 4 * (1 + Real.log (U : ℝ)) := by
  have hF : ∀ x : ℕ × ℕ, 0 ≤ 1 / ((x.1 : ℝ) * (x.1.totient : ℝ)) * (1 / (x.2 : ℝ)) :=
    fun x => by positivity
  have h1 : ∀ d ∈ Finset.Icc 1 U, 1 / (d.totient : ℝ) ≤
      ∑ v ∈ d.divisorsAntidiagonal, 1 / ((v.1 : ℝ) * (v.1.totient : ℝ)) * (1 / (v.2 : ℝ)) := by
    intro d hd
    have hd0 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have h := ratio_totient_le_divisor_sum d hd0
    have he : ∑ v ∈ d.divisorsAntidiagonal,
        1 / ((v.1 : ℝ) * (v.1.totient : ℝ)) * (1 / (v.2 : ℝ)) =
        (∑ e ∈ d.divisors, 1 / (e.totient : ℝ)) / (d : ℝ) := by
      rw [Nat.sum_divisorsAntidiagonal
        (fun a b : ℕ => 1 / ((a : ℝ) * (a.totient : ℝ)) * (1 / (b : ℝ))), Finset.sum_div]
      apply Finset.sum_congr rfl
      intro e he
      have hed := Nat.dvd_of_mem_divisors he
      have he0 := Nat.pos_of_mem_divisors he
      have heR : (0 : ℝ) < e := by exact_mod_cast he0
      have hφe : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he0
      have hc : ((d / e : ℕ) : ℝ) = (d : ℝ) / (e : ℝ) := Nat.cast_div hed heR.ne'
      simp only [hc]
      field_simp
    rw [he, le_div_iff₀ hdR]
    calc 1 / (d.totient : ℝ) * (d : ℝ) = (d : ℝ) / (d.totient : ℝ) := by ring
      _ ≤ _ := h
  calc (∑ d ∈ Finset.Icc 1 U, 1 / (d.totient : ℝ))
      ≤ ∑ d ∈ Finset.Icc 1 U, ∑ v ∈ d.divisorsAntidiagonal,
          1 / ((v.1 : ℝ) * (v.1.totient : ℝ)) * (1 / (v.2 : ℝ)) := Finset.sum_le_sum h1
    _ ≤ ∑ a ∈ Finset.Icc 1 U, ∑ b ∈ Finset.Icc 1 U,
          1 / ((a : ℝ) * (a.totient : ℝ)) * (1 / (b : ℝ)) :=
      BandTail.unpair U (fun v => 1 / ((v.1 : ℝ) * (v.1.totient : ℝ)) * (1 / (v.2 : ℝ))) hF
    _ = (∑ a ∈ Finset.Icc 1 U, 1 / ((a : ℝ) * (a.totient : ℝ))) *
          (∑ b ∈ Finset.Icc 1 U, 1 / (b : ℝ)) := by
      rw [Finset.sum_mul_sum]
    _ ≤ 4 * (1 + Real.log (U : ℝ)) :=
      mul_le_mul (BandTail.totient_series U) (GoldbachGRHBudget.harmonic_le U)
        (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)

theorem ratio_totient_le (q U : ℕ) (hq : 1 ≤ q) (hqU : q ≤ U) :
    (q : ℝ) / (q.totient : ℝ) ≤ 4 * (1 + Real.log (U : ℝ)) := by
  have h1 := ratio_totient_le_divisor_sum q hq
  have hsub : q.divisors ⊆ Finset.Icc 1 U := by
    intro e he
    have hpos := Nat.pos_of_mem_divisors he
    have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors he)
    exact Finset.mem_Icc.mpr ⟨hpos, hle.trans hqU⟩
  calc _ ≤ _ := h1
    _ ≤ ∑ d ∈ Finset.Icc 1 U, 1 / (d.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
    _ ≤ _ := sum_inv_totient_le U

theorem annulus_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖∑ q ∈ Finset.Icc 1 (GoldbachGRHBudget.cutoff n),
          GoldbachExplicitModeledMajor.coefficient q n *
            ((GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n (H2 n) q) -
              GoldbachGRHKernel.mass n
                (GoldbachGRHArcs.radius n (GoldbachGRHBudget.width n) q) : ℝ) : ℂ)‖ ≤
        ε * (n : ℝ) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 1 / ε ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1 / ε)
  filter_upwards [sqrt_geometry, sqrt_size, hlog] with n hgeo hsize hl
  obtain ⟨hn, hN1, hNU, hU2, hQ2H2, hWH, h24, -, -⟩ := hgeo
  obtain ⟨-, hL⟩ := hsize
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hU1 : 1 ≤ GoldbachGRHBudget.cutoff n := hN1.trans hNU
  have hUn : GoldbachGRHBudget.cutoff n ≤ n := by omega
  have hUR : (1 : ℝ) ≤ (GoldbachGRHBudget.cutoff n : ℝ) := by exact_mod_cast hU1
  have hU0 : (GoldbachGRHBudget.cutoff n : ℝ) ≠ 0 := by linarith
  have hL1 : (1 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by
    exact_mod_cast Nat.log_pos (by decide) (by omega)
  have hL0 : (Nat.log 2 (n + 2) : ℝ) ≠ 0 := by linarith
  have hWeq : (GoldbachGRHBudget.width n : ℝ) =
      256 * (GoldbachGRHBudget.cutoff n : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 2 := by
    unfold GoldbachGRHBudget.width GoldbachGRHBudget.narrow
    push_cast
    ring
  have hWpos : 0 < (GoldbachGRHBudget.width n : ℝ) := by rw [hWeq]; positivity
  have hHR : 24 * (H2 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h24
  have hWHR : (GoldbachGRHBudget.width n : ℝ) ≤ (H2 n : ℝ) := by exact_mod_cast hWH
  have hterm (q : ℕ) (hq : q ∈ Finset.Icc 1 (GoldbachGRHBudget.cutoff n)) :
      ‖GoldbachExplicitModeledMajor.coefficient q n *
            ((GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n (H2 n) q) -
              GoldbachGRHKernel.mass n
                (GoldbachGRHArcs.radius n (GoldbachGRHBudget.width n) q) : ℝ) : ℂ)‖ ≤
        4 * (1 + Real.log (GoldbachGRHBudget.cutoff n : ℝ)) *
          ((n : ℝ) / (2 * (GoldbachGRHBudget.width n : ℝ))) := by
    obtain ⟨hq1, hqU⟩ := Finset.mem_Icc.mp hq
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqpos : 0 < (q : ℝ) := by linarith
    have hqn : 0 < (q : ℝ) * (n : ℝ) := by positivity
    have hr1 : 0 < GoldbachGRHArcs.radius n (GoldbachGRHBudget.width n) q := by
      unfold GoldbachGRHArcs.radius; positivity
    have hr12 : GoldbachGRHArcs.radius n (GoldbachGRHBudget.width n) q ≤
        GoldbachGRHArcs.radius n (H2 n) q := by
      unfold GoldbachGRHArcs.radius
      exact div_le_div_of_nonneg_right hWHR hqn.le
    have hr2 : GoldbachGRHArcs.radius n (H2 n) q ≤ 1 / 2 := by
      unfold GoldbachGRHArcs.radius
      rw [div_le_iff₀ hqn]
      nlinarith only [mul_le_mul_of_nonneg_right hqR hnpos.le, hHR, hnpos]
    have hm := GoldbachGRHKernel.mass_mono n hr1.le hr12
    have hl2 := (GoldbachGRHKernel.mass_loss n (hr1.trans_le hr12) hr2).1
    have hl1 := (GoldbachGRHKernel.mass_loss n hr1 (hr12.trans hr2)).2
    have hinv : 1 / (2 * GoldbachGRHArcs.radius n (GoldbachGRHBudget.width n) q) =
        (q : ℝ) * ((n : ℝ) / (2 * (GoldbachGRHBudget.width n : ℝ))) := by
      unfold GoldbachGRHArcs.radius
      field_simp
    have hc := BandTail.coeff_norm_le q n hq1
    have hrat := ratio_totient_le q (GoldbachGRHBudget.cutoff n) hq1 hqU
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc _ ≤ 1 / (q.totient : ℝ) *
          ((q : ℝ) * ((n : ℝ) / (2 * (GoldbachGRHBudget.width n : ℝ)))) :=
          mul_le_mul hc (by linarith) (by linarith) (by positivity)
      _ = (q : ℝ) / (q.totient : ℝ) * ((n : ℝ) / (2 * (GoldbachGRHBudget.width n : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrat (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, hWeq]
  have hlogU : Real.log (GoldbachGRHBudget.cutoff n : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) :=
    (Real.log_le_log (by linarith) (by exact_mod_cast hUn)).trans hL
  have hεL : 1 ≤ ε * (Nat.log 2 (n + 2) : ℝ) := by
    have h := (div_le_iff₀ hε).1 (hl.trans hL)
    linarith
  have e : (GoldbachGRHBudget.cutoff n : ℝ) *
      (4 * (1 + Real.log (GoldbachGRHBudget.cutoff n : ℝ)) *
        ((n : ℝ) / (2 * (256 * (GoldbachGRHBudget.cutoff n : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 2)))) =
      (1 + Real.log (GoldbachGRHBudget.cutoff n : ℝ)) * (n : ℝ) /
        (128 * (Nat.log 2 (n + 2) : ℝ) ^ 2) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  have h3 : 0 ≤ ε * (n : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 2 := by positivity
  calc (1 + Real.log (GoldbachGRHBudget.cutoff n : ℝ)) * (n : ℝ)
      ≤ 2 * (Nat.log 2 (n + 2) : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hnpos.le
    _ ≤ 2 * (Nat.log 2 (n + 2) : ℝ) * (n : ℝ) * (ε * (Nat.log 2 (n + 2) : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hεL
    _ ≤ ε * (n : ℝ) * (128 * (Nat.log 2 (n + 2) : ℝ) ^ 2) := by nlinarith only [h3]

theorem inv_totient_sq_sums_aux1 (U m : ℕ) (hm : 1 ≤ m) (hmU : m ≤ U) :
    1 / ((m.totient : ℝ) ^ 2) ≤
      4 * (1 + Real.log (U : ℝ)) * (1 / ((m : ℝ) * (m.totient : ℝ))) := by
  have h := ratio_totient_le m U hm hmU
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hφ : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have he : 1 / ((m.totient : ℝ) ^ 2) =
      (m : ℝ) / (m.totient : ℝ) * (1 / ((m : ℝ) * (m.totient : ℝ))) := by
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem inv_totient_sq_sums (M U : ℕ) (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Icc 1 U, 1 / ((m.totient : ℝ) ^ 2)) ≤ 16 * (1 + Real.log (U : ℝ)) ∧
      (∑ m ∈ Finset.Ioc M U, 1 / ((m.totient : ℝ) ^ 2)) ≤
        32 * (1 + Real.log (U : ℝ)) / (M : ℝ) := by
  have hL : (0 : ℝ) ≤ 4 * (1 + Real.log (U : ℝ)) := by
    have h0 := Real.log_natCast_nonneg U
    linarith
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  constructor
  · calc (∑ m ∈ Finset.Icc 1 U, 1 / ((m.totient : ℝ) ^ 2))
        ≤ ∑ m ∈ Finset.Icc 1 U,
            4 * (1 + Real.log (U : ℝ)) * (1 / ((m : ℝ) * (m.totient : ℝ))) :=
          Finset.sum_le_sum fun m hm =>
            inv_totient_sq_sums_aux1 U m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
      _ = 4 * (1 + Real.log (U : ℝ)) *
            ∑ m ∈ Finset.Icc 1 U, 1 / ((m : ℝ) * (m.totient : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (1 + Real.log (U : ℝ)) * 4 :=
          mul_le_mul_of_nonneg_left (BandTail.totient_series U) hL
      _ = 16 * (1 + Real.log (U : ℝ)) := by ring
  · have ht := BandTail.totient_tail M 1 U one_pos
    have he : (∑ q ∈ Finset.Icc 1 U,
          if M < 1 * q then 1 / ((q : ℝ) * (q.totient : ℝ)) else 0) =
        ∑ m ∈ Finset.Ioc M U, 1 / ((m : ℝ) * (m.totient : ℝ)) := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, one_mul]
      omega
    rw [he] at ht
    have hs : (∑ m ∈ Finset.Ioc M U, 1 / ((m : ℝ) * (m.totient : ℝ))) ≤ 8 / (M : ℝ) := by
      rw [le_div_iff₀ hM0]
      have h1 : (8 : ℝ) * ((1 : ℕ) : ℝ) = 8 := by norm_num
      linarith
    calc (∑ m ∈ Finset.Ioc M U, 1 / ((m.totient : ℝ) ^ 2))
        ≤ ∑ m ∈ Finset.Ioc M U,
            4 * (1 + Real.log (U : ℝ)) * (1 / ((m : ℝ) * (m.totient : ℝ))) :=
          Finset.sum_le_sum fun m hm =>
            inv_totient_sq_sums_aux1 U m (by have := (Finset.mem_Ioc.mp hm).1; omega)
              (Finset.mem_Ioc.mp hm).2
      _ = 4 * (1 + Real.log (U : ℝ)) *
            ∑ m ∈ Finset.Ioc M U, 1 / ((m : ℝ) * (m.totient : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (1 + Real.log (U : ℝ)) * (8 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hs hL
      _ = 32 * (1 + Real.log (U : ℝ)) / (M : ℝ) := by ring

theorem sqfree_divisor_tail_aux1 (d : ℕ) (hd : Squarefree d) :
    Real.sqrt (d : ℝ) / (d.totient : ℝ) =
      ∏ p ∈ d.primeFactors, Real.sqrt (p : ℝ) / ((p : ℝ) - 1) := by
  have h1 : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd
  have h2 : d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
    have h := Nat.totient_eq_div_primeFactors_mul d
    rw [h1, Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero), one_mul] at h
    exact h
  rw [Finset.prod_div_distrib, ← Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod,
    h1, h2, Nat.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

theorem sqfree_divisor_tail_aux2 (p : ℕ) (hp : p.Prime) :
    1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ≤
      (if p < 2 ^ 24 then (3 : ℝ) else 1) * (p : ℝ) ^ (1 / 24 : ℝ) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs : Real.sqrt (p : ℝ) ≤ p := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 24 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  split_ifs with h
  · have h3 : Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  · have hp' : (2 : ℝ) ^ 24 ≤ p := by exact_mod_cast not_lt.mp h
    have h3 : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 24 : ℝ) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ 24) ^ (1 / 24 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hp' (by norm_num)
    have h4 : Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (by linarith), Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith

theorem sqfree_divisor_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ), 1 ≤ n → 1 ≤ M →
      (∑ d ∈ n.divisors.filter (fun d : ℕ => Squarefree d ∧ M < d), 1 / (d.totient : ℝ)) ≤
        C * (n : ℝ) ^ (1 / 24 : ℝ) / Real.sqrt (M : ℝ) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 ^ 24 := ⟨_, rfl⟩
  refine ⟨3 ^ K, by positivity, fun n M hn hM => ?_⟩
  have hM0 : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hg0 : ∀ p : ℕ, p.Prime → 0 ≤ Real.sqrt (p : ℝ) / ((p : ℝ) - 1) := fun p hp =>
    div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  have e1 : (∑ d ∈ n.divisors.filter (fun d : ℕ => Squarefree d ∧ M < d), 1 / (d.totient : ℝ)) ≤
      (∑ d ∈ n.divisors.filter (fun d : ℕ => Squarefree d ∧ M < d),
        ∏ p ∈ d.primeFactors, Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) / Real.sqrt (M : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨-, hsq, hMd⟩ := Finset.mem_filter.mp hd
    have hφ : 0 < (d.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq.ne_zero)
    have hle : Real.sqrt (M : ℝ) ≤ Real.sqrt (d : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hMd.le)
    rw [← sqfree_divisor_tail_aux1 d hsq, le_div_iff₀ hM0, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right hle hφ.le
  have e2 : (∑ d ∈ n.divisors.filter (fun d : ℕ => Squarefree d ∧ M < d),
        ∏ p ∈ d.primeFactors, Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) ≤
      ∏ p ∈ n.primeFactors, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) := by
    rw [Finset.prod_one_add]
    have hinj : ∀ a ∈ n.divisors.filter (fun d : ℕ => Squarefree d ∧ M < d),
        ∀ b ∈ n.divisors.filter (fun d : ℕ => Squarefree d ∧ M < d),
        a.primeFactors = b.primeFactors → a = b := by
      intro a ha b hb hab
      rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha).2.1,
        ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hb).2.1, hab]
    calc _ = ∑ t ∈ (n.divisors.filter (fun d : ℕ => Squarefree d ∧ M < d)).image Nat.primeFactors,
          ∏ p ∈ t, Real.sqrt (p : ℝ) / ((p : ℝ) - 1) := (Finset.sum_image hinj).symm
      _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t ht _ => ?_)
        · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
          exact Finset.mem_powerset.mpr (Nat.primeFactors_mono
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) (by omega))
        · exact Finset.prod_nonneg fun p hp =>
            hg0 p (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp))
  have e3 : ∏ p ∈ n.primeFactors, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1)) ≤
      3 ^ K * (n : ℝ) ^ (1 / 24 : ℝ) := by
    calc _ ≤ ∏ p ∈ n.primeFactors, ((if p < K then (3 : ℝ) else 1) * (p : ℝ) ^ (1 / 24 : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
          · have := hg0 p (Nat.prime_of_mem_primeFactors hp)
            linarith
          · rw [hK]
            exact sqfree_divisor_tail_aux2 p (Nat.prime_of_mem_primeFactors hp)
      _ = (∏ p ∈ n.primeFactors, (if p < K then (3 : ℝ) else 1)) *
            ∏ p ∈ n.primeFactors, (p : ℝ) ^ (1 / 24 : ℝ) := Finset.prod_mul_distrib
      _ ≤ 3 ^ K * (n : ℝ) ^ (1 / 24 : ℝ) := by
          refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun p _ => by positivity) (by positivity)
          · rw [← Finset.prod_filter, Finset.prod_const]
            refine pow_le_pow_right₀ (by norm_num) ?_
            calc _ ≤ (Finset.range K).card := Finset.card_le_card
                  (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
              _ = K := Finset.card_range K
          · rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod]
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  exact e1.trans (div_le_div_of_nonneg_right (e2.trans e3) hM0.le)

theorem coefficient_pair_bound (n X U M : ℕ) (hn : 1 ≤ n) (hM : M * M ≤ X) :
    (∑ q ∈ Finset.Ioc X U, ‖GoldbachExplicitModeledMajor.coefficient q n‖) ≤
      (∑ d ∈ Finset.Icc 1 U, 1 / (d.totient : ℝ)) *
          (∑ m ∈ Finset.Ioc M U, 1 / ((m.totient : ℝ) ^ 2)) +
        (∑ d ∈ n.divisors.filter (fun d : ℕ => Squarefree d ∧ M < d), 1 / (d.totient : ℝ)) *
          (∑ m ∈ Finset.Icc 1 U, 1 / ((m.totient : ℝ) ^ 2)) := by
  let G : ℕ × ℕ → ℝ := fun p => 1 / (p.1.totient : ℝ) * (1 / ((p.2.totient : ℝ) ^ 2))
  have hG : ∀ p, 0 ≤ G p := fun p => by positivity
  let A : Finset (ℕ × ℕ) := Finset.Icc 1 U ×ˢ Finset.Ioc M U
  let B : Finset (ℕ × ℕ) :=
    (n.divisors.filter (fun d : ℕ => Squarefree d ∧ M < d)) ×ˢ Finset.Icc 1 U
  have hA : (∑ d ∈ Finset.Icc 1 U, 1 / (d.totient : ℝ)) *
      (∑ m ∈ Finset.Ioc M U, 1 / ((m.totient : ℝ) ^ 2)) = ∑ p ∈ A, G p := by
    rw [Finset.sum_mul_sum]
    exact (Finset.sum_product _ _ G).symm
  have hB : (∑ d ∈ n.divisors.filter (fun d : ℕ => Squarefree d ∧ M < d), 1 / (d.totient : ℝ)) *
      (∑ m ∈ Finset.Icc 1 U, 1 / ((m.totient : ℝ) ^ 2)) = ∑ p ∈ B, G p := by
    rw [Finset.sum_mul_sum]
    exact (Finset.sum_product _ _ G).symm
  rw [hA, hB]
  have key : ∀ q ∈ Finset.Ioc X U, ‖GoldbachExplicitModeledMajor.coefficient q n‖ ≤
      (∑ p ∈ A.filter (fun p : ℕ × ℕ => p.1 * p.2 = q), G p) +
        (∑ p ∈ B.filter (fun p : ℕ × ℕ => p.1 * p.2 = q), G p) := by
    intro q hq
    obtain ⟨hXq, hqU⟩ := Finset.mem_Ioc.mp hq
    have hq0 : 0 < q := by omega
    have h1 : 0 ≤ ∑ p ∈ A.filter (fun p : ℕ × ℕ => p.1 * p.2 = q), G p :=
      Finset.sum_nonneg (fun p _ => hG p)
    have h2 : 0 ≤ ∑ p ∈ B.filter (fun p : ℕ × ℕ => p.1 * p.2 = q), G p :=
      Finset.sum_nonneg (fun p _ => hG p)
    by_cases hsf : Squarefree q
    · obtain ⟨d, m, hqdm, hdn, -, hc⟩ := BandTail.coefficient_factorization q n hsf (by omega)
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hqdm; omega)
      have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hqdm; omega)
      have hdU : d ≤ U := (Nat.le_of_dvd hq0 (hqdm ▸ dvd_mul_right d m)).trans hqU
      have hmU : m ≤ U := (Nat.le_of_dvd hq0 (hqdm ▸ dvd_mul_left m d)).trans hqU
      have hmu : |((ArithmeticFunction.moebius m : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
      have hnorm : ‖GoldbachExplicitModeledMajor.coefficient q n‖ ≤ G (d, m) := by
        rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d.totient : ℝ) * (m.totient : ℝ) ^ 2)]
        show _ ≤ 1 / (d.totient : ℝ) * (1 / ((m.totient : ℝ) ^ 2))
        rw [one_div_mul_one_div]
        exact div_le_div_of_nonneg_right hmu (by positivity)
      by_cases hmM : M < m
      · have hmem : (d, m) ∈ A.filter (fun p : ℕ × ℕ => p.1 * p.2 = q) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hd0, hdU⟩, Finset.mem_Ioc.mpr ⟨hmM, hmU⟩⟩, hqdm.symm⟩
        calc _ ≤ G (d, m) := hnorm
          _ ≤ ∑ p ∈ A.filter (fun p : ℕ × ℕ => p.1 * p.2 = q), G p :=
            Finset.single_le_sum (fun p _ => hG p) hmem
          _ ≤ _ := le_add_of_nonneg_right h2
      · have hdM : M < d := by
          by_contra hcon
          have h3 : d * m ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hsd : Squarefree d := Squarefree.of_mul_left (hqdm ▸ hsf)
        have hmem : (d, m) ∈ B.filter (fun p : ℕ × ℕ => p.1 * p.2 = q) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdn, by omega⟩, hsd, hdM⟩,
              Finset.mem_Icc.mpr ⟨hm0, hmU⟩⟩, hqdm.symm⟩
        calc _ ≤ G (d, m) := hnorm
          _ ≤ ∑ p ∈ B.filter (fun p : ℕ × ℕ => p.1 * p.2 = q), G p :=
            Finset.single_le_sum (fun p _ => hG p) hmem
          _ ≤ _ := le_add_of_nonneg_left h1
    · rw [GoldbachExplicitModeledMajor.coefficient_not_squarefree n hq0 hsf, norm_zero]
      exact add_nonneg h1 h2
  calc _ ≤ ∑ q ∈ Finset.Ioc X U,
        ((∑ p ∈ A.filter (fun p : ℕ × ℕ => p.1 * p.2 = q), G p) +
          (∑ p ∈ B.filter (fun p : ℕ × ℕ => p.1 * p.2 = q), G p)) := Finset.sum_le_sum key
    _ = (∑ p ∈ A.filter (fun p : ℕ × ℕ => p.1 * p.2 ∈ Finset.Ioc X U), G p) +
          (∑ p ∈ B.filter (fun p : ℕ × ℕ => p.1 * p.2 ∈ Finset.Ioc X U), G p) := by
      rw [Finset.sum_add_distrib,
        Finset.sum_fiberwise_eq_sum_filter A (Finset.Ioc X U) (fun p : ℕ × ℕ => p.1 * p.2) G,
        Finset.sum_fiberwise_eq_sum_filter B (Finset.Ioc X U) (fun p : ℕ × ℕ => p.1 * p.2) G]
    _ ≤ _ := by
      exact add_le_add
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => hG p))
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => hG p))

theorem coefficient_tail_small_aux (ε C l t M s a S1 S2 S3 S4 : ℝ) (hε : 0 < ε) (hC : 0 < C)
    (hl : 1 ≤ l) (ht : 1 ≤ t) (hM : 1 ≤ M) (hs : 0 < s) (hs2 : s ^ 2 = M)
    (h4 : t ^ 4 < 2 * M) (h1 : l ^ 2 ≤ ε / 2048 * t ^ 4) (h2 : l ≤ ε / (128 * C) * t)
    (ha : a ≤ l) (n2 : 0 ≤ S2) (n4 : 0 ≤ S4)
    (b1 : S1 ≤ 4 * (1 + a)) (b2 : S2 ≤ 32 * (1 + a) / M) (b3 : S3 ≤ C * t / s)
    (b4 : S4 ≤ 16 * (1 + a)) : S1 * S2 + S3 * S4 ≤ ε := by
  have ht0 : 0 < t := by linarith
  have hM0 : 0 < M := by linarith
  have h2s : t ^ 2 < 2 * s := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    nlinarith
  have c1 : S1 * S2 ≤ ε / 2 := by
    calc S1 * S2 ≤ (8 * l) * (64 * l / M) := by
          apply mul_le_mul (by linarith) _ n2 (by linarith)
          apply b2.trans
          exact div_le_div_of_nonneg_right (by linarith) hM0.le
      _ = 512 * l ^ 2 / M := by ring
      _ ≤ ε / 2 := by
          rw [div_le_iff₀ hM0]
          nlinarith [mul_lt_mul_of_pos_left h4 hε]
  have c2 : S3 * S4 ≤ ε / 2 := by
    calc S3 * S4 ≤ (C * t / s) * (32 * l) := by
          apply mul_le_mul b3 (by linarith) n4 (by positivity)
      _ = 32 * (C * l) * t / s := by ring
      _ ≤ ε / 2 := by
          rw [div_le_iff₀ hs]
          have hCl : C * l ≤ ε / 128 * t := by
            calc C * l ≤ C * (ε / (128 * C) * t) := mul_le_mul_of_nonneg_left h2 hC.le
              _ = ε / 128 * t := by field_simp
          nlinarith [mul_le_mul_of_nonneg_right hCl ht0.le, mul_lt_mul_of_pos_left h2s hε]
  linarith

theorem coefficient_tail_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∑ q ∈ Finset.Ioc (GoldbachGRHBudget.cutoff n) (Q2 n),
        ‖GoldbachExplicitModeledMajor.coefficient q n‖) ≤ ε := by
  obtain ⟨C, hC, hT⟩ := sqfree_divisor_tail
  filter_upwards [eventually_ge_atTop 3,
    GoldbachGRHBudget.eventually_log_pow_le 2 (1 / 6) (ε / 2048) (by norm_num) (by positivity),
    GoldbachGRHBudget.eventually_log_pow_le 1 (1 / 24) (ε / (128 * C)) (by norm_num)
      (by positivity)] with n hn h1 h2
  have hx : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hl1 : 1 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
  have ht1 : 1 ≤ (n : ℝ) ^ (1 / 24 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have e4 : (n : ℝ) ^ (1 / 6 : ℝ) = ((n : ℝ) ^ (1 / 24 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have e8 : (n : ℝ) ^ (1 / 3 : ℝ) = ((n : ℝ) ^ (1 / 24 : ℝ)) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  rw [e4] at h1
  rw [pow_one] at h2
  obtain ⟨X, hX⟩ : ∃ X, X = GoldbachGRHBudget.cutoff n := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Nat.sqrt X := ⟨_, rfl⟩
  rw [← hX]
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact Nat.le_floor (by rw [e8]; exact_mod_cast one_le_pow₀ ht1)
  have hM1 : 1 ≤ M := by rw [hM]; exact Nat.sqrt_pos.mpr hX1
  have hXr : (n : ℝ) ^ (1 / 3 : ℝ) < (X : ℝ) + 1 := by
    rw [hX]; exact Nat.lt_floor_add_one _
  have hMM : M * M ≤ X := by rw [hM]; exact Nat.sqrt_le X
  have hXM : X + 1 ≤ 4 * M * M := by
    have h := Nat.lt_succ_sqrt X
    rw [← hM] at h
    simp only [Nat.succ_eq_add_one] at h
    nlinarith
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hXMr : (X : ℝ) + 1 ≤ 4 * (M : ℝ) * (M : ℝ) := by exact_mod_cast hXM
  have h4 : ((n : ℝ) ^ (1 / 24 : ℝ)) ^ 4 < 2 * (M : ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [e8] at hXr
    nlinarith
  have hUn : Real.log ((Q2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    rcases Nat.eq_zero_or_pos (Q2 n) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
    · apply Real.log_le_log (by exact_mod_cast h0)
      have hL : (1 : ℝ) ≤ ((Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 4 :=
        one_le_pow₀ (by exact_mod_cast Nat.log_pos (by norm_num) (by omega))
      have hQ : ((Q2 n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) / ((Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 4 := by
        unfold Q2
        exact Nat.floor_le (by positivity)
      calc ((Q2 n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) / ((Nat.log 2 (n + 2) : ℕ) : ℝ) ^ 4 := hQ
        _ ≤ Real.sqrt (n : ℝ) := div_le_self (Real.sqrt_nonneg _) hL
        _ ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨hx0, by nlinarith⟩
  have b1 := sum_inv_totient_le (Q2 n)
  obtain ⟨b4, b2⟩ := inv_totient_sq_sums M (Q2 n) hM1
  have b3 := hT n M (by omega) hM1
  have hP := coefficient_pair_bound n X (Q2 n) M (by omega) hMM
  exact hP.trans (coefficient_tail_small_aux ε C (Real.log (n : ℝ)) ((n : ℝ) ^ (1 / 24 : ℝ))
    (M : ℝ) (Real.sqrt (M : ℝ)) (Real.log ((Q2 n : ℕ) : ℝ)) _ _ _ _ hε hC hl1 ht1 hMr
    (Real.sqrt_pos.mpr (by linarith)) (Real.sq_sqrt (by linarith)) h4 h1 h2 hUn
    (Finset.sum_nonneg (fun d _ => by positivity))
    (Finset.sum_nonneg (fun d _ => by positivity)) b1 b2 b3 b4)

theorem tail_term_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖∑ q ∈ Finset.Ioc (GoldbachGRHBudget.cutoff n) (Q2 n),
          GoldbachExplicitModeledMajor.coefficient q n *
            ((GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n (H2 n) q) : ℝ) : ℂ)‖ ≤
        ε * (n : ℝ) := by
  have h2 : 0 < ε / 2 := by positivity
  filter_upwards [sqrt_geometry, coefficient_tail_small (ε / 2) h2] with n hgeo hc
  obtain ⟨hn, hQ, hQU, hU2, hQ2H2, hWH, h24, hbudget, _⟩ := hgeo
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hH : 0 < H2 n := by omega
  have hHR : (0 : ℝ) < (H2 n : ℝ) := by exact_mod_cast hH
  have h24R : 24 * (H2 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h24
  have hm (q : ℕ) (hq : q ∈ Finset.Ioc (GoldbachGRHBudget.cutoff n) (Q2 n)) :
      ‖GoldbachExplicitModeledMajor.coefficient q n *
          ((GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n (H2 n) q) : ℝ) : ℂ)‖ ≤
        ‖GoldbachExplicitModeledMajor.coefficient q n‖ * ((n : ℝ) + 1) := by
    obtain ⟨hq1, hq2⟩ := Finset.mem_Ioc.mp hq
    have hq0 : 1 ≤ q := by omega
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    have hqn : (0 : ℝ) < (q : ℝ) * (n : ℝ) := mul_pos (by linarith) (by linarith)
    have hqn1 : 1 * (n : ℝ) ≤ (q : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hqR (by linarith)
    have hr : 0 < GoldbachGRHArcs.radius n (H2 n) q := div_pos hHR hqn
    have hr2 : GoldbachGRHArcs.radius n (H2 n) q ≤ 1 / 2 := by
      unfold GoldbachGRHArcs.radius
      rw [div_le_iff₀ hqn]
      linarith
    have h0 := GoldbachGRHKernel.mass_nonneg n hr.le
    have h1 := (GoldbachGRHKernel.mass_loss n hr hr2).1
    rw [norm_mul, Complex.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have hfin : ε / 2 * ((n : ℝ) + 1) ≤ ε * (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (n : ℝ) by linarith) h2.le
    linarith
  calc _ ≤ ∑ q ∈ Finset.Ioc (GoldbachGRHBudget.cutoff n) (Q2 n),
          ‖GoldbachExplicitModeledMajor.coefficient q n *
            ((GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n (H2 n) q) : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.Ioc (GoldbachGRHBudget.cutoff n) (Q2 n),
          ‖GoldbachExplicitModeledMajor.coefficient q n‖ * ((n : ℝ) + 1) :=
        Finset.sum_le_sum hm
    _ = (∑ q ∈ Finset.Ioc (GoldbachGRHBudget.cutoff n) (Q2 n),
          ‖GoldbachExplicitModeledMajor.coefficient q n‖) * ((n : ℝ) + 1) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ ε / 2 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hc (by linarith)
    _ ≤ ε * (n : ℝ) := hfin

theorem model_diff_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖signedModel2 n - GoldbachGRHApproximation.signedModel n‖ ≤ ε * (n : ℝ) := by
  have h2 : 0 < ε / 2 := by positivity
  filter_upwards [model_diff_formula, annulus_small (ε / 2) h2, tail_term_small (ε / 2) h2]
    with n hf ha ht
  rw [hf]
  calc _ ≤ _ + _ := norm_add_le _ _
    _ ≤ ε / 2 * (n : ℝ) + ε / 2 * (n : ℝ) := add_le_add ha ht
    _ = ε * (n : ℝ) := by ring

/-! ### Part VII. The band -/

theorem band_split_aux (A B C : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hAB : A ⊆ B) (hBC : B ⊆ C) (F : ℝ → ℂ) (hF : Continuous F) :
    (∫ t in (0 : ℝ)..1, (C \ B).indicator F t) =
      (∫ t in (0 : ℝ)..1, (C \ A).indicator F t) -
        (∫ t in (0 : ℝ)..1, (B \ A).indicator F t) := by
  have hint : IntegrableOn F (Set.Ioc (0 : ℝ) 1) volume := (hF.intervalIntegrable (0 : ℝ) 1).1
  have h1 : IntervalIntegrable ((C \ A).indicator F) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hint.indicator (hC.diff hA))
  have h2 : IntervalIntegrable ((B \ A).indicator F) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hint.indicator (hB.diff hA))
  rw [← intervalIntegral.integral_sub h1 h2]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ha : t ∈ A
  · have hb := hAB ha
    have hc := hBC hb
    simp [ha, hb, hc]
  · by_cases hb : t ∈ B
    · have hc := hBC hb
      simp [ha, hb, hc]
    · by_cases hc : t ∈ C <;> simp [ha, hb, hc]

theorem band_split :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (0 : ℝ)..1,
        (GoldbachGRHArcs.cap n (Q2 n) (H2 n) \
          GoldbachGRHArcs.cap n (GoldbachGRHBudget.cutoff n) (GoldbachGRHBudget.width n)).indicator
          (GoldbachGRHApproximation.integrand n) t) =
      (∫ t in (0 : ℝ)..1,
        (GoldbachGRHArcs.cap n (Q2 n) (H2 n) \
          GoldbachGRHArcs.cap n (GoldbachGRHBudget.narrow n) (GoldbachGRHBudget.narrow n)).indicator
          (GoldbachGRHApproximation.integrand n) t) -
      ((∫ t in (0 : ℝ)..1,
          (GoldbachGRHArcs.cap n (GoldbachGRHBudget.cutoff n) (GoldbachGRHBudget.narrow n) \
            GoldbachGRHArcs.cap n (GoldbachGRHBudget.narrow n) (GoldbachGRHBudget.narrow n)).indicator
            (GoldbachGRHApproximation.integrand n) t) +
        (∫ t in (0 : ℝ)..1,
          (GoldbachGRHArcs.cap n (GoldbachGRHBudget.cutoff n) (GoldbachGRHBudget.width n) \
            GoldbachGRHArcs.cap n (GoldbachGRHBudget.cutoff n) (GoldbachGRHBudget.narrow n)).indicator
            (GoldbachGRHApproximation.integrand n) t)) := by
  filter_upwards [sqrt_geometry] with n hgeo
  obtain ⟨_, hQ, hQU, hU2, _, hWH, _⟩ := hgeo
  have hQW : GoldbachGRHBudget.narrow n ≤ GoldbachGRHBudget.width n :=
    hQU.trans (GoldbachGRHBudget.width_ge_cutoff n hQ)
  let osc (t : ℝ) := GoldbachFourthMoment.phase (-(n : ℝ) * t)
  have hOsc : Continuous osc := by unfold osc GoldbachFourthMoment.phase; fun_prop
  have hS : Continuous (GoldbachFourthMoment.primeSum n) := by
    unfold GoldbachFourthMoment.primeSum GoldbachFourthMoment.phase; fun_prop
  have hF : Continuous (GoldbachGRHApproximation.integrand n) := (hS.pow 2).mul hOsc
  rw [GoldbachGRHArcs.integrate_middle_split hQU hQW _ hF]
  exact band_split_aux _ _ _ (GoldbachGRHArcs.measurable_cap _ _ _)
    (GoldbachGRHArcs.measurable_cap _ _ _) (GoldbachGRHArcs.measurable_cap _ _ _)
    (GoldbachGRHArcs.cap_mono hQU hQW) (GoldbachGRHArcs.cap_mono hU2.le hWH) _ hF

theorem band_norm_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖∫ t in (0 : ℝ)..1,
        (GoldbachGRHArcs.cap n (Q2 n) (H2 n) \
          GoldbachGRHArcs.cap n (GoldbachGRHBudget.cutoff n) (GoldbachGRHBudget.width n)).indicator
          (GoldbachGRHApproximation.integrand n) t‖ ≤ ε * (n : ℝ) := by
  have h3 : 0 < ε / 3 := by positivity
  have key : ∀ (a b c d : ℂ) (x : ℝ), ‖a - c‖ ≤ x → ‖c - d‖ ≤ x → ‖b - d‖ ≤ x →
      ‖a - b‖ ≤ 3 * x := by
    intro a b c d x h1 h2 h4
    have he : a - b = (a - c) + (c - d) - (b - d) := by ring
    rw [he]
    have t1 := norm_sub_le ((a - c) + (c - d)) (b - d)
    have t2 := norm_add_le (a - c) (c - d)
    linarith
  filter_upwards [band_split, sqrt_signed_model_error (ε / 3) h3, model_diff_small (ε / 3) h3,
    GoldbachGRHApproximation.eventual_signed_model_error grh (ε / 3) h3] with n hs h1 h2 h4
  rw [hs]
  have h := key _ _ _ _ _ h1 h2 h4
  calc _ ≤ 3 * (ε / 3 * (n : ℝ)) := h
    _ = ε * (n : ℝ) := by ring

/-! ### Part VIII. Shifts different from zero -/

theorem integrand_eq_offdiag_add_diag (n : ℕ) (t : ℝ) :
    GoldbachGRHApproximation.integrand n t = offdiagSum n t + ((diagMass n : ℝ) : ℂ) := by
  have h0 : GoldbachFourthMoment.phase 0 = 1 := by
    unfold GoldbachFourthMoment.phase
    simp
  have hpt (j k : ℕ) : (GoldbachFourthMoment.primeWeight j : ℂ) *
        GoldbachFourthMoment.phase ((j : ℝ) * t) *
        ((GoldbachFourthMoment.primeWeight k : ℂ) * GoldbachFourthMoment.phase ((k : ℝ) * t)) *
        GoldbachFourthMoment.phase (-(n : ℝ) * t) =
      ((GoldbachFourthMoment.primeWeight j * GoldbachFourthMoment.primeWeight k : ℝ) : ℂ) *
        GoldbachFourthMoment.phase (((j : ℝ) + (k : ℝ) - (n : ℝ)) * t) := by
    have e : ((j : ℝ) + (k : ℝ) - (n : ℝ)) * t = (j : ℝ) * t + (k : ℝ) * t + -(n : ℝ) * t := by
      ring
    rw [e, GoldbachFourthMoment.phase_add, GoldbachFourthMoment.phase_add, Complex.ofReal_mul]
    ring
  have hE : GoldbachGRHApproximation.integrand n t =
      ∑ p ∈ (Finset.range (n + 1)).product (Finset.range (n + 1)),
        ((GoldbachFourthMoment.primeWeight p.1 * GoldbachFourthMoment.primeWeight p.2 : ℝ) : ℂ) *
          GoldbachFourthMoment.phase (((p.1 : ℝ) + (p.2 : ℝ) - (n : ℝ)) * t) := by
    refine Eq.trans ?_ (Finset.sum_product (Finset.range (n + 1)) (Finset.range (n + 1))
      (fun p : ℕ × ℕ =>
        ((GoldbachFourthMoment.primeWeight p.1 * GoldbachFourthMoment.primeWeight p.2 : ℝ) : ℂ) *
          GoldbachFourthMoment.phase (((p.1 : ℝ) + (p.2 : ℝ) - (n : ℝ)) * t))).symm
    unfold GoldbachGRHApproximation.integrand GoldbachFourthMoment.primeSum
    rw [pow_two, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k _ => hpt j k)
  rw [hE]
  unfold offdiagSum diagMass
  rw [Complex.ofReal_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases h : p.1 + p.2 = n
  · have hc : (p.1 : ℝ) + (p.2 : ℝ) = (n : ℝ) := by exact_mod_cast h
    have hne : ¬ (p.1 + p.2 ≠ n) := fun hx => hx h
    rw [ite_eq_right hne, ite_eq_left h, zero_add, sub_eq_zero.mpr hc, zero_mul, h0, mul_one]
  · have hne : p.1 + p.2 ≠ n := h
    rw [ite_eq_left hne, ite_eq_right h, add_zero]

theorem diagMass_le_aux1 (k : ℕ) : 0 ≤ GoldbachFourthMoment.primeWeight k := by
  unfold GoldbachFourthMoment.primeWeight
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

theorem diagMass_le_aux2 (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    GoldbachFourthMoment.primeWeight k ≤ Real.log (n : ℝ) := by
  unfold GoldbachFourthMoment.primeWeight
  split_ifs with h
  · exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hk)
  · exact Real.log_nonneg (by exact_mod_cast hn)

theorem diagMass_le (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ diagMass n ∧ diagMass n ≤ Real.log 4 * (n : ℝ) * Real.log (n : ℝ) := by
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hθ : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  constructor
  · unfold diagMass
    exact Finset.sum_nonneg fun p _ => mul_nonneg (diagMass_le_aux1 _) (diagMass_le_aux1 _)
  have h1 : diagMass n ≤ ∑ j ∈ Finset.range (n + 1),
      GoldbachFourthMoment.primeWeight j * Real.log (n : ℝ) := by
    unfold diagMass
    rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have e : (∑ k ∈ Finset.range (n + 1), if j + k = n then
        GoldbachFourthMoment.primeWeight j * GoldbachFourthMoment.primeWeight k else 0) =
        GoldbachFourthMoment.primeWeight j * GoldbachFourthMoment.primeWeight (n - j) := by
      rw [Finset.sum_eq_single (n - j)]
      · exact ite_eq_left (by omega)
      · intro k _ hk
        exact ite_eq_right (by omega)
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    exact e.le.trans (mul_le_mul_of_nonneg_left
      (diagMass_le_aux2 n (n - j) hn (Nat.sub_le n j)) (diagMass_le_aux1 j))
  have h2 : Chebyshev.theta (n : ℝ) * Real.log (n : ℝ) = ∑ j ∈ Finset.range (n + 1),
      GoldbachFourthMoment.primeWeight j * Real.log (n : ℝ) := by
    rw [GoldbachFourthMoment.theta_eq_prime_log_sum, Finset.sum_mul]
    rfl
  calc diagMass n ≤ Chebyshev.theta (n : ℝ) * Real.log (n : ℝ) := h1.trans_eq h2.symm
    _ ≤ Real.log 4 * (n : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hθ hL

theorem cap_unit_volume_le_aux1 (n H : ℕ) (i : ℕ × ℕ) :
    Integrable ((GoldbachGRHArcs.arc n H i).indicator (fun _ : ℝ => (1 : ℝ))) ∧
      (∫ t, (GoldbachGRHArcs.arc n H i).indicator (fun _ : ℝ => (1 : ℝ)) t) =
        2 * GoldbachGRHArcs.radius n H i.1 := by
  have hr : 0 ≤ GoldbachGRHArcs.radius n H i.1 := by
    unfold GoldbachGRHArcs.radius
    positivity
  have hm := GoldbachGRHArcs.measurable_arc n H i
  refine ⟨?_, ?_⟩
  · rw [integrable_indicator_iff hm, GoldbachGRHArcs.arc_eq_Icc]
    exact continuousOn_const.integrableOn_Icc
  · rw [integral_indicator hm, setIntegral_const, GoldbachGRHArcs.arc_eq_Icc,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring

theorem cap_unit_volume_le (n U H : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, (GoldbachGRHArcs.cap n U H).indicator (fun _ : ℝ => (1 : ℝ)) t) ≤
      4 * (U : ℝ) * (H : ℝ) / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hI : ∀ i ∈ GoldbachGRHArcs.centers U, Integrable
      ((GoldbachGRHArcs.arc n H i).indicator (fun _ : ℝ => (1 : ℝ)))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun i _ => (cap_unit_volume_le_aux1 n H i).1.restrict
  have hp : ∀ t : ℝ, (GoldbachGRHArcs.cap n U H).indicator (fun _ : ℝ => (1 : ℝ)) t ≤
      ∑ i ∈ GoldbachGRHArcs.centers U,
        (GoldbachGRHArcs.arc n H i).indicator (fun _ : ℝ => (1 : ℝ)) t := by
    intro t
    have hnn : ∀ i ∈ GoldbachGRHArcs.centers U,
        0 ≤ (GoldbachGRHArcs.arc n H i).indicator (fun _ : ℝ => (1 : ℝ)) t :=
      fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) t
    by_cases ht : t ∈ GoldbachGRHArcs.cap n U H
    · obtain ⟨i, hi, hti⟩ := GoldbachGRHArcs.mem_cap.mp ht
      rw [Set.indicator_of_mem ht]
      calc (1 : ℝ) = (GoldbachGRHArcs.arc n H i).indicator (fun _ : ℝ => (1 : ℝ)) t := by
            rw [Set.indicator_of_mem hti]
        _ ≤ _ := Finset.single_le_sum hnn hi
    · rw [Set.indicator_of_notMem ht]
      exact Finset.sum_nonneg hnn
  have h3 : ∀ i ∈ GoldbachGRHArcs.centers U,
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (GoldbachGRHArcs.arc n H i).indicator (fun _ : ℝ => (1 : ℝ)) t) ≤
        2 * GoldbachGRHArcs.radius n H i.1 := fun i _ =>
    (setIntegral_le_integral (cap_unit_volume_le_aux1 n H i).1
      (ae_of_all _ fun t => Set.indicator_nonneg (fun _ _ => zero_le_one) t)).trans_eq
      (cap_unit_volume_le_aux1 n H i).2
  have hs : ∀ q ∈ Finset.Icc 1 U,
      (∑ _a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
        2 * GoldbachGRHArcs.radius n H q) ≤ 4 * (H : ℝ) / (n : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hc : (((Finset.range (q + 1)).filter (fun a => a.Coprime q)).card : ℝ) ≤
        2 * (q : ℝ) := by
      have h1 := Finset.card_filter_le (Finset.range (q + 1)) (fun a => a.Coprime q)
      rw [Finset.card_range] at h1
      have h2 : ((Finset.range (q + 1)).filter (fun a => a.Coprime q)).card ≤ 2 * q := by omega
      exact_mod_cast h2
    have hr : 0 ≤ 2 * GoldbachGRHArcs.radius n H q := by
      unfold GoldbachGRHArcs.radius
      positivity
    have h1 : (H : ℝ) / ((q : ℝ) * (n : ℝ)) * ((q : ℝ) * (n : ℝ)) = (H : ℝ) :=
      div_mul_cancel₀ _ (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ 2 * (q : ℝ) * (2 * GoldbachGRHArcs.radius n H q) :=
          mul_le_mul_of_nonneg_right hc hr
      _ = 4 * (H : ℝ) / (n : ℝ) := by
          unfold GoldbachGRHArcs.radius
          rw [eq_div_iff hn0.ne']
          linear_combination 4 * h1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc (∫ t in Set.Ioc (0 : ℝ) 1,
        (GoldbachGRHArcs.cap n U H).indicator (fun _ : ℝ => (1 : ℝ)) t)
      ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ∑ i ∈ GoldbachGRHArcs.centers U,
          (GoldbachGRHArcs.arc n H i).indicator (fun _ : ℝ => (1 : ℝ)) t :=
        integral_mono_of_nonneg
          (ae_of_all _ fun t => Set.indicator_nonneg (fun _ _ => zero_le_one) t)
          (integrable_finsetSum _ hI) (ae_of_all _ hp)
    _ = ∑ i ∈ GoldbachGRHArcs.centers U, ∫ t in Set.Ioc (0 : ℝ) 1,
          (GoldbachGRHArcs.arc n H i).indicator (fun _ : ℝ => (1 : ℝ)) t :=
        integral_finsetSum _ hI
    _ ≤ ∑ i ∈ GoldbachGRHArcs.centers U, 2 * GoldbachGRHArcs.radius n H i.1 :=
        Finset.sum_le_sum h3
    _ = ∑ q ∈ Finset.Icc 1 U, ∑ _a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          2 * GoldbachGRHArcs.radius n H q :=
        GoldbachGRHArcs.sum_centers_eq U (fun i => 2 * GoldbachGRHArcs.radius n H i.1)
    _ ≤ ∑ _q ∈ Finset.Icc 1 U, 4 * (H : ℝ) / (n : ℝ) := Finset.sum_le_sum hs
    _ = 4 * (U : ℝ) * (H : ℝ) / (n : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

theorem band_offdiag_small_aux1 (n : ℕ) :
    Continuous (GoldbachGRHApproximation.integrand n) := by
  have hS : Continuous (GoldbachFourthMoment.primeSum n) := by
    unfold GoldbachFourthMoment.primeSum GoldbachFourthMoment.phase; fun_prop
  have hO : Continuous (fun t : ℝ => GoldbachFourthMoment.phase (-(n : ℝ) * t)) := by
    unfold GoldbachFourthMoment.phase; fun_prop
  exact (hS.pow 2).mul hO

theorem band_offdiag_small_aux2 (n : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    (∫ t in (0 : ℝ)..1, B.indicator (offdiagSum n) t).re =
      (∫ t in (0 : ℝ)..1, B.indicator (GoldbachGRHApproximation.integrand n) t).re -
        diagMass n * ∫ t in (0 : ℝ)..1, B.indicator (fun _ : ℝ => (1 : ℝ)) t := by
  have hpt : ∀ t : ℝ, B.indicator (offdiagSum n) t =
      B.indicator (GoldbachGRHApproximation.integrand n) t -
        ((diagMass n : ℝ) : ℂ) * ((B.indicator (fun _ : ℝ => (1 : ℝ)) t : ℝ) : ℂ) := by
    intro t
    by_cases ht : t ∈ B
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Set.indicator_of_mem ht,
        integrand_eq_offdiag_add_diag]
      push_cast
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
      simp
  have hI1 : IntervalIntegrable (B.indicator (GoldbachGRHApproximation.integrand n))
      volume 0 1 := by
    have h := (band_offdiag_small_aux1 n).intervalIntegrable (μ := volume) 0 1
    exact ⟨h.1.indicator hB, h.2.indicator hB⟩
  have hI2 : IntervalIntegrable
      (fun t : ℝ => ((B.indicator (fun _ : ℝ => (1 : ℝ)) t : ℝ) : ℂ)) volume 0 1 := by
    have h := (continuous_const (y := (1 : ℝ)) (X := ℝ)).intervalIntegrable (μ := volume) 0 1
    exact ⟨(h.1.indicator hB).ofReal, (h.2.indicator hB).ofReal⟩
  have he : (∫ t in (0 : ℝ)..1, B.indicator (offdiagSum n) t) =
      ∫ t in (0 : ℝ)..1, (B.indicator (GoldbachGRHApproximation.integrand n) t -
        ((diagMass n : ℝ) : ℂ) * ((B.indicator (fun _ : ℝ => (1 : ℝ)) t : ℝ) : ℂ)) :=
    intervalIntegral.integral_congr (fun t _ => hpt t)
  rw [he, intervalIntegral.integral_sub hI1 (hI2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, Complex.sub_re,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem band_offdiag_small_aux3 (n U H : ℕ) (hn : 1 ≤ n) (B : Set ℝ) (hB : MeasurableSet B)
    (hsub : B ⊆ GoldbachGRHArcs.cap n U H) :
    0 ≤ (∫ t in (0 : ℝ)..1, B.indicator (fun _ : ℝ => (1 : ℝ)) t) ∧
      (∫ t in (0 : ℝ)..1, B.indicator (fun _ : ℝ => (1 : ℝ)) t) ≤
        4 * (U : ℝ) * (H : ℝ) / (n : ℝ) := by
  have hc := (continuous_const (y := (1 : ℝ)) (X := ℝ)).intervalIntegrable (μ := volume) 0 1
  refine ⟨intervalIntegral.integral_nonneg zero_le_one
    (fun t _ => Set.indicator_nonneg (fun _ _ => zero_le_one) t), ?_⟩
  refine le_trans ?_ (cap_unit_volume_le n U H hn)
  refine intervalIntegral.integral_mono_on zero_le_one ⟨hc.1.indicator hB, hc.2.indicator hB⟩
    ⟨hc.1.indicator (GoldbachGRHArcs.measurable_cap _ _ _),
      hc.2.indicator (GoldbachGRHArcs.measurable_cap _ _ _)⟩ (fun t _ => ?_)
  exact Set.indicator_le_indicator_of_subset hsub (fun _ => zero_le_one) t

theorem band_offdiag_small_aux4 (ε n X d V L Q H : ℝ) (hε : 0 < ε) (hn : 0 < n)
    (hX : |X| ≤ ε / 2 * n) (hd0 : 0 ≤ d) (hd : d ≤ Real.log 4 * n * L) (hV0 : 0 ≤ V)
    (hV : V ≤ 4 * Q * H / n) (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hs : Q * H * L ^ 6 ≤ 256 * n)
    (hl : max 1 (2048 * Real.log 4 / ε) ≤ L) : |X - d * V| ≤ ε * n := by
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hl
  have hL0 : 0 < L := by linarith
  have hLK : 2048 * Real.log 4 ≤ L * ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hl)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hL5 : L ≤ L ^ 5 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have h5 : 0 < L ^ 5 := by positivity
  have hdV : d * V ≤ 4 * Real.log 4 * L * (Q * H) := by
    calc d * V ≤ (Real.log 4 * n * L) * (4 * Q * H / n) :=
          mul_le_mul hd hV hV0 (mul_nonneg (mul_nonneg hl4 hn.le) hL0.le)
      _ = 4 * Real.log 4 * L * (Q * H) := by field_simp
  have hfin : 4 * Real.log 4 * L * (Q * H) ≤ ε / 2 * n := by
    refine le_of_mul_le_mul_right ?_ h5
    calc 4 * Real.log 4 * L * (Q * H) * L ^ 5
        = 4 * Real.log 4 * (Q * H * L ^ 6) := by ring
      _ ≤ 4 * Real.log 4 * (256 * n) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2048 * Real.log 4 * (n / 2) := by ring
      _ ≤ L * ε * (n / 2) := mul_le_mul_of_nonneg_right hLK (by positivity)
      _ = L * (ε * (n / 2)) := by ring
      _ ≤ L ^ 5 * (ε * (n / 2)) := mul_le_mul_of_nonneg_right hL5 (by positivity)
      _ = ε / 2 * n * L ^ 5 := by ring
  have h0 := mul_nonneg hd0 hV0
  have h1 := mul_pos (half_pos hε) hn
  rw [abs_le] at hX ⊢
  constructor <;> linarith

theorem band_offdiag_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |(∫ t in (0 : ℝ)..1,
        (GoldbachGRHArcs.cap n (Q2 n) (H2 n) \
          GoldbachGRHArcs.cap n (GoldbachGRHBudget.cutoff n) (GoldbachGRHBudget.width n)).indicator
          (offdiagSum n) t).re| ≤ ε * (n : ℝ) := by
  have hlog : ∀ᶠ n : ℕ in atTop, max 1 (2048 * Real.log 4 / ε) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [band_norm_small (ε / 2) (half_pos hε), sqrt_size, hlog, eventually_ge_atTop 1]
    with n hb hs hl hn
  have hB : MeasurableSet (GoldbachGRHArcs.cap n (Q2 n) (H2 n) \
      GoldbachGRHArcs.cap n (GoldbachGRHBudget.cutoff n) (GoldbachGRHBudget.width n)) :=
    (GoldbachGRHArcs.measurable_cap _ _ _).diff (GoldbachGRHArcs.measurable_cap _ _ _)
  obtain ⟨hV0, hV⟩ := band_offdiag_small_aux3 n (Q2 n) (H2 n) hn _ hB Set.diff_subset
  obtain ⟨hd0, hd⟩ := diagMass_le n hn
  rw [band_offdiag_small_aux2 n _ hB]
  exact band_offdiag_small_aux4 ε n _ _ _ _ _ _ hε (by exact_mod_cast hn)
    ((Complex.abs_re_le_norm _).trans hb) hd0 hd hV0 hV (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hs.1 hl

theorem odd_part_small_np (x : ℝ) : ‖GoldbachFourthMoment.phase x‖ = 1 := by
  simp [GoldbachFourthMoment.phase, Complex.norm_exp]

noncomputable def odd_part_small_ow (k : ℕ) : ℝ :=
  if k = 2 then 0 else GoldbachFourthMoment.primeWeight k

noncomputable def odd_part_small_ser (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (odd_part_small_ow k : ℂ) * GoldbachFourthMoment.phase ((k : ℝ) * t)

noncomputable def odd_part_small_pairs (n : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
      (fun p => Odd ((p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ))),
    ((GoldbachFourthMoment.primeWeight p.1 * GoldbachFourthMoment.primeWeight p.2 : ℝ) : ℂ) *
      GoldbachFourthMoment.phase (((p.1 : ℝ) + (p.2 : ℝ) - (n : ℝ)) * t)

theorem odd_part_small_factor (n : ℕ) (hn : 2 ≤ n) (he : Even n) (t : ℝ) :
    odd_part_small_pairs n t = (2 * (Real.log 2 : ℂ)) *
      GoldbachFourthMoment.phase ((2 - (n : ℝ)) * t) * odd_part_small_ser n t := by
  classical
  let f := fun k : ℕ => (odd_part_small_ow k : ℂ) * GoldbachFourthMoment.phase ((k : ℝ) * t)
  let c := (Real.log 2 : ℂ) * GoldbachFourthMoment.phase ((2 - (n : ℝ)) * t)
  obtain ⟨m, hm⟩ := he
  have row (k l : ℕ) :
      (if Odd ((k : ℤ) + (l : ℤ) - (n : ℤ)) then
        ((GoldbachFourthMoment.primeWeight k * GoldbachFourthMoment.primeWeight l : ℝ) : ℂ) *
          GoldbachFourthMoment.phase (((k : ℝ) + (l : ℝ) - (n : ℝ)) * t) else 0) =
      (if k = 2 then c * f l else 0) + (if l = 2 then c * f k else 0) := by
    have hf2 : f 2 = 0 := by simp [f, odd_part_small_ow]
    by_cases hk : k.Prime <;> by_cases hl : l.Prime
    · rcases hk.eq_two_or_odd with rfl | hkmod <;> rcases hl.eq_two_or_odd with rfl | hlmod
      · have hh : ¬ Odd (((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) - (n : ℤ)) := by rintro ⟨z, hz⟩; omega
        rw [ite_eq_right hh]
        simp [hf2]
      · have hl2 : l ≠ 2 := by omega
        have hh : Odd ((2 : ℤ) + l - n) := ⟨(2 + (l : ℤ) - n) / 2, by omega⟩
        have ht : ((2 : ℝ) + l - n) * t = (2 - (n : ℝ)) * t + (l : ℝ) * t := by ring
        simp [hh, hl2, c, f, odd_part_small_ow, GoldbachFourthMoment.primeWeight, hl,
          Nat.prime_two, ht, GoldbachFourthMoment.phase_add]
        ring
      · have hk2 : k ≠ 2 := by omega
        have hh : Odd ((k : ℤ) + 2 - n) := ⟨((k : ℤ) + 2 - n) / 2, by omega⟩
        have ht : ((k : ℝ) + 2 - n) * t = (2 - (n : ℝ)) * t + (k : ℝ) * t := by ring
        simp [hh, hk2, c, f, odd_part_small_ow, GoldbachFourthMoment.primeWeight, hk,
          Nat.prime_two, ht, GoldbachFourthMoment.phase_add]
        ring
      · have hh : ¬Odd ((k : ℤ) + l - n) := by rintro ⟨z, hz⟩; omega
        have hk2 : k ≠ 2 := by omega
        have hl2 : l ≠ 2 := by omega
        simp [hh, hk2, hl2]
    · have hl2 : l ≠ 2 := fun h => hl (h ▸ Nat.prime_two)
      simp [f, odd_part_small_ow, GoldbachFourthMoment.primeWeight, hl, hl2]
    · have hk2 : k ≠ 2 := fun h => hk (h ▸ Nat.prime_two)
      simp [f, odd_part_small_ow, GoldbachFourthMoment.primeWeight, hk, hk2]
    · have hl2 : l ≠ 2 := fun h => hl (h ▸ Nat.prime_two)
      have hk2 : k ≠ 2 := fun h => hk (h ▸ Nat.prime_two)
      simp [GoldbachFourthMoment.primeWeight, hk, hl, hk2, hl2]
  have h2 : 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  unfold odd_part_small_pairs
  rw [Finset.sum_filter]
  change (∑ p ∈ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)), _) = _
  rw [Finset.sum_product]
  simp_rw [row, Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel, h2, ← Finset.mul_sum, f, c, odd_part_small_ser]
  ring

theorem odd_part_small_nb (n : ℕ) (hn : 2 ≤ n) (he : Even n) (M : Set ℝ) :
    ‖∫ t in (0 : ℝ)..1, M.indicator (odd_part_small_pairs n) t‖ ≤
      2 * Real.log 2 * (Real.sqrt (n + 1) * Real.log n) := by
  let a : ℝ := ∫ t in (0 : ℝ)..1, ‖odd_part_small_ser n t‖
  have hcont : Continuous (odd_part_small_ser n) := by
    unfold odd_part_small_ser GoldbachFourthMoment.phase; fun_prop
  have h2log : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg _
  have hparse : (∫ t in (0 : ℝ)..1, ‖odd_part_small_ser n t‖ ^ 2) =
      ∑ k ∈ Finset.range (n + 1), (odd_part_small_ow k) ^ 2 := by
    have h := GoldbachWindow.parseval (n + 1) (fun k => ((odd_part_small_ow k : ℝ) : ℂ))
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h
  have henergy : (∫ t in (0 : ℝ)..1, ‖odd_part_small_ser n t‖ ^ 2) ≤
      ((n : ℝ) + 1) * (Real.log n) ^ 2 := by
    rw [hparse]
    calc
      _ ≤ ∑ _k ∈ Finset.range (n + 1), (Real.log n) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Finset.mem_range.mp hk
        unfold odd_part_small_ow GoldbachFourthMoment.primeWeight
        split_ifs with _ hprime
        · simpa using sq_nonneg (Real.log (n : ℝ))
        · exact pow_le_pow_left₀ (Real.log_natCast_nonneg _) (Real.log_le_log
            (by exact_mod_cast hprime.pos) (by exact_mod_cast (show k ≤ n by omega))) _
        · simpa using sq_nonneg (Real.log (n : ℝ))
      _ = _ := by simp [nsmul_eq_mul]
  have hint : IntervalIntegrable (fun t => ‖odd_part_small_ser n t‖) volume 0 1 :=
    hcont.norm.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t => ‖odd_part_small_ser n t‖ ^ 2) volume 0 1 :=
    (hcont.norm.pow 2).intervalIntegrable _ _
  have hcs : a ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖odd_part_small_ser n t‖ ^ 2 := by
    have H := intervalIntegral.integral_nonneg (μ := volume) (a := 0) (b := 1) (by norm_num)
      (f := fun t => ‖odd_part_small_ser n t‖ ^ 2 - (2 * a) * ‖odd_part_small_ser n t‖ + a ^ 2)
      (fun t _ => by nlinarith [sq_nonneg (‖odd_part_small_ser n t‖ - a)])
    rw [intervalIntegral.integral_add (hint2.sub (hint.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hint2 (hint.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const] at H
    simp only [sub_zero, one_smul] at H
    change 0 ≤ _ - 2 * a * a + a ^ 2 at H
    linarith
  have hroot : a ≤ Real.sqrt ((n : ℝ) + 1) * Real.log n := by
    have hh := hcs.trans henergy
    have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
    have hpos : 0 ≤ Real.sqrt ((n : ℝ) + 1) * Real.log n := mul_nonneg (Real.sqrt_nonneg _) hlog
    have hh' : a ^ 2 ≤ (Real.sqrt ((n : ℝ) + 1) * Real.log n) ^ 2 := by rwa [mul_pow, hs]
    nlinarith
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, (2 * Real.log 2) * ‖odd_part_small_ser n t‖ := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) _ (hint.const_mul _)
      apply Filter.Eventually.of_forall
      intro t _
      by_cases ht : t ∈ M
      · rw [Set.indicator_of_mem ht, odd_part_small_factor n hn he, norm_mul, norm_mul, norm_mul,
          odd_part_small_np]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2log, mul_one, Complex.norm_ofNat]
      · rw [Set.indicator_of_notMem ht, norm_zero]
        positivity
    _ = 2 * Real.log 2 * a := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by positivity)

theorem odd_part_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ M : Set ℝ,
      ‖∫ t in (0 : ℝ)..1, M.indicator (fun u : ℝ =>
        ∑ p ∈ ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
          (fun p => Odd ((p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ))),
          ((GoldbachFourthMoment.primeWeight p.1 * GoldbachFourthMoment.primeWeight p.2 : ℝ) : ℂ) *
            GoldbachFourthMoment.phase (((p.1 : ℝ) + (p.2 : ℝ) - (n : ℝ)) * u)) t‖ ≤
        ε * (n : ℝ) := by
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show 0 < ε / 8 by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsmall)
  refine ⟨max N 2, ?_⟩
  intro n hn he M
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hlog := hN n ((le_max_left _ _).trans hn)
  have hroot := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hlog' : Real.log n ≤ ε / 8 * Real.sqrt n := by
    simpa only [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg n),
      abs_of_nonneg (Real.sqrt_nonneg _)] using hlog
  have hroot2 : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt n := by
    have := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg ((n : ℝ) + 1)]
  have hcoef : 2 * Real.log 2 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (odd_part_small_nb n hn2 he M).trans ?_
  calc
    _ ≤ 2 * ((2 * Real.sqrt n) * (ε / 8 * Real.sqrt n)) :=
      mul_le_mul hcoef (mul_le_mul hroot2 hlog' (Real.log_natCast_nonneg n) (by positivity))
        (by positivity) (by norm_num)
    _ ≤ ε * (n : ℝ) := by
      nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n), congrArg (fun t : ℝ => ε * t) hroot]

theorem band_even_small_aux1 (n : ℕ) (t : ℝ) :
    offdiagSum n t =
      (∑ p ∈ ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
          (fun p => Odd ((p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ))),
          ((GoldbachFourthMoment.primeWeight p.1 * GoldbachFourthMoment.primeWeight p.2 : ℝ) : ℂ) *
            GoldbachFourthMoment.phase (((p.1 : ℝ) + (p.2 : ℝ) - (n : ℝ)) * t)) + evenSum n t := by
  unfold offdiagSum evenSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h0 : (p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ) = 0
  · have h1 : ¬ (p.1 + p.2 ≠ n) := fun h => h (by omega)
    have h2 : ¬ Odd ((p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ)) := by rw [h0]; exact Int.not_odd_zero
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h.1 h0), add_zero]
  · have h1 : p.1 + p.2 ≠ n := fun h => h0 (by omega)
    by_cases he : Even ((p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ))
    · rw [ite_eq_left h1, ite_eq_right (Int.not_odd_iff_even.mpr he), ite_eq_left ⟨h0, he⟩,
        zero_add]
    · rw [ite_eq_left h1, ite_eq_left (Int.not_even_iff_odd.mp he),
        ite_eq_right (fun h => he h.2), add_zero]

theorem band_even_small_aux2 (n : ℕ) (M : Set ℝ) (hM : MeasurableSet M) :
    (∫ t in (0 : ℝ)..1, M.indicator (evenSum n) t) =
      (∫ t in (0 : ℝ)..1, M.indicator (offdiagSum n) t) -
      (∫ t in (0 : ℝ)..1, M.indicator (fun u : ℝ =>
        ∑ p ∈ ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
          (fun p => Odd ((p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ))),
          ((GoldbachFourthMoment.primeWeight p.1 * GoldbachFourthMoment.primeWeight p.2 : ℝ) : ℂ) *
            GoldbachFourthMoment.phase (((p.1 : ℝ) + (p.2 : ℝ) - (n : ℝ)) * u)) t) := by
  have hp : ∀ c : ℝ, Continuous (fun u : ℝ => GoldbachFourthMoment.phase (c * u)) := by
    intro c
    unfold GoldbachFourthMoment.phase
    fun_prop
  have hi : ∀ F : ℝ → ℂ, Continuous F → IntervalIntegrable (M.indicator F) volume 0 1 :=
    fun F hF => ⟨(hF.intervalIntegrable 0 1).1.indicator hM,
      (hF.intervalIntegrable 0 1).2.indicator hM⟩
  have hE : Continuous (evenSum n) := by
    unfold evenSum
    exact continuous_finsetSum _ fun p _ => continuous_const.mul (hp _)
  have hO : Continuous (fun u : ℝ =>
        ∑ p ∈ ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
          (fun p => Odd ((p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ))),
          ((GoldbachFourthMoment.primeWeight p.1 * GoldbachFourthMoment.primeWeight p.2 : ℝ) : ℂ) *
            GoldbachFourthMoment.phase (((p.1 : ℝ) + (p.2 : ℝ) - (n : ℝ)) * u)) :=
    continuous_finsetSum _ fun p _ => continuous_const.mul (hp _)
  rw [eq_sub_iff_add_eq', ← intervalIntegral.integral_add (hi _ hO) (hi _ hE)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  by_cases ht : t ∈ M
  · simp only [Set.indicator_of_mem ht]
    exact (band_even_small_aux1 n t).symm
  · simp only [Set.indicator_of_notMem ht, add_zero]

theorem band_even_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, Even n →
      |(∫ t in (0 : ℝ)..1,
        (GoldbachGRHArcs.cap n (Q2 n) (H2 n) \
          GoldbachGRHArcs.cap n (GoldbachGRHBudget.cutoff n) (GoldbachGRHBudget.width n)).indicator
          (evenSum n) t).re| ≤ ε * (n : ℝ) := by
  have h2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (band_offdiag_small (ε / 2) h2)
  obtain ⟨N2, hN2⟩ := odd_part_small (ε / 2) h2
  refine ⟨max N1 N2, fun n hn he => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h3 := hN2 n (le_trans (le_max_right _ _) hn) he
    (GoldbachGRHArcs.cap n (Q2 n) (H2 n) \
      GoldbachGRHArcs.cap n (GoldbachGRHBudget.cutoff n) (GoldbachGRHBudget.width n))
  have h4 := (Complex.abs_re_le_norm _).trans h3
  rw [band_even_small_aux2 n _ ((GoldbachGRHArcs.measurable_cap _ _ _).diff
    (GoldbachGRHArcs.measurable_cap _ _ _)), Complex.sub_re]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h4
  rw [abs_le]
  constructor <;> linarith

end SqrtBandGRH

/-! ### Final theorems (frozen statements) -/

theorem Conjectures.Cuts.Task0b02ca3700e31d4afbb81558 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x1 x5) : ℂ) * x2 ((↑x5 : ℝ) * x4); have x4 : ℕ → ℕ → ℝ → ℂ := fun (x4 x5 : ℕ) (x6 : ℝ) => x3 x4 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x5 : ℕ → ℕ → Set ℝ := fun (x5 x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x5 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x5 * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => x5 ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊ x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => x5 ⌊√(↑x7 : ℝ) / (↑(Nat.log (2 : ℕ) (x7 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊ x7; have x8 : Set ℝ → ℕ → ℕ → ℂ := fun (x8 : Set ℝ) (x9 x10 : ℕ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), x8.indicator (x4 x9 x10) x11; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → -(x9 * (↑x12 : ℝ)) ≤ (x8 (x7 x12 \ x6 x12) x12 x12).re) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 e he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (SqrtBandGRH.band_norm_small e he)
  refine ⟨N, fun n hn _ => ?_⟩
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans (hN n hn))).1
