import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

namespace WindowL2

open Complex Real Set Filter MeasureTheory FourierTransform
open scoped Topology ENNReal

/-- Plancherel's identity for functions in `L¹ ∩ L²`. -/
theorem plancherel (f : ℝ → ℂ) (h1 : Integrable f) (h2 : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ ∫ x, ‖𝓕 f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  let F := h2.toLp f
  have hcont : Continuous (𝓕 f) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) h1
  have hLF : MemLp (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) 2 := Lp.memLp _
  have hae : 𝓕 f =ᵐ[volume] (𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) := by
    apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
      (hLF.locallyIntegrable (by norm_num))
    intro g hg hgc
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have hgc' : HasCompactSupport (fun x => (g x : ℂ)) := hgc.comp_left (g := fun x : ℝ => (x:ℂ)) (by simp)
    let G : SchwartzMap ℝ ℂ := hgc'.toSchwartzMap hg'
    have hGx (x : ℝ) : G x = (g x : ℂ) := rfl
    have e1 : ∫ x, g x • 𝓕 f x = ∫ x, f x * 𝓕 G x := by
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
        (L := innerₛₗ ℝ) (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (f := f) (g := fun x => G x)
        Real.continuous_fourierChar continuous_inner h1 G.integrable
      have h' : ∫ ξ, 𝓕 f ξ • G ξ = ∫ x, f x • 𝓕 (fun x => G x) x := by
        have hl (x : ℝ) : VectorFourier.fourierIntegral Real.fourierChar volume (innerₛₗ ℝ).flip (fun x => G x) x
            = 𝓕 (fun x => G x) x := by
          rw [Real.fourier_eq]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          change Real.fourierChar (-(inner ℝ x y)) • G y = Real.fourierChar (-(inner ℝ y x)) • G y
          rw [real_inner_comm]
        simp only [hl] at h
        exact h
      calc
        _ = ∫ ξ, 𝓕 f ξ • G ξ := by
          congr 1; ext x; rw [hGx, Complex.real_smul, smul_eq_mul, mul_comm]
        _ = _ := by rw [h']; rfl
    have e2 := congrArg (fun T => T G) (Lp.fourier_toTemperedDistribution_eq F)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at e2
    rw [e1]
    have e3 : ∫ x, f x * 𝓕 G x = ∫ x, 𝓕 G x • F x := by
      apply integral_congr_ae
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul, mul_comm]
    rw [e3, e2]
    congr 1
  have key (G : Lp ℂ 2 (volume : Measure ℝ)) : ∫ x, ‖G x‖ ^ 2 = ‖G‖ ^ 2 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) G
    rw [L2.inner_def] at h
    have hh : ∫ x, inner ℂ (G x) (G x) = ((∫ x, ‖G x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1; ext x
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hh] at h
    have h' := congrArg Complex.re h
    simpa [← Complex.ofReal_pow] using h'
  have n1 : ∫ x, ‖𝓕 f x‖ ^ 2 = ∫ x, ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
  have n2 : ∫ x, ‖F x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  refine ⟨hLF.ae_eq hae.symm, ?_⟩
  rw [n1, key, Lp.norm_fourier_eq, ← key, n2]

/-- The pure exponential in logarithmic coordinates. -/
noncomputable def expLog (σ : ℝ) (w : ℂ) (v : ℝ) : ℂ :=
  (Real.exp (σ * v) : ℂ) * Complex.exp (-(w * (Real.exp v : ℂ)))

theorem norm_expLog (σ : ℝ) (w : ℂ) (v : ℝ) :
    ‖expLog σ w v‖ = Real.exp (σ * v) * Real.exp (-(w.re * Real.exp v)) := by
  rw [expLog, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_exp]
  simp [Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im]

theorem continuous_expLog (σ : ℝ) (w : ℂ) : Continuous (expLog σ w) := by
  unfold expLog; fun_prop

theorem gamma_exp_integral {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) :
    Integrable (fun v : ℝ => Real.exp (σ * v) * Real.exp (-(c * Real.exp v))) ∧
    ∫ v : ℝ, Real.exp (σ * v) * Real.exp (-(c * Real.exp v)) = c ^ (-σ) * Real.Gamma σ := by
  have himg : Real.exp '' univ = Ioi 0 := by
    rw [image_univ, Real.range_exp]
  have hder : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  let g := fun t : ℝ => t ^ (σ - 1) * Real.exp (-(c * t))
  have hg : IntegrableOn g (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1:ℝ)) (s := σ - 1) (b := c)
      (by linarith) zero_lt_one hc
    simpa only [Real.rpow_one, neg_mul] using h
  have hp (v : ℝ) : |Real.exp v| • g (Real.exp v) = Real.exp (σ * v) * Real.exp (-(c * Real.exp v)) := by
    dsimp only [g]
    rw [abs_of_pos (Real.exp_pos _), smul_eq_mul, ← mul_assoc, ← Real.exp_mul, ← Real.exp_add]
    congr 2; ring
  constructor
  · have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hder
      Real.exp_injective.injOn g).mp (by rwa [himg])
    rw [integrableOn_univ] at h
    exact h.congr (Eventually.of_forall hp)
  · have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hder
      Real.exp_injective.injOn g
    rw [himg, setIntegral_univ] at h
    simp_rw [hp] at h
    rw [← h]
    have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi hσ hc
    dsimp only [g]
    rw [hh, one_div, Real.inv_rpow hc.le, Real.rpow_neg hc.le]

end WindowL2

namespace WindowL2

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression
open scoped Topology Interval

/-- `∫ t^(s-1) e^{-zt} = Γ(s) z^{-s}` for `Re s > 0` and `Re z > 0`. -/
theorem exp_mellin {s z : ℂ} (hs : 0 < s.re) (hz : 0<z.re) :
    (∫ t in Ioi (0:ℝ), (t:ℂ)^(s-1)*Complex.exp (-(z*t))) = Complex.Gamma s * z^(-s) := by
  let F := fun (w:ℂ) (t:ℝ) => (t:ℂ)^(s-1)*Complex.exp (-(w*t))
  let D := fun (w:ℂ) (t:ℝ) => (t:ℂ)^(s-1)*Complex.exp (-(w*t))*(-(t:ℂ))
  let U := {w : ℂ | 0<w.re}
  have hU : IsOpen U := continuous_re.isOpen_preimage (Ioi (0:ℝ)) isOpen_Ioi
  have hlap (k : ℝ) (hk : -1 < k) {c : ℝ} (hc : 0 < c) :
      IntegrableOn (fun t : ℝ => t^k*Real.exp (-(c*t))) (Ioi 0) := by
    simpa only [Real.rpow_one,neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=(1:ℝ)) (s:=k) (b:=c) hk zero_lt_one hc)
  have hnorm (w : ℂ) (t : ℝ) (ht : 0<t) : ‖F w t‖ = t^(s.re-1)*Real.exp (-(w.re*t)) := by
    simp only [F,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht,sub_re,one_re,
      Complex.norm_exp,neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hmeas (w : ℂ) : Measurable (F w) := by dsimp [F]; fun_prop
  have hInt (w : ℂ) (hw : 0<w.re) : IntegrableOn (F w) (Ioi 0) := by
    apply (hlap (s.re-1) (by linarith) hw).mono' (hmeas w).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact (hnorm w t ht).le
  have hAnal : AnalyticOnNhd ℂ (fun w => ∫ t in Ioi 0, F w t) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    have hw' : 0<w.re := hw
    have hm := (continuous_re.isOpen_preimage (Ioi (w.re/2)) isOpen_Ioi).mem_nhds
      (show w.re/2<w.re by linarith)
    have hd (w:ℂ) (t:ℝ) : HasDerivAt (fun v => F v t) (D w t) w := by
      simpa [F,D,mul_assoc] using ((((hasDerivAt_id w).mul_const (t:ℂ)).neg.cexp).const_mul ((t:ℂ)^(s-1)))
    have hDb : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ u ∈ {v : ℂ | w.re/2<v.re},
        ‖D u t‖ ≤ t^s.re*Real.exp (-(w.re/2*t)) := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht u hu
      have ht' : 0 < t := ht
      change ‖F u t * -(t:ℂ)‖ ≤ _
      rw [norm_mul,hnorm u t ht,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
      have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_of_lt hu : w.re/2 ≤ u.re) ht'.le))
      have hpw : t^(s.re-1)*t = t^s.re := by
        rw [← Real.rpow_add_one ht'.ne']; congr 1; ring
      calc
        _ = t^s.re*Real.exp (-(u.re*t)) := by rw [← hpw]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg ht'.le _)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hm
      (Eventually.of_forall (fun v => (hmeas v).aestronglyMeasurable)) (hInt w hw')
      (show AEStronglyMeasurable (D w) (volume.restrict (Ioi 0)) by dsimp [D]; fun_prop)
      hDb (hlap s.re (by linarith) (half_pos hw'))
      (Eventually.of_forall (fun t u _ => hd u t))).2.differentiableAt.differentiableWithinAt
  have hRight : AnalyticOnNhd ℂ (fun w : ℂ => Complex.Gamma s*w^(-s)) U := by
    intro w hw
    exact analyticAt_const.mul (analyticAt_id.cpow analyticAt_const (Or.inl hw))
  have hreal {v : ℝ} (hv : 0<v) :
      (∫ t in Ioi (0:ℝ), F (v:ℂ) t) = Complex.Gamma s*(v:ℂ)^(-s) := by
    dsimp only [F]
    rw [integral_cpow_mul_exp_neg_mul_Ioi hs hv,one_div,
      inv_cpow_ofReal_nonneg hv.le,cpow_neg,mul_comm]
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (1:ℂ), (∫ t in Ioi (0:ℝ), F w t) =
      Complex.Gamma s*w^(-s) := by
    have hreal' : ∃ᶠ v : ℝ in 𝓝[≠] (1:ℝ), 0<v :=
      (show ∀ᶠ v : ℝ in 𝓝[≠] (1:ℝ), 0<v from nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)).frequently
    rw [frequently_iff_seq_forall] at hreal' ⊢
    obtain ⟨v,hv,h⟩ := hreal'
    refine ⟨fun n => (v n : ℂ),?_,fun n => hreal (h n)⟩
    rw [tendsto_nhdsWithin_iff] at hv ⊢
    exact ⟨by simpa using tendsto_ofReal_iff.mpr hv.1,by simpa using hv.2⟩
  exact hAnal.eqOn_of_preconnected_of_frequently_eq hRight (convex_halfSpace_re_gt 0).isPreconnected
    (show (1:ℂ) ∈ U by simp [U]) hfreq hz

theorem memLp_two_of_sq {f : ℝ → ℂ} (hf : AEStronglyMeasurable f) (h : Integrable (fun x => ‖f x‖^2)) :
    MemLp f 2 := (memLp_two_iff_integrable_sq_norm hf).mpr h

theorem fourier_expLog {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : 0 < w.re) (x : ℝ) :
    FourierTransform.fourier (expLog σ w) x =
      Complex.Gamma (vertical σ (-(2*Real.pi*x))) * w^(-(vertical σ (-(2*Real.pi*x)))) := by
  let s := vertical σ (-(2*Real.pi*x))
  have hs : s.re = σ := by simp [s, vertical]
  rw [← exp_mellin (s := s) (by rw [hs]; exact hσ) hw]
  have hder : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  have himg : Real.exp '' univ = Ioi 0 := by rw [image_univ, Real.range_exp]
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hder
    Real.exp_injective.injOn (fun t : ℝ => (t:ℂ)^(s-1)*Complex.exp (-(w*t)))
  rw [himg, setIntegral_univ] at h
  rw [h, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  ext v
  rw [abs_of_pos (Real.exp_pos _), Complex.real_smul, smul_eq_mul, expLog,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos v).ne'), ← Complex.ofReal_log (Real.exp_pos v).le,
    Real.log_exp, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [s, vertical]
  push_cast
  ring

/-- Energy of the Gamma factor on a ray, from Plancherel. -/
theorem gamma_energy {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : 0 < w.re) :
    Integrable (fun t : ℝ => ‖gammaKernel w (vertical σ t)‖^2) ∧
    ∫ t : ℝ, ‖gammaKernel w (vertical σ t)‖^2 = 2*Real.pi*((2*w.re)^(-(2*σ)) * Real.Gamma (2*σ)) := by
  have hc := continuous_expLog σ w
  have h1 := (gamma_exp_integral hσ hw).1
  have h2 := gamma_exp_integral (σ := 2*σ) (c := 2*w.re) (by linarith) (by linarith)
  have hi : Integrable (expLog σ w) := by
    apply h1.mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun v => (norm_expLog σ w v).le
  have hsq (v : ℝ) : ‖expLog σ w v‖^2 = Real.exp (2*σ*v) * Real.exp (-(2*w.re*Real.exp v)) := by
    rw [norm_expLog, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 2 <;> push_cast <;> ring
  have hm : MemLp (expLog σ w) 2 := memLp_two_of_sq hc.aestronglyMeasurable (by
    simp_rw [hsq]; exact h2.1)
  obtain ⟨p1, p2⟩ := plancherel _ hi hm
  have hF (x : ℝ) : FourierTransform.fourier (expLog σ w) x = gammaKernel w (vertical σ ((-(2*Real.pi))*x)) := by
    rw [fourier_expLog hσ hw, gammaKernel]; congr 3 <;> simp [neg_mul]
  have hp : (0:ℝ) < 2*Real.pi := by positivity
  have hne : (-(2*Real.pi)) ≠ 0 := (neg_neg_of_pos hp).ne
  let G := fun t : ℝ => ‖gammaKernel w (vertical σ t)‖^2
  have hG : Integrable (fun x => G ((-(2*Real.pi))*x)) := by
    have h := (memLp_two_iff_integrable_sq_norm p1.aestronglyMeasurable).mp p1
    simpa only [hF] using h
  have hGi := (integrable_comp_mul_left_iff G hne).mp hG
  refine ⟨hGi, ?_⟩
  have hcv := Measure.integral_comp_mul_left G (-(2*Real.pi))
  simp only [hF, hsq] at p2
  change ∫ x, G ((-(2*Real.pi))*x) = _ at p2
  rw [p2, h2.2, abs_inv, abs_neg, abs_of_pos hp, smul_eq_mul] at hcv
  change ∫ t, G t = _
  rw [hcv]
  field_simp

/-- The same with two extra powers of the ordinate. -/
theorem gamma_energy_sq {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : 0 < w.re) (hw1 : ‖w‖ = 1) :
    Integrable (fun t : ℝ => t^2*‖gammaKernel w (vertical σ t)‖^2) ∧
    ∫ t : ℝ, t^2*‖gammaKernel w (vertical σ t)‖^2 ≤
      2*Real.pi*((2*w.re)^(-(2*(σ+1))) * Real.Gamma (2*(σ+1))) := by
  have h := gamma_energy (σ := σ+1) (by linarith) hw
  have hb (t : ℝ) : t^2*‖gammaKernel w (vertical σ t)‖^2 ≤ ‖gammaKernel w (vertical (σ+1) t)‖^2 := by
    let s := vertical σ t
    have hsne : s ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [s, vertical] at this
      linarith
    have hs1 : vertical (σ+1) t = s + 1 := by simp [s, vertical]; ring
    have hwne : w ≠ 0 := by intro h; simp [h] at hw
    have he : gammaKernel w (vertical (σ+1) t) = s * gammaKernel w s * w⁻¹ := by
      rw [hs1, gammaKernel, gammaKernel, Complex.Gamma_add_one _ hsne, neg_add, Complex.cpow_add _ _ hwne,
        Complex.cpow_neg_one]
      ring
    rw [he, norm_mul, norm_mul, norm_inv, hw1, inv_one, mul_one, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have ht : |t| ≤ ‖s‖ := by simpa [s, vertical] using Complex.abs_im_le_norm s
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hc : Continuous (fun t : ℝ => gammaKernel w (vertical σ t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (gammaKernel_analyticAt hw (s := vertical σ t) (by simp [vertical]; exact hσ)).continuousAt.comp
      (f := fun u : ℝ => vertical σ u) (by unfold vertical; fun_prop)
  have hi : Integrable (fun t : ℝ => t^2*‖gammaKernel w (vertical σ t)‖^2) := by
    apply h.1.mono' ((continuous_id.pow 2).mul (hc.norm.pow 2)).aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    change ‖t^2*‖gammaKernel w (vertical σ t)‖^2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg _))]
    exact hb t
  exact ⟨hi, (integral_mono hi h.1 hb).trans_eq h.2⟩

end WindowL2

namespace WindowL2

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression
open scoped Topology Interval

/-- constant for the logarithmic derivative at distance `η` from the critical line -/
noncomputable def ldC (η : ℝ) : ℝ := (1440 + (1440 * Real.log 48 + 1 / η) / Real.log (47/46)) * 11 + 8

theorem ldC_pos {η : ℝ} (hη : 0 < η) : 0 < ldC η := by
  have h1 : 0 < Real.log (47/46) := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 48 := Real.log_pos (by norm_num)
  unfold ldC; positivity

theorem logDeriv_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1/2)
    {η : ℝ} (hη : 0 < η) {s : ℂ} (hs₀ : 1/2 + η ≤ s.re) (hs₁ : s.re ≤ 2) (hs : 1/4 ≤ ‖s - 1‖) :
    ‖logDeriv χ.LFunction s‖ ≤ ldC η * Real.log ((q:ℝ) * (2 + |s.im|)) := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q from q.pos_of_neZero)
  have hl2 : Real.log 2 ≤ Real.log ((q:ℝ) * (2 + |s.im|)) := by
    apply Real.log_le_log (by norm_num)
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_mul_of_one_le_left (by positivity) hq)
  have hl : (1/2:ℝ) ≤ Real.log ((q:ℝ) * (2 + |s.im|)) := by linarith [Real.log_two_gt_d9]
  have hA : 0 ≤ 1440 + (1440 * Real.log 48 + 1 / η) / Real.log (47/46) := by
    have h1 : 0 < Real.log (47/46) := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 48 := Real.log_pos (by norm_num)
    positivity
  have hdist (ρ : ℂ) (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1) (hL : χ.LFunction ρ = 0) : η ≤ ‖s - ρ‖ := by
    have h := Complex.abs_re_le_norm (s - ρ)
    rw [Complex.sub_re, hGRH ρ h₀ h₁ hL] at h
    exact (by linarith : η ≤ s.re - 1/2).trans ((le_abs_self _).trans h)
  by_cases hχ : χ = 1
  · subst χ
    have hc : (1 : DirichletCharacter ℂ q).conductor = q := hprim
    have hq1 : q = 1 := by simpa only [DirichletCharacter.conductor_one] using hc.symm
    subst q
    simp only [DirichletCharacter.LFunction_modOne_eq, Nat.cast_one, one_mul] at *
    have hne : s ≠ 1 := by intro h; norm_num [h] at hs
    have h := zeta_logDeriv_of_zero_separation s (by linarith) hs₁ hne hη hdist
    have hi : ‖s-1‖⁻¹ ≤ 4 := by
      have := inv_anti₀ (by norm_num : (0:ℝ) < 1/4) hs
      norm_num at this ⊢
      exact this
    unfold ldC
    linarith only [h, hi, hl]
  · have h := nonprincipal_strip_logDeriv_of_separation χ hχ s (by linarith) hs₁ hη hdist
    apply h.trans
    unfold ldC
    nlinarith only [mul_nonneg hA (by linarith : 0 ≤ Real.log ((q:ℝ) * (2 + |s.im|))), hl]

theorem poly_exp {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    (3+x)^3 * Real.exp (-a*x) ≤ C * Real.exp (-(a/2)*x) := by
  refine ⟨(2/a)^3 * 6 * Real.exp (a/2*3), by positivity, fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp (a/2*(3+x)) (by positivity) 3
  rw [div_le_iff₀ (by positivity)] at h
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6, mul_pow] at h
  have h3 : (3+x)^3 ≤ (2/a)^3 * 6 * Real.exp (a/2*(3+x)) := by
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ (2/a)^3 by positivity)
    calc
      _ = (2/a)^3 * ((a/2)^3 * (3+x)^3) := by field_simp
      _ ≤ _ := this
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq
  have he : Real.exp (a/2*(3+x)) * Real.exp (-a*x) = Real.exp (a/2*3) * Real.exp (-(a/2)*x) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination ((2/a)^3*6) * he

/-- pointwise exponential decay of the Mellin integrand right of the critical line -/
theorem integrand_decay {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1/2)
    {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : 0 < z.re) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ s : ℂ, 1/2 + η ≤ s.re → s.re ≤ 2 → 1/4 ≤ ‖s - 1‖ →
      ‖twistIntegrand χ z s‖ ≤ C * Real.exp (-a * |s.im|) := by
  obtain ⟨B, hB, hker⟩ := gammaKernel_strip_bound hz
  let a := z.re/‖z‖
  have ha : 0 < a := div_pos hz (hz.trans_le (Complex.re_le_norm z))
  obtain ⟨C, hC, hpe⟩ := poly_exp ha
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q from q.pos_of_neZero)
  have hK := ldC_pos hη
  refine ⟨ldC η * q * B * C, a/2, by positivity, half_pos ha, fun s h0 h1 h2 => ?_⟩
  have hl := logDeriv_strip χ hprim hGRH hη h0 h1 h2
  have hk := hker s (by linarith) h1
  have hlog : Real.log ((q:ℝ) * (2 + |s.im|)) ≤ q * (3 + |s.im|) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (q:ℝ) * (2 + |s.im|) by positivity)
    nlinarith [abs_nonneg s.im]
  rw [twistIntegrand, norm_mul, norm_neg]
  calc
    _ ≤ (ldC η * (q * (3 + |s.im|))) * (B*(3+|s.im|)^2*Real.exp (-a*|s.im|)) :=
      mul_le_mul (hl.trans (mul_le_mul_of_nonneg_left hlog hK.le)) hk (norm_nonneg _) (by positivity)
    _ = (ldC η * q * B) * ((3+|s.im|)^3 * Real.exp (-a*|s.im|)) := by ring
    _ ≤ (ldC η * q * B) * (C * Real.exp (-(a/2)*|s.im|)) :=
      mul_le_mul_of_nonneg_left (hpe _ (abs_nonneg _)) (by positivity)
    _ = _ := by ring

theorem exp_abs_integrable {a : ℝ} (ha : 0 < a) : Integrable (fun t : ℝ => Real.exp (-a*|t|)) := by
  have h := damped_abs_mass (T := 1/(2*a)) (by positivity)
  have he : (fun t : ℝ => Real.exp (-|t|/(2*(1/(2*a))))) = fun t : ℝ => Real.exp (-a*|t|) := by
    ext t; congr 1; field_simp
  rw [he] at h
  by_contra hn
  rw [integral_undef hn] at h
  have : 0 < 4*(1/(2*a)) := by positivity
  linarith

theorem integrand_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1/2)
    {σ : ℝ} (hσ : 1/2 < σ) (hσ1 : σ ≠ 1) {z : ℂ} (hz : 0 < z.re) :
    Continuous (fun t : ℝ => twistIntegrand χ z (vertical σ t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let s := vertical σ t
  have hsr : s.re = σ := by simp [s, vertical]
  have hne : s ≠ 1 := by intro h; rw [h] at hsr; exact hσ1 (by simpa using hsr.symm)
  have hL : χ.LFunction s ≠ 0 := by
    intro h0
    by_cases h1 : s.re < 1
    · have := hGRH s (by rw [hsr]; linarith) h1 h0
      rw [hsr] at this; linarith
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hne) (not_lt.mp h1) h0
  have han : AnalyticAt ℂ χ.LFunction s := by
    have h : AnalyticOnNhd ℂ χ.LFunction ({1}ᶜ : Set ℂ) :=
      (show DifferentiableOn ℂ χ.LFunction ({1}ᶜ : Set ℂ) from fun w hw =>
        (DirichletCharacter.differentiableAt_LFunction χ w (.inl hw)).differentiableWithinAt).analyticOnNhd
        isOpen_compl_singleton
    exact h s hne
  have hA : AnalyticAt ℂ (twistIntegrand χ z) s :=
    (han.deriv.div han hL).neg.mul (gammaKernel_analyticAt hz (by rw [hsr]; linarith))
  exact hA.continuousAt.comp (f := fun u : ℝ => vertical σ u) (by unfold vertical; fun_prop)

/-- Shifting the contour to `Re s = σ = 1/2 + η` under GRH crosses only the pole at one. -/
theorem smoothedTwist_line {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1/2)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun t : ℝ => twistIntegrand χ z (vertical (1/2+η) t)) ∧
    smoothedTwist χ z - (if χ=1 then z⁻¹ else 0) =
      (1/(2*Real.pi):ℝ) • ∫ t : ℝ, twistIntegrand χ z (vertical (1/2+η) t) := by
  classical
  let σ := 1/2+η
  let F := twistIntegrand χ z
  obtain ⟨C, a, hC, ha, hdec⟩ := integrand_decay χ hprim hGRH hη hz
  have hre (σ t : ℝ) : (vertical σ t).re = σ := by simp [vertical]
  have him (σ t : ℝ) : (vertical σ t).im = t := by simp [vertical]
  have hIexp := (exp_abs_integrable ha).const_mul C
  have hσn (t : ℝ) : 1/4 ≤ ‖vertical σ t - 1‖ := by
    have h := Complex.abs_re_le_norm (vertical σ t - 1)
    rw [Complex.sub_re, hre, Complex.one_re, abs_of_nonpos (by dsimp [σ]; linarith)] at h
    dsimp [σ] at h ⊢; linarith
  have h2n (t : ℝ) : 1/4 ≤ ‖vertical 2 t - 1‖ := by
    have h := Complex.abs_re_le_norm (vertical 2 t - 1)
    rw [Complex.sub_re, hre, Complex.one_re] at h
    norm_num at h ⊢; linarith
  have hIσ : Integrable (fun t : ℝ => F (vertical σ t)) := by
    apply hIexp.mono' (integrand_continuous χ hGRH (by dsimp [σ]; linarith) (by dsimp [σ]; linarith) hz).aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    have h := hdec (vertical σ t) (by rw [hre]) (by rw [hre]; dsimp [σ]; linarith) (hσn t)
    rwa [him] at h
  have hI2 : Integrable (fun t : ℝ => F (vertical 2 t)) := by
    apply hIexp.mono' (integrand_continuous χ hGRH (by norm_num) (by norm_num) hz).aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    have h := hdec (vertical 2 t) (by rw [hre]; linarith) (by rw [hre]) (h2n t)
    rwa [him] at h
  let T := fun n : ℕ => (n:ℝ)+1
  have hT : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hTn : Tendsto (fun n => -T n) atTop atBot := tendsto_neg_atTop_atBot.comp hT
  let H := fun y : ℝ => ∫ x : ℝ in σ..2, F ((x:ℂ)+(y:ℂ)*I)
  have hH (y : ℝ) (hy : 1 ≤ |y|) : ‖H y‖ ≤ 2*C*Real.exp (-a*|y|) := by
    have hb : ∀ x ∈ Ι σ 2, ‖F ((x:ℂ)+(y:ℂ)*I)‖ ≤ C*Real.exp (-a*|y|) := by
      intro x hx
      rw [uIoc_of_le (by dsimp [σ]; linarith)] at hx
      have hn : 1/4 ≤ ‖vertical x y - 1‖ := by
        have h := Complex.abs_im_le_norm (vertical x y - 1)
        rw [Complex.sub_im, him, Complex.one_im, sub_zero] at h
        linarith
      have h := hdec (vertical x y) (by rw [hre]; exact hx.1.le) (by rw [hre]; exact hx.2) hn
      rwa [him] at h
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    apply h.trans
    rw [abs_of_nonneg (show 0 ≤ 2-σ by dsimp [σ]; linarith)]
    have hp : 0 ≤ C*Real.exp (-a*|y|) := by positivity
    have : 2 - σ ≤ 2 := by dsimp [σ]; linarith
    nlinarith only [mul_le_mul_of_nonneg_left this hp]
  have hexp : Tendsto (fun n => 2*C*Real.exp (-a*T n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n => -a*T n) atTop atBot := hT.const_mul_atTop_of_neg (neg_neg_of_pos ha)
    simpa using (Real.tendsto_exp_atBot.comp h).const_mul (2*C)
  have hT1 (n : ℕ) : 1 ≤ T n := by dsimp [T]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hHp : Tendsto (fun n => H (T n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by
      have h := hH (T n) (by rw [abs_of_pos (by linarith [hT1 n])]; exact hT1 n)
      rwa [abs_of_pos (by linarith [hT1 n])] at h) hexp
  have hHm : Tendsto (fun n => H (-T n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by
      have h := hH (-T n) (by rw [abs_neg, abs_of_pos (by linarith [hT1 n])]; exact hT1 n)
      rwa [abs_neg, abs_of_pos (by linarith [hT1 n])] at h) hexp
  have hV2 := intervalIntegral_tendsto_integral hI2 hTn hT
  have hVσ := intervalIntegral_tendsto_integral hIσ hTn hT
  have hrect (n : ℕ) : H (-T n) - H (T n) + I * (∫ t in (-T n)..T n, F (vertical 2 t))
      - I * (∫ t in (-T n)..T n, F (vertical σ t)) = (2*Real.pi*I)*(if χ=1 then z⁻¹ else 0) := by
    have h := character_weighted_rectangle χ (gammaKernel z)
      (fun _ hs => gammaKernel_analyticAt hz hs) (a := σ) (b := 2) (u := -T n) (v := T n)
      (by dsimp [σ]; linarith) (by dsimp [σ]; linarith) (by norm_num) (by linarith [hT1 n]) (by linarith [hT1 n])
      ∅ (by
        intro w
        simp only [Finset.notMem_empty, false_iff]
        rintro ⟨hbox, hw1, hw0⟩
        have hwr : σ ≤ w.re := hbox.1.1
        by_cases hlt : w.re < 1
        · have := hGRH w (by dsimp [σ] at hwr; linarith) hlt hw0
          dsimp [σ] at hwr; linarith
        · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hw1) (not_lt.mp hlt) hw0)
      (by simp)
    have hmass : gammaKernel z 1 = z⁻¹ := by simp [gammaKernel,Complex.cpow_neg_one]
    rw [Finset.sum_empty, sub_zero, hmass] at h
    exact h
  have hlim := (((hHm.sub hHp).add (hV2.const_mul I)).sub (hVσ.const_mul I))
  have heq := tendsto_nhds_unique (tendsto_const_nhds (x := (2*Real.pi*I)*(if χ=1 then z⁻¹ else 0)))
    (hlim.congr hrect)
  refine ⟨hIσ, ?_⟩
  rw [smoothedTwist_eq_right_integral χ hz]
  change (1/(2*Real.pi):ℝ) • (∫ t : ℝ, F (vertical 2 t)) - _ = (1/(2*Real.pi):ℝ) • ∫ t : ℝ, F (vertical σ t)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set A := ∫ t : ℝ, F (vertical 2 t)
  set B := ∫ t : ℝ, F (vertical σ t)
  set m : ℂ := if χ=1 then z⁻¹ else 0
  have e : A - B = 2*Real.pi*m := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination -heq
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp
  linear_combination e

end WindowL2

namespace WindowL2

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression
open scoped Topology Interval ENNReal

/-- the error of a twist, as a function on the right half plane -/
noncomputable def twistError {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  smoothedTwist χ z - (if χ=1 then z⁻¹ else 0)

noncomputable def rayC (η : ℝ) : ℝ :=
  2 * ldC η ^ 2 * (Real.Gamma (2*(1/2+η)) + Real.Gamma (2*(1/2+η+1)))

theorem rayC_pos {η : ℝ} (hη : 0 < η) : 0 < rayC η := by
  have h1 := Real.Gamma_pos_of_pos (show 0 < 2*(1/2+η) by linarith)
  have h2 := Real.Gamma_pos_of_pos (show 0 < 2*(1/2+η+1) by linarith)
  have h3 := ldC_pos hη
  unfold rayC; positivity

theorem log_shift {q T t : ℝ} (hq : 1 ≤ q) (hT : 1 ≤ T) (ht : 0 ≤ t) :
    Real.log (q*(2+t)) ≤ Real.log (q*(2+T)) + t/T := by
  have hT₀ : 0<T := by linarith
  have hq₀ : 0<q := by linarith
  have h :(2+t) ≤ (2+T)*Real.exp (t/T) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t/T)) (by linarith))
    field_simp
    nlinarith only [sq_nonneg T,ht]
  have h' := Real.log_le_log (by positivity : 0 < q*(2+t)) (mul_le_mul_of_nonneg_left h hq₀.le)
  rwa [← mul_assoc,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at h'

theorem twistIntegrand_scale {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {w : ℂ} (hw : w ≠ 0) (v : ℝ) (s : ℂ) :
    twistIntegrand χ ((Real.exp v : ℂ) * w) s = Complex.exp (-(s * v)) * twistIntegrand χ w s := by
  have h : ((Real.exp v : ℂ) * w) ^ (-s) = Complex.exp (-(s * v)) * w ^ (-s) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast (Real.exp_pos v).ne') hw),
      Complex.log_ofReal_mul (Real.exp_pos v) hw, Real.log_exp, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_add]
    congr 1; ring
  rw [twistIntegrand, twistIntegrand, gammaKernel, gammaKernel, h]
  ring

theorem integrand_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1/2)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) {w : ℂ} (hw : 0 < w.re) (hw1 : ‖w‖ = 1) :
    MemLp (fun t : ℝ => twistIntegrand χ w (vertical (1/2+η) t)) 2 ∧
    ∫ t : ℝ, ‖twistIntegrand χ w (vertical (1/2+η) t)‖^2 ≤
      2*Real.pi*(rayC η * (Real.log (q*(2+1/w.re))^2 + 1) * w.re^(-(2*(1/2+η)))) := by
  let σ := 1/2+η
  let c := w.re
  let T := 1/c
  let L := Real.log (q*(2+T))
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hc : 0 < c := hw
  have hc1 : c ≤ 1 := hw1 ▸ Complex.re_le_norm w
  have hT : 1 ≤ T := (one_le_div hc).mpr hc1
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q from q.pos_of_neZero)
  have hL : 0 ≤ L := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith))
  have hre (t : ℝ) : (vertical σ t).re = σ := by simp [vertical]
  have him (t : ℝ) : (vertical σ t).im = t := by simp [vertical]
  have hσn (t : ℝ) : 1/4 ≤ ‖vertical σ t - 1‖ := by
    have h := Complex.abs_re_le_norm (vertical σ t - 1)
    rw [Complex.sub_re, hre, Complex.one_re, abs_of_nonpos (by dsimp [σ]; linarith)] at h
    dsimp [σ] at h ⊢; linarith
  have e1 := gamma_energy hσ hw
  have e2 := gamma_energy_sq hσ hw hw1
  let G := fun t : ℝ => 2*ldC η^2*L^2*‖gammaKernel w (vertical σ t)‖^2 +
    2*ldC η^2*c^2*(t^2*‖gammaKernel w (vertical σ t)‖^2)
  have hGi : Integrable G := (e1.1.const_mul _).add (e2.1.const_mul _)
  have hpt (t : ℝ) : ‖twistIntegrand χ w (vertical σ t)‖^2 ≤ G t := by
    have h := logDeriv_strip χ hprim hGRH hη (s := vertical σ t) (by rw [hre]) (by rw [hre]; dsimp [σ]; linarith) (hσn t)
    rw [him] at h
    have hls := log_shift hq hT (abs_nonneg t)
    have h0 : 0 ≤ Real.log (q*(2+|t|)) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg t]))
    have hsq : Real.log (q*(2+|t|))^2 ≤ 2*L^2+2*(c^2*t^2) := by
      have h2 := pow_le_pow_left₀ h0 hls 2
      have hx : |t|/T = c*|t| := by dsimp [T]; field_simp
      rw [hx] at h2
      have h3 : (L + c*|t|)^2 ≤ 2*L^2+2*(c*|t|)^2 := by nlinarith only [sq_nonneg (L - c*|t|)]
      rw [mul_pow, sq_abs] at h3
      exact h2.trans h3
    have hn := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow] at hn
    rw [twistIntegrand, norm_mul, norm_neg, mul_pow]
    calc
      _ ≤ (ldC η^2*(2*L^2+2*(c^2*t^2)))*‖gammaKernel w (vertical σ t)‖^2 :=
        mul_le_mul_of_nonneg_right (hn.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))) (sq_nonneg _)
      _ = G t := by dsimp [G]; ring
  have hcont := integrand_continuous χ hGRH (σ := σ) (by dsimp [σ]; linarith) (by dsimp [σ]; linarith) hw
  have hI : Integrable (fun t : ℝ => ‖twistIntegrand χ w (vertical σ t)‖^2) := by
    apply hGi.mono' (hcont.norm.pow 2).aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    change ‖‖twistIntegrand χ w (vertical σ t)‖^2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt t
  refine ⟨memLp_two_of_sq hcont.aestronglyMeasurable hI, (integral_mono hI hGi hpt).trans ?_⟩
  have hGe : ∫ t, G t = 2*ldC η^2*L^2*(∫ t : ℝ, ‖gammaKernel w (vertical σ t)‖^2) +
    2*ldC η^2*c^2*(∫ t : ℝ, t^2*‖gammaKernel w (vertical σ t)‖^2) := by
    dsimp only [G]
    rw [integral_add (e1.1.const_mul _) (e2.1.const_mul _), integral_const_mul, integral_const_mul]
  rw [hGe, e1.2]
  have g1 := Real.Gamma_pos_of_pos (show 0 < 2*σ by linarith)
  have g2 := Real.Gamma_pos_of_pos (show 0 < 2*(σ+1) by linarith)
  have hl := (ldC_pos hη)
  have p1 : (2*c)^(-(2*σ)) ≤ c^(-(2*σ)) :=
    Real.rpow_le_rpow_of_nonpos hc (by linarith) (by linarith)
  have p2 : c^2*(2*c)^(-(2*(σ+1))) ≤ c^(-(2*σ)) := by
    have h : (2*c)^(-(2*(σ+1))) ≤ c^(-(2*(σ+1))) :=
      Real.rpow_le_rpow_of_nonpos hc (by linarith) (by linarith)
    apply (mul_le_mul_of_nonneg_left h (sq_nonneg c)).trans_eq
    rw [← Real.rpow_natCast c 2, ← Real.rpow_add hc]
    congr 1; push_cast; ring
  have pc : 0 ≤ c^(-(2*σ)) := Real.rpow_nonneg hc.le _
  change _ ≤ 2*Real.pi*(2 * ldC η ^ 2 * (Real.Gamma (2*σ) + Real.Gamma (2*(σ+1))) * (L^2 + 1) * c^(-(2*σ)))
  calc
    _ ≤ 2*ldC η^2*L^2*(2*Real.pi*((2*c)^(-(2*σ)) * Real.Gamma (2*σ))) +
        2*ldC η^2*c^2*(2*Real.pi*((2*c)^(-(2*(σ+1))) * Real.Gamma (2*(σ+1)))) := by
      gcongr; exact e2.2
    _ = 2*Real.pi*(2*ldC η^2*(L^2*((2*c)^(-(2*σ)) * Real.Gamma (2*σ)) +
        (c^2*(2*c)^(-(2*(σ+1)))) * Real.Gamma (2*(σ+1)))) := by ring
    _ ≤ 2*Real.pi*(2*ldC η^2*(L^2*(c^(-(2*σ)) * Real.Gamma (2*σ)) +
        c^(-(2*σ)) * Real.Gamma (2*(σ+1)))) := by gcongr
    _ ≤ 2*Real.pi*(2*ldC η^2*((L^2+1)*(c^(-(2*σ)) * Real.Gamma (2*σ)) +
        (L^2+1)*(c^(-(2*σ)) * Real.Gamma (2*(σ+1))))) := by
      have a1 : L^2*(c^(-(2*σ)) * Real.Gamma (2*σ)) ≤ (L^2+1)*(c^(-(2*σ)) * Real.Gamma (2*σ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have a2 : c^(-(2*σ)) * Real.Gamma (2*(σ+1)) ≤ (L^2+1)*(c^(-(2*σ)) * Real.Gamma (2*(σ+1))) :=
        le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg L])
      gcongr
    _ = _ := by ring

/-- mean square of the twist error along a ray -/
theorem ray_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1/2)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) {w : ℂ} (hw : 0 < w.re) (hw1 : ‖w‖ = 1) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(2*(1/2+η)-1)) * ENNReal.ofReal (‖twistError χ ((r:ℂ)*w)‖^2) ≤
      ENNReal.ofReal (rayC η * (Real.log (q*(2+1/w.re))^2 + 1) * w.re^(-(2*(1/2+η)))) := by
  let σ := 1/2+η
  let g := fun t : ℝ => twistIntegrand χ w (vertical σ t)
  obtain ⟨hm, hE⟩ := integrand_energy χ hprim hGRH hη hη' hw hw1
  have hgi : Integrable g := (smoothedTwist_line χ hprim hGRH hη hη' hw).1
  obtain ⟨p1, p2⟩ := plancherel g hgi hm
  have hwne : w ≠ 0 := by intro h; simp [h] at hw
  have hp : (0:ℝ) < 2*Real.pi := by positivity
  have hD (v : ℝ) : Real.exp (σ*v)^2 * ‖twistError χ ((Real.exp v : ℂ)*w)‖^2 =
      (2*Real.pi)⁻¹^2 * ‖FourierTransform.fourier g ((2*Real.pi)⁻¹*v)‖^2 := by
    have hz : 0 < ((Real.exp v : ℂ)*w).re := by
      rw [Complex.re_ofReal_mul]; positivity
    have h := (smoothedTwist_line χ hprim hGRH hη hη' hz).2
    have he : twistError χ ((Real.exp v : ℂ)*w) = ((2*Real.pi)⁻¹ : ℝ) • ((Real.exp (-(σ*v)) : ℂ) *
        FourierTransform.fourier g ((2*Real.pi)⁻¹*v)) := by
      rw [twistError, h, one_div, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
      congr 2
      ext t
      rw [twistIntegrand_scale χ hwne, smul_eq_mul, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      simp only [vertical, σ]
      push_cast
      field_simp
      ring
    rw [he, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (inv_pos.mpr hp), mul_pow, mul_pow]
    have hx : Real.exp (σ*v)^2 * Real.exp (-(σ*v))^2 = 1 := by
      rw [← mul_pow, ← Real.exp_add]; simp
    linear_combination (((2*Real.pi)⁻¹)^2 * ‖FourierTransform.fourier g ((2*Real.pi)⁻¹*v)‖^2) * hx
  let f := fun r : ℝ => ENNReal.ofReal (r^(2*σ-1)) * ENNReal.ofReal (‖twistError χ ((r:ℂ)*w)‖^2)
  have hder : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  have himg : Real.exp '' univ = Ioi 0 := by rw [image_univ, Real.range_exp]
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hder Real.exp_injective.injOn f
  rw [himg, setLIntegral_univ] at hcv
  change ∫⁻ r in Ioi (0:ℝ), f r ≤ _
  rw [hcv]
  let K := fun v : ℝ => (2*Real.pi)⁻¹^2 * ‖FourierTransform.fourier g ((2*Real.pi)⁻¹*v)‖^2
  have hpt (v : ℝ) : ENNReal.ofReal |Real.exp v| * f (Real.exp v) = ENNReal.ofReal (K v) := by
    dsimp only [f, K]
    rw [← hD, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (Real.exp_pos _),
      ← mul_assoc]
    congr 2
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hpt]
  have hKi0 := (memLp_two_iff_integrable_sq_norm p1.aestronglyMeasurable).mp p1
  have hKi : Integrable K := ((integrable_comp_mul_left_iff (fun x => ‖FourierTransform.fourier g x‖^2)
    (inv_pos.mpr hp).ne').mpr hKi0).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hKi (Eventually.of_forall fun v => by dsimp [K]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hval : ∫ v, K v = (2*Real.pi)⁻¹ * ∫ t, ‖g t‖^2 := by
    dsimp only [K]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => ‖FourierTransform.fourier g x‖^2), p2,
      inv_inv, abs_of_pos hp, smul_eq_mul]
    field_simp
  rw [hval]
  calc
    _ ≤ (2*Real.pi)⁻¹ * (2*Real.pi*(rayC η * (Real.log (q*(2+1/w.re))^2 + 1) * w.re^(-(2*(1/2+η))))) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by field_simp

end WindowL2

namespace WindowL2

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression GoldbachDensityCircle
open scoped Topology Interval ENNReal

theorem twistError_differentiableAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (twistError χ) z := by
  let c := min (z.re/2) 1
  have hc : 0 < c := lt_min (by linarith) one_pos
  let U := {w : ℂ | c < w.re}
  have hU : IsOpen U := continuous_re.isOpen_preimage (Ioi c) isOpen_Ioi
  have hzU : z ∈ U := (min_le_left _ _).trans_lt (by linarith : z.re/2 < z.re)
  have hX : 1 ≤ 1/c := (one_le_div hc).mpr (min_le_right _ _)
  have hs := mangoldtWeight_summable hX
  have hd : DifferentiableOn ℂ (smoothedTwist χ) U := by
    unfold smoothedTwist
    apply differentiableOn_tsum_of_summable_norm hs _ hU
    · intro n w hw
      rw [damped_norm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp]
      have h1 : ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n ≤ ArithmeticFunction.vonMangoldt n :=
        mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
      have h2 : Real.exp ((-(w*(n:ℂ))).re) ≤ Real.exp (-(n:ℝ)/(1/c)) := by
        apply Real.exp_le_exp.mpr
        have hw' : c ≤ w.re := le_of_lt hw
        simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
        have := mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (α := ℝ) n)
        have e : -(n:ℝ)/(1/c) = -(c*n) := by field_simp
        rw [e]; linarith
      exact mul_le_mul h1 h2 (Real.exp_pos _).le ArithmeticFunction.vonMangoldt_nonneg
    · intro n w _
      apply DifferentiableAt.differentiableWithinAt
      fun_prop
  have hzn : z ≠ 0 := by intro h; simp [h] at hz
  have hm : DifferentiableAt ℂ (fun z : ℂ => if χ=1 then z⁻¹ else 0) z := by
    by_cases h : χ = 1
    · simp only [h, ite_true]; exact differentiableAt_inv hzn
    · simp only [h, ite_false]; exact differentiableAt_const _
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).sub hm

theorem isOpen_rhp : IsOpen {z : ℂ | 0 < z.re} := continuous_re.isOpen_preimage (Ioi 0) isOpen_Ioi

/-- squared modulus of the twist error, set to zero off the right half plane -/
noncomputable def errSq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℝ≥0∞ :=
  if 0 < z.re then ENNReal.ofReal (‖twistError χ z‖^2) else 0

theorem errSq_measurable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Measurable (errSq χ) := by
  classical
  have hc : ContinuousOn (fun z => ENNReal.ofReal (‖twistError χ z‖^2)) {z : ℂ | 0 < z.re} := fun z hz =>
    (ENNReal.continuous_ofReal.continuousAt.comp
      ((twistError_differentiableAt χ hz).continuousAt.norm.pow 2)).continuousWithinAt
  have h := hc.measurable_piecewise (continuousOn_const (c := (0:ℝ≥0∞)) (s := {z : ℂ | 0 < z.re}ᶜ))
    isOpen_rhp.measurableSet
  exact h

/-- sub-mean value property on circles -/
theorem circle_mean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : r < z.re) :
    ENNReal.ofReal (2*Real.pi) * errSq χ z ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi, errSq χ (circleMap z r θ) := by
  let f := fun w => twistError χ w ^ 2
  have hre (w : ℂ) (hw : w ∈ Metric.closedBall z r) : 0 < w.re := by
    have h := Complex.abs_re_le_norm (w - z)
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Complex.sub_re] at h
    have := (abs_le.mp (h.trans hw)).1
    linarith
  have hd : DifferentiableOn ℂ f (Metric.closedBall z r) := fun w hw =>
    ((twistError_differentiableAt χ (hre w hw)).pow 2).differentiableWithinAt
  have hdc : DiffContOnCl ℂ f (Metric.ball z r) := by
    apply DifferentiableOn.diffContOnCl
    exact hd.mono Metric.closure_ball_subset_closedBall
  have hci := hdc.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr)
  have hint : ∫ θ in (-Real.pi)..Real.pi, f (circleMap z r θ) = (2*Real.pi : ℂ) * f z := by
    have hper : Function.Periodic (fun θ => f (circleMap z r θ)) (2*Real.pi) := fun θ => by
      simp only [(periodic_circleMap z r) θ]
    have hp := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2*Real.pi = Real.pi by ring, zero_add] at hp
    rw [hp]
    rw [circleIntegral] at hci
    have he (θ : ℝ) : deriv (circleMap z r) θ • ((circleMap z r θ - z)⁻¹ • f (circleMap z r θ)) =
        I * f (circleMap z r θ) := by
      have hne : circleMap (0:ℂ) r θ ≠ 0 := circleMap_ne_center hr.ne'
      rw [deriv_circleMap, circleMap_sub_center, smul_eq_mul, smul_eq_mul]
      field_simp
    simp only [he] at hci
    rw [intervalIntegral.integral_const_mul] at hci
    apply mul_left_cancel₀ I_ne_zero
    rw [hci, smul_eq_mul]; ring
  have hz0 : 0 < z.re := by linarith
  have hb := congrArg (fun x : ℂ => ‖x‖) hint
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hb
  have hcont : Continuous (fun θ => ‖f (circleMap z r θ)‖) := by
    have : ContinuousOn f (Metric.closedBall z r) := hd.continuousOn
    exact (this.comp_continuous (continuous_circleMap z r) (fun θ => circleMap_mem_closedBall z hr.le θ)).norm
  have hle : 2*Real.pi*‖f z‖ ≤ ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap z r θ)‖ := by
    rw [← hb]
    exact intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo] at hle
  have hi : IntegrableOn (fun θ => ‖f (circleMap z r θ)‖) (Ioo (-Real.pi) Real.pi) :=
    (hcont.integrableOn_Icc (a := -Real.pi) (b := Real.pi)).mono_set Ioo_subset_Icc_self
  have hfin := ENNReal.ofReal_le_ofReal hle
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _),
    ENNReal.ofReal_mul (by positivity)] at hfin
  have e1 : errSq χ z = ENNReal.ofReal ‖f z‖ := by
    rw [errSq, ite_eq_left hz0]; simp [f]
  have e2 (θ : ℝ) : errSq χ (circleMap z r θ) = ENNReal.ofReal ‖f (circleMap z r θ)‖ := by
    rw [errSq, ite_eq_left (hre _ (circleMap_mem_closedBall z hr.le θ))]; simp [f]
  simp only [e1, e2]
  exact hfin

/-- sub-mean value property on discs -/
theorem disc_mean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hz : ρ ≤ z.re) :
    ENNReal.ofReal (Real.pi*ρ^2) * errSq χ z ≤ ∫⁻ w in Metric.ball z ρ, errSq χ w := by
  let g := (Metric.ball z ρ).indicator (errSq χ)
  have hg : Measurable g := (errSq_measurable χ).indicator measurableSet_ball
  have h1 : ∫⁻ w in Metric.ball z ρ, errSq χ w = ∫⁻ u : ℂ, g (z + u) := by
    rw [← lintegral_indicator measurableSet_ball]
    exact (lintegral_add_left_eq_self g z).symm
  rw [h1, ← Complex.lintegral_comp_polarCoord_symm]
  have htar : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htar, Measure.volume_eq_prod, setLIntegral_prod]
  swap
  · apply Measurable.aemeasurable
    have : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      simp only [Complex.polarCoord_symm_apply]; fun_prop
    exact (ENNReal.measurable_ofReal.comp measurable_fst).smul (hg.comp (this.const_add z))
  have hlow : ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal r * (ENNReal.ofReal (2*Real.pi) * errSq χ z) ≤
      ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (x, y).1 • g (z + Complex.polarCoord.symm (x, y)) := by
    refine le_trans ?_ (lintegral_mono_set (show Ioo 0 ρ ⊆ Ioi 0 from fun x hx => hx.1))
    apply setLIntegral_mono' measurableSet_Ioo
    intro r hr
    have hc := circle_mean χ hr.1 (hr.2.trans_le hz)
    have hm : Measurable fun y : ℝ => errSq χ (circleMap z r y) :=
      (errSq_measurable χ).comp (continuous_circleMap z r).measurable
    have he (y : ℝ) : ENNReal.ofReal (r, y).1 • g (z + Complex.polarCoord.symm (r, y)) =
        ENNReal.ofReal r * errSq χ (circleMap z r y) := by
      have hp : z + Complex.polarCoord.symm (r, y) = circleMap z r y := by
        rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]; push_cast; ring
      rw [smul_eq_mul, hp]
      congr 1
      apply indicator_of_mem
      rw [Metric.mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr.1]
      exact hr.2
    simp only [he]
    rw [lintegral_const_mul _ hm]
    gcongr
  refine le_trans (le_of_eq ?_) hlow
  rw [lintegral_mul_const _ ENNReal.measurable_ofReal, ← mul_assoc]
  congr 1
  have hr : ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal r = ENNReal.ofReal (ρ^2/2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.le, integral_id]
      congr 1; ring
    · exact (continuous_id.integrableOn_Icc (a := 0) (b := ρ)).mono_set Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr using hr.1.le
  rw [hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- `∫ cos^{-2}` away from the endpoints -/
theorem cos_integral {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, (if κ ≤ Real.cos θ then ENNReal.ofReal (Real.cos θ^(-2:ℝ)) else 0) ≤
      ENNReal.ofReal (2/κ) := by
  let a := Real.arccos κ
  have ha0 : 0 ≤ a := Real.arccos_nonneg κ
  have ha1 : a < Real.pi/2 := Real.arccos_lt_pi_div_two.mpr hκ
  have hsub (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) (hc : κ ≤ Real.cos θ) : θ ∈ Icc (-a) a := by
    have h := Real.arccos_le_arccos hc
    rw [← Real.cos_abs, Real.arccos_cos (abs_nonneg θ) (abs_le.mpr ⟨hθ.1.le, hθ.2.le⟩)] at h
    exact abs_le.mp h
  have hcos (θ : ℝ) (hθ : θ ∈ Icc (-a) a) : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h1 : ∫⁻ θ in Ioo (-Real.pi) Real.pi, (if κ ≤ Real.cos θ then ENNReal.ofReal (Real.cos θ^(-2:ℝ)) else 0) ≤
      ∫⁻ θ in Icc (-a) a, ENNReal.ofReal (Real.cos θ^(-2:ℝ)) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Icc]
    apply lintegral_mono
    intro θ
    by_cases hθ : θ ∈ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem hθ]
      split_ifs with h
      · rw [indicator_of_mem (hsub θ hθ h)]
      · exact zero_le
    · rw [indicator_of_notMem hθ]; exact zero_le
  apply h1.trans
  have hco : ContinuousOn (fun θ => Real.cos θ^(-2:ℝ)) (Icc (-a) a) := fun θ hθ =>
    (Real.continuous_cos.continuousAt.rpow_const (.inl (hcos θ hθ).ne')).continuousWithinAt
  rw [← ofReal_integral_eq_lintegral_ofReal hco.integrableOn_Icc
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ using Real.rpow_nonneg (hcos θ hθ).le _)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hFT : ∫ θ in (-a)..a, Real.cos θ^(-2:ℝ) = Real.tan a - Real.tan (-a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro θ hθ
      rw [uIcc_of_le (by linarith)] at hθ
      have h := Real.hasDerivAt_tan (hcos θ hθ).ne'
      convert h using 1
      rw [Real.rpow_neg (hcos θ hθ).le, one_div]; norm_num
    · apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le (by linarith)]
  rw [hFT, Real.tan_neg, Real.tan_eq_sin_div_cos, Real.cos_arccos (by linarith) hκ1]
  have hs := Real.sin_le_one a
  have : Real.sin a/κ ≤ 1/κ := by gcongr
  calc
    _ = 2*(Real.sin a/κ) := by ring
    _ ≤ 2*(1/κ) := by linarith
    _ = _ := by ring

noncomputable def areaC (η : ℝ) : ℝ := 64 * rayC η

/-- the main area estimate -/
theorem area_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1/2)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) {X Y : ℝ} (hX : 1 ≤ X) (hXY : 1 ≤ X*Y) :
    ∫⁻ z in {z : ℂ | 1/(2*X) ≤ z.re ∧ z.re ≤ 3/(2*X) ∧ |z.im| ≤ 2*Y}, errSq χ z ≤
      ENNReal.ofReal (areaC η * (Real.log (q*(2+8*(X*Y)))^2 + 1) * X^(2*η) * Y) := by
  let R := {z : ℂ | 1/(2*X) ≤ z.re ∧ z.re ≤ 3/(2*X) ∧ |z.im| ≤ 2*Y}
  let σ := 1/2+η
  let κ := 1/(8*(X*Y))
  let L := Real.log (q*(2+8*(X*Y)))
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := (mul_pos_iff_of_pos_left hX0).mp (by linarith)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : κ ≤ 1 := by dsimp [κ]; rw [div_le_one (by positivity)]; linarith
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q from q.pos_of_neZero)
  have hL : 0 ≤ L := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith))
  have hrc := rayC_pos hη
  have hRm : MeasurableSet R := by
    exact (measurableSet_le measurable_const measurable_re).inter ((measurableSet_le measurable_re measurable_const).inter
      (measurableSet_le (measurable_im.abs) measurable_const))
  have hE := errSq_measurable χ
  let g := R.indicator (errSq χ)
  have hg : Measurable g := hE.indicator hRm
  let B := rayC η * (L^2+1) * (3/(2*X))^(2-2*σ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [← lintegral_indicator hRm, ← Complex.lintegral_comp_polarCoord_symm]
  have htar : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hpm : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • g (Complex.polarCoord.symm p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul (hg.comp hpm)
  rw [htar, Measure.volume_eq_prod, setLIntegral_prod_symm _ hmeas.aemeasurable]
  have hin (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r, θ).1 • g (Complex.polarCoord.symm (r, θ)) ≤
        ENNReal.ofReal B * (if κ ≤ Real.cos θ then ENNReal.ofReal (Real.cos θ^(-2:ℝ)) else 0) := by
    let w : ℂ := Complex.exp (θ*I)
    have hwn : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hwre : w.re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
    have hwim : w.im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
    have hps (r : ℝ) : Complex.polarCoord.symm (r, θ) = (r:ℂ)*w := by
      rw [Complex.polarCoord_symm_apply]; dsimp only [w]; rw [Complex.exp_mul_I]; push_cast; ring
    have hmem (r : ℝ) (hr : 0 < r) (h : (r:ℂ)*w ∈ R) : κ ≤ Real.cos θ ∧ r*Real.cos θ ≤ 3/(2*X) := by
      obtain ⟨h1, h2, h3⟩ := h
      rw [Complex.re_ofReal_mul, hwre] at h1 h2
      rw [Complex.im_ofReal_mul, hwim] at h3
      refine ⟨?_, h2⟩
      have hnorm : r ≤ 4*Y := by
        have hn := Complex.norm_le_abs_re_add_abs_im ((r:ℂ)*w)
        rw [norm_mul, hwn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
          Complex.re_ofReal_mul, Complex.im_ofReal_mul, hwre, hwim] at hn
        have hp : 0 ≤ r*Real.cos θ := le_trans (by positivity) h1
        rw [abs_of_nonneg hp] at hn
        have hx : 3/(2*X) ≤ 2*Y := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        linarith
      have hcp : 0 < Real.cos θ := by
        have : 0 < r*Real.cos θ := lt_of_lt_of_le (by positivity) h1
        exact (mul_pos_iff_of_pos_left hr).mp this
      have h4 : 1/(2*X) ≤ 4*Y*Real.cos θ := h1.trans (mul_le_mul_of_nonneg_right hnorm hcp.le)
      dsimp only [κ]
      rw [div_le_iff₀ (by positivity)] at h4 ⊢
      linarith
    by_cases hc : κ ≤ Real.cos θ
    · rw [ite_eq_left hc]
      have hcp : 0 < Real.cos θ := hκ.trans_le hc
      have hray := ray_energy χ hprim hGRH hη hη' (w := w) (by rw [hwre]; exact hcp) hwn
      rw [hwre] at hray
      let M := (3/(2*X)/Real.cos θ)^(2-2*σ)
      have hM : 0 ≤ M := by dsimp [M]; positivity
      have hpt : ∀ r ∈ Ioi (0:ℝ), ENNReal.ofReal (r, θ).1 • g (Complex.polarCoord.symm (r, θ)) ≤
          ENNReal.ofReal M * (ENNReal.ofReal (r^(2*σ-1)) * ENNReal.ofReal (‖twistError χ ((r:ℂ)*w)‖^2)) := by
        intro r hr
        have hr0 : 0 < r := hr
        rw [hps, smul_eq_mul]
        dsimp only [g]
        by_cases hRw : (r:ℂ)*w ∈ R
        · rw [indicator_of_mem hRw, errSq, ite_eq_left (lt_of_lt_of_le (by positivity) hRw.1), ← mul_assoc,
            ← ENNReal.ofReal_mul hM]
          gcongr
          have hle : r ≤ 3/(2*X)/Real.cos θ := (le_div_iff₀ hcp).mpr (hmem r hr0 hRw).2
          have h2 : r^(2-2*σ) ≤ M := Real.rpow_le_rpow hr0.le hle (by dsimp [σ]; linarith)
          calc
            r = r^(2-2*σ)*r^(2*σ-1) := by rw [← Real.rpow_add hr0, show 2-2*σ+(2*σ-1) = 1 by ring, Real.rpow_one]
            _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr0.le _)
        · rw [indicator_of_notMem hRw, mul_zero]; exact zero_le
      apply (setLIntegral_mono' measurableSet_Ioi hpt).trans
      have hmt : Measurable (fun r : ℝ => ENNReal.ofReal (r^(2*σ-1)) * ENNReal.ofReal (‖twistError χ ((r:ℂ)*w)‖^2)) ∨ True := .inr trivial
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply (mul_le_mul_right hray (ENNReal.ofReal M)).trans
      rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul hB]
      apply ENNReal.ofReal_le_ofReal
      have hlog : Real.log (q*(2+1/Real.cos θ)) ≤ L := by
        apply Real.log_le_log (by positivity)
        have : 1/Real.cos θ ≤ 8*(X*Y) := by
          rw [div_le_iff₀ hcp]
          dsimp only [κ] at hc
          rw [div_le_iff₀ (by positivity)] at hc
          linarith
        gcongr
      have hl0 : 0 ≤ Real.log (q*(2+1/Real.cos θ)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by have : 0 < 1/Real.cos θ := by positivity
                                                               linarith))
      have hlsq := pow_le_pow_left₀ hl0 hlog 2
      have hcombine : M * Real.cos θ^(-(2*(1/2+η))) = (3/(2*X))^(2-2*σ) * Real.cos θ^(-2:ℝ) := by
        dsimp only [M]
        rw [Real.div_rpow (by positivity) hcp.le, div_eq_mul_inv, ← Real.rpow_neg hcp.le, mul_assoc,
          ← Real.rpow_add hcp]
        congr 2; dsimp [σ]; ring
      calc
        _ = rayC η * (Real.log (q*(2+1/Real.cos θ))^2+1) * (M * Real.cos θ^(-(2*(1/2+η)))) := by ring
        _ ≤ rayC η * (L^2+1) * (M * Real.cos θ^(-(2*(1/2+η)))) := by gcongr
        _ = _ := by rw [hcombine]; dsimp only [B]; ring
    · rw [ite_eq_right hc, mul_zero]
      apply le_of_eq
      apply (setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) _).trans (by simp)
      intro r hr
      dsimp only
      rw [hps]
      have : (r:ℂ)*w ∉ R := fun h => hc (hmem r hr h).1
      dsimp only [g]
      rw [indicator_of_notMem this, smul_zero]
  apply (setLIntegral_mono' measurableSet_Ioo hin).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul_right (cos_integral hκ hκ1) (ENNReal.ofReal B)).trans
  rw [← ENNReal.ofReal_mul hB]
  apply ENNReal.ofReal_le_ofReal
  have h3 : (3/(2*X))^(2-2*σ) ≤ 2 * X^(-(2-2*σ)) := by
    rw [div_eq_mul_inv, show (3:ℝ)*(2*X)⁻¹ = (3/2)*X⁻¹ by rw [mul_inv]; ring,
      Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hX0.le, ← Real.rpow_neg hX0.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX0.le _)
    calc
      _ ≤ (3/2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [σ]; linarith)
      _ ≤ 2 := by norm_num
  have h4 : X^(-(2-2*σ)) * X = X^(2*η) := by
    rw [← Real.rpow_add_one hX0.ne']; congr 1; dsimp [σ]; ring
  calc
    B*(2/κ) = rayC η * (L^2+1) * (3/(2*X))^(2-2*σ) * (16*(X*Y)) := by
      dsimp only [B, κ]; field_simp; ring
    _ ≤ rayC η * (L^2+1) * (2 * X^(-(2-2*σ))) * (16*(X*Y)) := by gcongr
    _ = 32 * rayC η * (L^2+1) * (X^(-(2-2*σ)) * X) * Y := by ring
    _ = 32 * rayC η * (L^2+1) * X^(2*η) * Y := by rw [h4]
    _ ≤ _ := by
      unfold areaC
      have : 0 ≤ rayC η * (L^2+1) * X^(2*η) * Y := by positivity
      linarith only [this]

/-- the line mean square: `∫_{|b| ≤ ξ} |D(1/X - 2πib)|² db ≪ X^{1+2η} ξ log²` -/
theorem line_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1/2)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) {X ξ : ℝ} (hX : 1 ≤ X) (hξ : 1 ≤ X*ξ) :
    ∫⁻ b in Icc (-ξ) ξ, errSq χ (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*I) ≤
      ENNReal.ofReal (8 * areaC η * (Real.log (q*(2+64*(X*ξ)))^2 + 1) * X^(1+2*η) * ξ) := by
  have hX0 : 0 < X := by linarith
  have hξ0 : 0 < ξ := (mul_pos_iff_of_pos_left hX0).mp (by linarith)
  let Y := 2*Real.pi*ξ
  have hpi := Real.pi_gt_three
  have hY : 1 ≤ X*Y := by
    dsimp [Y]
    nlinarith [mul_pos hX0 hξ0]
  let R := {z : ℂ | 1/(2*X) ≤ z.re ∧ z.re ≤ 3/(2*X) ∧ |z.im| ≤ 2*Y}
  have hRm : MeasurableSet R := by
    exact (measurableSet_le measurable_const measurable_re).inter ((measurableSet_le measurable_re measurable_const).inter
      (measurableSet_le (measurable_im.abs) measurable_const))
  let ρ := 1/(2*X)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let p := fun b : ℝ => ((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*I
  have pre (b : ℝ) : (p b).re = X⁻¹ := by simp [p, Complex.mul_re, Complex.mul_im]
  have pim (b : ℝ) : (p b).im = -(2*Real.pi*b) := by simp [p, Complex.mul_re, Complex.mul_im]
  have hE := errSq_measurable χ
  let S := {x : ℝ × ℂ | ‖x.2 - p x.1‖ < ρ}
  have hpc : Continuous p := by dsimp [p]; fun_prop
  have hSm : MeasurableSet S := by
    apply IsOpen.measurableSet
    exact isOpen_lt ((continuous_snd.sub (hpc.comp continuous_fst)).norm) continuous_const
  let k := fun (b : ℝ) (w : ℂ) => S.indicator (fun x : ℝ × ℂ => errSq χ x.2) (b, w)
  have hk : Measurable (Function.uncurry k) := (hE.comp measurable_snd).indicator hSm
  have hdisc (b : ℝ) (hb : b ∈ Icc (-ξ) ξ) :
      ENNReal.ofReal (Real.pi*ρ^2) * errSq χ (p b) ≤ ∫⁻ w in R, k b w := by
    have h := disc_mean χ (z := p b) hρ (by rw [pre]; dsimp [ρ]; rw [inv_eq_one_div]; gcongr; linarith)
    apply h.trans
    have hsub : Metric.ball (p b) ρ ⊆ R := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h1 := (Complex.abs_re_le_norm (w - p b)).trans hw.le
      have h2 := (Complex.abs_im_le_norm (w - p b)).trans hw.le
      rw [Complex.sub_re, pre, abs_le] at h1
      rw [Complex.sub_im, pim, abs_le] at h2
      have e1 : X⁻¹ = 2*ρ := by dsimp [ρ]; field_simp
      have e3 : 3/(2*X) = 3*ρ := by dsimp [ρ]; ring
      have hρY : ρ ≤ Y := by
        dsimp only [ρ]; rw [div_le_iff₀ (by positivity)]; linarith
      have hbY : |2*Real.pi*b| ≤ Y := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr hb) (by positivity)
      rw [abs_le] at hbY
      refine ⟨?_, ?_, ?_⟩
      · change ρ ≤ w.re; linarith
      · rw [e3]; linarith
      · rw [abs_le]; constructor <;> linarith
    calc
      _ = ∫⁻ w in Metric.ball (p b) ρ, k b w := by
        apply setLIntegral_congr_fun measurableSet_ball
        intro w hw
        rw [Metric.mem_ball, dist_eq_norm] at hw
        exact (indicator_of_mem (show (b, w) ∈ S from hw) (fun x : ℝ × ℂ => errSq χ x.2)).symm
      _ ≤ _ := lintegral_mono_set hsub
  have hstep : ENNReal.ofReal (Real.pi*ρ^2) * ∫⁻ b in Icc (-ξ) ξ, errSq χ (p b) ≤
      ENNReal.ofReal (ρ/Real.pi) * ∫⁻ z in R, errSq χ z := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (setLIntegral_mono' measurableSet_Icc hdisc).trans
    rw [lintegral_lintegral_swap hk.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro w
    let J := Icc (-w.im/(2*Real.pi) - ρ/(2*Real.pi)) (-w.im/(2*Real.pi) + ρ/(2*Real.pi))
    have hJ : ∀ b, k b w ≤ J.indicator (fun _ => errSq χ w) b := by
      intro b
      by_cases hb : (b, w) ∈ S
      · have hbJ : b ∈ J := by
          have hb' : ‖w - p b‖ < ρ := hb
          have h2 := (Complex.abs_im_le_norm (w - p b)).trans hb'.le
          rw [Complex.sub_im, pim, abs_le] at h2
          have hp2 : 0 < 2*Real.pi := by positivity
          constructor
          · rw [← sub_div, div_le_iff₀ hp2]; linarith [h2.1]
          · rw [← add_div, le_div_iff₀ hp2]; linarith [h2.2]
        rw [indicator_of_mem hbJ]
        exact (indicator_of_mem hb _).le
      · exact (indicator_of_notMem hb _).le.trans zero_le
    apply (lintegral_mono hJ).trans
    apply (lintegral_mono' Measure.restrict_le_self le_rfl).trans
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, mul_comm]
    apply le_of_eq
    congr 2
    field_simp; ring
  have hA := area_energy χ hprim hGRH hη hη' hX hY
  have hfin := hstep.trans (mul_le_mul_right hA (ENNReal.ofReal (ρ/Real.pi)))
  rw [← ENNReal.ofReal_mul (by positivity)] at hfin
  have hc0 : 0 < Real.pi*ρ^2 := by positivity
  rw [mul_comm] at hfin
  have hdiv := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc0).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr hfin
  apply hdiv.trans
  rw [← ENNReal.ofReal_div_of_pos hc0]
  apply ENNReal.ofReal_le_ofReal
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q from q.pos_of_neZero)
  have hrc := rayC_pos hη
  have hAC : 0 < areaC η := by unfold areaC; positivity
  have h2X : X^(1+2*η) = X*X^(2*η) := by rw [Real.rpow_add hX0, Real.rpow_one]
  have hl0 : 0 ≤ Real.log (q*(2+8*(X*Y))) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith))
  have hlog : Real.log (q*(2+8*(X*Y))) ≤ Real.log (q*(2+64*(X*ξ))) := by
    apply Real.log_le_log (by positivity)
    have : 8*(X*Y) ≤ 64*(X*ξ) := by
      dsimp only [Y]
      nlinarith [Real.pi_lt_four, mul_pos hX0 hξ0]
    gcongr
  have hlsq := pow_le_pow_left₀ hl0 hlog 2
  have hP : 0 ≤ X^(2*η) := Real.rpow_nonneg hX0.le _
  calc
    _ = (4/Real.pi) * (areaC η * (Real.log (q*(2+8*(X*Y)))^2 + 1) * (X*X^(2*η)) * ξ) := by
      dsimp only [ρ, Y]; field_simp; ring
    _ ≤ 4 * (areaC η * (Real.log (q*(2+64*(X*ξ)))^2 + 1) * (X*X^(2*η)) * ξ) := by
      have : 4/Real.pi ≤ 4 := div_le_self (by norm_num) (by linarith)
      gcongr
    _ ≤ _ := by
      rw [h2X]
      have : 0 ≤ areaC η * (Real.log (q*(2+64*(X*ξ)))^2 + 1) * (X*X^(2*η)) * ξ := by positivity
      linarith only [this]

end WindowL2

namespace WindowL2

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression GoldbachDensityCircle ArithmeticFunction
open scoped Topology Interval ENNReal

noncomputable def zpt (X b : ℝ) : ℂ := ((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*I

theorem zpt_re (X b : ℝ) : (zpt X b).re = X⁻¹ := by simp [zpt, Complex.mul_re, Complex.mul_im]

theorem zpt_continuous (X : ℝ) : Continuous (zpt X) := by unfold zpt; fun_prop

/-- pointwise passage to characters -/
theorem additive_pointwise (q a : ℕ) [NeZero q] (hcop : a.Coprime q) {X : ℝ} (hX : 1 ≤ X) (b : ℝ) :
    ‖positiveFrequencySeries (mangoldtWeight X) ((b+arcCenter (q,a):ℝ):AddCircle (1:ℝ)) - majorProfile X q b‖^2 ≤
      (2+4*(q:ℝ)) * badMass q X ^2 +
      4 * ∑ χ : DirichletCharacter ℂ q,
        (haveI : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)).ne'⟩
         ‖twistError χ.primitiveCharacter (zpt X b)‖^2) := by
  classical
  let z := zpt X b
  let w := arcDampedWeight z
  let g := rationalAdditivePhase q a
  have hw (n : ℕ) : ‖w n‖ = ‖mangoldtWeight X n‖ := norm_arcDampedWeight X b n
  have hg (u : ZMod q) : ‖g u‖ = 1 := norm_rationalAdditivePhase q a u
  let c := charCoefficient (fun u : (ZMod q)ˣ => g (u:ZMod q))
  let m := badMass q X
  have hm : 0 ≤ m := tsum_nonneg fun n => by split_ifs <;> positivity [vonMangoldt_nonneg (n:=n)]
  let A := fun χ : DirichletCharacter ℂ q => sequenceTwist χ w - (if χ=1 then z⁻¹ else 0)
  let E := fun χ : DirichletCharacter ℂ q =>
    (haveI : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)).ne'⟩
     ‖twistError χ.primitiveCharacter z‖)
  have hE (χ : DirichletCharacter ℂ q) : 0 ≤ E χ := norm_nonneg _
  have hA (χ : DirichletCharacter ℂ q) : ‖A χ‖ ≤ m + E χ := by
    have : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)).ne'⟩
    have hc := sequenceTwist_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hX w hw
    rw [χ.changeLevel_primitiveCharacter] at hc
    have h₁ : χ = 1 ↔ χ.primitiveCharacter = 1 := by
      simpa only [χ.changeLevel_primitiveCharacter] using
        (DirichletCharacter.changeLevel_eq_one_iff (χ := χ.primitiveCharacter) χ.conductor_dvd_level)
    have hs : sequenceTwist χ.primitiveCharacter w = smoothedTwist χ.primitiveCharacter z := by
      simp only [sequenceTwist,smoothedTwist,w,arcDampedWeight,mul_assoc]
    dsimp only [A, E]
    simp only [h₁]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (sequenceTwist χ.primitiveCharacter w) _).trans (add_le_add hc ?_)
    rw [hs, twistError]
  have hexp := rational_expansion_error q g hg hX w hw
  have hmain : ∑ χ, c χ * sequenceTwist χ w - majorProfile X q b = ∑ χ, c χ * A χ := by
    have h1 : ∑ χ, c χ * A χ = ∑ χ, c χ * sequenceTwist χ w - c 1 * z⁻¹ := by
      dsimp only [A]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      simp [mul_ite]
    rw [h1]
    congr 1
    dsimp only [c, g]
    rw [rationalAdditive_principal q a hcop, majorProfile, div_eq_mul_inv _ (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*I)]
    rfl
  have hCS : ‖∑ χ, c χ * A χ‖^2 ≤ ∑ χ, ‖A χ‖^2 := by
    have h1 : ‖∑ χ, c χ * A χ‖ ≤ ∑ χ, ‖c χ‖ * ‖A χ‖ := by
      apply (norm_sum_le _ _).trans_eq
      simp_rw [norm_mul]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun χ => ‖c χ‖) (fun χ => ‖A χ‖)
    have h3 := charCoefficient_sq_sum (fun u : (ZMod q)ˣ => g (u:ZMod q)) (fun u => hg _)
    rw [h3, one_mul] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hsum : ∑ χ, ‖A χ‖^2 ≤ 2*(q:ℝ)*m^2 + 2*∑ χ, E χ^2 := by
    have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ q := by
      rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact_mod_cast Nat.totient_le q
    calc
      _ ≤ ∑ χ, (2*m^2 + 2*E χ^2) := by
        apply Finset.sum_le_sum
        intro χ _
        have h := pow_le_pow_left₀ (norm_nonneg _) (hA χ) 2
        nlinarith only [h, sq_nonneg (m - E χ)]
      _ = (Fintype.card (DirichletCharacter ℂ q) : ℝ)*(2*m^2) + 2*∑ χ, E χ^2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
      _ ≤ q*(2*m^2) + 2*∑ χ, E χ^2 := by gcongr
      _ = _ := by ring
  have hser : positiveFrequencySeries (mangoldtWeight X) ((b+arcCenter (q,a):ℝ):AddCircle (1:ℝ)) =
      ∑' n : ℕ, g n * w n := local_mangoldt_sum X b q a
  rw [hser]
  have htri : ‖(∑' n : ℕ, g (n:ZMod q) * w n) - majorProfile X q b‖ ≤ m + ‖∑ χ, c χ * A χ‖ := by
    rw [← hmain]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hexp le_rfl)
  have hfin := pow_le_pow_left₀ (norm_nonneg _) htri 2
  change _ ≤ (2+4*(q:ℝ))*m^2 + 4*∑ χ, E χ^2
  nlinarith only [hfin, hCS, hsum, sq_nonneg (m - ‖∑ χ, c χ * A χ‖)]

theorem log_power {η : ℝ} (hη : 0 < η) : ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, 1 ≤ X →
    (Real.log X + 6)^2 ≤ K * X^η := by
  refine ⟨(2/η+6)^2, by positivity, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have h := Real.log_le_rpow_div hX0.le (half_pos hη)
  have h1 : 1 ≤ X^(η/2) := Real.one_le_rpow hX (half_pos hη).le
  have h2 : Real.log X + 6 ≤ (2/η+6)*X^(η/2) := by
    have e : X^(η/2)/(η/2) = 2/η*X^(η/2) := by field_simp
    rw [e] at h; linarith
  have h3 := pow_le_pow_left₀ (by linarith [Real.log_nonneg hX]) h2 2
  apply h3.trans_eq
  rw [mul_pow, ← Real.rpow_natCast (X^(η/2)) 2, ← Real.rpow_mul hX0.le]
  congr 2; push_cast; ring

/-- Mean square of the error around a reduced fraction. -/
theorem arc_energy (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) {η : ℝ} (hη : 0<η) (hη' : η ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X ξ : ℝ) (q a : ℕ), 1 ≤ X → 0 < q → a.Coprime q → (q:ℝ) ≤ X → 1 ≤ X*ξ → ξ ≤ 1 →
      ∫⁻ b in Icc (-ξ) ξ, ENNReal.ofReal (‖positiveFrequencySeries (mangoldtWeight X)
        ((b+arcCenter (q,a):ℝ):AddCircle (1:ℝ)) - majorProfile X q b‖^2) ≤
      ENNReal.ofReal (C * X^(1+3*η) * (q*ξ)) := by
  obtain ⟨K, hK, hlogp⟩ := log_power hη
  obtain ⟨K2, hK2, hlogp2⟩ := log_power (half_pos hη)
  have hAC : 0 < areaC η := by unfold areaC; linarith [rayC_pos hη]
  refine ⟨64*K2^2 + 256*areaC η*K, by positivity, ?_⟩
  intro X ξ q a hX hq hcop hqX hξ hξ1
  have : NeZero q := ⟨hq.ne'⟩
  have hX0 : 0 < X := by linarith
  have hξ0 : 0 < ξ := (mul_pos_iff_of_pos_left hX0).mp (by linarith)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  let m := badMass q X
  let E := fun (χ : DirichletCharacter ℂ q) (b : ℝ) =>
    (haveI : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)).ne'⟩
     errSq χ.primitiveCharacter (zpt X b))
  have hEm (χ : DirichletCharacter ℂ q) : Measurable (E χ) := by
    have : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)).ne'⟩
    exact (errSq_measurable χ.primitiveCharacter).comp (zpt_continuous X).measurable
  let V := (2+4*(q:ℝ))*m^2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hpt (b : ℝ) : ENNReal.ofReal (‖positiveFrequencySeries (mangoldtWeight X)
        ((b+arcCenter (q,a):ℝ):AddCircle (1:ℝ)) - majorProfile X q b‖^2) ≤
      ENNReal.ofReal V + ENNReal.ofReal 4 * ∑ χ : DirichletCharacter ℂ q, E χ b := by
    apply (ENNReal.ofReal_le_ofReal (additive_pointwise q a hcop hX b)).trans
    rw [ENNReal.ofReal_add hV (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
      ENNReal.ofReal_mul (p := (4:ℝ)) (by norm_num), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    gcongr with χ
    have : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)).ne'⟩
    dsimp only [E]
    rw [errSq, ite_eq_left (by rw [zpt_re]; positivity)]
  apply (lintegral_mono hpt).trans
  rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ (fun χ _ => hEm χ)]
  let L := (Real.log X + 6)^2
  let W := 8 * areaC η * (8 * L) * X^(1+2*η) * ξ
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hW : 0 ≤ W := by dsimp [W, L]; positivity
  have hχ (χ : DirichletCharacter ℂ q) : ∫⁻ b in Icc (-ξ) ξ, E χ b ≤ ENNReal.ofReal W := by
    have : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)).ne'⟩
    have h := line_energy χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
      (hGRH χ.conductor χ.primitiveCharacter) hη hη' hX hξ
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    have hd : (χ.conductor : ℝ) ≤ X :=
      le_trans (by exact_mod_cast Nat.le_of_dvd hq χ.conductor_dvd_level) hqX
    have hd1 : (1:ℝ) ≤ χ.conductor := by exact_mod_cast Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hq
    have hlog : Real.log (χ.conductor*(2+64*(X*ξ))) ≤ 2*(Real.log X+6) - 1 := by
      have h1 : (χ.conductor:ℝ)*(2+64*(X*ξ)) ≤ X*(66*X) := by
        have : X*ξ ≤ X := mul_le_of_le_one_right hX0.le hξ1
        apply mul_le_mul hd (by linarith) (by positivity) hX0.le
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hX0.ne' (by positivity), Real.log_mul (by norm_num) hX0.ne'] at h2
      have h66 : Real.log 66 ≤ 11 := by
        have := Real.log_le_log (by norm_num : (0:ℝ) < 66) (show (66:ℝ) ≤ 2^7 by norm_num)
        rw [Real.log_pow] at this
        have hl2 := Real.log_two_lt_d9
        push_cast at this
        linarith
      linarith
    have hl0 : 0 ≤ Real.log (χ.conductor*(2+64*(X*ξ))) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hd1 (by linarith))
    have hsq : Real.log (χ.conductor*(2+64*(X*ξ)))^2+1 ≤ 8*L := by
      have := pow_le_pow_left₀ hl0 hlog 2
      dsimp only [L]
      nlinarith only [this, hlX]
    dsimp only [W]
    gcongr
  have hcard : (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ q := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact_mod_cast Nat.totient_le q
  have hsum : ∑ χ : DirichletCharacter ℂ q, ∫⁻ b in Icc (-ξ) ξ, E χ b ≤ ENNReal.ofReal (q*W) := by
    apply (Finset.sum_le_sum fun χ _ => hχ χ).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hW)
  apply (add_le_add le_rfl (mul_le_mul_right hsum _)).trans
  rw [← ENNReal.ofReal_mul hV, ← ENNReal.ofReal_mul (p := (4:ℝ)) (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg hV (by linarith)) (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hW))]
  apply ENNReal.ofReal_le_ofReal
  have hm0 : 0 ≤ m := tsum_nonneg fun n => by split_ifs <;> positivity [vonMangoldt_nonneg (n:=n)]
  have hmb : m ≤ 2*(K2*X^(η/2)) := by
    have h := badMass_bound q hX
    have hlq := Real.log_le_log (by linarith) hqX
    have hl2 := Real.log_two_gt_d9
    have h1 : (Real.log q/Real.log 2)*(Real.log X+1) ≤ 2*(Real.log X+6)^2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have a1 : Real.log q*(Real.log X+1) ≤ (Real.log X+6)*(Real.log X+6) := by
        apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith only [a1, hl2, sq_nonneg (Real.log X+6)]
    exact h.trans (h1.trans (mul_le_mul_of_nonneg_left (hlogp2 X hX) (by norm_num)))
  have hmsq : m^2 ≤ 4*K2^2*X^η := by
    have h := pow_le_pow_left₀ hm0 hmb 2
    apply h.trans_eq
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (X^(η/2)) 2, ← Real.rpow_mul hX0.le]
    rw [show η/2*((2:ℕ):ℝ) = η by push_cast; ring]; ring
  have hXη : X^η ≤ X^(1+3*η) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hXe : X^(1+2*η)*X^η = X^(1+3*η) := by rw [← Real.rpow_add hX0]; congr 1; ring
  have hLb : L ≤ K*X^η := hlogp X hX
  have hP : 0 ≤ X^(1+3*η) := Real.rpow_nonneg hX0.le _
  have hP2 : 0 ≤ X^(1+2*η) := Real.rpow_nonneg hX0.le _
  have t1 : V*(ξ - -ξ) ≤ 64*K2^2*X^(1+3*η)*(q*ξ) := by
    have hv : V ≤ (6*q)*(4*K2^2*X^(1+3*η)) := by
      dsimp only [V]
      apply mul_le_mul (by linarith) (hmsq.trans (mul_le_mul_of_nonneg_left hXη (by positivity))) (sq_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hv (show 0 ≤ ξ - -ξ by linarith)
    have h3 : 0 ≤ K2^2*X^(1+3*η)*(q*ξ) := by positivity
    nlinarith only [h2, h3]
  have t2 : 4*(q*W) ≤ 256*areaC η*K*X^(1+3*η)*(q*ξ) := by
    dsimp only [W]
    rw [← hXe]
    have : areaC η * X^(1+2*η) * (q*ξ) * L ≤ areaC η * X^(1+2*η) * (q*ξ) * (K*X^η) :=
      mul_le_mul_of_nonneg_left hLb (by positivity)
    nlinarith only [this]
  calc
    _ ≤ 64*K2^2*X^(1+3*η)*(q*ξ) + 256*areaC η*K*X^(1+3*η)*(q*ξ) := add_le_add t1 t2
    _ = _ := by ring

end WindowL2

namespace WindowL2

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression GoldbachDensityCircle ArithmeticFunction
open scoped Topology Interval ENNReal

theorem asym_unique {M P : ℕ} {i j : ℕ × ℕ} (hi : i ∈ majorArcIndices M) (hj : j ∈ majorArcIndices P)
    {s t w v : ℝ} (hs : |s| ≤ w) (ht : |t| ≤ v) (hsmall : (w+v)*i.1*j.1 < 1)
    (he : ((s+arcCenter i : ℝ) : AddCircle (1:ℝ)) = ((t+arcCenter j : ℝ) : AddCircle (1:ℝ))) :
    i = j ∧ s = t := by
  rcases i with ⟨q,a⟩
  rcases j with ⟨r,b⟩
  obtain ⟨hq,hQ,ha,hqa⟩ := mem_majorArcIndices.mp hi
  obtain ⟨hr,hR,hb,hrb⟩ := mem_majorArcIndices.mp hj
  dsimp only at hq hQ ha hqa hr hR hb hrb hsmall
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  let u := (a:ℝ)/q
  let y := (b:ℝ)/r
  change ((s+u:ℝ):AddCircle (1:ℝ)) = ((t+y:ℝ):AddCircle (1:ℝ)) at he
  obtain ⟨k,hk⟩ : ∃ k : ℤ, k • (1:ℝ) = (s+u) - (t+y) := by
    rw [← AddCircle.coe_eq_zero_iff,AddCircle.coe_sub,he,sub_self]
  rw [zsmul_eq_mul,mul_one] at hk
  let D : ℤ := a*r - b*q - k*q*r
  have hD : (D:ℝ) = (t-s)*q*r := by
    have heq : (u-y-(k:ℝ))=(t-s) := by linarith
    rw [← heq]
    dsimp [D,u,y]
    push_cast
    field_simp
  have hd : |t-s| ≤ w+v := by
    have h1 := abs_le.mp hs
    have h2 := abs_le.mp ht
    rw [abs_le]; constructor <;> linarith
  have hDsm : |(D:ℝ)| < 1 := by
    rw [hD, abs_mul,abs_mul,abs_of_pos hq',abs_of_pos hr']
    refine lt_of_le_of_lt ?_ hsmall
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hq'.le) hr'.le
  have hiD : |D| < (1:ℤ) := by exact_mod_cast hDsm
  have hD0 : D=0 := by rw [abs_lt] at hiD; omega
  rw [hD0,Int.cast_zero] at hD
  have hs' : t=s := by
    have hm := (mul_eq_zero.mp hD.symm).resolve_right hr'.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hq'.ne')
  have hu : 0≤u ∧ u<1 := ⟨by dsimp [u]; positivity,(div_lt_one hq').2 (by exact_mod_cast ha)⟩
  have hv : 0≤y ∧ y<1 := ⟨by dsimp [y]; positivity,(div_lt_one hr').2 (by exact_mod_cast hb)⟩
  have hk0 : k=0 := by
    have hm : (-1:ℝ)<k := by linarith
    have hp : (k:ℝ)<1 := by linarith
    have hm' : (-1:ℤ)<k := by exact_mod_cast hm
    have hp' : k<(1:ℤ) := by exact_mod_cast hp
    omega
  rw [hk0, Int.cast_zero] at hk
  have huv : (a:ℝ)/q=(b:ℝ)/r := (show u=y by linarith)
  have hrat : (a:ℚ)/q=(b:ℚ)/r := by
    apply Rat.cast_injective (α:=ℝ)
    simpa only [Rat.cast_div,Rat.cast_natCast] using huv
  obtain ⟨h₁,h₂⟩ := Rat.div_int_inj (a:=(a:ℤ)) (b:=(q:ℤ)) (c:=(b:ℤ)) (d:=(r:ℤ))
    (by exact_mod_cast hq) (by exact_mod_cast hr) (by simpa using hqa) (by simpa using hrb)
    (by simpa using hrat)
  exact ⟨Prod.ext (by exact_mod_cast h₂) (by exact_mod_cast h₁), hs'.symm⟩

theorem lint_Icc {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∫⁻ b in Icc (-ξ) ξ, ENNReal.ofReal (f b) = ENNReal.ofReal (∫ b in (-ξ)..ξ, f b) := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc (Eventually.of_forall h0)]

theorem profile_energy {X : ℝ} (hx : 0 < X) {q : ℕ} (hq : 0 < q) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∫⁻ b in Icc (-ξ) ξ, ENNReal.ofReal (‖majorProfile X q b‖^2) ≤ ENNReal.ofReal (Real.pi*X/(q.totient:ℝ)^2) := by
  rw [lint_Icc (f := fun b => ‖majorProfile X q b‖^2) ((majorProfile_continuous hx q).norm.pow 2) (fun _ => sq_nonneg _) hξ]
  exact ENNReal.ofReal_le_ofReal (majorProfile_interval_energy hx hq hξ)

theorem profile_outside {X h : ℝ} (hX : 0 < X) (hh : 0 < h) (q : ℕ) {b : ℝ} (hb : h ≤ |b|) :
    ‖majorProfile X q b‖^2 ≤ 2*‖majorProfile (1/h) q b‖^2 := by
  have hn (Y : ℝ) : ‖((Y⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*I‖^2 = (Y⁻¹)^2 + (2*Real.pi*b)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; simp [Complex.mul_re,Complex.mul_im]; ring
  have hb0 : 0 < |b| := hh.trans_le hb
  have hbsq : 0 < b^2 := by rw [← sq_abs]; positivity
  have hhb : h^2 ≤ b^2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ hh.le hb 2
  let N := ‖((moebius q : ℤ):ℂ)/(q.totient:ℂ)‖^2
  have hm (Y : ℝ) : ‖majorProfile Y q b‖^2 = N/((Y⁻¹)^2 + (2*Real.pi*b)^2) := by
    unfold majorProfile
    rw [norm_div _ (((Y⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*I), div_pow, hn]
  rw [hm, hm, one_div, inv_inv]
  have hN : 0 ≤ N := sq_nonneg _
  have hπ : 1 ≤ (2*Real.pi)^2 := by nlinarith [Real.pi_gt_three]
  have h1 : 0 < (2*Real.pi*b)^2 := by rw [mul_pow]; positivity
  have h2 : b^2 ≤ (2*Real.pi*b)^2 := by rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg b) hπ
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : h^2 + (2*Real.pi*b)^2 ≤ 2*((X⁻¹)^2 + (2*Real.pi*b)^2) := by
    nlinarith only [h2, hhb, sq_nonneg (X⁻¹)]
  nlinarith only [mul_le_mul_of_nonneg_left h3 hN]

set_option maxHeartbeats 1000000 in
/-- Local energy of the approximation error on a short interval around any point of the circle. -/
theorem local_energy (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) {η : ℝ} (hη : 0<η) (hη' : η ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X δ : ℝ) (M P : ℕ), 1 ≤ X → 0 < P → 4*P ≤ M → 4*(M:ℝ)*P ≤ X →
      1 ≤ X*δ → δ*(M:ℝ)^2 ≤ 1 → ∀ x : AddCircle (1:ℝ),
      ∫⁻ b in Icc (-δ) δ, ENNReal.ofReal (‖positiveFrequencySeries (mangoldtWeight X) (x + ((b:ℝ):AddCircle (1:ℝ))) -
        arcModel X P P (majorProfile X) (x + ((b:ℝ):AddCircle (1:ℝ)))‖^2) ≤
      ENNReal.ofReal (C * X^(1+3*η) / P) := by
  obtain ⟨A, hA, harc⟩ := arc_energy hGRH hη hη'
  obtain ⟨T, hT, htot⟩ := totient_ratio_bound hη
  refine ⟨2*A + 4*Real.pi*T^2, by positivity, ?_⟩
  intro X δ M P hX hP hPM hMX hXδ hδM x
  have hX0 : 0 < X := by linarith
  have hδ : 0 < δ := (mul_pos_iff_of_pos_left hX0).mp (by linarith)
  have hP1 : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hPM' : 4*(P:ℝ) ≤ M := by exact_mod_cast hPM
  have hM0 : 0 < M := by omega
  have hM : (4:ℝ) ≤ M := by linarith
  have hMX' : (M:ℝ) ≤ X := by nlinarith
  obtain ⟨i, hi, β0, hx, hβ0⟩ := exists_rational_arc_approximation x M hM0
  obtain ⟨hq, hqM, ha, hcop⟩ := mem_majorArcIndices.mp hi
  let q := i.1
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqM' : (q:ℝ) ≤ M := by exact_mod_cast hqM
  let ξ := 1/(((M:ℝ)+1)*q) + δ
  have hξδ : δ ≤ ξ := by dsimp [ξ]; have : 0 < 1/(((M:ℝ)+1)*q) := by positivity
                         linarith
  have hξ0 : 0 < ξ := hδ.trans_le hξδ
  have hδM2 : δ*M ≤ 1/M := by
    rw [le_div_iff₀ (by linarith)]; nlinarith only [hδM]
  have hqξ : q*ξ ≤ 2/M := by
    have e : q*ξ = 1/((M:ℝ)+1) + q*δ := by dsimp only [ξ]; field_simp
    have h1 : 1/((M:ℝ)+1) ≤ 1/M := by apply one_div_le_one_div_of_le <;> linarith
    have h2 : q*δ ≤ δ*M := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hqM' hδ.le
    rw [e]
    calc
      _ ≤ 1/(M:ℝ) + 1/M := by linarith
      _ = _ := by ring
  have hξ1 : ξ ≤ 1 := by
    have h1 : ξ ≤ q*ξ := le_mul_of_one_le_left hξ0.le hq1
    have h2 : 2/(M:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hXξ : 1 ≤ X*ξ := hXδ.trans (mul_le_mul_of_nonneg_left hξδ hX0.le)
  let F := positiveFrequencySeries (mangoldtWeight X)
  let V := arcModel X P P (majorProfile X)
  let h := fun β : ℝ => ENNReal.ofReal (‖F ((β+arcCenter i:ℝ):AddCircle (1:ℝ)) - V ((β+arcCenter i:ℝ):AddCircle (1:ℝ))‖^2)
  have hshift : ∫⁻ b in Icc (-δ) δ, ENNReal.ofReal (‖F (x + ((b:ℝ):AddCircle (1:ℝ))) - V (x + ((b:ℝ):AddCircle (1:ℝ)))‖^2) ≤
      ∫⁻ β in Icc (-ξ) ξ, h β := by
    have hb (b : ℝ) : ENNReal.ofReal (‖F (x + ((b:ℝ):AddCircle (1:ℝ))) - V (x + ((b:ℝ):AddCircle (1:ℝ)))‖^2) = h (β0 + b) := by
      have e : x + ((b:ℝ):AddCircle (1:ℝ)) = ((β0 + b + arcCenter i:ℝ):AddCircle (1:ℝ)) := by
        rw [hx, ← AddCircle.coe_add]; congr 1; ring
      dsimp only [h]
      rw [e]
    simp only [hb]
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_add_left_eq_self ((Icc (-ξ) ξ).indicator h) β0]
    apply lintegral_mono
    intro b
    by_cases hbm : b ∈ Icc (-δ) δ
    · rw [indicator_of_mem hbm]
      change h (β0 + b) ≤ (Icc (-ξ) ξ).indicator h (β0 + b)
      rw [indicator_of_mem]
      have := abs_le.mp hβ0
      dsimp only [ξ, q]
      constructor <;> linarith [hbm.1, hbm.2, this.1, this.2]
    · rw [indicator_of_notMem hbm]; exact zero_le
  apply hshift.trans
  let w := (P:ℝ)/(q*X)
  have hw0 : 0 < w := by dsimp [w]; positivity
  let mi := fun β : ℝ => if q ≤ P ∧ |β| ≤ w then (0:ℂ) else majorProfile X q β
  have hVv (β : ℝ) (hβ : β ∈ Icc (-ξ) ξ) : V ((β+arcCenter i:ℝ):AddCircle (1:ℝ)) = majorProfile X q β - mi β := by
    have hβ' : |β| ≤ ξ := abs_le.mpr hβ
    have h2PP : 2*(P:ℝ)*P < X := by nlinarith
    by_cases hmaj : q ≤ P ∧ |β| ≤ w
    · have hiP : i ∈ majorArcIndices P := mem_majorArcIndices.mpr ⟨hq, hmaj.1, ha, hcop⟩
      have hwl : arcWidth X P i.1 < 1/2 := arcWidth_lt_half hX0 (Nat.cast_nonneg P) h2PP hq hmaj.1
      have hco : arcCoordinate i ((β+arcCenter i:ℝ):AddCircle (1:ℝ)) = β :=
        arcCoordinate_of_lift (lt_of_le_of_lt hmaj.2 hwl) rfl
      have hm := arcModel_eq_of_mem (majorProfile X) hX0 (Nat.cast_nonneg P) h2PP
        ((β+arcCenter i:ℝ):AddCircle (1:ℝ)) hiP (by rw [hco]; exact hmaj.2)
      dsimp only [V, mi]
      rw [hm, hco, ite_eq_left hmaj, sub_zero]
    · dsimp only [V, mi]
      rw [ite_eq_right hmaj, sub_self]
      apply arcModel_eq_zero_of_not_mem
      intro j hj
      by_contra hcon
      rw [not_lt] at hcon
      obtain ⟨hr, hrP, _, _⟩ := mem_majorArcIndices.mp hj
      have hr0 : (0:ℝ) < j.1 := by exact_mod_cast hr
      have hrP' : (j.1:ℝ) ≤ P := by exact_mod_cast hrP
      have hsm : (ξ + arcWidth X P j.1)*i.1*j.1 < 1 := by
        have e : (ξ + arcWidth X P j.1)*i.1*j.1 = (q*ξ)*j.1 + P*q/X := by
          unfold arcWidth; dsimp only [q]; field_simp
        rw [e]
        have h1 : (q*ξ)*j.1 ≤ 1/2 := by
          calc
            _ ≤ (2/(M:ℝ))*P := mul_le_mul hqξ hrP' hr0.le (by positivity)
            _ ≤ 1/2 := by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
        have h2 : P*q/X ≤ 1/4 := by
          rw [div_le_iff₀ hX0]
          have := mul_le_mul_of_nonneg_left hqM' (Nat.cast_nonneg (α := ℝ) P)
          linarith
        linarith
      obtain ⟨hij, hst⟩ := asym_unique hi hj hβ' hcon hsm (lift_arcCoordinate j _).symm
      apply hmaj
      subst hij
      rw [← hst] at hcon
      exact ⟨hrP, hcon⟩
  have hpt : ∀ β ∈ Icc (-ξ) ξ, h β ≤ ENNReal.ofReal 2 * ENNReal.ofReal (‖F ((β+arcCenter (q,i.2):ℝ):AddCircle (1:ℝ)) -
      majorProfile X q β‖^2) + ENNReal.ofReal 2 * ENNReal.ofReal (‖mi β‖^2) := by
    intro β hβ
    rw [← ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num), ← ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hVv β hβ]
    change ‖F ((β+arcCenter i:ℝ):AddCircle (1:ℝ)) - (majorProfile X q β - mi β)‖^2 ≤
      2*‖F ((β+arcCenter i:ℝ):AddCircle (1:ℝ)) - majorProfile X q β‖^2 + 2*‖mi β‖^2
    have e : F ((β+arcCenter i:ℝ):AddCircle (1:ℝ)) - (majorProfile X q β - mi β) =
      (F ((β+arcCenter i:ℝ):AddCircle (1:ℝ)) - majorProfile X q β) + mi β := by ring
    rw [e]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F ((β+arcCenter i:ℝ):AddCircle (1:ℝ)) - majorProfile X q β) (mi β)) 2
    nlinarith only [h, sq_nonneg (‖F ((β+arcCenter i:ℝ):AddCircle (1:ℝ)) - majorProfile X q β‖ - ‖mi β‖)]
  apply (setLIntegral_mono' measurableSet_Icc hpt).trans
  have hmim : Measurable (fun β => ENNReal.ofReal (‖mi β‖^2)) := by
    have : Measurable mi := by
      apply Measurable.ite
      · by_cases hqP : q ≤ P
        · simp only [hqP, true_and]; exact measurableSet_le measurable_id.abs measurable_const
        · simp [hqP]
      · exact measurable_const
      · exact (majorProfile_continuous hX0 q).measurable
    exact ENNReal.measurable_ofReal.comp (this.norm.pow_const 2)
  rw [lintegral_add_right _ (hmim.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 := harc X ξ q i.2 hX hq hcop (hqM'.trans hMX') hXξ hξ1
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hrat : ((q:ℝ)/q.totient)^2 ≤ T^2*X^(2*η) := by
    have h := (htot q hq).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (hqM'.trans hMX') hη.le) hT.le)
    have h' := pow_le_pow_left₀ (by positivity) h 2
    apply h'.trans_eq
    rw [mul_pow, ← Real.rpow_natCast (X^η) 2, ← Real.rpow_mul hX0.le]
    congr 2; push_cast; ring
  have h2 : ∫⁻ β in Icc (-ξ) ξ, ENNReal.ofReal (‖mi β‖^2) ≤ ENNReal.ofReal (2*Real.pi*T^2*X^(1+2*η)/P) := by
    have hkey : 2*Real.pi*(((q:ℝ)/q.totient)^2*(X/P)) ≤ 2*Real.pi*T^2*X^(1+2*η)/P := by
      rw [Real.rpow_add hX0, Real.rpow_one]
      calc
        _ ≤ 2*Real.pi*((T^2*X^(2*η))*(X/P)) := by gcongr
        _ = _ := by ring
    by_cases hqP : q ≤ P
    · have hb : ∀ β ∈ Icc (-ξ) ξ, ENNReal.ofReal (‖mi β‖^2) ≤ ENNReal.ofReal 2 * ENNReal.ofReal (‖majorProfile (1/w) q β‖^2) := by
        intro β _
        rw [← ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [mi]
        split_ifs with hc
        · rw [norm_zero, zero_pow two_ne_zero]; positivity
        · exact profile_outside hX0 hw0 q (by
            by_contra hlt
            exact hc ⟨hqP, (not_le.mp hlt).le⟩)
      apply (setLIntegral_mono' measurableSet_Icc hb).trans
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply (mul_le_mul_right (profile_energy (one_div_pos.mpr hw0) hq hξ0.le) _).trans
      rw [← ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      refine le_trans ?_ hkey
      have e : 2*(Real.pi*(1/w)/(q.totient:ℝ)^2) = 2*Real.pi*(((q:ℝ)/q.totient)^2*(X/P))/q := by
        dsimp only [w]; field_simp
      rw [e]
      exact div_le_self (by positivity) hq1
    · have hb : ∀ β ∈ Icc (-ξ) ξ, ENNReal.ofReal (‖mi β‖^2) ≤ ENNReal.ofReal (‖majorProfile X q β‖^2) := by
        intro β _
        apply ENNReal.ofReal_le_ofReal
        dsimp only [mi]
        rw [ite_eq_right (by tauto)]
      apply (setLIntegral_mono' measurableSet_Icc hb).trans
      apply (profile_energy hX0 hq hξ0.le).trans
      apply ENNReal.ofReal_le_ofReal
      refine le_trans ?_ hkey
      have hPq : (P:ℝ) ≤ q := by exact_mod_cast (not_le.mp hqP).le
      have e : Real.pi*X/(q.totient:ℝ)^2 = (Real.pi*X/(q.totient:ℝ)^2/P)*P := by field_simp
      have e2 : 2*Real.pi*(((q:ℝ)/q.totient)^2*(X/P)) = (Real.pi*X/(q.totient:ℝ)^2/P)*(2*(q:ℝ)^2) := by field_simp
      rw [e, e2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hPq, hq1]
  apply (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)).trans
  rw [← ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num), ← ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hXe : X^(1+2*η) ≤ X^(1+3*η) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hqξP : q*ξ ≤ 1/P := hqξ.trans (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith)
  have hp : 0 ≤ X^(1+3*η) := Real.rpow_nonneg hX0.le _
  calc
    _ ≤ 2*(A*X^(1+3*η)*(1/P)) + 2*(2*Real.pi*T^2*X^(1+3*η)/P) := by gcongr
    _ = _ := by ring

end WindowL2

namespace WindowL2

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityCircle AddCircle
open scoped Topology Interval ENNReal ComplexConjugate

private instance wfact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem sobolev {f f' : ℝ → ℂ} (hd : ∀ u, HasDerivAt f (f' u) u) (hc : Continuous f') {δ : ℝ} (hδ : 0 < δ) :
    ‖f 0‖^2 ≤ ∫ u in (-δ)..δ, ((1/(2*δ))*‖f u‖^2 + 2*(‖f u‖*‖f' u‖)) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  let J := ∫ u in (-δ)..δ, 2*(‖f u‖*‖f' u‖)
  have hcJ : Continuous (fun u => 2*(‖f u‖*‖f' u‖)) := by fun_prop
  have hpt : ∀ u ∈ Icc (-δ) δ, ‖f 0‖^2 - J ≤ ‖f u‖^2 := by
    intro u hu
    have hder (x : ℝ) : HasDerivAt (fun x => ‖f x‖^2) (2*inner ℝ (f x) (f' x)) x := (hd x).norm_sq
    have hci : Continuous (fun x => 2*inner ℝ (f x) (f' x)) := continuous_const.mul (hf.inner hc)
    have hFT := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := 0) (fun x _ => hder x)
      (hci.intervalIntegrable ..)
    have hb : |∫ x in u..0, 2*inner ℝ (f x) (f' x)| ≤ ∫ x in Ι u 0, 2*(‖f x‖*‖f' x‖) := by
      apply (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun x => 2*inner ℝ (f x) (f' x)) (a := u) (b := 0)).trans
      have hi1 : IntegrableOn (fun x => ‖2*inner ℝ (f x) (f' x)‖) (Ι u 0) := hci.norm.integrableOn_uIoc
      have hi2 : IntegrableOn (fun x => 2*(‖f x‖*‖f' x‖)) (Ι u 0) := hcJ.integrableOn_uIoc
      apply setIntegral_mono hi1 hi2
      intro x
      change ‖2*inner ℝ (f x) (f' x)‖ ≤ 2*(‖f x‖*‖f' x‖)
      rw [norm_mul, Real.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
    have hJ : (∫ x in Ι u 0, 2*(‖f x‖*‖f' x‖)) ≤ J := by
      dsimp only [J]
      rw [intervalIntegral.integral_of_le (by linarith)]
      apply setIntegral_mono_set hcJ.integrableOn_Ioc (Eventually.of_forall fun x => by dsimp only [Pi.zero_apply]; positivity)
      exact Filter.Eventually.of_forall (Ioc_subset_Ioc (le_min hu.1 (neg_nonpos.mpr hδ.le)) (max_le hu.2 hδ.le))
    have h := hb.trans hJ
    rw [hFT] at h
    linarith [(abs_le.mp h).2]
  have hcf : Continuous (fun u => ‖f u‖^2) := by fun_prop
  have hint := intervalIntegral.integral_mono_on (a := -δ) (b := δ) (by linarith)
    (continuous_const.intervalIntegrable ..) (hcf.intervalIntegrable (μ := volume) ..) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have i1 : IntervalIntegrable (fun u => (1/(2*δ))*‖f u‖^2) volume (-δ) δ := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_add i1 (hcJ.intervalIntegrable ..),
    intervalIntegral.integral_const_mul]
  change _ ≤ _ + J
  have h2 : ‖f 0‖^2 - J ≤ (1/(2*δ))*∫ u in (-δ)..δ, ‖f u‖^2 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- finite exponential sum -/
noncomputable def trig (N : ℕ) (c : ℕ → ℂ) (x : AddCircle (1:ℝ)) : ℂ :=
  ∑ k ∈ Finset.range N, c k * fourier (k:ℤ) x

theorem trig_continuous (N : ℕ) (c : ℕ → ℂ) : Continuous (trig N c) := by
  unfold trig
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (fourier (k:ℤ)).continuous

theorem trig_energy (N : ℕ) (c : ℕ → ℂ) :
    ∫ x, ‖trig N c x‖^2 ∂haarAddCircle = ∑ k ∈ Finset.range N, ‖c k‖^2 := by
  let w := fun k : ℕ => if k < N then c k else 0
  have hs : Summable (fun n => ‖w n‖) := by
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro k hk
    simp [w, Finset.mem_range.not.mp hk]
  have h := series_energy hs
  have e1 (x : AddCircle (1:ℝ)) : positiveFrequencySeries w x = trig N c x := by
    unfold positiveFrequencySeries trig
    rw [tsum_eq_sum (s := Finset.range N)]
    · apply Finset.sum_congr rfl
      intro k hk
      simp [w, Finset.mem_range.mp hk]
    · intro k hk
      simp [w, Finset.mem_range.not.mp hk]
  simp only [e1] at h
  rw [h, tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro k hk
    simp [w, Finset.mem_range.mp hk]
  · intro k hk
    simp [w, Finset.mem_range.not.mp hk]

theorem trig_deriv (N : ℕ) (c : ℕ → ℂ) (x : AddCircle (1:ℝ)) (u : ℝ) :
    HasDerivAt (fun u : ℝ => trig N c (x + (((-u : ℝ)) : AddCircle (1:ℝ))))
      (-(I * trig N (fun k => 2*Real.pi*k*c k) (x + (((-u : ℝ)) : AddCircle (1:ℝ))))) u := by
  have hk (k : ℕ) : HasDerivAt (fun u : ℝ => c k * fourier (k:ℤ) (x + (((-u : ℝ)) : AddCircle (1:ℝ))))
      (-(I * ((2*Real.pi*k*c k) * fourier (k:ℤ) (x + (((-u : ℝ)) : AddCircle (1:ℝ)))))) u := by
    have he (u : ℝ) : fourier (k:ℤ) (x + (((-u : ℝ)) : AddCircle (1:ℝ))) =
        fourier (k:ℤ) x * Complex.exp (((-(2*Real.pi*k*u) : ℝ) : ℂ) * I) := by
      rw [fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul, ← fourier_apply, ← fourier_apply, fourier_coe_apply]
      congr 2; push_cast; ring
    simp only [he]
    have h1 : HasDerivAt (fun u : ℝ => (((-(2*Real.pi*k*u) : ℝ) : ℂ) * I)) (((-(2*Real.pi*k) : ℝ) : ℂ) * I) u := by
      have : HasDerivAt (fun u : ℝ => -(2*Real.pi*k*u)) (-(2*Real.pi*k)) u := by
        simpa using ((hasDerivAt_id' u).const_mul (2*Real.pi*k)).fun_neg
      exact this.ofReal_comp.mul_const I
    have h2 := (h1.cexp.const_mul (fourier (k:ℤ) x)).const_mul (c k)
    convert h2 using 1
    push_cast; ring
  have h := HasDerivAt.fun_sum (u := Finset.range N) fun k _ => hk k
  unfold trig
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact h

/-- Local large sieve: a weight whose local masses are bounded is controlled against short trigonometric sums. -/
theorem window_sieve (R : AddCircle (1:ℝ) → ℝ≥0∞) (hR : Measurable R) {N : ℕ} (hN : 0 < N) {B : ℝ} (hB : 0 ≤ B)
    (hloc : ∀ x, ∫⁻ b in Icc (-(1/(N:ℝ))) (1/N), R (x + ((b:ℝ):AddCircle (1:ℝ))) ≤ ENNReal.ofReal B) (c : ℕ → ℂ) :
    ∫⁻ x, R x * ENNReal.ofReal (‖trig N c x‖^2) ∂haarAddCircle ≤
      ENNReal.ofReal (14*N*(∑ k ∈ Finset.range N, ‖c k‖^2)*B) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  let δ := 1/(N:ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let c1 := fun k : ℕ => 2*(Real.pi:ℂ)*k*c k
  let S := trig N c
  let S1 := trig N c1
  have hS : Continuous S := trig_continuous N c
  have hS1 : Continuous S1 := trig_continuous N c1
  let k := fun x => (1/(2*δ))*‖S x‖^2 + 2*(‖S x‖*‖S1 x‖)
  have hk : Continuous k := by dsimp [k]; fun_prop
  have hk0 (x) : 0 ≤ k x := by dsimp [k]; positivity
  have hsob (x : AddCircle (1:ℝ)) : ENNReal.ofReal (‖S x‖^2) ≤
      ∫⁻ u in Icc (-δ) δ, ENNReal.ofReal (k (x + ((-u:ℝ):AddCircle (1:ℝ)))) := by
    have hcoe : Continuous (fun u : ℝ => x + ((-u:ℝ):AddCircle (1:ℝ))) :=
      continuous_const.add ((AddCircle.continuous_mk' 1).comp continuous_neg)
    have h := sobolev (trig_deriv N c x) ((continuous_const.mul (hS1.comp hcoe)).neg) hδ
    simp only [neg_zero, AddCircle.coe_zero, add_zero, norm_neg, norm_mul, Complex.norm_I, one_mul] at h
    rw [lint_Icc (f := fun u => k (x + ((-u:ℝ):AddCircle (1:ℝ)))) (hk.comp hcoe) (fun _ => hk0 _) hδ.le]
    exact ENNReal.ofReal_le_ofReal h
  have hkm : Measurable (fun x => ENNReal.ofReal (k x)) := ENNReal.measurable_ofReal.comp hk.measurable
  have hcm : Measurable (fun u : ℝ => ((u:ℝ):AddCircle (1:ℝ))) := (AddCircle.continuous_mk' 1).measurable
  have hjoint : Measurable (Function.uncurry fun (x : AddCircle (1:ℝ)) (u : ℝ) =>
      R x * ENNReal.ofReal (k (x + ((-u:ℝ):AddCircle (1:ℝ))))) := by
    apply (hR.comp measurable_fst).mul
    exact hkm.comp (measurable_fst.add (hcm.comp measurable_snd.neg))
  have hjoint2 : Measurable (Function.uncurry fun (u : ℝ) (x : AddCircle (1:ℝ)) =>
      R (x + ((u:ℝ):AddCircle (1:ℝ))) * ENNReal.ofReal (k x)) := by
    exact (hR.comp (measurable_snd.add (hcm.comp measurable_fst))).mul (hkm.comp measurable_snd)
  have hkint : ∫⁻ x, ENNReal.ofReal (k x) ∂haarAddCircle ≤ ENNReal.ofReal (14*N*(∑ j ∈ Finset.range N, ‖c j‖^2)) := by
    have hi (f : AddCircle (1:ℝ) → ℝ) (hf : Continuous f) : Integrable f haarAddCircle :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hi k hk) (Eventually.of_forall hk0)]
    apply ENNReal.ofReal_le_ofReal
    let A := ∑ j ∈ Finset.range N, ‖c j‖^2
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e0 := trig_energy N c
    have e1 := trig_energy N c1
    have hD : 0 < 2*Real.pi*N := by positivity
    have h1 : ∑ j ∈ Finset.range N, ‖c1 j‖^2 ≤ (2*Real.pi*N)^2*A := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      dsimp only [c1]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have : (j:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hj).le
      gcongr
    have hle (x) : k x ≤ (1/(2*δ) + 2*Real.pi*N)*‖S x‖^2 + (1/(2*Real.pi*N))*‖S1 x‖^2 := by
      dsimp only [k]
      have : 2*(‖S x‖*‖S1 x‖) ≤ 2*Real.pi*N*‖S x‖^2 + (1/(2*Real.pi*N))*‖S1 x‖^2 := by
        rw [one_div, ← div_eq_inv_mul, ← sub_le_iff_le_add', le_div_iff₀ hD]
        nlinarith only [sq_nonneg (2*Real.pi*N*‖S x‖ - ‖S1 x‖)]
      linarith
    have hm := integral_mono (hi k hk) (((hi _ (hS.norm.pow 2)).const_mul (1/(2*δ) + 2*Real.pi*N)).add
      ((hi _ (hS1.norm.pow 2)).const_mul (1/(2*Real.pi*N)))) hle
    apply hm.trans
    have hsplit : ∫ x, ((1/(2*δ) + 2*Real.pi*N)*‖S x‖^2 + (1/(2*Real.pi*N))*‖S1 x‖^2) ∂haarAddCircle =
        (1/(2*δ) + 2*Real.pi*N)*A + (1/(2*Real.pi*N))*∑ j ∈ Finset.range N, ‖c1 j‖^2 := by
      have j1 : Integrable (fun x => (1/(2*δ) + 2*Real.pi*N)*‖S x‖^2) haarAddCircle := hi _ (by fun_prop)
      have j2 : Integrable (fun x => (1/(2*Real.pi*N))*‖S1 x‖^2) haarAddCircle := hi _ (by fun_prop)
      rw [integral_add j1 j2]
      have a1 : ∫ x, (1/(2*δ) + 2*Real.pi*N)*‖S x‖^2 ∂haarAddCircle = (1/(2*δ) + 2*Real.pi*N)*A := by
        rw [integral_const_mul, e0]
      have a2 : ∫ x, (1/(2*Real.pi*N))*‖S1 x‖^2 ∂haarAddCircle = (1/(2*Real.pi*N))*∑ j ∈ Finset.range N, ‖c1 j‖^2 := by
        rw [integral_const_mul, e1]
      exact congrArg₂ (· + ·) a1 a2
    refine (le_of_eq hsplit).trans ?_
    have h2 : (1/(2*Real.pi*N))*∑ j ∈ Finset.range N, ‖c1 j‖^2 ≤ 2*Real.pi*N*A := by
      calc
        _ ≤ (1/(2*Real.pi*N))*((2*Real.pi*N)^2*A) := by gcongr
        _ = _ := by field_simp
    have hδN : 1/(2*δ) = N/2 := by dsimp [δ]; field_simp
    rw [hδN]
    have hNA : 0 ≤ N*A := by positivity
    change _ ≤ 14*N*A
    nlinarith [Real.pi_lt_d2, mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hNA]
  calc
    _ ≤ ∫⁻ x, (∫⁻ u in Icc (-δ) δ, R x * ENNReal.ofReal (k (x + ((-u:ℝ):AddCircle (1:ℝ))))) ∂haarAddCircle := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [lintegral_const_mul]
      · exact mul_le_mul_right (hsob x) _
      · exact hkm.comp (measurable_const.add (hcm.comp measurable_neg))
    _ = ∫⁻ u in Icc (-δ) δ, (∫⁻ x, R x * ENNReal.ofReal (k (x + ((-u:ℝ):AddCircle (1:ℝ)))) ∂haarAddCircle) :=
      lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ u in Icc (-δ) δ, (∫⁻ x, R (x + ((u:ℝ):AddCircle (1:ℝ))) * ENNReal.ofReal (k x) ∂haarAddCircle) := by
      congr 1
      ext u
      rw [← lintegral_add_right_eq_self (fun x => R x * ENNReal.ofReal (k (x + ((-u:ℝ):AddCircle (1:ℝ))))) ((u:ℝ):AddCircle (1:ℝ))]
      congr 1
      ext x
      congr 3
      rw [AddCircle.coe_neg]; abel
    _ = ∫⁻ x, (∫⁻ u in Icc (-δ) δ, R (x + ((u:ℝ):AddCircle (1:ℝ))) * ENNReal.ofReal (k x)) ∂haarAddCircle :=
      lintegral_lintegral_swap hjoint2.aemeasurable
    _ ≤ ∫⁻ x, ENNReal.ofReal B * ENNReal.ofReal (k x) ∂haarAddCircle := by
      apply lintegral_mono
      intro x
      dsimp only
      have hRx : Measurable (fun u : ℝ => R (x + ((u:ℝ):AddCircle (1:ℝ)))) := hR.comp (measurable_const.add hcm)
      rw [lintegral_mul_const _ hRx]
      exact mul_le_mul_left (hloc x) _
    _ = ENNReal.ofReal B * ∫⁻ x, ENNReal.ofReal (k x) ∂haarAddCircle := lintegral_const_mul _ hkm
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (14*N*(∑ j ∈ Finset.range N, ‖c j‖^2)) := mul_le_mul_right hkint _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hB]; congr 1; ring

/-- Mean square of the coefficients of `F² - V²` over a short window of frequencies. -/
theorem window_coeff (F V : AddCircle (1:ℝ) → ℂ) (hF : MemLp F 2 haarAddCircle) (hV : MemLp V 2 haarAddCircle)
    (hFm : Measurable F) (hVm : Measurable V) {N : ℕ} (hN : 0 < N) (X₀ : ℕ) {B E : ℝ} (hB : 0 < B)
    (hloc : ∀ x, ∫⁻ b in Icc (-(1/(N:ℝ))) (1/N), ENNReal.ofReal (‖F (x + ((b:ℝ):AddCircle (1:ℝ))) -
      V (x + ((b:ℝ):AddCircle (1:ℝ)))‖^2) ≤ ENNReal.ofReal B)
    (hE : ∫ x, ‖F x + V x‖^2 ∂haarAddCircle ≤ E) :
    ∑ k ∈ Finset.range N, ‖fourierCoeff (fun t => (F t)^2) ((X₀+k:ℕ):ℤ) - fourierCoeff (fun t => (V t)^2) ((X₀+k:ℕ):ℤ)‖^2 ≤
      14*N*B*E := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  let g := fun t => (F t)^2 - (V t)^2
  let d := fun k : ℕ => fourierCoeff (fun t => (F t)^2) ((X₀+k:ℕ):ℤ) - fourierCoeff (fun t => (V t)^2) ((X₀+k:ℕ):ℤ)
  let A := ∑ k ∈ Finset.range N, ‖d k‖^2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hint (W : AddCircle (1:ℝ) → ℂ) (hW : MemLp W 2 haarAddCircle) : Integrable (fun t => W t ^ 2) haarAddCircle := by
    simpa only [pow_two,Pi.mul_apply] using (memLp_one_iff_integrable.mp (hW.fun_mul hW : MemLp (fun t => W t * W t) 1 haarAddCircle))
  have hg : Integrable g haarAddCircle := (hint F hF).sub (hint V hV)
  have hd (k : ℕ) : fourierCoeff g ((X₀+k:ℕ):ℤ) = d k := by
    simp only [fourierCoeff, g, d, smul_sub]
    exact integral_sub ((hint F hF).fourier_smul _) ((hint V hV).fourier_smul _)
  let S := trig N d
  have hS : Continuous S := trig_continuous N d
  have hsub : MemLp (fun t => F t - V t) 2 haarAddCircle := hF.sub hV
  have hsum : MemLp (fun t => F t + V t) 2 haarAddCircle := hF.add hV
  -- duality
  have hdual : ∫ x, g x * (fourier (-(X₀:ℤ)) x * conj (S x)) ∂haarAddCircle = (A : ℂ) := by
    have e1 (x : AddCircle (1:ℝ)) : g x * (fourier (-(X₀:ℤ)) x * conj (S x)) =
        ∑ k ∈ Finset.range N, conj (d k) * (fourier (-((X₀+k:ℕ):ℤ)) x • g x) := by
      dsimp only [S, trig]
      rw [map_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul, ← fourier_neg, show (-((X₀+k:ℕ):ℤ)) = -(X₀:ℤ) + -(k:ℤ) by push_cast; ring, fourier_add, smul_eq_mul]
      ring
    simp only [e1]
    rw [integral_finsetSum _ (fun k _ => (hg.fourier_smul _).const_mul _)]
    have e2 (k : ℕ) : ∫ x, conj (d k) * (fourier (-((X₀+k:ℕ):ℤ)) x • g x) ∂haarAddCircle = ((‖d k‖^2 : ℝ) : ℂ) := by
      rw [integral_const_mul]
      change conj (d k) * fourierCoeff g ((X₀+k:ℕ):ℤ) = _
      rw [hd, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [e2]
    dsimp only [A]
    push_cast; rfl
  let K := 14*(N:ℝ)*B
  have hK : 0 < K := by dsimp [K]; positivity
  let R := fun x => ENNReal.ofReal (‖F x - V x‖^2)
  have hRm : Measurable R := ENNReal.measurable_ofReal.comp ((hFm.sub hVm).norm.pow_const 2)
  have hsieve := window_sieve R hRm hN hB.le hloc d
  obtain ⟨Cs, hCs⟩ : ∃ C, ∀ x, ‖S x‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hS.continuousOn
    exact ⟨C, fun x => hC x (mem_univ x)⟩
  have hRS : Integrable (fun x => ‖F x - V x‖^2*‖S x‖^2) haarAddCircle := by
    apply (hsub.norm.integrable_sq.mul_const (Cs^2)).mono'
    · exact (((hFm.sub hVm).norm.pow_const 2).mul (hS.norm.measurable.pow_const 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hCs x) 2) (sq_nonneg _)
  have hI : ∫ x, ‖F x - V x‖^2*‖S x‖^2 ∂haarAddCircle ≤ K*A := by
    have h := ofReal_integral_eq_lintegral_ofReal hRS (Eventually.of_forall fun x => by positivity)
    have he : ∫⁻ x, ENNReal.ofReal (‖F x - V x‖^2*‖S x‖^2) ∂haarAddCircle ≤ ENNReal.ofReal (14*N*A*B) := by
      simp only [ENNReal.ofReal_mul (sq_nonneg _)]
      exact hsieve
    rw [← h] at he
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
    apply this.trans_eq
    dsimp [K]; ring
  have hUi := hsum.norm.integrable_sq
  have hbound : A ≤ ∫ x, ((1/(2*K))*(‖F x - V x‖^2*‖S x‖^2) + (K/2)*‖F x + V x‖^2) ∂haarAddCircle := by
    have h1 : A = ‖∫ x, g x * (fourier (-(X₀:ℤ)) x * conj (S x)) ∂haarAddCircle‖ := by
      rw [hdual, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
    rw [h1]
    apply norm_integral_le_of_norm_le ((hRS.const_mul _).add (hUi.const_mul _))
    refine Eventually.of_forall fun x => ?_
    have hn : ‖fourier (-(X₀:ℤ)) x‖ = 1 := by simp
    rw [norm_mul, norm_mul, hn, one_mul, RCLike.norm_conj]
    have hgx : ‖g x‖ = ‖F x + V x‖*‖F x - V x‖ := by
      dsimp only [g]; rw [sq_sub_sq, norm_mul]
    rw [hgx]
    set a := ‖F x - V x‖*‖S x‖
    set b := ‖F x + V x‖
    have e : b*‖F x - V x‖*‖S x‖ = b*a := by dsimp [a]; ring
    have e2 : ‖F x - V x‖^2*‖S x‖^2 = a^2 := by dsimp [a]; ring
    change b*‖F x - V x‖*‖S x‖ ≤ (1/(2*K))*(‖F x - V x‖^2*‖S x‖^2) + (K/2)*b^2
    rw [e, e2]
    have h3 : (1/(2*K))*a^2 + (K/2)*b^2 - b*a = (1/(2*K))*(a-K*b)^2 := by field_simp; ring
    have h4 : 0 ≤ (1/(2*K))*(a-K*b)^2 := by positivity
    linarith
  have hsplit : ∫ x, ((1/(2*K))*(‖F x - V x‖^2*‖S x‖^2) + (K/2)*‖F x + V x‖^2) ∂haarAddCircle =
      (1/(2*K))*(∫ x, ‖F x - V x‖^2*‖S x‖^2 ∂haarAddCircle) + (K/2)*∫ x, ‖F x + V x‖^2 ∂haarAddCircle := by
    rw [integral_add (hRS.const_mul _) (hUi.const_mul _), integral_const_mul, integral_const_mul]
  rw [hsplit] at hbound
  have h5 : (1/(2*K))*(∫ x, ‖F x - V x‖^2*‖S x‖^2 ∂haarAddCircle) ≤ A/2 := by
    calc
      _ ≤ (1/(2*K))*(K*A) := by gcongr
      _ = _ := by field_simp
  have h6 : (K/2)*∫ x, ‖F x + V x‖^2 ∂haarAddCircle ≤ (K/2)*E := by gcongr
  change A ≤ K*E
  linarith

end WindowL2

namespace WindowL2

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityCircle AddCircle GoldbachDensityTransfer
open scoped Topology Interval ENNReal ComplexConjugate

private instance wfact2 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- positivity of the truncated singular series for `n ≤ P^K` -/
theorem singular_pos (K : ℕ) (hK : 0 < K) :
    ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P → ∀ n : ℕ, 0 < n → n ≤ P^K → Even n → 1/2 ≤ truncatedSingular n P := by
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  let e := 1/(4*(K:ℝ))
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨C,hC,herr⟩ := truncated_singular_error he
  have htop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K1,hK1⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (2*C))
  refine ⟨max 2 K1,?_⟩
  intro P hP n hn hsize heven
  obtain ⟨hp,hk⟩ := max_le_iff.mp hP
  have hp₀ : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hsp := Real.sqrt_pos.mpr hp₀
  have hu : (n:ℝ)^e ≤ (P:ℝ)^(1/4:ℝ) := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hsize : (n:ℝ) ≤ (P:ℝ)^K) he.le).trans_eq
    rw [← Real.rpow_natCast (P:ℝ) K,← Real.rpow_mul hp₀.le]
    congr 1; dsimp [e]; field_simp
  have hv : (P:ℝ)^(1/4:ℝ)*(P:ℝ)^(1/4:ℝ) = Real.sqrt P := by
    rw [← Real.rpow_add hp₀,Real.sqrt_eq_rpow]; norm_num
  have hB : C*(n:ℝ)^e/Real.sqrt P ≤ 1/2 := by
    apply (div_le_iff₀ hsp).2
    have hh := hK1 P hk
    change 2*C ≤ (P:ℝ)^(1/4:ℝ) at hh
    nlinarith only [mul_le_mul_of_nonneg_left hu hC.le,
      mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hp₀.le (1/4)),hv]
  have hh := (abs_le.mp ((herr n P hn (by omega)).trans hB)).2
  have hl := singular_product_lower heven P hp
  have hp₂ : 2 ≤ (P:ℝ) := by exact_mod_cast hp
  have hg : 1 ≤ (P:ℝ)/((P:ℝ)-1) := (le_div_iff₀ (by linarith)).2 (by linarith)
  linarith

theorem major_lower (K : ℕ) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ (P n : ℕ) (X : ℝ), P₀ ≤ P → 0 < X →
      X/2 ≤ n → (n:ℝ) ≤ X → n ≤ P^K → Even n → c*X ≤ ‖majorArcCoefficient X P n‖ := by
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  let e := 1/(4*(K:ℝ))
  have he0 : 0 < e := by dsimp [e]; positivity
  obtain ⟨A,hA,hErr⟩ := majorArcCoefficient_error he0
  obtain ⟨P₁,hPos⟩ := singular_pos K hK
  let c := Real.exp (-1)/8
  have hc : 0 < c := by unfold c; positivity
  have ht := (tendsto_rpow_atTop (show 0<(1/4:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨P₂,hP₂⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop (2*A/c))
  refine ⟨c,hc,max 2 (max P₁ P₂),?_⟩
  intro P n X hP hX hhalf hnx hsize heven
  have hn : 0<n := by exact_mod_cast (show 0<(n:ℝ) by linarith)
  have hPr : 0<(P:ℝ) := by exact_mod_cast (by omega : 0<P)
  have hs := Real.sqrt_pos.mpr hPr
  have h₁ := hPos P (by omega) n hn hsize heven
  have h₂ := hP₂ P (by omega)
  change 2*A/c ≤ (P:ℝ)^(1/4:ℝ) at h₂
  have hsmall : (n:ℝ)^e ≤ (P:ℝ)^(1/4:ℝ) := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hsize : (n:ℝ)≤(P:ℝ)^K) he0.le).trans_eq
    rw [← Real.rpow_natCast (P:ℝ) K,← Real.rpow_mul hPr.le]
    congr 1; dsimp [e]; field_simp
  have hsq : (P:ℝ)^(1/4:ℝ)*(P:ℝ)^(1/4:ℝ) = Real.sqrt P := by
    rw [← Real.rpow_add hPr,Real.sqrt_eq_rpow]; norm_num
  have hnum : 2*A*(n:ℝ)^e ≤ c*Real.sqrt P := calc
    _ ≤ (c*(P:ℝ)^(1/4:ℝ))*(P:ℝ)^(1/4:ℝ) :=
      mul_le_mul (by linarith only [(div_le_iff₀ hc).mp h₂]) hsmall (by positivity) (by positivity)
    _ = _ := by rw [mul_assoc,hsq]
  have hmajor := hErr hX (by omega : 0<P) hn
  have herr : 2*X/Real.sqrt P*(A*(n:ℝ)^e) ≤ c*X := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_left hnum hX.le]
  have he : Real.exp (-1) ≤ Real.exp (-(n:ℝ)/X) :=
    Real.exp_le_exp.mpr ((le_div_iff₀ hX).mpr (by linarith))
  have htarget : 2*c*X ≤ truncatedSingular n P*(n*Real.exp (-(n:ℝ)/X)) := by
    apply le_trans _ (mul_le_mul h₁ (mul_le_mul hhalf he (Real.exp_pos _).le (Nat.cast_nonneg _))
      (by positivity) (by linarith : 0≤truncatedSingular n P))
    unfold c; ring_nf; exact le_rfl
  have hnon := (by linarith : 0≤truncatedSingular n P)
  have hdiff := norm_sub_norm_le (((truncatedSingular n P*(n*Real.exp (-(n:ℝ)/X)) : ℝ):ℂ))
    (majorArcCoefficient X P n)
  rw [norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hdiff
  linarith only [htarget,hdiff,hmajor.trans herr]

theorem arcModel_measurable {X : ℝ} (hX : 0 < X) (P : ℝ) (Q : ℕ) : Measurable (arcModel X P Q (majorProfile X)) := by
  have h (i : ℕ × ℕ) : Measurable (arcTerm X P (majorProfile X) i) := by
    have hc := measurable_arcCoordinate i
    exact Measurable.ite (measurableSet_le hc.abs measurable_const)
      ((majorProfile_continuous hX i.1).measurable.comp hc) measurable_const
  have : arcModel X P Q (majorProfile X) = fun x => ∑ i ∈ majorArcIndices Q, arcTerm X P (majorProfile X) i x := rfl
  rw [this]
  exact Finset.measurable_fun_sum _ fun i _ => h i

abbrev GRHyp : Prop := ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2

/-- exceptions in a short window in the upper half of `[0,X]` -/
theorem core_small (hGRH : GRHyp) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ X H : ℕ, N₀ ≤ X → 2*H ≤ X → (X:ℝ)^(1/20:ℝ) ≤ H →
    (((Finset.Icc (X-H) X).filter exceptional).card : ℝ) ≤ C * (H:ℝ) * (X:ℝ)^(-(1/100:ℝ)) := by
  let η : ℝ := 1/1000
  obtain ⟨A, hA, hloc⟩ := local_energy hGRH (η := η) (by norm_num [η]) (by norm_num [η])
  obtain ⟨D, hD, hen⟩ := combined_arc_energy (η := η) (by norm_num [η])
  obtain ⟨c, hc, P₀, hlow⟩ := major_lower 50 (by norm_num)
  obtain ⟨N₁, hN₁⟩ := exceptional_mangoldt_eventually (c/2) (by positivity)
  -- size of `P`
  have hev : ∀ᶠ x : ℝ in atTop, x^(1/50:ℝ) ≤ x^(1/40:ℝ)/4 - 2 := by
    have h1 := tendsto_rpow_atTop (show (0:ℝ) < 1/200 by norm_num)
    have h2 := tendsto_rpow_atTop (show (0:ℝ) < 1/50 by norm_num)
    filter_upwards [h1.eventually_ge_atTop 8, h2.eventually_ge_atTop 2, eventually_gt_atTop 0] with x hx hx2 hx0
    have e : x^(1/40:ℝ) = x^(1/200:ℝ)*x^(1/50:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    rw [e]
    nlinarith
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev
  have hev2 : ∀ᶠ x : ℝ in atTop, (P₀:ℝ)+1 ≤ x^(1/50:ℝ) :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/50 by norm_num)).eventually_ge_atTop _
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hev2
  refine ⟨14*2*A*D/(c/2)^2, by positivity, max (max ⌈x₀⌉₊ ⌈x₁⌉₊) (max 4 (2*N₁)), ?_⟩
  intro X H hX hHX hXH
  have hX4 : 4 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXN : 2*N₁ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hXx0 : x₀ ≤ X := (Nat.le_ceil x₀).trans (by
    exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hX))
  have hXx1 : x₁ ≤ X := (Nat.le_ceil x₁).trans (by
    exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hX))
  have hXr : (4:ℝ) ≤ X := by exact_mod_cast hX4
  have hX0 : (0:ℝ) < X := by linarith
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hH1 : (1:ℝ) ≤ H := (Real.one_le_rpow hX1 (by norm_num)).trans hXH
  have hH0 : 0 < H := by exact_mod_cast (by linarith : (0:ℝ) < H)
  let N := H+1
  let M := Nat.sqrt N
  let P := M/4
  have hMN : M*M ≤ N := Nat.sqrt_le N
  have hNM : N < (M+1)*(M+1) := Nat.lt_succ_sqrt N
  have hPbig : (X:ℝ)^(1/50:ℝ) ≤ P := by
    have h1 := hx₀ X hXx0
    have h2 : (X:ℝ)^(1/40:ℝ) ≤ (M:ℝ)+1 := by
      have h3 : (X:ℝ)^(1/40:ℝ) * (X:ℝ)^(1/40:ℝ) = (X:ℝ)^(1/20:ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      have h4 : (N:ℝ) < ((M:ℝ)+1)*((M:ℝ)+1) := by exact_mod_cast hNM
      have h5 : (N:ℝ) = H+1 := by dsimp [N]; push_cast; ring
      apply le_of_not_gt
      intro hlt
      have := mul_lt_mul'' hlt hlt (by positivity) (by positivity)
      linarith
    have h6 : M < 4*P + 4 := by dsimp only [P]; omega
    have h7 : (M:ℝ) + 1 ≤ 4*P+4 := by exact_mod_cast h6
    linarith
  have hPP0 : P₀ ≤ P := by
    have := (hx₁ X hXx1).trans hPbig
    have h : (P₀:ℝ) ≤ P := by linarith
    exact_mod_cast h
  have hP1 : (1:ℝ) ≤ P := (Real.one_le_rpow hX1 (by norm_num)).trans hPbig
  have hP0 : 0 < P := by exact_mod_cast (by linarith : (0:ℝ) < P)
  have h4PM : 4*P ≤ M := Nat.mul_div_le M 4
  have hNX : N ≤ X := by dsimp [N]; omega
  have h4MP : 4*M*P ≤ X := by nlinarith
  have hM1 : 0 < M := by omega
  have hN0 : 0 < N := by dsimp [N]; omega
  have hNr : (0:ℝ) < N := by exact_mod_cast hN0
  let F := positiveFrequencySeries (mangoldtWeight X)
  let V := arcModel X P P (majorProfile X)
  let B := A*(X:ℝ)^(1+3*η)/P
  have hB : 0 < B := by dsimp [B]; positivity
  have hloc' := hloc X (1/(N:ℝ)) M P hX1 hP0 h4PM (by exact_mod_cast h4MP)
    (by rw [mul_one_div, le_div_iff₀ hNr, one_mul]; exact_mod_cast hNX)
    (by rw [one_div_mul_eq_div, div_le_one hNr, pow_two]; exact_mod_cast hMN)
  have h2PP : 2*P*P < X := by nlinarith
  have hPX : P ≤ X := by nlinarith
  have hen' := hen X P hX1 hP0 (by exact_mod_cast hPX) (by exact_mod_cast h2PP)
  have hFc : Continuous F := series_continuous (mangoldtWeight_summable hX1)
  have hF : MemLp F 2 haarAddCircle := hFc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hV : MemLp V 2 haarAddCircle := arcModel_memLp X P P _ (majorProfile_continuous hX0) 2
  have hwin := window_coeff F V hF hV hFc.measurable (arcModel_measurable hX0 P P) hN0 (X-H) hB hloc' hen'
  have hsumIco := Finset.sum_Ico_eq_sum_range (fun n : ℕ => ‖fourierCoeff (fun t => (F t)^2) (n:ℤ) -
    fourierCoeff (fun t => (V t)^2) (n:ℤ)‖^2) (X-H) (X+1)
  rw [show X+1-(X-H) = N by dsimp [N]; omega] at hsumIco
  rw [← hsumIco] at hwin
  let T := (Finset.Icc (X-H) X).filter exceptional
  have hTsub : T ⊆ Finset.Ico (X-H) (X+1) := by
    intro n hn
    have := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩
  have hpt : ∀ n ∈ T, (c/2*X)^2 ≤ ‖fourierCoeff (fun t => (F t)^2) (n:ℤ) - fourierCoeff (fun t => (V t)^2) (n:ℤ)‖^2 := by
    intro n hn
    obtain ⟨hnI, hnex⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hnI
    have hnr : (n:ℝ) ≤ X := by exact_mod_cast hn2
    have hhalf : (X:ℝ)/2 ≤ n := by
      have : X ≤ 2*n := by omega
      have : (X:ℝ) ≤ 2*n := by exact_mod_cast this
      linarith
    have heven : Even n := Nat.even_iff.mpr hnex.2.1
    have hnP : n ≤ P^50 := by
      have h1 : ((X:ℝ)^(1/50:ℝ))^50 ≤ (P:ℝ)^50 := pow_le_pow_left₀ (by positivity) hPbig 50
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le] at h1
      norm_num at h1
      have h2 : (n:ℝ) ≤ (P:ℝ)^50 := hnr.trans h1
      exact_mod_cast h2
    have hV1 : c*X ≤ ‖fourierCoeff (fun t => (V t)^2) (n:ℤ)‖ := by
      have h := hlow P n X hPP0 hX0 hhalf hnr hnP heven
      rwa [← arcModel_coeff_eq_majorArcCoefficient P n hX0 (by exact_mod_cast h2PP) (majorProfile_continuous hX0)] at h
    have hF1 : ‖fourierCoeff (fun t => (F t)^2) (n:ℤ)‖ ≤ c/2*X := by
      have he : fourierCoeff (fun t => (F t)^2) (n:ℤ) =
        ((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ) := mangoldt_series_coefficient hX1 n
      have hpos : 0 ≤ mangoldtConvolution n := Finset.sum_nonneg fun _ _ =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
      have hwt : Real.exp (-(n:ℝ)/X) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr n.cast_nonneg) hX0.le)
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos)]
      have h1 := hN₁ n (by omega) hnex
      calc
        _ ≤ mangoldtConvolution n := mul_le_of_le_one_left hpos hwt
        _ ≤ c/2*n := h1
        _ ≤ _ := by gcongr
    have hdiff := norm_sub_norm_le (fourierCoeff (fun t => (V t)^2) (n:ℤ)) (fourierCoeff (fun t => (F t)^2) (n:ℤ))
    rw [norm_sub_rev] at hdiff
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hcount : (T.card:ℝ)*(c/2*X)^2 ≤ 14*N*B*(D*(X:ℝ)^(1+η)) := calc
    _ = ∑ _n ∈ T, (c/2*(X:ℝ))^2 := by simp
    _ ≤ _ := Finset.sum_le_sum hpt
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hTsub fun n _ _ => sq_nonneg _
    _ ≤ _ := hwin
  have hBb : B ≤ A*(X:ℝ)^(1+3*η)*(X:ℝ)^(-(1/50:ℝ)) := by
    dsimp only [B]
    rw [Real.rpow_neg hX0.le, ← div_eq_mul_inv]
    gcongr
  have hNb : (N:ℝ) ≤ 2*H := by dsimp [N]; push_cast; linarith
  have hexp : (X:ℝ)^(1+3*η)*(X:ℝ)^(-(1/50:ℝ))*(X:ℝ)^(1+η) ≤ (X:ℝ)^2*(X:ℝ)^(-(1/100:ℝ)) := by
    rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_natCast, ← Real.rpow_add hX0]
    apply Real.rpow_le_rpow_of_exponent_le hX1
    norm_num [η]
  have hfin : (T.card:ℝ)*(c/2*X)^2 ≤ 14*(2*H)*(A*D)*((X:ℝ)^2*(X:ℝ)^(-(1/100:ℝ))) := by
    apply hcount.trans
    calc
      _ ≤ 14*(2*H)*(A*(X:ℝ)^(1+3*η)*(X:ℝ)^(-(1/50:ℝ)))*(D*(X:ℝ)^(1+η)) := by gcongr
      _ = 14*(2*H)*(A*D)*((X:ℝ)^(1+3*η)*(X:ℝ)^(-(1/50:ℝ))*(X:ℝ)^(1+η)) := by ring
      _ ≤ _ := by gcongr
  change (T.card:ℝ) ≤ _
  have hX2 : 0 < (c/2*X)^2 := by positivity
  apply le_of_mul_le_mul_right _ hX2
  apply hfin.trans_eq
  field_simp

/-- Power saving for exceptions in all windows of length at least `X^(1/20)`. -/
theorem core (hGRH : GRHyp) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ X H : ℕ, N₀ ≤ X → H ≤ X → (X:ℝ)^(1/20:ℝ) ≤ H →
    (((Finset.Icc (X-H) X).filter exceptional).card : ℝ) ≤ C * (H:ℝ)^(99/100:ℝ) := by
  obtain ⟨C, hC, N₀, h⟩ := core_small hGRH
  obtain ⟨C2, X2, hC2, h2⟩ := Conjectures.Goldbach.GrhGoldbachExceptionDensity hGRH (1/4) (by norm_num)
  refine ⟨C+2*C2, by positivity, max N₀ (max X2 1), ?_⟩
  intro X H hX hHX hXH
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX0 : (0:ℝ) < X := by linarith
  have hH1 : (1:ℝ) ≤ H := (Real.one_le_rpow hX1 (by norm_num)).trans hXH
  have hH0 : (0:ℝ) < H := by linarith
  have hHr : (H:ℝ) ≤ X := by exact_mod_cast hHX
  by_cases hs : 2*H ≤ X
  · apply (h X H ((le_max_left _ _).trans hX) hs hXH).trans
    have h1 : (X:ℝ)^(-(1/100:ℝ)) ≤ (H:ℝ)^(-(1/100:ℝ)) := Real.rpow_le_rpow_of_nonpos hH0 hHr (by norm_num)
    have h3 : (H:ℝ)*(H:ℝ)^(-(1/100:ℝ)) = (H:ℝ)^(99/100:ℝ) := by
      rw [← Real.rpow_one_add' hH0.le (by norm_num)]; norm_num
    calc
      _ ≤ C*(H:ℝ)*(H:ℝ)^(-(1/100:ℝ)) := by gcongr
      _ = C*(H:ℝ)^(99/100:ℝ) := by rw [mul_assoc, h3]
      _ ≤ _ := by gcongr; linarith
  · have hb := h2 X ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
    have hsub : (Finset.Icc (X-H) X).filter exceptional ⊆ (Finset.range (X + 1)).filter (fun n =>
      4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
        Nat.Prime p ∧ Nat.Prime (n - p))).card = 0) := by
      intro n hn
      obtain ⟨hnI, hnex⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hnI).2), hnex⟩
    have hcard : (((Finset.Icc (X-H) X).filter exceptional).card : ℝ) ≤ C2*(X:ℝ)^((1/2:ℝ)+1/4) :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub) hb
    apply hcard.trans
    have hX2H : (X:ℝ) ≤ 2*H := by
      have : X ≤ 2*H := by omega
      exact_mod_cast this
    have h1 : (X:ℝ)^((1/2:ℝ)+1/4) ≤ 2*(H:ℝ)^(99/100:ℝ) := by
      calc
        _ ≤ (2*(H:ℝ))^((1/2:ℝ)+1/4) := Real.rpow_le_rpow hX0.le hX2H (by norm_num)
        _ = (2:ℝ)^((1/2:ℝ)+1/4)*(H:ℝ)^((1/2:ℝ)+1/4) := Real.mul_rpow (by norm_num) hH0.le
        _ ≤ 2*(H:ℝ)^(99/100:ℝ) := by
          apply mul_le_mul
          · calc
              _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          · exact Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
          · positivity
          · norm_num
    have hP : 0 ≤ (H:ℝ)^(99/100:ℝ) := by positivity
    calc
      _ ≤ C2*(2*(H:ℝ)^(99/100:ℝ)) := by gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg hC.le hP]

theorem exceptional_iff (n : ℕ) : exceptional n ↔
    (4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p))) := by
  unfold exceptional
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Nat.even_iff]

theorem log_absorb (A : ℝ) : ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → (1+Real.log x)^A ≤ x^(1/2000:ℝ) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (|A|) (show (0:ℝ) < 1/4000 by norm_num)).bound one_pos
  have h2 := tendsto_rpow_atTop (show (0:ℝ) < 1/4000 by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop, (1+Real.log x)^A ≤ x^(1/2000:ℝ) := by
    filter_upwards [h1, h2.eventually_ge_atTop ((2:ℝ)^|A|), eventually_ge_atTop (Real.exp 1)] with x hx hx2 hxe
    have hx0 : 0 < x := (Real.exp_pos 1).trans_le hxe
    have hl : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
    have p1 : 0 ≤ Real.log x ^ |A| := Real.rpow_nonneg (by linarith) _
    have p2 : 0 ≤ x^(1/4000:ℝ) := Real.rpow_nonneg hx0.le _
    rw [Real.norm_of_nonneg p1, Real.norm_of_nonneg p2, one_mul] at hx
    calc
      _ ≤ (1+Real.log x)^|A| := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self A)
      _ ≤ (2*Real.log x)^|A| := Real.rpow_le_rpow (by linarith) (by linarith) (abs_nonneg A)
      _ = (2:ℝ)^|A| * (Real.log x)^|A| := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ x^(1/4000:ℝ)*x^(1/4000:ℝ) := mul_le_mul hx2 hx p1 p2
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  obtain ⟨x₀, h⟩ := eventually_atTop.mp hev
  exact ⟨max x₀ 3, le_max_right _ _, fun x hx => h x ((le_max_left _ _).trans hx)⟩

/-- converting the power saving into any power of the logarithm -/
theorem to_log {X H C L : ℝ} (hX : 1 ≤ X) (hH : X^(1/20:ℝ) ≤ H) (hC : 0 < C) (hL : 0 < L) (hLX : L ≤ X^(1/2000:ℝ)) :
    C*H^(99/100:ℝ) ≤ C*H/L := by
  have hX0 : 0 < X := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hH
  have h1 : L ≤ H^(1/100:ℝ) := by
    apply hLX.trans
    calc
      _ = (X^(1/20:ℝ))^(1/100:ℝ) := by rw [← Real.rpow_mul hX0.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hH (by norm_num)
  rw [le_div_iff₀ hL, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  calc
    _ ≤ H^(99/100:ℝ)*H^(1/100:ℝ) := by gcongr
    _ = H := by rw [← Real.rpow_add hH0]; norm_num

theorem power_exceptions (hGRH : GRHyp) :
    ∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ N : ℕ, ∀ X H : ℕ, N ≤ X → H ≤ X → (X:ℝ)^((7:ℝ)/120 + ε) < (H:ℝ) → ((((Finset.Icc (X-H) X).filter (fun n => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card):ℝ) ≤ C*(H:ℝ)^(1-δ) := by
  intro ε hε
  obtain ⟨C, hC, N, h⟩ := core hGRH
  refine ⟨1/100, C, by norm_num, by norm_num, hC, max N 1, ?_⟩
  intro X H hX hHX hlen
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (le_max_right _ _).trans hX
  have h1 : (X:ℝ)^(1/20:ℝ) ≤ H :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans hlen.le
  have hh := h X H ((le_max_left _ _).trans hX) hHX h1
  rw [show (1:ℝ)-1/100 = 99/100 by norm_num]
  simpa only [exceptional_iff] using hh

theorem log_endpoint (hGRH : GRHyp) :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X → (X:ℝ)^((7:ℝ)/120) * (Real.log (X:ℝ))^B ≤ (H:ℝ) → ((((Finset.Icc (X-H) X).filter (fun n => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card):ℝ) ≤ C*(H:ℝ)/(Real.log (X:ℝ))^A := by
  intro A hA
  obtain ⟨C, hC, N, h⟩ := core hGRH
  obtain ⟨x₀, hx3, hx₀⟩ := log_absorb A
  refine ⟨1, C, one_pos, hC, max N ⌈x₀⌉₊, ?_⟩
  intro X H hX hHX hlen
  have hXx : x₀ ≤ X := (Nat.le_ceil x₀).trans (by exact_mod_cast (le_max_right _ _).trans hX)
  have hX3 : (3:ℝ) ≤ X := hx3.trans hXx
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hl : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h1 : (X:ℝ)^(1/20:ℝ) ≤ H := by
    rw [Real.rpow_one] at hlen
    refine le_trans ?_ hlen
    calc
      _ ≤ (X:ℝ)^((7:ℝ)/120) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hl
  have hh := h X H ((le_max_left _ _).trans hX) hHX h1
  simp only [exceptional_iff] at hh
  apply hh.trans
  apply to_log hX1 h1 hC (by positivity)
  exact (Real.rpow_le_rpow (by linarith) (by linarith) hA.le).trans (hx₀ X hXx)

open Classical in
theorem one_eighteenth (hGRH : GRHyp) :
    ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((1:ℝ)/18+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A := by
  intro ε hε A
  obtain ⟨C, hC, N, h⟩ := core hGRH
  obtain ⟨x₀, hx3, hx₀⟩ := log_absorb A
  refine ⟨C+4, by positivity, max N ⌈x₀⌉₊, ?_⟩
  intro X H hX hHX hlen
  have hXx : x₀ ≤ X := (Nat.le_ceil x₀).trans (by exact_mod_cast (le_max_right _ _).trans hX)
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hl : 0 ≤ Real.log X := Real.log_nonneg hX1
  have h1 : (X:ℝ)^(1/20:ℝ) ≤ H :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans hlen
  have hH1 : (1:ℝ) ≤ H := (Real.one_le_rpow hX1 (by norm_num)).trans h1
  have hh := h X H ((le_max_left _ _).trans hX) hHX h1
  have hsub : (Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n)) ⊆
      (Finset.Icc (X-H) X).filter exceptional ∪ Finset.range 4 := by
    intro n hn
    obtain ⟨hnI, heven, hno⟩ := Finset.mem_filter.mp hn
    by_cases h4 : 4 ≤ n
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hnI, (exceptional_iff n).mpr ⟨h4, heven, ?_⟩⟩
      rintro p hp ⟨hp1, hp2⟩
      exact hno ⟨p, n-p, hp1, hp2, by have := Finset.mem_range.mp hp; omega⟩
    · apply Finset.mem_union_right
      exact Finset.mem_range.mpr (by omega)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hcard
  have hcr : (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card:ℝ) ≤
      (((Finset.Icc (X-H) X).filter exceptional).card : ℝ) + 4 := by exact_mod_cast hcard
  apply hcr.trans
  have hp : 1 ≤ (H:ℝ)^(99/100:ℝ) := Real.one_le_rpow hH1 (by norm_num)
  calc
    _ ≤ (C+4)*(H:ℝ)^(99/100:ℝ) := by nlinarith only [hh, hp]
    _ ≤ _ := by
      apply to_log hX1 h1 (by positivity) (by positivity)
      have := hx₀ X hXx
      rwa [Real.rpow_natCast] at this

end WindowL2

theorem Conjectures.Goldbach.WindowOneEighteenth : by
  classical
  exact ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((1:ℝ)/18+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n))).card:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A := by
  classical
  convert WindowL2.one_eighteenth LFunction_eq_zero_re
