import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

section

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

end

section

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

end

section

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

end

section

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

end

section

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

end

section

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

end

section

namespace GoldbachMellin

open Finset

private theorem character_orthogonality {q : ℕ} [NeZero q] (a b : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, star (χ a) * χ b) =
      if IsUnit a ∧ a = b then (q.totient : ℂ) else 0 := by
  by_cases h : IsUnit a
  · have hstar (χ : DirichletCharacter ℂ q) : star (χ a) = χ a⁻¹ := by
      obtain ⟨v, rfl⟩ := h
      rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
    simp_rw [hstar]
    simpa only [h, true_and] using
      (DirichletCharacter.sum_char_inv_mul_char_eq ℂ h b)
  · simp [MulChar.map_nonunit _ h, h]

private theorem character_plancherel {q : ℕ} [NeZero q] (u : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ a : ZMod q, χ a * u a‖ ^ 2) =
      (q.totient : ℝ) * (∑ a : ZMod q, if IsUnit a then ‖u a‖ ^ 2 else 0) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [apply_ite, Complex.ofReal_zero, ← Complex.conj_mul']
  let w (χ : DirichletCharacter ℂ q) (a b : ZMod q) := star (χ a * u a) * (χ b * u b)
  calc
    (∑ χ : DirichletCharacter ℂ q,
        star (∑ a : ZMod q, χ a * u a) * ∑ b : ZMod q, χ b * u b) =
        ∑ χ : DirichletCharacter ℂ q, ∑ a : ZMod q, ∑ b : ZMod q, w χ a b := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [star_sum, Finset.sum_mul_sum]
    _ = ∑ a : ZMod q, ∑ b : ZMod q, ∑ χ : DirichletCharacter ℂ q, w χ a b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : ZMod q, ∑ b : ZMod q,
          star (u a) * u b * (∑ χ : DirichletCharacter ℂ q, star (χ a) * χ b) := by
      simp only [w, star_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [character_orthogonality]
      by_cases h : IsUnit a
      · simp only [h, true_and, ite_true, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ite_true]
        rw [show star (u a) * u a = ((‖u a‖ : ℂ)) ^ 2 from Complex.conj_mul' _]
        push_cast
        ring
      · simp [h]

private def residueFiber {q : ℕ} (Q : ℕ) (a : ZMod q) : Finset ℕ :=
  (range (Q + 1)).filter (fun k => (k : ZMod q) = a)

private theorem residue_card {q : ℕ} [NeZero q] (Q : ℕ) (a : ZMod q) :
    (residueFiber Q a).card ≤ Q / q + 1 := by
  rw [← card_range (Q / q + 1)]
  apply card_le_card_of_injOn (fun k : ℕ => k / q)
  · intro k hk
    have hkQ : k ≤ Q := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right hkQ))
  · intro a ha b hb hab
    change a / q = b / q at hab
    have hcast : (a : ZMod q) = (b : ZMod q) :=
      (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have hmod : a % q = b % q := (ZMod.natCast_eq_natCast_iff a b q).mp hcast
    calc
      a = a % q + q * (a / q) := (Nat.mod_add_div a q).symm
      _ = b % q + q * (b / q) := by rw [hmod, hab]
      _ = b := Nat.mod_add_div b q

private theorem square_sum_bound (S : Finset ℕ) (z : ℕ → ℂ) :
    ‖∑ a ∈ S, z a‖ ^ 2 ≤ (S.card : ℝ) * ∑ a ∈ S, ‖z a‖ ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun a => ‖z a‖)
  have hn : ‖∑ a ∈ S, z a‖ ≤ ∑ a ∈ S, ‖z a‖ := norm_sum_le _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (by simpa using h)

private theorem sum_by_residue {q : ℕ} [NeZero q] {V : Type*} [AddCommMonoid V]
    (Q : ℕ) (f : ℕ → ZMod q → V) :
    (∑ a : ZMod q, ∑ k ∈ residueFiber Q a, f k a) =
      ∑ k ∈ range (Q + 1), f k (k : ZMod q) := by
  simp only [residueFiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_ite_eq]
  simp

/-- The finite character-energy bound retains the sum of the support length
and the modulus. The weight can depend on a ray parameter. -/
theorem character_energy_le {q : ℕ} [NeZero q] (Q : ℕ) (z : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ a ∈ range (Q + 1), χ (a : ZMod q) * z a‖ ^ 2) ≤
      ((Q : ℝ) + q) * ∑ a ∈ range (Q + 1), ‖z a‖ ^ 2 := by
  classical
  have shift (χ : DirichletCharacter ℂ q) :
      (∑ a ∈ range (Q + 1), χ (a : ZMod q) * z a) =
        ∑ b : ZMod q, χ b * ∑ a ∈ residueFiber Q b, z a := by
    simp_rw [Finset.mul_sum]
    exact (sum_by_residue Q (fun k b => χ b * z k)).symm
  simp_rw [shift]
  rw [character_plancherel]
  have hqr : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hqQ : ((Q / q + 1 : ℕ) : ℝ) * q ≤ (Q : ℝ) + q := by
    exact_mod_cast (show (Q / q + 1) * q ≤ Q + q by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self Q q) q)
  have hnonneg : 0 ≤ ∑ a ∈ range (Q + 1), ‖z a‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    (q.totient : ℝ) * (∑ a : ZMod q,
          if IsUnit a then ‖∑ k ∈ residueFiber Q a, z k‖ ^ 2 else 0) ≤
        (q.totient : ℝ) * (∑ a : ZMod q, ((Q / q + 1 : ℕ) : ℝ) *
          ∑ k ∈ residueFiber Q a, ‖z k‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro a _
      split_ifs
      · exact (square_sum_bound _ z).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast residue_card Q a) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      · positivity
    _ ≤ ((Q : ℝ) + q) * ∑ a ∈ range (Q + 1), ‖z a‖ ^ 2 := by
      rw [← Finset.mul_sum, sum_by_residue Q (fun k _ => ‖z k‖ ^ 2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hqr (Nat.cast_nonneg _)).trans
          (by simpa only [mul_comm] using hqQ)) hnonneg

/-- Apply character orthogonality before integrating a bounded kernel. -/
theorem character_kernel_energy_le {q : ℕ} [NeZero q] (Q : ℕ) (z : ℕ → ℂ)
    (kernel : DirichletCharacter ℂ q → ℂ) (B : ℝ) (hB : ∀ χ, ‖kernel χ‖ ≤ B) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖(∑ a ∈ range (Q + 1), χ (a : ZMod q) * z a) * kernel χ‖ ^ 2) ≤
      ((Q : ℝ) + q) * (∑ a ∈ range (Q + 1), ‖z a‖ ^ 2) * B ^ 2 := by
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q,
        ‖∑ a ∈ range (Q + 1), χ (a : ZMod q) * z a‖ ^ 2 * B ^ 2 := by
      apply Finset.sum_le_sum
      intro χ _
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hB χ) 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (character_energy_le Q z) (sq_nonneg _)

end GoldbachMellin

end

section

namespace GoldbachMellin

open Finset MeasureTheory WindowL2 GoldbachDensity

/-- A uniform bound for the character-dependent kernel suffices. The
character sum is estimated at each ordinate before applying Gamma energy. -/
theorem weighted_gamma_ray {q : ℕ} [NeZero q] (Q : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : 0 < w.re) (hw1 : ‖w‖ = 1)
    (z : ℝ → ℕ → ℂ) (K : DirichletCharacter ℂ q → ℝ → ℂ)
    {E A B : ℝ} (hE : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hz : ∀ t, (∑ a ∈ range (Q + 1), ‖z t a‖ ^ 2) ≤ E)
    (hK : ∀ χ t, ‖K χ t‖ ^ 2 ≤
      A * ‖gammaKernel w (vertical σ t)‖ ^ 2 +
        B * (t ^ 2 * ‖gammaKernel w (vertical σ t)‖ ^ 2))
    (hmeas : AEStronglyMeasurable (fun t : ℝ =>
      ∑ χ : DirichletCharacter ℂ q,
        ‖(∑ a ∈ range (Q + 1), χ (a : ZMod q) * z t a) * K χ t‖ ^ 2)) :
    let F := fun t : ℝ => ∑ χ : DirichletCharacter ℂ q,
      ‖(∑ a ∈ range (Q + 1), χ (a : ZMod q) * z t a) * K χ t‖ ^ 2
    Integrable F ∧ (∫ t : ℝ, F t) ≤ ((Q : ℝ) + q) * E *
      (A * (2 * Real.pi * ((2 * w.re) ^ (-(2 * σ)) * Real.Gamma (2 * σ))) +
        B * (2 * Real.pi * ((2 * w.re) ^ (-(2 * (σ + 1))) * Real.Gamma (2 * (σ + 1))))) := by
  intro F
  let G := fun t : ℝ => A * ‖gammaKernel w (vertical σ t)‖ ^ 2 +
    B * (t ^ 2 * ‖gammaKernel w (vertical σ t)‖ ^ 2)
  have hG (t : ℝ) : 0 ≤ G t := by dsimp [G]; positivity
  have hF (t : ℝ) : 0 ≤ F t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg (t : ℝ) : F t ≤ ((Q : ℝ) + q) * E * G t := by
    have hk := character_kernel_energy_le Q (z t) (fun χ => K χ t) (Real.sqrt (G t))
      (fun χ => Real.le_sqrt_of_sq_le (hK χ t))
    rw [Real.sq_sqrt (hG t)] at hk
    exact hk.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hz t) (by positivity)) (hG t))
  have e1 := gamma_energy hσ hw
  have e2 := gamma_energy_sq hσ hw hw1
  have hGi : Integrable G := (e1.1.const_mul A).add (e2.1.const_mul B)
  have hbound := hGi.const_mul (((Q : ℝ) + q) * E)
  have hFi : Integrable F := hbound.mono' hmeas (ae_of_all _ fun t => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hF t)] using hg t)
  refine ⟨hFi, (integral_mono hFi hbound hg).trans ?_⟩
  have hGe : ∫ t, G t = A * (∫ t : ℝ, ‖gammaKernel w (vertical σ t)‖ ^ 2) +
      B * (∫ t : ℝ, t ^ 2 * ‖gammaKernel w (vertical σ t)‖ ^ 2) := by
    dsimp only [G]
    rw [integral_add (e1.1.const_mul A) (e2.1.const_mul B), integral_const_mul, integral_const_mul]
  rw [integral_const_mul, hGe, e1.2]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left e2.2 hB)) (by positivity)

end GoldbachMellin

end

section

open MeasureTheory

namespace GoldbachHalfShift

private theorem integral_halves {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 1) :
    (∫ t in (0 : ℝ)..1, g t) =
      ∫ t in (0 : ℝ)..(1 / 2), (g t + g (t + 1 / 2)) := by
  have hleft : IntervalIntegrable g volume 0 (1 / 2) := by
    apply hg.mono_set
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl (by norm_num)
  have hright : IntervalIntegrable g volume (1 / 2) 1 := by
    apply hg.mono_set
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl
  have hshift : IntervalIntegrable (fun t => g (t + 1 / 2)) volume 0 (1 / 2) := by
    convert hright.comp_add_right (1 / 2) using 1 <;> norm_num
  rw [intervalIntegral.integral_add hleft hshift, intervalIntegral.integral_comp_add_right]
  have h : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [zero_add, h, intervalIntegral.integral_add_adjacent_intervals hleft hright]

/-- For a periodic integrand, a half-period mask difference is the negative of
the integral using the complementary mask on the full period. -/
theorem fold_half_mask (m f : ℝ → ℂ) (hf : Function.Periodic f 1)
    (hd : IntervalIntegrable (fun t => f t - f (t + 1 / 2)) volume 0 1)
    (hm : IntervalIntegrable (fun t => m t * (f t - f (t + 1 / 2))) volume 0 1) :
    (∫ t in (0 : ℝ)..(1 / 2), (m t - m (t + 1 / 2)) * (f t - f (t + 1 / 2))) =
      -(∫ t in (0 : ℝ)..1, (1 - m t) * (f t - f (t + 1 / 2))) := by
  let d : ℝ → ℂ := fun t => f t - f (t + 1 / 2)
  have hd' : IntervalIntegrable d volume 0 1 := hd
  have hm' : IntervalIntegrable (fun t => m t * d t) volume 0 1 := hm
  have hanti (t : ℝ) : d (t + 1 / 2) = -d t := by
    dsimp [d]
    rw [show t + 1 / 2 + 1 / 2 = t + 1 by ring, hf t]
    ring
  have hzero : (∫ t in (0 : ℝ)..1, d t) = 0 := by
    rw [integral_halves hd']
    simp only [hanti, add_neg_cancel, intervalIntegral.integral_zero]
  have hfold : (∫ t in (0 : ℝ)..(1 / 2), (m t - m (t + 1 / 2)) * d t) =
      ∫ t in (0 : ℝ)..1, m t * d t := by
    rw [integral_halves hm']
    apply intervalIntegral.integral_congr
    intro t _
    change (m t - m (t + 1 / 2)) * d t =
      m t * d t + m (t + 1 / 2) * d (t + 1 / 2)
    rw [hanti t]
    ring
  change (∫ t in (0 : ℝ)..(1 / 2), (m t - m (t + 1 / 2)) * d t) =
    -(∫ t in (0 : ℝ)..1, (1 - m t) * d t)
  rw [hfold]
  simp_rw [sub_mul, one_mul]
  rw [intervalIntegral.integral_sub hd' hm', hzero, zero_sub, neg_neg]

end GoldbachHalfShift

end

section

namespace HalfW

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression WindowL2
open scoped Topology Interval ENNReal

/-- squared modulus on the right half plane -/
noncomputable def sqR (D : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ := if 0 < z.re then ENNReal.ofReal (‖D z‖^2) else 0

theorem sqR_measurable {D : ℂ → ℂ} (hD : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ D z) : Measurable (sqR D) := by
  classical
  have hc : ContinuousOn (fun z => ENNReal.ofReal (‖D z‖^2)) {z : ℂ | 0 < z.re} := fun z hz =>
    (ENNReal.continuous_ofReal.continuousAt.comp ((hD z hz).continuousAt.norm.pow 2)).continuousWithinAt
  exact hc.measurable_piecewise (continuousOn_const (c := (0:ℝ≥0∞)) (s := {z : ℂ | 0 < z.re}ᶜ))
    isOpen_rhp.measurableSet

theorem sqR_circle {D : ℂ → ℂ} (hD : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ D z) {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : r < z.re) :
    ENNReal.ofReal (2*Real.pi) * sqR D z ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi, sqR D (circleMap z r θ) := by
  let f := fun w => D w ^ 2
  have hre (w : ℂ) (hw : w ∈ Metric.closedBall z r) : 0 < w.re := by
    have h := Complex.abs_re_le_norm (w - z)
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Complex.sub_re] at h
    have := (abs_le.mp (h.trans hw)).1
    linarith
  have hd : DifferentiableOn ℂ f (Metric.closedBall z r) := fun w hw =>
    ((hD w (hre w hw)).pow 2).differentiableWithinAt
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
  have e1 : sqR D z = ENNReal.ofReal ‖f z‖ := by
    rw [sqR, ite_eq_left hz0]; simp [f]
  have e2 (θ : ℝ) : sqR D (circleMap z r θ) = ENNReal.ofReal ‖f (circleMap z r θ)‖ := by
    rw [sqR, ite_eq_left (hre _ (circleMap_mem_closedBall z hr.le θ))]; simp [f]
  simp only [e1, e2]
  exact hfin

theorem sqR_disc {D : ℂ → ℂ} (hD : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ D z) {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hz : ρ ≤ z.re) :
    ENNReal.ofReal (Real.pi*ρ^2) * sqR D z ≤ ∫⁻ w in Metric.ball z ρ, sqR D w := by
  let g := (Metric.ball z ρ).indicator (sqR D)
  have hg : Measurable g := (sqR_measurable hD).indicator measurableSet_ball
  have h1 : ∫⁻ w in Metric.ball z ρ, sqR D w = ∫⁻ u : ℂ, g (z + u) := by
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
  have hlow : ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal r * (ENNReal.ofReal (2*Real.pi) * sqR D z) ≤
      ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (x, y).1 • g (z + Complex.polarCoord.symm (x, y)) := by
    refine le_trans ?_ (lintegral_mono_set (show Ioo 0 ρ ⊆ Ioi 0 from fun x hx => hx.1))
    apply setLIntegral_mono' measurableSet_Ioo
    intro r hr
    have hc := sqR_circle hD hr.1 (hr.2.trans_le hz)
    have hm : Measurable fun y : ℝ => sqR D (circleMap z r y) :=
      (sqR_measurable hD).comp (continuous_circleMap z r).measurable
    have he (y : ℝ) : ENNReal.ofReal (r, y).1 • g (z + Complex.polarCoord.symm (r, y)) =
        ENNReal.ofReal r * sqR D (circleMap z r y) := by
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

/-- From ray bounds to area bounds, for any nonnegative function. -/
theorem area_of_ray (ES : ℂ → ℝ≥0∞) (hE : Measurable ES)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) {X Y B₀ : ℝ} (hX : 1 ≤ X) (hXY : 1 ≤ X*Y) (hB₀ : 0 ≤ B₀)
    (hray : ∀ w : ℂ, 0 < w.re → ‖w‖ = 1 → 1/w.re ≤ 8*(X*Y) →
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(2*(1/2+η)-1)) * ES ((r:ℂ)*w) ≤ ENNReal.ofReal (B₀ * w.re^(-(2*(1/2+η))))) :
    ∫⁻ z in {z : ℂ | 1/(2*X) ≤ z.re ∧ z.re ≤ 3/(2*X) ∧ |z.im| ≤ 2*Y}, ES z ≤
      ENNReal.ofReal (32 * B₀ * X^(2*η) * Y) := by
  let R := {z : ℂ | 1/(2*X) ≤ z.re ∧ z.re ≤ 3/(2*X) ∧ |z.im| ≤ 2*Y}
  let σ := 1/2+η
  let κ := 1/(8*(X*Y))
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := (mul_pos_iff_of_pos_left hX0).mp (by linarith)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : κ ≤ 1 := by dsimp [κ]; rw [div_le_one (by positivity)]; linarith
  have hRm : MeasurableSet R := by
    exact (measurableSet_le measurable_const measurable_re).inter ((measurableSet_le measurable_re measurable_const).inter
      (measurableSet_le (measurable_im.abs) measurable_const))
  let g := R.indicator ES
  have hg : Measurable g := hE.indicator hRm
  let B := B₀ * (3/(2*X))^(2-2*σ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [← lintegral_indicator hRm, ← Complex.lintegral_comp_polarCoord_symm]
  have htar : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hpm : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • g (Complex.polarCoord.symm p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul (hg.comp hpm)
  rw [htar, Measure.volume_eq_prod, setLIntegral_prod_symm _ hmeas.aemeasurable]
  have hin (θ : ℝ) (_hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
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
      have hT : 1/w.re ≤ 8*(X*Y) := by
        rw [hwre, div_le_iff₀ hcp]
        dsimp only [κ] at hc
        rw [div_le_iff₀ (by positivity)] at hc
        linarith
      have hray := hray w (by rw [hwre]; exact hcp) hwn hT
      rw [hwre] at hray
      let M := (3/(2*X)/Real.cos θ)^(2-2*σ)
      have hM : 0 ≤ M := by dsimp [M]; positivity
      have hpt : ∀ r ∈ Ioi (0:ℝ), ENNReal.ofReal (r, θ).1 • g (Complex.polarCoord.symm (r, θ)) ≤
          ENNReal.ofReal M * (ENNReal.ofReal (r^(2*σ-1)) * ES ((r:ℂ)*w)) := by
        intro r hr
        have hr0 : 0 < r := hr
        rw [hps, smul_eq_mul]
        dsimp only [g]
        by_cases hRw : (r:ℂ)*w ∈ R
        · rw [indicator_of_mem hRw, ← mul_assoc, ← ENNReal.ofReal_mul hM]
          gcongr
          have hle : r ≤ 3/(2*X)/Real.cos θ := (le_div_iff₀ hcp).mpr (hmem r hr0 hRw).2
          have h2 : r^(2-2*σ) ≤ M := Real.rpow_le_rpow hr0.le hle (by dsimp [σ]; linarith)
          calc
            r = r^(2-2*σ)*r^(2*σ-1) := by rw [← Real.rpow_add hr0, show 2-2*σ+(2*σ-1) = 1 by ring, Real.rpow_one]
            _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr0.le _)
        · rw [indicator_of_notMem hRw, mul_zero]; exact zero_le
      apply (setLIntegral_mono' measurableSet_Ioi hpt).trans
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply (mul_le_mul_right hray (ENNReal.ofReal M)).trans
      rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul hB]
      apply ENNReal.ofReal_le_ofReal
      have hcombine : M * Real.cos θ^(-(2*(1/2+η))) = (3/(2*X))^(2-2*σ) * Real.cos θ^(-2:ℝ) := by
        dsimp only [M]
        rw [Real.div_rpow (by positivity) hcp.le, div_eq_mul_inv, ← Real.rpow_neg hcp.le, mul_assoc,
          ← Real.rpow_add hcp]
        congr 2; dsimp [σ]; ring
      apply le_of_eq
      calc
        _ = B₀ * (M * Real.cos θ^(-(2*(1/2+η)))) := by ring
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
    B*(2/κ) = B₀ * (3/(2*X))^(2-2*σ) * (16*(X*Y)) := by
      dsimp only [B, κ]; field_simp; ring
    _ ≤ B₀ * (2 * X^(-(2-2*σ))) * (16*(X*Y)) := by gcongr
    _ = 32 * B₀ * (X^(-(2-2*σ)) * X) * Y := by ring
    _ = _ := by rw [h4]

/-- From ray bounds to a bound on the vertical segment, for a sub-mean-value function. -/
theorem line_of_ray (ES : ℂ → ℝ≥0∞) (hE : Measurable ES)
    (hdisc : ∀ (z : ℂ) (ρ : ℝ), 0 < ρ → ρ ≤ z.re → ENNReal.ofReal (Real.pi*ρ^2) * ES z ≤ ∫⁻ w in Metric.ball z ρ, ES w)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) {X ξ B₀ : ℝ} (hX : 1 ≤ X) (hξ : 1 ≤ X*ξ) (hB₀ : 0 ≤ B₀)
    (hray : ∀ w : ℂ, 0 < w.re → ‖w‖ = 1 → 1/w.re ≤ 64*(X*ξ) →
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(2*(1/2+η)-1)) * ES ((r:ℂ)*w) ≤ ENNReal.ofReal (B₀ * w.re^(-(2*(1/2+η))))) :
    ∫⁻ b in Icc (-ξ) ξ, ES (zpt X b) ≤ ENNReal.ofReal (256 * B₀ * X^(1+2*η) * ξ) := by
  have hX0 : 0 < X := by linarith
  have hξ0 : 0 < ξ := (mul_pos_iff_of_pos_left hX0).mp (by linarith)
  let Y := 2*Real.pi*ξ
  have hpi := Real.pi_gt_three
  have hY : 1 ≤ X*Y := by
    dsimp [Y]
    nlinarith [mul_pos hX0 hξ0]
  let R := {z : ℂ | 1/(2*X) ≤ z.re ∧ z.re ≤ 3/(2*X) ∧ |z.im| ≤ 2*Y}
  let ρ := 1/(2*X)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let p := zpt X
  have pre (b : ℝ) : (p b).re = X⁻¹ := zpt_re X b
  have pim (b : ℝ) : (p b).im = -(2*Real.pi*b) := by simp [p, zpt, Complex.mul_re, Complex.mul_im]
  let S := {x : ℝ × ℂ | ‖x.2 - p x.1‖ < ρ}
  have hpc : Continuous p := zpt_continuous X
  have hSm : MeasurableSet S := by
    apply IsOpen.measurableSet
    exact isOpen_lt ((continuous_snd.sub (hpc.comp continuous_fst)).norm) continuous_const
  let k := fun (b : ℝ) (w : ℂ) => S.indicator (fun x : ℝ × ℂ => ES x.2) (b, w)
  have hk : Measurable (Function.uncurry k) := (hE.comp measurable_snd).indicator hSm
  have hdisc' (b : ℝ) (hb : b ∈ Icc (-ξ) ξ) :
      ENNReal.ofReal (Real.pi*ρ^2) * ES (p b) ≤ ∫⁻ w in R, k b w := by
    have h := hdisc (p b) ρ hρ (by rw [pre]; dsimp [ρ]; rw [inv_eq_one_div]; gcongr; linarith)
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
        exact (indicator_of_mem (show (b, w) ∈ S from hw) (fun x : ℝ × ℂ => ES x.2)).symm
      _ ≤ _ := lintegral_mono_set hsub
  have hstep : ENNReal.ofReal (Real.pi*ρ^2) * ∫⁻ b in Icc (-ξ) ξ, ES (p b) ≤
      ENNReal.ofReal (ρ/Real.pi) * ∫⁻ z in R, ES z := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (setLIntegral_mono' measurableSet_Icc hdisc').trans
    rw [lintegral_lintegral_swap hk.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro w
    let J := Icc (-w.im/(2*Real.pi) - ρ/(2*Real.pi)) (-w.im/(2*Real.pi) + ρ/(2*Real.pi))
    have hJ : ∀ b, k b w ≤ J.indicator (fun _ => ES w) b := by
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
  have hTY : 8*(X*Y) ≤ 64*(X*ξ) := by
    dsimp only [Y]
    nlinarith [Real.pi_lt_four, mul_pos hX0 hξ0]
  have hA := area_of_ray ES hE hη hη' hX hY hB₀ (fun w h1 h2 h3 => hray w h1 h2 (h3.trans hTY))
  have hfin := hstep.trans (mul_le_mul_right hA (ENNReal.ofReal (ρ/Real.pi)))
  rw [← ENNReal.ofReal_mul (by positivity)] at hfin
  have hc0 : 0 < Real.pi*ρ^2 := by positivity
  rw [mul_comm] at hfin
  have hdiv := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc0).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr hfin
  apply hdiv.trans
  rw [← ENNReal.ofReal_div_of_pos hc0]
  apply ENNReal.ofReal_le_ofReal
  have h2X : X^(1+2*η) = X*X^(2*η) := by rw [Real.rpow_add hX0, Real.rpow_one]
  have hP : 0 ≤ X^(2*η) := Real.rpow_nonneg hX0.le _
  calc
    _ = (4/Real.pi) * (32 * B₀ * (X*X^(2*η)) * ξ) := by
      dsimp only [ρ, Y]; field_simp; ring
    _ ≤ 4 * (32 * B₀ * (X*X^(2*η)) * ξ) := by
      have : 4/Real.pi ≤ 4 := div_le_self (by norm_num) (by linarith)
      gcongr
    _ ≤ _ := by
      rw [h2X]
      have : 0 ≤ B₀ * (X*X^(2*η)) * ξ := by positivity
      linarith only [this]

end HalfW

end

section

namespace HalfW

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression WindowL2
open scoped Topology Interval ENNReal

theorem conductor_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : 0 < χ.conductor :=
  Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)

/-- error of the twist by the primitive character inducing `χ` -/
noncomputable def pTw {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  haveI : NeZero χ.conductor := ⟨(conductor_pos χ).ne'⟩
  twistError χ.primitiveCharacter z

noncomputable def pInt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z s : ℂ) : ℂ :=
  haveI : NeZero χ.conductor := ⟨(conductor_pos χ).ne'⟩
  twistIntegrand χ.primitiveCharacter z s

abbrev GRHyp : Prop := ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2

theorem pTw_diff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (pTw χ) z := by
  have : NeZero χ.conductor := ⟨(conductor_pos χ).ne'⟩
  exact twistError_differentiableAt χ.primitiveCharacter hz

theorem pTw_line (hGRH : GRHyp) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4)
    {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun t : ℝ => pInt χ z (vertical (1/2+η) t)) ∧
    pTw χ z = (1/(2*Real.pi):ℝ) • ∫ t : ℝ, pInt χ z (vertical (1/2+η) t) := by
  have : NeZero χ.conductor := ⟨(conductor_pos χ).ne'⟩
  exact smoothedTwist_line χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
    (hGRH χ.conductor χ.primitiveCharacter) hη hη' hz

theorem pInt_scale {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {w : ℂ} (hw : w ≠ 0) (v : ℝ) (s : ℂ) :
    pInt χ ((Real.exp v : ℂ) * w) s = Complex.exp (-(s * v)) * pInt χ w s := by
  have : NeZero χ.conductor := ⟨(conductor_pos χ).ne'⟩
  exact twistIntegrand_scale χ.primitiveCharacter hw v s

theorem pInt_continuous (hGRH : GRHyp) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4)
    {w : ℂ} (hw : 0 < w.re) : Continuous (fun t : ℝ => pInt χ w (vertical (1/2+η) t)) := by
  have : NeZero χ.conductor := ⟨(conductor_pos χ).ne'⟩
  exact integrand_continuous χ.primitiveCharacter (hGRH χ.conductor χ.primitiveCharacter) (by linarith) (by linarith) hw

theorem pInt_memLp (hGRH : GRHyp) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4)
    {w : ℂ} (hw : 0 < w.re) (hw1 : ‖w‖ = 1) : MemLp (fun t : ℝ => pInt χ w (vertical (1/2+η) t)) 2 := by
  have : NeZero χ.conductor := ⟨(conductor_pos χ).ne'⟩
  exact (integrand_energy χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
    (hGRH χ.conductor χ.primitiveCharacter) hη hη' hw hw1).1

/-- pointwise bound for the integrand -/
theorem pInt_point (hGRH : GRHyp) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4)
    {w : ℂ} (hw : 0 < w.re) (hw1 : ‖w‖ = 1) (t : ℝ) :
    ‖pInt χ w (vertical (1/2+η) t)‖^2 ≤
      2*ldC η^2*Real.log (q*(2+1/w.re))^2*‖gammaKernel w (vertical (1/2+η) t)‖^2 +
      2*ldC η^2*w.re^2*(t^2*‖gammaKernel w (vertical (1/2+η) t)‖^2) := by
  have : NeZero χ.conductor := ⟨(conductor_pos χ).ne'⟩
  let σ := 1/2+η
  let c := w.re
  let T := 1/c
  let d := χ.conductor
  let L := Real.log (d*(2+T))
  let L' := Real.log (q*(2+T))
  have hc : 0 < c := hw
  have hc1 : c ≤ 1 := hw1 ▸ Complex.re_le_norm w
  have hT : 1 ≤ T := (one_le_div hc).mpr hc1
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast conductor_pos χ
  have hdq : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hL : 0 ≤ L := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hd (by linarith))
  have hLL : L ≤ L' := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hdq (by linarith))
  have hre : (vertical σ t).re = σ := by simp [vertical]
  have him : (vertical σ t).im = t := by simp [vertical]
  have hσn : 1/4 ≤ ‖vertical σ t - 1‖ := by
    have h := Complex.abs_re_le_norm (vertical σ t - 1)
    rw [Complex.sub_re, hre, Complex.one_re, abs_of_nonpos (by dsimp [σ]; linarith)] at h
    dsimp [σ] at h ⊢; linarith
  have h := logDeriv_strip χ.primitiveCharacter χ.primitiveCharacter_isPrimitive (hGRH χ.conductor χ.primitiveCharacter)
    hη (s := vertical σ t) (by rw [hre]) (by rw [hre]; dsimp [σ]; linarith) hσn
  rw [him] at h
  have hls := log_shift hd hT (abs_nonneg t)
  have h0 : 0 ≤ Real.log (d*(2+|t|)) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hd (by linarith [abs_nonneg t]))
  have hsq : Real.log (d*(2+|t|))^2 ≤ 2*L'^2+2*(c^2*t^2) := by
    have h2 := pow_le_pow_left₀ h0 hls 2
    have hx : |t|/T = c*|t| := by dsimp [T]; field_simp
    rw [hx] at h2
    have h3 : (L + c*|t|)^2 ≤ 2*L^2+2*(c*|t|)^2 := by nlinarith only [sq_nonneg (L - c*|t|)]
    rw [mul_pow, sq_abs] at h3
    have h4 := pow_le_pow_left₀ hL hLL 2
    change _ ≤ (L + c*|t|)^2 at h2
    linarith
  have hn := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at hn
  change ‖twistIntegrand χ.primitiveCharacter w (vertical σ t)‖^2 ≤ _
  rw [twistIntegrand, norm_mul, norm_neg, mul_pow]
  calc
    _ ≤ (ldC η^2*(2*L'^2+2*(c^2*t^2)))*‖gammaKernel w (vertical σ t)‖^2 :=
      mul_le_mul_of_nonneg_right (hn.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))) (sq_nonneg _)
    _ = _ := by dsimp only [L', T, c]; ring

/-- weighted sum of twists at dilated points -/
noncomputable def FF {q : ℕ} [NeZero q] (N g : ℕ) (γ : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  ∑ a ∈ Finset.range (N+1), χ (a : ZMod q) * γ a * pTw χ (((g*a : ℕ) : ℝ) * z)

theorem FF_diff {q : ℕ} [NeZero q] (N g : ℕ) (hg : 0 < g) (γ : ℕ → ℂ) (h0 : γ 0 = 0) (χ : DirichletCharacter ℂ q)
    (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ (FF N g γ χ) z := by
  unfold FF
  apply DifferentiableAt.fun_sum
  intro a _
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [h0, mul_zero, zero_mul]; exact differentiableAt_const _
  · apply DifferentiableAt.const_mul
    have hp : (0:ℝ) < ((g*a : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hg ha
    have hz' : 0 < ((((g*a : ℕ) : ℝ) : ℂ) * z).re := by rw [Complex.re_ofReal_mul]; positivity
    exact DifferentiableAt.comp z (f := fun z : ℂ => (((g*a : ℕ) : ℝ) : ℂ) * z) (pTw_diff χ hz')
      (differentiableAt_id.const_mul _)

noncomputable def wt (g : ℕ) (γ : ℕ → ℂ) (σ t : ℝ) (a : ℕ) : ℂ :=
  γ a * Complex.exp (-(vertical σ t * (Real.log ((g*a : ℕ) : ℝ) : ℂ)))

theorem wt_norm (g : ℕ) (hg : 0 < g) (γ : ℕ → ℂ) (h0 : γ 0 = 0) (σ t : ℝ) (a : ℕ) :
    ‖wt g γ σ t a‖^2 = ‖γ a‖^2 * ((g*a : ℕ) : ℝ)^(-(2*σ)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [wt, h0]
  · have hp : (0:ℝ) < ((g*a : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hg ha
    rw [wt, norm_mul, mul_pow, Complex.norm_exp]
    congr 1
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hp]
    congr 1
    simp [vertical, Complex.mul_re]
    ring

theorem wt_continuous (g : ℕ) (γ : ℕ → ℂ) (σ : ℝ) (a : ℕ) : Continuous (fun t => wt g γ σ t a) := by
  unfold wt vertical; fun_prop

/-- sum over all characters of the mean square along a ray -/
theorem char_ray_energy (hGRH : GRHyp) {q : ℕ} [NeZero q] (N g : ℕ) (hg : 0 < g) (γ : ℕ → ℂ) (h0 : γ 0 = 0)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) {w : ℂ} (hw : 0 < w.re) (hw1 : ‖w‖ = 1) :
    ∑ χ : DirichletCharacter ℂ q, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(2*(1/2+η)-1)) * sqR (FF N g γ χ) ((r:ℂ)*w) ≤
      ENNReal.ofReal (((N:ℝ)+q) * (∑ a ∈ Finset.range (N+1), ‖γ a‖^2 * ((g*a : ℕ) : ℝ)^(-(2*(1/2+η)))) *
        rayC η * (Real.log (q*(2+1/w.re))^2 + 1) * w.re^(-(2*(1/2+η)))) := by
  classical
  let σ := 1/2+η
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hwne : w ≠ 0 := by intro h; simp [h] at hw
  have hp : (0:ℝ) < 2*Real.pi := by positivity
  let E := ∑ a ∈ Finset.range (N+1), ‖γ a‖^2 * ((g*a : ℕ) : ℝ)^(-(2*σ))
  have hE : 0 ≤ E := Finset.sum_nonneg fun a _ => by positivity
  let A := fun (χ : DirichletCharacter ℂ q) (t : ℝ) => ∑ a ∈ Finset.range (N+1), χ (a : ZMod q) * wt g γ σ t a
  let G := fun (χ : DirichletCharacter ℂ q) (t : ℝ) => A χ t * pInt χ w (vertical σ t)
  have hAc (χ) : Continuous (A χ) := by
    dsimp only [A]
    exact continuous_finsetSum _ fun a _ => continuous_const.mul (wt_continuous g γ σ a)
  have hAb (χ) : ∃ K, ∀ t, ‖A χ t‖ ≤ K := by
    refine ⟨∑ a ∈ Finset.range (N+1), (‖γ a‖^2 * ((g*a : ℕ) : ℝ)^(-(2*σ)) + 1), fun t => ?_⟩
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro a _
    rw [norm_mul, ← wt_norm g hg γ h0 σ t a]
    have h1 := χ.norm_le_one (a : ZMod q)
    nlinarith [norm_nonneg (wt g γ σ t a), sq_nonneg (‖wt g γ σ t a‖ - 1), norm_nonneg (χ (a : ZMod q))]
  have hGc (χ) : Continuous (G χ) := (hAc χ).mul (pInt_continuous hGRH χ hη hη' hw)
  have hGi (χ) : Integrable (G χ) := by
    obtain ⟨K, hK⟩ := hAb χ
    exact (pTw_line hGRH χ hη hη' hw).1.bdd_mul (hAc χ).aestronglyMeasurable (Eventually.of_forall hK)
  have hG2 (χ) : MemLp (G χ) 2 := by
    obtain ⟨K, hK⟩ := hAb χ
    apply (pInt_memLp hGRH χ hη hη' hw hw1).of_le_mul (c := K) (hGc χ).aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK t) (norm_nonneg _)
  -- each ray integral via Plancherel
  have hone (χ : DirichletCharacter ℂ q) :
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(2*σ-1)) * sqR (FF N g γ χ) ((r:ℂ)*w) =
        ENNReal.ofReal ((2*Real.pi)⁻¹ * ∫ t, ‖G χ t‖^2) := by
    obtain ⟨p1, p2⟩ := plancherel (G χ) (hGi χ) (hG2 χ)
    have hD (v : ℝ) : Real.exp (σ*v)^2 * ‖FF N g γ χ ((Real.exp v : ℂ)*w)‖^2 =
        (2*Real.pi)⁻¹^2 * ‖FourierTransform.fourier (G χ) ((2*Real.pi)⁻¹*v)‖^2 := by
      have he : FF N g γ χ ((Real.exp v : ℂ)*w) = ((2*Real.pi)⁻¹ : ℝ) • ((Real.exp (-(σ*v)) : ℂ) *
          FourierTransform.fourier (G χ) ((2*Real.pi)⁻¹*v)) := by
        have hterm (a : ℕ) : χ (a : ZMod q) * γ a * pTw χ (((g*a : ℕ) : ℝ) * ((Real.exp v : ℂ)*w)) =
            ((2*Real.pi)⁻¹ : ℝ) • ∫ t : ℝ, Complex.exp (-(vertical σ t * v)) *
              (χ (a : ZMod q) * wt g γ σ t a * pInt χ w (vertical σ t)) := by
          rcases Nat.eq_zero_or_pos a with rfl | ha
          · simp [h0, wt]
          · have hgp : (0:ℝ) < ((g*a : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hg ha
            have hz : (((g*a : ℕ) : ℝ) : ℂ) * ((Real.exp v : ℂ)*w) =
                (Real.exp (Real.log ((g*a : ℕ) : ℝ) + v) : ℂ) * w := by
              rw [Real.exp_add, Real.exp_log hgp]; push_cast; ring
            have hre : 0 < ((Real.exp (Real.log ((g*a : ℕ) : ℝ) + v) : ℂ) * w).re := by
              rw [Complex.re_ofReal_mul]; positivity
            rw [hz, (pTw_line hGRH χ hη hη' hre).2, one_div, mul_smul_comm, ← integral_const_mul]
            congr 2
            ext t
            rw [pInt_scale χ hwne, wt]
            have hx : Complex.exp (-(vertical (1/2+η) t * ((Real.log ((g*a : ℕ) : ℝ) + v : ℝ) : ℂ))) =
                Complex.exp (-(vertical σ t * v)) * Complex.exp (-(vertical σ t * (Real.log ((g*a : ℕ) : ℝ) : ℂ))) := by
              rw [← Complex.exp_add]; congr 1; dsimp only [σ]; push_cast; ring
            rw [hx]; dsimp only [σ]; ring
        unfold FF
        simp_rw [hterm]
        rw [← Finset.smul_sum, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
        congr 1
        rw [← integral_finsetSum]
        · congr 1
          ext t
          rw [smul_eq_mul]
          dsimp only [G, A]
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          have hx : Complex.exp (-(vertical σ t * v)) = (Real.exp (-(σ*v)) : ℂ) *
              Complex.exp (((-2*Real.pi*t*((2*Real.pi)⁻¹*v) : ℝ) : ℂ) * I) := by
            rw [Complex.ofReal_exp, ← Complex.exp_add]
            congr 1
            simp only [vertical]
            push_cast
            field_simp
            ring
          rw [hx]; ring
        · intro a _
          have hb : Integrable (fun t => χ (a : ZMod q) * wt g γ σ t a * pInt χ w (vertical σ t)) := by
            apply (pTw_line hGRH χ hη hη' hw).1.bdd_mul (c := ‖γ a‖^2 * ((g*a : ℕ) : ℝ)^(-(2*σ)) + 1)
            · exact (continuous_const.mul (wt_continuous g γ σ a)).aestronglyMeasurable
            · refine Eventually.of_forall fun t => ?_
              rw [norm_mul, ← wt_norm g hg γ h0 σ t a]
              have h1 := χ.norm_le_one (a : ZMod q)
              nlinarith [norm_nonneg (wt g γ σ t a), sq_nonneg (‖wt g γ σ t a‖ - 1), norm_nonneg (χ (a : ZMod q))]
          apply hb.bdd_mul (c := Real.exp (-(σ*v)))
          · apply Continuous.aestronglyMeasurable
            unfold vertical; fun_prop
          · refine Eventually.of_forall fun t => le_of_eq ?_
            rw [Complex.norm_exp]
            congr 1
            simp [vertical, Complex.mul_re]
      rw [he, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_pos (inv_pos.mpr hp), mul_pow, mul_pow]
      have hx : Real.exp (σ*v)^2 * Real.exp (-(σ*v))^2 = 1 := by
        rw [← mul_pow, ← Real.exp_add]; simp
      linear_combination (((2*Real.pi)⁻¹)^2 * ‖FourierTransform.fourier (G χ) ((2*Real.pi)⁻¹*v)‖^2) * hx
    let f := fun r : ℝ => ENNReal.ofReal (r^(2*σ-1)) * sqR (FF N g γ χ) ((r:ℂ)*w)
    have hder : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) univ x :=
      fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
    have himg : Real.exp '' univ = Ioi 0 := by rw [image_univ, Real.range_exp]
    have hcv := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hder Real.exp_injective.injOn f
    rw [himg, setLIntegral_univ] at hcv
    change ∫⁻ r in Ioi (0:ℝ), f r = _
    rw [hcv]
    let K := fun v : ℝ => (2*Real.pi)⁻¹^2 * ‖FourierTransform.fourier (G χ) ((2*Real.pi)⁻¹*v)‖^2
    have hpt (v : ℝ) : ENNReal.ofReal |Real.exp v| * f (Real.exp v) = ENNReal.ofReal (K v) := by
      have hz : 0 < ((Real.exp v : ℂ) * w).re := by rw [Complex.re_ofReal_mul]; positivity
      dsimp only [f, K]
      rw [sqR, ite_eq_left hz, ← hD, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _),
        abs_of_pos (Real.exp_pos _), ← mul_assoc]
      congr 2
      rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hpt]
    have hKi0 := (memLp_two_iff_integrable_sq_norm p1.aestronglyMeasurable).mp p1
    have hKi : Integrable K := ((integrable_comp_mul_left_iff (fun x => ‖FourierTransform.fourier (G χ) x‖^2)
      (inv_pos.mpr hp).ne').mpr hKi0).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hKi (Eventually.of_forall fun v => by dsimp [K]; positivity)]
    congr 1
    dsimp only [K]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => ‖FourierTransform.fourier (G χ) x‖^2), p2,
      inv_inv, abs_of_pos hp, smul_eq_mul]
    field_simp
  -- sum over characters before integrating
  let c := w.re
  let L := Real.log (q*(2+1/w.re))
  have hc : 0 < c := hw
  have hl := ldC_pos hη
  have hwg := GoldbachMellin.weighted_gamma_ray N hσ hw hw1 (fun t a => wt g γ σ t a)
    (fun χ t => pInt χ w (vertical σ t)) (E := E) (A := 2*ldC η^2*L^2) (B := 2*ldC η^2*c^2)
    hE (by positivity) (by positivity)
    (fun t => le_of_eq (Finset.sum_congr rfl fun a _ => wt_norm g hg γ h0 σ t a))
    (fun χ t => pInt_point hGRH χ hη hη' hw hw1 t)
    (by
      apply Continuous.aestronglyMeasurable
      exact continuous_finsetSum _ fun χ _ => ((hGc χ).norm.pow 2))
  obtain ⟨hFi, hFle⟩ := hwg
  have hsumI : ∑ χ : DirichletCharacter ℂ q, ∫ t, ‖G χ t‖^2 =
      ∫ t, ∑ χ : DirichletCharacter ℂ q, ‖G χ t‖^2 := by
    rw [integral_finsetSum]
    intro χ _
    exact (memLp_two_iff_integrable_sq_norm (hGc χ).aestronglyMeasurable).mp (hG2 χ)
  change ∑ χ : DirichletCharacter ℂ q, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(2*σ-1)) * sqR (FF N g γ χ) ((r:ℂ)*w) ≤ _
  simp_rw [hone]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun χ _ => mul_nonneg (by positivity) (integral_nonneg fun t => sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  rw [← Finset.mul_sum, hsumI]
  have g1 := Real.Gamma_pos_of_pos (show 0 < 2*σ by linarith)
  have g2 := Real.Gamma_pos_of_pos (show 0 < 2*(σ+1) by linarith)
  have p1 : (2*c)^(-(2*σ)) ≤ c^(-(2*σ)) :=
    Real.rpow_le_rpow_of_nonpos hc (by linarith) (by linarith)
  have p2 : c^2*(2*c)^(-(2*(σ+1))) ≤ c^(-(2*σ)) := by
    have h : (2*c)^(-(2*(σ+1))) ≤ c^(-(2*(σ+1))) :=
      Real.rpow_le_rpow_of_nonpos hc (by linarith) (by linarith)
    apply (mul_le_mul_of_nonneg_left h (sq_nonneg c)).trans_eq
    rw [← Real.rpow_natCast c 2, ← Real.rpow_add hc]
    congr 1; push_cast; ring
  have pc : 0 ≤ c^(-(2*σ)) := Real.rpow_nonneg hc.le _
  have hNq : 0 ≤ ((N:ℝ)+q)*E := by positivity
  have hbr : 2*ldC η^2*L^2*(2*Real.pi*((2*c)^(-(2*σ)) * Real.Gamma (2*σ))) +
        2*ldC η^2*c^2*(2*Real.pi*((2*c)^(-(2*(σ+1))) * Real.Gamma (2*(σ+1)))) ≤
      2*Real.pi*(rayC η * (L^2+1) * c^(-(2*σ))) := by
    change _ ≤ 2*Real.pi*(2 * ldC η ^ 2 * (Real.Gamma (2*σ) + Real.Gamma (2*(σ+1))) * (L^2 + 1) * c^(-(2*σ)))
    calc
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
  calc
    _ ≤ (2*Real.pi)⁻¹ * (((N:ℝ)+q)*E*(2*Real.pi*(rayC η * (L^2+1) * c^(-(2*σ))))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hFle.trans (mul_le_mul_of_nonneg_left hbr hNq)
    _ = _ := by dsimp only [L, c, E, σ]; field_simp

/-- sum over all characters of the mean square on a vertical segment -/
theorem char_line_energy (hGRH : GRHyp) {q : ℕ} [NeZero q] (N g : ℕ) (hg : 0 < g) (γ : ℕ → ℂ) (h0 : γ 0 = 0)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) {X ξ : ℝ} (hX : 1 ≤ X) (hξ : 1 ≤ X*ξ) :
    ∫⁻ b in Icc (-ξ) ξ, ∑ χ : DirichletCharacter ℂ q, ENNReal.ofReal (‖FF N g γ χ (zpt X b)‖^2) ≤
      ENNReal.ofReal (256 * (((N:ℝ)+q) * (∑ a ∈ Finset.range (N+1), ‖γ a‖^2 * ((g*a : ℕ) : ℝ)^(-(2*(1/2+η)))) *
        rayC η * (Real.log (q*(2+64*(X*ξ)))^2 + 1)) * X^(1+2*η) * ξ) := by
  classical
  have hX0 : 0 < X := by linarith
  let ES := fun z => ∑ χ : DirichletCharacter ℂ q, sqR (FF N g γ χ) z
  have hd (χ : DirichletCharacter ℂ q) := FF_diff N g hg γ h0 χ
  have hm (χ : DirichletCharacter ℂ q) : Measurable (sqR (FF N g γ χ)) := sqR_measurable (hd χ)
  have hESm : Measurable ES := Finset.measurable_fun_sum _ fun χ _ => hm χ
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q from q.pos_of_neZero)
  have hS0 : 0 ≤ ∑ a ∈ Finset.range (N+1), ‖γ a‖^2 * ((g*a : ℕ) : ℝ)^(-(2*(1/2+η))) :=
    Finset.sum_nonneg fun a _ => by positivity
  have hrc := rayC_pos hη
  have h := line_of_ray ES hESm (by
      intro z ρ hρ hz
      dsimp only [ES]
      rw [Finset.mul_sum, lintegral_finsetSum _ fun χ _ => hm χ]
      exact Finset.sum_le_sum fun χ _ => sqR_disc (hd χ) hρ hz) hη hη' hX hξ
    (B₀ := ((N:ℝ)+q) * (∑ a ∈ Finset.range (N+1), ‖γ a‖^2 * ((g*a : ℕ) : ℝ)^(-(2*(1/2+η)))) *
        rayC η * (Real.log (q*(2+64*(X*ξ)))^2 + 1)) (by positivity) (by
      intro w hw hw1 hT
      have e := char_ray_energy hGRH N g hg γ h0 hη hη' (q := q) hw hw1
      have hsplit : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(2*(1/2+η)-1)) * ES ((r:ℂ)*w) =
          ∑ χ : DirichletCharacter ℂ q, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(2*(1/2+η)-1)) * sqR (FF N g γ χ) ((r:ℂ)*w) := by
        rw [← lintegral_finsetSum]
        · simp only [ES, Finset.mul_sum]
        · intro χ _
          apply Measurable.mul
          · fun_prop
          · exact (hm χ).comp (by fun_prop)
      rw [hsplit]
      apply e.trans
      apply ENNReal.ofReal_le_ofReal
      have hwp : 0 ≤ w.re^(-(2*(1/2+η))) := Real.rpow_nonneg hw.le _
      have hT0 : 0 < 1/w.re := by positivity
      have hl0 : 0 ≤ Real.log (q*(2+1/w.re)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith))
      have hl : Real.log (q*(2+1/w.re)) ≤ Real.log (q*(2+64*(X*ξ))) :=
        Real.log_le_log (by positivity) (by gcongr)
      gcongr)
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext b
  dsimp only [ES]
  apply Finset.sum_congr rfl
  intro χ _
  rw [sqR, ite_eq_left (by rw [zpt_re]; positivity)]

end HalfW

end

section

namespace HalfW

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression GoldbachDensityCircle WindowL2 ArithmeticFunction
open scoped Topology Interval ENNReal ComplexConjugate

theorem conj_std {q : ℕ} [NeZero q] (x : ZMod q) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have h1 : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = (1:ℂ) := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hn : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by simp [ZMod.stdAddChar_apply]
  have h2 : (ZMod.stdAddChar x : ℂ) * conj (ZMod.stdAddChar x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hne : (ZMod.stdAddChar x : ℂ) ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

/-- Parseval for the additive characters modulo `q` -/
theorem add_parseval {q : ℕ} [NeZero q] (x : ZMod q → ℂ) :
    ∑ h : ZMod q, ‖∑ k : ZMod q, ZMod.stdAddChar (h*k) * x k‖^2 = q * ∑ k : ZMod q, ‖x k‖^2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have e1 (h : ZMod q) : ((‖∑ k : ZMod q, ZMod.stdAddChar (h*k) * x k‖ : ℂ))^2 =
      ∑ k : ZMod q, ∑ l : ZMod q, (x k * conj (x l)) * ZMod.stdAddChar (h*(k-l)) := by
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul (starRingEnd ℂ), conj_std, show h*(k-l) = h*k + -(h*l) by ring, AddChar.map_add_eq_mul]
    ring
  simp_rw [e1]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  have e2 (l : ZMod q) : ∑ h : ZMod q, (x k * conj (x l)) * ZMod.stdAddChar (h*(k-l)) =
      if l = k then (q:ℂ) * (x k * conj (x l)) else 0 := by
    rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
    by_cases h : l = k
    · subst h; simp [ZMod.card]; ring
    · have : k - l ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      simp [h, this]
  simp_rw [e2]
  rw [Finset.sum_ite_eq' Finset.univ k]
  simp only [Finset.mem_univ, ite_true]
  rw [Complex.mul_conj']

theorem char_orth {q : ℕ} [NeZero q] (χ χ' : DirichletCharacter ℂ q) :
    ∑ u : (ZMod q)ˣ, χ (u:ZMod q) * conj (χ' (u:ZMod q)) = if χ = χ' then (q.totient:ℂ) else 0 := by
  classical
  have hterm (u : (ZMod q)ˣ) : χ (u:ZMod q) * conj (χ' (u:ZMod q)) = (χ * χ'⁻¹) (u:ZMod q) := by
    rw [MulChar.mul_apply, ← MulChar.star_apply']
    rfl
  simp_rw [hterm]
  have hall : ∑ u : (ZMod q)ˣ, (χ * χ'⁻¹) (u:ZMod q) = ∑ a : ZMod q, (χ * χ'⁻¹) a := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ZMod q => IsUnit a) (fun a => (χ * χ'⁻¹) a)]
    have hz : ∑ a ∈ Finset.univ.filter (fun a : ZMod q => ¬ IsUnit a), (χ * χ'⁻¹) a = 0 :=
      Finset.sum_eq_zero fun a ha => MulChar.map_nonunit _ (Finset.mem_filter.mp ha).2
    rw [hz, add_zero]
    apply Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => (u:ZMod q))
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
    · intro u _ v _ h; exact Units.ext h
    · intro a ha
      obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp ha).2
      exact ⟨u, Finset.mem_univ _, rfl⟩
    · intro u _; rfl
  rw [hall]
  by_cases h : χ = χ'
  · subst h
    rw [ite_eq_left rfl, mul_inv_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · rw [ite_eq_right h]
    exact MulChar.sum_eq_zero_of_ne_one (by rwa [Ne, mul_inv_eq_one])

/-- Parseval in the other variable -/
theorem char_parseval {q : ℕ} [NeZero q] (Y : DirichletCharacter ℂ q → ℂ) :
    ∑ u : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, conj (χ (u:ZMod q)) * Y χ‖^2 = q.totient * ∑ χ, ‖Y χ‖^2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have e1 (u : (ZMod q)ˣ) : ((‖∑ χ : DirichletCharacter ℂ q, conj (χ (u:ZMod q)) * Y χ‖ : ℂ))^2 =
      ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q,
        (Y χ * conj (Y χ')) * (χ' (u:ZMod q) * conj (χ (u:ZMod q))) := by
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro χ' _
    rw [map_mul, Complex.conj_conj]; ring
  simp_rw [e1]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, char_orth]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ χ]
  simp only [Finset.mem_univ, ite_true]
  rw [Complex.mul_conj']; ring

/-- mean square over reduced numerators of a character expansion -/
theorem unit_mean {q : ℕ} [NeZero q] (Y : DirichletCharacter ℂ q → ℂ) :
    ∑ h : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q,
      charCoefficient (fun u : (ZMod q)ˣ => ZMod.stdAddChar ((h:ZMod q)*(u:ZMod q))) χ * Y χ‖^2 ≤
      (q:ℝ)/q.totient * ∑ χ, ‖Y χ‖^2 := by
  classical
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  let x : ZMod q → ℂ := fun k => if hk : IsUnit k then
    (∑ χ : DirichletCharacter ℂ q, conj (χ k) * Y χ) / (q.totient:ℂ) else 0
  have hsumu (f : ZMod q → ℂ) : ∑ k : ZMod q, f k * x k =
      ∑ u : (ZMod q)ˣ, f (u:ZMod q) * ((∑ χ : DirichletCharacter ℂ q, conj (χ (u:ZMod q)) * Y χ) / (q.totient:ℂ)) := by
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ZMod q => IsUnit a) (fun k => f k * x k)]
    have hz : ∑ a ∈ Finset.univ.filter (fun a : ZMod q => ¬ IsUnit a), f a * x a = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have := (Finset.mem_filter.mp ha).2
      simp [x, this]
    rw [hz, add_zero]
    apply Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => (u:ZMod q))
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
    · intro u _ v _ h; exact Units.ext h
    · intro a ha
      obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp ha).2
      exact ⟨u, Finset.mem_univ _, rfl⟩
    · intro u _
      simp [x]
  have hexp (h : (ZMod q)ˣ) : ∑ χ : DirichletCharacter ℂ q,
      charCoefficient (fun u : (ZMod q)ˣ => ZMod.stdAddChar ((h:ZMod q)*(u:ZMod q))) χ * Y χ =
      ∑ k : ZMod q, ZMod.stdAddChar ((h:ZMod q)*k) * x k := by
    rw [hsumu]
    simp only [charCoefficient, div_mul_eq_mul_div, Finset.sum_mul, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro χ _
    ring
  simp_rw [hexp]
  have hle : ∑ h : (ZMod q)ˣ, ‖∑ k : ZMod q, ZMod.stdAddChar ((h:ZMod q)*k) * x k‖^2 ≤
      ∑ h : ZMod q, ‖∑ k : ZMod q, ZMod.stdAddChar (h*k) * x k‖^2 := by
    rw [← Finset.sum_image (s := Finset.univ) (g := fun u : (ZMod q)ˣ => (u:ZMod q))
      (f := fun h : ZMod q => ‖∑ k : ZMod q, ZMod.stdAddChar (h*k) * x k‖^2) (fun u _ v _ h => Units.ext h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  apply hle.trans
  rw [add_parseval]
  have hx2 : ∑ k : ZMod q, ‖x k‖^2 = (∑ u : (ZMod q)ˣ, ‖∑ χ : DirichletCharacter ℂ q, conj (χ (u:ZMod q)) * Y χ‖^2)/(q.totient:ℝ)^2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ZMod q => IsUnit a) (fun k => ‖x k‖^2)]
    have hz : ∑ a ∈ Finset.univ.filter (fun a : ZMod q => ¬ IsUnit a), ‖x a‖^2 = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have := (Finset.mem_filter.mp ha).2
      simp [x, this]
    rw [hz, add_zero, Finset.sum_div]
    symm
    apply Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => (u:ZMod q))
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
    · intro u _ v _ h; exact Units.ext h
    · intro a ha
      obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp ha).2
      exact ⟨u, Finset.mem_univ _, rfl⟩
    · intro u _
      simp [x, div_pow]
  rw [hx2, char_parseval]
  apply le_of_eq
  field_simp

theorem coefficient_scale {q : ℕ} [NeZero q] (h v : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) :
    charCoefficient (fun u : (ZMod q)ˣ => ZMod.stdAddChar ((h:ZMod q)*(v:ZMod q)*(u:ZMod q))) χ =
      χ (v:ZMod q) * charCoefficient (fun u : (ZMod q)ˣ => ZMod.stdAddChar ((h:ZMod q)*(u:ZMod q))) χ := by
  unfold charCoefficient
  rw [mul_div_assoc']
  congr 1
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft v)
  intro u
  have hone : χ (v:ZMod q) * conj (χ (v:ZMod q)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, χ.unit_norm_eq_one]; norm_num
  simp only [Equiv.coe_mulLeft, Units.val_mul, map_mul]
  rw [show (h:ZMod q)*((v:ZMod q)*(u:ZMod q)) = (h:ZMod q)*(v:ZMod q)*(u:ZMod q) by ring]
  linear_combination -(ZMod.stdAddChar ((h:ZMod q)*(v:ZMod q)*(u:ZMod q)) * conj (χ (u:ZMod q))) * hone

theorem zpt_scale {X b s : ℝ} (_hs : 0 < s) : (s:ℂ) * zpt X b = zpt (X/s) (s*b) := by
  unfold zpt
  push_cast
  field_simp

theorem zpt_ne {X : ℝ} (hX : 0 < X) (b : ℝ) : zpt X b ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [zpt_re] at this
  simp at this
  linarith

/-- twists by a character against the primitive one -/
theorem twist_close {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {X : ℝ} (hX : 1 ≤ X) (b : ℝ) :
    ‖sequenceTwist χ (arcDampedWeight (zpt X b)) - (if χ = 1 then (zpt X b)⁻¹ else 0) - pTw χ (zpt X b)‖ ≤ badMass q X := by
  have : NeZero χ.conductor := ⟨(conductor_pos χ).ne'⟩
  have hw (n : ℕ) : ‖arcDampedWeight (zpt X b) n‖ = ‖mangoldtWeight X n‖ := norm_arcDampedWeight X b n
  have hc := sequenceTwist_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hX _ hw
  rw [χ.changeLevel_primitiveCharacter] at hc
  have h₁ : χ = 1 ↔ χ.primitiveCharacter = 1 := by
    simpa only [χ.changeLevel_primitiveCharacter] using
      (DirichletCharacter.changeLevel_eq_one_iff (χ := χ.primitiveCharacter) χ.conductor_dvd_level)
  have hs : sequenceTwist χ.primitiveCharacter (arcDampedWeight (zpt X b)) = smoothedTwist χ.primitiveCharacter (zpt X b) := by
    simp only [sequenceTwist,smoothedTwist,arcDampedWeight,mul_assoc]
  have he : sequenceTwist χ (arcDampedWeight (zpt X b)) - (if χ = 1 then (zpt X b)⁻¹ else 0) - pTw χ (zpt X b) =
      sequenceTwist χ (arcDampedWeight (zpt X b)) - sequenceTwist χ.primitiveCharacter (arcDampedWeight (zpt X b)) := by
    rw [hs]
    change _ - _ - twistError χ.primitiveCharacter (zpt X b) = _
    rw [twistError]
    simp only [h₁]
    ring
  rw [he]
  exact hc

/-- smooth exponential sum over `a b` with multiplicative weight on `a` -/
noncomputable def TT {q : ℕ} [NeZero q] (N g : ℕ) (γ : ℕ → ℂ) (h : ZMod q) (z : ℂ) : ℂ :=
  ∑ a ∈ Finset.range (N+1), γ a * ∑' n : ℕ, ZMod.stdAddChar (h*(a:ZMod q)*(n:ZMod q)) * arcDampedWeight ((((g*a:ℕ):ℝ):ℂ)*z) n

noncomputable def mainC (N g : ℕ) (γ : ℕ → ℂ) : ℂ := ∑ a ∈ Finset.range (N+1), γ a / ((g*a:ℕ):ℂ)

/-- pointwise bound for the mean square over reduced numerators -/
theorem numerators_pointwise {q : ℕ} [NeZero q] (N g : ℕ) (hg : 0 < g) (γ : ℕ → ℂ) (h0 : γ 0 = 0) {X : ℝ}
    (hcop : ∀ a, γ a ≠ 0 → a.Coprime q ∧ ((g*a:ℕ):ℝ) ≤ X) (b : ℝ) {Bd : ℝ}
    (hBd : ∑ a ∈ Finset.range (N+1), ‖γ a‖ * badMass q (X/((g*a:ℕ):ℝ)) ≤ Bd) (hX : 1 ≤ X) :
    ∑ h : (ZMod q)ˣ, ‖TT N g γ (h:ZMod q) (zpt X b) - ((moebius q:ℤ):ℂ)/(q.totient:ℂ) * (mainC N g γ / zpt X b)‖^2 ≤
      4*((q:ℝ)/q.totient) * ∑ χ : DirichletCharacter ℂ q, ‖FF N g γ χ (zpt X b)‖^2 + 6*q*Bd^2 := by
  classical
  have hX0 : 0 < X := by linarith
  let z := zpt X b
  let c := fun (h : (ZMod q)ˣ) (χ : DirichletCharacter ℂ q) =>
    charCoefficient (fun u : (ZMod q)ˣ => ZMod.stdAddChar ((h:ZMod q)*(u:ZMod q))) χ
  let W := fun a : ℕ => arcDampedWeight ((((g*a:ℕ):ℝ):ℂ)*z)
  -- facts about a single a
  have hfac (a : ℕ) (hga : γ a ≠ 0) : 0 < a ∧ (0:ℝ) < ((g*a:ℕ):ℝ) ∧ 1 ≤ X/((g*a:ℕ):ℝ) ∧
      (((g*a:ℕ):ℝ):ℂ)*z = zpt (X/((g*a:ℕ):ℝ)) (((g*a:ℕ):ℝ)*b) := by
    have ha : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h] at hga; exact absurd h0 hga
      · exact h
    have hp : (0:ℝ) < ((g*a:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hg ha
    exact ⟨ha, hp, (one_le_div hp).mpr (hcop a hga).2, zpt_scale hp⟩
  let m := fun a : ℕ => badMass q (X/((g*a:ℕ):ℝ))
  have hm0 (a : ℕ) : 0 ≤ m a := tsum_nonneg fun n => by split_ifs <;> positivity [vonMangoldt_nonneg (n:=n)]
  have hBd0 : 0 ≤ Bd := (Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _) (hm0 a)).trans hBd
  -- expansion of each inner sum in characters
  have hexp (h : (ZMod q)ˣ) (a : ℕ) : ‖γ a * ((∑' n : ℕ, ZMod.stdAddChar ((h:ZMod q)*(a:ZMod q)*(n:ZMod q)) * W a n) -
      ∑ χ : DirichletCharacter ℂ q, c h χ * χ (a:ZMod q) * sequenceTwist χ (W a))‖ ≤ ‖γ a‖ * m a := by
    by_cases hga : γ a = 0
    · simp [hga]
    obtain ⟨ha, hp, hX', hz⟩ := hfac a hga
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    let v : (ZMod q)ˣ := ZMod.unitOfCoprime a (hcop a hga).1
    have hv : (v:ZMod q) = (a:ZMod q) := ZMod.coe_unitOfCoprime a _
    have hw (n : ℕ) : ‖W a n‖ = ‖mangoldtWeight (X/((g*a:ℕ):ℝ)) n‖ := by
      dsimp only [W]; rw [hz]; exact norm_arcDampedWeight _ _ n
    have hr := rational_expansion_error q (fun u => ZMod.stdAddChar ((h:ZMod q)*(a:ZMod q)*u))
      (fun u => by simp [ZMod.stdAddChar_apply]) hX' (W a) hw
    have hcoef (χ : DirichletCharacter ℂ q) : charCoefficient (fun u : (ZMod q)ˣ =>
        ZMod.stdAddChar ((h:ZMod q)*(a:ZMod q)*(u:ZMod q))) χ = c h χ * χ (a:ZMod q) := by
      rw [← hv, coefficient_scale, mul_comm]
    simp only [hcoef] at hr
    exact hr
  -- the twists
  let e := fun (χ : DirichletCharacter ℂ q) (a : ℕ) => γ a * (χ (a:ZMod q) * (sequenceTwist χ (W a) -
    (if χ = 1 then ((((g*a:ℕ):ℝ):ℂ)*z)⁻¹ else 0) - pTw χ ((((g*a:ℕ):ℝ):ℂ)*z)))
  have he (χ : DirichletCharacter ℂ q) (a : ℕ) : ‖e χ a‖ ≤ ‖γ a‖ * m a := by
    by_cases hga : γ a = 0
    · simp [e, hga]
    obtain ⟨ha, hp, hX', hz⟩ := hfac a hga
    dsimp only [e]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
    dsimp only [W]
    rw [hz]
    exact twist_close χ hX' _
  let Y := fun χ : DirichletCharacter ℂ q => FF N g γ χ z + ∑ a ∈ Finset.range (N+1), e χ a
  have hY (χ : DirichletCharacter ℂ q) : ∑ a ∈ Finset.range (N+1), γ a * (χ (a:ZMod q) * sequenceTwist χ (W a)) =
      Y χ + if χ = 1 then mainC N g γ / z else 0 := by
    have hmain : (if χ = 1 then mainC N g γ / z else 0) = ∑ a ∈ Finset.range (N+1),
        γ a * (χ (a:ZMod q) * (if χ = 1 then ((((g*a:ℕ):ℝ):ℂ)*z)⁻¹ else 0)) := by
      by_cases hχ : χ = 1
      · simp only [hχ, ite_true]
        rw [mainC, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a _
        by_cases hga : γ a = 0
        · simp [hga]
        have hu : IsUnit (a:ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr (hcop a hga).1
        rw [MulChar.one_apply hu, mul_inv]
        push_cast
        field_simp
      · simp [hχ]
    rw [hmain]
    dsimp only [Y, FF, e]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hc1 (h : (ZMod q)ˣ) : c h 1 = ((moebius q:ℤ):ℂ)/(q.totient:ℂ) := by
    have hp := rationalAdditive_principal q (h:ZMod q).val ((ZMod.isUnit_iff_coprime _ _).mp (by
      rw [ZMod.natCast_zmod_val]; exact h.isUnit))
    dsimp only [c]
    rw [← hp]
    congr 1
    ext u
    simp only [rationalAdditivePhase, ZMod.natCast_zmod_val]
  have hmainid (h : (ZMod q)ˣ) : TT N g γ (h:ZMod q) z - ((moebius q:ℤ):ℂ)/(q.totient:ℂ) * (mainC N g γ / z) =
      (∑ a ∈ Finset.range (N+1), γ a * ((∑' n : ℕ, ZMod.stdAddChar ((h:ZMod q)*(a:ZMod q)*(n:ZMod q)) * W a n) -
        ∑ χ : DirichletCharacter ℂ q, c h χ * χ (a:ZMod q) * sequenceTwist χ (W a))) + ∑ χ, c h χ * Y χ := by
    have h1 : ∑ a ∈ Finset.range (N+1), γ a * ∑ χ : DirichletCharacter ℂ q, c h χ * χ (a:ZMod q) * sequenceTwist χ (W a) =
        ∑ χ, c h χ * Y χ + ((moebius q:ℤ):ℂ)/(q.totient:ℂ) * (mainC N g γ / z) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 (χ : DirichletCharacter ℂ q) : ∑ a ∈ Finset.range (N+1), γ a * (c h χ * χ (a:ZMod q) * sequenceTwist χ (W a)) =
          c h χ * Y χ + (if χ = 1 then c h χ * (mainC N g γ / z) else 0) := by
        have := congrArg (fun x => c h χ * x) (hY χ)
        simp only [Finset.mul_sum, mul_add, mul_ite, mul_zero] at this
        rw [← this]
        apply Finset.sum_congr rfl
        intro a _
        ring
      simp_rw [h2]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (1 : DirichletCharacter ℂ q)]
      simp only [Finset.mem_univ, ite_true, hc1]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, h1]
    unfold TT
    ring
  have hpt (h : (ZMod q)ˣ) : ‖TT N g γ (h:ZMod q) z - ((moebius q:ℤ):ℂ)/(q.totient:ℂ) * (mainC N g γ / z)‖^2 ≤
      2*Bd^2 + 2*‖∑ χ, c h χ * Y χ‖^2 := by
    rw [hmainid]
    have h1 := norm_add_le (∑ a ∈ Finset.range (N+1), γ a * ((∑' n : ℕ, ZMod.stdAddChar ((h:ZMod q)*(a:ZMod q)*(n:ZMod q)) * W a n) -
        ∑ χ : DirichletCharacter ℂ q, c h χ * χ (a:ZMod q) * sequenceTwist χ (W a))) (∑ χ, c h χ * Y χ)
    have h2 := ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a (_ : a ∈ Finset.range (N+1)) => hexp h a)).trans hBd
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans (add_le_add h2 le_rfl)) 2
    nlinarith only [h3, sq_nonneg (Bd - ‖∑ χ, c h χ * Y χ‖)]
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφq : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hYb (χ : DirichletCharacter ℂ q) : ‖Y χ‖^2 ≤ 2*‖FF N g γ χ z‖^2 + 2*Bd^2 := by
    have h1 := norm_add_le (FF N g γ χ z) (∑ a ∈ Finset.range (N+1), e χ a)
    have h2 := ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a (_ : a ∈ Finset.range (N+1)) => he χ a)).trans hBd
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans (add_le_add le_rfl h2)) 2
    nlinarith only [h3, sq_nonneg (Bd - ‖FF N g γ χ z‖)]
  have hcardχ : (Fintype.card (DirichletCharacter ℂ q) : ℝ) = q.totient := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hcardu : (Fintype.card (ZMod q)ˣ : ℝ) = q.totient := by rw [ZMod.card_units_eq_totient]
  have hsumY : ∑ χ, ‖Y χ‖^2 ≤ 2*(∑ χ : DirichletCharacter ℂ q, ‖FF N g γ χ z‖^2) + q.totient*(2*Bd^2) := by
    apply (Finset.sum_le_sum fun χ (_ : χ ∈ Finset.univ) => hYb χ).trans
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardχ]
  calc
    _ ≤ ∑ h : (ZMod q)ˣ, (2*Bd^2 + 2*‖∑ χ, c h χ * Y χ‖^2) := Finset.sum_le_sum fun h _ => hpt h
    _ = q.totient*(2*Bd^2) + 2*∑ h : (ZMod q)ˣ, ‖∑ χ, c h χ * Y χ‖^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardu, ← Finset.mul_sum]
    _ ≤ q.totient*(2*Bd^2) + 2*((q:ℝ)/q.totient * ∑ χ, ‖Y χ‖^2) := by
      have := unit_mean Y
      gcongr
    _ ≤ q.totient*(2*Bd^2) + 2*((q:ℝ)/q.totient * (2*(∑ χ : DirichletCharacter ℂ q, ‖FF N g γ χ z‖^2) + q.totient*(2*Bd^2))) := by gcongr
    _ = 4*((q:ℝ)/q.totient) * ∑ χ : DirichletCharacter ℂ q, ‖FF N g γ χ z‖^2 + (2*q.totient + 4*q)*Bd^2 := by
      have hqφ : (q:ℝ)/q.totient*q.totient = q := div_mul_cancel₀ _ hφ.ne'
      linear_combination (4*Bd^2)*hqφ
    _ ≤ _ := by
      have : (2*(q.totient:ℝ) + 4*q)*Bd^2 ≤ 6*q*Bd^2 := by nlinarith [sq_nonneg Bd]
      linarith

end HalfW

end

section

namespace HalfW

open Finset Filter

theorem divisorPower (K : ℕ) (_hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ^ K ≤ C * n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) K
    (by norm_num : (1 : ℝ) < 2)).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.mp hl
  let c : ℝ := (2 : ℝ) ^ K * ((E : ℝ) + 1) ^ K
  have hc : 1 ≤ c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E]))
  have small (e : ℕ) : ((e : ℝ) + 1) ^ K ≤ c * (2 : ℝ) ^ e := by
    by_cases h : e ≤ E
    · calc
        ((e : ℝ) + 1) ^ K ≤ ((E : ℝ) + 1) ^ K := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast Nat.add_le_add_right h 1) K
        _ ≤ c := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        _ ≤ c * (2 : ℝ) ^ e := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    · have he := hE e (by omega)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at he
      have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (by omega : 1 ≤ e)
      have h2e : (e : ℝ) + 1 ≤ 2 * (e : ℝ) := by linarith
      have hE1 : (1 : ℝ) ≤ ((E : ℝ) + 1) ^ K :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E])
      calc
        ((e : ℝ) + 1) ^ K ≤ (2 * (e : ℝ)) ^ K := pow_le_pow_left₀ (by positivity) h2e K
        _ = (2 : ℝ) ^ K * (e : ℝ) ^ K := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ c * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) hE1) (by positivity)
  let P : ℕ := 2 ^ K
  refine ⟨c ^ P, one_le_pow₀ hc, ?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p)) = n := by
    exact_mod_cast (by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n)
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℝ) + 1) ^ K ≤ (if p < P then c else 1) * (p : ℝ) ^ (n.factorization p) := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ, (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
        intro e
        induction e with
        | zero => norm_num
        | succ e ih =>
          push_cast
          rw [pow_succ]
          linarith [show (0 : ℝ) ≤ e by positivity]
      calc
        _ ≤ ((2 : ℝ) ^ n.factorization p) ^ K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2 : ℝ) ^ K) ^ n.factorization p := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (show 2 ^ K ≤ p by omega)) _
  have hcount : ((n.primeFactors.filter (· < P)).card) ≤ P := by
    have : n.primeFactors.filter (· < P) ⊆ range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p < P then c else 1) ≤ c ^ P := by
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne', Nat.cast_prod, ← prod_pow]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < P then c else 1) * (p : ℝ) ^ (n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by
      rw [prod_mul_distrib, hprod]
      exact mul_le_mul_of_nonneg_right hfactor (by positivity)

end HalfW

end

section

namespace HalfW

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression GoldbachDensityCircle WindowL2 ArithmeticFunction
open scoped Topology Interval ENNReal ComplexConjugate

/-- the smooth sum with explicit exponentials -/
noncomputable def TTn (d N g : ℕ) (γ : ℕ → ℂ) (h : ℕ) (z : ℂ) : ℂ :=
  ∑ a ∈ Finset.range (N+1), γ a * ∑' m : ℕ, Complex.exp (2*Real.pi*I*((h*a*m : ℕ):ℂ)/(d:ℂ)) *
    arcDampedWeight ((((g*a:ℕ):ℝ):ℂ)*z) m

theorem std_nat {d : ℕ} [NeZero d] (j : ℕ) : (ZMod.stdAddChar ((j:ℕ):ZMod d) : ℂ) = Complex.exp (2*Real.pi*I*(j:ℂ)/(d:ℂ)) := by
  have h := ZMod.stdAddChar_coe (N := d) (j:ℤ)
  rw [Int.cast_natCast] at h
  rw [h]; push_cast; ring_nf

theorem TTn_eq {d : ℕ} [NeZero d] (N g : ℕ) (γ : ℕ → ℂ) (h : ℕ) (z : ℂ) : TTn d N g γ h z = TT N g γ (h:ZMod d) z := by
  have hm (a m : ℕ) : Complex.exp (2*Real.pi*I*((h*a*m : ℕ):ℂ)/(d:ℂ)) =
      ZMod.stdAddChar ((h:ZMod d)*(a:ZMod d)*(m:ZMod d)) := by
    have e := std_nat (d := d) (h*a*m)
    rw [Nat.cast_mul, Nat.cast_mul] at e
    exact e.symm
  unfold TTn TT
  simp only [hm]

theorem sum_range_periodic {d : ℕ} (F : ZMod d → ℝ≥0∞) (g : ℕ) :
    ∑ h ∈ Finset.range (d*g), F (h:ZMod d) = g * ∑ h ∈ Finset.range d, F (h:ZMod d) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have : ∀ i, F ((d*g+i:ℕ):ZMod d) = F (i:ZMod d) := fun i =>
      congrArg F (by rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add])
    simp only [this]
    push_cast; ring

theorem sum_lifts {d : ℕ} [NeZero d] (F : ZMod d → ℝ≥0∞) (g : ℕ) :
    ∑ h ∈ (Finset.range (d*g)).filter (fun h => h.Coprime (d*g)), F (h:ZMod d) ≤
      g * ∑ u : (ZMod d)ˣ, F (u:ZMod d) := by
  classical
  let G : ZMod d → ℝ≥0∞ := fun x => if IsUnit x then F x else 0
  have h1 : ∑ h ∈ (Finset.range (d*g)).filter (fun h => h.Coprime (d*g)), F (h:ZMod d) ≤
      ∑ h ∈ Finset.range (d*g), G (h:ZMod d) := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro h _
    split_ifs with hc
    · have : IsUnit (h:ZMod d) := (ZMod.isUnit_iff_coprime h d).mpr (Nat.Coprime.coprime_mul_right_right hc)
      simp [G, this]
    · exact zero_le
  apply h1.trans
  rw [sum_range_periodic]
  gcongr
  have h2 : ∑ h ∈ Finset.range d, G (h:ZMod d) = ∑ x : ZMod d, G x := by
    apply Finset.sum_bij (fun (h : ℕ) _ => (h:ZMod d))
    · intro h _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have := (ZMod.natCast_eq_natCast_iff' a b d).mp hab
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp ha), Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] at this
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), by simp⟩
    · intro h _; rfl
  rw [h2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ZMod d => IsUnit a) G]
  have hz : ∑ a ∈ Finset.univ.filter (fun a : ZMod d => ¬ IsUnit a), G a = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have := (Finset.mem_filter.mp ha).2
    simp [G, this]
  rw [hz, add_zero]
  apply le_of_eq
  symm
  apply Finset.sum_bij (fun (u : (ZMod d)ˣ) _ => (u:ZMod d))
  · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
  · intro u _ v _ h; exact Units.ext h
  · intro a ha
    obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨u, Finset.mem_univ _, rfl⟩
  · intro u _; simp [G]

/-- restriction of the coefficients to the indices with given gcd with the modulus -/
noncomputable def gam (q g : ℕ) (β : ℕ → ℂ) (a : ℕ) : ℂ := if a.Coprime (q/g) then β (g*a) else 0

theorem gcd_split {q N : ℕ} (hq : 0 < q) (f : ℕ → ℂ) (h0 : f 0 = 0) (hN : ∀ a, N < a → f a = 0) :
    ∑ a ∈ Finset.range (N+1), f a =
      ∑ g ∈ q.divisors, ∑ a ∈ Finset.range (N/g+1), if a.Coprime (q/g) then f (g*a) else 0 := by
  classical
  have h1 : ∑ a ∈ Finset.range (N+1), f a = ∑ g ∈ q.divisors, ∑ a ∈ (Finset.range (N+1)).filter (fun a => a.gcd q = g), f a := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro a _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a q, hq.ne'⟩
  rw [h1]
  apply Finset.sum_congr rfl
  intro g hg
  have hgq : g ∣ q := (Nat.mem_divisors.mp hg).1
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgq hq
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun a _ => g*a)
  · intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    have hle : a ≤ N/g := Nat.le_of_lt_succ (Finset.mem_range.mp ha1)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
    · calc g*a ≤ g*(N/g) := Nat.mul_le_mul_left g hle
        _ ≤ N := Nat.mul_div_le N g
    · obtain ⟨k, hk⟩ := hgq
      have hkq : q/g = k := by rw [hk]; exact Nat.mul_div_cancel_left k hg0
      rw [hkq] at ha2
      rw [hk, Nat.gcd_mul_left, ha2, mul_one]
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hg0 hab
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    have hgb : g ∣ b := hb2 ▸ Nat.gcd_dvd_left b q
    obtain ⟨a, rfl⟩ := hgb
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩, rfl⟩
    · exact (Nat.le_div_iff_mul_le hg0).mpr (by
        have := Nat.le_of_lt_succ (Finset.mem_range.mp hb1); linarith [mul_comm g a])
    · obtain ⟨k, hk⟩ := hgq
      have hkq : q/g = k := by rw [hk]; exact Nat.mul_div_cancel_left k hg0
      rw [hk, Nat.gcd_mul_left] at hb2
      rw [hkq]
      exact Nat.eq_of_mul_eq_mul_left hg0 (by rw [hb2, mul_one])
  · intro a _; rfl

theorem TTn_split {q N : ℕ} (hq : 0 < q) (β : ℕ → ℂ) (h0 : β 0 = 0) (hN : ∀ a, N < a → β a = 0) (h : ℕ) (z : ℂ) :
    TTn q N 1 β h z = ∑ g ∈ q.divisors, TTn (q/g) (N/g) g (gam q g β) h z := by
  unfold TTn
  rw [gcd_split hq (fun a => β a * ∑' m : ℕ, Complex.exp (2*Real.pi*I*((h*a*m : ℕ):ℂ)/(q:ℂ)) *
    arcDampedWeight ((((1*a:ℕ):ℝ):ℂ)*z) m) (by simp [h0]) (fun a ha => by simp [hN a ha])]
  apply Finset.sum_congr rfl
  intro g hg
  have hgq : g ∣ q := (Nat.mem_divisors.mp hg).1
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgq hq
  apply Finset.sum_congr rfl
  intro a _
  unfold gam
  split_ifs with hc
  · obtain ⟨k, hk⟩ := hgq
    have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; omega
    have hkq : q/g = k := by rw [hk]; exact Nat.mul_div_cancel_left k hg0
    have hgc : (g:ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk0
    have hexp (m : ℕ) : 2*(Real.pi:ℂ)*I*((h*(g*a)*m : ℕ):ℂ)/(q:ℂ) = 2*(Real.pi:ℂ)*I*((h*a*m : ℕ):ℂ)/((q/g:ℕ):ℂ) := by
      rw [hkq, hk]; push_cast; field_simp
    refine congrArg (fun x => β (g*a) * x) (tsum_congr fun m => ?_)
    rw [one_mul, hexp m]
  · rw [zero_mul]

/-- arithmetic amplitude of the main term -/
noncomputable def Dq (q N : ℕ) (β : ℕ → ℂ) : ℂ :=
  ∑ g ∈ q.divisors, ((moebius (q/g):ℤ):ℂ)/((q/g).totient:ℂ) * mainC (N/g) g (gam q g β)

theorem harm_bound (N : ℕ) : ∑ a ∈ Finset.range (N+1), (a:ℝ)⁻¹ ≤ 1 + Real.log (N+1) := by
  have h := harmonic_le_one_add_log N
  have e : (harmonic N : ℝ) = ∑ a ∈ Finset.range (N+1), (a:ℝ)⁻¹ := by
    rw [Finset.sum_range_succ', harmonic]
    push_cast
    simp
  rw [← e]
  apply h.trans
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : Real.log N ≤ Real.log (N+1) := Real.log_le_log (by exact_mod_cast hN) (by linarith)
    linarith

theorem gam_norm (q g : ℕ) {β : ℕ → ℂ} {τ : ℝ} (hτ : 0 ≤ τ) (hβ : ∀ a, ‖β a‖ ≤ τ) (a : ℕ) : ‖gam q g β a‖ ≤ τ := by
  unfold gam; split_ifs
  · exact hβ _
  · simpa using hτ

theorem TTn_continuous (d N g : ℕ) (γ : ℕ → ℂ) (h : ℕ) {X : ℝ}
    (hγ : ∀ a, γ a ≠ 0 → (0:ℝ) < ((g*a:ℕ):ℝ) ∧ ((g*a:ℕ):ℝ) ≤ X) : Continuous (fun b => TTn d N g γ h (zpt X b)) := by
  unfold TTn
  refine continuous_finsetSum _ fun a _ => ?_
  by_cases hga : γ a = 0
  · simp only [hga, zero_mul]; exact continuous_const
  obtain ⟨hp, hle⟩ := hγ a hga
  refine continuous_const.mul ?_
  have hterm (m : ℕ) : Continuous (fun b => Complex.exp (2*Real.pi*I*((h*a*m : ℕ):ℂ)/(d:ℂ)) *
      arcDampedWeight ((((g*a:ℕ):ℝ):ℂ)*zpt X b) m) := by
    refine continuous_const.mul ?_
    unfold arcDampedWeight
    exact continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul (zpt_continuous X)).mul continuous_const).neg)
  refine continuous_tsum hterm (u := fun m => ‖mangoldtWeight (X/((g*a:ℕ):ℝ)) m‖)
    (mangoldtWeight_summable ((one_le_div hp).mpr hle)) fun m b => ?_
  rw [norm_mul, zpt_scale hp]
  have e1 : ‖Complex.exp (2*Real.pi*I*((h*a*m : ℕ):ℂ)/(d:ℂ))‖ = 1 := by
    rw [show 2*(Real.pi:ℂ)*I*((h*a*m : ℕ):ℂ)/(d:ℂ) = ((2*Real.pi*((h*a*m : ℕ):ℝ)/(d:ℝ) : ℝ):ℂ)*I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [e1, one_mul]
  exact (norm_arcDampedWeight _ _ m).le

set_option maxHeartbeats 4000000 in
/-- Smooth mean square around all reduced fractions with a given denominator. -/
theorem smooth_energy (hGRH : GRHyp) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y τ : ℝ) (q N : ℕ) (β : ℕ → ℂ), 1 ≤ X → 1 ≤ X*Y → Y ≤ 1 → 0 < q → (q:ℝ) ≤ X → (N:ℝ)^2 ≤ X →
      0 ≤ τ → β 0 = 0 → (∀ a, N < a → β a = 0) → (∀ a, ‖β a‖ ≤ τ) →
      ∫⁻ b in Icc (-Y) Y, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
        ENNReal.ofReal (‖TTn q N 1 β h (zpt X b) - Dq q N β / zpt X b‖^2) ≤
      ENNReal.ofReal (C * (q.divisors.card:ℝ)^2 * τ^2 * X^(1+6*η) * ((N+q)*Y)) := by
  classical
  obtain ⟨K, hK, hlogp⟩ := log_power hη
  obtain ⟨T, hT, htot⟩ := totient_ratio_bound hη
  have hrc := rayC_pos hη
  refine ⟨8192*T*rayC η*K^2 + 48*K^2, by positivity, ?_⟩
  intro X Y τ q N β hX hXY hY1 hq hqX hNX hτ hβ0 hβN hβ
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := (mul_pos_iff_of_pos_left hX0).mp (by linarith)
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hNX' : (N:ℝ) ≤ X := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h]; simpa using hX0.le
    · have : (1:ℝ) ≤ N := by exact_mod_cast h
      nlinarith
  let L := (Real.log X + 6)^2
  have hL36 : 1 ≤ L := by dsimp [L]; nlinarith
  have hLK : L ≤ K * X^η := hlogp X hX
  let Hs := (Finset.range q).filter (fun h => h.Coprime q)
  let F := fun (g h : ℕ) (b : ℝ) => TTn (q/g) (N/g) g (gam q g β) h (zpt X b) -
    ((moebius (q/g):ℤ):ℂ)/((q/g).totient:ℂ) * (mainC (N/g) g (gam q g β) / zpt X b)
  have hsplit (h : ℕ) (b : ℝ) : TTn q N 1 β h (zpt X b) - Dq q N β / zpt X b = ∑ g ∈ q.divisors, F g h b := by
    dsimp only [F]
    rw [TTn_split hq β hβ0 hβN, Dq, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro g _
    rw [mul_div_assoc]
  let dv := (q.divisors.card : ℝ)
  have hdv : 0 ≤ dv := Nat.cast_nonneg _
  have hCS (h : ℕ) (b : ℝ) : ENNReal.ofReal (‖TTn q N 1 β h (zpt X b) - Dq q N β / zpt X b‖^2) ≤
      ENNReal.ofReal dv * ∑ g ∈ q.divisors, ENNReal.ofReal (‖F g h b‖^2) := by
    rw [hsplit, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ← ENNReal.ofReal_mul hdv]
    apply ENNReal.ofReal_le_ofReal
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le q.divisors (fun g => F g h b)) 2
    exact h1.trans (by simpa [dv] using sq_sum_le_card_mul_sum_sq (s := q.divisors) (f := fun g => ‖F g h b‖))
  -- one value of the gcd
  let Bd := N*τ*(2*L)*2
  let M := 4*T*X^η*(256*((N+q)*(τ^2*(1+Real.log (N+1)))*rayC η*(8*L))*X^(1+2*η)*Y) + 6*q*(N*τ*(2*L))^2*(2*Y)
  have hLN : 0 ≤ Real.log ((N:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hgroup (g : ℕ) (hg : g ∈ q.divisors) :
      ∫⁻ b in Icc (-Y) Y, ∑ h ∈ Hs, ENNReal.ofReal (‖F g h b‖^2) ≤ ENNReal.ofReal M := by
    have hgq : g ∣ q := (Nat.mem_divisors.mp hg).1
    have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgq hq
    have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg0
    obtain ⟨d, hd⟩ := hgq
    have hdq : q/g = d := by rw [hd]; exact Nat.mul_div_cancel_left d hg0
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h, mul_zero] at hd; omega
      · exact h
    have : NeZero d := ⟨hd0.ne'⟩
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd0
    have hqgd : (q:ℝ) = g*d := by rw [hd]; push_cast; ring
    have hdX : (d:ℝ) ≤ X := by
      have : (d:ℝ) ≤ q := by rw [hqgd]; exact le_mul_of_one_le_left (by linarith) hg1
      linarith
    let γ := gam q g β
    have hγ0 : γ 0 = 0 := by
      dsimp only [γ, gam]; split_ifs
      · simpa using hβ0
      · rfl
    have hγn (a : ℕ) : ‖γ a‖ ≤ τ := gam_norm q g hτ hβ a
    have hcop (a : ℕ) (ha : γ a ≠ 0) : a.Coprime d ∧ ((g*a:ℕ):ℝ) ≤ X := by
      dsimp only [γ, gam] at ha
      split_ifs at ha with hc
      · refine ⟨hdq ▸ hc, ?_⟩
        have : g*a ≤ N := by
          by_contra hlt
          exact ha (hβN _ (not_le.mp hlt))
        exact le_trans (by exact_mod_cast this) hNX'
      · exact absurd rfl ha
    have hbm (a : ℕ) (ha : γ a ≠ 0) : badMass d (X/((g*a:ℕ):ℝ)) ≤ 2*L := by
      have ha0 : 0 < a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · rw [h] at ha; exact absurd hγ0 ha
        · exact h
      have hp : (1:ℝ) ≤ ((g*a:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hg0 ha0
      have hx1 : 1 ≤ X/((g*a:ℕ):ℝ) := (one_le_div (by linarith)).mpr (hcop a ha).2
      have hb := badMass_bound d hx1
      have hl1 : Real.log (X/((g*a:ℕ):ℝ)) ≤ Real.log X :=
        Real.log_le_log (by linarith) (div_le_self hX0.le hp)
      have hl0 : 0 ≤ Real.log (X/((g*a:ℕ):ℝ)) := Real.log_nonneg hx1
      have hld : Real.log d ≤ Real.log X := Real.log_le_log (by linarith) hdX
      have hld0 : 0 ≤ Real.log d := Real.log_nonneg hd1
      have hl2 := Real.log_two_gt_d9
      apply hb.trans
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have a1 : Real.log d*(Real.log (X/((g*a:ℕ):ℝ))+1) ≤ (Real.log X+6)*(Real.log X+6) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      dsimp only [L]
      nlinarith only [a1, hl2, sq_nonneg (Real.log X+6)]
    have hBd : ∑ a ∈ Finset.range (N/g+1), ‖γ a‖ * badMass d (X/((g*a:ℕ):ℝ)) ≤ N*τ*(2*L) := by
      have hterm (a : ℕ) : ‖γ a‖ * badMass d (X/((g*a:ℕ):ℝ)) ≤ if a = 0 then 0 else τ*(2*L) := by
        by_cases ha : γ a = 0
        · rw [ha, norm_zero, zero_mul]; split_ifs <;> positivity
        · have ha0 : a ≠ 0 := by rintro rfl; exact ha hγ0
          rw [ite_eq_right ha0]
          exact mul_le_mul (hγn a) (hbm a ha)
            (tsum_nonneg fun n => by split_ifs <;> positivity [vonMangoldt_nonneg (n:=n)]) hτ
      apply (Finset.sum_le_sum fun a _ => hterm a).trans
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ite_false, ite_true, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : ((N/g:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N g
      have hp : 0 ≤ τ*(2*L) := by positivity
      calc
        _ ≤ (N:ℝ)*(τ*(2*L)) := mul_le_mul_of_nonneg_right this hp
        _ = _ := by ring
    have hptw (b : ℝ) : ∑ h ∈ Hs, ENNReal.ofReal (‖F g h b‖^2) ≤
        ENNReal.ofReal (g*(4*((d:ℝ)/d.totient))) * ∑ χ : DirichletCharacter ℂ d, ENNReal.ofReal (‖FF (N/g) g γ χ (zpt X b)‖^2) +
          ENNReal.ofReal (g*(6*d*(N*τ*(2*L))^2)) := by
      have hn := numerators_pointwise (q := d) (N/g) g hg0 γ hγ0 hcop b hBd hX
      let Φ : ZMod d → ℝ≥0∞ := fun x => ENNReal.ofReal (‖TT (N/g) g γ x (zpt X b) -
        ((moebius d:ℤ):ℂ)/(d.totient:ℂ) * (mainC (N/g) g γ / zpt X b)‖^2)
      have hFh (h : ℕ) : ENNReal.ofReal (‖F g h b‖^2) = Φ (h:ZMod d) := by
        dsimp only [F, Φ]
        rw [hdq, TTn_eq]
      have hHs : Hs = (Finset.range (d*g)).filter (fun h => h.Coprime (d*g)) := by
        dsimp only [Hs]; rw [hd, mul_comm g d]
      rw [hHs]
      simp only [hFh]
      apply (sum_lifts Φ g).trans
      dsimp only [Φ]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (g:ℝ)*(4*((d:ℝ)/d.totient) * ∑ χ : DirichletCharacter ℂ d, ‖FF (N/g) g γ χ (zpt X b)‖^2 + 6*d*(N*τ*(2*L))^2) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
        _ = _ := by ring
    apply (lintegral_mono hptw).trans
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const,
      Real.volume_Icc]
    have hline := char_line_energy hGRH (q := d) (N/g) g hg0 γ hγ0 hη hη' hX hXY
    apply (add_le_add (mul_le_mul_right hline _) le_rfl).trans
    have hS : ∑ a ∈ Finset.range (N/g+1), ‖γ a‖^2 * ((g*a:ℕ):ℝ)^(-(2*(1/2+η))) ≤ τ^2*(1+Real.log (N+1))/g := by
      have hterm (a : ℕ) : ‖γ a‖^2 * ((g*a:ℕ):ℝ)^(-(2*(1/2+η))) ≤ τ^2/g*(a:ℝ)⁻¹ := by
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · simp [hγ0]
        · have hp : (1:ℝ) ≤ ((g*a:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hg0 ha
          have h1 : ((g*a:ℕ):ℝ)^(-(2*(1/2+η))) ≤ ((g*a:ℕ):ℝ)^(-1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hp (by linarith)
          rw [Real.rpow_neg_one] at h1
          have h2 := pow_le_pow_left₀ (norm_nonneg _) (hγn a) 2
          calc
            _ ≤ τ^2*(((g*a:ℕ):ℝ))⁻¹ := mul_le_mul h2 h1 (by positivity) (sq_nonneg τ)
            _ = _ := by push_cast; rw [mul_inv]; ring
      apply (Finset.sum_le_sum fun a _ => hterm a).trans
      rw [← Finset.mul_sum]
      have h1 := harm_bound (N/g)
      have h2 : Real.log (((N/g:ℕ):ℝ)+1) ≤ Real.log (N+1) := by
        apply Real.log_le_log (by positivity)
        have : ((N/g:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N g
        linarith
      calc
        _ ≤ τ^2/g*(1+Real.log (N+1)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    have hlogb : Real.log (d*(2+64*(X*Y)))^2+1 ≤ 8*L := by
      have hlog : Real.log (d*(2+64*(X*Y))) ≤ 2*(Real.log X+6) - 1 := by
        have h1 : (d:ℝ)*(2+64*(X*Y)) ≤ X*(66*X) := by
          have : X*Y ≤ X := mul_le_of_le_one_right hX0.le hY1
          apply mul_le_mul hdX (by linarith) (by positivity) hX0.le
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul hX0.ne' (by positivity), Real.log_mul (by norm_num) hX0.ne'] at h2
        have h66 : Real.log 66 ≤ 11 := by
          have := Real.log_le_log (by norm_num : (0:ℝ) < 66) (show (66:ℝ) ≤ 2^7 by norm_num)
          rw [Real.log_pow] at this
          have hl2 := Real.log_two_lt_d9
          push_cast at this
          linarith
        linarith
      have hl0 : 0 ≤ Real.log (d*(2+64*(X*Y))) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hd1 (by linarith))
      have := pow_le_pow_left₀ hl0 hlog 2
      dsimp only [L]
      nlinarith only [this, hlX]
    have hdφ : (d:ℝ)/d.totient ≤ T*X^η :=
      (htot d hd0).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hdX hη.le) hT.le)
    have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd0
    have hS0 : 0 ≤ ∑ a ∈ Finset.range (N/g+1), ‖γ a‖^2 * ((g*a:ℕ):ℝ)^(-(2*(1/2+η))) :=
      Finset.sum_nonneg fun a _ => by positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by
      apply mul_nonneg (by positivity); linarith)]
    apply ENNReal.ofReal_le_ofReal
    have hNg : ((N/g:ℕ):ℝ) + d ≤ N + q := by
      have h1 : ((N/g:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N g
      have h2 : (d:ℝ) ≤ q := by rw [hqgd]; exact le_mul_of_one_le_left (by linarith) hg1
      linarith
    dsimp only [M]
    apply add_le_add
    · calc
        _ ≤ g*(4*(T*X^η)) * (256*((N+q)*(τ^2*(1+Real.log (N+1))/g)*rayC η*(8*L))*X^(1+2*η)*Y) := by gcongr
        _ = _ := by field_simp
    · rw [hqgd]
      apply le_of_eq; ring
  -- assembling
  calc
    _ ≤ ∫⁻ b in Icc (-Y) Y, ENNReal.ofReal dv * ∑ g ∈ q.divisors, ∑ h ∈ Hs, ENNReal.ofReal (‖F g h b‖^2) := by
      apply lintegral_mono
      intro b
      dsimp only
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun h _ => hCS h b
    _ = ENNReal.ofReal dv * ∫⁻ b in Icc (-Y) Y, ∑ g ∈ q.divisors, ∑ h ∈ Hs, ENNReal.ofReal (‖F g h b‖^2) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal dv * ∑ g ∈ q.divisors, ∫⁻ b in Icc (-Y) Y, ∑ h ∈ Hs, ENNReal.ofReal (‖F g h b‖^2) := by
      rw [lintegral_finsetSum']
      intro g hg
      apply Finset.aemeasurable_fun_sum
      intro h _
      have hgq : g ∣ q := (Nat.mem_divisors.mp hg).1
      have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgq hq
      have hTc : Continuous (fun b => TTn (q/g) (N/g) g (gam q g β) h (zpt X b)) := by
        refine TTn_continuous _ _ _ _ _ fun a hga => ?_
        have ha : 0 < a := by
          rcases Nat.eq_zero_or_pos a with h | h
          · exfalso; apply hga; rw [h, gam]; split_ifs
            · simpa using hβ0
            · rfl
          · exact h
        refine ⟨by exact_mod_cast Nat.mul_pos hg0 ha, ?_⟩
        have : g*a ≤ N := by
          by_contra hlt
          apply hga
          unfold gam; split_ifs
          · exact hβN _ (not_le.mp hlt)
          · rfl
        exact le_trans (by exact_mod_cast this) hNX'
      have hFc : Continuous (F g h) := hTc.sub (continuous_const.mul
        (continuous_const.div (zpt_continuous X) (zpt_ne hX0)))
      exact (ENNReal.continuous_ofReal.comp (hFc.norm.pow 2)).aemeasurable
    _ ≤ ENNReal.ofReal dv * ∑ g ∈ q.divisors, ENNReal.ofReal M := by
      gcongr with g hg
      exact hgroup g hg
    _ = ENNReal.ofReal (dv^2*M) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hdv]
      congr 1; dsimp only [dv]; ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hP : 0 ≤ X^(1+6*η) := Real.rpow_nonneg hX0.le _
      have hLN1 : 1+Real.log (N+1) ≤ L := by
        have : Real.log ((N:ℝ)+1) ≤ Real.log X + 1 := by
          have h1 : (N:ℝ)+1 ≤ 2*X := by linarith
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_mul (by norm_num) hX0.ne'] at h2
          have := Real.log_two_lt_d9
          linarith
        dsimp only [L]; nlinarith
      have hL2 : L^2 ≤ K^2*X^(2*η) := by
        have := pow_le_pow_left₀ (by linarith) hLK 2
        rwa [mul_pow, ← Real.rpow_natCast (X^η) 2, ← Real.rpow_mul hX0.le, show η*((2:ℕ):ℝ) = 2*η by push_cast; ring] at this
      have m1 : 4*T*X^η*(256*((N+q)*(τ^2*(1+Real.log (N+1)))*rayC η*(8*L))*X^(1+2*η)*Y) ≤
          8192*T*rayC η*K^2*(τ^2*X^(1+6*η)*((N+q)*Y)) := by
        calc
          _ ≤ 4*T*X^η*(256*((N+q)*(τ^2*L)*rayC η*(8*L))*X^(1+2*η)*Y) := by gcongr
          _ = 8192*T*rayC η*L^2*(X^η*X^(1+2*η))*(τ^2*((N+q)*Y)) := by ring
          _ ≤ 8192*T*rayC η*(K^2*X^(2*η))*(X^η*X^(1+2*η))*(τ^2*((N+q)*Y)) := by gcongr
          _ = 8192*T*rayC η*K^2*(X^(2*η)*X^η*X^(1+2*η))*(τ^2*((N+q)*Y)) := by ring
          _ = 8192*T*rayC η*K^2*X^(1+5*η)*(τ^2*((N+q)*Y)) := by
            rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; congr 3; ring
          _ ≤ 8192*T*rayC η*K^2*X^(1+6*η)*(τ^2*((N+q)*Y)) := by
            have : X^(1+5*η) ≤ X^(1+6*η) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
            gcongr
          _ = _ := by ring
      have m2 : 6*q*(N*τ*(2*L))^2*(2*Y) ≤ 48*K^2*(τ^2*X^(1+6*η)*((N+q)*Y)) := by
        calc
          _ = 48*(N:ℝ)^2*L^2*(τ^2*(q*Y)) := by ring
          _ ≤ 48*X*(K^2*X^(2*η))*(τ^2*((N+q)*Y)) := by
            have : (q:ℝ) ≤ N+q := by linarith [Nat.cast_nonneg (α := ℝ) N]
            gcongr
          _ = 48*K^2*(X*X^(2*η))*(τ^2*((N+q)*Y)) := by ring
          _ = 48*K^2*X^(1+2*η)*(τ^2*((N+q)*Y)) := by rw [Real.rpow_add hX0, Real.rpow_one]
          _ ≤ 48*K^2*X^(1+6*η)*(τ^2*((N+q)*Y)) := by
            have : X^(1+2*η) ≤ X^(1+6*η) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
            gcongr
          _ = _ := by ring
      have hMle : M ≤ (8192*T*rayC η*K^2 + 48*K^2)*(τ^2*X^(1+6*η)*((N+q)*Y)) := by
        dsimp only [M]; linarith
      calc
        _ ≤ dv^2*((8192*T*rayC η*K^2 + 48*K^2)*(τ^2*X^(1+6*η)*((N+q)*Y))) := mul_le_mul_of_nonneg_left hMle (sq_nonneg _)
        _ = _ := by dsimp only [dv]; ring

end HalfW

end

section

namespace HalfW

open Complex Real Set Filter MeasureTheory
open scoped Topology Interval ENNReal

noncomputable def ee (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x : ℝ):ℂ)*I)

theorem ee_norm (x : ℝ) : ‖ee x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ee_add (x y : ℝ) : ee (x+y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ee_cont : Continuous ee := by unfold ee; fun_prop

theorem ee_int (k : ℤ) : ee (k:ℝ) = 1 := by
  unfold ee
  rw [show (((2*Real.pi*(k:ℝ) : ℝ):ℂ)*I) = (k:ℂ)*(2*Real.pi*I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem ee_orth (j : ℤ) : ∫ u in (-(1/2):ℝ)..(1/2), ee (j*u) = if j = 0 then 1 else 0 := by
  by_cases h : j = 0
  · subst h
    simp [ee]; norm_num
  · rw [ite_eq_right h]
    have hc : (2*Real.pi*j : ℂ)*I ≠ 0 := by
      have : (j:ℂ) ≠ 0 := by exact_mod_cast h
      have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this, hp]
    have e1 (u : ℝ) : ee (j*u) = Complex.exp (((2*Real.pi*j : ℂ)*I)*u) := by
      unfold ee; congr 1; push_cast; ring
    simp_rw [e1]
    rw [integral_exp_mul_complex hc]
    have e2 : Complex.exp (((2*Real.pi*j : ℂ)*I)*((1/2:ℝ):ℂ)) = Complex.exp (((2*Real.pi*j : ℂ)*I)*((-(1/2):ℝ):ℂ)) := by
      have : ((2*Real.pi*j : ℂ)*I)*((1/2:ℝ):ℂ) = ((2*Real.pi*j : ℂ)*I)*((-(1/2):ℝ):ℂ) + (j:ℂ)*(2*Real.pi*I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [e2, sub_self, zero_div]

/-- the truncation kernel -/
noncomputable def Kn (n : ℕ) (u : ℝ) : ℂ := ∑ k ∈ Finset.range (n+1), (Real.exp ((k:ℝ)/n) : ℂ) * ee ((k:ℝ)*u)

theorem Kn_cont (n : ℕ) : Continuous (Kn n) := by
  unfold Kn
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (ee_cont.comp (continuous_const.mul continuous_id))

theorem Kn_bound {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : |u| ≤ 1/2) : ‖Kn n u‖ ≤ 12/(|u| + 1/n) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  by_cases hsmall : |u| ≤ 1/n
  · have h1 : ‖Kn n u‖ ≤ (n+1)*Real.exp 1 := by
      unfold Kn
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ k ∈ Finset.range (n+1), Real.exp 1 := by
          apply Finset.sum_le_sum
          intro k hk
          rw [norm_mul, ee_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_exp.mpr
          rw [div_le_one hn0]
          exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    apply h1.trans
    rw [le_div_iff₀ (by positivity)]
    have h2 : |u| + 1/n ≤ 2/n := by
      have : (2:ℝ)/n = 1/n + 1/n := by ring
      linarith
    calc
      _ ≤ (n+1)*Real.exp 1*(2/n) := by gcongr
      _ ≤ (2*n)*Real.exp 1*(2/n) := by gcongr; linarith
      _ = 4*Real.exp 1 := by field_simp; ring
      _ ≤ 12 := by linarith
  · have hu0 : 1/n < |u| := not_le.mp hsmall
    have hup : 0 < |u| := lt_trans (by positivity) hu0
    let ρ : ℂ := (Real.exp (1/n) : ℂ) * ee u
    have hpow (k : ℕ) : (Real.exp ((k:ℝ)/n) : ℂ) * ee ((k:ℝ)*u) = ρ^k := by
      dsimp only [ρ]
      rw [mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
      congr 1
      · congr 2; ring
      · unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hre : ρ.re = Real.exp (1/n) * Real.cos (2*Real.pi*u) := by
      dsimp only [ρ]; rw [Complex.re_ofReal_mul, ee, Complex.exp_ofReal_mul_I_re]
    have him : ρ.im = Real.exp (1/n) * Real.sin (2*Real.pi*u) := by
      dsimp only [ρ]; rw [Complex.im_ofReal_mul, ee, Complex.exp_ofReal_mul_I_im]
    have hr1 : 1 ≤ Real.exp (1/(n:ℝ)) := Real.one_le_exp (by positivity)
    have hlow : 2*|u| ≤ ‖ρ-1‖ := by
      by_cases hq : |u| ≤ 1/4
      · have h1 := Complex.abs_im_le_norm (ρ-1)
        rw [Complex.sub_im, Complex.one_im, sub_zero, him, abs_mul, abs_of_pos (Real.exp_pos _)] at h1
        have h2 : 4*|u| ≤ |Real.sin (2*Real.pi*u)| := by
          have h3 := Real.mul_le_sin (x := 2*Real.pi*|u|) (by positivity) (by nlinarith [Real.pi_pos])
          have h4 : 2/Real.pi*(2*Real.pi*|u|) = 4*|u| := by field_simp; ring
          rw [h4] at h3
          apply h3.trans
          rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]; exact le_abs_self _
          · rw [h, mul_neg, Real.sin_neg]; exact neg_le_abs _
        have h5 : |Real.sin (2*Real.pi*u)| ≤ Real.exp (1/n)*|Real.sin (2*Real.pi*u)| :=
          le_mul_of_one_le_left (abs_nonneg _) hr1
        linarith
      · have hq' : 1/4 < |u| := not_le.mp hq
        have hcos : Real.cos (2*Real.pi*u) ≤ 0 := by
          rw [← Real.cos_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
          apply Real.cos_nonpos_of_pi_div_two_le_of_le
          · nlinarith [Real.pi_pos]
          · nlinarith [Real.pi_pos]
        have h1 := Complex.abs_re_le_norm (ρ-1)
        rw [Complex.sub_re, Complex.one_re, hre] at h1
        have h2 : Real.exp (1/n) * Real.cos (2*Real.pi*u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcos
        have h3 : 1 ≤ |Real.exp (1/n) * Real.cos (2*Real.pi*u) - 1| := by
          rw [abs_of_nonpos (by linarith)]; linarith
        linarith
    have hne : ρ ≠ 1 := by
      intro h
      rw [h, sub_self, norm_zero] at hlow
      linarith
    have hK : Kn n u = (ρ^(n+1)-1)/(ρ-1) := by
      unfold Kn
      simp_rw [hpow]
      exact geom_sum_eq hne (n+1)
    have hρn : ‖ρ‖ = Real.exp (1/n) := by
      dsimp only [ρ]; rw [norm_mul, ee_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hnum : ‖ρ^(n+1)-1‖ ≤ 9 := by
      apply (norm_sub_le _ _).trans
      rw [norm_pow, hρn, norm_one, ← Real.exp_nat_mul]
      have h1 : ((n+1:ℕ):ℝ)*(1/n) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ hn0]; push_cast; linarith
      have h2 := Real.exp_le_exp.mpr h1
      have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rw [hK, norm_div]
    have hpos : 0 < ‖ρ-1‖ := by linarith
    calc
      _ ≤ 9/(2*|u|) := by gcongr
      _ ≤ 12/(2*|u|) := by gcongr; norm_num
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        linarith

/-- convolution identity -/
theorem conv_identity {c : ℕ → ℂ} (hc : Summable (fun m => ‖c m‖)) (n : ℕ) (b : ℝ) :
    ∑ m ∈ Finset.range (n+1), c m * (Real.exp ((m:ℝ)/n) : ℂ) * ee ((m:ℝ)*b) =
      ∫ u in (-(1/2):ℝ)..(1/2), (∑' m : ℕ, c m * ee ((m:ℝ)*(b-u))) * Kn n u := by
  have hterm (m : ℕ) : ∫ u in (-(1/2):ℝ)..(1/2), c m * ee ((m:ℝ)*(b-u)) * Kn n u =
      if m ∈ Finset.range (n+1) then c m * (Real.exp ((m:ℝ)/n) : ℂ) * ee ((m:ℝ)*b) else 0 := by
    have e1 (u : ℝ) : c m * ee ((m:ℝ)*(b-u)) * Kn n u =
        ∑ k ∈ Finset.range (n+1), (c m * ee ((m:ℝ)*b) * (Real.exp ((k:ℝ)/n) : ℂ)) * ee ((((k:ℤ)-(m:ℤ):ℤ):ℝ)*u) := by
      unfold Kn
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have h1 : ee ((m:ℝ)*(b-u)) * ee ((k:ℝ)*u) = ee ((m:ℝ)*b) * ee ((((k:ℤ)-(m:ℤ):ℤ):ℝ)*u) := by
        rw [← ee_add, ← ee_add]; congr 1; push_cast; ring
      linear_combination (c m * (Real.exp ((k:ℝ)/n) : ℂ)) * h1
    simp_rw [e1]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, ee_orth]
      have e2 (k : ℕ) : ((k:ℤ)-(m:ℤ) = 0) ↔ k = m := by omega
      simp only [e2, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' (Finset.range (n+1)) m]
      split_ifs
      · ring
      · rfl
    · intro k _
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (ee_cont.comp (continuous_const.mul continuous_id))
  obtain ⟨B, hB⟩ : ∃ B, ∀ u ∈ Icc (-(1/2):ℝ) (1/2), ‖Kn n u‖ ≤ B :=
    isCompact_Icc.exists_bound_of_continuousOn (Kn_cont n).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by constructor <;> norm_num))
  have hcont (m : ℕ) : Continuous (fun u => c m * ee ((m:ℝ)*(b-u)) * Kn n u) :=
    (continuous_const.mul (ee_cont.comp (continuous_const.mul (continuous_const.sub continuous_id)))).mul (Kn_cont n)
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := -(1/2:ℝ)) (b := 1/2)
    (F := fun (m : ℕ) (u : ℝ) => c m * ee ((m:ℝ)*(b-u)) * Kn n u)
    (f := fun u => (∑' m : ℕ, c m * ee ((m:ℝ)*(b-u))) * Kn n u)
    (fun m _ => ‖c m‖ * B) (fun m => (hcont m).aestronglyMeasurable)
    (fun m => Eventually.of_forall fun u hu => by
      rw [uIoc_of_le (by norm_num)] at hu
      rw [norm_mul, norm_mul, ee_norm, mul_one]
      exact mul_le_mul_of_nonneg_left (hB u ⟨hu.1.le, hu.2⟩) (norm_nonneg _))
    (Eventually.of_forall fun u _ => hc.mul_right B)
    (by
      apply Continuous.intervalIntegrable; exact continuous_const)
    (Eventually.of_forall fun u _ => by
      have hsum : Summable (fun m : ℕ => c m * ee ((m:ℝ)*(b-u))) := by
        apply Summable.of_norm
        simpa only [norm_mul, ee_norm, mul_one] using hc
      exact hsum.hasSum.mul_right _)
  rw [← hs.tsum_eq]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (n+1)) (fun m hm => ite_eq_right hm)]
  exact Finset.sum_congr rfl fun m hm => (ite_eq_left hm).symm

/-- weighted Cauchy–Schwarz for continuous functions -/
theorem cs_weight {w f : ℝ → ℝ} (hw : Continuous w) (hw0 : ∀ u, 0 < w u) (hf : Continuous f) :
    (∫ u in (-(1/2):ℝ)..(1/2), w u * f u)^2 ≤
      (∫ u in (-(1/2):ℝ)..(1/2), w u) * ∫ u in (-(1/2):ℝ)..(1/2), w u * f u^2 := by
  let A := ∫ u in (-(1/2):ℝ)..(1/2), w u
  let P := ∫ u in (-(1/2):ℝ)..(1/2), w u * f u
  let Q := ∫ u in (-(1/2):ℝ)..(1/2), w u * f u^2
  have hA : 0 < A := intervalIntegral.intervalIntegral_pos_of_pos (hw.intervalIntegrable ..) hw0 (by norm_num)
  have hi (g : ℝ → ℝ) (hg : Continuous g) : IntervalIntegrable g volume (-(1/2)) (1/2) := hg.intervalIntegrable ..
  have hnn : 0 ≤ ∫ u in (-(1/2):ℝ)..(1/2), w u * (f u - P/A)^2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ => mul_nonneg (hw0 u).le (sq_nonneg _)
  have hexp : ∫ u in (-(1/2):ℝ)..(1/2), w u * (f u - P/A)^2 = Q - 2*(P/A)*P + (P/A)^2*A := by
    have e (u : ℝ) : w u * (f u - P/A)^2 = w u * f u^2 - 2*(P/A)*(w u * f u) + (P/A)^2*w u := by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · exact hi _ (by fun_prop)
    · exact hi _ (by fun_prop)
    · exact hi _ (by fun_prop)
    · exact hi _ (by fun_prop)
  rw [hexp] at hnn
  have h2 : Q - 2*(P/A)*P + (P/A)^2*A = Q - P^2/A := by field_simp; ring
  rw [h2] at hnn
  have h3 : P^2/A ≤ Q := by linarith
  rw [div_le_iff₀ hA] at h3
  change P^2 ≤ A*Q
  linarith

noncomputable def kap (n : ℕ) (u : ℝ) : ℝ := 12/(|u| + 1/n)

theorem kap_pos {n : ℕ} (hn : 1 ≤ n) (u : ℝ) : 0 < kap n u := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  unfold kap; positivity

theorem kap_cont {n : ℕ} (hn : 1 ≤ n) : Continuous (kap n) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  unfold kap
  exact continuous_const.div (continuous_abs.add continuous_const) fun u =>
    ne_of_gt (add_pos_of_nonneg_of_pos (abs_nonneg u) (one_div_pos.mpr hn0))

theorem inv_shift_integral {ξ : ℝ} (hξ : 0 < ξ) (T : ℝ) (hT : 0 ≤ T) :
    ∫ y in (0:ℝ)..T, (y+ξ)⁻¹ = Real.log ((T+ξ)/ξ) := by
  rw [intervalIntegral.integral_comp_add_right (fun x => x⁻¹), zero_add, integral_inv_of_pos hξ (by linarith)]

theorem kap_integral {n : ℕ} (hn : 1 ≤ n) : ∫ u in (-(1/2):ℝ)..(1/2), kap n u ≤ 24*Real.log (n+2) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hc := kap_cont hn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := -(1/2:ℝ)) (b := 0) (c := 1/2)
    (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)
  have hneg : ∫ u in (-(1/2):ℝ)..0, kap n u = ∫ u in (0:ℝ)..(1/2), kap n u := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1/2) (kap n)
    rw [neg_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro u _
    simp [kap]
  have hpos : ∫ u in (0:ℝ)..(1/2), kap n u = 12*Real.log ((1/2+1/n)/(1/n)) := by
    rw [← inv_shift_integral (by positivity) (1/2) (by norm_num), ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    dsimp only [kap]
    rw [abs_of_nonneg hu.1, div_eq_mul_inv]
  rw [← hsplit, hneg, hpos]
  have : Real.log ((1/2+1/n)/(1/n)) ≤ Real.log (n+2) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith
  linarith

theorem trunc_pointwise {c : ℕ → ℂ} (hc : Summable (fun m => ‖c m‖)) {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    ENNReal.ofReal (‖∑ m ∈ Finset.range (n+1), c m * (Real.exp ((m:ℝ)/n) : ℂ) * ee ((m:ℝ)*b)‖^2) ≤
      ENNReal.ofReal (24*Real.log (n+2)) * ∫⁻ u in Icc (-(1/2):ℝ) (1/2), ENNReal.ofReal (kap n u) *
        ENNReal.ofReal (‖∑' m : ℕ, c m * ee ((m:ℝ)*(b-u))‖^2) := by
  let g := fun x : ℝ => ∑' m : ℕ, c m * ee ((m:ℝ)*x)
  have hg : Continuous g := by
    apply continuous_tsum (u := fun m => ‖c m‖)
    · intro m; exact continuous_const.mul (ee_cont.comp (continuous_const.mul continuous_id))
    · exact hc
    · intro m x; rw [norm_mul, ee_norm, mul_one]
  have hgb : Continuous (fun u => ‖g (b-u)‖) := (hg.comp (continuous_const.sub continuous_id)).norm
  have hk := kap_cont hn
  have hk0 := kap_pos hn
  rw [conv_identity hc]
  have h1 : ‖∫ u in (-(1/2):ℝ)..(1/2), g (b-u) * Kn n u‖ ≤ ∫ u in (-(1/2):ℝ)..(1/2), kap n u * ‖g (b-u)‖ := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
    · refine Eventually.of_forall fun u hu => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (Kn_bound hn (abs_le.mpr ⟨hu.1.le, hu.2⟩)) (norm_nonneg _)
    · exact (hk.mul hgb).intervalIntegrable ..
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := cs_weight hk hk0 hgb
  have hq0 : 0 ≤ ∫ u in (-(1/2):ℝ)..(1/2), kap n u * ‖g (b-u)‖^2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ => mul_nonneg (hk0 u).le (sq_nonneg _)
  have h4 := h2.trans (h3.trans (mul_le_mul_of_nonneg_right (kap_integral hn) hq0))
  apply (ENNReal.ofReal_le_ofReal h4).trans
  have hl : 0 ≤ 24*Real.log ((n:ℝ)+2) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ (n:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  rw [ENNReal.ofReal_mul hl]
  gcongr
  have hcc : Continuous (fun u => kap n u * ‖g (b-u)‖^2) := hk.mul (hgb.pow 2)
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hcc.integrableOn_Icc
      (Eventually.of_forall fun u => mul_nonneg (hk0 u).le (sq_nonneg _))]
  apply le_of_eq
  apply lintegral_congr
  intro u
  exact ENNReal.ofReal_mul (hk0 u).le

set_option maxHeartbeats 2000000 in
/-- layer cake bound -/
theorem layer_cake (Φ : ℝ → ℝ≥0∞) (hΦ : Measurable Φ) {ξ M X : ℝ} (hX : 1 ≤ X) (hξ : 1/X ≤ ξ) (hξ1 : ξ ≤ 1) (hM : 0 ≤ M)
    (hE : ∀ Y, 1/X ≤ Y → Y ≤ 1 → ∫⁻ b in Icc (-Y) Y, Φ b ≤ ENNReal.ofReal (M*Y)) :
    ∫⁻ v in Icc (-1:ℝ) 1, Φ v * ENNReal.ofReal (1/(|v|+ξ)) ≤ ENNReal.ofReal (M*(Real.log (2*X) + 1)) := by
  have hX0 : 0 < X := by linarith
  have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
  have hX1 : 1/X ≤ 1 := by rw [div_le_one hX0]; exact hX
  -- the inner representation
  have hrep (v : ℝ) : ENNReal.ofReal (1/(|v|+ξ)) = ∫⁻ y in Ioi (|v|), ENNReal.ofReal (((y+ξ)^2)⁻¹) := by
    have hint : IntegrableOn (fun y : ℝ => ((y+ξ)^2)⁻¹) (Ioi |v|) ∧ ∫ y in Ioi |v|, ((y+ξ)^2)⁻¹ = 1/(|v|+ξ) := by
      have hder : ∀ y ∈ Ici |v|, HasDerivAt (fun y : ℝ => -(y+ξ)⁻¹) (((y+ξ)^2)⁻¹) y := by
        intro y hy
        have hy0 : y + ξ ≠ 0 := by
          have : 0 ≤ y := (abs_nonneg v).trans hy
          linarith
        have h := ((hasDerivAt_id' y).add_const ξ).inv hy0
        convert h.neg using 1
        field_simp
      have hlim : Tendsto (fun y : ℝ => -(y+ξ)⁻¹) atTop (𝓝 0) := by
        have h := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop ξ tendsto_id)).neg
        simpa using h
      have hpos : ∀ y ∈ Ioi |v|, 0 ≤ ((y+ξ)^2)⁻¹ := fun y _ => by positivity
      refine ⟨integrableOn_Ioi_deriv_of_nonneg' hder hpos hlim, ?_⟩
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hder hpos hlim]
      rw [one_div]; ring
    rw [← hint.2, ofReal_integral_eq_lintegral_ofReal hint.1 (Eventually.of_forall fun y => by positivity)]
  let k := fun (v y : ℝ) => {p : ℝ × ℝ | |p.1| < p.2 ∧ |p.1| ≤ 1}.indicator
    (fun p : ℝ × ℝ => Φ p.1 * ENNReal.ofReal (((p.2+ξ)^2)⁻¹)) (v, y)
  have hSm : MeasurableSet {p : ℝ × ℝ | |p.1| < p.2 ∧ |p.1| ≤ 1} :=
    (measurableSet_lt measurable_fst.abs measurable_snd).inter (measurableSet_le measurable_fst.abs measurable_const)
  have hk : Measurable (Function.uncurry k) := by
    apply Measurable.indicator _ hSm
    exact (hΦ.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp (((measurable_snd.add_const ξ).pow_const 2).inv))
  have hL : ∫⁻ v in Icc (-1:ℝ) 1, Φ v * ENNReal.ofReal (1/(|v|+ξ)) = ∫⁻ v, ∫⁻ y in Ioi (0:ℝ), k v y := by
    rw [← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro v
    by_cases hv : v ∈ Icc (-1:ℝ) 1
    · have hv' : |v| ≤ 1 := abs_le.mpr hv
      rw [indicator_of_mem hv, hrep, ← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ Ioi |v|
      · have hy0 : y ∈ Ioi (0:ℝ) := lt_of_le_of_lt (abs_nonneg v) hy
        rw [indicator_of_mem hy, indicator_of_mem hy0]
        exact (indicator_of_mem (show (v, y) ∈ {p : ℝ × ℝ | |p.1| < p.2 ∧ |p.1| ≤ 1} from ⟨hy, hv'⟩)
          (fun p : ℝ × ℝ => Φ p.1 * ENNReal.ofReal (((p.2+ξ)^2)⁻¹))).symm
      · rw [indicator_of_notMem hy]
        symm
        by_cases hy0 : y ∈ Ioi (0:ℝ)
        · rw [indicator_of_mem hy0]
          exact indicator_of_notMem (show (v, y) ∉ {p : ℝ × ℝ | |p.1| < p.2 ∧ |p.1| ≤ 1} from fun h => hy h.1) _
        · rw [indicator_of_notMem hy0]
    · rw [indicator_of_notMem hv]
      symm
      have : ∀ y, k v y = 0 := fun y =>
        indicator_of_notMem (show (v, y) ∉ {p : ℝ × ℝ | |p.1| < p.2 ∧ |p.1| ≤ 1} from fun h => hv (abs_le.mp h.2)) _
      simp [this]
  rw [hL, lintegral_lintegral_swap hk.aemeasurable]
  -- bound of the inner integral for each `y`
  have hin1 (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) : ∫⁻ v, k v y ≤ ENNReal.ofReal (M*(y+ξ)⁻¹) := by
    have hyp : 0 < y + ξ := by linarith [hy.1]
    let Y := max y (1/X)
    have hY1 : Y ≤ 1 := max_le hy.2 hX1
    have hYle : Y ≤ y+ξ := max_le (by linarith) (by linarith [hy.1])
    have hle : ∀ v, k v y ≤ (Icc (-Y) Y).indicator (fun v => Φ v * ENNReal.ofReal (((y+ξ)^2)⁻¹)) v := by
      intro v
      by_cases hv : |v| < y ∧ |v| ≤ 1
      · have hvY : v ∈ Icc (-Y) Y := abs_le.mp (hv.1.le.trans (le_max_left _ _))
        rw [indicator_of_mem hvY]
        exact (indicator_of_mem (show (v, y) ∈ {p : ℝ × ℝ | |p.1| < p.2 ∧ |p.1| ≤ 1} from hv) _).le
      · exact (indicator_of_notMem (show (v, y) ∉ {p : ℝ × ℝ | |p.1| < p.2 ∧ |p.1| ≤ 1} from hv) _).le.trans zero_le
    apply (lintegral_mono hle).trans
    rw [lintegral_indicator measurableSet_Icc, lintegral_mul_const _ hΦ]
    apply (mul_le_mul_left (hE Y (le_max_right _ _) hY1) _).trans
    rw [← ENNReal.ofReal_mul (mul_nonneg hM (le_trans (by positivity) (le_max_right y (1/X))))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ M*(y+ξ)*((y+ξ)^2)⁻¹ := by gcongr
      _ = _ := by field_simp
  have hin2 (y : ℝ) (hy : y ∈ Ioi (1:ℝ)) : ∫⁻ v, k v y ≤ ENNReal.ofReal (M*((y+ξ)^2)⁻¹) := by
    have hle : ∀ v, k v y ≤ (Icc (-1:ℝ) 1).indicator (fun v => Φ v * ENNReal.ofReal (((y+ξ)^2)⁻¹)) v := by
      intro v
      by_cases hv : |v| < y ∧ |v| ≤ 1
      · rw [indicator_of_mem (abs_le.mp hv.2)]
        exact (indicator_of_mem (show (v, y) ∈ {p : ℝ × ℝ | |p.1| < p.2 ∧ |p.1| ≤ 1} from hv) _).le
      · exact (indicator_of_notMem (show (v, y) ∉ {p : ℝ × ℝ | |p.1| < p.2 ∧ |p.1| ≤ 1} from hv) _).le.trans zero_le
    apply (lintegral_mono hle).trans
    rw [lintegral_indicator measurableSet_Icc, lintegral_mul_const _ hΦ]
    apply (mul_le_mul_left (hE 1 hX1 le_rfl) _).trans
    rw [← ENNReal.ofReal_mul (by simpa using hM), mul_one]
  have hunion : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion, lintegral_union measurableSet_Ioi (by
    rw [Set.disjoint_left]; intro y hy1 hy2; exact absurd hy1.2 (not_le.mpr hy2))]
  have hp1 : ∫⁻ y in Ioc (0:ℝ) 1, ∫⁻ v, k v y ≤ ENNReal.ofReal (M*Real.log (2*X)) := by
    apply (setLIntegral_mono' measurableSet_Ioc hin1).trans
    have hcont : ContinuousOn (fun y : ℝ => M*(y+ξ)⁻¹) (Icc 0 1) := by
      have hc1 : ContinuousOn (fun y : ℝ => (y+ξ)⁻¹) (Icc 0 1) :=
        (continuous_id.add continuous_const).continuousOn.inv₀ (fun y hy => by
          have h1 := hy.1
          change y + ξ ≠ 0
          exact ne_of_gt (by linarith))
      exact continuousOn_const.mul hc1
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          have : 0 < y + ξ := by linarith [hy.1]
          exact mul_nonneg hM (inv_nonneg.mpr this.le))]
    apply ENNReal.ofReal_le_ofReal
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul, inv_shift_integral hξ0 1 zero_le_one]
    apply mul_le_mul_of_nonneg_left _ hM
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hξ0]
    have : 1 ≤ X*ξ := by rw [div_le_iff₀ hX0] at hξ; linarith
    linarith
  have hp2 : ∫⁻ y in Ioi (1:ℝ), ∫⁻ v, k v y ≤ ENNReal.ofReal M := by
    apply (setLIntegral_mono' measurableSet_Ioi hin2).trans
    have h := hrep 1
    rw [abs_one] at h
    simp_rw [ENNReal.ofReal_mul hM]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h, ← ENNReal.ofReal_mul hM]
    apply ENNReal.ofReal_le_ofReal
    have : 1/(1+ξ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc
      _ ≤ M*1 := mul_le_mul_of_nonneg_left this hM
      _ = M := mul_one M
  apply (add_le_add hp1 hp2).trans
  rw [← ENNReal.ofReal_add (mul_nonneg hM (Real.log_nonneg (by linarith))) hM]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-- sharp truncation costs only powers of the logarithm -/
theorem trunc_energy (Hs : Finset ℕ) (c : ℕ → ℕ → ℂ) (hc : ∀ h ∈ Hs, Summable (fun m => ‖c h m‖)) {n : ℕ} (hn : 1 ≤ n)
    {M ξ : ℝ} (hM : 0 ≤ M) (hξ : 1/(n:ℝ) ≤ ξ) (hξ1 : ξ ≤ 1/2)
    (hE : ∀ Y, 1/(n:ℝ) ≤ Y → Y ≤ 1 → ∫⁻ b in Icc (-Y) Y, ∑ h ∈ Hs, ENNReal.ofReal (‖∑' m : ℕ, c h m * ee ((m:ℝ)*b)‖^2) ≤
      ENNReal.ofReal (M*Y)) :
    ∫⁻ b in Icc (-ξ) ξ, ∑ h ∈ Hs, ENNReal.ofReal (‖∑ m ∈ Finset.range (n+1), c h m * (Real.exp ((m:ℝ)/n) : ℂ) * ee ((m:ℝ)*b)‖^2) ≤
      ENNReal.ofReal (14000*(1+Real.log (n+2))^3*M*ξ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
  let ℓ := Real.log ((n:ℝ)+2)
  have hℓ : 1 ≤ ℓ := by
    dsimp [ℓ]; rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  let Φ := fun b : ℝ => ∑ h ∈ Hs, ENNReal.ofReal (‖∑' m : ℕ, c h m * ee ((m:ℝ)*b)‖^2)
  have hΦc : Continuous Φ := by
    dsimp only [Φ]
    apply continuous_finsetSum
    intro h hh
    apply ENNReal.continuous_ofReal.comp
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_tsum (u := fun m => ‖c h m‖)
    · intro m; exact continuous_const.mul (ee_cont.comp (continuous_const.mul continuous_id))
    · exact hc h hh
    · intro m x; rw [norm_mul, ee_norm, mul_one]
  have hΦ : Measurable Φ := hΦc.measurable
  have hk := kap_cont hn
  have hkm : Measurable (fun u => ENNReal.ofReal (kap n u)) := ENNReal.measurable_ofReal.comp hk.measurable
  let A := 24*ℓ
  have hA : 0 ≤ A := by dsimp [A]; linarith
  -- pointwise bound summed over h
  have hpt (b : ℝ) : ∑ h ∈ Hs, ENNReal.ofReal (‖∑ m ∈ Finset.range (n+1), c h m * (Real.exp ((m:ℝ)/n) : ℂ) * ee ((m:ℝ)*b)‖^2) ≤
      ENNReal.ofReal A * ∫⁻ u in Icc (-(1/2):ℝ) (1/2), ENNReal.ofReal (kap n u) * Φ (b-u) := by
    have h1 : ∑ h ∈ Hs, ENNReal.ofReal (‖∑ m ∈ Finset.range (n+1), c h m * (Real.exp ((m:ℝ)/n) : ℂ) * ee ((m:ℝ)*b)‖^2) ≤
        ∑ h ∈ Hs, ENNReal.ofReal A * ∫⁻ u in Icc (-(1/2):ℝ) (1/2), ENNReal.ofReal (kap n u) *
          ENNReal.ofReal (‖∑' m : ℕ, c h m * ee ((m:ℝ)*(b-u))‖^2) :=
      Finset.sum_le_sum fun h hh => trunc_pointwise (hc h hh) hn b
    apply h1.trans
    rw [← Finset.mul_sum, ← lintegral_finsetSum']
    · simp only [Φ, Finset.mul_sum, le_refl]
    · intro h hh
      apply Measurable.aemeasurable
      apply hkm.mul
      apply ENNReal.measurable_ofReal.comp
      apply Measurable.pow_const
      apply Measurable.norm
      apply Continuous.measurable
      have : Continuous (fun x : ℝ => ∑' m : ℕ, c h m * ee ((m:ℝ)*x)) := by
        apply continuous_tsum (u := fun m => ‖c h m‖)
        · intro m; exact continuous_const.mul (ee_cont.comp (continuous_const.mul continuous_id))
        · exact hc h hh
        · intro m x; rw [norm_mul, ee_norm, mul_one]
      exact this.comp (continuous_const.sub continuous_id)
  apply (lintegral_mono hpt).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- change variables and swap
  let k := fun (b v : ℝ) => {p : ℝ × ℝ | |p.1 - p.2| ≤ 1/2}.indicator
    (fun p : ℝ × ℝ => ENNReal.ofReal (kap n (p.1-p.2)) * Φ p.2) (b, v)
  have hSm : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| ≤ 1/2} :=
    measurableSet_le (measurable_fst.sub measurable_snd).abs measurable_const
  have hkk : Measurable (Function.uncurry k) := by
    apply Measurable.indicator _ hSm
    exact (hkm.comp (measurable_fst.sub measurable_snd)).mul (hΦ.comp measurable_snd)
  have hch (b : ℝ) : ∫⁻ u in Icc (-(1/2):ℝ) (1/2), ENNReal.ofReal (kap n u) * Φ (b-u) = ∫⁻ v, k b v := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_sub_left_eq_self (k b) b]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ Icc (-(1/2):ℝ) (1/2)
    · rw [indicator_of_mem hu]
      have hm : (b, b-u) ∈ {p : ℝ × ℝ | |p.1 - p.2| ≤ 1/2} := by
        change |b-(b-u)| ≤ 1/2; rw [sub_sub_cancel]; exact abs_le.mpr hu
      have e := indicator_of_mem hm (fun p : ℝ × ℝ => ENNReal.ofReal (kap n (p.1-p.2)) * Φ p.2)
      dsimp only [k]
      rw [e, sub_sub_cancel]
    · rw [indicator_of_notMem hu]
      symm
      apply indicator_of_notMem
      change ¬ |b-(b-u)| ≤ 1/2
      rw [sub_sub_cancel]
      exact fun h => hu (abs_le.mp h)
  simp_rw [hch]
  rw [lintegral_lintegral_swap hkk.aemeasurable]
  -- weight in `v`
  let B := 3*A + 72
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hW (v : ℝ) : ∫⁻ b in Icc (-ξ) ξ, k b v ≤
      (Icc (-1:ℝ) 1).indicator (fun v => ENNReal.ofReal (B*ξ) * (Φ v * ENNReal.ofReal (1/(|v|+ξ)))) v := by
    by_cases hv : v ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem hv]
      have hvξ : 0 < |v| + ξ := by linarith [abs_nonneg v]
      by_cases hfar : |v| ≤ 2*ξ
      · -- near: use the whole mass of the kernel
        have h1 : ∫⁻ b in Icc (-ξ) ξ, k b v ≤ (∫⁻ u in Icc (-(1/2):ℝ) (1/2), ENNReal.ofReal (kap n u)) * Φ v := by
          rw [← lintegral_mul_const _ hkm, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
            ← lintegral_sub_right_eq_self (fun u => (Icc (-(1/2):ℝ) (1/2)).indicator (fun u => ENNReal.ofReal (kap n u) * Φ v) u) v]
          apply lintegral_mono
          intro b
          dsimp only
          by_cases hb : b ∈ Icc (-ξ) ξ
          · rw [indicator_of_mem hb]
            by_cases hbv : |b-v| ≤ 1/2
            · rw [indicator_of_mem (show b-v ∈ Icc (-(1/2):ℝ) (1/2) from abs_le.mp hbv)]
              exact (indicator_of_mem (show (b, v) ∈ {p : ℝ × ℝ | |p.1 - p.2| ≤ 1/2} from hbv) _).le
            · exact (indicator_of_notMem (show (b, v) ∉ {p : ℝ × ℝ | |p.1 - p.2| ≤ 1/2} from hbv) _).le.trans zero_le
          · rw [indicator_of_notMem hb]; exact zero_le
        apply h1.trans
        have h2 : ∫⁻ u in Icc (-(1/2):ℝ) (1/2), ENNReal.ofReal (kap n u) ≤ ENNReal.ofReal A := by
          rw [← ofReal_integral_eq_lintegral_ofReal hk.integrableOn_Icc (Eventually.of_forall fun u => (kap_pos hn u).le),
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (kap_integral hn)
        apply (mul_le_mul_left h2 _).trans
        rw [mul_comm (Φ v), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        rw [mul_one_div, le_div_iff₀ hvξ]
        dsimp only [B]
        nlinarith
      · have hfar' : 2*ξ < |v| := not_le.mp hfar
        have h1 : ∀ b ∈ Icc (-ξ) ξ, k b v ≤ ENNReal.ofReal (24/|v|) * Φ v := by
          intro b hb
          by_cases hbv : |b-v| ≤ 1/2
          · refine (indicator_of_mem (show (b, v) ∈ {p : ℝ × ℝ | |p.1 - p.2| ≤ 1/2} from hbv) _).le.trans ?_
            dsimp only
            gcongr
            unfold kap
            have h2 : |v|/2 ≤ |b-v| := by
              have h3 := abs_sub_abs_le_abs_sub v b
              rw [abs_sub_comm v b] at h3
              have h4 : |b| ≤ ξ := abs_le.mpr hb
              linarith
            have hv0 : 0 < |v| := by linarith
            calc
              _ ≤ 12/(|v|/2) := by
                apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                have : 0 < 1/(n:ℝ) := by positivity
                linarith
              _ = _ := by field_simp; ring
          · exact (indicator_of_notMem (show (b, v) ∉ {p : ℝ × ℝ | |p.1 - p.2| ≤ 1/2} from hbv) _).le.trans zero_le
        apply (setLIntegral_mono' measurableSet_Icc h1).trans
        have hv0 : 0 < |v| := by linarith
        have e1 : ENNReal.ofReal (24/|v|) * Φ v * ENNReal.ofReal (ξ - -ξ) = ENNReal.ofReal ((24/|v|) * (ξ - -ξ)) * Φ v := by
          rw [ENNReal.ofReal_mul (by positivity)]; ring
        have e2 : ENNReal.ofReal (B*ξ) * (Φ v * ENNReal.ofReal (1/(|v|+ξ))) = ENNReal.ofReal (B*ξ*(1/(|v|+ξ))) * Φ v := by
          rw [ENNReal.ofReal_mul (p := B*ξ) (q := 1/(|v|+ξ)) (by positivity)]; ring
        rw [setLIntegral_const, Real.volume_Icc, e1, e2]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ hv0 hvξ]
        have h5 : ξ*(|v|+ξ) ≤ ξ*(3/2*|v|) := mul_le_mul_of_nonneg_left (by linarith) hξ0.le
        have hp : 0 ≤ ξ*|v| := by positivity
        have h6 : 72*(ξ*|v|) ≤ B*(ξ*|v|) := mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) hp
        linarith
    · rw [indicator_of_notMem hv]
      have hz : ∀ b ∈ Icc (-ξ) ξ, k b v = 0 := by
        intro b hb
        apply indicator_of_notMem
        change ¬ |b-v| ≤ 1/2
        intro h
        apply hv
        have h1 := abs_le.mp h
        constructor <;> linarith [hb.1, hb.2]
      rw [setLIntegral_congr_fun measurableSet_Icc hz]
      simp
  apply (mul_le_mul_right (lintegral_mono hW) _).trans
  rw [lintegral_indicator measurableSet_Icc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hlc := layer_cake Φ hΦ hn1 hξ (by linarith) hM hE
  apply (mul_le_mul_right (mul_le_mul_right hlc _) _).trans
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA]
  apply ENNReal.ofReal_le_ofReal
  have hl2 : Real.log (2*n) ≤ ℓ + 1 := by
    rw [Real.log_mul (by norm_num) hn0.ne']
    have h1 : Real.log n ≤ ℓ := Real.log_le_log hn0 (by linarith)
    have := Real.log_two_lt_d9
    linarith
  have hp : 0 ≤ M*ξ := by positivity
  calc
    _ = A*B*(Real.log (2*n)+1)*(M*ξ) := by ring
    _ ≤ (24*ℓ)*(72*(1+ℓ))*(ℓ+2)*(M*ξ) := by
      have hA' : A = 24*ℓ := rfl
      have hB' : B = 72*(1+ℓ) := by dsimp only [B, A]; ring
      rw [hA', hB']
      have hl3 : Real.log (2*n) + 1 ≤ ℓ + 2 := by linarith
      gcongr
    _ ≤ 14000*(1+ℓ)^3*(M*ξ) := by
      apply mul_le_mul_of_nonneg_right _ hp
      nlinarith [mul_nonneg (by linarith : 0 ≤ ℓ) (by linarith : 0 ≤ ℓ), mul_nonneg (mul_nonneg (by linarith : 0 ≤ ℓ) (by linarith : 0 ≤ ℓ)) (by linarith : 0 ≤ ℓ)]
    _ = _ := by dsimp only [ℓ]; ring

end HalfW

end

section

namespace HalfW

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression GoldbachDensityCircle WindowL2 ArithmeticFunction
open scoped Topology Interval ENNReal ComplexConjugate

/-- coefficient of the product sequence -/
noncomputable def w1 (N : ℕ) (β : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ a ∈ Finset.range (N+1), if a ∣ m ∧ a ≠ 0 then β a * (vonMangoldt (m/a) : ℂ) else 0

theorem inv_exp_close {z : ℂ} (hz : 0 < z.re) (him : |z.im| ≤ Real.pi) : ‖(Complex.exp z - 1)⁻¹ - z⁻¹‖ ≤ 10 := by
  have hzn : z ≠ 0 := by intro h; simp [h] at hz
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hzn
  have hre : (Complex.exp z).re = Real.exp z.re * Real.cos z.im := Complex.exp_re z
  have hi : (Complex.exp z).im = Real.exp z.re * Real.sin z.im := Complex.exp_im z
  have hne : Complex.exp z - 1 ≠ 0 := by
    intro h
    have h1 : Complex.exp z = 1 := sub_eq_zero.mp h
    have h2 := congrArg norm h1
    rw [Complex.norm_exp, norm_one] at h2
    have := Real.one_lt_exp_iff.mpr hz
    linarith
  by_cases hsmall : ‖z‖ ≤ 1/2
  · have h1 : ‖Complex.exp z - 1 - z‖ ≤ ‖z‖^2 := Complex.norm_exp_sub_one_sub_id_le (by linarith)
    have h2 : ‖z‖/2 ≤ ‖Complex.exp z - 1‖ := by
      have h3 := norm_sub_norm_le z (z - (Complex.exp z - 1))
      rw [show z - (z - (Complex.exp z - 1)) = Complex.exp z - 1 by ring] at h3
      have h4 : ‖z - (Complex.exp z - 1)‖ ≤ ‖z‖^2 := by rw [norm_sub_rev]; exact h1
      nlinarith
    have h3 : (Complex.exp z - 1)⁻¹ - z⁻¹ = -(Complex.exp z - 1 - z)/((Complex.exp z - 1)*z) := by
      field_simp; ring
    rw [h3, norm_div, norm_neg, norm_mul, div_le_iff₀ (mul_pos (norm_pos_iff.mpr hne) hzp)]
    calc
      _ ≤ ‖z‖^2 := h1
      _ = 2*(‖z‖/2*‖z‖) := by ring
      _ ≤ 2*(‖Complex.exp z - 1‖*‖z‖) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg (Complex.exp z - 1)) hzp.le]
  · have hbig : 1/2 < ‖z‖ := not_le.mp hsmall
    have h1 : 1/7 ≤ ‖Complex.exp z - 1‖ := by
      have hex : 1 + z.re ≤ Real.exp z.re := by linarith [Real.add_one_le_exp z.re]
      by_cases hy : |z.im| ≤ 1/4
      · have hx : 1/4 ≤ z.re := by
          have := Complex.norm_le_abs_re_add_abs_im z
          rw [abs_of_pos hz] at this
          linarith
        have h2 := norm_sub_norm_le (Complex.exp z) 1
        rw [Complex.norm_exp, norm_one] at h2
        linarith
      · have hy' : 1/4 < |z.im| := not_le.mp hy
        by_cases hy2 : |z.im| ≤ Real.pi/2
        · have h2 := Complex.abs_im_le_norm (Complex.exp z - 1)
          rw [Complex.sub_im, Complex.one_im, sub_zero, hi, abs_mul, abs_of_pos (Real.exp_pos _)] at h2
          have h3 : 2/Real.pi*|z.im| ≤ |Real.sin z.im| := by
            apply (Real.mul_le_sin (abs_nonneg _) hy2).trans
            rcases abs_cases z.im with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]; exact le_abs_self _
            · rw [h, Real.sin_neg]; exact neg_le_abs _
          have h4 : 1/7 ≤ 2/Real.pi*|z.im| := by
            rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
            linarith [Real.pi_lt_d2]
          have h5 : |Real.sin z.im| ≤ Real.exp z.re*|Real.sin z.im| :=
            le_mul_of_one_le_left (abs_nonneg _) (by linarith)
          linarith
        · have hcos : Real.cos z.im ≤ 0 := by
            rw [← Real.cos_abs]
            exact Real.cos_nonpos_of_pi_div_two_le_of_le (not_le.mp hy2).le (by linarith [Real.pi_pos])
          have h2 := Complex.abs_re_le_norm (Complex.exp z - 1)
          rw [Complex.sub_re, Complex.one_re, hre] at h2
          have h3 : Real.exp z.re * Real.cos z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcos
          have h4 : 1 ≤ |Real.exp z.re * Real.cos z.im - 1| := by
            rw [abs_of_nonpos (by linarith)]; linarith
          linarith
    have h2 : ‖(Complex.exp z - 1)⁻¹‖ ≤ 7 := by
      rw [norm_inv]
      have := inv_anti₀ (by norm_num : (0:ℝ) < 1/7) h1
      norm_num at this ⊢
      exact this
    have h3 : ‖z⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have := inv_anti₀ (by norm_num : (0:ℝ) < 1/2) hbig.le
      norm_num at this ⊢
      exact this
    exact (norm_sub_le _ _).trans (by linarith)

theorem exp_zpt {n : ℕ} (hn : 1 ≤ n) (b : ℝ) (m : ℕ) :
    Complex.exp (-(zpt n b * m)) = (Real.exp (-((m:ℝ)/n)) : ℂ) * ee ((m:ℝ)*b) := by
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold zpt ee
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

theorem geom_tail {z : ℂ} (hz : 0 < z.re) : HasSum (fun m : ℕ => if m = 0 then 0 else Complex.exp (-(z*m))) (Complex.exp z - 1)⁻¹ := by
  have hr : ‖Complex.exp (-z)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hg := hasSum_geometric_of_norm_lt_one hr
  have hp (m : ℕ) : Complex.exp (-(z*m)) = Complex.exp (-z)^m := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hp]
  have h1 := (hasSum_nat_add_iff' 1).mpr hg
  have hne : 1 - Complex.exp (-z) ≠ 0 := by
    intro h
    have : Complex.exp (-z) = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hr; exact lt_irrefl _ hr
  have hne2 : Complex.exp z - 1 ≠ 0 := by
    intro h
    apply hne
    rw [Complex.exp_neg, sub_eq_zero.mp h, inv_one, sub_self]
  have he : (Complex.exp z - 1)⁻¹ = (1 - Complex.exp (-z))⁻¹ - ∑ i ∈ Finset.range 1, Complex.exp (-z)^i := by
    rw [Finset.sum_range_one, pow_zero]
    have hx : Complex.exp (-z) * Complex.exp z = 1 := by rw [← Complex.exp_add]; simp
    field_simp
    linear_combination -hx
  rw [he]
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.sum_range_one, ite_true, sub_zero, Nat.succ_ne_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
  simpa using h1

/-- one index `a` of the product sequence -/
theorem single_sum {n : ℕ} (hn : 1 ≤ n) (q h a : ℕ) (ha : 0 < a) (han : a ≤ n) (b : ℝ) :
    Summable (fun m : ℕ => ‖(if a ∣ m ∧ a ≠ 0 then (vonMangoldt (m/a) : ℂ) else 0) * ee ((h:ℝ)*m/q) * (Real.exp (-((m:ℝ)/n)) : ℂ)‖) ∧
    HasSum (fun m : ℕ => (if a ∣ m ∧ a ≠ 0 then (vonMangoldt (m/a) : ℂ) else 0) * ee ((h:ℝ)*m/q) * (Real.exp (-((m:ℝ)/n)) : ℂ) * ee ((m:ℝ)*b))
      (∑' k : ℕ, Complex.exp (2*Real.pi*I*((h*a*k : ℕ):ℂ)/(q:ℂ)) * arcDampedWeight ((((1*a:ℕ):ℝ):ℂ)*zpt n b) k) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  let φ : ℕ → ℕ := fun k => a*k
  have hinj : Function.Injective φ := fun x y h => Nat.eq_of_mul_eq_mul_left ha h
  have hX : 1 ≤ (n:ℝ)/a := (one_le_div ha0).mpr (by exact_mod_cast han)
  have hwsum := mangoldtWeight_summable hX
  let f := fun m : ℕ => (if a ∣ m ∧ a ≠ 0 then (vonMangoldt (m/a) : ℂ) else 0) * ee ((h:ℝ)*m/q) * (Real.exp (-((m:ℝ)/n)) : ℂ)
  have hsupp (m : ℕ) (hm : m ∉ Set.range φ) : f m = 0 := by
    have : ¬ (a ∣ m ∧ a ≠ 0) := by
      rintro ⟨⟨k, rfl⟩, _⟩
      exact hm ⟨k, rfl⟩
    simp [f, this]
  have hfk (k : ℕ) : f (φ k) = (vonMangoldt k : ℂ) * ee ((h:ℝ)*(a*k:ℕ)/q) * (Real.exp (-(((a*k:ℕ):ℝ)/n)) : ℂ) := by
    dsimp only [f, φ]
    rw [ite_eq_left ⟨dvd_mul_right a k, ha.ne'⟩, Nat.mul_div_cancel_left k ha]
  have hnorm (k : ℕ) : ‖f (φ k)‖ = ‖mangoldtWeight ((n:ℝ)/a) k‖ := by
    rw [hfk, norm_mul, norm_mul, ee_norm, mul_one, damped_norm, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg, abs_of_pos (Real.exp_pos _)]
    congr 2
    push_cast; field_simp
  have hsum : Summable (fun m => ‖f m‖) := by
    rw [← Function.Injective.summable_iff hinj (fun m hm => by rw [hsupp m hm, norm_zero])]
    exact hwsum.congr fun k => (hnorm k).symm
  refine ⟨hsum, ?_⟩
  have hterm (k : ℕ) : f (φ k) * ee (((φ k:ℕ):ℝ)*b) =
      Complex.exp (2*Real.pi*I*((h*a*k : ℕ):ℂ)/(q:ℂ)) * arcDampedWeight ((((1*a:ℕ):ℝ):ℂ)*zpt n b) k := by
    rw [hfk]
    have e1 : ee ((h:ℝ)*(a*k:ℕ)/q) = Complex.exp (2*Real.pi*I*((h*a*k : ℕ):ℂ)/(q:ℂ)) := by
      unfold ee; congr 1; push_cast; ring
    have e2 := exp_zpt hn b (a*k)
    have e3 : arcDampedWeight ((((1*a:ℕ):ℝ):ℂ)*zpt n b) k = (vonMangoldt k : ℂ) * Complex.exp (-(zpt n b * ((a*k:ℕ):ℂ))) := by
      unfold arcDampedWeight; congr 2; push_cast; ring
    rw [e1, e3, e2]
    ring
  have hs2 : Summable (fun m => f m * ee ((m:ℝ)*b)) := by
    apply Summable.of_norm
    simpa only [norm_mul, ee_norm, mul_one] using hsum
  have ht := hs2.hasSum
  have hte : ∑' m, f m * ee ((m:ℝ)*b) = ∑' k, f (φ k) * ee (((φ k:ℕ):ℝ)*b) := by
    symm
    exact hinj.tsum_eq (f := fun m => f m * ee ((m:ℝ)*b)) (by
      intro m hm
      by_contra hcon
      exact hm (by dsimp only; rw [hsupp m hcon, zero_mul]))
  rw [hte] at ht
  simp_rw [hterm] at ht
  exact ht

/-- coefficients of the smooth error -/
noncomputable def cH (q N n : ℕ) (β : ℕ → ℂ) (D : ℂ) (h m : ℕ) : ℂ :=
  (w1 N β m * ee ((h:ℝ)*m/q) - if m = 0 then 0 else D) * (Real.exp (-((m:ℝ)/n)) : ℂ)

theorem cH_sum {n : ℕ} (hn : 1 ≤ n) (q N h : ℕ) (hNn : N ≤ n) (β : ℕ → ℂ) (h0 : β 0 = 0) (D : ℂ) :
    Summable (fun m => ‖cH q N n β D h m‖) ∧
    ∀ b : ℝ, ∑' m : ℕ, cH q N n β D h m * ee ((m:ℝ)*b) = TTn q N 1 β h (zpt n b) - D * (Complex.exp (zpt n b) - 1)⁻¹ := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  let f := fun (a m : ℕ) => (if a ∣ m ∧ a ≠ 0 then (vonMangoldt (m/a) : ℂ) else 0) * ee ((h:ℝ)*m/q) * (Real.exp (-((m:ℝ)/n)) : ℂ)
  let e := fun m : ℕ => if m = 0 then (0:ℂ) else (Real.exp (-((m:ℝ)/n)) : ℂ)
  have hexp (m : ℕ) : cH q N n β D h m = ∑ a ∈ Finset.range (N+1), β a * f a m - D * e m := by
    dsimp only [cH, w1, f, e]
    rw [sub_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> ring
    · split_ifs <;> ring
  have hes : Summable (fun m => ‖e m‖) := by
    have hg := (geom_tail (z := zpt n 0) (by rw [zpt_re]; positivity)).summable.norm
    refine hg.congr fun m => ?_
    dsimp only [e]
    split_ifs
    · rfl
    · rw [exp_zpt hn]; simp [ee]
  have hfs (a : ℕ) (ha : a ∈ Finset.range (N+1)) : Summable (fun m => ‖β a * f a m‖) := by
    rcases Nat.eq_zero_or_pos a with rfl | hp
    · simp only [h0, zero_mul, norm_zero]; exact summable_zero
    · have := (single_sum hn q h a hp ((Nat.le_of_lt_succ (Finset.mem_range.mp ha)).trans hNn) 0).1
      simp only [norm_mul]
      simpa only [f, norm_mul] using this.mul_left ‖β a‖
  refine ⟨?_, fun b => ?_⟩
  · refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
      ((summable_sum hfs).add (hes.mul_left ‖D‖))
    rw [hexp]
    apply (norm_sub_le _ _).trans
    rw [norm_mul D]
    exact add_le_add (norm_sum_le _ _) le_rfl
  · have hz : 0 < (zpt n b).re := by rw [zpt_re]; positivity
    have h1 : HasSum (fun m => ∑ a ∈ Finset.range (N+1), β a * f a m * ee ((m:ℝ)*b)) (TTn q N 1 β h (zpt n b)) := by
      unfold TTn
      apply hasSum_sum
      intro a ha
      rcases Nat.eq_zero_or_pos a with rfl | hp
      · simp only [h0, zero_mul]; exact hasSum_zero
      · have := (single_sum hn q h a hp ((Nat.le_of_lt_succ (Finset.mem_range.mp ha)).trans hNn) b).2
        simpa only [f, mul_assoc] using this.mul_left (β a)
    have h2 : HasSum (fun m => D * e m * ee ((m:ℝ)*b)) (D * (Complex.exp (zpt n b) - 1)⁻¹) := by
      have := (geom_tail hz).mul_left D
      refine this.congr_fun fun m => ?_
      dsimp only [e]
      split_ifs
      · ring
      · rw [exp_zpt hn]; ring
    have h3 := h1.sub h2
    rw [← h3.tsum_eq]
    apply tsum_congr
    intro m
    rw [hexp, sub_mul, Finset.sum_mul]

theorem mainC_bound (q N g : ℕ) (hg : 0 < g) {β : ℕ → ℂ} {τ : ℝ} (hτ : 0 ≤ τ) (hβ : ∀ a, ‖β a‖ ≤ τ) :
    ‖mainC (N/g) g (gam q g β)‖ ≤ τ*(1+Real.log (N+1))/g := by
  have hg0 : (0:ℝ) < g := by exact_mod_cast hg
  unfold mainC
  apply (norm_sum_le _ _).trans
  have hterm (a : ℕ) : ‖gam q g β a / ((g*a:ℕ):ℂ)‖ ≤ τ/g*(a:ℝ)⁻¹ := by
    rw [norm_div, Complex.norm_natCast]
    push_cast
    calc
      _ ≤ τ/(g*a) := by
        apply div_le_div_of_nonneg_right (gam_norm q g hτ hβ a) (by positivity)
      _ = _ := by rw [div_mul_eq_div_div, div_eq_mul_inv (τ/g)]
  apply (Finset.sum_le_sum fun a _ => hterm a).trans
  rw [← Finset.mul_sum]
  have h1 := harm_bound (N/g)
  have h2 : Real.log (((N/g:ℕ):ℝ)+1) ≤ Real.log (N+1) := by
    apply Real.log_le_log (by positivity)
    have : ((N/g:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N g
    linarith
  calc
    _ ≤ τ/g*(1+Real.log (N+1)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem Dq_bound {T η : ℝ} (htot : ∀ q : ℕ, 0<q → (q:ℝ)/(q.totient:ℝ) ≤ T*(q:ℝ)^η) (hT : 0 < T) (hη : 0 < η)
    {q N : ℕ} (hq : 0 < q) {β : ℕ → ℂ} {τ : ℝ} (hτ : 0 ≤ τ) (hβ : ∀ a, ‖β a‖ ≤ τ) :
    ‖Dq q N β‖ ≤ q.divisors.card * (T*(q:ℝ)^η*(τ*(1+Real.log (N+1)))/q) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hl : 0 ≤ Real.log ((N:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  unfold Dq
  apply (norm_sum_le _ _).trans
  have hterm : ∀ g ∈ q.divisors, ‖((moebius (q/g):ℤ):ℂ)/((q/g).totient:ℂ) * mainC (N/g) g (gam q g β)‖ ≤
      T*(q:ℝ)^η*(τ*(1+Real.log (N+1)))/q := by
    intro g hg
    have hgq : g ∣ q := (Nat.mem_divisors.mp hg).1
    have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgq hq
    have hgr : (0:ℝ) < g := by exact_mod_cast hg0
    obtain ⟨d, hd⟩ := hgq
    have hdq : q/g = d := by rw [hd]; exact Nat.mul_div_cancel_left d hg0
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h, mul_zero] at hd; omega
      · exact h
    have hdr : (0:ℝ) < d := by exact_mod_cast hd0
    have hqgd : (q:ℝ) = g*d := by rw [hd]; push_cast; ring
    have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd0
    have hdle : (d:ℝ) ≤ q := by
      rw [hqgd]; exact le_mul_of_one_le_left hdr.le (by exact_mod_cast hg0)
    rw [hdq, norm_mul, norm_div, Complex.norm_natCast]
    have h1 : ‖((moebius d:ℤ):ℂ)‖/(d.totient:ℝ) ≤ T*(q:ℝ)^η/d := by
      have h2 := htot d hd0
      have h3 : T*(d:ℝ)^η ≤ T*(q:ℝ)^η := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdr.le hdle hη.le) hT.le
      rw [div_le_div_iff₀ hφ hdr]
      rw [div_le_iff₀ hφ] at h2
      calc
        _ ≤ 1*(d:ℝ) := mul_le_mul_of_nonneg_right (norm_moebius_le d) hdr.le
        _ = d := one_mul _
        _ ≤ T*(d:ℝ)^η*d.totient := h2
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 hφ.le
    calc
      _ ≤ (T*(q:ℝ)^η/d)*(τ*(1+Real.log (N+1))/g) :=
        mul_le_mul h1 (mainC_bound q N g hg0 hτ hβ) (norm_nonneg _) (by positivity)
      _ = _ := by rw [hqgd]; field_simp
  apply (Finset.sum_le_sum hterm).trans_eq
  rw [Finset.sum_const, nsmul_eq_mul]

theorem ee_period (m : ℕ) (b : ℝ) : ee ((m:ℝ)*(b+1)) = ee ((m:ℝ)*b) := by
  rw [mul_add, mul_one, ee_add]
  have := ee_int (m:ℤ)
  rw [Int.cast_natCast] at this
  rw [this, mul_one]

set_option maxHeartbeats 1000000 in
/-- Sharp mean square around the reduced fractions of denominator `q`. -/
theorem sharp_energy (hGRH : GRHyp) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q N : ℕ) (ξ τ : ℝ) (β : ℕ → ℂ), 2 ≤ n → 0 < q → q ≤ n → N^2 ≤ n → 1/(n:ℝ) ≤ ξ → ξ ≤ 1/2 →
      0 ≤ τ → β 0 = 0 → (∀ a, N < a → β a = 0) → (∀ a, ‖β a‖ ≤ τ) →
      ∫⁻ b in Icc (-ξ) ξ, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
        ENNReal.ofReal (‖∑ m ∈ Finset.range (n+1), (w1 N β m * ee ((h:ℝ)*m/q) - if m = 0 then 0 else Dq q N β) * ee ((m:ℝ)*b)‖^2) ≤
      ENNReal.ofReal (C * (q.divisors.card:ℝ)^2 * τ^2 * (n:ℝ)^(1+8*η) * ((N+q)*ξ)) := by
  classical
  obtain ⟨C, hC, hsm⟩ := smooth_energy hGRH hη hη'
  obtain ⟨T, hT, htot⟩ := totient_ratio_bound hη
  obtain ⟨K, hK, hlogp⟩ := log_power hη
  refine ⟨14000*K^2*(4*C + 800*T^2*K), by positivity, ?_⟩
  intro n q N ξ τ β hn2 hq hqn hNn hξ hξ1 hτ hβ0 hβN hβ
  have hn : 1 ≤ n := by omega
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqr : (q:ℝ) ≤ n := by exact_mod_cast hqn
  have hNr : (N:ℝ)^2 ≤ n := by exact_mod_cast hNn
  have hNle : N ≤ n := by
    rcases Nat.eq_zero_or_pos N with h | h
    · omega
    · nlinarith
  have hNlr : (N:ℝ) ≤ n := by exact_mod_cast hNle
  have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
  let Hs := (Finset.range q).filter (fun h => h.Coprime q)
  let D := Dq q N β
  let dv := (q.divisors.card:ℝ)
  have hdv : 0 ≤ dv := Nat.cast_nonneg _
  let L := (Real.log n + 6)^2
  have hlX : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hL36 : 1 ≤ L := by dsimp [L]; nlinarith
  have hLK : L ≤ K * (n:ℝ)^η := hlogp n hn1
  have hP0 : 0 ≤ (n:ℝ)^η := Real.rpow_nonneg hn0.le _
  -- size of the amplitude
  have hD : ‖D‖^2*q ≤ dv^2*τ^2*(T^2*K)*(n:ℝ)^(1+6*η) := by
    have h1 := Dq_bound htot hT hη hq hτ hβ (N := N)
    have hLN1 : 1+Real.log (N+1) ≤ Real.log n + 6 := by
      have h1 : (N:ℝ)+1 ≤ 2*n := by linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) hn0.ne'] at h2
      have := Real.log_two_lt_d9
      linarith
    have hLN0 : 0 ≤ Real.log ((N:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hqη : (q:ℝ)^η ≤ (n:ℝ)^η := Real.rpow_le_rpow (by linarith) hqr hη.le
    have h2 : ‖D‖ ≤ dv*(T*(n:ℝ)^η*(τ*(Real.log n+6)))/q := by
      apply h1.trans
      have hq0 : (0:ℝ) < q := by linarith
      have e1 : T*(q:ℝ)^η*(τ*(1+Real.log (N+1))) ≤ T*(n:ℝ)^η*(τ*(Real.log n+6)) := by gcongr
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e1 hq0.le) hdv).trans (le_of_eq (mul_div_assoc _ _ _).symm)
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    calc
      _ ≤ (dv*(T*(n:ℝ)^η*(τ*(Real.log n+6)))/q)^2*q := mul_le_mul_of_nonneg_right h3 (by linarith)
      _ = dv^2*τ^2*T^2*((n:ℝ)^η)^2*L/q := by dsimp only [L]; field_simp
      _ ≤ dv^2*τ^2*T^2*((n:ℝ)^η)^2*L := div_le_self (by positivity) hq1
      _ ≤ dv^2*τ^2*T^2*((n:ℝ)^η)^2*(K*(n:ℝ)^η) := by gcongr
      _ = dv^2*τ^2*(T^2*K)*((n:ℝ)^η*(n:ℝ)^η*(n:ℝ)^η) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  -- smooth bound for `|b| ≤ 1/2`
  let M₀ := (2*C + 400*(T^2*K))*dv^2*τ^2*(n:ℝ)^(1+6*η)*(N+q)
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  let Φ := fun b : ℝ => ∑ h ∈ Hs, ENNReal.ofReal (‖∑' m : ℕ, cH q N n β D h m * ee ((m:ℝ)*b)‖^2)
  have hhalf (Y : ℝ) (hY : 1/(n:ℝ) ≤ Y) (hY1 : Y ≤ 1/2) : ∫⁻ b in Icc (-Y) Y, Φ b ≤ ENNReal.ofReal (M₀*Y) := by
    have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
    have hs := hsm n Y τ q N β hn1 (by rw [div_le_iff₀ hn0] at hY; linarith) (by linarith) hq hqr hNr hτ hβ0 hβN hβ
    have hpt : ∀ b ∈ Icc (-Y) Y, Φ b ≤ ENNReal.ofReal 2 * ∑ h ∈ Hs, ENNReal.ofReal (‖TTn q N 1 β h (zpt n b) - D / zpt n b‖^2) +
        ENNReal.ofReal (200*‖D‖^2*q) := by
      intro b hb
      have hz : 0 < (zpt n b).re := by rw [zpt_re]; positivity
      have him : |(zpt n b).im| ≤ Real.pi := by
        have e : (zpt n b).im = -(2*Real.pi*b) := by simp [zpt, Complex.mul_re, Complex.mul_im]
        rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
        have : |b| ≤ 1/2 := (abs_le.mpr hb).trans hY1
        nlinarith [Real.pi_pos]
      have hc := inv_exp_close hz him
      have hone (h : ℕ) : ENNReal.ofReal (‖∑' m : ℕ, cH q N n β D h m * ee ((m:ℝ)*b)‖^2) ≤
          ENNReal.ofReal 2 * ENNReal.ofReal (‖TTn q N 1 β h (zpt n b) - D / zpt n b‖^2) + ENNReal.ofReal (200*‖D‖^2) := by
        rw [(cH_sum hn q N h hNle β hβ0 D).2 b, ← ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have e : TTn q N 1 β h (zpt n b) - D * (Complex.exp (zpt n b) - 1)⁻¹ = (TTn q N 1 β h (zpt n b) - D / zpt n b) -
            D * ((Complex.exp (zpt n b) - 1)⁻¹ - (zpt n b)⁻¹) := by rw [div_eq_mul_inv]; ring
        rw [e]
        have h1 : ‖D * ((Complex.exp (zpt n b) - 1)⁻¹ - (zpt n b)⁻¹)‖ ≤ ‖D‖*10 := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (TTn q N 1 β h (zpt n b) - D / zpt n b) _).trans (add_le_add le_rfl h1)) 2
        refine h2.trans ?_
        nlinarith only [sq_nonneg (‖TTn q N 1 β h (zpt n b) - D / zpt n b‖ - ‖D‖*10)]
      calc
        Φ b ≤ ∑ h ∈ Hs, (ENNReal.ofReal 2 * ENNReal.ofReal (‖TTn q N 1 β h (zpt n b) - D / zpt n b‖^2) + ENNReal.ofReal (200*‖D‖^2)) :=
          Finset.sum_le_sum fun h _ => hone h
        _ = ENNReal.ofReal 2 * ∑ h ∈ Hs, ENNReal.ofReal (‖TTn q N 1 β h (zpt n b) - D / zpt n b‖^2) + Hs.card * ENNReal.ofReal (200*‖D‖^2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          gcongr
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hcard : (Hs.card:ℝ) ≤ q := by
            have : Hs.card ≤ q := (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
            exact_mod_cast this
          nlinarith [sq_nonneg ‖D‖]
    apply (setLIntegral_mono' measurableSet_Icc hpt).trans
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const, Real.volume_Icc]
    apply (add_le_add (mul_le_mul_right hs _) le_rfl).trans
    rw [← ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by
      apply mul_nonneg (by positivity); linarith)]
    apply ENNReal.ofReal_le_ofReal
    have hNq1 : 1 ≤ (N:ℝ)+q := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have h2 : 200*‖D‖^2*q*(Y - -Y) ≤ 400*(T^2*K)*dv^2*τ^2*(n:ℝ)^(1+6*η)*(N+q)*Y := by
      calc
        _ = 400*(‖D‖^2*q)*Y := by ring
        _ ≤ 400*(dv^2*τ^2*(T^2*K)*(n:ℝ)^(1+6*η))*Y := by gcongr
        _ = 400*(T^2*K)*dv^2*τ^2*(n:ℝ)^(1+6*η)*1*Y := by ring
        _ ≤ _ := by gcongr
    calc
      _ ≤ 2*(C*dv^2*τ^2*(n:ℝ)^(1+6*η)*((N+q)*Y)) + 400*(T^2*K)*dv^2*τ^2*(n:ℝ)^(1+6*η)*(N+q)*Y := add_le_add le_rfl h2
      _ = _ := by dsimp only [M₀]; ring
  -- periodicity
  have hper (b : ℝ) : Φ (b+1) = Φ b := by
    dsimp only [Φ]
    apply Finset.sum_congr rfl
    intro h _
    simp only [ee_period]
  have hfull (Y : ℝ) (hY : 1/(n:ℝ) ≤ Y) (hY1 : Y ≤ 1) : ∫⁻ b in Icc (-Y) Y, Φ b ≤ ENNReal.ofReal ((2*M₀)*Y) := by
    have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
    by_cases hsm : Y ≤ 1/2
    · exact (hhalf Y hY hsm).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    · have hbig : 1/2 < Y := not_le.mp hsm
      have hh := hhalf (1/2) (by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith) le_rfl
      have hcover : Icc (-Y) Y ⊆ Icc (-1:ℝ) (-(1/2)) ∪ (Icc (-(1/2):ℝ) (1/2) ∪ Icc (1/2:ℝ) 1) := by
        intro b hb
        rcases le_total b (-(1/2)) with h | h
        · left; exact ⟨by linarith [hb.1], h⟩
        · right
          rcases le_total b (1/2) with h2 | h2
          · left; exact ⟨h, h2⟩
          · right; exact ⟨h2, by linarith [hb.2]⟩
      have hl : ∫⁻ b in Icc (-1:ℝ) (-(1/2)), Φ b = ∫⁻ b in Icc (0:ℝ) (1/2), Φ b := by
        rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
          ← lintegral_sub_right_eq_self (fun b => (Icc (-1:ℝ) (-(1/2))).indicator Φ b) 1]
        apply lintegral_congr
        intro b
        by_cases hb : b ∈ Icc (0:ℝ) (1/2)
        · rw [indicator_of_mem hb, indicator_of_mem (show b-1 ∈ Icc (-1:ℝ) (-(1/2)) from ⟨by linarith [hb.1], by linarith [hb.2]⟩)]
          have := hper (b-1)
          rw [sub_add_cancel] at this
          exact this.symm
        · rw [indicator_of_notMem hb, indicator_of_notMem]
          intro h; exact hb ⟨by linarith [h.1], by linarith [h.2]⟩
      have hr : ∫⁻ b in Icc (1/2:ℝ) 1, Φ b = ∫⁻ b in Icc (-(1/2):ℝ) 0, Φ b := by
        rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
          ← lintegral_add_right_eq_self (fun b => (Icc (1/2:ℝ) 1).indicator Φ b) 1]
        apply lintegral_congr
        intro b
        by_cases hb : b ∈ Icc (-(1/2):ℝ) 0
        · rw [indicator_of_mem hb, indicator_of_mem (show b+1 ∈ Icc (1/2:ℝ) 1 from ⟨by linarith [hb.1], by linarith [hb.2]⟩), hper]
        · rw [indicator_of_notMem hb, indicator_of_notMem]
          intro h; exact hb ⟨by linarith [h.1], by linarith [h.2]⟩
      have hs1 : ∫⁻ b in Icc (0:ℝ) (1/2), Φ b ≤ ∫⁻ b in Icc (-(1/2):ℝ) (1/2), Φ b :=
        lintegral_mono_set (Icc_subset_Icc (by norm_num) le_rfl)
      have hs2 : ∫⁻ b in Icc (-(1/2):ℝ) 0, Φ b ≤ ∫⁻ b in Icc (-(1/2):ℝ) (1/2), Φ b :=
        lintegral_mono_set (Icc_subset_Icc le_rfl (by norm_num))
      have hsumΦ : ∫⁻ b in Icc (0:ℝ) (1/2), Φ b + 0 ≤ ∫⁻ b in Icc (-(1/2):ℝ) (1/2), Φ b := by simpa using hs1
      -- the two outer pieces together equal one period
      have hcomb : (∫⁻ b in Icc (0:ℝ) (1/2), Φ b) + ∫⁻ b in Icc (-(1/2):ℝ) 0, Φ b ≤ ∫⁻ b in Icc (-(1/2):ℝ) (1/2), Φ b := by
        have e1 : ∫⁻ b in Icc (0:ℝ) (1/2), Φ b = ∫⁻ b in Ioc (0:ℝ) (1/2), Φ b := setLIntegral_congr Ioc_ae_eq_Icc.symm
        rw [e1, add_comm, ← lintegral_union measurableSet_Ioc (by
          rw [Set.disjoint_left]; intro x h1 h2; exact absurd h1.2 (not_le.mpr h2.1))]
        apply lintegral_mono_set
        rintro x (h | h)
        · exact ⟨h.1, by linarith [h.2]⟩
        · exact ⟨by linarith [h.1], h.2⟩
      calc
        _ ≤ ∫⁻ b in Icc (-1:ℝ) (-(1/2)) ∪ (Icc (-(1/2):ℝ) (1/2) ∪ Icc (1/2:ℝ) 1), Φ b := lintegral_mono_set hcover
        _ ≤ (∫⁻ b in Icc (-1:ℝ) (-(1/2)), Φ b) + ((∫⁻ b in Icc (-(1/2):ℝ) (1/2), Φ b) + ∫⁻ b in Icc (1/2:ℝ) 1, Φ b) :=
          (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
        _ = ((∫⁻ b in Icc (0:ℝ) (1/2), Φ b) + ∫⁻ b in Icc (-(1/2):ℝ) 0, Φ b) + ∫⁻ b in Icc (-(1/2):ℝ) (1/2), Φ b := by
          rw [hl, hr]; ring
        _ ≤ ENNReal.ofReal (M₀*(1/2)) + ENNReal.ofReal (M₀*(1/2)) := add_le_add (hcomb.trans hh) hh
        _ = ENNReal.ofReal M₀ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)
  have htr := trunc_energy Hs (fun h m => cH q N n β D h m) (fun h _ => (cH_sum hn q N h hNle β hβ0 D).1) hn
    (M := 2*M₀) (ξ := ξ) (by positivity) hξ hξ1 hfull
  have hid (h m : ℕ) (b : ℝ) : cH q N n β D h m * (Real.exp ((m:ℝ)/n) : ℂ) * ee ((m:ℝ)*b) =
      (w1 N β m * ee ((h:ℝ)*m/q) - if m = 0 then 0 else Dq q N β) * ee ((m:ℝ)*b) := by
    unfold cH
    have : (Real.exp (-((m:ℝ)/n)) : ℂ) * (Real.exp ((m:ℝ)/n) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    linear_combination ((w1 N β m * ee ((h:ℝ)*m/q) - if m = 0 then 0 else Dq q N β) * ee ((m:ℝ)*b)) * this
  simp only [hid] at htr
  apply htr.trans
  apply ENNReal.ofReal_le_ofReal
  have hl3 : (1+Real.log (n+2))^3 ≤ K^2*(n:ℝ)^(2*η) := by
    have h1 : Real.log ((n:ℝ)+2) ≤ Real.log n + 1 := by
      have h2 : (n:ℝ)+2 ≤ 2*n := by linarith
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_mul (by norm_num) hn0.ne'] at h3
      have := Real.log_two_lt_d9
      linarith
    have h0 : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith)
    have h4 : (1+Real.log (n+2))^3 ≤ L^2 := by
      have h5 : 1+Real.log ((n:ℝ)+2) ≤ Real.log n + 6 := by linarith
      have h6 := pow_le_pow_left₀ (by linarith) h5 3
      apply h6.trans
      dsimp only [L]
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have h7 := pow_le_pow_left₀ (by linarith) hLK 2
    rw [mul_pow, ← Real.rpow_natCast ((n:ℝ)^η) 2, ← Real.rpow_mul hn0.le, show η*((2:ℕ):ℝ) = 2*η by push_cast; ring] at h7
    exact h4.trans h7
  calc
    _ ≤ 14000*(K^2*(n:ℝ)^(2*η))*(2*M₀)*ξ := by gcongr
    _ = 14000*K^2*(4*C+800*(T^2*K))*dv^2*τ^2*((n:ℝ)^(2*η)*(n:ℝ)^(1+6*η))*((N+q)*ξ) := by dsimp only [M₀]; ring
    _ = _ := by
      rw [← Real.rpow_add hn0, show 2*η+(1+6*η) = 1+8*η by ring]
      dsimp only [dv]; ring

end HalfW

end

section

namespace HalfW

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression GoldbachDensityCircle WindowL2 ArithmeticFunction
open scoped Topology Interval ENNReal ComplexConjugate

/-- the geometric main term -/
noncomputable def geo (n : ℕ) (b : ℝ) : ℂ := ∑ m ∈ Finset.Icc 1 n, ee ((m:ℝ)*b)

theorem geo_cont (n : ℕ) : Continuous (geo n) := by
  unfold geo
  exact continuous_finsetSum _ fun m _ => ee_cont.comp (continuous_const.mul continuous_id)

theorem geo_le (n : ℕ) (b : ℝ) : ‖geo n b‖ ≤ n := by
  unfold geo
  apply (norm_sum_le _ _).trans
  simp [ee_norm]

theorem geo_decay (n : ℕ) {b : ℝ} (hb0 : b ≠ 0) (hb : |b| ≤ 1/2) : ‖geo n b‖ ≤ 1/(2*|b|) := by
  have hbp : 0 < |b| := abs_pos.mpr hb0
  have hlow : 4*|b| ≤ ‖ee b - 1‖ := by
    have h1 : ‖ee b - 1‖ = 2*|Real.sin (Real.pi*b)| := by
      have e : ee b - 1 = ee (b/2) * (2*I*(Real.sin (Real.pi*b) : ℂ)) := by
        have h2 : ee b = ee (b/2) * ee (b/2) := by rw [← ee_add]; congr 1; ring
        have h3 : ee (b/2) * ee (-(b/2)) = 1 := by rw [← ee_add]; simp [ee]
        have h4 : ee (b/2) - ee (-(b/2)) = 2*I*(Real.sin (Real.pi*b) : ℂ) := by
          unfold ee
          rw [show ((2*Real.pi*(b/2) : ℝ):ℂ)*I = ((Real.pi*b : ℝ):ℂ)*I by push_cast; ring,
            show ((2*Real.pi*(-(b/2)) : ℝ):ℂ)*I = (-((Real.pi*b : ℝ):ℂ))*I by push_cast; ring,
            Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
          ring
        rw [← h4, mul_sub, h3, ← h2]
      rw [e, norm_mul, ee_norm, one_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [h1]
    have h3 := Real.mul_le_sin (x := Real.pi*|b|) (by positivity) (by nlinarith [Real.pi_pos])
    have h4 : 2/Real.pi*(Real.pi*|b|) = 2*|b| := by field_simp
    rw [h4] at h3
    have h5 : Real.sin (Real.pi*|b|) ≤ |Real.sin (Real.pi*b)| := by
      rcases abs_cases b with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact le_abs_self _
      · rw [h, mul_neg, Real.sin_neg]; exact neg_le_abs _
    linarith
  have hne : ee b ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hlow; linarith
  have hpow (k : ℕ) : ee ((k:ℝ)*b) = ee b ^ k := by
    unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hg : geo n b = ee b * ((ee b ^ n - 1)/(ee b - 1)) := by
    unfold geo
    rw [← geom_sum_eq hne, Finset.mul_sum]
    rw [show Finset.Icc 1 n = Finset.Ico 1 (n+1) from rfl, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro k _
    rw [hpow, pow_add, pow_one]
  rw [hg, norm_mul, ee_norm, one_mul, norm_div]
  have hnum : ‖ee b ^ n - 1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_pow, ee_norm, one_pow, norm_one]; norm_num
  calc
    _ ≤ 2/(4*|b|) := by gcongr
    _ = _ := by field_simp; ring

/-- energy of the main term over a set of offsets -/
noncomputable def cq (q n : ℕ) : ℂ := ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q), ee (-((n:ℝ)*h/q))

/-- the contribution of one denominator -/
theorem q_piece (S : ℝ → ℂ) (hS : Continuous S) (n q : ℕ) (D : ℂ) {A : Set ℝ} (hA : MeasurableSet A) {ξ E lam : ℝ}
    (hAξ : A ⊆ Icc (-ξ) ξ) (hlam : 0 < lam) (hE : 0 ≤ E)
    (hen : ∫⁻ b in Icc (-ξ) ξ, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
      ENNReal.ofReal (‖S ((h:ℝ)/q + b) - D * geo n b‖^2) ≤ ENNReal.ofReal E) :
    ‖∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q), ∫ b in A, S ((h:ℝ)/q + b)^2 * ee (-((n:ℝ)*((h:ℝ)/q + b)))‖ ≤
      (‖cq q n‖ + q/lam) * (∫ b in A, ‖D * geo n b‖^2) + (1+lam)*E := by
  classical
  let Hs := (Finset.range q).filter (fun h => h.Coprime q)
  let P := fun b : ℝ => D * geo n b
  let R := fun (h : ℕ) (b : ℝ) => S ((h:ℝ)/q + b) - P b
  have hP : Continuous P := continuous_const.mul (geo_cont n)
  have hR (h : ℕ) : Continuous (R h) := (hS.comp (continuous_const.add continuous_id)).sub hP
  have hint (f : ℝ → ℂ) (hf : Continuous f) : IntegrableOn f A := (hf.integrableOn_Icc (a := -ξ) (b := ξ)).mono_set hAξ
  have hintr (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f A := (hf.integrableOn_Icc (a := -ξ) (b := ξ)).mono_set hAξ
  have hEreal : ∑ h ∈ Hs, ∫ b in A, ‖R h b‖^2 ≤ E := by
    have h1 : ∫ b in Icc (-ξ) ξ, ∑ h ∈ Hs, ‖R h b‖^2 ≤ E := by
      have hc : Continuous (fun b => ∑ h ∈ Hs, ‖R h b‖^2) := continuous_finsetSum _ fun h _ => (hR h).norm.pow 2
      have h2 := ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc (a := -ξ) (b := ξ) (μ := volume))
        (Eventually.of_forall fun b => Finset.sum_nonneg fun h _ => sq_nonneg (‖R h b‖))
      have h3 : ∫⁻ b in Icc (-ξ) ξ, ENNReal.ofReal (∑ h ∈ Hs, ‖R h b‖^2) ≤ ENNReal.ofReal E := by
        simp_rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => sq_nonneg _)]
        exact hen
      rw [← h2] at h3
      exact (ENNReal.ofReal_le_ofReal_iff hE).mp h3
    have hRi (h : ℕ) : IntegrableOn (fun b => ‖R h b‖^2) A := hintr _ ((hR h).norm.pow 2)
    have hRc : Continuous (fun b => ∑ h ∈ Hs, ‖R h b‖^2) := continuous_finsetSum _ fun h _ => (hR h).norm.pow 2
    rw [← integral_finsetSum _ fun h _ => hRi h]
    apply le_trans _ h1
    apply setIntegral_mono_set
    · exact hRc.integrableOn_Icc
    · exact Eventually.of_forall fun b => Finset.sum_nonneg fun h _ => sq_nonneg _
    · exact Eventually.of_forall hAξ
  let m := ∫ b in A, ‖P b‖^2
  have hm : 0 ≤ m := integral_nonneg fun b => sq_nonneg _
  -- split
  have hsp (h : ℕ) (b : ℝ) : S ((h:ℝ)/q + b)^2 * ee (-((n:ℝ)*((h:ℝ)/q + b))) =
      ee (-((n:ℝ)*h/q)) * (P b^2 * ee (-((n:ℝ)*b))) + (2*P b*R h b + R h b^2) * ee (-((n:ℝ)*((h:ℝ)/q + b))) := by
    have e : ee (-((n:ℝ)*((h:ℝ)/q + b))) = ee (-((n:ℝ)*h/q)) * ee (-((n:ℝ)*b)) := by
      rw [← ee_add]; congr 1; ring
    have e2 : S ((h:ℝ)/q + b) = P b + R h b := by dsimp only [R]; ring
    rw [e, e2]; ring
  have hc1 : Continuous (fun b => P b^2 * ee (-((n:ℝ)*b))) := (hP.pow 2).mul (ee_cont.comp (by fun_prop))
  have hc2 (h : ℕ) : Continuous (fun b => (2*P b*R h b + R h b^2) * ee (-((n:ℝ)*((h:ℝ)/q + b)))) := by
    have := hR h
    exact (((continuous_const.mul hP).mul this).add (this.pow 2)).mul (ee_cont.comp (by fun_prop))
  have hone (h : ℕ) : ∫ b in A, S ((h:ℝ)/q + b)^2 * ee (-((n:ℝ)*((h:ℝ)/q + b))) =
      ee (-((n:ℝ)*h/q)) * (∫ b in A, P b^2 * ee (-((n:ℝ)*b))) + ∫ b in A, (2*P b*R h b + R h b^2) * ee (-((n:ℝ)*((h:ℝ)/q + b))) := by
    simp_rw [hsp h]
    rw [integral_add ((hint _ hc1).const_mul _) (hint _ (hc2 h)), integral_const_mul]
  have hbd2 (h : ℕ) : ‖∫ b in A, (2*P b*R h b + R h b^2) * ee (-((n:ℝ)*((h:ℝ)/q + b)))‖ ≤ (1/lam)*m + (1+lam)*∫ b in A, ‖R h b‖^2 := by
    have hb (b : ℝ) : ‖(2*P b*R h b + R h b^2) * ee (-((n:ℝ)*((h:ℝ)/q + b)))‖ ≤ (1/lam)*‖P b‖^2 + (1+lam)*‖R h b‖^2 := by
      rw [norm_mul, ee_norm, mul_one]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
      have e : (1/lam)*‖P b‖^2 + (1+lam)*‖R h b‖^2 - (2*‖P b‖*‖R h b‖ + ‖R h b‖^2) = (1/lam)*(‖P b‖ - lam*‖R h b‖)^2 := by
        field_simp; ring
      have : 0 ≤ (1/lam)*(‖P b‖ - lam*‖R h b‖)^2 := by positivity
      linarith
    have i1 : IntegrableOn (fun b => (1/lam)*‖P b‖^2) A := (hintr _ (hP.norm.pow 2)).const_mul _
    have i2 : IntegrableOn (fun b => (1+lam)*‖R h b‖^2) A := (hintr _ ((hR h).norm.pow 2)).const_mul _
    have h1 := norm_integral_le_of_norm_le (i1.add i2) (Eventually.of_forall hb)
    apply h1.trans_eq
    have h2 := integral_add i1 i2
    rw [integral_const_mul, integral_const_mul] at h2
    exact h2
  have hmainn : ‖∫ b in A, P b^2 * ee (-((n:ℝ)*b))‖ ≤ m := by
    have hPi : IntegrableOn (fun b => ‖P b‖^2) A := hintr _ (hP.norm.pow 2)
    apply norm_integral_le_of_norm_le hPi
    refine Eventually.of_forall fun b => le_of_eq ?_
    rw [norm_mul, ee_norm, mul_one, norm_pow]
  have hsum : ∑ h ∈ Hs, ∫ b in A, S ((h:ℝ)/q + b)^2 * ee (-((n:ℝ)*((h:ℝ)/q + b))) =
      cq q n * (∫ b in A, P b^2 * ee (-((n:ℝ)*b))) + ∑ h ∈ Hs, ∫ b in A, (2*P b*R h b + R h b^2) * ee (-((n:ℝ)*((h:ℝ)/q + b))) := by
    simp_rw [hone]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
  change ‖∑ h ∈ Hs, ∫ b in A, S ((h:ℝ)/q + b)^2 * ee (-((n:ℝ)*((h:ℝ)/q + b)))‖ ≤ (‖cq q n‖ + q/lam) * m + (1+lam)*E
  rw [hsum]
  have hcard : (Hs.card:ℝ) ≤ q := by
    have : Hs.card ≤ q := (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
    exact_mod_cast this
  calc
    _ ≤ ‖cq q n‖*m + ∑ h ∈ Hs, ((1/lam)*m + (1+lam)*∫ b in A, ‖R h b‖^2) := by
      apply (norm_add_le _ _).trans
      apply add_le_add
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hmainn (norm_nonneg _)
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => hbd2 h)
    _ = ‖cq q n‖*m + (Hs.card*((1/lam)*m) + (1+lam)*∑ h ∈ Hs, ∫ b in A, ‖R h b‖^2) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ ‖cq q n‖*m + (q*((1/lam)*m) + (1+lam)*E) := by gcongr
    _ = _ := by ring

/-- bound for the Ramanujan-type sum -/
theorem cq_bound {q n : ℕ} (hq : 0 < q) (_hn : 0 < n) : ‖cq q n‖ ≤ ∑ d ∈ (q.gcd n).divisors, (d:ℝ) := by
  classical
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hphase (h : ℕ) : ee (-((n:ℝ)*h/q)) = rationalPhase n q h := by
    unfold ee rationalPhase; congr 1; push_cast; ring
  have hmob : cq q n = ∑ d ∈ q.divisors, ((moebius d:ℤ):ℂ) * ∑ h ∈ (Finset.range q).filter (fun h => d ∣ h), rationalPhase n q h := by
    unfold cq
    simp_rw [hphase]
    rw [Finset.sum_filter]
    have h1 (h : ℕ) : (if h.Coprime q then rationalPhase n q h else 0) =
        ∑ d ∈ q.divisors, if d ∣ h then ((moebius d:ℤ):ℂ) * rationalPhase n q h else 0 := by
      have h2 : ∑ d ∈ (h.gcd q).divisors, (moebius d:ℤ) = if h.gcd q = 1 then 1 else 0 := by
        have := congrFun (congrArg DFunLike.coe coe_zeta_mul_moebius) (h.gcd q)
        have h3 : ((moebius * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)) (h.gcd q)) = (1 : ArithmeticFunction ℤ) (h.gcd q) := by
          rw [moebius_mul_coe_zeta]
        rw [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h3
        exact h3
      have hgcd0 : h.gcd q ≠ 0 := (Nat.gcd_pos_of_pos_right h hq).ne'
      have h4 : q.divisors.filter (fun d => d ∣ h) = (h.gcd q).divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨a, _⟩, b⟩; exact ⟨⟨b, a⟩, hgcd0⟩
        · rintro ⟨⟨a, b⟩, _⟩; exact ⟨⟨b, hq.ne'⟩, a⟩
      rw [← Finset.sum_filter, h4, ← Finset.sum_mul]
      have h5 : (∑ d ∈ (h.gcd q).divisors, ((moebius d:ℤ):ℂ)) = if h.gcd q = 1 then 1 else 0 := by
        rw [← Int.cast_sum, h2]; split_ifs <;> simp
      rw [h5]
      by_cases hc : h.gcd q = 1
      · rw [ite_eq_left (show h.Coprime q from hc), ite_eq_left hc, one_mul]
      · rw [ite_eq_right (show ¬ h.Coprime q from hc), ite_eq_right hc, zero_mul]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum, Finset.sum_filter]
  have hinner (d : ℕ) (hd : d ∈ q.divisors) : ‖∑ h ∈ (Finset.range q).filter (fun h => d ∣ h), rationalPhase n q h‖ =
      if q/d ∣ n then ((q/d:ℕ):ℝ) else 0 := by
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq hq
    obtain ⟨k, rfl⟩ := hdq
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hq; omega
      · exact h
    rw [Nat.mul_div_cancel_left k hd0]
    have he : (Finset.range (d*k)).filter (fun a => d∣a) = (Finset.range k).image (fun j => d*j) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
      constructor
      · rintro ⟨hlt,j,rfl⟩
        exact ⟨j,(Nat.mul_lt_mul_left hd0).mp hlt,rfl⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨Nat.mul_lt_mul_of_pos_left hj hd0,dvd_mul_right ..⟩
    rw [he,Finset.sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hd0 h)]
    have h1 : ∑ j ∈ Finset.range k, rationalPhase n (d*k) (d*j) = ∑ j ∈ Finset.range k, rationalPhase n k j := by
      apply Finset.sum_congr rfl
      intro j _
      unfold rationalPhase
      congr 1
      have hh : (d:ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
      push_cast
      field_simp
    rw [h1, complete_rational_sum hk0]
    split_ifs
    · rw [Complex.norm_natCast]
    · exact norm_zero
  rw [hmob]
  calc
    _ ≤ ∑ d ∈ q.divisors, (if q/d ∣ n then ((q/d:ℕ):ℝ) else 0) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro d hd
      rw [norm_mul, hinner d hd]
      apply mul_le_of_le_one_left
      · split_ifs <;> positivity
      · exact norm_moebius_le d
    _ = ∑ d ∈ q.divisors, (if d ∣ n then (d:ℝ) else 0) := Nat.sum_div_divisors q (fun d => if d ∣ n then (d:ℝ) else 0)
    _ = ∑ d ∈ (q.gcd n).divisors, (d:ℝ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨⟨a, b⟩, (Nat.gcd_pos_of_pos_left n hq).ne'⟩
      · rintro ⟨⟨a, b⟩, _⟩; exact ⟨⟨a, hq.ne'⟩, b⟩

/-- the Vaughan weight -/
noncomputable def wT (U L Q m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors with L < a ∧ a ≤ Q ∧ U < m / a,
    (∑ d ∈ a.divisors with U < d, (((moebius : ℕ → ℤ) d : ℤ) : ℝ)) * (vonMangoldt : ℕ → ℝ) (m / a)

noncomputable def betaT (U L Q a : ℕ) : ℂ :=
  if L < a ∧ a ≤ Q then ((∑ d ∈ a.divisors with U < d, (((moebius : ℕ → ℤ) d : ℤ) : ℝ) : ℝ) : ℂ) else 0

theorem betaT_norm (U L Q a : ℕ) : ‖betaT U L Q a‖ ≤ a.divisors.card := by
  unfold betaT
  split_ifs
  · rw [Complex.norm_real]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ d ∈ a.divisors.filter (fun d => U < d), (1:ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        have := norm_moebius_le d
        rw [Complex.norm_intCast] at this
        rw [Real.norm_eq_abs]; exact this
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_filter_le _ _
  · rw [norm_zero]; positivity

theorem wT_eq (U L Q m : ℕ) : ((wT U L Q m : ℝ) : ℂ) =
    ∑ a ∈ Finset.range (Q+1), if a ∣ m ∧ a ≠ 0 ∧ m ≠ 0 ∧ U < m/a then betaT U L Q a * (vonMangoldt (m/a) : ℂ) else 0 := by
  classical
  unfold wT betaT
  rw [← Finset.sum_filter]
  push_cast
  have hsub : (m.divisors.filter (fun a => L < a ∧ a ≤ Q ∧ U < m / a)) ⊆
      (Finset.range (Q+1)).filter (fun a => a ∣ m ∧ a ≠ 0 ∧ m ≠ 0 ∧ U < m/a) := by
    intro a ha
    obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.mp ha
    obtain ⟨h5, h6⟩ := Nat.mem_divisors.mp h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h3), h5, by omega, h6, h4⟩
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.mp ha
    rw [ite_eq_left ⟨h2, h3⟩]
  · intro a ha hna
    obtain ⟨h1, h2, h3, h4, h5⟩ := Finset.mem_filter.mp ha
    have : ¬ (L < a ∧ a ≤ Q) := by
      rintro ⟨h6, h7⟩
      exact hna (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h2, h4⟩, h6, h7, h5⟩)
    rw [ite_eq_right this, zero_mul]

theorem w_diff (U L Q n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (hβ : ∀ a, ‖betaT U L Q a‖ ≤ τ) :
    ∑ m ∈ Finset.range (n+1), ‖((wT U L Q m : ℝ) : ℂ) - w1 Q (betaT U L Q) m‖ ≤ (Q+1)*(τ*(U+1)^2) := by
  classical
  have hd (m : ℕ) : ((wT U L Q m : ℝ) : ℂ) - w1 Q (betaT U L Q) m =
      ∑ a ∈ Finset.range (Q+1), if a ∣ m ∧ a ≠ 0 ∧ m ≠ 0 ∧ m/a ≤ U then -(betaT U L Q a * (vonMangoldt (m/a) : ℂ)) else 0 := by
    rw [wT_eq, w1, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h1 : a ∣ m ∧ a ≠ 0
    · by_cases hm : m = 0
      · subst hm
        simp
      · by_cases h2 : U < m/a
        · simp [h1, hm, h2, not_le.mpr h2]
        · simp [h1, hm, h2, not_lt.mp h2]
    · have h3 : ¬ (a ∣ m ∧ a ≠ 0 ∧ m ≠ 0 ∧ U < m/a) := fun h => h1 ⟨h.1, h.2.1⟩
      have h4 : ¬ (a ∣ m ∧ a ≠ 0 ∧ m ≠ 0 ∧ m/a ≤ U) := fun h => h1 ⟨h.1, h.2.1⟩
      simp [h1, h3, h4]
  have hb (m : ℕ) : ‖((wT U L Q m : ℝ) : ℂ) - w1 Q (betaT U L Q) m‖ ≤
      ∑ a ∈ Finset.range (Q+1), if a ∣ m ∧ a ≠ 0 ∧ m ≠ 0 ∧ m/a ≤ U then τ*U else 0 := by
    rw [hd]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro a _
    split_ifs with h
    · rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      have h1 : vonMangoldt (m/a) ≤ (U:ℝ) := by
        rcases Nat.eq_zero_or_pos (m/a) with h0 | h0
        · rw [h0]; simp
        · have h2 : (0:ℝ) < ((m/a:ℕ):ℝ) := by exact_mod_cast h0
          have h3 := Real.log_le_sub_one_of_pos h2
          have h4 : ((m/a:ℕ):ℝ) ≤ U := by exact_mod_cast h.2.2.2
          exact vonMangoldt_le_log.trans (by linarith)
      exact mul_le_mul (hβ a) h1 vonMangoldt_nonneg hτ
    · exact norm_zero.le
  apply (Finset.sum_le_sum fun m _ => hb m).trans
  rw [Finset.sum_comm]
  have hin (a : ℕ) : ∑ m ∈ Finset.range (n+1), (if a ∣ m ∧ a ≠ 0 ∧ m ≠ 0 ∧ m/a ≤ U then τ*U else 0) ≤ τ*(U+1)^2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range (n+1)).filter (fun m => a ∣ m ∧ a ≠ 0 ∧ m ≠ 0 ∧ m/a ≤ U)).card ≤ U+1 := by
      rw [← Finset.card_range (U+1)]
      apply Finset.card_le_card_of_injOn (fun m => m/a)
      · intro m hm
        have := (Finset.mem_filter.mp hm).2.2.2.2
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le this))
      · intro m hm m' hm' h
        have h1 := (Finset.mem_filter.mp hm).2
        have h2 := (Finset.mem_filter.mp hm').2
        dsimp only at h
        rw [← Nat.div_mul_cancel h1.1, ← Nat.div_mul_cancel h2.1, h]
    have hc : (((Finset.range (n+1)).filter (fun m => a ∣ m ∧ a ≠ 0 ∧ m ≠ 0 ∧ m/a ≤ U)).card : ℝ) ≤ U+1 := by exact_mod_cast hcard
    calc
      _ ≤ ((U:ℝ)+1)*(τ*(U+1)) := by gcongr; linarith
      _ = _ := by ring
  apply (Finset.sum_le_sum fun a _ => hin a).trans_eq
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- the exponential sum of the weight -/
noncomputable def ST (U L Q n : ℕ) (t : ℝ) : ℂ := ∑ m ∈ Finset.range (n+1), ((wT U L Q m : ℝ) : ℂ) * ee ((m:ℝ)*t)

theorem ST_cont (U L Q n : ℕ) : Continuous (ST U L Q n) := by
  unfold ST
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (ee_cont.comp (continuous_const.mul continuous_id))

theorem ST_period (U L Q n : ℕ) (t : ℝ) : ST U L Q n (t+1) = ST U L Q n t := by
  unfold ST; simp only [ee_period]

/-- mean square of the true sum around the fractions of denominator `q` -/
theorem true_energy (hGRH : GRHyp) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q U L Q : ℕ) (ξ τ : ℝ), 2 ≤ n → 0 < q → q ≤ n → Q^2 ≤ n → (Q+1)^2*(U+1)^4 ≤ 100*n → 1/(n:ℝ) ≤ ξ → ξ ≤ 1/2 →
      1 ≤ τ → (∀ a, a ≤ n → (a.divisors.card:ℝ) ≤ τ) →
      ∫⁻ b in Icc (-ξ) ξ, ∑ h ∈ (Finset.range q).filter (fun h => h.Coprime q),
        ENNReal.ofReal (‖ST U L Q n ((h:ℝ)/q + b) - Dq q Q (betaT U L Q) * geo n b‖^2) ≤
      ENNReal.ofReal (C * τ^4 * (n:ℝ)^(1+8*η) * ((Q+q)*ξ)) := by
  classical
  obtain ⟨C, hC, hsh⟩ := sharp_energy hGRH hη hη'
  refine ⟨2*C+400, by positivity, ?_⟩
  intro n q U L Q ξ τ hn2 hq hqn hQn hUQ hξ hξ1 hτ1 hdivs
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
  have hτ : 0 ≤ τ := by linarith
  have hQle : Q ≤ n := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · omega
    · nlinarith
  let β := betaT U L Q
  let D := Dq q Q β
  have hβ (a : ℕ) : ‖β a‖ ≤ τ := by
    by_cases ha : a ≤ Q
    · exact (betaT_norm U L Q a).trans (hdivs a (ha.trans hQle))
    · have : β a = 0 := by
        dsimp only [β, betaT]
        exact ite_eq_right (fun h => ha h.2)
      rw [this, norm_zero]; exact hτ
  have hβ0 : β 0 = 0 := by dsimp only [β, betaT]; exact ite_eq_right (fun h => Nat.not_lt_zero _ h.1)
  have hβN (a : ℕ) (ha : Q < a) : β a = 0 := by
    dsimp only [β, betaT]; exact ite_eq_right (fun h => absurd h.2 (not_le.mpr ha))
  have hs := hsh n q Q ξ τ β hn2 hq hqn hQn hξ hξ1 hτ hβ0 hβN hβ
  let Hs := (Finset.range q).filter (fun h => h.Coprime q)
  let Rf := fun (h : ℕ) (b : ℝ) => ∑ m ∈ Finset.range (n+1), (w1 Q β m * ee ((h:ℝ)*m/q) - if m = 0 then 0 else D) * ee ((m:ℝ)*b)
  let dl := ((Q:ℝ)+1)*(τ*(U+1)^2)
  have hgeo (b : ℝ) : ∑ m ∈ Finset.range (n+1), (if m = 0 then 0 else D) * ee ((m:ℝ)*b) = D * geo n b := by
    unfold geo
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.succ_ne_zero, ite_false, ite_true, zero_mul, add_zero]
    rw [show Finset.Icc 1 n = Finset.Ico 1 (n+1) from rfl, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro m _
    rw [add_comm 1 m]
  have hdiff (h : ℕ) (b : ℝ) : ‖ST U L Q n ((h:ℝ)/q + b) - D * geo n b - Rf h b‖ ≤ dl := by
    have e : ST U L Q n ((h:ℝ)/q + b) - D * geo n b - Rf h b =
        ∑ m ∈ Finset.range (n+1), (((wT U L Q m : ℝ) : ℂ) - w1 Q β m) * ee ((m:ℝ)*((h:ℝ)/q + b)) := by
      rw [← hgeo]
      dsimp only [Rf, ST]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro m _
      have e1 : ee ((m:ℝ)*((h:ℝ)/q + b)) = ee ((h:ℝ)*m/q) * ee ((m:ℝ)*b) := by
        rw [← ee_add]; congr 1; ring
      rw [e1]; ring
    rw [e]
    apply (norm_sum_le _ _).trans
    refine le_trans (Finset.sum_le_sum fun m _ => ?_) (w_diff U L Q n hτ hβ)
    rw [norm_mul, ee_norm, mul_one]
  have hone (h : ℕ) (b : ℝ) : ENNReal.ofReal (‖ST U L Q n ((h:ℝ)/q + b) - D * geo n b‖^2) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (‖Rf h b‖^2) + ENNReal.ofReal (2*dl^2) := by
    rw [← ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := norm_add_le (ST U L Q n ((h:ℝ)/q + b) - D * geo n b - Rf h b) (Rf h b)
    rw [sub_add_cancel] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans (add_le_add (hdiff h b) le_rfl)) 2
    nlinarith only [h2, sq_nonneg (dl - ‖Rf h b‖)]
  have hpt (b : ℝ) : ∑ h ∈ Hs, ENNReal.ofReal (‖ST U L Q n ((h:ℝ)/q + b) - D * geo n b‖^2) ≤
      ENNReal.ofReal 2 * ∑ h ∈ Hs, ENNReal.ofReal (‖Rf h b‖^2) + ENNReal.ofReal (2*dl^2*q) := by
    calc
      _ ≤ ∑ h ∈ Hs, (ENNReal.ofReal 2 * ENNReal.ofReal (‖Rf h b‖^2) + ENNReal.ofReal (2*dl^2)) :=
        Finset.sum_le_sum fun h _ => hone h b
      _ = ENNReal.ofReal 2 * ∑ h ∈ Hs, ENNReal.ofReal (‖Rf h b‖^2) + Hs.card * ENNReal.ofReal (2*dl^2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hcard : (Hs.card:ℝ) ≤ q := by
          have : Hs.card ≤ q := (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
          exact_mod_cast this
        nlinarith [sq_nonneg dl]
  apply (lintegral_mono hpt).trans
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const, Real.volume_Icc]
  apply (add_le_add (mul_le_mul_right hs _) le_rfl).trans
  have hdl2 : dl^2 ≤ 100*n*τ^2 := by
    have : ((Q:ℝ)+1)^2*((U:ℝ)+1)^4 ≤ 100*n := by exact_mod_cast hUQ
    calc
      _ = (((Q:ℝ)+1)^2*((U:ℝ)+1)^4)*τ^2 := by dsimp only [dl]; ring
      _ ≤ _ := by gcongr
  rw [← ENNReal.ofReal_mul (p := (2:ℝ)) (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by
    apply mul_nonneg (by positivity); linarith)]
  apply ENNReal.ofReal_le_ofReal
  have hdq : (q.divisors.card:ℝ) ≤ τ := hdivs q hqn
  have hnp : (n:ℝ) ≤ (n:ℝ)^(1+8*η) := by
    calc (n:ℝ) = (n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hτ2 : τ^2 ≤ τ^4 := pow_le_pow_right₀ hτ1 (by norm_num)
  have hqQ : (q:ℝ) ≤ Q+q := by linarith [Nat.cast_nonneg (α := ℝ) Q]
  have hp8 : 0 ≤ (n:ℝ)^(1+8*η) := Real.rpow_nonneg hn0.le _
  calc
    _ ≤ 2*(C*τ^2*τ^2*(n:ℝ)^(1+8*η)*((Q+q)*ξ)) + 2*(100*(n:ℝ)^(1+8*η)*τ^4)*(Q+q)*(2*ξ) := by
      apply add_le_add
      · gcongr
      · have e : ξ - -ξ = 2*ξ := by ring
        rw [e]
        have : dl^2 ≤ 100*(n:ℝ)^(1+8*η)*τ^4 := hdl2.trans (by gcongr)
        gcongr
    _ = _ := by ring

end HalfW

end

section

namespace HalfW

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityCircle
open scoped Topology Interval

/-- reduced numerators -/
def red (q : ℕ) : Finset ℕ := (Finset.range q).filter (fun h => h.Coprime q)

theorem periodic_shift {f : ℝ → ℂ} (hf : ∀ t, f (t+1) = f t) (t : ℝ) (k : ℕ) : f (t+k) = f t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ← add_assoc, hf, ih]

/-- half shift of the reduced fractions of odd denominator -/
theorem half_shift_odd {f : ℝ → ℂ} (hf : ∀ t, f (t+1) = f t) {q : ℕ} (hq : Odd q) :
    ∑ a ∈ red q, f ((a:ℝ)/q + 1/2) = ∑ b ∈ red (2*q), f ((b:ℝ)/((2*q:ℕ):ℝ)) := by
  classical
  have hq0 : 0 < q := hq.pos
  have hqr : (q:ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  obtain ⟨k, hk⟩ := hq
  apply Finset.sum_bij (fun a _ => (2*a+q) % (2*q))
  · intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_two_right]
      exact ⟨a+k, by omega⟩
    · rw [Nat.Coprime, Nat.gcd_add_self_left]
      apply Nat.Coprime.mul_left
      · rw [Nat.coprime_two_left]; exact ⟨k, hk⟩
      · exact h2
  · intro a ha b hb hab
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have h3 : (2*a+q) ≡ (2*b+q) [MOD 2*q] := hab
    have h4 : 2*a ≡ 2*b [MOD 2*q] := Nat.ModEq.add_right_cancel' q h3
    have h5 : a ≡ b [MOD q] := Nat.ModEq.mul_left_cancel' (by norm_num) h4
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h5
    exact h5
  · intro b hb
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hb
    have hb2q := Finset.mem_range.mp h1
    have hodd : Odd b := by
      rw [← Nat.coprime_two_right]
      exact Nat.Coprime.coprime_mul_right_right h2
    obtain ⟨j, hj⟩ := hodd
    have hbq : b.Coprime q := Nat.Coprime.coprime_mul_left_right h2
    refine ⟨((b+q)/2) % q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq0), ?_⟩, ?_⟩
    · rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
      have h3 : 2*((b+q)/2) = b+q := by omega
      have h4 : (2*((b+q)/2)).Coprime q := by
        rw [h3, Nat.Coprime, Nat.gcd_add_self_left]; exact hbq
      exact Nat.Coprime.coprime_mul_left h4
    · have h3 : 2*((b+q)/2) = b+q := by omega
      have h4 : 2*(((b+q)/2) % q) ≡ b+q [MOD 2*q] := by
        have := (Nat.mod_modEq ((b+q)/2) q).mul_left' 2
        rwa [h3] at this
      have h5 : 2*(((b+q)/2) % q) + q ≡ b [MOD 2*q] := by
        have h6 := h4.add_right q
        have h7 : b+q+q ≡ b [MOD 2*q] := by
          rw [show b+q+q = b + 2*q by ring]
          exact Nat.add_modEq_right
        exact h6.trans h7
      rw [Nat.ModEq, Nat.mod_eq_of_lt hb2q] at h5
      exact h5
  · intro a _
    have h1 : 2*a+q = (2*a+q) % (2*q) + (2*q)*((2*a+q)/(2*q)) := (Nat.mod_add_div _ _).symm
    have h2 : (a:ℝ)/q + 1/2 = (((2*a+q) % (2*q) : ℕ):ℝ)/((2*q:ℕ):ℝ) + (((2*a+q)/(2*q) : ℕ):ℝ) := by
      have h3 : (2:ℝ)*a+q = (((2*a+q) % (2*q) : ℕ):ℝ) + 2*q*(((2*a+q)/(2*q) : ℕ):ℝ) := by exact_mod_cast h1
      push_cast
      field_simp
      linarith
    rw [h2, periodic_shift hf]

/-- half shift of the reduced fractions whose denominator is divisible by four -/
theorem half_shift_four {f : ℝ → ℂ} (hf : ∀ t, f (t+1) = f t) {k : ℕ} (hk : 0 < k) :
    ∑ a ∈ red (4*k), f ((a:ℝ)/((4*k:ℕ):ℝ) + 1/2) = ∑ a ∈ red (4*k), f ((a:ℝ)/((4*k:ℕ):ℝ)) := by
  classical
  have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  apply Finset.sum_bij (fun a _ => (a+2*k) % (4*k))
  · intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    have h3 : a.Coprime (2*k) := Nat.Coprime.coprime_dvd_right ⟨2, by ring⟩ h2
    have h4 : (a+2*k).Coprime (2*k) := by rw [Nat.Coprime, Nat.gcd_add_self_left]; exact h3
    have h5 : (a+2*k).Coprime 2 := Nat.Coprime.coprime_mul_right_right h4
    have : 4*k = 2*(2*k) := by ring
    rw [this]
    exact h5.mul_right h4
  · intro a ha b hb hab
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have h3 : (a+2*k) ≡ (b+2*k) [MOD 4*k] := hab
    have h4 : a ≡ b [MOD 4*k] := Nat.ModEq.add_right_cancel' _ h3
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h4
    exact h4
  · intro b hb
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hb
    have hb4 := Finset.mem_range.mp h1
    refine ⟨(b+2*k) % (4*k), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩, ?_⟩
    · rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
      have h3 : b.Coprime (2*k) := Nat.Coprime.coprime_dvd_right ⟨2, by ring⟩ h2
      have h4 : (b+2*k).Coprime (2*k) := by rw [Nat.Coprime, Nat.gcd_add_self_left]; exact h3
      have h5 : (b+2*k).Coprime 2 := Nat.Coprime.coprime_mul_right_right h4
      have : 4*k = 2*(2*k) := by ring
      rw [this]
      exact h5.mul_right h4
    · have h3 : (b+2*k) % (4*k) + 2*k ≡ b [MOD 4*k] := by
        have h4 := (Nat.mod_modEq (b+2*k) (4*k)).add_right (2*k)
        have h5 : b+2*k+2*k ≡ b [MOD 4*k] := by
          rw [show b+2*k+2*k = b + 4*k by ring]; exact Nat.add_modEq_right
        exact h4.trans h5
      rw [Nat.ModEq, Nat.mod_eq_of_lt hb4] at h3
      exact h3
  · intro a _
    have h1 : a+2*k = (a+2*k) % (4*k) + (4*k)*((a+2*k)/(4*k)) := (Nat.mod_add_div _ _).symm
    have h2 : (a:ℝ)/((4*k:ℕ):ℝ) + 1/2 = (((a+2*k) % (4*k) : ℕ):ℝ)/((4*k:ℕ):ℝ) + (((a+2*k)/(4*k) : ℕ):ℝ) := by
      have h3 : (a:ℝ)+2*k = (((a+2*k) % (4*k) : ℕ):ℝ) + 4*k*(((a+2*k)/(4*k) : ℕ):ℝ) := by exact_mod_cast h1
      push_cast
      field_simp
      linarith
    rw [h2, periodic_shift hf]

/-- the wide arcs in the form used by the statement -/
def wideW (Q : ℕ) (r : ℝ) : Set ℝ :=
  {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a:ℝ)/q| ≤ r/q}

theorem wideW_measurable (Q : ℕ) (r : ℝ) : MeasurableSet (wideW Q r) := by
  have : wideW Q r = ⋃ q : ℕ, ⋃ a : ℕ, {t | (1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q) ∧ |t - (a:ℝ)/q| ≤ r/q} := by
    ext t
    simp only [wideW, mem_setOf_eq, mem_iUnion, and_assoc]
  rw [this]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  exact (MeasurableSet.const _).inter (measurableSet_le (measurable_id.sub_const _).abs measurable_const)

/-- the integral over one family of arcs -/
noncomputable def TA (C : ℝ → ℂ) (q : ℕ) (A : Set ℝ) : ℂ := ∑ h ∈ red q, ∫ b in A, C ((h:ℝ)/q + b)

open Classical in
/-- unfolding the wide arcs -/
theorem wide_integral {C : ℝ → ℂ} (hC : Continuous C) (hper : ∀ t, C (t+1) = C t) {Q : ℕ} (hQ : 1 ≤ Q) {r : ℝ}
    (hr : 0 < r) (hsep : 2*((Q:ℝ)+1)*r < 1) :
    ∫ t in (0:ℝ)..1, (wideW Q r).indicator C t = ∑ q ∈ Finset.Icc 1 Q, TA C q (Icc (-(r/q)) (r/q)) := by
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hr1 : r < 1/4 := by nlinarith
  let J := majorArcIndices Q
  let arc := fun i : ℕ × ℕ => {t : ℝ | |t - arcCenter i| ≤ r/i.1}
  have harcm (i : ℕ × ℕ) : MeasurableSet (arc i) := measurableSet_le (measurable_id.sub_const _).abs measurable_const
  let F := fun t : ℝ => ∑ i ∈ J, (arc i).indicator C t
  -- at most one arc
  have huniq (t : ℝ) {i j : ℕ × ℕ} (hi : i ∈ J) (hj : j ∈ J) (h1 : t ∈ arc i) (h2 : t ∈ arc j) : i = j := by
    apply unique_arc_of_equal_lifts (X := 1) (P := r) one_pos hr.le (by nlinarith) hi hj (s := t - arcCenter i) (t := t - arcCenter j)
    · unfold arcWidth; rw [mul_one]; exact h1
    · unfold arcWidth; rw [mul_one]; exact h2
    · simp
  have hF1 (t : ℝ) {i : ℕ × ℕ} (hi : i ∈ J) (h : t ∈ arc i) : F t = C t := by
    dsimp only [F]
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact indicator_of_mem h C
    · intro j hj hne
      exact indicator_of_notMem (fun h' => hne (huniq t hj hi h' h)) C
  have hF0 (t : ℝ) (h : ∀ i ∈ J, t ∉ arc i) : F t = 0 :=
    Finset.sum_eq_zero fun i hi => indicator_of_notMem (h i hi) C
  have hzero : ((1,0) : ℕ × ℕ) ∈ J := mem_majorArcIndices.mpr ⟨one_pos, hQ, one_pos, by simp⟩
  -- pointwise on the three ranges
  have hA (t : ℝ) (ht : t ∈ Ico (0:ℝ) (1-r)) : (wideW Q r).indicator C t = F t := by
    by_cases hW : t ∈ wideW Q r
    · rw [indicator_of_mem hW]
      obtain ⟨q, a, hq, hqQ, ha, hc, hd⟩ := hW
      have haq : a < q := by
        rcases Nat.lt_or_ge a q with h | h
        · exact h
        · have : a = q := le_antisymm ha h
          subst this
          have h1 : a = 1 := by simpa using hc
          subst h1
          norm_num at hd
          have := (abs_le.mp hd).1
          linarith [ht.2]
      have hi : ((q,a) : ℕ × ℕ) ∈ J := mem_majorArcIndices.mpr ⟨hq, hqQ, haq, hc⟩
      exact (hF1 t hi hd).symm
    · rw [indicator_of_notMem hW]
      symm
      apply hF0
      rintro ⟨q, a⟩ hi h
      obtain ⟨hq, hqQ, ha, hc⟩ := mem_majorArcIndices.mp hi
      exact hW ⟨q, a, hq, hqQ, ha.le, hc, h⟩
  have hB (t : ℝ) (ht : t ∈ Icc (1-r) 1) : (wideW Q r).indicator C t = C t := by
    apply indicator_of_mem
    refine ⟨1, 1, le_rfl, hQ, le_rfl, by simp, ?_⟩
    norm_num
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hD (t : ℝ) (ht : t ∈ Icc (-r) 0) : F t = C t := by
    apply hF1 t hzero
    change |t - arcCenter (1,0)| ≤ r/((1:ℕ):ℝ)
    simp only [arcCenter, Nat.cast_zero, Nat.cast_one, zero_div, sub_zero, div_one]
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hFi (a b : ℝ) : IntervalIntegrable F volume a b := by
    rw [intervalIntegrable_iff]
    dsimp only [F]
    apply integrable_finsetSum
    intro i _
    exact (intervalIntegrable_iff.mp (hC.intervalIntegrable a b)).indicator (harcm i)
  have hWi (a b : ℝ) : IntervalIntegrable ((wideW Q r).indicator C) volume a b := by
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (hC.intervalIntegrable a b)).indicator (wideW_measurable Q r)
  have h1 : ∫ t in (0:ℝ)..1, (wideW Q r).indicator C t = ∫ t in (-r)..(1-r), F t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hWi 0 (1-r)) (hWi (1-r) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hFi (-r) 0) (hFi 0 (1-r)), add_comm]
    congr 1
    · have e1 : ∫ t in (1-r)..1, (wideW Q r).indicator C t = ∫ t in (1-r)..1, C t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        exact hB t ht
      have e2 : ∫ t in (-r)..0, F t = ∫ t in (-r)..0, C t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by linarith)] at ht
        exact hD t ht
      have e3 := intervalIntegral.integral_comp_add_right (a := -r) (b := 0) C 1
      rw [e1, e2]
      simp only [hper] at e3
      rw [e3]
      congr 1 <;> ring
    · rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact hA t ⟨ht.1.le, ht.2⟩
  rw [h1]
  have h2 : ∫ t in (-r)..(1-r), F t = ∑ i ∈ J, ∫ b in Icc (-(r/i.1)) (r/i.1), C (arcCenter i + b) := by
    dsimp only [F]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      rintro ⟨q, a⟩ hi
      obtain ⟨hq, hqQ, ha, hc⟩ := mem_majorArcIndices.mp hi
      have hq0 : (0:ℝ) < q := by exact_mod_cast hq
      have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
      have hqQr : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
      have harc : arc (q,a) = Icc (arcCenter (q,a) - r/q) (arcCenter (q,a) + r/q) := by
        ext t
        change |t - arcCenter (q,a)| ≤ r/q ↔ _
        rw [abs_le, mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩; constructor <;> linarith
        · rintro ⟨h1, h2⟩; constructor <;> linarith
      have hcen : arcCenter (q,a) = (a:ℝ)/q := rfl
      have hrq : r/q ≤ r := div_le_self hr.le hq1
      have hlow : -r ≤ arcCenter (q,a) - r/q := by
        rw [hcen]
        have : 0 ≤ (a:ℝ)/q := by positivity
        linarith
      have hhigh : arcCenter (q,a) + r/q ≤ 1 - r := by
        rw [hcen, ← add_div, div_le_iff₀ hq0]
        have h3 : (a:ℝ) + 1 ≤ q := by exact_mod_cast ha
        nlinarith
      rw [intervalIntegral.integral_of_le (by linarith), integral_indicator (harcm _), Measure.restrict_restrict (harcm _), harc]
      have hmid : arcCenter (q,a) - r/q ≤ arcCenter (q,a) + r/q := by
        have : 0 ≤ r/q := by positivity
        linarith
      have e1 : ∫ t in Icc (arcCenter (q,a) - r/q) (arcCenter (q,a) + r/q) ∩ Ioc (-r) (1-r), C t =
          ∫ t in Icc (arcCenter (q,a) - r/q) (arcCenter (q,a) + r/q), C t := by
        apply setIntegral_congr_set
        have : Icc (arcCenter (q,a) - r/q) (arcCenter (q,a) + r/q) ∩ Ioc (-r) (1-r) =ᵐ[volume]
            (Icc (arcCenter (q,a) - r/q) (arcCenter (q,a) + r/q) ∩ Icc (-r) (1-r) : Set ℝ) :=
          ae_eq_set_inter (by rfl) Ioc_ae_eq_Icc
        refine this.trans ?_
        rw [inter_eq_left.mpr (Icc_subset_Icc hlow hhigh)]
      rw [e1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hmid,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by have : 0 ≤ r/q := by positivity
                                                                            dsimp only; linarith)]
      have e2 := intervalIntegral.integral_comp_add_left (a := -(r/q)) (b := r/q) C (arcCenter (q,a))
      rw [e2]
      congr 1
    · intro i _
      rw [intervalIntegrable_iff]
      exact (intervalIntegrable_iff.mp (hC.intervalIntegrable _ _)).indicator (harcm i)
  rw [h2, sum_arcIndices]
  rfl

theorem TA_shift {C : ℝ → ℂ} (hC : Continuous C) {q : ℕ} {ρ : ℝ} {A : Set ℝ} (hA : A ⊆ Icc (-ρ) ρ) :
    TA C q A = ∫ b in A, ∑ h ∈ red q, C ((h:ℝ)/q + b) := by
  unfold TA
  rw [integral_finsetSum]
  intro h _
  have hc : Continuous (fun b => C ((h:ℝ)/q + b)) := hC.comp (continuous_const.add continuous_id)
  exact (hc.integrableOn_Icc (a := -ρ) (b := ρ)).mono_set hA

/-- odd denominators against their doubles -/
theorem TA_double {C : ℝ → ℂ} (hC : Continuous C) (hper : ∀ t, C (t+1) = C t) (hanti : ∀ t, C (t+1/2) = -C t)
    {q : ℕ} (hq : Odd q) {ρ : ℝ} {A : Set ℝ} (hA : A ⊆ Icc (-ρ) ρ) : TA C (2*q) A = -TA C q A := by
  rw [TA_shift hC hA, TA_shift hC hA, ← integral_neg]
  congr 1
  ext b
  have h := half_shift_odd (f := fun t => C (t + b)) (fun t => by rw [add_right_comm, hper]) hq
  rw [← h, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [add_right_comm, hanti]

theorem TA_four {C : ℝ → ℂ} (hC : Continuous C) (hper : ∀ t, C (t+1) = C t) (hanti : ∀ t, C (t+1/2) = -C t)
    {k : ℕ} (hk : 0 < k) {ρ : ℝ} {A : Set ℝ} (hA : A ⊆ Icc (-ρ) ρ) : TA C (4*k) A = 0 := by
  rw [TA_shift hC hA]
  have hz (b : ℝ) : ∑ h ∈ red (4*k), C ((h:ℝ)/((4*k:ℕ):ℝ) + b) = 0 := by
    have h := half_shift_four (f := fun t => C (t + b)) (fun t => by rw [add_right_comm, hper]) hk
    have h2 : ∑ a ∈ red (4*k), C ((a:ℝ)/((4*k:ℕ):ℝ) + 1/2 + b) = -∑ a ∈ red (4*k), C ((a:ℝ)/((4*k:ℕ):ℝ) + b) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [add_right_comm, hanti]
    rw [h2] at h
    have h3 : (2:ℂ) * ∑ a ∈ red (4*k), C ((a:ℝ)/((4*k:ℕ):ℝ) + b) = 0 := by linear_combination -h
    simpa using h3
  simp only [hz, integral_zero]

/-- the remaining region of offsets for an odd denominator -/
noncomputable def ann (Q : ℕ) (r : ℝ) (q : ℕ) : Set ℝ :=
  if 2*q ≤ Q then Icc (-(r/q)) (r/q) \ Icc (-(r/((2*q:ℕ):ℝ))) (r/((2*q:ℕ):ℝ)) else Icc (-(r/q)) (r/q)

theorem ann_sub (Q : ℕ) (r : ℝ) (q : ℕ) : ann Q r q ⊆ Icc (-(r/q)) (r/q) := by
  unfold ann; split_ifs
  · exact sdiff_subset
  · exact subset_rfl

theorem ann_measurable (Q : ℕ) (r : ℝ) (q : ℕ) : MeasurableSet (ann Q r q) := by
  unfold ann; split_ifs
  · exact measurableSet_Icc.diff measurableSet_Icc
  · exact measurableSet_Icc

/-- only odd denominators survive -/
theorem odd_reduction {C : ℝ → ℂ} (hC : Continuous C) (hper : ∀ t, C (t+1) = C t) (hanti : ∀ t, C (t+1/2) = -C t)
    (Q : ℕ) {r : ℝ} (hr : 0 < r) :
    ∑ q ∈ Finset.Icc 1 Q, TA C q (Icc (-(r/q)) (r/q)) = ∑ q ∈ (Finset.Icc 1 Q).filter Odd, TA C q (ann Q r q) := by
  classical
  let f := fun q : ℕ => TA C q (Icc (-(r/q)) (r/q))
  change ∑ q ∈ Finset.Icc 1 Q, f q = _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Q) Odd f]
  -- even denominators
  have heven : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ Odd q), f q =
      ∑ q ∈ ((Finset.Icc 1 Q).filter Odd).filter (fun q => 2*q ≤ Q), f (2*q) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 Q).filter (fun q => ¬ Odd q)) (fun q => 4 ∣ q) f]
    have hz : ∑ q ∈ ((Finset.Icc 1 Q).filter (fun q => ¬ Odd q)).filter (fun q => 4 ∣ q), f q = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      obtain ⟨h1, k, rfl⟩ := Finset.mem_filter.mp hq
      have hk : 0 < k := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
        omega
      exact TA_four hC hper hanti hk subset_rfl
    rw [hz, zero_add]
    symm
    apply Finset.sum_bij (fun q _ => 2*q)
    · intro q hq
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      obtain ⟨h3, j, hj⟩ := Finset.mem_filter.mp h1
      have h4 := Finset.mem_Icc.mp h3
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, ?_⟩, by omega⟩
      rw [Nat.not_odd_iff_even]; exact even_two_mul q
    · intro a _ b _ h; omega
    · intro b hb
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hb
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
      have h5 := Finset.mem_Icc.mp h3
      rw [Nat.not_odd_iff_even] at h4
      obtain ⟨k, hk⟩ := h4
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩, by omega⟩
      rw [← Nat.not_even_iff_odd]
      rintro ⟨j, hj⟩
      apply h2
      exact ⟨j, by omega⟩
    · intro q _; rfl
  rw [heven, Finset.sum_filter (s := (Finset.Icc 1 Q).filter Odd), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨h1, hodd⟩ := Finset.mem_filter.mp hq
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp h1).1
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq1
  unfold ann
  split_ifs with h
  · dsimp only [f]
    rw [TA_double hC hper hanti hodd (ρ := r/((2*q:ℕ):ℝ)) subset_rfl, ← sub_eq_add_neg]
    have hsub : Icc (-(r/((2*q:ℕ):ℝ))) (r/((2*q:ℕ):ℝ)) ⊆ Icc (-(r/q)) (r/q) := by
      have : r/((2*q:ℕ):ℝ) ≤ r/q := by
        apply div_le_div_of_nonneg_left hr.le hq0
        push_cast; linarith
      exact Icc_subset_Icc (by linarith) this
    unfold TA
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    have hc : Continuous (fun b => C ((h:ℝ)/q + b)) := hC.comp (continuous_const.add continuous_id)
    rw [setIntegral_sdiff measurableSet_Icc hc.integrableOn_Icc hsub]
  · rw [add_zero]

/-- splitting the odd part into the two arc families -/
theorem TA_split {G : ℝ → ℂ} (hG : Continuous G) (hper : ∀ t, G (t+1) = G t) {q : ℕ} (hq : Odd q) {ρ : ℝ} {A : Set ℝ}
    (hA : A ⊆ Icc (-ρ) ρ) : TA (fun t => G t - G (t+1/2)) q A = TA G q A - TA G (2*q) A := by
  have hG2 : Continuous (fun t => G (t+1/2)) := hG.comp (continuous_id.add continuous_const)
  have hGd : Continuous (fun t => G t - G (t+1/2)) := hG.sub hG2
  rw [TA_shift hGd hA, TA_shift hG hA, TA_shift hG hA]
  have hcf (p : ℕ) (f : ℝ → ℂ) (hf : Continuous f) : IntegrableOn (fun b => ∑ h ∈ red p, f ((h:ℝ)/p + b)) A := by
    have hc : Continuous (fun b => ∑ h ∈ red p, f ((h:ℝ)/p + b)) :=
      continuous_finsetSum _ fun h _ => hf.comp (continuous_const.add continuous_id)
    exact (hc.integrableOn_Icc (a := -ρ) (b := ρ)).mono_set hA
  rw [← integral_sub (hcf q G hG) (hcf (2*q) G hG)]
  congr 1
  ext b
  rw [Finset.sum_sub_distrib]
  congr 1
  have h := half_shift_odd (f := fun t => G (t + b)) (fun t => by rw [add_right_comm, hper]) hq
  rw [← h]
  apply Finset.sum_congr rfl
  intro a _
  rw [add_right_comm]

end HalfW

end

section

namespace HalfW

open Complex Real Set Filter MeasureTheory GoldbachDensity GoldbachDensityProgression GoldbachDensityCircle WindowL2
open scoped Topology Interval ENNReal

theorem harm_Icc (Y : ℕ) : ∑ q ∈ Finset.Icc 1 Y, (q:ℝ)⁻¹ ≤ 1 + Real.log (Y+1) := by
  refine le_trans ?_ (harm_bound Y)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hq).2)
  · intro q _ _; positivity

theorem cq_sum {n : ℕ} (hn : 0 < n) (Y : ℕ) :
    ∑ q ∈ Finset.Icc 1 Y, ‖cq q n‖/q ≤ n.divisors.card * (1 + Real.log (Y+1)) := by
  classical
  have h1 (q : ℕ) (hq : q ∈ Finset.Icc 1 Y) : ‖cq q n‖/q ≤ ∑ d ∈ n.divisors, if d ∣ q then ((q/d:ℕ):ℝ)⁻¹ else 0 := by
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    have hqr : (0:ℝ) < q := by exact_mod_cast hq0
    have hset : (q.gcd n).divisors = n.divisors.filter (fun d => d ∣ q) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨a, b⟩, _⟩; exact ⟨⟨b, hn.ne'⟩, a⟩
      · rintro ⟨⟨a, _⟩, b⟩; exact ⟨⟨b, a⟩, (Nat.gcd_pos_of_pos_left n hq0).ne'⟩
    rw [← Finset.sum_filter, ← hset]
    calc
      _ ≤ (∑ d ∈ (q.gcd n).divisors, (d:ℝ))/q := div_le_div_of_nonneg_right (cq_bound hq0 hn) hqr.le
      _ = ∑ d ∈ (q.gcd n).divisors, ((q/d:ℕ):ℝ)⁻¹ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro d hd
        have hdq : d ∣ q := (Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd).1).1
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq hq0
        have hdr : (d:ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
        rw [Nat.cast_div hdq hdr, inv_div]
  apply (Finset.sum_le_sum h1).trans
  rw [Finset.sum_comm]
  have h2 (d : ℕ) (hd : d ∈ n.divisors) : ∑ q ∈ Finset.Icc 1 Y, (if d ∣ q then ((q/d:ℕ):ℝ)⁻¹ else 0) ≤ 1 + Real.log (Y+1) := by
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter]
    have hinj : Set.InjOn (fun q => q/d) (((Finset.Icc 1 Y).filter (fun q => d ∣ q) : Finset ℕ) : Set ℕ) := by
      intro a ha b hb hab
      have h3 := (Finset.mem_filter.mp ha).2
      have h4 := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      rw [← Nat.div_mul_cancel h3, ← Nat.div_mul_cancel h4, hab]
    rw [← Finset.sum_image (f := fun j : ℕ => (j:ℝ)⁻¹) hinj]
    refine le_trans ?_ (harm_bound Y)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self q d).trans this))
    · intro j _ _; positivity
  apply (Finset.sum_le_sum h2).trans_eq
  rw [Finset.sum_const, nsmul_eq_mul]

theorem cq_sum_double {n : ℕ} (hn : 0 < n) (Y : ℕ) :
    ∑ q ∈ Finset.Icc 1 Y, ‖cq (2*q) n‖/q ≤ 2*(n.divisors.card * (1 + Real.log (2*Y+1))) := by
  classical
  have h := cq_sum hn (2*Y)
  have h1 : ∑ q ∈ Finset.Icc 1 Y, ‖cq (2*q) n‖/q = 2*∑ q ∈ (Finset.Icc 1 Y).image (fun q => 2*q), ‖cq q n‖/q := by
    rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    have hq0 : (0:ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    push_cast
    field_simp
  rw [h1]
  have h2 : ∑ q ∈ (Finset.Icc 1 Y).image (fun q => 2*q), ‖cq q n‖/q ≤ ∑ q ∈ Finset.Icc 1 (2*Y), ‖cq q n‖/q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
      have := Finset.mem_Icc.mp hq
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j _ _; positivity
  have h3 := h2.trans h
  push_cast at h3
  linarith

theorem geo_ann {n Q q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/2) (D : ℂ) :
    ∫ b in ann Q r q, ‖D * geo n b‖^2 ≤ ‖D‖^2 * (if 2*q ≤ Q then 2*q/r else 2*(n:ℝ)^2*r/q) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hrq : 0 < r/q := by positivity
  let B : ℝ := if 2*q ≤ Q then q/r else n
  have hB : 0 ≤ B := by dsimp only [B]; split_ifs <;> positivity
  have hpt : ∀ b ∈ ann Q r q, ‖D * geo n b‖^2 ≤ (‖D‖*B)^2 := by
    intro b hb
    rw [norm_mul]
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    dsimp only [B]
    unfold ann at hb
    split_ifs at hb ⊢ with h
    · obtain ⟨h1, h2⟩ := hb
      have hb1 : |b| ≤ r/q := abs_le.mpr h1
      have hb2 : r/((2*q:ℕ):ℝ) < |b| := by
        by_contra hcon
        exact h2 (abs_le.mp (not_lt.mp hcon))
      push_cast at hb2
      have hbp : 0 < |b| := lt_trans (by positivity) hb2
      have hb3 : |b| ≤ 1/2 := hb1.trans ((div_le_self hr.le hq1).trans hr1)
      apply (geo_decay n (abs_pos.mp hbp) hb3).trans
      rw [div_le_div_iff₀ (by positivity) hr]
      rw [div_lt_iff₀ (by positivity)] at hb2
      linarith
    · exact geo_le n b
  have hsub := ann_sub Q r q
  have hint : IntegrableOn (fun b => ‖D * geo n b‖^2) (Icc (-(r/q)) (r/q)) := by
    have : Continuous (fun b => ‖D * geo n b‖^2) := (continuous_const.mul (geo_cont n)).norm.pow 2
    exact this.integrableOn_Icc
  have hvol : volume (Icc (-(r/q)) (r/q)) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hvol2 : volume (ann Q r q) ≠ ⊤ := ne_top_of_le_ne_top hvol (measure_mono hsub)
  calc
    _ ≤ ∫ b in ann Q r q, (‖D‖*B)^2 :=
      setIntegral_mono_on (hint.mono_set hsub) (integrableOn_const hvol2) (ann_measurable Q r q) hpt
    _ = (volume (ann Q r q)).toReal * (‖D‖*B)^2 := by
      rw [setIntegral_const, smul_eq_mul]; rfl
    _ ≤ (2*(r/q)) * (‖D‖*B)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h1 : (volume (ann Q r q)).toReal ≤ (volume (Icc (-(r/q)) (r/q))).toReal :=
        ENNReal.toReal_mono hvol (measure_mono hsub)
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h1
      linarith
    _ = _ := by
      dsimp only [B]
      split_ifs
      · field_simp
      · field_simp

set_option maxHeartbeats 4000000 in
/-- the main estimate -/
theorem main_bound (hGRH : GRHyp) (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n →
    let U := ⌊(n:ℝ)^(1/16:ℝ)⌋₊
    let L := ⌊(n:ℝ)^(1/4:ℝ)⌋₊
    let Q := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
    let r := ((256*Q*Nat.log 2 (n+2)^2 : ℕ):ℝ)/n
    let G := fun t : ℝ => ST U L Q n t * ST U L Q n t * ee (-(n:ℝ)*t)
    1 ≤ Q ∧ 0 < r ∧ 2*((Q:ℝ)+1)*r < 1 ∧
    ‖∫ t in (0:ℝ)..1, (wideW Q r).indicator (fun t => G t - G (t+1/2)) t‖ ≤ ε*n := by
  classical
  let η : ℝ := 1/1000
  obtain ⟨Ce, hCe, hen⟩ := true_energy hGRH (η := η) (by norm_num [η]) (by norm_num [η])
  obtain ⟨T, hT, htot⟩ := totient_ratio_bound (show 0 < η by norm_num [η])
  obtain ⟨Cd, hCd1, hCd⟩ := divisorPower 1000 (by norm_num)
  let K := 24*Ce + 32*T^2 + 128*T^2
  have hK : 0 < K := by dsimp only [K]; positivity
  -- eventual inequalities
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev1 : ∀ᶠ x : ℝ in atTop, Cd ≤ x := eventually_ge_atTop _
  have hlogpow : ∀ c : ℝ, ∀ᶠ x : ℝ in atTop, c*Real.log x ≤ x^(1/400:ℝ) := by
    intro c
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/400 by norm_num)).bound (show 0 < 1/(|c|+1) by positivity)
    filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at hx
    have h2 : (|c|+1)*Real.log x ≤ x^(1/400:ℝ) := by
      have := mul_le_mul_of_nonneg_left hx (show 0 ≤ |c|+1 by positivity)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
    have h3 : c*Real.log x ≤ (|c|+1)*Real.log x := mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) hl
    linarith
  have ev2 : ∀ᶠ x : ℝ in atTop, 256*(4*Real.log x)^2 ≤ x^(1/100:ℝ) := by
    filter_upwards [hlogpow 64, eventually_ge_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    have h1 := pow_le_pow_left₀ (by positivity) hx 2
    have h2 : (x^(1/400:ℝ))^2 = x^(1/200:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [h2] at h1
    have h3 : x^(1/200:ℝ) ≤ x^(1/100:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    nlinarith
  have ev3 : ∀ᶠ x : ℝ in atTop, 1+Real.log (2*x+2) ≤ x^(1/100:ℝ) := by
    filter_upwards [hlogpow 10, eventually_ge_atTop 10] with x hx hx1
    have h1 : Real.log (2*x+2) ≤ Real.log x + 2 := by
      have h2 : 2*x+2 ≤ 4*x := by linarith
      have h3 := Real.log_le_log (by linarith) h2
      rw [Real.log_mul (by norm_num) (by linarith)] at h3
      have h4 : Real.log 4 = 2*Real.log 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    have hl : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have h3 : x^(1/400:ℝ) ≤ x^(1/100:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have ev4 : ∀ᶠ x : ℝ in atTop, K/ε ≤ x^(1/20:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev5 : ∀ᶠ x : ℝ in atTop, (100:ℝ) ≤ x^(1/4:ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have ev : ∀ᶠ x : ℝ in atTop, Cd ≤ x ∧ 256*(4*Real.log x)^2 ≤ x^(1/100:ℝ) ∧ 1+Real.log (2*x+2) ≤ x^(1/100:ℝ) ∧
      K/ε ≤ x^(1/20:ℝ) ∧ (100:ℝ) ≤ x^(1/4:ℝ) ∧ 10 ≤ x :=
    ev1.and (ev2.and (ev3.and (ev4.and (ev5.and (eventually_ge_atTop 10)))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (cast.eventually ev)
  refine ⟨N₀, fun n hnN hneven => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hN₀ n hnN
  intro U L Q r G
  have hx10 : (10:ℝ) ≤ n := g6
  have hn10 : 10 ≤ n := by exact_mod_cast hx10
  have hx0 : (0:ℝ) < n := by linarith
  have hx1 : (1:ℝ) ≤ n := by linarith
  have hn0 : 0 < n := by omega
  have hp (a : ℝ) : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos hx0 a
  have hmono {a b : ℝ} (h : a ≤ b) : (n:ℝ)^a ≤ (n:ℝ)^b := Real.rpow_le_rpow_of_exponent_le hx1 h
  -- sizes
  have hQle : (Q:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Nat.floor_le (hp _).le
  have hUle : (U:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (hp _).le
  have h13 : 1 ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h116 : 1 ≤ (n:ℝ)^(1/16:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa using h13)
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQ1
  have hQlow : (n:ℝ)^(1/3:ℝ) ≤ 2*Q := by
    have := Nat.lt_floor_add_one ((n:ℝ)^(1/3:ℝ))
    change (n:ℝ)^(1/3:ℝ) < (Q:ℝ)+1 at this
    linarith
  let lg := Nat.log 2 (n+2)
  have hlg1 : 1 ≤ lg := Nat.log_pos (by norm_num) (by omega)
  have hlg : (lg:ℝ) ≤ 4*Real.log (n:ℝ) := by
    have h1 : 2^lg ≤ n+2 := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2:ℝ)^lg ≤ (n:ℝ)+2 := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : Real.log ((n:ℝ)+2) ≤ 2*Real.log (n:ℝ) := by
      have h5 : (n:ℝ)+2 ≤ (n:ℝ)^2 := by nlinarith
      have h6 := Real.log_le_log (by linarith) h5
      rwa [Real.log_pow] at h6
    have := Real.log_two_gt_d9
    have hl0 : (0:ℝ) ≤ lg := Nat.cast_nonneg _
    nlinarith
  let H : ℝ := ((256*Q*lg^2 : ℕ):ℝ)
  have hHeq : H = 256*Q*(lg:ℝ)^2 := by dsimp only [H]; push_cast; ring
  have hHQ : (Q:ℝ) ≤ H := by
    have : (1:ℝ) ≤ lg := by exact_mod_cast hlg1
    have h2 : (1:ℝ) ≤ (lg:ℝ)^2 := one_le_pow₀ this
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) Q)
    rw [hHeq]; linarith
  have hHle : H ≤ Q*(n:ℝ)^(1/100:ℝ) := by
    have h1 : (lg:ℝ)^2 ≤ (4*Real.log (n:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlg 2
    rw [hHeq]
    calc
      _ = Q*(256*(lg:ℝ)^2) := by ring
      _ ≤ Q*(256*(4*Real.log (n:ℝ))^2) := by gcongr
      _ ≤ _ := by gcongr
  have hH0 : 0 < H := by linarith
  have hrdef : r = H/(n:ℝ) := rfl
  have hr0 : 0 < r := by rw [hrdef]; positivity
  have hHX : H ≤ (n:ℝ)^(1/3+1/100:ℝ) := by
    rw [Real.rpow_add hx0]
    exact hHle.trans (mul_le_mul_of_nonneg_right hQle (hp _).le)
  have hsep : 2*((Q:ℝ)+1)*r < 1 := by
    rw [hrdef, mul_div_assoc', div_lt_one hx0]
    have h1 : 2*((Q:ℝ)+1) ≤ 4*(n:ℝ)^(1/3:ℝ) := by linarith
    calc
      _ ≤ 4*(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/3+1/100:ℝ) := mul_le_mul h1 hHX hH0.le (by positivity)
      _ = 4*(n:ℝ)^(2/3+1/100:ℝ) := by rw [mul_assoc, ← Real.rpow_add hx0]; norm_num
      _ ≤ 4*(n:ℝ)^(3/4:ℝ) := by
        have := hmono (show (2/3+1/100:ℝ) ≤ 3/4 by norm_num)
        linarith
      _ < 100*(n:ℝ)^(3/4:ℝ) := by
        have := hp (3/4)
        linarith
      _ ≤ (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(3/4:ℝ) := mul_le_mul_of_nonneg_right g5 (hp _).le
      _ = (n:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  refine ⟨hQ1, hr0, hsep, ?_⟩
  have hr2 : r ≤ 1/2 := by nlinarith
  have hQn : Q^2 ≤ n := by
    have h1 : (Q:ℝ)^2 ≤ (n:ℝ) := by
      calc
        _ ≤ ((n:ℝ)^(1/3:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQle 2
        _ = (n:ℝ)^(2/3:ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
        _ ≤ (n:ℝ)^(1:ℝ) := hmono (by norm_num)
        _ = (n:ℝ) := Real.rpow_one (n:ℝ)
    exact_mod_cast h1
  have hUQ : (Q+1)^2*(U+1)^4 ≤ 100*n := by
    have h1 : ((Q:ℝ)+1)^2*((U:ℝ)+1)^4 ≤ 100*(n:ℝ) := by
      have h2 : (Q:ℝ)+1 ≤ 2*(n:ℝ)^(1/3:ℝ) := by linarith
      have h3 : (U:ℝ)+1 ≤ 2*(n:ℝ)^(1/16:ℝ) := by linarith
      calc
        _ ≤ (2*(n:ℝ)^(1/3:ℝ))^2*(2*(n:ℝ)^(1/16:ℝ))^4 := by gcongr
        _ = 64*(n:ℝ)^(11/12:ℝ) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/3:ℝ)), ← Real.rpow_mul hx0.le,
            ← Real.rpow_natCast ((n:ℝ)^(1/16:ℝ)), ← Real.rpow_mul hx0.le, mul_mul_mul_comm, ← Real.rpow_add hx0]
          norm_num
        _ ≤ 64*(n:ℝ)^(1:ℝ) := by
          have := hmono (show (11/12:ℝ) ≤ 1 by norm_num)
          linarith
        _ ≤ 100*(n:ℝ) := by rw [Real.rpow_one]; linarith
    exact_mod_cast h1
  have h2Qn : 2*Q ≤ n := by
    have h1 : 2*(Q:ℝ) < (n:ℝ) := by
      have h2 : 2*(Q:ℝ) ≤ 2*(n:ℝ)^(3/4:ℝ) := by
        have := hmono (show (1/3:ℝ) ≤ 3/4 by norm_num)
        linarith
      have h3 : (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(3/4:ℝ) = (n:ℝ) := by rw [← Real.rpow_add hx0]; norm_num
      have := hp (3/4)
      nlinarith
    exact_mod_cast h1.le
  -- divisor bound
  let τ := (n:ℝ)^(1/500:ℝ)
  have hτ1 : 1 ≤ τ := Real.one_le_rpow hx1 (by norm_num)
  have hdiv (a : ℕ) (ha : a ≤ n) : (a.divisors.card:ℝ) ≤ τ := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h]; simp; linarith
    · have h1 := hCd a h
      have h2 : (a.divisors.card:ℝ)^1000 ≤ (n:ℝ)^2 := by
        calc
          _ ≤ Cd*a := h1
          _ ≤ (n:ℝ)*(n:ℝ) := mul_le_mul g1 (by exact_mod_cast ha) (Nat.cast_nonneg _) hx0.le
          _ = _ := by ring
      have h3 : τ^1000 = (n:ℝ)^2 := by
        dsimp only [τ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast]
        norm_num
      rw [← h3] at h2
      exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by linarith) (by norm_num)).mp h2
  -- the function
  have hSc := ST_cont U L Q n
  have hGc : Continuous G := (hSc.mul hSc).mul (ee_cont.comp (continuous_const.mul continuous_id))
  have hGper (t : ℝ) : G (t+1) = G t := by
    dsimp only [G]
    rw [ST_period]
    congr 1
    rw [mul_add, ee_add, mul_one]
    have h1 := ee_int (-(n:ℤ))
    push_cast at h1
    rw [h1, mul_one]
  let C := fun t : ℝ => G t - G (t+1/2)
  have hCc : Continuous C := hGc.sub (hGc.comp (continuous_id.add continuous_const))
  have hCper (t : ℝ) : C (t+1) = C t := by
    dsimp only [C]
    rw [hGper, show t+1+1/2 = t+1/2+1 by ring, hGper]
  have hCanti (t : ℝ) : C (t+1/2) = -C t := by
    dsimp only [C]
    rw [show t+1/2+1/2 = t+1 by ring, hGper]; ring
  change ‖∫ t in (0:ℝ)..1, (wideW Q r).indicator C t‖ ≤ ε*n
  rw [wide_integral hCc hCper hQ1 hr0 hsep, odd_reduction hCc hCper hCanti Q hr0]
  -- one denominator
  let lam := (n:ℝ)^(1/10:ℝ)
  have hlam : 0 < lam := hp _
  have hlam1 : 1 ≤ lam := Real.one_le_rpow hx1 (by norm_num)
  let E := fun q : ℕ => Ce*τ^4*(n:ℝ)^(1+8*η)*(3*Q*(r/q))
  have hE0 (q : ℕ) : 0 ≤ E q := by dsimp only [E]; positivity
  let M := fun q : ℕ => 8*T^2*(n:ℝ)^(1+4/100:ℝ)/(q*Q)
  have hM0 (q : ℕ) : 0 ≤ M q := by dsimp only [M]; positivity
  -- amplitude bound for q' in {q, 2q}
  have hDb (q p : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) (hpn : p ≤ n) : ‖Dq p Q (betaT U L Q)‖ ≤ T*(n:ℝ)^(15/1000:ℝ)/q := by
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq
    have hp0 : 0 < p := by omega
    have hpr : (0:ℝ) < p := by exact_mod_cast hp0
    have hqpr : (q:ℝ) ≤ p := by exact_mod_cast hqp
    have hpnr : (p:ℝ) ≤ (n:ℝ) := by exact_mod_cast hpn
    have hβ (a : ℕ) : ‖betaT U L Q a‖ ≤ τ := by
      by_cases ha : a ≤ Q
      · exact (betaT_norm U L Q a).trans (hdiv a (by omega))
      · have : betaT U L Q a = 0 := by
          unfold betaT
          exact ite_eq_right (fun h => ha h.2)
        rw [this, norm_zero]; linarith
    have h1 := Dq_bound htot hT (show 0 < η by norm_num [η]) hp0 (by linarith : 0 ≤ τ) hβ (N := Q)
    have h2 : 1+Real.log ((Q:ℝ)+1) ≤ (n:ℝ)^(1/100:ℝ) := by
      refine le_trans ?_ g3
      have h3 : (Q:ℝ)+1 ≤ 2*(n:ℝ)+2 := by
        have : (2:ℝ)*Q ≤ (n:ℝ) := by exact_mod_cast h2Qn
        linarith
      have := Real.log_le_log (by positivity) h3
      linarith
    have h3 : (p:ℝ)^η ≤ (n:ℝ)^η := Real.rpow_le_rpow hpr.le hpnr (by norm_num [η])
    have hl0 : 0 ≤ Real.log ((Q:ℝ)+1) := Real.log_nonneg (by linarith)
    calc
      _ ≤ p.divisors.card * (T*(p:ℝ)^η*(τ*(1+Real.log (Q+1)))/p) := h1
      _ ≤ τ * (T*(n:ℝ)^η*(τ*(n:ℝ)^(1/100:ℝ))/q) := by
        have hd := hdiv p hpn
        have hnum : T*(p:ℝ)^η*(τ*(1+Real.log (Q+1))) ≤ T*(n:ℝ)^η*(τ*(n:ℝ)^(1/100:ℝ)) := by gcongr
        have hnum0 : 0 ≤ T*(n:ℝ)^η*(τ*(n:ℝ)^(1/100:ℝ)) := by positivity
        have h4 : T*(p:ℝ)^η*(τ*(1+Real.log (Q+1)))/p ≤ T*(n:ℝ)^η*(τ*(n:ℝ)^(1/100:ℝ))/q := by
          apply div_le_div₀ hnum0 hnum hq0 hqpr
        exact mul_le_mul hd h4 (by positivity) (by linarith)
      _ = T*(τ*(n:ℝ)^η*τ*(n:ℝ)^(1/100:ℝ))/q := by ring
      _ = _ := by
        dsimp only [τ, η]
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        norm_num
  have hmq (q p : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q) (hqp : q ≤ p) (hpn : p ≤ n) :
      ∫ b in ann Q r q, ‖Dq p Q (betaT U L Q) * geo n b‖^2 ≤ M q := by
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq
    have h1 := geo_ann (n := n) (Q := Q) hq hr0 hr2 (Dq p Q (betaT U L Q))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hDb q p hq hqp hpn) 2
    have hX30 : ((n:ℝ)^(15/1000:ℝ))^2 = (n:ℝ)^(3/100:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    have h3 : (T*(n:ℝ)^(15/1000:ℝ)/q)^2 = T^2*(n:ℝ)^(3/100:ℝ)/q^2 := by
      rw [div_pow, mul_pow, hX30]
    rw [h3] at h2
    have hif0 : 0 ≤ (if 2*q ≤ Q then 2*q/r else 2*(n:ℝ)^2*r/q) := by split_ifs <;> positivity
    apply (h1.trans (mul_le_mul_of_nonneg_right h2 hif0)).trans
    have hX1 : (n:ℝ)^(1+3/100:ℝ) = (n:ℝ)*(n:ℝ)^(3/100:ℝ) := by rw [Real.rpow_add hx0, Real.rpow_one]
    have hX2 : (n:ℝ)^(1+4/100:ℝ) = (n:ℝ)*(n:ℝ)^(3/100:ℝ)*(n:ℝ)^(1/100:ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hx0, ← Real.rpow_one_add' hx0.le (by norm_num)]; norm_num
    have h100 : 1 ≤ (n:ℝ)^(1/100:ℝ) := Real.one_le_rpow hx1 (by norm_num)
    split_ifs with hc
    · rw [hrdef]
      calc
        _ = 2*T^2*((n:ℝ)*(n:ℝ)^(3/100:ℝ))/(q*H) := by field_simp
        _ ≤ 2*T^2*((n:ℝ)*(n:ℝ)^(3/100:ℝ))/(q*Q) := by gcongr
        _ ≤ M q := by
          dsimp only [M]
          apply div_le_div_of_nonneg_right _ (by positivity)
          rw [hX2]
          have : 0 ≤ T^2*((n:ℝ)*(n:ℝ)^(3/100:ℝ)) := by positivity
          nlinarith
    · have hbig : (Q:ℝ) ≤ 2*q := by exact_mod_cast (not_le.mp hc).le
      rw [hrdef]
      calc
        _ = 2*T^2*((n:ℝ)*(n:ℝ)^(3/100:ℝ))*H/q^3 := by
          field_simp
        _ ≤ 2*T^2*((n:ℝ)*(n:ℝ)^(3/100:ℝ))*(Q*(n:ℝ)^(1/100:ℝ))/q^3 := by gcongr
        _ ≤ M q := by
          dsimp only [M]
          rw [div_le_div_iff₀ (by positivity) (by positivity), hX2]
          have h4 : (Q:ℝ)^2 ≤ 4*q^2 := by nlinarith
          have h5 : 0 ≤ 2*T^2*((n:ℝ)*(n:ℝ)^(3/100:ℝ))*(n:ℝ)^(1/100:ℝ)*q := by positivity
          calc
            _ = (2*T^2*((n:ℝ)*(n:ℝ)^(3/100:ℝ))*(n:ℝ)^(1/100:ℝ)*q)*(Q:ℝ)^2 := by ring
            _ ≤ (2*T^2*((n:ℝ)*(n:ℝ)^(3/100:ℝ))*(n:ℝ)^(1/100:ℝ)*q)*(4*q^2) := mul_le_mul_of_nonneg_left h4 h5
            _ = _ := by ring
  have hpiece (q p : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q) (hqp : q ≤ p) (hp2 : p ≤ 2*q) :
      ‖TA G p (ann Q r q)‖ ≤ (‖cq p n‖ + 2*q/lam)*M q + 2*lam*E q := by
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hpn : p ≤ n := by omega
    have hpr : (p:ℝ) ≤ 2*q := by exact_mod_cast hp2
    have hqQr : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
    have hξ1 : 1/(n:ℝ) ≤ r/q := by
      rw [hrdef, div_div, div_le_div_iff₀ hx0 (by positivity)]
      have h1 : (q:ℝ) ≤ H := hqQr.trans hHQ
      change 1*((n:ℝ)*q) ≤ H*(n:ℝ)
      nlinarith
    have hξ2 : r/q ≤ 1/2 := (div_le_self hr0.le hq1).trans hr2
    have he := hen n p U L Q (r/q) τ (by omega) (by omega) hpn hQn hUQ hξ1 hξ2 hτ1 hdiv
    have he2 : Ce * τ^4 * (n:ℝ)^(1+8*η) * ((Q+p)*(r/q)) ≤ E q := by
      dsimp only [E]
      have h1 : ((Q:ℝ)+p)*(r/q) ≤ 3*Q*(r/q) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hqp' := q_piece (ST U L Q n) hSc n p (Dq p Q (betaT U L Q)) (ann_measurable Q r q) (ann_sub Q r q) hlam (hE0 q)
      (he.trans (ENNReal.ofReal_le_ofReal he2))
    have hTA : TA G p (ann Q r q) = ∑ h ∈ (Finset.range p).filter (fun h => h.Coprime p), ∫ b in ann Q r q,
        ST U L Q n ((h:ℝ)/p + b)^2 * ee (-((n:ℝ)*((h:ℝ)/p + b))) := by
      unfold TA red
      apply Finset.sum_congr rfl
      intro h _
      congr 1
      ext b
      dsimp only [G]
      rw [pow_two, neg_mul]
    rw [hTA]
    apply hqp'.trans
    have hm := hmq q p hq hqQ hqp hpn
    have hm0 : 0 ≤ ∫ b in ann Q r q, ‖Dq p Q (betaT U L Q) * geo n b‖^2 := integral_nonneg fun b => sq_nonneg _
    apply add_le_add
    · apply mul_le_mul _ hm hm0 (by positivity)
      gcongr
    · exact mul_le_mul_of_nonneg_right (by linarith) (hE0 q)
  -- sum over odd q
  have hsumq : ‖∑ q ∈ (Finset.Icc 1 Q).filter Odd, TA C q (ann Q r q)‖ ≤
      ∑ q ∈ Finset.Icc 1 Q, ((‖cq q n‖ + ‖cq (2*q) n‖)*M q + 4*q/lam*M q + 4*lam*E q) := by
    apply (norm_sum_le _ _).trans
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Odd (Finset.Icc 1 Q)) ?_)
    · apply Finset.sum_le_sum
      intro q hq
      obtain ⟨h1, hodd⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp h1
      dsimp only [C]
      rw [TA_split hGc hGper hodd (ann_sub Q r q)]
      apply (norm_sub_le _ _).trans
      have a1 := hpiece q q hq1 hqQ le_rfl (by omega)
      have a2 := hpiece q (2*q) hq1 hqQ (by omega) le_rfl
      calc
        _ ≤ ((‖cq q n‖ + 2*q/lam)*M q + 2*lam*E q) + ((‖cq (2*q) n‖ + 2*q/lam)*M q + 2*lam*E q) := add_le_add a1 a2
        _ = _ := by ring
    · intro q _ _
      have := hM0 q
      have := hE0 q
      positivity
  apply hsumq.trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hlogQ : 1+Real.log (2*(Q:ℝ)+1) ≤ (n:ℝ)^(1/100:ℝ) := by
    refine le_trans ?_ g3
    have h3 : 2*(Q:ℝ)+1 ≤ 2*(n:ℝ)+2 := by
      have : (2:ℝ)*Q ≤ (n:ℝ) := by exact_mod_cast h2Qn
      linarith
    have := Real.log_le_log (by positivity) h3
    linarith
  have hlogQ1 : 1+Real.log ((Q:ℝ)+1) ≤ (n:ℝ)^(1/100:ℝ) := by
    refine le_trans ?_ hlogQ
    have := Real.log_le_log (by positivity) (show (Q:ℝ)+1 ≤ 2*Q+1 by linarith)
    linarith
  have hQ0 : (0:ℝ) < Q := by linarith
  -- first sum
  have s1 : ∑ q ∈ Finset.Icc 1 Q, (‖cq q n‖ + ‖cq (2*q) n‖)*M q ≤ 48*T^2*(n:ℝ)^(9/10:ℝ) := by
    have h1 : ∑ q ∈ Finset.Icc 1 Q, (‖cq q n‖ + ‖cq (2*q) n‖)*M q =
        8*T^2*(n:ℝ)^(1+4/100:ℝ)/Q*(∑ q ∈ Finset.Icc 1 Q, ‖cq q n‖/q + ∑ q ∈ Finset.Icc 1 Q, ‖cq (2*q) n‖/q) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      have hq0 : (0:ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      dsimp only [M]
      field_simp
    have hdn := hdiv n le_rfl
    have h2 : ∑ q ∈ Finset.Icc 1 Q, ‖cq q n‖/q ≤ τ*(n:ℝ)^(1/100:ℝ) := by
      apply (cq_sum hn0 Q).trans
      exact mul_le_mul hdn hlogQ1 (by have := Real.log_nonneg (show (1:ℝ) ≤ (Q:ℝ)+1 by linarith); linarith) (by linarith)
    have h3 : ∑ q ∈ Finset.Icc 1 Q, ‖cq (2*q) n‖/q ≤ 2*(τ*(n:ℝ)^(1/100:ℝ)) := by
      apply (cq_sum_double hn0 Q).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hdn hlogQ (by have := Real.log_nonneg (show (1:ℝ) ≤ 2*(Q:ℝ)+1 by linarith); linarith) (by linarith)
    rw [h1]
    have hinv : 1/(Q:ℝ) ≤ 2*(n:ℝ)^(-(1/3):ℝ) := by
      rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_div_iff₀ hQ0 (hp _)]
      linarith
    calc
      _ ≤ 8*T^2*(n:ℝ)^(1+4/100:ℝ)/Q*(τ*(n:ℝ)^(1/100:ℝ) + 2*(τ*(n:ℝ)^(1/100:ℝ))) := by gcongr
      _ = 24*T^2*((n:ℝ)^(1+4/100:ℝ)*(τ*(n:ℝ)^(1/100:ℝ)))*(1/Q) := by ring
      _ ≤ 24*T^2*((n:ℝ)^(1+4/100:ℝ)*(τ*(n:ℝ)^(1/100:ℝ)))*(2*(n:ℝ)^(-(1/3):ℝ)) := by gcongr
      _ = 48*T^2*((n:ℝ)^(1+4/100:ℝ)*(τ*(n:ℝ)^(1/100:ℝ))*(n:ℝ)^(-(1/3):ℝ)) := by ring
      _ ≤ _ := by
        dsimp only [τ]
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hmono (by norm_num)
  have s2 : ∑ q ∈ Finset.Icc 1 Q, 4*q/lam*M q ≤ 32*T^2*(n:ℝ)^(95/100:ℝ) := by
    have h1 : ∑ q ∈ Finset.Icc 1 Q, 4*(q:ℝ)/lam*M q = ∑ q ∈ Finset.Icc 1 Q, 32*T^2*(n:ℝ)^(1+4/100:ℝ)/(lam*Q) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hq0 : (0:ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      dsimp only [M]
      field_simp
      ring
    rw [h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    calc
      _ = 32*T^2*((n:ℝ)^(1+4/100:ℝ)/lam) := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_iff₀ hlam]
        dsimp only [lam]
        rw [← Real.rpow_add hx0]
        exact hmono (by norm_num)
  have s3 : ∑ q ∈ Finset.Icc 1 Q, 4*lam*E q ≤ 12*Ce*(n:ℝ)^(9/10:ℝ) := by
    have h1 : ∑ q ∈ Finset.Icc 1 Q, 4*lam*E q = 12*Ce*(lam*τ^4*(n:ℝ)^(1+8*η)*Q*r)*∑ q ∈ Finset.Icc 1 Q, (q:ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      dsimp only [E]
      rw [div_eq_mul_inv]; ring
    rw [h1]
    have h2 := (harm_Icc Q).trans hlogQ1
    have hτ4 : τ^4 = (n:ℝ)^(4/500:ℝ) := by
      dsimp only [τ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    have hr' : r ≤ (n:ℝ)^(1/3+1/100-1:ℝ) := by
      rw [hrdef, div_le_iff₀ hx0, ← Real.rpow_add_one hx0.ne']
      refine hHX.trans (hmono (by norm_num))
    calc
      _ ≤ 12*Ce*(lam*(n:ℝ)^(4/500:ℝ)*(n:ℝ)^(1+8*η)*(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/3+1/100-1:ℝ))*(n:ℝ)^(1/100:ℝ) := by
        rw [hτ4]; gcongr
      _ = 12*Ce*(lam*(n:ℝ)^(4/500:ℝ)*(n:ℝ)^(1+8*η)*(n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/3+1/100-1:ℝ)*(n:ℝ)^(1/100:ℝ)) := by ring
      _ ≤ _ := by
        dsimp only [lam]
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply hmono
        norm_num [η]
  have h95 : (n:ℝ)^(9/10:ℝ) ≤ (n:ℝ)^(95/100:ℝ) := hmono (by norm_num)
  have hKX : K*(n:ℝ)^(95/100:ℝ) ≤ ε*(n:ℝ) := by
    have h1 : K ≤ ε*(n:ℝ)^(1/20:ℝ) := by
      rw [div_le_iff₀ hε] at g4
      linarith
    calc
      _ ≤ (ε*(n:ℝ)^(1/20:ℝ))*(n:ℝ)^(95/100:ℝ) := mul_le_mul_of_nonneg_right h1 (hp _).le
      _ = ε*((n:ℝ)^(1/20:ℝ)*(n:ℝ)^(95/100:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  change _ ≤ ε*(n:ℝ)
  refine le_trans ?_ hKX
  have hT2 : 0 ≤ T^2*(n:ℝ)^(95/100:ℝ) := by positivity
  have hC2 : 0 ≤ Ce*(n:ℝ)^(95/100:ℝ) := by positivity
  have t1 : 48*T^2*(n:ℝ)^(9/10:ℝ) ≤ 48*(T^2*(n:ℝ)^(95/100:ℝ)) := by
    rw [mul_assoc]; gcongr
  have t3 : 12*Ce*(n:ℝ)^(9/10:ℝ) ≤ 12*(Ce*(n:ℝ)^(95/100:ℝ)) := by
    rw [mul_assoc]; gcongr
  dsimp only [K]
  linarith

/-- the statement of the task, from GRH -/
theorem half_shift_task (hGRH : GRHyp) :
    ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           have x7 : ℝ → ℕ := fun (x7 : ℝ) => ⌊(↑x4 : ℝ) ^ x7⌋₊;           have x8 : ℕ := x7 (1 / 16 : ℝ);           have x9 : ℕ := x7 (1 / 3 : ℝ);           have x10 : ℕ → ℝ := fun (x10 : ℕ) => ∑ x11 ∈ x10.divisors with x7 (1 / 4 : ℝ) < x11 ∧ x11 ≤ x9 ∧ x8 < x10 / x11, (∑ x12 ∈ x11.divisors with x8 < x12, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x12) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x10 / x11);           have x11 : ℝ → ℂ := fun (x11 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x11) : ℂ) * Complex.I);           have x12 : ℝ → ℂ := fun (x12 : ℝ) => ∑ x13 ∈ Finset.range (x4 + (1 : ℕ)), (↑(x10 x13) : ℂ) * x11 ((↑x13 : ℝ) * x12);           have x13 : ℝ → ℂ := fun (x13 : ℝ) => x12 x13 * x12 x13 * x11 (-(↑x4 : ℝ) * x13);           have x14 : ℝ → ℂ := {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x9 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧ |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑((256 : ℕ) * x9 * Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x15 : ℝ) * (↑x4 : ℝ))}ᶜ.indicator fun (x14 : ℝ) => (1 : ℂ);           have x15 : ℝ := (1 / 2 : ℝ);           |(∫ (x16 : ℝ) in (0 : ℝ)..x15, (x14 x16 - x14 (x16 + x15)) * (x13 x16 - x13 (x16 + x15))).re| ≤ x1 * (↑x4 : ℝ) := by
  classical
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := main_bound hGRH ε hε
  refine ⟨N₀, fun n hn heven => ?_⟩
  obtain ⟨hQ1, hr0, hsep, hmain⟩ := hN₀ n hn heven
  intro x7 x8 x9 x10 x11 x12 x13 x14 x15
  let U := ⌊(n:ℝ)^(1/16:ℝ)⌋₊
  let L := ⌊(n:ℝ)^(1/4:ℝ)⌋₊
  let Q := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
  let r := ((256*Q*Nat.log 2 (n+2)^2 : ℕ):ℝ)/n
  let G := fun t : ℝ => ST U L Q n t * ST U L Q n t * ee (-(n:ℝ)*t)
  have hG : x13 = G := rfl
  have hn0 : (0:ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have : r = 0 := by dsimp only [r]; rw [h]; simp
      have h2 : 0 < r := hr0
      linarith
    · exact_mod_cast h
  have hW : {x14 : ℝ | ∃ (x15 : ℕ) (x16 : ℕ), (1 : ℕ) ≤ x15 ∧ x15 ≤ x9 ∧ x16 ≤ x15 ∧ x16.Coprime x15 ∧
      |x14 - (↑x16 : ℝ) / (↑x15 : ℝ)| ≤ (↑((256 : ℕ) * x9 * Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x15 : ℝ) * (↑n : ℝ))} = wideW Q r := by
    ext t
    have hrad (q : ℕ) : ((256*Q*Nat.log 2 (n+2)^2 : ℕ):ℝ)/((q:ℝ)*(n:ℝ)) = r/q := by
      dsimp only [r]; rw [div_div, mul_comm (q:ℝ)]
    simp only [wideW, mem_ofPred_eq]
    change (∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a:ℝ)/q| ≤ ((256*Q*Nat.log 2 (n+2)^2 : ℕ):ℝ)/((q:ℝ)*(n:ℝ))) ↔ _
    simp only [hrad]
  have hM : x14 = (wideW Q r)ᶜ.indicator (fun _ => (1:ℂ)) := by
    dsimp only [x14]; rw [hW]
  have hSc := ST_cont U L Q n
  have hGc : Continuous G := (hSc.mul hSc).mul (ee_cont.comp (continuous_const.mul continuous_id))
  have hGper : Function.Periodic G 1 := by
    intro t
    dsimp only [G]
    rw [ST_period]
    congr 1
    rw [mul_add, ee_add, mul_one]
    have h1 := ee_int (-(n:ℤ))
    push_cast at h1
    rw [h1, mul_one]
  let C := fun t : ℝ => G t - G (t+1/2)
  have hCc : Continuous C := hGc.sub (hGc.comp (continuous_id.add continuous_const))
  have hmC : IntervalIntegrable (fun t => (wideW Q r)ᶜ.indicator (fun _ => (1:ℂ)) t * C t) volume 0 1 := by
    have e : (fun t => (wideW Q r)ᶜ.indicator (fun _ => (1:ℂ)) t * C t) = (wideW Q r)ᶜ.indicator C := by
      ext t
      by_cases h : t ∈ (wideW Q r)ᶜ
      · rw [indicator_of_mem h, indicator_of_mem h, one_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    rw [e, intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (hCc.intervalIntegrable 0 1)).indicator (wideW_measurable Q r).compl
  have hfold := GoldbachHalfShift.fold_half_mask ((wideW Q r)ᶜ.indicator (fun _ => (1:ℂ))) G hGper (hCc.intervalIntegrable 0 1) hmC
  have hind : ∫ t in (0:ℝ)..1, (1 - (wideW Q r)ᶜ.indicator (fun _ => (1:ℂ)) t) * (G t - G (t+1/2)) =
      ∫ t in (0:ℝ)..1, (wideW Q r).indicator C t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    by_cases h : t ∈ wideW Q r
    · rw [indicator_of_notMem (show t ∉ (wideW Q r)ᶜ from fun h' => h' h), indicator_of_mem h, sub_zero, one_mul]
    · rw [indicator_of_mem (show t ∈ (wideW Q r)ᶜ from h), indicator_of_notMem h, sub_self, zero_mul]
  rw [hind] at hfold
  rw [hM, hG]
  change |(∫ t in (0:ℝ)..(1/2), ((wideW Q r)ᶜ.indicator (fun _ => (1:ℂ)) t - (wideW Q r)ᶜ.indicator (fun _ => (1:ℂ)) (t+1/2)) *
    (G t - G (t+1/2))).re| ≤ ε*n
  rw [hfold, Complex.neg_re, abs_neg]
  exact (Complex.abs_re_le_norm _).trans hmain

end HalfW

end

section

namespace HalfW

open ArithmeticFunction Finset

noncomputable def primePart (n k : ℕ) : ℝ :=
  if n.sqrt < k then if k.Prime then Real.log (k : ℝ) else 0 else 0

noncomputable def weightedCoeff (U L Q : ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors with L < a ∧ a ≤ Q ∧ U < m / a,
    (∑ d ∈ a.divisors with U < d, ((moebius d : ℤ) : ℝ)) * f (m / a)

theorem weightedCoeff_sub (U L Q : ℕ) (f g : ℕ → ℝ) (m : ℕ) :
    weightedCoeff U L Q f m - weightedCoeff U L Q g m =
      weightedCoeff U L Q (fun k => f k - g k) m := by
  simp only [weightedCoeff, ← Finset.sum_sub_distrib, mul_sub]

theorem primePart_bounds (n k : ℕ) : 0 ≤ primePart n k ∧ primePart n k ≤ vonMangoldt k := by
  unfold primePart
  split_ifs with hroot hp
  · rw [vonMangoldt_apply_prime hp]
    exact ⟨hp.log_pos.le, le_rfl⟩
  all_goals exact ⟨le_rfl, vonMangoldt_nonneg⟩

private theorem primePart_support {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    (h : vonMangoldt k - primePart n k ≠ 0) :
    ∃ p j : ℕ, p ≤ n.sqrt ∧ j ≤ Nat.log 2 n ∧ k = p ^ j := by
  by_cases hp : k.Prime
  · refine ⟨k, 1, ?_, Nat.le_log_of_pow_le (by decide) (by simpa using hn), by simp⟩
    by_contra! hlt
    exact h (by simp [primePart, hlt, hp, vonMangoldt_apply_prime hp])
  · have hpow : IsPrimePow k := (vonMangoldt_ne_zero_iff).mp (by simpa [primePart, hp] using h)
    obtain ⟨j, hj, hj0, p, _, he, hprime⟩ := (isPrimePow_nat_iff_bounded_log k).mp hpow
    have hj2 : 2 ≤ j := by
      by_contra! hs
      have : j = 1 := by omega
      subst j
      rw [pow_one] at he
      exact hp (he.symm ▸ hprime)
    have hsq : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hprime.pos hj2
    refine ⟨p, j, Nat.le_sqrt.mpr ?_, hj.trans (Nat.log_mono_right hk), he⟩
    simpa only [sq] using hsq.trans (he.ge.trans hk)

def discardedSupport (n Q : ℕ) : Finset ℕ :=
  ((range (Q + 1)) ×ˢ ((range (n.sqrt + 1)) ×ˢ range (Nat.log 2 n + 1))).image
    (fun x => x.1 * x.2.1 ^ x.2.2)

theorem discardedSupport_card (n Q : ℕ) :
    (discardedSupport n Q).card ≤ (Q + 1) * ((n.sqrt + 1) * (Nat.log 2 n + 1)) := by
  simpa only [discardedSupport, card_product, card_range] using
    (card_image_le (s := (range (Q + 1)) ×ˢ ((range (n.sqrt + 1)) ×ˢ range (Nat.log 2 n + 1)))
      (f := fun x => x.1 * x.2.1 ^ x.2.2))

theorem discardedCoeff_zero {n U L Q m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n)
    (hs : m ∉ discardedSupport n Q) :
    weightedCoeff U L Q (fun k => vonMangoldt k - primePart n k) m = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp (mem_filter.mp ha).1
  have hq := (mem_filter.mp ha).2.2.1
  suffices h : vonMangoldt (m / a) - primePart n (m / a) = 0 by simp only [h, mul_zero]
  by_contra! h
  obtain ⟨p, j, hp, hj, he⟩ := primePart_support hn ((Nat.div_le_self m a).trans hm) h
  apply hs
  refine mem_image.mpr ⟨(a, p, j), ?_, ?_⟩
  · exact mem_product.mpr ⟨mem_range_succ_iff.mpr hq,
      mem_product.mpr ⟨mem_range_succ_iff.mpr hp, mem_range_succ_iff.mpr hj⟩⟩
  · change a * p ^ j = m
    rw [← he, Nat.mul_div_cancel' hdvd]

theorem weightedCoeff_abs_le {n U L Q m : ℕ} {f : ℕ → ℝ} {τ B : ℝ}
    (hm : m ≤ n) (hτ : 0 ≤ τ) (hB : 0 ≤ B)
    (hd : ∀ a ≤ n, (a.divisors.card : ℝ) ≤ τ) (hf : ∀ k ≤ n, |f k| ≤ B) :
    |weightedCoeff U L Q f m| ≤ τ ^ 2 * B := by
  classical
  unfold weightedCoeff
  apply (Finset.abs_sum_le_sum_abs ..).trans
  let s := m.divisors.filter (fun a => L < a ∧ a ≤ Q ∧ U < m / a)
  calc
    _ ≤ ∑ a ∈ s, τ * B := by
      apply sum_le_sum
      intro a ha
      obtain ⟨had, hm0⟩ := Nat.mem_divisors.mp (mem_filter.mp ha).1
      have han : a ≤ n := (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) had).trans hm
      rw [abs_mul]
      refine mul_le_mul ?_ (hf _ ((Nat.div_le_self m a).trans hm)) (abs_nonneg _) hτ
      calc
        _ ≤ ∑ d ∈ a.divisors.filter (fun d => U < d), |((moebius d : ℤ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ _d ∈ a.divisors.filter (fun d => U < d), (1 : ℝ) :=
          sum_le_sum fun d _ => by exact_mod_cast (abs_moebius_le_one (n := d))
        _ ≤ τ := by
          simpa using (show ((a.divisors.filter (fun d => U < d)).card : ℝ) ≤ τ from
            (by exact_mod_cast (card_filter_le _ _) :
              ((a.divisors.filter (fun d => U < d)).card : ℝ) ≤ a.divisors.card).trans (hd a han))
    _ ≤ τ ^ 2 * B := by
      rw [sum_const, nsmul_eq_mul]
      have hc : (s.card : ℝ) ≤ m.divisors.card := by exact_mod_cast (card_filter_le _ _)
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc.trans (hd m hm)) (mul_nonneg hτ hB)

end HalfW

end

section

namespace HalfW

open Complex Finset MeasureTheory
open scoped ComplexConjugate

noncomputable def freqSum (s : Finset ℕ) (w : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ m ∈ s, w m * ee ((m : ℝ) * t)

theorem freqSum_cont (s : Finset ℕ) (w : ℕ → ℂ) : Continuous (freqSum s w) := by
  unfold freqSum
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (ee_cont.comp (continuous_const.mul continuous_id))

theorem freqSum_sub (s : Finset ℕ) (w w' : ℕ → ℂ) (t : ℝ) :
    freqSum s w t - freqSum s w' t = freqSum s (fun k => w k - w' k) t := by
  simp only [freqSum, ← Finset.sum_sub_distrib, sub_mul]

theorem ee_half (k : ℕ) (t : ℝ) : ee ((k : ℝ) * (t + 1 / 2)) =
    ee ((k : ℝ) * t) * (-1 : ℂ) ^ k := by
  rw [mul_add, ee_add]
  congr 1
  unfold ee
  rw [show ((2 * Real.pi * ((k : ℝ) * (1 / 2)) : ℝ) : ℂ) * I =
    (k : ℂ) * ((Real.pi : ℂ) * I) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]

theorem half_odd_even (s : Finset ℕ) (w : ℕ → ℂ) {n : ℕ} (hn : Even n) (t : ℝ) :
    let G := fun t => freqSum s w t ^ 2 * ee (-(n : ℝ) * t)
    (2 : ℂ) * freqSum (s.filter Even) w t * freqSum (s.filter fun k => ¬Even k) w t *
      ee (-(n : ℝ) * t) = (G t - G (t + 1 / 2)) / 2 := by
  dsimp only
  have split (u : ℝ) : freqSum (s.filter Even) w u + freqSum (s.filter fun k => ¬Even k) w u =
      freqSum s w u := Finset.sum_filter_add_sum_filter_not s Even _
  have he : freqSum (s.filter Even) w (t + 1 / 2) = freqSum (s.filter Even) w t := by
    apply sum_congr rfl
    intro k hk
    rw [ee_half, (mem_filter.mp hk).2.neg_one_pow, mul_one]
  have ho : freqSum (s.filter fun k => ¬Even k) w (t + 1 / 2) =
      -freqSum (s.filter fun k => ¬Even k) w t := by
    unfold freqSum
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    rw [ee_half, neg_one_pow_eq_ite, ite_eq_right (mem_filter.mp hk).2, mul_neg, mul_one, mul_neg]
  have hphase : ee (-(n : ℝ) * (t + 1 / 2)) = ee (-(n : ℝ) * t) := by
    have h := ee_half n (-t - 1 / 2)
    rw [hn.neg_one_pow, mul_one, show -t - 1 / 2 + 1 / 2 = -t by ring] at h
    rw [show -(n : ℝ) * (t + 1 / 2) = (n : ℝ) * (-t - 1 / 2) by ring,
      show -(n : ℝ) * t = (n : ℝ) * (-t) by ring, h]
  rw [← split t, ← split (t + 1 / 2), he, ho, hphase]
  ring

private theorem ee_conjugate (x : ℝ) : conj (ee x) = ee (-x) := by
  unfold ee
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem orth_period (j : ℤ) :
    (∫ t in (0 : ℝ)..1, ee ((j : ℝ) * t)) = if j = 0 then 1 else 0 := by
  have h := intervalIntegral.integral_comp_add_right (a := (-(1 / 2) : ℝ)) (b := (1 / 2 : ℝ))
    (fun t : ℝ => ee ((j : ℝ) * t)) (1 / 2)
  norm_num at h
  rw [← h]
  simp_rw [mul_add, ee_add, mul_comm (ee ((j : ℝ) * _)) (ee ((j : ℝ) * (1 / 2)))]
  rw [intervalIntegral.integral_const_mul, ee_orth]
  split_ifs with h0
  · simp [h0, ee]
  · simp

theorem freqSum_parseval (s : Finset ℕ) (w : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖freqSum s w t‖ ^ 2) = ∑ k ∈ s, ‖w k‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  have integrable (k l : ℕ) : IntervalIntegrable
      (fun t => (w k * conj (w l)) * ee (((k : ℝ) - l) * t)) volume 0 1 :=
    (continuous_const.mul (ee_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have diag (k : ℕ) : IntervalIntegrable
      (fun t => ∑ l ∈ s, (w k * conj (w l)) * ee (((k : ℝ) - l) * t)) volume 0 1 :=
    (continuous_finsetSum _ fun _ _ => continuous_const.mul
      (ee_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have expn (t : ℝ) : ((‖freqSum s w t‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ s, ∑ l ∈ s, (w k * conj (w l)) * ee (((k : ℝ) - l) * t) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [freqSum, map_sum, map_mul]
    rw [sum_mul]
    simp_rw [mul_sum, ee_conjugate]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    rw [show ((k : ℝ) - l) * t = (k : ℝ) * t + -((l : ℝ) * t) by ring, ee_add]
    ring
  simp_rw [expn]
  rw [intervalIntegral.integral_finsetSum (fun k _ => diag k)]
  apply sum_congr rfl
  intro k hk
  rw [intervalIntegral.integral_finsetSum (fun l _ => integrable k l)]
  have pair (l : ℕ) : (∫ t in (0 : ℝ)..1, ee (((k : ℝ) - l) * t)) = if k = l then 1 else 0 := by
    simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero, Int.natCast_inj] using
      orth_period ((k : ℤ) - l)
  simp_rw [intervalIntegral.integral_const_mul, pair]
  rw [show (∑ l ∈ s, w k * conj (w l) * (if k = l then 1 else 0)) = w k * conj (w k) by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq s k]
    simp [hk]]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

end HalfW

end

section

namespace HalfW

open ArithmeticFunction Filter Finset MeasureTheory
open scoped Topology

noncomputable def primeSum (U L Q n : ℕ) : ℝ → ℂ :=
  freqSum (range (n + 1)) (fun m => (weightedCoeff U L Q (primePart n) m : ℂ))

theorem primeSum_cont (U L Q n : ℕ) : Continuous (primeSum U L Q n) := freqSum_cont _ _

private theorem weightedCoeff_add (U L Q : ℕ) (f g : ℕ → ℝ) (m : ℕ) :
    weightedCoeff U L Q f m + weightedCoeff U L Q g m =
      weightedCoeff U L Q (fun k => f k + g k) m := by
  simp only [weightedCoeff, ← Finset.sum_add_distrib, mul_add]

private theorem freqSum_add (s : Finset ℕ) (f g : ℕ → ℂ) (t : ℝ) :
    freqSum s f t + freqSum s g t = freqSum s (fun k => f k + g k) t := by
  simp only [freqSum, ← Finset.sum_add_distrib, add_mul]

private theorem eventual_coeff_bounds : ∀ᶠ n : ℕ in atTop,
    (∀ a ≤ n, (a.divisors.card : ℝ) ≤ (n : ℝ) ^ (1 / 200 : ℝ)) ∧
    Real.log n ≤ (n : ℝ) ^ (1 / 200 : ℝ) := by
  obtain ⟨C, _, hC⟩ := divisorPower 400 (by decide)
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 200 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hcast.eventually (eventually_ge_atTop C), hcast.eventually hlog,
    eventually_ge_atTop (1 : ℕ)] with n hnC hlog hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  refine ⟨?_, ?_⟩
  · intro a ha
    by_cases ha0 : a = 0
    · subst a
      simpa using Real.rpow_nonneg hn0 (1 / 200 : ℝ)
    have hCa := hC a (Nat.pos_of_ne_zero ha0)
    apply (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hn0 _) (by decide : 400 ≠ 0)).mp
    calc
      (a.divisors.card : ℝ) ^ 400 ≤ C * a := hCa
      _ ≤ (n : ℝ) * n := mul_le_mul hnC (by exact_mod_cast ha) (by positivity) hn0
      _ = ((n : ℝ) ^ (1 / 200 : ℝ)) ^ (400 : ℕ) := by
        rw [← Real.rpow_mul_natCast hn0]
        rw [show (1 / 200 : ℝ) * (400 : ℕ) = (2 : ℕ) by norm_num,
          Real.rpow_natCast, pow_two]
  · simpa only [Real.norm_of_nonneg (Real.log_nonneg hn1), Real.norm_of_nonneg (Real.rpow_nonneg hn0 _),
      one_mul] using hlog

private theorem abs_weight_bounds (n : ℕ) :
    (∀ k ≤ n, |vonMangoldt k - primePart n k| ≤ Real.log n) ∧
    (∀ k ≤ n, |vonMangoldt k + primePart n k| ≤ 2 * Real.log n) := by
  have hm (k : ℕ) (hk : k ≤ n) : vonMangoldt k ≤ Real.log n := by
    cases k with
    | zero => simpa using Real.log_natCast_nonneg n
    | succ k => exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hk))
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (primePart_bounds n k).2)]
    exact (sub_le_self _ (primePart_bounds n k).1).trans (hm k hk)
  · rw [abs_of_nonneg (add_nonneg vonMangoldt_nonneg (primePart_bounds n k).1), two_mul]
    exact add_le_add (hm k hk) ((primePart_bounds n k).2.trans (hm k hk))

private theorem cast_support_bound {n Q : ℕ} (hn : 1 ≤ n) (hQ : (Q : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ))
    (hlog : Real.log n ≤ (n : ℝ) ^ (1 / 200 : ℝ)) :
    ((discardedSupport n Q).card : ℝ) ≤
      4 * (1 / Real.log 2 + 1) * (n : ℝ) ^ (1 / 3 + 1 / 2 + 1 / 200 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hU : (Q : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    linarith [Real.one_le_rpow hn1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
  have hsqrt : (n.sqrt : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (by positivity) hn0.le).mpr
    simpa only [sq] using (show (n.sqrt : ℝ) * n.sqrt ≤ n by exact_mod_cast Nat.sqrt_le n)
  have hV : (n.sqrt : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    linarith [Real.one_le_rpow hn1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hW : (Nat.log 2 n : ℝ) + 1 ≤ (1 / Real.log 2 + 1) * (n : ℝ) ^ (1 / 200 : ℝ) := by
    have h := Real.natLog_le_logb n 2
    change (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 at h
    have h' := div_le_div_of_nonneg_right hlog hlog2.le
    have hp := Real.one_le_rpow hn1 (show (0 : ℝ) ≤ 1 / 200 by norm_num)
    calc
      _ ≤ (n : ℝ) ^ (1 / 200 : ℝ) / Real.log 2 + (n : ℝ) ^ (1 / 200 : ℝ) := by
        exact add_le_add (h.trans h') hp
      _ = _ := by ring
  calc
    _ ≤ ((Q : ℝ) + 1) * (((n.sqrt : ℝ) + 1) * ((Nat.log 2 n : ℝ) + 1)) := by
      exact_mod_cast discardedSupport_card n Q
    _ ≤ (2 * (n : ℝ) ^ (1 / 3 : ℝ)) *
        ((2 * (n : ℝ) ^ (1 / 2 : ℝ)) * ((1 / Real.log 2 + 1) * (n : ℝ) ^ (1 / 200 : ℝ))) := by
      gcongr
    _ = _ := by rw [Real.rpow_add hn0, Real.rpow_add hn0]; ring

theorem primeSum_energy : ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ U L Q : ℕ,
    (Q : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) →
    (∫ t in (0 : ℝ)..1, ‖ST U L Q n t - primeSum U L Q n t‖ ^ 2) ≤ D * (n : ℝ) ^ (9 / 10 : ℝ) ∧
    (∫ t in (0 : ℝ)..1, ‖ST U L Q n t + primeSum U L Q n t‖ ^ 2) ≤ 8 * (n : ℝ) ^ (21 / 20 : ℝ) := by
  let D : ℝ := 4 * (1 / Real.log 2 + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventual_coeff_bounds, eventually_ge_atTop (2 : ℕ)] with n hn hn2 U L Q hQ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  let s := range (n + 1)
  let δ := fun k => weightedCoeff U L Q (fun j => vonMangoldt j - primePart n j) k
  let σ := fun k => weightedCoeff U L Q (fun j => vonMangoldt j + primePart n j) k
  have hδ (t : ℝ) : ST U L Q n t - primeSum U L Q n t = freqSum s (fun k => (δ k : ℂ)) t := by
    change freqSum s (fun m => (weightedCoeff U L Q vonMangoldt m : ℂ)) t -
      freqSum s (fun m => (weightedCoeff U L Q (primePart n) m : ℂ)) t = _
    rw [freqSum_sub]
    simp only [δ, ← Complex.ofReal_sub, weightedCoeff_sub]
  have hσ (t : ℝ) : ST U L Q n t + primeSum U L Q n t = freqSum s (fun k => (σ k : ℂ)) t := by
    change freqSum s (fun m => (weightedCoeff U L Q vonMangoldt m : ℂ)) t +
      freqSum s (fun m => (weightedCoeff U L Q (primePart n) m : ℂ)) t = _
    rw [freqSum_add]
    simp only [σ, ← Complex.ofReal_add, weightedCoeff_add]
  have hδabs (k : ℕ) (hk : k ≤ n) : |δ k| ≤ (n : ℝ) ^ (3 / 200 : ℝ) := by
    have h := weightedCoeff_abs_le (U := U) (L := L) (Q := Q) hk
      (Real.rpow_nonneg hn0.le (1 / 200 : ℝ)) (Real.log_nonneg hn1) hn.1 (abs_weight_bounds n).1
    calc
      |δ k| ≤ ((n : ℝ) ^ (1 / 200 : ℝ)) ^ (2 : ℕ) * Real.log n := h
      _ ≤ ((n : ℝ) ^ (1 / 200 : ℝ)) ^ (2 : ℕ) * (n : ℝ) ^ (1 / 200 : ℝ) := by gcongr; exact hn.2
      _ = _ := by rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]; norm_num
  have hσabs (k : ℕ) (hk : k ≤ n) : |σ k| ≤ 2 * (n : ℝ) ^ (3 / 200 : ℝ) := by
    have h := weightedCoeff_abs_le (U := U) (L := L) (Q := Q) hk
      (Real.rpow_nonneg hn0.le (1 / 200 : ℝ)) (by positivity [Real.log_nonneg hn1]) hn.1 (abs_weight_bounds n).2
    calc
      |σ k| ≤ ((n : ℝ) ^ (1 / 200 : ℝ)) ^ (2 : ℕ) * (2 * Real.log n) := h
      _ ≤ ((n : ℝ) ^ (1 / 200 : ℝ)) ^ (2 : ℕ) * (2 * (n : ℝ) ^ (1 / 200 : ℝ)) := by gcongr; exact hn.2
      _ = _ := by rw [← Real.rpow_mul_natCast hn0.le, mul_left_comm, ← Real.rpow_add hn0]; norm_num
  simp_rw [hδ, hσ, freqSum_parseval, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · let T := s.filter fun m => m ∈ discardedSupport n Q
    have hs : (∑ m ∈ s, |δ m| ^ 2) = ∑ m ∈ T, |δ m| ^ 2 := by
      symm
      apply Finset.sum_filter_of_ne
      intro m hm hz
      by_contra h
      exact hz (by simp only [δ, discardedCoeff_zero hn2 (mem_range_succ_iff.mp hm) h, abs_zero, zero_pow (by decide : 2 ≠ 0)])
    rw [hs]
    have hc : T.card ≤ (discardedSupport n Q).card := card_le_card fun _ hx => (mem_filter.mp hx).2
    calc
      _ ≤ ∑ _m ∈ T, ((n : ℝ) ^ (3 / 200 : ℝ)) ^ (2 : ℕ) := by
        apply sum_le_sum
        intro m hm
        exact pow_le_pow_left₀ (abs_nonneg _) (hδabs m (mem_range_succ_iff.mp (mem_filter.mp hm).1)) _
      _ = (T.card : ℝ) * ((n : ℝ) ^ (3 / 200 : ℝ)) ^ (2 : ℕ) := by simp
      _ ≤ (D * (n : ℝ) ^ (1 / 3 + 1 / 2 + 1 / 200 : ℝ)) * ((n : ℝ) ^ (3 / 200 : ℝ)) ^ (2 : ℕ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (by exact_mod_cast hc : (T.card : ℝ) ≤ (discardedSupport n Q).card).trans (cast_support_bound (by omega) hQ hn.2)
      _ ≤ _ := by
        rw [mul_assoc, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
        gcongr
        norm_num
  · calc
      _ ≤ ∑ _m ∈ s, (2 * (n : ℝ) ^ (3 / 200 : ℝ)) ^ (2 : ℕ) := by
        apply sum_le_sum
        intro m hm
        exact pow_le_pow_left₀ (abs_nonneg _) (hσabs m (mem_range_succ_iff.mp hm)) _
      _ = ((n : ℝ) + 1) * (2 * (n : ℝ) ^ (3 / 200 : ℝ)) ^ (2 : ℕ) := by simp [s]
      _ ≤ (2 * (n : ℝ)) * (2 * (n : ℝ) ^ (3 / 200 : ℝ)) ^ (2 : ℕ) := by gcongr; linarith
      _ = 8 * (n : ℝ) ^ (1 + (3 / 200) * 2 : ℝ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hn0.le, Real.rpow_add hn0, Real.rpow_one]
        norm_num
        ring
      _ ≤ _ := by gcongr; norm_num

end HalfW

end

section

namespace HalfW

open Filter Finset MeasureTheory Set GoldbachDensity GoldbachDensityProgression WindowL2
open scoped Topology

noncomputable def mask (W : Set ℝ) : ℝ → ℂ := Wᶜ.indicator (fun _ => 1)

noncomputable def wave (n : ℕ) (S : ℝ → ℂ) (t : ℝ) : ℂ :=
  S t ^ 2 * ee (-(n : ℝ) * t)

noncomputable def wideTerm (W : Set ℝ) (n : ℕ) (S : ℝ → ℂ) : ℝ → ℂ :=
  W.indicator (fun t => wave n S t - wave n S (t + 1 / 2))

theorem wave_cont {S : ℝ → ℂ} (hS : Continuous S) (n : ℕ) : Continuous (wave n S) :=
  (hS.pow 2).mul (ee_cont.comp (continuous_const.mul continuous_id))

theorem wave_period {S : ℝ → ℂ} (hS : Function.Periodic S 1) (n : ℕ) :
    Function.Periodic (wave n S) 1 := by
  intro t
  unfold wave
  rw [hS, mul_add, ee_add, mul_one]
  have h := ee_int (-(n : ℤ))
  push_cast at h
  rw [h, mul_one]

private theorem integrable_indicator {W : Set ℝ} (hW : MeasurableSet W)
    {f : ℝ → ℂ} (hf : Continuous f) : IntervalIntegrable (W.indicator f) volume 0 1 := by
  rw [intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp (hf.intervalIntegrable 0 1)).indicator hW

private theorem wideTerm_integrable {W : Set ℝ} (hW : MeasurableSet W)
    {S : ℝ → ℂ} (hS : Continuous S) (n : ℕ) : IntervalIntegrable (wideTerm W n S) volume 0 1 :=
  integrable_indicator hW ((wave_cont hS n).sub ((wave_cont hS n).comp (continuous_id.add continuous_const)))

theorem fold_to_wide {W : Set ℝ} (hW : MeasurableSet W) {G : ℝ → ℂ}
    (hG : Continuous G) (hper : Function.Periodic G 1) :
    (∫ t in (0 : ℝ)..(1 / 2), (mask W t - mask W (t + 1 / 2)) * (G t - G (t + 1 / 2))) =
      -(∫ t in (0 : ℝ)..1, W.indicator (fun t => G t - G (t + 1 / 2)) t) := by
  let F := fun t : ℝ => G t - G (t + 1 / 2)
  have hF : Continuous F := hG.sub (hG.comp (continuous_id.add continuous_const))
  have e (t : ℝ) : mask W t * F t = Wᶜ.indicator F t := by
    by_cases ht : t ∈ Wᶜ <;> simp [mask, ht]
  have e' (t : ℝ) : (1 - mask W t) * F t = W.indicator F t := by
    by_cases ht : t ∈ W <;> simp [mask, ht]
  have hm : IntervalIntegrable (fun t => mask W t * F t) volume 0 1 := by
    simp_rw [e]
    exact integrable_indicator hW.compl hF
  have hf := GoldbachHalfShift.fold_half_mask (mask W) G hper (hF.intervalIntegrable 0 1) hm
  change _ = -(∫ t in (0 : ℝ)..1, (1 - mask W t) * F t) at hf
  simpa only [e'] using hf

private theorem wave_sub_norm (n : ℕ) (f g : ℝ → ℂ) (t : ℝ) :
    ‖wave n f t - wave n g t‖ = ‖f t - g t‖ * ‖f t + g t‖ := by
  rw [wave, wave, ← sub_mul, norm_mul, ee_norm, mul_one, sq_sub_sq, norm_mul, mul_comm]

private theorem young_scaled {x y a : ℝ} (ha : 0 < a) :
    2 * (x * y) ≤ a * x ^ 2 + a⁻¹ * y ^ 2 := by
  apply (le_of_mul_le_mul_left ?_ ha)
  calc
    a * (2 * (x * y)) ≤ (a * x)^2 + y^2 := by nlinarith [sq_nonneg (a * x - y)]
    _ = a * (a * x ^ 2 + a⁻¹ * y ^ 2) := by field_simp

theorem wide_change_bound {W : Set ℝ} (hW : MeasurableSet W) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfper : Function.Periodic f 1)
    (hgper : Function.Periodic g 1) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ‖(∫ t in (0 : ℝ)..1, wideTerm W n f t) - (∫ t in (0 : ℝ)..1, wideTerm W n g t)‖ ≤
      a * (∫ t in (0 : ℝ)..1, ‖f t - g t‖ ^ 2) +
        a⁻¹ * (∫ t in (0 : ℝ)..1, ‖f t + g t‖ ^ 2) := by
  let E := fun t : ℝ => (a * ‖f t - g t‖ ^ 2 + a⁻¹ * ‖f t + g t‖ ^ 2) / 2
  have hE : Continuous E := ((continuous_const.mul ((hf.sub hg).norm.pow 2)).add
    (continuous_const.mul ((hf.add hg).norm.pow 2))).div_const _
  have hEper : Function.Periodic E 1 := by intro t; simp only [E, hfper t, hgper t]
  have hE0 (t : ℝ) : 0 ≤ E t := by dsimp [E]; positivity
  have hpoint (t : ℝ) : ‖wave n f t - wave n g t‖ ≤ E t := by
    rw [wave_sub_norm]
    apply (le_div_iff₀ (by norm_num)).mpr
    rw [mul_comm _ (2 : ℝ)]
    exact young_scaled ha
  let T := fun t : ℝ => wideTerm W n f t - wideTerm W n g t
  have hT : IntervalIntegrable T volume 0 1 := (wideTerm_integrable hW hf n).sub (wideTerm_integrable hW hg n)
  have hEi : IntervalIntegrable E volume 0 1 := hE.intervalIntegrable _ _
  have hEsi : IntervalIntegrable (fun t => E (t + 1 / 2)) volume 0 1 :=
    (hE.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hshift : (∫ t in (0 : ℝ)..1, E (t + 1 / 2)) = ∫ t in (0 : ℝ)..1, E t := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ)]
    simpa only [zero_add] using hEper.intervalIntegral_add_eq (1 / 2) 0
  rw [← intervalIntegral.integral_sub (wideTerm_integrable hW hf n) (wideTerm_integrable hW hg n)]
  change ‖∫ t in (0 : ℝ)..1, T t‖ ≤ _
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖T t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (E t + E (t + 1 / 2)) := by
      apply intervalIntegral.integral_mono_on zero_le_one hT.norm (hEi.add hEsi)
      intro t _
      by_cases ht : t ∈ W
      · simp only [T, wideTerm, indicator_of_mem ht]
        rw [show wave n f t - wave n f (t + 1 / 2) - (wave n g t - wave n g (t + 1 / 2)) =
          (wave n f t - wave n g t) - (wave n f (t + 1 / 2) - wave n g (t + 1 / 2)) by ring]
        exact (norm_sub_le _ _).trans (add_le_add (hpoint t) (hpoint (t + 1 / 2)))
      · simpa only [T, wideTerm, indicator_of_notMem ht, sub_self, norm_zero] using
          (add_nonneg (hE0 t) (hE0 (t + 1 / 2)))
    _ = _ := by
      have hδ : IntervalIntegrable (fun t => a * ‖f t - g t‖ ^ 2) volume 0 1 :=
        (continuous_const.mul ((hf.sub hg).norm.pow 2)).intervalIntegrable _ _
      have hσ : IntervalIntegrable (fun t => a⁻¹ * ‖f t + g t‖ ^ 2) volume 0 1 :=
        (continuous_const.mul ((hf.add hg).norm.pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hEi hEsi, hshift]
      dsimp only [E]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add hδ hσ,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring

end HalfW

end

section

namespace HalfW

open Filter Finset MeasureTheory Set GoldbachDensity GoldbachDensityProgression WindowL2
open scoped Topology

private theorem prime_period (U L Q n : ℕ) : Function.Periodic (primeSum U L Q n) 1 := by
  intro t
  unfold primeSum freqSum
  simp only [ee_period]

private theorem wide_change_small (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ U L Q : ℕ,
    (Q : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) → ∀ (W : Set ℝ), MeasurableSet W →
    ‖(∫ t in (0 : ℝ)..1, wideTerm W n (ST U L Q n) t) -
      (∫ t in (0 : ℝ)..1, wideTerm W n (primeSum U L Q n) t)‖ ≤ ε * n := by
  obtain ⟨D, hD, hE⟩ := primeSum_energy
  have hlim := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 60 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop ((D + 8) / ε))
  filter_upwards [hE, hlim, eventually_ge_atTop (1 : ℕ)] with n hE hlim hn U L Q hQ W hW
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let a := (n : ℝ) ^ (1 / 12 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hn0 _
  have hscale := wide_change_bound hW (ST_cont U L Q n) (primeSum_cont U L Q n)
    (ST_period U L Q n) (prime_period U L Q n) n ha
  obtain ⟨hδ, hσ⟩ := hE U L Q hQ
  apply hscale.trans
  calc
    _ ≤ a * (D * (n : ℝ) ^ (9 / 10 : ℝ)) + a⁻¹ * (8 * (n : ℝ) ^ (21 / 20 : ℝ)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hδ ha.le) (mul_le_mul_of_nonneg_left hσ (by positivity))
    _ = D * (n : ℝ) ^ (59 / 60 : ℝ) + 8 * (n : ℝ) ^ (29 / 30 : ℝ) := by
      dsimp only [a]
      rw [← Real.rpow_neg hn0.le, mul_left_comm _ D, mul_left_comm _ (8 : ℝ),
        ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      norm_num
    _ ≤ (D + 8) * (n : ℝ) ^ (59 / 60 : ℝ) := by
      rw [add_mul]
      have hp := Real.rpow_le_rpow_of_exponent_le hn1 (show (29 / 30 : ℝ) ≤ 59 / 60 by norm_num)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by norm_num))
    _ ≤ _ := by
      change (D + 8) / ε ≤ (n : ℝ) ^ (1 / 60 : ℝ) at hlim
      have h := (div_le_iff₀ hε).mp hlim
      calc
        _ ≤ ((n : ℝ) ^ (1 / 60 : ℝ) * ε) * (n : ℝ) ^ (59 / 60 : ℝ) :=
          mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by rw [mul_comm _ ε, mul_assoc, ← Real.rpow_add hn0]; norm_num

private noncomputable def taskWide (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q j : ℕ, 1 ≤ q ∧ q ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ ∧ j ≤ q ∧ j.Coprime q ∧
    |t - (j : ℝ) / (q : ℝ)| ≤
      ((256 * ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ * Nat.log 2 (n + 2) ^ 2 : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))}

set_option maxHeartbeats 1200000 in
theorem prime_bound_from_grh (hGRH : GRHyp) : ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
    ∀ n : ℕ, n₀ ≤ n → Even n →
      let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
      let L := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
      let Q := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
      let s := range (n + 1)
      let w := fun m => (weightedCoeff U L Q (primePart n) m : ℂ)
      let M := mask (taskWide n)
      ‖∫ t in (0 : ℝ)..(1 / 2), (M t - M (t + 1 / 2)) *
        ((2 : ℂ) * freqSum (s.filter Even) w t * freqSum (s.filter fun k => ¬Even k) w t) *
        ee (-(n : ℝ) * t)‖ ≤ ε * n := by
  intro ε hε
  obtain ⟨N, hN⟩ := main_bound hGRH (ε / 2) (by positivity)
  obtain ⟨N', hN'⟩ := eventually_atTop.mp (wide_change_small (ε / 2) (by positivity))
  refine ⟨max N N', fun n hn hnEven => ?_⟩
  obtain ⟨_, _, _, hmain⟩ := hN n ((le_max_left _ _).trans hn) hnEven
  dsimp only
  let U := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
  let L := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
  let Q := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let r := ((256 * Q * Nat.log 2 (n + 2)^2 : ℕ) : ℝ) / n
  let S := primeSum U L Q n
  have hW : taskWide n = wideW Q r := by
    ext t
    simp only [taskWide, wideW, mem_ofPred_eq, r, Q, div_div, mul_comm (n : ℝ)]
  have hWm := wideW_measurable Q r
  have hchange := hN' n ((le_max_right _ _).trans hn) U L Q (Nat.floor_le (by positivity))
    (wideW Q r) hWm
  have hmain' : ‖∫ t in (0 : ℝ)..1, wideTerm (wideW Q r) n (ST U L Q n) t‖ ≤ ε / 2 * n := by
    unfold wideTerm wave
    simp only [pow_two]
    exact hmain
  have he : ‖∫ t in (0 : ℝ)..1, wideTerm (wideW Q r) n S t‖ ≤ ε * n := by
    let x := ∫ t in (0 : ℝ)..1, wideTerm (wideW Q r) n (ST U L Q n) t
    let y := ∫ t in (0 : ℝ)..1, wideTerm (wideW Q r) n S t
    have h := norm_sub_le x (x - y)
    rw [sub_sub_cancel] at h
    calc
      ‖y‖ ≤ ‖x‖ + ‖x - y‖ := h
      _ ≤ (ε / 2) * n + (ε / 2) * n := add_le_add hmain' hchange
      _ = ε * n := by ring
  rw [hW]
  let w : ℕ → ℂ := fun m => (weightedCoeff U L Q (primePart n) m : ℂ)
  let A := freqSum ((range (n + 1)).filter Even) w
  let B := freqSum ((range (n + 1)).filter fun k => ¬Even k) w
  let M := mask (wideW Q r)
  change ‖∫ t in (0 : ℝ)..(1 / 2), (M t - M (t + 1 / 2)) * (2 * A t * B t) * ee (-(n : ℝ) * t)‖ ≤ ε * n
  have hconvert (t : ℝ) : (M t - M (t + 1 / 2)) * (2 * A t * B t) * ee (-(n : ℝ) * t) =
      ((M t - M (t + 1 / 2)) * (wave n S t - wave n S (t + 1 / 2))) / 2 := by
    have hfactor : (2 : ℂ) * A t * B t * ee (-(n : ℝ) * t) =
        (wave n S t - wave n S (t + 1 / 2)) / 2 := half_odd_even (range (n + 1)) w hnEven t
    rw [mul_assoc, hfactor, mul_div_assoc']
  rw [intervalIntegral.integral_congr (fun t _ => hconvert t), intervalIntegral.integral_div]
  dsimp only [M]
  rw [
    fold_to_wide hWm (wave_cont (primeSum_cont U L Q n) n) (wave_period (prime_period U L Q n) n),
    norm_div, norm_neg, Complex.norm_ofNat]
  change ‖∫ t in (0 : ℝ)..1, wideTerm (wideW Q r) n S t‖ / 2 ≤ ε * n
  calc
    _ ≤ ‖∫ t in (0 : ℝ)..1, wideTerm (wideW Q r) n S t‖ := div_le_self (norm_nonneg _) (by norm_num)
    _ ≤ _ := he

end HalfW

end

set_option maxHeartbeats 1200000 in
theorem Conjectures.Cuts.Taskaec19519b37c8047b840a6b5 : have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => (256 : ℕ) * x2 x4 * x3 x4; have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x2 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - (↑x8 : ℝ) / (↑x7 : ℝ)| ≤ (↑(x4 x5) : ℝ) / ((↑x7 : ℝ) * (↑x5 : ℝ))}; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 16 : ℝ)⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (1 / 4 : ℝ)⌋₊; have x8 : ℕ → ℕ → ℝ := fun (x8 x9 : ℕ) => ∑ x10 ∈ x9.divisors with x7 x8 < x10 ∧ x10 ≤ x2 x8 ∧ x6 x8 < x9 / x10, (∑ x11 ∈ x10.divisors with x6 x8 < x11, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x11) : ℝ)) * if x8.sqrt < x9 / x10 then if Nat.Prime (x9 / x10) then Real.log (↑(x9 / x10) : ℝ) else (0 : ℝ) else (0 : ℝ); have x9 : (x9 : ℕ → Prop) → [x10 : DecidablePred x9] → ℕ → ℝ → ℂ := fun (x9 : ℕ → Prop) [DecidablePred x9] (x11 : ℕ) (x12 : ℝ) => ∑ x13 ∈ Finset.range (x11 + (1 : ℕ)) with x9 x13, (↑(x8 x11 x13) : ℂ) * x1 ((↑x13 : ℝ) * x12); have x10 : ℕ → ℝ → ℂ := fun (x10 : ℕ) (x11 : ℝ) => x9 Even x10 x11; have x11 : ℕ → ℝ → ℂ := fun (x11 : ℕ) (x12 : ℝ) => x9 (fun (x13 : ℕ) => ¬Even x13) x11 x12; have x12 : ℕ → ℝ → ℂ := fun (x12 : ℕ) (x13 : ℝ) => (x5 x12)ᶜ.indicator (fun (x14 : ℝ) => (1 : ℂ)) x13; have x13 : ℕ → ℝ → ℂ := fun (x13 : ℕ) (x14 : ℝ) => x1 (-(↑x13 : ℝ) * x14); have x14 : ℕ → ℝ → ℂ := fun (x14 : ℕ) (x15 : ℝ) => (x12 x14 x15 - x12 x14 (x15 + (1 / 2 : ℝ))) * ((2 : ℂ) * x10 x14 x15 * x11 x14 x15) * x13 x14 x15; ∀ (x15 : ℝ), (0 : ℝ) < x15 → ∃ (x17 : ℕ), ∀ (x18 : ℕ), x17 ≤ x18 → Even x18 → ‖∫ (x21 : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), x14 x18 x21‖ ≤ x15 * (↑x18 : ℝ) := by
  exact HalfW.prime_bound_from_grh LFunction_eq_zero_re
