import Main
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Bases
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import Mathlib.NumberTheory.Harmonic.Bounds

namespace GoldbachPhaseRecurrence

open Filter
open scoped Topology

/-- Countably many unit phases return to one along the same arbitrarily late shifts. -/
theorem simultaneous_recurrence {ι : Type*} [Countable ι] (phase : ι → Circle) :
    ∃ shift : ℕ → ℕ, (∀ n, n ≤ shift n) ∧
      ∀ i, Tendsto (fun n => phase i ^ shift n) atTop (𝓝 1) := by
  let orbit : ℕ → ι → Circle := fun n i => phase i ^ n
  obtain ⟨z, k, hk, hlimit⟩ := SeqCompactSpace.tendsto_subseq orbit
  let shift : ℕ → ℕ := fun n => k (n + n) - k n
  have large (n : ℕ) : n ≤ shift n := by
    exact Nat.le_sub_of_add_le (hk.add_le_nat n n)
  refine ⟨shift, large, fun i => ?_⟩
  have subseq : Tendsto (fun n => phase i ^ k n) atTop (𝓝 (z i)) :=
    tendsto_pi_nhds.mp hlimit i
  have double : Tendsto (fun n : ℕ => n + n) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hquot := (subseq.comp double).mul subseq.inv
  have hpoint (n : ℕ) :
      phase i ^ shift n = phase i ^ k (n + n) * (phase i ^ k n)⁻¹ := by
    dsimp [shift]
    exact pow_sub _ (hk.monotone (by omega))
  simp only [Function.comp_apply, mul_inv_cancel] at hquot
  simpa only [hpoint] using hquot

/-- Absolute summability allows all the phases to be returned at once in the series value. -/
theorem summable_series_recurrence {ι : Type*} [Countable ι] (phase : ι → Circle) (a : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖)) :
    ∃ shift : ℕ → ℕ, (∀ n, n ≤ shift n) ∧
      Tendsto (fun n => ∑' i, a i * ((phase i ^ shift n : Circle) : ℂ)) atTop
        (𝓝 (∑' i, a i)) := by
  obtain ⟨shift, hshift, hphase⟩ := simultaneous_recurrence phase
  refine ⟨shift, hshift, ?_⟩
  apply tendsto_tsum_of_dominated_convergence ha
  · intro i
    have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    have h := (hc.tendsto (1 : Circle)).comp (hphase i)
    simpa using h.const_mul (a i)
  · exact Eventually.of_forall fun n i => by simp

/-- If an eventual real observable differs from the series by at most E, a strict margin at
the initial value is witnessed by the observable at arbitrarily late integer shifts. -/
theorem arbitrarily_late_above {ι : Type*} [Countable ι] (phase : ι → Circle) (a : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖)) (observable : ℕ → ℝ) (B E : ℝ)
    (hgap : B + E < (∑' i, a i).re)
    (herror : ∀ᶠ n in atTop,
      |observable n - (∑' i, a i * ((phase i ^ n : Circle) : ℂ)).re| ≤ E) :
    ∀ N : ℕ, ∃ n ≥ N, B < observable n := by
  obtain ⟨shift, hshift, hseries⟩ := summable_series_recurrence phase a ha
  have ht : Tendsto shift atTop atTop :=
    tendsto_atTop.mpr fun N => (eventually_ge_atTop N).mono fun n hn => hn.trans (hshift n)
  have hr := (Complex.continuous_re.tendsto _).comp hseries
  have hl := hr.eventually (lt_mem_nhds hgap)
  intro N
  have hgood : ∀ᶠ n in atTop, N ≤ shift n ∧ B < observable (shift n) := by
    filter_upwards [eventually_ge_atTop N, hl, ht.eventually herror] with n hn hn' herr
    refine ⟨hn.trans (hshift n), ?_⟩
    change B + E < (∑' i, a i * ((phase i ^ shift n : Circle) : ℂ)).re at hn'
    have hle := (abs_le.mp herr).1
    linarith
  obtain ⟨n, hn⟩ := hgood.exists
  exact ⟨shift n, hn⟩

noncomputable def criticalPoint (γ : ℝ) : ℂ := ⟨1 / 2, γ⟩

/-- The individual critical-line coefficient of the logarithmic increment integrated over
the interval from a to b. -/
noncomputable def averagedCoefficient (h a b γ : ℝ) : ℂ :=
  ((Complex.exp ((h : ℂ) * criticalPoint γ) - 1) / criticalPoint γ) *
    (∫ t in a..b, Complex.exp (((γ : ℂ) * Complex.I) * (t : ℂ)))

/-- One power of the ordinate comes from the residue, and one from the interval integral. -/
theorem averagedCoefficient_norm_le (h a b : ℝ) {γ : ℝ} (hγ : 0 < |γ|) :
    ‖averagedCoefficient h a b γ‖ ≤
      (2 * (Real.exp (h / 2) + 1)) * (|γ| ^ 2)⁻¹ := by
  let z := criticalPoint γ
  let k : ℂ := (γ : ℂ) * Complex.I
  have hz : |γ| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hre : ((h : ℂ) * z).re = h / 2 := by
    simp [z, criticalPoint, Complex.mul_re, div_eq_mul_inv]
  have num : ‖Complex.exp ((h : ℂ) * z) - 1‖ ≤ Real.exp (h / 2) + 1 := by
    simpa only [Complex.norm_exp, hre, norm_one] using
      norm_sub_le (Complex.exp ((h : ℂ) * z)) (1 : ℂ)
  have hfirst : ‖(Complex.exp ((h : ℂ) * z) - 1) / z‖ ≤
      (Real.exp (h / 2) + 1) / |γ| := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right num (norm_nonneg z)).trans
      (div_le_div_of_nonneg_left (by positivity) hγ hz)
  have hk : ‖k‖ = |γ| := by simp [k, Real.norm_eq_abs]
  have hkne : k ≠ 0 := norm_pos_iff.mp (by rwa [hk])
  have unit (t : ℝ) : ‖Complex.exp (k * (t : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [k, Complex.mul_re]
  have hsecond : ‖∫ t in a..b, Complex.exp (k * (t : ℂ))‖ ≤ 2 / |γ| := by
    rw [integral_exp_mul_complex hkne, norm_div, hk]
    apply div_le_div_of_nonneg_right _ hγ.le
    simpa only [unit, one_add_one_eq_two] using
      norm_sub_le (Complex.exp (k * (b : ℂ))) (Complex.exp (k * (a : ℂ)))
  change ‖((Complex.exp ((h : ℂ) * z) - 1) / z) *
    (∫ t in a..b, Complex.exp (k * (t : ℂ)))‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ((Real.exp (h / 2) + 1) / |γ|) * (2 / |γ|) :=
      mul_le_mul hfirst hsecond (norm_nonneg _) (by positivity)
    _ = _ := by rw [← inv_pow]; ring

/-- The averaged spectrum recurs when the inverse squares of the ordinates are summable. -/
theorem averaged_spectrum_recurrence (h a b : ℝ) (γ : ℕ → ℝ)
    (hγ : ∀ i, 0 < |γ i|) (hz : Summable (fun i => (|γ i| ^ 2)⁻¹)) :
    ∃ shift : ℕ → ℕ, (∀ n, n ≤ shift n) ∧
      Tendsto (fun n => ∑' i, averagedCoefficient h a b (γ i) *
        (((Circle.exp (γ i)) ^ shift n : Circle) : ℂ)) atTop
        (𝓝 (∑' i, averagedCoefficient h a b (γ i))) := by
  apply summable_series_recurrence
  apply (hz.mul_left (2 * (Real.exp (h / 2) + 1))).of_norm_bounded
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact averagedCoefficient_norm_le h a b (hγ i)

/-- The endpoint coefficient for a window weighted by exp(3t/2). This is the denominator
appearing in the first integrated explicit formula for ψ. -/
noncomputable def integratedWindowCoefficient (h a b γ : ℝ) : ℂ :=
  let ρ := criticalPoint γ
  (Complex.exp ((h : ℂ) * ρ) - 1) *
    (Complex.exp ((b : ℂ) * (ρ + 1)) - Complex.exp ((a : ℂ) * (ρ + 1))) / (ρ * (ρ + 1))

theorem integratedWindowCoefficient_norm_le (h a b γ : ℝ) :
    ‖integratedWindowCoefficient h a b γ‖ ≤
      ((Real.exp (h / 2) + 1) * (Real.exp (3 * b / 2) + Real.exp (3 * a / 2))) /
        ‖criticalPoint γ‖ ^ 2 := by
  let ρ := criticalPoint γ
  have hre (x : ℝ) : ((x : ℂ) * ρ).re = x / 2 := by
    simp [ρ, criticalPoint, Complex.mul_re, div_eq_mul_inv]
  have hre' (x : ℝ) : ((x : ℂ) * (ρ + 1)).re = 3 * x / 2 := by
    simp [ρ, criticalPoint, Complex.mul_re]
    ring
  have hden : ‖ρ‖ ^ 2 ≤ ‖ρ‖ * ‖ρ + 1‖ := by
    rw [pow_two]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply, ρ, criticalPoint]
    norm_num
  have hpos : 0 < ‖ρ‖ ^ 2 := by
    have h : ρ ≠ 0 := by
      intro hz
      have hreal := congrArg Complex.re hz
      norm_num [ρ, criticalPoint] at hreal
    exact sq_pos_of_pos (norm_pos_iff.mpr h)
  have hnum₁ : ‖Complex.exp ((h : ℂ) * ρ) - 1‖ ≤ Real.exp (h / 2) + 1 := by
    simpa only [Complex.norm_exp, hre, norm_one] using
      norm_sub_le (Complex.exp ((h : ℂ) * ρ)) (1 : ℂ)
  have hnum₂ : ‖Complex.exp ((b : ℂ) * (ρ + 1)) - Complex.exp ((a : ℂ) * (ρ + 1))‖ ≤
      Real.exp (3 * b / 2) + Real.exp (3 * a / 2) := by
    simpa only [Complex.norm_exp, hre'] using
      norm_sub_le (Complex.exp ((b : ℂ) * (ρ + 1))) (Complex.exp ((a : ℂ) * (ρ + 1)))
  unfold integratedWindowCoefficient
  rw [norm_div, norm_mul, norm_mul]
  exact (div_le_div_of_nonneg_right (mul_le_mul hnum₁ hnum₂ (norm_nonneg _) (by positivity))
    (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) hpos hden)

theorem summable_integratedWindowCoefficient {ι : Type*} (h a b : ℝ) (γ : ι → ℝ) (m : ι → ℕ)
    (hzero : Summable (fun i => (m i : ℝ) / ‖criticalPoint (γ i)‖ ^ 2)) :
    Summable (fun i => ‖(m i : ℂ) * integratedWindowCoefficient h a b (γ i)‖) := by
  let C := (Real.exp (h / 2) + 1) * (Real.exp (3 * b / 2) + Real.exp (3 * a / 2))
  apply (hzero.mul_left C).of_nonneg_of_le (fun i => norm_nonneg _)
  intro i
  rw [norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (m i : ℝ) * (C / ‖criticalPoint (γ i)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (integratedWindowCoefficient_norm_le h a b (γ i)) (by positivity)
    _ = _ := by ring

/-- Cauchy–Schwarz on a finite interval, proved by integrating a centered square. -/
theorem interval_integral_sq_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) MeasureTheory.volume a b) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * (∫ t in a..b, f t ^ 2) := by
  let A : ℝ := ∫ t in a..b, f t
  let c := A / (b - a)
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hc : (b - a) * c = A := by
    dsimp [c]
    field_simp
  have hlinear : IntervalIntegrable (fun t => 2 * c * f t) MeasureTheory.volume a b :=
    hf.const_mul _
  have hidentity : (∫ t in a..b, (f t - c) ^ 2) =
      (∫ t in a..b, f t ^ 2) - 2 * c * A + (b - a) * c ^ 2 := by
    calc
      _ = ∫ t in a..b, f t ^ 2 - 2 * c * f t + c ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hf2.sub hlinear) intervalIntegrable_const,
          intervalIntegral.integral_sub hf2 hlinear, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        rfl
  have hnonneg := intervalIntegral.integral_nonneg_of_forall (μ := MeasureTheory.volume)
    hab.le fun t => sq_nonneg (f t - c)
  rw [hidentity] at hnonneg
  have hbound : 2 * c * A - (b - a) * c ^ 2 ≤ (∫ t in a..b, f t ^ 2) := by
    linarith
  change A ^ 2 ≤ _
  calc
    A ^ 2 = (b - a) * (2 * c * A - (b - a) * c ^ 2) := by
      rw [← hc]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hlen.le

/-- A positive lower bound on a window integral gives a strict second-moment lower bound. -/
theorem weighted_moment_gt_of_integral_gt {a b w B : ℝ} (hab : a < b)
    (hw : 0 < w) (hB : 0 ≤ B) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (hdom : ∀ t ∈ Set.Icc a b, w * f t ^ 2 ≤ g t)
    (havg : B < (∫ t in a..b, f t)) :
    w * (B ^ 2 / (b - a)) < (∫ t in a..b, g t) := by
  have hlen := sub_pos.mpr hab
  have hsq : B ^ 2 < (∫ t in a..b, f t) ^ 2 :=
    (sq_lt_sq₀ hB (hB.trans havg.le)).mpr havg
  have hlt : B ^ 2 / (b - a) < (∫ t in a..b, f t ^ 2) :=
    (div_lt_iff₀ hlen).mpr (by
      rw [mul_comm _ (b - a)]
      exact hsq.trans_le (interval_integral_sq_le hab hf hf2))
  have hi := intervalIntegral.integral_mono_on hab.le (hf2.const_mul w) hg hdom
  rw [intervalIntegral.integral_const_mul] at hi
  exact (mul_lt_mul_of_pos_left hlt hw).trans_le hi

/-- The signal in logarithmic coordinates after dividing the original signal by √y. -/
noncomputable def logWindowSignal (F : ℝ → ℝ) (u t : ℝ) : ℝ :=
  Real.exp (-(u + t) / 2) * F (Real.exp (u + t))

/-- The logarithmic window lower bound controls the original second moment up to X = exp u.
The substitution applies to discontinuous signals, including Chebyshev increments. -/
theorem normalized_moment_gt_of_window_integral_gt (F : ℝ → ℝ) {u a b B : ℝ}
    (hab : a < b) (hb : b ≤ 0) (ha : 1 ≤ Real.exp (u + a)) (hB : 0 ≤ B)
    (hf : IntervalIntegrable (logWindowSignal F u) MeasureTheory.volume a b)
    (hf2 : IntervalIntegrable (fun t => logWindowSignal F u t ^ 2) MeasureTheory.volume a b)
    (hF2 : IntervalIntegrable (fun y => F y ^ 2) MeasureTheory.volume 1 (Real.exp u))
    (havg : B < (∫ t in a..b, logWindowSignal F u t)) :
    Real.exp (2 * a) * (B ^ 2 / (b - a)) < (∫ y in 1..Real.exp u, F y ^ 2) / Real.exp u ^ 2 := by
  let g (t : ℝ) := Real.exp (2 * t) * logWindowSignal F u t ^ 2
  have hg : IntervalIntegrable g MeasureTheory.volume a b :=
    hf2.continuousOn_mul (by fun_prop)
  have hwindow := weighted_moment_gt_of_integral_gt hab (Real.exp_pos _) hB hf hf2 hg
    (fun t ht => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 (by norm_num))) (sq_nonneg _)) havg
  have hcoord (t : ℝ) :
      g t = (F (Real.exp (u + t)) ^ 2 * Real.exp (u + t)) * (Real.exp u ^ 2)⁻¹ := by
    have hsquare : Real.exp (-(u + t) / 2) ^ 2 = Real.exp (-(u + t)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hweight : Real.exp (2 * t) * Real.exp (-(u + t)) = Real.exp (t - u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp [g, logWindowSignal]
    rw [mul_pow, ← mul_assoc, hsquare, hweight, Real.exp_sub, Real.exp_add]
    field_simp [Real.exp_ne_zero]
  have hchange : (∫ t in a..b, g t) =
      (∫ y in Real.exp (u + a)..Real.exp (u + b), F y ^ 2) / Real.exp u ^ 2 := by
    calc
      _ = ∫ t in a..b, (F (Real.exp (u + t)) ^ 2 * Real.exp (u + t)) * (Real.exp u ^ 2)⁻¹ :=
        intervalIntegral.integral_congr fun t _ => hcoord t
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, div_eq_mul_inv]
        congr 1
        exact intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
          (f := fun t => Real.exp (u + t)) (f' := fun t => Real.exp (u + t))
          (g := fun y => F y ^ 2) (by fun_prop)
          (fun t _ => by simpa using ((hasDerivAt_id t).const_add u).exp)
          (fun t _ => (Real.exp_pos (u + t)).le)
  have hwhole : (∫ y in Real.exp (u + a)..Real.exp (u + b), F y ^ 2) ≤
      (∫ y in 1..Real.exp u, F y ^ 2) :=
    intervalIntegral.integral_mono_interval ha (Real.exp_le_exp.mpr (add_le_add_right hab.le u))
      (Real.exp_le_exp.mpr (by linarith)) (Eventually.of_forall fun y => sq_nonneg (F y)) hF2
  exact (hwindow.trans_eq hchange).trans_le
    (div_le_div_of_nonneg_right hwhole (sq_nonneg (Real.exp u)))

/-- A recurring spectral approximation to the logarithmic window integral gives
a lower bound for the original normalized second moment at arbitrarily large scales. -/
theorem arbitrarily_late_normalized_moment_above {ι : Type*} [Countable ι]
    (phase : ι → Circle) (coeff : ι → ℂ)
    (hcoeff : Summable (fun i => ‖coeff i‖)) (F : ℝ → ℝ)
    {a b B E : ℝ} (hab : a < b) (hb : b ≤ 0) (hB : 0 ≤ B)
    (hgap : B + E < (∑' i, coeff i).re)
    (herror : ∀ᶠ n : ℕ in atTop,
      |(∫ t in a..b, logWindowSignal F n t) -
        (∑' i, coeff i * ((phase i ^ n : Circle) : ℂ)).re| ≤ E)
    (hf : ∀ n : ℕ, IntervalIntegrable (logWindowSignal F n) MeasureTheory.volume a b)
    (hf2 : ∀ n : ℕ, IntervalIntegrable (fun t => logWindowSignal F n t ^ 2) MeasureTheory.volume a b)
    (hF2 : ∀ n : ℕ, IntervalIntegrable (fun y => F y ^ 2) MeasureTheory.volume 1 (Real.exp n)) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      Real.exp (2 * a) * (B ^ 2 / (b - a)) < (∫ y in 1..Real.exp n, F y ^ 2) / Real.exp n ^ 2 := by
  intro N
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (-a)
  obtain ⟨n, hn, havg⟩ := arbitrarily_late_above phase coeff hcoeff
    (fun n => ∫ t in a..b, logWindowSignal F n t) B E hgap herror (max N N₀)
  have hlate : (N₀ : ℝ) ≤ n := by exact_mod_cast (le_max_right N N₀).trans hn
  have ha : 1 ≤ Real.exp (↑n + a) := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    linarith
  exact ⟨n, (le_max_left N N₀).trans hn,
    normalized_moment_gt_of_window_integral_gt F hab hb ha hB (hf n) (hf2 n) (hF2 n) havg⟩

/-- The negative of the centered prime increment, with the same square as in the task. -/
noncomputable def thetaDeficit (δ y : ℝ) : ℝ :=
  δ * y + Chebyshev.theta y - Chebyshev.theta ((1 + δ) * y)

/-- The corresponding deficit using prime powers. -/
noncomputable def psiDeficit (δ y : ℝ) : ℝ :=
  δ * y + Chebyshev.psi y - Chebyshev.psi ((1 + δ) * y)

/-- Prime powers contribute a uniformly bounded error after normalization by √y. -/
theorem normalized_theta_psi_error : ∃ C : ℝ, 0 ≤ C ∧
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ u t : ℝ,
      |logWindowSignal (thetaDeficit δ) u t - logWindowSignal (psiDeficit δ) u t| ≤ C := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let M := max K 0
  have hM : 0 ≤ M := le_max_right _ _
  have hprime (y : ℝ) : Chebyshev.psi y - Chebyshev.theta y ≤ M * Real.sqrt y :=
    (hK y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  refine ⟨2 * M, by positivity, ?_⟩
  intro δ hδ hδ' u t
  let y := Real.exp (u + t)
  let d := 1 + δ
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hdsqrt : Real.sqrt d ≤ 2 := by
    calc
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by dsimp [d]; linarith)
      _ = _ := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hupper : Chebyshev.psi (d * y) - Chebyshev.theta (d * y) ≤ 2 * M * Real.sqrt y := by
    calc
      _ ≤ M * Real.sqrt (d * y) := hprime _
      _ = M * Real.sqrt d * Real.sqrt y := by rw [Real.sqrt_mul hd, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hdsqrt hM])
        (Real.sqrt_nonneg _)
  have hdiff : |thetaDeficit δ y - psiDeficit δ y| ≤ 2 * M * Real.sqrt y := by
    rw [abs_le]
    have h₁ := sub_nonneg.mpr (Chebyshev.theta_le_psi y)
    have h₂ := sub_nonneg.mpr (Chebyshev.theta_le_psi (d * y))
    have h₃ := hprime y
    have h₄ := mul_nonneg hM (Real.sqrt_nonneg y)
    change -(2 * M * Real.sqrt y) ≤ _ ∧ _ ≤ 2 * M * Real.sqrt y
    unfold thetaDeficit psiDeficit
    have hd' : 1 + δ = d := rfl
    rw [hd']
    constructor <;> linarith
  have hexp : Real.exp (-(u + t) / 2) * Real.sqrt y = 1 := by
    rw [show -(u + t) / 2 = -((u + t) / 2) by ring, Real.exp_neg]
    dsimp [y]
    rw [← Real.exp_half, inv_mul_cancel₀ (Real.exp_ne_zero _)]
  unfold logWindowSignal
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  change Real.exp (-(u + t) / 2) * |thetaDeficit δ y - psiDeficit δ y| ≤ 2 * M
  calc
    _ ≤ Real.exp (-(u + t) / 2) * (2 * M * Real.sqrt y) :=
      mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg _)
    _ = 2 * M * (Real.exp (-(u + t) / 2) * Real.sqrt y) := by ring
    _ = _ := by rw [hexp, mul_one]

theorem thetaDeficit_integrable_along {δ : ℝ} (hδ : 0 ≤ δ) (T : ℝ → ℝ)
    (hm : Monotone T) (hn : ∀ t, 0 ≤ T t) (a b : ℝ) :
    IntervalIntegrable (fun t => thetaDeficit δ (T t)) MeasureTheory.volume a b ∧
    IntervalIntegrable (fun t => thetaDeficit δ (T t) ^ 2) MeasureTheory.volume a b := by
  let p (t : ℝ) := δ * T t + Chebyshev.theta (T t)
  let q (t : ℝ) := Chebyshev.theta ((1 + δ) * T t)
  have hp₀ (t : ℝ) : 0 ≤ p t := add_nonneg (mul_nonneg hδ (hn t)) (Chebyshev.theta_nonneg _)
  have hq₀ (t : ℝ) : 0 ≤ q t := Chebyshev.theta_nonneg _
  have hp : Monotone p := fun _ _ h => add_le_add
    (mul_le_mul_of_nonneg_left (hm h) hδ) (Chebyshev.theta_mono (hm h))
  have hq : Monotone q := fun _ _ h => Chebyshev.theta_mono
    (mul_le_mul_of_nonneg_left (hm h) (by positivity))
  have hs : Monotone (fun t => (p t + q t) ^ 2) := fun s t h =>
    (sq_le_sq₀ (add_nonneg (hp₀ s) (hq₀ s)) (add_nonneg (hp₀ t) (hq₀ t))).mpr
      (add_le_add (hp h) (hq h))
  have hmprod : Monotone (fun t => p t * q t) := fun s t h =>
    mul_le_mul (hp h) (hq h) (hq₀ s) (hp₀ t)
  have heq : (fun t => thetaDeficit δ (T t) ^ 2) =
      (fun t => (p t + q t) ^ 2 - 4 * (p t * q t)) := by
    funext t
    dsimp [thetaDeficit, p, q]
    ring
  exact ⟨hp.intervalIntegrable.sub hq.intervalIntegrable,
    heq ▸ (hs.intervalIntegrable.sub (hmprod.intervalIntegrable.const_mul 4))⟩

/-- An explicit spectral window estimate of sufficient size would violate the exact upper
bound written in task `L-goldbach-cut-c1e72977907f3459186eaed4`. -/
theorem frozen_bound_fails_of_spectral_window {ι : Type*} [Countable ι]
    (phase : ι → Circle) (coeff : ι → ℂ)
    (hcoeff : Summable (fun i => ‖coeff i‖)) {δ a b B E : ℝ}
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / (10 : ℝ) ^ 13) (hab : a < b) (hb : b ≤ 0) (hB : 0 ≤ B)
    (hgap : B + E < (∑' i, coeff i).re)
    (herror : ∀ᶠ n : ℕ in atTop,
      |(∫ t in a..b, logWindowSignal (thetaDeficit δ) n t) -
        (∑' i, coeff i * ((phase i ^ n : Circle) : ℂ)).re| ≤ E)
    (hthreshold : (25571 / 10000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) ≤
      Real.exp (2 * a) * (B ^ 2 / (b - a))) :
    ∃ X d : ℝ, (10 : ℝ) ^ 13 ≤ X ∧ 0 < d ∧ d ≤ 1 / (10 : ℝ) ^ 13 ∧ 1 < d * X ∧
      (25571 / 10000 : ℝ) * d * Real.log ((20001 / 10000 : ℝ) / d) * X ^ 2 <
        ∫ y in 1..X, (Chebyshev.theta ((1 + d) * y) - Chebyshev.theta y - d * y) ^ 2 := by
  have hwindow (n : ℕ) := thetaDeficit_integrable_along hδ.le (fun t => Real.exp (n + t))
    (fun _ _ ht => Real.exp_le_exp.mpr (add_le_add_right ht _)) (fun _ => Real.exp_nonneg _) a b
  have hf (n : ℕ) : IntervalIntegrable (logWindowSignal (thetaDeficit δ) n)
      MeasureTheory.volume a b := (hwindow n).1.continuousOn_mul (by fun_prop)
  have hf2 (n : ℕ) : IntervalIntegrable (fun t => logWindowSignal (thetaDeficit δ) n t ^ 2)
      MeasureTheory.volume a b := by
    simpa only [logWindowSignal, mul_pow] using
      (hwindow n).2.continuousOn_mul
        (g := fun t => Real.exp (-(↑n + t) / 2) ^ 2) (by fun_prop)
  have hF2 (n : ℕ) : IntervalIntegrable (fun y => thetaDeficit δ y ^ 2)
      MeasureTheory.volume 1 (Real.exp n) := by
    have hne : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
    have hclip := thetaDeficit_integrable_along hδ.le (fun y : ℝ => max y 0)
      (fun _ _ hy => max_le_max hy le_rfl) (fun _ => le_max_right _ _) 1 (Real.exp n)
    refine (intervalIntegrable_congr_uIoo ?_).mp hclip.2
    intro y hy
    have hy₁ : 1 < y := (by simpa [Set.uIoo, min_eq_left hne, max_eq_right hne] using hy :
      y ∈ Set.Ioo (1 : ℝ) (Real.exp n)).1
    simp [max_eq_left (show 0 ≤ y by linarith)]
  obtain ⟨N, hN⟩ := exists_nat_ge (max ((10 : ℝ) ^ 13) (δ⁻¹))
  obtain ⟨n, hn, hmom⟩ := arbitrarily_late_normalized_moment_above phase coeff hcoeff
    (thetaDeficit δ) hab hb hB hgap herror hf hf2 hF2 N
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hex : (N : ℝ) < Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
  have hdX : 1 < δ * Real.exp (n : ℝ) := by
    have h := (le_max_right ((10 : ℝ) ^ 13) (δ⁻¹)).trans_lt (hN.trans_lt hex)
    rwa [← one_div, div_lt_iff₀ hδ, mul_comm] at h
  refine ⟨Real.exp n, δ, (le_max_left _ _).trans (hN.trans hex.le), hδ, hδmax, hdX, ?_⟩
  have hsq : ∀ y : ℝ, thetaDeficit δ y ^ 2 =
      (Chebyshev.theta ((1 + δ) * y) - Chebyshev.theta y - δ * y) ^ 2 := by
    intro y
    unfold thetaDeficit
    ring
  have h := (lt_div_iff₀ (sq_pos_of_pos (Real.exp_pos (n : ℝ)))).mp (hthreshold.trans_lt hmom)
  simpa only [hsq] using h

end GoldbachPhaseRecurrence

namespace GoldbachZetaWindow

open GoldbachPhaseRecurrence Complex SchoenfeldRH SchoenfeldRH.Explicit
open Filter
open scoped Topology

abbrev XiZero := {ρ : ℂ // riemannXi ρ = 0}

noncomputable def coefficient (h a b : ℝ) (ρ : XiZero) : ℂ :=
  (analyticOrderNatAt riemannXi ρ : ℂ) * integratedWindowCoefficient h a b (ρ : ℂ).im

/-- The full ξ-zero spectrum with multiplicities gives an absolutely convergent window sum. -/
theorem summable_window (hRH : RiemannHypothesis) (h a b : ℝ) :
    Summable (fun ρ : XiZero => ‖coefficient h a b ρ‖) := by
  apply summable_integratedWindowCoefficient h a b (fun ρ : XiZero => (ρ : ℂ).im)
    (fun ρ => analyticOrderNatAt riemannXi ρ)
  have hpoint (ρ : XiZero) : criticalPoint (ρ : ℂ).im = (ρ : ℂ) := by
    apply Complex.ext
    · exact (riemannXi_zero_re_of_RH hRH ρ.property).symm
    · rfl
  simpa only [hpoint] using summable_zero_inv_norm_sq hRH

/-- The weighted sum over the actual ξ zeros returns arbitrarily close to its initial value. -/
theorem actual_zero_recurrence (hRH : RiemannHypothesis) (h a b : ℝ) :
    ∃ shift : ℕ → ℕ, (∀ n, n ≤ shift n) ∧
      Tendsto (fun n => ∑' ρ : XiZero, coefficient h a b ρ *
        (((Circle.exp (ρ : ℂ).im) ^ shift n : Circle) : ℂ)) atTop
        (𝓝 (∑' ρ : XiZero, coefficient h a b ρ)) := by
  let _ : Countable XiZero := countable_riemannXi_zeros
  exact summable_series_recurrence (fun ρ : XiZero => Circle.exp (ρ : ℂ).im)
    (coefficient h a b) (summable_window hRH h a b)

/-- Below 2, the weighted prime sum vanishes. The exact real-variable formula then expresses
the integrated nontrivial-zero sum in terms of the pole and the trivial zeros alone. -/
theorem integrated_zero_sum_below_two (x : ℝ) (hx₁ : 1 ≤ x) (hx₂ : x < 2) :
    (∑' ρ : XiZero, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ) =
      pairE x 1 1 - (Real.log (2 * Real.pi) : ℂ) * ((1 - x ^ (-1 : ℝ) : ℝ) : ℂ)
        - ∑' k, pairE x 1 (trivZero k) := by
  have hshift (k : ℕ) : trivZero k + (1 : ℝ) ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.add_re, trivZero_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith [k.cast_nonneg (α := ℝ)]
  obtain ⟨_, _, hformula⟩ := explicit_formula_real x hx₁ 1 (.inl zero_lt_one) hshift
  have hfloor : ⌊x⌋₊ < 2 := (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hx₂)
  have hvanish : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) *
      (1 - ((n : ℝ) / x) ^ (1 : ℝ))) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
    have : n = 1 := by omega
    subst n
    rw [ArithmeticFunction.vonMangoldt_apply_one, zero_mul]
  rw [hvanish, Complex.ofReal_zero] at hformula
  linear_combination hformula

/-- The integrated trivial-zero correction at `x = exp t`, as a real term. -/
noncomputable def trivialLogTerm (t : ℝ) (k : ℕ) : ℝ :=
  (Real.exp (-(2 * (k : ℝ) + 1) * t) - 1) / ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1))

theorem correction_exp_eq (t : ℝ) (k : ℕ) :
    ZetaTrivialSeries.correction (Real.exp t) k = (trivialLogTerm t k : ℂ) := by
  let z : ℝ := 2 * (k : ℝ) + 1
  have hpoint : ZetaTrivialSeries.point k = ((-(z + 1) : ℝ) : ℂ) := by
    unfold ZetaTrivialSeries.point
    dsimp [z]
    push_cast
    ring
  have hpoint' : ZetaTrivialSeries.point k + 1 = ((-z : ℝ) : ℂ) := by
    rw [hpoint]
    push_cast
    ring
  have hcpow : (Real.exp t : ℂ) ^ ((-z : ℝ) : ℂ) = (Real.exp (-z * t) : ℂ) := by
    rw [← Complex.ofReal_cpow (Real.exp_nonneg _), Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
      mul_comm t (-z)]
  rw [ZetaTrivialSeries.correction, hpoint', hcpow, hpoint]
  have heq : (-(z + 1)) * (-z) = (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) := by
    dsimp [z]
    ring
  rw [← Complex.ofReal_mul, heq, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div]
  rfl

theorem summable_trivialLogTerm {t : ℝ} (ht : 0 ≤ t) : Summable (trivialLogTerm t) := by
  have hs := (ZetaTrivialSeries.bound (Real.exp t) (Real.one_le_exp ht)).1
  simpa only [correction_exp_eq, Complex.ofReal_re] using (Complex.hasSum_re hs.hasSum).summable

/-- Trivial zeros with index below `n` yield a logarithmic lower bound for the drop in the
integrated correction. The cutoff ensures that each exponential is bounded below by exp(-1). -/
theorem trivial_correction_drop {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ)
    (hcut : 2 * (n : ℝ) * b ≤ 1) :
    Real.exp (-1) * (b - a) / 2 * Real.log ((n : ℝ) + 1) ≤
      (∑' k, trivialLogTerm a k) - (∑' k, trivialLogTerm b k) := by
  let c := Real.exp (-1) * (b - a) / 2
  let d := fun k => trivialLogTerm a k - trivialLogTerm b k
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : Summable d := (summable_trivialLogTerm ha).sub (summable_trivialLogTerm (ha.trans hab))
  have hden (k : ℕ) : 0 < (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) := by positivity
  have hdiff (k : ℕ) : d k =
      (Real.exp (-(2 * (k : ℝ) + 1) * a) - Real.exp (-(2 * (k : ℝ) + 1) * b)) /
        ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) := by
    simp only [d, trivialLogTerm, ← sub_div]
    congr 1
    ring
  have hnonneg (k : ℕ) : 0 ≤ d k := by
    rw [hdiff]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) (hden k).le
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) : c * ((k : ℝ) + 1)⁻¹ ≤ d k := by
    let z : ℝ := 2 * (k : ℝ) + 1
    have hz : 0 < z := by dsimp [z]; positivity
    have hk' : (k : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hzcut : z * b ≤ 1 := by
      exact (mul_le_mul_of_nonneg_right (by dsimp [z]; linarith : z ≤ 2 * (n : ℝ))
        (ha.trans hab)).trans hcut
    have he₁ : Real.exp (-1) ≤ Real.exp (-z * b) := Real.exp_le_exp.mpr (by linarith)
    have he₂ : z * (b - a) ≤ Real.exp (z * (b - a)) - 1 := by
      linarith [Real.add_one_le_exp (z * (b - a))]
    have hfac : Real.exp (-z * a) - Real.exp (-z * b) =
        Real.exp (-z * b) * (Real.exp (z * (b - a)) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    have hbnd := mul_le_mul he₁ he₂ (mul_nonneg hz.le (sub_nonneg.mpr hab)) (Real.exp_nonneg _)
    rw [← hfac] at hbnd
    rw [hdiff, le_div_iff₀ (hden k)]
    calc
      _ = Real.exp (-1) * (z * (b - a)) := by
        dsimp [c, z]
        field_simp
      _ ≤ _ := hbnd
  have hH : (∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹) = (harmonic n : ℝ) := by
    simp [harmonic]
  have hlogs : Real.log ((n : ℝ) + 1) ≤ (harmonic n : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic n
  change c * Real.log ((n : ℝ) + 1) ≤ _
  calc
    _ ≤ c * (harmonic n : ℝ) := mul_le_mul_of_nonneg_left hlogs hc
    _ = ∑ k ∈ Finset.range n, c * ((k : ℝ) + 1)⁻¹ := by rw [← hH, Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range n, d k := Finset.sum_le_sum hterm
    _ ≤ ∑' k, d k := hd.sum_le_tsum _ (fun k _ => hnonneg k)
    _ = _ := (summable_trivialLogTerm ha).tsum_sub (summable_trivialLogTerm (ha.trans hab))

private noncomputable def integratedSpectrumTerm (t : ℝ) (ρ : XiZero) : ℂ :=
  (analyticOrderNatAt riemannXi ρ : ℂ) *
    (((Real.exp t : ℂ) ^ ((ρ : ℂ) + 1) - 1) / ((ρ : ℂ) * ((ρ : ℂ) + 1)))

/-- The nontrivial zero sum with the integrated kernel at logarithmic scale `t`. -/
noncomputable def integratedSpectrum (t : ℝ) : ℂ := ∑' ρ : XiZero, integratedSpectrumTerm t ρ

theorem integratedSpectrum_re_formula {t : ℝ} (ht : 0 ≤ t) :
    (integratedSpectrum t).re = (Real.exp (2 * t) - 1) / 2 -
      Real.log (2 * Real.pi) * (Real.exp t - 1) - (∑' k, trivialLogTerm t k) -
      ∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, (Real.exp t - (k : ℝ)) * (ArithmeticFunction.vonMangoldt k : ℝ) := by
  let x := Real.exp t
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t)
  have hscaled (w : ℂ) : (x : ℂ) * pairE x 1 w =
      ((x : ℂ) ^ (w + 1) - 1) / (w * (w + 1)) := by
    simp only [pairE, Complex.ofReal_one, one_mul, Complex.cpow_neg_one]
    rw [Complex.cpow_add _ _ hx0, Complex.cpow_one, ← mul_div_assoc, mul_sub,
      mul_inv_cancel₀ hx0, mul_comm (x : ℂ) ((x : ℂ) ^ w)]
  have hsum : (x : ℂ) * (∑' ρ : XiZero, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ) =
      integratedSpectrum t := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro ρ
    rw [mul_left_comm, hscaled, integratedSpectrumTerm]
  have hT : (x : ℂ) * (∑' k, pairE x 1 (trivZero k)) = ∑' k, (trivialLogTerm t k : ℂ) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [hscaled]
    exact correction_exp_eq t k
  have hmain : (x : ℂ) * pairE x 1 1 = ((Real.exp (2 * t) - 1) / 2 : ℝ) := by
    rw [hscaled, show (1 + 1 : ℂ) = 2 by norm_num, Complex.cpow_ofNat, show 1 * (2 : ℂ) = 2 by ring]
    have heq : Real.exp (2 * t) = x ^ 2 := by
      dsimp [x]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [heq, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow]
    norm_cast
  have hlog : (x : ℂ) * ((Real.log (2 * Real.pi) : ℂ) * ((1 - x ^ (-1 : ℝ) : ℝ) : ℂ)) =
      (Real.log (2 * Real.pi) * (x - 1) : ℝ) := by
    rw [Real.rpow_neg_one, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv, mul_left_comm,
      mul_sub, mul_one, mul_inv_cancel₀ hx0, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  have hshift (k : ℕ) : trivZero k + (1 : ℝ) ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.add_re, trivZero_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith [k.cast_nonneg (α := ℝ)]
  obtain ⟨_, _, hformula⟩ := explicit_formula_real x (Real.one_le_exp ht) 1 (.inl zero_lt_one) hshift
  have hp : (x : ℂ) * ((∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt k : ℝ) *
      (1 - ((k : ℝ) / x) ^ (1 : ℝ)) : ℝ) : ℂ) =
      ((∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (x - (k : ℝ)) * (ArithmeticFunction.vonMangoldt k : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Finset.mul_sum]
    apply congrArg (fun y : ℝ => (y : ℂ))
    apply Finset.sum_congr rfl
    intro k _
    rw [Real.rpow_one]
    field_simp [show x ≠ 0 from Real.exp_ne_zero t]
  have h := congrArg (fun z : ℂ => (x : ℂ) * z) hformula
  change (x : ℂ) * _ = (x : ℂ) * _ at h
  rw [hp] at h
  simp only [mul_sub, hsum, hT, hmain, hlog] at h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.ofReal_re,
    (Complex.hasSum_ofReal.mpr (summable_trivialLogTerm ht).hasSum).tsum_eq] at hre
  dsimp [x] at hre
  linarith

theorem integratedSpectrum_re_below_two {t : ℝ} (ht : 0 ≤ t) (ht₂ : Real.exp t < 2) :
    (integratedSpectrum t).re = (Real.exp (2 * t) - 1) / 2 -
      Real.log (2 * Real.pi) * (Real.exp t - 1) - ∑' k, trivialLogTerm t k := by
  have hfloor : ⌊Real.exp t⌋₊ < 2 := (Nat.floor_lt (Real.exp_nonneg t)).mpr (by exact_mod_cast ht₂)
  have hzero : (∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, (Real.exp t - (k : ℝ)) *
      (ArithmeticFunction.vonMangoldt k : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    have : k = 1 := by omega
    subst k
    rw [ArithmeticFunction.vonMangoldt_apply_one, mul_zero]
  rw [integratedSpectrum_re_formula ht, hzero, sub_zero]

/-- The actual integrated nontrivial-zero spectrum rises by a logarithmic amount near 1. -/
theorem integratedSpectrum_re_rise {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb₂ : Real.exp b < 2)
    (n : ℕ) (hcut : 2 * (n : ℝ) * b ≤ 1) :
    Real.exp (-1) * (b - a) / 2 * Real.log ((n : ℝ) + 1) -
        2 * Real.log (2 * Real.pi) * (b - a) ≤
      (integratedSpectrum b).re - (integratedSpectrum a).re := by
  have hb := ha.trans hab
  have ha₂ := (Real.exp_le_exp.mpr hab).trans_lt hb₂
  have hs := trivial_correction_drop ha hab n hcut
  have hlog : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hExp : Real.exp b - Real.exp a ≤ 2 * (b - a) := by
    have heq : Real.exp a = Real.exp b * Real.exp (a - b) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = Real.exp b * (1 - Real.exp (a - b)) := by rw [heq]; ring
      _ ≤ Real.exp b * (b - a) := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (a - b)]) (Real.exp_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hb₂.le (sub_nonneg.mpr hab)
  have hpole := Real.exp_le_exp.mpr (show 2 * a ≤ 2 * b by linarith)
  have hlin := mul_le_mul_of_nonneg_left hExp hlog
  rw [integratedSpectrum_re_below_two hb hb₂, integratedSpectrum_re_below_two ha ha₂]
  linarith

private theorem critical_norm_le_add_one {z : ℂ} (hz : z.re = 1 / 2) : ‖z‖ ≤ ‖z + 1‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, hz]
  norm_num

private theorem critical_sq_pos {z : ℂ} (hz : z.re = 1 / 2) : 0 < ‖z‖ ^ 2 := by
  have h : z ≠ 0 := by
    intro e
    rw [e] at hz
    norm_num at hz
  exact sq_pos_of_pos (norm_pos_iff.mpr h)

private theorem abs_scaled_sub_le (A B p q : ℝ) :
    |A * p - B * q| ≤ |A - 1| * |p| + |p - q| + |B - 1| * |q| := by
  have hsplit : A * p - B * q = (A - 1) * p + (p - q) + (1 - B) * q := by ring
  rw [hsplit, ← abs_mul, ← abs_mul, show (B - 1) * q = -((1 - B) * q) by ring, abs_neg]
  exact (abs_add_le ((A - 1) * p + (p - q)) ((1 - B) * q)).trans
    (add_le_add (abs_add_le ((A - 1) * p) (p - q)) le_rfl)

set_option maxHeartbeats 800000 in
/-- The real even-part error of the integrated critical-line kernel is linear in the window
size. The imaginary part of the reciprocal gains one power of the ordinate. -/
theorem critical_kernel_reflection {z : ℂ} (hz : z.re = 1 / 2) {t : ℝ}
    (ht : 0 ≤ t) (ht' : 3 * t / 2 ≤ 1) :
    |((Real.exp (-t) : ℂ) ^ (z + 1) / (z * (z + 1))).re -
      ((Real.exp t : ℂ) ^ (z + 1) / (z * (z + 1))).re| ≤ 10 * t / ‖z‖ ^ 2 := by
  let D := (z * (z + 1))⁻¹
  let f (s : ℝ) := (Complex.exp ((s : ℂ) * Complex.I) * D).re
  let s := z.im * t
  have hpos := critical_sq_pos hz
  have hpos' : 0 < ‖z + 1‖ ^ 2 :=
    hpos.trans_le ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (critical_norm_le_add_one hz))
  have harg (v : ℝ) : (v : ℂ) * (z + 1) =
      ((3 * v / 2 : ℝ) : ℂ) + ((z.im * v : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz] <;> ring
  have hkernel (v : ℝ) : ((Real.exp v : ℂ) ^ (z + 1) / (z * (z + 1))).re =
      Real.exp (3 * v / 2) * f (z.im * v) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero v)),
      ← Complex.ofReal_log (Real.exp_nonneg _), Real.log_exp, harg, Complex.exp_add,
      ← Complex.ofReal_exp, div_eq_mul_inv, mul_assoc]
    change ((Real.exp (3 * v / 2) : ℂ) * (Complex.exp (((z.im * v : ℝ) : ℂ) * I) * D)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hD : ‖D‖ ≤ 1 / ‖z‖ ^ 2 := by
    dsimp [D]
    rw [norm_inv, norm_mul, ← one_div]
    apply div_le_div_of_nonneg_left zero_le_one hpos
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (critical_norm_le_add_one hz) (norm_nonneg _)
  have hf (v : ℝ) : |f v| ≤ 1 / ‖z‖ ^ 2 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, Complex.norm_exp_mul_I, Complex.ofReal_im, neg_zero, Real.exp_zero, one_mul]
    exact hD
  have hDim : |D.im| = 2 * |z.im| / (‖z‖ ^ 2 * ‖z + 1‖ ^ 2) := by
    have him : (z * (z + 1)).im = 2 * z.im := by
      simp [Complex.mul_im, hz]
      ring
    dsimp [D]
    rw [Complex.inv_im, Complex.normSq_mul, ← Complex.sq_norm, ← Complex.sq_norm, him,
      abs_div, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ 2 * ‖z + 1‖ ^ 2)]
  have hphase : |f (-s) - f s| ≤ 4 * t / ‖z‖ ^ 2 := by
    have hformula : f (-s) - f s = 2 * Real.sin s * D.im := by
      simp only [f, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg]
      ring
    have him_le : |z.im| ≤ ‖z + 1‖ := by
      simpa using Complex.abs_im_le_norm (z + 1)
    have hs2 : |z.im| ^ 2 ≤ ‖z + 1‖ ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr him_le
    have hsin : |Real.sin s| ≤ |z.im| * t := by
      simpa only [s, abs_mul, abs_of_nonneg ht] using (Real.abs_sin_le_abs (x := s))
    rw [hformula, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * (|z.im| * t) * |D.im| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin (by norm_num)) (abs_nonneg _)
      _ = (4 * t * |z.im| ^ 2) / (‖z‖ ^ 2 * ‖z + 1‖ ^ 2) := by rw [hDim]; ring
      _ ≤ (4 * t * ‖z + 1‖ ^ 2) / (‖z‖ ^ 2 * ‖z + 1‖ ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 (by positivity)) (by positivity)
      _ = _ := by field_simp [show ‖z + 1‖ ≠ 0 from fun e => hpos'.ne' (by simp [e])]
  have hscl : ∀ v : ℝ, |v| ≤ 3 * t / 2 → |Real.exp v - 1| ≤ 3 * t := by
    intro v hv
    linarith [Real.abs_exp_sub_one_le (hv.trans ht')]
  have hneg := hscl (3 * (-t) / 2) (by rw [mul_neg, neg_div, abs_neg, abs_of_nonneg (by positivity)])
  have hplus := hscl (3 * t / 2) (by rw [abs_of_nonneg (by positivity)])
  rw [hkernel, hkernel, show z.im * (-t) = -s by simp [s]]
  change |Real.exp (3 * (-t) / 2) * f (-s) - Real.exp (3 * t / 2) * f s| ≤ _
  calc
    _ ≤ |Real.exp (3 * (-t) / 2) - 1| * |f (-s)| + |f (-s) - f s| +
        |Real.exp (3 * t / 2) - 1| * |f s| := abs_scaled_sub_le _ _ _ _
    _ ≤ (3 * t) * (1 / ‖z‖ ^ 2) + 4 * t / ‖z‖ ^ 2 + (3 * t) * (1 / ‖z‖ ^ 2) := by
      exact add_le_add (add_le_add (mul_le_mul hneg (hf (-s)) (abs_nonneg _) (by positivity)) hphase)
        (mul_le_mul hplus (hf s) (abs_nonneg _) (by positivity))
    _ = _ := by ring

private theorem summable_integratedSpectrumTerm (hRH : RiemannHypothesis) (t : ℝ) :
    Summable (fun ρ : XiZero => ‖integratedSpectrumTerm t ρ‖) := by
  apply ((summable_zero_inv_norm_sq hRH).mul_left (Real.exp (3 * t / 2) + 1)).of_nonneg_of_le
    (fun ρ => norm_nonneg _)
  intro ρ
  let z : ℂ := ρ
  have hz := riemannXi_zero_re_of_RH hRH ρ.property
  have hpow : ‖(Real.exp t : ℂ) ^ (z + 1)‖ = Real.exp (3 * t / 2) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t)),
      Complex.norm_exp, ← Complex.ofReal_log (Real.exp_nonneg _), Real.log_exp]
    congr 1
    simp [z, Complex.mul_re, hz]
    ring
  have hnum : ‖(Real.exp t : ℂ) ^ (z + 1) - 1‖ ≤ Real.exp (3 * t / 2) + 1 := by
    simpa only [hpow, norm_one] using norm_sub_le ((Real.exp t : ℂ) ^ (z + 1)) (1 : ℂ)
  have hden : ‖z‖ ^ 2 ≤ ‖z‖ * ‖z + 1‖ := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (critical_norm_le_add_one hz) (norm_nonneg _)
  rw [integratedSpectrumTerm, norm_mul, Complex.norm_natCast, norm_div, norm_mul]
  calc
    _ ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * ((Real.exp (3 * t / 2) + 1) / ‖z‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (critical_sq_pos hz) hden)
    _ = _ := by dsimp [z]; ring

/-- Reflecting the full integrated spectrum across `t = 0` changes its real part by at most
`t / 2` on a small positive interval. -/
theorem integratedSpectrum_reflection (hRH : RiemannHypothesis) {t : ℝ}
    (ht : 0 ≤ t) (ht' : 3 * t / 2 ≤ 1) :
    |(integratedSpectrum (-t)).re - (integratedSpectrum t).re| ≤ t / 2 := by
  let d := fun ρ : XiZero => (integratedSpectrumTerm (-t) ρ).re - (integratedSpectrumTerm t ρ).re
  have hreal (u : ℝ) := Complex.hasSum_re (summable_integratedSpectrumTerm hRH u).of_norm.hasSum
  have hsum := ((hreal (-t)).sub (hreal t)).tsum_eq
  have hbnd (ρ : XiZero) : |d ρ| ≤ 10 * t * ((analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
    let z : ℂ := ρ
    have hz := riemannXi_zero_re_of_RH hRH ρ.property
    have h := critical_kernel_reflection hz ht ht'
    let m : ℝ := analyticOrderNatAt riemannXi ρ
    have hm : 0 ≤ m := Nat.cast_nonneg _
    simp only [d, integratedSpectrumTerm, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    rw [← mul_sub, abs_mul, abs_of_nonneg hm]
    have hcancel : (((Real.exp (-t) : ℂ) ^ (z + 1) - 1) / (z * (z + 1))).re -
        (((Real.exp t : ℂ) ^ (z + 1) - 1) / (z * (z + 1))).re =
        ((Real.exp (-t) : ℂ) ^ (z + 1) / (z * (z + 1))).re -
          ((Real.exp t : ℂ) ^ (z + 1) / (z * (z + 1))).re := by
      rw [sub_div, sub_div, Complex.sub_re, Complex.sub_re]
      ring
    rw [hcancel]
    calc
      _ ≤ m * (10 * t / ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left h hm
      _ = _ := by dsimp [m, z]; ring
  have hmajor := (summable_zero_inv_norm_sq hRH).mul_left (10 * t)
  have hsabs : Summable (fun ρ => |d ρ|) :=
    hmajor.of_nonneg_of_le (fun ρ => abs_nonneg _) hbnd
  have hsnorm : Summable (fun ρ => ‖d ρ‖) := by simpa only [Real.norm_eq_abs] using hsabs
  change |(∑' ρ : XiZero, integratedSpectrumTerm (-t) ρ).re -
      (∑' ρ : XiZero, integratedSpectrumTerm t ρ).re| ≤ _
  change (∑' ρ, d ρ) = _ at hsum
  rw [← hsum]
  calc
    _ ≤ ∑' ρ, |d ρ| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsnorm
    _ ≤ 10 * t * (∑' ρ : XiZero, (analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
      rw [← tsum_mul_left]
      exact hsabs.tsum_le_tsum hbnd hmajor
    _ ≤ 10 * t * (1 / 20) := mul_le_mul_of_nonneg_left (tsum_zero_inv_norm_sq_le hRH) (by positivity)
    _ = _ := by ring

/-- The weighted short-window sum is a mixed difference of the integrated spectrum. -/
theorem coefficient_sum_eq_spectrum (hRH : RiemannHypothesis) (h a b : ℝ) :
    (∑' ρ : XiZero, coefficient h a b ρ) =
      (Real.exp (-h) : ℂ) * (integratedSpectrum (b + h) - integratedSpectrum (a + h)) -
        (integratedSpectrum b - integratedSpectrum a) := by
  have hs (t : ℝ) := (summable_integratedSpectrumTerm hRH t).of_norm.hasSum
  have hmixed := (((hs (b + h)).sub (hs (a + h))).mul_left (Real.exp (-h) : ℂ)).sub
    ((hs b).sub (hs a))
  apply HasSum.tsum_eq
  refine hmixed.congr_fun ?_
  intro ρ
  let z : ℂ := ρ
  have hz := riemannXi_zero_re_of_RH hRH ρ.property
  have hpoint : criticalPoint z.im = z := Complex.ext hz.symm rfl
  let E (t : ℝ) := Complex.exp ((t : ℂ) * (z + 1))
  have hcpow (t : ℝ) : (Real.exp t : ℂ) ^ (z + 1) = E t := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t)),
      ← Complex.ofReal_log (Real.exp_nonneg _), Real.log_exp]
  have hshift (t : ℝ) : E (t + h) = E h * E t := by
    dsimp [E]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcrit : Complex.exp ((h : ℂ) * z) = (Real.exp (-h) : ℂ) * E h := by
    dsimp [E]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  change coefficient h a b ρ =
    (Real.exp (-h) : ℂ) * (integratedSpectrumTerm (b + h) ρ - integratedSpectrumTerm (a + h) ρ) -
      (integratedSpectrumTerm b ρ - integratedSpectrumTerm a ρ)
  unfold coefficient integratedWindowCoefficient integratedSpectrumTerm
  change (analyticOrderNatAt riemannXi ρ : ℂ) *
      ((Complex.exp ((h : ℂ) * criticalPoint z.im) - 1) *
        (Complex.exp ((b : ℂ) * (criticalPoint z.im + 1)) -
          Complex.exp ((a : ℂ) * (criticalPoint z.im + 1))) / (criticalPoint z.im * (criticalPoint z.im + 1))) = _
  rw [hpoint, hcrit]
  change (analyticOrderNatAt riemannXi ρ : ℂ) *
      (((Real.exp (-h) : ℂ) * E h - 1) * (E b - E a) / (z * (z + 1))) = _
  rw [hcpow (b + h), hcpow (a + h), hcpow b, hcpow a, hshift b, hshift a]
  ring

/-- A window that straddles the origin after the increment inherits the logarithmic rise
from both sides, with an error linear in its scale. -/
theorem origin_coefficient_lower (hRH : RiemannHypothesis) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb₂ : Real.exp b < 2) (hbsmall : 3 * b / 2 ≤ 1)
    (n : ℕ) (hcut : 2 * (n : ℝ) * b ≤ 1) :
    (1 + Real.exp (-(a + b))) *
      (Real.exp (-1) * (b - a) / 2 * Real.log ((n : ℝ) + 1) -
        2 * Real.log (2 * Real.pi) * (b - a)) - (a + b) / 2 ≤
      (∑' ρ : XiZero, coefficient (a + b) (-b) (-a) ρ).re := by
  have hb := ha.trans hab
  have hra := abs_le.mp (integratedSpectrum_reflection hRH ha (by linarith : 3 * a / 2 ≤ 1))
  have hrb := abs_le.mp (integratedSpectrum_reflection hRH hb hbsmall)
  have hgrowth := integratedSpectrum_re_rise ha hab hb₂ n hcut
  have hscaled := mul_le_mul_of_nonneg_left hgrowth (Real.exp_nonneg (-(a + b)))
  rw [coefficient_sum_eq_spectrum hRH, show -a + (a + b) = b by ring, show -b + (a + b) = a by ring]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith [hra.2, hrb.1]

/-- Exponential weighting matches the first primitive of the Chebyshev increment. -/
theorem weighted_logWindow_integral_eq (F : ℝ → ℝ) (u a b : ℝ) :
    (∫ t in a..b, Real.exp (3 * t / 2) * logWindowSignal F u t) =
      Real.exp (-(3 * u / 2)) * (∫ y in Real.exp (u + a)..Real.exp (u + b), F y) := by
  calc
    _ = ∫ t in a..b, Real.exp (-(3 * u / 2)) * (F (Real.exp (u + t)) * Real.exp (u + t)) := by
      apply intervalIntegral.integral_congr
      intro t _
      change Real.exp (3 * t / 2) * (Real.exp (-(u + t) / 2) * F (Real.exp (u + t))) =
        Real.exp (-(3 * u / 2)) * (F (Real.exp (u + t)) * Real.exp (u + t))
      have heq : 3 * t / 2 + -(u + t) / 2 = -(3 * u / 2) + (u + t) := by ring
      rw [← mul_assoc, ← Real.exp_add, heq, Real.exp_add]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        (f := fun t => Real.exp (u + t)) (f' := fun t => Real.exp (u + t))
        (g := F) (by fun_prop)
        (fun t _ => by simpa using ((hasDerivAt_id t).const_add u).exp)
        (fun t _ => (Real.exp_pos (u + t)).le)

/-- Cauchy–Schwarz transfers a weighted prime-window lower bound to the original moment. -/
theorem weighted_logWindow_sq_le_moment (F : ℝ → ℝ) {u a b : ℝ}
    (hab : a < b) (hb : b ≤ 0) (ha : 1 ≤ Real.exp (u + a))
    (hf : IntervalIntegrable F MeasureTheory.volume (Real.exp (u + a)) (Real.exp (u + b)))
    (hf2 : IntervalIntegrable (fun y => F y ^ 2) MeasureTheory.volume 1 (Real.exp u)) :
    (∫ t in a..b, Real.exp (3 * t / 2) * logWindowSignal F u t) ^ 2 ≤
      (b - a) * ((∫ y in 1..Real.exp u, F y ^ 2) / Real.exp u ^ 2) := by
  let L := Real.exp (u + a)
  let U := Real.exp (u + b)
  let X := Real.exp u
  let J := ∫ y in 1..X, F y ^ 2
  have hLU : L < U := Real.exp_lt_exp.mpr (by linarith)
  have hUX : U ≤ X := Real.exp_le_exp.mpr (by linarith)
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg_of_forall (ha.trans (hLU.le.trans hUX))
    (fun y => sq_nonneg (F y))
  have hsubset : Set.uIcc L U ⊆ Set.uIcc 1 X := by
    rw [Set.uIcc_of_le hLU.le, Set.uIcc_of_le (ha.trans (hLU.le.trans hUX))]
    exact Set.Icc_subset_Icc ha hUX
  have hlocal : (∫ y in L..U, F y ^ 2) ≤ J := intervalIntegral.integral_mono_interval ha hLU.le hUX
    (Eventually.of_forall fun y => sq_nonneg (F y)) hf2
  have hwidth : U - L ≤ X * (b - a) := by
    have heq : Real.exp a = Real.exp b * Real.exp (a - b) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hdelta : Real.exp b - Real.exp a ≤ b - a := by
      calc
        _ = Real.exp b * (1 - Real.exp (a - b)) := by rw [heq]; ring
        _ ≤ Real.exp b * (b - a) := mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (a - b)]) (Real.exp_nonneg _)
        _ ≤ _ := by
          simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hb) (sub_nonneg.mpr hab.le)
    dsimp [L, U, X]
    rw [Real.exp_add, Real.exp_add, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hdelta (Real.exp_nonneg _)
  have hsq := (interval_integral_sq_le hLU hf (hf2.mono_set hsubset)).trans
      ((mul_le_mul_of_nonneg_left hlocal (sub_nonneg.mpr hLU.le)).trans (mul_le_mul_of_nonneg_right hwidth hJ))
  have hscale : Real.exp (-(3 * u / 2)) ^ 2 * X = (X ^ 2)⁻¹ := by
    dsimp [X]
    rw [pow_two (Real.exp (-(3 * u / 2))), ← Real.exp_add, ← Real.exp_add,
      pow_two (Real.exp u), ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  rw [weighted_logWindow_integral_eq, mul_pow]
  change Real.exp (-(3 * u / 2)) ^ 2 * (∫ y in L..U, F y) ^ 2 ≤ (b - a) * (J / X ^ 2)
  calc
    _ ≤ Real.exp (-(3 * u / 2)) ^ 2 * (X * (b - a) * J) :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    _ = (b - a) * (J / X ^ 2) := by rw [div_eq_mul_inv J (X ^ 2), ← hscale]; ring

/-- The arithmetic polynomial in the integrated explicit formula is precisely the primitive
of the Chebyshev ψ step function. -/
theorem psi_primitive_eq (x : ℝ) (hx : 0 ≤ x) :
    (∫ y in 0..x, Chebyshev.psi y) =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (x - (k : ℝ)) * (ArithmeticFunction.vonMangoldt k : ℝ) := by
  let f (k : ℕ) := (Set.Ici (k : ℝ)).indicator
    (fun _ => (ArithmeticFunction.vonMangoldt k : ℝ))
  have hpsi (y : ℝ) (hy : y ∈ Set.uIcc 0 x) :
      Chebyshev.psi y = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, f k y := by
    rw [Set.uIcc_of_le hx] at hy
    rw [Chebyshev.psi_eq_sum_Icc, Finset.sum_Icc_zero_eq_sum_Icc_one
      (show (ArithmeticFunction.vonMangoldt 0 : ℝ) = 0 by simp)]
    simp only [f, Set.indicator_apply, Set.mem_Ici, ← Nat.le_floor_iff hy.1, ← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans (Nat.floor_mono hy.2)⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩
  have hint (k : ℕ) : IntervalIntegrable (f k) MeasureTheory.volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    have hc : MeasureTheory.IntegrableOn (fun _ : ℝ => (ArithmeticFunction.vonMangoldt k : ℝ))
        (Set.Ioc 0 x) MeasureTheory.volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp intervalIntegrable_const
    exact hc.integrable.indicator measurableSet_Ici
  calc
    _ = ∫ y in 0..x, ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, f k y := intervalIntegral.integral_congr hpsi
    _ = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ∫ y in 0..x, f k y :=
      intervalIntegral.integral_finsetSum (fun k _ => hint k)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
      have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hkx : (k : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hk₂
      have hset : Set.Ici (k : ℝ) ∩ Set.Ioc 0 x = Set.Icc (k : ℝ) x := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hkpos.trans_le h.1, h.2⟩⟩
      rw [intervalIntegral.integral_of_le hx]
      dsimp only [f]
      rw [MeasureTheory.integral_indicator measurableSet_Ici,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ici, hset, MeasureTheory.setIntegral_const,
        Real.volume_real_Icc_of_le hkx, smul_eq_mul]

theorem integratedSpectrum_re_psi_primitive {t : ℝ} (ht : 0 ≤ t) :
    (integratedSpectrum t).re = (Real.exp (2 * t) - 1) / 2 -
      Real.log (2 * Real.pi) * (Real.exp t - 1) - (∑' k, trivialLogTerm t k) -
      ∫ y in 0..Real.exp t, Chebyshev.psi y := by
  rw [psi_primitive_eq _ (Real.exp_nonneg t), integratedSpectrum_re_formula ht]

private theorem trivialLog_tsum_abs_le_one {t : ℝ} (ht : 0 ≤ t) :
    |∑' k, trivialLogTerm t k| ≤ 1 := by
  have hs := (Complex.hasSum_ofReal.mpr (summable_trivialLogTerm ht).hasSum).tsum_eq
  have hb := (ZetaTrivialSeries.bound (Real.exp t) (Real.one_le_exp ht)).2
  simpa only [correction_exp_eq, hs, Complex.norm_real, Real.norm_eq_abs] using hb

/-- On the positive axis, the mixed spectrum differs from the integral of the centered
ψ increment by at most four. The pole and the logarithmic correction cancel algebraically. -/
theorem spectrum_psi_interval_error (hRH : RiemannHypothesis) {h a b : ℝ}
    (hh : 0 ≤ h) (ha : 0 ≤ a) (hab : a ≤ b) :
    |(∑' ρ : XiZero, coefficient h a b ρ).re -
      (∫ y in Real.exp a..Real.exp b, psiDeficit (Real.exp h - 1) y)| ≤ 4 := by
  let P (t : ℝ) := ∫ y in 0..Real.exp t, Chebyshev.psi y
  let T (t : ℝ) := ∑' k, trivialLogTerm t k
  let c := Real.exp h
  have hc : 0 < c := Real.exp_pos h
  have hb := ha.trans hab
  have hadd (u : ℝ) : Real.exp (u + h) = c * Real.exp u := by
    simp [c, Real.exp_add, mul_comm]
  have hsq (u : ℝ) : Real.exp (2 * u) = Real.exp u ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hM (u : ℝ) : Real.exp (2 * (u + h)) = c ^ 2 * Real.exp (2 * u) := by
    rw [hsq, hsq, hadd, mul_pow]
  have hPsi (u v : ℝ) : (∫ y in Real.exp u..Real.exp v, Chebyshev.psi y) = P v - P u :=
    (intervalIntegral.integral_interval_sub_left (a := 0) (b := Real.exp v) (c := Real.exp u)
      Chebyshev.psi_mono.intervalIntegrable
      Chebyshev.psi_mono.intervalIntegrable).symm
  have hPsiC : (∫ y in Real.exp a..Real.exp b, Chebyshev.psi (c * y)) =
      c⁻¹ * (P (b + h) - P (a + h)) := by
    rw [intervalIntegral.integral_comp_mul_left Chebyshev.psi hc.ne', ← hadd a, ← hadd b, hPsi, smul_eq_mul]
  have hlin : IntervalIntegrable (fun y : ℝ => (c - 1) * y) MeasureTheory.volume (Real.exp a) (Real.exp b) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hpsi : IntervalIntegrable Chebyshev.psi MeasureTheory.volume (Real.exp a) (Real.exp b) :=
    Chebyshev.psi_mono.intervalIntegrable
  have hpsiC : IntervalIntegrable (fun y => Chebyshev.psi (c * y)) MeasureTheory.volume (Real.exp a) (Real.exp b) :=
    (Chebyshev.psi_mono.comp (fun _ _ hxy => mul_le_mul_of_nonneg_left hxy hc.le)).intervalIntegrable
  have hcenter : (∫ y in Real.exp a..Real.exp b, psiDeficit (c - 1) y) =
      (c - 1) * ((Real.exp (2 * b) - Real.exp (2 * a)) / 2) +
        (P b - P a) - c⁻¹ * (P (b + h) - P (a + h)) := by
    unfold psiDeficit
    rw [show 1 + (c - 1) = c by ring, intervalIntegral.integral_sub (hlin.add hpsi) hpsiC,
      intervalIntegral.integral_add hlin hpsi, intervalIntegral.integral_const_mul,
      integral_id, ← hsq a, ← hsq b, hPsi, hPsiC]
  have hP (u : ℝ) (hu : 0 ≤ u) : (integratedSpectrum u).re =
      (Real.exp (2 * u) - 1) / 2 - Real.log (2 * Real.pi) * (Real.exp u - 1) - T u - P u :=
    integratedSpectrum_re_psi_primitive hu
  have hmix : (∑' ρ : XiZero, coefficient h a b ρ).re -
      (∫ y in Real.exp a..Real.exp b, psiDeficit (c - 1) y) =
      T b - T a - c⁻¹ * (T (b + h) - T (a + h)) := by
    rw [coefficient_sum_eq_spectrum hRH, hcenter]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hP b hb, hP a ha, hP (b + h) (by positivity), hP (a + h) (by positivity),
      hM a, hM b, hadd a, hadd b, show Real.exp (-h) = c⁻¹ from Real.exp_neg h]
    field_simp [hc.ne'] <;> ring
  change |(∑' ρ : XiZero, coefficient h a b ρ).re -
      (∫ y in Real.exp a..Real.exp b, psiDeficit (c - 1) y)| ≤ 4
  rw [hmix]
  have hT (u : ℝ) (hu : 0 ≤ u) : |T u| ≤ 1 := trivialLog_tsum_abs_le_one hu
  have hd₁ : |T b - T a| ≤ 2 := (abs_sub_le (T b) (0 : ℝ) (T a)).trans (by
    rw [sub_zero, zero_sub, abs_neg]; linarith [hT b hb, hT a ha])
  have hd₂ : |T (b + h) - T (a + h)| ≤ 2 :=
    (abs_sub_le (T (b + h)) (0 : ℝ) (T (a + h))).trans (by
      rw [sub_zero, zero_sub, abs_neg]
      linarith [hT (b + h) (by positivity), hT (a + h) (by positivity)])
  have hcInv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hcInv' : c⁻¹ ≤ 1 := (inv_le_one₀ hc).mpr (Real.one_le_exp hh)
  have hmul : |c⁻¹ * (T (b + h) - T (a + h))| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hcInv]
    simpa using mul_le_mul hcInv' hd₂ (abs_nonneg _) zero_le_one
  have htriangle := abs_sub_le (T b - T a) (0 : ℝ) (c⁻¹ * (T (b + h) - T (a + h)))
  rw [sub_zero, zero_sub, abs_neg] at htriangle
  linarith

private theorem coefficient_shift (h a b : ℝ) (n : ℕ) (ρ : XiZero) :
    (Real.exp (-(3 * (n : ℝ) / 2)) : ℂ) * coefficient h ((n : ℝ) + a) ((n : ℝ) + b) ρ =
      coefficient h a b ρ * (((Circle.exp (ρ : ℂ).im ^ n : Circle) : ℂ)) := by
  let z := criticalPoint (ρ : ℂ).im
  let E := Complex.exp (((n : ℝ) : ℂ) * (z + 1))
  have hshift (t : ℝ) : Complex.exp ((((n : ℝ) + t : ℝ) : ℂ) * (z + 1)) =
      E * Complex.exp ((t : ℂ) * (z + 1)) := by
    unfold E
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hscale : (Real.exp (-(3 * (n : ℝ) / 2)) : ℂ) * E =
      (((Circle.exp (ρ : ℂ).im ^ n : Circle) : ℂ)) := by
    unfold E
    rw [← Circle.exp_natCast_mul, Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [z, criticalPoint, Complex.mul_re, Complex.mul_im] <;> ring
  calc
    _ = ((Real.exp (-(3 * (n : ℝ) / 2)) : ℂ) * E) * coefficient h a b ρ := by
      unfold coefficient integratedWindowCoefficient
      dsimp only
      rw [hshift a, hshift b]
      ring
    _ = _ := by rw [hscale, mul_comm]

/-- At a late shift the genuine weighted ψ window matches the recurring series, with
an explicit error tending to zero. -/
theorem spectral_psi_window_error (hRH : RiemannHypothesis) {h a b : ℝ} (n : ℕ)
    (hh : 0 ≤ h) (ha : 0 ≤ (n : ℝ) + a) (hab : a ≤ b) :
    |(∑' ρ : XiZero, coefficient h a b ρ * (((Circle.exp (ρ : ℂ).im ^ n : Circle) : ℂ))).re -
      (∫ t in a..b, Real.exp (3 * t / 2) * logWindowSignal (psiDeficit (Real.exp h - 1)) n t)| ≤
      Real.exp (-(3 * (n : ℝ) / 2)) * 4 := by
  have hs : (∑' ρ : XiZero, coefficient h a b ρ * (((Circle.exp (ρ : ℂ).im ^ n : Circle) : ℂ))) =
      (Real.exp (-(3 * (n : ℝ) / 2)) : ℂ) * (∑' ρ : XiZero, coefficient h ((n : ℝ) + a) ((n : ℝ) + b) ρ) := by
    rw [← tsum_mul_left]
    exact tsum_congr (fun ρ => (coefficient_shift h a b n ρ).symm)
  rw [hs, weighted_logWindow_integral_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← mul_sub, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (spectrum_psi_interval_error hRH hh ha (add_le_add_right hab (n : ℝ))) (Real.exp_nonneg _)

private theorem weighted_deficit_intervalIntegrable (V : ℝ → ℝ) (hm : Monotone V)
    {δ : ℝ} (hδ : 0 ≤ δ) (u a b : ℝ) : IntervalIntegrable (fun t =>
      Real.exp (3 * t / 2) * logWindowSignal (fun y => δ * y + V y - V ((1 + δ) * y)) u t)
      MeasureTheory.volume a b := by
  have h₁ : IntervalIntegrable (fun t => δ * Real.exp (u + t)) MeasureTheory.volume a b :=
    (show Continuous (fun t => δ * Real.exp (u + t)) by fun_prop).intervalIntegrable _ _
  have hmexp : Monotone (fun t => Real.exp (u + t)) := fun _ _ ht =>
    Real.exp_le_exp.mpr (add_le_add_right ht _)
  have h₂ : IntervalIntegrable (fun t => V (Real.exp (u + t))) MeasureTheory.volume a b :=
    (hm.comp hmexp).intervalIntegrable
  have h₃ : IntervalIntegrable (fun t => V ((1 + δ) * Real.exp (u + t))) MeasureTheory.volume a b :=
    (hm.comp (fun _ _ ht => mul_le_mul_of_nonneg_left (hmexp ht) (by positivity))).intervalIntegrable
  exact (((h₁.add h₂).sub h₃).continuousOn_mul (by fun_prop)).continuousOn_mul (by fun_prop)

/-- The square-root estimate for prime powers costs only a constant times the logarithmic
window length when transferring from ψ to θ. -/
theorem weighted_theta_psi_window_error : ∃ C : ℝ, 0 ≤ C ∧
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ u a b : ℝ, a ≤ b → b ≤ 0 →
      |(∫ t in a..b, Real.exp (3 * t / 2) * logWindowSignal (thetaDeficit δ) u t) -
        (∫ t in a..b, Real.exp (3 * t / 2) * logWindowSignal (psiDeficit δ) u t)| ≤ C * (b - a) := by
  obtain ⟨C, hC, hpoint⟩ := normalized_theta_psi_error
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδ₁ u a b hab hb
  have hθ := weighted_deficit_intervalIntegrable Chebyshev.theta Chebyshev.theta_mono hδ u a b
  have hψ := weighted_deficit_intervalIntegrable Chebyshev.psi Chebyshev.psi_mono hδ u a b
  change IntervalIntegrable (fun t => Real.exp (3 * t / 2) * logWindowSignal (thetaDeficit δ) u t)
    MeasureTheory.volume a b at hθ
  change IntervalIntegrable (fun t => Real.exp (3 * t / 2) * logWindowSignal (psiDeficit δ) u t)
    MeasureTheory.volume a b at hψ
  rw [← intervalIntegral.integral_sub hθ hψ, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ Set.uIoc a b,
      ‖Real.exp (3 * t / 2) * logWindowSignal (thetaDeficit δ) u t -
        Real.exp (3 * t / 2) * logWindowSignal (psiDeficit δ) u t‖ ≤ C := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    simpa only [one_mul] using mul_le_mul (Real.exp_le_one_iff.mpr (by linarith [ht.2, hb]))
      (hpoint δ hδ hδ₁ u t) (abs_nonneg _) zero_le_one
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

set_option maxHeartbeats 500000 in
/-- A sufficiently narrow symmetric window has a squared logarithmic margin over the frozen
single-logarithm threshold. -/
private theorem exists_frozen_window_parameters (hRH : RiemannHypothesis) (C : ℝ) (hC : 0 ≤ C) :
    ∃ h l r B : ℝ, 0 < h ∧ l < r ∧ r ≤ 0 ∧ 0 < B ∧
      0 < Real.exp h - 1 ∧ Real.exp h - 1 ≤ 1 / (10 : ℝ) ^ 13 ∧
      B + C * (r - l) + h < (∑' ρ : XiZero, coefficient h l r ρ).re ∧
      (25571 / 10000 : ℝ) * (Real.exp h - 1) *
        Real.log ((20001 / 10000 : ℝ) / (Real.exp h - 1)) * (r - l) ≤ B ^ 2 := by
  let K := Real.log (2 * Real.pi)
  have hK : 0 ≤ K := Real.log_nonneg (by linarith [Real.pi_gt_three])
  let M := 10000 + 48 * (K + C + 1)
  obtain ⟨N, hN⟩ := exists_nat_ge (max ((10 : ℝ) ^ 13) (Real.exp M))
  have hNbig : (10 : ℝ) ^ 13 ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hNpos : 0 < (N : ℝ) := (by norm_num : 0 < (10 : ℝ) ^ 13).trans_le hNbig
  let L := Real.log ((N : ℝ) + 1)
  have hL : M < L := (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (((le_max_right _ _).trans hN).trans_lt (lt_add_one _))
  have hLwide : 10000 ≤ L := by dsimp [M] at hL; linarith
  have hLpos : 0 < L := by linarith
  let h : ℝ := 1 / (4 * (N : ℝ))
  have hh : 0 < h := by dsimp [h]; positivity
  have hNh : (N : ℝ) * h = 1 / 4 := by
    dsimp [h]
    field_simp [hNpos.ne']
  have hhsmall : h ≤ 1 / (2 * (10 : ℝ) ^ 13) := by
    dsimp [h]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * (10 : ℝ) ^ 13)
    linarith
  have hhquarter : h ≤ 1 / 4 := hhsmall.trans (by norm_num)
  let δ := Real.exp h - 1
  have hδlower : h ≤ δ := by dsimp [δ]; linarith [Real.add_one_le_exp h]
  have hδ : 0 < δ := hh.trans_le hδlower
  have hδupper : δ ≤ 2 * h := by
    have hd := Real.abs_exp_sub_one_le (show |h| ≤ 1 from by rw [abs_of_nonneg hh.le]; linarith)
    rw [abs_of_nonneg hh.le] at hd
    exact (le_abs_self δ).trans hd
  have hδmax : δ ≤ 1 / (10 : ℝ) ^ 13 := hδupper.trans (by linarith [hhsmall])
  let a := h / 4
  let b := 3 * h / 4
  let B := h * L / 24
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a, b]; linarith
  have hb : 0 ≤ b := ha.trans hab.le
  have hbsmall : 3 * b / 2 ≤ 1 := by dsimp [b]; linarith
  have hb₂ : Real.exp b < 2 := by
    have hd := Real.abs_exp_sub_one_le (show |b| ≤ 1 from by rw [abs_of_nonneg hb]; dsimp [b]; linarith)
    rw [abs_of_nonneg hb] at hd
    have hupper := (le_abs_self (Real.exp b - 1)).trans hd
    have hwidth : b ≤ 3 / 16 := by dsimp [b]; linarith
    linarith
  have hcut : 2 * (N : ℝ) * b ≤ 1 := by
    calc
      _ = 3 / 2 * ((N : ℝ) * h) := by dsimp [b]; ring
      _ ≤ _ := by rw [hNh]; norm_num
  have hlen : b - a = h / 2 := by dsimp [b, a]; ring
  have hlen' : -a - -b = h / 2 := by linarith
  have hsum : a + b = h := by dsimp [b, a]; ring
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨h, -b, -a, B, hh, by linarith, by linarith, hB, hδ, hδmax, ?_, ?_⟩
  · have horigin := origin_coefficient_lower hRH ha hab.le hb₂ hbsmall N hcut
    rw [hsum] at horigin
    change (1 + Real.exp (-h)) * (Real.exp (-1) * (b - a) / 2 * L - 2 * K * (b - a)) - h / 2 ≤ _ at horigin
    have he : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) Real.exp_one_lt_three.le
    have hbase : h * (L / 12 - K) ≤ Real.exp (-1) * (b - a) / 2 * L - 2 * K * (b - a) := by
      rw [hlen]
      have hhL := mul_le_mul_of_nonneg_right he (show 0 ≤ h * L / 4 by positivity)
      linarith only [hhL]
    have hbudget : K + C / 2 + 3 / 2 < L / 24 := by dsimp [M] at hL; linarith
    have hbase₀ : 0 ≤ Real.exp (-1) * (b - a) / 2 * L - 2 * K * (b - a) :=
      (mul_nonneg hh.le (by linarith : 0 ≤ L / 12 - K)).trans hbase
    have hextra : 0 ≤ Real.exp (-h) *
        (Real.exp (-1) * (b - a) / 2 * L - 2 * K * (b - a)) := mul_nonneg (Real.exp_nonneg _) hbase₀
    calc
      _ = h * (L / 24 + C / 2 + 1) := by rw [hlen']; dsimp [B]; ring
      _ < h * (L / 12 - K - 1 / 2) := mul_lt_mul_of_pos_left (by linarith) hh
      _ ≤ _ := by linarith only [hbase, hextra, horigin]
  · let R := (20001 / 10000 : ℝ) / δ
    have hRpos : 0 < R := by dsimp [R]; positivity
    have hR₁ : 1 ≤ R := by
      dsimp [R]
      apply (le_div_iff₀ hδ).mpr
      norm_num at hδmax ⊢
      linarith
    have hRupper : R ≤ 9 * ((N : ℝ) + 1) := by
      dsimp [R]
      apply (div_le_iff₀ hδ).mpr
      calc
        (20001 / 10000 : ℝ) ≤ 9 * ((N : ℝ) + 1) * h := by
          rw [show 9 * ((N : ℝ) + 1) * h = 9 * ((N : ℝ) * h) + 9 * h by ring, hNh]
          linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hδlower (by positivity)
    have hlog := Real.log_le_log hRpos hRupper
    rw [Real.log_mul (by norm_num) (by positivity : (N : ℝ) + 1 ≠ 0)] at hlog
    have hlogUpper : Real.log R ≤ 2 * L := by
      change Real.log R ≤ Real.log 9 + L at hlog
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)]
    have hlogNonneg : 0 ≤ Real.log R := Real.log_nonneg hR₁
    change (25571 / 10000 : ℝ) * δ * Real.log R * (-a - -b) ≤ B ^ 2
    rw [hlen']
    calc
      _ ≤ 3 * (2 * h) * (2 * L) * (h / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (mul_le_mul (by norm_num) hδupper hδ.le (by norm_num)) hlogUpper
          hlogNonneg (by positivity)
      _ = 6 * (h ^ 2 * L) := by ring
      _ ≤ B ^ 2 := by
        have hhL := mul_le_mul_of_nonneg_right (show (6 : ℝ) ≤ L / 576 by linarith)
          (show 0 ≤ h ^ 2 * L by positivity)
        dsimp [B]
        linarith only [hhL]

set_option maxHeartbeats 650000 in
/-- A counterexample satisfying the exact quantifiers and numerical constants of the frozen
task under the Riemann hypothesis. -/
theorem exists_frozen_counterexample (hRH : RiemannHypothesis) :
    ∃ X δ : ℝ, (10 : ℝ) ^ 13 ≤ X ∧ 0 < δ ∧ δ ≤ 1 / (10 : ℝ) ^ 13 ∧ 1 < δ * X ∧
      (25571 / 10000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * X ^ 2 <
        ∫ y in 1..X, (Chebyshev.theta ((1 + δ) * y) - Chebyshev.theta y - δ * y) ^ 2 := by
  obtain ⟨C, hC, htheta⟩ := weighted_theta_psi_window_error
  obtain ⟨h, l, r, B, hh, hlr, hr, hB, hδ, hδmax, hgap, hthreshold⟩ :=
    exists_frozen_window_parameters hRH C hC
  let δ := Real.exp h - 1
  have hδ₁ : δ ≤ 1 := hδmax.trans (by norm_num)
  let W (n : ℕ) := ∫ t in l..r, Real.exp (3 * t / 2) * logWindowSignal (thetaDeficit δ) n t
  let S (n : ℕ) := (∑' ρ : XiZero, coefficient h l r ρ * (((Circle.exp (ρ : ℂ).im ^ n : Circle) : ℂ))).re
  have herror : ∀ᶠ n : ℕ in atTop, |W n - S n| ≤ C * (r - l) + h := by
    obtain ⟨M, hM⟩ := exists_nat_ge (max (-l) (4 / h))
    filter_upwards [eventually_ge_atTop M] with n hn
    have hn' : (M : ℝ) ≤ n := by exact_mod_cast hn
    have hleft : -l ≤ (n : ℝ) := (le_max_left _ _).trans (hM.trans hn')
    have hright : 4 / h ≤ (n : ℝ) := (le_max_right _ _).trans (hM.trans hn')
    have hposN : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hdecay : Real.exp (-(3 * (n : ℝ) / 2)) * 4 ≤ h := by
      have hgrowth : 4 / h ≤ Real.exp (3 * (n : ℝ) / 2) := hright.trans (by
        linarith [Real.add_one_le_exp (3 * (n : ℝ) / 2)])
      have hproduct : 4 ≤ h * Real.exp (3 * (n : ℝ) / 2) := by
        simpa only [mul_comm] using (div_le_iff₀ hh).mp hgrowth
      have hdec := (div_le_iff₀ (Real.exp_pos (3 * (n : ℝ) / 2))).mpr hproduct
      simpa only [Real.exp_neg, div_eq_mul_inv, mul_comm] using hdec
    let Wψ : ℝ := ∫ t in l..r, Real.exp (3 * t / 2) * logWindowSignal (psiDeficit δ) n t
    have hψ : |S n - Wψ| ≤ Real.exp (-(3 * (n : ℝ) / 2)) * 4 :=
      spectral_psi_window_error hRH n hh.le (by linarith) hlr.le
    have hθ : |W n - Wψ| ≤ C * (r - l) := htheta δ hδ.le hδ₁ n l r hlr.le hr
    rw [abs_sub_comm (W n) (S n)]
    calc
      _ ≤ |S n - Wψ| + |Wψ - W n| := abs_sub_le _ _ _
      _ ≤ _ := by rw [abs_sub_comm Wψ (W n)]; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (max (max ((10 : ℝ) ^ 13) (δ⁻¹)) (-l))
  let _ : Countable XiZero := countable_riemannXi_zeros
  obtain ⟨n, hn, hbig⟩ := arbitrarily_late_above (fun ρ : XiZero => Circle.exp (ρ : ℂ).im)
    (coefficient h l r) (summable_window hRH h l r) W B (C * (r - l) + h)
    (by simpa only [add_assoc] using hgap) herror N
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  let X := Real.exp (n : ℝ)
  have hX : (N : ℝ) < X := by dsimp [X]; linarith [Real.add_one_le_exp (n : ℝ)]
  have hx₁ : (10 : ℝ) ^ 13 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans (hN.trans hX.le))
  have hxδ : 1 < δ * X := by
    have hd := (le_max_right ((10 : ℝ) ^ 13) (δ⁻¹)).trans_lt ((le_max_left _ _).trans_lt (hN.trans_lt hX))
    rwa [← one_div, div_lt_iff₀ hδ, mul_comm] at hd
  have hleft : 1 ≤ Real.exp ((n : ℝ) + l) := Real.one_le_exp (by
    have hl' := (le_max_right _ (-l)).trans (hN.trans hn')
    linarith)
  have hmiddle : Real.exp ((n : ℝ) + l) ≤ Real.exp ((n : ℝ) + r) := Real.exp_le_exp.mpr (by linarith)
  have hright : Real.exp ((n : ℝ) + r) ≤ X := Real.exp_le_exp.mpr (by linarith)
  have h1X : 1 ≤ X := hleft.trans (hmiddle.trans hright)
  have hclip := thetaDeficit_integrable_along hδ.le (fun y : ℝ => max y 0)
    (fun _ _ hy => max_le_max hy le_rfl) (fun _ => le_max_right _ _) 1 X
  have hmax (y : ℝ) (hy : y ∈ Set.uIoo 1 X) : max y 0 = y := by
    have hy₁ : (1 : ℝ) < y := (show y ∈ Set.Ioo 1 X from by
      simpa [Set.uIoo, min_eq_left h1X, max_eq_right h1X] using hy).1
    exact max_eq_left (by linarith)
  have hWhole : IntervalIntegrable (thetaDeficit δ) MeasureTheory.volume 1 X := by
    refine (intervalIntegrable_congr_uIoo ?_).mp hclip.1
    intro y hy
    change thetaDeficit δ (max y 0) = thetaDeficit δ y
    rw [hmax y hy]
  have hWhole2 : IntervalIntegrable (fun y => thetaDeficit δ y ^ 2) MeasureTheory.volume 1 X := by
    refine (intervalIntegrable_congr_uIoo ?_).mp hclip.2
    intro y hy
    change thetaDeficit δ (max y 0) ^ 2 = thetaDeficit δ y ^ 2
    rw [hmax y hy]
  have hLocal := hWhole.mono_set (show Set.uIcc (Real.exp ((n : ℝ) + l)) (Real.exp ((n : ℝ) + r)) ⊆
      Set.uIcc 1 X from by
    rw [Set.uIcc_of_le hmiddle, Set.uIcc_of_le h1X]
    exact Set.Icc_subset_Icc hleft hright)
  have hmoment := weighted_logWindow_sq_le_moment (thetaDeficit δ) hlr hr hleft hLocal hWhole2
  have hbigsq : B ^ 2 < W n ^ 2 := (sq_lt_sq₀ hB.le (hB.le.trans hbig.le)).mpr hbig
  let U := (25571 / 10000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ)
  have hlt : U < (∫ y in 1..X, thetaDeficit δ y ^ 2) / X ^ 2 := by
    apply (mul_lt_mul_iff_of_pos_right (sub_pos.mpr hlr)).mp
    have hs : U * (r - l) < (r - l) * ((∫ y in 1..X, thetaDeficit δ y ^ 2) / X ^ 2) :=
      hthreshold.trans_lt (hbigsq.trans_le hmoment)
    rwa [mul_comm (r - l) _] at hs
  refine ⟨X, δ, hx₁, hδ, hδmax, hxδ, ?_⟩
  have hsq (y : ℝ) : thetaDeficit δ y ^ 2 = (Chebyshev.theta ((1 + δ) * y) - Chebyshev.theta y - δ * y) ^ 2 := by
    unfold thetaDeficit
    ring
  have hex := (lt_div_iff₀ (sq_pos_of_pos (Real.exp_pos (n : ℝ)))).mp hlt
  simpa only [hsq] using hex

/-- The exact frozen implication is false when the Riemann hypothesis is supplied as a theorem. -/
theorem frozen_implication_false (hRH : RiemannHypothesis) :
    ¬ (RiemannHypothesis → ∀ X δ : ℝ, (10 : ℝ) ^ 13 ≤ X → 0 < δ → δ ≤ 1 / (10 : ℝ) ^ 13 →
      1 < δ * X → (∫ y in 1..X, (Chebyshev.theta ((1 + δ) * y) - Chebyshev.theta y - δ * y) ^ 2) ≤
        (25571 / 10000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * X ^ 2) := by
  intro h
  obtain ⟨X, δ, hX, hδ, hδmax, hδX, hlt⟩ := exists_frozen_counterexample hRH
  exact (not_lt_of_ge (h hRH X δ hX hδ hδmax hδX)) hlt

end GoldbachZetaWindow

theorem Conjectures.Cuts.Refute4e48e364488d66608d49c449 :
    ¬ (RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x8 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x8) - Chebyshev.theta x8 - x3 * x8) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ)) :=
  GoldbachZetaWindow.frozen_implication_false riemannHypothesis
