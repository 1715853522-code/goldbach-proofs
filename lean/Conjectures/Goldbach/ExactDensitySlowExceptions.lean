import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

open Filter Set MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace GoldbachExactDensity

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev Torus := AddCircle (1 : ℝ)
private noncomputable abbrev haar : Measure Torus := AddCircle.haarAddCircle

private noncomputable def average (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, f j

private lemma char_smul (a : ℕ) (k : ℤ) (x : Torus) :
    fourier k (a • x) = fourier (k * (a : ℤ)) x := by
  simp only [fourier_apply, mul_zsmul, natCast_zsmul]

private lemma char_norm (k : ℤ) (x : Torus) : ‖fourier k x‖ = 1 :=
  Circle.norm_coe _

-- Distinct integer frequencies are orthogonal in normalized Haar measure.
private lemma square_integral (a : ℕ → ℕ) (ha : Function.Injective a)
    (k : ℤ) (hk : k ≠ 0) {n : ℕ} (hn : 0 < n) :
    (∫ x : Torus, ‖average (fun j => fourier k (a j • x)) n‖ ^ 2 ∂haar) =
      1 / (n : ℝ) := by
  let b (j : ℕ) : ℤ := k * (a j : ℤ)
  have hb : Function.Injective b := fun i j hij =>
    ha (Int.ofNat_inj.mp (mul_left_cancel₀ hk hij))
  let F : C(Torus, ℂ) := ∑ j ∈ Finset.range n, (n : ℂ)⁻¹ • fourier (b j)
  have hF (x : Torus) :
      F x = average (fun j => fourier k (a j • x)) n := by
    simp only [F, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      average, Finset.mul_sum, char_smul, b]
  let v (j : ℕ) := fourierLp (T := (1 : ℝ)) 2 (b j)
  have hv : Orthonormal ℂ v := orthonormal_fourier.comp b hb
  have hLp : F.toLp 2 haar ℂ = ∑ j ∈ Finset.range n, (n : ℂ)⁻¹ • v j := by
    simp [F, v]
  have h := hv.inner_sum (fun _ => (n : ℂ)⁻¹) (fun _ => (n : ℂ)⁻¹) (Finset.range n)
  rw [← hLp, ContinuousMap.inner_toLp] at h
  have he : (fun x : Torus => F x * conj (F x)) =
      (fun x => (↑(‖F x‖ ^ 2) : ℂ)) := by
    funext x
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [he, integral_complex_ofReal, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    map_inv₀, Complex.conj_natCast, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),
    one_mul] at h
  apply Complex.ofReal_injective
  simpa only [hF, one_div, Complex.ofReal_inv, Complex.ofReal_natCast] using h

-- The second moments are summable on square lengths.
private lemma square_subsequence (a : ℕ → ℕ) (ha : Function.Injective a)
    (k : ℤ) (hk : k ≠ 0) :
    ∀ᵐ x : Torus ∂haar,
      Tendsto (fun m : ℕ => average (fun j => fourier k (a j • x))
        ((m + 1)^2)) atTop (nhds 0) := by
  let F (m : ℕ) (x : Torus) := average (fun j => fourier k (a j • x))
    ((m + 1)^2)
  have hF (m : ℕ) : Continuous (F m) := by
    have he : F m = fun x => average (fun j => fourier (k * (a j : ℤ)) x)
        ((m + 1)^2) := by funext x; simp only [F, char_smul]
    rw [he]
    unfold average
    exact continuous_const.mul (continuous_finsetSum _ fun j _ => (fourier _).continuous)
  let E (m : ℕ) (x : Torus) := ENNReal.ofReal (‖F m x‖ ^ 2)
  have hE (m : ℕ) : Measurable (E m) := ENNReal.measurable_ofReal.comp
    (((hF m).norm.pow 2).measurable)
  have hi (m : ℕ) : (∫⁻ x, E m x ∂haar) = ENNReal.ofReal (1 / ((m : ℝ) + 1)^2) := by
    change (∫⁻ x, ENNReal.ofReal (‖F m x‖ ^ 2) ∂haar) = _
    have hI : Integrable (fun x => ‖F m x‖ ^ 2) haar :=
      ((hF m).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => sq_nonneg ‖F m x‖)]
    dsimp only [F]
    rw [square_integral a ha k hk (by positivity : 0 < (m + 1)^2)]
    push_cast
    rfl
  have hsum : (∫⁻ x, ∑' m, E m x ∂haar) ≠ ∞ := by
    rw [lintegral_tsum (fun m => (hE m).aemeasurable)]
    simp_rw [hi]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)]
    · exact ENNReal.ofReal_ne_top
    · exact (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)) |>.congr
        (fun _ => by push_cast; rfl)
  filter_upwards [ae_lt_top (Measurable.tsum hE) hsum] with x hx
  have hzero := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
  simp only [Function.comp_def, E, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_zero] at hzero
  have hnorm := (Real.continuous_sqrt.tendsto 0).comp hzero
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hnorm
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private lemma extend_squares (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1)
    (h : Tendsto (fun m : ℕ => average f ((m + 1)^2)) atTop (nhds 0)) :
    Tendsto (average f) atTop (nhds 0) := by
  have hsq : Tendsto (fun m : ℕ => average f (m^2)) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).1 h
  have hsqrt : Tendsto Nat.sqrt atTop atTop := tendsto_atTop.2 fun b =>
    eventually_atTop.2 ⟨b^2, fun _ hn => Nat.le_sqrt'.2 hn⟩
  have hkR := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hsqrt
  have hsmall : Tendsto (fun n : ℕ => 2 / (n.sqrt : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hkR
  have hp := ((hsq.comp hsqrt).norm.add hsmall)
  simp only [Function.comp_def, norm_zero, zero_add] at hp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hp
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  let m := n.sqrt^2
  have hm : m ≤ n := Nat.sqrt_le' n
  have hmp : 0 < m := pow_pos (Nat.sqrt_pos.2 (by omega)) _
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hmp.ne'
  have hprefix :
      (n : ℂ)⁻¹ * (∑ j ∈ Finset.range m, f j) = ((m : ℂ) / n) * average f m := by
    rw [average, div_eq_mul_inv]
    calc
      _ = ((m : ℂ) * (m : ℂ)⁻¹) * ((n : ℂ)⁻¹ * ∑ j ∈ Finset.range m, f j) := by
        rw [mul_inv_cancel₀ hmC, one_mul]
      _ = _ := by ring
  have htail : ‖∑ j ∈ Finset.Ico m n, f j‖ ≤ ((n - m : ℕ) : ℝ) := calc
    _ ≤ ∑ j ∈ Finset.Ico m n, ‖f j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Ico m n, (1 : ℝ) := Finset.sum_le_sum fun j _ => hf j
    _ = _ := by simp
  have hlength : ((n - m : ℕ) : ℝ) / n ≤ 2 / (n.sqrt : ℝ) := by
    have hgap : n - m ≤ 2 * n.sqrt := by
      have hh := Nat.sqrt_le_add n
      rw [← pow_two] at hh
      dsimp [m]
      omega
    have hk : (0 : ℝ) < n.sqrt := by exact_mod_cast Nat.sqrt_pos.2 (show 0 < n by omega)
    rw [div_le_div_iff₀ hnR hk]
    have hc : ((n - m : ℕ) : ℝ) ≤ 2 * (n.sqrt : ℝ) := by exact_mod_cast hgap
    have hs : (n.sqrt : ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    nlinarith [mul_le_mul_of_nonneg_right hc hk.le]
  calc
    ‖average f n‖ =
        ‖((m : ℂ) / n) * average f m + (n : ℂ)⁻¹ * (∑ j ∈ Finset.Ico m n, f j)‖ := by
      rw [← hprefix, ← mul_add, Finset.sum_range_add_sum_Ico _ hm, average]
    _ ≤ (m : ℝ) / n * ‖average f m‖ + ((n - m : ℕ) : ℝ) / n := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_div, norm_inv, Complex.norm_natCast]
      rw [div_eq_inv_mul (a := ((n - m : ℕ) : ℝ))]
      gcongr
    _ ≤ ‖average f m‖ + 2 / (n.sqrt : ℝ) := by
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hnR).2 hmnR)) hlength

private lemma char_ae (a : ℕ → ℕ) (ha : Function.Injective a) :
    ∀ᵐ x : Torus ∂haar, ∀ k : ℤ, k ≠ 0 →
      Tendsto (fun n => average (fun j => fourier k (a j • x)) n) atTop (nhds 0) := by
  apply ae_all_iff.2
  intro k
  by_cases hk : k = 0
  · exact ae_of_all _ fun _ h => (h hk).elim
  filter_upwards [square_subsequence a ha k hk] with x hx _
  exact extend_squares _ (fun j => (char_norm k (a j • x)).le) hx

private noncomputable def empirical (x : ℕ → Torus) (n : ℕ) : ProbabilityMeasure Torus :=
  ⟨(((n + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range (n + 1), Measure.dirac (x j), ⟨by
    rw [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
    simp [nsmul_eq_mul, ENNReal.inv_mul_cancel]⟩⟩

private noncomputable def probIntegral (μ : ProbabilityMeasure Torus) (f : C(Torus, ℂ)) : ℂ :=
  ∫ t, f t ∂(μ : Measure Torus)

private lemma torus_integrable (f : C(Torus, ℂ)) (μ : Measure Torus) [IsFiniteMeasure μ] :
    Integrable f μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma probIntegral_norm (μ : ProbabilityMeasure Torus) (f : C(Torus, ℂ)) :
    ‖probIntegral μ f‖ ≤ ‖f‖ := by
  change ‖∫ t, f t ∂(μ : Measure Torus)‖ ≤ ‖f‖
  calc
    _ ≤ ∫ t, ‖f t‖ ∂(μ : Measure Torus) := norm_integral_le_integral_norm _
    _ ≤ ∫ _t, ‖f‖ ∂(μ : Measure Torus) :=
      integral_mono (torus_integrable f μ).norm (integrable_const _) (ContinuousMap.norm_coe_le_norm f)
    _ = _ := by simp

private lemma probIntegral_sub (μ : ProbabilityMeasure Torus) (f g : C(Torus, ℂ)) :
    probIntegral μ (f - g) = probIntegral μ f - probIntegral μ g := by
  simpa only [probIntegral, ContinuousMap.sub_apply] using
    integral_sub (torus_integrable f μ) (torus_integrable g μ)

private lemma probIntegral_dist (μ : ProbabilityMeasure Torus) (f g : C(Torus, ℂ)) :
    dist (probIntegral μ f) (probIntegral μ g) ≤ dist f g := by
  simp_rw [dist_eq_norm, ← probIntegral_sub]
  exact probIntegral_norm μ (f - g)

private lemma empirical_integral (x : ℕ → Torus) (n : ℕ) (f : C(Torus, ℂ)) :
    probIntegral (empirical x n) f = average (fun j => f (x j)) (n + 1) := by
  change (∫ t, f t ∂((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) •
      ∑ j ∈ Finset.range (n + 1), Measure.dirac (x j))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => torus_integrable f (Measure.dirac (x i)))]
  simp only [average, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

private noncomputable abbrev uniform : ProbabilityMeasure Torus := ⟨haar, inferInstance⟩

private lemma fourier_integral (k : ℤ) (hk : k ≠ 0) :
    probIntegral uniform (fourier k) = 0 := by
  have h := congrFun (fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-k)
  simpa [probIntegral, fourierCoeff, hk, Pi.single_apply] using h

-- Pass from characters to continuous tests by uniform approximation.
private lemma empirical_tendsto (x : ℕ → Torus)
    (hx : ∀ k : ℤ, k ≠ 0 →
      Tendsto (fun n => average (fun j => fourier k (x j)) n) atTop (nhds 0)) :
    Tendsto (empirical x) atTop (nhds uniform) := by
  have hG (g : C(Torus, ℂ)) (hg : g ∈ Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))) :
      Tendsto (fun n => probIntegral (empirical x n) g) atTop
        (nhds (probIntegral uniform g)) := by
    induction hg using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      by_cases hk : k = 0
      · subst k
        simp [probIntegral]
      · simp_rw [empirical_integral, fourier_integral k hk]
        exact (tendsto_add_atTop_iff_nat 1).2 (hx k hk)
    | zero => simp [probIntegral]
    | add f g _ _ hf hg =>
      have he (μ : ProbabilityMeasure Torus) :
          probIntegral μ (f + g) = probIntegral μ f + probIntegral μ g :=
        integral_add (torus_integrable f μ) (torus_integrable g μ)
      simpa only [he] using hf.add hg
    | smul c f _ hf =>
      simpa [probIntegral, smul_eq_mul, integral_const_mul] using tendsto_const_nhds.mul hf
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).2
  intro f
  let F : C(Torus, ℂ) := ⟨f, f.continuous⟩
  change Tendsto (fun n => probIntegral (empirical x n) F) atTop
    (nhds (probIntegral uniform F))
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hclosure : F ∈ closure (Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) : Set C(Torus, ℂ)) := by
    change F ∈ (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.1 hclosure (ε / 3) (by positivity)
  have ht : Tendsto (fun n => probIntegral (empirical x n) g) atTop
      (nhds (probIntegral uniform g)) := hG g hg
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  calc
    _ ≤ dist (probIntegral (empirical x n) F) (probIntegral (empirical x n) g) +
        (dist (probIntegral (empirical x n) g) (probIntegral uniform g) +
          dist (probIntegral uniform g) (probIntegral uniform F)) :=
      (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _ < ε := by
      have h₁ := probIntegral_dist (empirical x n) F g
      have h₂ := probIntegral_dist uniform g F
      rw [dist_comm g F] at h₂
      linarith [hN n hn]

private noncomputable def phase (x : Torus) : ℝ := (AddCircle.equivIco 1 0 x : ℝ)

private lemma phase_nonneg (x : Torus) : 0 ≤ phase x := (AddCircle.equivIco 1 0 x).2.1

private lemma coe_phase (x : Torus) : (phase x : Torus) = x := AddCircle.coe_equivIco

private lemma phase_coe {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < 1) : phase (t : Torus) = t := by
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0)
    ⟨h₀, by simpa only [zero_add] using h₁⟩)

private lemma phase_add {x y : Torus} (h : phase x + phase y < 1) :
    phase (x + y) = phase x + phase y := by
  have he := phase_coe (add_nonneg (phase_nonneg x) (phase_nonneg y)) h
  simpa only [AddCircle.coe_add, coe_phase] using he

private def window (c : ℝ) : Set Torus := {x | phase x < c}

private lemma window_measurable (c : ℝ) : MeasurableSet (window c) :=
  measurableSet_lt (measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable)
    measurable_const

private lemma window_null_frontier (c : ℝ) : haar (frontier (window c)) = 0 := by
  have hs : frontier (window c) ⊆ ({0, (c : Torus)} : Set Torus) := by
    intro x hx
    by_contra hx'
    have h0 : x ≠ 0 := fun he => hx' (by simp [he])
    have hc : phase x ≠ c := fun he => hx' (by
      have h := coe_phase x
      rw [he] at h
      simp [← h])
    have ht : ContinuousAt phase x :=
      continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 (by simpa using h0))
    rcases hc.lt_or_gt with hl | hl
    · exact (disjoint_left.1 disjoint_interior_frontier)
        (mem_interior_iff_mem_nhds.2 (ht.eventually (gt_mem_nhds hl))) hx
    · rw [← frontier_compl] at hx
      exact (disjoint_left.1 disjoint_interior_frontier)
        (mem_interior_iff_mem_nhds.2 ((ht.eventually (lt_mem_nhds hl)).mono fun _ h => not_lt_of_ge h.le)) hx
  apply measure_mono_null hs
  rw [← Set.singleton_union]
  exact measure_union_null (measure_singleton _) (measure_singleton _)

private lemma window_measure {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    haar (window c) = ENNReal.ofReal c := by
  have hv : (volume : Measure Torus) = haar := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  rw [← hv, AddCircle.add_projection_respects_measure 1 0 (window_measurable c)]
  have he : QuotientAddGroup.mk ⁻¹' window c ∩ Ioc 0 (0 + 1) =
      Ioo (0 : ℝ) c ∪ {1} := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, zero_add, mem_union, mem_Ioo,
      mem_singleton_iff]
    by_cases ht : t = 1
    · subst t
      have h1 : ((1 : ℝ) : Torus) = 0 := AddCircle.coe_period 1
      change (phase ((1 : ℝ) : Torus) < c ∧ 0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1) ↔ _
      rw [h1, ← AddCircle.coe_zero, phase_coe le_rfl zero_lt_one]
      simp [hc]
    · constructor
      · rintro ⟨h, hp, hq⟩
        change phase (t : Torus) < c at h
        rw [phase_coe hp.le (lt_of_le_of_ne hq ht)] at h
        exact Or.inl ⟨hp, h⟩
      · rintro (⟨hp, hq⟩ | hq)
        · change phase (t : Torus) < c ∧ 0 < t ∧ t ≤ 1
          rw [phase_coe hp.le (hq.trans hc')]
          exact ⟨hq, hp, (hq.trans hc').le⟩
        · exact (ht hq).elim
  have hd : Disjoint (Ioo (0 : ℝ) c) ({1} : Set ℝ) := by
    rw [Set.disjoint_singleton_right]
    exact fun h => hc'.not_ge h.2.le
  rw [he, measure_union hd (measurableSet_singleton _), measure_singleton, add_zero,
    Real.volume_Ioo, sub_zero]

private noncomputable def windowCount (x : ℕ → Torus) (c : ℝ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => phase (x j) < c).card

private lemma window_count_tendsto (x : ℕ → Torus)
    (hx : ∀ k : ℤ, k ≠ 0 →
      Tendsto (fun n => average (fun j => fourier k (x j)) n) atTop (nhds 0))
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    Tendsto (fun n => (windowCount x c n : ℝ) / (n : ℝ)) atTop (nhds c) := by
  classical
  have hw := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (empirical_tendsto x hx) (window_null_frontier c)
  rw [show (uniform : Measure Torus) (window c) = ENNReal.ofReal c from window_measure hc hc'] at hw
  have ht := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hw
  rw [ENNReal.toReal_ofReal hc.le] at ht
  apply (tendsto_add_atTop_iff_nat 1).1
  convert ht using 1
  funext n
  change ↑(windowCount x c (n + 1)) / ((n + 1 : ℕ) : ℝ) =
    (((empirical x n : Measure Torus) (window c))).toReal
  change _ = (((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) •
    ∑ j ∈ Finset.range (n + 1), Measure.dirac (x j)) (window c)).toReal
  rw [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.dirac_apply' _ (window_measurable c), Set.indicator_apply, Pi.one_apply]
  rw [Finset.sum_boole]
  simp only [windowCount, window, div_eq_inv_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  apply congrArg (fun s : Finset ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) * (s.card : ℝ))
  ext j
  rfl

private def primeAP (q r p : ℕ) : Prop := Nat.Prime p ∧ Nat.mod p q = r

local instance (q r p : ℕ) : Decidable (primeAP q r p) :=
  inferInstanceAs (Decidable (Nat.Prime p ∧ Nat.mod p q = r))

private lemma primeAP_infinite {q r : ℕ} (hq : 0 < q) (hr : r < q)
    (hcop : Nat.Coprime r q) : (Set.ofPred (primeAP q r)).Infinite := by
  apply (Nat.infinite_setOfPred_prime_and_modEq hq.ne' hcop).mono
  rintro p ⟨hp, hmod⟩
  change Nat.mod p q = Nat.mod r q at hmod
  exact ⟨hp, hmod.trans (Nat.mod_eq_of_lt hr)⟩

private def evenSequence (j : ℕ) : ℕ := 2 * (j + 1)

private lemma evenSequence_injective : Function.Injective evenSequence := by
  intro a b h
  unfold evenSequence at h
  omega

private lemma exists_common_phase :
    ∃ t : Torus,
      (∀ k : ℤ, k ≠ 0 →
        Tendsto (fun n => average (fun j => fourier k (evenSequence j • t)) n) atTop (nhds 0)) ∧
      (∀ q r : ℕ, 0 < q → r < q → Nat.Coprime r q → ∀ k : ℤ, k ≠ 0 →
        Tendsto (fun n => average (fun j => fourier k (Nat.nth (primeAP q r) j • t)) n)
          atTop (nhds 0)) := by
  have hp : ∀ᵐ t : Torus ∂haar, ∀ q r : ℕ, 0 < q → r < q → Nat.Coprime r q →
      ∀ k : ℤ, k ≠ 0 →
        Tendsto (fun n => average (fun j => fourier k (Nat.nth (primeAP q r) j • t)) n)
          atTop (nhds 0) := by
    apply ae_all_iff.2
    intro q
    apply ae_all_iff.2
    intro r
    by_cases h : 0 < q ∧ r < q ∧ Nat.Coprime r q
    · exact (char_ae _ (Nat.nth_strictMono (primeAP_infinite h.1 h.2.1 h.2.2)).injective).mono
        fun _ ht _ _ _ => ht
    · exact ae_of_all _ fun _ hq hr hcop => (h ⟨hq, hr, hcop⟩).elim
  exact ((char_ae evenSequence evenSequence_injective).and hp).exists

private noncomputable def primes (q r N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (primeAP q r)

private lemma prime_of_mem {q r N p : ℕ} (hp : p ∈ primes q r N) : Nat.Prime p :=
  (Finset.mem_filter.mp hp).2.1

private lemma primes_map {q r : ℕ} (h : (Set.ofPred (primeAP q r)).Infinite) (N : ℕ) :
    (Finset.range (Nat.count (primeAP q r) (N + 1))).map
      ⟨Nat.nth (primeAP q r), (Nat.nth_strictMono h).injective⟩ = primes q r N := by
  ext p
  simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk, primes,
    Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hjp := Nat.nth_mem (p := primeAP q r) j (fun hf => (h.not_finite hf).elim)
    exact ⟨⟨hjp.1.pos, Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hj)⟩, hjp⟩
  · rintro ⟨⟨_, hpN⟩, hp⟩
    refine ⟨Nat.count (primeAP q r) p, ?_, Nat.nth_count hp⟩
    exact Nat.count_strict_mono hp (Nat.lt_succ_of_le hpN)

private lemma prime_count_tendsto {q r : ℕ} (h : (Set.ofPred (primeAP q r)).Infinite) :
    Tendsto (fun N => Nat.count (primeAP q r) (N + 1)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  refine eventually_atTop.2 ⟨Nat.nth (primeAP q r) b, fun N hN => ?_⟩
  rw [← Nat.count_nth_of_infinite h b]
  exact Nat.count_monotone _ (hN.trans (Nat.le_succ _))

private noncomputable def localRatio (q r : ℕ) (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical
  exact (((primes q r N).filter P).card : ℝ) / ((primes q r N).card : ℝ)

private lemma local_window_tendsto (t : Torus) {q r : ℕ}
    (hi : (Set.ofPred (primeAP q r)).Infinite)
    (ht : ∀ k : ℤ, k ≠ 0 → Tendsto (fun n =>
      average (fun j => fourier k (Nat.nth (primeAP q r) j • t)) n) atTop (nhds 0))
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    Tendsto (localRatio q r (fun p => phase (p • t) < c)) atTop (nhds c) := by
  classical
  have h := (window_count_tendsto _ ht hc hc').comp (prime_count_tendsto hi)
  convert h using 1
  funext N
  rw [localRatio, ← primes_map hi N, Finset.filter_map, Finset.card_map, Finset.card_map,
    Finset.card_range]
  rfl

private lemma primes_card_tendsto {q r : ℕ} (hi : (Set.ofPred (primeAP q r)).Infinite) :
    Tendsto (fun N => ((primes q r N).card : ℝ)) atTop atTop := by
  have he (N : ℕ) : (primes q r N).card = Nat.count (primeAP q r) (N + 1) := by
    rw [← primes_map hi N, Finset.card_map, Finset.card_range]
  simpa only [Function.comp_def, he] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (prime_count_tendsto hi)

private noncomputable def missedEven (t : Torus) (c : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Ioc N (2 * N)).filter fun n => Even n ∧ c ≤ phase (n • t)

private noncomputable def outsideCount (t : Torus) (c : ℝ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => c ≤ phase (evenSequence j • t)).card

private lemma even_shell_map (N : ℕ) :
    (Finset.Ico (N / 2) N).map ⟨evenSequence, evenSequence_injective⟩ =
      (Finset.Ioc N (2 * N)).filter Even := by
  ext n
  simp only [Finset.mem_map, Finset.mem_Ico, Function.Embedding.coeFn_mk, Finset.mem_filter,
    Finset.mem_Ioc, evenSequence]
  constructor
  · rintro ⟨j, ⟨hj, hj'⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨j + 1, by omega⟩⟩
  · rintro ⟨⟨hn, hn'⟩, ⟨k, hk⟩⟩
    exact ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩

private lemma outside_split (t : Torus) (c : ℝ) (N : ℕ) :
    outsideCount t c N = outsideCount t c (N / 2) + (missedEven t c N).card := by
  classical
  let P : ℕ → Prop := fun n => c ≤ phase (n • t)
  have he : ((Finset.Ioc N (2 * N)).filter Even).filter P = missedEven t c N := by
    ext n
    simp [missedEven, P, and_assoc]
  have hmap := congrArg (fun s : Finset ℕ => (s.filter P).card) (even_shell_map N)
  rw [he, Finset.filter_map, Finset.card_map] at hmap
  have hdisj : Disjoint ((Finset.range (N / 2)).filter (P ∘ evenSequence))
      ((Finset.Ico (N / 2) N).filter (P ∘ evenSequence)) := by
    apply Finset.disjoint_left.2
    intro j hj hj'
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hle := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj').1).1
    omega
  have hset : (Finset.range N).filter (P ∘ evenSequence) =
      ((Finset.range (N / 2)).filter (P ∘ evenSequence)) ∪
      ((Finset.Ico (N / 2) N).filter (P ∘ evenSequence)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    by_cases hj : j < N / 2
    · have hjN : j < N := by omega
      simp [hj, hjN]
    · simp [hj, Nat.le_of_not_lt hj]
  change ((Finset.range N).filter (P ∘ evenSequence)).card =
    ((Finset.range (N / 2)).filter (P ∘ evenSequence)).card + _
  rw [hset, Finset.card_union_of_disjoint hdisj]
  exact congrArg (_ + ·) hmap

private lemma half_atTop : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact eventually_atTop.2 ⟨2 * b, fun _ h => by omega⟩

private lemma half_ratio : Tendsto (fun N : ℕ => ((N / 2 : ℕ) : ℝ) / N)
    atTop (nhds (1 / 2 : ℝ)) := by
  have hInv : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hmod : Tendsto (fun N : ℕ => ((Nat.mod N 2 : ℕ) : ℝ) / N) atTop (nhds 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun N => ?_) hInv
    have hN : Nat.mod N 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt N (by decide))
    exact div_le_div_of_nonneg_right (by exact_mod_cast hN) (Nat.cast_nonneg _)
  have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hmod.div_const 2)
  rw [zero_div, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have harith : ((Nat.mod N 2 : ℕ) : ℝ) + 2 * ((N / 2 : ℕ) : ℝ) = N := by
    exact_mod_cast Nat.mod_add_div N 2
  field_simp
  linarith

private lemma missed_even_tendsto (t : Torus)
    (ht : ∀ k : ℤ, k ≠ 0 →
      Tendsto (fun n => average (fun j => fourier k (evenSequence j • t)) n) atTop (nhds 0))
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    Tendsto (fun N => ((missedEven t c N).card : ℝ) / N) atTop (nhds ((1 - c) / 2)) := by
  classical
  have h := window_count_tendsto _ ht hc hc'
  have hOut : Tendsto (fun n => (outsideCount t c n : ℝ) / n) atTop (nhds (1 - c)) := by
    apply ((tendsto_const_nhds (x := (1 : ℝ))).sub h).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hsum : windowCount (fun j => evenSequence j • t) c N + outsideCount t c N = N := by
      simpa only [windowCount, outsideCount, not_lt, Finset.card_range] using
        (Finset.card_filter_add_card_filter_not
          (s := Finset.range N) (fun j => phase (evenSequence j • t) < c))
    have hsumR : (windowCount (fun j => evenSequence j • t) c N : ℝ) +
        (outsideCount t c N : ℝ) = N := by exact_mod_cast hsum
    have hp : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
    linarith
  have hh := hOut.sub ((hOut.comp half_atTop).mul half_ratio)
  have hlim : 1 - c - (1 - c) * (1 / 2) = (1 - c) / 2 := by ring
  rw [hlim] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hhalf : ((N / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N / 2 ≠ 0 by omega)
  have hsplit : (outsideCount t c N : ℝ) =
      (outsideCount t c (N / 2) : ℝ) + ((missedEven t c N).card : ℝ) := by
    exact_mod_cast outside_split t c N
  dsimp only [Function.comp_apply]
  rw [hsplit]
  field_simp
  ring

private lemma ratio_mono {q r N : ℕ} {P Q : ℕ → Prop} (h : ∀ p, P p → Q p) :
    localRatio q r P N ≤ localRatio q r Q N := by
  classical
  unfold localRatio
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hs : (primes q r N).filter P ⊆ (primes q r N).filter Q := by
    intro p hp
    obtain ⟨hp', hP⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp', h p hP⟩
  exact_mod_cast Finset.card_le_card hs

private lemma ratio_le_add_tail {q r N K : ℕ} {P Q : ℕ → Prop}
    (h : ∀ p ≥ K, P p → Q p) :
    localRatio q r P N ≤ localRatio q r Q N + (K : ℝ) / ((primes q r N).card : ℝ) := by
  classical
  let s := primes q r N
  have hs : s.filter P ⊆ s.filter Q ∪ Finset.range K := by
    intro p hp
    obtain ⟨hp', hpP⟩ := Finset.mem_filter.mp hp
    by_cases hk : K ≤ p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp', h p hk hpP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (lt_of_not_ge hk))
  have hc : (s.filter P).card ≤ (s.filter Q).card + K :=
    (Finset.card_le_card hs).trans (by simpa using Finset.card_union_le (s.filter Q) (Finset.range K))
  unfold localRatio
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hc

private lemma moving_window_tendsto (t : Torus) {q r : ℕ}
    (hi : (Set.ofPred (primeAP q r)).Infinite)
    (ht : ∀ k : ℤ, k ≠ 0 → Tendsto (fun n =>
      average (fun j => fourier k (Nat.nth (primeAP q r) j • t)) n) atTop (nhds 0))
    {α : ℝ} (ha : 0 < α) (ha' : α < 1) {a w : ℕ → ℝ}
    (ha₀ : ∀ m, 0 < a m) (ha₁ : ∀ m, a m ≤ α)
    (halim : Tendsto a atTop (nhds α)) (hw : ∀ p, w p ≤ α)
    (hstage : ∀ m, ∃ K : ℕ, ∀ p ≥ K, a m ≤ w p) :
    Tendsto (localRatio q r (fun p => phase (p • t) < w p)) atTop (nhds α) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := (halim.eventually (lt_mem_nhds (show α - ε < α by linarith))).exists
  obtain ⟨K, hK⟩ := hstage m
  have hUpper := (local_window_tendsto t hi ht ha ha').eventually
    (gt_mem_nhds (show α < α + ε by linarith))
  have hLower := ((local_window_tendsto t hi ht (ha₀ m) ((ha₁ m).trans_lt ha')).sub
    (tendsto_const_nhds.div_atTop (primes_card_tendsto hi) :
      Tendsto (fun N => (K : ℝ) / ((primes q r N).card : ℝ)) atTop (nhds 0))).eventually
      (lt_mem_nhds (show α - ε < a m - 0 by simpa using hm))
  filter_upwards [hUpper, hLower] with N hU hL
  have h₁ := ratio_mono (q := q) (r := r) (N := N) (P := fun p => phase (p • t) < w p)
    (Q := fun p => phase (p • t) < α) (fun p hp => hp.trans_le (hw p))
  have h₂ := ratio_le_add_tail (q := q) (r := r) (N := N) (K := K)
    (P := fun p => phase (p • t) < a m) (Q := fun p => phase (p • t) < w p)
    (fun p hp hz => hz.trans_le (hK p hp))
  change localRatio q r (fun p => phase (p • t) < α) N < α + ε at hU
  change α - ε < localRatio q r (fun p => phase (p • t) < a m) N -
    (K : ℝ) / ((primes q r N).card : ℝ) at hL
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end GoldbachExactDensity

open GoldbachExactDensity in
theorem Conjectures.Goldbach.ExactDensitySlowExceptions :
    (by
      classical
      exact ∀ α : ℝ, 0 < α → α ≤ 1/2 → ∀ ρ : ℕ → ℝ,
        Filter.Tendsto ρ Filter.atTop (nhds 0) →
        ∃ S : Set ℕ, (∀ p ∈ S, Nat.Prime p) ∧
          (∀ q r : ℕ, 0 < q → r < q → Nat.Coprime r q →
            Filter.Tendsto (fun N : ℕ =>
              let P := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Nat.mod p q = r)
              (((P.filter (fun p => p ∈ S)).card : ℝ) / (P.card : ℝ)))
              Filter.atTop (nhds α)) ∧
          ∃ T : ℕ, ∀ N ≥ T, (1/2 - α + ρ N) * (N : ℝ) ≤
            (((Finset.Ioc N (2*N)).filter (fun n =>
              Even n ∧ ¬ ∃ p ∈ S, ∃ q ∈ S, p+q=n)).card : ℝ)) := by
  classical
  intro α hα hα' ρ hρ
  obtain ⟨t, htEven, htPrime⟩ := exists_common_phase
  let δ (m : ℕ) : ℝ := α / ((m : ℝ) + 2)
  let a (m : ℕ) : ℝ := α - δ m
  have hδ (m : ℕ) : 0 < δ m := div_pos hα (by positivity)
  have ha (m : ℕ) : 0 < a m :=
    sub_pos.2 (div_lt_self hα (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  have haα (m : ℕ) : a m < α := sub_lt_self _ (hδ m)
  have hMono : Monotone a := by
    intro m n hmn
    dsimp [a, δ]
    gcongr
  have hδlim : Tendsto δ atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
  have halim : Tendsto a atTop (nhds α) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := α)).sub hδlim
  have hfixed (m : ℕ) : ∀ᶠ N : ℕ in atTop,
      (1/2 - α + ρ N) * (N : ℝ) ≤ ((missedEven t (2 * a m) N).card : ℝ) := by
    have h := missed_even_tendsto t htEven (mul_pos (by norm_num) (ha m))
      (by linarith [haα m] : 2 * a m < 1)
    have hρ' := (tendsto_const_nhds (x := (1/2 - α))).add hρ
    rw [add_zero] at hρ'
    have hpos : (0 : ℝ) < (1 - 2 * a m) / 2 - (1/2 - α) := by
      linarith [haα m]
    filter_upwards [(h.sub hρ').eventually (lt_mem_nhds hpos),
      eventually_ge_atTop (1 : ℕ)] with N hN hN'
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    apply (le_div_iff₀ hNpos).1
    exact le_of_lt (sub_pos.mp hN)
  choose T hT using fun m => eventually_atTop.1 (hfixed m)
  -- Use the last window whose shell estimate has already taken effect.
  let level (N : ℕ) := Nat.findGreatest (fun m => T m ≤ N) N
  have hLevel : Monotone level := by
    intro N M hNM
    exact Nat.findGreatest_mono (fun _ h => h.trans hNM) hNM
  have hLevel_ge (m N : ℕ) (hm : m ≤ N) (hTN : T m ≤ N) : m ≤ level N :=
    Nat.le_findGreatest hm hTN
  let w (p : ℕ) := a (level (p / 2))
  let S : Set ℕ := {p | Nat.Prime p ∧ phase (p • t) < w p}
  refine ⟨S, fun p hp => hp.1, ?_, ⟨T 0, fun N hN => ?_⟩⟩
  · intro q r hq hr hcop
    have hh := moving_window_tendsto t (primeAP_infinite hq hr hcop)
      (htPrime q r hq hr hcop) hα (by linarith) ha (fun m => (haα m).le)
      halim (fun p => (haα _).le) (fun m => ⟨2 * max m (T m), fun p hp => by
        have hmax : max m (T m) ≤ p / 2 := by omega
        exact hMono (hLevel_ge m (p / 2) ((le_max_left _ _).trans hmax)
          ((le_max_right _ _).trans hmax))⟩)
    convert hh using 1
    funext N
    have hP : (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Nat.mod p q = r) =
        primes q r N := by
      ext p
      simp [primes, primeAP]
    dsimp only
    rw [hP]
    unfold localRatio
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / ((primes q r N).card : ℝ))
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun ⟨hp, hs⟩ => ⟨hp, hs.2⟩
    · intro ⟨hp, hz⟩
      exact ⟨hp, prime_of_mem hp, hz⟩
  · have hValid : T (level N) ≤ N :=
      Nat.findGreatest_spec (P := fun m => T m ≤ N) (Nat.zero_le N) hN
    refine (hT (level N) N hValid).trans ?_
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hnShell, hnEven, hnPhase⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hnShell, hnEven, ?_⟩
    rintro ⟨p, hp, q, hq, hpq⟩
    have hnUpper := (Finset.mem_Ioc.mp hnShell).2
    have hpWidth : w p ≤ a (level N) := hMono (hLevel (by omega))
    have hqWidth : w q ≤ a (level N) := hMono (hLevel (by omega))
    have hpPhase := hp.2.trans_le hpWidth
    have hqPhase := hq.2.trans_le hqWidth
    -- Both summands use a window no wider than the one chosen for this shell.
    have hsum : phase (p • t) + phase (q • t) < 2 * a (level N) := by linarith
    have hsum' : phase (p • t) + phase (q • t) < 1 :=
      hsum.trans (by linarith [haα (level N)])
    rw [← hpq, add_nsmul, phase_add hsum'] at hnPhase
    exact (not_lt_of_ge hnPhase) hsum
