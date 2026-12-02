import Mathlib

/-
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ‘Software’), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ‘AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Erdos1002.EuclideanBlockAverage
section

open Finset Filter
open scoped RealInnerProductSpace Topology

namespace Erdos1002

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem norm_sum_range_le {h : ℕ} (f : ℕ → E) {C : ℝ}
    (hf : ∀ j < h, ‖f j‖ ≤ C) : ‖∑ j ∈ range h, f j‖ ≤ (h : ℝ) * C := by
  apply (norm_sum_le ..).trans
  simpa only [card_range, nsmul_eq_mul] using
    (sum_le_card_nsmul (range h) (fun j ↦ ‖f j‖) C (fun j hj ↦ hf j (mem_range.mp hj)))

private theorem block_square {h : ℕ} (f : ℕ → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ i < h, ‖f i‖ ≤ 1)
    (hc : ∀ i < h, ∀ k < h, i < k → |⟪f i, f k⟫| ≤ δ) :
    ‖∑ i ∈ range h, f i‖ ^ 2 ≤ (h : ℝ) + h ^ 2 * δ := by
  have entry (i k : ℕ) (hi : i < h) (hk : k < h) :
      ⟪f i, f k⟫ ≤ δ + (if k = i then 1 else 0) := by
    rcases lt_trichotomy i k with hik | rfl | hki
    · simpa [hik.ne'] using (le_abs_self _).trans (hc i hi k hk hik)
    · simp only [ite_true, real_inner_self_eq_norm_sq]
      nlinarith [sq_le_sq' (by linarith [norm_nonneg (f i)] : -(1:ℝ) ≤ ‖f i‖) (hf i hi)]
    · rw [real_inner_comm]
      simpa [hki.ne] using (le_abs_self _).trans (hc k hk i hi hki)
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  calc
    _ ≤ ∑ _i ∈ range h, ((h:ℝ) * δ + 1) := by
      refine sum_le_sum fun i hi ↦ ?_
      have hrow := sum_le_sum (s := range h) (fun k hk ↦ entry i k (mem_range.mp hi) (mem_range.mp hk))
      simpa only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        sum_ite_eq', ite_eq_left hi] using hrow
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

private theorem shifted_row_bound (f : ℕ → E) (n H d : ℕ) {B : ℝ}
    (hf : ∀ j, ‖f j‖ ≤ 1) (hend : ∀ j, n ≤ j → f j = 0)
    (hblock : ∀ j < n, ‖∑ t ∈ range H, f (t*d+j)‖ ≤ H * B) :
    (H : ℝ) * ‖∑ j ∈ range n, f j‖ ≤ H * (H*d : ℕ) + n * (H * B) := by
  have split (t : ℕ) : ∑ i ∈ range n, f i =
      (∑ k ∈ range (t*d), f k) + ∑ j ∈ range n, f (t*d+j) := by
    rw [← sum_range_add, Nat.add_comm (t*d) n, sum_range_add]
    simp [hend]
  have doubled : H • (∑ j ∈ range n, f j) =
      (∑ t ∈ range H, ∑ k ∈ range (t*d), f k) +
        ∑ j ∈ range n, ∑ t ∈ range H, f (t*d+j) := by
    rw [sum_comm (s := range n) (t := range H), ← sum_add_distrib]
    simpa only [sum_const, card_range] using
      (sum_congr rfl fun t (_ : t ∈ range H) ↦ split t)
  have first : ‖∑ t ∈ range H, ∑ k ∈ range (t*d), f k‖ ≤ (H:ℝ)*(H*d : ℕ) := by
    apply norm_sum_range_le
    intro t ht
    calc
      _ ≤ (t*d : ℕ) * (1 : ℝ) := norm_sum_range_le _ fun k _ ↦ hf k
      _ ≤ _ := by rw [mul_one]; exact_mod_cast Nat.mul_le_mul_right d ht.le
  have hnorm : ‖H • (∑ j ∈ range n, f j)‖ = (H:ℝ) * ‖∑ j ∈ range n, f j‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  rw [← hnorm, doubled]
  exact (norm_add_le ..).trans (add_le_add first (norm_sum_range_le _ hblock))

theorem tendsto_blockAverage_of_lag (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (f : ℕ → ℕ → E) (hf : ∀ N j, ‖f N j‖ ≤ 1) (hend : ∀ N j, n N ≤ j → f N j = 0)
    (hc : ∀ δ > (0 : ℝ), ∃ M : ℕ, ∀ d ≥ M, ∀ᶠ N : ℕ in atTop,
      ∀ j, |⟪f N j, f N (j+d)⟫| ≤ δ) :
    Tendsto (fun N ↦ ‖∑ j ∈ range (n N), f N j‖ / n N) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let b := ε / 4
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨M,hM⟩ := hc (b^2) (sq_pos_of_pos hb)
  let d := M+1
  obtain ⟨H,hsize⟩ := exists_nat_gt (1 / b^2)
  have hH : (0 : ℝ) < H := (by positivity : (0:ℝ) < 1/b^2).trans hsize
  have hlarge : (H:ℝ) ≤ (H:ℝ)^2 * b^2 := by
    have h1 := (div_lt_iff₀ (sq_pos_of_pos hb)).mp hsize
    nlinarith [mul_le_mul_of_nonneg_left h1.le hH.le]
  have hc_all : ∀ᶠ N : ℕ in atTop, ∀ u ∈ range H,
      M ≤ u*d → ∀ j, |⟪f N j, f N (j+u*d)⟫| ≤ b^2 := by
    apply (range H).eventually_all.mpr
    intro u _
    by_cases h : M ≤ u*d
    · exact (hM (u*d) h).mono fun _ hh _ ↦ hh
    · exact .of_forall fun _ hi ↦ (h hi).elim
  have hnR : Tendsto (fun N ↦ (n N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have htail := (hnR.const_div_atTop ((H*d : ℕ) : ℝ)).eventually (gt_mem_nhds hb)
  filter_upwards [hc_all, htail, hnR.eventually_gt_atTop 0] with N hpair hsmall hpos
  have hblock (j : ℕ) (_hj : j < n N) :
      ‖∑ t ∈ range H, f N (t*d+j)‖ ≤ H * (2*b) := by
    have hsquare := block_square (h := H) (fun t ↦ f N (t*d+j)) (sq_nonneg b)
      (fun _ _ ↦ hf N _) (fun i _ k hk hik ↦ by
        have hu : M ≤ (k-i)*d := by
          have := Nat.mul_le_mul_right d (show 1 ≤ k-i by omega)
          simpa only [one_mul] using (Nat.le_trans (by dsimp [d]; omega : M ≤ 1*d) this)
        have hrew : i*d+j+(k-i)*d = k*d+j := by
          rw [Nat.add_right_comm, ← Nat.add_mul, Nat.add_sub_of_le hik.le]
        simpa only [hrew] using hpair (k-i) (mem_range.mpr (by omega)) hu (i*d+j))
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith [hsquare, hlarge, sq_nonneg ((H:ℝ)*b)]
  have hrow := shifted_row_bound (f N) (n N) H d (hf N) (hend N) hblock
  have hbound : ‖∑ j ∈ range (n N), f N j‖ / n N ≤ (H*d:ℕ) / (n N : ℝ) + 2*b := by
    apply (div_le_iff₀ hpos).mpr
    rw [add_mul, div_mul_cancel₀ _ hpos.ne']
    apply (mul_le_mul_iff_right₀ hH).mp
    convert hrow using 1 <;> ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hpos.le)]
  dsimp only [b] at hsmall hbound
  linarith

end Erdos1002

end

-- Erdos1002.Statement
section

open Filter MeasureTheory Set
open scoped BigOperators

namespace Erdos1002

noncomputable section

def sawtooth (x : ℝ) : ℝ :=
  (1 : ℝ) / 2 - Int.fract x

def rotationSum (N : ℕ) (α : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, sawtooth ((k : ℝ) * α)

def normalizedRotationSum (N : ℕ) (α : ℝ) : ℝ :=
  rotationSum N α / Real.log (N : ℝ)

def distributionValue (N : ℕ) (c : ℝ) : ℝ :=
  (volume
    {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ normalizedRotationSum N α ≤ c}).toReal

def cauchyLimitCDF (c : ℝ) : ℝ :=
  (1 : ℝ) / 2 + (1 / Real.pi) * Real.arctan (2 * Real.pi * c)

def Erdos1002Conclusion : Prop :=
  ∀ c : ℝ,
    Tendsto (fun N : ℕ => distributionValue N c) atTop
      (nhds (cauchyLimitCDF c))

end

end Erdos1002

end

-- Erdos1002.Sawtooth
section

open MeasureTheory Set
open scoped ComplexConjugate Real

namespace Erdos1002

noncomputable section

theorem sawtooth_add_intCast (x : ℝ) (m : ℤ) :
    sawtooth (x + (m : ℝ)) = sawtooth x := by
  simp [sawtooth, Int.fract_add_intCast]

theorem sawtooth_periodic : Function.Periodic sawtooth 1 := by
  intro x
  simpa using sawtooth_add_intCast x 1

@[simp]
theorem sawtooth_intCast (m : ℤ) : sawtooth (m : ℝ) = 1 / 2 := by
  simp [sawtooth]

theorem sawtooth_mem_Ioc (x : ℝ) : sawtooth x ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
  constructor
  · dsimp [sawtooth]
    have h := Int.fract_lt_one x
    linarith
  · dsimp [sawtooth]
    have h := Int.fract_nonneg x
    linarith

theorem abs_sawtooth_le_half (x : ℝ) : |sawtooth x| ≤ (1 / 2 : ℝ) := by
  rw [abs_le]
  exact ⟨(sawtooth_mem_Ioc x).1.le, (sawtooth_mem_Ioc x).2⟩

def bernoulliMark (x : ℝ) : ℝ :=
  Int.fract x * (1 - Int.fract x) / 2

@[simp]
theorem bernoulliMark_intCast (m : ℤ) : bernoulliMark (m : ℝ) = 0 := by
  simp [bernoulliMark]

theorem bernoulliMark_eq_quadratic {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    bernoulliMark x = x * (1 - x) / 2 := by
  rw [bernoulliMark, Int.fract_eq_self.2 hx]

theorem bernoulliMark_nonneg (x : ℝ) : 0 ≤ bernoulliMark x := by
  dsimp [bernoulliMark]
  exact div_nonneg
    (mul_nonneg (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)) (by norm_num)

theorem bernoulliMark_le_one_eighth (x : ℝ) : bernoulliMark x ≤ (1 / 8 : ℝ) := by
  dsimp [bernoulliMark]
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  nlinarith [sq_nonneg (Int.fract x - 1 / 2)]

theorem abs_bernoulliMark_le_one_eighth (x : ℝ) :
    |bernoulliMark x| ≤ (1 / 8 : ℝ) := by
  rw [abs_of_nonneg (bernoulliMark_nonneg x)]
  exact bernoulliMark_le_one_eighth x

theorem continuous_bernoulliMark : Continuous bernoulliMark := by
  let q : ℝ → ℝ := fun u ↦ u * (1 - u) / 2
  have hq : Continuous q := by
    dsimp [q]
    fun_prop
  have hend : q 0 = q 1 := by
    dsimp [q]
    norm_num
  change Continuous (q ∘ Int.fract)
  exact hq.continuousOn.comp_fract'' hend

theorem sawtooth_measurable : Measurable sawtooth := by
  exact measurable_const.sub measurable_id.fract

theorem bernoulliMark_measurable : Measurable bernoulliMark := by
  exact (measurable_id.fract.mul (measurable_const.sub measurable_id.fract)).div_const 2

theorem bernoulliMark_ae_eq_quadratic :
    bernoulliMark =ᵐ[volume.restrict (uIoc (0 : ℝ) 1)]
      (fun x : ℝ => x * (1 - x) / 2) := by
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le (by norm_num)] at hx
  rcases hx.2.eq_or_lt with rfl | hlt
  · simp [bernoulliMark]
  · exact bernoulliMark_eq_quadratic ⟨hx.1.le, hlt⟩

theorem integral_bernoulliMark : ∫ x in (0 : ℝ)..1, bernoulliMark x = 1 / 12 := by
  rw [intervalIntegral.integral_congr_ae_restrict bernoulliMark_ae_eq_quadratic]
  have hpoly : (fun x : ℝ => x * (1 - x) / 2) =
      (fun x : ℝ => x / 2 - x ^ 2 / 2) := by
    funext x
    ring
  rw [hpoly]
  calc
    (∫ x in (0 : ℝ)..1, x / 2 - x ^ 2 / 2) =
        (∫ x in (0 : ℝ)..1, x / 2) - ∫ x in (0 : ℝ)..1, x ^ 2 / 2 := by
      exact intervalIntegral.integral_sub
        ((continuous_id.div_const 2).intervalIntegrable 0 1)
        (((continuous_id.pow 2).div_const 2).intervalIntegrable 0 1)
    _ = 1 / 12 := by norm_num [intervalIntegral.integral_div, integral_pow]

theorem integral_sawtooth_zero : ∫ x in (0 : ℝ)..1, sawtooth x = 0 := by
  rw [intervalIntegral.integral_congr_ae_restrict
    (show sawtooth =ᵐ[volume.restrict (uIoc (0 : ℝ) 1)]
      (fun x : ℝ => 1 / 2 - x) by
      filter_upwards [ae_restrict_mem measurableSet_uIoc,
        (volume.restrict (uIoc (0 : ℝ) 1)).ae_ne 1] with x hx hne
      rw [uIoc_of_le (by norm_num)] at hx
      have hlt : x < 1 := lt_of_le_of_ne hx.2 hne
      rw [sawtooth, Int.fract_eq_self.2 ⟨hx.1.le, hlt⟩])]
  calc
    (∫ x in (0 : ℝ)..1, 1 / 2 - x) =
        (∫ _x in (0 : ℝ)..1, (1 / 2 : ℝ)) - ∫ x in (0 : ℝ)..1, x := by
      exact intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id.intervalIntegrable 0 1)
    _ = 0 := by norm_num [integral_id]

private def linearSaw (x : ℝ) : ℂ := ((1 / 2 - x : ℝ) : ℂ)

private theorem sawtooth_ae_eq_linearSaw :
    (fun x : ℝ => (sawtooth x : ℂ)) =ᵐ[volume.restrict (Ioc 0 1)] linearSaw := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    (volume.restrict (Ioc (0 : ℝ) 1)).ae_ne 1] with x hx hne
  have hlt : x < 1 := lt_of_le_of_ne hx.2 hne
  rw [sawtooth, Int.fract_eq_self.2 ⟨hx.1.le, hlt⟩]
  rfl

private theorem coeff_const (n : ℤ) (hn : n ≠ 0) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (fun _ : ℝ => (-1 : ℂ)) n = 0 := by
  rw [fourierCoeffOn_of_hasDerivAt (by norm_num) hn
    (f' := fun _ : ℝ => (0 : ℂ))]
  · have hz : fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun _ : ℝ => (0 : ℂ)) n = 0 := by
      simp [fourierCoeffOn, fourierCoeff, AddCircle.liftIoc, Set.restrict_def]
    rw [hz]
    ring
  · intro x hx
    exact hasDerivAt_const x (-1 : ℂ)
  · exact intervalIntegrable_const

private theorem coeff_linear (n : ℤ) (hn : n ≠ 0) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) linearSaw n =
      1 / (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) := by
  rw [fourierCoeffOn_of_hasDerivAt (by norm_num) hn
    (f' := fun _ : ℝ => (-1 : ℂ))]
  · rw [coeff_const n hn]
    simp [linearSaw]
  · intro x hx
    have hid : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
      simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id x).ofReal_comp
    convert (hasDerivAt_const x ((1 / 2 : ℝ) : ℂ)).sub hid using 1
    · ext y
      simp [linearSaw]
    · norm_num
  · exact intervalIntegrable_const

theorem sawtooth_fourierCoeff_nonzero (n : ℤ) (hn : n ≠ 0) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun x : ℝ => (sawtooth x : ℂ)) n =
      1 / (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) := by
  have hcongr := fourierCoeffOn_congr_ae (show (0 : ℝ) < 1 by norm_num)
    sawtooth_ae_eq_linearSaw
  rw [congrFun hcongr n, coeff_linear n hn]

theorem sawtooth_fourierCoeff_zero :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (fun x : ℝ => (sawtooth x : ℂ)) 0 = 0 := by
  rw [fourierCoeffOn_eq_integral]
  simp
  rw [intervalIntegral.integral_ofReal, integral_sawtooth_zero]
  norm_num

end

end Erdos1002

end

-- Erdos1002.FiniteFacts
section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos1002

noncomputable section

theorem measurable_rotationSum (N : ℕ) : Measurable (rotationSum N) := by
  classical
  unfold rotationSum
  exact Finset.measurable_fun_sum (Finset.Icc 1 N) fun k _ =>
    sawtooth_measurable.comp (measurable_const.mul measurable_id)

theorem measurable_normalizedRotationSum (N : ℕ) :
    Measurable (normalizedRotationSum N) := by
  exact (measurable_rotationSum N).div_const _

end

end Erdos1002

end

-- Erdos1002.ProbabilityFoundations
section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Erdos1002

noncomputable section

def uniform01Measure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

instance uniform01Measure_isProbabilityMeasure :
    IsProbabilityMeasure uniform01Measure where
  measure_univ := by
    simp [uniform01Measure]

def uniform01 : ProbabilityMeasure ℝ :=
  ⟨uniform01Measure, inferInstance⟩

def rotationLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  uniform01.map (normalizedRotationSum N)

theorem cdf_rotationLaw_eq_distributionValue (N : ℕ) (c : ℝ) :
    ProbabilityTheory.cdf (rotationLaw N : Measure ℝ) c =
      distributionValue N c := by
  rw [ProbabilityTheory.cdf_eq_real]
  change ((uniform01Measure.map (normalizedRotationSum N)).real (Iic c)) = _
  rw [map_measureReal_apply
    (measurable_normalizedRotationSum N) measurableSet_Iic]
  rw [show uniform01Measure = volume.restrict (Ioo (0 : ℝ) 1) from rfl]
  rw [measureReal_restrict_apply' measurableSet_Ioo]
  unfold distributionValue
  congr 1
  ext α
  simp [and_comm]

def cauchyLimitStieltjes : StieltjesFunction ℝ where
  toFun := cauchyLimitCDF
  mono' := by
    intro a b hab
    unfold cauchyLimitCDF
    gcongr
  right_continuous' := by
    intro x
    apply Continuous.continuousWithinAt
    unfold cauchyLimitCDF
    fun_prop

theorem tendsto_cauchyLimitCDF_atTop :
    Tendsto cauchyLimitCDF atTop (nhds 1) := by
  have harg : Tendsto (fun c : ℝ ↦ (2 * Real.pi) * c) atTop atTop :=
    tendsto_id.const_mul_atTop (mul_pos (by positivity) Real.pi_pos)
  have hatan :
      Tendsto (fun c : ℝ ↦ Real.arctan ((2 * Real.pi) * c)) atTop
        (nhds (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp harg
  have hscaled :
      Tendsto (fun c : ℝ ↦ (1 / Real.pi) * Real.arctan ((2 * Real.pi) * c))
        atTop (nhds ((1 / Real.pi) * (Real.pi / 2))) :=
    hatan.const_mul (1 / Real.pi)
  have h := hscaled.const_add ((1 : ℝ) / 2)
  have hend :
      (1 : ℝ) / 2 + (1 / Real.pi) * (Real.pi / 2) = 1 := by
    field_simp [Real.pi_ne_zero]
    norm_num
  unfold cauchyLimitCDF
  simpa only [hend] using h

theorem tendsto_cauchyLimitCDF_atBot :
    Tendsto cauchyLimitCDF atBot (nhds 0) := by
  have harg : Tendsto (fun c : ℝ ↦ (2 * Real.pi) * c) atBot atBot :=
    tendsto_id.const_mul_atBot (mul_pos (by positivity) Real.pi_pos)
  have hatan :
      Tendsto (fun c : ℝ ↦ Real.arctan ((2 * Real.pi) * c)) atBot
        (nhds (-(Real.pi / 2))) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp harg
  have hscaled :
      Tendsto (fun c : ℝ ↦ (1 / Real.pi) * Real.arctan ((2 * Real.pi) * c))
        atBot (nhds ((1 / Real.pi) * (-(Real.pi / 2)))) :=
    hatan.const_mul (1 / Real.pi)
  have h := hscaled.const_add ((1 : ℝ) / 2)
  have hend :
      (1 : ℝ) / 2 + (1 / Real.pi) * (-(Real.pi / 2)) = 0 := by
    field_simp [Real.pi_ne_zero]
    norm_num
  unfold cauchyLimitCDF
  simpa only [hend] using h

def cauchyLimitMeasure : Measure ℝ :=
  cauchyLimitStieltjes.measure

instance cauchyLimitMeasure_isProbabilityMeasure :
    IsProbabilityMeasure cauchyLimitMeasure := by
  refine ⟨?_⟩
  simpa [cauchyLimitMeasure] using
    (cauchyLimitStieltjes.measure_univ tendsto_cauchyLimitCDF_atBot
      tendsto_cauchyLimitCDF_atTop)

def cauchyLimitProbability : ProbabilityMeasure ℝ :=
  ⟨cauchyLimitMeasure, inferInstance⟩

theorem cdf_cauchyLimitMeasure :
    ProbabilityTheory.cdf cauchyLimitMeasure = cauchyLimitStieltjes := by
  exact ProbabilityTheory.cdf_measure_stieltjesFunction cauchyLimitStieltjes
    tendsto_cauchyLimitCDF_atBot tendsto_cauchyLimitCDF_atTop

theorem cdf_cauchyLimitMeasure_apply (c : ℝ) :
    ProbabilityTheory.cdf cauchyLimitMeasure c = cauchyLimitCDF c := by
  rw [cdf_cauchyLimitMeasure]
  rfl

end

end Erdos1002

end

-- Erdos1002.GaussMeasure
section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Erdos1002

noncomputable section

def unitClamp (x : ℝ) : ℝ := max 0 (min x 1)

theorem unitClamp_nonneg (x : ℝ) : 0 ≤ unitClamp x := by
  exact le_max_left _ _

theorem unitClamp_mono : Monotone unitClamp := by
  intro x y hxy
  unfold unitClamp
  exact max_le_max_left 0 (min_le_min_right 1 hxy)

theorem unitClamp_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    unitClamp x = x := by
  simp [unitClamp, hx.1, hx.2]

theorem unitClamp_eq_zero_of_le {x : ℝ} (hx : x ≤ 0) :
    unitClamp x = 0 := by
  simp [unitClamp, hx]

theorem unitClamp_eq_one_of_le {x : ℝ} (hx : 1 ≤ x) :
    unitClamp x = 1 := by
  simp [unitClamp, hx]

def gaussCDF (x : ℝ) : ℝ :=
  Real.log (1 + unitClamp x) / Real.log 2

theorem continuous_gaussCDF : Continuous gaussCDF := by
  unfold gaussCDF
  have hc : Continuous (fun x : ℝ ↦ 1 + unitClamp x) := by
    unfold unitClamp
    fun_prop
  exact (hc.log (fun x ↦ ne_of_gt (by
    linarith [unitClamp_nonneg x]))).div_const _

theorem gaussCDF_mono : Monotone gaussCDF := by
  intro x y hxy
  have hclamp : unitClamp x ≤ unitClamp y := unitClamp_mono hxy
  have hxpos : 0 < 1 + unitClamp x := by
    linarith [unitClamp_nonneg x]
  have hypos : 0 < 1 + unitClamp y := by
    linarith [unitClamp_nonneg y]
  have hlog : Real.log (1 + unitClamp x) ≤
      Real.log (1 + unitClamp y) := by
    exact (Real.strictMonoOn_log.le_iff_le
      (a := 1 + unitClamp x) (b := 1 + unitClamp y) hxpos hypos).mpr
        (by linarith)
  exact (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

def gaussStieltjes : StieltjesFunction ℝ where
  toFun := gaussCDF
  mono' := gaussCDF_mono
  right_continuous' := fun _ ↦ continuous_gaussCDF.continuousWithinAt

theorem gaussCDF_eq_zero_of_le {x : ℝ} (hx : x ≤ 0) :
    gaussCDF x = 0 := by
  rw [gaussCDF, unitClamp_eq_zero_of_le hx]
  simp

theorem gaussCDF_eq_one_of_le {x : ℝ} (hx : 1 ≤ x) :
    gaussCDF x = 1 := by
  rw [gaussCDF, unitClamp_eq_one_of_le hx]
  norm_num

theorem tendsto_gaussCDF_atBot : Tendsto gaussCDF atBot (nhds 0) := by
  have h : gaussCDF =ᶠ[atBot] fun _ ↦ 0 := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact gaussCDF_eq_zero_of_le hx
  rw [tendsto_congr' h]
  exact tendsto_const_nhds

theorem tendsto_gaussCDF_atTop : Tendsto gaussCDF atTop (nhds 1) := by
  have h : gaussCDF =ᶠ[atTop] fun _ ↦ 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact gaussCDF_eq_one_of_le hx
  rw [tendsto_congr' h]
  exact tendsto_const_nhds

def gaussMeasure : Measure ℝ := gaussStieltjes.measure

instance gaussMeasure_isProbabilityMeasure : IsProbabilityMeasure gaussMeasure where
  measure_univ := by
    rw [gaussMeasure, gaussStieltjes.measure_univ
      tendsto_gaussCDF_atBot tendsto_gaussCDF_atTop]
    norm_num

theorem gaussMeasure_real_Ioc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Ioc a b) =
      (Real.log (1 + b) - Real.log (1 + a)) / Real.log 2 := by
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have hdiff : 0 ≤ gaussCDF b - gaussCDF a :=
    sub_nonneg.mpr (gaussCDF_mono hab)
  rw [measureReal_def, gaussMeasure, gaussStieltjes.measure_Ioc,
    show ((gaussStieltjes : ℝ → ℝ) b - (gaussStieltjes : ℝ → ℝ) a) =
      gaussCDF b - gaussCDF a by rfl,
    ENNReal.toReal_ofReal hdiff]
  rw [gaussCDF, gaussCDF, unitClamp_eq_of_mem_Icc haI,
    unitClamp_eq_of_mem_Icc hbI]
  ring

def firstDigitCylinder (q : ℕ) : Set ℝ :=
  Ioc (1 / ((q + 1 : ℕ) : ℝ)) (1 / (q : ℝ))

end

end Erdos1002

end

-- Erdos1002.GaussDynamics
section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Erdos1002

noncomputable section

def gaussMap (x : ℝ) : ℝ := Int.fract x⁻¹

def gaussFirstDigit (x : ℝ) : ℤ := ⌊x⁻¹⌋

def gaussInverseBranch (q : ℕ) (y : ℝ) : ℝ :=
  1 / ((q : ℝ) + y)

theorem measurable_gaussMap : Measurable gaussMap := by
  exact measurable_inv.fract

theorem continuousOn_gaussInverseBranch (q : ℕ) (hq : 0 < q) :
    ContinuousOn (gaussInverseBranch q) (Icc (0 : ℝ) 1) := by
  unfold gaussInverseBranch
  apply ContinuousOn.div continuousOn_const (continuous_const.add continuous_id).continuousOn
  intro y hy
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  change (q : ℝ) + y ≠ 0
  exact ne_of_gt (add_pos_of_pos_of_nonneg hqR hy.1)

theorem measurable_gaussInverseBranch (q : ℕ) :
    Measurable (gaussInverseBranch q) :=
  measurable_const.div (measurable_const.add measurable_id)

theorem gaussFirstDigit_eq_iff_mem_firstDigitCylinder
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (q : ℕ) (hq : 0 < q) :
    gaussFirstDigit x = (q : ℤ) ↔ x ∈ firstDigitCylinder q := by
  have hx0 : 0 < x := hx.1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1R : (0 : ℝ) < (q + 1 : ℕ) := by positivity
  rw [gaussFirstDigit, Int.floor_eq_iff, Int.cast_natCast, firstDigitCylinder, mem_Ioc,
    one_div_lt hq1R hx0, le_one_div hx0 hqR, Nat.cast_add, Nat.cast_one, one_div]
  exact and_comm

theorem firstDigitCylinder_subset_unit (q : ℕ) (hq : 0 < q) :
    firstDigitCylinder q ⊆ Ioc (0 : ℝ) 1 := by
  intro x hx
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq_one : (1 : ℝ) ≤ q := by exact_mod_cast hq
  constructor
  · exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((q + 1 : ℕ) : ℝ)) hx.1.le
  · exact hx.2.trans ((div_le_one hqR).2 hq_one)

theorem gaussInverseBranch_mem_firstDigitCylinder
    {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (q : ℕ) (hq : 0 < q) :
    gaussInverseBranch q y ∈ firstDigitCylinder q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) + y := add_pos_of_pos_of_nonneg hqR hy.1
  rw [gaussInverseBranch, firstDigitCylinder]
  constructor
  · apply one_div_lt_one_div_of_lt hden
    norm_num only [Nat.cast_add, Nat.cast_one]
    linarith [hy.2]
  · exact one_div_le_one_div_of_le hqR (le_add_of_nonneg_right hy.1)

theorem gaussMap_gaussInverseBranch
    {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (q : ℕ) (hq : 0 < q) :
    gaussMap (gaussInverseBranch q y) = y := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hden : (q : ℝ) + y ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg hqR hy.1)
  rw [gaussMap, gaussInverseBranch]
  simp only [one_div, inv_inv]
  rw [Int.fract_natCast_add]
  exact Int.fract_eq_self.mpr hy

theorem gaussInverseBranch_gaussMap
    {x : ℝ} {q : ℕ} (hq : 0 < q) (hx : x ∈ firstDigitCylinder q) :
    gaussInverseBranch q (gaussMap x) = x := by
  have hxunit := firstDigitCylinder_subset_unit q hq hx
  have hdigit :=
    (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxunit q hq).2 hx
  have hxne : x ≠ 0 := ne_of_gt hxunit.1
  change ⌊x⁻¹⌋ = (q : ℤ) at hdigit
  unfold gaussInverseBranch gaussMap
  rw [Int.fract, hdigit]
  norm_num only [Int.cast_natCast]
  field_simp
  ring

theorem gaussMap_preimage_inter_firstDigitCylinder
    (s : Set ℝ) (q : ℕ) (hq : 0 < q) :
    gaussMap ⁻¹' s ∩ firstDigitCylinder q =
      gaussInverseBranch q '' (s ∩ Ico (0 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨hxs, hxcyl⟩
    refine ⟨gaussMap x, ⟨hxs, Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    exact gaussInverseBranch_gaussMap hq hxcyl
  · rintro ⟨y, ⟨hys, hyunit⟩, rfl⟩
    exact ⟨by simpa [gaussMap_gaussInverseBranch hyunit q hq] using hys,
      gaussInverseBranch_mem_firstDigitCylinder hyunit q hq⟩

theorem strictAntiOn_gaussInverseBranch (q : ℕ) (hq : 0 < q) :
    StrictAntiOn (gaussInverseBranch q) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  unfold gaussInverseBranch
  apply one_div_lt_one_div_of_lt
  · exact add_pos_of_pos_of_nonneg hqR ha.1
  · linarith

theorem gaussInverseBranch_image_Ioc
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (q : ℕ) (hq : 0 < q) :
    gaussInverseBranch q '' Ioc a b =
      Ico (gaussInverseBranch q b) (gaussInverseBranch q a) := by
  have hanti := strictAntiOn_gaussInverseBranch q hq
  have hab_unit : Icc a b ⊆ Icc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨ha.trans hy.1, hy.2.trans hb.le⟩
  apply le_antisymm
  · exact (hanti.mono hab_unit).image_Ioc_subset
  · intro x hx
    have ha_unit : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb.le⟩
    have hb_unit : b ∈ Ico (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
    have hb_cyl := gaussInverseBranch_mem_firstDigitCylinder hb_unit q hq
    have hba : gaussInverseBranch q a ≤ gaussInverseBranch q 0 :=
      hanti.antitoneOn (by simp) ha_unit ha
    have hba' : gaussInverseBranch q a ≤ 1 / (q : ℝ) := by
      simpa [gaussInverseBranch] using hba
    have hxcyl : x ∈ firstDigitCylinder q := by
      rw [firstDigitCylinder] at hb_cyl ⊢
      constructor
      · exact hb_cyl.1.trans_le hx.1
      · exact hx.2.le.trans hba'
    let y := gaussMap x
    have hy_unit : y ∈ Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hy_unit_cc : y ∈ Icc (0 : ℝ) 1 := ⟨hy_unit.1, hy_unit.2.le⟩
    have hb_unit_cc : b ∈ Icc (0 : ℝ) 1 := ⟨hb_unit.1, hb_unit.2.le⟩
    have hbranch : gaussInverseBranch q y = x :=
      gaussInverseBranch_gaussMap hq hxcyl
    refine ⟨y, ?_, hbranch⟩
    constructor
    · by_contra hay
      have hya : y ≤ a := le_of_not_gt hay
      have hle : gaussInverseBranch q a ≤ gaussInverseBranch q y :=
        hanti.antitoneOn hy_unit_cc ha_unit hya
      rw [hbranch] at hle
      exact (not_le_of_gt hx.2) hle
    · by_contra hyb
      have hby : b < y := lt_of_not_ge hyb
      have hlt : gaussInverseBranch q y < gaussInverseBranch q b :=
        hanti hb_unit_cc hy_unit_cc hby
      rw [hbranch] at hlt
      exact (not_lt_of_ge hx.1) hlt

theorem gaussInverseBranch_image_Icc_zero
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (q : ℕ) (hq : 0 < q) :
    gaussInverseBranch q '' Icc (0 : ℝ) b =
      Icc (gaussInverseBranch q b) (gaussInverseBranch q 0) := by
  have hle : gaussInverseBranch q b ≤ gaussInverseBranch q 0 := by
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    simpa [gaussInverseBranch] using
      (one_div_le_one_div_of_le hqR (le_add_of_nonneg_right hb0))
  rw [← Ioc_insert_left hb0, Set.image_insert_eq,
    gaussInverseBranch_image_Ioc (a := 0) (b := b) (by positivity) hb0 hb1 q hq,
    Ico_insert_right hle]

theorem pairwise_disjoint_firstDigitCylinder :
    Pairwise fun m n : ℕ =>
      Disjoint (firstDigitCylinder (m + 1)) (firstDigitCylinder (n + 1)) := by
  intro m n hmn
  apply Set.disjoint_left.2
  intro x hxm hxn
  have hxm_unit := firstDigitCylinder_subset_unit (m + 1) (by omega) hxm
  have hdm :=
    (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxm_unit (m + 1) (by omega)).2 hxm
  have hdn :=
    (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxm_unit (n + 1) (by omega)).2 hxn
  apply hmn
  exact Nat.add_right_cancel (by exact_mod_cast hdm.symm.trans hdn)

theorem iUnion_firstDigitCylinder :
    (⋃ n : ℕ, firstDigitCylinder (n + 1)) = Ioc (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro hx
    rcases Set.mem_iUnion.1 hx with ⟨n, hn⟩
    exact firstDigitCylinder_subset_unit (n + 1) (by omega) hn
  · intro hx
    have hxinv : (1 : ℝ) ≤ x⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hx.1]
      simpa only [inv_one] using hx.2
    have hz1 : (1 : ℤ) ≤ ⌊x⁻¹⌋ := by
      apply Int.le_floor.mpr
      simpa only [Int.cast_one] using hxinv
    have hz0 : (0 : ℤ) ≤ ⌊x⁻¹⌋ := zero_le_one.trans hz1
    let k : ℕ := ⌊x⁻¹⌋.toNat
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hkcast : (k : ℤ) = ⌊x⁻¹⌋ := Int.toNat_of_nonneg hz0
    apply Set.mem_iUnion.2
    refine ⟨k - 1, ?_⟩
    have hksucc : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    rw [hksucc]
    apply (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hx k (by omega)).1
    exact hkcast.symm

theorem gaussMap_preimage_inter_unit (s : Set ℝ) :
    gaussMap ⁻¹' s ∩ Ioc (0 : ℝ) 1 =
      ⋃ n : ℕ, gaussInverseBranch (n + 1) '' (s ∩ Ico (0 : ℝ) 1) := by
  rw [← iUnion_firstDigitCylinder, inter_iUnion]
  congr 1
  funext n
  exact gaussMap_preimage_inter_firstDigitCylinder s (n + 1) (by omega)

theorem gaussMap_preimage_Iic_inter_unit
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    gaussMap ⁻¹' Iic b ∩ Ioc (0 : ℝ) 1 =
      ⋃ n : ℕ, Icc (gaussInverseBranch (n + 1) b)
        (gaussInverseBranch (n + 1) 0) := by
  rw [gaussMap_preimage_inter_unit]
  have hinter : Iic b ∩ Ico (0 : ℝ) 1 = Icc 0 b := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]
    constructor
    · rintro ⟨hyb, hy0, -⟩
      exact ⟨hy0, hyb⟩
    · rintro ⟨hy0, hyb⟩
      exact ⟨hyb, hy0, hyb.trans_lt hb1⟩
  rw [hinter]
  congr 1
  funext n
  exact gaussInverseBranch_image_Icc_zero hb0 hb1 (n + 1) (by omega)

theorem gaussLog_telescope (b : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      ((Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) -
       (Real.log ((k : ℝ) + b + 2) - Real.log ((k : ℝ) + b + 1)))) =
      (Real.log ((n : ℝ) + 1) - Real.log 1) -
       (Real.log ((n : ℝ) + b + 1) - Real.log (b + 1)) := by
  rw [Finset.sum_sub_distrib]
  have h₁ := Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + 1)) n
  have h₂ := Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + b + 1)) n
  have h₁' : (∑ k ∈ Finset.range n,
      (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1))) =
      Real.log ((n : ℝ) + 1) - Real.log 1 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_assoc, add_comm, add_left_comm,
      one_add_one_eq_two, zero_add] using h₁
  have h₂' : (∑ k ∈ Finset.range n,
      (Real.log ((k : ℝ) + b + 2) - Real.log ((k : ℝ) + b + 1))) =
      Real.log ((n : ℝ) + b + 1) - Real.log (b + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_assoc, add_comm, add_left_comm,
      one_add_one_eq_two, zero_add] using h₂
  rw [h₁', h₂']

theorem gaussMeasure_singleton (x : ℝ) : gaussMeasure {x} = 0 := by
  rw [gaussMeasure, gaussStieltjes.measure_singleton]
  have hleft : Function.leftLim gaussCDF x = gaussCDF x :=
    continuous_gaussCDF.continuousAt.continuousWithinAt.leftLim_eq
  change ENNReal.ofReal (gaussCDF x - Function.leftLim gaussCDF x) = 0
  rw [hleft, sub_self, ENNReal.ofReal_zero]

theorem gaussMeasure_real_Icc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Icc a b) =
      (Real.log (1 + b) - Real.log (1 + a)) / Real.log 2 := by
  have hd : Disjoint ({a} : Set ℝ) (Ioc a b) := disjoint_singleton_left.2 (by simp)
  rw [← insert_left_Ioc hab, insert_eq, measureReal_union hd measurableSet_Ioc]
  rw [measureReal_def, gaussMeasure_singleton, ENNReal.toReal_zero, zero_add]
  exact gaussMeasure_real_Ioc ha hab hb

theorem gaussMeasure_real_inverseBranch_Icc
    {b : ℝ} (hb0 : 0 ≤ b) (q : ℕ) (hq : 0 < q) :
    gaussMeasure.real
        (Icc (gaussInverseBranch q b) (gaussInverseBranch q 0)) =
      ((Real.log ((q : ℝ) + 1) - Real.log (q : ℝ)) -
        (Real.log ((q : ℝ) + b + 1) - Real.log ((q : ℝ) + b))) /
        Real.log 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqb : 0 < (q : ℝ) + b := add_pos_of_pos_of_nonneg hqR hb0
  have habr : gaussInverseBranch q b ≤ gaussInverseBranch q 0 := by
    simpa [gaussInverseBranch] using
      (one_div_le_one_div_of_le hqR (le_add_of_nonneg_right hb0))
  rw [gaussMeasure_real_Icc (by simp [gaussInverseBranch, hqb.le]) habr (by
    simp only [gaussInverseBranch, add_zero]
    exact (div_le_one hqR).2 (by exact_mod_cast hq))]
  have h₁ : 1 + gaussInverseBranch q 0 = ((q : ℝ) + 1) / (q : ℝ) := by
    simp only [gaussInverseBranch, add_zero]
    field_simp
  have h₂ : 1 + gaussInverseBranch q b =
      ((q : ℝ) + b + 1) / ((q : ℝ) + b) := by
    unfold gaussInverseBranch
    field_simp
  rw [h₁, h₂, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity)]

private theorem inverseBranch_Icc_subset_firstDigitCylinder
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (q : ℕ) (hq : 0 < q) :
    Icc (gaussInverseBranch q b) (gaussInverseBranch q 0) ⊆
      firstDigitCylinder q := by
  intro x hx
  have hbmem : b ∈ Ico (0 : ℝ) 1 := ⟨hb0, hb1⟩
  have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := by simp
  have hbcyl := gaussInverseBranch_mem_firstDigitCylinder hbmem q hq
  have h0cyl := gaussInverseBranch_mem_firstDigitCylinder h0mem q hq
  rw [firstDigitCylinder] at hbcyl h0cyl ⊢
  exact ⟨hbcyl.1.trans_le hx.1, hx.2.trans h0cyl.2⟩

private theorem pairwise_disjoint_inverseBranch_Icc
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Pairwise fun m n : ℕ => Disjoint
      (Icc (gaussInverseBranch (m + 1) b) (gaussInverseBranch (m + 1) 0))
      (Icc (gaussInverseBranch (n + 1) b) (gaussInverseBranch (n + 1) 0)) := by
  intro m n hmn
  exact (pairwise_disjoint_firstDigitCylinder hmn).mono
    (inverseBranch_Icc_subset_firstDigitCylinder hb0 hb1 (m + 1) (by omega))
    (inverseBranch_Icc_subset_firstDigitCylinder hb0 hb1 (n + 1) (by omega))

theorem gaussMeasure_real_preimage_Iic_inter_unit
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    gaussMeasure.real (gaussMap ⁻¹' Iic b ∩ Ioc (0 : ℝ) 1) =
      ∑' n : ℕ, gaussMeasure.real
        (Icc (gaussInverseBranch (n + 1) b) (gaussInverseBranch (n + 1) 0)) := by
  rw [gaussMap_preimage_Iic_inter_unit hb0 hb1, measureReal_def,
    measure_iUnion (pairwise_disjoint_inverseBranch_Icc hb0 hb1)
      (fun _ => measurableSet_Icc), ENNReal.tsum_toReal_eq (fun _ => by finiteness)]
  rfl

theorem gaussMeasure_real_preimage_Iic_inter_unit_eq
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    gaussMeasure.real (gaussMap ⁻¹' Iic b ∩ Ioc (0 : ℝ) 1) =
      Real.log (1 + b) / Real.log 2 := by
  rw [gaussMeasure_real_preimage_Iic_inter_unit hb0 hb1]
  have hsum : HasSum (fun n : ℕ => gaussMeasure.real
      (Icc (gaussInverseBranch (n + 1) b) (gaussInverseBranch (n + 1) 0)))
      (Real.log (1 + b) / Real.log 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => measureReal_nonneg)]
    have hpartial (n : ℕ) :
        (∑ k ∈ Finset.range n, gaussMeasure.real
          (Icc (gaussInverseBranch (k + 1) b) (gaussInverseBranch (k + 1) 0))) =
        ((Real.log ((n : ℝ) + 1) - Real.log 1) -
          (Real.log ((n : ℝ) + b + 1) - Real.log (b + 1))) / Real.log 2 := by
      calc
        _ = ∑ k ∈ Finset.range n,
            (((Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k + 1 : ℕ) : ℝ)) -
              (Real.log (((k + 1 : ℕ) : ℝ) + b + 1) -
                Real.log (((k + 1 : ℕ) : ℝ) + b))) / Real.log 2) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact gaussMeasure_real_inverseBranch_Icc hb0 (k + 1) (by omega)
        _ = _ := by
          rw [← Finset.sum_div]
          congr 1
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm,
            one_add_one_eq_two] using gaussLog_telescope b n
    simp_rw [hpartial]
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hlog := (Real.tendsto_log_comp_add_sub_log b).comp hn
    have hmain : Tendsto (fun n : ℕ =>
        ((Real.log ((n : ℝ) + 1) - Real.log 1) -
          (Real.log ((n : ℝ) + b + 1) - Real.log (b + 1))))
        atTop (𝓝 (Real.log (1 + b))) := by
      convert hlog.neg.add_const (Real.log (b + 1)) using 1
      · funext n
        simp only [Function.comp_apply, Real.log_one, sub_zero]
        ring_nf
      · simp [add_comm]
    exact hmain.div_const (Real.log 2)
  exact hsum.tsum_eq

theorem gaussMeasure_unit : gaussMeasure (Ioc (0 : ℝ) 1) = 1 := by
  have hreal := gaussMeasure_real_Ioc (a := 0) (b := 1)
    (by positivity) (by norm_num) (by norm_num)
  rw [measureReal_def] at hreal
  norm_num at hreal
  exact (ENNReal.toReal_eq_one_iff _).mp hreal

theorem gaussMeasure_unit_ae : ∀ᵐ x ∂gaussMeasure, x ∈ Ioc (0 : ℝ) 1 :=
  (mem_ae_iff_prob_eq_one measurableSet_Ioc).2 gaussMeasure_unit

theorem gaussCDF_nonneg (x : ℝ) : 0 ≤ gaussCDF x := by
  unfold gaussCDF
  exact div_nonneg (Real.log_nonneg (by linarith [unitClamp_nonneg x]))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

theorem gaussMeasure_real_Iic_eq_gaussCDF (x : ℝ) :
    gaussMeasure.real (Iic x) = gaussCDF x := by
  rw [measureReal_def, gaussMeasure,
    gaussStieltjes.measure_Iic tendsto_gaussCDF_atBot]
  change (ENNReal.ofReal (gaussCDF x - 0)).toReal = gaussCDF x
  rw [sub_zero, ENNReal.toReal_ofReal (gaussCDF_nonneg x)]

theorem gaussMeasure_real_preimage_Iic_eq_gaussCDF (b : ℝ) :
    gaussMeasure.real (gaussMap ⁻¹' Iic b) = gaussCDF b := by
  rcases lt_trichotomy b 0 with hbneg | hbzero | hbpos
  · have hempty : gaussMap ⁻¹' Iic b = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, gaussMap]
      exact not_le_of_gt (hbneg.trans_le (Int.fract_nonneg x⁻¹))
    rw [hempty, measureReal_empty, gaussCDF_eq_zero_of_le hbneg.le]
  · subst b
    have hrestrict := gaussMeasure_real_preimage_Iic_inter_unit_eq
      (b := 0) (by positivity) (by norm_num)
    have hinter : gaussMeasure (gaussMap ⁻¹' Iic 0 ∩ Ioc (0 : ℝ) 1) =
        gaussMeasure (gaussMap ⁻¹' Iic 0) := by
      simpa [inter_comm] using
        (Measure.measure_inter_eq_of_ae (s := gaussMap ⁻¹' Iic 0) gaussMeasure_unit_ae)
    rw [measureReal_def, hinter] at hrestrict
    rw [measureReal_def, gaussCDF,
      unitClamp_eq_of_mem_Icc (by norm_num : (0 : ℝ) ∈ Icc 0 1)]
    simpa using hrestrict
  · by_cases hb1 : b < 1
    · have hrestrict := gaussMeasure_real_preimage_Iic_inter_unit_eq hbpos.le hb1
      have hinter : gaussMeasure (gaussMap ⁻¹' Iic b ∩ Ioc (0 : ℝ) 1) =
          gaussMeasure (gaussMap ⁻¹' Iic b) := by
        simpa [inter_comm] using
          (Measure.measure_inter_eq_of_ae (s := gaussMap ⁻¹' Iic b) gaussMeasure_unit_ae)
      rw [measureReal_def, hinter] at hrestrict
      rw [measureReal_def, gaussCDF,
        unitClamp_eq_of_mem_Icc ⟨hbpos.le, hb1.le⟩]
      exact hrestrict
    · have hb1' : 1 ≤ b := le_of_not_gt hb1
      have huniv : gaussMap ⁻¹' Iic b = Set.univ := by
        ext x
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact (Int.fract_lt_one x⁻¹).le.trans hb1'
      rw [huniv, gaussCDF_eq_one_of_le hb1']
      exact probReal_univ

theorem map_gaussMap_gaussMeasure :
    Measure.map gaussMap gaussMeasure = gaussMeasure := by
  apply Measure.ext_of_Iic
  intro b
  rw [Measure.map_apply measurable_gaussMap measurableSet_Iic]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  change gaussMeasure.real (gaussMap ⁻¹' Iic b) = gaussMeasure.real (Iic b)
  rw [gaussMeasure_real_preimage_Iic_eq_gaussCDF,
    gaussMeasure_real_Iic_eq_gaussCDF]

end

end Erdos1002

end

-- Erdos1002.GaussLebesgueTransfer
section

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval

namespace Erdos1002

noncomputable section

def gaussDensityReal (x : ℝ) : ℝ :=
  1 / (Real.log 2 * (1 + x))

def gaussDensityCore (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussDensityReal x)

def gaussDensity (x : ℝ) : ℝ≥0∞ :=
  (Ioc (0 : ℝ) 1).indicator gaussDensityCore x

def lebesgueOverGaussDensityReal (x : ℝ) : ℝ :=
  Real.log 2 * (1 + x)

def lebesgueOverGaussDensity (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lebesgueOverGaussDensityReal x)

theorem measurable_gaussDensityReal : Measurable gaussDensityReal := by
  unfold gaussDensityReal
  fun_prop

theorem measurable_gaussDensity : Measurable gaussDensity := by
  unfold gaussDensity gaussDensityCore
  exact measurable_gaussDensityReal.ennreal_ofReal.indicator measurableSet_Ioc

theorem continuous_lebesgueOverGaussDensityReal :
    Continuous lebesgueOverGaussDensityReal := by
  unfold lebesgueOverGaussDensityReal
  fun_prop

theorem measurable_lebesgueOverGaussDensityReal :
    Measurable lebesgueOverGaussDensityReal :=
  continuous_lebesgueOverGaussDensityReal.measurable

theorem measurable_lebesgueOverGaussDensity :
    Measurable lebesgueOverGaussDensity := by
  exact measurable_lebesgueOverGaussDensityReal.ennreal_ofReal

theorem lebesgueOverGaussDensityReal_bounds {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.log 2 ≤ lebesgueOverGaussDensityReal x ∧
      lebesgueOverGaussDensityReal x ≤ 2 * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold lebesgueOverGaussDensityReal
  constructor <;> nlinarith [hx.1, hx.2]

theorem gaussDensityReal_nonneg_on_unit {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : 0 ≤ gaussDensityReal x := by
  unfold gaussDensityReal
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < Real.log 2 * (1 + x) := mul_pos hlog (by linarith [hx.1])
  exact (one_div_nonneg.mpr hden.le)

private theorem integral_gaussDensityReal_Ioc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in a..b, gaussDensityReal x =
      (Real.log (1 + b) - Real.log (1 + a)) / Real.log 2 := by
  unfold gaussDensityReal
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  calc
    ∫ x in a..b, 1 / (Real.log 2 * (1 + x))
        = (Real.log 2)⁻¹ * ∫ x in a..b, (1 + x)⁻¹ := by
            rw [← intervalIntegral.integral_const_mul]
            apply intervalIntegral.integral_congr
            intro x _
            field_simp
    _ = (Real.log 2)⁻¹ *
        (Real.log (1 + b) - Real.log (1 + a)) := by
          rw [intervalIntegral.integral_comp_add_left,
            integral_inv_of_pos]
          · rw [Real.log_div (ne_of_gt (by linarith))
              (ne_of_gt (by linarith))]
          · linarith
          · linarith
    _ = (Real.log (1 + b) - Real.log (1 + a)) / Real.log 2 := by
          field_simp

private theorem intervalIntegrable_gaussDensityReal {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable gaussDensityReal volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold gaussDensityReal
  have hxpos : 0 < 1 + x := by linarith [ha, hx.1]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : Real.log 2 * (1 + x) ≠ 0 := ne_of_gt (mul_pos hlog hxpos)
  exact continuousAt_const.div
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) hden

private theorem lintegral_gaussDensityCore_Ioc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫⁻ x in Ioc a b, gaussDensityCore x ∂volume =
      ENNReal.ofReal
        ((Real.log (1 + b) - Real.log (1 + a)) / Real.log 2) := by
  have hint : IntegrableOn gaussDensityReal (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegrable_gaussDensityReal ha hab)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc a b)] gaussDensityReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply gaussDensityReal_nonneg_on_unit
    exact ⟨ha.trans_lt hx.1, hx.2.trans hb⟩
  unfold gaussDensityCore
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ← intervalIntegral.integral_of_le hab,
    integral_gaussDensityReal_Ioc ha hab]

private theorem gaussMeasure_Iic_eq_ofReal_gaussCDF (x : ℝ) :
    gaussMeasure (Iic x) = ENNReal.ofReal (gaussCDF x) := by
  rw [gaussMeasure, gaussStieltjes.measure_Iic tendsto_gaussCDF_atBot]
  change ENNReal.ofReal (gaussCDF x - 0) = ENNReal.ofReal (gaussCDF x)
  simp

theorem gaussMeasure_eq_volume_withDensity :
    gaussMeasure = volume.withDensity gaussDensity := by
  rw [show volume.withDensity gaussDensity =
      (volume.restrict (Ioc (0 : ℝ) 1)).withDensity gaussDensityCore by
    exact MeasureTheory.withDensity_indicator measurableSet_Ioc gaussDensityCore]
  apply Measure.ext_of_Iic
  intro x
  rw [gaussMeasure_Iic_eq_ofReal_gaussCDF,
    MeasureTheory.withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hinter : Iic x ∩ Ioc (0 : ℝ) 1 = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      intro hy
      linarith
    rw [hinter, Measure.restrict_empty, lintegral_zero_measure,
      gaussCDF_eq_zero_of_le hx.le, ENNReal.ofReal_zero]
  · have hinter : Iic (0 : ℝ) ∩ Ioc (0 : ℝ) 1 = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      intro hy
      exact (not_lt_of_ge hy.1) hy.2.1
    rw [hinter, Measure.restrict_empty, lintegral_zero_measure,
      gaussCDF_eq_zero_of_le (le_refl 0), ENNReal.ofReal_zero]
  · by_cases hx1 : x < 1
    · have hinter : Iic x ∩ Ioc (0 : ℝ) 1 = Ioc 0 x := by
        ext y
        simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        constructor
        · intro hy
          exact ⟨hy.2.1, hy.1⟩
        · intro hy
          exact ⟨hy.2, hy.1, (hy.2.trans_lt hx1).le⟩
      rw [hinter, lintegral_gaussDensityCore_Ioc (a := 0) (b := x)
        (by norm_num) hx.le hx1.le]
      unfold gaussCDF
      rw [unitClamp_eq_of_mem_Icc ⟨hx.le, hx1.le⟩]
      simp
    · have hx1' : 1 ≤ x := le_of_not_gt hx1
      have hinter : Iic x ∩ Ioc (0 : ℝ) 1 = Ioc 0 1 := by
        ext y
        simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        constructor
        · exact fun hy ↦ hy.2
        · intro hy
          exact ⟨hy.2.trans hx1', hy⟩
      rw [hinter, lintegral_gaussDensityCore_Ioc (a := 0) (b := 1)
        (by norm_num) (by norm_num) (by norm_num), gaussCDF_eq_one_of_le hx1']
      norm_num

theorem gaussDensity_eq_ofReal_on_unit {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    gaussDensity x = ENNReal.ofReal (1 / (Real.log 2 * (1 + x))) := by
  simp [gaussDensity, gaussDensityCore, gaussDensityReal, hx]

private theorem gaussDensity_mul_lebesgueOverGaussDensity :
    gaussDensity * lebesgueOverGaussDensity =
      (Ioc (0 : ℝ) 1).indicator 1 := by
  funext x
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simp only [Pi.mul_apply, gaussDensity, indicator_of_mem hx,
      gaussDensityCore, lebesgueOverGaussDensity]
    rw [← ENNReal.ofReal_mul (gaussDensityReal_nonneg_on_unit hx)]
    have hprod :
        gaussDensityReal x * lebesgueOverGaussDensityReal x = 1 := by
      unfold gaussDensityReal lebesgueOverGaussDensityReal
      have hxp : 1 + x ≠ 0 := ne_of_gt (by linarith [hx.1])
      field_simp [hxp]
    rw [hprod]
    simp
  · simp [gaussDensity, hx]

theorem gaussMeasure_withDensity_lebesgueOverGaussDensity :
    gaussMeasure.withDensity lebesgueOverGaussDensity =
      volume.restrict (Ioc (0 : ℝ) 1) := by
  calc
    gaussMeasure.withDensity lebesgueOverGaussDensity =
        (volume.withDensity gaussDensity).withDensity
          lebesgueOverGaussDensity := by
            rw [gaussMeasure_eq_volume_withDensity]
    _ = volume.withDensity
        (gaussDensity * lebesgueOverGaussDensity) := by
          exact (MeasureTheory.withDensity_mul volume measurable_gaussDensity
            measurable_lebesgueOverGaussDensity).symm
    _ = volume.withDensity ((Ioc (0 : ℝ) 1).indicator 1) := by
          rw [gaussDensity_mul_lebesgueOverGaussDensity]
    _ = volume.restrict (Ioc (0 : ℝ) 1) := by
          exact MeasureTheory.withDensity_indicator_one measurableSet_Ioc

def gaussLebesguePrefixWeight (x : ℝ) : ℝ :=
  lebesgueOverGaussDensityReal x

theorem measurable_gaussLebesguePrefixWeight :
    Measurable gaussLebesguePrefixWeight :=
  measurable_lebesgueOverGaussDensityReal

theorem gaussLebesguePrefixWeight_bounds {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.log 2 ≤ gaussLebesguePrefixWeight x ∧
      gaussLebesguePrefixWeight x ≤ 2 * Real.log 2 := by
  simpa [gaussLebesguePrefixWeight] using
    lebesgueOverGaussDensityReal_bounds hx

end

end Erdos1002

end

-- Erdos1002.GaussPrefixApproximation
section

open Set

namespace Erdos1002

noncomputable section

theorem abs_gaussLebesguePrefixWeight_sub
    (x y : ℝ) :
    |gaussLebesguePrefixWeight x - gaussLebesguePrefixWeight y| =
      Real.log 2 * |x - y| := by
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  unfold gaussLebesguePrefixWeight lebesgueOverGaussDensityReal
  rw [show Real.log 2 * (1 + x) - Real.log 2 * (1 + y) =
      Real.log 2 * (x - y) by ring,
    abs_mul, abs_of_nonneg hlog]

theorem abs_gaussLebesguePrefixWeight_sub_le_of_dist
    {x y d : ℝ} (hxy : dist x y ≤ d) :
    |gaussLebesguePrefixWeight x - gaussLebesguePrefixWeight y| ≤
      Real.log 2 * d := by
  rw [abs_gaussLebesguePrefixWeight_sub]
  rw [Real.dist_eq] at hxy
  exact mul_le_mul_of_nonneg_left hxy (Real.log_pos (by norm_num)).le

end

end Erdos1002

end

-- Erdos1002.GaussCylinderContraction
section

open Filter Set
open scoped Topology

namespace Erdos1002

noncomputable section

def gaussInverseWord : List ℕ → ℝ → ℝ
  | [], x => x
  | q :: qs, x => gaussInverseBranch q (gaussInverseWord qs x)

def gaussWordPairDepth : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | _ :: _ :: qs => gaussWordPairDepth qs + 1

theorem gaussWordPairDepth_eq_length_div_two (qs : List ℕ) :
    gaussWordPairDepth qs = qs.length / 2 := by
  induction qs using List.twoStepInduction with
  | nil => simp [gaussWordPairDepth]
  | singleton q => simp [gaussWordPairDepth]
  | cons_cons q r qs ih =>
      simp only [gaussWordPairDepth, List.length_cons, ih]
      omega

theorem abs_gaussInverseBranch_sub
    (q : ℕ) (hq : 0 < q) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |gaussInverseBranch q x - gaussInverseBranch q y| =
      |x - y| / (((q : ℝ) + x) * ((q : ℝ) + y)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hxden : 0 < (q : ℝ) + x := add_pos_of_pos_of_nonneg hqR hx
  have hyden : 0 < (q : ℝ) + y := add_pos_of_pos_of_nonneg hqR hy
  unfold gaussInverseBranch
  rw [show 1 / ((q : ℝ) + x) - 1 / ((q : ℝ) + y) =
      (y - x) / (((q : ℝ) + x) * ((q : ℝ) + y)) by
        field_simp
        ring,
    abs_div, abs_mul, abs_of_pos hxden, abs_of_pos hyden,
    abs_sub_comm]

theorem gaussInverseBranch_mem_Icc
    (q : ℕ) (hq : 0 < q) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    gaussInverseBranch q x ∈ Icc (0 : ℝ) 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold gaussInverseBranch
  constructor
  · exact (one_div_pos.mpr (add_pos_of_pos_of_nonneg hqR hx.1)).le
  · apply (div_le_one (add_pos_of_pos_of_nonneg hqR hx.1)).2
    exact hqOne.trans (le_add_of_nonneg_right hx.1)

theorem dist_gaussInverseBranch_le
    (q : ℕ) (hq : 0 < q) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    dist (gaussInverseBranch q x) (gaussInverseBranch q y) ≤ dist x y := by
  rw [Real.dist_eq, Real.dist_eq,
    abs_gaussInverseBranch_sub q hq hx.1 hy.1]
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : 1 ≤ ((q : ℝ) + x) * ((q : ℝ) + y) := by
    nlinarith [hx.1, hy.1]
  exact div_le_self (abs_nonneg _) hden

theorem dist_gaussInverseBranch_pair_le
    (q r : ℕ) (hq : 0 < q) (hr : 0 < r) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    dist (gaussInverseBranch q (gaussInverseBranch r x))
        (gaussInverseBranch q (gaussInverseBranch r y)) ≤
      (1 / 4 : ℝ) * dist x y := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hqx : 0 < (q : ℝ) * ((r : ℝ) + x) + 1 := by
    nlinarith [hx.1]
  have hqy : 0 < (q : ℝ) * ((r : ℝ) + y) + 1 := by
    nlinarith [hy.1]
  rw [Real.dist_eq, Real.dist_eq]
  unfold gaussInverseBranch
  rw [show 1 / ((q : ℝ) + 1 / ((r : ℝ) + x)) -
      1 / ((q : ℝ) + 1 / ((r : ℝ) + y)) =
      (x - y) /
        (((q : ℝ) * ((r : ℝ) + x) + 1) *
          ((q : ℝ) * ((r : ℝ) + y) + 1)) by
        have hxden : (r : ℝ) + x ≠ 0 := ne_of_gt (by nlinarith [hx.1])
        have hyden : (r : ℝ) + y ≠ 0 := ne_of_gt (by nlinarith [hy.1])
        field_simp
        ring,
    abs_div, abs_mul, abs_of_pos hqx, abs_of_pos hqy]
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hrOne : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hden :
      4 ≤ ((q : ℝ) * ((r : ℝ) + x) + 1) *
        ((q : ℝ) * ((r : ℝ) + y) + 1) := by
    have hrx : (1 : ℝ) ≤ (r : ℝ) + x :=
      hrOne.trans (le_add_of_nonneg_right hx.1)
    have hry : (1 : ℝ) ≤ (r : ℝ) + y :=
      hrOne.trans (le_add_of_nonneg_right hy.1)
    have hfacx : (2 : ℝ) ≤ (q : ℝ) * ((r : ℝ) + x) + 1 := by
      have := one_le_mul_of_one_le_of_one_le hqOne hrx
      linarith
    have hfacy : (2 : ℝ) ≤ (q : ℝ) * ((r : ℝ) + y) + 1 := by
      have := one_le_mul_of_one_le_of_one_le hqOne hry
      linarith
    nlinarith [mul_nonneg
      (sub_nonneg.mpr hfacx) (sub_nonneg.mpr hfacy)]
  have hnonneg : 0 ≤ |x - y| := abs_nonneg _
  calc
    |x - y| /
        (((q : ℝ) * ((r : ℝ) + x) + 1) *
          ((q : ℝ) * ((r : ℝ) + y) + 1))
        ≤ |x - y| / 4 := div_le_div_of_nonneg_left hnonneg (by positivity) hden
    _ = (1 / 4 : ℝ) * |x - y| := by ring

theorem gaussInverseWord_mem_Icc
    {qs : List ℕ} (hpos : ∀ q ∈ qs, 0 < q)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    gaussInverseWord qs x ∈ Icc (0 : ℝ) 1 := by
  induction qs with
  | nil => simpa [gaussInverseWord] using hx
  | cons q qs ih =>
      simp only [gaussInverseWord]
      apply gaussInverseBranch_mem_Icc q (hpos q (by simp))
      apply ih
      intro r hr
      exact hpos r (by simp [hr])

theorem dist_gaussInverseWord_le
    {qs : List ℕ} (hpos : ∀ q ∈ qs, 0 < q)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    dist (gaussInverseWord qs x) (gaussInverseWord qs y) ≤
      (1 / 4 : ℝ) ^ gaussWordPairDepth qs * dist x y := by
  induction qs using List.twoStepInduction generalizing x y with
  | nil => simp [gaussInverseWord, gaussWordPairDepth]
  | singleton q =>
      simpa [gaussInverseWord, gaussWordPairDepth] using
        dist_gaussInverseBranch_le q (hpos q (by simp)) hx hy
  | cons_cons q r qs ih =>
      have hq : 0 < q := hpos q (by simp)
      have hr : 0 < r := hpos r (by simp)
      have htail : ∀ s ∈ qs, 0 < s := by
        intro s hs
        exact hpos s (by simp [hs])
      have hxi := gaussInverseWord_mem_Icc htail hx
      have hyi := gaussInverseWord_mem_Icc htail hy
      calc
        dist (gaussInverseWord (q :: r :: qs) x)
            (gaussInverseWord (q :: r :: qs) y)
            ≤ (1 / 4 : ℝ) *
                dist (gaussInverseWord qs x) (gaussInverseWord qs y) := by
              simpa only [gaussInverseWord] using
                dist_gaussInverseBranch_pair_le q r hq hr hxi hyi
        _ ≤ (1 / 4 : ℝ) *
              ((1 / 4 : ℝ) ^ gaussWordPairDepth qs * dist x y) :=
            mul_le_mul_of_nonneg_left (ih htail hx hy) (by positivity)
        _ = (1 / 4 : ℝ) ^ gaussWordPairDepth (q :: r :: qs) * dist x y := by
            simp only [gaussWordPairDepth, pow_succ]
            ring

theorem dist_gaussInverseWord_le_length
    {qs : List ℕ} (hpos : ∀ q ∈ qs, 0 < q)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    dist (gaussInverseWord qs x) (gaussInverseWord qs y) ≤
      (1 / 4 : ℝ) ^ (qs.length / 2) * dist x y := by
  rw [← gaussWordPairDepth_eq_length_div_two]
  exact dist_gaussInverseWord_le hpos hx hy

def closedGaussPrefixCylinder (qs : List ℕ) : Set ℝ :=
  gaussInverseWord qs '' Icc (0 : ℝ) 1

theorem closedGaussPrefixCylinder_subset_unit
    {qs : List ℕ} (hpos : ∀ q ∈ qs, 0 < q) :
    closedGaussPrefixCylinder qs ⊆ Icc (0 : ℝ) 1 := by
  rintro z ⟨x, hx, rfl⟩
  exact gaussInverseWord_mem_Icc hpos hx

theorem dist_le_of_mem_closedGaussPrefixCylinder
    {qs : List ℕ} (hpos : ∀ q ∈ qs, 0 < q)
    {u v : ℝ} (hu : u ∈ closedGaussPrefixCylinder qs)
    (hv : v ∈ closedGaussPrefixCylinder qs) :
    dist u v ≤ (1 / 4 : ℝ) ^ (qs.length / 2) := by
  rcases hu with ⟨x, hx, rfl⟩
  rcases hv with ⟨y, hy, rfl⟩
  calc
    dist (gaussInverseWord qs x) (gaussInverseWord qs y)
        ≤ (1 / 4 : ℝ) ^ (qs.length / 2) * dist x y :=
      dist_gaussInverseWord_le_length hpos hx hy
    _ ≤ (1 / 4 : ℝ) ^ (qs.length / 2) * 1 := by
      apply mul_le_mul_of_nonneg_left
      · rw [Real.dist_eq]
        exact abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
      · positivity
    _ = (1 / 4 : ℝ) ^ (qs.length / 2) := mul_one _

theorem abs_gaussLebesguePrefixWeight_sub_le_of_mem_closedCylinder
    {qs : List ℕ} (hpos : ∀ q ∈ qs, 0 < q)
    {u v : ℝ} (hu : u ∈ closedGaussPrefixCylinder qs)
    (hv : v ∈ closedGaussPrefixCylinder qs) :
    |gaussLebesguePrefixWeight u - gaussLebesguePrefixWeight v| ≤
      Real.log 2 * (1 / 4 : ℝ) ^ (qs.length / 2) := by
  exact abs_gaussLebesguePrefixWeight_sub_le_of_dist
    (dist_le_of_mem_closedGaussPrefixCylinder hpos hu hv)

end

end Erdos1002

end

-- Erdos1002.GaussPrefixCylinderPartition
section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Erdos1002

noncomputable section

def PositiveDigitWord (b : ℕ) :=
  {qs : List ℕ // qs.length = b ∧ ∀ q ∈ qs, 0 < q}

instance (b : ℕ) : Countable (PositiveDigitWord b) := by
  unfold PositiveDigitWord
  infer_instance

def defaultPositiveDigitWord (b : ℕ) : PositiveDigitWord b :=
  ⟨List.replicate b 1, by simp, by simp⟩

def gaussHalfOpenPrefixCylinder : List ℕ → Set ℝ
  | [] => Ico (0 : ℝ) 1
  | q :: qs => firstDigitCylinder q ∩
      gaussMap ⁻¹' gaussHalfOpenPrefixCylinder qs

theorem measurableSet_gaussHalfOpenPrefixCylinder (qs : List ℕ) :
    MeasurableSet (gaussHalfOpenPrefixCylinder qs) := by
  induction qs with
  | nil => exact measurableSet_Ico
  | cons q qs ih =>
      exact measurableSet_Ioc.inter
        (ih.preimage measurable_gaussMap)

theorem gaussHalfOpenPrefixCylinder_subset_closed
    {qs : List ℕ} (hpos : ∀ q ∈ qs, 0 < q) :
    gaussHalfOpenPrefixCylinder qs ⊆ closedGaussPrefixCylinder qs := by
  induction qs with
  | nil =>
      intro x hx
      exact ⟨x, ⟨hx.1, hx.2.le⟩, by simp [gaussInverseWord]⟩
  | cons q qs ih =>
      intro x hx
      have hq : 0 < q := hpos q (by simp)
      have htail : ∀ r ∈ qs, 0 < r := by
        intro r hr
        exact hpos r (by simp [hr])
      obtain ⟨y, hy, hyeq⟩ := ih htail hx.2
      refine ⟨y, hy, ?_⟩
      change gaussInverseBranch q (gaussInverseWord qs y) = x
      rw [hyeq]
      exact gaussInverseBranch_gaussMap hq hx.1

theorem gaussInverseWord_mem_Ioo
    {qs : List ℕ} (hpos : ∀ q ∈ qs, 0 < q)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    gaussInverseWord qs x ∈ Ioo (0 : ℝ) 1 := by
  induction qs with
  | nil => simpa [gaussInverseWord] using hx
  | cons q qs ih =>
      have hq : 0 < q := hpos q (by simp)
      have htail : ∀ r ∈ qs, 0 < r := by
        intro r hr
        exact hpos r (by simp [hr])
      have hy := ih htail
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq
      have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
      change 0 < 1 / ((q : ℝ) + gaussInverseWord qs x) ∧
        1 / ((q : ℝ) + gaussInverseWord qs x) < 1
      constructor
      · exact one_div_pos.mpr (by linarith [hy.1])
      · apply (div_lt_one (by linarith [hy.1])).2
        linarith [hy.1, hqOne]

def gaussPrefixRepresentative (qs : List ℕ) : ℝ :=
  gaussInverseWord qs (1 / 2)

theorem gaussPrefixRepresentative_mem
    {qs : List ℕ} (hpos : ∀ q ∈ qs, 0 < q) :
    gaussPrefixRepresentative qs ∈ gaussHalfOpenPrefixCylinder qs := by
  induction qs with
  | nil => norm_num [gaussPrefixRepresentative, gaussHalfOpenPrefixCylinder,
      gaussInverseWord]
  | cons q qs ih =>
      have hq : 0 < q := hpos q (by simp)
      have htail : ∀ r ∈ qs, 0 < r := by
        intro r hr
        exact hpos r (by simp [hr])
      have htailmem := ih htail
      have htailIoo := gaussInverseWord_mem_Ioo htail
        (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
      have htailIco : gaussInverseWord qs (1 / 2) ∈ Ico (0 : ℝ) 1 :=
        ⟨htailIoo.1.le, htailIoo.2⟩
      constructor
      · exact gaussInverseBranch_mem_firstDigitCylinder htailIco q hq
      · change gaussMap
          (gaussInverseBranch q (gaussInverseWord qs (1 / 2))) ∈
            gaussHalfOpenPrefixCylinder qs
        rw [gaussMap_gaussInverseBranch htailIco q hq]
        exact htailmem

theorem disjoint_gaussHalfOpenPrefixCylinder_of_sameLength
    {qs rs : List ℕ} (hlen : qs.length = rs.length)
    (hqpos : ∀ q ∈ qs, 0 < q) (hrpos : ∀ r ∈ rs, 0 < r)
    (hne : qs ≠ rs) :
    Disjoint (gaussHalfOpenPrefixCylinder qs)
      (gaussHalfOpenPrefixCylinder rs) := by
  induction qs generalizing rs with
  | nil =>
      cases rs with
      | nil => exact (hne rfl).elim
      | cons r rs => simp at hlen
  | cons q qs ih =>
      cases rs with
      | nil => simp at hlen
      | cons r rs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          by_cases hqr : q = r
          · subst r
            have htailne : qs ≠ rs := by
              intro h
              exact hne (by simp [h])
            have htail := ih hlen
              (fun s hs ↦ hqpos s (by simp [hs]))
              (fun s hs ↦ hrpos s (by simp [hs])) htailne
            rw [Set.disjoint_left]
            intro x hxq hxr
            exact (Set.disjoint_left.mp htail hxq.2) hxr.2
          · rw [Set.disjoint_left]
            intro x hxq hxr
            have hqunit := firstDigitCylinder_subset_unit q
              (hqpos q (by simp)) hxq.1
            have hdq :=
              (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hqunit q
                (hqpos q (by simp))).2 hxq.1
            have hdru := firstDigitCylinder_subset_unit r
              (hrpos r (by simp)) hxr.1
            have hdr :=
              (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hdru r
                (hrpos r (by simp))).2 hxr.1
            have hcast : (q : ℤ) = (r : ℤ) := hdq.symm.trans hdr
            exact hqr (by exact_mod_cast hcast)

def positivePrefixCylinder (b : ℕ) (w : PositiveDigitWord b) : Set ℝ :=
  gaussHalfOpenPrefixCylinder w.1

theorem measurableSet_positivePrefixCylinder
    (b : ℕ) (w : PositiveDigitWord b) :
    MeasurableSet (positivePrefixCylinder b w) :=
  measurableSet_gaussHalfOpenPrefixCylinder w.1

theorem pairwise_disjoint_positivePrefixCylinder (b : ℕ) :
    Pairwise fun w v : PositiveDigitWord b =>
      Disjoint (positivePrefixCylinder b w) (positivePrefixCylinder b v) := by
  intro w v hwv
  apply disjoint_gaussHalfOpenPrefixCylinder_of_sameLength
  · exact w.2.1.trans v.2.1.symm
  · exact w.2.2
  · exact v.2.2
  · intro h
    exact hwv (Subtype.ext h)

def positivePrefixDomain (b : ℕ) : Set ℝ :=
  ⋃ w : PositiveDigitWord b, positivePrefixCylinder b w

theorem measurableSet_positivePrefixDomain (b : ℕ) :
    MeasurableSet (positivePrefixDomain b) := by
  exact MeasurableSet.iUnion fun w => measurableSet_positivePrefixCylinder b w

theorem existsUnique_mem_positivePrefixCylinder
    {b : ℕ} {x : ℝ} (hx : x ∈ positivePrefixDomain b) :
    ∃! w : PositiveDigitWord b, x ∈ positivePrefixCylinder b w := by
  rcases mem_iUnion.mp hx with ⟨w, hw⟩
  refine ⟨w, hw, ?_⟩
  intro v hv
  by_contra hvw
  exact (Set.disjoint_left.mp
    (pairwise_disjoint_positivePrefixCylinder b hvw) hv) hw

open scoped Classical in

def selectedGaussPrefixWord (n : ℕ) (x : ℝ) : PositiveDigitWord n :=
  if hx : x ∈ positivePrefixDomain n then
    Classical.choose (existsUnique_mem_positivePrefixCylinder hx)
  else defaultPositiveDigitWord n

theorem selectedGaussPrefixWord_mem
    {n : ℕ} {x : ℝ} (hx : x ∈ positivePrefixDomain n) :
    x ∈ positivePrefixCylinder n (selectedGaussPrefixWord n x) := by
  rw [selectedGaussPrefixWord, dif_pos hx]
  exact (Classical.choose_spec (existsUnique_mem_positivePrefixCylinder hx)).1

theorem selectedGaussPrefixWord_eq_of_mem
    {n : ℕ} {x : ℝ} (w : PositiveDigitWord n)
    (hw : x ∈ positivePrefixCylinder n w) :
    selectedGaussPrefixWord n x = w := by
  have hdomain : x ∈ positivePrefixDomain n := mem_iUnion.mpr ⟨w, hw⟩
  rw [selectedGaussPrefixWord, dif_pos hdomain]
  exact ((Classical.choose_spec
    (existsUnique_mem_positivePrefixCylinder hdomain)).2 w hw).symm

theorem selectedGaussPrefixWord_eq_iff
    {n : ℕ} {x : ℝ} (w : PositiveDigitWord n) :
    selectedGaussPrefixWord n x = w ↔
      x ∈ positivePrefixCylinder n w ∨
        (x ∉ positivePrefixDomain n ∧ w = defaultPositiveDigitWord n) := by
  by_cases hdomain : x ∈ positivePrefixDomain n
  · constructor
    · intro hselected
      left
      rw [← hselected]
      exact selectedGaussPrefixWord_mem hdomain
    · rintro (hw | hoff)
      · exact selectedGaussPrefixWord_eq_of_mem w hw
      · exact (hoff.1 hdomain).elim
  · have hnotCylinder : x ∉ positivePrefixCylinder n w := by
      intro hw
      apply hdomain
      exact Set.mem_iUnion.mpr ⟨w, hw⟩
    rw [selectedGaussPrefixWord, dif_neg hdomain]
    constructor
    · intro hdefault
      exact Or.inr ⟨hdomain, hdefault.symm⟩
    · rintro (hw | hoff)
      · exact (hnotCylinder hw).elim
      · exact hoff.2.symm

theorem measurable_selectedGaussPrefixWord (n : ℕ) :
    @Measurable ℝ (PositiveDigitWord n) inferInstance ⊤
      (selectedGaussPrefixWord n) := by
  letI : MeasurableSpace (PositiveDigitWord n) := ⊤
  apply measurable_to_countable'
  intro w
  by_cases hw : w = defaultPositiveDigitWord n
  · convert (measurableSet_positivePrefixCylinder n w).union
      (measurableSet_positivePrefixDomain n).compl using 1
    ext x
    simp [selectedGaussPrefixWord_eq_iff, hw]
  · convert measurableSet_positivePrefixCylinder n w using 1
    ext x
    simp [selectedGaussPrefixWord_eq_iff, hw]

def gaussPrefixExceptional (b : ℕ) : Set ℝ :=
  (Ioc (0 : ℝ) 1 ∩
    ⋃ k : Fin b, (gaussMap^[k.1]) ⁻¹' ({0} : Set ℝ)) ∪ {1}

theorem measurableSet_gaussPrefixExceptional (b : ℕ) :
    MeasurableSet (gaussPrefixExceptional b) := by
  apply MeasurableSet.union
  · apply MeasurableSet.inter measurableSet_Ioc
    apply MeasurableSet.iUnion
    intro k
    exact (measurableSet_singleton 0).preimage
      (measurable_gaussMap.iterate k.1)
  · exact measurableSet_singleton 1

theorem exists_positiveDigitWord_of_no_early_zero
    {b : ℕ} {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hzero : ∀ k < b, (gaussMap^[k]) x ≠ 0) :
    ∃ w : PositiveDigitWord b, x ∈ positivePrefixCylinder b w := by
  induction b generalizing x with
  | zero =>
      refine ⟨defaultPositiveDigitWord 0, ?_⟩
      simpa [positivePrefixCylinder, defaultPositiveDigitWord,
        gaussHalfOpenPrefixCylinder] using hx
  | succ b ih =>
      have hx0 : x ≠ 0 := hzero 0 (by omega)
      have hxIoc : x ∈ Ioc (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2.le⟩
      have hxUnion : x ∈ ⋃ n : ℕ, firstDigitCylinder (n + 1) := by
        rw [iUnion_firstDigitCylinder]
        exact hxIoc
      obtain ⟨n, hn⟩ := mem_iUnion.mp hxUnion
      let q := n + 1
      have hq : 0 < q := by omega
      have hyIco : gaussMap x ∈ Ico (0 : ℝ) 1 :=
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have htailzero : ∀ k < b, (gaussMap^[k]) (gaussMap x) ≠ 0 := by
        intro k hk
        rw [← Function.iterate_succ_apply]
        exact hzero (k + 1) (by omega)
      obtain ⟨v, hv⟩ := ih hyIco htailzero
      let w : PositiveDigitWord (b + 1) :=
        ⟨q :: v.1, by simp [v.2.1], by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact hq
          · exact v.2.2 r hr⟩
      refine ⟨w, ?_⟩
      exact ⟨hn, hv⟩

theorem unit_diff_positivePrefixDomain_subset_exceptional (b : ℕ) :
    Ioc (0 : ℝ) 1 \ positivePrefixDomain b ⊆ gaussPrefixExceptional b := by
  intro x hx
  by_contra hnot
  have hxne1 : x ≠ 1 := by
    intro h
    apply hnot
    exact Or.inr h
  have hxIco : x ∈ Ico (0 : ℝ) 1 :=
    ⟨hx.1.1.le, lt_of_le_of_ne hx.1.2 hxne1⟩
  have hzero : ∀ k < b, (gaussMap^[k]) x ≠ 0 := by
    intro k hk heq
    apply hnot
    left
    refine ⟨hx.1, mem_iUnion.2 ⟨⟨k, hk⟩, ?_⟩⟩
    simpa only [mem_preimage, mem_singleton_iff] using heq
  obtain ⟨w, hw⟩ := exists_positiveDigitWord_of_no_early_zero hxIco hzero
  exact hx.2 (mem_iUnion.2 ⟨w, hw⟩)

theorem map_gaussMap_iterate_gaussMeasure (k : ℕ) :
    Measure.map (gaussMap^[k]) gaussMeasure = gaussMeasure := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ]
      rw [← Measure.map_map (measurable_gaussMap.iterate k) measurable_gaussMap,
        map_gaussMap_gaussMeasure, ih]

theorem gaussMeasure_preimage_iterate_singleton_zero (k : ℕ) :
    gaussMeasure ((gaussMap^[k]) ⁻¹' ({0} : Set ℝ)) = 0 := by
  have h := congrArg (fun μ : Measure ℝ => μ ({0} : Set ℝ))
    (map_gaussMap_iterate_gaussMeasure k)
  change (Measure.map (gaussMap^[k]) gaussMeasure) ({0} : Set ℝ) =
    gaussMeasure ({0} : Set ℝ) at h
  rw [Measure.map_apply (measurable_gaussMap.iterate k)
    (measurableSet_singleton 0), gaussMeasure_singleton] at h
  exact h

theorem gaussMeasure_gaussPrefixExceptional (b : ℕ) :
    gaussMeasure (gaussPrefixExceptional b) = 0 := by
  apply MeasureTheory.measure_union_null
  · apply MeasureTheory.measure_mono_null inter_subset_right
    exact MeasureTheory.measure_iUnion_null fun k =>
      gaussMeasure_preimage_iterate_singleton_zero k.1
  · exact gaussMeasure_singleton 1

theorem volume_gaussPrefixExceptional (b : ℕ) :
    volume (gaussPrefixExceptional b) = 0 := by
  have hweighted :
      gaussMeasure.withDensity lebesgueOverGaussDensity
          (gaussPrefixExceptional b) = 0 :=
    (withDensity_absolutelyContinuous gaussMeasure
      lebesgueOverGaussDensity) (gaussMeasure_gaussPrefixExceptional b)
  rw [gaussMeasure_withDensity_lebesgueOverGaussDensity,
    Measure.restrict_apply (measurableSet_gaussPrefixExceptional b)] at hweighted
  have hsub : gaussPrefixExceptional b ⊆ Ioc (0 : ℝ) 1 := by
    intro x hx
    rcases hx with hx | hx
    · exact hx.1
    · have hx1 : x = 1 := by simpa only [mem_singleton_iff] using hx
      subst x
      norm_num
  simpa [inter_eq_left.mpr hsub] using hweighted

theorem volume_unit_diff_positivePrefixDomain (b : ℕ) :
    volume (Ioc (0 : ℝ) 1 \ positivePrefixDomain b) = 0 :=
  MeasureTheory.measure_mono_null
    (unit_diff_positivePrefixDomain_subset_exceptional b)
    (volume_gaussPrefixExceptional b)

theorem prefixWeight_error_at_representative
    (b : ℕ) (w : PositiveDigitWord b) {x : ℝ}
    (hx : x ∈ positivePrefixCylinder b w) :
    |gaussLebesguePrefixWeight x -
        gaussLebesguePrefixWeight (gaussPrefixRepresentative w.1)| ≤
      Real.log 2 * (1 / 4 : ℝ) ^ (b / 2) := by
  have hxclosed := gaussHalfOpenPrefixCylinder_subset_closed w.2.2 hx
  have hcenter := gaussHalfOpenPrefixCylinder_subset_closed w.2.2
    (gaussPrefixRepresentative_mem w.2.2)
  simpa [w.2.1] using
    abs_gaussLebesguePrefixWeight_sub_le_of_mem_closedCylinder
      w.2.2 hxclosed hcenter

end

end Erdos1002

end

-- Erdos1002.OscillatoryIntervalSum
section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace Erdos1002

noncomputable section

def oscillatoryPhase (K x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * K * x : ℝ) : ℂ) * Complex.I)

theorem intervalIntegral_oscillatoryPhase
    (a b K : ℝ) (hK : K ≠ 0) :
    (∫ x : ℝ in a..b, oscillatoryPhase K x) =
      (Complex.exp (((2 * Real.pi * K * b : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((2 * Real.pi * K * a : ℝ) : ℂ) * Complex.I)) /
          (((2 * Real.pi * K : ℝ) : ℂ) * Complex.I) := by
  let c : ℂ := (((2 * Real.pi * K : ℝ) : ℂ) * Complex.I)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by
      norm_cast
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hK)
      Complex.I_ne_zero
  rw [show (fun x : ℝ ↦ oscillatoryPhase K x) =
      fun x : ℝ ↦ Complex.exp (c * x) by
    funext x
    unfold oscillatoryPhase c
    congr 1
    push_cast
    ring]
  rw [integral_exp_mul_complex hc]
  dsimp [c]
  congr 2 <;> push_cast <;> ring_nf

private theorem norm_pureImaginary_exp (y : ℝ) :
    ‖Complex.exp ((y : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private theorem norm_oscillatory_denominator (K : ℝ) :
    ‖(((2 * Real.pi * K : ℝ) : ℂ) * Complex.I)‖ =
      2 * Real.pi * |K| := by
  rw [norm_mul, Complex.norm_real, Complex.norm_I]
  rw [mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_pos Real.pi_pos]

theorem norm_intervalIntegral_oscillatoryPhase_le
    (a b K : ℝ) (hK : K ≠ 0) :
    ‖∫ x : ℝ in a..b, oscillatoryPhase K x‖ ≤
      1 / (Real.pi * |K|) := by
  rw [intervalIntegral_oscillatoryPhase a b K hK, norm_div,
    norm_oscillatory_denominator]
  have hnum :
      ‖Complex.exp (((2 * Real.pi * K * b : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((2 * Real.pi * K * a : ℝ) : ℂ) * Complex.I)‖ ≤ 2 := by
    calc
      _ ≤ ‖Complex.exp (((2 * Real.pi * K * b : ℝ) : ℂ) * Complex.I)‖ +
          ‖Complex.exp (((2 * Real.pi * K * a : ℝ) : ℂ) * Complex.I)‖ :=
        norm_sub_le _ _
      _ = 2 := by rw [norm_pureImaginary_exp, norm_pureImaginary_exp]; norm_num
  have hden : 0 < 2 * Real.pi * |K| := by
    positivity
  calc
    _ ≤ 2 / (2 * Real.pi * |K|) :=
      div_le_div_of_nonneg_right hnum hden.le
    _ = 1 / (Real.pi * |K|) := by field_simp

end

end Erdos1002

end

-- Erdos1002.ContinuedFractionCylinderCounting
section

open MeasureTheory
open scoped BigOperators

namespace Erdos1002

noncomputable section

def IsPositiveCFWord (w : List ℕ) : Prop :=
  ∀ q ∈ w, 0 < q

def cfTerminalPair : List ℕ → ℕ × ℕ
  | [] => (0, 1)
  | a :: w =>
      let z := cfTerminalPair w
      (z.2, a * z.2 + z.1)

def cfTerminalNumerator (w : List ℕ) : ℕ :=
  (cfTerminalPair w).1

def cfTerminalDenominator (w : List ℕ) : ℕ :=
  (cfTerminalPair w).2

@[simp] theorem cfTerminalNumerator_nil :
    cfTerminalNumerator [] = 0 := rfl

@[simp] theorem cfTerminalDenominator_nil :
    cfTerminalDenominator [] = 1 := rfl

@[simp] theorem cfTerminalNumerator_cons (a : ℕ) (w : List ℕ) :
    cfTerminalNumerator (a :: w) = cfTerminalDenominator w := by
  simp [cfTerminalNumerator, cfTerminalDenominator, cfTerminalPair]

@[simp] theorem cfTerminalDenominator_cons (a : ℕ) (w : List ℕ) :
    cfTerminalDenominator (a :: w) =
      a * cfTerminalDenominator w + cfTerminalNumerator w := by
  simp [cfTerminalNumerator, cfTerminalDenominator, cfTerminalPair]

theorem cfTerminalDenominator_pos
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    0 < cfTerminalDenominator w := by
  induction w with
  | nil => simp
  | cons a w ih =>
      have ha : 0 < a := hpos a (by simp)
      have htail : IsPositiveCFWord w := by
        intro q hq
        exact hpos q (by simp [hq])
      simp only [cfTerminalDenominator_cons]
      exact Nat.add_pos_left (Nat.mul_pos ha (ih htail)) _

def BoundedPositiveTerminalWord (R : ℕ) :=
  {w : List ℕ // w ≠ [] ∧ IsPositiveCFWord w ∧
    cfTerminalDenominator w ≤ R}

end

end Erdos1002

end

-- Erdos1002.GaussRareDigitWindow
section

open Filter MeasureTheory Set
open scoped Topology

namespace Erdos1002

noncomputable section

def gaussFirstDigitBlock (lo hi : ℕ) : Set ℝ :=
  Ioc (1 / ((hi + 1 : ℕ) : ℝ)) (1 / (lo : ℝ))

def gaussFirstDigitNat (x : ℝ) : ℕ :=
  (gaussFirstDigit x).toNat

theorem gaussFirstDigit_pos_of_mem_unit
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 < gaussFirstDigit x := by
  have hxinv : (1 : ℝ) ≤ x⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hx.1]
    simpa only [inv_one] using hx.2
  have hfloor : (1 : ℤ) ≤ ⌊x⁻¹⌋ := Int.le_floor.mpr (by simpa using hxinv)
  simpa only [gaussFirstDigit] using lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) hfloor

theorem gaussFirstDigitNat_cast
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    (gaussFirstDigitNat x : ℤ) = gaussFirstDigit x := by
  unfold gaussFirstDigitNat
  exact Int.toNat_of_nonneg (gaussFirstDigit_pos_of_mem_unit hx).le

theorem gaussFirstDigitNat_pos
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 < gaussFirstDigitNat x := by
  rw [← Int.ofNat_lt]
  simpa only [Int.ofNat_zero, gaussFirstDigitNat_cast hx] using
    gaussFirstDigit_pos_of_mem_unit hx

def scaledGaussFirstDigitWindow
    (scale lower upper : ℝ) : Set ℝ :=
  {x | x ∈ Ioc (0 : ℝ) 1 ∧
    lower ≤ scale / (gaussFirstDigitNat x : ℝ) ∧
    scale / (gaussFirstDigitNat x : ℝ) ≤ upper}

private theorem natCeil_scale_div_le_iff
    {scale upper : ℝ} (hupper : 0 < upper)
    {q : ℕ} (hq : 0 < q) :
    ⌈scale / upper⌉₊ ≤ q ↔ scale / (q : ℝ) ≤ upper := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [Nat.ceil_le, div_le_iff₀ hupper, div_le_iff₀ hqR]
  ring_nf

private theorem le_natFloor_scale_div_iff
    {scale lower : ℝ} (hscale : 0 < scale) (hlower : 0 < lower)
    {q : ℕ} (hq : 0 < q) :
    q ≤ ⌊scale / lower⌋₊ ↔ lower ≤ scale / (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hquot : 0 ≤ scale / lower := (div_pos hscale hlower).le
  rw [Nat.le_floor_iff hquot, le_div_iff₀ hlower, le_div_iff₀ hqR]
  ring_nf

theorem mem_gaussFirstDigitBlock_iff_digit_bounds
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
    {lo hi : ℕ} (hlo : 0 < lo) :
    x ∈ gaussFirstDigitBlock lo hi ↔
      (lo : ℤ) ≤ gaussFirstDigit x ∧ gaussFirstDigit x ≤ (hi : ℤ) := by
  have hx0 : 0 < x := hx.1
  have hloR : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo
  have hhiR : (0 : ℝ) < ((hi + 1 : ℕ) : ℝ) := by positivity
  unfold gaussFirstDigitBlock gaussFirstDigit
  constructor
  · intro h
    constructor
    · rw [Int.le_floor]
      have hinv := (le_one_div hx0 hloR).1 h.2
      simpa using hinv
    · rw [Int.floor_le_iff]
      have hinv := (one_div_lt hhiR hx0).1 h.1
      norm_num [Nat.cast_add] at hinv ⊢
      exact hinv
  · rintro ⟨hlow, hupp⟩
    constructor
    · apply (one_div_lt hhiR hx0).2
      have hfloor : ⌊x⁻¹⌋ < (hi : ℤ) + 1 := by omega
      have hinv : x⁻¹ < (((hi : ℤ) + 1 : ℤ) : ℝ) :=
        Int.floor_lt.mp hfloor
      simpa only [one_div, Int.cast_add, Int.cast_natCast, Int.cast_one,
        Nat.cast_add, Nat.cast_one] using hinv
    · apply (le_one_div hx0 hloR).2
      have hinv : (lo : ℝ) ≤ x⁻¹ := Int.le_floor.mp hlow
      simpa only [one_div] using hinv

theorem gaussFirstDigitBlock_eq_digitBounds
    {lo hi : ℕ} (hlo : 0 < lo) :
    gaussFirstDigitBlock lo hi =
      {x : ℝ | x ∈ Ioc (0 : ℝ) 1 ∧
        (lo : ℤ) ≤ gaussFirstDigit x ∧ gaussFirstDigit x ≤ (hi : ℤ)} := by
  ext x
  constructor
  · intro hxBlock
    have hloR : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo
    have hhiR : (0 : ℝ) < ((hi + 1 : ℕ) : ℝ) := by positivity
    have hx0 : 0 < x :=
      (show 1 / ((hi + 1 : ℕ) : ℝ) < x from hxBlock.1) |>.trans'
        (one_div_pos.mpr hhiR)
    have hx1 : x ≤ 1 := by
      exact hxBlock.2.trans ((div_le_one hloR).2 (by exact_mod_cast hlo))
    exact ⟨⟨hx0, hx1⟩,
      (mem_gaussFirstDigitBlock_iff_digit_bounds ⟨hx0, hx1⟩ hlo).1 hxBlock⟩
  · rintro ⟨hxUnit, hxDigits⟩
    exact (mem_gaussFirstDigitBlock_iff_digit_bounds hxUnit hlo).2 hxDigits

theorem gaussFirstDigitBlock_floorCeil_eq_scaledWindow
    {scale lower upper : ℝ}
    (hscale : 0 < scale) (hlower : 0 < lower) (hupper : lower < upper) :
    gaussFirstDigitBlock ⌈scale / upper⌉₊ ⌊scale / lower⌋₊ =
      scaledGaussFirstDigitWindow scale lower upper := by
  have hupper0 : 0 < upper := hlower.trans hupper
  have hlo : 0 < ⌈scale / upper⌉₊ :=
    Nat.ceil_pos.mpr (div_pos hscale hupper0)
  ext x
  constructor
  · intro hxBlock
    have hxUnit : x ∈ Ioc (0 : ℝ) 1 := by
      have hset := gaussFirstDigitBlock_eq_digitBounds
        (hi := ⌊scale / lower⌋₊) hlo
      rw [hset] at hxBlock
      exact hxBlock.1
    have hdigitsInt :=
      (mem_gaussFirstDigitBlock_iff_digit_bounds hxUnit hlo).1 hxBlock
    have hqpos := gaussFirstDigitNat_pos hxUnit
    have hlowNat : ⌈scale / upper⌉₊ ≤ gaussFirstDigitNat x := by
      exact_mod_cast hdigitsInt.1.trans_eq (gaussFirstDigitNat_cast hxUnit).symm
    have huppNat : gaussFirstDigitNat x ≤ ⌊scale / lower⌋₊ := by
      exact_mod_cast (gaussFirstDigitNat_cast hxUnit).trans_le hdigitsInt.2
    exact ⟨hxUnit,
      (le_natFloor_scale_div_iff hscale hlower hqpos).1 huppNat,
      (natCeil_scale_div_le_iff hupper0 hqpos).1 hlowNat⟩
  · rintro ⟨hxUnit, hlow, hupp⟩
    have hqpos := gaussFirstDigitNat_pos hxUnit
    have hlowNat : ⌈scale / upper⌉₊ ≤ gaussFirstDigitNat x :=
      (natCeil_scale_div_le_iff hupper0 hqpos).2 hupp
    have huppNat : gaussFirstDigitNat x ≤ ⌊scale / lower⌋₊ :=
      (le_natFloor_scale_div_iff hscale hlower hqpos).2 hlow
    apply (mem_gaussFirstDigitBlock_iff_digit_bounds hxUnit hlo).2
    constructor
    · rw [← gaussFirstDigitNat_cast hxUnit]
      exact_mod_cast hlowNat
    · rw [← gaussFirstDigitNat_cast hxUnit]
      exact_mod_cast huppNat

theorem gaussMeasure_real_gaussFirstDigitBlock
    {lo hi : ℕ} (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    gaussMeasure.real (gaussFirstDigitBlock lo hi) =
      (Real.log (1 + 1 / (lo : ℝ)) -
        Real.log (1 + 1 / ((hi + 1 : ℕ) : ℝ))) / Real.log 2 := by
  have hloR : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo
  have hhiR : (0 : ℝ) < ((hi + 1 : ℕ) : ℝ) := by positivity
  have hends :
      1 / ((hi + 1 : ℕ) : ℝ) ≤ 1 / (lo : ℝ) := by
    apply one_div_le_one_div_of_le hloR
    exact_mod_cast hlohi.trans (Nat.le_succ hi)
  unfold gaussFirstDigitBlock
  exact gaussMeasure_real_Ioc (by positivity) hends
    ((div_le_one hloR).2 (by exact_mod_cast hlo))

end

end Erdos1002

end

-- Erdos1002.GaussRareDigitQuantitative
section

open MeasureTheory Set

namespace Erdos1002

noncomputable section

theorem abs_log_one_add_sub_self_le_sq {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have hpos : 0 < 1 + x := by linarith
  have hupper : Real.log (1 + x) ≤ x := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlower : x / (1 + x) ≤ Real.log (1 + x) := by
    calc
      x / (1 + x) = 1 - (1 + x)⁻¹ := by
        field_simp
        ring
      _ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos hpos
  rw [abs_of_nonpos (sub_nonpos.mpr hupper)]
  calc
    -(Real.log (1 + x) - x) = x - Real.log (1 + x) := by ring
    _ ≤ x - x / (1 + x) := sub_le_sub_left hlower x
    _ = x ^ 2 / (1 + x) := by
      field_simp
      ring
    _ ≤ x ^ 2 := by
      apply (div_le_iff₀ hpos).2
      nlinarith [mul_nonneg (sq_nonneg x) hx]

private theorem abs_one_div_sub_one_div_le_inv_sq
    {x q : ℝ} (hx : 0 < x) (hxq : x ≤ q) (hqx : q ≤ x + 1) :
    |1 / q - 1 / x| ≤ 1 / x ^ 2 := by
  have hq : 0 < q := hx.trans_le hxq
  have hinv : 1 / q ≤ 1 / x := one_div_le_one_div_of_le hx hxq
  rw [abs_of_nonpos (sub_nonpos.mpr hinv)]
  have hidentity : -(1 / q - 1 / x) = (q - x) / (x * q) := by
    field_simp
    ring
  rw [hidentity]
  apply (div_le_iff₀ (mul_pos hx hq)).2
  have hdiff : q - x ≤ 1 := by linarith
  have hone : 1 ≤ q / x := (le_div_iff₀ hx).2 (by simpa using hxq)
  calc
    q - x ≤ 1 := hdiff
    _ ≤ (1 / x ^ 2) * (x * q) := by
      have heq : (1 / x ^ 2) * (x * q) = q / x := by
        field_simp
      rw [heq]
      exact hone

private theorem abs_log_one_add_one_div_sub_one_div_le
    {x q : ℝ} (hx : 0 < x) (hxq : x ≤ q) (hqx : q ≤ x + 1) :
    |Real.log (1 + 1 / q) - 1 / x| ≤ 2 * (1 / x ^ 2) := by
  have hq : 0 < q := hx.trans_le hxq
  have hlog := abs_log_one_add_sub_self_le_sq (one_div_nonneg.mpr hq.le)
  have hround := abs_one_div_sub_one_div_le_inv_sq hx hxq hqx
  have hinv : 1 / q ≤ 1 / x := one_div_le_one_div_of_le hx hxq
  have hinv0 : 0 ≤ 1 / q := one_div_nonneg.mpr hq.le
  have hsquare : (1 / q) ^ 2 ≤ (1 / x) ^ 2 :=
    by simpa only [pow_two] using mul_self_le_mul_self hinv0 hinv
  have hsquare' : (1 / q) ^ 2 ≤ 1 / x ^ 2 := by
    simpa only [one_div_pow] using hsquare
  calc
    |Real.log (1 + 1 / q) - 1 / x| =
        |(Real.log (1 + 1 / q) - 1 / q) + (1 / q - 1 / x)| := by
          congr 1
          ring
    _ ≤ |Real.log (1 + 1 / q) - 1 / q| + |1 / q - 1 / x| :=
      abs_add_le _ _
    _ ≤ (1 / q) ^ 2 + 1 / x ^ 2 := add_le_add hlog hround
    _ ≤ 1 / x ^ 2 + 1 / x ^ 2 := add_le_add hsquare' le_rfl
    _ = 2 * (1 / x ^ 2) := by ring

theorem abs_gaussRareDigit_logNumerator_sub_le
    {scale lower upper : ℝ}
    (hscale : 0 < scale) (hlower : 0 < lower) (hupper : lower < upper) :
    |(Real.log (1 + 1 / (⌈scale / upper⌉₊ : ℝ)) -
          Real.log (1 + 1 / (((⌊scale / lower⌋₊ + 1 : ℕ) : ℝ)))) -
        (upper - lower) / scale| ≤
      2 * (upper ^ 2 + lower ^ 2) / scale ^ 2 := by
  have hupper0 : 0 < upper := hlower.trans hupper
  have hxUpper : 0 < scale / upper := div_pos hscale hupper0
  have hxLower : 0 < scale / lower := div_pos hscale hlower
  have hceilLow : scale / upper ≤ (⌈scale / upper⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hceilHigh : (⌈scale / upper⌉₊ : ℝ) ≤ scale / upper + 1 :=
    (Nat.ceil_lt_add_one hxUpper.le).le
  have hfloorLow : scale / lower ≤ (((⌊scale / lower⌋₊ + 1 : ℕ) : ℝ)) := by
    have h := (Nat.lt_floor_add_one (scale / lower)).le
    norm_num only [Nat.cast_add, Nat.cast_one] at h ⊢
    exact h
  have hfloorHigh : (((⌊scale / lower⌋₊ + 1 : ℕ) : ℝ)) ≤
      scale / lower + 1 := by
    norm_num only [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le hxLower.le) le_rfl
  have hupperRaw := abs_log_one_add_one_div_sub_one_div_le
    hxUpper hceilLow hceilHigh
  have hlowerRaw := abs_log_one_add_one_div_sub_one_div_le
    hxLower hfloorLow hfloorHigh
  have hupperApprox :
      |Real.log (1 + 1 / (⌈scale / upper⌉₊ : ℝ)) - upper / scale| ≤
        2 * upper ^ 2 / scale ^ 2 := by
    convert hupperRaw using 1 <;> field_simp
  have hlowerApprox :
      |Real.log (1 + 1 / (((⌊scale / lower⌋₊ + 1 : ℕ) : ℝ))) -
          lower / scale| ≤ 2 * lower ^ 2 / scale ^ 2 := by
    convert hlowerRaw using 1 <;> field_simp
  calc
    |(Real.log (1 + 1 / (⌈scale / upper⌉₊ : ℝ)) -
          Real.log (1 + 1 / (((⌊scale / lower⌋₊ + 1 : ℕ) : ℝ)))) -
        (upper - lower) / scale| =
        |(Real.log (1 + 1 / (⌈scale / upper⌉₊ : ℝ)) - upper / scale) -
          (Real.log (1 + 1 / (((⌊scale / lower⌋₊ + 1 : ℕ) : ℝ))) -
            lower / scale)| := by
              congr 1
              field_simp
              ring
    _ ≤ |Real.log (1 + 1 / (⌈scale / upper⌉₊ : ℝ)) - upper / scale| +
          |Real.log (1 + 1 / (((⌊scale / lower⌋₊ + 1 : ℕ) : ℝ))) -
            lower / scale| := abs_sub _ _
    _ ≤ 2 * upper ^ 2 / scale ^ 2 + 2 * lower ^ 2 / scale ^ 2 := add_le_add hupperApprox hlowerApprox
    _ = 2 * (upper ^ 2 + lower ^ 2) / scale ^ 2 := by ring

theorem gaussMeasure_real_scaledGaussFirstDigitWindow_quantitative
    {scale lower upper : ℝ}
    (hscale : 0 < scale) (hlower : 0 < lower) (hupper : lower < upper)
    (hlarge : lower * upper ≤ scale * (upper - lower)) :
    |gaussMeasure.real (scaledGaussFirstDigitWindow scale lower upper) -
        (upper - lower) / (scale * Real.log 2)| ≤
      (2 * (upper ^ 2 + lower ^ 2) / scale ^ 2) / Real.log 2 := by
  have hupper0 : 0 < upper := hlower.trans hupper
  have hlo : 0 < ⌈scale / upper⌉₊ :=
    Nat.ceil_pos.mpr (div_pos hscale hupper0)
  have hsep : scale / upper + 1 ≤ scale / lower := by
    have hrewrite : scale / upper + 1 = (scale + upper) / upper := by
      field_simp
    rw [hrewrite, div_le_div_iff₀ hupper0 hlower]
    nlinarith
  have hlohi : ⌈scale / upper⌉₊ ≤ ⌊scale / lower⌋₊ := by
    rw [Nat.le_floor_iff (div_pos hscale hlower).le]
    exact (Nat.ceil_lt_add_one (div_pos hscale hupper0).le).le.trans hsep
  rw [← gaussFirstDigitBlock_floorCeil_eq_scaledWindow hscale hlower hupper,
    gaussMeasure_real_gaussFirstDigitBlock hlo hlohi]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnum := abs_gaussRareDigit_logNumerator_sub_le hscale hlower hupper
  have hrewrite :
      (Real.log (1 + 1 / (⌈scale / upper⌉₊ : ℝ)) -
          Real.log (1 + 1 / (((⌊scale / lower⌋₊ + 1 : ℕ) : ℝ)))) /
          Real.log 2 -
        (upper - lower) / (scale * Real.log 2) =
      ((Real.log (1 + 1 / (⌈scale / upper⌉₊ : ℝ)) -
          Real.log (1 + 1 / (((⌊scale / lower⌋₊ + 1 : ℕ) : ℝ)))) -
        (upper - lower) / scale) / Real.log 2 := by
    field_simp
  rw [hrewrite, abs_div, abs_of_pos hlog]
  exact (div_le_div_iff_of_pos_right hlog).2 hnum

end

end Erdos1002

end

-- Erdos1002.GaussApproximationCoordinate
section

open Filter MeasureTheory Set
open scoped Topology ENNReal symmDiff

namespace Erdos1002

noncomputable section

def gaussOrbit (n : ℕ) (x : ℝ) : ℝ :=
  (gaussMap^[n]) x

def gaussDigitAt (n : ℕ) (x : ℝ) : ℕ :=
  gaussFirstDigitNat (gaussOrbit n x)

def gaussBackwardRatio : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => 1 / ((gaussDigitAt n x : ℝ) + gaussBackwardRatio n x)

def gaussApproximationCoordinate (n : ℕ) (x : ℝ) : ℝ :=
  1 / ((gaussDigitAt n x : ℝ) + gaussOrbit (n + 1) x +
    gaussBackwardRatio n x)

def gaussScaledApproximationCoordinate
    (scale : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  scale * gaussApproximationCoordinate n x

theorem gaussOrbit_zero (x : ℝ) : gaussOrbit 0 x = x := by
  simp [gaussOrbit]

theorem gaussOrbit_succ (n : ℕ) (x : ℝ) :
    gaussOrbit (n + 1) x = gaussMap (gaussOrbit n x) := by
  simp [gaussOrbit, Function.iterate_succ_apply']

theorem gaussOrbit_succ_mem_Ico (n : ℕ) (x : ℝ) :
    gaussOrbit (n + 1) x ∈ Ico (0 : ℝ) 1 := by
  rw [gaussOrbit_succ]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem measurable_gaussOrbit (n : ℕ) : Measurable (gaussOrbit n) := by
  exact measurable_gaussMap.iterate n

theorem measurable_gaussFirstDigit : Measurable gaussFirstDigit := by
  exact Int.measurable_floor.comp measurable_inv

theorem measurable_gaussFirstDigitNat : Measurable gaussFirstDigitNat := by
  exact (measurable_of_countable Int.toNat).comp measurable_gaussFirstDigit

theorem measurable_gaussDigitAt (n : ℕ) : Measurable (gaussDigitAt n) := by
  exact measurable_gaussFirstDigitNat.comp (measurable_gaussOrbit n)

theorem measurable_gaussDigitAt_cast (n : ℕ) :
    Measurable fun x : ℝ => (gaussDigitAt n x : ℝ) := by
  exact (measurable_of_countable (fun q : ℕ => (q : ℝ))).comp
    (measurable_gaussDigitAt n)

theorem measurable_gaussBackwardRatio (n : ℕ) :
    Measurable (gaussBackwardRatio n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      exact measurable_const.div ((measurable_gaussDigitAt_cast n).add ih)

theorem measurable_gaussApproximationCoordinate (n : ℕ) :
    Measurable (gaussApproximationCoordinate n) := by
  exact measurable_const.div
    (((measurable_gaussDigitAt_cast n).add (measurable_gaussOrbit (n + 1))).add
      (measurable_gaussBackwardRatio n))

theorem measurable_gaussScaledApproximationCoordinate (scale : ℝ) (n : ℕ) :
    Measurable (gaussScaledApproximationCoordinate scale n) := by
  exact measurable_const.mul (measurable_gaussApproximationCoordinate n)

theorem gaussMeasure_real_gaussOrbit_preimage
    (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    gaussMeasure.real ((gaussOrbit n) ⁻¹' s) = gaussMeasure.real s := by
  exact ((show MeasurePreserving (gaussOrbit n) gaussMeasure gaussMeasure from
    ⟨measurable_gaussOrbit n, map_gaussMap_iterate_gaussMeasure n⟩).measure_preimage
      hs.nullMeasurableSet) |> congrArg ENNReal.toReal

end

end Erdos1002

end

-- Erdos1002.GaussPrefixMobius
section

open Set

namespace Erdos1002

noncomputable section

structure GaussPrefixMobius where
  A : ℕ
  B : ℕ
  C : ℕ
  D : ℕ
  deriving DecidableEq

theorem GaussPrefixMobius.ext {x y : GaussPrefixMobius}
    (A : x.A = y.A) (B : x.B = y.B) (C : x.C = y.C) (D : x.D = y.D) : x = y := by
  cases x
  cases y
  simp_all

theorem GaussPrefixMobius.ext_iff {x y : GaussPrefixMobius} :
    x = y ↔ x.A = y.A ∧ x.B = y.B ∧ x.C = y.C ∧ x.D = y.D := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨hA, hB, hC, hD⟩
    exact GaussPrefixMobius.ext hA hB hC hD

def gaussPrefixMobius : List ℕ → GaussPrefixMobius
  | [] => ⟨1, 0, 0, 1⟩
  | q :: w =>
      let M := gaussPrefixMobius w
      ⟨M.C, M.D, q * M.C + M.A, q * M.D + M.B⟩

@[simp] theorem gaussPrefixMobius_nil :
    gaussPrefixMobius [] = ⟨1, 0, 0, 1⟩ := rfl

@[simp] theorem gaussPrefixMobius_cons_A (q : ℕ) (w : List ℕ) :
    (gaussPrefixMobius (q :: w)).A = (gaussPrefixMobius w).C := rfl

@[simp] theorem gaussPrefixMobius_cons_B (q : ℕ) (w : List ℕ) :
    (gaussPrefixMobius (q :: w)).B = (gaussPrefixMobius w).D := rfl

@[simp] theorem gaussPrefixMobius_cons_C (q : ℕ) (w : List ℕ) :
    (gaussPrefixMobius (q :: w)).C =
      q * (gaussPrefixMobius w).C + (gaussPrefixMobius w).A := rfl

@[simp] theorem gaussPrefixMobius_cons_D (q : ℕ) (w : List ℕ) :
    (gaussPrefixMobius (q :: w)).D =
      q * (gaussPrefixMobius w).D + (gaussPrefixMobius w).B := rfl

theorem gaussPrefixMobius_BD_eq_terminalPair (w : List ℕ) :
    ((gaussPrefixMobius w).B, (gaussPrefixMobius w).D) =
      cfTerminalPair w := by
  induction w with
  | nil => rfl
  | cons q w ih =>
      change ((gaussPrefixMobius w).D,
          q * (gaussPrefixMobius w).D + (gaussPrefixMobius w).B) =
        ((cfTerminalPair w).2,
          q * (cfTerminalPair w).2 + (cfTerminalPair w).1)
      have hB : (gaussPrefixMobius w).B = (cfTerminalPair w).1 := by
        simpa using congrArg Prod.fst ih
      have hD : (gaussPrefixMobius w).D = (cfTerminalPair w).2 := by
        simpa using congrArg Prod.snd ih
      rw [hB, hD]

theorem gaussPrefixMobius_D_eq_terminalDenominator (w : List ℕ) :
    (gaussPrefixMobius w).D = cfTerminalDenominator w := by
  exact congrArg Prod.snd (gaussPrefixMobius_BD_eq_terminalPair w)

theorem gaussPrefixMobius_determinant (w : List ℕ) :
    ((gaussPrefixMobius w).A : ℤ) * (gaussPrefixMobius w).D -
        ((gaussPrefixMobius w).B : ℤ) * (gaussPrefixMobius w).C =
      (-1 : ℤ) ^ w.length := by
  induction w with
  | nil => norm_num [gaussPrefixMobius]
  | cons q w ih =>
      simp only [gaussPrefixMobius_cons_A, gaussPrefixMobius_cons_B,
        gaussPrefixMobius_cons_C, gaussPrefixMobius_cons_D,
        List.length_cons, pow_succ]
      push_cast
      rw [← ih]
      ring

theorem gaussPrefixMobius_D_pos
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    0 < (gaussPrefixMobius w).D := by
  rw [gaussPrefixMobius_D_eq_terminalDenominator]
  exact cfTerminalDenominator_pos hpos

theorem gaussInverseWord_eq_gaussPrefixMobius
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {x : ℝ} (hx : 0 ≤ x) :
    gaussInverseWord w x =
      (((gaussPrefixMobius w).A : ℝ) * x + (gaussPrefixMobius w).B) /
        (((gaussPrefixMobius w).C : ℝ) * x + (gaussPrefixMobius w).D) := by
  induction w generalizing x with
  | nil => simp [gaussInverseWord, gaussPrefixMobius]
  | cons q w ih =>
      have hq : 0 < q := hpos q (by simp)
      have htail : IsPositiveCFWord w := by
        intro a ha
        exact hpos a (by simp [ha])
      have hD : (0 : ℝ) < (gaussPrefixMobius w).D := by
        exact_mod_cast gaussPrefixMobius_D_pos htail
      have hden : (0 : ℝ) <
          (gaussPrefixMobius w).C * x + (gaussPrefixMobius w).D := by
        positivity
      rw [gaussInverseWord, gaussInverseBranch, ih htail hx]
      simp only [gaussPrefixMobius_cons_A, gaussPrefixMobius_cons_B,
        gaussPrefixMobius_cons_C, gaussPrefixMobius_cons_D]
      push_cast
      field_simp [ne_of_gt hden]
      ring

theorem gaussPrefixMobius_append_singleton (w : List ℕ) (q : ℕ) :
    gaussPrefixMobius (w ++ [q]) =
      ⟨(gaussPrefixMobius w).B,
        (gaussPrefixMobius w).A + q * (gaussPrefixMobius w).B,
        (gaussPrefixMobius w).D,
        (gaussPrefixMobius w).C + q * (gaussPrefixMobius w).D⟩ := by
  induction w with
  | nil =>
      apply GaussPrefixMobius.ext <;> simp [gaussPrefixMobius]
  | cons a w ih =>
      change
        (⟨(gaussPrefixMobius (w ++ [q])).C,
          (gaussPrefixMobius (w ++ [q])).D,
          a * (gaussPrefixMobius (w ++ [q])).C +
            (gaussPrefixMobius (w ++ [q])).A,
          a * (gaussPrefixMobius (w ++ [q])).D +
            (gaussPrefixMobius (w ++ [q])).B⟩ : GaussPrefixMobius) = _
      rw [ih]
      apply GaussPrefixMobius.ext
      · rfl
      · rfl
      · rfl
      · simp only [gaussPrefixMobius_cons_C, gaussPrefixMobius_cons_D]
        ring

theorem mem_gaussHalfOpenPrefixCylinder_append_iff
    (u v : List ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    x ∈ gaussHalfOpenPrefixCylinder (u ++ v) ↔
      x ∈ gaussHalfOpenPrefixCylinder u ∧
        gaussOrbit u.length x ∈ gaussHalfOpenPrefixCylinder v := by
  induction u generalizing x with
  | nil =>
      simp [gaussHalfOpenPrefixCylinder, gaussOrbit, hx]
  | cons q u ih =>
      have hTx : gaussMap x ∈ Ico (0 : ℝ) 1 :=
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      simp only [List.cons_append, gaussHalfOpenPrefixCylinder,
        mem_inter_iff, mem_preimage]
      rw [ih hTx]
      have horbit : gaussOrbit (q :: u).length x =
          gaussOrbit u.length (gaussMap x) := by
        simp [gaussOrbit, Function.iterate_succ_apply]
      rw [horbit]
      tauto

theorem eq_gaussInverseWord_gaussOrbit_of_mem_prefix
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {x : ℝ} (hw : x ∈ gaussHalfOpenPrefixCylinder w) :
    x = gaussInverseWord w (gaussOrbit w.length x) := by
  induction w generalizing x with
  | nil => simp [gaussInverseWord, gaussOrbit]
  | cons q w ih =>
      have hq : 0 < q := hpos q (by simp)
      have htail : IsPositiveCFWord w := by
        intro a ha
        exact hpos a (by simp [ha])
      have hfirst : x ∈ firstDigitCylinder q := hw.1
      have hrest : gaussMap x ∈ gaussHalfOpenPrefixCylinder w := hw.2
      calc
        x = gaussInverseBranch q (gaussMap x) :=
          (gaussInverseBranch_gaussMap hq hfirst).symm
        _ = gaussInverseBranch q
            (gaussInverseWord w (gaussOrbit w.length (gaussMap x))) := by
          congr 1
          exact ih htail hrest
        _ = gaussInverseWord (q :: w)
            (gaussOrbit (q :: w).length x) := by
          simp only [gaussInverseWord, List.length_cons]
          congr 1

theorem gaussDigitAt_eq_of_mem_append_singleton
    {w : List ℕ} {q : ℕ} (hq : 0 < q)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hw : x ∈ gaussHalfOpenPrefixCylinder (w ++ [q])) :
    gaussDigitAt w.length x = q := by
  have hsplit :=
    (mem_gaussHalfOpenPrefixCylinder_append_iff w [q] hx).1 hw
  have hfirst : gaussOrbit w.length x ∈ firstDigitCylinder q := hsplit.2.1
  have hunit := firstDigitCylinder_subset_unit q hq hfirst
  have hdigit : gaussFirstDigit (gaussOrbit w.length x) = (q : ℤ) :=
    (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hunit q hq).2 hfirst
  unfold gaussDigitAt gaussFirstDigitNat
  rw [hdigit]
  simp

theorem gaussBackwardRatio_eq_gaussPrefixMobius
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hw : x ∈ gaussHalfOpenPrefixCylinder w) :
    gaussBackwardRatio w.length x =
      ((gaussPrefixMobius w).C : ℝ) / (gaussPrefixMobius w).D := by
  induction w using List.reverseRecOn generalizing x with
  | nil => simp [gaussBackwardRatio, gaussPrefixMobius]
  | append_singleton w q ih =>
      have hq : 0 < q := hpos q (by simp)
      have hprefixPos : IsPositiveCFWord w := by
        intro a ha
        exact hpos a (by simp [ha])
      have hsplit :=
        (mem_gaussHalfOpenPrefixCylinder_append_iff w [q] hx).1 hw
      have ih' := ih hprefixPos hx hsplit.1
      have hdigit := gaussDigitAt_eq_of_mem_append_singleton hq hx hw
      have hD : (0 : ℝ) < (gaussPrefixMobius w).D := by
        exact_mod_cast gaussPrefixMobius_D_pos hprefixPos
      rw [List.length_append, List.length_singleton, gaussBackwardRatio]
      rw [hdigit, ih', gaussPrefixMobius_append_singleton]
      simp only
      push_cast
      field_simp [ne_of_gt hD]
      ring

theorem gaussInverseWord_sub_terminalRatio
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {x : ℝ} (hx : 0 ≤ x) :
    gaussInverseWord w x -
        ((gaussPrefixMobius w).B : ℝ) / (gaussPrefixMobius w).D =
      ((-1 : ℝ) ^ w.length * x) /
        ((gaussPrefixMobius w).D *
          (((gaussPrefixMobius w).C : ℝ) * x +
            (gaussPrefixMobius w).D)) := by
  have hD : (0 : ℝ) < (gaussPrefixMobius w).D := by
    exact_mod_cast gaussPrefixMobius_D_pos hpos
  have hden : (0 : ℝ) <
      (gaussPrefixMobius w).C * x + (gaussPrefixMobius w).D := by
    positivity
  rw [gaussInverseWord_eq_gaussPrefixMobius hpos hx]
  have hdetZ := gaussPrefixMobius_determinant w
  have hdetR :
      ((gaussPrefixMobius w).A : ℝ) * (gaussPrefixMobius w).D -
          ((gaussPrefixMobius w).B : ℝ) * (gaussPrefixMobius w).C =
        (-1 : ℝ) ^ w.length := by
    exact_mod_cast hdetZ
  field_simp [ne_of_gt hD, ne_of_gt hden]
  nlinarith

theorem abs_gaussInverseWord_sub_terminalRatio
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {x : ℝ} (hx : 0 ≤ x) :
    |gaussInverseWord w x -
        ((gaussPrefixMobius w).B : ℝ) / (gaussPrefixMobius w).D| =
      x /
        ((gaussPrefixMobius w).D *
          (((gaussPrefixMobius w).C : ℝ) * x +
            (gaussPrefixMobius w).D)) := by
  rw [gaussInverseWord_sub_terminalRatio hpos hx, abs_div, abs_mul,
    abs_neg_one_pow, abs_of_nonneg hx]
  have hD : (0 : ℝ) < (gaussPrefixMobius w).D := by
    exact_mod_cast gaussPrefixMobius_D_pos hpos
  have hden : (0 : ℝ) <
      (gaussPrefixMobius w).C * x + (gaussPrefixMobius w).D := by
    positivity
  rw [abs_mul, abs_of_pos hD, abs_of_pos hden]
  simp

end

end Erdos1002

end

-- Erdos1002.GaussRoofIdentity
section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Erdos1002

noncomputable section

def gaussOrbitProduct (n : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range n, gaussOrbit j x

theorem gaussOrbitProduct_eq_prefixDenominator
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hw : x ∈ gaussHalfOpenPrefixCylinder w) :
    gaussOrbitProduct w.length x =
      1 / (((gaussPrefixMobius w).C : ℝ) * gaussOrbit w.length x +
        (gaussPrefixMobius w).D) := by
  induction w using List.reverseRecOn generalizing x with
  | nil => simp [gaussOrbitProduct, gaussPrefixMobius, gaussOrbit]
  | append_singleton w q ih =>
      have hq : 0 < q := hpos q (by simp)
      have hprefixPos : IsPositiveCFWord w := by
        intro a ha
        exact hpos a (by simp [ha])
      have hsplit :=
        (mem_gaussHalfOpenPrefixCylinder_append_iff w [q] hx).1 hw
      have ih' := ih hprefixPos hx hsplit.1
      let y : ℝ := gaussOrbit w.length x
      let z : ℝ := gaussOrbit (w.length + 1) x
      have hyIco : y ∈ Ico (0 : ℝ) 1 := by
        dsimp [y]
        cases w.length with
        | zero => simpa [gaussOrbit] using hx
        | succ n => exact gaussOrbit_succ_mem_Ico n x
      have hyFirst : y ∈ firstDigitCylinder q := by
        exact hsplit.2.1
      have hzIco : z ∈ Ico (0 : ℝ) 1 := by
        dsimp [z]
        simpa [gaussOrbit_succ] using gaussOrbit_succ_mem_Ico w.length x
      have hyEq : y = 1 / ((q : ℝ) + z) := by
        have hbranch := (gaussInverseBranch_gaussMap hq hyFirst).symm
        change y = gaussInverseBranch q (gaussMap y) at hbranch
        have horbit : gaussMap y = z := by
          dsimp [y, z]
          exact (gaussOrbit_succ w.length x).symm
        rw [horbit] at hbranch
        simpa [gaussInverseBranch] using hbranch
      have hqz : (0 : ℝ) < (q : ℝ) + z := by
        have hqR : (0 : ℝ) < q := by exact_mod_cast hq
        linarith [hzIco.1]
      have hD : (0 : ℝ) < (gaussPrefixMobius w).D := by
        exact_mod_cast gaussPrefixMobius_D_pos hprefixPos
      have hC0 : (0 : ℝ) ≤ (gaussPrefixMobius w).C := by positivity
      have hden : (0 : ℝ) <
          ((gaussPrefixMobius w).C : ℝ) * y +
            (gaussPrefixMobius w).D := by
        exact add_pos_of_nonneg_of_pos (mul_nonneg hC0 hyIco.1) hD
      have hfinal : (0 : ℝ) <
          (gaussPrefixMobius w).C + (q : ℝ) * (gaussPrefixMobius w).D +
            z * (gaussPrefixMobius w).D := by
        have hqR : (0 : ℝ) < q := by exact_mod_cast hq
        have hqD : (0 : ℝ) <
            (q : ℝ) * (gaussPrefixMobius w).D := mul_pos hqR hD
        have hzD : (0 : ℝ) ≤
            z * (gaussPrefixMobius w).D := mul_nonneg hzIco.1 hD.le
        linarith
      have hprodSucc :
          gaussOrbitProduct (w.length + 1) x =
            gaussOrbitProduct w.length x * gaussOrbit w.length x := by
        unfold gaussOrbitProduct
        rw [Finset.prod_range_succ]
      change gaussOrbitProduct w.length x =
        1 / (((gaussPrefixMobius w).C : ℝ) * y +
          (gaussPrefixMobius w).D) at ih'
      simp only [List.length_append, List.length_singleton] at ⊢
      rw [gaussPrefixMobius_append_singleton]
      simp only
      rw [hprodSucc]
      change gaussOrbitProduct w.length x * y =
        1 / (((gaussPrefixMobius w).D : ℝ) * z +
          ((gaussPrefixMobius w).C + q * (gaussPrefixMobius w).D : ℕ))
      rw [ih', hyEq]
      push_cast
      field_simp [ne_of_gt hqz, ne_of_gt hD, ne_of_gt hden,
        ne_of_gt hfinal]
      convert (div_self (ne_of_gt hfinal)).symm using 1
      all_goals ring

theorem gaussPrefixMobius_C_le_D
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    (gaussPrefixMobius w).C ≤ (gaussPrefixMobius w).D := by
  induction w using List.reverseRecOn with
  | nil => simp [gaussPrefixMobius]
  | append_singleton w q ih =>
      have hq : 0 < q := hpos q (by simp)
      have hprefixPos : IsPositiveCFWord w := by
        intro a ha
        exact hpos a (by simp [ha])
      rw [gaussPrefixMobius_append_singleton]
      simp only
      exact (Nat.le_mul_of_pos_left _ hq).trans (Nat.le_add_left _ _)

def gaussRoofSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, -Real.log (gaussOrbit j x)

theorem gaussRoofSum_eq_log_prefixDenominator
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hw : x ∈ gaussHalfOpenPrefixCylinder w)
    (hnonzero : ∀ j : ℕ, gaussOrbit j x ≠ 0) :
    gaussRoofSum w.length x =
      Real.log (((gaussPrefixMobius w).C : ℝ) *
        gaussOrbit w.length x + (gaussPrefixMobius w).D) := by
  have hprod := gaussOrbitProduct_eq_prefixDenominator hpos hx hw
  have hlogProd :
      Real.log (gaussOrbitProduct w.length x) =
        ∑ j ∈ Finset.range w.length, Real.log (gaussOrbit j x) := by
    unfold gaussOrbitProduct
    exact Real.log_prod (fun j _hj ↦ hnonzero j)
  calc
    gaussRoofSum w.length x =
        -(∑ j ∈ Finset.range w.length, Real.log (gaussOrbit j x)) := by
      simp [gaussRoofSum, Finset.sum_neg_distrib]
    _ = -Real.log (gaussOrbitProduct w.length x) := by rw [hlogProd]
    _ = -Real.log
        (1 / (((gaussPrefixMobius w).C : ℝ) *
          gaussOrbit w.length x + (gaussPrefixMobius w).D)) := by rw [hprod]
    _ = Real.log (((gaussPrefixMobius w).C : ℝ) *
          gaussOrbit w.length x + (gaussPrefixMobius w).D) := by
      rw [one_div, Real.log_inv, neg_neg]

theorem abs_gaussRoofSum_sub_log_terminalDenominator_le_log_two
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hw : x ∈ gaussHalfOpenPrefixCylinder w)
    (hnonzero : ∀ j : ℕ, gaussOrbit j x ≠ 0) :
    |gaussRoofSum w.length x -
        Real.log (cfTerminalDenominator w : ℝ)| ≤ Real.log 2 := by
  let C : ℝ := (gaussPrefixMobius w).C
  let D : ℝ := (gaussPrefixMobius w).D
  let y : ℝ := gaussOrbit w.length x
  have hroof := gaussRoofSum_eq_log_prefixDenominator
    hpos hx hw hnonzero
  change gaussRoofSum w.length x = Real.log (C * y + D) at hroof
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast gaussPrefixMobius_D_pos hpos
  have hC0 : 0 ≤ C := by positivity
  have hy0 : 0 ≤ y := by
    dsimp [y]
    cases w.length with
    | zero => simpa [gaussOrbit] using hx.1
    | succ n => exact (gaussOrbit_succ_mem_Ico n x).1
  have hy1 : y ≤ 1 := by
    dsimp [y]
    cases w.length with
    | zero => exact hx.2.le
    | succ n => exact (gaussOrbit_succ_mem_Ico n x).2.le
  have hCDNat := gaussPrefixMobius_C_le_D hpos
  have hCD : C ≤ D := by
    dsimp [C, D]
    exact_mod_cast hCDNat
  have hCy : C * y ≤ C := by
    exact mul_le_of_le_one_right hC0 hy1
  have hdenLower : D ≤ C * y + D := by nlinarith [mul_nonneg hC0 hy0]
  have hdenPos : 0 < C * y + D := hD.trans_le hdenLower
  have hdenUpper : C * y + D ≤ 2 * D := by linarith
  have hlogLower : Real.log D ≤ Real.log (C * y + D) :=
    Real.log_le_log hD hdenLower
  have hlogUpper : Real.log (C * y + D) ≤ Real.log (2 * D) :=
    Real.log_le_log hdenPos hdenUpper
  have hlogMul : Real.log (2 * D) = Real.log 2 + Real.log D := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hD.ne']
  rw [hlogMul] at hlogUpper
  have hDterm : D = (cfTerminalDenominator w : ℝ) := by
    dsimp [D]
    rw [gaussPrefixMobius_D_eq_terminalDenominator]
  rw [← hDterm]
  rw [hroof, abs_of_nonneg (sub_nonneg.mpr hlogLower)]
  linarith

end

end Erdos1002

end

-- Erdos1002.EuclideanCylinderOscillation
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos1002

noncomputable section

theorem euclidean_closedCylinder_eq_uIcc {w : List ℕ} (hw : IsPositiveCFWord w) :
    closedGaussPrefixCylinder w = uIcc (gaussInverseWord w 0) (gaussInverseWord w 1) := by
  induction w with
  | nil => simp [closedGaussPrefixCylinder, gaussInverseWord, uIcc_of_le]
  | cons a w ih =>
    have ha : 0 < a := hw a (by simp)
    have ht : IsPositiveCFWord w := fun q hq ↦ hw q (by simp [hq])
    have hsub : uIcc (gaussInverseWord w 0) (gaussInverseWord w 1) ⊆ Icc 0 1 :=
      ih ht ▸ closedGaussPrefixCylinder_subset_unit ht
    change (gaussInverseBranch a ∘ gaussInverseWord w) '' Icc 0 1 = _
    rw [Set.image_comp, ← closedGaussPrefixCylinder, ih ht]
    exact ((continuousOn_gaussInverseBranch a ha).mono hsub).image_uIcc_of_antitoneOn
      ((strictAntiOn_gaussInverseBranch a ha).antitoneOn.mono hsub)

theorem euclidean_cylinder_ae_eq_uIcc {w : List ℕ} (hw : IsPositiveCFWord w) :
    gaussHalfOpenPrefixCylinder w =ᵐ[volume] uIcc (gaussInverseWord w 0) (gaussInverseWord w 1) := by
  have interior {v : List ℕ} (hv : IsPositiveCFWord v) {y : ℝ} (hy : y ∈ Ioo 0 1) :
      gaussInverseWord v y ∈ gaussHalfOpenPrefixCylinder v := by
    induction v with
    | nil => exact ⟨hy.1.le, hy.2⟩
    | cons a v ih =>
      have ha : 0 < a := hv a (by simp)
      have ht : IsPositiveCFWord v := fun q hq ↦ hv q (by simp [hq])
      have hi := gaussInverseWord_mem_Ioo ht hy
      have hc : gaussInverseWord v y ∈ Ico (0 : ℝ) 1 := ⟨hi.1.le, hi.2⟩
      refine ⟨gaussInverseBranch_mem_firstDigitCylinder hc a ha, ?_⟩
      change gaussMap (gaussInverseBranch a (gaussInverseWord v y)) ∈ gaussHalfOpenPrefixCylinder v
      rw [gaussMap_gaussInverseBranch hc a ha]
      exact ih ht
  rw [← euclidean_closedCylinder_eq_uIcc hw]
  filter_upwards [volume.ae_ne (gaussInverseWord w 0), volume.ae_ne (gaussInverseWord w 1)] with x h0 h1
  refine ⟨fun hx ↦ gaussHalfOpenPrefixCylinder_subset_closed hw hx, ?_⟩
  rintro ⟨y, hy, rfl⟩
  apply interior hw
  exact ⟨lt_of_le_of_ne hy.1 (fun e ↦ h0 (congrArg _ e.symm)),
    lt_of_le_of_ne hy.2 (fun e ↦ h1 (congrArg _ e))⟩

theorem euclidean_cylinder_length {w : List ℕ} (hw : IsPositiveCFWord w) :
    volume.real (gaussHalfOpenPrefixCylinder w) =
      1 / ((cfTerminalDenominator w : ℝ) * ((gaussPrefixMobius w).C + (cfTerminalDenominator w : ℝ))) := by
  rw [measureReal_congr (euclidean_cylinder_ae_eq_uIcc hw), Real.volume_real_interval,
    gaussInverseWord_eq_gaussPrefixMobius hw (show (0 : ℝ) ≤ 0 from le_rfl)]
  simp only [mul_zero, zero_add]
  simpa only [mul_one, gaussPrefixMobius_D_eq_terminalDenominator] using
    abs_gaussInverseWord_sub_terminalRatio hw (show (0 : ℝ) ≤ 1 by norm_num)

theorem euclidean_cylinder_length_bounds {w : List ℕ} (hw : IsPositiveCFWord w) :
    1 / (2 * (cfTerminalDenominator w : ℝ) ^ 2) ≤ volume.real (gaussHalfOpenPrefixCylinder w) ∧
      volume.real (gaussHalfOpenPrefixCylinder w) ≤ 1 / (cfTerminalDenominator w : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < cfTerminalDenominator w := by exact_mod_cast cfTerminalDenominator_pos hw
  have hC : ((gaussPrefixMobius w).C : ℝ) ≤ cfTerminalDenominator w := by
    exact_mod_cast (gaussPrefixMobius_D_eq_terminalDenominator w ▸ gaussPrefixMobius_C_le_D hw)
  rw [euclidean_cylinder_length hw]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hC hq.le]
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (gaussPrefixMobius w).C (α := ℝ)) hq.le]

theorem euclidean_cylinder_oscillation {w : List ℕ} (hw : IsPositiveCFWord w)
    (n : ℕ) (Q : ℤ) {ε : ℝ} (hε : 0 < ε)
    (hscale : (cfTerminalDenominator w : ℝ) ^ 2 ≤ ε * n * |(Q : ℝ)|) :
    ‖∫ x in gaussHalfOpenPrefixCylinder w, oscillatoryPhase ((n : ℝ) * Q) x‖ ≤
      (2 / Real.pi) * ε * volume.real (gaussHalfOpenPrefixCylinder w) := by
  let K : ℝ := (n : ℝ) * Q
  have hq : (0 : ℝ) < cfTerminalDenominator w := by exact_mod_cast cfTerminalDenominator_pos hw
  have hs : (cfTerminalDenominator w : ℝ) ^ 2 ≤ ε * |K| := by
    simpa [K, abs_mul, abs_of_nonneg (Nat.cast_nonneg n (α := ℝ)), mul_assoc] using hscale
  have hk : K ≠ 0 := by intro e; rw [e, abs_zero, mul_zero] at hs; nlinarith [sq_pos_of_pos hq]
  have hp := Real.pi_pos
  have hlen := (euclidean_cylinder_length_bounds hw).1
  let a := gaussInverseWord w 0
  let b := gaussInverseWord w 1
  have hab : min a b ≤ max a b := min_le_max
  have heq := setIntegral_congr_set (f := oscillatoryPhase K) (euclidean_cylinder_ae_eq_uIcc hw)
  change (∫ x in gaussHalfOpenPrefixCylinder w, oscillatoryPhase K x) =
      ∫ x in Icc (min a b) (max a b), oscillatoryPhase K x at heq
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab] at heq
  change ‖∫ x in gaussHalfOpenPrefixCylinder w, oscillatoryPhase K x‖ ≤ _
  rw [heq]
  calc
    _ ≤ 1 / (Real.pi * |K|) := norm_intervalIntegral_oscillatoryPhase_le _ _ K hk
    _ ≤ (2 / Real.pi) * ε * (1 / (2 * (cfTerminalDenominator w : ℝ) ^ 2)) := by
      have hk' := abs_pos.mpr hk
      field_simp [hp.ne', hk'.ne', hq.ne']
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) hp.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlen (by positivity)

theorem euclidean_cylinder_phase_freeze {w : List ℕ} (hw : IsPositiveCFWord w)
    (n : ℕ) (Q : ℤ) {ε : ℝ} (hε : 0 < ε)
    (hscale : ε⁻¹ * n * |(Q : ℝ)| ≤ (cfTerminalDenominator w : ℝ) ^ 2)
    {x y : ℝ} (hx : x ∈ gaussHalfOpenPrefixCylinder w) (hy : y ∈ gaussHalfOpenPrefixCylinder w) :
    |(n : ℝ) * Q * (x - y)| ≤ ε := by
  have endpoint {z : ℝ} (hz : z ∈ gaussHalfOpenPrefixCylinder w) :=
    euclidean_closedCylinder_eq_uIcc hw ▸ gaussHalfOpenPrefixCylinder_subset_closed hw hz
  have hd := Real.dist_le_of_mem_uIcc (endpoint hx) (endpoint hy)
  have hd' : |x - y| ≤ volume.real (gaussHalfOpenPrefixCylinder w) := by
    rw [measureReal_congr (euclidean_cylinder_ae_eq_uIcc hw), Real.volume_real_interval, abs_sub_comm]
    simpa only [Real.dist_eq, abs_sub_comm] using hd
  have hq : (0 : ℝ) < cfTerminalDenominator w := by exact_mod_cast cfTerminalDenominator_pos hw
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n (α := ℝ))]
  calc
    _ ≤ (n : ℝ) * |(Q : ℝ)| * (1 / (cfTerminalDenominator w : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (hd'.trans (euclidean_cylinder_length_bounds hw).2) (by positivity)
    _ ≤ ε := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      field_simp [hε.ne'] at hscale
      linarith

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitKernel
section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Erdos1002

noncomputable section

def euclideanReversedRatio (w : List ℕ) : ℝ :=
  ((gaussPrefixMobius w).C : ℝ) / (gaussPrefixMobius w).D

@[simp] theorem euclideanReversedRatio_nil : euclideanReversedRatio [] = 0 := by
  simp [euclideanReversedRatio]

end
end Erdos1002

end

-- Erdos1002.PsiMixing
section

open Filter MeasureTheory Set
open scoped ENNReal Topology ComplexConjugate

namespace Erdos1002

noncomputable section

variable {Ω : Type*}

def EventRelativeMixing (m₁ m₂ : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) (ε : ℝ) : Prop :=
  ∀ A B, @MeasurableSet Ω m₁ A → @MeasurableSet Ω m₂ B →
    |μ.real (A ∩ B) - μ.real A * μ.real B| ≤
      ε * μ.real A * μ.real B

private theorem integral_simpleFunc_mul_eq_double_sum
    [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f g : SimpleFunc Ω ℝ) :
    (∫ ω, f ω * g ω ∂μ) =
      ∑ x ∈ f.range, ∑ y ∈ g.range,
        x * y * μ.real (f ⁻¹' {x} ∩ g ⁻¹' {y}) := by
  classical
  have hp (ω : Ω) :
      f ω * g ω =
        ∑ x ∈ f.range, ∑ y ∈ g.range,
          (f ⁻¹' {x} ∩ g ⁻¹' {y}).indicator (fun _ => x * y) ω := by
    rw [Finset.sum_eq_single (f ω)]
    · rw [Finset.sum_eq_single (g ω)]
      · rw [indicator_of_mem]
        exact ⟨rfl, rfl⟩
      · intro y hy hyne
        rw [indicator_of_notMem]
        exact fun h => hyne h.2.symm
      · exact fun h => (h (SimpleFunc.mem_range_self g ω)).elim
    · intro x hx hxne
      apply Finset.sum_eq_zero
      intro y hy
      rw [indicator_of_notMem]
      exact fun h => hxne h.1.symm
    · exact fun h => (h (SimpleFunc.mem_range_self f ω)).elim
  rw [integral_congr_ae (ae_of_all _ hp)]
  have hInt (x y : ℝ) : Integrable
      ((f ⁻¹' {x} ∩ g ⁻¹' {y}).indicator (fun _ : Ω => x * y)) μ :=
    (integrable_const (x * y)).indicator
      ((f.measurableSet_preimage {x}).inter (g.measurableSet_preimage {y}))
  rw [integral_finsetSum f.range (fun x _ =>
    integrable_finsetSum g.range (fun y _ => hInt x y))]
  congr 1
  ext x
  rw [integral_finsetSum g.range (fun y _ => hInt x y)]
  congr 1
  ext y
  rw [integral_indicator]
  · simp [measureReal_def]
    ring
  · exact (f.measurableSet_preimage {x}).inter (g.measurableSet_preimage {y})

theorem EventRelativeMixing.covariance_simple_nonneg
    (m₁ m₂ : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ε : ℝ)
    (hmix : EventRelativeMixing m₁ m₂ μ ε)
    (f g : SimpleFunc Ω ℝ) (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hfM : ∀ x, @MeasurableSet Ω m₁ (f ⁻¹' {x}))
    (hgM : ∀ y, @MeasurableSet Ω m₂ (g ⁻¹' {y})) :
    |(∫ ω, f ω * g ω ∂μ) - (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ| ≤
      ε * (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ := by
  classical
  rw [integral_simpleFunc_mul_eq_double_sum μ f g,
    SimpleFunc.integral_eq_sum f hfi, SimpleFunc.integral_eq_sum g hgi]
  simp only [smul_eq_mul]
  have hrewrite :
      (∑ x ∈ f.range, ∑ y ∈ g.range,
          x * y * μ.real (f ⁻¹' {x} ∩ g ⁻¹' {y})) -
        (∑ x ∈ f.range, μ.real (f ⁻¹' {x}) * x) *
          ∑ y ∈ g.range, μ.real (g ⁻¹' {y}) * y =
      ∑ x ∈ f.range, ∑ y ∈ g.range, x * y *
        (μ.real (f ⁻¹' {x} ∩ g ⁻¹' {y}) -
          μ.real (f ⁻¹' {x}) * μ.real (g ⁻¹' {y})) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    congr 1
    ext x
    rw [← Finset.sum_sub_distrib]
    congr 1
    ext y
    ring
  rw [hrewrite]
  calc
    |∑ x ∈ f.range, ∑ y ∈ g.range, x * y *
        (μ.real (f ⁻¹' {x} ∩ g ⁻¹' {y}) -
          μ.real (f ⁻¹' {x}) * μ.real (g ⁻¹' {y}))| ≤
        ∑ x ∈ f.range, ∑ y ∈ g.range,
          |x * y * (μ.real (f ⁻¹' {x} ∩ g ⁻¹' {y}) -
            μ.real (f ⁻¹' {x}) * μ.real (g ⁻¹' {y}))| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun x hx => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ f.range, ∑ y ∈ g.range,
        ε * (μ.real (f ⁻¹' {x}) * x) * (μ.real (g ⁻¹' {y}) * y) := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      have hx0 : 0 ≤ x := by
        rw [SimpleFunc.mem_range] at hx
        rcases hx with ⟨ω, rfl⟩
        exact hf0 ω
      have hy0 : 0 ≤ y := by
        rw [SimpleFunc.mem_range] at hy
        rcases hy with ⟨ω, rfl⟩
        exact hg0 ω
      rw [abs_mul, abs_of_nonneg (mul_nonneg hx0 hy0)]
      calc
        x * y * |μ.real (f ⁻¹' {x} ∩ g ⁻¹' {y}) -
            μ.real (f ⁻¹' {x}) * μ.real (g ⁻¹' {y})| ≤
            x * y * (ε * μ.real (f ⁻¹' {x}) * μ.real (g ⁻¹' {y})) := by
          gcongr
          exact hmix _ _ (hfM x) (hgM y)
        _ = ε * (μ.real (f ⁻¹' {x}) * x) *
            (μ.real (g ⁻¹' {y}) * y) := by ring
    _ = ε * (∑ x ∈ f.range, μ.real (f ⁻¹' {x}) * x) *
        ∑ y ∈ g.range, μ.real (g ⁻¹' {y}) * y := by
      calc
        (∑ x ∈ f.range, ∑ y ∈ g.range,
            ε * (μ.real (f ⁻¹' {x}) * x) * (μ.real (g ⁻¹' {y}) * y)) =
            ∑ x ∈ f.range, (ε * (μ.real (f ⁻¹' {x}) * x)) *
              ∑ y ∈ g.range, μ.real (g ⁻¹' {y}) * y := by
          congr 1
          ext x
          rw [Finset.mul_sum]
        _ = (∑ x ∈ f.range, ε * (μ.real (f ⁻¹' {x}) * x)) *
              ∑ y ∈ g.range, μ.real (g ⁻¹' {y}) * y := by
          rw [Finset.sum_mul]
        _ = ε * (∑ x ∈ f.range, μ.real (f ⁻¹' {x}) * x) *
              ∑ y ∈ g.range, μ.real (g ⁻¹' {y}) * y := by
          congr 1
          rw [Finset.mul_sum]

private noncomputable def eapproxReal [m : MeasurableSpace Ω]
    (f : Ω → ℝ) (n : ℕ) : SimpleFunc Ω ℝ :=
  (SimpleFunc.eapprox (fun ω => ENNReal.ofReal (f ω)) n).map ENNReal.toReal

private lemma eapproxReal_apply [m : MeasurableSpace Ω]
    (f : Ω → ℝ) (n : ℕ) (ω : Ω) :
    eapproxReal f n ω =
      ENNReal.toReal (SimpleFunc.eapprox (fun z => ENNReal.ofReal (f z)) n ω) := rfl

private lemma eapproxReal_nonneg [m : MeasurableSpace Ω]
    (f : Ω → ℝ) (n : ℕ) : 0 ≤ eapproxReal f n := by
  intro ω
  rw [eapproxReal_apply]
  exact ENNReal.toReal_nonneg

private lemma eapproxReal_mono [m : MeasurableSpace Ω]
    (f : Ω → ℝ) : Monotone (fun n => (eapproxReal f n : Ω → ℝ)) := by
  intro n k hnk ω
  simp only [eapproxReal_apply]
  apply ENNReal.toReal_mono
  · exact ne_of_lt (SimpleFunc.eapprox_lt_top _ _ _)
  · exact SimpleFunc.monotone_eapprox _ hnk ω

private lemma eapproxReal_le [m : MeasurableSpace Ω]
    {f : Ω → ℝ} (hfM : Measurable f) (hf0 : 0 ≤ f) (n : ℕ) :
    (eapproxReal f n : Ω → ℝ) ≤ f := by
  intro ω
  rw [eapproxReal_apply, ← ENNReal.toReal_ofReal (hf0 ω)]
  apply ENNReal.toReal_mono
  · simp
  · calc
      _ ≤ ⨆ k, SimpleFunc.eapprox (fun z => ENNReal.ofReal (f z)) k ω :=
        le_iSup (fun k => SimpleFunc.eapprox (fun z => ENNReal.ofReal (f z)) k ω) n
      _ = _ := SimpleFunc.iSup_eapprox_apply (ENNReal.measurable_ofReal.comp hfM) ω

private lemma eapproxReal_tendsto [m : MeasurableSpace Ω]
    {f : Ω → ℝ} (hfM : Measurable f) (hf0 : 0 ≤ f) (ω : Ω) :
    Tendsto (fun n => eapproxReal f n ω) atTop (𝓝 (f ω)) := by
  simp only [eapproxReal_apply]
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (hf0 ω)] using
    (ENNReal.continuousAt_toReal (by simp)).tendsto.comp
      (SimpleFunc.tendsto_eapprox (ENNReal.measurable_ofReal.comp hfM) ω)

theorem EventRelativeMixing.covariance_nonneg
    (m₁ m₂ : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ε : ℝ) (hε : 0 ≤ ε)
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀)
    (hmix : EventRelativeMixing m₁ m₂ μ ε)
    {f g : Ω → ℝ}
    (hfM : @Measurable Ω ℝ m₁ (borel ℝ) f)
    (hgM : @Measurable Ω ℝ m₂ (borel ℝ) g)
    (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) :
    Integrable (fun ω => f ω * g ω) μ ∧
      |(∫ ω, f ω * g ω ∂μ) -
          (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ| ≤
        ε * (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ := by
  let fs (n : ℕ) : @SimpleFunc Ω m₁ ℝ := @eapproxReal Ω m₁ f n
  let gs (n : ℕ) : @SimpleFunc Ω m₂ ℝ := @eapproxReal Ω m₂ g n
  let F (n : ℕ) : @SimpleFunc Ω m₀ ℝ := (fs n).toLargerSpace hm₁
  let G (n : ℕ) : @SimpleFunc Ω m₀ ℝ := (gs n).toLargerSpace hm₂
  have hFM0 : @Measurable Ω ℝ m₀ (borel ℝ) f := hfM.mono hm₁ le_rfl
  have hGM0 : @Measurable Ω ℝ m₀ (borel ℝ) g := hgM.mono hm₂ le_rfl
  have hF0 (n : ℕ) : 0 ≤ F n := by
    intro ω
    exact @eapproxReal_nonneg Ω m₁ f n ω
  have hG0 (n : ℕ) : 0 ≤ G n := by
    intro ω
    exact @eapproxReal_nonneg Ω m₂ g n ω
  have hFle (n : ℕ) : (F n : Ω → ℝ) ≤ f := by
    simpa [F, fs, SimpleFunc.coe_toLargerSpace_eq] using
      (@eapproxReal_le Ω m₁ f hfM hf0 n)
  have hGle (n : ℕ) : (G n : Ω → ℝ) ≤ g := by
    simpa [G, gs, SimpleFunc.coe_toLargerSpace_eq] using
      (@eapproxReal_le Ω m₂ g hgM hg0 n)
  have hFmono : Monotone (fun n => (F n : Ω → ℝ)) := by
    simpa [F, fs, SimpleFunc.coe_toLargerSpace_eq] using
      (@eapproxReal_mono Ω m₁ f)
  have hGmono : Monotone (fun n => (G n : Ω → ℝ)) := by
    simpa [G, gs, SimpleFunc.coe_toLargerSpace_eq] using
      (@eapproxReal_mono Ω m₂ g)
  have hFtend (ω : Ω) : Tendsto (fun n => F n ω) atTop (𝓝 (f ω)) := by
    simpa [F, fs, SimpleFunc.coe_toLargerSpace_eq] using
      (@eapproxReal_tendsto Ω m₁ f hfM hf0 ω)
  have hGtend (ω : Ω) : Tendsto (fun n => G n ω) atTop (𝓝 (g ω)) := by
    simpa [G, gs, SimpleFunc.coe_toLargerSpace_eq] using
      (@eapproxReal_tendsto Ω m₂ g hgM hg0 ω)
  have hFint (n : ℕ) : Integrable (F n : Ω → ℝ) μ := by
    apply hfi.mono' (F n).measurable.aestronglyMeasurable
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 n ω)]
    exact hFle n ω
  have hGint (n : ℕ) : Integrable (G n : Ω → ℝ) μ := by
    apply hgi.mono' (G n).measurable.aestronglyMeasurable
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 n ω)]
    exact hGle n ω
  have hsimple (n : ℕ) :
      |(∫ ω, F n ω * G n ω ∂μ) -
          (∫ ω, F n ω ∂μ) * ∫ ω, G n ω ∂μ| ≤
        ε * (∫ ω, F n ω ∂μ) * ∫ ω, G n ω ∂μ := by
    apply hmix.covariance_simple_nonneg m₁ m₂ μ ε (F n) (G n)
      (hFint n) (hGint n) (hF0 n) (hG0 n)
    · intro x
      simpa [F, fs, SimpleFunc.coe_toLargerSpace_eq] using
        (@SimpleFunc.measurableSet_preimage Ω ℝ m₁ (fs n) {x})
    · intro y
      simpa [G, gs, SimpleFunc.coe_toLargerSpace_eq] using
        (@SimpleFunc.measurableSet_preimage Ω ℝ m₂ (gs n) {y})
  have hFGint (n : ℕ) : Integrable (fun ω => F n ω * G n ω) μ := by
    let H : SimpleFunc Ω ℝ := F n * G n
    have hi := (integrable_const (μ := μ) (1 : ℝ)).bdd_mul
      H.measurable.aestronglyMeasurable
      (c := ∑ x ∈ H.range, ‖x‖)
    have hb : ∀ᵐ ω ∂μ, ‖H ω‖ ≤ ∑ x ∈ H.range, ‖x‖ := by
      filter_upwards [] with ω
      exact Finset.single_le_sum (fun x hx => norm_nonneg x) (H.mem_range_self ω)
    have := hi hb
    simpa [H] using this
  have hFint_nonneg (n : ℕ) : 0 ≤ ∫ ω, F n ω ∂μ :=
    integral_nonneg (hF0 n)
  have hGint_nonneg (n : ℕ) : 0 ≤ ∫ ω, G n ω ∂μ :=
    integral_nonneg (hG0 n)
  have hFint_le (n : ℕ) : (∫ ω, F n ω ∂μ) ≤ ∫ ω, f ω ∂μ :=
    integral_mono (hFint n) hfi (hFle n)
  have hGint_le (n : ℕ) : (∫ ω, G n ω ∂μ) ≤ ∫ ω, g ω ∂μ :=
    integral_mono (hGint n) hgi (hGle n)
  have hprod_int_bound (n : ℕ) :
      (∫ ω, F n ω * G n ω ∂μ) ≤
        (1 + ε) * (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ := by
    have habs := hsimple n
    have hone :
        (∫ ω, F n ω * G n ω ∂μ) -
            (∫ ω, F n ω ∂μ) * ∫ ω, G n ω ∂μ ≤
          ε * (∫ ω, F n ω ∂μ) * ∫ ω, G n ω ∂μ :=
      (le_abs_self _).trans habs
    calc
      (∫ ω, F n ω * G n ω ∂μ) ≤
          (1 + ε) * (∫ ω, F n ω ∂μ) * ∫ ω, G n ω ∂μ := by
        linarith
      _ ≤ (1 + ε) * (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ := by
        have h1e : 0 ≤ 1 + ε := by linarith
        have hfI0 : 0 ≤ ∫ ω, f ω ∂μ := integral_nonneg hf0
        have hgI0 : 0 ≤ ∫ ω, g ω ∂μ := integral_nonneg hg0
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hFint_le n) h1e)
          (hGint_le n) (hGint_nonneg n) (mul_nonneg h1e hfI0)
  have hprod0 (n : ℕ) : 0 ≤ fun ω => F n ω * G n ω := fun ω =>
    mul_nonneg (hF0 n ω) (hG0 n ω)
  have hprod_mono : Monotone (fun n ω => F n ω * G n ω) := by
    intro n k hnk ω
    exact mul_le_mul (hFmono hnk ω) (hGmono hnk ω) (hG0 n ω) (hF0 k ω)
  have hprod_tend (ω : Ω) :
      Tendsto (fun n => F n ω * G n ω) atTop (𝓝 (f ω * g ω)) :=
    (hFtend ω).mul (hGtend ω)
  have hfgM0 : Measurable (fun ω => f ω * g ω) := hFM0.mul hGM0
  have hfg0 : 0 ≤ fun ω => f ω * g ω := fun ω => mul_nonneg (hf0 ω) (hg0 ω)
  have hsup (ω : Ω) :
      (⨆ n, ENNReal.ofReal (F n ω * G n ω)) = ENNReal.ofReal (f ω * g ω) := by
    apply iSup_eq_of_tendsto
    · intro n k hnk
      exact ENNReal.ofReal_le_ofReal (hprod_mono hnk ω)
    · exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hprod_tend ω)
  have hlintegral_bound :
      (∫⁻ ω, ENNReal.ofReal (f ω * g ω) ∂μ) ≤
        ENNReal.ofReal ((1 + ε) * (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ) := by
    calc
      (∫⁻ ω, ENNReal.ofReal (f ω * g ω) ∂μ) =
          ∫⁻ ω, ⨆ n, ENNReal.ofReal (F n ω * G n ω) ∂μ := by
        apply lintegral_congr
        intro ω
        exact (hsup ω).symm
      _ = ⨆ n, ∫⁻ ω, ENNReal.ofReal (F n ω * G n ω) ∂μ := by
        apply lintegral_iSup
        · intro n
          exact ((F n).measurable.mul (G n).measurable).ennreal_ofReal
        · intro n k hnk ω
          exact ENNReal.ofReal_le_ofReal (hprod_mono hnk ω)
      _ ≤ ENNReal.ofReal ((1 + ε) * (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ) := by
        apply iSup_le
        intro n
        rw [← ofReal_integral_eq_lintegral_ofReal (hFGint n)
          (Eventually.of_forall (hprod0 n))]
        exact ENNReal.ofReal_le_ofReal (hprod_int_bound n)
  have hfgInt : Integrable (fun ω => f ω * g ω) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      hfgM0.aestronglyMeasurable (Eventually.of_forall hfg0)).mp
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlintegral_bound
  have hFtend_int : Tendsto (fun n => ∫ ω, F n ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) :=
    integral_tendsto_of_tendsto_of_monotone hFint hfi
      (Eventually.of_forall fun ω => fun n k hnk => hFmono hnk ω)
      (Eventually.of_forall hFtend)
  have hGtend_int : Tendsto (fun n => ∫ ω, G n ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) :=
    integral_tendsto_of_tendsto_of_monotone hGint hgi
      (Eventually.of_forall fun ω => fun n k hnk => hGmono hnk ω)
      (Eventually.of_forall hGtend)
  have hprodtend_int :
      Tendsto (fun n => ∫ ω, F n ω * G n ω ∂μ) atTop
        (𝓝 (∫ ω, f ω * g ω ∂μ)) :=
    integral_tendsto_of_tendsto_of_monotone hFGint hfgInt
      (Eventually.of_forall fun ω => fun n k hnk => hprod_mono hnk ω)
      (Eventually.of_forall hprod_tend)
  have hlhs : Tendsto (fun n =>
      |(∫ ω, F n ω * G n ω ∂μ) -
        (∫ ω, F n ω ∂μ) * ∫ ω, G n ω ∂μ|) atTop
      (𝓝 |(∫ ω, f ω * g ω ∂μ) -
        (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ|) :=
    (hprodtend_int.sub (hFtend_int.mul hGtend_int)).abs
  have hrhs : Tendsto (fun n =>
      ε * (∫ ω, F n ω ∂μ) * ∫ ω, G n ω ∂μ) atTop
      (𝓝 (ε * (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ)) :=
    (tendsto_const_nhds.mul hFtend_int).mul hGtend_int
  have hlimit :
      |(∫ ω, f ω * g ω ∂μ) -
        (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ| ≤
      ε * (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ :=
    le_of_tendsto_of_tendsto' hlhs hrhs hsimple
  exact ⟨hfgInt, hlimit⟩

private lemma measurable_posPart {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω => (f ω)⁺) := by
  simpa only [posPart] using hf.max measurable_const

private lemma measurable_negPart {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable f) : Measurable (fun ω => (f ω)⁻) := by
  simpa only [negPart, Pi.neg_apply] using hf.neg.max measurable_const

private lemma integrable_posPart [m : MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hfM : Measurable f) (hfi : Integrable f μ) :
    Integrable (fun ω => (f ω)⁺) μ := by
  apply hfi.norm.mono' (measurable_posPart hfM).aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _)]
  change max (f ω) 0 ≤ ‖f ω‖
  rw [Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)

private lemma integrable_negPart [m : MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hfM : Measurable f) (hfi : Integrable f μ) :
    Integrable (fun ω => (f ω)⁻) μ := by
  apply hfi.norm.mono' (measurable_negPart hfM).aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (negPart_nonneg _)]
  change max (-f ω) 0 ≤ ‖f ω‖
  rw [Real.norm_eq_abs]
  exact max_le (neg_le_abs _) (abs_nonneg _)

theorem EventRelativeMixing.covariance_real
    (m₁ m₂ : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ε : ℝ) (hε : 0 ≤ ε)
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀)
    (hmix : EventRelativeMixing m₁ m₂ μ ε)
    {f g : Ω → ℝ}
    (hfM : @Measurable Ω ℝ m₁ (borel ℝ) f)
    (hgM : @Measurable Ω ℝ m₂ (borel ℝ) g)
    (hfi : Integrable f μ) (hgi : Integrable g μ) :
    Integrable (fun ω => f ω * g ω) μ ∧
      |(∫ ω, f ω * g ω ∂μ) -
          (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ| ≤
        ε * (∫ ω, |f ω| ∂μ) * ∫ ω, |g ω| ∂μ := by
  let fp : Ω → ℝ := fun ω => (f ω)⁺
  let fm : Ω → ℝ := fun ω => (f ω)⁻
  let gp : Ω → ℝ := fun ω => (g ω)⁺
  let gm : Ω → ℝ := fun ω => (g ω)⁻
  have hfpM : @Measurable Ω ℝ m₁ (borel ℝ) fp := measurable_posPart hfM
  have hfmM : @Measurable Ω ℝ m₁ (borel ℝ) fm := measurable_negPart hfM
  have hgpM : @Measurable Ω ℝ m₂ (borel ℝ) gp := measurable_posPart hgM
  have hgmM : @Measurable Ω ℝ m₂ (borel ℝ) gm := measurable_negPart hgM
  have hfM0 : @Measurable Ω ℝ m₀ (borel ℝ) f := hfM.mono hm₁ le_rfl
  have hgM0 : @Measurable Ω ℝ m₀ (borel ℝ) g := hgM.mono hm₂ le_rfl
  have hfpI : Integrable fp μ := integrable_posPart hfM0 hfi
  have hfmI : Integrable fm μ := integrable_negPart hfM0 hfi
  have hgpI : Integrable gp μ := integrable_posPart hgM0 hgi
  have hgmI : Integrable gm μ := integrable_negPart hgM0 hgi
  have hpp := hmix.covariance_nonneg m₁ m₂ μ ε hε hm₁ hm₂
    hfpM hgpM hfpI hgpI (fun ω => posPart_nonneg _) (fun ω => posPart_nonneg _)
  have hpm := hmix.covariance_nonneg m₁ m₂ μ ε hε hm₁ hm₂
    hfpM hgmM hfpI hgmI (fun ω => posPart_nonneg _) (fun ω => negPart_nonneg _)
  have hmp := hmix.covariance_nonneg m₁ m₂ μ ε hε hm₁ hm₂
    hfmM hgpM hfmI hgpI (fun ω => negPart_nonneg _) (fun ω => posPart_nonneg _)
  have hmm := hmix.covariance_nonneg m₁ m₂ μ ε hε hm₁ hm₂
    hfmM hgmM hfmI hgmI (fun ω => negPart_nonneg _) (fun ω => negPart_nonneg _)
  have hfgI : Integrable (fun ω => f ω * g ω) μ := by
    have hcomb := ((hpp.1.sub hpm.1).sub hmp.1).add hmm.1
    apply hcomb.congr
    filter_upwards [] with ω
    dsimp [fp, fm, gp, gm]
    calc
      (f ω)⁺ * (g ω)⁺ - (f ω)⁺ * (g ω)⁻ -
          (f ω)⁻ * (g ω)⁺ + (f ω)⁻ * (g ω)⁻ =
          ((f ω)⁺ - (f ω)⁻) * ((g ω)⁺ - (g ω)⁻) := by ring
      _ = f ω * g ω := by rw [posPart_sub_negPart, posPart_sub_negPart]
  have hIf : (∫ ω, f ω ∂μ) = (∫ ω, fp ω ∂μ) - ∫ ω, fm ω ∂μ := by
    rw [← integral_sub hfpI hfmI]
    apply integral_congr_ae
    filter_upwards [] with ω
    exact (posPart_sub_negPart (f ω)).symm
  have hIg : (∫ ω, g ω ∂μ) = (∫ ω, gp ω ∂μ) - ∫ ω, gm ω ∂μ := by
    rw [← integral_sub hgpI hgmI]
    apply integral_congr_ae
    filter_upwards [] with ω
    exact (posPart_sub_negPart (g ω)).symm
  have hIfg : (∫ ω, f ω * g ω ∂μ) =
      ((∫ ω, fp ω * gp ω ∂μ) - ∫ ω, fp ω * gm ω ∂μ) -
        (∫ ω, fm ω * gp ω ∂μ) + ∫ ω, fm ω * gm ω ∂μ := by
    calc
      (∫ ω, f ω * g ω ∂μ) = ∫ ω,
          (fp ω * gp ω - fp ω * gm ω) - fm ω * gp ω + fm ω * gm ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        dsimp [fp, fm, gp, gm]
        calc
          f ω * g ω = ((f ω)⁺ - (f ω)⁻) * ((g ω)⁺ - (g ω)⁻) := by
            rw [posPart_sub_negPart, posPart_sub_negPart]
          _ = ((f ω)⁺ * (g ω)⁺ - (f ω)⁺ * (g ω)⁻) -
              (f ω)⁻ * (g ω)⁺ + (f ω)⁻ * (g ω)⁻ := by ring
      _ = _ := by
        calc
          (∫ ω, (fp ω * gp ω - fp ω * gm ω) - fm ω * gp ω +
              fm ω * gm ω ∂μ) =
              (∫ ω, (fp ω * gp ω - fp ω * gm ω) - fm ω * gp ω ∂μ) +
                ∫ ω, fm ω * gm ω ∂μ := by
            simpa only [Pi.add_apply, Pi.sub_apply] using
              integral_add ((hpp.1.sub hpm.1).sub hmp.1) hmm.1
          _ = ((∫ ω, fp ω * gp ω - fp ω * gm ω ∂μ) -
                ∫ ω, fm ω * gp ω ∂μ) + ∫ ω, fm ω * gm ω ∂μ := by
            congr 1
            simpa only [Pi.sub_apply] using
              integral_sub (hpp.1.sub hpm.1) hmp.1
          _ = _ := by
            congr 2
            simpa only [Pi.sub_apply] using integral_sub hpp.1 hpm.1
  have hfabs : (∫ ω, |f ω| ∂μ) =
      (∫ ω, fp ω ∂μ) + ∫ ω, fm ω ∂μ := by
    rw [← integral_add hfpI hfmI]
    apply integral_congr_ae
    filter_upwards [] with ω
    exact (posPart_add_negPart (f ω)).symm
  have hgabs : (∫ ω, |g ω| ∂μ) =
      (∫ ω, gp ω ∂μ) + ∫ ω, gm ω ∂μ := by
    rw [← integral_add hgpI hgmI]
    apply integral_congr_ae
    filter_upwards [] with ω
    exact (posPart_add_negPart (g ω)).symm
  let Cpp : ℝ := (∫ ω, fp ω * gp ω ∂μ) -
    (∫ ω, fp ω ∂μ) * ∫ ω, gp ω ∂μ
  let Cpm : ℝ := (∫ ω, fp ω * gm ω ∂μ) -
    (∫ ω, fp ω ∂μ) * ∫ ω, gm ω ∂μ
  let Cmp : ℝ := (∫ ω, fm ω * gp ω ∂μ) -
    (∫ ω, fm ω ∂μ) * ∫ ω, gp ω ∂μ
  let Cmm : ℝ := (∫ ω, fm ω * gm ω ∂μ) -
    (∫ ω, fm ω ∂μ) * ∫ ω, gm ω ∂μ
  have hcov : (∫ ω, f ω * g ω ∂μ) -
      (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ = Cpp - Cpm - Cmp + Cmm := by
    rw [hIfg, hIf, hIg]
    simp only [Cpp, Cpm, Cmp, Cmm]
    ring
  refine ⟨hfgI, ?_⟩
  rw [hcov, hfabs, hgabs]
  calc
    |Cpp - Cpm - Cmp + Cmm| ≤ |Cpp| + |Cpm| + |Cmp| + |Cmm| := by
      calc
        _ ≤ |Cpp - Cpm - Cmp| + |Cmm| := abs_add_le _ _
        _ ≤ (|Cpp - Cpm| + |Cmp|) + |Cmm| := by gcongr; exact abs_sub _ _
        _ ≤ (|Cpp| + |Cpm| + |Cmp|) + |Cmm| := by gcongr; exact abs_sub _ _
    _ ≤ (ε * (∫ ω, fp ω ∂μ) * ∫ ω, gp ω ∂μ) +
          (ε * (∫ ω, fp ω ∂μ) * ∫ ω, gm ω ∂μ) +
          (ε * (∫ ω, fm ω ∂μ) * ∫ ω, gp ω ∂μ) +
          (ε * (∫ ω, fm ω ∂μ) * ∫ ω, gm ω ∂μ) := by
      exact add_le_add (add_le_add (add_le_add hpp.2 hpm.2) hmp.2) hmm.2
    _ = ε * ((∫ ω, fp ω ∂μ) + ∫ ω, fm ω ∂μ) *
          ((∫ ω, gp ω ∂μ) + ∫ ω, gm ω ∂μ) := by ring

theorem EventRelativeMixing.covariance_complex
    (m₁ m₂ : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ε : ℝ) (hε : 0 ≤ ε)
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀)
    (hmix : EventRelativeMixing m₁ m₂ μ ε)
    {f g : Ω → ℂ}
    (hfM : @Measurable Ω ℂ m₁ (borel ℂ) f)
    (hgM : @Measurable Ω ℂ m₂ (borel ℂ) g)
    (hfi : Integrable f μ) (hgi : Integrable g μ) :
    Integrable (fun ω => f ω * g ω) μ ∧
      ‖(∫ ω, f ω * g ω ∂μ) -
          (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ‖ ≤
        4 * ε * (∫ ω, ‖f ω‖ ∂μ) * ∫ ω, ‖g ω‖ ∂μ := by
  let fr : Ω → ℝ := fun ω => (f ω).re
  let fi : Ω → ℝ := fun ω => (f ω).im
  let gr : Ω → ℝ := fun ω => (g ω).re
  let gi : Ω → ℝ := fun ω => (g ω).im
  have hfrM : @Measurable Ω ℝ m₁ (borel ℝ) fr :=
    Complex.continuous_re.measurable.comp hfM
  have hfiM : @Measurable Ω ℝ m₁ (borel ℝ) fi :=
    Complex.continuous_im.measurable.comp hfM
  have hgrM : @Measurable Ω ℝ m₂ (borel ℝ) gr :=
    Complex.continuous_re.measurable.comp hgM
  have hgiM : @Measurable Ω ℝ m₂ (borel ℝ) gi :=
    Complex.continuous_im.measurable.comp hgM
  have hfrI : Integrable fr μ := hfi.re
  have hfiI : Integrable fi μ := hfi.im
  have hgrI : Integrable gr μ := hgi.re
  have hgiI : Integrable gi μ := hgi.im
  have hrr := hmix.covariance_real m₁ m₂ μ ε hε hm₁ hm₂ hfrM hgrM hfrI hgrI
  have hri := hmix.covariance_real m₁ m₂ μ ε hε hm₁ hm₂ hfrM hgiM hfrI hgiI
  have hir := hmix.covariance_real m₁ m₂ μ ε hε hm₁ hm₂ hfiM hgrM hfiI hgrI
  have hii := hmix.covariance_real m₁ m₂ μ ε hε hm₁ hm₂ hfiM hgiM hfiI hgiI
  have hfgI : Integrable (fun ω => f ω * g ω) μ := by
    apply Integrable.re_im_iff.mp
    constructor
    · simpa only [RCLike.re_eq_complex_re, Complex.mul_re, Pi.sub_def, fr, fi, gr, gi] using hrr.1.sub hii.1
    · simpa only [RCLike.im_eq_complex_im, Complex.mul_im, Pi.add_def, fr, fi, gr, gi] using hri.1.add hir.1
  let Crr : ℝ := (∫ ω, fr ω * gr ω ∂μ) -
    (∫ ω, fr ω ∂μ) * ∫ ω, gr ω ∂μ
  let Cri : ℝ := (∫ ω, fr ω * gi ω ∂μ) -
    (∫ ω, fr ω ∂μ) * ∫ ω, gi ω ∂μ
  let Cir : ℝ := (∫ ω, fi ω * gr ω ∂μ) -
    (∫ ω, fi ω ∂μ) * ∫ ω, gr ω ∂μ
  let Cii : ℝ := (∫ ω, fi ω * gi ω ∂μ) -
    (∫ ω, fi ω ∂μ) * ∫ ω, gi ω ∂μ
  let Z : ℂ := (∫ ω, f ω * g ω ∂μ) -
    (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ
  have hfg_re : (∫ ω, f ω * g ω ∂μ).re =
      ∫ ω, fr ω * gr ω - fi ω * gi ω ∂μ := by
    simpa only [RCLike.re_eq_complex_re, Complex.mul_re, fr, fi, gr, gi] using (integral_re hfgI).symm
  have hfg_im : (∫ ω, f ω * g ω ∂μ).im =
      ∫ ω, fr ω * gi ω + fi ω * gr ω ∂μ := by
    simpa only [RCLike.im_eq_complex_im, Complex.mul_im, fr, fi, gr, gi] using (integral_im hfgI).symm
  have hf_re : (∫ ω, f ω ∂μ).re = ∫ ω, fr ω ∂μ := by
    simpa only [RCLike.re_eq_complex_re, fr] using (integral_re hfi).symm
  have hf_im : (∫ ω, f ω ∂μ).im = ∫ ω, fi ω ∂μ := by
    simpa only [RCLike.im_eq_complex_im, fi] using (integral_im hfi).symm
  have hg_re : (∫ ω, g ω ∂μ).re = ∫ ω, gr ω ∂μ := by
    simpa only [RCLike.re_eq_complex_re, gr] using (integral_re hgi).symm
  have hg_im : (∫ ω, g ω ∂μ).im = ∫ ω, gi ω ∂μ := by
    simpa only [RCLike.im_eq_complex_im, gi] using (integral_im hgi).symm
  have hZre : Z.re = Crr - Cii := by
    dsimp only [Z, Crr, Cii]
    rw [Complex.sub_re, Complex.mul_re, hfg_re, hf_re, hf_im, hg_re, hg_im]
    rw [integral_sub hrr.1 hii.1]
    ring
  have hZim : Z.im = Cri + Cir := by
    dsimp only [Z, Cri, Cir]
    rw [Complex.sub_im, Complex.mul_im, hfg_im, hf_re, hf_im, hg_re, hg_im]
    rw [integral_add hri.1 hir.1]
    ring
  have hfr_abs : (∫ ω, |fr ω| ∂μ) ≤ ∫ ω, ‖f ω‖ ∂μ := by
    apply integral_mono hfrI.norm hfi.norm
    intro ω
    exact Complex.abs_re_le_norm (f ω)
  have hfi_abs : (∫ ω, |fi ω| ∂μ) ≤ ∫ ω, ‖f ω‖ ∂μ := by
    apply integral_mono hfiI.norm hfi.norm
    intro ω
    exact Complex.abs_im_le_norm (f ω)
  have hgr_abs : (∫ ω, |gr ω| ∂μ) ≤ ∫ ω, ‖g ω‖ ∂μ := by
    apply integral_mono hgrI.norm hgi.norm
    intro ω
    exact Complex.abs_re_le_norm (g ω)
  have hgi_abs : (∫ ω, |gi ω| ∂μ) ≤ ∫ ω, ‖g ω‖ ∂μ := by
    apply integral_mono hgiI.norm hgi.norm
    intro ω
    exact Complex.abs_im_le_norm (g ω)
  have hf_norm0 : 0 ≤ ∫ ω, ‖f ω‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hg_norm0 : 0 ≤ ∫ ω, ‖g ω‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hcommon {a b : Ω → ℝ}
      (ha0 : 0 ≤ ∫ ω, |a ω| ∂μ) (hb0 : 0 ≤ ∫ ω, |b ω| ∂μ)
      (ha : (∫ ω, |a ω| ∂μ) ≤ ∫ ω, ‖f ω‖ ∂μ)
      (hb : (∫ ω, |b ω| ∂μ) ≤ ∫ ω, ‖g ω‖ ∂μ) :
      ε * (∫ ω, |a ω| ∂μ) * ∫ ω, |b ω| ∂μ ≤
        ε * (∫ ω, ‖f ω‖ ∂μ) * ∫ ω, ‖g ω‖ ∂μ := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha hε) hb hb0
      (mul_nonneg hε hf_norm0)
  have hrr' : |Crr| ≤ ε * (∫ ω, ‖f ω‖ ∂μ) * ∫ ω, ‖g ω‖ ∂μ :=
    hrr.2.trans (hcommon (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _) hfr_abs hgr_abs)
  have hri' : |Cri| ≤ ε * (∫ ω, ‖f ω‖ ∂μ) * ∫ ω, ‖g ω‖ ∂μ :=
    hri.2.trans (hcommon (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _) hfr_abs hgi_abs)
  have hir' : |Cir| ≤ ε * (∫ ω, ‖f ω‖ ∂μ) * ∫ ω, ‖g ω‖ ∂μ :=
    hir.2.trans (hcommon (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _) hfi_abs hgr_abs)
  have hii' : |Cii| ≤ ε * (∫ ω, ‖f ω‖ ∂μ) * ∫ ω, ‖g ω‖ ∂μ :=
    hii.2.trans (hcommon (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _) hfi_abs hgi_abs)
  refine ⟨hfgI, ?_⟩
  change ‖Z‖ ≤ _
  calc
    ‖Z‖ ≤ |Z.re| + |Z.im| := Complex.norm_le_abs_re_add_abs_im Z
    _ = |Crr - Cii| + |Cri + Cir| := by rw [hZre, hZim]
    _ ≤ (|Crr| + |Cii|) + (|Cri| + |Cir|) := add_le_add (abs_sub _ _) (abs_add_le _ _)
    _ ≤ 4 * ε * (∫ ω, ‖f ω‖ ∂μ) * ∫ ω, ‖g ω‖ ∂μ := by
      linarith

end

end Erdos1002

end

-- Erdos1002.RareEventMixing
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos1002

noncomputable section

variable {Omega : Type*}

def orderedEventIntersection : List (Set Omega) → Set Omega
  | [] => univ
  | A :: events => A ∩ orderedEventIntersection events

@[simp]
theorem orderedEventIntersection_nil :
    orderedEventIntersection ([] : List (Set Omega)) = univ := rfl

@[simp]
theorem orderedEventIntersection_cons (A : Set Omega) (events : List (Set Omega)) :
    orderedEventIntersection (A :: events) = A ∩ orderedEventIntersection events := rfl

def eventProbabilityProduct [MeasurableSpace Omega]
    (mu : Measure Omega) (events : List (Set Omega)) : ℝ :=
  (events.map mu.real).prod

@[simp]
theorem eventProbabilityProduct_nil [MeasurableSpace Omega] (mu : Measure Omega) :
    eventProbabilityProduct mu [] = 1 := rfl

@[simp]
theorem eventProbabilityProduct_cons [MeasurableSpace Omega]
    (mu : Measure Omega) (A : Set Omega) (events : List (Set Omega)) :
    eventProbabilityProduct mu (A :: events) =
      mu.real A * eventProbabilityProduct mu events := rfl

def relativeErrorMultiplier (errors : List ℝ) : ℝ :=
  (errors.map fun epsilon ↦ 1 + epsilon).prod

@[simp]
theorem relativeErrorMultiplier_nil : relativeErrorMultiplier [] = 1 := rfl

@[simp]
theorem relativeErrorMultiplier_cons (epsilon : ℝ) (errors : List ℝ) :
    relativeErrorMultiplier (epsilon :: errors) =
      (1 + epsilon) * relativeErrorMultiplier errors := rfl

inductive SequentialEventRelativeMixing [MeasurableSpace Omega]
    (mu : Measure Omega) : List ℝ → List (Set Omega) → Prop
  | nil : SequentialEventRelativeMixing mu [] []
  | singleton (A : Set Omega) : SequentialEventRelativeMixing mu [] [A]
  | cons {epsilon : ℝ} {errors : List ℝ} {A B : Set Omega}
      {events : List (Set Omega)}
      (head :
        |mu.real (A ∩ orderedEventIntersection (B :: events)) -
            mu.real A * mu.real (orderedEventIntersection (B :: events))| ≤
          epsilon * mu.real A *
            mu.real (orderedEventIntersection (B :: events)))
      (tail : SequentialEventRelativeMixing mu errors (B :: events)) :
      SequentialEventRelativeMixing mu (epsilon :: errors) (A :: B :: events)

theorem measurableSet_orderedEventIntersection [m : MeasurableSpace Omega]
    {events : List (Set Omega)}
    (hEvents : ∀ A ∈ events, @MeasurableSet Omega m A) :
    @MeasurableSet Omega m (orderedEventIntersection events) := by
  induction events with
  | nil => exact MeasurableSet.univ
  | cons A events ih =>
      exact (hEvents A (by simp)).inter <|
        ih fun B hB ↦ hEvents B (by simp [hB])

theorem relativeErrorMultiplier_nonneg {errors : List ℝ}
    (herrors : ∀ epsilon ∈ errors, 0 ≤ epsilon) :
    0 ≤ relativeErrorMultiplier errors := by
  induction errors with
  | nil => simp
  | cons epsilon errors ih =>
      rw [relativeErrorMultiplier_cons]
      exact mul_nonneg (by linarith [herrors epsilon (by simp)]) <|
        ih fun eta heta ↦ herrors eta (by simp [heta])

theorem one_le_relativeErrorMultiplier {errors : List ℝ}
    (herrors : ∀ epsilon ∈ errors, 0 ≤ epsilon) :
    1 ≤ relativeErrorMultiplier errors := by
  induction errors with
  | nil => simp
  | cons epsilon errors ih =>
      rw [relativeErrorMultiplier_cons]
      have hepsilon : 1 ≤ 1 + epsilon := by
        linarith [herrors epsilon (by simp)]
      have htail := ih fun eta heta ↦ herrors eta (by simp [heta])
      exact one_le_mul_of_one_le_of_one_le hepsilon htail

theorem eventProbabilityProduct_nonneg [MeasurableSpace Omega]
    (mu : Measure Omega) (events : List (Set Omega)) :
    0 ≤ eventProbabilityProduct mu events := by
  induction events with
  | nil => simp
  | cons A events ih =>
      rw [eventProbabilityProduct_cons]
      exact mul_nonneg (measureReal_nonneg) ih

theorem SequentialEventRelativeMixing.measure_intersection_le
    [MeasurableSpace Omega] (mu : Measure Omega) [IsProbabilityMeasure mu]
    {errors : List ℝ} {events : List (Set Omega)}
    (hmix : SequentialEventRelativeMixing mu errors events)
    (herrors : ∀ epsilon ∈ errors, 0 ≤ epsilon) :
    mu.real (orderedEventIntersection events) ≤
      relativeErrorMultiplier errors * eventProbabilityProduct mu events := by
  induction hmix with
  | nil => simp [measureReal_def]
  | singleton A => simp
  | @cons epsilon errors A B events hhead htail ih =>
      have hepsilon : 0 ≤ epsilon := herrors epsilon (by simp)
      have htailErrors : ∀ eta ∈ errors, 0 ≤ eta :=
        fun eta heta ↦ herrors eta (by simp [heta])
      have hheadUpper :
          mu.real (A ∩ orderedEventIntersection (B :: events)) ≤
            (1 + epsilon) * mu.real A *
              mu.real (orderedEventIntersection (B :: events)) := by
        calc
          mu.real (A ∩ orderedEventIntersection (B :: events)) =
              (mu.real (A ∩ orderedEventIntersection (B :: events)) -
                mu.real A * mu.real (orderedEventIntersection (B :: events))) +
                mu.real A * mu.real (orderedEventIntersection (B :: events)) := by ring
          _ ≤ epsilon * mu.real A *
                mu.real (orderedEventIntersection (B :: events)) +
                mu.real A * mu.real (orderedEventIntersection (B :: events)) := by
              gcongr
              exact (le_abs_self _).trans hhead
          _ = (1 + epsilon) * mu.real A *
                mu.real (orderedEventIntersection (B :: events)) := by ring
      rw [orderedEventIntersection_cons, relativeErrorMultiplier_cons,
        eventProbabilityProduct_cons]
      calc
        mu.real (A ∩ orderedEventIntersection (B :: events)) ≤
            (1 + epsilon) * mu.real A *
              mu.real (orderedEventIntersection (B :: events)) := hheadUpper
        _ ≤ (1 + epsilon) * mu.real A *
              (relativeErrorMultiplier errors *
                eventProbabilityProduct mu (B :: events)) := by
            exact mul_le_mul_of_nonneg_left (ih htailErrors) <|
              mul_nonneg (by linarith) measureReal_nonneg
        _ = ((1 + epsilon) * relativeErrorMultiplier errors) *
              (mu.real A * eventProbabilityProduct mu (B :: events)) := by ring

theorem SequentialEventRelativeMixing.abs_measure_intersection_sub_product_le
    [MeasurableSpace Omega] (mu : Measure Omega) [IsProbabilityMeasure mu]
    {errors : List ℝ} {events : List (Set Omega)}
    (hmix : SequentialEventRelativeMixing mu errors events)
    (herrors : ∀ epsilon ∈ errors, 0 ≤ epsilon) :
    |mu.real (orderedEventIntersection events) - eventProbabilityProduct mu events| ≤
      (relativeErrorMultiplier errors - 1) * eventProbabilityProduct mu events := by
  induction hmix with
  | nil => simp [measureReal_def]
  | singleton A => simp
  | @cons epsilon errors A B events hhead htail ih =>
      have hepsilon : 0 ≤ epsilon := herrors epsilon (by simp)
      have htailErrors : ∀ eta ∈ errors, 0 ≤ eta :=
        fun eta heta ↦ herrors eta (by simp [heta])
      have htailUpper := htail.measure_intersection_le mu htailErrors
      have ha0 : 0 ≤ mu.real A := measureReal_nonneg
      have htailMultiplierOne : 1 ≤ relativeErrorMultiplier errors :=
        one_le_relativeErrorMultiplier htailErrors
      have htailProduct0 : 0 ≤ eventProbabilityProduct mu (B :: events) :=
        eventProbabilityProduct_nonneg mu (B :: events)
      rw [orderedEventIntersection_cons, relativeErrorMultiplier_cons,
        eventProbabilityProduct_cons]
      have hdecomp :
          mu.real (A ∩ orderedEventIntersection (B :: events)) -
              mu.real A * eventProbabilityProduct mu (B :: events) =
            (mu.real (A ∩ orderedEventIntersection (B :: events)) -
              mu.real A * mu.real (orderedEventIntersection (B :: events))) +
            mu.real A *
              (mu.real (orderedEventIntersection (B :: events)) -
                eventProbabilityProduct mu (B :: events)) := by ring
      rw [hdecomp]
      calc
        |(mu.real (A ∩ orderedEventIntersection (B :: events)) -
              mu.real A * mu.real (orderedEventIntersection (B :: events))) +
            mu.real A *
              (mu.real (orderedEventIntersection (B :: events)) -
                eventProbabilityProduct mu (B :: events))| ≤
            |mu.real (A ∩ orderedEventIntersection (B :: events)) -
              mu.real A * mu.real (orderedEventIntersection (B :: events))| +
            |mu.real A *
              (mu.real (orderedEventIntersection (B :: events)) -
                eventProbabilityProduct mu (B :: events))| := abs_add_le _ _
        _ = |mu.real (A ∩ orderedEventIntersection (B :: events)) -
              mu.real A * mu.real (orderedEventIntersection (B :: events))| +
            mu.real A *
              |mu.real (orderedEventIntersection (B :: events)) -
                eventProbabilityProduct mu (B :: events)| := by
              rw [abs_mul, abs_of_nonneg ha0]
        _ ≤ epsilon * mu.real A *
              mu.real (orderedEventIntersection (B :: events)) +
            mu.real A * ((relativeErrorMultiplier errors - 1) *
              eventProbabilityProduct mu (B :: events)) := by
              exact add_le_add hhead (mul_le_mul_of_nonneg_left (ih htailErrors) ha0)
        _ ≤ epsilon * mu.real A *
              (relativeErrorMultiplier errors *
                eventProbabilityProduct mu (B :: events)) +
            mu.real A * ((relativeErrorMultiplier errors - 1) *
              eventProbabilityProduct mu (B :: events)) := by
              gcongr
        _ = ((1 + epsilon) * relativeErrorMultiplier errors - 1) *
              (mu.real A * eventProbabilityProduct mu (B :: events)) := by ring

theorem SequentialEventRelativeMixing.length_errors_add_one
    [MeasurableSpace Omega] {mu : Measure Omega}
    {errors : List ℝ} {events : List (Set Omega)}
    (hmix : SequentialEventRelativeMixing mu errors events)
    (hne : events ≠ []) : errors.length + 1 = events.length := by
  induction hmix with
  | nil => exact (hne rfl).elim
  | singleton A => simp
  | @cons epsilon errors A B events hhead htail ih =>
      have htailNe : B :: events ≠ [] := by simp
      simpa [Nat.add_assoc] using congrArg Nat.succ (ih htailNe)

theorem relativeErrorMultiplier_le_pow {errors : List ℝ} {eta : ℝ}
    (heta : 0 ≤ eta)
    (hbound : ∀ epsilon ∈ errors, 0 ≤ epsilon ∧ epsilon ≤ eta) :
    relativeErrorMultiplier errors ≤ (1 + eta) ^ errors.length := by
  induction errors with
  | nil => simp
  | cons epsilon errors ih =>
      rw [relativeErrorMultiplier_cons, List.length_cons, pow_succ']
      have hepsilon := hbound epsilon (by simp)
      have htail := ih fun delta hdelta ↦ hbound delta (by simp [hdelta])
      exact mul_le_mul (by linarith) htail
        (relativeErrorMultiplier_nonneg fun delta hdelta ↦
          (hbound delta (by simp [hdelta])).1)
        (by positivity)

theorem SequentialEventRelativeMixing.abs_measure_intersection_sub_product_le_pow
    [MeasurableSpace Omega] (mu : Measure Omega) [IsProbabilityMeasure mu]
    {errors : List ℝ} {events : List (Set Omega)} {eta : ℝ}
    (hmix : SequentialEventRelativeMixing mu errors events)
    (heta : 0 ≤ eta)
    (hbound : ∀ epsilon ∈ errors, 0 ≤ epsilon ∧ epsilon ≤ eta) :
    |mu.real (orderedEventIntersection events) - eventProbabilityProduct mu events| ≤
      ((1 + eta) ^ errors.length - 1) * eventProbabilityProduct mu events := by
  have herrors : ∀ epsilon ∈ errors, 0 ≤ epsilon :=
    fun epsilon hepsilon ↦ (hbound epsilon hepsilon).1
  calc
    |mu.real (orderedEventIntersection events) - eventProbabilityProduct mu events| ≤
        (relativeErrorMultiplier errors - 1) *
          eventProbabilityProduct mu events :=
      hmix.abs_measure_intersection_sub_product_le mu herrors
    _ ≤ ((1 + eta) ^ errors.length - 1) *
          eventProbabilityProduct mu events := by
      exact mul_le_mul_of_nonneg_right
        (sub_le_sub_right (relativeErrorMultiplier_le_pow heta hbound) 1)
        (eventProbabilityProduct_nonneg mu events)

end

end Erdos1002

end

-- Erdos1002.FactorialMoments
section

open Finset
open scoped BigOperators

namespace Erdos1002

noncomputable section

theorem card_orderedDistinctTuples {I : Type*} [DecidableEq I]
    (s : Finset I) (r : ℕ) :
    Fintype.card (Fin r ↪ s) = s.card.descFactorial r := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]

end

end Erdos1002

end

-- Erdos1002.FactorialEventExpansion
section

open MeasureTheory Set Finset
open scoped BigOperators

namespace Erdos1002

noncomputable section

local instance factorialEventExpansionPropDecidable (P : Prop) : Decidable P :=
  Classical.propDecidable P

def finiteEventCount {Ω I : Type*} (s : Finset I) (E : I → Set Ω) (ω : Ω) : ℕ :=
  ∑ i ∈ s, if ω ∈ E i then 1 else 0

def tupleEvent {Ω I : Type*} {s : Finset I} {r : ℕ}
    (E : I → Set Ω) (f : Fin r ↪ s) : Set Ω :=
  ⋂ j, E (f j)

theorem measurableSet_tupleEvent {Ω I : Type*} [MeasurableSpace Ω]
    {s : Finset I} {r : ℕ} {E : I → Set Ω}
    (hE : ∀ i ∈ s, MeasurableSet (E i)) (f : Fin r ↪ s) :
    MeasurableSet (tupleEvent E f) := by
  apply MeasurableSet.iInter
  intro j
  exact hE (f j) (f j).property

def embeddingFilterEquiv {I : Type*} [DecidableEq I] (s : Finset I)
    (p : I → Prop) (r : ℕ) :
    (Fin r ↪ (s.filter p : Finset I)) ≃
      {f : Fin r ↪ (s : Finset I) // ∀ j, p (f j)} where
  toFun e :=
    ⟨
      {
        toFun := fun j ↦ ⟨(e j : I), (Finset.mem_filter.mp (e j).property).1⟩
        inj' := by
          intro a b h
          apply e.injective
          apply Subtype.ext
          exact congrArg (fun x : (s : Finset I) ↦ (x : I)) h
      },
      fun j ↦ (Finset.mem_filter.mp (e j).property).2
    ⟩
  invFun e :=
    {
      toFun := fun j ↦
        ⟨(e.1 j : I), Finset.mem_filter.mpr ⟨(e.1 j).property, e.2 j⟩⟩
      inj' := by
        intro a b h
        apply e.1.injective
        apply Subtype.ext
        exact congrArg (fun x : (s.filter p : Finset I) ↦ (x : I)) h
    }
  left_inv e := by
    ext j
    rfl
  right_inv e := by
    rcases e with ⟨e, he⟩
    apply Subtype.ext
    ext j
    rfl

theorem finiteEventCount_descFactorial_eq_sum_embeddings
    {Ω I : Type*} [DecidableEq I] (s : Finset I) (E : I → Set Ω)
    (ω : Ω) (r : ℕ) :
    (finiteEventCount s E ω).descFactorial r =
      ∑ f : Fin r ↪ (s : Finset I),
        if ω ∈ tupleEvent E f then 1 else 0 := by
  classical
  let p : I → Prop := fun i ↦ ω ∈ E i
  have hcount : finiteEventCount s E ω = (s.filter p).card := by
    unfold finiteEventCount p
    exact Finset.sum_boole _ _
  rw [hcount]
  calc
    (s.filter p).card.descFactorial r =
        Fintype.card (Fin r ↪ (s.filter p : Finset I)) :=
      (card_orderedDistinctTuples (s.filter p) r).symm
    _ = Fintype.card
        {f : Fin r ↪ (s : Finset I) // ∀ j, p (f j)} :=
      Fintype.card_congr (embeddingFilterEquiv s p r)
    _ = #{f : Fin r ↪ (s : Finset I) | ∀ j, p (f j)} :=
      Fintype.card_subtype _
    _ = ∑ f : Fin r ↪ (s : Finset I),
          if ∀ j, p (f j) then 1 else 0 := by
      symm
      exact Finset.sum_boole _ _
    _ = ∑ f : Fin r ↪ (s : Finset I),
          if ω ∈ tupleEvent E f then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro f _hf
      simp only [tupleEvent, mem_iInter, p]

theorem cast_finiteEventCount_descFactorial_eq_sum_indicators
    {Ω I : Type*} [DecidableEq I] (s : Finset I) (E : I → Set Ω)
    (ω : Ω) (r : ℕ) :
    ((finiteEventCount s E ω).descFactorial r : ℝ) =
      ∑ f : Fin r ↪ (s : Finset I),
        (tupleEvent E f).indicator (fun _ ↦ (1 : ℝ)) ω := by
  rw [finiteEventCount_descFactorial_eq_sum_embeddings s E ω r]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Set.indicator_apply]

end

end Erdos1002

end

-- Erdos1002.GaussFactorialTupleReplacement
section

open Filter MeasureTheory Set Finset
open scoped BigOperators ENNReal Topology symmDiff

namespace Erdos1002

noncomputable section

def IsGaussOneDigitEvent (A : Set ℝ) : Prop :=
  ∃ digits : Set ℕ,
    A = Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits

def GaussDigitPsiMixing (rate : ℕ → ℝ) : Prop :=
  ∀ {r : ℕ} (times : Fin r → ℕ) (events : Fin r → Set ℝ) (gap : ℕ),
    (∀ i, MeasurableSet (events i)) →
    (∀ i, IsGaussOneDigitEvent (events i)) →
    0 < gap →
    (∀ i j, i < j → times i + gap ≤ times j) →
    ∃ errors : List ℝ,
      SequentialEventRelativeMixing gaussMeasure errors
        (List.ofFn fun i =>
          (gaussOrbit (times i)) ⁻¹' events i) ∧
      ∀ epsilon ∈ errors, 0 ≤ epsilon ∧ epsilon ≤ rate gap

theorem mem_orderedEventIntersection_ofFn_iff
    {Ω : Type*} {r : ℕ} {events : Fin r → Set Ω} {x : Ω} :
    x ∈ orderedEventIntersection (List.ofFn events) ↔
      ∀ i, x ∈ events i := by
  have hlist (l : List (Set Ω)) :
      x ∈ orderedEventIntersection l ↔ ∀ A ∈ l, x ∈ A := by
    induction l with
    | nil => simp
    | cons A l ih => simp [orderedEventIntersection, ih]
  rw [hlist]
  constructor
  · intro h i
    exact h (events i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h A hA
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
    exact h i

end

end Erdos1002

end

-- Erdos1002.GaussDigitQuasiBernoulli
section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Erdos1002

noncomputable section

def gaussBranchRatio (q : ℕ) (y : ℝ) : ℝ :=
  (1 + y) / (((q : ℝ) + y) * ((q : ℝ) + y + 1))

theorem measurable_gaussBranchRatio (q : ℕ) :
    Measurable (gaussBranchRatio q) := by
  unfold gaussBranchRatio
  fun_prop

theorem measurable_ofReal_gaussBranchRatio (q : ℕ) :
    Measurable fun y => ENNReal.ofReal (gaussBranchRatio q y) :=
  (measurable_gaussBranchRatio q).ennreal_ofReal

theorem gaussBranchRatio_pos {q : ℕ} (hq : 0 < q)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 < gaussBranchRatio q y := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnum : 0 < 1 + y := by linarith [hy.1]
  have hden₁ : 0 < (q : ℝ) + y := by linarith [hy.1]
  have hden₂ : 0 < (q : ℝ) + y + 1 := by linarith
  unfold gaussBranchRatio
  exact div_pos hnum (mul_pos hden₁ hden₂)

theorem one_div_digit_succ_mul_succ_le_gaussBranchRatio
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    1 / (((q : ℝ) + 1) * ((q : ℝ) + 2)) ≤ gaussBranchRatio q y := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 0 < (q : ℝ) + 1 := by positivity
  have hq2 : 0 < (q : ℝ) + 2 := by positivity
  have hqy : 0 < (q : ℝ) + y := by linarith [hy.1]
  have hqy1 : 0 < (q : ℝ) + y + 1 := by linarith
  have hqy_sq : 0 ≤ (q : ℝ) ^ 2 * y := mul_nonneg (sq_nonneg _) hy.1
  have hqy_mul : 0 ≤ (q : ℝ) * y := mul_nonneg hqR.le hy.1
  have hyone : 0 ≤ y * (1 - y) := mul_nonneg hy.1 (by linarith [hy.2])
  unfold gaussBranchRatio
  rw [div_le_div_iff₀ (mul_pos hq1 hq2) (mul_pos hqy hqy1)]
  nlinarith

theorem gaussBranchRatio_le_two_div_digit_mul_succ
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio q y ≤ 2 / ((q : ℝ) * ((q : ℝ) + 1)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : 0 < (q : ℝ) + 1 := by positivity
  have hqy : 0 < (q : ℝ) + y := by linarith [hy.1]
  have hqy1 : 0 < (q : ℝ) + y + 1 := by linarith
  have hq_sq_one : 0 ≤ (q : ℝ) ^ 2 * (1 - y) :=
    mul_nonneg (sq_nonneg _) (by linarith [hy.2])
  have hqy_mul : 0 ≤ (q : ℝ) * y := mul_nonneg hqR.le hy.1
  have hy_sq : 0 ≤ y ^ 2 := sq_nonneg y
  unfold gaussBranchRatio
  rw [div_le_div_iff₀ (mul_pos hqy hqy1) (mul_pos hqR hq1)]
  nlinarith

theorem two_div_digit_mul_succ_le_six_div_succ_mul_succ
    {q : ℕ} (hq : 0 < q) :
    2 / ((q : ℝ) * ((q : ℝ) + 1)) ≤
      6 * (1 / (((q : ℝ) + 1) * ((q : ℝ) + 2))) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 0 < (q : ℝ) + 1 := by positivity
  have hq2 : 0 < (q : ℝ) + 2 := by positivity
  have h : 2 / ((q : ℝ) * ((q : ℝ) + 1)) ≤
      6 / (((q : ℝ) + 1) * ((q : ℝ) + 2)) := by
    rw [div_le_div_iff₀ (mul_pos hqR hq1) (mul_pos hq1 hq2)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ (q : ℝ) + 1)
      (by linarith : 0 ≤ 2 * (q : ℝ) - 2)]
  simpa only [div_eq_mul_inv, one_mul] using h

theorem gaussBranchRatio_le_six_mul
    {q : ℕ} (hq : 0 < q) {y z : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio q y ≤ 6 * gaussBranchRatio q z := by
  calc
    gaussBranchRatio q y ≤
        2 / ((q : ℝ) * ((q : ℝ) + 1)) :=
      gaussBranchRatio_le_two_div_digit_mul_succ hq hy
    _ ≤ 6 * (1 / (((q : ℝ) + 1) * ((q : ℝ) + 2))) :=
      two_div_digit_mul_succ_le_six_div_succ_mul_succ hq
    _ ≤ 6 * gaussBranchRatio q z := by
      gcongr
      exact one_div_digit_succ_mul_succ_le_gaussBranchRatio hq hz

theorem gaussBranchRatio_succ_eq_telescoping
    (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    gaussBranchRatio (n + 1) y =
      (1 + y) *
        (1 / ((n : ℝ) + 1 + y) - 1 / ((n : ℝ) + 2 + y)) := by
  have h₁ : (n : ℝ) + 1 + y ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 + y ≠ 0 := by positivity
  unfold gaussBranchRatio
  norm_num only [Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem hasSum_gaussBranchRatio (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => gaussBranchRatio (n + 1) y) 1 := by
  have hbase : HasSum
      (fun n : ℕ =>
        1 / ((n : ℝ) + 1 + y) - 1 / ((n : ℝ) + 2 + y))
      (1 / (1 + y)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have htail : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1 + y))
          atTop (nhds 0) := by
        have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1 + y)
            atTop atTop := by
          simpa only [add_assoc] using
            (tendsto_atTop_add_const_right _ (1 + y)
              tendsto_natCast_atTop_atTop)
        simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hden
      have htel :
          (fun N : ℕ => ∑ n ∈ Finset.range N,
            (1 / ((n : ℝ) + 1 + y) -
              1 / ((n : ℝ) + 2 + y))) =
            fun N : ℕ => 1 / (1 + y) - 1 / ((N : ℝ) + 1 + y) := by
        funext N
        calc
          (∑ n ∈ Finset.range N,
              (1 / ((n : ℝ) + 1 + y) -
                1 / ((n : ℝ) + 2 + y))) =
              ∑ n ∈ Finset.range N,
                (1 / ((n : ℝ) + 1 + y) -
                  1 / (((n + 1 : ℕ) : ℝ) + 1 + y)) := by
            apply Finset.sum_congr rfl
            intro n _hn
            congr 2
            norm_num [Nat.cast_add]
            ring
          _ = 1 / (((0 : ℕ) : ℝ) + 1 + y) -
              1 / ((N : ℝ) + 1 + y) :=
            Finset.sum_range_sub'
              (fun n : ℕ => 1 / ((n : ℝ) + 1 + y)) N
          _ = 1 / (1 + y) - 1 / ((N : ℝ) + 1 + y) := by norm_num
      rw [htel]
      simpa only [sub_zero] using
        (tendsto_const_nhds.sub htail :
          Tendsto (fun N : ℕ =>
            1 / (1 + y) - 1 / ((N : ℝ) + 1 + y))
            atTop (nhds (1 / (1 + y) - 0)))
    · intro n
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h₁ : 0 < (n : ℝ) + 1 + y := by linarith [hy.1]
      have hle : (n : ℝ) + 1 + y ≤ (n : ℝ) + 2 + y := by linarith
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h₁ hle)
  have hscaled := hbase.mul_left (1 + y)
  convert hscaled using 1
  · funext n
    exact gaussBranchRatio_succ_eq_telescoping n hy.1
  · have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
    field_simp

def gaussTransfer (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑' n : ℕ,
    gaussBranchRatio (n + 1) y * f (gaussInverseBranch (n + 1) y)

def gaussBranchDensityReal (q : ℕ) (y : ℝ) : ℝ :=
  1 / (Real.log 2 * ((q : ℝ) + y) * ((q : ℝ) + y + 1))

theorem gaussBranchDensityReal_eq_ratio_mul_gaussDensityReal
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussBranchDensityReal q y =
      gaussBranchRatio q y * gaussDensityReal y := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hqy : (q : ℝ) + y ≠ 0 := by
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    linarith [hy.1]
  have hqy1 : (q : ℝ) + y + 1 ≠ 0 := by linarith [hy.1]
  have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
  unfold gaussBranchDensityReal gaussBranchRatio gaussDensityReal
  field_simp

theorem hasDerivAt_gaussInverseBranch
    {q : ℕ} {y : ℝ} (hden : (q : ℝ) + y ≠ 0) :
    HasDerivAt (gaussInverseBranch q)
      (-1 / (((q : ℝ) + y) ^ 2)) y := by
  unfold gaussInverseBranch
  simpa using (hasDerivAt_const y (1 : ℝ)).fun_div
    ((hasDerivAt_const y (q : ℝ)).fun_add (hasDerivAt_id y)) hden

theorem antitoneOn_gaussInverseBranch_of_subset_unit
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hs : s ⊆ Icc (0 : ℝ) 1) :
    AntitoneOn (gaussInverseBranch q) s :=
  (strictAntiOn_gaussInverseBranch q hq).antitoneOn.mono hs

theorem inverseBranchJacobian_mul_gaussDensityReal
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    1 / (((q : ℝ) + y) ^ 2) *
        gaussDensityReal (gaussInverseBranch q y) =
      gaussBranchDensityReal q y := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqy : (q : ℝ) + y ≠ 0 := by linarith [hy.1]
  have hqy1 : (q : ℝ) + y + 1 ≠ 0 := by linarith [hy.1]
  unfold gaussDensityReal gaussInverseBranch gaussBranchDensityReal
  field_simp

theorem gaussInverseBranch_image_subset_unit
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hs : s ⊆ Icc (0 : ℝ) 1) :
    gaussInverseBranch q '' s ⊆ Ioc (0 : ℝ) 1 := by
  rintro _ ⟨y, hy, rfl⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) + y := by linarith [(hs hy).1]
  unfold gaussInverseBranch
  constructor
  · exact one_div_pos.mpr hden
  · exact (div_le_one hden).2 (by linarith [(hs hy).1])

theorem measurableSet_gaussInverseBranch_image
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1) :
    MeasurableSet (gaussInverseBranch q '' s) :=
  hsM.image_of_antitoneOn
    (antitoneOn_gaussInverseBranch_of_subset_unit hq hs)

theorem gaussMeasure_gaussInverseBranch_image
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1) :
    gaussMeasure (gaussInverseBranch q '' s) =
      ∫⁻ y in s, ENNReal.ofReal (gaussBranchDensityReal q y) ∂volume := by
  have himageM := measurableSet_gaussInverseBranch_image hq hsM hs
  have himage := gaussInverseBranch_image_subset_unit hq hs
  rw [gaussMeasure_eq_volume_withDensity,
    MeasureTheory.withDensity_apply _ himageM]
  calc
    (∫⁻ x in gaussInverseBranch q '' s, gaussDensity x ∂volume) =
        ∫⁻ x in gaussInverseBranch q '' s,
          ENNReal.ofReal (gaussDensityReal x) ∂volume := by
      apply setLIntegral_congr_fun himageM
      intro x hx
      exact gaussDensity_eq_ofReal_on_unit (himage hx)
    _ = ∫⁻ y in s,
        ENNReal.ofReal (1 / (((q : ℝ) + y) ^ 2)) *
          ENNReal.ofReal (gaussDensityReal (gaussInverseBranch q y))
          ∂volume := by
      have hchange :=
        lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
          (f := gaussInverseBranch q)
          (f' := fun y : ℝ => -1 / (((q : ℝ) + y) ^ 2)) hsM
          (fun y hy => by
            have hqR : (0 : ℝ) < q := by exact_mod_cast hq
            exact (hasDerivAt_gaussInverseBranch
              (q := q) (y := y) (by linarith [(hs hy).1])).hasDerivWithinAt)
          (antitoneOn_gaussInverseBranch_of_subset_unit hq hs)
          (fun x => ENNReal.ofReal (gaussDensityReal x))
      simpa only [neg_div, neg_neg] using hchange
    _ = ∫⁻ y in s, ENNReal.ofReal (gaussBranchDensityReal q y) ∂volume := by
      apply setLIntegral_congr_fun hsM
      intro y hy
      have hycc : y ∈ Icc (0 : ℝ) 1 := hs hy
      change ENNReal.ofReal (1 / (((q : ℝ) + y) ^ 2)) *
        ENNReal.ofReal (gaussDensityReal (gaussInverseBranch q y)) =
          ENNReal.ofReal (gaussBranchDensityReal q y)
      rw [← ENNReal.ofReal_mul (by positivity :
        0 ≤ 1 / (((q : ℝ) + y) ^ 2))]
      congr 1
      exact inverseBranchJacobian_mul_gaussDensityReal hq hycc

theorem gaussMeasure_Ico_unit :
    gaussMeasure (Ico (0 : ℝ) 1) = 1 := by
  have h0 : ∀ᵐ x ∂gaussMeasure, x ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (gaussMeasure_singleton 0)
  have h1 : ∀ᵐ x ∂gaussMeasure, x ∉ ({1} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (gaussMeasure_singleton 1)
  calc
    gaussMeasure (Ico (0 : ℝ) 1) = gaussMeasure (Ioc (0 : ℝ) 1) := by
      apply measure_congr
      filter_upwards [h0, h1] with x hx0 hx1
      simp only [mem_singleton_iff] at hx0 hx1
      simp only [mem_Ico, mem_Ioc]
      grind
    _ = 1 := gaussMeasure_unit

theorem gaussInverseBranch_image_Ico_eq_firstDigitCylinder
    {q : ℕ} (hq : 0 < q) :
    gaussInverseBranch q '' Ico (0 : ℝ) 1 = firstDigitCylinder q := by
  simpa using
    (gaussMap_preimage_inter_firstDigitCylinder univ q hq).symm

theorem gaussMeasure_gaussInverseBranch_image_eq_ratio_lintegral
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1) :
    gaussMeasure (gaussInverseBranch q '' s) =
      ∫⁻ y in s, ENNReal.ofReal (gaussBranchRatio q y) ∂gaussMeasure := by
  rw [gaussMeasure_gaussInverseBranch_image hq hsM hs,
    gaussMeasure_eq_volume_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      measurable_gaussDensity (measurable_ofReal_gaussBranchRatio q) hsM]
  have hzero : volume.restrict s ({0} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton 0)]
    exact measure_mono_null inter_subset_left (measure_singleton 0)
  have hae0 : ∀ᵐ y ∂volume.restrict s, y ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp hzero
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hsM, hae0] with y hy hy0
  have hycc : y ∈ Icc (0 : ℝ) 1 := hs hy
  have hyne : y ≠ 0 := by simpa only [mem_singleton_iff] using hy0
  have hyunit : y ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hycc.1 (Ne.symm hyne), hycc.2⟩
  change ENNReal.ofReal (gaussBranchDensityReal q y) =
    gaussDensity y * ENNReal.ofReal (gaussBranchRatio q y)
  rw [gaussDensity_eq_ofReal_on_unit hyunit]
  change ENNReal.ofReal (gaussBranchDensityReal q y) =
    ENNReal.ofReal (gaussDensityReal y) *
      ENNReal.ofReal (gaussBranchRatio q y)
  rw [← ENNReal.ofReal_mul (gaussDensityReal_nonneg_on_unit
    hyunit)]
  congr 1
  rw [gaussBranchDensityReal_eq_ratio_mul_gaussDensityReal hq hycc]
  ring

theorem gaussMeasure_firstDigitCylinder_eq_ratio_lintegral
    {q : ℕ} (hq : 0 < q) :
    gaussMeasure (firstDigitCylinder q) =
      ∫⁻ y in Ico (0 : ℝ) 1,
        ENNReal.ofReal (gaussBranchRatio q y) ∂gaussMeasure := by
  rw [← gaussInverseBranch_image_Ico_eq_firstDigitCylinder hq]
  exact gaussMeasure_gaussInverseBranch_image_eq_ratio_lintegral hq
    measurableSet_Ico (fun y hy => ⟨hy.1, hy.2.le⟩)

theorem ofReal_gaussBranchRatio_le_six_mul_firstDigitMeasure
    {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (gaussBranchRatio q y) ≤
      6 * gaussMeasure (firstDigitCylinder q) := by
  calc
    ENNReal.ofReal (gaussBranchRatio q y) =
        ∫⁻ _z in Ico (0 : ℝ) 1,
          ENNReal.ofReal (gaussBranchRatio q y) ∂gaussMeasure := by
      simp [gaussMeasure_Ico_unit]
    _ ≤ ∫⁻ z in Ico (0 : ℝ) 1,
        6 * ENNReal.ofReal (gaussBranchRatio q z) ∂gaussMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
      have hzcc : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, hz.2.le⟩
      rw [show (6 : ℝ≥0∞) = ENNReal.ofReal (6 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
      exact ENNReal.ofReal_le_ofReal (gaussBranchRatio_le_six_mul hq hy hzcc)
    _ = 6 * (∫⁻ z in Ico (0 : ℝ) 1,
        ENNReal.ofReal (gaussBranchRatio q z) ∂gaussMeasure) := by
      rw [lintegral_const_mul]
      exact measurable_ofReal_gaussBranchRatio q
    _ = 6 * gaussMeasure (firstDigitCylinder q) := by
      rw [gaussMeasure_firstDigitCylinder_eq_ratio_lintegral hq]

def selectedGaussDigitCylinder (digits : Set ℕ) (n : ℕ) : Set ℝ :=
  by
    classical
    exact if n + 1 ∈ digits then firstDigitCylinder (n + 1) else ∅

theorem iUnion_selectedGaussDigitCylinder (digits : Set ℕ) :
    (⋃ n : ℕ, selectedGaussDigitCylinder digits n) =
      Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    have hmem : n + 1 ∈ digits := by
      by_contra hnot
      simp [selectedGaussDigitCylinder, hnot] at hn
    have hxcyl : x ∈ firstDigitCylinder (n + 1) := by
      simpa [selectedGaussDigitCylinder, hmem] using hn
    have hxunit := firstDigitCylinder_subset_unit (n + 1) (by omega) hxcyl
    have hdigitInt :=
      (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxunit (n + 1)
        (by omega)).2 hxcyl
    have hdigitNat : gaussFirstDigitNat x = n + 1 := by
      have hcast := gaussFirstDigitNat_cast hxunit
      exact_mod_cast hcast.trans hdigitInt
    exact ⟨hxunit, by simpa [hdigitNat] using hmem⟩
  · rintro ⟨hxunit, hxdigit⟩
    have hq : 0 < gaussFirstDigitNat x := gaussFirstDigitNat_pos hxunit
    let n := gaussFirstDigitNat x - 1
    have hnq : n + 1 = gaussFirstDigitNat x := by
      dsimp [n]
      omega
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    have hmem : n + 1 ∈ digits := by simpa [hnq] using hxdigit
    simp only [selectedGaussDigitCylinder, if_pos hmem]
    apply (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hxunit (n + 1)
      (by omega)).1
    rw [hnq, gaussFirstDigitNat_cast hxunit]

theorem gaussOrbit_succ_apply_right (n : ℕ) (x : ℝ) :
    gaussOrbit (n + 1) x = gaussOrbit n (gaussMap x) := by
  simp [gaussOrbit, Function.iterate_succ_apply]

theorem gaussOrbit_add_apply_right (m n : ℕ) (x : ℝ) :
    gaussOrbit (m + n) x = gaussOrbit n (gaussOrbit m x) := by
  unfold gaussOrbit
  calc
    (gaussMap^[m + n]) x = (gaussMap^[n + m]) x := by rw [add_comm]
    _ = (gaussMap^[n]) ((gaussMap^[m]) x) :=
      Function.iterate_add_apply gaussMap n m x

theorem gaussOrbit_preimage_inter_later_preimage
    (m n : ℕ) (hmn : m ≤ n) (A B : Set ℝ) :
    (gaussOrbit m) ⁻¹' A ∩ (gaussOrbit n) ⁻¹' B =
      (gaussOrbit m) ⁻¹'
        (A ∩ (gaussOrbit (n - m)) ⁻¹' B) := by
  ext x
  simp only [mem_inter_iff, mem_preimage]
  rw [← gaussOrbit_add_apply_right m (n - m) x,
    Nat.add_sub_of_le hmn]

def shiftedGaussTailEvent {r : ℕ} (base : ℕ)
    (times : Fin r → ℕ) (events : Fin r → Set ℝ) : Set ℝ :=
  orderedEventIntersection <| List.ofFn fun i =>
    (gaussOrbit (times i - base)) ⁻¹' events i

theorem measurableSet_shiftedGaussTailEvent
    {r : ℕ} {base : ℕ} {times : Fin r → ℕ}
    {events : Fin r → Set ℝ} (hEvents : ∀ i, MeasurableSet (events i)) :
    MeasurableSet (shiftedGaussTailEvent base times events) := by
  apply measurableSet_orderedEventIntersection
  intro A hA
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
  exact (hEvents i).preimage (measurable_gaussOrbit (times i - base))

theorem shiftedGaussTailEvent_preimage
    {r : ℕ} {base : ℕ} {times : Fin r → ℕ}
    {events : Fin r → Set ℝ} (hbase : ∀ i, base ≤ times i) :
    (gaussOrbit base) ⁻¹' shiftedGaussTailEvent base times events =
      orderedEventIntersection (List.ofFn fun i =>
        (gaussOrbit (times i)) ⁻¹' events i) := by
  ext x
  rw [mem_preimage, mem_orderedEventIntersection_ofFn_iff]
  change
    (gaussOrbit base x ∈
      orderedEventIntersection (List.ofFn fun i =>
        (gaussOrbit (times i - base)) ⁻¹' events i)) ↔ _
  rw [mem_orderedEventIntersection_ofFn_iff]
  constructor
  · intro h i
    have hadd : base + (times i - base) = times i := Nat.add_sub_of_le (hbase i)
    have horbit := gaussOrbit_add_apply_right base (times i - base) x
    rw [hadd] at horbit
    simpa only [mem_preimage, horbit] using h i
  · intro h i
    have hadd : base + (times i - base) = times i := Nat.add_sub_of_le (hbase i)
    have horbit := gaussOrbit_add_apply_right base (times i - base) x
    rw [hadd] at horbit
    simpa only [mem_preimage, horbit] using h i

end

end Erdos1002

end

-- Erdos1002.GaussTransferContraction
section

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal NNReal

namespace Erdos1002

noncomputable section

theorem hasDerivAt_gaussBranchRatio
    {q : ℕ} {y : ℝ} (hqy : (q : ℝ) + y ≠ 0)
    (hqy1 : (q : ℝ) + y + 1 ≠ 0) :
    HasDerivAt (gaussBranchRatio q)
      (((q : ℝ) ^ 2 - (q : ℝ) - (y + 1) ^ 2) /
        (((q : ℝ) + y) ^ 2 * ((q : ℝ) + y + 1) ^ 2)) y := by
  unfold gaussBranchRatio
  have hq := (hasDerivAt_const y (q : ℝ)).fun_add (hasDerivAt_id y)
  have h := ((hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_id y)).fun_div
    (hq.fun_mul (hq.add_const 1)) (mul_ne_zero hqy hqy1)
  apply h.congr_deriv
  simp only [id_eq, mul_pow]
  congr 1 <;> ring

theorem abs_gaussBranchRatio_one_sub_le
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    |gaussBranchRatio 1 y - gaussBranchRatio 1 z| ≤
      (1 / 4 : ℝ) * |y - z| := by
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gaussBranchRatio 1) x := by
    intro x hx
    exact (hasDerivAt_gaussBranchRatio
      (by norm_num; linarith [hx.1])
      (by norm_num; linarith [hx.1])).differentiableAt
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖deriv (gaussBranchRatio 1) x‖₊ ≤ (1 / 4 : ℝ≥0) := by
    intro x hx
    rw [(hasDerivAt_gaussBranchRatio
      (q := 1) (y := x) (by norm_num; linarith [hx.1])
      (by norm_num; linarith [hx.1])).deriv]
    apply NNReal.coe_le_coe.mp
    simp only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    norm_num only [Nat.cast_one, one_pow]
    have hx2 : 2 ≤ 2 + x := by linarith [hx.1]
    have hx2pos : 0 < 2 + x := by linarith [hx.1]
    have h1xpos : 0 < 1 + x := by linarith [hx.1]
    have hdenpos : 0 < (1 + x) ^ 2 * (1 + x + 1) ^ 2 := by positivity
    rw [abs_div, abs_sub_comm, sub_zero, abs_of_nonneg (sq_nonneg _),
      abs_of_pos hdenpos, div_le_iff₀ hdenpos]
    have hsq : (4 : ℝ) ≤ (2 + x) ^ 2 := by
      nlinarith [mul_nonneg hx.1 (by linarith [hx.1] : 0 ≤ x + 4)]
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (1 + x))
    nlinarith
  have hlip := Convex.lipschitzOnWith_of_nnnorm_deriv_le
    hderiv hbound (convex_Icc (0 : ℝ) 1)
  simpa only [Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat] using hlip.norm_sub_le hy hz

theorem abs_gaussBranchRatio_two_sub_le
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    |gaussBranchRatio 2 y - gaussBranchRatio 2 z| ≤
      (1 / 18 : ℝ) * |y - z| := by
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gaussBranchRatio 2) x := by
    intro x hx
    exact (hasDerivAt_gaussBranchRatio
      (by norm_num; linarith [hx.1])
      (by norm_num; linarith [hx.1])).differentiableAt
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖deriv (gaussBranchRatio 2) x‖₊ ≤ (1 / 18 : ℝ≥0) := by
    intro x hx
    rw [(hasDerivAt_gaussBranchRatio
      (q := 2) (y := x) (by norm_num; linarith [hx.1])
      (by norm_num; linarith [hx.1])).deriv]
    apply NNReal.coe_le_coe.mp
    simp only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    norm_num only [Nat.cast_ofNat]
    have hsquare : (x + 1) ^ 2 ≤ 4 := by
      nlinarith [mul_nonneg (by linarith [hx.2] : 0 ≤ 1 - x)
        (by linarith [hx.1] : 0 ≤ 3 + x)]
    have hnum : |(2 : ℝ) - (x + 1) ^ 2| ≤ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x + 1)]
    have hden1 : 2 ≤ 2 + x := by linarith [hx.1]
    have hden2 : 3 ≤ 2 + x + 1 := by linarith [hx.1]
    have hdenpos : 0 < (2 + x) ^ 2 * (2 + x + 1) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hdenpos, div_le_iff₀ hdenpos]
    calc
      |(2 : ℝ) - (x + 1) ^ 2| ≤ 2 := hnum
      _ ≤ (1 / 18 : ℝ) *
          ((2 + x) ^ 2 * (2 + x + 1) ^ 2) := by
        have hsq1 : (4 : ℝ) ≤ (2 + x) ^ 2 := by nlinarith
        have hsq2 : (9 : ℝ) ≤ (2 + x + 1) ^ 2 := by nlinarith
        nlinarith [mul_le_mul hsq1 hsq2 (by norm_num : (0 : ℝ) ≤ 9)
          (sq_nonneg (2 + x))]
  have hlip := Convex.lipschitzOnWith_of_nnnorm_deriv_le
    hderiv hbound (convex_Icc (0 : ℝ) 1)
  simpa only [Real.norm_eq_abs, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat] using hlip.norm_sub_le hy hz

theorem abs_gaussBranchRatio_sub_le_of_three_le
    {q : ℕ} (hq : 3 ≤ q) {y z : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    |gaussBranchRatio q y - gaussBranchRatio q z| ≤
      (((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1) ^ 2)) *
        |y - z| := by
  let C : ℝ := ((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1) ^ 2)
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hC : 0 ≤ C := by
    dsimp [C]
    have hq0 : (0 : ℝ) < q := by positivity
    have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    exact div_nonneg (by linarith) (mul_nonneg hq0.le (sq_nonneg _))
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gaussBranchRatio q) x := by
    intro x hx
    exact (hasDerivAt_gaussBranchRatio
      (by linarith [hx.1]) (by linarith [hx.1])).differentiableAt
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖deriv (gaussBranchRatio q) x‖₊ ≤ C.toNNReal := by
    intro x hx
    rw [(hasDerivAt_gaussBranchRatio
      (q := q) (y := x) (by linarith [hx.1])
      (by linarith [hx.1])).deriv]
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal C hC]
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hsquare : (x + 1) ^ 2 ≤ 4 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - x)
        (by linarith : 0 ≤ 3 + x)]
    have hnum0 : 0 ≤ (q : ℝ) ^ 2 - q - (x + 1) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ (q : ℝ) - 3)
        (by linarith : 0 ≤ (q : ℝ) + 2)]
    have hnum : (q : ℝ) ^ 2 - q - (x + 1) ^ 2 ≤
        (q : ℝ) ^ 2 - q := by nlinarith [sq_nonneg (x + 1)]
    have hden1 : (q : ℝ) ≤ q + x := by linarith [hx.1]
    have hden2 : (q : ℝ) + 1 ≤ q + x + 1 := by linarith [hx.1]
    have hqx : 0 < (q : ℝ) + x := by linarith
    have hqx1 : 0 < (q : ℝ) + x + 1 := by linarith
    have hdenpos : 0 < (q + x) ^ 2 * (q + x + 1) ^ 2 :=
      mul_pos (sq_pos_of_pos hqx) (sq_pos_of_pos hqx1)
    rw [abs_div, abs_of_nonneg hnum0, abs_of_pos hdenpos,
      div_le_iff₀ hdenpos]
    have hsq1 : (q : ℝ) ^ 2 ≤ (q + x) ^ 2 := by nlinarith
    have hsq2 : ((q : ℝ) + 1) ^ 2 ≤ (q + x + 1) ^ 2 := by nlinarith
    have hprod : (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 ≤
        (q + x) ^ 2 * (q + x + 1) ^ 2 :=
      mul_le_mul hsq1 hsq2 (sq_nonneg _) (sq_nonneg _)
    dsimp [C]
    have hbase : 0 < (q : ℝ) * ((q : ℝ) + 1) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hbase]
    calc
      ((q : ℝ) ^ 2 - q - (x + 1) ^ 2) *
          ((q : ℝ) * ((q : ℝ) + 1) ^ 2) ≤
          ((q : ℝ) ^ 2 - q) *
            ((q : ℝ) * ((q : ℝ) + 1) ^ 2) := by
        gcongr
      _ = ((q : ℝ) - 1) *
          ((q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2) := by ring
      _ ≤ ((q : ℝ) - 1) *
          ((q + x) ^ 2 * (q + x + 1) ^ 2) := by
        exact mul_le_mul_of_nonneg_left hprod (by linarith)
  have hlip := Convex.lipschitzOnWith_of_nnnorm_deriv_le
    hderiv hbound (convex_Icc (0 : ℝ) 1)
  simpa only [Real.norm_eq_abs, Real.coe_toNNReal C hC, C] using
    hlip.norm_sub_le hy hz

def gaussTransferLipschitzMajorant (n : ℕ) : ℝ :=
  if n = 0 then 3 / 4
  else if n = 1 then 7 / 90
  else
    (1 / ((n + 1 : ℕ) : ℝ) ^ 3 -
      1 / ((n + 2 : ℕ) : ℝ) ^ 3) +
    (1 / ((n + 1 : ℕ) : ℝ) ^ 2 -
      1 / ((n + 2 : ℕ) : ℝ) ^ 2)

theorem gaussTransferLipschitzMajorant_zero :
    gaussTransferLipschitzMajorant 0 = 3 / 4 := by
  simp [gaussTransferLipschitzMajorant]

theorem gaussTransferLipschitzMajorant_one :
    gaussTransferLipschitzMajorant 1 = 7 / 90 := by
  simp [gaussTransferLipschitzMajorant]

theorem gaussTransferLipschitzMajorant_add_two (n : ℕ) :
    gaussTransferLipschitzMajorant (n + 2) =
      (1 / ((n + 3 : ℕ) : ℝ) ^ 3 -
        1 / ((n + 4 : ℕ) : ℝ) ^ 3) +
      (1 / ((n + 3 : ℕ) : ℝ) ^ 2 -
        1 / ((n + 4 : ℕ) : ℝ) ^ 2) := by
  simp only [gaussTransferLipschitzMajorant, if_neg (by omega : n + 2 ≠ 0),
    if_neg (by omega : n + 2 ≠ 1)]

theorem sum_range_gaussTransferLipschitzMajorant_add_two (R : ℕ) :
    (∑ n ∈ Finset.range (R + 2), gaussTransferLipschitzMajorant n) =
      3 / 4 + 7 / 90 +
        (1 / (3 : ℝ) ^ 3 - 1 / ((R + 3 : ℕ) : ℝ) ^ 3) +
        (1 / (3 : ℝ) ^ 2 - 1 / ((R + 3 : ℕ) : ℝ) ^ 2) := by
  rw [show R + 2 = 2 + R by omega]
  rw [Finset.sum_range_add]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    gaussTransferLipschitzMajorant_zero,
    gaussTransferLipschitzMajorant_one]
  simp_rw [show ∀ n : ℕ, gaussTransferLipschitzMajorant (2 + n) =
      (1 / ((n + 3 : ℕ) : ℝ) ^ 3 -
        1 / ((n + 4 : ℕ) : ℝ) ^ 3) +
      (1 / ((n + 3 : ℕ) : ℝ) ^ 2 -
        1 / ((n + 4 : ℕ) : ℝ) ^ 2) by
    intro n
    rw [add_comm]
    exact gaussTransferLipschitzMajorant_add_two n]
  rw [Finset.sum_add_distrib]
  have h3 := Finset.sum_range_sub'
    (fun n : ℕ => 1 / ((n + 3 : ℕ) : ℝ) ^ 3) R
  have h2 := Finset.sum_range_sub'
    (fun n : ℕ => 1 / ((n + 3 : ℕ) : ℝ) ^ 2) R
  simp only [Nat.zero_add] at h3 h2
  rw [h3, h2]
  norm_num [Nat.cast_add]
  ring

theorem sum_range_gaussTransferLipschitzMajorant_le (R : ℕ) :
    (∑ n ∈ Finset.range R, gaussTransferLipschitzMajorant n) ≤
      (527 / 540 : ℝ) := by
  cases R with
  | zero => norm_num
  | succ R =>
      cases R with
      | zero => norm_num [gaussTransferLipschitzMajorant]
      | succ R =>
          rw [show R + 1 + 1 = R + 2 by omega,
            sum_range_gaussTransferLipschitzMajorant_add_two]
          have hpow3 : 0 ≤ 1 / (((R : ℝ) + 3) ^ 3) := by positivity
          have hpow2 : 0 ≤ 1 / (((R : ℝ) + 3) ^ 2) := by positivity
          norm_num [Nat.cast_add]
          have hc : (149 / 180 : ℝ) + 1 / 27 + 1 / 9 = 527 / 540 := by
            norm_num
          rw [← hc]
          simp only [one_div] at hpow3 hpow2
          linarith

theorem gaussBranchRatio_one_le_half
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio 1 y ≤ (1 / 2 : ℝ) := by
  have h1 : 0 < 1 + y := by linarith [hy.1]
  have h2 : 0 < 1 + y + 1 := by linarith [hy.1]
  unfold gaussBranchRatio
  norm_num only [Nat.cast_one]
  have heq : (1 + y) / ((1 + y) * (1 + y + 1)) =
      1 / (2 + y) := by
    field_simp [ne_of_gt h1, show 2 + y ≠ 0 by linarith [hy.1]]
    ring
  rw [heq]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [hy.1])

theorem gaussBranchRatio_two_le_one_fifth
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio 2 y ≤ (1 / 5 : ℝ) := by
  have h2 : 0 < 2 + y := by linarith [hy.1]
  have h3 : 0 < 2 + y + 1 := by linarith [hy.1]
  unfold gaussBranchRatio
  norm_num only [Nat.cast_ofNat]
  rw [div_le_iff₀ (mul_pos h2 h3)]
  nlinarith [sq_nonneg y]

theorem gaussBranchRatio_le_endpoint_of_three_le
    {q : ℕ} (hq : 3 ≤ q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio q y ≤
      2 / (((q : ℝ) + 1) * ((q : ℝ) + 2)) := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqy : 0 < (q : ℝ) + y := by linarith [hy.1]
  have hqy1 : 0 < (q : ℝ) + y + 1 := by linarith [hy.1]
  have hq1 : 0 < (q : ℝ) + 1 := by linarith
  have hq2 : 0 < (q : ℝ) + 2 := by linarith
  unfold gaussBranchRatio
  rw [div_le_div_iff₀ (mul_pos hqy hqy1) (mul_pos hq1 hq2)]
  have hyupper : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have hqthree : 0 ≤ (q : ℝ) - 3 := by linarith
  nlinarith [mul_nonneg hy.1 hyupper, mul_nonneg hqthree hyupper]

theorem gaussBranchMotionCoefficient_one_le
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio 1 y /
        (((1 : ℝ) + y) * ((1 : ℝ) + z)) ≤ 1 / 2 := by
  have hden : 1 ≤ ((1 : ℝ) + y) * ((1 : ℝ) + z) := by
    nlinarith [hy.1, hz.1, mul_nonneg hy.1 hz.1]
  exact (div_le_self (gaussBranchRatio_pos (by omega) hy).le hden).trans
    (gaussBranchRatio_one_le_half hy)

theorem gaussBranchMotionCoefficient_two_le
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio 2 y /
        (((2 : ℝ) + y) * ((2 : ℝ) + z)) ≤ 1 / 20 := by
  have hden : 4 ≤ ((2 : ℝ) + y) * ((2 : ℝ) + z) := by
    nlinarith [hy.1, hz.1, mul_nonneg hy.1 hz.1]
  calc
    gaussBranchRatio 2 y / (((2 : ℝ) + y) * ((2 : ℝ) + z)) ≤
        gaussBranchRatio 2 y / 4 := by
      exact div_le_div_of_nonneg_left
        (gaussBranchRatio_pos (by omega) hy).le (by norm_num) hden
    _ ≤ (1 / 5 : ℝ) / 4 := by
      gcongr
      exact gaussBranchRatio_two_le_one_fifth hy
    _ = 1 / 20 := by norm_num

theorem gaussBranchMotionCoefficient_le_cube_sub
    {q : ℕ} (hq : 3 ≤ q) {y z : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio q y /
        (((q : ℝ) + y) * ((q : ℝ) + z)) ≤
      1 / (q : ℝ) ^ 3 - 1 / ((q : ℝ) + 1) ^ 3 := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hyz : 0 ≤ y + z := add_nonneg hy.1 hz.1
  have hden : (q : ℝ) ^ 2 ≤
      ((q : ℝ) + y) * ((q : ℝ) + z) := by
    nlinarith [hy.1, hz.1, mul_nonneg hy.1 hz.1,
      mul_nonneg (by linarith : 0 ≤ (q : ℝ)) hyz]
  have hratio := gaussBranchRatio_le_endpoint_of_three_le hq hy
  have hleft : gaussBranchRatio q y /
      (((q : ℝ) + y) * ((q : ℝ) + z)) ≤
      (2 / (((q : ℝ) + 1) * ((q : ℝ) + 2))) / (q : ℝ) ^ 2 := by
    calc
      gaussBranchRatio q y /
          (((q : ℝ) + y) * ((q : ℝ) + z)) ≤
          gaussBranchRatio q y / (q : ℝ) ^ 2 := by
        exact div_le_div_of_nonneg_left
          (gaussBranchRatio_pos (by omega) hy).le (by positivity) hden
      _ ≤ (2 / (((q : ℝ) + 1) * ((q : ℝ) + 2))) /
          (q : ℝ) ^ 2 := by gcongr
  refine hleft.trans ?_
  have hq0 : 0 < (q : ℝ) := by positivity
  have hq1 : 0 < (q : ℝ) + 1 := by positivity
  have hq2 : 0 < (q : ℝ) + 2 := by positivity
  field_simp
  nlinarith [sq_nonneg ((q : ℝ) - 1)]

theorem gaussBranchWeightCoefficient_le_square_sub
    {q : ℕ} (hq : 3 ≤ q) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1) ^ 2)) /
        ((q : ℝ) + z) ≤
      1 / (q : ℝ) ^ 2 - 1 / ((q : ℝ) + 1) ^ 2 := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hqz : (q : ℝ) ≤ q + z := by linarith [hz.1]
  have hnonneg : 0 ≤
      ((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1) ^ 2) := by
    exact div_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
  calc
    (((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1) ^ 2)) /
        ((q : ℝ) + z) ≤
      (((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1) ^ 2)) /
        (q : ℝ) := by
      exact div_le_div_of_nonneg_left hnonneg (by positivity) hqz
    _ ≤ 1 / (q : ℝ) ^ 2 - 1 / ((q : ℝ) + 1) ^ 2 := by
      field_simp
      nlinarith

def GaussUnitLipschitzBound (K : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ Icc (0 : ℝ) 1 → ∀ ⦃y⦄, y ∈ Icc (0 : ℝ) 1 →
    |f x - f y| ≤ K * |x - y|

theorem abs_gaussTransfer_branchTerm_sub_le
    {q : ℕ} (hq : 0 < q) {K A D : ℝ} {f : ℝ → ℝ}
    (hK : 0 ≤ K) (hD0 : 0 ≤ D) (hf0 : f 0 = 0)
    (hf : GaussUnitLipschitzBound K f)
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (hA : gaussBranchRatio q y /
      (((q : ℝ) + y) * ((q : ℝ) + z)) ≤ A)
    (hD : |gaussBranchRatio q y - gaussBranchRatio q z| ≤
      D * |y - z|) :
    |gaussBranchRatio q y * f (gaussInverseBranch q y) -
        gaussBranchRatio q z * f (gaussInverseBranch q z)| ≤
      K * |y - z| * (A + D / ((q : ℝ) + z)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqz : 0 < (q : ℝ) + z := by linarith [hz.1]
  have hden : 0 < ((q : ℝ) + y) * ((q : ℝ) + z) := by
    exact mul_pos (by linarith [hy.1]) hqz
  have hyi := gaussInverseBranch_mem_Icc q hq hy
  have hzi := gaussInverseBranch_mem_Icc q hq hz
  have hfdiff := hf hyi hzi
  rw [abs_gaussInverseBranch_sub q hq hy.1 hz.1] at hfdiff
  have hfz0 := hf hzi (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have hinvpos : 0 < gaussInverseBranch q z := by
    unfold gaussInverseBranch
    positivity
  have hinvabs : |gaussInverseBranch q z - 0| =
      1 / ((q : ℝ) + z) := by
    rw [sub_zero, abs_of_pos hinvpos]
    rfl
  rw [hf0, hinvabs] at hfz0
  simp only [sub_zero] at hfz0
  have hky0 : 0 ≤ gaussBranchRatio q y :=
    (gaussBranchRatio_pos hq hy).le
  have hfirst :
      |gaussBranchRatio q y *
          (f (gaussInverseBranch q y) - f (gaussInverseBranch q z))| ≤
        K * |y - z| * A := by
    calc
      |gaussBranchRatio q y *
          (f (gaussInverseBranch q y) - f (gaussInverseBranch q z))| =
          gaussBranchRatio q y *
            |f (gaussInverseBranch q y) - f (gaussInverseBranch q z)| := by
        rw [abs_mul, abs_of_nonneg hky0]
      _ ≤ gaussBranchRatio q y *
          (K * (|y - z| /
            (((q : ℝ) + y) * ((q : ℝ) + z)))) := by
        exact mul_le_mul_of_nonneg_left hfdiff hky0
      _ = K * |y - z| *
          (gaussBranchRatio q y /
            (((q : ℝ) + y) * ((q : ℝ) + z))) := by ring
      _ ≤ K * |y - z| * A := by
        exact mul_le_mul_of_nonneg_left hA
          (mul_nonneg hK (abs_nonneg _))
  have hDyz0 : 0 ≤ D * |y - z| := mul_nonneg hD0 (abs_nonneg _)
  have hKdiv0 : 0 ≤ K * (1 / ((q : ℝ) + z)) := by positivity
  have hsecond :
      |(gaussBranchRatio q y - gaussBranchRatio q z) *
          f (gaussInverseBranch q z)| ≤
        K * |y - z| * (D / ((q : ℝ) + z)) := by
    calc
      |(gaussBranchRatio q y - gaussBranchRatio q z) *
          f (gaussInverseBranch q z)| =
          |gaussBranchRatio q y - gaussBranchRatio q z| *
            |f (gaussInverseBranch q z)| := abs_mul _ _
      _ ≤ (D * |y - z|) * (K * (1 / ((q : ℝ) + z))) := by
        exact mul_le_mul hD hfz0 (abs_nonneg _) hDyz0
      _ = K * |y - z| * (D / ((q : ℝ) + z)) := by ring
  calc
    |gaussBranchRatio q y * f (gaussInverseBranch q y) -
        gaussBranchRatio q z * f (gaussInverseBranch q z)| =
      |gaussBranchRatio q y *
          (f (gaussInverseBranch q y) - f (gaussInverseBranch q z)) +
        (gaussBranchRatio q y - gaussBranchRatio q z) *
          f (gaussInverseBranch q z)| := by
        congr 1
        ring
    _ ≤ |gaussBranchRatio q y *
          (f (gaussInverseBranch q y) - f (gaussInverseBranch q z))| +
        |(gaussBranchRatio q y - gaussBranchRatio q z) *
          f (gaussInverseBranch q z)| := abs_add_le _ _
    _ ≤ K * |y - z| * A +
        K * |y - z| * (D / ((q : ℝ) + z)) := add_le_add hfirst hsecond
    _ = K * |y - z| * (A + D / ((q : ℝ) + z)) := by ring

theorem abs_gaussTransfer_branchTerm_sub_le_majorant
    (n : ℕ) {K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hf0 : f 0 = 0)
    (hf : GaussUnitLipschitzBound K f)
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    |gaussBranchRatio (n + 1) y *
          f (gaussInverseBranch (n + 1) y) -
        gaussBranchRatio (n + 1) z *
          f (gaussInverseBranch (n + 1) z)| ≤
      K * |y - z| * gaussTransferLipschitzMajorant n := by
  rcases n with (_ | _ | n)
  · have hbase := abs_gaussTransfer_branchTerm_sub_le
      (q := 1) (K := K) (A := 1 / 2) (D := 1 / 4)
      (by omega) hK (by norm_num) hf0 hf hy hz
      (by
        norm_num only [Nat.cast_one]
        exact gaussBranchMotionCoefficient_one_le hy hz)
      (abs_gaussBranchRatio_one_sub_le hy hz)
    have hden : (1 : ℝ) ≤ 1 + z := by linarith [hz.1]
    have hdiv : (1 / 4 : ℝ) / (1 + z) ≤ 1 / 4 :=
      div_le_self (by norm_num) hden
    calc
      |gaussBranchRatio (0 + 1) y *
            f (gaussInverseBranch (0 + 1) y) -
          gaussBranchRatio (0 + 1) z *
            f (gaussInverseBranch (0 + 1) z)| ≤
          K * |y - z| * (1 / 2 + (1 / 4) / (1 + z)) := by
        norm_num only [zero_add] at hbase ⊢
        exact hbase
      _ ≤ K * |y - z| * (3 / 4) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (abs_nonneg _))
        linarith
      _ = K * |y - z| * gaussTransferLipschitzMajorant 0 := by
        rw [gaussTransferLipschitzMajorant_zero]
  · have hbase := abs_gaussTransfer_branchTerm_sub_le
      (q := 2) (K := K) (A := 1 / 20) (D := 1 / 18)
      (by omega) hK (by norm_num) hf0 hf hy hz
      (gaussBranchMotionCoefficient_two_le hy hz)
      (abs_gaussBranchRatio_two_sub_le hy hz)
    have hden : (2 : ℝ) ≤ 2 + z := by linarith [hz.1]
    have hdiv : (1 / 18 : ℝ) / (2 + z) ≤ 1 / 36 := by
      calc
        (1 / 18 : ℝ) / (2 + z) ≤ (1 / 18 : ℝ) / 2 := by
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        _ = 1 / 36 := by norm_num
    calc
      |gaussBranchRatio (1 + 1) y *
            f (gaussInverseBranch (1 + 1) y) -
          gaussBranchRatio (1 + 1) z *
            f (gaussInverseBranch (1 + 1) z)| ≤
          K * |y - z| * (1 / 20 + (1 / 18) / (2 + z)) := by
        norm_num at hbase ⊢
        exact hbase
      _ ≤ K * |y - z| * (7 / 90) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (abs_nonneg _))
        norm_num at hdiv ⊢
        linarith
      _ = K * |y - z| * gaussTransferLipschitzMajorant 1 := by
        rw [gaussTransferLipschitzMajorant_one]
  · let q : ℕ := n + 3
    have hq : 3 ≤ q := by dsimp [q]; omega
    let A : ℝ := 1 / (q : ℝ) ^ 3 - 1 / ((q : ℝ) + 1) ^ 3
    let D : ℝ := ((q : ℝ) - 1) /
      ((q : ℝ) * ((q : ℝ) + 1) ^ 2)
    have hD0 : 0 ≤ D := by
      dsimp [D]
      exact div_nonneg (by
        have : (3 : ℝ) ≤ q := by exact_mod_cast hq
        linarith) (by
          have hq0 : (0 : ℝ) < q := by positivity
          exact mul_nonneg hq0.le (sq_nonneg _))
    have hbase := abs_gaussTransfer_branchTerm_sub_le
      (q := q) (K := K) (A := A) (D := D)
      (by dsimp [q]; omega) hK hD0 hf0 hf hy hz
      (by
        dsimp [A]
        exact gaussBranchMotionCoefficient_le_cube_sub hq hy hz)
      (by
        dsimp [D]
        exact abs_gaussBranchRatio_sub_le_of_three_le hq hy hz)
    have hweight : D / ((q : ℝ) + z) ≤
        1 / (q : ℝ) ^ 2 - 1 / ((q : ℝ) + 1) ^ 2 := by
      dsimp [D]
      exact gaussBranchWeightCoefficient_le_square_sub hq hz
    calc
      |gaussBranchRatio (n + 2 + 1) y *
            f (gaussInverseBranch (n + 2 + 1) y) -
          gaussBranchRatio (n + 2 + 1) z *
            f (gaussInverseBranch (n + 2 + 1) z)| ≤
          K * |y - z| * (A + D / ((q : ℝ) + z)) := by
        simpa [q] using hbase
      _ ≤ K * |y - z| *
          (A + (1 / (q : ℝ) ^ 2 - 1 / ((q : ℝ) + 1) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (abs_nonneg _))
        linarith
      _ = K * |y - z| * gaussTransferLipschitzMajorant (n + 2) := by
        rw [gaussTransferLipschitzMajorant_add_two]
        dsimp [A, q]
        have hcast3 : (((n + 3 : ℕ) : ℝ) + 1) =
            ((n + 4 : ℕ) : ℝ) := by
          norm_num [Nat.cast_add]
          ring
        rw [hcast3]

def gaussTransferPartial (R : ℕ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.range R,
    gaussBranchRatio (n + 1) y * f (gaussInverseBranch (n + 1) y)

theorem abs_gaussTransferPartial_sub_le
    (R : ℕ) {K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hf0 : f 0 = 0)
    (hf : GaussUnitLipschitzBound K f)
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    |gaussTransferPartial R f y - gaussTransferPartial R f z| ≤
      (527 / 540 : ℝ) * K * |y - z| := by
  unfold gaussTransferPartial
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ n ∈ Finset.range R,
        (gaussBranchRatio (n + 1) y * f (gaussInverseBranch (n + 1) y) -
          gaussBranchRatio (n + 1) z * f (gaussInverseBranch (n + 1) z))| ≤
      ∑ n ∈ Finset.range R,
        |gaussBranchRatio (n + 1) y * f (gaussInverseBranch (n + 1) y) -
          gaussBranchRatio (n + 1) z * f (gaussInverseBranch (n + 1) z)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range R,
        K * |y - z| * gaussTransferLipschitzMajorant n := by
      apply Finset.sum_le_sum
      intro n hn
      exact abs_gaussTransfer_branchTerm_sub_le_majorant n hK hf0 hf hy hz
    _ = K * |y - z| *
        (∑ n ∈ Finset.range R, gaussTransferLipschitzMajorant n) := by
      rw [Finset.mul_sum]
    _ ≤ K * |y - z| * (527 / 540 : ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (sum_range_gaussTransferLipschitzMajorant_le R)
        (mul_nonneg hK (abs_nonneg _))
    _ = (527 / 540 : ℝ) * K * |y - z| := by ring

theorem summable_gaussTransfer_branch_of_centered_lipschitz
    {K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hf0 : f 0 = 0)
    (hf : GaussUnitLipschitzBound K f)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Summable fun n : ℕ =>
      gaussBranchRatio (n + 1) y * f (gaussInverseBranch (n + 1) y) := by
  have hweights : Summable fun n : ℕ => gaussBranchRatio (n + 1) y :=
    (hasSum_gaussBranchRatio y hy).summable
  have hmajor : Summable fun n : ℕ =>
      K * gaussBranchRatio (n + 1) y := hweights.mul_left K
  apply Summable.of_norm_bounded hmajor
  intro n
  have hn : 0 < n + 1 := by omega
  have hi := gaussInverseBranch_mem_Icc (n + 1) hn hy
  have hfbound := hf hi (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  simp only [hf0, sub_zero] at hfbound
  have hinvnonneg : 0 ≤ gaussInverseBranch (n + 1) y := hi.1
  have hinvle : |gaussInverseBranch (n + 1) y| ≤ 1 := by
    rw [abs_of_nonneg hinvnonneg]
    exact hi.2
  have hfone : |f (gaussInverseBranch (n + 1) y)| ≤ K := by
    calc
      |f (gaussInverseBranch (n + 1) y)| ≤
          K * |gaussInverseBranch (n + 1) y| := hfbound
      _ ≤ K * 1 := by
        apply mul_le_mul_of_nonneg_left _ hK
        simpa only [sub_zero] using hinvle
      _ = K := mul_one _
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (gaussBranchRatio_pos hn hy).le]
  simpa only [mul_comm] using
    (mul_le_mul_of_nonneg_left hfone
      (gaussBranchRatio_pos hn hy).le)

theorem tendsto_gaussTransferPartial
    {K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hf0 : f 0 = 0)
    (hf : GaussUnitLipschitzBound K f)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun R : ℕ => gaussTransferPartial R f y) atTop
      (𝓝 (gaussTransfer f y)) := by
  have hs := summable_gaussTransfer_branch_of_centered_lipschitz
    hK hf0 hf hy
  unfold gaussTransferPartial gaussTransfer
  exact hs.hasSum.tendsto_sum_nat

theorem gaussTransfer_strict_lipschitz_contraction
    {K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K) (hf0 : f 0 = 0)
    (hf : GaussUnitLipschitzBound K f) :
    GaussUnitLipschitzBound ((527 / 540 : ℝ) * K) (gaussTransfer f) := by
  intro y hy z hz
  have hyT := tendsto_gaussTransferPartial hK hf0 hf hy
  have hzT := tendsto_gaussTransferPartial hK hf0 hf hz
  have hlim : Tendsto
      (fun R : ℕ => |gaussTransferPartial R f y -
        gaussTransferPartial R f z|) atTop
      (𝓝 |gaussTransfer f y - gaussTransfer f z|) :=
    (hyT.sub hzT).abs
  exact le_of_tendsto' hlim fun R =>
    abs_gaussTransferPartial_sub_le R hK hf0 hf hy hz

def gaussBranchWeightLipschitzEnvelope (q : ℕ) : ℝ :=
  if q = 0 then 0
  else if q = 1 then 1 / 4
  else if q = 2 then 1 / 18
  else ((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) + 1) ^ 2)

theorem abs_gaussBranchRatio_sub_le_envelope
    {q : ℕ} (hq : 0 < q) {y z : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    |gaussBranchRatio q y - gaussBranchRatio q z| ≤
      gaussBranchWeightLipschitzEnvelope q * |y - z| := by
  rcases q with (_ | _ | q)
  · omega
  · simpa [gaussBranchWeightLipschitzEnvelope] using
      abs_gaussBranchRatio_one_sub_le hy hz
  · rcases q with (_ | q)
    · simpa [gaussBranchWeightLipschitzEnvelope] using
      abs_gaussBranchRatio_two_sub_le hy hz
    · simpa only [gaussBranchWeightLipschitzEnvelope, if_neg (by omega : q + 3 ≠ 0),
        if_neg (by omega : q + 3 ≠ 1), if_neg (by omega : q + 3 ≠ 2)] using
        abs_gaussBranchRatio_sub_le_of_three_le (by omega : 3 ≤ q + 3) hy hz

theorem gaussBranchWeightLipschitzEnvelope_le_ratio_zero
    {q : ℕ} (hq : 0 < q) :
    gaussBranchWeightLipschitzEnvelope q ≤ gaussBranchRatio q 0 := by
  rcases q with (_ | _ | q)
  · omega
  · norm_num [gaussBranchWeightLipschitzEnvelope, gaussBranchRatio]
  · rcases q with (_ | q)
    · norm_num [gaussBranchWeightLipschitzEnvelope, gaussBranchRatio]
    · have hqR : (3 : ℝ) ≤ q + 3 := by exact_mod_cast (show 3 ≤ q + 3 by omega)
      simp only [gaussBranchWeightLipschitzEnvelope,
        if_neg (by omega : q + 3 ≠ 0), if_neg (by omega : q + 3 ≠ 1),
        if_neg (by omega : q + 3 ≠ 2), gaussBranchRatio, add_zero,
        Nat.cast_add, one_div]
      norm_num only [Nat.cast_one]
      have hq0 : 0 < (q : ℝ) + 3 := by positivity
      have hq1 : 0 < (q : ℝ) + 4 := by positivity
      field_simp
      nlinarith

def finiteGaussDigitTailDensity (digits : Finset ℕ) (y : ℝ) : ℝ :=
  ∑ n ∈ digits, gaussBranchRatio (n + 1) y

def finiteGaussDigitProbability (digits : Finset ℕ) : ℝ :=
  ∑ n ∈ digits, gaussMeasure.real (firstDigitCylinder (n + 1))

theorem finiteGaussDigitTailDensity_nonneg
    (digits : Finset ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ finiteGaussDigitTailDensity digits y := by
  unfold finiteGaussDigitTailDensity
  exact Finset.sum_nonneg fun n hn => (gaussBranchRatio_pos (by omega) hy).le

theorem finiteGaussDigitProbability_nonneg (digits : Finset ℕ) :
    0 ≤ finiteGaussDigitProbability digits := by
  unfold finiteGaussDigitProbability
  exact Finset.sum_nonneg fun _ _ => measureReal_nonneg

theorem finiteGaussDigitTailDensity_lipschitz_ratio_zero
    (digits : Finset ℕ) :
    GaussUnitLipschitzBound (finiteGaussDigitTailDensity digits 0)
      (finiteGaussDigitTailDensity digits) := by
  intro y hy z hz
  unfold finiteGaussDigitTailDensity
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ n ∈ digits,
        (gaussBranchRatio (n + 1) y - gaussBranchRatio (n + 1) z)| ≤
      ∑ n ∈ digits,
        |gaussBranchRatio (n + 1) y - gaussBranchRatio (n + 1) z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ digits,
        gaussBranchWeightLipschitzEnvelope (n + 1) * |y - z| := by
      apply Finset.sum_le_sum
      intro n hn
      exact abs_gaussBranchRatio_sub_le_envelope (by omega) hy hz
    _ ≤ ∑ n ∈ digits,
        gaussBranchRatio (n + 1) 0 * |y - z| := by
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_right
        (gaussBranchWeightLipschitzEnvelope_le_ratio_zero (by omega))
        (abs_nonneg _)
    _ = (∑ n ∈ digits, gaussBranchRatio (n + 1) 0) * |y - z| := by
      rw [Finset.sum_mul]

theorem gaussBranchRatio_zero_le_six_mul_measureReal
    {q : ℕ} (hq : 0 < q) :
    gaussBranchRatio q 0 ≤
      6 * gaussMeasure.real (firstDigitCylinder q) := by
  have h := ofReal_gaussBranchRatio_le_six_mul_firstDigitMeasure
    hq (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have hreal := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_ofReal (gaussBranchRatio_pos hq (by norm_num)).le,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  change gaussBranchRatio q 0 ≤
    6 * (gaussMeasure (firstDigitCylinder q)).toReal
  exact hreal

theorem finiteGaussDigitTailDensity_zero_le_six_mul_probability
    (digits : Finset ℕ) :
    finiteGaussDigitTailDensity digits 0 ≤
      6 * finiteGaussDigitProbability digits := by
  unfold finiteGaussDigitTailDensity finiteGaussDigitProbability
  calc
    (∑ n ∈ digits, gaussBranchRatio (n + 1) 0) ≤
      ∑ n ∈ digits,
        6 * gaussMeasure.real (firstDigitCylinder (n + 1)) := by
      apply Finset.sum_le_sum
      intro n hn
      exact gaussBranchRatio_zero_le_six_mul_measureReal (by omega)
    _ = 6 * ∑ n ∈ digits,
        gaussMeasure.real (firstDigitCylinder (n + 1)) := by
      rw [Finset.mul_sum]

theorem finiteGaussDigitTailDensity_div_probability_lipschitz
    (digits : Finset ℕ) (hprob : 0 < finiteGaussDigitProbability digits) :
    GaussUnitLipschitzBound 6
      (fun y => finiteGaussDigitTailDensity digits y /
        finiteGaussDigitProbability digits) := by
  have hlip := finiteGaussDigitTailDensity_lipschitz_ratio_zero digits
  intro y hy z hz
  rw [div_sub_div_same]
  rw [abs_div, abs_of_pos hprob]
  have h0 := finiteGaussDigitTailDensity_zero_le_six_mul_probability digits
  calc
    |finiteGaussDigitTailDensity digits y -
        finiteGaussDigitTailDensity digits z| /
        finiteGaussDigitProbability digits ≤
      (finiteGaussDigitTailDensity digits 0 * |y - z|) /
        finiteGaussDigitProbability digits := by
      exact div_le_div_of_nonneg_right (hlip hy hz) hprob.le
    _ ≤ (6 * finiteGaussDigitProbability digits * |y - z|) /
        finiteGaussDigitProbability digits := by
      apply div_le_div_of_nonneg_right _ hprob.le
      exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
    _ = 6 * |y - z| := by field_simp

end

end Erdos1002

end

-- Erdos1002.GaussTransferAdjoint
section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos1002

noncomputable section

theorem gaussBranch_lintegral_change
    {q : ℕ} (hq : 0 < q) {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1) (u : ℝ → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ x in gaussInverseBranch q '' s, u x ∂gaussMeasure) =
      ∫⁻ y in s,
        ENNReal.ofReal (gaussBranchRatio q y) *
          u (gaussInverseBranch q y) ∂gaussMeasure := by
  have himageM := measurableSet_gaussInverseBranch_image hq hsM hs
  have himage := gaussInverseBranch_image_subset_unit hq hs
  have hcomp : Measurable fun y =>
      ENNReal.ofReal (gaussBranchRatio q y) *
        u (gaussInverseBranch q y) :=
    (measurable_ofReal_gaussBranchRatio q).mul
      (hu.comp (measurable_gaussInverseBranch q))
  rw [gaussMeasure_eq_volume_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      measurable_gaussDensity hu himageM]
  calc
    (∫⁻ x in gaussInverseBranch q '' s,
        (gaussDensity * u) x ∂volume) =
      ∫⁻ y in s,
        ENNReal.ofReal (1 / (((q : ℝ) + y) ^ 2)) *
          ((gaussDensity * u) (gaussInverseBranch q y)) ∂volume := by
      have hchange :=
        lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
          (f := gaussInverseBranch q)
          (f' := fun y : ℝ => -1 / (((q : ℝ) + y) ^ 2)) hsM
          (fun y hy => by
            have hqR : (0 : ℝ) < q := by exact_mod_cast hq
            exact (hasDerivAt_gaussInverseBranch
              (q := q) (y := y) (by linarith [(hs hy).1])).hasDerivWithinAt)
          (antitoneOn_gaussInverseBranch_of_subset_unit hq hs)
          (gaussDensity * u)
      simpa only [neg_div, neg_neg] using hchange
    _ = ∫⁻ y in s,
        gaussDensity y *
          (ENNReal.ofReal (gaussBranchRatio q y) *
            u (gaussInverseBranch q y)) ∂volume := by
      have hzero : volume.restrict s ({0} : Set ℝ) = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton 0)]
        exact measure_mono_null inter_subset_left (measure_singleton 0)
      have hae0 : ∀ᵐ y ∂volume.restrict s, y ∉ ({0} : Set ℝ) :=
        measure_eq_zero_iff_ae_notMem.mp hzero
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hsM, hae0] with y hy hy0
      have hycc : y ∈ Icc (0 : ℝ) 1 := hs hy
      have hyne : y ≠ 0 := by
        simpa only [mem_singleton_iff] using hy0
      have hyunit : y ∈ Ioc (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hycc.1 (Ne.symm hyne), hycc.2⟩
      have hyinv := gaussInverseBranch_image_subset_unit hq hs
        ⟨y, hy, rfl⟩
      simp only [Pi.mul_apply]
      rw [gaussDensity_eq_ofReal_on_unit hyunit,
        gaussDensity_eq_ofReal_on_unit hyinv]
      have hcore :
          ENNReal.ofReal (1 / (((q : ℝ) + y) ^ 2)) *
              ENNReal.ofReal
                (gaussDensityReal (gaussInverseBranch q y)) =
            ENNReal.ofReal (gaussDensityReal y) *
              ENNReal.ofReal (gaussBranchRatio q y) := by
        rw [← ENNReal.ofReal_mul (by positivity :
            0 ≤ 1 / (((q : ℝ) + y) ^ 2)),
          inverseBranchJacobian_mul_gaussDensityReal hq hycc,
          gaussBranchDensityReal_eq_ratio_mul_gaussDensityReal hq hycc,
          ENNReal.ofReal_mul (gaussBranchRatio_pos hq hycc).le]
        rw [mul_comm]
      calc
        ENNReal.ofReal (1 / (((q : ℝ) + y) ^ 2)) *
            (ENNReal.ofReal
                (gaussDensityReal (gaussInverseBranch q y)) *
              u (gaussInverseBranch q y)) =
            (ENNReal.ofReal (1 / (((q : ℝ) + y) ^ 2)) *
              ENNReal.ofReal
                (gaussDensityReal (gaussInverseBranch q y))) *
              u (gaussInverseBranch q y) := by rw [mul_assoc]
        _ = (ENNReal.ofReal (gaussDensityReal y) *
              ENNReal.ofReal (gaussBranchRatio q y)) *
              u (gaussInverseBranch q y) := by rw [hcore]
        _ = ENNReal.ofReal (gaussDensityReal y) *
              (ENNReal.ofReal (gaussBranchRatio q y) *
                u (gaussInverseBranch q y)) := by rw [mul_assoc]
    _ = ∫⁻ y in s,
        ENNReal.ofReal (gaussBranchRatio q y) *
          u (gaussInverseBranch q y) ∂volume.withDensity gaussDensity := by
      have hwith := setLIntegral_withDensity_eq_setLIntegral_mul volume
        measurable_gaussDensity hcomp hsM
      exact hwith.symm

def gaussTransferENN (f : ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ,
    ENNReal.ofReal (gaussBranchRatio (n + 1) y) *
      f (gaussInverseBranch (n + 1) y)

theorem measurable_gaussTransferENN {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (gaussTransferENN f) := by
  unfold gaussTransferENN
  refine Measurable.tsum fun n => ?_
  exact (measurable_ofReal_gaussBranchRatio (n + 1)).mul
    (hf.comp (measurable_gaussInverseBranch (n + 1)))

theorem gaussMeasure_Ico_ae :
    ∀ᵐ y ∂gaussMeasure, y ∈ Ico (0 : ℝ) 1 :=
  (mem_ae_iff_prob_eq_one measurableSet_Ico).2 gaussMeasure_Ico_unit

theorem pairwise_disjoint_gaussInverseBranch_images
    (s : Set ℝ) :
    Pairwise fun m n : ℕ =>
      Disjoint
        (gaussInverseBranch (m + 1) '' (s ∩ Ico (0 : ℝ) 1))
        (gaussInverseBranch (n + 1) '' (s ∩ Ico (0 : ℝ) 1)) := by
  intro m n hmn
  apply (pairwise_disjoint_firstDigitCylinder hmn).mono
  · rw [← gaussMap_preimage_inter_firstDigitCylinder s (m + 1) (by omega)]
    exact inter_subset_right
  · rw [← gaussMap_preimage_inter_firstDigitCylinder s (n + 1) (by omega)]
    exact inter_subset_right

theorem setLIntegral_gaussTransferENN
    {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {s : Set ℝ} (hsM : MeasurableSet s) :
    (∫⁻ y in s, gaussTransferENN f y ∂gaussMeasure) =
      ∫⁻ x in gaussMap ⁻¹' s, f x ∂gaussMeasure := by
  let tail : Set ℝ := s ∩ Ico (0 : ℝ) 1
  have htailM : MeasurableSet tail := hsM.inter measurableSet_Ico
  have htail : tail ⊆ Icc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨hy.2.1, hy.2.2.le⟩
  have hsAE : s =ᵐ[gaussMeasure] tail := by
    filter_upwards [gaussMeasure_Ico_ae] with y hy
    exact ⟨fun h => ⟨h, hy⟩, And.left⟩
  have hpreAE : (gaussMap ⁻¹' s : Set ℝ) =ᵐ[gaussMeasure]
      ((gaussMap ⁻¹' s) ∩ Ioc (0 : ℝ) 1 : Set ℝ) := by
    filter_upwards [gaussMeasure_unit_ae] with x hx
    exact ⟨fun h => ⟨h, hx⟩, And.left⟩
  have himageM : ∀ n : ℕ, MeasurableSet
      (gaussInverseBranch (n + 1) '' tail) := by
    intro n
    exact measurableSet_gaussInverseBranch_image (by omega) htailM htail
  calc
    (∫⁻ y in s, gaussTransferENN f y ∂gaussMeasure) =
        ∫⁻ y in tail, gaussTransferENN f y ∂gaussMeasure := by
      rw [Measure.restrict_congr_set hsAE]
    _ = ∫⁻ y in tail, ∑' n : ℕ,
          ENNReal.ofReal (gaussBranchRatio (n + 1) y) *
            f (gaussInverseBranch (n + 1) y) ∂gaussMeasure := rfl
    _ = ∑' n : ℕ, ∫⁻ y in tail,
          ENNReal.ofReal (gaussBranchRatio (n + 1) y) *
            f (gaussInverseBranch (n + 1) y) ∂gaussMeasure := by
      rw [lintegral_tsum]
      intro n
      exact ((measurable_ofReal_gaussBranchRatio (n + 1)).mul
        (hf.comp (measurable_gaussInverseBranch (n + 1)))).aemeasurable
    _ = ∑' n : ℕ,
        ∫⁻ x in gaussInverseBranch (n + 1) '' tail,
          f x ∂gaussMeasure := by
      apply tsum_congr
      intro n
      exact (gaussBranch_lintegral_change (q := n + 1) (by omega)
        htailM htail f hf).symm
    _ = ∫⁻ x in ⋃ n : ℕ,
        gaussInverseBranch (n + 1) '' tail, f x ∂gaussMeasure := by
      exact (lintegral_iUnion himageM
        (pairwise_disjoint_gaussInverseBranch_images s) f).symm
    _ = ∫⁻ x in gaussMap ⁻¹' s ∩ Ioc (0 : ℝ) 1,
        f x ∂gaussMeasure := by
      rw [gaussMap_preimage_inter_unit]
    _ = ∫⁻ x in gaussMap ⁻¹' s, f x ∂gaussMeasure := by
      rw [Measure.restrict_congr_set hpreAE]

theorem lintegral_gaussTransferENN
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, gaussTransferENN f y ∂gaussMeasure) =
      ∫⁻ x, f x ∂gaussMeasure := by
  have h := setLIntegral_gaussTransferENN hf (s := Set.univ)
    MeasurableSet.univ
  simpa only [Measure.restrict_univ, preimage_univ] using h

theorem measurable_gaussTransferENN_iterate
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    Measurable ((gaussTransferENN^[m]) f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact measurable_gaussTransferENN ih

theorem setLIntegral_gaussTransferENN_iterate
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (m : ℕ)
    {s : Set ℝ} (hsM : MeasurableSet s) :
    (∫⁻ y in s, (gaussTransferENN^[m]) f y ∂gaussMeasure) =
      ∫⁻ x in (gaussOrbit m) ⁻¹' s, f x ∂gaussMeasure := by
  induction m generalizing s with
  | zero =>
      have horbit : gaussOrbit 0 = id := by
        funext x
        exact gaussOrbit_zero x
      rw [horbit, Set.preimage_id]
      rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      rw [setLIntegral_gaussTransferENN
        (measurable_gaussTransferENN_iterate hf m) hsM]
      rw [ih (hsM.preimage measurable_gaussMap)]
      have hset : (gaussOrbit m) ⁻¹' (gaussMap ⁻¹' s) =
          (gaussOrbit (m + 1)) ⁻¹' s := by
        ext x
        change (gaussMap (gaussOrbit m x) ∈ s) ↔
          (gaussOrbit (m + 1) x ∈ s)
        rw [gaussOrbit_succ]
      rw [hset]

theorem lintegral_gaussTransferENN_iterate
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    (∫⁻ y, (gaussTransferENN^[m]) f y ∂gaussMeasure) =
      ∫⁻ x, f x ∂gaussMeasure := by
  have h := setLIntegral_gaussTransferENN_iterate hf m
    (s := Set.univ) MeasurableSet.univ
  simpa only [Measure.restrict_univ, preimage_univ] using h

def GaussUnitNonnegative (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ Icc (0 : ℝ) 1 → 0 ≤ f x

def GaussUnitUpperBound (A : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ Icc (0 : ℝ) 1 → f x ≤ A

theorem summable_gaussTransfer_branch_of_unit_bounds
    {A : ℝ} {f : ℝ → ℝ}
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Summable fun n : ℕ =>
      gaussBranchRatio (n + 1) y *
        f (gaussInverseBranch (n + 1) y) := by
  have hweights : Summable fun n : ℕ =>
      gaussBranchRatio (n + 1) y :=
    (hasSum_gaussBranchRatio y hy).summable
  have hmajor : Summable fun n : ℕ =>
      gaussBranchRatio (n + 1) y * A := hweights.mul_right A
  apply Summable.of_norm_bounded hmajor
  intro n
  have hn : 0 < n + 1 := by omega
  have hi := gaussInverseBranch_mem_Icc (n + 1) hn hy
  have hratio : 0 ≤ gaussBranchRatio (n + 1) y :=
    (gaussBranchRatio_pos hn hy).le
  have hterm : 0 ≤ gaussBranchRatio (n + 1) y *
      f (gaussInverseBranch (n + 1) y) :=
    mul_nonneg hratio (hf0 hi)
  rw [Real.norm_eq_abs, abs_of_nonneg hterm]
  exact mul_le_mul_of_nonneg_left (hfA hi) hratio

theorem gaussTransfer_nonnegative_of_unit_bounds
    {f : ℝ → ℝ} (hf0 : GaussUnitNonnegative f) :
    GaussUnitNonnegative (gaussTransfer f) := by
  intro y hy
  unfold gaussTransfer
  exact tsum_nonneg fun n => mul_nonneg
    (gaussBranchRatio_pos (by omega) hy).le
    (hf0 (gaussInverseBranch_mem_Icc (n + 1) (by omega) hy))

theorem gaussTransfer_upperBound_of_unit_bounds
    {A : ℝ} {f : ℝ → ℝ}
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f) :
    GaussUnitUpperBound A (gaussTransfer f) := by
  intro y hy
  have hs := summable_gaussTransfer_branch_of_unit_bounds hf0 hfA hy
  have hweights : Summable fun n : ℕ =>
      gaussBranchRatio (n + 1) y :=
    (hasSum_gaussBranchRatio y hy).summable
  unfold gaussTransfer
  calc
    (∑' n : ℕ, gaussBranchRatio (n + 1) y *
        f (gaussInverseBranch (n + 1) y)) ≤
      ∑' n : ℕ, gaussBranchRatio (n + 1) y * A := by
        exact Summable.tsum_le_tsum (fun n =>
          mul_le_mul_of_nonneg_left
            (hfA (gaussInverseBranch_mem_Icc (n + 1) (by omega) hy))
            (gaussBranchRatio_pos (by omega) hy).le)
          hs (hweights.mul_right A)
    _ = A * ∑' n : ℕ, gaussBranchRatio (n + 1) y := by
      simp_rw [mul_comm (gaussBranchRatio _ _) A]
      rw [tsum_mul_left]
    _ = A := by rw [(hasSum_gaussBranchRatio y hy).tsum_eq, mul_one]

theorem ofReal_gaussTransfer_eq_gaussTransferENN
    {A : ℝ} {f : ℝ → ℝ}
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (gaussTransfer f y) =
      gaussTransferENN (fun x => ENNReal.ofReal (f x)) y := by
  have hs := summable_gaussTransfer_branch_of_unit_bounds hf0 hfA hy
  unfold gaussTransfer gaussTransferENN
  rw [ENNReal.ofReal_tsum_of_nonneg]
  · apply tsum_congr
    intro n
    have hn : 0 < n + 1 := by omega
    have hi := gaussInverseBranch_mem_Icc (n + 1) hn hy
    rw [ENNReal.ofReal_mul (gaussBranchRatio_pos hn hy).le]
  · intro n
    exact mul_nonneg (gaussBranchRatio_pos (by omega) hy).le
      (hf0 (gaussInverseBranch_mem_Icc (n + 1) (by omega) hy))
  · exact hs

theorem gaussTransfer_iterate_unit_bounds
    {A : ℝ} {f : ℝ → ℝ}
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    (m : ℕ) :
    GaussUnitNonnegative ((gaussTransfer^[m]) f) ∧
      GaussUnitUpperBound A ((gaussTransfer^[m]) f) := by
  induction m with
  | zero => exact ⟨hf0, hfA⟩
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨gaussTransfer_nonnegative_of_unit_bounds ih.1,
        gaussTransfer_upperBound_of_unit_bounds ih.1 ih.2⟩

theorem ofReal_gaussTransfer_iterate_eq_gaussTransferENN_iterate
    {A : ℝ} {f : ℝ → ℝ}
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    (m : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal ((gaussTransfer^[m]) f y) =
      (gaussTransferENN^[m]) (fun x => ENNReal.ofReal (f x)) y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hb := gaussTransfer_iterate_unit_bounds hf0 hfA m
      rw [ofReal_gaussTransfer_eq_gaussTransferENN hb.1 hb.2 hy]
      unfold gaussTransferENN
      apply tsum_congr
      intro n
      congr 1
      exact ih (gaussInverseBranch_mem_Icc (n + 1) (by omega) hy)

theorem gaussTransfer_eq_centered_add
    {A : ℝ} {f : ℝ → ℝ}
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussTransfer f y =
      gaussTransfer (fun x => f x - f 0) y + f 0 := by
  let g : ℝ → ℝ := fun x => f x - f 0
  let c : ℕ → ℝ := fun n => gaussBranchRatio (n + 1) y * f 0
  have hsf := summable_gaussTransfer_branch_of_unit_bounds hf0 hfA hy
  have hsc : Summable c :=
    ((hasSum_gaussBranchRatio y hy).summable.mul_right (f 0))
  have hsg : Summable fun n : ℕ =>
      gaussBranchRatio (n + 1) y * g (gaussInverseBranch (n + 1) y) := by
    have hsub := hsf.sub hsc
    apply hsub.congr
    intro n
    dsimp only [g, c]
    ring
  unfold gaussTransfer
  calc
    (∑' n : ℕ, gaussBranchRatio (n + 1) y *
        f (gaussInverseBranch (n + 1) y)) =
      ∑' n : ℕ,
        (gaussBranchRatio (n + 1) y *
            g (gaussInverseBranch (n + 1) y) + c n) := by
      apply tsum_congr
      intro n
      dsimp only [g, c]
      ring
    _ = (∑' n : ℕ, gaussBranchRatio (n + 1) y *
          g (gaussInverseBranch (n + 1) y)) + ∑' n : ℕ, c n := by
      exact hsg.tsum_add hsc
    _ = (∑' n : ℕ, gaussBranchRatio (n + 1) y *
          g (gaussInverseBranch (n + 1) y)) + f 0 := by
      rw [show (∑' n : ℕ, c n) = f 0 by
        dsimp only [c]
        rw [tsum_mul_right, (hasSum_gaussBranchRatio y hy).tsum_eq,
          one_mul]]

theorem gaussTransfer_strict_lipschitz_contraction_general
    {A K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K)
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    (hf : GaussUnitLipschitzBound K f) :
    GaussUnitLipschitzBound ((527 / 540 : ℝ) * K)
      (gaussTransfer f) := by
  let g : ℝ → ℝ := fun x => f x - f 0
  have hg0 : g 0 = 0 := by simp [g]
  have hg : GaussUnitLipschitzBound K g := by
    intro y hy z hz
    simpa only [g, sub_sub_sub_cancel_right] using hf hy hz
  have hcontract := gaussTransfer_strict_lipschitz_contraction hK hg0 hg
  intro y hy z hz
  rw [gaussTransfer_eq_centered_add hf0 hfA hy,
    gaussTransfer_eq_centered_add hf0 hfA hz]
  simpa only [g, add_sub_add_right_eq_sub] using hcontract hy hz

theorem gaussTransfer_iterate_lipschitz
    {A K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K)
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    (hf : GaussUnitLipschitzBound K f) (m : ℕ) :
    GaussUnitLipschitzBound ((527 / 540 : ℝ) ^ m * K)
      ((gaussTransfer^[m]) f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hb := gaussTransfer_iterate_unit_bounds hf0 hfA m
      have hstep := gaussTransfer_strict_lipschitz_contraction_general
        (mul_nonneg (by positivity) hK) hb.1 hb.2 ih
      convert hstep using 1
      ring

def finiteGaussDigitEvent (digits : Finset ℕ) : Set ℝ :=
  ⋃ n ∈ digits, firstDigitCylinder (n + 1)

theorem pairwiseDisjoint_firstDigitCylinder_on_finset (digits : Finset ℕ) :
    (↑digits : Set ℕ).PairwiseDisjoint
      (fun n => firstDigitCylinder (n + 1)) := by
  intro m _hm n _hn hmn
  exact pairwise_disjoint_firstDigitCylinder hmn

theorem gaussMeasure_finiteGaussDigitEvent (digits : Finset ℕ) :
    gaussMeasure (finiteGaussDigitEvent digits) =
      ∑ n ∈ digits, gaussMeasure (firstDigitCylinder (n + 1)) := by
  unfold finiteGaussDigitEvent
  exact measure_biUnion_finset
    (pairwiseDisjoint_firstDigitCylinder_on_finset digits)
    (fun n _ => measurableSet_Ioc)

theorem gaussMeasure_real_finiteGaussDigitEvent (digits : Finset ℕ) :
    gaussMeasure.real (finiteGaussDigitEvent digits) =
      finiteGaussDigitProbability digits := by
  rw [measureReal_def, gaussMeasure_finiteGaussDigitEvent]
  unfold finiteGaussDigitProbability
  rw [ENNReal.toReal_sum (fun n hn => measure_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro n hn
  rfl

theorem measurable_finiteGaussDigitTailDensity (digits : Finset ℕ) :
    Measurable (finiteGaussDigitTailDensity digits) := by
  unfold finiteGaussDigitTailDensity
  have hsum : StronglyMeasurable
      (∑ n ∈ digits, fun y => gaussBranchRatio (n + 1) y) := by
    exact Finset.stronglyMeasurable_sum digits fun n _ =>
      (measurable_gaussBranchRatio (n + 1)).stronglyMeasurable
  convert hsum.measurable using 1
  funext y
  simp only [Finset.sum_apply]

theorem finiteGaussDigitTailDensity_le_six_mul_probability
    (digits : Finset ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    finiteGaussDigitTailDensity digits y ≤
      6 * finiteGaussDigitProbability digits := by
  unfold finiteGaussDigitTailDensity finiteGaussDigitProbability
  calc
    (∑ n ∈ digits, gaussBranchRatio (n + 1) y) ≤
      ∑ n ∈ digits,
        6 * gaussMeasure.real (firstDigitCylinder (n + 1)) := by
      apply Finset.sum_le_sum
      intro n hn
      have h := ofReal_gaussBranchRatio_le_six_mul_firstDigitMeasure
        (q := n + 1) (by omega) hy
      have hr := ENNReal.toReal_mono (by finiteness) h
      have hpos := gaussBranchRatio_pos (q := n + 1) (Nat.succ_pos n) hy
      rw [ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofNat] at hr
      simpa only [measureReal_def] using hr
    _ = 6 * ∑ n ∈ digits,
        gaussMeasure.real (firstDigitCylinder (n + 1)) := by
      rw [Finset.mul_sum]

theorem lintegral_finiteGaussDigitTailDensity (digits : Finset ℕ) :
    (∫⁻ y, ENNReal.ofReal (finiteGaussDigitTailDensity digits y)
        ∂gaussMeasure) =
      ENNReal.ofReal (finiteGaussDigitProbability digits) := by
  have hunivAE : (Set.univ : Set ℝ) =ᵐ[gaussMeasure] Ico (0 : ℝ) 1 := by
    filter_upwards [gaussMeasure_Ico_ae] with y hy
    exact ⟨fun _ => hy, fun _ => Set.mem_univ y⟩
  calc
    (∫⁻ y, ENNReal.ofReal (finiteGaussDigitTailDensity digits y)
        ∂gaussMeasure) =
      ∫⁻ y in Ico (0 : ℝ) 1,
        ENNReal.ofReal (finiteGaussDigitTailDensity digits y)
          ∂gaussMeasure := by
      rw [← setLIntegral_univ
        (μ := gaussMeasure)
        (fun y => ENNReal.ofReal
          (finiteGaussDigitTailDensity digits y)),
        Measure.restrict_congr_set hunivAE]
    _ = ∫⁻ y in Ico (0 : ℝ) 1,
        ∑ n ∈ digits, ENNReal.ofReal (gaussBranchRatio (n + 1) y)
          ∂gaussMeasure := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
      unfold finiteGaussDigitTailDensity
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro n hn
      exact (gaussBranchRatio_pos (by omega)
        (show y ∈ Icc (0 : ℝ) 1 from ⟨hy.1, hy.2.le⟩)).le
    _ = ∑ n ∈ digits, ∫⁻ y in Ico (0 : ℝ) 1,
        ENNReal.ofReal (gaussBranchRatio (n + 1) y)
          ∂gaussMeasure := by
      exact lintegral_finsetSum digits (fun n _ => measurable_ofReal_gaussBranchRatio (n + 1))
    _ = ∑ n ∈ digits,
        gaussMeasure (firstDigitCylinder (n + 1)) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact (gaussMeasure_firstDigitCylinder_eq_ratio_lintegral
        (q := n + 1) (by omega)).symm
    _ = ENNReal.ofReal (finiteGaussDigitProbability digits) := by
      unfold finiteGaussDigitProbability
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro n hn
        simp only [measureReal_def]
        exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      · intro n hn
        exact measureReal_nonneg

def finiteGaussDigitNormalizedDensity (digits : Finset ℕ) (y : ℝ) : ℝ :=
  finiteGaussDigitTailDensity digits y /
    finiteGaussDigitProbability digits

theorem measurable_finiteGaussDigitNormalizedDensity (digits : Finset ℕ) :
    Measurable (finiteGaussDigitNormalizedDensity digits) := by
  unfold finiteGaussDigitNormalizedDensity
  exact (measurable_finiteGaussDigitTailDensity digits).div_const _

theorem finiteGaussDigitNormalizedDensity_nonnegative
    (digits : Finset ℕ) (hprob : 0 < finiteGaussDigitProbability digits) :
    GaussUnitNonnegative (finiteGaussDigitNormalizedDensity digits) := by
  intro y hy
  unfold finiteGaussDigitNormalizedDensity
  exact div_nonneg (finiteGaussDigitTailDensity_nonneg digits hy) hprob.le

theorem finiteGaussDigitNormalizedDensity_upperBound_six
    (digits : Finset ℕ) (hprob : 0 < finiteGaussDigitProbability digits) :
    GaussUnitUpperBound 6 (finiteGaussDigitNormalizedDensity digits) := by
  intro y hy
  unfold finiteGaussDigitNormalizedDensity
  rw [div_le_iff₀ hprob]
  simpa only [mul_comm] using
    finiteGaussDigitTailDensity_le_six_mul_probability digits hy

theorem finiteGaussDigitNormalizedDensity_lipschitz
    (digits : Finset ℕ) (hprob : 0 < finiteGaussDigitProbability digits) :
    GaussUnitLipschitzBound 6
      (finiteGaussDigitNormalizedDensity digits) :=
  finiteGaussDigitTailDensity_div_probability_lipschitz digits hprob

theorem lintegral_finiteGaussDigitNormalizedDensity
    (digits : Finset ℕ) (hprob : 0 < finiteGaussDigitProbability digits) :
    (∫⁻ y, ENNReal.ofReal (finiteGaussDigitNormalizedDensity digits y)
        ∂gaussMeasure) = 1 := by
  unfold finiteGaussDigitNormalizedDensity
  simp_rw [ENNReal.ofReal_div_of_pos hprob, div_eq_mul_inv]
  rw [lintegral_mul_const]
  · rw [lintegral_finiteGaussDigitTailDensity]
    exact ENNReal.mul_inv_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr hprob) ENNReal.ofReal_ne_top
  · exact (measurable_finiteGaussDigitTailDensity digits).ennreal_ofReal

theorem abs_sub_one_le_of_gaussMean_one_of_unit_lipschitz
    {f : ℝ → ℝ} {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hlip : GaussUnitLipschitzBound epsilon f)
    (hmean : (∫⁻ z, ENNReal.ofReal (f z) ∂gaussMeasure) = 1)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |f y - 1| ≤ epsilon := by
  have hlower : ENNReal.ofReal (f y - epsilon) ≤ 1 := by
    calc
      ENNReal.ofReal (f y - epsilon) =
          ∫⁻ _z, ENNReal.ofReal (f y - epsilon) ∂gaussMeasure := by simp
      _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂gaussMeasure := by
        apply lintegral_mono_ae
        filter_upwards [gaussMeasure_unit_ae] with z hz
        apply ENNReal.ofReal_le_ofReal
        have hzcc : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2⟩
        have h := hlip hy hzcc
        rw [abs_le] at h
        have habs : |y - z| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [hy.1, hy.2, hzcc.1, hzcc.2]
        have hmul : epsilon * |y - z| ≤ epsilon := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left habs hepsilon
        linarith
      _ = 1 := hmean
  have hupper : 1 ≤ ENNReal.ofReal (f y + epsilon) := by
    calc
      1 = ∫⁻ z, ENNReal.ofReal (f z) ∂gaussMeasure := hmean.symm
      _ ≤ ∫⁻ _z, ENNReal.ofReal (f y + epsilon) ∂gaussMeasure := by
        apply lintegral_mono_ae
        filter_upwards [gaussMeasure_unit_ae] with z hz
        apply ENNReal.ofReal_le_ofReal
        have hzcc : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2⟩
        have h := hlip hy hzcc
        rw [abs_le] at h
        have habs : |y - z| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [hy.1, hy.2, hzcc.1, hzcc.2]
        have hmul : epsilon * |y - z| ≤ epsilon := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left habs hepsilon
        linarith
      _ = ENNReal.ofReal (f y + epsilon) := by simp
  rw [ENNReal.ofReal_le_one] at hlower
  rw [ENNReal.one_le_ofReal] at hupper
  rw [abs_le]
  constructor <;> linarith

theorem lintegral_finiteGaussDigitNormalizedDensity_iterate
    (digits : Finset ℕ) (hprob : 0 < finiteGaussDigitProbability digits)
    (m : ℕ) :
    (∫⁻ y, ENNReal.ofReal
        ((gaussTransfer^[m])
          (finiteGaussDigitNormalizedDensity digits) y) ∂gaussMeasure) = 1 := by
  let f : ℝ → ℝ := finiteGaussDigitNormalizedDensity digits
  have hf0 := finiteGaussDigitNormalizedDensity_nonnegative digits hprob
  have hf6 := finiteGaussDigitNormalizedDensity_upperBound_six digits hprob
  have hpoint : ∀ᵐ y ∂gaussMeasure,
      ENNReal.ofReal ((gaussTransfer^[m]) f y) =
        (gaussTransferENN^[m]) (fun x => ENNReal.ofReal (f x)) y := by
    filter_upwards [gaussMeasure_unit_ae] with y hy
    exact ofReal_gaussTransfer_iterate_eq_gaussTransferENN_iterate
      (A := 6) hf0 hf6 m ⟨hy.1.le, hy.2⟩
  calc
    (∫⁻ y, ENNReal.ofReal ((gaussTransfer^[m]) f y)
        ∂gaussMeasure) =
      ∫⁻ y, (gaussTransferENN^[m])
        (fun x => ENNReal.ofReal (f x)) y ∂gaussMeasure :=
      lintegral_congr_ae hpoint
    _ = ∫⁻ y, ENNReal.ofReal (f y) ∂gaussMeasure :=
      lintegral_gaussTransferENN_iterate
        (measurable_finiteGaussDigitNormalizedDensity digits).ennreal_ofReal m
    _ = 1 := lintegral_finiteGaussDigitNormalizedDensity digits hprob

theorem abs_finiteGaussDigitNormalizedDensity_iterate_sub_one_le
    (digits : Finset ℕ) (hprob : 0 < finiteGaussDigitProbability digits)
    (m : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |(gaussTransfer^[m]) (finiteGaussDigitNormalizedDensity digits) y - 1| ≤
      6 * (527 / 540 : ℝ) ^ m := by
  have hf0 := finiteGaussDigitNormalizedDensity_nonnegative digits hprob
  have hf6 := finiteGaussDigitNormalizedDensity_upperBound_six digits hprob
  have hlip := gaussTransfer_iterate_lipschitz
    (A := 6) (K := 6) (by norm_num) hf0 hf6
      (finiteGaussDigitNormalizedDensity_lipschitz digits hprob) m
  have hlip' : GaussUnitLipschitzBound
      (6 * (527 / 540 : ℝ) ^ m)
      ((gaussTransfer^[m]) (finiteGaussDigitNormalizedDensity digits)) := by
    convert hlip using 1
    ring
  exact abs_sub_one_le_of_gaussMean_one_of_unit_lipschitz
    (by positivity) hlip'
    (lintegral_finiteGaussDigitNormalizedDensity_iterate digits hprob m) hy

theorem pairwiseDisjoint_firstDigit_inter_gaussMap_preimage_on_finset
    (digits : Finset ℕ) (B : Set ℝ) :
    (↑digits : Set ℕ).PairwiseDisjoint
      (fun n => firstDigitCylinder (n + 1) ∩ gaussMap ⁻¹' B) := by
  intro m _hm n _hn hmn
  exact (pairwise_disjoint_firstDigitCylinder hmn).mono
    inter_subset_left inter_subset_left

theorem gaussMeasure_finiteGaussDigitEvent_inter_preimage
    (digits : Finset ℕ) {B : Set ℝ} (hBM : MeasurableSet B) :
    gaussMeasure (finiteGaussDigitEvent digits ∩ gaussMap ⁻¹' B) =
      ∫⁻ y in B,
        ENNReal.ofReal (finiteGaussDigitTailDensity digits y)
          ∂gaussMeasure := by
  let tail : Set ℝ := B ∩ Ico (0 : ℝ) 1
  have htailM : MeasurableSet tail := hBM.inter measurableSet_Ico
  have htail : tail ⊆ Icc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨hy.2.1, hy.2.2.le⟩
  have hBAE : B =ᵐ[gaussMeasure] tail := by
    filter_upwards [gaussMeasure_Ico_ae] with y hy
    exact ⟨fun h => ⟨h, hy⟩, And.left⟩
  have hset : finiteGaussDigitEvent digits ∩ gaussMap ⁻¹' B =
      ⋃ n ∈ digits,
        (firstDigitCylinder (n + 1) ∩ gaussMap ⁻¹' B) := by
    unfold finiteGaussDigitEvent
    rw [iUnion_inter]
    congr 1
    funext n
    rw [iUnion_inter]
  calc
    gaussMeasure (finiteGaussDigitEvent digits ∩ gaussMap ⁻¹' B) =
      ∑ n ∈ digits,
        gaussMeasure
          (firstDigitCylinder (n + 1) ∩ gaussMap ⁻¹' B) := by
      rw [hset]
      exact measure_biUnion_finset
        (pairwiseDisjoint_firstDigit_inter_gaussMap_preimage_on_finset
          digits B)
        (fun n _ => measurableSet_Ioc.inter
          (hBM.preimage measurable_gaussMap))
    _ = ∑ n ∈ digits, ∫⁻ y in tail,
        ENNReal.ofReal (gaussBranchRatio (n + 1) y)
          ∂gaussMeasure := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [inter_comm,
        gaussMap_preimage_inter_firstDigitCylinder B (n + 1) (by omega)]
      exact gaussMeasure_gaussInverseBranch_image_eq_ratio_lintegral
        (q := n + 1) (by omega) htailM htail
    _ = ∫⁻ y in tail,
        ∑ n ∈ digits,
          ENNReal.ofReal (gaussBranchRatio (n + 1) y)
            ∂gaussMeasure := by
      exact (lintegral_finsetSum digits (fun n _ => measurable_ofReal_gaussBranchRatio (n + 1))).symm
    _ = ∫⁻ y in tail,
        ENNReal.ofReal (finiteGaussDigitTailDensity digits y)
          ∂gaussMeasure := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem htailM] with y hy
      unfold finiteGaussDigitTailDensity
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro n hn
      exact (gaussBranchRatio_pos (by omega) (htail hy)).le
    _ = ∫⁻ y in B,
        ENNReal.ofReal (finiteGaussDigitTailDensity digits y)
          ∂gaussMeasure := by
      rw [Measure.restrict_congr_set hBAE]

theorem gaussMeasure_finiteGaussDigitEvent_inter_gaussOrbit_preimage
    (digits : Finset ℕ) {B : Set ℝ} (hBM : MeasurableSet B)
    {gap : ℕ} (hgap : 0 < gap) :
    gaussMeasure
        (finiteGaussDigitEvent digits ∩ (gaussOrbit gap) ⁻¹' B) =
      ∫⁻ y in B,
        (gaussTransferENN^[gap - 1])
          (fun x => ENNReal.ofReal
            (finiteGaussDigitTailDensity digits x)) y
          ∂gaussMeasure := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : gap ≠ 0)
  have htailM : MeasurableSet ((gaussOrbit m) ⁻¹' B) :=
    hBM.preimage (measurable_gaussOrbit m)
  have hset : gaussMap ⁻¹' ((gaussOrbit m) ⁻¹' B) =
      (gaussOrbit (m + 1)) ⁻¹' B := by
    ext x
    change (gaussOrbit m (gaussMap x) ∈ B) ↔
      (gaussOrbit (m + 1) x ∈ B)
    rw [gaussOrbit_succ_apply_right]
  rw [show m + 1 - 1 = m by omega]
  rw [setLIntegral_gaussTransferENN_iterate
    (measurable_finiteGaussDigitTailDensity digits).ennreal_ofReal m hBM]
  rw [← hset]
  exact gaussMeasure_finiteGaussDigitEvent_inter_preimage digits htailM

theorem gaussTransferENN_const_mul
    (c : ℝ≥0∞) (f : ℝ → ℝ≥0∞) (y : ℝ) :
    gaussTransferENN (fun x => c * f x) y =
      c * gaussTransferENN f y := by
  unfold gaussTransferENN
  calc
    (∑' n : ℕ, ENNReal.ofReal (gaussBranchRatio (n + 1) y) *
        (c * f (gaussInverseBranch (n + 1) y))) =
      ∑' n : ℕ, c *
        (ENNReal.ofReal (gaussBranchRatio (n + 1) y) *
          f (gaussInverseBranch (n + 1) y)) := by
      apply tsum_congr
      intro n
      ac_rfl
    _ = c * ∑' n : ℕ,
        (ENNReal.ofReal (gaussBranchRatio (n + 1) y) *
          f (gaussInverseBranch (n + 1) y)) := by
      rw [ENNReal.tsum_mul_left]

theorem gaussTransferENN_iterate_const_mul
    (c : ℝ≥0∞) (f : ℝ → ℝ≥0∞) (m : ℕ) (y : ℝ) :
    (gaussTransferENN^[m]) (fun x => c * f x) y =
      c * (gaussTransferENN^[m]) f y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfun : (gaussTransferENN^[m]) (fun x => c * f x) =
          fun x => c * (gaussTransferENN^[m]) f x := by
        funext x
        exact ih x
      rw [hfun, gaussTransferENN_const_mul]

def GaussENNUnitEq (f g : ℝ → ℝ≥0∞) : Prop :=
  ∀ ⦃x⦄, x ∈ Icc (0 : ℝ) 1 → f x = g x

theorem gaussTransferENN_unit_congr
    {f g : ℝ → ℝ≥0∞} (hfg : GaussENNUnitEq f g) :
    GaussENNUnitEq (gaussTransferENN f) (gaussTransferENN g) := by
  intro y hy
  unfold gaussTransferENN
  apply tsum_congr
  intro n
  congr 1
  exact hfg (gaussInverseBranch_mem_Icc (n + 1) (by omega) hy)

theorem gaussTransferENN_iterate_unit_congr
    {f g : ℝ → ℝ≥0∞} (hfg : GaussENNUnitEq f g) (m : ℕ) :
    GaussENNUnitEq ((gaussTransferENN^[m]) f)
      ((gaussTransferENN^[m]) g) := by
  induction m with
  | zero => exact hfg
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact gaussTransferENN_unit_congr ih

theorem ofReal_finiteTailDensity_eq_probability_mul_normalized_on_unit
    (digits : Finset ℕ) (hprob : 0 < finiteGaussDigitProbability digits) :
    GaussENNUnitEq
      (fun x => ENNReal.ofReal (finiteGaussDigitTailDensity digits x))
      (fun x => ENNReal.ofReal (finiteGaussDigitProbability digits) *
        ENNReal.ofReal (finiteGaussDigitNormalizedDensity digits x)) := by
  intro x hx
  change ENNReal.ofReal (finiteGaussDigitTailDensity digits x) =
    ENNReal.ofReal (finiteGaussDigitProbability digits) *
      ENNReal.ofReal (finiteGaussDigitNormalizedDensity digits x)
  rw [← ENNReal.ofReal_mul hprob.le]
  congr 1
  unfold finiteGaussDigitNormalizedDensity
  field_simp

theorem gaussMeasure_finiteGaussDigitEvent_inter_gaussOrbit_preimage_normalized
    (digits : Finset ℕ) (hprob : 0 < finiteGaussDigitProbability digits)
    {B : Set ℝ} (hBM : MeasurableSet B) {gap : ℕ} (hgap : 0 < gap) :
    gaussMeasure
        (finiteGaussDigitEvent digits ∩ (gaussOrbit gap) ⁻¹' B) =
      ENNReal.ofReal (finiteGaussDigitProbability digits) *
        ∫⁻ y in B, ENNReal.ofReal
          ((gaussTransfer^[gap - 1])
            (finiteGaussDigitNormalizedDensity digits) y)
          ∂gaussMeasure := by
  let p : ℝ := finiteGaussDigitProbability digits
  let g : ℝ → ℝ := finiteGaussDigitNormalizedDensity digits
  let c : ℝ≥0∞ := ENNReal.ofReal p
  let h : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (finiteGaussDigitTailDensity digits x)
  let gE : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (g x)
  let m : ℕ := gap - 1
  have hunit : GaussENNUnitEq h (fun x => c * gE x) := by
    simpa only [h, c, gE, g, p] using
      ofReal_finiteTailDensity_eq_probability_mul_normalized_on_unit
        digits hprob
  have hitUnit := gaussTransferENN_iterate_unit_congr hunit m
  have hrealUnit : ∀ ⦃y⦄, y ∈ Icc (0 : ℝ) 1 →
      (gaussTransferENN^[m]) gE y =
        ENNReal.ofReal ((gaussTransfer^[m]) g y) := by
    intro y hy
    exact (ofReal_gaussTransfer_iterate_eq_gaussTransferENN_iterate
      (A := 6)
      (finiteGaussDigitNormalizedDensity_nonnegative digits hprob)
      (finiteGaussDigitNormalizedDensity_upperBound_six digits hprob)
      m hy).symm
  rw [gaussMeasure_finiteGaussDigitEvent_inter_gaussOrbit_preimage
    digits hBM hgap]
  change (∫⁻ y in B, (gaussTransferENN^[m]) h y ∂gaussMeasure) = _
  calc
    (∫⁻ y in B, (gaussTransferENN^[m]) h y ∂gaussMeasure) =
      ∫⁻ y in B, c * (gaussTransferENN^[m]) gE y ∂gaussMeasure := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae gaussMeasure_unit_ae] with y hy
      calc
        (gaussTransferENN^[m]) h y =
            (gaussTransferENN^[m]) (fun x => c * gE x) y :=
          hitUnit ⟨hy.1.le, hy.2⟩
        _ = c * (gaussTransferENN^[m]) gE y :=
          gaussTransferENN_iterate_const_mul c gE m y
    _ = c * ∫⁻ y in B, (gaussTransferENN^[m]) gE y
          ∂gaussMeasure := by
      rw [lintegral_const_mul]
      exact measurable_gaussTransferENN_iterate
        (measurable_finiteGaussDigitNormalizedDensity digits).ennreal_ofReal m
    _ = c * ∫⁻ y in B,
        ENNReal.ofReal ((gaussTransfer^[m]) g y) ∂gaussMeasure := by
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae gaussMeasure_unit_ae] with y hy
      exact hrealUnit ⟨hy.1.le, hy.2⟩

theorem gaussMeasureReal_finiteGaussDigitEvent_inter_gaussOrbit_preimage_eq
    (digits : Finset ℕ) (hprob : 0 < finiteGaussDigitProbability digits)
    {B : Set ℝ} (hBM : MeasurableSet B) {gap : ℕ} (hgap : 0 < gap) :
    gaussMeasure.real
        (finiteGaussDigitEvent digits ∩ (gaussOrbit gap) ⁻¹' B) =
      finiteGaussDigitProbability digits *
        (∫⁻ y in B, ENNReal.ofReal
          ((gaussTransfer^[gap - 1])
            (finiteGaussDigitNormalizedDensity digits) y)
          ∂gaussMeasure).toReal := by
  have h := congrArg ENNReal.toReal
    (gaussMeasure_finiteGaussDigitEvent_inter_gaussOrbit_preimage_normalized
      digits hprob hBM hgap)
  simpa only [measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hprob.le] using h

theorem abs_setLIntegral_toReal_sub_measureReal_le
    {f : ℝ → ℝ} {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hf0 : GaussUnitNonnegative f)
    (hclose : ∀ ⦃y⦄, y ∈ Icc (0 : ℝ) 1 → |f y - 1| ≤ epsilon)
    {B : Set ℝ} :
    |(∫⁻ y in B, ENNReal.ofReal (f y) ∂gaussMeasure).toReal -
        gaussMeasure.real B| ≤
      epsilon * gaussMeasure.real B := by
  let I : ℝ≥0∞ := ∫⁻ y in B, ENNReal.ofReal (f y) ∂gaussMeasure
  let M : ℝ≥0∞ := gaussMeasure B
  have hupperENN : I ≤ ENNReal.ofReal (1 + epsilon) * M := by
    calc
      I ≤ ∫⁻ _y in B, ENNReal.ofReal (1 + epsilon)
            ∂gaussMeasure := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae gaussMeasure_unit_ae] with y hy
        apply ENNReal.ofReal_le_ofReal
        have hc := hclose ⟨hy.1.le, hy.2⟩
        rw [abs_le] at hc
        linarith
      _ = ENNReal.ofReal (1 + epsilon) * M := by simp [M]
  have hrightTop : ENNReal.ofReal (1 + epsilon) * M ≠ ⊤ := by
    finiteness
  have hITop : I ≠ ⊤ := ne_top_of_le_ne_top hrightTop hupperENN
  have hupperReal := ENNReal.toReal_mono hrightTop hupperENN
  have hupper : I.toReal ≤ (1 + epsilon) * M.toReal := by
    simpa only [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + epsilon)] using hupperReal
  have hlowerENN : M ≤ I + ENNReal.ofReal epsilon * M := by
    calc
      M = ∫⁻ _y in B, (1 : ℝ≥0∞) ∂gaussMeasure := by simp [M]
      _ ≤ ∫⁻ y in B,
          (ENNReal.ofReal (f y) + ENNReal.ofReal epsilon)
            ∂gaussMeasure := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae gaussMeasure_unit_ae] with y hy
        have hycc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
        have hc := hclose hycc
        rw [abs_le] at hc
        calc
          (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
          _ ≤ ENNReal.ofReal (f y + epsilon) :=
            ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal (f y) + ENNReal.ofReal epsilon := by
            rw [ENNReal.ofReal_add (hf0 hycc) hepsilon]
      _ = I + ENNReal.ofReal epsilon * M := by
        rw [lintegral_add_right]
        · simp only [I, M]
          rw [setLIntegral_const]
        · exact measurable_const
  have hepsMTop : ENNReal.ofReal epsilon * M ≠ ⊤ := by finiteness
  have hsumTop : I + ENNReal.ofReal epsilon * M ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hITop, hepsMTop⟩
  have hlowerReal := ENNReal.toReal_mono hsumTop hlowerENN
  have hlower : M.toReal ≤ I.toReal + epsilon * M.toReal := by
    rw [ENNReal.toReal_add hITop hepsMTop,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hepsilon] at hlowerReal
    exact hlowerReal
  change |I.toReal - M.toReal| ≤ epsilon * M.toReal
  rw [abs_le]
  constructor <;> linarith

theorem gaussMeasureReal_finiteGaussDigitEvent_inter_gaussOrbit_preimage_error_le
    (digits : Finset ℕ) (hprob : 0 < finiteGaussDigitProbability digits)
    {B : Set ℝ} (hBM : MeasurableSet B) {gap : ℕ} (hgap : 0 < gap) :
    |gaussMeasure.real
        (finiteGaussDigitEvent digits ∩ (gaussOrbit gap) ⁻¹' B) -
      gaussMeasure.real (finiteGaussDigitEvent digits) *
        gaussMeasure.real B| ≤
      (6 * (527 / 540 : ℝ) ^ (gap - 1)) *
        gaussMeasure.real (finiteGaussDigitEvent digits) *
          gaussMeasure.real B := by
  let m : ℕ := gap - 1
  let g : ℝ → ℝ := finiteGaussDigitNormalizedDensity digits
  let I : ℝ := (∫⁻ y in B, ENNReal.ofReal
    ((gaussTransfer^[m]) g y) ∂gaussMeasure).toReal
  let p : ℝ := finiteGaussDigitProbability digits
  have hrepr :=
    gaussMeasureReal_finiteGaussDigitEvent_inter_gaussOrbit_preimage_eq
      digits hprob hBM hgap
  have hdev : |I - gaussMeasure.real B| ≤
      (6 * (527 / 540 : ℝ) ^ m) * gaussMeasure.real B := by
    apply abs_setLIntegral_toReal_sub_measureReal_le (by positivity)
      (gaussTransfer_iterate_unit_bounds (A := 6)
        (finiteGaussDigitNormalizedDensity_nonnegative digits hprob)
        (finiteGaussDigitNormalizedDensity_upperBound_six digits hprob) m).1
    intro y hy
    exact abs_finiteGaussDigitNormalizedDensity_iterate_sub_one_le
      digits hprob m hy
  rw [hrepr, gaussMeasure_real_finiteGaussDigitEvent]
  change |p * I - p * gaussMeasure.real B| ≤
    (6 * (527 / 540 : ℝ) ^ m) * p * gaussMeasure.real B
  rw [← mul_sub, abs_mul, abs_of_pos hprob]
  calc
    p * |I - gaussMeasure.real B| ≤
        p * ((6 * (527 / 540 : ℝ) ^ m) *
          gaussMeasure.real B) :=
      mul_le_mul_of_nonneg_left hdev hprob.le
    _ = (6 * (527 / 540 : ℝ) ^ m) * p *
        gaussMeasure.real B := by ring

theorem gaussMeasureReal_finiteGaussDigitEvent_inter_gaussOrbit_preimage_error_le'
    (digits : Finset ℕ) {B : Set ℝ} (hBM : MeasurableSet B)
    {gap : ℕ} (hgap : 0 < gap) :
    |gaussMeasure.real
        (finiteGaussDigitEvent digits ∩ (gaussOrbit gap) ⁻¹' B) -
      gaussMeasure.real (finiteGaussDigitEvent digits) *
        gaussMeasure.real B| ≤
      (6 * (527 / 540 : ℝ) ^ (gap - 1)) *
        gaussMeasure.real (finiteGaussDigitEvent digits) *
          gaussMeasure.real B := by
  by_cases hp : finiteGaussDigitProbability digits = 0
  · have hevent : gaussMeasure.real (finiteGaussDigitEvent digits) = 0 := by
      rw [gaussMeasure_real_finiteGaussDigitEvent, hp]
    have hinterLe : gaussMeasure.real
        (finiteGaussDigitEvent digits ∩ (gaussOrbit gap) ⁻¹' B) ≤
        gaussMeasure.real (finiteGaussDigitEvent digits) :=
      measureReal_mono inter_subset_left
    have hinter : gaussMeasure.real
        (finiteGaussDigitEvent digits ∩ (gaussOrbit gap) ⁻¹' B) = 0 :=
      le_antisymm (by simpa only [hevent] using hinterLe) measureReal_nonneg
    rw [hinter, hevent]
    simp
  · exact
      gaussMeasureReal_finiteGaussDigitEvent_inter_gaussOrbit_preimage_error_le
        digits (lt_of_le_of_ne (finiteGaussDigitProbability_nonneg digits)
          (Ne.symm hp)) hBM hgap

def truncatedGaussDigitIndices (digits : Set ℕ) (R : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.range R).filter fun n => n + 1 ∈ digits

def truncatedGaussOneDigitEvent (digits : Set ℕ) (R : ℕ) : Set ℝ :=
  finiteGaussDigitEvent (truncatedGaussDigitIndices digits R)

theorem truncatedGaussOneDigitEvent_eq_biUnion
    (digits : Set ℕ) (R : ℕ) :
    truncatedGaussOneDigitEvent digits R =
      ⋃ n ∈ Finset.range R, selectedGaussDigitCylinder digits n := by
  ext x
  simp only [truncatedGaussOneDigitEvent, finiteGaussDigitEvent,
    truncatedGaussDigitIndices, Finset.mem_filter, Finset.mem_range,
    mem_iUnion]
  constructor
  · rintro ⟨n, ⟨hnR, hnd⟩, hxcyl⟩
    refine ⟨n, hnR, ?_⟩
    simp only [selectedGaussDigitCylinder, if_pos hnd]
    exact hxcyl
  · rintro ⟨n, hnR, hxsel⟩
    by_cases hnd : n + 1 ∈ digits
    · refine ⟨n, ⟨hnR, hnd⟩, ?_⟩
      simpa only [selectedGaussDigitCylinder, if_pos hnd] using hxsel
    · simp only [selectedGaussDigitCylinder, if_neg hnd,
        mem_empty_iff_false] at hxsel

theorem monotone_truncatedGaussOneDigitEvent (digits : Set ℕ) :
    Monotone (truncatedGaussOneDigitEvent digits) := by
  intro R S hRS x hx
  rw [truncatedGaussOneDigitEvent_eq_biUnion] at hx ⊢
  obtain ⟨n, hnR, hxn⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr
    ((Finset.mem_range.mp hnR).trans_le hRS), hxn⟩

theorem iUnion_truncatedGaussOneDigitEvent (digits : Set ℕ) :
    (⋃ R : ℕ, truncatedGaussOneDigitEvent digits R) =
      Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits := by
  rw [← iUnion_selectedGaussDigitCylinder digits]
  ext x
  constructor
  · rintro hx
    obtain ⟨R, hxR⟩ := mem_iUnion.mp hx
    rw [truncatedGaussOneDigitEvent_eq_biUnion] at hxR
    obtain ⟨n, hnR, hxn⟩ := mem_iUnion₂.mp hxR
    exact mem_iUnion.mpr ⟨n, hxn⟩
  · rintro hx
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    refine ⟨n + 1, ?_⟩
    rw [truncatedGaussOneDigitEvent_eq_biUnion]
    exact mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (by omega), hxn⟩

theorem gaussMeasureReal_oneDigitSet_inter_gaussOrbit_preimage_error_le
    (digits : Set ℕ) {B : Set ℝ} (hBM : MeasurableSet B)
    {gap : ℕ} (hgap : 0 < gap) :
    |gaussMeasure.real
        ((Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits) ∩
          (gaussOrbit gap) ⁻¹' B) -
      gaussMeasure.real
          (Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits) *
        gaussMeasure.real B| ≤
      (6 * (527 / 540 : ℝ) ^ (gap - 1)) *
        gaussMeasure.real
          (Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits) *
          gaussMeasure.real B := by
  let A : Set ℝ := Ioc (0 : ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' digits
  let F : Set ℝ := (gaussOrbit gap) ⁻¹' B
  let AR : ℕ → Set ℝ := truncatedGaussOneDigitEvent digits
  let eps : ℝ := 6 * (527 / 540 : ℝ) ^ (gap - 1)
  have hmonoA : Monotone AR := monotone_truncatedGaussOneDigitEvent digits
  have hunionA : (⋃ R : ℕ, AR R) = A := by
    exact iUnion_truncatedGaussOneDigitEvent digits
  have hmonoI : Monotone fun R => AR R ∩ F := by
    intro R S hRS
    exact inter_subset_inter_left F (hmonoA hRS)
  have hunionI : (⋃ R : ℕ, AR R ∩ F) = A ∩ F := by
    ext x
    constructor
    · rintro hx
      obtain ⟨R, hxR⟩ := mem_iUnion.mp hx
      exact ⟨by
        rw [← hunionA]
        exact mem_iUnion.mpr ⟨R, hxR.1⟩, hxR.2⟩
    · rintro ⟨hxA, hxF⟩
      rw [← hunionA] at hxA
      obtain ⟨R, hxR⟩ := mem_iUnion.mp hxA
      exact mem_iUnion.mpr ⟨R, hxR, hxF⟩
  have hAENN := tendsto_measure_iUnion_atTop
    (μ := gaussMeasure) hmonoA
  rw [hunionA] at hAENN
  have hIENN := tendsto_measure_iUnion_atTop
    (μ := gaussMeasure) hmonoI
  rw [hunionI] at hIENN
  have hAreal : Tendsto (fun R => gaussMeasure.real (AR R)) atTop
      (𝓝 (gaussMeasure.real A)) := by
    exact (ENNReal.continuousAt_toReal (by finiteness)).tendsto.comp hAENN
  have hIreal : Tendsto (fun R => gaussMeasure.real (AR R ∩ F)) atTop
      (𝓝 (gaussMeasure.real (A ∩ F))) := by
    exact (ENNReal.continuousAt_toReal (by finiteness)).tendsto.comp hIENN
  have hleft : Tendsto
      (fun R => |gaussMeasure.real (AR R ∩ F) -
        gaussMeasure.real (AR R) * gaussMeasure.real B|) atTop
      (𝓝 |gaussMeasure.real (A ∩ F) -
        gaussMeasure.real A * gaussMeasure.real B|) :=
    (hIreal.sub (hAreal.mul tendsto_const_nhds)).abs
  have hright : Tendsto
      (fun R => eps * gaussMeasure.real (AR R) * gaussMeasure.real B) atTop
      (𝓝 (eps * gaussMeasure.real A * gaussMeasure.real B)) :=
    ((tendsto_const_nhds.mul hAreal).mul tendsto_const_nhds)
  have hfinite : ∀ R : ℕ,
      |gaussMeasure.real (AR R ∩ F) -
        gaussMeasure.real (AR R) * gaussMeasure.real B| ≤
      eps * gaussMeasure.real (AR R) * gaussMeasure.real B := by
    intro R
    exact gaussMeasureReal_finiteGaussDigitEvent_inter_gaussOrbit_preimage_error_le'
      (truncatedGaussDigitIndices digits R) hBM hgap
  exact le_of_tendsto_of_tendsto hleft hright (Filter.Eventually.of_forall hfinite)

theorem gaussMeasureReal_isGaussOneDigitEvent_inter_gaussOrbit_preimage_error_le
    {A B : Set ℝ} (hA : IsGaussOneDigitEvent A) (hBM : MeasurableSet B)
    {gap : ℕ} (hgap : 0 < gap) :
    |gaussMeasure.real (A ∩ (gaussOrbit gap) ⁻¹' B) -
      gaussMeasure.real A * gaussMeasure.real B| ≤
      (6 * (527 / 540 : ℝ) ^ (gap - 1)) *
        gaussMeasure.real A * gaussMeasure.real B := by
  obtain ⟨digits, rfl⟩ := hA
  exact gaussMeasureReal_oneDigitSet_inter_gaussOrbit_preimage_error_le
    digits hBM hgap

def gaussDigitExponentialRate (gap : ℕ) : ℝ :=
  6 * (527 / 540 : ℝ) ^ (gap - 1)

theorem gaussDigitExponentialRate_nonnegative (gap : ℕ) :
    0 ≤ gaussDigitExponentialRate gap := by
  unfold gaussDigitExponentialRate
  positivity

theorem gaussDigitExponentialRate_le_of_le
    {gap d : ℕ} (hgap : 0 < gap) (hgd : gap ≤ d) :
    gaussDigitExponentialRate d ≤ gaussDigitExponentialRate gap := by
  unfold gaussDigitExponentialRate
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by omega : gap - 1 ≤ d - 1)

theorem gaussMeasureReal_gaussOrbit_oneDigit_inter_later_exponential_error_le
    {A B : Set ℝ} (hA : IsGaussOneDigitEvent A)
    (hAM : MeasurableSet A) (hBM : MeasurableSet B)
    {m n : ℕ} (hmn : m < n) :
    |gaussMeasure.real
        ((gaussOrbit m) ⁻¹' A ∩ (gaussOrbit n) ⁻¹' B) -
      gaussMeasure.real ((gaussOrbit m) ⁻¹' A) *
        gaussMeasure.real ((gaussOrbit n) ⁻¹' B)| ≤
      gaussDigitExponentialRate (n - m) *
        gaussMeasure.real ((gaussOrbit m) ⁻¹' A) *
          gaussMeasure.real ((gaussOrbit n) ⁻¹' B) := by
  rw [gaussOrbit_preimage_inter_later_preimage m n hmn.le A B]
  have htailM : MeasurableSet ((gaussOrbit (n - m)) ⁻¹' B) :=
    hBM.preimage (measurable_gaussOrbit (n - m))
  have hinterM : MeasurableSet (A ∩ (gaussOrbit (n - m)) ⁻¹' B) :=
    hAM.inter htailM
  rw [gaussMeasure_real_gaussOrbit_preimage m hinterM,
    gaussMeasure_real_gaussOrbit_preimage m hAM,
    gaussMeasure_real_gaussOrbit_preimage n hBM]
  exact gaussMeasureReal_isGaussOneDigitEvent_inter_gaussOrbit_preimage_error_le
    hA hBM (Nat.sub_pos_of_lt hmn)

theorem gaussMeasureReal_gaussOrbit_oneDigit_inter_later_error_le_of_gap
    {A B : Set ℝ} (hA : IsGaussOneDigitEvent A)
    (hAM : MeasurableSet A) (hBM : MeasurableSet B)
    {m n gap : ℕ} (hgap : 0 < gap) (hmn : m + gap ≤ n) :
    |gaussMeasure.real
        ((gaussOrbit m) ⁻¹' A ∩ (gaussOrbit n) ⁻¹' B) -
      gaussMeasure.real ((gaussOrbit m) ⁻¹' A) *
        gaussMeasure.real ((gaussOrbit n) ⁻¹' B)| ≤
      gaussDigitExponentialRate gap *
        gaussMeasure.real ((gaussOrbit m) ⁻¹' A) *
          gaussMeasure.real ((gaussOrbit n) ⁻¹' B) := by
  have hlt : m < n := by omega
  have hbase :=
    gaussMeasureReal_gaussOrbit_oneDigit_inter_later_exponential_error_le
      hA hAM hBM hlt
  have hrate : gaussDigitExponentialRate (n - m) ≤
      gaussDigitExponentialRate gap :=
    gaussDigitExponentialRate_le_of_le hgap (by omega)
  have hprod : 0 ≤
      gaussMeasure.real ((gaussOrbit m) ⁻¹' A) *
        gaussMeasure.real ((gaussOrbit n) ⁻¹' B) :=
    mul_nonneg measureReal_nonneg measureReal_nonneg
  exact hbase.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hrate hprod)

theorem exists_sequentialGaussDigitExponential
    {r : ℕ} (times : Fin r → ℕ) (events : Fin r → Set ℝ) (gap : ℕ)
    (hEvents : ∀ i, MeasurableSet (events i))
    (hOneDigit : ∀ i, IsGaussOneDigitEvent (events i))
    (hgap0 : 0 < gap)
    (hgap : ∀ i j, i < j → times i + gap ≤ times j) :
    ∃ errors : List ℝ,
      SequentialEventRelativeMixing gaussMeasure errors
        (List.ofFn fun i => (gaussOrbit (times i)) ⁻¹' events i) ∧
      ∀ epsilon ∈ errors, epsilon = gaussDigitExponentialRate gap := by
  induction r with
  | zero =>
      refine ⟨[], ?_, by simp⟩
      simpa using (SequentialEventRelativeMixing.nil (mu := gaussMeasure))
  | succ r ih =>
      cases r with
      | zero =>
          refine ⟨[], ?_, by simp⟩
          simpa only [List.ofFn_succ, List.ofFn_zero] using
            (SequentialEventRelativeMixing.singleton (mu := gaussMeasure)
              ((gaussOrbit (times 0)) ⁻¹' events 0))
      | succ k =>
          let tailTimes : Fin (k + 1) → ℕ := fun i => times i.succ
          let tailEvents : Fin (k + 1) → Set ℝ := fun i => events i.succ
          have hTailEvents : ∀ i, MeasurableSet (tailEvents i) := by
            intro i
            exact hEvents i.succ
          have hTailOne : ∀ i, IsGaussOneDigitEvent (tailEvents i) := by
            intro i
            exact hOneDigit i.succ
          have hTailGap : ∀ i j, i < j →
              tailTimes i + gap ≤ tailTimes j := by
            intro i j hij
            exact hgap i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
          obtain ⟨errors, htail, herrors⟩ :=
            ih tailTimes tailEvents hTailEvents hTailOne hTailGap
          let base : ℕ := tailTimes 0
          let H : Set ℝ := shiftedGaussTailEvent base tailTimes tailEvents
          have hTailTime : ∀ i j, i < j → tailTimes i < tailTimes j := by
            intro i j hij
            have h := hTailGap i j hij
            omega
          have hbase : ∀ i, base ≤ tailTimes i := by
            intro i
            by_cases hi : i = 0
            · subst i
              exact le_rfl
            · exact (hTailTime 0 i (Fin.pos_iff_ne_zero.mpr hi)).le
          have hHM : MeasurableSet H :=
            measurableSet_shiftedGaussTailEvent hTailEvents
          have hshift :
              (gaussOrbit base) ⁻¹' H =
                orderedEventIntersection (List.ofFn fun i =>
                  (gaussOrbit (tailTimes i)) ⁻¹' tailEvents i) :=
            shiftedGaussTailEvent_preimage hbase
          have ht0base : times 0 + gap ≤ base := by
            exact hgap 0 (Fin.succ 0) (Fin.succ_pos 0)
          have hhead :=
            gaussMeasureReal_gaussOrbit_oneDigit_inter_later_error_le_of_gap
              (hOneDigit 0) (hEvents 0) hHM hgap0 ht0base
          rw [hshift] at hhead
          have htail' :
              SequentialEventRelativeMixing gaussMeasure errors
                (List.ofFn fun i : Fin (k + 1) =>
                  (gaussOrbit (times i.succ)) ⁻¹' events i.succ) := by
            simpa [tailTimes, tailEvents] using htail
          have hhead' :
              |gaussMeasure.real
                  ((gaussOrbit (times 0)) ⁻¹' events 0 ∩
                    orderedEventIntersection
                      (List.ofFn fun i : Fin (k + 1) =>
                        (gaussOrbit (times i.succ)) ⁻¹' events i.succ)) -
                gaussMeasure.real ((gaussOrbit (times 0)) ⁻¹' events 0) *
                  gaussMeasure.real
                    (orderedEventIntersection
                      (List.ofFn fun i : Fin (k + 1) =>
                        (gaussOrbit (times i.succ)) ⁻¹' events i.succ))| ≤
                gaussDigitExponentialRate gap *
                  gaussMeasure.real
                    ((gaussOrbit (times 0)) ⁻¹' events 0) *
                  gaussMeasure.real
                    (orderedEventIntersection
                      (List.ofFn fun i : Fin (k + 1) =>
                        (gaussOrbit (times i.succ)) ⁻¹' events i.succ)) := by
            simpa [base, tailTimes, tailEvents] using hhead
          have htailCons := htail'
          rw [List.ofFn_succ] at htailCons
          have hheadCons := hhead'
          rw [List.ofFn_succ] at hheadCons
          refine ⟨gaussDigitExponentialRate gap :: errors, ?_, ?_⟩
          · have hcons :=
              SequentialEventRelativeMixing.cons hheadCons htailCons
            simpa only [List.ofFn_succ] using hcons
          · intro epsilon hepsilon
            simp only [List.mem_cons] at hepsilon
            rcases hepsilon with rfl | hepsilon
            · rfl
            · exact herrors epsilon hepsilon

theorem gaussDigitPsiMixing_exponential :
    GaussDigitPsiMixing gaussDigitExponentialRate := by
  intro r times events gap hEvents hOneDigit hgap0 hgap
  obtain ⟨errors, hmix, herrors⟩ :=
    exists_sequentialGaussDigitExponential times events gap
      hEvents hOneDigit hgap0 hgap
  refine ⟨errors, hmix, ?_⟩
  intro epsilon hepsilon
  rw [herrors epsilon hepsilon]
  exact ⟨gaussDigitExponentialRate_nonnegative gap, le_rfl⟩

end

end Erdos1002

end

-- Erdos1002.GaussTransferCorrelation
section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos1002

noncomputable section

theorem map_gaussOrbit_withDensity_eq_gaussTransferENN_iterate
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (m : ℕ) :
    Measure.map (gaussOrbit m) (gaussMeasure.withDensity f) =
      gaussMeasure.withDensity ((gaussTransferENN^[m]) f) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_gaussOrbit m) hs,
    withDensity_apply f (hs.preimage (measurable_gaussOrbit m)),
    withDensity_apply ((gaussTransferENN^[m]) f) hs]
  exact (setLIntegral_gaussTransferENN_iterate hf m hs).symm

theorem integral_mul_comp_gaussOrbit_eq_gaussTransfer_iterate
    {A : ℝ} {f g : ℝ → ℝ}
    (hfM : Measurable f) (hgM : Measurable g)
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    (m : ℕ) :
    (∫ x, f x * g (gaussOrbit m x) ∂gaussMeasure) =
      ∫ y, ((gaussTransfer^[m]) f y) * g y ∂gaussMeasure := by
  let fE : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  let ν : Measure ℝ := gaussMeasure.withDensity fE
  let hE : ℝ → ℝ≥0∞ := (gaussTransferENN^[m]) fE
  have hfEM : Measurable fE := hfM.ennreal_ofReal
  have hhEM : Measurable hE :=
    measurable_gaussTransferENN_iterate hfEM m
  have hfEtop : ∀ᵐ x ∂gaussMeasure, fE x < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hhEtop : ∀ᵐ y ∂gaussMeasure, hE y < ∞ := by
    filter_upwards [gaussMeasure_unit_ae] with y hy
    have hycc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    dsimp only [hE, fE]
    rw [← ofReal_gaussTransfer_iterate_eq_gaussTransferENN_iterate
      hf0 hfA m hycc]
    exact ENNReal.ofReal_lt_top
  calc
    (∫ x, f x * g (gaussOrbit m x) ∂gaussMeasure) =
        ∫ x, g (gaussOrbit m x) ∂ν := by
      unfold ν
      rw [integral_withDensity_eq_integral_toReal_smul
        hfEM hfEtop]
      apply integral_congr_ae
      filter_upwards [gaussMeasure_unit_ae] with x hx
      have hxcc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      dsimp only [fE]
      rw [ENNReal.toReal_ofReal (hf0 hxcc)]
      simp only [smul_eq_mul]
    _ = ∫ y, g y ∂Measure.map (gaussOrbit m) ν := by
      exact (integral_map (measurable_gaussOrbit m).aemeasurable
        hgM.aestronglyMeasurable).symm
    _ = ∫ y, g y ∂gaussMeasure.withDensity hE := by
      rw [show Measure.map (gaussOrbit m) ν =
          gaussMeasure.withDensity hE by
        unfold ν hE fE
        exact map_gaussOrbit_withDensity_eq_gaussTransferENN_iterate
          hfM.ennreal_ofReal m]
    _ = ∫ y, (hE y).toReal * g y ∂gaussMeasure := by
      rw [integral_withDensity_eq_integral_toReal_smul hhEM hhEtop]
      simp only [smul_eq_mul]
    _ = ∫ y, ((gaussTransfer^[m]) f y) * g y ∂gaussMeasure := by
      apply integral_congr_ae
      filter_upwards [gaussMeasure_unit_ae] with y hy
      have hycc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
      dsimp only [hE, fE]
      rw [← ofReal_gaussTransfer_iterate_eq_gaussTransferENN_iterate
        hf0 hfA m hycc,
        ENNReal.toReal_ofReal
          ((gaussTransfer_iterate_unit_bounds hf0 hfA m).1 hycc)]

theorem integrable_gaussTransfer_iterate_of_unit_bounds
    {A : ℝ} {f : ℝ → ℝ} (hfM : Measurable f)
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    (m : ℕ) :
    Integrable ((gaussTransfer^[m]) f) gaussMeasure := by
  let fE : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  let hE : ℝ → ℝ≥0∞ := (gaussTransferENN^[m]) fE
  have hfEM : Measurable fE := hfM.ennreal_ofReal
  have hhEM : Measurable hE :=
    measurable_gaussTransferENN_iterate hfEM m
  have hbounds := gaussTransfer_iterate_unit_bounds hf0 hfA m
  have hae : (fun y => (hE y).toReal) =ᵐ[gaussMeasure]
      ((gaussTransfer^[m]) f) := by
    filter_upwards [gaussMeasure_unit_ae] with y hy
    have hycc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    dsimp only [hE, fE]
    rw [← ofReal_gaussTransfer_iterate_eq_gaussTransferENN_iterate
      hf0 hfA m hycc,
      ENNReal.toReal_ofReal (hbounds.1 hycc)]
  have hEint : Integrable (fun y => (hE y).toReal) gaussMeasure := by
    apply Integrable.of_bound hhEM.ennreal_toReal.aestronglyMeasurable |A|
    filter_upwards [gaussMeasure_unit_ae] with y hy
    have hycc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    dsimp only [hE, fE]
    rw [← ofReal_gaussTransfer_iterate_eq_gaussTransferENN_iterate
      hf0 hfA m hycc,
      ENNReal.toReal_ofReal (hbounds.1 hycc),
      Real.norm_eq_abs, abs_of_nonneg (hbounds.1 hycc)]
    exact (hbounds.2 hycc).trans (le_abs_self A)
  exact hEint.congr hae

theorem abs_sub_integral_gaussMeasure_le_of_unit_lipschitz
    {epsilon : ℝ} {h : ℝ → ℝ} (hepsilon : 0 ≤ epsilon)
    (hint : Integrable h gaussMeasure)
    (hlip : GaussUnitLipschitzBound epsilon h)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |h y - ∫ z, h z ∂gaussMeasure| ≤ epsilon := by
  have hpoint : ∀ᵐ z ∂gaussMeasure,
      h y - epsilon ≤ h z ∧ h z ≤ h y + epsilon := by
    filter_upwards [gaussMeasure_unit_ae] with z hz
    have hzcc : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2⟩
    have hdist : |y - z| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2, hzcc.1, hzcc.2]
    have hosc := hlip hy hzcc
    have hmul : epsilon * |y - z| ≤ epsilon := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hdist hepsilon
    rw [abs_le] at hosc
    constructor <;> linarith
  have hlower : h y - epsilon ≤ ∫ z, h z ∂gaussMeasure := by
    calc
      h y - epsilon = ∫ _z, h y - epsilon ∂gaussMeasure := by simp
      _ ≤ ∫ z, h z ∂gaussMeasure := by
        exact integral_mono_ae (integrable_const _) hint (hpoint.mono fun _ hz => hz.1)
  have hupper : (∫ z, h z ∂gaussMeasure) ≤ h y + epsilon := by
    calc
      (∫ z, h z ∂gaussMeasure) ≤ ∫ _z, h y + epsilon ∂gaussMeasure := by
        exact integral_mono_ae hint (integrable_const _) (hpoint.mono fun _ hz => hz.2)
      _ = h y + epsilon := by simp
  rw [abs_le]
  constructor <;> linarith

theorem abs_gaussTransfer_iterate_sub_integral_le
    {A K : ℝ} {f : ℝ → ℝ} (hK : 0 ≤ K)
    (hfM : Measurable f)
    (hf0 : GaussUnitNonnegative f) (hfA : GaussUnitUpperBound A f)
    (hfLip : GaussUnitLipschitzBound K f)
    (m : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |(gaussTransfer^[m]) f y - ∫ x, f x ∂gaussMeasure| ≤
      (527 / 540 : ℝ) ^ m * K := by
  have hInt := integrable_gaussTransfer_iterate_of_unit_bounds
    hfM hf0 hfA m
  have hLip := gaussTransfer_iterate_lipschitz hK hf0 hfA hfLip m
  have hmean :
      (∫ y, (gaussTransfer^[m]) f y ∂gaussMeasure) =
        ∫ x, f x ∂gaussMeasure := by
    have hcorr := integral_mul_comp_gaussOrbit_eq_gaussTransfer_iterate
      hfM measurable_const hf0 hfA m (g := fun _ => (1 : ℝ))
    simpa only [mul_one] using hcorr.symm
  rw [← hmean]
  exact abs_sub_integral_gaussMeasure_le_of_unit_lipschitz
    (mul_nonneg (by positivity) hK) hInt hLip hy

theorem integral_comp_gaussOrbit (h : ℝ → ℝ) (hh : Measurable h)
    (i : ℕ) :
    (∫ x, h (gaussOrbit i x) ∂gaussMeasure) =
      ∫ x, h x ∂gaussMeasure := by
  have hmap := integral_map (μ := gaussMeasure)
    (measurable_gaussOrbit i).aemeasurable hh.aestronglyMeasurable
  have hmeasure : Measure.map (gaussOrbit i) gaussMeasure = gaussMeasure :=
    map_gaussMap_iterate_gaussMeasure i
  rw [hmeasure] at hmap
  exact hmap.symm

theorem integral_mul_two_gaussOrbits_eq_lag
    {f : ℝ → ℝ} (hfM : Measurable f)
    {i j : ℕ} (hij : i ≤ j) :
    (∫ x, f (gaussOrbit i x) * f (gaussOrbit j x) ∂gaussMeasure) =
      ∫ x, f x * f (gaussOrbit (j - i) x) ∂gaussMeasure := by
  let h : ℝ → ℝ := fun z => f z * f (gaussOrbit (j - i) z)
  have hhM : Measurable h :=
    hfM.mul (hfM.comp (measurable_gaussOrbit (j - i)))
  have hstat := integral_comp_gaussOrbit h hhM i
  calc
    (∫ x, f (gaussOrbit i x) * f (gaussOrbit j x) ∂gaussMeasure) =
        ∫ x, h (gaussOrbit i x) ∂gaussMeasure := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [h]
      rw [← gaussOrbit_add_apply_right i (j - i) x,
        Nat.add_sub_of_le hij]
    _ = ∫ x, h x ∂gaussMeasure := hstat
    _ = ∫ x, f x * f (gaussOrbit (j - i) x) ∂gaussMeasure := rfl

end

end Erdos1002

end

-- Erdos1002.GaussRoofIntegrability
section

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval

namespace Erdos1002

noncomputable section

theorem gaussDensity_toReal_eq_indicator :
    (fun x : ℝ ↦ (gaussDensity x).toReal) =
      (Ioc (0 : ℝ) 1).indicator gaussDensityReal := by
  funext x
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [indicator_of_mem hx]
    simp only [gaussDensity, indicator_of_mem hx, gaussDensityCore]
    rw [ENNReal.toReal_ofReal (gaussDensityReal_nonneg_on_unit hx)]
  · rw [indicator_of_notMem hx]
    simp [gaussDensity, hx]

theorem integrableOn_neg_log_Ioc_unit :
    IntegrableOn (fun x : ℝ ↦ -Real.log x) (Ioc 0 1) volume := by
  have hlog : IntervalIntegrable Real.log volume (0 : ℝ) 1 :=
    intervalIntegral.intervalIntegrable_log'
  have hlogOn : IntegrableOn Real.log (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hlog
  exact hlogOn.neg

theorem integrable_neg_log_gaussMeasure :
    Integrable (fun x : ℝ ↦ -Real.log x) gaussMeasure := by
  rw [gaussMeasure_eq_volume_withDensity,
    integrable_withDensity_iff measurable_gaussDensity]
  · have hdensity (x : ℝ) :
        (gaussDensity x).toReal =
          (Ioc (0 : ℝ) 1).indicator gaussDensityReal x :=
      congrFun gaussDensity_toReal_eq_indicator x
    simp_rw [hdensity]
    have hlogOn := integrableOn_neg_log_Ioc_unit
    have hmajor : Integrable
        ((Ioc (0 : ℝ) 1).indicator
          (fun x : ℝ ↦ (1 / Real.log 2) * |Real.log x|)) volume := by
      have habs : IntegrableOn (fun x : ℝ ↦ |Real.log x|)
          (Ioc 0 1) volume := by
        change Integrable (fun x : ℝ ↦ |Real.log x|)
          (volume.restrict (Ioc 0 1))
        simpa only [Real.norm_eq_abs, abs_neg] using hlogOn.norm
      have hscaled : IntegrableOn
          (fun x : ℝ ↦ (1 / Real.log 2) * |Real.log x|)
          (Ioc 0 1) volume :=
        habs.const_mul (1 / Real.log 2)
      exact IntegrableOn.integrable_indicator hscaled measurableSet_Ioc
    apply Integrable.mono hmajor
    · exact ((Real.measurable_log.neg.mul
        (measurable_gaussDensityReal.indicator measurableSet_Ioc))).aestronglyMeasurable
    · filter_upwards with x
      by_cases hx : x ∈ Ioc (0 : ℝ) 1
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        have hlogPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hxOne : 1 ≤ 1 + x := by linarith [hx.1]
        have hdenPos : 0 < Real.log 2 * (1 + x) := by positivity
        have hdensityNonneg : 0 ≤ gaussDensityReal x :=
          gaussDensityReal_nonneg_on_unit hx
        have hdensityLe : gaussDensityReal x ≤ 1 / Real.log 2 := by
          unfold gaussDensityReal
          apply (div_le_div_iff_of_pos_left one_pos hdenPos hlogPos).mpr
          nlinarith
        simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_abs,
          abs_of_nonneg hdensityNonneg,
          abs_of_nonneg (one_div_nonneg.mpr hlogPos.le)]
        simpa only [mul_comm] using
          (mul_le_mul_of_nonneg_left hdensityLe (abs_nonneg (Real.log x)))
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
        simp
  · exact Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Ioc (0 : ℝ) 1
      · rw [gaussDensity_eq_ofReal_on_unit hx]
        simp
      · simp [gaussDensity, hx]

def gaussRoofMean : ℝ :=
  ∫ x : ℝ, -Real.log x ∂gaussMeasure

theorem gaussRoofMean_nonneg : 0 ≤ gaussRoofMean := by
  unfold gaussRoofMean
  apply integral_nonneg_of_ae
  filter_upwards [gaussMeasure_unit_ae] with x hx
  exact neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)

end

end Erdos1002

end

-- Erdos1002.EuclideanLogDrift
section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos1002

noncomputable section

def euclideanLogDrift (y : ℝ) : ℝ :=
  ∑' n : ℕ, gaussBranchRatio (n + 1) y * Real.log (((n + 1 : ℕ) : ℝ) + y)

private def envelope (n : ℕ) : ℝ :=
  (2 / (((n + 1 : ℕ) : ℝ) ^ 2)) * (Real.log ((n + 1 : ℕ) : ℝ) + 2)

private theorem envelope_nonneg (n : ℕ) : 0 ≤ envelope n := by
  have h : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 n
  unfold envelope
  have := Real.log_nonneg h
  positivity

private theorem summable_envelope : Summable envelope := by
  have hs := (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).comp_injective
    Nat.succ_injective
  apply Summable.of_norm_bounded (hs.mul_left 8)
  intro n
  let q : ℝ := (n + 1 : ℕ)
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast Nat.le_add_left 1 n
  have hp : 0 < q := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (envelope_nonneg n)]
  change 2 / q ^ 2 * (Real.log q + 2) ≤ 8 * q ^ (-(3 / 2 : ℝ))
  rw [show -(3 / 2 : ℝ) = 1 / 2 - (2 : ℕ) by norm_num, Real.rpow_sub_natCast hp.ne']
  have hlog := Real.log_le_rpow_div hp.le (by norm_num : 0 < (1 / 2 : ℝ))
  have hone := Real.one_le_rpow hq (by norm_num : 0 ≤ (1 / 2 : ℝ))
  field_simp [hp.ne']
  linarith

def euclideanLogDriftBound : ℝ := ∑' n, envelope n

theorem euclideanLogDriftBound_nonneg : 0 ≤ euclideanLogDriftBound :=
  tsum_nonneg envelope_nonneg

private theorem log_shift_lip {q x y : ℝ} (hq : 1 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.log (q + x) - Real.log (q + y)| ≤ |x - y| := by
  have oneSide {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hvu : v ≤ u) :
      Real.log (q + u) - Real.log (q + v) ≤ u - v := by
    have hv' : 0 < q + v := by linarith
    have hu' : 0 < q + u := by linarith
    rw [← Real.log_div hu'.ne' hv'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hu' hv')).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hv']
    nlinarith [mul_nonneg (sub_nonneg.mpr hvu) (show 0 ≤ q + v - 1 by linarith)]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) (by linarith))),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [oneSide hy hx h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact oneSide hx hy h

private theorem ratio_lip {q : ℕ} (hq : 0 < q) :
    GaussUnitLipschitzBound (1 / (q : ℝ) ^ 2) (gaussBranchRatio q) := by
  intro x hx y hy
  rcases eq_or_ne q 1 with rfl | h1
  · exact (abs_gaussBranchRatio_one_sub_le hx hy).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  rcases eq_or_ne q 2 with rfl | h2
  · exact (abs_gaussBranchRatio_two_sub_le hx hy).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  apply (abs_gaussBranchRatio_sub_le_of_three_le (by omega : 3 ≤ q) hx hy).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (q : ℝ)]

private theorem ratio_bound {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio q y ≤ 2 / (q : ℝ) ^ 2 := by
  apply (gaussBranchRatio_le_two_div_digit_mul_succ hq hy).trans
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith

private theorem log_shift_bound {q x : ℝ} (hq : 1 ≤ q) (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.log (q + x) ≤ Real.log q + 1 := by
  have h := (le_abs_self _).trans (log_shift_lip hq hx.1 (le_refl 0))
  simp only [add_zero, sub_zero, abs_of_nonneg hx.1] at h
  linarith [hx.2]

private theorem term_nonneg (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ gaussBranchRatio (n + 1) y * Real.log (((n + 1 : ℕ) : ℝ) + y) := by
  apply mul_nonneg (gaussBranchRatio_pos (by omega) hy).le
  apply Real.log_nonneg
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n, hy.1]

private theorem term_bound (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussBranchRatio (n + 1) y * Real.log (((n + 1 : ℕ) : ℝ) + y) ≤ envelope n := by
  have hq : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 n
  unfold envelope
  apply mul_le_mul (ratio_bound (by omega) hy) ((log_shift_bound hq hy).trans (by linarith))
    (Real.log_nonneg (by linarith [hy.1])) (by positivity)

theorem summable_euclideanLogDrift {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Summable fun n : ℕ ↦ gaussBranchRatio (n + 1) y * Real.log (((n + 1 : ℕ) : ℝ) + y) :=
  Summable.of_nonneg_of_le (fun n ↦ term_nonneg n hy) (fun n ↦ term_bound n hy) summable_envelope

theorem euclideanLogDrift_nonneg : GaussUnitNonnegative euclideanLogDrift :=
  fun _ hy ↦ tsum_nonneg fun n ↦ term_nonneg n hy

theorem euclideanLogDrift_le : GaussUnitUpperBound euclideanLogDriftBound euclideanLogDrift :=
  fun _ hy ↦ (summable_euclideanLogDrift hy).tsum_le_tsum (fun n ↦ term_bound n hy) summable_envelope

private theorem term_lip (n : ℕ) : GaussUnitLipschitzBound (envelope n)
    (fun y ↦ gaussBranchRatio (n + 1) y * Real.log (((n + 1 : ℕ) : ℝ) + y)) := by
  intro x hx y hy
  let q := n + 1
  have hq : 0 < q := Nat.succ_pos n
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let p := gaussBranchRatio q
  let l := fun t : ℝ ↦ Real.log ((q : ℝ) + t)
  have hl : 0 ≤ l x := Real.log_nonneg (by linarith [hx.1])
  have hp : 0 ≤ p y := (gaussBranchRatio_pos hq hy).le
  have hdiff := ratio_lip hq hx hy
  have hlog := log_shift_lip hq' hx.1 hy.1
  change |p x * l x - p y * l y| ≤ _
  calc
    _ = |(p x - p y) * l x + p y * (l x - l y)| := by ring_nf
    _ ≤ |p x - p y| * l x + p y * |l x - l y| := by
      simpa only [abs_mul, abs_of_nonneg hl, abs_of_nonneg hp] using
        abs_add_le ((p x - p y) * l x) (p y * (l x - l y))
    _ ≤ (1 / (q : ℝ) ^ 2 * |x - y|) * (Real.log q + 1) + (2 / (q : ℝ) ^ 2) * |x - y| := add_le_add (mul_le_mul hdiff (log_shift_bound hq' hx) hl (by positivity))
        (mul_le_mul (ratio_bound hq hy) hlog (abs_nonneg _) (by positivity))
    _ ≤ envelope n * |x - y| := by
      change _ ≤ (2 / (q : ℝ) ^ 2 * (Real.log q + 2)) * |x - y|
      have hprod : 0 ≤ (1 / (q : ℝ) ^ 2 * |x - y|) * (Real.log q + 1) := by
        have := Real.log_nonneg hq'
        positivity
      simp only [div_eq_mul_inv] at hprod ⊢
      linarith only [hprod]

theorem euclideanLogDrift_lipschitz :
    GaussUnitLipschitzBound euclideanLogDriftBound euclideanLogDrift := by
  intro x hx y hy
  unfold euclideanLogDrift euclideanLogDriftBound
  rw [← (summable_euclideanLogDrift hx).tsum_sub (summable_euclideanLogDrift hy), ← tsum_mul_right]
  have hs := summable_envelope.mul_right |x - y|
  have h := (summable_euclideanLogDrift hx).sub (summable_euclideanLogDrift hy)
  apply (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm h.norm).trans
  apply h.norm.tsum_le_tsum _ hs
  intro n
  simpa only [Real.norm_eq_abs] using term_lip n hx hy

theorem measurable_euclideanLogDrift : Measurable euclideanLogDrift := by
  unfold euclideanLogDrift
  exact Measurable.tsum fun n ↦ (measurable_gaussBranchRatio (n + 1)).mul
    (Real.measurable_log.comp (measurable_const.add measurable_id))

theorem integral_euclideanLogDrift : (∫ y, euclideanLogDrift y ∂gaussMeasure) = gaussRoofMean := by
  let f := fun x : ℝ ↦ ENNReal.ofReal (-Real.log x)
  have hf : Measurable f := Real.measurable_log.neg.ennreal_ofReal
  have h0 : 0 ≤ᵐ[gaussMeasure] euclideanLogDrift := by
    filter_upwards [gaussMeasure_unit_ae] with x hx
    exact euclideanLogDrift_nonneg ⟨hx.1.le, hx.2⟩
  have hr : 0 ≤ᵐ[gaussMeasure] (fun x : ℝ ↦ -Real.log x) := by
    filter_upwards [gaussMeasure_unit_ae] with x hx
    exact neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)
  rw [integral_eq_lintegral_of_nonneg_ae h0 measurable_euclideanLogDrift.aestronglyMeasurable,
    gaussRoofMean, integral_eq_lintegral_of_nonneg_ae hr Real.measurable_log.neg.aestronglyMeasurable]
  congr 1
  change _ = ∫⁻ x, f x ∂gaussMeasure
  rw [← lintegral_gaussTransferENN hf]
  apply lintegral_congr_ae
  filter_upwards [gaussMeasure_unit_ae] with y hy
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
  unfold euclideanLogDrift gaussTransferENN
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ term_nonneg n hy') (summable_euclideanLogDrift hy')]
  apply tsum_congr
  intro n
  simp only [f, gaussInverseBranch, one_div, Real.log_inv, neg_neg,
    ENNReal.ofReal_mul (gaussBranchRatio_pos (Nat.succ_pos n) hy').le]

end
end Erdos1002

end

-- Erdos1002.EuclideanReciprocity
section

open Finset

namespace Erdos1002

private theorem count_positive_le {t : ℝ} {M : ℕ} (ht : 0 ≤ t)
    (hM : ⌊t⌋₊ ≤ M) :
    (∑ j ∈ Icc 1 M, if (j : ℝ) ≤ t then (1 : ℕ) else 0) = ⌊t⌋₊ := by
  rw [sum_boole]
  have hs : (Icc 1 M).filter (fun j : ℕ ↦ (j : ℝ) ≤ t) = Icc 1 ⌊t⌋₊ := by
    ext j
    simp only [mem_filter, mem_Icc, ← Nat.le_floor_iff ht]
    omega
  simp [hs, Nat.card_Icc]

private theorem floor_rectangle {x : ℝ} (hx : 0 < x) (hirr : Irrational x) {T : ℝ} (hT : 0 ≤ T) :
    let N := ⌊T⌋₊
    let M := ⌊T * x⌋₊
    (∑ k ∈ Icc 1 N, ⌊(k : ℝ) * x⌋₊) +
      (∑ j ∈ Icc 1 M, ⌊(j : ℝ) / x⌋₊) = N * M := by
  intro N M
  have row k (hk : k ∈ Icc 1 N) := count_positive_le
    (t := (k : ℝ) * x) (M := M) (by positivity)
    (Nat.floor_le_floor (mul_le_mul_of_nonneg_right
      (show (k : ℝ) ≤ T from (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans (Nat.floor_le hT)) hx.le))
  have col j (hj : j ∈ Icc 1 M) :
      (∑ k ∈ Icc 1 N, if (k : ℝ) ≤ (j : ℝ) / x then (1 : ℕ) else 0) = ⌊(j : ℝ) / x⌋₊ := by
    apply count_positive_le (by positivity)
    have hjr : (j : ℝ) ≤ T * x := (Nat.le_floor_iff (mul_nonneg hT hx.le)).mp (mem_Icc.mp hj).2
    exact Nat.floor_le_floor ((div_le_iff₀ hx).mpr hjr)
  calc
    _ = (∑ k ∈ Icc 1 N, ∑ j ∈ Icc 1 M, if (j : ℝ) ≤ k * x then (1 : ℕ) else 0) +
        ∑ j ∈ Icc 1 M, ∑ k ∈ Icc 1 N, if (k : ℝ) ≤ j / x then (1 : ℕ) else 0 :=
      congrArg₂ (· + ·) (sum_congr rfl fun k hk ↦ (row k hk).symm)
        (sum_congr rfl fun j hj ↦ (col j hj).symm)
    _ = ∑ _k ∈ Icc 1 N, ∑ _j ∈ Icc 1 M, (1 : ℕ) := by
      rw [sum_comm (s := Icc 1 M) (t := Icc 1 N), ← sum_add_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      have hne : (k : ℝ) * x ≠ j :=
        (hirr.natCast_mul (m := k) (by have := (mem_Icc.mp hk).1; omega)).ne_nat j
      simp only [le_div_iff₀ hx]
      rcases lt_or_gt_of_ne hne with h | h
      · simp [h.le, not_le.mpr h]
      · simp [h.le, not_le.mpr h]
    _ = _ := by simp [Nat.card_Icc]

private theorem rotationSum_floor_form (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    rotationSum N x = N / 2 - x * N * (N + 1) / 2 +
      (↑(∑ k ∈ Icc 1 N, ⌊(k : ℝ) * x⌋₊) : ℝ) := by
  induction N with
  | zero => simp [rotationSum]
  | succ N ih =>
    unfold rotationSum at ih ⊢
    rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1) (fun k ↦ sawtooth ((k : ℝ) * x)),
      sum_Icc_succ_top (by omega : 1 ≤ N + 1) (fun k ↦ ⌊(k : ℝ) * x⌋₊), ih]
    unfold sawtooth Int.fract
    rw [← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) hx)]
    push_cast
    ring

private theorem rotationSum_fract_arg (N : ℕ) (y : ℝ) :
    rotationSum N (Int.fract y) = rotationSum N y := by
  unfold rotationSum
  refine sum_congr rfl fun k _ ↦ ?_
  unfold sawtooth
  congr 1
  change Int.fract ((k : ℝ) * (y - (⌊y⌋ : ℤ))) = Int.fract ((k : ℝ) * y)
  have hz : (k : ℝ) * (⌊y⌋ : ℤ) = ((k : ℤ) * ⌊y⌋ : ℤ) := by norm_cast
  rw [mul_sub, hz, Int.fract_sub_intCast]

theorem rotationSum_continuous_height {T x : ℝ} (hT : 0 ≤ T) (hx : 0 < x) (hirr : Irrational x) :
    rotationSum ⌊T⌋₊ x + rotationSum ⌊T * x⌋₊ (Int.fract x⁻¹) =
      bernoulliMark (T * x) / x + x * bernoulliMark T + sawtooth T * sawtooth (T * x) - 1 / 4 := by
  let n := ⌊T⌋₊
  let m := ⌊T * x⌋₊
  have hc := floor_rectangle hx hirr hT
  change (∑ k ∈ Icc 1 n, ⌊(k : ℝ) * x⌋₊) + (∑ j ∈ Icc 1 m, ⌊(j : ℝ) / x⌋₊) = n * m at hc
  have hsum : (↑(∑ k ∈ Icc 1 n, ⌊(k : ℝ) * x⌋₊) : ℝ) +
      (↑(∑ j ∈ Icc 1 m, ⌊(j : ℝ) * x⁻¹⌋₊) : ℝ) = n * m := by
    exact_mod_cast (by simpa only [div_eq_mul_inv] using hc)
  have hfract (u : ℝ) (hu : 0 ≤ u) : Int.fract u = u - (⌊u⌋₊ : ℝ) := by
    rw [Int.fract, ← Int.natCast_floor_eq_floor hu, Int.cast_natCast]
  change rotationSum n x + rotationSum m (Int.fract x⁻¹) = _
  rw [rotationSum_fract_arg, rotationSum_floor_form n hx.le, rotationSum_floor_form m (inv_nonneg.mpr hx.le)]
  simp only [bernoulliMark, sawtooth, hfract T hT, hfract (T * x) (mul_nonneg hT hx.le)]
  simp only [n, m] at hsum ⊢
  linear_combination (norm := field_simp [hx.ne'] <;> ring) hsum

theorem rotationSum_euclidean (N : ℕ) {x : ℝ} (hx : 0 < x) (hirr : Irrational x) :
    let M := ⌊(N : ℝ) * x⌋₊
    let u := Int.fract ((N : ℝ) * x)
    rotationSum N x = -rotationSum M (Int.fract x⁻¹) + u * (1 - u) / (2 * x) - u / 2 := by
  intro M u
  have hf := floor_rectangle hx hirr (T := (N : ℝ)) (Nat.cast_nonneg _)
  simp only [Nat.floor_natCast] at hf
  change _ + (∑ j ∈ Icc 1 M, ⌊(j : ℝ) / x⌋₊) = N * M at hf
  have hs : (↑(∑ k ∈ Icc 1 N, ⌊(k : ℝ) * x⌋₊) : ℝ) =
      N * M - (↑(∑ j ∈ Icc 1 M, ⌊(j : ℝ) * x⁻¹⌋₊) : ℝ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (by simpa only [div_eq_mul_inv] using hf)
  have hu : u = (N : ℝ) * x - M := by
    dsimp only [u, M, Int.fract]
    rw [← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) hx.le)]
    simp
  rw [rotationSum_fract_arg, rotationSum_floor_form N hx.le,
    rotationSum_floor_form M (inv_nonneg.mpr hx.le), hs, hu]
  field_simp [hx.ne']
  ring

end Erdos1002

end

-- Erdos1002.EuclideanOrbit
section

open Finset Set

namespace Erdos1002

noncomputable section

def euclideanLength (N : ℕ) (x : ℝ) : ℕ → ℕ
  | 0 => N
  | j + 1 => ⌊(euclideanLength N x j : ℝ) * gaussOrbit j x⌋₊

def euclideanTerm (N : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  let y := gaussOrbit j x
  let u := Int.fract ((euclideanLength N x j : ℝ) * y)
  u * (1 - u) / (2 * y) - u / 2

theorem irrational_gaussOrbit {x : ℝ} (hi : Irrational x) (j : ℕ) :
    Irrational (gaussOrbit j x) := by
  induction j with
  | zero => simpa only [gaussOrbit_zero] using hi
  | succ j ih =>
    rw [gaussOrbit_succ]
    exact ih.inv.sub_intCast _

theorem gaussOrbit_mem_Ioo_of_irrational {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hi : Irrational x) (j : ℕ) : gaussOrbit j x ∈ Ioo (0 : ℝ) 1 := by
  cases j with
  | zero => simpa only [gaussOrbit_zero] using hx
  | succ j =>
    have hy := gaussOrbit_succ_mem_Ico j x
    exact ⟨lt_of_le_of_ne hy.1 (irrational_gaussOrbit hi _).ne_zero.symm, hy.2⟩

theorem gaussOrbit_mul_succ_le_half {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hi : Irrational x) (j : ℕ) : gaussOrbit j x * gaussOrbit (j + 1) x ≤ 1 / 2 := by
  let y := gaussOrbit j x
  have hy : y ∈ Ioo (0 : ℝ) 1 := gaussOrbit_mem_Ioo_of_irrational hx hi j
  have hy' := gaussOrbit_succ_mem_Ico j x
  have ha : (1 : ℤ) ≤ ⌊y⁻¹⌋ := Int.le_floor.mpr (by simpa using (one_le_inv₀ hy.1).mpr hy.2.le)
  have haR : (1 : ℝ) ≤ (⌊y⁻¹⌋ : ℤ) := by exact_mod_cast ha
  have hid : y * gaussOrbit (j + 1) x + y * (⌊y⁻¹⌋ : ℤ) = 1 := by
    rw [gaussOrbit_succ]
    change y * (y⁻¹ - (⌊y⁻¹⌋ : ℤ)) + y * (⌊y⁻¹⌋ : ℤ) = 1
    rw [mul_sub, sub_add_cancel, mul_inv_cancel₀ hy.1.ne']
  change y * gaussOrbit (j + 1) x ≤ _
  linarith [mul_le_mul_of_nonneg_left haR hy.1.le,
    mul_le_mul_of_nonneg_left hy'.2.le hy.1.le]

private theorem euclideanLength_succ_le (N : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hi : Irrational x) (j : ℕ) :
    (euclideanLength N x (j + 1) : ℝ) ≤ euclideanLength N x j * gaussOrbit j x := by
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (gaussOrbit_mem_Ioo_of_irrational hx hi j).1.le)

theorem euclideanLength_two_steps (N : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hi : Irrational x) (j : ℕ) : 2 * euclideanLength N x (j + 2) ≤ euclideanLength N x j := by
  have hle : (euclideanLength N x (j + 2) : ℝ) ≤ (euclideanLength N x j : ℝ) * (1 / 2) := calc
    _ ≤ (euclideanLength N x (j + 1) : ℝ) * gaussOrbit (j + 1) x :=
      euclideanLength_succ_le N hx hi (j + 1)
    _ ≤ ((euclideanLength N x j : ℝ) * gaussOrbit j x) * gaussOrbit (j + 1) x :=
      mul_le_mul_of_nonneg_right (euclideanLength_succ_le N hx hi j) (gaussOrbit_succ_mem_Ico j x).1
    _ = _ * (gaussOrbit j x * gaussOrbit (j + 1) x) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (gaussOrbit_mul_succ_le_half hx hi j) (Nat.cast_nonneg _)
  exact_mod_cast (show (2 : ℝ) * euclideanLength N x (j + 2) ≤ euclideanLength N x j by linarith)

theorem euclideanLength_vanishes (N : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hi : Irrational x) {r : ℕ} (hr : N < 2 ^ r) : euclideanLength N x (2 * r) = 0 := by
  have hbound (s : ℕ) : 2 ^ s * euclideanLength N x (2 * s) ≤ N := by
    induction s with
    | zero => simp [euclideanLength]
    | succ s ih =>
      rw [pow_succ, Nat.mul_succ 2 s, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (euclideanLength_two_steps N hx hi (2 * s))).trans ih
  by_contra h
  have hpos := Nat.one_le_iff_ne_zero.mpr h
  have := (Nat.mul_le_mul_left (2 ^ r) hpos).trans (hbound r)
  exact (not_le.mpr hr) (by simpa using this)

theorem rotationSum_euclidean_prefix (N : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hi : Irrational x) (r : ℕ) :
    rotationSum N x = (∑ j ∈ range r, (-1 : ℝ) ^ j * euclideanTerm N x j) +
      (-1 : ℝ) ^ r * rotationSum (euclideanLength N x r) (gaussOrbit r x) := by
  induction r with
  | zero => simp [euclideanLength, gaussOrbit_zero]
  | succ r ih =>
    have hstep := rotationSum_euclidean (euclideanLength N x r)
      (gaussOrbit_mem_Ioo_of_irrational hx hi r).1 (irrational_gaussOrbit hi r)
    change rotationSum (euclideanLength N x r) (gaussOrbit r x) =
      -rotationSum (euclideanLength N x (r + 1)) (gaussMap (gaussOrbit r x)) + _ - _ at hstep
    rw [← gaussOrbit_succ] at hstep
    rw [ih, hstep, sum_range_succ, pow_succ]
    unfold euclideanTerm
    ring

end

end Erdos1002

end

-- Erdos1002.EuclideanRounding
section

open Finset Set

namespace Erdos1002

noncomputable section

def euclideanRounding (N : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  N * gaussOrbitProduct j x - euclideanLength N x j

private theorem orbitProduct_succ (j : ℕ) (x : ℝ) :
    gaussOrbitProduct (j + 1) x = gaussOrbitProduct j x * gaussOrbit j x :=
  Finset.prod_range_succ _ _

theorem euclideanRounding_succ (N : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hi : Irrational x) (j : ℕ) :
    euclideanRounding N x (j + 1) = euclideanRounding N x j * gaussOrbit j x +
      Int.fract ((euclideanLength N x j : ℝ) * gaussOrbit j x) := by
  have hy := (gaussOrbit_mem_Ioo_of_irrational hx hi j).1.le
  unfold euclideanRounding
  rw [orbitProduct_succ, euclideanLength, Int.fract,
    ← Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) hy)]
  push_cast
  ring

theorem euclideanRounding_bounds (N : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hi : Irrational x) (j : ℕ) : euclideanRounding N x j ∈ Ico (0 : ℝ) 4 := by
  have hz : euclideanRounding N x 0 = 0 := by simp [euclideanRounding, euclideanLength, gaussOrbitProduct]
  induction j using Nat.twoStepInduction with
  | zero => simp [hz]
  | one =>
    rw [euclideanRounding_succ N hx hi 0, hz, zero_mul, zero_add]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).trans (by norm_num)⟩
  | more j ih _ =>
    let a := Int.fract ((euclideanLength N x j : ℝ) * gaussOrbit j x)
    let b := Int.fract ((euclideanLength N x (j + 1) : ℝ) * gaussOrbit (j + 1) x)
    have h0 := gaussOrbit_mem_Ioo_of_irrational hx hi j
    have h1 := gaussOrbit_succ_mem_Ico j x
    have hrec : euclideanRounding N x (j + 2) =
        euclideanRounding N x j * (gaussOrbit j x * gaussOrbit (j + 1) x) +
          a * gaussOrbit (j + 1) x + b := by
      rw [euclideanRounding_succ N hx hi (j + 1), euclideanRounding_succ N hx hi j]
      dsimp [a, b]
      ring
    rw [hrec]
    have ha : 0 ≤ a := Int.fract_nonneg _
    have hb : 0 ≤ b := Int.fract_nonneg _
    have ha1 : a < 1 := Int.fract_lt_one _
    have hb1 : b < 1 := Int.fract_lt_one _
    constructor
    · exact add_nonneg (add_nonneg (mul_nonneg ih.1 (mul_nonneg h0.1.le h1.1))
        (mul_nonneg ha h1.1)) hb
    · have hmain := mul_le_mul_of_nonneg_left (gaussOrbit_mul_succ_le_half hx hi j) ih.1
      have htail := mul_le_mul_of_nonneg_left h1.2.le ha
      linarith [ih.2]

theorem abs_bernoulliMark_sub_le_of_le {a b : ℝ} (hab : a ≤ b) :
    |bernoulliMark b - bernoulliMark a| ≤ (b - a) / 2 := by
  let u := Int.fract a
  let v := Int.fract b
  have hu : 0 ≤ u := Int.fract_nonneg _
  have hv : 0 ≤ v := Int.fract_nonneg _
  have hu1 : u ≤ 1 := (Int.fract_lt_one _).le
  have hv1 : v ≤ 1 := (Int.fract_lt_one _).le
  have huEq : a = u + (⌊a⌋ : ℤ) := (sub_add_cancel a _).symm
  have hvEq : b = v + (⌊b⌋ : ℤ) := (sub_add_cancel b _).symm
  change |v * (1 - v) / 2 - u * (1 - u) / 2| ≤ _
  rw [abs_le]
  by_cases hf : ⌊a⌋ = ⌊b⌋
  · rw [hf] at huEq
    have huv : 0 ≤ v - u := by linarith
    constructor <;> nlinarith [mul_nonneg huv (add_nonneg hu hv),
      mul_nonneg huv (show 0 ≤ 2 - (u + v) by linarith)]
  · have hz : ⌊a⌋ + 1 ≤ ⌊b⌋ := by have := Int.floor_le_floor hab; omega
    have hzR : (⌊a⌋ : ℝ) + 1 ≤ (⌊b⌋ : ℝ) := by exact_mod_cast hz
    constructor <;> nlinarith [mul_nonneg hv (sub_nonneg.mpr hv1),
      mul_nonneg hu (sub_nonneg.mpr hu1), sq_nonneg (1-u), sq_nonneg v]

end

end Erdos1002

end

-- Erdos1002.GaussBoundedWeakLaw
section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos1002

noncomputable section

def gaussTransferRate : ℝ := 527 / 540

def natSymmetricLag (i j : ℕ) : ℕ := (i - j) + (j - i)

@[simp] theorem natSymmetricLag_self (i : ℕ) : natSymmetricLag i i = 0 := by
  simp [natSymmetricLag]

theorem natSymmetricLag_comm (i j : ℕ) :
    natSymmetricLag i j = natSymmetricLag j i := by
  simp only [natSymmetricLag]
  omega

theorem natSymmetricLag_eq_sub_of_le {i j : ℕ} (hij : i ≤ j) :
    natSymmetricLag i j = j - i := by
  simp [natSymmetricLag, Nat.sub_eq_zero_of_le hij]

def gaussGeometricCross (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, gaussTransferRate ^ (n - i)

theorem gaussGeometricCross_succ (n : ℕ) :
    gaussGeometricCross (n + 1) =
      gaussTransferRate * gaussGeometricCross n + gaussTransferRate := by
  unfold gaussGeometricCross
  rw [Finset.sum_range_succ]
  have hsum :
      (∑ i ∈ Finset.range n, gaussTransferRate ^ (n + 1 - i)) =
        gaussTransferRate *
          ∑ i ∈ Finset.range n, gaussTransferRate ^ (n - i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]
    ring
  rw [hsum]
  simp [gaussTransferRate]

theorem gaussGeometricCross_le (n : ℕ) :
    gaussGeometricCross n ≤ (540 / 13 : ℝ) := by
  induction n with
  | zero => norm_num [gaussGeometricCross]
  | succ n ih =>
      rw [gaussGeometricCross_succ]
      calc
        gaussTransferRate * gaussGeometricCross n + gaussTransferRate ≤
            gaussTransferRate * (540 / 13 : ℝ) + gaussTransferRate := by
          have hr0 : 0 ≤ gaussTransferRate := by norm_num [gaussTransferRate]
          gcongr
        _ ≤ (540 / 13 : ℝ) := by norm_num [gaussTransferRate]

def gaussGeometricDoubleSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    gaussTransferRate ^ natSymmetricLag i j

theorem gaussGeometricDoubleSum_succ (n : ℕ) :
    gaussGeometricDoubleSum (n + 1) =
      gaussGeometricDoubleSum n + 2 * gaussGeometricCross n + 1 := by
  unfold gaussGeometricDoubleSum
  rw [Finset.sum_range_succ]
  simp_rw [Finset.sum_range_succ]
  have hright :
      (∑ i ∈ Finset.range n,
          gaussTransferRate ^ natSymmetricLag i n) =
        gaussGeometricCross n := by
    unfold gaussGeometricCross
    apply Finset.sum_congr rfl
    intro i hi
    rw [natSymmetricLag_eq_sub_of_le (Finset.mem_range.mp hi).le]
  have hleft :
      (∑ j ∈ Finset.range n,
          gaussTransferRate ^ natSymmetricLag n j) =
        gaussGeometricCross n := by
    rw [show (∑ j ∈ Finset.range n,
        gaussTransferRate ^ natSymmetricLag n j) =
        ∑ j ∈ Finset.range n,
          gaussTransferRate ^ natSymmetricLag j n by
      apply Finset.sum_congr rfl
      intro j hj
      rw [natSymmetricLag_comm]]
    exact hright
  rw [Finset.sum_add_distrib, hright, hleft]
  simp
  ring

theorem gaussGeometricDoubleSum_le (n : ℕ) :
    gaussGeometricDoubleSum n ≤ n * (1093 / 13 : ℝ) := by
  induction n with
  | zero => norm_num [gaussGeometricDoubleSum]
  | succ n ih =>
      rw [gaussGeometricDoubleSum_succ]
      have hcross := gaussGeometricCross_le n
      calc
        gaussGeometricDoubleSum n + 2 * gaussGeometricCross n + 1 ≤
            (n : ℝ) * (1093 / 13 : ℝ) +
              2 * (540 / 13 : ℝ) + 1 := by linarith
        _ = ((n + 1 : ℕ) : ℝ) * (1093 / 13 : ℝ) := by
          push_cast
          ring

end

end Erdos1002

end

-- Erdos1002.GaussRoofMean
section

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval BigOperators

namespace Erdos1002

noncomputable section

def negLogMonomialPrimitive (k : ℕ) (x : ℝ) : ℝ :=
  x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ 2 -
    x ^ (k + 1) * Real.log x / ((k + 1 : ℕ) : ℝ)

theorem hasDerivAt_negLogMonomialPrimitive
    (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (negLogMonomialPrimitive k)
      (x ^ k * (-Real.log x)) x := by
  have hn : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
      (hasDerivAt_pow (k + 1) x)
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx
  unfold negLogMonomialPrimitive
  convert (hpow.div_const (((k + 1 : ℕ) : ℝ) ^ 2)).sub
      ((hpow.mul hlog).div_const (((k + 1 : ℕ) : ℝ))) using 1
  field_simp [hn, hx]
  rw [pow_succ]
  ring

theorem intervalIntegrable_negLogMonomial (k : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ k * (-Real.log x))
      volume 0 1 :=
  intervalIntegral.intervalIntegrable_log'.neg.continuousOn_mul (continuousOn_id.pow k)

theorem tendsto_negLogMonomialPrimitive_zero (k : ℕ) :
    Tendsto (negLogMonomialPrimitive k) (𝓝[>] 0) (𝓝 0) := by
  have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (k + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (k + 1)) 0 :=
      continuousAt_id.pow (k + 1)
    simpa using (hcont.continuousWithinAt (s := Ioi 0)).tendsto
  have hpowLog : Tendsto
      (fun x : ℝ ↦ x ^ (k + 1) * Real.log x)
      (𝓝[>] 0) (𝓝 0) := by
    have hrpowLog := tendsto_log_mul_rpow_nhdsGT_zero hkpos
    apply hrpowLog.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.rpow_natCast x (k + 1)]
    ring
  unfold negLogMonomialPrimitive
  simpa using
    (hpow.div_const (((k + 1 : ℕ) : ℝ) ^ 2)).sub
      (hpowLog.div_const (((k + 1 : ℕ) : ℝ)))

theorem tendsto_negLogMonomialPrimitive_one (k : ℕ) :
    Tendsto (negLogMonomialPrimitive k) (𝓝[<] 1)
      (𝓝 (1 / (((k + 1 : ℕ) : ℝ) ^ 2))) := by
  have hcont : ContinuousAt (negLogMonomialPrimitive k) 1 := by
    unfold negLogMonomialPrimitive
    exact ((continuousAt_id.pow (k + 1)).div_const _).sub
      (((continuousAt_id.pow (k + 1)).mul
        (Real.continuousAt_log one_ne_zero)).div_const _)
  simpa [negLogMonomialPrimitive] using (hcont.continuousWithinAt (s := Iio 1)).tendsto

theorem integral_zero_one_pow_mul_neg_log (k : ℕ) :
    (∫ x : ℝ in 0..1, x ^ k * (-Real.log x)) =
      1 / (((k + 1 : ℕ) : ℝ) ^ 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f := negLogMonomialPrimitive k)
    (fa := 0) (fb := 1 / (((k + 1 : ℕ) : ℝ) ^ 2))]
  · ring
  · norm_num
  · intro x hx
    exact hasDerivAt_negLogMonomialPrimitive k hx.1.ne'
  · exact intervalIntegrable_negLogMonomial k
  · exact tendsto_negLogMonomialPrimitive_zero k
  · exact tendsto_negLogMonomialPrimitive_one k

def alternatingNegLogMonomial (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (x ^ k * (-Real.log x))

theorem integrable_alternatingNegLogMonomial_restrict (k : ℕ) :
    Integrable (alternatingNegLogMonomial k)
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hbase : IntegrableOn (fun x : ℝ ↦ x ^ k * (-Real.log x))
      (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (intervalIntegrable_negLogMonomial k)
  exact hbase.const_mul ((-1 : ℝ) ^ k)

theorem integral_norm_alternatingNegLogMonomial_restrict (k : ℕ) :
    (∫ x : ℝ, ‖alternatingNegLogMonomial k x‖
        ∂volume.restrict (Ioc (0 : ℝ) 1)) =
      1 / (((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hnorm :
      (fun x : ℝ ↦ ‖alternatingNegLogMonomial k x‖) =ᵐ[
        volume.restrict (Ioc (0 : ℝ) 1)]
      (fun x : ℝ ↦ x ^ k * (-Real.log x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [alternatingNegLogMonomial, Real.norm_eq_abs, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
      abs_pow, abs_of_pos hx.1, abs_neg,
      abs_of_nonpos (Real.log_nonpos hx.1.le hx.2)]
  rw [integral_congr_ae hnorm,
    ← intervalIntegral.integral_of_le (μ := volume) (by norm_num)]
  exact integral_zero_one_pow_mul_neg_log k

theorem summable_integral_norm_alternatingNegLogMonomial :
    Summable (fun k : ℕ ↦
      ∫ x : ℝ, ‖alternatingNegLogMonomial k x‖
        ∂volume.restrict (Ioc (0 : ℝ) 1)) := by
  rw [show (fun k : ℕ ↦
      ∫ x : ℝ, ‖alternatingNegLogMonomial k x‖
        ∂volume.restrict (Ioc (0 : ℝ) 1)) =
      (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) ^ 2)) by
    funext k
    exact integral_norm_alternatingNegLogMonomial_restrict k]
  exact hasSum_zeta_two.summable.comp_injective
    Nat.succ_injective

theorem tsum_alternatingNegLogMonomial
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∑' k : ℕ, alternatingNegLogMonomial k x) =
      (-Real.log x) / (1 + x) := by
  have hnorm : ‖-x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos hx.1]
    exact hx.2
  have hgeo := (hasSum_geometric_of_norm_lt_one hnorm).mul_right (-Real.log x)
  calc
    (∑' k : ℕ, alternatingNegLogMonomial k x) =
        ∑' k : ℕ, (-x) ^ k * (-Real.log x) := by
      apply tsum_congr
      intro k
      unfold alternatingNegLogMonomial
      rw [neg_pow]
      ring
    _ = (1 - (-x))⁻¹ * (-Real.log x) := hgeo.tsum_eq
    _ = (-Real.log x) / (1 + x) := by
      have hxdenPos : 0 < 1 + x := by linarith [hx.1]
      field_simp [ne_of_gt hxdenPos]
      ring

theorem integral_neg_log_div_one_add_eq_tsum :
    (∫ x : ℝ in Ioc (0 : ℝ) 1, (-Real.log x) / (1 + x)) =
      ∑' k : ℕ, (-1 : ℝ) ^ k /
        (((k + 1 : ℕ) : ℝ) ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hexchange := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := μ) (F := alternatingNegLogMonomial)
    integrable_alternatingNegLogMonomial_restrict
    summable_integral_norm_alternatingNegLogMonomial
  have hpoint :
      (fun x : ℝ ↦ ∑' k : ℕ, alternatingNegLogMonomial k x) =ᵐ[μ]
        (fun x : ℝ ↦ (-Real.log x) / (1 + x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with x hx hxne
    exact tsum_alternatingNegLogMonomial
      ⟨hx.1, lt_of_le_of_ne hx.2 hxne⟩
  rw [integral_congr_ae hpoint] at hexchange
  rw [← hexchange]
  apply tsum_congr
  intro k
  calc
    (∫ x : ℝ, alternatingNegLogMonomial k x ∂μ) =
        (-1 : ℝ) ^ k *
          ∫ x : ℝ, x ^ k * (-Real.log x) ∂μ := by
      unfold alternatingNegLogMonomial
      rw [MeasureTheory.integral_const_mul]
    _ = (-1 : ℝ) ^ k *
          (∫ x : ℝ in 0..1, x ^ k * (-Real.log x)) := by
      rw [intervalIntegral.integral_of_le (μ := volume) (by norm_num)]
    _ = (-1 : ℝ) ^ k / (((k + 1 : ℕ) : ℝ) ^ 2) := by
      rw [integral_zero_one_pow_mul_neg_log]
      ring

def roofShiftedInverseSquare (n : ℕ) : ℝ :=
  1 / (((n + 1 : ℕ) : ℝ) ^ 2)

def roofAlternatingInverseSquare (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * roofShiftedInverseSquare n

theorem summable_roofShiftedInverseSquare :
    Summable roofShiftedInverseSquare := by
  exact hasSum_zeta_two.summable.comp_injective Nat.succ_injective

theorem tsum_roofShiftedInverseSquare :
    (∑' n : ℕ, roofShiftedInverseSquare n) = Real.pi ^ 2 / 6 := by
  have hsplit := hasSum_zeta_two.summable.tsum_eq_zero_add
  rw [hasSum_zeta_two.tsum_eq] at hsplit
  simpa [roofShiftedInverseSquare] using hsplit.symm

theorem tsum_roofShiftedInverseSquare_odd :
    (∑' n : ℕ, roofShiftedInverseSquare (2 * n + 1)) =
      Real.pi ^ 2 / 24 := by
  calc
    (∑' n : ℕ, roofShiftedInverseSquare (2 * n + 1)) =
        ∑' n : ℕ, (1 / 4 : ℝ) * roofShiftedInverseSquare n := by
      apply tsum_congr
      intro n
      unfold roofShiftedInverseSquare
      push_cast
      have hn : (0 : ℝ) < n + 1 := by positivity
      have htwo : (0 : ℝ) < 2 * n + 2 := by positivity
      field_simp [ne_of_gt hn, ne_of_gt htwo]
      ring
    _ = (1 / 4 : ℝ) * ∑' n : ℕ, roofShiftedInverseSquare n := by
      rw [tsum_mul_left]
    _ = (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) := by
      rw [tsum_roofShiftedInverseSquare]
    _ = Real.pi ^ 2 / 24 := by ring

theorem tsum_roofShiftedInverseSquare_even :
    (∑' n : ℕ, roofShiftedInverseSquare (2 * n)) =
      Real.pi ^ 2 / 8 := by
  have heven : Summable (fun n : ℕ ↦ roofShiftedInverseSquare (2 * n)) :=
    summable_roofShiftedInverseSquare.comp_injective
      (fun a b h ↦ by omega)
  have hodd : Summable (fun n : ℕ ↦ roofShiftedInverseSquare (2 * n + 1)) :=
    summable_roofShiftedInverseSquare.comp_injective
      (fun a b h ↦ by omega)
  have hsplit := tsum_even_add_odd heven hodd
  rw [tsum_roofShiftedInverseSquare,
    tsum_roofShiftedInverseSquare_odd] at hsplit
  linarith

theorem tsum_roofAlternatingInverseSquare :
    (∑' n : ℕ, roofAlternatingInverseSquare n) =
      Real.pi ^ 2 / 12 := by
  have hevenBase : Summable
      (fun n : ℕ ↦ roofShiftedInverseSquare (2 * n)) :=
    summable_roofShiftedInverseSquare.comp_injective
      (fun a b h ↦ by omega)
  have hoddBase : Summable
      (fun n : ℕ ↦ roofShiftedInverseSquare (2 * n + 1)) :=
    summable_roofShiftedInverseSquare.comp_injective
      (fun a b h ↦ by omega)
  have heven : Summable
      (fun n : ℕ ↦ roofAlternatingInverseSquare (2 * n)) := by
    simpa [roofAlternatingInverseSquare] using hevenBase
  have hodd : Summable
      (fun n : ℕ ↦ roofAlternatingInverseSquare (2 * n + 1)) := by
    apply hoddBase.neg.congr
    intro n
    unfold roofAlternatingInverseSquare
    rw [Odd.neg_one_pow (by simp : Odd (2 * n + 1))]
    simp
  have hsplit := tsum_even_add_odd heven hodd
  have hevenValue :
      (∑' n : ℕ, roofAlternatingInverseSquare (2 * n)) =
        Real.pi ^ 2 / 8 := by
    calc
      (∑' n : ℕ, roofAlternatingInverseSquare (2 * n)) =
          ∑' n : ℕ, roofShiftedInverseSquare (2 * n) := by
        apply tsum_congr
        intro n
        unfold roofAlternatingInverseSquare
        rw [Even.neg_one_pow (by simp : Even (2 * n))]
        simp
      _ = Real.pi ^ 2 / 8 := tsum_roofShiftedInverseSquare_even
  have hoddValue :
      (∑' n : ℕ, roofAlternatingInverseSquare (2 * n + 1)) =
        -(Real.pi ^ 2 / 24) := by
    calc
      (∑' n : ℕ, roofAlternatingInverseSquare (2 * n + 1)) =
          ∑' n : ℕ, -roofShiftedInverseSquare (2 * n + 1) := by
        apply tsum_congr
        intro n
        unfold roofAlternatingInverseSquare
        rw [Odd.neg_one_pow (by simp : Odd (2 * n + 1))]
        simp
      _ = -(∑' n : ℕ, roofShiftedInverseSquare (2 * n + 1)) :=
        tsum_neg
      _ = -(Real.pi ^ 2 / 24) := by
        rw [tsum_roofShiftedInverseSquare_odd]
  rw [hevenValue, hoddValue] at hsplit
  linarith

theorem integral_neg_log_div_one_add :
    (∫ x : ℝ in Ioc (0 : ℝ) 1, (-Real.log x) / (1 + x)) =
      Real.pi ^ 2 / 12 := by
  rw [integral_neg_log_div_one_add_eq_tsum]
  calc
    (∑' k : ℕ, (-1 : ℝ) ^ k / (((k + 1 : ℕ) : ℝ) ^ 2)) =
        ∑' k : ℕ, roofAlternatingInverseSquare k := by
      apply tsum_congr
      intro k
      unfold roofAlternatingInverseSquare roofShiftedInverseSquare
      ring
    _ = Real.pi ^ 2 / 12 := tsum_roofAlternatingInverseSquare

theorem gaussRoofMean_eq_pi_sq_div_log_two :
    gaussRoofMean = Real.pi ^ 2 / (12 * Real.log 2) := by
  unfold gaussRoofMean
  rw [gaussMeasure_eq_volume_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      measurable_gaussDensity
      (Eventually.of_forall (fun x ↦ by
        by_cases hx : x ∈ Ioc (0 : ℝ) 1
        · rw [gaussDensity_eq_ofReal_on_unit hx]
          exact ENNReal.ofReal_lt_top
        · simp [gaussDensity, hx]))]
  have hsupported :
      (fun x : ℝ ↦ (gaussDensity x).toReal • (-Real.log x)) =
        (Ioc (0 : ℝ) 1).indicator
          (fun x : ℝ ↦ gaussDensityReal x * (-Real.log x)) := by
    funext x
    rw [congrFun gaussDensity_toReal_eq_indicator x]
    by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;>
      simp [hx, smul_eq_mul]
  rw [hsupported, integral_indicator measurableSet_Ioc]
  calc
    (∫ x : ℝ in Ioc (0 : ℝ) 1,
        gaussDensityReal x * (-Real.log x)) =
        (1 / Real.log 2) *
          ∫ x : ℝ in Ioc (0 : ℝ) 1,
            (-Real.log x) / (1 + x) := by
      rw [← MeasureTheory.integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      unfold gaussDensityReal
      have hlog : Real.log 2 ≠ 0 :=
        ne_of_gt (Real.log_pos (by norm_num))
      have hxden : 1 + x ≠ 0 := by linarith [hx.1]
      field_simp [hlog, hxden]
    _ = (1 / Real.log 2) * (Real.pi ^ 2 / 12) := by
      rw [integral_neg_log_div_one_add]
    _ = Real.pi ^ 2 / (12 * Real.log 2) := by
      have hlog : Real.log 2 ≠ 0 :=
        ne_of_gt (Real.log_pos (by norm_num))
      field_simp [hlog]

end

end Erdos1002

end

-- Erdos1002.GaussRoofWeakLaw
section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos1002

noncomputable section

theorem measurePreserving_gaussOrbit (i : ℕ) :
    MeasurePreserving (gaussOrbit i) gaussMeasure gaussMeasure :=
  ⟨measurable_gaussOrbit i, map_gaussMap_iterate_gaussMeasure i⟩

theorem gaussMeasureReal_ge_le_integral_div
    {f : ℝ → ℝ} (hfM : Measurable f)
    (hf : Integrable f gaussMeasure)
    (hf0 : ∀ᵐ x ∂gaussMeasure, 0 ≤ f x)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    gaussMeasure.real {x | epsilon ≤ f x} ≤
      (∫ x, f x ∂gaussMeasure) / epsilon := by
  have hmarkov := meas_ge_le_lintegral_div (μ := gaussMeasure)
    hfM.ennreal_ofReal.aemeasurable
    (ε := ENNReal.ofReal epsilon)
    (ENNReal.ofReal_ne_zero_iff.mpr hepsilon)
    ENNReal.ofReal_ne_top
  have hset :
      {x | ENNReal.ofReal epsilon ≤ ENNReal.ofReal (f x)} =
        {x | epsilon ≤ f x} := by
    ext x
    simp only [mem_setOf_eq, ENNReal.ofReal_le_ofReal_iff']
    exact or_iff_left (not_le.mpr hepsilon)
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal hf hf0] at hmarkov
  have hreal := ENNReal.toReal_mono (by finiteness) hmarkov
  have hint0 : 0 ≤ ∫ x, f x ∂gaussMeasure :=
    integral_nonneg_of_ae hf0
  simpa only [measureReal_def, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hint0,
    ENNReal.toReal_ofReal hepsilon.le] using hreal

end

end Erdos1002

end

-- Erdos1002.GaussDenominatorTime
section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Erdos1002

noncomputable section

def gaussPrefixDenominator (n : ℕ) (x : ℝ) : ℕ :=
  cfTerminalDenominator (selectedGaussPrefixWord n x).1

theorem mem_positivePrefixDomain_of_nonterminating
    {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hnonzero : ∀ j : ℕ, gaussOrbit j x ≠ 0) :
    x ∈ positivePrefixDomain n := by
  have hxIco : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  obtain ⟨w, hw⟩ := exists_positiveDigitWord_of_no_early_zero hxIco
    (fun j _hj ↦ hnonzero j)
  exact mem_iUnion.mpr ⟨w, hw⟩

theorem abs_gaussRoofSum_sub_log_gaussPrefixDenominator_le_log_two
    {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hnonzero : ∀ j : ℕ, gaussOrbit j x ≠ 0) :
    |gaussRoofSum n x - Real.log (gaussPrefixDenominator n x : ℝ)| ≤
      Real.log 2 := by
  let w := selectedGaussPrefixWord n x
  have hdomain := mem_positivePrefixDomain_of_nonterminating
    (n := n) hx hnonzero
  have hw : x ∈ positivePrefixCylinder n w :=
    selectedGaussPrefixWord_mem hdomain
  have hxIco : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hbound :=
    abs_gaussRoofSum_sub_log_terminalDenominator_le_log_two
      w.2.2 hxIco hw hnonzero
  have hwlen : w.1.length = n := w.2.1
  rw [hwlen] at hbound
  simpa [w, gaussPrefixDenominator] using hbound

end

end Erdos1002

end

-- Erdos1002.GaussDenominatorWeakLaw
section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos1002

noncomputable section

theorem ae_nonterminating_gaussMeasure :
    ∀ᵐ x ∂gaussMeasure,
      x ∈ Ioo (0 : ℝ) 1 ∧ ∀ k : ℕ, gaussOrbit k x ≠ 0 := by
  have hnotOne : ∀ᵐ x ∂gaussMeasure, x ≠ (1 : ℝ) := by
    exact (measure_eq_zero_iff_ae_notMem.mp (gaussMeasure_singleton 1)).mono
      fun x hx => by simpa only [mem_singleton_iff] using hx
  have hnonzero (k : ℕ) :
      ∀ᵐ x ∂gaussMeasure, gaussOrbit k x ≠ 0 := by
    have hnull := gaussMeasure_preimage_iterate_singleton_zero k
    have hnotmem := measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [hnotmem] with x hx
    simpa only [gaussOrbit, mem_preimage, mem_singleton_iff] using hx
  have hnonzeroAll :
      ∀ᵐ x ∂gaussMeasure, ∀ k : ℕ, gaussOrbit k x ≠ 0 :=
    ae_all_iff.mpr hnonzero
  filter_upwards [gaussMeasure_unit_ae, hnotOne, hnonzeroAll]
    with x hx hxone hxnonzero
  exact ⟨⟨hx.1, lt_of_le_of_ne hx.2 hxone⟩, hxnonzero⟩

end

end Erdos1002

end

-- Erdos1002.GaussDenominatorMaximal
section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos1002

noncomputable section

theorem gaussRoofMean_pos : 0 < gaussRoofMean := by
  rw [gaussRoofMean_eq_pi_sq_div_log_two]
  positivity

theorem measurable_gaussPrefixDenominator (n : ℕ) :
    Measurable (gaussPrefixDenominator n) := by
  letI : MeasurableSpace (PositiveDigitWord n) := ⊤
  have hselected : Measurable (selectedGaussPrefixWord n) :=
    measurable_selectedGaussPrefixWord n
  have hterminal : Measurable
      (fun w : PositiveDigitWord n => cfTerminalDenominator w.1) :=
    measurable_of_countable _
  exact hterminal.comp hselected

theorem uniform01Measure_eq_gaussMeasure_withDensity :
    uniform01Measure =
      gaussMeasure.withDensity lebesgueOverGaussDensity := by
  calc
    uniform01Measure = volume.restrict (Ioo (0 : ℝ) 1) := rfl
    _ = volume.restrict (Ioc (0 : ℝ) 1) :=
      restrict_Ioo_eq_restrict_Ioc
    _ = gaussMeasure.withDensity lebesgueOverGaussDensity :=
      gaussMeasure_withDensity_lebesgueOverGaussDensity.symm

theorem uniform01Measure_le_gaussMeasure
    {s : Set ℝ} (hs : MeasurableSet s) :
    uniform01Measure s ≤
      ENNReal.ofReal (2 * Real.log 2) * gaussMeasure s := by
  rw [uniform01Measure_eq_gaussMeasure_withDensity,
    withDensity_apply _ hs]
  calc
    (∫⁻ x in s, lebesgueOverGaussDensity x ∂gaussMeasure) ≤
        ∫⁻ _x in s, ENNReal.ofReal (2 * Real.log 2)
          ∂gaussMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae gaussMeasure_unit_ae] with x hx
      unfold lebesgueOverGaussDensity
      exact ENNReal.ofReal_le_ofReal
        (lebesgueOverGaussDensityReal_bounds
          (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1.le, hx.2⟩)).2
    _ = ENNReal.ofReal (2 * Real.log 2) * gaussMeasure s :=
      setLIntegral_const s _

theorem uniform01MeasureReal_le_gaussMeasureReal
    {s : Set ℝ} (hs : MeasurableSet s) :
    uniform01Measure.real s ≤
      (2 * Real.log 2) * gaussMeasure.real s := by
  have h := uniform01Measure_le_gaussMeasure hs
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top gaussMeasure s)) h
  have hc0 : 0 ≤ 2 * Real.log 2 := by positivity
  simpa only [measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc0] using hreal

end

end Erdos1002

end

-- Erdos1002.EuclideanStopping
section

open Filter MeasureTheory Set
open scoped Topology

namespace Erdos1002

noncomputable section

def euclideanStop (N : ℕ) (x : ℝ) : ℕ := sInf {j | euclideanLength N x j = 0}

end

end Erdos1002

end

-- Erdos1002.GaussMeasureUniformBound
section

open MeasureTheory Set
open scoped ENNReal

namespace Erdos1002

noncomputable section

theorem gaussMeasure_le_inv_log_two_mul_uniform01Measure
    {s : Set ℝ} (hs : MeasurableSet s) :
    gaussMeasure s ≤
      ENNReal.ofReal (1 / Real.log 2) * uniform01Measure s := by
  have huniform :
      uniform01Measure = volume.restrict (Ioc (0 : ℝ) 1) := by
    calc
      uniform01Measure = volume.restrict (Ioo (0 : ℝ) 1) := rfl
      _ = volume.restrict (Ioc (0 : ℝ) 1) :=
        restrict_Ioo_eq_restrict_Ioc
  have hgauss :
      gaussMeasure =
        (volume.restrict (Ioc (0 : ℝ) 1)).withDensity
          gaussDensityCore := by
    rw [gaussMeasure_eq_volume_withDensity]
    exact
      MeasureTheory.withDensity_indicator
        measurableSet_Ioc gaussDensityCore
  rw [hgauss, MeasureTheory.withDensity_apply _ hs, huniform]
  calc
    (∫⁻ x in s, gaussDensityCore x
        ∂volume.restrict (Ioc (0 : ℝ) 1)) ≤
        ∫⁻ _x in s, ENNReal.ofReal (1 / Real.log 2)
          ∂volume.restrict (Ioc (0 : ℝ) 1) := by
      apply lintegral_mono_ae
      filter_upwards
        [ae_restrict_of_ae
          (ae_restrict_mem (μ := volume) measurableSet_Ioc)] with x hx
      unfold gaussDensityCore
      apply ENNReal.ofReal_le_ofReal
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hden : 0 < Real.log 2 * (1 + x) := by
        exact mul_pos hlog (by linarith [hx.1])
      unfold gaussDensityReal
      apply (div_le_div_iff_of_pos_left one_pos hden hlog).2
      nlinarith [hx.1]
    _ = ENNReal.ofReal (1 / Real.log 2) *
        (volume.restrict (Ioc (0 : ℝ) 1)) s :=
      setLIntegral_const s _

end

end Erdos1002

end

-- Erdos1002.EuclideanRoofConcentration
section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Erdos1002

noncomputable section

private abbrev roof (x : ℝ) := -Real.log x

private theorem roof_nonneg_ae : ∀ᵐ x ∂gaussMeasure, 0 ≤ roof x :=
  gaussMeasure_unit_ae.mono fun _ hx ↦ neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)

theorem memLp_two_gaussRoof : MemLp (fun x : ℝ ↦ -Real.log x) 2 gaussMeasure := by
  apply (memLp_two_iff_integrable_sq Real.measurable_log.neg.aestronglyMeasurable).2
  have hle : gaussMeasure ≤ ENNReal.ofReal (1 / Real.log 2) • uniform01Measure :=
    Measure.le_iff.mpr fun _ hs ↦ gaussMeasure_le_inv_log_two_mul_uniform01Measure hs
  apply Integrable.mono_measure _ hle
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  rw [uniform01Measure, restrict_Ioo_eq_restrict_Ioc]
  have hr : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2) : ℝ)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  apply (hr.const_mul 16).mono' ((Real.measurable_log.neg.pow_const 2).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  have h := Real.log_le_rpow_div (inv_nonneg.mpr hx.1.le) (by norm_num : (0 : ℝ) < 1/4)
  rw [Real.log_inv, Real.inv_rpow hx.1.le, ← Real.rpow_neg hx.1.le] at h
  have h0 := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    (-Real.log x) ^ 2 ≤ (x ^ (-(1/4) : ℝ) / (1/4)) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = 16 * x ^ (-(1/2) : ℝ) := by
      rw [div_pow, ← Real.rpow_mul_natCast hx.1.le]
      norm_num
      ring

private theorem memLp_roof_orbit (i : ℕ) : MemLp (fun x ↦ roof (gaussOrbit i x)) 2 gaussMeasure :=
  memLp_two_gaussRoof.comp_measurePreserving (measurePreserving_gaussOrbit i)

private theorem transfer_roof {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussTransferENN (fun x ↦ ENNReal.ofReal (roof x)) y = ENNReal.ofReal (euclideanLogDrift y) := by
  unfold gaussTransferENN euclideanLogDrift
  have hterm (n : ℕ) : 0 ≤ gaussBranchRatio (n+1) y * Real.log (((n+1 : ℕ) : ℝ) + y) := by
    apply mul_nonneg (gaussBranchRatio_pos (by omega) hy).le (Real.log_nonneg ?_)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n, hy.1]
  rw [ENNReal.ofReal_tsum_of_nonneg hterm (summable_euclideanLogDrift hy)]
  apply tsum_congr
  intro n
  simp only [roof, gaussInverseBranch, one_div, Real.log_inv, neg_neg,
    ENNReal.ofReal_mul (gaussBranchRatio_pos (Nat.succ_pos n) hy).le]

private theorem integral_roof_mul_next {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x, roof x * g (gaussOrbit 1 x) ∂gaussMeasure) =
      ∫ x, euclideanLogDrift x * g x ∂gaussMeasure := by
  let f := fun x ↦ ENNReal.ofReal (roof x)
  let d := fun x ↦ ENNReal.ofReal (euclideanLogDrift x)
  have hf : Measurable f := Real.measurable_log.neg.ennreal_ofReal
  have hd : Measurable d := measurable_euclideanLogDrift.ennreal_ofReal
  have hmap : Measure.map (gaussOrbit 1) (gaussMeasure.withDensity f) = gaussMeasure.withDensity d := by
    rw [map_gaussOrbit_withDensity_eq_gaussTransferENN_iterate hf]
    apply withDensity_congr_ae
    filter_upwards [gaussMeasure_unit_ae] with y hy using transfer_roof ⟨hy.1.le,hy.2⟩
  calc
    _ = ∫ x, g (gaussOrbit 1 x) ∂gaussMeasure.withDensity f := by
      rw [integral_withDensity_eq_integral_toReal_smul hf (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [roof_nonneg_ae] with x hx
      simp only [f, ENNReal.toReal_ofReal hx, smul_eq_mul]
    _ = ∫ x, g x ∂gaussMeasure.withDensity d := by
      rw [← hmap, integral_map (measurable_gaussOrbit 1).aemeasurable hg.aestronglyMeasurable]
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul hd (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [gaussMeasure_unit_ae] with x hx
      simp only [d, ENNReal.toReal_ofReal (euclideanLogDrift_nonneg ⟨hx.1.le,hx.2⟩), smul_eq_mul]

private theorem roof_product_le (k : ℕ) :
    (∫ x, roof x * roof (gaussOrbit (k + 1) x) ∂gaussMeasure) ≤
      (gaussRoofMean + gaussTransferRate ^ k * euclideanLogDriftBound) * gaussRoofMean := by
  let g := fun x ↦ roof (gaussOrbit k x)
  have hstep := integral_roof_mul_next (g := g) (Real.measurable_log.neg.comp (measurable_gaussOrbit k))
  have ht := integral_mul_comp_gaussOrbit_eq_gaussTransfer_iterate (g := roof)
    measurable_euclideanLogDrift Real.measurable_log.neg euclideanLogDrift_nonneg euclideanLogDrift_le k
  let B := gaussRoofMean + gaussTransferRate ^ k * euclideanLogDriftBound
  calc
    _ = ∫ x, euclideanLogDrift x * g x ∂gaussMeasure := by
      simpa only [g, ← gaussOrbit_add_apply_right, Nat.add_comm 1 k] using hstep
    _ = ∫ x, (gaussTransfer^[k]) euclideanLogDrift x * roof x ∂gaussMeasure := ht
    _ ≤ ∫ x, B * roof x ∂gaussMeasure := by
      refine integral_mono_of_nonneg ?_ (integrable_neg_log_gaussMeasure.const_mul B) ?_
      · filter_upwards [roof_nonneg_ae, gaussMeasure_unit_ae] with x hx hu using
          mul_nonneg ((gaussTransfer_iterate_unit_bounds euclideanLogDrift_nonneg euclideanLogDrift_le k).1
            ⟨hu.1.le,hu.2⟩) hx
      · filter_upwards [roof_nonneg_ae, gaussMeasure_unit_ae] with x hx hu
        apply mul_le_mul_of_nonneg_right _ hx
        have h := abs_gaussTransfer_iterate_sub_integral_le euclideanLogDriftBound_nonneg
          measurable_euclideanLogDrift euclideanLogDrift_nonneg euclideanLogDrift_le
          euclideanLogDrift_lipschitz k ⟨hu.1.le,hu.2⟩
        rw [integral_euclideanLogDrift, abs_le] at h
        dsimp [B, gaussTransferRate]
        linarith [h.2]
    _ = _ := integral_const_mul ..

def gaussRoofCovarianceBound : ℝ :=
  (∫ x : ℝ, (-Real.log x) ^ 2 ∂gaussMeasure) + 2 * euclideanLogDriftBound * gaussRoofMean

private theorem moment_nonneg : 0 ≤ ∫ x : ℝ, (roof x) ^ 2 ∂gaussMeasure :=
  integral_nonneg fun _ ↦ sq_nonneg _

private theorem covarianceBound_nonneg : 0 ≤ gaussRoofCovarianceBound := by
  unfold gaussRoofCovarianceBound
  positivity [moment_nonneg, euclideanLogDriftBound_nonneg, gaussRoofMean_nonneg]

private theorem roof_covariance_ordered {i j : ℕ} (hij : i ≤ j) :
    cov[(fun x ↦ roof (gaussOrbit i x)), (fun x ↦ roof (gaussOrbit j x)); gaussMeasure] ≤
      gaussTransferRate ^ natSymmetricLag i j * gaussRoofCovarianceBound := by
  rw [covariance_eq_sub (memLp_roof_orbit i) (memLp_roof_orbit j)]
  simp only [Pi.mul_apply, integral_comp_gaussOrbit roof Real.measurable_log.neg,
    natSymmetricLag_eq_sub_of_le hij]
  rw [integral_mul_two_gaussOrbits_eq_lag (f := roof) Real.measurable_log.neg hij]
  change (∫ x, roof x * roof (gaussOrbit (j-i) x) ∂gaussMeasure) - gaussRoofMean * gaussRoofMean ≤ _
  cases hk : j-i with
  | zero =>
    simp only [gaussOrbit_zero, pow_zero, one_mul, ← sq]
    unfold gaussRoofCovarianceBound
    have h := mul_nonneg euclideanLogDriftBound_nonneg gaussRoofMean_nonneg
    dsimp only [roof]
    nlinarith [sq_nonneg gaussRoofMean]
  | succ k =>
    have h := roof_product_le k
    have hr : 0 ≤ gaussTransferRate ^ k := pow_nonneg (by norm_num [gaussTransferRate]) _
    have hK := mul_nonneg euclideanLogDriftBound_nonneg gaussRoofMean_nonneg
    have hc : euclideanLogDriftBound * gaussRoofMean ≤ gaussTransferRate * gaussRoofCovarianceBound := by
      unfold gaussTransferRate gaussRoofCovarianceBound
      nlinarith [moment_nonneg]
    rw [pow_succ, mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hc hr]

theorem variance_gaussRoofSum_le (j : ℕ) :
    Var[gaussRoofSum j; gaussMeasure] ≤ j * (1093 / 13 : ℝ) * gaussRoofCovarianceBound := by
  unfold gaussRoofSum
  rw [variance_fun_sum' (fun i _ ↦ memLp_roof_orbit i)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (gaussGeometricDoubleSum_le j) covarianceBound_nonneg)
  unfold gaussGeometricDoubleSum
  simp_rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  rcases le_total a b with h | h
  · exact roof_covariance_ordered h
  · rw [covariance_comm, natSymmetricLag_comm]
    exact roof_covariance_ordered h

theorem gaussRoofSum_deviation_le (j : ℕ) {u : ℝ} (hu : 0 < u) :
    gaussMeasure.real {x | u ≤ |gaussRoofSum j x - j * gaussRoofMean|} ≤
      j * (1093 / 13 : ℝ) * gaussRoofCovarianceBound / u ^ 2 := by
  have hmem : MemLp (gaussRoofSum j) 2 gaussMeasure :=
    memLp_finsetSum _ fun i _ ↦ memLp_roof_orbit i
  have hmean : (∫ x, gaussRoofSum j x ∂gaussMeasure) = j * gaussRoofMean := by
    unfold gaussRoofSum
    rw [integral_finsetSum _ (fun i _ ↦ (memLp_roof_orbit i).integrable (by norm_num))]
    simp only [integral_comp_gaussOrbit roof Real.measurable_log.neg, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, gaussRoofMean, roof]
  have hc := meas_ge_le_variance_div_sq hmem hu
  rw [hmean] at hc
  apply le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
  exact div_le_div_of_nonneg_right (variance_gaussRoofSum_le j) (sq_nonneg _)

private theorem stopping_roof_bracket {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hi : Irrational x) (j : ℕ) :
    (euclideanStop N x ≤ j → Real.log N - Real.log 4 < gaussRoofSum j x) ∧
    (j < euclideanStop N x → gaussRoofSum j x ≤ Real.log N) := by
  have hp : 0 < gaussOrbitProduct j x :=
    Finset.prod_pos fun k _ ↦ (gaussOrbit_mem_Ioo_of_irrational hx hi k).1
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : gaussRoofSum j x = -Real.log (gaussOrbitProduct j x) := by
    rw [gaussOrbitProduct, Real.log_prod (fun k _ ↦ (irrational_gaussOrbit hi k).ne_zero)]
    simp [gaussRoofSum]
  have hr := euclideanRounding_bounds N hx hi j
  change 0 ≤ (N : ℝ) * gaussOrbitProduct j x - euclideanLength N x j ∧
    (N : ℝ) * gaussOrbitProduct j x - euclideanLength N x j < 4 at hr
  rw [hs]
  constructor
  · intro hj
    have hstop : euclideanLength N x (euclideanStop N x) = 0 :=
      Nat.sInf_mem (s := {k | euclideanLength N x k = 0})
        ⟨_, euclideanLength_vanishes N hx hi (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)⟩
    have hz : euclideanLength N x j = 0 := by
      clear hp hr hs
      induction j, hj using Nat.le_induction with
      | base => exact hstop
      | succ k _ ih => simp [euclideanLength, ih]
    rw [hz, Nat.cast_zero, sub_zero] at hr
    have hlog := Real.log_lt_log (mul_pos hn hp) hr.2
    rw [Real.log_mul hn.ne' hp.ne'] at hlog
    linarith
  · intro hj
    have hlen : 0 < euclideanLength N x j := Nat.pos_of_ne_zero fun hz ↦
      (Nat.not_le_of_lt hj) (Nat.sInf_le (s := {k | euclideanLength N x k = 0}) hz)
    have h1 : (1 : ℝ) ≤ euclideanLength N x j := by exact_mod_cast hlen
    have hlog := Real.log_nonneg (show 1 ≤ (N : ℝ) * gaussOrbitProduct j x by linarith [hr.1])
    rw [Real.log_mul hn.ne' hp.ne'] at hlog
    linarith

theorem euclideanStop_window_probability_le {N a b : ℕ} (hN : 0 < N) {u : ℝ} (hu : 0 < u)
    (ha : a * gaussRoofMean + u ≤ Real.log N - Real.log 4)
    (hb : Real.log N + u ≤ b * gaussRoofMean) :
    uniform01Measure.real {x | euclideanStop N x ≤ a ∨ b < euclideanStop N x} ≤
      (2 * Real.log 2) * ((a : ℝ) + b) * (1093 / 13 : ℝ) * gaussRoofCovarianceBound / u ^ 2 := by
  let E (k : ℕ) := {x | u ≤ |gaussRoofSum k x - k * gaussRoofMean|}
  have hm (k : ℕ) : MeasurableSet (E k) := by
    apply measurableSet_le measurable_const
    apply Measurable.abs
    apply Measurable.sub_const
    exact Finset.measurable_fun_sum _ fun i _ ↦ Real.measurable_log.neg.comp (measurable_gaussOrbit i)
  have hsub : {x | euclideanStop N x ≤ a ∨ b < euclideanStop N x} ≤ᵐ[uniform01Measure] E a ∪ E b := by
    have hunit : ∀ᵐ x ∂uniform01Measure, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    have hirr : ∀ᵐ x ∂uniform01Measure, Irrational x := by
      change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), x ∉ range ((↑) : ℚ → ℝ)
      exact (countable_range ((↑) : ℚ → ℝ)).ae_notMem _
    filter_upwards [hunit, hirr] with x hx hi
    rintro (he | hl)
    · left
      change u ≤ |gaussRoofSum a x - a * gaussRoofMean|
      apply le_trans _ (le_abs_self _)
      linarith [(stopping_roof_bracket hN hx hi a).1 he]
    · right
      change u ≤ |gaussRoofSum b x - b * gaussRoofMean|
      apply le_trans _ (neg_le_abs _)
      linarith [(stopping_roof_bracket hN hx hi b).2 hl]
  calc
    _ ≤ uniform01Measure.real (E a ∪ E b) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ (2 * Real.log 2) * gaussMeasure.real (E a ∪ E b) :=
      uniform01MeasureReal_le_gaussMeasureReal ((hm a).union (hm b))
    _ ≤ (2 * Real.log 2) * (a * (1093 / 13 : ℝ) * gaussRoofCovarianceBound / u ^ 2 +
        b * (1093 / 13 : ℝ) * gaussRoofCovarianceBound / u ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (measureReal_union_le _ _).trans (add_le_add (gaussRoofSum_deviation_le a hu)
        (gaussRoofSum_deviation_le b hu))
    _ = _ := by ring

theorem euclideanStop_deviation_probability_le {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : 0 < u)
    (hlarge : max gaussRoofMean (Real.log 4) < u) (hsize : 2 * u ≤ Real.log N)
    (hone : 1 ≤ Real.log N) :
    uniform01Measure.real {x | 2 * u ≤ |(euclideanStop N x : ℝ) * gaussRoofMean - Real.log N|} ≤
      ((2 * Real.log 2) * (3 / gaussRoofMean + 1) * (1093 / 13 : ℝ) * gaussRoofCovarianceBound) *
        (Real.log N / u ^ 2) := by
  let L := Real.log (N : ℝ)
  let m := gaussRoofMean
  let a := ⌊(L - Real.log 4 - u) / m⌋₊
  let b := ⌈(L + u) / m⌉₊
  have hm : 0 < m := gaussRoofMean_pos
  have hu₁ := (le_max_left _ _).trans_lt hlarge
  have hu₂ := (le_max_right _ _).trans_lt hlarge
  change 2 * u ≤ L at hsize
  change 1 ≤ L at hone
  have hlo : 0 ≤ (L - Real.log 4 - u) / m := div_nonneg (by linarith) hm.le
  have hhi : 0 ≤ (L + u) / m := div_nonneg (by linarith) hm.le
  have ha := Nat.floor_le hlo
  have hb := Nat.le_ceil ((L + u) / m)
  have hb' := Nat.ceil_lt_add_one hhi
  change (a : ℝ) ≤ _ at ha
  change _ ≤ (b : ℝ) at hb
  change (b : ℝ) < _ at hb'
  have hw := euclideanStop_window_probability_le (a := a) (b := b) hN hu
    (by change a * m + u ≤ L - Real.log 4; linarith [(le_div_iff₀ hm).mp ha])
    (by change L + u ≤ b * m; exact (div_le_iff₀ hm).mp hb)
  have hsum : (a : ℝ) + b ≤ (3 / m + 1) * L := by
    calc
      _ ≤ (L - Real.log 4 - u) / m + ((L + u) / m + 1) := add_le_add ha hb'.le
      _ ≤ (2 * L) / m + 1 := by
        rw [← add_assoc, ← add_div]
        gcongr
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
      _ ≤ (3 / m + 1) * L := by
        field_simp [hm.ne']
        nlinarith [mul_nonneg (sub_nonneg.mpr hone) hm.le]
  apply le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (t :=
    {x | euclideanStop N x ≤ a ∨ b < euclideanStop N x}) ?_))
  · apply hw.trans
    calc
      _ ≤ (2 * Real.log 2) * ((3 / m + 1) * L) * (1093 / 13 : ℝ) * gaussRoofCovarianceBound / u ^ 2 := by
        gcongr
        exact covarianceBound_nonneg
      _ = _ := by dsimp [m,L]; ring
  · intro x hx
    change 2 * u ≤ |(euclideanStop N x : ℝ) * m - L| at hx
    rcases le_abs.mp hx with h | h
    · right
      have h' : (b : ℝ) < euclideanStop N x := by
        apply hb'.trans_le
        rw [div_add_one hm.ne', div_le_iff₀ hm]
        change m < u at hu₁
        linarith
      exact_mod_cast h'
    · left
      apply Nat.le_floor
      apply (le_div_iff₀ hm).2
      linarith

theorem tendsto_euclideanStop_power_window {θ : ℝ} (hθ : 1 / 2 < θ) (hθ' : θ < 1) :
    Tendsto (fun N : ℕ ↦ uniform01Measure.real
      {x | 2 * (Real.log N) ^ θ ≤ |(euclideanStop N x : ℝ) * gaussRoofMean - Real.log N|})
      atTop (𝓝 0) := by
  let L := fun N : ℕ ↦ Real.log (N : ℝ)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (show 0 < θ by linarith)).comp hL
  have hrel := (tendsto_rpow_neg_atTop (show 0 < 1 - θ by linarith)).comp hL
  have hprob := (tendsto_rpow_neg_atTop (show 0 < 2 * θ - 1 by linarith)).comp hL
  let C := (2 * Real.log 2) * (3 / gaussRoofMean + 1) * (1093 / 13 : ℝ) * gaussRoofCovarianceBound
  have hbound : Tendsto (fun N ↦ C * (L N) ^ (-(2 * θ - 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using hprob.const_mul C
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ hbound
  filter_upwards [eventually_ge_atTop 1, hL.eventually_ge_atTop 1,
    hpow.eventually_gt_atTop (max gaussRoofMean (Real.log 4)),
    hrel.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN h1 hbig hsmall
  have hp : 0 < L N := by linarith
  change max gaussRoofMean (Real.log 4) < (L N) ^ θ at hbig
  change (L N) ^ (-(1 - θ)) < 1/2 at hsmall
  rw [show -(1 - θ) = θ - 1 by ring, Real.rpow_sub hp, Real.rpow_one, div_lt_iff₀ hp] at hsmall
  apply (euclideanStop_deviation_probability_le (u := (L N) ^ θ) hN (Real.rpow_pos_of_pos hp _)
    hbig (by linarith) h1).trans_eq
  change C * (L N / ((L N) ^ θ) ^ 2) = _
  congr 1
  rw [← Real.rpow_mul_natCast hp.le, show -(2 * θ - 1) = 1 - θ * (2 : ℕ) by push_cast; ring,
    Real.rpow_sub hp, Real.rpow_one]

end
end Erdos1002

end

-- Erdos1002.EuclideanEndpointDeletion
section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Interval

namespace Erdos1002

noncomputable section

def euclideanTrimDepth (N : ℕ) : ℕ := ⌈(Real.log N) ^ (3 / 4 : ℝ)⌉₊

def euclideanBulkIndices (N : ℕ) : Finset ℕ :=
  Finset.Ico (euclideanTrimDepth N) (⌊Real.log N / gaussRoofMean⌋₊ - euclideanTrimDepth N)

def euclideanBulkSum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ euclideanBulkIndices N, (-1 : ℝ) ^ j * euclideanTerm N x j

private def cap (L y : ℝ) : ℝ := (max y L⁻¹)⁻¹

private theorem cap_pos {L : ℝ} (hp : 0 < L) (x : ℝ) : 0 < cap L x :=
  inv_pos.mpr ((inv_pos.mpr hp).trans_le (le_max_right ..))

private theorem cap_cont {L : ℝ} (hp : 0 < L) : Continuous (cap L) :=
  (continuous_id.max continuous_const).inv₀ fun _ ↦
    ne_of_gt ((inv_pos.mpr hp).trans_le (le_max_right ..))

private theorem cap_int {L : ℝ} (hp : 0 < L) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (cap L) μ := by
  apply Integrable.of_bound (cap_cont hp).measurable.aestronglyMeasurable L
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (cap_pos hp x)]
  exact (inv_anti₀ (inv_pos.mpr hp) (le_max_right x L⁻¹)).trans_eq (inv_inv L)

private theorem cap_uniform_integral {L : ℝ} (hL : 1 ≤ L) :
    (∫ x, cap L x ∂uniform01Measure) = 1 + Real.log L := by
  have hp : 0 < L := by linarith
  have ha := inv_pos.mpr hp
  have hb : L⁻¹ ≤ 1 := (inv_le_one₀ hp).2 hL
  have hc := cap_cont hp
  rw [uniform01Measure, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 L⁻¹) (hc.intervalIntegrable L⁻¹ 1)]
  have hleft : (∫ x in 0..L⁻¹, cap L x) = ∫ _x in 0..L⁻¹, L := by
    apply intervalIntegral.integral_congr_Ioo_of_le ha.le
    intro x hx
    simp only [cap, max_eq_right hx.2.le, inv_inv]
  have hright : (∫ x in L⁻¹..1, cap L x) = ∫ x : ℝ in L⁻¹..1, x⁻¹ := by
    apply intervalIntegral.integral_congr_Ioo_of_le hb
    intro x hx
    simp only [cap, max_eq_left hx.1.le]
  rw [hleft, hright, intervalIntegral.integral_const, integral_inv_of_pos ha one_pos]
  simp [hp.ne']

private theorem cap_gauss_integral {L : ℝ} (hL : 1 ≤ L) :
    (∫ x, cap L x ∂gaussMeasure) ≤ (1 / Real.log 2) * (1 + Real.log L) := by
  have hp : 0 < L := by linarith
  have hle : gaussMeasure ≤ ENNReal.ofReal (1 / Real.log 2) • uniform01Measure :=
    Measure.le_iff.mpr fun _ hs ↦ gaussMeasure_le_inv_log_two_mul_uniform01Measure hs
  have h := integral_mono_measure hle (Eventually.of_forall fun x ↦ (cap_pos hp x).le)
    ((cap_int hp uniform01Measure).smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, cap_uniform_integral hL] at h

private def capSum (s : Finset ℕ) (L x : ℝ) := ∑ j ∈ s, cap L (gaussOrbit j x)

private theorem capSum_probability {L t : ℝ} (hL : 1 ≤ L) (ht : 0 < t) (s : Finset ℕ) :
    uniform01Measure.real {x | t ≤ capSum s L x} ≤ 2 * s.card * (1 + Real.log L) / t := by
  have hp : 0 < L := by linarith
  have hm : Measurable (capSum s L) := Finset.measurable_fun_sum _ fun j _ ↦
    (cap_cont hp).measurable.comp (measurable_gaussOrbit j)
  have hi (j : ℕ) : Integrable (fun x ↦ cap L (gaussOrbit j x)) gaussMeasure :=
    (measurePreserving_gaussOrbit j).integrable_comp_of_integrable (cap_int hp gaussMeasure)
  have h := gaussMeasureReal_ge_le_integral_div hm (integrable_finsetSum _ fun j _ ↦ hi j)
    (Eventually.of_forall fun x ↦ Finset.sum_nonneg fun j _ ↦ (cap_pos hp (gaussOrbit j x)).le) ht
  have he : (∫ x, capSum s L x ∂gaussMeasure) = s.card * ∫ x, cap L x ∂gaussMeasure := by
    unfold capSum
    rw [integral_finsetSum _ fun j _ ↦ hi j]
    simp only [integral_comp_gaussOrbit (cap L) (cap_cont hp).measurable, Finset.sum_const, nsmul_eq_mul]
  rw [he] at h
  apply (uniform01MeasureReal_le_gaussMeasureReal (measurableSet_le measurable_const hm)).trans
  calc
    _ ≤ (2 * Real.log 2) * (s.card * ((1 / Real.log 2) * (1 + Real.log L)) / t) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cap_gauss_integral hL)
        (Nat.cast_nonneg _)) ht.le)
    _ = _ := by field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0 : ℝ) < 2) (by norm_num)]

private theorem term_le_reciprocal (N j : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hi : Irrational x) :
    |(-1 : ℝ) ^ j * euclideanTerm N x j| ≤ (gaussOrbit j x)⁻¹ := by
  let y := gaussOrbit j x
  let u := Int.fract ((euclideanLength N x j : ℝ) * y)
  have hy : y ∈ Ioo (0 : ℝ) 1 := gaussOrbit_mem_Ioo_of_irrational hx hi j
  have hu : 0 ≤ u := Int.fract_nonneg _
  have hu' : u < 1 := Int.fract_lt_one _
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  change |u * (1-u) / (2*y) - u/2| ≤ y⁻¹
  rw [abs_le]
  have hi' : 1 ≤ y⁻¹ := (one_le_inv₀ hy.1).2 hy.2.le
  constructor
  · have h : 0 ≤ u * (1-u) / (2*y) := div_nonneg (mul_nonneg hu (by linarith)) (by linarith [hy.1])
    linarith
  · apply (sub_le_self _ (by linarith : 0 ≤ u/2)).trans
    rw [div_le_iff₀ (by linarith [hy.1] : 0 < 2*y)]
    field_simp [hy.1.ne']
    nlinarith [sq_nonneg u]

private def upperMargin : ℕ := ⌈2 / gaussRoofMean⌉₊

private def upperDepth (N : ℕ) := ⌊Real.log N / gaussRoofMean⌋₊ + upperMargin * euclideanTrimDepth N + 1

private def ends (N : ℕ) := Finset.range (upperDepth N) \ euclideanBulkIndices N

private theorem bulk_subset (N : ℕ) : euclideanBulkIndices N ⊆ Finset.range (upperDepth N) := by
  intro j hj
  have h := (Finset.mem_Ico.mp hj).2
  apply Finset.mem_range.mpr
  unfold upperDepth
  omega

private theorem card_ends_le (N : ℕ) (hH : 1 ≤ euclideanTrimDepth N) :
    (ends N).card ≤ (3 + upperMargin) * euclideanTrimDepth N := by
  rw [ends, Finset.card_sdiff_of_subset (bulk_subset N), Finset.card_range, euclideanBulkIndices,
    Nat.card_Ico, upperDepth, Nat.add_mul]
  omega

private theorem stop_le_upper (N : ℕ) {x : ℝ}
    (h : |(euclideanStop N x : ℝ) * gaussRoofMean - Real.log N| < 2 * (Real.log N) ^ (3 / 4 : ℝ)) :
    euclideanStop N x ≤ upperDepth N := by
  let m := gaussRoofMean
  have hm : 0 < m := gaussRoofMean_pos
  have hw := Nat.le_ceil ((Real.log N) ^ (3 / 4 : ℝ))
  have hM := Nat.le_ceil (2 / m)
  have hJ := Nat.lt_floor_add_one (Real.log N / m)
  have hrel : 2 ≤ (upperMargin : ℝ) * m := (div_le_iff₀ hm).mp hM
  change _ ≤ (euclideanTrimDepth N : ℝ) at hw
  have he := (abs_lt.mp h).2
  change (euclideanStop N x : ℝ) * m - Real.log N < _ at he
  have ht : (euclideanStop N x : ℝ) ≤ (upperDepth N : ℝ) := by
    unfold upperDepth
    push_cast
    change (euclideanStop N x : ℝ) ≤ (⌊Real.log N / m⌋₊ : ℝ) + upperMargin * (euclideanTrimDepth N : ℝ) + 1
    by_contra! hcontra
    nlinarith [mul_lt_mul_of_pos_right hcontra hm, (div_lt_iff₀ hm).mp hJ,
      mul_le_mul_of_nonneg_right hrel (Nat.cast_nonneg (α := ℝ) (euclideanTrimDepth N))]
  exact_mod_cast ht

private theorem difference_eq_ends (N : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hi : Irrational x)
    (hstop : euclideanStop N x ≤ upperDepth N) :
    rotationSum N x - euclideanBulkSum N x = ∑ j ∈ ends N, (-1 : ℝ)^j * euclideanTerm N x j := by
  have hzero : euclideanLength N x (euclideanStop N x) = 0 :=
    Nat.sInf_mem (s := {k | euclideanLength N x k = 0})
      ⟨_, euclideanLength_vanishes N hx hi (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)⟩
  have hz (k : ℕ) (hk : euclideanStop N x ≤ k) : euclideanLength N x k = 0 := by
    induction k, hk using Nat.le_induction with
    | base => exact hzero
    | succ k _ ih => simp [euclideanLength, ih]
  rw [rotationSum_euclidean_prefix N hx hi (upperDepth N), hz _ hstop]
  simp only [rotationSum, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, mul_zero, add_zero]
  apply sub_eq_iff_eq_add.mpr
  exact (Finset.sum_sdiff (f := fun j ↦ (-1 : ℝ)^j * euclideanTerm N x j) (bulk_subset N)).symm

private theorem ends_exceed {N : ℕ} {x L t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hi : Irrational x)
    (hstop : euclideanStop N x ≤ upperDepth N) (hL : 0 < L) (ht : t ≤ L)
    (hdev : t ≤ |rotationSum N x - euclideanBulkSum N x|) : t ≤ capSum (ends N) L x := by
  by_cases hbig : ∃ j ∈ ends N, gaussOrbit j x ≤ L⁻¹
  · obtain ⟨j,hj,hy⟩ := hbig
    have he : cap L (gaussOrbit j x) = L := by simp [cap, max_eq_right hy]
    have hsum := Finset.single_le_sum (f := fun i ↦ cap L (gaussOrbit i x))
      (fun i _ ↦ (cap_pos hL _).le) hj
    rw [he] at hsum
    exact ht.trans hsum
  · rw [difference_eq_ends N hx hi hstop] at hdev
    apply hdev.trans ((Finset.abs_sum_le_sum_abs ..).trans ?_)
    apply Finset.sum_le_sum
    intro j hj
    have hy := lt_of_not_ge (fun hy ↦ hbig ⟨j,hj,hy⟩)
    simpa only [cap, max_eq_left hy.le] using term_le_reciprocal N j hx hi

theorem euclideanEndpointDeletion_probability_le (N : ℕ) (hL : 1 ≤ Real.log N)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    uniform01Measure.real {x | ε ≤ |(rotationSum N x - euclideanBulkSum N x) / Real.log N|} ≤
      uniform01Measure.real {x | 2 * (Real.log N) ^ (3 / 4 : ℝ) ≤
        |(euclideanStop N x : ℝ) * gaussRoofMean - Real.log N|} +
      2 * (3 + (⌈2 / gaussRoofMean⌉₊ : ℝ)) * euclideanTrimDepth N * (1 + Real.log (Real.log N)) /
        (ε * Real.log N) := by
  let L := Real.log (N : ℝ)
  have hp : 0 < L := by dsimp [L]; linarith
  let A := {x | 2 * L ^ (3 / 4 : ℝ) ≤ |(euclideanStop N x : ℝ) * gaussRoofMean - L|}
  let B := {x | ε * L ≤ capSum (ends N) L x}
  have hsub : {x | ε ≤ |(rotationSum N x - euclideanBulkSum N x) / L|} ≤ᵐ[uniform01Measure] A ∪ B := by
    have hunit : ∀ᵐ x ∂uniform01Measure, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    have hirr : ∀ᵐ x ∂uniform01Measure, Irrational x := by
      change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), x ∉ range ((↑) : ℚ → ℝ)
      exact (countable_range ((↑) : ℚ → ℝ)).ae_notMem _
    filter_upwards [hunit, hirr] with x hx hi
    intro hdev
    by_cases h : x ∈ A
    · exact Or.inl h
    · right
      apply ends_exceed hx hi (stop_le_upper N (lt_of_not_ge h)) hp (by simpa using mul_le_mul_of_nonneg_right hε' hp.le)
      change ε ≤ |(rotationSum N x - euclideanBulkSum N x) / L| at hdev
      rwa [abs_div, abs_of_pos hp, le_div_iff₀ hp] at hdev
  have hH : 1 ≤ euclideanTrimDepth N := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hp _)
  have hc : ((ends N).card : ℝ) ≤ (3 + (upperMargin : ℝ)) * euclideanTrimDepth N := by
    exact_mod_cast card_ends_le N hH
  calc
    _ ≤ uniform01Measure.real (A ∪ B) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ uniform01Measure.real A + uniform01Measure.real B := measureReal_union_le _ _
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply (capSum_probability hL (mul_pos hε hp) (ends N)).trans
      change _ ≤ 2 * (3 + (upperMargin : ℝ)) * euclideanTrimDepth N * (1 + Real.log L) / (ε * L)
      rw [mul_assoc 2 (3 + (upperMargin : ℝ))]
      gcongr
      linarith [Real.log_nonneg hL]

theorem tendstoInMeasure_euclideanEndpointDeletion :
    TendstoInMeasure uniform01Measure
      (fun N : ℕ ↦ fun x ↦ (rotationSum N x - euclideanBulkSum N x) / Real.log N)
      atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  let e := min ε 1
  have he : 0 < e := lt_min hε one_pos
  let L := fun N : ℕ ↦ Real.log (N : ℝ)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let C : ℝ := 4 * (3 + (upperMargin : ℝ)) / e
  have hpow := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hL
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).tendsto_div_nhds_zero.comp hL
  have hrate : Tendsto (fun N ↦ C * ((L N) ^ (-(1/4) : ℝ) + Real.log (L N) / (L N) ^ (1/4 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_add, mul_zero] using (hpow.add hlog).const_mul C
  have hstop := tendsto_euclideanStop_power_window (θ := 3/4) (by norm_num) (by norm_num)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ (by simpa using hstop.add hrate)
  filter_upwards [hL.eventually_ge_atTop 1] with N h1
  have hp : 0 < L N := by linarith
  have hH : (euclideanTrimDepth N : ℝ) ≤ 2 * (L N) ^ (3/4 : ℝ) := by
    have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg hp.le (3/4 : ℝ))
    change (euclideanTrimDepth N : ℝ) < _ at hc
    linarith [Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 3/4)]
  refine le_trans ?_ ((euclideanEndpointDeletion_probability_le N h1 he (min_le_right ..)).trans ?_)
  · apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro x hx
    exact (min_le_left ..).trans (by simpa only [mem_ofPred_eq, Real.dist_eq, sub_zero] using hx)
  · apply add_le_add le_rfl
    change 2 * (3 + (upperMargin : ℝ)) * euclideanTrimDepth N * (1 + Real.log (L N)) / (e * L N) ≤ _
    calc
      _ ≤ 2 * (3 + (upperMargin : ℝ)) * (2 * (L N) ^ (3/4 : ℝ)) * (1 + Real.log (L N)) / (e * L N) := by
        gcongr
        linarith [Real.log_nonneg h1]
      _ = C * ((L N) ^ (-(1/4) : ℝ) + Real.log (L N) / (L N) ^ (1/4 : ℝ)) := by
        have hprod : (L N) ^ (3/4 : ℝ) * (L N) ^ (1/4 : ℝ) = L N := by
          rw [← Real.rpow_add hp]
          norm_num
        rw [Real.rpow_neg hp.le]
        dsimp only [C]
        conv_lhs => arg 2; rw [← hprod]
        field_simp [he.ne', (Real.rpow_pos_of_pos hp (1/4 : ℝ)).ne',
          (Real.rpow_pos_of_pos hp (3/4 : ℝ)).ne']
        ring
      _ ≤ _ := by simp only [one_div]; rfl

end
end Erdos1002

end

-- Erdos1002.EuclideanPhaseIdentity
section

namespace Erdos1002

noncomputable section

@[simp] theorem gaussOrbitProduct_zero (x : ℝ) : gaussOrbitProduct 0 x = 1 := by
  simp [gaussOrbitProduct]

@[simp] theorem gaussOrbitProduct_one (x : ℝ) : gaussOrbitProduct 1 x = x := by
  simp [gaussOrbitProduct, gaussOrbit_zero]

theorem gaussOrbitProduct_succ (j : ℕ) (x : ℝ) :
    gaussOrbitProduct (j + 1) x = gaussOrbitProduct j x * gaussOrbit j x :=
  Finset.prod_range_succ _ _

theorem gaussOrbit_irrational {x : ℝ} (hx : Irrational x) (j : ℕ) :
    Irrational (gaussOrbit j x) := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [gaussOrbit_succ]
    exact ih.inv.sub_intCast _

def euclideanDigitWord : ℕ → ℝ → List ℕ
  | 0, _ => []
  | j + 1, x => gaussFirstDigitNat x :: euclideanDigitWord j (gaussMap x)

theorem euclideanDigitWord_eq_of_mem {w : List ℕ} (hpos : IsPositiveCFWord w)
    {x : ℝ} (hw : x ∈ gaussHalfOpenPrefixCylinder w) : euclideanDigitWord w.length x = w := by
  induction w generalizing x with
  | nil => rfl
  | cons q w ih =>
    have hq := hpos q (by simp)
    have hd := (gaussFirstDigit_eq_iff_mem_firstDigitCylinder
      (firstDigitCylinder_subset_unit q hq hw.1) q hq).2 hw.1
    simp [euclideanDigitWord, gaussFirstDigitNat, hd, ih (fun a ha ↦ hpos a (by simp [ha])) hw.2]

theorem gaussOrbitProduct_eq_signed_continuants {x : ℝ} (hx : 0 < x) (hirr : Irrational x)
    (j : ℕ) : gaussOrbitProduct (j + 1) x = (-1 : ℝ) ^ j *
      ((cfTerminalDenominator (euclideanDigitWord j x) : ℝ) * x -
        cfTerminalNumerator (euclideanDigitWord j x)) := by
  induction j generalizing x with
  | zero => simp [euclideanDigitWord]
  | succ j ih =>
    have hstep : gaussOrbitProduct (j + 1 + 1) x = gaussOrbitProduct (j + 1) (gaussMap x) * x := by
      unfold gaussOrbitProduct gaussOrbit
      rw [Finset.prod_range_succ']
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    have hy : Irrational (gaussMap x) := hirr.inv.sub_intCast _
    have hd : (gaussFirstDigitNat x : ℝ) = (⌊x⁻¹⌋ : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (inv_nonneg.mpr hx.le))
    rw [hstep, ih (x := gaussMap x) (lt_of_le_of_ne (Int.fract_nonneg _) hy.ne_zero.symm) hy]
    simp only [euclideanDigitWord, cfTerminalNumerator_cons, cfTerminalDenominator_cons,
      Nat.cast_add, Nat.cast_mul, pow_succ, hd]
    generalize euclideanDigitWord j (gaussMap x) = w
    unfold gaussMap Int.fract
    field_simp [hx.ne']
    ring

@[simp] theorem fract_int_mul_gaussOrbitProduct_zero (N : ℤ) (x : ℝ) :
    Int.fract ((N : ℝ) * gaussOrbitProduct 0 x) = 0 := by simp

@[simp] theorem fract_int_mul_gaussOrbitProduct_one (N : ℤ) (x : ℝ) :
    Int.fract ((N : ℝ) * gaussOrbitProduct 1 x) = Int.fract ((N : ℝ) * x) := by simp

theorem fract_int_mul_gaussOrbitProduct {x : ℝ} (hx : 0 < x) (hirr : Irrational x)
    (N : ℤ) (j : ℕ) : Int.fract ((N : ℝ) * gaussOrbitProduct (j + 1) x) =
      Int.fract ((((-1 : ℤ) ^ j * cfTerminalDenominator (euclideanDigitWord j x) : ℤ) : ℝ) *
        ((N : ℝ) * x)) := by
  rw [gaussOrbitProduct_eq_signed_continuants hx hirr]
  generalize euclideanDigitWord j x = w
  conv_rhs => rw [← Int.fract_sub_intCast _ (N * (-1) ^ j * cfTerminalNumerator w)]
  congr 1
  push_cast
  ring

theorem fract_int_mul_gaussOrbitProduct_eq_prefixDenominator {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hirr : Irrational x) (N : ℤ) (j : ℕ) :
    Int.fract ((N : ℝ) * gaussOrbitProduct (j + 1) x) =
      Int.fract ((((-1 : ℤ) ^ j * gaussPrefixDenominator j x : ℤ) : ℝ) * ((N : ℝ) * x)) := by
  let w := selectedGaussPrefixWord j x
  have hw : x ∈ positivePrefixCylinder j w := selectedGaussPrefixWord_mem
    (mem_positivePrefixDomain_of_nonterminating hx fun k ↦ (gaussOrbit_irrational hirr k).ne_zero)
  have heq := euclideanDigitWord_eq_of_mem w.2.2 hw
  rw [w.2.1] at heq
  rw [fract_int_mul_gaussOrbitProduct hx.1 hirr, heq]
  rfl

end

end Erdos1002

end

-- Erdos1002.EuclideanReverseConcentration
section

open MeasureTheory Set Filter

namespace Erdos1002

noncomputable section

theorem euclidean_prefixMobius_reverse (w : List ℕ) :
    gaussPrefixMobius w.reverse =
      ⟨(gaussPrefixMobius w).A, (gaussPrefixMobius w).C,
        (gaussPrefixMobius w).B, (gaussPrefixMobius w).D⟩ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons, gaussPrefixMobius_append_singleton, ih]
    apply GaussPrefixMobius.ext <;> simp [add_comm]

theorem euclidean_terminalDenominator_reverse (w : List ℕ) :
    cfTerminalDenominator w.reverse = cfTerminalDenominator w := by
  simp only [← gaussPrefixMobius_D_eq_terminalDenominator, euclidean_prefixMobius_reverse]

private theorem positive_reverse {w : List ℕ} (hw : IsPositiveCFWord w) :
    IsPositiveCFWord w.reverse := fun a ha ↦ hw a (List.mem_reverse.mp ha)

theorem euclidean_reverse_endpoint {w : List ℕ} (hw : IsPositiveCFWord w) :
    gaussInverseWord w.reverse 0 = euclideanReversedRatio w := by
  simp [gaussInverseWord_eq_gaussPrefixMobius (positive_reverse hw) le_rfl,
    euclidean_prefixMobius_reverse, euclideanReversedRatio]

theorem euclidean_cylinder_length_le_twice_reverse {w : List ℕ} (hw : IsPositiveCFWord w) :
    volume.real (gaussHalfOpenPrefixCylinder w) ≤
      2 * volume.real (gaussHalfOpenPrefixCylinder w.reverse) := by
  have hr := (euclidean_cylinder_length_bounds (positive_reverse hw)).1
  rw [euclidean_terminalDenominator_reverse] at hr
  calc
    _ ≤ 1 / (cfTerminalDenominator w : ℝ) ^ 2 := (euclidean_cylinder_length_bounds hw).2
    _ = 2 * (1 / (2 * (cfTerminalDenominator w : ℝ) ^ 2)) := by ring
    _ ≤ _ := by linarith

private theorem cylinderUnion_hasSum {ι : Type*} [Countable ι] (w : ι → List ℕ)
    (hw : ∀ i, IsPositiveCFWord (w i))
    (hd : Pairwise fun i k ↦ Disjoint (gaussHalfOpenPrefixCylinder (w i))
      (gaussHalfOpenPrefixCylinder (w k))) :
    HasSum (fun i ↦ volume.real (gaussHalfOpenPrefixCylinder (w i)))
      (volume.real (⋃ i, gaussHalfOpenPrefixCylinder (w i))) := by
  have hv := measure_iUnion (μ := volume) hd (fun i ↦ measurableSet_gaussHalfOpenPrefixCylinder (w i))
  have hu : (⋃ i, gaussHalfOpenPrefixCylinder (w i)) ⊆ Icc (0 : ℝ) 1 := iUnion_subset fun i ↦
    (gaussHalfOpenPrefixCylinder_subset_closed (hw i)).trans (closedGaussPrefixCylinder_subset_unit (hw i))
  have hf : ∑' i, volume (gaussHalfOpenPrefixCylinder (w i)) ≠ ⊤ :=
    hv ▸ measure_ne_top_of_subset hu (by simp)
  simpa only [measureReal_def, hv, ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hf)]
    using ENNReal.hasSum_toReal hf

private theorem ae_avoid_prefix_exception (j : ℕ) :
    ∀ᵐ x : ℝ ∂volume, x ∉ Ioc (0 : ℝ) 1 \ positivePrefixDomain j :=
  ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using volume_unit_diff_positivePrefixDomain j)

theorem euclidean_reverse_concentration (j : ℕ) {a b : ℝ} (hab : a ≤ b) :
    uniform01Measure.real {x | gaussBackwardRatio j x ∈ Icc a b} ≤
      2 * (b - a) + 4 * (1 / 4 : ℝ) ^ (j / 2) := by
  let W := {w : PositiveDigitWord j // euclideanReversedRatio w.1 ∈ Icc a b}
  let word := fun w : W ↦ w.1.1
  let rev := fun w : W ↦ (word w).reverse
  let J := fun w : W ↦ gaussHalfOpenPrefixCylinder (word w)
  let R := fun w : W ↦ gaussHalfOpenPrefixCylinder (rev w)
  let δ := (1 / 4 : ℝ) ^ (j / 2)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hpos (w : W) : IsPositiveCFWord (word w) := w.1.2.2
  have hlen (w : W) : (word w).length = j := w.1.2.1
  have hdis : Pairwise fun w v ↦ Disjoint (J w) (J v) := by
    intro w v h
    exact pairwise_disjoint_positivePrefixCylinder j (fun e ↦ h (Subtype.ext e))
  have hrdis : Pairwise fun w v ↦ Disjoint (R w) (R v) := by
    intro w v h
    apply disjoint_gaussHalfOpenPrefixCylinder_of_sameLength
    · simp [rev, hlen]
    · exact positive_reverse (hpos w)
    · exact positive_reverse (hpos v)
    · intro e
      exact h (Subtype.ext (Subtype.ext (by simpa [rev, word] using congrArg List.reverse e)))
  have hmass : volume.real (⋃ w, J w) ≤ 2 * volume.real (⋃ w, R w) :=
    hasSum_le (fun w ↦ euclidean_cylinder_length_le_twice_reverse (hpos w))
      (cylinderUnion_hasSum word hpos hdis)
      ((cylinderUnion_hasSum rev (fun w ↦ positive_reverse (hpos w)) hrdis).mul_left 2)
  have henlarge : (⋃ w, R w) ⊆ Icc (a - δ) (b + δ) := by
    apply iUnion_subset
    intro w x hx
    have hp := positive_reverse (hpos w)
    have he : gaussInverseWord (rev w) 0 ∈ closedGaussPrefixCylinder (rev w) := ⟨0, by simp, rfl⟩
    have hd := dist_le_of_mem_closedGaussPrefixCylinder hp (gaussHalfOpenPrefixCylinder_subset_closed hp hx) he
    change dist x (gaussInverseWord (word w).reverse 0) ≤ (1 / 4 : ℝ) ^ ((word w).reverse.length / 2) at hd
    rw [Real.dist_eq, euclidean_reverse_endpoint (hpos w), List.length_reverse, hlen] at hd
    have hd' : |x - euclideanReversedRatio (word w)| ≤ δ := hd
    obtain ⟨hl, hr⟩ := abs_le.mp hd'
    have he' : euclideanReversedRatio (word w) ∈ Icc a b := w.2
    exact ⟨by linarith [he'.1], by linarith [he'.2]⟩
  have hsub : {x | gaussBackwardRatio j x ∈ Icc a b} ∩ Ioo 0 1 ≤ᵐ[volume] ⋃ w, J w := by
    filter_upwards [ae_avoid_prefix_exception j] with x hx
    rintro ⟨hy, hu⟩
    have hdom : x ∈ positivePrefixDomain j := by
      by_contra hh
      exact hx ⟨⟨hu.1, hu.2.le⟩, hh⟩
    obtain ⟨w, hw⟩ := mem_iUnion.mp hdom
    have hratio : gaussBackwardRatio j x = euclideanReversedRatio w.1 := by
      simpa only [w.2.1, euclideanReversedRatio] using
        gaussBackwardRatio_eq_gaussPrefixMobius w.2.2 ⟨hu.1.le, hu.2⟩ hw
    exact mem_iUnion.mpr ⟨⟨w, hratio ▸ hy⟩, hw⟩
  have hfin : volume (⋃ w, J w) ≠ ⊤ :=
    measure_ne_top_of_subset (μ := volume) (iUnion_subset fun w ↦
      (gaussHalfOpenPrefixCylinder_subset_closed (hpos w)).trans (closedGaussPrefixCylinder_subset_unit (hpos w)))
      (show volume (Icc (0 : ℝ) 1) ≠ ⊤ by simp)
  rw [uniform01Measure, measureReal_restrict_apply' measurableSet_Ioo]
  calc
    _ ≤ volume.real (⋃ w, J w) := ENNReal.toReal_mono hfin (measure_mono_ae hsub)
    _ ≤ 2 * volume.real (⋃ w, R w) := hmass
    _ ≤ 2 * volume.real (Icc (a - δ) (b + δ)) := by
      exact mul_le_mul_of_nonneg_left (measureReal_mono henlarge (by simp)) (by norm_num)
    _ = _ := by rw [Real.volume_real_Icc_of_le (by linarith)]; change _ = 2 * (b - a) + 4 * δ; ring

end
end Erdos1002

end

-- Erdos1002.EuclideanLocalPhase
section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace Erdos1002

noncomputable section

def euclideanLocalPhase (N j : ℕ) (k l : ℤ) (x : ℝ) : ℂ :=
  oscillatoryPhase N (k * gaussOrbitProduct j x + l * gaussOrbitProduct (j + 1) x)

private theorem phase_norm (N j : ℕ) (k l : ℤ) (x : ℝ) : ‖euclideanLocalPhase N j k l x‖ = 1 := by
  simp [euclideanLocalPhase, oscillatoryPhase, Complex.norm_exp]

private theorem phase_measurable (N j : ℕ) (k l : ℤ) : Measurable (euclideanLocalPhase N j k l) := by
  have hm (n : ℕ) : Measurable (gaussOrbitProduct n) := Finset.measurable_fun_prod _ fun i _ ↦ measurable_gaussOrbit i
  unfold euclideanLocalPhase oscillatoryPhase
  fun_prop

private abbrev cyl := gaussHalfOpenPrefixCylinder

private theorem prefix_unit {w : List ℕ} (hw : IsPositiveCFWord w) : cyl w ⊆ Icc (0 : ℝ) 1 :=
  (gaussHalfOpenPrefixCylinder_subset_closed hw).trans (closedGaussPrefixCylinder_subset_unit hw)

private theorem restrict_prefix {w : List ℕ} (hw : IsPositiveCFWord w) :
    uniform01Measure.restrict (cyl w) = volume.restrict (cyl w) := by
  rw [uniform01Measure, Measure.restrict_restrict (measurableSet_gaussHalfOpenPrefixCylinder w)]
  apply Measure.restrict_congr_set
  filter_upwards [volume.ae_ne (0 : ℝ),volume.ae_ne (1 : ℝ)] with x h0 h1
  constructor
  · exact fun h ↦ h.1
  · intro h
    have hu := prefix_unit hw h
    exact ⟨h,lt_of_le_of_ne hu.1 h0.symm,lt_of_le_of_ne hu.2 h1⟩

private theorem affine_on_prefix {w : List ℕ} (hw : IsPositiveCFWord w) (N : ℕ) (k l : ℤ) :
    let M := gaussPrefixMobius w
    let s := (-1 : ℝ) ^ w.length
    let K := N * ((l : ℝ) * M.D - k * M.C) / s
    let b := N * ((k : ℝ) * M.A - l * M.B) / s
    ∀ x ∈ Ico (0 : ℝ) 1, x ∈ cyl w → euclideanLocalPhase N w.length k l x =
      oscillatoryPhase 1 b * oscillatoryPhase K x := by
  intro M s K b x hx hcell
  let y := gaussOrbit w.length x
  have hy : 0 ≤ y := by
    cases h : w.length with
    | zero => simpa [y,h,gaussOrbit_zero] using hx.1
    | succ n => simpa only [y,h] using (gaussOrbit_succ_mem_Ico n x).1
  have hden : 0 < (M.C : ℝ) * y + M.D := add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg _) hy) (by exact_mod_cast gaussPrefixMobius_D_pos hw)
  have hs : (M.A : ℝ) * M.D - M.B * M.C = s := by
    dsimp only [M,s]
    exact_mod_cast gaussPrefixMobius_determinant w
  have hs0 : s ≠ 0 := pow_ne_zero _ (by norm_num)
  have heq := (eq_gaussInverseWord_gaussOrbit_of_mem_prefix hw hcell).trans (gaussInverseWord_eq_gaussPrefixMobius hw hy)
  change x = ((M.A : ℝ) * y + M.B) / (M.C * y + M.D) at heq
  have he : (N : ℝ) * ((k : ℝ) * gaussOrbitProduct w.length x + l * gaussOrbitProduct (w.length+1) x) = b + K*x := by
    rw [gaussOrbitProduct_succ, gaussOrbitProduct_eq_prefixDenominator hw hx hcell]
    change (N : ℝ) * (k * (1 / (M.C * y + M.D)) + l * (1 / (M.C * y + M.D) * y)) = b + K*x
    dsimp only [b,K]
    rw [heq]
    field_simp [hden.ne',hs0]
    linear_combination -((N : ℝ) * ((k : ℝ) + l * y)) * hs
  unfold euclideanLocalPhase oscillatoryPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have he' := congrArg (fun t : ℝ ↦ (t : ℂ)) he
  push_cast at he'
  linear_combination (2 * (Real.pi : ℂ) * Complex.I) * he'

private theorem cylinder_word_bound {w v : List ℕ} (hw : IsPositiveCFWord w) (hv : IsPositiveCFWord v)
    (N : ℕ) (k l : ℤ) {δ : ℝ} (hδ : 0 < δ)
    (hq : (cfTerminalDenominator w : ℝ) ≤ δ ^ 2 * N)
    (hr : δ ≤ |(l : ℝ) - k * euclideanReversedRatio w|) :
    ‖∫ x in cyl w, ((gaussOrbit w.length) ⁻¹' cyl v).indicator (euclideanLocalPhase N w.length k l) x
      ∂uniform01Measure‖ ≤ (2 / Real.pi) * δ * uniform01Measure.real (cyl w) := by
  let M := gaussPrefixMobius w
  let q : ℝ := M.D
  let s := (-1 : ℝ)^w.length
  let K := N * ((l : ℝ)*M.D - k*M.C) / s
  let b := N * ((k : ℝ)*M.A - l*M.B) / s
  have hqp : 0 < q := by dsimp [q,M]; exact_mod_cast gaussPrefixMobius_D_pos hw
  rw [← gaussPrefixMobius_D_eq_terminalDenominator] at hq
  change q ≤ δ ^ 2 * N at hq
  have hKabs : |K| = N * q * |(l : ℝ) - k * euclideanReversedRatio w| := by
    have hf : (l : ℝ)*M.D - k*M.C = q * (l - k * euclideanReversedRatio w) := by
      change (l : ℝ)*q - k*M.C = q * (l - k * (M.C / q))
      field_simp [hqp.ne']
    simp only [K,s,hf,abs_div,abs_pow,abs_neg,abs_one,one_pow,div_one,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg N (α := ℝ)),abs_of_pos hqp]
    ring
  have hscale : q^2 ≤ δ * |K| := by
    rw [hKabs]
    nlinarith [mul_le_mul_of_nonneg_right hq hqp.le,
      mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg (mul_nonneg hδ.le (Nat.cast_nonneg N)) hqp.le)]
  have hK : K ≠ 0 := by intro h; rw [h,abs_zero,mul_zero] at hscale; linarith [sq_pos_of_pos hqp]
  have hvw : IsPositiveCFWord (w ++ v) := fun a ha ↦ (List.mem_append.mp ha).elim (hw a) (hv a)
  have hm := (measurableSet_gaussHalfOpenPrefixCylinder v).preimage (measurable_gaussOrbit w.length)
  have hmeas : uniform01Measure.real (cyl w) = volume.real (cyl w) := by
    simpa only [measureReal_def, Measure.restrict_apply_univ] using
      congrArg (fun μ : Measure ℝ ↦ μ.real univ) (restrict_prefix hw)
  rw [restrict_prefix hw, integral_indicator hm, Measure.restrict_restrict hm, hmeas]
  have hc : ((gaussOrbit w.length) ⁻¹' cyl v ∩ cyl w) =ᵐ[volume] cyl (w ++ v) := by
    filter_upwards [volume.ae_ne (1 : ℝ)] with x hx
    by_cases hu : x ∈ Ico (0 : ℝ) 1
    · simp only [mem_inter_iff, mem_preimage,mem_gaussHalfOpenPrefixCylinder_append_iff w v hu,and_comm]
    · have h₁ : x ∉ cyl w := fun h ↦ hu ⟨(prefix_unit hw h).1,lt_of_le_of_ne (prefix_unit hw h).2 hx⟩
      have h₂ : x ∉ cyl (w ++ v) := fun h ↦ hu ⟨(prefix_unit hvw h).1,lt_of_le_of_ne (prefix_unit hvw h).2 hx⟩
      simp [h₁,h₂]
  rw [setIntegral_congr_set hc]
  have hf : ∫ x in cyl (w++v), euclideanLocalPhase N w.length k l x =
      oscillatoryPhase 1 b * ∫ x in cyl (w++v), oscillatoryPhase K x := by
    rw [← integral_const_mul]
    apply setIntegral_congr_ae (measurableSet_gaussHalfOpenPrefixCylinder _)
    filter_upwards [volume.ae_ne (1 : ℝ)] with x hx
    intro h
    have hu : x ∈ Ico (0 : ℝ) 1 := ⟨(prefix_unit hvw h).1,lt_of_le_of_ne (prefix_unit hvw h).2 hx⟩
    exact affine_on_prefix hw N k l x hu (((mem_gaussHalfOpenPrefixCylinder_append_iff w v hu).mp h).1)
  rw [hf,norm_mul,show ‖oscillatoryPhase 1 b‖ = 1 by simp [oscillatoryPhase,Complex.norm_exp],one_mul]
  rw [setIntegral_congr_set (euclidean_cylinder_ae_eq_uIcc hvw), uIcc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (min_le_max ..)]
  apply (norm_intervalIntegral_oscillatoryPhase_le _ _ K hK).trans
  have hlen := (euclidean_cylinder_length_bounds hw).1
  rw [← gaussPrefixMobius_D_eq_terminalDenominator] at hlen
  change 1 / (2*q^2) ≤ _ at hlen
  apply le_trans _ (mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ (2/Real.pi)*δ))
  rw [show 2 / Real.pi * δ * (1 / (2*q^2)) = δ / (Real.pi*q^2) by field_simp]
  rw [div_le_div_iff₀ (mul_pos Real.pi_pos (abs_pos.mpr hK)) (mul_pos Real.pi_pos (sq_pos_of_pos hqp))]
  nlinarith [mul_le_mul_of_nonneg_left hscale Real.pi_pos.le]

private def largeQ (N j : ℕ) (δ : ℝ) := {x | δ ^ 2 * N < (gaussPrefixDenominator j x : ℝ)}

private theorem largeQ_meas (N j : ℕ) (δ : ℝ) : MeasurableSet (largeQ N j δ) :=
  measurableSet_lt measurable_const ((measurable_of_countable (f := ((↑) : ℕ → ℝ))).comp (measurable_gaussPrefixDenominator j))

private theorem unit_irrational : ∀ᵐ x ∂uniform01Measure, x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x := by
  have hi : ∀ᵐ x ∂uniform01Measure, Irrational x := by
    change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), x ∉ range ((↑) : ℚ → ℝ)
    exact (countable_range ((↑) : ℚ → ℝ)).ae_notMem _
  exact (ae_restrict_mem (μ := volume) measurableSet_Ioo).and hi

private theorem near_ratio {k l : ℤ} (hn : k ≠ 0 ∨ l ≠ 0) {δ y : ℝ} (hδ : δ ≤ 1)
    (h : |(l : ℝ) - k*y| < δ) : y ∈ Icc (l/k - δ) (l/k + δ) := by
  by_cases hk : k = 0
  · subst k
    have hl : l ≠ 0 := hn.resolve_left (not_not.mpr rfl)
    have hh : 1 ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl
    simp only [Int.cast_zero, zero_mul, sub_zero] at h
    linarith
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have h1 : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h' : |(l : ℝ)/k-y| ≤ δ := by
      rw [show (l : ℝ)/k-y = (l-k*y)/k by field_simp, abs_div, div_le_iff₀ (abs_pos.mpr hk')]
      exact h.le.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h.le) h1)
    rw [abs_le] at h'
    constructor <;> linarith [h'.1,h'.2]

private theorem prefix_hasSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Integrable f uniform01Measure) (j : ℕ) :
    HasSum (fun w : PositiveDigitWord j ↦ ∫ x in cyl w.1, f x ∂uniform01Measure)
      (∫ x, f x ∂uniform01Measure) := by
  have h := hasSum_integral_iUnion (μ := uniform01Measure) (f := f)
    (measurableSet_positivePrefixCylinder j) (pairwise_disjoint_positivePrefixCylinder j) hf.integrableOn
  have he : (∫ x in positivePrefixDomain j, f x ∂uniform01Measure) = ∫ x, f x ∂uniform01Measure := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [unit_irrational] with x hx
    exact fun hn ↦ False.elim (hn (mem_positivePrefixDomain_of_nonterminating hx.1 fun n ↦ (irrational_gaussOrbit hx.2 n).ne_zero))
  rw [← he]
  exact h

def euclideanLocalPhaseMoment (N j : ℕ) (k l : ℤ) (v : List ℕ) :=
  ∫ x in gaussOrbit j ⁻¹' cyl v, euclideanLocalPhase N j k l x ∂uniform01Measure

private theorem moment_bound (N j : ℕ) {k l : ℤ} (hn : k ≠ 0 ∨ l ≠ 0) {v : List ℕ}
    (hv : IsPositiveCFWord v) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ‖euclideanLocalPhaseMoment N j k l v‖ ≤ (2 / Real.pi) * δ + uniform01Measure.real (largeQ N j δ) +
      (4 * δ + 4 * (1/4 : ℝ) ^ (j/2)) := by
  let J := fun w : PositiveDigitWord j ↦ cyl w.1
  let R := {x | gaussBackwardRatio j x ∈ Icc ((l:ℝ)/k - δ) ((l:ℝ)/k + δ)}
  let B := largeQ N j δ ∪ R
  have hR : MeasurableSet R := measurableSet_Icc.preimage (measurable_gaussBackwardRatio j)
  have hB : MeasurableSet B := (largeQ_meas ..).union hR
  let A := gaussOrbit j ⁻¹' cyl v
  have hA : MeasurableSet A := (measurableSet_gaussHalfOpenPrefixCylinder v).preimage (measurable_gaussOrbit j)
  let F := A.indicator (euclideanLocalPhase N j k l)
  let c := (2 / Real.pi)*δ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let W := fun x : ℝ ↦ c + B.indicator (fun _ ↦ (1 : ℝ)) x
  have hiB := (integrable_const (μ := uniform01Measure) (1 : ℝ)).indicator hB
  have hiW : Integrable W uniform01Measure := (integrable_const c).add hiB
  have hF (x : ℝ) : ‖F x‖ ≤ 1 := (norm_indicator_le_norm_self ..).trans_eq (phase_norm N j k l x)
  have hiF : Integrable F uniform01Measure := Integrable.of_bound
    ((phase_measurable N j k l).indicator hA).aestronglyMeasurable 1 (Eventually.of_forall hF)
  have hcell (w : PositiveDigitWord j) : ‖∫ x in J w, F x ∂uniform01Measure‖ ≤
      ∫ x in J w, W x ∂uniform01Measure := by
    have hw := w.2.2
    have hlen := w.2.1
    by_cases hg : (cfTerminalDenominator w.1 : ℝ) ≤ δ ^ 2 * N ∧ δ ≤ |(l:ℝ)-k*euclideanReversedRatio w.1|
    · have hg' := cylinder_word_bound hw hv N k l hδ hg.1 hg.2
      rw [hlen] at hg'
      apply hg'.trans
      change c * uniform01Measure.real (J w) ≤ _
      rw [mul_comm c, ← smul_eq_mul, ← setIntegral_const]
      apply integral_mono_ae (integrable_const _) hiW.integrableOn
      filter_upwards with x
      change c ≤ c + _
      exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    · have hbad : ∀ᵐ x ∂uniform01Measure.restrict (J w), x ∈ B := by
        filter_upwards [ae_restrict_mem (μ := uniform01Measure) (measurableSet_positivePrefixCylinder j w),
          ae_restrict_of_ae unit_irrational] with x hx hu
        by_cases hq : (cfTerminalDenominator w.1 : ℝ) ≤ δ^2*N
        · right
          have hr := near_ratio hn hδ' (lt_of_not_ge fun h ↦ hg ⟨hq,h⟩)
          have hy := gaussBackwardRatio_eq_gaussPrefixMobius hw ⟨hu.1.1.le,hu.1.2⟩ hx
          change gaussBackwardRatio j x ∈ Icc _ _
          rw [hlen] at hy
          rw [hy]
          exact hr
        · left
          change δ ^ 2 * N < (cfTerminalDenominator (selectedGaussPrefixWord j x).1 : ℝ)
          rw [selectedGaussPrefixWord_eq_of_mem w hx]
          exact lt_of_not_ge hq
      have hnorm := norm_setIntegral_le_of_norm_le_const (μ := uniform01Measure) (s := J w)
        (measure_lt_top _ _) (fun x _ ↦ hF x)
      apply hnorm.trans
      rw [one_mul, ← show (∫ _ : ℝ in J w, (1 : ℝ) ∂uniform01Measure) = uniform01Measure.real (J w) by simp]
      apply integral_mono_ae (integrable_const _) hiW.integrableOn
      filter_upwards [hbad] with x hx
      simp only [W,indicator_of_mem hx]
      linarith
  have hsum := (prefix_hasSum hiF j).norm_le_of_bounded (prefix_hasSum hiW j) hcell
  have hb : (∫ x, W x ∂uniform01Measure) = c + uniform01Measure.real B := by
    rw [show W = _ from rfl, integral_add (integrable_const c) hiB,integral_const,integral_indicator_const 1 hB]
    simp
  change ‖∫ x in A, euclideanLocalPhase N j k l x ∂uniform01Measure‖ ≤ _
  rw [← integral_indicator hA]
  apply hsum.trans
  rw [hb]
  have hr := euclidean_reverse_concentration j (show (l:ℝ)/k-δ ≤ l/k+δ by linarith)
  have hr' : uniform01Measure.real R ≤ 4*δ + 4*(1/4:ℝ)^(j/2) := by linarith
  linarith [measureReal_union_le (μ := uniform01Measure) (largeQ N j δ) R]

private def roofConstant := (2 * Real.log 2) * (1093 / 13 : ℝ) * gaussRoofCovarianceBound

private theorem roofConstant_nonneg : 0 ≤ roofConstant := by
  unfold roofConstant gaussRoofCovarianceBound
  positivity [integral_nonneg (μ := gaussMeasure) (fun x : ℝ ↦ sq_nonneg (-Real.log x)),
    euclideanLogDriftBound_nonneg, gaussRoofMean_nonneg]

private theorem bulk_largeQ {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop,
    ∀ j ∈ euclideanBulkIndices N, uniform01Measure.real (largeQ N j δ) ≤
      (4 * roofConstant / gaussRoofMean ^ 3) * (Real.log N) ^ (-(1/2) : ℝ) := by
  let m := gaussRoofMean
  have hm : 0 < m := gaussRoofMean_pos
  let L := fun N : ℕ ↦ Real.log (N : ℝ)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/4)).comp hL
  filter_upwards [eventually_ge_atTop 2, hL.eventually_ge_atTop 1,
    hg.eventually_ge_atTop (2 * (Real.log 2 - Real.log (δ^2)) / m)] with N hN h1 hgap
  intro j hj
  let P := (L N)^(3/4 : ℝ)
  let u := m * P / 2
  have hp : 0 < L N := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hp _
  have hu : 0 < u := by dsimp [u]; positivity
  change _ ≤ P at hgap
  have hJ := (Finset.mem_Ico.mp hj).2
  have hdepth : j + euclideanTrimDepth N ≤ ⌊L N / m⌋₊ := by
    change j < ⌊L N / m⌋₊ - euclideanTrimDepth N at hJ
    omega
  have hdepth' : (j : ℝ) + euclideanTrimDepth N ≤ (⌊L N / m⌋₊ : ℝ) := by exact_mod_cast hdepth
  have hfloor := Nat.floor_le (div_nonneg hp.le hm.le)
  have hd : ((j : ℝ) + euclideanTrimDepth N) * m ≤ L N := (le_div_iff₀ hm).mp (hdepth'.trans hfloor)
  have hceil : P ≤ (euclideanTrimDepth N : ℝ) := Nat.le_ceil _
  have htime : (j : ℝ) ≤ L N / m := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hdepth'.trans hfloor)
  let E := {x | u ≤ |gaussRoofSum j x - j * m|}
  have hE : MeasurableSet E := by
    apply measurableSet_le measurable_const
    apply Measurable.abs
    apply Measurable.sub_const
    exact Finset.measurable_fun_sum _ fun i _ ↦ Real.measurable_log.neg.comp (measurable_gaussOrbit i)
  have he : largeQ N j δ ≤ᵐ[uniform01Measure] E := by
    filter_upwards [unit_irrational] with x hx
    intro hq
    have hq' : δ^2 * N < (gaussPrefixDenominator j x : ℝ) := hq
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlog := Real.log_lt_log (mul_pos (sq_pos_of_pos hδ) hNr) hq'
    rw [Real.log_mul (sq_pos_of_pos hδ).ne' hNr.ne'] at hlog
    have hr := abs_le.mp (abs_gaussRoofSum_sub_log_gaussPrefixDenominator_le_log_two (n := j) hx.1
      fun i ↦ (irrational_gaussOrbit hx.2 i).ne_zero)
    change u ≤ |gaussRoofSum j x - j * m|
    apply le_trans _ (le_abs_self _)
    change Real.log (δ^2) + L N < _ at hlog
    dsimp only [u]
    nlinarith [(div_le_iff₀ hm).mp hgap,mul_le_mul_of_nonneg_right hceil hm.le,hr.1]
  calc
    _ ≤ uniform01Measure.real E := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)
    _ ≤ (2 * Real.log 2) * gaussMeasure.real E := uniform01MeasureReal_le_gaussMeasureReal hE
    _ ≤ (2 * Real.log 2) * (j * (1093 / 13 : ℝ) * gaussRoofCovarianceBound / u^2) :=
      mul_le_mul_of_nonneg_left (gaussRoofSum_deviation_le j hu) (by positivity)
    _ = j * roofConstant / u^2 := by unfold roofConstant; ring
    _ ≤ (L N / m) * roofConstant / u^2 := by gcongr; exact roofConstant_nonneg
    _ = _ := by
      change (L N / m) * roofConstant / (m * P / 2)^2 = (4 * roofConstant / m^3) * (L N)^(-(1/2):ℝ)
      have hpow : P^2 = L N * (L N)^(1/2:ℝ) := by
        dsimp only [P]
        rw [← Real.rpow_mul_natCast hp.le,
          show (3 / 4 : ℝ) * (2 : ℕ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one]
      rw [div_pow, mul_pow, hpow, Real.rpow_neg hp.le]
      field_simp [hm.ne',hp.ne',(Real.rpow_pos_of_pos hp (1/2:ℝ)).ne']
      ring

theorem eventually_euclideanLocalPhaseMoment_small {k l : ℤ} (hn : k ≠ 0 ∨ l ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ j ∈ euclideanBulkIndices N,
      ∀ v : List ℕ, IsPositiveCFWord v → ‖euclideanLocalPhaseMoment N j k l v‖ < ε := by
  let δ := min 1 (ε/16)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ' : δ ≤ 1 := min_le_left ..
  have hδε : δ ≤ ε/16 := min_le_right ..
  let L := fun N : ℕ ↦ Real.log (N : ℝ)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdec := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<1/2)).comp hL
  have hq : Tendsto (fun N ↦ (4 * roofConstant / gaussRoofMean ^ 3) * (L N)^(-(1/2):ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using hdec.const_mul (4 * roofConstant / gaussRoofMean ^ 3)
  have hdepth : Tendsto euclideanTrimDepth atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp hL)
  have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ)<1)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hgeo.eventually (gt_mem_nhds (by linarith : (0:ℝ)<ε/16)))
  filter_upwards [bulk_largeQ hδ, hq.eventually (gt_mem_nhds (by linarith : (0:ℝ)<ε/4)),
    hdepth.eventually_ge_atTop (2*J)] with N htail hqt hdep
  intro j hj v hv
  have hl := (Finset.mem_Ico.mp hj).1
  have hg := hJ (j/2) (by omega)
  have hpi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  apply (moment_bound N j hn hv hδ hδ').trans_lt
  change (4*roofConstant / gaussRoofMean^3)*(Real.log N)^(-(1/2):ℝ) < ε/4 at hqt
  linarith [htail j hj,mul_le_mul_of_nonneg_right hpi hδ.le]

end
end Erdos1002

end

-- Erdos1002.EuclideanContinuousHeight
section

open Finset Set

namespace Erdos1002

noncomputable section

def euclideanHeight (N : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  N * gaussOrbitProduct j x

private theorem height_succ (N : ℕ) (x : ℝ) (j : ℕ) :
    euclideanHeight N x (j + 1) = euclideanHeight N x j * gaussOrbit j x := by
  simp only [euclideanHeight, gaussOrbitProduct_succ, mul_assoc]

private def heightPotential (T x : ℝ) : ℝ :=
  rotationSum ⌊T⌋₊ x - x * bernoulliMark T

def euclideanHeightCost (N : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  (gaussDigitAt j x : ℝ) * bernoulliMark (euclideanHeight N x (j + 1)) +
    sawtooth (euclideanHeight N x j) * sawtooth (euclideanHeight N x (j + 1)) - 1 / 4

private theorem height_step (N : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hi : Irrational x) (j : ℕ) :
    heightPotential (euclideanHeight N x j) (gaussOrbit j x) +
      heightPotential (euclideanHeight N x (j + 1)) (gaussOrbit (j + 1) x) =
        euclideanHeightCost N x j := by
  let T := euclideanHeight N x j
  let y := gaussOrbit j x
  have hy : 0 < y := (gaussOrbit_mem_Ioo_of_irrational hx hi j).1
  have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun k _ ↦
    (gaussOrbit_mem_Ioo_of_irrational hx hi k).1.le)
  have hrec := rotationSum_continuous_height hT hy (irrational_gaussOrbit hi j)
  have hdigit : (gaussDigitAt j x : ℝ) = y⁻¹ - gaussMap y := by
    rw [gaussDigitAt, gaussFirstDigitNat, gaussFirstDigit, gaussMap, Int.self_sub_fract]
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (inv_nonneg.mpr hy.le))
  rw [euclideanHeightCost, height_succ, gaussOrbit_succ, hdigit]
  change (rotationSum ⌊T⌋₊ y - y * bernoulliMark T) +
    (rotationSum ⌊T * y⌋₊ (gaussMap y) - gaussMap y * bernoulliMark (T * y)) = _
  change rotationSum ⌊T⌋₊ y + rotationSum ⌊T * y⌋₊ (gaussMap y) = _ at hrec
  change _ = (y⁻¹ - gaussMap y) * bernoulliMark (T * y) + sawtooth T * sawtooth (T * y) - 1 / 4
  linear_combination (norm := ring) hrec

private theorem height_prefix (N : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hi : Irrational x) (r : ℕ) :
    rotationSum N x = (∑ j ∈ range r, (-1 : ℝ) ^ j * euclideanHeightCost N x j) +
      (-1 : ℝ) ^ r * heightPotential (euclideanHeight N x r) (gaussOrbit r x) := by
  induction r with
  | zero => simp [heightPotential, euclideanHeight, gaussOrbit_zero, bernoulliMark]
  | succ r ih =>
    rw [sum_range_succ, pow_succ, ← height_step N hx hi r, ih]
    ring

private theorem abs_rotationSum_increment (n d : ℕ) (y : ℝ) :
    |rotationSum (n + d) y - rotationSum n y| ≤ (d : ℝ) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs : rotationSum (n + d + 1) y = rotationSum (n + d) y + sawtooth (((n + d + 1 : ℕ) : ℝ) * y) :=
      Finset.sum_Icc_succ_top (by omega) _
    rw [← Nat.add_assoc, hs, add_sub_right_comm]
    push_cast
    exact (abs_add_le ..).trans (by linarith [ih, abs_sawtooth_le_half (((n : ℝ) + d + 1) * y)])

theorem abs_euclidean_prefix_sub_height_prefix (N : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hi : Irrational x) (r : ℕ) :
    |(∑ j ∈ range r, (-1 : ℝ) ^ j * euclideanTerm N x j) -
      (∑ j ∈ range r, (-1 : ℝ) ^ j * euclideanHeightCost N x j)| ≤ 13 / 8 := by
  let T := euclideanHeight N x r
  let n := euclideanLength N x r
  let y := gaussOrbit r x
  have hy : y ∈ Ioo (0 : ℝ) 1 := gaussOrbit_mem_Ioo_of_irrational hx hi r
  have hround := euclideanRounding_bounds N hx hi r
  change 0 ≤ T - (n : ℝ) ∧ T - (n : ℝ) < 4 at hround
  have hT : 0 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlo : n ≤ ⌊T⌋₊ := Nat.le_floor (by linarith [hround.1])
  have hhi : ⌊T⌋₊ < n + 4 := (Nat.floor_lt hT).mpr (by push_cast; linarith [hround.2])
  have hiRot := abs_rotationSum_increment n (⌊T⌋₊ - n) y
  rw [Nat.add_sub_of_le hlo] at hiRot
  have hd : ((⌊T⌋₊ - n : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show ⌊T⌋₊ - n ≤ 3 by omega)
  have hmark : |y * bernoulliMark T| ≤ 1 / 8 := by
    rw [abs_of_nonneg (mul_nonneg hy.1.le (bernoulliMark_nonneg T))]
    exact (mul_le_mul_of_nonneg_right hy.2.le (bernoulliMark_nonneg T)).trans
      (by simpa using bernoulliMark_le_one_eighth T)
  have he := rotationSum_euclidean_prefix N hx hi r
  have hc := height_prefix N hx hi r
  have hid : (∑ j ∈ range r, (-1 : ℝ) ^ j * euclideanTerm N x j) -
      (∑ j ∈ range r, (-1 : ℝ) ^ j * euclideanHeightCost N x j) =
      (-1 : ℝ) ^ r * ((rotationSum ⌊T⌋₊ y - rotationSum n y) - y * bernoulliMark T) := by
    change rotationSum N x = _ + (-1 : ℝ) ^ r * rotationSum n y at he
    change rotationSum N x = _ + (-1 : ℝ) ^ r * (rotationSum ⌊T⌋₊ y - y * bernoulliMark T) at hc
    linear_combination hc - he
  rw [hid, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, sub_eq_add_neg _ (y * _)]
  apply (abs_add_le ..).trans
  rw [abs_neg]
  linarith

theorem abs_euclidean_block_sub_height_block (N lo hi : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hirr : Irrational x) :
    |(∑ j ∈ Ico lo hi, (-1 : ℝ) ^ j * euclideanTerm N x j) -
      (∑ j ∈ Ico lo hi, (-1 : ℝ) ^ j * euclideanHeightCost N x j)| ≤ 13 / 4 := by
  by_cases h : lo ≤ hi
  · rw [sum_Ico_eq_sub _ h, sum_Ico_eq_sub _ h, sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    linarith [abs_euclidean_prefix_sub_height_prefix N hx hirr hi,
      abs_euclidean_prefix_sub_height_prefix N hx hirr lo]
  · norm_num [Finset.Ico_eq_empty_of_le (Nat.le_of_not_ge h)]

end
end Erdos1002

end

-- Erdos1002.EuclideanFrequencyEscape
section

namespace Erdos1002

private def sameSign (x y : ℤ) : Prop := (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)

private theorem sameSign_step {x y w a : ℤ} (ha : 1 ≤ a) (hw : w = a * y + x)
    (h : sameSign x y) : sameSign y w ∧ x.natAbs + y.natAbs ≤ w.natAbs := by
  have castBound : |x| + |y| ≤ |w| → x.natAbs + y.natAbs ≤ w.natAbs := by
    intro hh
    exact_mod_cast (show (x.natAbs : ℤ) + (y.natAbs : ℤ) ≤ (w.natAbs : ℤ) by
      simpa only [Int.natCast_natAbs] using hh)
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hmul := mul_le_mul_of_nonneg_right ha hy
    have hw' : 0 ≤ w := by linarith
    refine ⟨Or.inl ⟨hy, hw'⟩, castBound ?_⟩
    rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hw']
    linarith
  · have hmul := mul_le_mul_of_nonpos_right ha hy
    have hw' : w ≤ 0 := by linarith
    refine ⟨Or.inr ⟨hy, hw'⟩, castBound ?_⟩
    rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos hw']
    linarith

private theorem ray_growth (v : ℕ → ℕ) (P : ℕ → Prop) {d : ℕ} (h₀ : P 0)
    (hs : ∀ i < d, P i → P (i + 1) ∧ v i + v (i + 1) ≤ v (i + 2)) :
    2 ^ (d / 2) * (v 0 + v 1) ≤ v d + v (d + 1) := by
  have aux (n : ℕ) : n ≤ d → P n ∧ 2 ^ (n / 2) * (v 0 + v 1) ≤ v n + v (n + 1) := by
    induction n using Nat.twoStepInduction with
    | zero => intro _; simpa using h₀
    | one =>
      intro hn
      obtain ⟨hp, hv⟩ := hs 0 hn h₀
      exact ⟨hp, by simpa using hv.trans (Nat.le_add_left (v 2) (v 1))⟩
    | more n ih _ =>
      intro hn
      obtain ⟨hp, hg⟩ := ih (by omega)
      obtain ⟨hp₁, hv₁⟩ := hs n (by omega) hp
      obtain ⟨hp₂, hv₂⟩ := hs (n + 1) (by omega) hp₁
      change v (n + 1) + v (n + 2) ≤ v (n + 2 + 1) at hv₂
      refine ⟨hp₂, ?_⟩
      calc
        2 ^ ((n + 2) / 2) * (v 0 + v 1) = 2 * (2 ^ (n / 2) * (v 0 + v 1)) := by
          rw [show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ]; ring
        _ ≤ v (n + 2) + v (n + 2 + 1) := by omega
  exact (aux d le_rfl).2

theorem euclidean_frequency_endpoint_gap {a : ℕ → ℕ} {z : ℕ → ℤ} {m K : ℕ}
    (ha : ∀ i < m, 0 < a i) (hz : ∀ i < m, z (i + 2) = (a i : ℤ) * z (i + 1) + z i)
    (hne : z 0 ≠ 0 ∨ z 1 ≠ 0)
    (h₀ : (z 0).natAbs ≤ K ∧ (z 1).natAbs ≤ K)
    (hm : (z m).natAbs ≤ K ∧ (z (m + 1)).natAbs ≤ K) :
    m ≤ 4 * Nat.log 2 (2 * K) + 3 := by
  let t := m / 2
  have nonzero (i : ℕ) : i ≤ m → z i ≠ 0 ∨ z (i + 1) ≠ 0 := by
    induction i with
    | zero => exact fun _ => hne
    | succ i ih =>
      intro hi
      by_contra! h
      have he := hz i (by omega)
      rw [h.1, h.2] at he
      simp only [mul_zero, zero_add] at he
      exact (ih (by omega)).elim (fun h' => h' he.symm) (fun h' => h' h.1)
  have ht : t ≤ m := Nat.div_le_self ..
  have hpos : 1 ≤ (z t).natAbs + (z (t + 1)).natAbs := by
    rcases nonzero t ht with h | h
    · have := Int.natAbs_pos.mpr h; omega
    · have := Int.natAbs_pos.mpr h; omega
  have choice : sameSign (z t) (z (t + 1)) ∨ sameSign (z (t + 1)) (-(z t)) := by
    unfold sameSign; omega
  rcases choice with hf | hb
  · let d := m - t
    have hd : t + d = m := by dsimp [d]; omega
    have grow := ray_growth (fun i => (z (t + i)).natAbs)
      (fun i => sameSign (z (t + i)) (z (t + i + 1))) (d := d) hf (by
        intro i hi hp
        have hj : t + i < m := by omega
        have ha' : (1 : ℤ) ≤ (a (t + i) : ℤ) := by exact_mod_cast ha (t + i) hj
        exact sameSign_step ha' (hz (t + i) hj) hp)
    simp only [Nat.add_zero, hd, ← Nat.add_assoc] at grow
    have hpow : 2 ^ (d / 2) ≤ 2 * K := calc
      _ ≤ 2 ^ (d / 2) * ((z t).natAbs + (z (t + 1)).natAbs) := Nat.le_mul_of_pos_right _ hpos
      _ ≤ _ := by omega
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
    dsimp [d, t] at *; omega
  · let r : ℕ → ℤ := fun i => z (t + 1 - i)
    have hr₀ : r 0 = z (t + 1) := rfl
    have hr₁ : r 1 = z t := by simp [r]
    have grow := ray_growth (fun i => (r i).natAbs)
      (fun i => sameSign (r i) (-(r (i + 1)))) (d := t) (by simpa only [hr₀, hr₁] using hb) (by
        intro i hi hp
        let j := t - (i + 1)
        have hj : j < m := by dsimp [j]; omega
        have h0 : r i = z (j + 2) := by dsimp [r, j]; congr 1; omega
        have h1 : r (i + 1) = z (j + 1) := by dsimp [r, j]; congr 1; omega
        have h2 : r (i + 2) = z j := by dsimp [r, j]; congr 1; omega
        have hr : r (i + 2) = (a j : ℤ) * (-(r (i + 1))) + r i := by
          rw [h0, h1, h2, hz j hj]; ring
        have ha' : (1 : ℤ) ≤ (a j : ℤ) := by exact_mod_cast ha j hj
        obtain ⟨hs, hv⟩ := sameSign_step ha' hr hp
        refine ⟨?_, by simpa only [Int.natAbs_neg] using hv⟩
        change sameSign (r (i + 1)) (-(r (i + 2)))
        unfold sameSign at hs ⊢; omega)
    have hrt : r t = z 1 := by dsimp [r]; congr 1; omega
    have hrts : r (t + 1) = z 0 := by simp [r]
    rw [hr₀, hr₁, hrt, hrts] at grow
    have hpow : 2 ^ (t / 2) ≤ 2 * K := calc
      _ ≤ 2 ^ (t / 2) * ((z (t + 1)).natAbs + (z t).natAbs) :=
        Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := by omega
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
    dsimp [t] at *; omega

end Erdos1002

end

-- Erdos1002.EuclideanTorusCorrelationAction
section

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace Erdos1002
noncomputable section

abbrev EuclideanTorus := UnitAddTorus (Fin 2)

abbrev euclideanTorusHaar : Measure EuclideanTorus := Measure.pi fun _ ↦ AddCircle.haarAddCircle

def euclideanTorusStep (a : ℕ) (x : EuclideanTorus) : EuclideanTorus :=
  ![x 1, x 0 - (a : ℤ) • x 1]

theorem euclideanTorusStep_preserving (a : ℕ) :
    MeasurePreserving (euclideanTorusStep a) euclideanTorusHaar euclideanTorusHaar := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  have shear : MeasurePreserving (fun x : UnitAddCircle × UnitAddCircle ↦
      (x.1, x.2 - (a : ℤ) • x.1)) (μ.prod μ) (μ.prod μ) := by
    apply (MeasurePreserving.id μ).skew_product (g := fun x y ↦ y - (a : ℤ) • x)
    · exact (continuous_snd.sub ((continuous_zsmul (a : ℤ)).comp continuous_fst)).measurable
    · exact .of_forall fun x ↦ (measurePreserving_sub_right μ ((a : ℤ) • x)).map_eq
  have coords := measurePreserving_finTwoArrow μ
  exact (coords.symm MeasurableEquiv.finTwoArrow).comp
    (shear.comp (Measure.measurePreserving_swap.comp coords))

def euclideanTorusComposition (a : ℕ → ℕ) : ℕ → EuclideanTorus → EuclideanTorus
  | 0 => id
  | n + 1 => euclideanTorusComposition a n ∘ euclideanTorusStep (a n)

theorem euclideanTorusComposition_preserving (a : ℕ → ℕ) (m : ℕ) :
    MeasurePreserving (euclideanTorusComposition a m) euclideanTorusHaar euclideanTorusHaar := by
  induction m with
  | zero => exact .id _
  | succ m ih => exact ih.comp (euclideanTorusStep_preserving _)

def euclideanTorusFrequency (a : ℕ → ℕ) (k : Fin 2 → ℤ) : ℕ → Fin 2 → ℤ
  | 0 => k
  | n + 1 => let j := euclideanTorusFrequency a k n
             ![j 1, j 0 - (a n : ℤ) * j 1]

private theorem character_step (a : ℕ) (k : Fin 2 → ℤ) (x : EuclideanTorus) :
    mFourier k (euclideanTorusStep a x) = mFourier ![k 1, k 0 - a * k 1] x := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, euclideanTorusStep,
    Matrix.cons_val_zero, Matrix.cons_val_one, fourier_apply]
  rw [← Circle.coe_mul, ← Circle.coe_mul, ← AddCircle.toCircle_add, ← AddCircle.toCircle_add]
  congr 2
  simp only [smul_sub, sub_smul, smul_smul, mul_comm (k 1) (a : ℤ)]
  abel

theorem euclideanTorusCharacter_comp (a : ℕ → ℕ) (m : ℕ) (k : Fin 2 → ℤ) (x : EuclideanTorus) :
    mFourier k (euclideanTorusComposition a m x) = mFourier (euclideanTorusFrequency a k m) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => exact (ih _).trans (character_step _ _ _)

theorem euclideanTorusFrequency_escape (a : ℕ → ℕ) (m K : ℕ) (k : Fin 2 → ℤ)
    (ha : ∀ i < m, 0 < a i) (hk : k ≠ 0) (hbox : ∀ i, (k i).natAbs ≤ K)
    (hgap : 4 * Nat.log 2 (2 * K) + 3 < m) :
    ∃ i, K < (euclideanTorusFrequency a k m i).natAbs := by
  let f := euclideanTorusFrequency a k
  let z : ℕ → ℤ := fun i ↦ (-1)^i * f i 0
  have first (i : ℕ) : f (i+1) 0 = f i 1 := rfl
  have second (i : ℕ) : f (i+1) 1 = f i 0 - (a i : ℤ) * f i 1 := rfl
  have recur (i : ℕ) : z (i+2) = (a i : ℤ) * z (i+1) + z i := by
    simp only [z, first, second, pow_succ]; ring
  have magnitude (i : ℕ) : (z i).natAbs = (f i 0).natAbs := by simp [z, Int.natAbs_mul, Int.natAbs_pow]
  by_contra! h
  apply (Nat.not_le_of_gt hgap)
  apply euclidean_frequency_endpoint_gap (a := a) (z := z) ha (fun i _ ↦ recur i)
  · by_contra! hn
    apply hk
    have h0 : k 0 = 0 := by simpa [z, f, euclideanTorusFrequency] using hn.1
    have h1 : k 1 = 0 := by simpa [z, f, euclideanTorusFrequency] using hn.2
    funext i; fin_cases i <;> assumption
  · rw [magnitude, magnitude, first]; exact ⟨hbox 0, hbox 1⟩
  · simpa only [magnitude, first] using And.intro (h 0) (h 1)

end
end Erdos1002

end

-- Erdos1002.FourierSeries
section

open MeasureTheory Set
open scoped ComplexConjugate ENNReal Real

namespace Erdos1002

noncomputable section

def sawtoothCircle : AddCircle (1 : ℝ) → ℂ :=
  AddCircle.liftIoc 1 0 fun x : ℝ => (sawtooth x : ℂ)

private theorem sawtooth_memLp_Ioc :
    MemLp (fun x : ℝ => (sawtooth x : ℂ)) 2
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
  apply MemLp.of_bound sawtooth_measurable.complex_ofReal.aestronglyMeasurable (1 / 2)
  filter_upwards with x
  simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_sawtooth_le_half x

theorem sawtoothCircle_memLp :
    MemLp sawtoothCircle 2 (@AddCircle.haarAddCircle (1 : ℝ) inferInstance) := by
  have hIoc : MemLp (fun x : ℝ => (sawtooth x : ℂ)) 2
      (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by
    simpa using sawtooth_memLp_Ioc
  exact (hIoc.memLp_liftIoc.haarAddCircle :
    MemLp (AddCircle.liftIoc 1 0 fun x : ℝ => (sawtooth x : ℂ)) 2
      (@AddCircle.haarAddCircle (1 : ℝ) inferInstance))

def sawtoothL2 : Lp ℂ 2 (@AddCircle.haarAddCircle (1 : ℝ) inferInstance) :=
  sawtoothCircle_memLp.toLp sawtoothCircle

theorem sawtoothL2_coe_ae :
    (sawtoothL2 : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle] sawtoothCircle := by
  exact sawtoothCircle_memLp.coeFn_toLp

def sawtoothFourierCoefficient (m : ℤ) : ℂ :=
  if m = 0 then 0 else 1 / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))

def bernoulliMarkFourierCoefficient (m : ℤ) : ℂ :=
  if m = 0 then 1 / 12 else -(1 / (4 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2))

theorem fourierCoeff_sawtoothL2 (m : ℤ) :
    fourierCoeff (sawtoothL2 : AddCircle (1 : ℝ) → ℂ) m =
      sawtoothFourierCoefficient m := by
  rw [congrFun (fourierCoeff_congr_ae sawtoothL2_coe_ae) m]
  rw [show sawtoothCircle =
      AddCircle.liftIoc 1 0 (fun x : ℝ => (sawtooth x : ℂ)) by rfl]
  rw [fourierCoeff_liftIoc_eq]
  by_cases hm : m = 0
  · subst m
    rw [sawtoothFourierCoefficient]
    simp only [if_pos]
    convert sawtooth_fourierCoeff_zero using 1
    congr 1
    norm_num
  · rw [sawtoothFourierCoefficient, if_neg hm]
    convert sawtooth_fourierCoeff_nonzero m hm using 1
    congr 1
    norm_num

end

end Erdos1002

end

-- Erdos1002.EuclideanTorusCorrelation
section

open MeasureTheory UnitAddTorus Filter
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace Erdos1002
noncomputable section

private abbrev EuclideanTorusCorrelation_H := Lp ℂ 2 euclideanTorusHaar
private abbrev Mode := Fin 2 → ℤ

def euclideanTorusSawtooth (x : EuclideanTorus) : ℝ :=
  sawtooth ((AddCircle.equivIoc 1 0 (x 0) : Set.Ioc (0 : ℝ) (0+1)) : ℝ) *
  sawtooth ((AddCircle.equivIoc 1 0 (x 1) : Set.Ioc (0 : ℝ) (0+1)) : ℝ)

private theorem complex_saw (x : EuclideanTorus) :
    (euclideanTorusSawtooth x : ℂ) = sawtoothCircle (x 0) * sawtoothCircle (x 1) :=
  Complex.ofReal_mul ..

private theorem bound_saw (x : EuclideanTorus) : |euclideanTorusSawtooth x| ≤ 1/4 := by
  unfold euclideanTorusSawtooth
  rw [abs_mul]
  rw [show (1/4 : ℝ) = (1/2)*(1/2) by norm_num]
  exact mul_le_mul (abs_sawtooth_le_half _) (abs_sawtooth_le_half _) (abs_nonneg _) (by norm_num)

private theorem mem_saw : MemLp (fun x ↦ (euclideanTorusSawtooth x : ℂ)) 2 euclideanTorusHaar := by
  have he (i : Fin 2) := measurePreserving_eval (fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) i
  have hs (i : Fin 2) := sawtoothCircle_memLp.aestronglyMeasurable.comp_quasiMeasurePreserving (he i).quasiMeasurePreserving
  apply MemLp.of_bound (f := fun x ↦ (euclideanTorusSawtooth x : ℂ)) _ (1/4)
  · exact .of_forall fun x ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using bound_saw x
  · simp_rw [complex_saw]
    exact (hs 0).mul (hs 1)

private def EuclideanTorusCorrelation_sawL2 : EuclideanTorusCorrelation_H := mem_saw.toLp _

private theorem saw_ae : (EuclideanTorusCorrelation_sawL2 : EuclideanTorus → ℂ) =ᵐ[euclideanTorusHaar]
    (fun x ↦ (euclideanTorusSawtooth x : ℂ)) := mem_saw.coeFn_toLp

private theorem saw_zero : mFourierCoeff EuclideanTorusCorrelation_sawL2 (0 : Mode) = 0 := by
  have hz := fourierCoeff_sawtoothL2 0
  have hcircle : ∫ x, sawtoothCircle x ∂AddCircle.haarAddCircle = 0 := by
    rw [← integral_congr_ae sawtoothL2_coe_ae]
    simpa [fourierCoeff, sawtoothFourierCoefficient] using hz
  unfold mFourierCoeff
  simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul]
  calc
    _ = ∫ x : EuclideanTorus, ∏ i, sawtoothCircle (x i) ∂euclideanTorusHaar := by
      apply integral_congr_ae
      filter_upwards [saw_ae] with x hx
      rw [hx, complex_saw, Fin.prod_univ_two]
    _ = 0 := by
      rw [integral_fintype_prod_eq_prod (fun _ : Fin 2 ↦ sawtoothCircle)]
      simp [hcircle]

private abbrev pull (a : ℕ → ℕ) (m : ℕ) :=
  Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (euclideanTorusComposition_preserving a m)

private theorem pull_mode (a : ℕ → ℕ) (m : ℕ) (k : Mode) :
    pull a m (mFourierLp 2 k) = mFourierLp 2 (euclideanTorusFrequency a k m) := by
  apply Lp.ext
  have h := euclideanTorusComposition_preserving a m
  filter_upwards [Lp.coeFn_compMeasurePreserving (mFourierLp 2 k) h,
    h.quasiMeasurePreserving.ae_eq_comp (coeFn_mFourierLp 2 k),
    coeFn_mFourierLp 2 (euclideanTorusFrequency a k m)] with x hx hy hz
  exact hx.trans (hy.trans ((euclideanTorusCharacter_comp a m k x).trans hz.symm))

private abbrev polynomial (S : Finset Mode) : EuclideanTorusCorrelation_H := ∑ k ∈ S, mFourierCoeff EuclideanTorusCorrelation_sawL2 k • mFourierLp 2 k

private theorem polynomial_cancel (S : Finset Mode) (a : ℕ → ℕ) (m K : ℕ)
    (ha : ∀ i < m, 0 < a i) (hK : ∀ k ∈ S, ∀ i, (k i).natAbs ≤ K)
    (hgap : 4 * Nat.log 2 (2*K) + 3 < m) :
    inner ℂ (polynomial S) (pull a m (polynomial S)) = 0 := by
  classical
  unfold polynomial
  rw [map_sum, sum_inner]
  apply Finset.sum_eq_zero
  intro j hj
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hz : k = 0
  · simp [hz, saw_zero]
  · obtain ⟨i, hi⟩ := euclideanTorusFrequency_escape a m K k ha hz (hK k hk) hgap
    have hne : j ≠ euclideanTorusFrequency a k m := by
      intro h; rw [← h] at hi; exact (not_lt_of_ge (hK j hj i)) hi
    rw [map_smul, pull_mode, inner_smul_left, inner_smul_right,
      (orthonormal_iff_ite.mp orthonormal_mFourier), ite_eq_right hne]
    simp

private theorem stationary_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (a : ℕ → ℕ) (m : ℕ), M ≤ m → (∀ i < m, 0 < a i) →
      ‖inner ℂ EuclideanTorusCorrelation_sawL2 (pull a m EuclideanTorusCorrelation_sawL2)‖ < ε := by
  classical
  let δ := min 1 (ε / (2 * ‖EuclideanTorusCorrelation_sawL2‖ + 1))
  have hd : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp (hasSum_mFourier_series_L2 EuclideanTorusCorrelation_sawL2)) δ hd
  have herr : ‖polynomial S - EuclideanTorusCorrelation_sawL2‖ < δ := by simpa only [dist_eq_norm] using hS S le_rfl
  have hδ : δ ≤ 1 := min_le_left ..
  have hP : ‖polynomial S‖ ≤ ‖EuclideanTorusCorrelation_sawL2‖ + 1 := by linarith [norm_sub_norm_le (polynomial S) EuclideanTorusCorrelation_sawL2]
  let K := S.sup fun k ↦ max (k 0).natAbs (k 1).natAbs
  have hK (k : Mode) (hk : k ∈ S) (i : Fin 2) : (k i).natAbs ≤ K := by
    apply le_trans _ (Finset.le_sup (f := fun k : Mode ↦ max (k 0).natAbs (k 1).natAbs) hk)
    fin_cases i <;> simp
  refine ⟨4 * Nat.log 2 (2*K) + 4, ?_⟩
  intro a m hm ha
  have hcancel := polynomial_cancel S a m K ha hK (by omega)
  have heq : inner ℂ EuclideanTorusCorrelation_sawL2 (pull a m EuclideanTorusCorrelation_sawL2) =
      inner ℂ (EuclideanTorusCorrelation_sawL2 - polynomial S) (pull a m EuclideanTorusCorrelation_sawL2) +
      inner ℂ (polynomial S) (pull a m (EuclideanTorusCorrelation_sawL2 - polynomial S)) := by
    rw [map_sub, inner_sub_left, inner_sub_right, hcancel]; ring
  rw [heq]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ ‖EuclideanTorusCorrelation_sawL2 - polynomial S‖ * ‖EuclideanTorusCorrelation_sawL2‖ + ‖polynomial S‖ * ‖EuclideanTorusCorrelation_sawL2 - polynomial S‖ := by
      simpa only [LinearIsometry.norm_map] using add_le_add
        (norm_inner_le_norm (𝕜 := ℂ) (EuclideanTorusCorrelation_sawL2 - polynomial S) (pull a m EuclideanTorusCorrelation_sawL2))
        (norm_inner_le_norm (𝕜 := ℂ) (polynomial S) (pull a m (EuclideanTorusCorrelation_sawL2 - polynomial S)))
    _ ≤ ‖polynomial S - EuclideanTorusCorrelation_sawL2‖ * (2 * ‖EuclideanTorusCorrelation_sawL2‖ + 1) := by
      rw [norm_sub_rev EuclideanTorusCorrelation_sawL2]; nlinarith [mul_le_mul_of_nonneg_right hP (norm_nonneg (polynomial S - EuclideanTorusCorrelation_sawL2))]
    _ < ε := (lt_div_iff₀ (by positivity)).mp (herr.trans_le (min_le_right ..))

def euclideanTorusWord (w : List ℕ) :=
  euclideanTorusComposition (fun i ↦ w.reverse[i]?.getD 0) w.length

theorem euclideanTorusWord_preserving (w : List ℕ) :
    MeasurePreserving (euclideanTorusWord w) euclideanTorusHaar euclideanTorusHaar :=
  euclideanTorusComposition_preserving _ _

theorem euclideanTorusSawtooth_uniform_decorrelation (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ w : List ℕ, M ≤ w.length → (∀ a ∈ w, 0 < a) →
      |∫ x, euclideanTorusSawtooth x * euclideanTorusSawtooth (euclideanTorusWord w x)
        ∂euclideanTorusHaar| < ε := by
  obtain ⟨M, hM⟩ := stationary_bound ε hε
  refine ⟨M, ?_⟩
  intro w hm hw
  let a := fun i : ℕ ↦ w.reverse[i]?.getD 0
  have ha (i : ℕ) (hi : i < w.length) : 0 < a i := by
    have hrev : i < w.reverse.length := by simpa using hi
    simpa only [a, List.getElem?_eq_getElem hrev, Option.getD_some] using
      hw (w.reverse[i]) (List.mem_reverse.mp (List.getElem_mem hrev))
  have h := hM a w.length hm ha
  have hmp := euclideanTorusWord_preserving w
  have heq : inner ℂ EuclideanTorusCorrelation_sawL2 (pull a w.length EuclideanTorusCorrelation_sawL2) =
      ((∫ x, euclideanTorusSawtooth x * euclideanTorusSawtooth (euclideanTorusWord w x) ∂euclideanTorusHaar : ℝ) : ℂ) := by
    rw [L2.inner_def]
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := euclideanTorusHaar)
      (f := fun x ↦ euclideanTorusSawtooth x * euclideanTorusSawtooth (euclideanTorusWord w x)))
    apply integral_congr_ae
    filter_upwards [saw_ae, Lp.coeFn_compMeasurePreserving EuclideanTorusCorrelation_sawL2 hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp saw_ae] with x hx hy hz
    change inner ℂ (EuclideanTorusCorrelation_sawL2 x) (Lp.compMeasurePreserving _ hmp EuclideanTorusCorrelation_sawL2 x) = _
    rw [hx, hy, hz]
    simp [RCLike.inner_apply, Function.comp_def, mul_comm]
  simpa only [heq, Complex.norm_real, Real.norm_eq_abs] using h

end
end Erdos1002

end

-- Erdos1002.ResonanceGaussCoordinateBridge
section

open Set

namespace Erdos1002

noncomputable section

def gaussPrefixMarkedPoint (N n : ℕ) (w : PositiveDigitWord n)
    (x : ℝ) : ℝ × ℝ × ℝ :=
  (Real.log (cfTerminalDenominator w.1 : ℝ) / Real.log (N : ℝ),
    (-1 : ℝ) ^ n * Real.log (N : ℝ) *
      gaussApproximationCoordinate n x,
    Int.fract
      (((-1 : ℝ) ^ n * (N : ℝ) *
          gaussApproximationCoordinate n x) /
        cfTerminalDenominator w.1))

end

end Erdos1002

end

-- Erdos1002.CompoundPoisson
section

open scoped ENNReal NNReal Nat

open MeasureTheory Real Set Filter Topology

namespace Erdos1002

open ProbabilityTheory

noncomputable def poissonPMFReal (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n !

lemma poissonPMFReal_nonneg {r : ℝ≥0} {n : ℕ} : 0 ≤ poissonPMFReal r n := by
  unfold poissonPMFReal
  positivity

lemma poissonPMFRealSum (r : ℝ≥0) : HasSum (poissonPMFReal r) 1 :=
  hasSum_one_poissonMeasure r

noncomputable def poissonPMF (r : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (poissonPMFReal r n)

lemma poissonPMF_toReal (r : ℝ≥0) (n : ℕ) :
    (poissonPMF r n).toReal = poissonPMFReal r n :=
  ENNReal.toReal_ofReal poissonPMFReal_nonneg

theorem integral_pow_poissonMeasure (r : ℝ≥0) (z : ℂ) :
    ∫ n : ℕ, z ^ n ∂(poissonMeasure r) =
      Complex.exp ((r : ℂ) * (z - 1)) := by
  rw [integral_poissonMeasure]
  simp_rw [Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_natCast]
  rw [show (fun n : ℕ ↦ Complex.exp (-(r : ℂ)) * (r : ℂ) ^ n / n ! * z ^ n) =
      (fun n : ℕ ↦ Complex.exp (-(r : ℂ)) * (((r : ℂ) * z) ^ n / n !)) by
    funext n
    rw [mul_pow]
    ring]
  rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq,
    ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]
  congr 1
  ring

noncomputable def fixedJumpPoissonMeasure (r : ℝ≥0) (x : ℝ) : Measure ℝ :=
  (poissonMeasure r).map (fun n : ℕ ↦ (n : ℝ) * x)

theorem charFun_fixedJumpPoissonMeasure (r : ℝ≥0) (x t : ℝ) :
    charFun (fixedJumpPoissonMeasure r x) t =
      Complex.exp ((r : ℂ) * (Complex.exp (t * x * Complex.I) - 1)) := by
  unfold fixedJumpPoissonMeasure
  simp_rw [mul_comm (↑_ : ℝ) x]
  rw [charFun_map_mul_comp (f := Nat.cast) .of_discrete, charFun_map_cast_poissonMeasure]
  simp [mul_comm x t]

theorem charFun_map_finset_sum_eq_prod
    {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X P) (s : Finset ι) (t : ℝ) :
    charFun (P.map (fun ω ↦ ∑ i ∈ s, X i ω)) t =
      ∏ i ∈ s, charFun (P.map (X i)) t := by
  simpa only [Finset.prod_apply] using congrFun
    ((hIndep.restrict s).charFun_map_fun_finsetSum_eq_prod (fun i _ ↦ (hX i).aemeasurable)) t

theorem charFun_independent_fixedJumpPoisson_sum
    {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X P) (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hLaw : ∀ i, HasLaw (X i) (fixedJumpPoissonMeasure (rate i) (jump i)) P)
    (s : Finset ι) (t : ℝ) :
    charFun (P.map (fun ω ↦ ∑ i ∈ s, X i ω)) t =
      ∏ i ∈ s, Complex.exp ((rate i : ℂ) *
        (Complex.exp (t * jump i * Complex.I) - 1)) := by
  rw [charFun_map_finset_sum_eq_prod P X hX hIndep s t]
  apply Finset.prod_congr rfl
  intro i hi
  rw [(hLaw i).map_eq, charFun_fixedJumpPoissonMeasure]

theorem charFun_independent_fixedJumpPoisson_sum_exp
    {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X P) (rate : ι → ℝ≥0) (jump : ι → ℝ)
    (hLaw : ∀ i, HasLaw (X i) (fixedJumpPoissonMeasure (rate i) (jump i)) P)
    (s : Finset ι) (t : ℝ) :
    charFun (P.map (fun ω ↦ ∑ i ∈ s, X i ω)) t =
      Complex.exp (∑ i ∈ s, (rate i : ℂ) *
        (Complex.exp (t * jump i * Complex.I) - 1)) := by
  rw [charFun_independent_fixedJumpPoisson_sum P X hX hIndep rate jump hLaw s t]
  rw [Complex.exp_sum]

end Erdos1002

end

-- Erdos1002.PoissonFactorialConvergence
section

open Finset Filter MeasureTheory Real Set Topology
open scoped BigOperators ENNReal NNReal Nat Topology

namespace Erdos1002

noncomputable section

namespace Poisson

open ProbabilityTheory

end Poisson

namespace FactorialMomentMethod

open ProbabilityTheory

def poissonProbabilityMeasure (r : ℝ≥0) : ProbabilityMeasure ℕ :=
  ⟨poissonMeasure r, inferInstance⟩

private lemma choose_mul_choose_sub_eq_descFactorial_div (x j k : ℕ) :
    (x.choose j : ℝ) * ((x - j).choose k : ℝ) =
      (x.descFactorial (j + k) : ℝ) / ((j ! : ℝ) * (k ! : ℝ)) := by
  have hnat :
      (j ! * k !) * (x.choose j * (x - j).choose k) =
        x.descFactorial (j + k) := by
    calc
      (j ! * k !) * (x.choose j * (x - j).choose k) =
          (x - j).descFactorial k * x.descFactorial j := by
        rw [Nat.descFactorial_eq_factorial_mul_choose,
          Nat.descFactorial_eq_factorial_mul_choose]
        ring
      _ = x.descFactorial (j + k) := by
        simpa using Nat.descFactorial_mul_descFactorial
          (n := x) (k := j) (m := j + k) (Nat.le_add_right j k)
  have hreal :
      ((j ! : ℝ) * (k ! : ℝ)) *
          ((x.choose j : ℝ) * ((x - j).choose k : ℝ)) =
        (x.descFactorial (j + k) : ℝ) := by
    exact_mod_cast hnat
  field_simp
  nlinarith

private lemma alternating_sum_choose_eq (y K : ℕ) (hy : 0 < y) :
    (∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * (y.choose k : ℝ)) =
      (-1 : ℝ) ^ K * ((y - 1).choose K : ℝ) := by
  have h := Int.alternating_sum_range_choose_eq_choose (n := y - 1) (m := K)
  rw [Nat.sub_add_cancel hy] at h
  exact_mod_cast h

lemma alternating_sum_choose_zero (K : ℕ) :
    (∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ((0 : ℕ).choose k : ℝ)) = 1 := by
  rw [sum_eq_single 0]
  · simp
  · intro b hb hb0
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb0)]
    simp
  · simp

def bonferroni (j K x : ℕ) : ℝ :=
  (x.choose j : ℝ) *
    ∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ((x - j).choose k : ℝ)

lemma bonferroni_odd_le_indicator (j q x : ℕ) :
    bonferroni j (2 * q + 1) x ≤ if x = j then 1 else 0 := by
  rcases lt_trichotomy x j with hx | rfl | hx
  · simp [bonferroni, Nat.choose_eq_zero_of_lt hx, hx.ne]
  · simp [bonferroni, alternating_sum_choose_zero]
  · have hy : 0 < x - j := Nat.sub_pos_of_lt hx
    rw [ite_eq_right hx.ne']
    rw [bonferroni, alternating_sum_choose_eq (x - j) (2 * q + 1) hy]
    simp [pow_succ, pow_mul]
    positivity

lemma indicator_le_bonferroni_even (j q x : ℕ) :
    (if x = j then 1 else 0) ≤ bonferroni j (2 * q) x := by
  rcases lt_trichotomy x j with hx | rfl | hx
  · simp [bonferroni, Nat.choose_eq_zero_of_lt hx, hx.ne]
  · simp [bonferroni, alternating_sum_choose_zero]
  · have hy : 0 < x - j := Nat.sub_pos_of_lt hx
    rw [ite_eq_right hx.ne']
    rw [bonferroni, alternating_sum_choose_eq (x - j) (2 * q) hy]
    simp only [pow_mul, neg_one_sq, one_pow]
    positivity

lemma bonferroni_eq_sum_descFactorial (j K x : ℕ) :
    bonferroni j K x =
      ∑ k ∈ range (K + 1),
        ((-1 : ℝ) ^ k / ((j ! : ℝ) * (k ! : ℝ))) *
          (x.descFactorial (j + k) : ℝ) := by
  rw [bonferroni, mul_sum]
  apply sum_congr rfl
  intro k _
  calc
    (x.choose j : ℝ) * ((-1 : ℝ) ^ k * ((x - j).choose k : ℝ)) =
        (-1 : ℝ) ^ k * ((x.choose j : ℝ) * ((x - j).choose k : ℝ)) := by ring
    _ = _ := by
      rw [choose_mul_choose_sub_eq_descFactorial_div]
      ring

def atomIndicator {α : Type*} [DecidableEq α] (j x : α) : ℝ := if x = j then 1 else 0

private lemma atomIndicator_eq {α : Type*} [DecidableEq α] (j : α) :
    atomIndicator j = ({j} : Set α).indicator 1 := by
  funext x
  by_cases h : x = j <;> simp [atomIndicator, h]

lemma integrable_atomIndicator {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (j : α) :
    Integrable (atomIndicator j) μ := by
  rw [atomIndicator_eq]
  exact (integrable_const (1 : ℝ)).indicator (measurableSet_singleton j)

lemma integral_atomIndicator {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (j : α) :
    ∫ x, atomIndicator j x ∂μ = μ.real {j} := by
  rw [atomIndicator_eq, integral_indicator_one (measurableSet_singleton j)]

def atomSeries (r : ℝ≥0) (j k : ℕ) : ℝ :=
  ((-1 : ℝ) ^ k / ((j ! : ℝ) * (k ! : ℝ))) * (r : ℝ) ^ (j + k)

private lemma hasSum_atomSeries (r : ℝ≥0) (j : ℕ) :
    HasSum (atomSeries r j) (poissonPMFReal r j) := by
  let c : ℝ := (r : ℝ) ^ j / (j ! : ℝ)
  have hbase := NormedSpace.expSeries_div_hasSum_exp (-(r : ℝ))
  have hscaled :
      HasSum (fun k : ℕ ↦ c * ((-(r : ℝ)) ^ k / (k ! : ℝ)))
        (c * NormedSpace.exp (-(r : ℝ))) := by
    exact HasSum.mul_left c hbase
  have hterms :
      HasSum (atomSeries r j) (c * NormedSpace.exp (-(r : ℝ))) := by
    apply HasSum.congr_fun hscaled
    intro k
    unfold atomSeries c
    rw [neg_pow, pow_add]
    field_simp
    ring
  convert hterms using 1
  unfold c poissonPMFReal
  rw [← Real.exp_eq_exp_ℝ]
  ring

lemma tendsto_even_truncation (r : ℝ≥0) (j : ℕ) :
    Tendsto (fun q : ℕ ↦ ∑ k ∈ range (2 * q + 1), atomSeries r j k)
      atTop (𝓝 (poissonPMFReal r j)) := by
  have hindex : Tendsto (fun q : ℕ ↦ 2 * q + 1) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with q hq
    omega
  exact (hasSum_atomSeries r j).tendsto_sum_nat.comp hindex

lemma tendsto_odd_truncation (r : ℝ≥0) (j : ℕ) :
    Tendsto (fun q : ℕ ↦ ∑ k ∈ range (2 * q + 2), atomSeries r j k)
      atTop (𝓝 (poissonPMFReal r j)) := by
  have hindex : Tendsto (fun q : ℕ ↦ 2 * q + 2) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with q hq
    omega
  exact (hasSum_atomSeries r j).tendsto_sum_nat.comp hindex

lemma tendsto_of_limits_of_bounds {a : ℕ → ℝ} {lower upper : ℕ → ℕ → ℝ}
    {L U : ℕ → ℝ} {c : ℝ} (hL : Tendsto L atTop (𝓝 c)) (hU : Tendsto U atTop (𝓝 c))
    (hl : ∀ q, Tendsto (lower q) atTop (𝓝 (L q)))
    (hu : ∀ q, Tendsto (upper q) atTop (𝓝 (U q)))
    (hla : ∀ q n, lower q n ≤ a n) (hau : ∀ q n, a n ≤ upper q n) :
    Tendsto a atTop (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨q, hq⟩ := (hL.eventually_const_lt hb).exists
    filter_upwards [(hl q).eventually_const_lt hq] with n hn using hn.trans_le (hla q n)
  · intro b hb
    obtain ⟨q, hq⟩ := (hU.eventually_lt_const hb).exists
    filter_upwards [(hu q).eventually_lt_const hq] with n hn using (hau q n).trans_lt hn

theorem tendsto_probabilityMeasure_of_real_singletons
    {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [TopologicalSpace α] [OpensMeasurableSpace α]
    (μs : ℕ → ProbabilityMeasure α) (μ : ProbabilityMeasure α)
    (hPoint : ∀ x, Tendsto (fun n ↦ (μs n : Measure α).real {x}) atTop
      (𝓝 ((μ : Measure α).real {x}))) : Tendsto μs atTop (𝓝 μ) := by
  classical
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G _
  have hsum (ρ : Measure α) : (∑' x : G, ρ {(x : α)}) = ρ G :=
    tsum_measure_preimage_singleton (f := id) (Set.to_countable G) (fun x _ ↦ measurableSet_singleton x)
  rw [← hsum μ, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hconv := tendsto_finsetSum s fun x _ ↦
    (ENNReal.tendsto_toReal_iff (fun n ↦ measure_ne_top (μs n : Measure α) {(x : α)})
      (measure_ne_top (μ : Measure α) {(x : α)})).mp (hPoint x)
  rw [← hconv.liminf_eq]
  exact Filter.liminf_le_liminf (.of_forall fun n ↦
    (hsum (μs n)).symm ▸ sum_le_tsum s)

end FactorialMomentMethod

end

end Erdos1002

end

-- Erdos1002.MultivariatePoissonFactorial
section

open Finset Filter MeasureTheory Real Set Topology
open scoped BigOperators ENNReal NNReal Nat Topology

namespace Erdos1002

noncomputable section

namespace MultivariateFactorialMomentMethod

open ProbabilityTheory FactorialMomentMethod

variable {ι : Type*} [Fintype ι]

def mixedDescFactorial (k x : ι → ℕ) : ℝ :=
  ∏ i, (x i).descFactorial (k i)

def mixedFactorialMoment (μ : ProbabilityMeasure (ι → ℕ)) (k : ι → ℕ) : ℝ :=
  ∫ x, mixedDescFactorial k x ∂(μ : Measure (ι → ℕ))

@[simp] theorem mixedDescFactorial_zero (x : ι → ℕ) :
    mixedDescFactorial (fun _i ↦ 0) x = 1 := by
  unfold mixedDescFactorial
  simp

@[simp] theorem mixedFactorialMoment_zero
    (μ : ProbabilityMeasure (ι → ℕ)) :
    mixedFactorialMoment μ (fun _i ↦ 0) = 1 := by
  unfold mixedFactorialMoment
  simp

@[simp] theorem prod_pow_zero (r : ι → ℝ) :
    (∏ i, r i ^ (0 : ℕ)) = 1 := by
  simp

def independentPoissonProbabilityMeasure (r : ι → ℝ≥0) :
    ProbabilityMeasure (ι → ℕ) :=
  ProbabilityMeasure.pi
    (fun i ↦ FactorialMomentMethod.poissonProbabilityMeasure (r i))

private lemma bonferroni_even_nonneg (j q x : ℕ) :
    0 ≤ bonferroni j (2 * q) x := by
  have hif : 0 ≤ (if x = j then (1 : ℝ) else 0) := by positivity
  exact hif.trans
    (indicator_le_bonferroni_even j q x)

private lemma bonferroni_odd_le_even (j q x : ℕ) :
    bonferroni j (2 * q + 1) x ≤
      bonferroni j (2 * q) x :=
  (bonferroni_odd_le_indicator j q x).trans
    (indicator_le_bonferroni_even j q x)

private def atomCoefficient (j k : ι → ℕ) : ℝ :=
  ∏ i, ((-1 : ℝ) ^ (k i) / (((j i) ! : ℝ) * ((k i) ! : ℝ)))

private def rectangularBonferroni (j K x : ι → ℕ) : ℝ :=
  ∏ i, bonferroni (j i) (K i) (x i)

private def truncationBox (K : ι → ℕ) : Finset (ι → ℕ) :=
  by
    classical
    exact Fintype.piFinset (fun i ↦ range (K i + 1))

private lemma rectangularBonferroni_eq_sum (j K x : ι → ℕ) :
    rectangularBonferroni j K x =
      ∑ k ∈ truncationBox K,
        atomCoefficient j k * mixedDescFactorial (j + k) x := by
  classical
  simp_rw [rectangularBonferroni, bonferroni_eq_sum_descFactorial]
  rw [Finset.prod_univ_sum]
  apply sum_congr rfl
  intro k hk
  rw [atomCoefficient, mixedDescFactorial]
  simp only [Pi.add_apply]
  rw [← Finset.prod_mul_distrib]

private lemma integrable_rectangularBonferroni
    (μ : Measure (ι → ℕ)) (j K : ι → ℕ)
    (hInt : ∀ k : ι → ℕ, Integrable (mixedDescFactorial k) μ) :
    Integrable (rectangularBonferroni j K) μ := by
  classical
  have hfun : rectangularBonferroni j K = fun x ↦
      ∑ k ∈ truncationBox K,
        atomCoefficient j k * mixedDescFactorial (j + k) x := by
    funext x
    exact rectangularBonferroni_eq_sum j K x
  rw [hfun]
  apply integrable_finsetSum
  intro k hk
  exact (hInt (j + k)).const_mul _

private lemma integral_rectangularBonferroni
    (μ : Measure (ι → ℕ)) (j K : ι → ℕ)
    (hInt : ∀ k : ι → ℕ, Integrable (mixedDescFactorial k) μ) :
    ∫ x, rectangularBonferroni j K x ∂μ =
      ∑ k ∈ truncationBox K,
        atomCoefficient j k * ∫ x, mixedDescFactorial (j + k) x ∂μ := by
  classical
  have hfun : rectangularBonferroni j K = fun x ↦
      ∑ k ∈ truncationBox K,
        atomCoefficient j k * mixedDescFactorial (j + k) x := by
    funext x
    exact rectangularBonferroni_eq_sum j K x
  rw [hfun, integral_finsetSum]
  · apply sum_congr rfl
    intro k hk
    exact integral_const_mul _ _
  · intro k hk
    exact (hInt (j + k)).const_mul _

private def rectangularLimit (r : ι → ℝ≥0) (j K : ι → ℕ) : ℝ :=
  ∑ k ∈ truncationBox K,
    atomCoefficient j k * ∏ i, (r i : ℝ) ^ (j i + k i)

private lemma tendsto_integral_rectangularBonferroni
    (μs : ℕ → ProbabilityMeasure (ι → ℕ)) (r : ι → ℝ≥0)
    (j K : ι → ℕ)
    (hInt : ∀ n k, Integrable (mixedDescFactorial k)
      (μs n : Measure (ι → ℕ)))
    (hFac : ∀ k, Tendsto (fun n ↦ mixedFactorialMoment (μs n) k) atTop
      (𝓝 (∏ i, (r i : ℝ) ^ (k i)))) :
    Tendsto
      (fun n ↦ ∫ x, rectangularBonferroni j K x ∂(μs n : Measure (ι → ℕ)))
      atTop (𝓝 (rectangularLimit r j K)) := by
  classical
  have hfun :
      (fun n ↦ ∫ x, rectangularBonferroni j K x ∂(μs n : Measure (ι → ℕ))) =
        fun n ↦ ∑ k ∈ truncationBox K,
          atomCoefficient j k * mixedFactorialMoment (μs n) (j + k) := by
    funext n
    exact integral_rectangularBonferroni (μs n : Measure (ι → ℕ)) j K (hInt n)
  rw [hfun]
  apply tendsto_finsetSum
  intro k hk
  exact (hFac (j + k)).const_mul _

private lemma rectangularLimit_eq_prod (r : ι → ℝ≥0) (j K : ι → ℕ) :
    rectangularLimit r j K =
      ∏ i, ∑ k ∈ range (K i + 1), atomSeries (r i) (j i) k := by
  classical
  rw [rectangularLimit, Finset.prod_univ_sum]
  apply sum_congr rfl
  intro k hk
  simp only [atomCoefficient, atomSeries]
  rw [← Finset.prod_mul_distrib]

private def evenTruncation (q : ℕ) : ι → ℕ := fun _ ↦ 2 * q

private def oddAtTruncation (q : ℕ) (i : ι) : ι → ℕ :=
  by
    classical
    exact Function.update (evenTruncation q) i (2 * q + 1)

private def otherIndices (i : ι) : Finset ι := by
  classical
  exact Finset.univ.erase i

def jointPoissonMass (r : ι → ℝ≥0) (j : ι → ℕ) : ℝ :=
  ∏ i, poissonPMFReal (r i) (j i)

private lemma tendsto_rectangularLimit_even (r : ι → ℝ≥0) (j : ι → ℕ) :
    Tendsto (fun q ↦ rectangularLimit r j (evenTruncation q)) atTop
      (𝓝 (jointPoissonMass r j)) := by
  classical
  simp_rw [rectangularLimit_eq_prod, evenTruncation]
  exact tendsto_finsetProd univ (fun i hi ↦ tendsto_even_truncation (r i) (j i))

private lemma tendsto_rectangularLimit_oddAt
    (r : ι → ℝ≥0) (j : ι → ℕ) (i : ι) :
    Tendsto (fun q ↦ rectangularLimit r j (oddAtTruncation q i)) atTop
      (𝓝 (jointPoissonMass r j)) := by
  classical
  simp_rw [rectangularLimit_eq_prod]
  apply tendsto_finsetProd univ
  intro h hh
  by_cases hhi : h = i
  · subst h
    simpa [oddAtTruncation] using tendsto_odd_truncation (r i) (j i)
  · simpa [oddAtTruncation, hhi, evenTruncation] using
      tendsto_even_truncation (r h) (j h)

private def upperBonferroni (j : ι → ℕ) (q : ℕ) (x : ι → ℕ) : ℝ :=
  rectangularBonferroni j (evenTruncation q) x

private def oddAtBonferroni
    (j : ι → ℕ) (q : ℕ) (i : ι) (x : ι → ℕ) : ℝ :=
  rectangularBonferroni j (oddAtTruncation q i) x

private def lowerBonferroni (j : ι → ℕ) (q : ℕ) (x : ι → ℕ) : ℝ :=
  upperBonferroni j q x -
    ∑ i, (upperBonferroni j q x - oddAtBonferroni j q i x)

private lemma upperBonferroni_nonneg (j : ι → ℕ) (q : ℕ) (x : ι → ℕ) :
    0 ≤ upperBonferroni j q x := by
  classical
  apply Finset.prod_nonneg
  intro i hi
  exact bonferroni_even_nonneg (j i) q (x i)

private lemma upperBonferroni_eq_one (j : ι → ℕ) (q : ℕ) :
    upperBonferroni j q j = 1 := by
  classical
  apply Finset.prod_eq_one
  intro i hi
  simp [bonferroni, evenTruncation, alternating_sum_choose_zero]

private lemma oddAtBonferroni_eq_one (j : ι → ℕ) (q : ℕ) (i : ι) :
    oddAtBonferroni j q i j = 1 := by
  classical
  apply Finset.prod_eq_one
  intro h hh
  simp [oddAtTruncation, bonferroni, alternating_sum_choose_zero]

private lemma oddAtBonferroni_factor
    (j : ι → ℕ) (q : ℕ) (i : ι) (x : ι → ℕ) :
    oddAtBonferroni j q i x =
      bonferroni (j i) (2 * q + 1) (x i) *
        ∏ h ∈ otherIndices i,
          bonferroni (j h) (2 * q) (x h) := by
  classical
  rw [oddAtBonferroni, rectangularBonferroni,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
  simp only [oddAtTruncation, Function.update_self]
  congr 1
  simp only [otherIndices, Finset.sdiff_singleton_eq_erase]
  apply prod_congr rfl
  intro h hh
  have hne : h ≠ i := by
    simpa [otherIndices] using ne_of_mem_erase hh
  simp [hne, evenTruncation]

private lemma upperBonferroni_factor
    (j : ι → ℕ) (q : ℕ) (i : ι) (x : ι → ℕ) :
    upperBonferroni j q x =
      bonferroni (j i) (2 * q) (x i) *
        ∏ h ∈ otherIndices i,
          bonferroni (j h) (2 * q) (x h) := by
  classical
  rw [upperBonferroni, rectangularBonferroni,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
  simp only [evenTruncation]
  rw [show (Finset.univ : Finset ι) \ {i} = otherIndices i by
    exact (Finset.sdiff_singleton_eq_erase i Finset.univ).trans rfl]

private lemma oddAtBonferroni_le_upper
    (j : ι → ℕ) (q : ℕ) (i : ι) (x : ι → ℕ) :
    oddAtBonferroni j q i x ≤ upperBonferroni j q x := by
  rw [oddAtBonferroni_factor, upperBonferroni_factor]
  exact mul_le_mul_of_nonneg_right
    (bonferroni_odd_le_even (j i) q (x i))
    (Finset.prod_nonneg fun h hh ↦
      bonferroni_even_nonneg (j h) q (x h))

private lemma atomIndicator_le_upperBonferroni
    (j : ι → ℕ) (q : ℕ) (x : ι → ℕ) :
    atomIndicator j x ≤ upperBonferroni j q x := by
  by_cases hx : x = j
  · subst x
    simp [atomIndicator, upperBonferroni_eq_one]
  · simp [atomIndicator, hx, upperBonferroni_nonneg]

private lemma lowerBonferroni_le_atomIndicator
    (j : ι → ℕ) (q : ℕ) (x : ι → ℕ) :
    lowerBonferroni j q x ≤ atomIndicator j x := by
  classical
  by_cases hx : x = j
  · subst x
    simp [lowerBonferroni, atomIndicator, upperBonferroni_eq_one,
      oddAtBonferroni_eq_one]
  · have hex : ∃ i, x i ≠ j i := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨i, hi⟩ := hex
    have hodd_nonpos : oddAtBonferroni j q i x ≤ 0 := by
      rw [oddAtBonferroni_factor]
      have hcoord : bonferroni (j i) (2 * q + 1) (x i) ≤ 0 := by
        simpa [hi] using bonferroni_odd_le_indicator (j i) q (x i)
      exact mul_nonpos_of_nonpos_of_nonneg hcoord
        (Finset.prod_nonneg fun h hh ↦
          bonferroni_even_nonneg (j h) q (x h))
    have hcorrection :
        upperBonferroni j q x - oddAtBonferroni j q i x ≤
          ∑ h, (upperBonferroni j q x - oddAtBonferroni j q h x) := by
      simpa using
        (Finset.single_le_sum
          (s := (Finset.univ : Finset ι))
          (f := fun h ↦ upperBonferroni j q x - oddAtBonferroni j q h x)
          (fun h hh ↦ sub_nonneg.mpr (oddAtBonferroni_le_upper j q h x))
          (Finset.mem_univ i))
    rw [atomIndicator, ite_eq_right hx, lowerBonferroni]
    linarith

private def upperLimit (r : ι → ℝ≥0) (j : ι → ℕ) (q : ℕ) : ℝ :=
  rectangularLimit r j (evenTruncation q)

private def oddAtLimit (r : ι → ℝ≥0) (j : ι → ℕ) (q : ℕ) (i : ι) : ℝ :=
  rectangularLimit r j (oddAtTruncation q i)

private def lowerLimit (r : ι → ℝ≥0) (j : ι → ℕ) (q : ℕ) : ℝ :=
  upperLimit r j q - ∑ i, (upperLimit r j q - oddAtLimit r j q i)

private lemma tendsto_upperLimit (r : ι → ℝ≥0) (j : ι → ℕ) :
    Tendsto (upperLimit r j) atTop (𝓝 (jointPoissonMass r j)) := by
  exact tendsto_rectangularLimit_even r j

private lemma tendsto_oddAtLimit
    (r : ι → ℝ≥0) (j : ι → ℕ) (i : ι) :
    Tendsto (fun q ↦ oddAtLimit r j q i) atTop (𝓝 (jointPoissonMass r j)) := by
  simpa [oddAtLimit] using tendsto_rectangularLimit_oddAt r j i

private lemma tendsto_lowerLimit (r : ι → ℝ≥0) (j : ι → ℕ) :
    Tendsto (lowerLimit r j) atTop (𝓝 (jointPoissonMass r j)) := by
  have hu := tendsto_upperLimit r j
  have hc : Tendsto
      (fun q ↦ ∑ i, (upperLimit r j q - oddAtLimit r j q i)) atTop
      (𝓝 (∑ _i : ι, (jointPoissonMass r j - jointPoissonMass r j))) := by
    apply tendsto_finsetSum univ
    intro i hi
    exact hu.sub (tendsto_oddAtLimit r j i)
  simpa only [lowerLimit, sub_self, sum_const_zero, sub_zero] using! hu.sub hc

private lemma integrable_upperBonferroni
    (μ : Measure (ι → ℕ)) (j : ι → ℕ) (q : ℕ)
    (hInt : ∀ k : ι → ℕ, Integrable (mixedDescFactorial k) μ) :
    Integrable (upperBonferroni j q) μ := by
  exact integrable_rectangularBonferroni μ j (evenTruncation q) hInt

private lemma integrable_oddAtBonferroni
    (μ : Measure (ι → ℕ)) (j : ι → ℕ) (q : ℕ) (i : ι)
    (hInt : ∀ k : ι → ℕ, Integrable (mixedDescFactorial k) μ) :
    Integrable (oddAtBonferroni j q i) μ := by
  exact integrable_rectangularBonferroni μ j (oddAtTruncation q i) hInt

private lemma integrable_lowerBonferroni
    (μ : Measure (ι → ℕ)) (j : ι → ℕ) (q : ℕ)
    (hInt : ∀ k : ι → ℕ, Integrable (mixedDescFactorial k) μ) :
    Integrable (lowerBonferroni j q) μ := by
  apply (integrable_upperBonferroni μ j q hInt).sub
  apply integrable_finsetSum
  intro i hi
  exact (integrable_upperBonferroni μ j q hInt).sub
    (integrable_oddAtBonferroni μ j q i hInt)

private lemma integral_lowerBonferroni
    (μ : Measure (ι → ℕ)) (j : ι → ℕ) (q : ℕ)
    (hInt : ∀ k : ι → ℕ, Integrable (mixedDescFactorial k) μ) :
    ∫ x, lowerBonferroni j q x ∂μ =
      (∫ x, upperBonferroni j q x ∂μ) -
        ∑ i, ((∫ x, upperBonferroni j q x ∂μ) -
          ∫ x, oddAtBonferroni j q i x ∂μ) := by
  change (∫ x, upperBonferroni j q x -
      ∑ i, (upperBonferroni j q x - oddAtBonferroni j q i x) ∂μ) = _
  rw [integral_sub]
  · rw [integral_finsetSum]
    · apply congrArg ((∫ x, upperBonferroni j q x ∂μ) - ·)
      apply sum_congr rfl
      intro i hi
      rw [integral_sub]
      · exact integrable_upperBonferroni μ j q hInt
      · exact integrable_oddAtBonferroni μ j q i hInt
    · intro i hi
      exact (integrable_upperBonferroni μ j q hInt).sub
        (integrable_oddAtBonferroni μ j q i hInt)
  · exact integrable_upperBonferroni μ j q hInt
  · apply integrable_finsetSum
    intro i hi
    exact (integrable_upperBonferroni μ j q hInt).sub
      (integrable_oddAtBonferroni μ j q i hInt)

private lemma tendsto_integral_upperBonferroni
    (μs : ℕ → ProbabilityMeasure (ι → ℕ)) (r : ι → ℝ≥0)
    (j : ι → ℕ) (q : ℕ)
    (hInt : ∀ n k, Integrable (mixedDescFactorial k)
      (μs n : Measure (ι → ℕ)))
    (hFac : ∀ k, Tendsto (fun n ↦ mixedFactorialMoment (μs n) k) atTop
      (𝓝 (∏ i, (r i : ℝ) ^ (k i)))) :
    Tendsto (fun n ↦ ∫ x, upperBonferroni j q x ∂(μs n : Measure (ι → ℕ)))
      atTop (𝓝 (upperLimit r j q)) := by
  exact tendsto_integral_rectangularBonferroni μs r j (evenTruncation q) hInt hFac

private lemma tendsto_integral_oddAtBonferroni
    (μs : ℕ → ProbabilityMeasure (ι → ℕ)) (r : ι → ℝ≥0)
    (j : ι → ℕ) (q : ℕ) (i : ι)
    (hInt : ∀ n k, Integrable (mixedDescFactorial k)
      (μs n : Measure (ι → ℕ)))
    (hFac : ∀ k, Tendsto (fun n ↦ mixedFactorialMoment (μs n) k) atTop
      (𝓝 (∏ i, (r i : ℝ) ^ (k i)))) :
    Tendsto (fun n ↦ ∫ x, oddAtBonferroni j q i x ∂(μs n : Measure (ι → ℕ)))
      atTop (𝓝 (oddAtLimit r j q i)) := by
  exact tendsto_integral_rectangularBonferroni μs r j (oddAtTruncation q i) hInt hFac

private lemma tendsto_integral_lowerBonferroni
    (μs : ℕ → ProbabilityMeasure (ι → ℕ)) (r : ι → ℝ≥0)
    (j : ι → ℕ) (q : ℕ)
    (hInt : ∀ n k, Integrable (mixedDescFactorial k)
      (μs n : Measure (ι → ℕ)))
    (hFac : ∀ k, Tendsto (fun n ↦ mixedFactorialMoment (μs n) k) atTop
      (𝓝 (∏ i, (r i : ℝ) ^ (k i)))) :
    Tendsto (fun n ↦ ∫ x, lowerBonferroni j q x ∂(μs n : Measure (ι → ℕ)))
      atTop (𝓝 (lowerLimit r j q)) := by
  have hu := tendsto_integral_upperBonferroni μs r j q hInt hFac
  have hc : Tendsto
      (fun n ↦ ∑ i,
        ((∫ x, upperBonferroni j q x ∂(μs n : Measure (ι → ℕ))) -
          ∫ x, oddAtBonferroni j q i x ∂(μs n : Measure (ι → ℕ))))
      atTop (𝓝 (∑ i, (upperLimit r j q - oddAtLimit r j q i))) := by
    apply tendsto_finsetSum univ
    intro i hi
    exact hu.sub (tendsto_integral_oddAtBonferroni μs r j q i hInt hFac)
  have hfun :
      (fun n ↦ ∫ x, lowerBonferroni j q x ∂(μs n : Measure (ι → ℕ))) =
        fun n ↦ (∫ x, upperBonferroni j q x ∂(μs n : Measure (ι → ℕ))) -
          ∑ i, ((∫ x, upperBonferroni j q x ∂(μs n : Measure (ι → ℕ))) -
            ∫ x, oddAtBonferroni j q i x ∂(μs n : Measure (ι → ℕ))) := by
    funext n
    exact integral_lowerBonferroni (μs n : Measure (ι → ℕ)) j q (hInt n)
  rw [hfun]
  exact hu.sub hc

theorem tendsto_real_singleton_of_mixedFactorialMoments
    (μs : ℕ → ProbabilityMeasure (ι → ℕ)) (r : ι → ℝ≥0)
    (hInt : ∀ n k, Integrable (mixedDescFactorial k)
      (μs n : Measure (ι → ℕ)))
    (hFac : ∀ k, Tendsto (fun n ↦ mixedFactorialMoment (μs n) k) atTop
      (𝓝 (∏ i, (r i : ℝ) ^ (k i))))
    (j : ι → ℕ) :
    Tendsto (fun n ↦ (μs n : Measure (ι → ℕ)).real {j}) atTop
      (𝓝 (jointPoissonMass r j)) := by
  apply tendsto_of_limits_of_bounds (tendsto_lowerLimit r j) (tendsto_upperLimit r j)
    (fun q ↦ tendsto_integral_lowerBonferroni μs r j q hInt hFac)
    (fun q ↦ tendsto_integral_upperBonferroni μs r j q hInt hFac)
  · intro q n
    rw [← integral_atomIndicator]
    exact integral_mono
      (integrable_lowerBonferroni (μs n : Measure (ι → ℕ)) j q (hInt n))
      (integrable_atomIndicator (μs n : Measure (ι → ℕ)) j)
      (lowerBonferroni_le_atomIndicator j q)
  · intro q n
    rw [← integral_atomIndicator]
    exact integral_mono
      (integrable_atomIndicator (μs n : Measure (ι → ℕ)) j)
      (integrable_upperBonferroni (μs n : Measure (ι → ℕ)) j q (hInt n))
      (atomIndicator_le_upperBonferroni j q)

theorem tendsto_probabilityMeasure_pi_nat_of_real_singletons
    (μs : ℕ → ProbabilityMeasure (ι → ℕ)) (μ : ProbabilityMeasure (ι → ℕ))
    (hPoint : ∀ j : ι → ℕ,
      Tendsto (fun n ↦ (μs n : Measure (ι → ℕ)).real {j}) atTop
        (𝓝 ((μ : Measure (ι → ℕ)).real {j}))) :
    Tendsto μs atTop (𝓝 μ) := by
  exact tendsto_probabilityMeasure_of_real_singletons μs μ hPoint

omit [Fintype ι] in
private lemma singleton_eq_pi_singletons (j : ι → ℕ) :
    ({j} : Set (ι → ℕ)) = Set.pi Set.univ (fun i ↦ ({j i} : Set ℕ)) := by
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const]
  exact ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩

private lemma independentPoisson_real_singleton
    (r : ι → ℝ≥0) (j : ι → ℕ) :
    (independentPoissonProbabilityMeasure r : Measure (ι → ℕ)).real {j} =
      jointPoissonMass r j := by
  rw [measureReal_def, singleton_eq_pi_singletons, independentPoissonProbabilityMeasure,
    ProbabilityMeasure.toMeasure_pi, Measure.pi_pi, ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i hi
  rw [FactorialMomentMethod.poissonProbabilityMeasure]
  change (poissonMeasure (r i) {j i}).toReal = _
  exact poissonMeasure_real_singleton (r i) (j i)

theorem tendsto_independentPoisson_of_mixedFactorialMoments
    (μs : ℕ → ProbabilityMeasure (ι → ℕ)) (r : ι → ℝ≥0)
    (hInt : ∀ n k, Integrable (mixedDescFactorial k)
      (μs n : Measure (ι → ℕ)))
    (hFac : ∀ k, Tendsto (fun n ↦ mixedFactorialMoment (μs n) k) atTop
      (𝓝 (∏ i, (r i : ℝ) ^ (k i)))) :
    Tendsto μs atTop (𝓝 (independentPoissonProbabilityMeasure r)) := by
  apply tendsto_probabilityMeasure_pi_nat_of_real_singletons
  intro j
  simpa only [independentPoisson_real_singleton] using
    tendsto_real_singleton_of_mixedFactorialMoments μs r hInt hFac j

end MultivariateFactorialMomentMethod

end

end Erdos1002

end

-- Erdos1002.CountVectorMapping
section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace Erdos1002

noncomputable section

open MultivariateFactorialMomentMethod
open ProbabilityTheory

variable {ι : Type*} [Fintype ι]

def weightedCountSum (w : ι → ℝ) (x : ι → ℕ) : ℝ :=
  ∑ i, (x i : ℝ) * w i

theorem continuous_weightedCountSum (w : ι → ℝ) :
    Continuous (weightedCountSum w) := by
  exact continuous_of_discreteTopology

def weightedIndependentPoissonLaw (r : ι → NNReal) (w : ι → ℝ) :
    ProbabilityMeasure ℝ :=
  (independentPoissonProbabilityMeasure r).map (weightedCountSum w)

theorem charFun_weightedIndependentPoissonLaw
    (r : ι → NNReal) (w : ι → ℝ) (t : ℝ) :
    charFun (weightedIndependentPoissonLaw r w : Measure ℝ) t =
      Complex.exp (∑ i, (r i : ℂ) *
        (Complex.exp (t * w i * Complex.I) - 1)) := by
  classical
  let μ : ι → Measure ℕ := fun i ↦ poissonMeasure (r i)
  let P : Measure (ι → ℕ) := Measure.pi μ
  let X : ι → (ι → ℕ) → ℝ := fun i x ↦ (x i : ℝ) * w i
  have hX : ∀ i, Measurable (X i) := by
    intro i
    exact measurable_of_countable _
  have hIndep : iIndepFun X P := by
    dsimp [X, P, μ]
    exact iIndepFun_pi
      (μ := fun i : ι ↦ poissonMeasure (r i))
      (X := fun i (n : ℕ) ↦ (n : ℝ) * w i)
      (fun _i ↦ (measurable_of_countable _).aemeasurable)
  have hLaw : ∀ i,
      HasLaw (X i) (fixedJumpPoissonMeasure (r i) (w i)) P := by
    intro i
    have heval : HasLaw (fun x : ι → ℕ ↦ x i) (poissonMeasure (r i)) P := by
      exact (measurePreserving_eval μ i).hasLaw
    have hjump : HasLaw (fun n : ℕ ↦ (n : ℝ) * w i)
        (fixedJumpPoissonMeasure (r i) (w i)) (poissonMeasure (r i)) := by
      refine ⟨(measurable_of_countable _).aemeasurable, ?_⟩
      rfl
    exact hjump.comp heval
  have hcf := charFun_independent_fixedJumpPoisson_sum_exp
    P X hX hIndep r w hLaw Finset.univ t
  exact hcf

end

end Erdos1002

end

-- Erdos1002.MarkedShotFunctional
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos1002

noncomputable section

local instance markedShotFunctionalPropDecidable (P : Prop) : Decidable P :=
  Classical.propDecidable P

def markedShotKernel (z : ℝ × ℝ × ℝ) : ℝ :=
  bernoulliMark z.2.2 / z.2.1

theorem measurable_markedShotKernel : Measurable markedShotKernel := by
  exact (bernoulliMark_measurable.comp (measurable_snd.comp measurable_snd)).div
    (measurable_fst.comp measurable_snd)

@[simp]
theorem markedShotKernel_of_second_eq_zero
    (t u : ℝ) : markedShotKernel (t, 0, u) = 0 := by
  simp [markedShotKernel]

end

end Erdos1002

end

-- Erdos1002.PrefixFreezingPointwise
section

open Set
open scoped BigOperators

namespace Erdos1002

noncomputable section

theorem norm_oscillatoryPhase_sub_le
    (K x y : ℝ) :
    ‖oscillatoryPhase K x - oscillatoryPhase K y‖ ≤
      2 * Real.pi * |K| * |x - y| := by
  let u : ℝ := 2 * Real.pi * K * (x - y)
  have hfactor :
      oscillatoryPhase K x - oscillatoryPhase K y =
        oscillatoryPhase K y *
          (Complex.exp (Complex.I * (u : ℂ)) - 1) := by
    unfold oscillatoryPhase
    rw [mul_sub]
    have hexpAdd :
        Complex.exp (((2 * Real.pi * K * x : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi * K * y : ℝ) : ℂ) * Complex.I) *
            Complex.exp (Complex.I * (u : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [u]
      push_cast
      ring
    rw [hexpAdd]
    ring
  rw [hfactor, norm_mul]
  have hunit : ‖oscillatoryPhase K y‖ = 1 := by
    unfold oscillatoryPhase
    rw [Complex.norm_exp]
    simp
  rw [hunit, one_mul]
  calc
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ≤ ‖u‖ :=
      Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * |K| * |x - y| := by
      dsimp [u]
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos Real.pi_pos]

end

end Erdos1002

end

-- Erdos1002.MixedFactorialEventExpansion
section

open MeasureTheory Set Finset
open scoped BigOperators

namespace Erdos1002

noncomputable section

open MultivariateFactorialMomentMethod

local instance mixedFactorialEventExpansionPropDecidable (P : Prop) : Decidable P :=
  Classical.propDecidable P

variable {Ω I ι : Type*} [DecidableEq I] [Fintype ι]

def mixedTupleEvent {s : Finset I} {k : ι → ℕ}
    (E : ι → I → Set Ω) (F : ∀ i, Fin (k i) ↪ s) : Set Ω :=
  ⋂ i, tupleEvent (E i) (F i)

omit [DecidableEq I] in
theorem measurableSet_mixedTupleEvent [MeasurableSpace Ω]
    {s : Finset I} {k : ι → ℕ} {E : ι → I → Set Ω}
    (hE : ∀ (i : ι) (q : I), q ∈ s → MeasurableSet (E i q))
    (F : ∀ i, Fin (k i) ↪ s) :
    MeasurableSet (mixedTupleEvent E F) := by
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_tupleEvent (fun q hq ↦ hE i q hq) (F i)

theorem mixedDescFactorial_finiteEventCount_eq_sum_indicators
    (s : Finset I) (E : ι → I → Set Ω) (ω : Ω) (k : ι → ℕ) :
    mixedDescFactorial k (fun i ↦ finiteEventCount s (E i) ω) =
      ∑ F : ∀ i, Fin (k i) ↪ (s : Finset I),
        (mixedTupleEvent E F).indicator (fun _ ↦ (1 : ℝ)) ω := by
  classical
  unfold mixedDescFactorial
  simp_rw [cast_finiteEventCount_descFactorial_eq_sum_indicators]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro F _hF
  by_cases h : ∀ i, ω ∈ tupleEvent (E i) (F i)
  · have hmixed : ω ∈ mixedTupleEvent E F := by
      exact Set.mem_iInter.mpr h
    simp only [Set.indicator_of_mem hmixed]
    apply Finset.prod_eq_one
    intro i _hi
    exact Set.indicator_of_mem (h i) _
  · have hmixed : ω ∉ mixedTupleEvent E F := by
      simpa only [mixedTupleEvent, Set.mem_iInter] using h
    obtain ⟨i, hi⟩ := not_forall.mp h
    rw [Set.indicator_of_notMem hmixed]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Set.indicator_of_notMem hi _

theorem integral_mixedDescFactorial_finiteEventCount
    [MeasurableSpace Ω] (s : Finset I) (E : ι → I → Set Ω)
    (k : ι → ℕ) (mu : Measure Ω) [IsFiniteMeasure mu]
    (hE : ∀ (i : ι) (q : I), q ∈ s → MeasurableSet (E i q)) :
    ∫ ω, mixedDescFactorial k (fun i ↦ finiteEventCount s (E i) ω) ∂mu =
      ∑ F : ∀ i, Fin (k i) ↪ (s : Finset I),
        mu.real (mixedTupleEvent E F) := by
  simp_rw [mixedDescFactorial_finiteEventCount_eq_sum_indicators]
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro F _hF
    exact MeasureTheory.integral_indicator_one
      (measurableSet_mixedTupleEvent hE F)
  · intro F _hF
    exact (integrable_const (1 : ℝ)).indicator
      (measurableSet_mixedTupleEvent hE F)

omit [DecidableEq I] [Fintype ι] in

theorem mixedTuple_globally_injective_of_pairwise_disjoint
    {s : Finset I} {k : ι → ℕ} (E : ι → I → Set Ω)
    (hdisj : ∀ i j, i ≠ j → ∀ q, Disjoint (E i q) (E j q))
    (ω : Ω) (F : ∀ i, Fin (k i) ↪ s)
    (hω : ω ∈ mixedTupleEvent E F) :
    Function.Injective
      (fun z : Σ i, Fin (k i) ↦ ((F z.1 z.2 : s) : I)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hz
  have hall : ∀ i j, ω ∈ E i (F i j) := by
    intro i' j'
    have hi : ω ∈ tupleEvent (E i') (F i') := Set.mem_iInter.mp hω i'
    exact Set.mem_iInter.mp hi j'
  by_cases hii : i = j
  · subst j
    have hab : a = b := by
      apply (F i).injective
      apply Subtype.ext
      exact hz
    subst b
    rfl
  · exfalso
    have hleft : ω ∈ E i (F i a) := hall i a
    have hright0 : ω ∈ E j (F j b) := hall j b
    have hq : ((F i a : s) : I) = ((F j b : s) : I) := hz
    have hright : ω ∈ E j (F i a) := by
      simpa only [hq] using hright0
    exact Set.disjoint_left.mp (hdisj i j hii (F i a)) hleft hright

end

end Erdos1002

end

-- Erdos1002.GaussUnmarkedFactorialLimit
section

open Filter MeasureTheory Set Finset
open scoped BigOperators ENNReal Topology symmDiff

namespace Erdos1002

noncomputable section

def IsChronologicalTuple {r L : ℕ} (t : Fin r → Fin L) : Prop :=
  ∀ i k, i < k → (t i).1 + 1 ≤ (t k).1

def IsSeparatedTuple {r L : ℕ} (gap : ℕ) (t : Fin r → Fin L) : Prop :=
  ∀ i k, i < k → (t i).1 + gap ≤ (t k).1

def separatedTupleFamily {r L : ℕ} (gap : ℕ)
    (tuples : Finset (Fin r → Fin L)) : Finset (Fin r → Fin L) := by
  classical
  exact tuples.filter (IsSeparatedTuple gap)

def shortTupleFamily {r L : ℕ} (gap : ℕ)
    (tuples : Finset (Fin r → Fin L)) : Finset (Fin r → Fin L) := by
  classical
  exact tuples.filter (fun t ↦ ¬ IsSeparatedTuple gap t)

@[simp] theorem mem_separatedTupleFamily_iff
    {r L : ℕ} {gap : ℕ} {tuples : Finset (Fin r → Fin L)}
    {t : Fin r → Fin L} :
    t ∈ separatedTupleFamily gap tuples ↔
      t ∈ tuples ∧ IsSeparatedTuple gap t := by
  classical
  simp [separatedTupleFamily]

@[simp] theorem mem_shortTupleFamily_iff
    {r L : ℕ} {gap : ℕ} {tuples : Finset (Fin r → Fin L)}
    {t : Fin r → Fin L} :
    t ∈ shortTupleFamily gap tuples ↔
      t ∈ tuples ∧ ¬ IsSeparatedTuple gap t := by
  classical
  simp [shortTupleFamily]

def chronologicalParityBoxTuples {r L : ℕ}
    (parity : Fin r → Fin 2) (boxes : Fin r → Finset (Fin L)) :
    Finset (Fin r → Fin L) := by
  classical
  exact Finset.univ.filter fun t ↦
    IsChronologicalTuple t ∧
      ∀ i, t i ∈ boxes i ∧ (Nat.mod ((t i).1) 2) = (parity i).1

@[simp] theorem mem_chronologicalParityBoxTuples_iff
    {r L : ℕ} {parity : Fin r → Fin 2}
    {boxes : Fin r → Finset (Fin L)} {t : Fin r → Fin L} :
    t ∈ chronologicalParityBoxTuples parity boxes ↔
      IsChronologicalTuple t ∧
        ∀ i, t i ∈ boxes i ∧ (Nat.mod ((t i).1) 2) = (parity i).1 := by
  classical
  simp [chronologicalParityBoxTuples]

end

end Erdos1002

end

-- Erdos1002.PrincipalValueTransform
section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Real Topology

namespace Erdos1002

noncomputable section

def paperExp (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

def dirichletSineLimit (a : ℝ) : ℝ :=
  if 0 < a then Real.pi / 2 else if a < 0 then -(Real.pi / 2) else 0

def sineKernel (a x : ℝ) : ℝ := a * Real.sinc (a * x)

def sineIntegralTruncation (a R : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..R, sineKernel a x

@[simp]
theorem sineIntegralTruncation_one (R : ℝ) :
    sineIntegralTruncation 1 R =
      ∫ x in (0 : ℝ)..R, Real.sinc x := by
  unfold sineIntegralTruncation sineKernel
  simp

@[simp]
theorem dirichletSineLimit_one :
    dirichletSineLimit 1 = Real.pi / 2 := by
  simp [dirichletSineLimit]

end

end Erdos1002

end

-- Erdos1002.GaussSignedApproximationWindows
section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos1002

noncomputable section

local instance gaussSignedApproximationPropDecidable (P : Prop) :
    Decidable P := Classical.propDecidable P

def gaussSignedScaledApproximationCoordinate
    (scale : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * gaussScaledApproximationCoordinate scale n x

theorem measurable_gaussSignedScaledApproximationCoordinate
    (scale : ℝ) (n : ℕ) :
    Measurable (gaussSignedScaledApproximationCoordinate scale n) := by
  exact measurable_const.mul
    (measurable_gaussScaledApproximationCoordinate scale n)

def gaussSignedApproximationWindow
    (scale : ℝ) (n : ℕ) (lower upper : ℝ) : Set ℝ :=
  Ioc (0 : ℝ) 1 ∩
    gaussSignedScaledApproximationCoordinate scale n ⁻¹' Icc lower upper

theorem measurableSet_gaussSignedApproximationWindow
    (scale : ℝ) (n : ℕ) (lower upper : ℝ) :
    MeasurableSet
      (gaussSignedApproximationWindow scale n lower upper) := by
  exact measurableSet_Ioc.inter
    (measurableSet_Icc.preimage
      (measurable_gaussSignedScaledApproximationCoordinate scale n))

def gaussSignedApproximationTupleEvent
    {r : ℕ} (scale : ℝ) (lower upper : Fin r → ℝ)
    (times : Fin r → ℕ) : Set ℝ :=
  orderedEventIntersection <| List.ofFn fun i ↦
    gaussSignedApproximationWindow scale (times i) (lower i) (upper i)

theorem measurableSet_gaussSignedApproximationTupleEvent
    {r : ℕ} (scale : ℝ) (lower upper : Fin r → ℝ)
    (times : Fin r → ℕ) :
    MeasurableSet
      (gaussSignedApproximationTupleEvent scale lower upper times) := by
  apply measurableSet_orderedEventIntersection
  intro A hA
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
  exact measurableSet_gaussSignedApproximationWindow _ _ _ _

end

end Erdos1002

end

-- Erdos1002.GaussHeterogeneousMovingScaleLimit
section

open Filter MeasureTheory Set Finset
open scoped BigOperators ENNReal Topology symmDiff

namespace Erdos1002

noncomputable section

def IsSeparatedNatTuple {r : ℕ} (gap : ℕ) (t : Fin r → ℕ) : Prop :=
  ∀ i k, i < k → t i + gap ≤ t k

def separatedNatTupleFamily {r : ℕ} (gap : ℕ)
    (tuples : Finset (Fin r → ℕ)) : Finset (Fin r → ℕ) := by
  classical
  exact tuples.filter (IsSeparatedNatTuple gap)

def shortNatTupleFamily {r : ℕ} (gap : ℕ)
    (tuples : Finset (Fin r → ℕ)) : Finset (Fin r → ℕ) := by
  classical
  exact tuples.filter (fun t ↦ ¬ IsSeparatedNatTuple gap t)

@[simp] theorem mem_separatedNatTupleFamily_iff
    {r gap : ℕ} {tuples : Finset (Fin r → ℕ)} {t : Fin r → ℕ} :
    t ∈ separatedNatTupleFamily gap tuples ↔
      t ∈ tuples ∧ IsSeparatedNatTuple gap t := by
  classical
  simp [separatedNatTupleFamily]

@[simp] theorem mem_shortNatTupleFamily_iff
    {r gap : ℕ} {tuples : Finset (Fin r → ℕ)} {t : Fin r → ℕ} :
    t ∈ shortNatTupleFamily gap tuples ↔
      t ∈ tuples ∧ ¬ IsSeparatedNatTuple gap t := by
  classical
  simp [shortNatTupleFamily]

def gaussMovingSignedApproximationTupleSum
    {r : ℕ} (scale : ℝ) (signedLower signedUpper : Fin r → ℝ)
    (tuples : Finset (Fin r → ℕ)) : ℝ :=
  ∑ t ∈ tuples,
    gaussMeasure.real
      (gaussSignedApproximationTupleEvent
        scale signedLower signedUpper t)

end

end Erdos1002

end

-- Erdos1002.GaussPrefixFutureMixing
section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos1002

noncomputable section

def gaussPrefixTailRatio : List ℕ → ℝ → ℝ
  | [], _ => 1
  | q :: w, y =>
      gaussPrefixTailRatio w y *
        gaussBranchRatio q (gaussInverseWord w y)

@[simp] theorem gaussPrefixTailRatio_nil (y : ℝ) :
    gaussPrefixTailRatio [] y = 1 := rfl

@[simp] theorem gaussPrefixTailRatio_cons (q : ℕ) (w : List ℕ) (y : ℝ) :
    gaussPrefixTailRatio (q :: w) y =
      gaussPrefixTailRatio w y *
        gaussBranchRatio q (gaussInverseWord w y) := rfl

theorem gaussPrefixTailRatio_eq_mobius
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussPrefixTailRatio w y =
      (1 + y) /
        ((((gaussPrefixMobius w).C : ℝ) * y +
              (gaussPrefixMobius w).D) *
          ((((gaussPrefixMobius w).A : ℝ) +
                (gaussPrefixMobius w).C) * y +
            ((gaussPrefixMobius w).B : ℝ) +
              (gaussPrefixMobius w).D)) := by
  induction w with
  | nil =>
      norm_num [gaussPrefixTailRatio, gaussPrefixMobius]
      have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
      rw [show y + 1 = 1 + y by ring, div_self hy1]
  | cons q w ih =>
      have hq : 0 < q := hpos q (by simp)
      have htail : IsPositiveCFWord w := by
        intro a ha
        exact hpos a (by simp [ha])
      let M := gaussPrefixMobius w
      let d : ℝ := (M.C : ℝ) * y + M.D
      let n : ℝ := (M.A : ℝ) * y + M.B
      have hD : (0 : ℝ) < M.D := by
        dsimp [M]
        exact_mod_cast gaussPrefixMobius_D_pos htail
      have hA : (0 : ℝ) ≤ M.A := Nat.cast_nonneg _
      have hB : (0 : ℝ) ≤ M.B := Nat.cast_nonneg _
      have hC : (0 : ℝ) ≤ M.C := Nat.cast_nonneg _
      have hn : 0 ≤ n := by
        dsimp [n]
        exact add_nonneg (mul_nonneg hA hy.1) hB
      have hd : 0 < d := by
        dsimp [d]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hC hy.1) hD
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq
      have hqd : 0 < (q : ℝ) * d + n := by
        exact add_pos_of_pos_of_nonneg (mul_pos hqR hd) hn
      have hqsd : 0 < ((q : ℝ) + 1) * d + n := by
        exact add_pos_of_pos_of_nonneg
          (mul_pos (by linarith : 0 < (q : ℝ) + 1) hd) hn
      rw [gaussPrefixTailRatio_cons, ih htail,
        gaussInverseWord_eq_gaussPrefixMobius htail hy.1]
      simp only [gaussPrefixMobius_cons_A, gaussPrefixMobius_cons_B,
        gaussPrefixMobius_cons_C, gaussPrefixMobius_cons_D]
      push_cast
      have hold :
          (((M.A : ℝ) + M.C) * y + (M.B : ℝ) + M.D) = n + d := by
        dsimp [n, d]
        ring
      have hnew₁ :
          (((q : ℝ) * M.C + M.A) * y +
              ((q : ℝ) * M.D + M.B)) = (q : ℝ) * d + n := by
        dsimp [n, d]
        ring
      have hnew₂ :
          (((M.C : ℝ) + ((q : ℝ) * M.C + M.A)) * y +
              (M.D : ℝ) + ((q : ℝ) * M.D + M.B)) =
            ((q : ℝ) + 1) * d + n := by
        dsimp [n, d]
        ring
      change
        (1 + y) / (d *
            (((M.A : ℝ) + M.C) * y + (M.B : ℝ) + M.D)) *
              gaussBranchRatio q (n / d) =
          (1 + y) /
            ((((q : ℝ) * M.C + M.A) * y +
                ((q : ℝ) * M.D + M.B)) *
              (((M.C : ℝ) + ((q : ℝ) * M.C + M.A)) * y +
                (M.D : ℝ) + ((q : ℝ) * M.D + M.B)))
      rw [hold, hnew₁, hnew₂]
      have hbranch :
          gaussBranchRatio q (n / d) =
            ((n + d) * d) /
              (((q : ℝ) * d + n) * (((q : ℝ) + 1) * d + n)) := by
        unfold gaussBranchRatio
        field_simp [ne_of_gt hd, ne_of_gt hqd, ne_of_gt hqsd]
        ring
      rw [hbranch]
      have hnd : 0 < n + d := add_pos_of_nonneg_of_pos hn hd
      field_simp [ne_of_gt hd, ne_of_gt hnd, ne_of_gt hqd,
        ne_of_gt hqsd]

theorem gaussPrefixMobius_A_add_C_le_B_add_D
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    (gaussPrefixMobius w).A + (gaussPrefixMobius w).C ≤
      (gaussPrefixMobius w).B + (gaussPrefixMobius w).D := by
  induction w with
  | nil => simp [gaussPrefixMobius]
  | cons q w ih =>
      have htail : IsPositiveCFWord w := by
        intro a ha
        exact hpos a (by simp [ha])
      have hCD := gaussPrefixMobius_C_le_D htail
      simp only [gaussPrefixMobius_cons_A, gaussPrefixMobius_cons_B,
        gaussPrefixMobius_cons_C, gaussPrefixMobius_cons_D]
      calc
        (gaussPrefixMobius w).C +
              (q * (gaussPrefixMobius w).C + (gaussPrefixMobius w).A) =
            q * (gaussPrefixMobius w).C +
              ((gaussPrefixMobius w).A + (gaussPrefixMobius w).C) := by omega
        _ ≤ q * (gaussPrefixMobius w).D +
              ((gaussPrefixMobius w).B + (gaussPrefixMobius w).D) :=
          Nat.add_le_add (Nat.mul_le_mul_left q hCD) (ih htail)
        _ = (gaussPrefixMobius w).D +
              (q * (gaussPrefixMobius w).D + (gaussPrefixMobius w).B) := by
          omega

def mobiusTailDensity (C D E F : ℝ) (y : ℝ) : ℝ :=
  (1 + y) / ((C * y + D) * (E * y + F))

theorem gaussPrefixTailRatio_eq_mobiusTailDensity
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussPrefixTailRatio w y =
      mobiusTailDensity
        (gaussPrefixMobius w).C (gaussPrefixMobius w).D
        ((gaussPrefixMobius w).A + (gaussPrefixMobius w).C)
        ((gaussPrefixMobius w).B + (gaussPrefixMobius w).D) y := by
  rw [gaussPrefixTailRatio_eq_mobius hpos hy]
  unfold mobiusTailDensity
  ring_nf

theorem mobiusTailDensity_pos
    {C D E F y : ℝ} (hC : 0 ≤ C) (hD : 0 < D)
    (hE : 0 ≤ E) (hF : 0 < F) (hy : 0 ≤ y) :
    0 < mobiusTailDensity C D E F y := by
  unfold mobiusTailDensity
  exact div_pos (by linarith)
    (mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg hC hy) hD)
      (add_pos_of_nonneg_of_pos (mul_nonneg hE hy) hF))

theorem mobiusTailDensity_le_eight_mul
    {C D E F : ℝ} (hC : 0 ≤ C) (hD : 0 < D) (hCD : C ≤ D)
    (hE : 0 ≤ E) (hF : 0 < F) (hEF : E ≤ F)
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    mobiusTailDensity C D E F y ≤
      8 * mobiusTailDensity C D E F z := by
  let uy := C * y + D
  let vy := E * y + F
  let uz := C * z + D
  let vz := E * z + F
  have huy : 0 < uy := by
    dsimp [uy]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hC hy.1) hD
  have hvy : 0 < vy := by
    dsimp [vy]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hE hy.1) hF
  have huz : 0 < uz := by
    dsimp [uz]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hC hz.1) hD
  have hvz : 0 < vz := by
    dsimp [vz]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hE hz.1) hF
  have huyLower : D ≤ uy := by
    dsimp [uy]
    nlinarith [mul_nonneg hC hy.1]
  have hvyLower : F ≤ vy := by
    dsimp [vy]
    nlinarith [mul_nonneg hE hy.1]
  have huzUpper : uz ≤ 2 * D := by
    dsimp [uz]
    have hCz : C * z ≤ C := mul_le_of_le_one_right hC hz.2
    linarith
  have hvzUpper : vz ≤ 2 * F := by
    dsimp [vz]
    have hEz : E * z ≤ E := mul_le_of_le_one_right hE hz.2
    linarith
  have hdenLower : D * F ≤ uy * vy :=
    mul_le_mul huyLower hvyLower hF.le (le_trans hD.le huyLower)
  have hdenUpper : uz * vz ≤ 4 * (D * F) := by
    calc
      uz * vz ≤ (2 * D) * (2 * F) :=
        mul_le_mul huzUpper hvzUpper hvz.le
          (le_trans huz.le huzUpper)
      _ = 4 * (D * F) := by ring
  unfold mobiusTailDensity
  change (1 + y) / (uy * vy) ≤ 8 * ((1 + z) / (uz * vz))
  rw [div_le_iff₀ (mul_pos huy hvy)]
  rw [show 8 * ((1 + z) / (uz * vz)) * (uy * vy) =
      (8 * (1 + z) * (uy * vy)) / (uz * vz) by ring]
  rw [le_div_iff₀ (mul_pos huz hvz)]
  calc
    (1 + y) * (uz * vz) ≤ 2 * (4 * (D * F)) := by
      exact mul_le_mul (by linarith [hy.2]) hdenUpper
        (mul_nonneg huz.le hvz.le) (by norm_num)
    _ = 8 * (D * F) := by ring
    _ ≤ 8 * ((1 + z) * (uy * vy)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        D * F ≤ uy * vy := hdenLower
        _ ≤ (1 + z) * (uy * vy) := by
          have hp : 0 ≤ uy * vy := mul_nonneg huy.le hvy.le
          have hzp : 0 ≤ z * (uy * vy) := mul_nonneg hz.1 hp
          nlinarith
    _ = 8 * (1 + z) * (uy * vy) := by ring

theorem one_div_four_mul_le_mobiusTailDensity
    {C D E F : ℝ} (hC : 0 ≤ C) (hD : 0 < D) (hCD : C ≤ D)
    (hE : 0 ≤ E) (hF : 0 < F) (hEF : E ≤ F)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    1 / (4 * (D * F)) ≤ mobiusTailDensity C D E F y := by
  let u := C * y + D
  let v := E * y + F
  have hu : 0 < u := by
    dsimp [u]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hC hy.1) hD
  have hv : 0 < v := by
    dsimp [v]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hE hy.1) hF
  have huUpper : u ≤ 2 * D := by
    dsimp [u]
    have hCy : C * y ≤ C := mul_le_of_le_one_right hC hy.2
    linarith
  have hvUpper : v ≤ 2 * F := by
    dsimp [v]
    have hEy : E * y ≤ E := mul_le_of_le_one_right hE hy.2
    linarith
  have hdenUpper : u * v ≤ 4 * (D * F) := by
    calc
      u * v ≤ (2 * D) * (2 * F) :=
        mul_le_mul huUpper hvUpper hv.le
          (le_trans hu.le huUpper)
      _ = 4 * (D * F) := by ring
  unfold mobiusTailDensity
  change 1 / (4 * (D * F)) ≤ (1 + y) / (u * v)
  rw [div_le_div_iff₀ (by positivity : 0 < 4 * (D * F))
    (mul_pos hu hv)]
  norm_num only [one_mul]
  calc
    u * v ≤ 4 * (D * F) := hdenUpper
    _ ≤ (1 + y) * (4 * (D * F)) := by
      have hp : 0 ≤ 4 * (D * F) := by positivity
      have hyp : 0 ≤ y * (4 * (D * F)) := mul_nonneg hy.1 hp
      nlinarith

theorem hasDerivAt_mobiusTailDensity
    {C D E F y : ℝ}
    (hu : C * y + D ≠ 0) (hv : E * y + F ≠ 0) :
    HasDerivAt (mobiusTailDensity C D E F)
      (((C * y + D) * (E * y + F) -
          (1 + y) * (C * (E * y + F) + (C * y + D) * E)) /
        (((C * y + D) * (E * y + F)) ^ 2)) y := by
  unfold mobiusTailDensity
  have hn := (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)
  have h₁ := ((hasDerivAt_const y C).mul (hasDerivAt_id y)).add_const D
  have h₂ := ((hasDerivAt_const y E).mul (hasDerivAt_id y)).add_const F
  have hd := h₁.mul h₂
  convert hn.div hd (mul_ne_zero hu hv) using 1 <;> first | rfl | simp

theorem abs_deriv_mobiusTailDensity_le
    {C D E F : ℝ} (hC : 0 ≤ C) (hD : 0 < D) (hCD : C ≤ D)
    (hE : 0 ≤ E) (hF : 0 < F) (hEF : E ≤ F)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |deriv (mobiusTailDensity C D E F) y| ≤ 12 / (D * F) := by
  let u := C * y + D
  let v := E * y + F
  have hu : 0 < u := by
    dsimp [u]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hC hy.1) hD
  have hv : 0 < v := by
    dsimp [v]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hE hy.1) hF
  have huLower : D ≤ u := by
    dsimp [u]
    nlinarith [mul_nonneg hC hy.1]
  have hvLower : F ≤ v := by
    dsimp [v]
    nlinarith [mul_nonneg hE hy.1]
  have huUpper : u ≤ 2 * D := by
    dsimp [u]
    have hCy : C * y ≤ C := mul_le_of_le_one_right hC hy.2
    linarith
  have hvUpper : v ≤ 2 * F := by
    dsimp [v]
    have hEy : E * y ≤ E := mul_le_of_le_one_right hE hy.2
    linarith
  have hdenLower : D * F ≤ u * v :=
    mul_le_mul huLower hvLower hF.le (le_trans hD.le huLower)
  have hdenUpper : u * v ≤ 4 * (D * F) := by
    calc
      u * v ≤ (2 * D) * (2 * F) :=
        mul_le_mul huUpper hvUpper hv.le (le_trans hu.le huUpper)
      _ = 4 * (D * F) := by ring
  have hderUpper : C * v + u * E ≤ 4 * (D * F) := by
    have hCv : C * v ≤ D * (2 * F) :=
      mul_le_mul hCD hvUpper hv.le hD.le
    have huE : u * E ≤ (2 * D) * F :=
      mul_le_mul huUpper hEF hE (le_trans hu.le huUpper)
    nlinarith
  have hterm :
      (1 + y) * (C * v + u * E) ≤ 8 * (D * F) := by
    have hnonneg : 0 ≤ C * v + u * E := add_nonneg (mul_nonneg hC hv.le) (mul_nonneg hu.le hE)
    calc
      (1 + y) * (C * v + u * E) ≤ 2 * (C * v + u * E) :=
        mul_le_mul_of_nonneg_right (by linarith [hy.2]) hnonneg
      _ ≤ 2 * (4 * (D * F)) :=
        mul_le_mul_of_nonneg_left hderUpper (by norm_num)
      _ = 8 * (D * F) := by ring
  rw [(hasDerivAt_mobiusTailDensity (C := C) (D := D)
    (E := E) (F := F) (y := y) (ne_of_gt hu) (ne_of_gt hv)).deriv]
  change |(u * v - (1 + y) * (C * v + u * E)) / (u * v) ^ 2| ≤ _
  rw [abs_div, abs_pow, abs_of_pos (mul_pos hu hv)]
  have hnum :
      |u * v - (1 + y) * (C * v + u * E)| ≤ 12 * (D * F) := by
    calc
      |u * v - (1 + y) * (C * v + u * E)| ≤
          |u * v| + |(1 + y) * (C * v + u * E)| := abs_sub _ _
      _ = u * v + (1 + y) * (C * v + u * E) := by
        rw [abs_of_nonneg (mul_nonneg hu.le hv.le),
          abs_of_nonneg (mul_nonneg (by linarith [hy.1])
            (add_nonneg (mul_nonneg hC hv.le) (mul_nonneg hu.le hE)))]
      _ ≤ 4 * (D * F) + 8 * (D * F) := add_le_add hdenUpper hterm
      _ = 12 * (D * F) := by ring
  have hDF : 0 < D * F := mul_pos hD hF
  have hdenSq : (D * F) ^ 2 ≤ (u * v) ^ 2 := by nlinarith
  calc
    |u * v - (1 + y) * (C * v + u * E)| / (u * v) ^ 2 ≤
        (12 * (D * F)) / (u * v) ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ ≤ (12 * (D * F)) / (D * F) ^ 2 := by
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hDF)
        hdenSq
    _ = 12 / (D * F) := by field_simp [ne_of_gt hDF]

theorem mobiusTailDensity_lipschitz
    {C D E F : ℝ} (hC : 0 ≤ C) (hD : 0 < D) (hCD : C ≤ D)
    (hE : 0 ≤ E) (hF : 0 < F) (hEF : E ≤ F) :
    GaussUnitLipschitzBound (12 / (D * F))
      (mobiusTailDensity C D E F) := by
  have hdiff : ∀ x ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (mobiusTailDensity C D E F) x := by
    intro x hx
    apply (hasDerivAt_mobiusTailDensity
      (ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg hC hx.1) hD))
      (ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg hE hx.1) hF))).differentiableAt
  have hbound : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖deriv (mobiusTailDensity C D E F) x‖₊ ≤
        (12 / (D * F)).toNNReal := by
    intro x hx
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, Real.norm_eq_abs,
      Real.coe_toNNReal _ (div_nonneg (by norm_num) (mul_pos hD hF).le)]
    exact abs_deriv_mobiusTailDensity_le hC hD hCD hE hF hEF hx
  have hlip := Convex.lipschitzOnWith_of_nnnorm_deriv_le
    hdiff hbound (convex_Icc (0 : ℝ) 1)
  intro y hy z hz
  have hK : 0 ≤ 12 / (D * F) :=
    div_nonneg (by norm_num) (mul_pos hD hF).le
  have h := hlip.norm_sub_le hy hz
  simpa only [Real.norm_eq_abs, Real.coe_toNNReal _ hK] using h

theorem gaussPrefixTailRatio_pos
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 < gaussPrefixTailRatio w y := by
  rw [gaussPrefixTailRatio_eq_mobiusTailDensity hpos hy]
  apply mobiusTailDensity_pos
  · positivity
  · exact_mod_cast gaussPrefixMobius_D_pos hpos
  · positivity
  · have hD : 0 < (gaussPrefixMobius w).D :=
      gaussPrefixMobius_D_pos hpos
    have hFNat : 0 <
        (gaussPrefixMobius w).B + (gaussPrefixMobius w).D := by omega
    exact_mod_cast hFNat
  · exact hy.1

theorem gaussPrefixTailRatio_le_eight_mul
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {y z : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    gaussPrefixTailRatio w y ≤ 8 * gaussPrefixTailRatio w z := by
  rw [gaussPrefixTailRatio_eq_mobiusTailDensity hpos hy,
    gaussPrefixTailRatio_eq_mobiusTailDensity hpos hz]
  apply mobiusTailDensity_le_eight_mul
  · positivity
  · exact_mod_cast gaussPrefixMobius_D_pos hpos
  · exact_mod_cast gaussPrefixMobius_C_le_D hpos
  · positivity
  · have hD : 0 < (gaussPrefixMobius w).D :=
      gaussPrefixMobius_D_pos hpos
    have hFNat : 0 <
        (gaussPrefixMobius w).B + (gaussPrefixMobius w).D := by omega
    exact_mod_cast hFNat
  · exact_mod_cast gaussPrefixMobius_A_add_C_le_B_add_D hpos
  · exact hy
  · exact hz

theorem measurable_gaussInverseWord (w : List ℕ) :
    Measurable (gaussInverseWord w) := by
  induction w with
  | nil => exact measurable_id
  | cons q w ih =>
      exact (measurable_gaussInverseBranch q).comp ih

theorem measurable_gaussPrefixTailRatio (w : List ℕ) :
    Measurable (gaussPrefixTailRatio w) := by
  induction w with
  | nil => exact measurable_const
  | cons q w ih =>
      exact ih.mul ((measurable_gaussBranchRatio q).comp
        (measurable_gaussInverseWord w))

theorem gaussPrefixTailRatio_lipschitz_scaled
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    GaussUnitLipschitzBound
      (12 / (((gaussPrefixMobius w).D : ℝ) *
        ((gaussPrefixMobius w).B + (gaussPrefixMobius w).D : ℕ)))
      (gaussPrefixTailRatio w) := by
  let C : ℝ := (gaussPrefixMobius w).C
  let D : ℝ := (gaussPrefixMobius w).D
  let E : ℝ := (gaussPrefixMobius w).A + (gaussPrefixMobius w).C
  let F : ℝ := (gaussPrefixMobius w).B + (gaussPrefixMobius w).D
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast gaussPrefixMobius_D_pos hpos
  have hF : 0 < F := by
    have hDNat := gaussPrefixMobius_D_pos hpos
    have hFNat : 0 <
        (gaussPrefixMobius w).B + (gaussPrefixMobius w).D := by omega
    dsimp [F]
    exact_mod_cast hFNat
  have hlip := mobiusTailDensity_lipschitz
    (C := C) (D := D) (E := E) (F := F)
    (by positivity) hD (by
      dsimp [C, D]
      exact_mod_cast gaussPrefixMobius_C_le_D hpos)
    (by positivity) hF (by
      dsimp [E, F]
      exact_mod_cast gaussPrefixMobius_A_add_C_le_B_add_D hpos)
  intro y hy z hz
  rw [gaussPrefixTailRatio_eq_mobiusTailDensity hpos hy,
    gaussPrefixTailRatio_eq_mobiusTailDensity hpos hz]
  simpa only [C, D, E, F, Nat.cast_add] using hlip hy hz

theorem measurableSet_gaussInverseWord_image
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1) :
    MeasurableSet (gaussInverseWord w '' s) := by
  induction w with
  | nil => simpa [gaussInverseWord] using hsM
  | cons q w ih =>
      have hq : 0 < q := hpos q (by simp)
      have htail : IsPositiveCFWord w := by
        intro a ha
        exact hpos a (by simp [ha])
      have himageM := ih htail
      have himageSub : gaussInverseWord w '' s ⊆ Icc (0 : ℝ) 1 := by
        rintro _ ⟨y, hy, rfl⟩
        exact gaussInverseWord_mem_Icc htail (hs hy)
      have hbranch := measurableSet_gaussInverseBranch_image hq
        himageM himageSub
      convert hbranch using 1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨gaussInverseWord w y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_z, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, rfl⟩

theorem gaussInverseWord_lintegral_change
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {s : Set ℝ} (hsM : MeasurableSet s)
    (hs : s ⊆ Icc (0 : ℝ) 1)
    (u : ℝ → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ x in gaussInverseWord w '' s, u x ∂gaussMeasure) =
      ∫⁻ y in s,
        ENNReal.ofReal (gaussPrefixTailRatio w y) *
          u (gaussInverseWord w y) ∂gaussMeasure := by
  induction w generalizing s u with
  | nil => simp [gaussInverseWord, gaussPrefixTailRatio]
  | cons q w ih =>
      have hq : 0 < q := hpos q (by simp)
      have htail : IsPositiveCFWord w := by
        intro a ha
        exact hpos a (by simp [ha])
      let t : Set ℝ := gaussInverseWord w '' s
      have htM : MeasurableSet t :=
        measurableSet_gaussInverseWord_image htail hsM hs
      have ht : t ⊆ Icc (0 : ℝ) 1 := by
        rintro _ ⟨y, hy, rfl⟩
        exact gaussInverseWord_mem_Icc htail (hs hy)
      let v : ℝ → ℝ≥0∞ := fun z =>
        ENNReal.ofReal (gaussBranchRatio q z) *
          u (gaussInverseBranch q z)
      have hv : Measurable v :=
        (measurable_ofReal_gaussBranchRatio q).mul
          (hu.comp (measurable_gaussInverseBranch q))
      have himage : gaussInverseWord (q :: w) '' s =
          gaussInverseBranch q '' t := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨gaussInverseWord w y, ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨_z, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨y, hy, rfl⟩
      rw [himage, gaussBranch_lintegral_change hq htM ht u hu]
      change (∫⁻ z in t, v z ∂gaussMeasure) = _
      rw [ih htail hsM hs v hv]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hsM] with y hy
      have hycc := hs hy
      have hr0 := (gaussPrefixTailRatio_pos htail hycc).le
      have hb0 := (gaussBranchRatio_pos hq
        (gaussInverseWord_mem_Icc htail hycc)).le
      simp only [v, gaussPrefixTailRatio_cons, gaussInverseWord]
      rw [ENNReal.ofReal_mul hr0]
      ac_rfl

theorem gaussInverseWord_mem_gaussHalfOpenPrefixCylinder_of_Ioo
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    gaussInverseWord w y ∈ gaussHalfOpenPrefixCylinder w := by
  induction w with
  | nil => exact ⟨hy.1.le, hy.2⟩
  | cons q w ih =>
      have hq : 0 < q := hpos q (by simp)
      have htail : IsPositiveCFWord w := by
        intro a ha
        exact hpos a (by simp [ha])
      have htailIoo := gaussInverseWord_mem_Ioo htail hy
      constructor
      · exact gaussInverseBranch_mem_firstDigitCylinder
          ⟨htailIoo.1.le, htailIoo.2⟩ q hq
      · change gaussMap
          (gaussInverseBranch q (gaussInverseWord w y)) ∈
            gaussHalfOpenPrefixCylinder w
        rw [gaussMap_gaussInverseBranch
          ⟨htailIoo.1.le, htailIoo.2⟩ q hq]
        exact ih htail

theorem gaussHalfOpenPrefixCylinder_subset_gaussInverseWord_image_Ico
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    gaussHalfOpenPrefixCylinder w ⊆
      gaussInverseWord w '' Ico (0 : ℝ) 1 := by
  intro x hx
  let y := gaussOrbit w.length x
  have hy : y ∈ Ico (0 : ℝ) 1 := by
    cases hlen : w.length with
    | zero =>
        have hw : w = [] := by simpa using hlen
        subst w
        simpa [y, gaussOrbit, gaussHalfOpenPrefixCylinder] using hx
    | succ n =>
        dsimp [y]
        rw [hlen]
        exact gaussOrbit_succ_mem_Ico n x
  exact ⟨y, hy, (eq_gaussInverseWord_gaussOrbit_of_mem_prefix hpos hx).symm⟩

theorem gaussInverseWord_image_Ico_diff_prefix_subset_singleton
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    gaussInverseWord w '' Ico (0 : ℝ) 1 \
        gaussHalfOpenPrefixCylinder w ⊆
      {gaussInverseWord w 0} := by
  rintro x ⟨⟨y, hy, rfl⟩, hnot⟩
  have hy0 : y = 0 := by
    by_contra hne
    have hyIoo : y ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hy.1 (Ne.symm hne), hy.2⟩
    exact hnot (gaussInverseWord_mem_gaussHalfOpenPrefixCylinder_of_Ioo
      hpos hyIoo)
  simp only [mem_singleton_iff, hy0]

theorem gaussMeasure_gaussInverseWord_image_Ico_eq_prefixCylinder
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    gaussMeasure (gaussInverseWord w '' Ico (0 : ℝ) 1) =
      gaussMeasure (gaussHalfOpenPrefixCylinder w) := by
  have hnull : gaussMeasure ({gaussInverseWord w 0} : Set ℝ) = 0 :=
    gaussMeasure_singleton _
  apply measure_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
  constructor
  · intro himage
    by_contra hnot
    exact hx (gaussInverseWord_image_Ico_diff_prefix_subset_singleton
      hpos ⟨himage, hnot⟩)
  · exact fun hpref =>
      gaussHalfOpenPrefixCylinder_subset_gaussInverseWord_image_Ico hpos hpref

theorem gaussMeasure_prefixCylinder_eq_tailRatio_lintegral
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    gaussMeasure (gaussHalfOpenPrefixCylinder w) =
      ∫⁻ y in Ico (0 : ℝ) 1,
        ENNReal.ofReal (gaussPrefixTailRatio w y) ∂gaussMeasure := by
  rw [← gaussMeasure_gaussInverseWord_image_Ico_eq_prefixCylinder hpos]
  simpa using
    gaussInverseWord_lintegral_change hpos measurableSet_Ico
      (fun _ hy => ⟨hy.1, hy.2.le⟩) (fun _ => 1) measurable_const

def gaussPrefixWordProbability (w : List ℕ) : ℝ :=
  gaussMeasure.real (gaussHalfOpenPrefixCylinder w)

theorem one_div_prefixScale_le_gaussPrefixWordProbability
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    1 / (4 * (((gaussPrefixMobius w).D : ℝ) *
      ((gaussPrefixMobius w).B + (gaussPrefixMobius w).D : ℕ))) ≤
      gaussPrefixWordProbability w := by
  let C : ℝ := (gaussPrefixMobius w).C
  let D : ℝ := (gaussPrefixMobius w).D
  let E : ℝ := (gaussPrefixMobius w).A + (gaussPrefixMobius w).C
  let F : ℝ := (gaussPrefixMobius w).B + (gaussPrefixMobius w).D
  let c : ℝ := 1 / (4 * (D * F))
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast gaussPrefixMobius_D_pos hpos
  have hF : 0 < F := by
    have hDNat := gaussPrefixMobius_D_pos hpos
    have hFNat : 0 <
        (gaussPrefixMobius w).B + (gaussPrefixMobius w).D := by omega
    dsimp [F]
    exact_mod_cast hFNat
  have hc : 0 < c := by dsimp [c]; positivity
  have hENN : ENNReal.ofReal c ≤
      gaussMeasure (gaussHalfOpenPrefixCylinder w) := by
    rw [gaussMeasure_prefixCylinder_eq_tailRatio_lintegral hpos]
    calc
      ENNReal.ofReal c =
          ∫⁻ _z in Ico (0 : ℝ) 1, ENNReal.ofReal c ∂gaussMeasure := by
        simp [gaussMeasure_Ico_unit]
      _ ≤ ∫⁻ z in Ico (0 : ℝ) 1,
          ENNReal.ofReal (gaussPrefixTailRatio w z) ∂gaussMeasure := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
        apply ENNReal.ofReal_le_ofReal
        rw [gaussPrefixTailRatio_eq_mobiusTailDensity hpos
          ⟨hz.1, hz.2.le⟩]
        exact one_div_four_mul_le_mobiusTailDensity
          (C := C) (D := D) (E := E) (F := F)
          (by positivity) hD (by
            dsimp [C, D]
            exact_mod_cast gaussPrefixMobius_C_le_D hpos)
          (by positivity) hF (by
            dsimp [E, F]
            exact_mod_cast gaussPrefixMobius_A_add_C_le_B_add_D hpos)
          ⟨hz.1, hz.2.le⟩
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hENN
  rw [ENNReal.toReal_ofReal hc.le] at hreal
  change c ≤ gaussPrefixWordProbability w at hreal
  simpa only [c, C, D, E, F, Nat.cast_add] using hreal

theorem gaussPrefixWordProbability_pos
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    0 < gaussPrefixWordProbability w := by
  have hD : (0 : ℝ) < (gaussPrefixMobius w).D := by
    exact_mod_cast gaussPrefixMobius_D_pos hpos
  have hFNat : 0 <
      (gaussPrefixMobius w).B + (gaussPrefixMobius w).D := by
    have hDNat := gaussPrefixMobius_D_pos hpos
    omega
  have hF : (0 : ℝ) <
      ((gaussPrefixMobius w).B + (gaussPrefixMobius w).D : ℕ) := by
    exact_mod_cast hFNat
  have hlower := one_div_prefixScale_le_gaussPrefixWordProbability hpos
  exact lt_of_lt_of_le (by positivity) hlower

theorem gaussPrefixTailRatio_le_eight_mul_probability
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussPrefixTailRatio w y ≤
      8 * gaussPrefixWordProbability w := by
  have hENN : ENNReal.ofReal (gaussPrefixTailRatio w y) ≤
      8 * gaussMeasure (gaussHalfOpenPrefixCylinder w) := by
    rw [gaussMeasure_prefixCylinder_eq_tailRatio_lintegral hpos]
    calc
      ENNReal.ofReal (gaussPrefixTailRatio w y) =
          ∫⁻ _z in Ico (0 : ℝ) 1,
            ENNReal.ofReal (gaussPrefixTailRatio w y) ∂gaussMeasure := by
        simp [gaussMeasure_Ico_unit]
      _ ≤ ∫⁻ z in Ico (0 : ℝ) 1,
          8 * ENNReal.ofReal (gaussPrefixTailRatio w z)
            ∂gaussMeasure := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal (8 : ℝ) by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
        exact ENNReal.ofReal_le_ofReal
          (gaussPrefixTailRatio_le_eight_mul hpos hy ⟨hz.1, hz.2.le⟩)
      _ = 8 * ∫⁻ z in Ico (0 : ℝ) 1,
          ENNReal.ofReal (gaussPrefixTailRatio w z) ∂gaussMeasure := by
        rw [lintegral_const_mul]
        exact (measurable_gaussPrefixTailRatio w).ennreal_ofReal
  have hreal := ENNReal.toReal_mono (by finiteness) hENN
  simpa only [ENNReal.toReal_ofReal
      (gaussPrefixTailRatio_pos hpos hy).le,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, measureReal_def,
    gaussPrefixWordProbability] using hreal

def gaussPrefixWordNormalizedDensity (w : List ℕ) (y : ℝ) : ℝ :=
  gaussPrefixTailRatio w y / gaussPrefixWordProbability w

theorem measurable_gaussPrefixWordNormalizedDensity (w : List ℕ) :
    Measurable (gaussPrefixWordNormalizedDensity w) :=
  (measurable_gaussPrefixTailRatio w).div_const _

theorem gaussPrefixWordNormalizedDensity_nonnegative
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    GaussUnitNonnegative (gaussPrefixWordNormalizedDensity w) := by
  intro y hy
  exact div_nonneg (gaussPrefixTailRatio_pos hpos hy).le
    (gaussPrefixWordProbability_pos hpos).le

theorem gaussPrefixWordNormalizedDensity_upperBound_eight
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    GaussUnitUpperBound 8 (gaussPrefixWordNormalizedDensity w) := by
  intro y hy
  unfold gaussPrefixWordNormalizedDensity
  rw [div_le_iff₀ (gaussPrefixWordProbability_pos hpos)]
  simpa only [mul_comm] using
    gaussPrefixTailRatio_le_eight_mul_probability hpos hy

theorem gaussPrefixWordNormalizedDensity_lipschitz
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    GaussUnitLipschitzBound 48
      (gaussPrefixWordNormalizedDensity w) := by
  let D : ℝ := (gaussPrefixMobius w).D
  let F : ℝ :=
    ((gaussPrefixMobius w).B + (gaussPrefixMobius w).D : ℕ)
  let p : ℝ := gaussPrefixWordProbability w
  have hp : 0 < p := gaussPrefixWordProbability_pos hpos
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast gaussPrefixMobius_D_pos hpos
  have hF : 0 < F := by
    have hDNat := gaussPrefixMobius_D_pos hpos
    have hFNat : 0 <
        (gaussPrefixMobius w).B + (gaussPrefixMobius w).D := by omega
    dsimp [F]
    exact_mod_cast hFNat
  have hscale : 12 / (D * F) ≤ 48 * p := by
    have hlower := one_div_prefixScale_le_gaussPrefixWordProbability hpos
    have hlower' : 1 / (4 * (D * F)) ≤ p := by
      simpa only [D, F, p] using hlower
    calc
      12 / (D * F) = 48 * (1 / (4 * (D * F))) := by
        field_simp [ne_of_gt (mul_pos hD hF)]
        norm_num
      _ ≤ 48 * p := mul_le_mul_of_nonneg_left hlower' (by norm_num)
  have hlip : GaussUnitLipschitzBound (12 / (D * F))
      (gaussPrefixTailRatio w) := by
    simpa only [D, F] using gaussPrefixTailRatio_lipschitz_scaled hpos
  intro y hy z hz
  unfold gaussPrefixWordNormalizedDensity
  rw [div_sub_div_same, abs_div, abs_of_pos hp]
  calc
    |gaussPrefixTailRatio w y - gaussPrefixTailRatio w z| / p ≤
        (12 / (D * F) * |y - z|) / p := by
      exact div_le_div_of_nonneg_right (hlip hy hz) hp.le
    _ ≤ (48 * p * |y - z|) / p := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hscale (abs_nonneg _)) hp.le
    _ = 48 * |y - z| := by field_simp [ne_of_gt hp]

theorem lintegral_gaussPrefixWordNormalizedDensity
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    (∫⁻ y, ENNReal.ofReal (gaussPrefixWordNormalizedDensity w y)
      ∂gaussMeasure) = 1 := by
  have hp : 0 < gaussPrefixWordProbability w :=
    gaussPrefixWordProbability_pos hpos
  have hAE : (Set.univ : Set ℝ) =ᵐ[gaussMeasure] Ico (0 : ℝ) 1 := by
    filter_upwards [gaussMeasure_Ico_ae] with y hy
    constructor
    · intro _h
      exact hy
    · intro _h
      exact mem_univ y
  have hrestrict : gaussMeasure =
      gaussMeasure.restrict (Ico (0 : ℝ) 1) := by
    calc
      gaussMeasure = gaussMeasure.restrict (Set.univ : Set ℝ) :=
        (Measure.restrict_univ (μ := gaussMeasure)).symm
      _ = gaussMeasure.restrict (Ico (0 : ℝ) 1) :=
        Measure.restrict_congr_set hAE
  unfold gaussPrefixWordNormalizedDensity
  simp_rw [ENNReal.ofReal_div_of_pos hp, div_eq_mul_inv]
  rw [lintegral_mul_const]
  · rw [hrestrict]
    rw [← gaussMeasure_prefixCylinder_eq_tailRatio_lintegral hpos]
    rw [show gaussMeasure (gaussHalfOpenPrefixCylinder w) =
        ENNReal.ofReal (gaussPrefixWordProbability w) by
      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm]
    exact ENNReal.mul_inv_cancel
      (by
        rw [ENNReal.ofReal_ne_zero_iff]
        exact hp)
      ENNReal.ofReal_ne_top
  · exact (measurable_gaussPrefixTailRatio w).ennreal_ofReal

theorem gaussOrbit_gaussInverseWord_of_Ioo
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    gaussOrbit w.length (gaussInverseWord w y) = y := by
  induction w with
  | nil => simp [gaussOrbit, gaussInverseWord]
  | cons q w ih =>
      have hq : 0 < q := hpos q (by simp)
      have htail : IsPositiveCFWord w := by
        intro a ha
        exact hpos a (by simp [ha])
      have htailIoo := gaussInverseWord_mem_Ioo htail hy
      simp only [List.length_cons, gaussInverseWord]
      rw [show w.length + 1 = w.length + 1 by rfl,
        gaussOrbit_succ_apply_right,
        gaussMap_gaussInverseBranch
          ⟨htailIoo.1.le, htailIoo.2⟩ q hq]
      exact ih htail

theorem gaussMeasure_prefixCylinder_inter_orbit_preimage_eq_image
    {w : List ℕ} (hpos : IsPositiveCFWord w) {B : Set ℝ} :
    gaussMeasure (gaussHalfOpenPrefixCylinder w ∩
        (gaussOrbit w.length) ⁻¹' B) =
      gaussMeasure (gaussInverseWord w '' (B ∩ Ico (0 : ℝ) 1)) := by
  have hnull : gaussMeasure ({gaussInverseWord w 0} : Set ℝ) = 0 :=
    gaussMeasure_singleton _
  apply measure_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
  constructor
  · rintro ⟨hpref, hfuture⟩
    let y := gaussOrbit w.length x
    have hy : y ∈ Ico (0 : ℝ) 1 := by
      cases hlen : w.length with
      | zero =>
          have hw : w = [] := by simpa using hlen
          subst w
          simpa [y, gaussOrbit, gaussHalfOpenPrefixCylinder] using hpref
      | succ n =>
          dsimp [y]
          rw [hlen]
          exact gaussOrbit_succ_mem_Ico n x
    exact ⟨y, ⟨hfuture, hy⟩,
      (eq_gaussInverseWord_gaussOrbit_of_mem_prefix hpos hpref).symm⟩
  · rintro ⟨y, ⟨hyB, hyIco⟩, rfl⟩
    have hy0 : y ≠ 0 := by
      intro hzero
      subst y
      exact hx (mem_singleton _)
    have hyIoo : y ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hyIco.1 (Ne.symm hy0), hyIco.2⟩
    exact ⟨gaussInverseWord_mem_gaussHalfOpenPrefixCylinder_of_Ioo
        hpos hyIoo,
      by simpa [gaussOrbit_gaussInverseWord_of_Ioo hpos hyIoo] using hyB⟩

theorem gaussMeasure_prefixCylinder_inter_orbit_preimage
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {B : Set ℝ} (hBM : MeasurableSet B) :
    gaussMeasure (gaussHalfOpenPrefixCylinder w ∩
        (gaussOrbit w.length) ⁻¹' B) =
      ∫⁻ y in B,
        ENNReal.ofReal (gaussPrefixTailRatio w y) ∂gaussMeasure := by
  rw [gaussMeasure_prefixCylinder_inter_orbit_preimage_eq_image hpos]
  let tail : Set ℝ := B ∩ Ico (0 : ℝ) 1
  have hchange := gaussInverseWord_lintegral_change hpos
    (hBM.inter measurableSet_Ico)
    (fun _ hy => ⟨hy.2.1, hy.2.2.le⟩) (fun _ => 1) measurable_const
  have hBAE : B =ᵐ[gaussMeasure] tail := by
    filter_upwards [gaussMeasure_Ico_ae] with y hy
    constructor
    · intro hyB
      exact ⟨hyB, hy⟩
    · intro hyInter
      exact hyInter.1
  calc
    gaussMeasure (gaussInverseWord w '' tail) =
        ∫⁻ y in tail,
          ENNReal.ofReal (gaussPrefixTailRatio w y) ∂gaussMeasure := by
      calc
        gaussMeasure (gaussInverseWord w '' tail) =
            ∫⁻ _x in gaussInverseWord w '' tail, (1 : ℝ≥0∞)
              ∂gaussMeasure := by simp
        _ = ∫⁻ y in tail,
            ENNReal.ofReal (gaussPrefixTailRatio w y) * 1
              ∂gaussMeasure := by
          simpa only [tail] using hchange
        _ = ∫⁻ y in tail,
            ENNReal.ofReal (gaussPrefixTailRatio w y)
              ∂gaussMeasure := by simp
    _ = ∫⁻ y in B,
          ENNReal.ofReal (gaussPrefixTailRatio w y) ∂gaussMeasure := by
      rw [Measure.restrict_congr_set hBAE.symm]

theorem gaussMeasure_prefixCylinder_inter_later_preimage
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {B : Set ℝ} (hBM : MeasurableSet B) (m : ℕ) :
    gaussMeasure (gaussHalfOpenPrefixCylinder w ∩
        (gaussOrbit (w.length + m)) ⁻¹' B) =
      ∫⁻ y in B, (gaussTransferENN^[m])
        (fun z => ENNReal.ofReal (gaussPrefixTailRatio w z)) y
        ∂gaussMeasure := by
  have hfutureM : MeasurableSet ((gaussOrbit m) ⁻¹' B) :=
    hBM.preimage (measurable_gaussOrbit m)
  have hset : (gaussOrbit (w.length + m)) ⁻¹' B =
      (gaussOrbit w.length) ⁻¹' ((gaussOrbit m) ⁻¹' B) := by
    ext x
    change (gaussOrbit (w.length + m) x ∈ B) ↔
      (gaussOrbit m (gaussOrbit w.length x) ∈ B)
    rw [gaussOrbit_add_apply_right]
  rw [hset, gaussMeasure_prefixCylinder_inter_orbit_preimage hpos hfutureM]
  exact (setLIntegral_gaussTransferENN_iterate
    (measurable_gaussPrefixTailRatio w).ennreal_ofReal m hBM).symm

theorem lintegral_gaussPrefixWordNormalizedDensity_iterate
    {w : List ℕ} (hpos : IsPositiveCFWord w) (m : ℕ) :
    (∫⁻ y, ENNReal.ofReal
        ((gaussTransfer^[m]) (gaussPrefixWordNormalizedDensity w) y)
      ∂gaussMeasure) = 1 := by
  let f := gaussPrefixWordNormalizedDensity w
  have hf0 := gaussPrefixWordNormalizedDensity_nonnegative hpos
  have hf8 := gaussPrefixWordNormalizedDensity_upperBound_eight hpos
  have hpoint : ∀ᵐ y ∂gaussMeasure,
      ENNReal.ofReal ((gaussTransfer^[m]) f y) =
        (gaussTransferENN^[m]) (fun x => ENNReal.ofReal (f x)) y := by
    filter_upwards [gaussMeasure_unit_ae] with y hy
    exact ofReal_gaussTransfer_iterate_eq_gaussTransferENN_iterate
      (A := 8) hf0 hf8 m ⟨hy.1.le, hy.2⟩
  calc
    (∫⁻ y, ENNReal.ofReal ((gaussTransfer^[m]) f y)
        ∂gaussMeasure) =
      ∫⁻ y, (gaussTransferENN^[m])
        (fun x => ENNReal.ofReal (f x)) y ∂gaussMeasure :=
      lintegral_congr_ae hpoint
    _ = ∫⁻ y, ENNReal.ofReal (f y) ∂gaussMeasure :=
      lintegral_gaussTransferENN_iterate
        (measurable_gaussPrefixWordNormalizedDensity w).ennreal_ofReal m
    _ = 1 := lintegral_gaussPrefixWordNormalizedDensity hpos

theorem abs_gaussPrefixWordNormalizedDensity_iterate_sub_one_le
    {w : List ℕ} (hpos : IsPositiveCFWord w) (m : ℕ)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |(gaussTransfer^[m]) (gaussPrefixWordNormalizedDensity w) y - 1| ≤
      48 * (527 / 540 : ℝ) ^ m := by
  have hf0 := gaussPrefixWordNormalizedDensity_nonnegative hpos
  have hf8 := gaussPrefixWordNormalizedDensity_upperBound_eight hpos
  have hlip := gaussTransfer_iterate_lipschitz
    (A := 8) (K := 48) (by norm_num) hf0 hf8
      (gaussPrefixWordNormalizedDensity_lipschitz hpos) m
  have hlip' : GaussUnitLipschitzBound
      (48 * (527 / 540 : ℝ) ^ m)
      ((gaussTransfer^[m]) (gaussPrefixWordNormalizedDensity w)) := by
    convert hlip using 1
    ring
  exact abs_sub_one_le_of_gaussMean_one_of_unit_lipschitz
    (by positivity) hlip'
    (lintegral_gaussPrefixWordNormalizedDensity_iterate hpos m) hy

theorem ofReal_gaussPrefixTailRatio_eq_probability_mul_normalized_on_unit
    {w : List ℕ} (hpos : IsPositiveCFWord w) :
    GaussENNUnitEq
      (fun x => ENNReal.ofReal (gaussPrefixTailRatio w x))
      (fun x => ENNReal.ofReal (gaussPrefixWordProbability w) *
        ENNReal.ofReal (gaussPrefixWordNormalizedDensity w x)) := by
  intro x hx
  change ENNReal.ofReal (gaussPrefixTailRatio w x) =
    ENNReal.ofReal (gaussPrefixWordProbability w) *
      ENNReal.ofReal (gaussPrefixWordNormalizedDensity w x)
  rw [← ENNReal.ofReal_mul (gaussPrefixWordProbability_pos hpos).le]
  congr 1
  unfold gaussPrefixWordNormalizedDensity
  field_simp [ne_of_gt (gaussPrefixWordProbability_pos hpos)]

theorem gaussMeasure_prefixCylinder_inter_later_preimage_normalized
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {B : Set ℝ} (hBM : MeasurableSet B) (m : ℕ) :
    gaussMeasure (gaussHalfOpenPrefixCylinder w ∩
        (gaussOrbit (w.length + m)) ⁻¹' B) =
      ENNReal.ofReal (gaussPrefixWordProbability w) *
        ∫⁻ y in B, ENNReal.ofReal
          ((gaussTransfer^[m])
            (gaussPrefixWordNormalizedDensity w) y) ∂gaussMeasure := by
  let p := gaussPrefixWordProbability w
  let g := gaussPrefixWordNormalizedDensity w
  let c : ℝ≥0∞ := ENNReal.ofReal p
  let h : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (gaussPrefixTailRatio w x)
  let gE : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (g x)
  have hp : 0 < p := gaussPrefixWordProbability_pos hpos
  have hunit : GaussENNUnitEq h (fun x => c * gE x) := by
    simpa only [h, c, gE, g, p] using
      ofReal_gaussPrefixTailRatio_eq_probability_mul_normalized_on_unit hpos
  have hitUnit := gaussTransferENN_iterate_unit_congr hunit m
  have hrealUnit : ∀ ⦃y⦄, y ∈ Icc (0 : ℝ) 1 →
      (gaussTransferENN^[m]) gE y =
        ENNReal.ofReal ((gaussTransfer^[m]) g y) := by
    intro y hy
    exact (ofReal_gaussTransfer_iterate_eq_gaussTransferENN_iterate
      (A := 8)
      (gaussPrefixWordNormalizedDensity_nonnegative hpos)
      (gaussPrefixWordNormalizedDensity_upperBound_eight hpos)
      m hy).symm
  rw [gaussMeasure_prefixCylinder_inter_later_preimage hpos hBM m]
  change (∫⁻ y in B, (gaussTransferENN^[m]) h y ∂gaussMeasure) = _
  calc
    (∫⁻ y in B, (gaussTransferENN^[m]) h y ∂gaussMeasure) =
      ∫⁻ y in B, c * (gaussTransferENN^[m]) gE y
        ∂gaussMeasure := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae gaussMeasure_unit_ae] with y hy
      calc
        (gaussTransferENN^[m]) h y =
            (gaussTransferENN^[m]) (fun x => c * gE x) y :=
          hitUnit ⟨hy.1.le, hy.2⟩
        _ = c * (gaussTransferENN^[m]) gE y :=
          gaussTransferENN_iterate_const_mul c gE m y
    _ = c * ∫⁻ y in B, (gaussTransferENN^[m]) gE y
          ∂gaussMeasure := by
      rw [lintegral_const_mul]
      exact measurable_gaussTransferENN_iterate
        (measurable_gaussPrefixWordNormalizedDensity w).ennreal_ofReal m
    _ = c * ∫⁻ y in B,
        ENNReal.ofReal ((gaussTransfer^[m]) g y) ∂gaussMeasure := by
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae gaussMeasure_unit_ae] with y hy
      exact hrealUnit ⟨hy.1.le, hy.2⟩

theorem gaussMeasureReal_prefixCylinder_inter_later_preimage_eq
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {B : Set ℝ} (hBM : MeasurableSet B) (m : ℕ) :
    gaussMeasure.real (gaussHalfOpenPrefixCylinder w ∩
        (gaussOrbit (w.length + m)) ⁻¹' B) =
      gaussPrefixWordProbability w *
        (∫⁻ y in B, ENNReal.ofReal
          ((gaussTransfer^[m])
            (gaussPrefixWordNormalizedDensity w) y)
          ∂gaussMeasure).toReal := by
  have h := congrArg ENNReal.toReal
    (gaussMeasure_prefixCylinder_inter_later_preimage_normalized
      hpos hBM m)
  simpa only [measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (gaussPrefixWordProbability_pos hpos).le] using h

theorem gaussMeasureReal_prefixCylinder_inter_later_preimage_error_le
    {w : List ℕ} (hpos : IsPositiveCFWord w)
    {B : Set ℝ} (hBM : MeasurableSet B) (m : ℕ) :
    |gaussMeasure.real (gaussHalfOpenPrefixCylinder w ∩
        (gaussOrbit (w.length + m)) ⁻¹' B) -
      gaussMeasure.real (gaussHalfOpenPrefixCylinder w) *
        gaussMeasure.real B| ≤
      (48 * (527 / 540 : ℝ) ^ m) *
        gaussMeasure.real (gaussHalfOpenPrefixCylinder w) *
          gaussMeasure.real B := by
  let g := gaussPrefixWordNormalizedDensity w
  let I : ℝ := (∫⁻ y in B, ENNReal.ofReal
    ((gaussTransfer^[m]) g y) ∂gaussMeasure).toReal
  let p := gaussPrefixWordProbability w
  have hp : 0 < p := gaussPrefixWordProbability_pos hpos
  have hrepr := gaussMeasureReal_prefixCylinder_inter_later_preimage_eq
    hpos hBM m
  have hdev : |I - gaussMeasure.real B| ≤
      (48 * (527 / 540 : ℝ) ^ m) * gaussMeasure.real B := by
    apply abs_setLIntegral_toReal_sub_measureReal_le (by positivity)
      (gaussTransfer_iterate_unit_bounds (A := 8)
        (gaussPrefixWordNormalizedDensity_nonnegative hpos)
        (gaussPrefixWordNormalizedDensity_upperBound_eight hpos) m).1
    intro y hy
    exact abs_gaussPrefixWordNormalizedDensity_iterate_sub_one_le
      hpos m hy
  rw [hrepr]
  change |p * I - p * gaussMeasure.real B| ≤
    (48 * (527 / 540 : ℝ) ^ m) * p * gaussMeasure.real B
  rw [← mul_sub, abs_mul, abs_of_pos hp]
  calc
    p * |I - gaussMeasure.real B| ≤
        p * ((48 * (527 / 540 : ℝ) ^ m) *
          gaussMeasure.real B) :=
      mul_le_mul_of_nonneg_left hdev hp.le
    _ = (48 * (527 / 540 : ℝ) ^ m) * p *
        gaussMeasure.real B := by ring

def finiteGaussPrefixEvent (b : ℕ)
    (words : Finset (PositiveDigitWord b)) : Set ℝ :=
  ⋃ w ∈ words, positivePrefixCylinder b w

theorem pairwiseDisjoint_positivePrefixCylinder_on_finset
    (b : ℕ) (words : Finset (PositiveDigitWord b)) :
    (↑words : Set (PositiveDigitWord b)).PairwiseDisjoint
      (positivePrefixCylinder b) := by
  intro w _hw v _hv hwv
  exact pairwise_disjoint_positivePrefixCylinder b hwv

theorem pairwiseDisjoint_positivePrefixCylinder_inter_future_on_finset
    (b : ℕ) (words : Finset (PositiveDigitWord b)) (F : Set ℝ) :
    (↑words : Set (PositiveDigitWord b)).PairwiseDisjoint
      (fun w => positivePrefixCylinder b w ∩ F) := by
  intro w _hw v _hv hwv
  exact (pairwise_disjoint_positivePrefixCylinder b hwv).mono
    inter_subset_left inter_subset_left

theorem gaussMeasure_finiteGaussPrefixEvent
    (b : ℕ) (words : Finset (PositiveDigitWord b)) :
    gaussMeasure (finiteGaussPrefixEvent b words) =
      ∑ w ∈ words, gaussMeasure (positivePrefixCylinder b w) := by
  unfold finiteGaussPrefixEvent
  exact measure_biUnion_finset
    (pairwiseDisjoint_positivePrefixCylinder_on_finset b words)
    (fun w _ => measurableSet_positivePrefixCylinder b w)

theorem gaussMeasure_finiteGaussPrefixEvent_inter
    (b : ℕ) (words : Finset (PositiveDigitWord b))
    {F : Set ℝ} (hFM : MeasurableSet F) :
    gaussMeasure (finiteGaussPrefixEvent b words ∩ F) =
      ∑ w ∈ words,
        gaussMeasure (positivePrefixCylinder b w ∩ F) := by
  have hset : finiteGaussPrefixEvent b words ∩ F =
      ⋃ w ∈ words, (positivePrefixCylinder b w ∩ F) := by
    unfold finiteGaussPrefixEvent
    rw [iUnion_inter]
    congr 1
    funext w
    rw [iUnion_inter]
  rw [hset]
  exact measure_biUnion_finset
    (pairwiseDisjoint_positivePrefixCylinder_inter_future_on_finset
      b words F)
    (fun w _ => (measurableSet_positivePrefixCylinder b w).inter hFM)

theorem gaussMeasureReal_finiteGaussPrefixEvent_inter_later_error_le
    (b : ℕ) (words : Finset (PositiveDigitWord b))
    {B : Set ℝ} (hBM : MeasurableSet B) (m : ℕ) :
    |gaussMeasure.real (finiteGaussPrefixEvent b words ∩
        (gaussOrbit (b + m)) ⁻¹' B) -
      gaussMeasure.real (finiteGaussPrefixEvent b words) *
        gaussMeasure.real B| ≤
      (48 * (527 / 540 : ℝ) ^ m) *
        gaussMeasure.real (finiteGaussPrefixEvent b words) *
          gaussMeasure.real B := by
  let ε : ℝ := 48 * (527 / 540 : ℝ) ^ m
  let q : ℝ := gaussMeasure.real B
  let F : Set ℝ := (gaussOrbit (b + m)) ⁻¹' B
  have hFM : MeasurableSet F := hBM.preimage (measurable_gaussOrbit (b + m))
  have hinter := congrArg ENNReal.toReal
    (gaussMeasure_finiteGaussPrefixEvent_inter b words hFM)
  have hevent := congrArg ENNReal.toReal
    (gaussMeasure_finiteGaussPrefixEvent b words)
  have hinterReal : gaussMeasure.real
      (finiteGaussPrefixEvent b words ∩ F) =
      ∑ w ∈ words, gaussMeasure.real
        (positivePrefixCylinder b w ∩ F) := by
    simpa only [measureReal_def, ENNReal.toReal_sum
      (fun w _ => measure_ne_top _ _)] using hinter
  have heventReal : gaussMeasure.real (finiteGaussPrefixEvent b words) =
      ∑ w ∈ words, gaussMeasure.real
        (positivePrefixCylinder b w) := by
    simpa only [measureReal_def, ENNReal.toReal_sum
      (fun w _ => measure_ne_top _ _)] using hevent
  rw [hinterReal, heventReal]
  change |(∑ w ∈ words,
      gaussMeasure.real (positivePrefixCylinder b w ∩ F)) -
      (∑ w ∈ words, gaussMeasure.real (positivePrefixCylinder b w)) * q| ≤
    ε * (∑ w ∈ words, gaussMeasure.real (positivePrefixCylinder b w)) * q
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    |∑ w ∈ words,
        (gaussMeasure.real (positivePrefixCylinder b w ∩ F) -
          gaussMeasure.real (positivePrefixCylinder b w) * q)| ≤
      ∑ w ∈ words,
        |gaussMeasure.real (positivePrefixCylinder b w ∩ F) -
          gaussMeasure.real (positivePrefixCylinder b w) * q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ words,
        ε * gaussMeasure.real (positivePrefixCylinder b w) * q := by
      apply Finset.sum_le_sum
      intro w hw
      have hsingle :=
        gaussMeasureReal_prefixCylinder_inter_later_preimage_error_le
          w.2.2 hBM m
      have hlen : w.1.length + m = b + m := by rw [w.2.1]
      simpa only [positivePrefixCylinder, F, ε, q, hlen] using hsingle
    _ = ε * (∑ w ∈ words,
          gaussMeasure.real (positivePrefixCylinder b w)) * q := by
      rw [Finset.mul_sum, Finset.sum_mul]

def positiveDigitWordCode (b : ℕ) : PositiveDigitWord b → ℕ :=
  Classical.choose (Countable.exists_injective_nat (PositiveDigitWord b))

theorem injective_positiveDigitWordCode (b : ℕ) :
    Function.Injective (positiveDigitWordCode b) :=
  Classical.choose_spec
    (Countable.exists_injective_nat (PositiveDigitWord b))

theorem finite_positiveDigitWordCode_preimage_range (b R : ℕ) :
    ((positiveDigitWordCode b) ⁻¹'
      (↑(Finset.range R) : Set ℕ)).Finite := by
  exact Set.Finite.preimage
    (Set.injOn_of_injective (injective_positiveDigitWordCode b))
    (Finset.finite_toSet (Finset.range R))

def truncatedGaussPrefixWords (b : ℕ)
    (S : Set (PositiveDigitWord b)) (R : ℕ) :
    Finset (PositiveDigitWord b) := by
  classical
  exact ((finite_positiveDigitWordCode_preimage_range b R).toFinset).filter
    fun w => w ∈ S

theorem mem_truncatedGaussPrefixWords_iff
    {b : ℕ} {S : Set (PositiveDigitWord b)} {R : ℕ}
    {w : PositiveDigitWord b} :
    w ∈ truncatedGaussPrefixWords b S R ↔
      positiveDigitWordCode b w < R ∧ w ∈ S := by
  classical
  simp only [truncatedGaussPrefixWords, Finset.mem_filter,
    Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_coe,
    Finset.mem_range]

def gaussPrefixSetEvent (b : ℕ)
    (S : Set (PositiveDigitWord b)) : Set ℝ := by
  classical
  exact ⋃ w : PositiveDigitWord b,
    if w ∈ S then positivePrefixCylinder b w else ∅

def truncatedGaussPrefixEvent (b : ℕ)
    (S : Set (PositiveDigitWord b)) (R : ℕ) : Set ℝ :=
  finiteGaussPrefixEvent b (truncatedGaussPrefixWords b S R)

theorem monotone_truncatedGaussPrefixEvent
    (b : ℕ) (S : Set (PositiveDigitWord b)) :
    Monotone (truncatedGaussPrefixEvent b S) := by
  intro R T hRT x hx
  unfold truncatedGaussPrefixEvent finiteGaussPrefixEvent at hx ⊢
  obtain ⟨w, hwR, hxw⟩ := mem_iUnion₂.mp hx
  apply mem_iUnion₂.mpr
  refine ⟨w, ?_, hxw⟩
  rw [mem_truncatedGaussPrefixWords_iff] at hwR ⊢
  exact ⟨hwR.1.trans_le hRT, hwR.2⟩

theorem iUnion_truncatedGaussPrefixEvent
    (b : ℕ) (S : Set (PositiveDigitWord b)) :
    (⋃ R : ℕ, truncatedGaussPrefixEvent b S R) =
      gaussPrefixSetEvent b S := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨R, hxR⟩ := mem_iUnion.mp hx
    unfold truncatedGaussPrefixEvent finiteGaussPrefixEvent at hxR
    obtain ⟨w, hwR, hxw⟩ := mem_iUnion₂.mp hxR
    rw [mem_truncatedGaussPrefixWords_iff] at hwR
    unfold gaussPrefixSetEvent
    apply mem_iUnion.mpr
    refine ⟨w, ?_⟩
    simpa only [if_pos hwR.2] using hxw
  · intro hx
    unfold gaussPrefixSetEvent at hx
    obtain ⟨w, hxw⟩ := mem_iUnion.mp hx
    by_cases hwS : w ∈ S
    · apply mem_iUnion.mpr
      refine ⟨positiveDigitWordCode b w + 1, ?_⟩
      unfold truncatedGaussPrefixEvent finiteGaussPrefixEvent
      apply mem_iUnion₂.mpr
      refine ⟨w, ?_, ?_⟩
      · rw [mem_truncatedGaussPrefixWords_iff]
        exact ⟨Nat.lt_succ_self _, hwS⟩
      · simpa only [if_pos hwS] using hxw
    · rw [if_neg hwS] at hxw
      exact hxw.elim

theorem gaussMeasureReal_gaussPrefixSetEvent_inter_later_error_le
    (b : ℕ) (S : Set (PositiveDigitWord b))
    {B : Set ℝ} (hBM : MeasurableSet B) (m : ℕ) :
    |gaussMeasure.real (gaussPrefixSetEvent b S ∩
        (gaussOrbit (b + m)) ⁻¹' B) -
      gaussMeasure.real (gaussPrefixSetEvent b S) *
        gaussMeasure.real B| ≤
      (48 * (527 / 540 : ℝ) ^ m) *
        gaussMeasure.real (gaussPrefixSetEvent b S) *
          gaussMeasure.real B := by
  let A : Set ℝ := gaussPrefixSetEvent b S
  let F : Set ℝ := (gaussOrbit (b + m)) ⁻¹' B
  let AR : ℕ → Set ℝ := truncatedGaussPrefixEvent b S
  let ε : ℝ := 48 * (527 / 540 : ℝ) ^ m
  have hmonoA : Monotone AR := monotone_truncatedGaussPrefixEvent b S
  have hunionA : (⋃ R : ℕ, AR R) = A :=
    iUnion_truncatedGaussPrefixEvent b S
  have hmonoI : Monotone fun R => AR R ∩ F := by
    intro R T hRT
    exact inter_subset_inter_left F (hmonoA hRT)
  have hunionI : (⋃ R : ℕ, AR R ∩ F) = A ∩ F := by
    ext x
    constructor
    · intro hx
      obtain ⟨R, hxR⟩ := mem_iUnion.mp hx
      exact ⟨by
        rw [← hunionA]
        exact mem_iUnion.mpr ⟨R, hxR.1⟩, hxR.2⟩
    · rintro ⟨hxA, hxF⟩
      rw [← hunionA] at hxA
      obtain ⟨R, hxR⟩ := mem_iUnion.mp hxA
      exact mem_iUnion.mpr ⟨R, hxR, hxF⟩
  have hAENN := tendsto_measure_iUnion_atTop
    (μ := gaussMeasure) hmonoA
  rw [hunionA] at hAENN
  have hIENN := tendsto_measure_iUnion_atTop
    (μ := gaussMeasure) hmonoI
  rw [hunionI] at hIENN
  have hAreal : Tendsto (fun R => gaussMeasure.real (AR R)) atTop
      (𝓝 (gaussMeasure.real A)) := by
    have h := (ENNReal.continuousAt_toReal (by finiteness)).tendsto.comp hAENN
    exact h
  have hIreal : Tendsto (fun R => gaussMeasure.real (AR R ∩ F)) atTop
      (𝓝 (gaussMeasure.real (A ∩ F))) := by
    have h := (ENNReal.continuousAt_toReal (by finiteness)).tendsto.comp hIENN
    exact h
  have hleft : Tendsto
      (fun R => |gaussMeasure.real (AR R ∩ F) -
        gaussMeasure.real (AR R) * gaussMeasure.real B|) atTop
      (𝓝 |gaussMeasure.real (A ∩ F) -
        gaussMeasure.real A * gaussMeasure.real B|) :=
    (hIreal.sub (hAreal.mul tendsto_const_nhds)).abs
  have hright : Tendsto
      (fun R => ε * gaussMeasure.real (AR R) * gaussMeasure.real B) atTop
      (𝓝 (ε * gaussMeasure.real A * gaussMeasure.real B)) :=
    (tendsto_const_nhds.mul hAreal).mul tendsto_const_nhds
  have hfinite : ∀ R : ℕ,
      |gaussMeasure.real (AR R ∩ F) -
        gaussMeasure.real (AR R) * gaussMeasure.real B| ≤
      ε * gaussMeasure.real (AR R) * gaussMeasure.real B := by
    intro R
    exact gaussMeasureReal_finiteGaussPrefixEvent_inter_later_error_le
      b (truncatedGaussPrefixWords b S R) hBM m
  exact le_of_tendsto_of_tendsto hleft hright
    (Filter.Eventually.of_forall hfinite)

theorem gaussMeasure_unit_diff_positivePrefixDomain (b : ℕ) :
    gaussMeasure (Ioc (0 : ℝ) 1 \ positivePrefixDomain b) = 0 :=
  measure_mono_null (unit_diff_positivePrefixDomain_subset_exceptional b)
    (gaussMeasure_gaussPrefixExceptional b)

theorem selectedGaussPrefixWord_preimage_ae_eq_gaussPrefixSetEvent
    (b : ℕ) (S : Set (PositiveDigitWord b)) :
    (selectedGaussPrefixWord b) ⁻¹' S =ᵐ[gaussMeasure]
      gaussPrefixSetEvent b S := by
  have hdiffAE : ∀ᵐ x ∂gaussMeasure,
      x ∉ Ioc (0 : ℝ) 1 \ positivePrefixDomain b :=
    measure_eq_zero_iff_ae_notMem.mp
      (gaussMeasure_unit_diff_positivePrefixDomain b)
  filter_upwards [gaussMeasure_unit_ae, hdiffAE] with x hxunit hxdiff
  have hdomain : x ∈ positivePrefixDomain b := by
    by_contra hnot
    exact hxdiff ⟨hxunit, hnot⟩
  constructor
  · intro hxS
    have hxS' : selectedGaussPrefixWord b x ∈ S := hxS
    unfold gaussPrefixSetEvent
    apply mem_iUnion.mpr
    refine ⟨selectedGaussPrefixWord b x, ?_⟩
    rw [if_pos hxS']
    exact selectedGaussPrefixWord_mem hdomain
  · intro hxEvent
    unfold gaussPrefixSetEvent at hxEvent
    obtain ⟨w, hxw⟩ := mem_iUnion.mp hxEvent
    by_cases hwS : w ∈ S
    · have hxCell : x ∈ positivePrefixCylinder b w := by
        simpa only [if_pos hwS] using hxw
      have hselected := selectedGaussPrefixWord_eq_of_mem w hxCell
      change selectedGaussPrefixWord b x ∈ S
      rw [hselected]
      exact hwS
    · rw [if_neg hwS] at hxw
      exact hxw.elim

def gaussPrefixMeasurableSpace (b : ℕ) : MeasurableSpace ℝ :=
  MeasurableSpace.comap (selectedGaussPrefixWord b) ⊤

def gaussFutureMeasurableSpace (n : ℕ) : MeasurableSpace ℝ :=
  MeasurableSpace.comap (gaussOrbit n) (borel ℝ)

theorem gaussPrefixMeasurableSpace_le (b : ℕ) :
    gaussPrefixMeasurableSpace b ≤ (borel ℝ) := by
  unfold gaussPrefixMeasurableSpace
  exact (measurable_selectedGaussPrefixWord b).comap_le

theorem gaussFutureMeasurableSpace_le (n : ℕ) :
    gaussFutureMeasurableSpace n ≤ (borel ℝ) := by
  unfold gaussFutureMeasurableSpace
  exact (measurable_gaussOrbit n).comap_le

theorem gaussMeasureReal_prefixMeasurableSet_inter_later_error_le
    (b : ℕ) {A B : Set ℝ}
    (hAM : @MeasurableSet ℝ (gaussPrefixMeasurableSpace b) A)
    (hBM : MeasurableSet B) (m : ℕ) :
    |gaussMeasure.real (A ∩ (gaussOrbit (b + m)) ⁻¹' B) -
      gaussMeasure.real A * gaussMeasure.real B| ≤
      (48 * (527 / 540 : ℝ) ^ m) *
        gaussMeasure.real A * gaussMeasure.real B := by
  rw [gaussPrefixMeasurableSpace, MeasurableSpace.measurableSet_comap] at hAM
  obtain ⟨S, _hSM, hpre⟩ := hAM
  have hAE := selectedGaussPrefixWord_preimage_ae_eq_gaussPrefixSetEvent b S
  have hAmeasure := hAE.measure_eq
  have hFself : ((gaussOrbit (b + m)) ⁻¹' B : Set ℝ) =ᵐ[gaussMeasure]
      (gaussOrbit (b + m)) ⁻¹' B :=
    Filter.Eventually.of_forall fun _ => Iff.rfl
  have hIAE := hAE.inter hFself
  have hImeasure := hIAE.measure_eq
  have hAreal : gaussMeasure.real ((selectedGaussPrefixWord b) ⁻¹' S) =
      gaussMeasure.real (gaussPrefixSetEvent b S) := by
    simpa only [measureReal_def] using congrArg ENNReal.toReal hAmeasure
  have hIreal : gaussMeasure.real
      ((selectedGaussPrefixWord b) ⁻¹' S ∩
        (gaussOrbit (b + m)) ⁻¹' B) =
      gaussMeasure.real (gaussPrefixSetEvent b S ∩
        (gaussOrbit (b + m)) ⁻¹' B) := by
    simpa only [measureReal_def] using congrArg ENNReal.toReal hImeasure
  rw [← hpre]
  rw [hIreal, hAreal]
  exact gaussMeasureReal_gaussPrefixSetEvent_inter_later_error_le
    b S hBM m

theorem gaussPrefixFuture_eventRelativeMixing (b m : ℕ) :
    EventRelativeMixing (gaussPrefixMeasurableSpace b)
      (gaussFutureMeasurableSpace (b + m)) gaussMeasure
      (48 * (527 / 540 : ℝ) ^ m) := by
  intro A B hAM hBM
  rw [gaussFutureMeasurableSpace, MeasurableSpace.measurableSet_comap] at hBM
  obtain ⟨C, hCM, hpre⟩ := hBM
  rw [← hpre]
  rw [gaussMeasure_real_gaussOrbit_preimage (b + m) hCM]
  exact gaussMeasureReal_prefixMeasurableSet_inter_later_error_le
    b hAM hCM m

theorem gaussPrefixFuture_covariance_complex
    (b m : ℕ) {f g : ℝ → ℂ}
    (hfM : @Measurable ℝ ℂ (gaussPrefixMeasurableSpace b) (borel ℂ) f)
    (hgM : @Measurable ℝ ℂ (gaussFutureMeasurableSpace (b + m))
      (borel ℂ) g)
    (hfi : Integrable f gaussMeasure) (hgi : Integrable g gaussMeasure) :
    Integrable (fun x => f x * g x) gaussMeasure ∧
      ‖(∫ x, f x * g x ∂gaussMeasure) -
          (∫ x, f x ∂gaussMeasure) * ∫ x, g x ∂gaussMeasure‖ ≤
        4 * (48 * (527 / 540 : ℝ) ^ m) *
          (∫ x, ‖f x‖ ∂gaussMeasure) *
            ∫ x, ‖g x‖ ∂gaussMeasure := by
  exact (gaussPrefixFuture_eventRelativeMixing b m).covariance_complex
    (gaussPrefixMeasurableSpace b) (gaussFutureMeasurableSpace (b + m))
    gaussMeasure (48 * (527 / 540 : ℝ) ^ m) (by positivity)
    (gaussPrefixMeasurableSpace_le b)
    (gaussFutureMeasurableSpace_le (b + m)) hfM hgM hfi hgi

end

end Erdos1002

end

-- Erdos1002.GaussPrefixDeepestCylinder
section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Erdos1002

noncomputable section

local instance gaussPrefixDeepestCylinderPropDecidable (P : Prop) :
    Decidable P := Classical.propDecidable P

def positiveDigitWordTake {m : ℕ} (n : ℕ) (hnm : n ≤ m)
    (w : PositiveDigitWord m) : PositiveDigitWord n :=
  ⟨w.1.take n, by simp [w.2.1, Nat.min_eq_left hnm], by
    intro q hq
    exact w.2.2 q (List.mem_of_mem_take hq)⟩

@[simp] theorem positiveDigitWordTake_val {m : ℕ} (n : ℕ)
    (hnm : n ≤ m) (w : PositiveDigitWord m) :
    (positiveDigitWordTake n hnm w).1 = w.1.take n := rfl

theorem mem_positivePrefixCylinder_positiveDigitWordTake
    {n m : ℕ} (hnm : n ≤ m) (w : PositiveDigitWord m)
    {x : ℝ} (hxUnit : x ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ positivePrefixCylinder m w) :
    x ∈ positivePrefixCylinder n (positiveDigitWordTake n hnm w) := by
  have hword : w.1.take n ++ w.1.drop n = w.1 :=
    List.take_append_drop n w.1
  have hsplit :=
    (mem_gaussHalfOpenPrefixCylinder_append_iff
      (w.1.take n) (w.1.drop n) hxUnit).1
  change x ∈ gaussHalfOpenPrefixCylinder (w.1.take n)
  exact (hsplit (by rw [hword]; exact hx)).1

theorem selectedGaussPrefixWord_eq_positiveDigitWordTake
    {n m : ℕ} (hnm : n ≤ m) (w : PositiveDigitWord m)
    {x : ℝ} (hxUnit : x ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ positivePrefixCylinder m w) :
    selectedGaussPrefixWord n x = positiveDigitWordTake n hnm w := by
  apply selectedGaussPrefixWord_eq_of_mem
  exact mem_positivePrefixCylinder_positiveDigitWordTake hnm w hxUnit hx

theorem cfTerminalDenominator_le_append_singleton
    (w : List ℕ) {q : ℕ} (hq : 0 < q) :
    cfTerminalDenominator w ≤ cfTerminalDenominator (w ++ [q]) := by
  rw [← gaussPrefixMobius_D_eq_terminalDenominator,
    ← gaussPrefixMobius_D_eq_terminalDenominator,
    gaussPrefixMobius_append_singleton]
  dsimp only
  have hmul : (gaussPrefixMobius w).D ≤
      q * (gaussPrefixMobius w).D :=
    Nat.le_mul_of_pos_left _ hq
  omega

theorem two_mul_cfTerminalDenominator_le_append_two
    (u : List ℕ) {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    2 * cfTerminalDenominator u ≤
      cfTerminalDenominator (u ++ [q, r]) := by
  have hfirst : cfTerminalDenominator u ≤
      cfTerminalDenominator (u ++ [q]) :=
    cfTerminalDenominator_le_append_singleton u hq
  have hformula :
      cfTerminalDenominator (u ++ [q, r]) =
        cfTerminalDenominator u +
          r * cfTerminalDenominator (u ++ [q]) := by
    rw [show u ++ [q, r] = (u ++ [q]) ++ [r] by simp]
    rw [← gaussPrefixMobius_D_eq_terminalDenominator,
      gaussPrefixMobius_append_singleton]
    dsimp only
    rw [show (gaussPrefixMobius (u ++ [q])).C =
        (gaussPrefixMobius u).D by
      rw [gaussPrefixMobius_append_singleton]]
    rw [gaussPrefixMobius_D_eq_terminalDenominator,
      gaussPrefixMobius_D_eq_terminalDenominator]
  rw [hformula]
  have hmul : cfTerminalDenominator (u ++ [q]) ≤
      r * cfTerminalDenominator (u ++ [q]) :=
    Nat.le_mul_of_pos_left _ hr
  omega

theorem pow_two_div_two_mul_cfTerminalDenominator_le_append
    (u : List ℕ) {v : List ℕ} (hv : IsPositiveCFWord v) :
    2 ^ (v.length / 2) * cfTerminalDenominator u ≤
      cfTerminalDenominator (u ++ v) := by
  induction v using List.twoStepInduction generalizing u with
  | nil => simp
  | singleton q =>
      have hq : 0 < q := hv q (by simp)
      simpa using cfTerminalDenominator_le_append_singleton u hq
  | cons_cons q r v ih _ihOne =>
      have hq : 0 < q := hv q (by simp)
      have hr : 0 < r := hv r (by simp)
      have hvTail : IsPositiveCFWord v := by
        intro a ha
        exact hv a (by simp [ha])
      have hpair : 2 * cfTerminalDenominator u ≤
          cfTerminalDenominator (u ++ [q, r]) :=
        two_mul_cfTerminalDenominator_le_append_two u hq hr
      have htail := ih (u := u ++ [q, r]) hvTail
      have hpow :
          2 ^ ((q :: r :: v).length / 2) =
            2 ^ (v.length / 2) * 2 := by
        simp only [List.length_cons]
        rw [show (v.length + 1 + 1) / 2 = v.length / 2 + 1 by omega,
          pow_succ]
      rw [hpow]
      calc
        2 ^ (v.length / 2) * 2 * cfTerminalDenominator u =
            2 ^ (v.length / 2) *
              (2 * cfTerminalDenominator u) := by ring
        _ ≤ 2 ^ (v.length / 2) *
              cfTerminalDenominator (u ++ [q, r]) :=
          Nat.mul_le_mul_left _ hpair
        _ ≤ cfTerminalDenominator ((u ++ [q, r]) ++ v) := htail
        _ = cfTerminalDenominator (u ++ (q :: r :: v)) := by
          congr 1
          simp

theorem pow_two_depthGap_mul_cfTerminalDenominator_take_le
    {m : ℕ} (n : ℕ) (hnm : n ≤ m) (w : PositiveDigitWord m) :
    2 ^ ((m - n) / 2) *
        cfTerminalDenominator (positiveDigitWordTake n hnm w).1 ≤
      cfTerminalDenominator w.1 := by
  have hdrop : IsPositiveCFWord (w.1.drop n) := by
    intro q hq
    exact w.2.2 q (List.mem_of_mem_drop hq)
  have hgrowth :=
    pow_two_div_two_mul_cfTerminalDenominator_le_append
      (w.1.take n) hdrop
  have hlength : (w.1.drop n).length = m - n := by
    rw [List.length_drop, w.2.1]
  simpa only [positiveDigitWordTake_val, hlength,
    List.take_append_drop] using hgrowth

variable {ι : Type*} [Fintype ι]

def ExactDepthBoundedPositiveWord (N n : ℕ) :=
  {w : BoundedPositiveTerminalWord N // w.1.length = n}

def ExactDepthBoundedPositiveWord.mono
    {R N n : ℕ} (hRN : R ≤ N)
    (w : ExactDepthBoundedPositiveWord R n) :
    ExactDepthBoundedPositiveWord N n :=
  ⟨⟨w.1.1, w.1.2.1, w.1.2.2.1, w.1.2.2.2.trans hRN⟩, w.2⟩

@[simp] theorem ExactDepthBoundedPositiveWord.mono_val
    {R N n : ℕ} (hRN : R ≤ N)
    (w : ExactDepthBoundedPositiveWord R n) :
    (w.mono hRN).1.1 = w.1.1 := rfl

def ExactDepthBoundedPositiveWord.toPositive
    {N n : ℕ} (w : ExactDepthBoundedPositiveWord N n) :
    PositiveDigitWord n :=
  ⟨w.1.1, w.2, w.1.2.2.1⟩

@[simp] theorem ExactDepthBoundedPositiveWord.mono_toPositive
    {R N n : ℕ} (hRN : R ≤ N)
    (w : ExactDepthBoundedPositiveWord R n) :
    (w.mono hRN).toPositive = w.toPositive := by
  rfl

def exactDepthBoundedCylinder {N n : ℕ}
    (w : ExactDepthBoundedPositiveWord N n) : Set ℝ :=
  positivePrefixCylinder n w.toPositive

@[simp] theorem exactDepthBoundedCylinder_mono
    {R N n : ℕ} (hRN : R ≤ N)
    (w : ExactDepthBoundedPositiveWord R n) :
    exactDepthBoundedCylinder (w.mono hRN) =
      exactDepthBoundedCylinder w := rfl

theorem two_mul_sum_weight_mul_le_of_common_scale
    { α : Type* } [Fintype α]
    (S : Finset α) (weight q : α → ℝ) {P Q : ℝ}
    (hP : 0 < P) (hQ : 0 ≤ Q)
    (hweight : ∀ z ∈ S, 0 ≤ weight z)
    (hscale : ∀ z ∈ S, weight z = 0 ∨ P * q z ≤ Q)
    (hbudget : 2 * (∑ z ∈ S, weight z) ≤ P) :
    2 * (∑ z ∈ S, weight z * q z) ≤ Q := by
  have hscaled :
      P * (∑ z ∈ S, weight z * q z) ≤
        (∑ z ∈ S, weight z) * Q := by
    calc
      P * (∑ z ∈ S, weight z * q z) =
          ∑ z ∈ S, weight z * (P * q z) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _hz
        ring
      _ ≤ ∑ z ∈ S, weight z * Q := by
        apply Finset.sum_le_sum
        intro z hz
        rcases hscale z hz with hzero | hzscale
        · simp only [hzero, zero_mul]
          exact le_rfl
        · exact mul_le_mul_of_nonneg_left hzscale (hweight z hz)
      _ = (∑ z ∈ S, weight z) * Q := by
        rw [Finset.sum_mul]
  have hcancel :
      P * (2 * (∑ z ∈ S, weight z * q z)) ≤ P * Q := by
    calc
      P * (2 * (∑ z ∈ S, weight z * q z)) =
          2 * (P * (∑ z ∈ S, weight z * q z)) := by ring
      _ ≤ 2 * ((∑ z ∈ S, weight z) * Q) := by
        exact mul_le_mul_of_nonneg_left hscaled (by norm_num)
      _ = (2 * (∑ z ∈ S, weight z)) * Q := by ring
      _ ≤ P * Q := mul_le_mul_of_nonneg_right hbudget hQ
  exact le_of_mul_le_mul_left hcancel hP

end

end Erdos1002

end

-- Erdos1002.GaussMovingSignedMarkedFourier
section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Erdos1002

noncomputable section

local instance gaussMovingSignedMarkedFourierPropDecidable (P : Prop) :
    Decidable P := Classical.propDecidable P

def gaussSelectedPrefixTorusMark (N n : ℕ) (x : ℝ) : ℝ :=
  (gaussPrefixMarkedPoint N n (selectedGaussPrefixWord n x) x).2.2

def gaussMovingMarkedTupleCharacter
    {r : ℕ} (N : ℕ) (h : Fin r → ℤ)
    (times : Fin r → ℕ) (x : ℝ) : ℂ :=
  ∏ i, paperExp ((h i : ℝ) *
    gaussSelectedPrefixTorusMark N (times i) x)

@[simp] theorem gaussMovingMarkedTupleCharacter_zero
    {r : ℕ} (N : ℕ) (times : Fin r → ℕ) (x : ℝ) :
    gaussMovingMarkedTupleCharacter N (fun _i ↦ 0) times x = 1 := by
  classical
  unfold gaussMovingMarkedTupleCharacter paperExp
  simp

def gaussMovingSignedMarkedTupleIntegrand
    {r : ℕ} (N : ℕ) (scale : ℝ)
    (lower upper : Fin r → ℝ) (h : Fin r → ℤ)
    (times : Fin r → ℕ) (x : ℝ) : ℂ :=
  (gaussSignedApproximationTupleEvent scale lower upper times).indicator
    (gaussMovingMarkedTupleCharacter N h times) x

@[simp] theorem gaussMovingSignedMarkedTupleIntegrand_zero
    {r : ℕ} (N : ℕ) (scale : ℝ)
    (lower upper : Fin r → ℝ) (times : Fin r → ℕ) (x : ℝ) :
    gaussMovingSignedMarkedTupleIntegrand
        N scale lower upper (fun _i ↦ 0) times x =
      (gaussSignedApproximationTupleEvent scale lower upper times).indicator
        (fun _x ↦ (1 : ℂ)) x := by
  unfold gaussMovingSignedMarkedTupleIntegrand
  by_cases hx : x ∈
      gaussSignedApproximationTupleEvent scale lower upper times
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
      gaussMovingMarkedTupleCharacter_zero]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

def movingSignedMarkedFourierTupleSum
    {r : ℕ} (mu : Measure ℝ) (N : ℕ) (scale : ℝ)
    (lower upper : Fin r → ℝ) (h : Fin r → ℤ)
    (tuples : Finset (Fin r → ℕ)) : ℂ :=
  ∑ times ∈ tuples,
    ∫ x, gaussMovingSignedMarkedTupleIntegrand
      N scale lower upper h times x ∂mu

def movingSignedApproximationTupleMassSum
    {r : ℕ} (mu : Measure ℝ) (scale : ℝ)
    (lower upper : Fin r → ℝ)
    (tuples : Finset (Fin r → ℕ)) : ℝ :=
  ∑ times ∈ tuples,
    mu.real (gaussSignedApproximationTupleEvent scale lower upper times)

theorem movingSignedMarkedFourierTupleSum_zero
    {r : ℕ} (mu : Measure ℝ) [IsFiniteMeasure mu]
    (N : ℕ) (scale : ℝ)
    (lower upper : Fin r → ℝ)
    (tuples : Finset (Fin r → ℕ)) :
    movingSignedMarkedFourierTupleSum mu N scale lower upper
        (fun _i ↦ 0) tuples =
      (movingSignedApproximationTupleMassSum
        mu scale lower upper tuples : ℂ) := by
  classical
  unfold movingSignedMarkedFourierTupleSum
    movingSignedApproximationTupleMassSum
  calc
    (∑ times ∈ tuples,
        ∫ x, gaussMovingSignedMarkedTupleIntegrand
          N scale lower upper (fun _i ↦ 0) times x ∂mu) =
        ∑ times ∈ tuples,
          (mu.real
            (gaussSignedApproximationTupleEvent
              scale lower upper times) : ℂ) := by
      apply Finset.sum_congr rfl
      intro times _htimes
      rw [show gaussMovingSignedMarkedTupleIntegrand
          N scale lower upper (fun _i ↦ 0) times =
          (gaussSignedApproximationTupleEvent
            scale lower upper times).indicator
              (fun _x ↦ (1 : ℂ)) by
        funext x
        exact gaussMovingSignedMarkedTupleIntegrand_zero
          N scale lower upper times x]
      rw [MeasureTheory.integral_indicator_const (1 : ℂ)
        (measurableSet_gaussSignedApproximationTupleEvent
          scale lower upper times)]
      simp
    _ = ((∑ times ∈ tuples,
          mu.real (gaussSignedApproximationTupleEvent
            scale lower upper times) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]

def gaussMovingSignedMarkedFourierTupleSum
    {r : ℕ} (N : ℕ) (scale : ℝ)
    (lower upper : Fin r → ℝ) (h : Fin r → ℤ)
    (tuples : Finset (Fin r → ℕ)) : ℂ :=
  movingSignedMarkedFourierTupleSum
    gaussMeasure N scale lower upper h tuples

@[simp] theorem gaussMovingSignedMarkedFourierTupleSum_zero
    {r : ℕ} (N : ℕ) (scale : ℝ)
    (lower upper : Fin r → ℝ)
    (tuples : Finset (Fin r → ℕ)) :
    gaussMovingSignedMarkedFourierTupleSum N scale lower upper
        (fun _i ↦ 0) tuples =
      (gaussMovingSignedApproximationTupleSum
        scale lower upper tuples : ℂ) := by
  rw [gaussMovingSignedMarkedFourierTupleSum,
    movingSignedMarkedFourierTupleSum_zero]
  rfl

end

end Erdos1002

end

-- Erdos1002.GaussMovingSignedMarkedContinuous
section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Erdos1002

noncomputable section

local instance gaussMovingSignedMarkedContinuousPropDecidable (P : Prop) :
    Decidable P := Classical.propDecidable P

local instance unitAddCircleMeasureSpaceMarkedContinuous :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance unitAddCircleProbabilityMarkedContinuous :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def unitTorusTrigPolynomial
    {r : ℕ} (p : (Fin r → ℤ) →₀ ℂ) :
    C(UnitAddTorus (Fin r), ℂ) :=
  p.sum fun mode coefficient ↦
    coefficient • UnitAddTorus.mFourier mode

theorem exists_unitTorusTrigPolynomial_norm_sub_lt
    {r : ℕ} (f : C(UnitAddTorus (Fin r), ℂ))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ p : (Fin r → ℤ) →₀ ℂ,
      ‖f - unitTorusTrigPolynomial p‖ < epsilon := by
  have hfClosure : f ∈
      (Submodule.span ℂ
        (Set.range (UnitAddTorus.mFourier (d := Fin r)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g, hgSpan, hfg⟩ :=
    Metric.mem_closure_iff.mp hfClosure epsilon hepsilon
  obtain ⟨p, hp⟩ :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp hgSpan
  refine ⟨p, ?_⟩
  have hpoly : unitTorusTrigPolynomial p = g := by
    exact hp
  simpa only [hpoly, dist_eq_norm] using hfg

private theorem integral_fourier_unitAddCircle (n : ℤ) :
    (∫ x : UnitAddCircle, fourier n x) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp only [fourier_zero]
    simp
  · rw [if_neg hn]
    exact integral_eq_zero_of_add_right_eq_neg
      (μ := AddCircle.haarAddCircle)
      (@fourier_add_half_inv_index (1 : ℝ) n hn (by norm_num))

theorem integral_unitAddTorus_mFourier
    {r : ℕ} (mode : Fin r → ℤ) :
    (∫ z : UnitAddTorus (Fin r), UnitAddTorus.mFourier mode z) =
      if mode = 0 then 1 else 0 := by
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    MeasureTheory.integral_fintype_prod_volume_eq_prod]
  simp_rw [integral_fourier_unitAddCircle]
  by_cases hmode : mode = 0
  · subst mode
    simp
  · rw [if_neg hmode]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hmode
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [Pi.zero_apply] at hi
    rw [if_neg hi]

theorem integral_unitTorusTrigPolynomial
    {r : ℕ} (p : (Fin r → ℤ) →₀ ℂ) :
    (∫ z : UnitAddTorus (Fin r), unitTorusTrigPolynomial p z) = p 0 := by
  classical
  unfold unitTorusTrigPolynomial Finsupp.sum
  rw [show (fun z : UnitAddTorus (Fin r) ↦
      ((∑ mode ∈ p.support,
        p mode • UnitAddTorus.mFourier mode) :
          C(UnitAddTorus (Fin r), ℂ)) z) =
      (fun z ↦ ∑ mode ∈ p.support,
        (p mode • UnitAddTorus.mFourier mode) z) by
    funext z
    change (ContinuousMap.evalAlgHom ℂ ℂ z)
      (∑ mode ∈ p.support,
        p mode • UnitAddTorus.mFourier mode) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro mode _hmode
    rw [map_smul]
    simp only [smul_eq_mul, ContinuousMap.smul_apply]
    rfl]
  rw [MeasureTheory.integral_finsetSum]
  · simp_rw [ContinuousMap.smul_apply, smul_eq_mul,
      integral_const_mul, integral_unitAddTorus_mFourier]
    by_cases hp : 0 ∈ p.support
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro mode _hmode hmodeNe
        simp [hmodeNe]
      · intro hnot
        exact (hnot hp).elim
    · have hp0 : p 0 = 0 := by
        simpa only [Finsupp.mem_support_iff, not_ne_iff] using hp
      calc
        ∑ mode ∈ p.support,
            p mode * (if mode = 0 then 1 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro mode hmodeSupport
          have hmodeNe : mode ≠ 0 := by
            intro hzero
            subst mode
            exact hp hmodeSupport
          simp [hmodeNe]
        _ = p 0 := hp0.symm
  · intro mode _hmode
    apply Integrable.of_bound
      ((UnitAddTorus.mFourier mode).continuous.measurable.const_smul
        (p mode)).aestronglyMeasurable ‖p mode‖
    filter_upwards with z
    change ‖p mode • UnitAddTorus.mFourier mode z‖ ≤ ‖p mode‖
    have hmodeNorm : ‖UnitAddTorus.mFourier mode z‖ = 1 := by
      unfold UnitAddTorus.mFourier
      change ‖∏ i, fourier (mode i) (z i)‖ = 1
      rw [norm_prod]
      simp only [fourier_apply, Circle.norm_coe,
        Finset.prod_const_one]
    rw [norm_smul, hmodeNorm, mul_one]

theorem integrable_unitTorus_continuous
    {r : ℕ} (f : C(UnitAddTorus (Fin r), ℂ)) :
    Integrable f := by
  apply Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
  filter_upwards with z
  exact f.norm_coe_le_norm z

theorem norm_integral_unitTorus_sub_le
    {r : ℕ} (f g : C(UnitAddTorus (Fin r), ℂ)) :
    ‖(∫ z, f z) - ∫ z, g z‖ ≤ ‖f - g‖ := by
  rw [← integral_sub
    (integrable_unitTorus_continuous f)
    (integrable_unitTorus_continuous g)]
  have h := norm_integral_le_of_norm_le_const
    (μ := (volume : Measure (UnitAddTorus (Fin r))))
    (f := fun z ↦ (f - g) z) (C := ‖f - g‖)
    (Eventually.of_forall fun z ↦ (f - g).norm_coe_le_norm z)
  simpa only [ContinuousMap.sub_apply, probReal_univ,
    mul_one] using h

def unitTorusHaarProbabilityMeasure
    {r : ℕ} : ProbabilityMeasure (UnitAddTorus (Fin r)) :=
  ⟨volume, inferInstance⟩

def scaledUnitTorusHaarFiniteMeasure
    {r : ℕ} (mass : ℝ) : FiniteMeasure (UnitAddTorus (Fin r)) :=
  mass.toNNReal • (unitTorusHaarProbabilityMeasure (r := r)).toFiniteMeasure

@[simp] theorem scaledUnitTorusHaarFiniteMeasure_mass
    {r : ℕ} (mass : ℝ) :
    (scaledUnitTorusHaarFiniteMeasure (r := r) mass).mass =
      mass.toNNReal := by
  unfold scaledUnitTorusHaarFiniteMeasure FiniteMeasure.mass
  rw [FiniteMeasure.smul_apply, smul_eq_mul]
  change mass.toNNReal *
    (unitTorusHaarProbabilityMeasure
      (r := r)).toFiniteMeasure.mass = mass.toNNReal
  rw [ProbabilityMeasure.mass_toFiniteMeasure, mul_one]

theorem integral_scaledUnitTorusHaarFiniteMeasure
    {r : ℕ} (mass : ℝ) (hmass : 0 ≤ mass)
    (f : C(UnitAddTorus (Fin r), ℂ)) :
    (∫ z, f z ∂(scaledUnitTorusHaarFiniteMeasure (r := r) mass :
        Measure (UnitAddTorus (Fin r)))) =
      (mass : ℂ) * ∫ z, f z := by
  unfold scaledUnitTorusHaarFiniteMeasure
  rw [FiniteMeasure.toMeasure_smul,
    MeasureTheory.integral_smul_nnreal_measure]
  simp only [NNReal.smul_def, Real.coe_toNNReal _ hmass,
    Complex.real_smul]
  rfl

end

end Erdos1002

end

-- Erdos1002.UnitTorusFourierMeasureConvergence
section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Erdos1002

noncomputable section

local instance unitAddCircleMeasureSpaceFourierMeasure :
    MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance unitAddCircleProbabilityFourierMeasure :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem integral_unitAddTorus_mFourier_zero_finiteMeasure
    {r : ℕ} (nu : FiniteMeasure (UnitAddTorus (Fin r))) :
    (∫ z, UnitAddTorus.mFourier (fun _ : Fin r ↦ 0) z
      ∂(nu : Measure (UnitAddTorus (Fin r)))) =
      (((nu.mass : NNReal) : ℝ) : ℂ) := by
  have hcharacter :
      UnitAddTorus.mFourier (fun _ : Fin r ↦ 0) = 1 := by
    ext z
    simp [UnitAddTorus.mFourier]
  rw [hcharacter]
  simp only [ContinuousMap.one_apply, MeasureTheory.integral_const,
    Complex.real_smul, mul_one]
  congr 1

theorem integral_unitTorusTrigPolynomial_finiteMeasure
    {r : ℕ} (nu : FiniteMeasure (UnitAddTorus (Fin r)))
    (p : (Fin r → ℤ) →₀ ℂ) :
    (∫ z, unitTorusTrigPolynomial p z
      ∂(nu : Measure (UnitAddTorus (Fin r)))) =
      p.sum fun mode coefficient ↦ coefficient *
        ∫ z, UnitAddTorus.mFourier mode z ∂(nu : Measure _) := by
  classical
  unfold unitTorusTrigPolynomial Finsupp.sum
  rw [show (fun z : UnitAddTorus (Fin r) ↦
      ((∑ mode ∈ p.support,
        p mode • UnitAddTorus.mFourier mode) :
          C(UnitAddTorus (Fin r), ℂ)) z) =
      (fun z ↦ ∑ mode ∈ p.support,
        (p mode • UnitAddTorus.mFourier mode) z) by
    funext z
    change (ContinuousMap.evalAlgHom ℂ ℂ z)
      (∑ mode ∈ p.support,
        p mode • UnitAddTorus.mFourier mode) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro mode _hmode
    rw [map_smul]
    simp only [smul_eq_mul, ContinuousMap.smul_apply]
    rfl]
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro mode _hmode
    change
      (∫ a, p mode * UnitAddTorus.mFourier mode a
        ∂(nu : Measure (UnitAddTorus (Fin r)))) = _
    rw [integral_const_mul]
  · intro mode _hmode
    exact Integrable.of_bound
      ((UnitAddTorus.mFourier mode).continuous.measurable.const_smul
        (p mode)).aestronglyMeasurable ‖p mode‖
      (Eventually.of_forall fun z ↦ by
        change ‖p mode • UnitAddTorus.mFourier mode z‖ ≤ ‖p mode‖
        have hmodeNorm : ‖UnitAddTorus.mFourier mode z‖ = 1 := by
          unfold UnitAddTorus.mFourier
          change ‖∏ i, fourier (mode i) (z i)‖ = 1
          rw [norm_prod]
          simp only [fourier_apply, Circle.norm_coe,
            Finset.prod_const_one]
        rw [norm_smul, hmodeNorm, mul_one])

theorem norm_integral_finiteMeasure_sub_le
    {r : ℕ} (nu : FiniteMeasure (UnitAddTorus (Fin r)))
    (f g : C(UnitAddTorus (Fin r), ℂ)) :
    ‖(∫ z, f z ∂(nu : Measure _)) -
        ∫ z, g z ∂(nu : Measure _)‖ ≤
      ‖f - g‖ * (nu.mass : ℝ) := by
  rw [← integral_sub
    (Integrable.of_bound f.continuous.measurable.aestronglyMeasurable
      ‖f‖ (Eventually.of_forall fun z ↦ f.norm_coe_le_norm z))
    (Integrable.of_bound g.continuous.measurable.aestronglyMeasurable
      ‖g‖ (Eventually.of_forall fun z ↦ g.norm_coe_le_norm z))]
  have h := norm_integral_le_of_norm_le_const
    (μ := (nu : Measure (UnitAddTorus (Fin r))))
    (f := fun z ↦ (f - g) z) (C := ‖f - g‖)
    (Eventually.of_forall fun z ↦ (f - g).norm_coe_le_norm z)
  calc
    ‖∫ (z : UnitAddTorus (Fin r)), (f - g) z ∂(nu : Measure _)‖ ≤
        ‖f - g‖ *
          (nu : Measure (UnitAddTorus (Fin r))).real univ := h
    _ = ‖f - g‖ * (nu.mass : ℝ) := by
      congr 1

theorem tendsto_integral_unitTorusTrigPolynomial_of_fourier
    {r : ℕ} (nu : ℕ → FiniteMeasure (UnitAddTorus (Fin r)))
    (massLimit : ℝ)
    (hmass : Tendsto (fun n ↦ ((nu n).mass : ℝ))
      atTop (nhds massLimit))
    (hnonzero : ∀ mode : Fin r → ℤ, mode ≠ 0 →
      Tendsto
        (fun n ↦ ∫ z, UnitAddTorus.mFourier mode z
          ∂(nu n : Measure (UnitAddTorus (Fin r))))
        atTop (nhds 0))
    (p : (Fin r → ℤ) →₀ ℂ) :
    Tendsto
      (fun n ↦ ∫ z, unitTorusTrigPolynomial p z
        ∂(nu n : Measure (UnitAddTorus (Fin r))))
      atTop (nhds (p 0 * (massLimit : ℂ))) := by
  let modeLimit : (Fin r → ℤ) → ℂ := fun mode ↦
    if mode = 0 then (massLimit : ℂ) else 0
  have hmassComplex : Tendsto
      (fun n ↦ (((nu n).mass : ℝ) : ℂ))
      atTop (nhds (massLimit : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hmass
  have hmode : ∀ mode ∈ p.support,
      Tendsto
        (fun n ↦ ∫ z, UnitAddTorus.mFourier mode z
          ∂(nu n : Measure (UnitAddTorus (Fin r))))
        atTop (nhds (modeLimit mode)) := by
    intro mode _hmodeSupport
    by_cases hzero : mode = 0
    · subst mode
      rw [show modeLimit 0 = (massLimit : ℂ) by simp [modeLimit]]
      apply hmassComplex.congr'
      filter_upwards with n
      exact
        (integral_unitAddTorus_mFourier_zero_finiteMeasure
          (nu n)).symm
    · simpa only [modeLimit, if_neg hzero] using
        hnonzero mode hzero
  have hsum := tendsto_finsetSum p.support fun mode hmodeSupport ↦
    (hmode mode hmodeSupport).const_mul (p mode)
  have hintegral : Tendsto
      (fun n ↦ ∫ z, unitTorusTrigPolynomial p z
        ∂(nu n : Measure (UnitAddTorus (Fin r))))
      atTop
      (nhds (p.sum fun mode coefficient ↦
        coefficient * modeLimit mode)) := by
    apply hsum.congr'
    filter_upwards with n
    exact
      (integral_unitTorusTrigPolynomial_finiteMeasure
        (nu n) p).symm
  have hlimit : p.sum (fun mode coefficient ↦
      coefficient * modeLimit mode) =
      p 0 * (massLimit : ℂ) := by
    classical
    unfold Finsupp.sum
    by_cases hp : 0 ∈ p.support
    · rw [Finset.sum_eq_single 0]
      · simp [modeLimit]
      · intro mode _hmode hmodeNe
        simp [modeLimit, hmodeNe]
      · intro hnot
        exact (hnot hp).elim
    · have hp0 : p 0 = 0 := by
        simpa only [Finsupp.mem_support_iff, not_ne_iff] using hp
      calc
        ∑ mode ∈ p.support,
            p mode * modeLimit mode = 0 := by
          apply Finset.sum_eq_zero
          intro mode hmodeSupport
          have hmodeNe : mode ≠ 0 := by
            intro hmodeZero
            subst mode
            exact hp hmodeSupport
          simp [modeLimit, hmodeNe]
        _ = p 0 * (massLimit : ℂ) := by simp [hp0]
  rw [hlimit] at hintegral
  exact hintegral

theorem tendsto_integral_unitTorusContinuous_of_fourier
    {r : ℕ} (nu : ℕ → FiniteMeasure (UnitAddTorus (Fin r)))
    (massLimit : ℝ)
    (hmass : Tendsto (fun n ↦ ((nu n).mass : ℝ))
      atTop (nhds massLimit))
    (hnonzero : ∀ mode : Fin r → ℤ, mode ≠ 0 →
      Tendsto
        (fun n ↦ ∫ z, UnitAddTorus.mFourier mode z
          ∂(nu n : Measure (UnitAddTorus (Fin r))))
        atTop (nhds 0))
    (f : C(UnitAddTorus (Fin r), ℂ)) :
    Tendsto
      (fun n ↦ ∫ z, f z
        ∂(nu n : Measure (UnitAddTorus (Fin r))))
      atTop
      (nhds ((massLimit : ℂ) *
        ∫ z : UnitAddTorus (Fin r), f z)) := by
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  let K : ℝ := |massLimit| + 2
  have hK : 0 < K := by
    dsimp only [K]
    positivity
  have hfourK : 0 < 4 * K := mul_pos (by norm_num) hK
  obtain ⟨p, hp⟩ :=
    exists_unitTorusTrigPolynomial_norm_sub_lt f
      (div_pos hepsilon hfourK)
  let g : C(UnitAddTorus (Fin r), ℂ) :=
    unitTorusTrigPolynomial p
  have hfg : ‖f - g‖ < epsilon / (4 * K) := by
    simpa only [g] using hp
  have hKfg : K * ‖f - g‖ < epsilon / 4 := by
    calc
      K * ‖f - g‖ < K * (epsilon / (4 * K)) :=
        mul_lt_mul_of_pos_left hfg hK
      _ = epsilon / 4 := by
        field_simp [ne_of_gt hK]
  have htrigRaw :=
    tendsto_integral_unitTorusTrigPolynomial_of_fourier
      nu massLimit hmass hnonzero p
  have htrig : Tendsto
      (fun n ↦ ∫ z, g z
        ∂(nu n : Measure (UnitAddTorus (Fin r))))
      atTop
      (nhds ((massLimit : ℂ) *
        ∫ z : UnitAddTorus (Fin r), g z)) := by
    simpa only [g, integral_unitTorusTrigPolynomial,
      mul_comm] using htrigRaw
  obtain ⟨nMass, hnMass⟩ :=
    (Metric.tendsto_atTop.mp hmass) 1 zero_lt_one
  obtain ⟨nTrig, hnTrig⟩ :=
    (Metric.tendsto_atTop.mp htrig) (epsilon / 2) (half_pos hepsilon)
  refine ⟨max nMass nTrig, fun n hn ↦ ?_⟩
  have hnMass' : nMass ≤ n := (le_max_left _ _).trans hn
  have hnTrig' : nTrig ≤ n := (le_max_right _ _).trans hn
  let mass : ℝ := ((nu n).mass : ℝ)
  have hmassDist : |mass - massLimit| < 1 := by
    simpa only [mass, Real.dist_eq] using hnMass n hnMass'
  have hmassAbs : |mass| < |massLimit| + 1 := by
    calc
      |mass| = |(mass - massLimit) + massLimit| := by ring_nf
      _ ≤ |mass - massLimit| + |massLimit| := abs_add_le _ _
      _ < 1 + |massLimit| := by
        simpa only [add_comm] using add_lt_add_right hmassDist |massLimit|
      _ = |massLimit| + 1 := by ring
  have hmassK : mass < K := by
    calc
      mass ≤ |mass| := le_abs_self mass
      _ < |massLimit| + 1 := hmassAbs
      _ < K := by
        dsimp only [K]
        linarith
  have hfirst :
      dist
        (∫ z, f z ∂(nu n : Measure (UnitAddTorus (Fin r))))
        (∫ z, g z ∂(nu n : Measure (UnitAddTorus (Fin r)))) <
        epsilon / 4 := by
    rw [dist_eq_norm]
    calc
      ‖(∫ z, f z ∂(nu n : Measure (UnitAddTorus (Fin r)))) -
          ∫ z, g z ∂(nu n : Measure (UnitAddTorus (Fin r)))‖ ≤
          ‖f - g‖ * mass := by
        simpa only [mass] using
          norm_integral_finiteMeasure_sub_le (nu n) f g
      _ ≤ ‖f - g‖ * K :=
        mul_le_mul_of_nonneg_left (le_of_lt hmassK) (norm_nonneg _)
      _ = K * ‖f - g‖ := mul_comm _ _
      _ < epsilon / 4 := hKfg
  have hcenter :
      dist
        (∫ z, g z ∂(nu n : Measure (UnitAddTorus (Fin r))))
        ((massLimit : ℂ) *
          ∫ z : UnitAddTorus (Fin r), g z) < epsilon / 2 :=
    hnTrig n hnTrig'
  have hmean :
      ‖(∫ z : UnitAddTorus (Fin r), g z) - ∫ z, f z‖ ≤
        ‖f - g‖ := by
    calc
      ‖(∫ z : UnitAddTorus (Fin r), g z) - ∫ z, f z‖ =
          ‖(∫ z : UnitAddTorus (Fin r), f z) - ∫ z, g z‖ :=
        norm_sub_rev _ _
      _ ≤ ‖f - g‖ := norm_integral_unitTorus_sub_le f g
  have habsMassK : |massLimit| ≤ K := by
    dsimp only [K]
    linarith
  have hthird :
      dist
        ((massLimit : ℂ) *
          ∫ z : UnitAddTorus (Fin r), g z)
        ((massLimit : ℂ) *
          ∫ z : UnitAddTorus (Fin r), f z) < epsilon / 4 := by
    rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real]
    calc
      |massLimit| *
          ‖(∫ z : UnitAddTorus (Fin r), g z) - ∫ z, f z‖ ≤
          |massLimit| * ‖f - g‖ :=
        mul_le_mul_of_nonneg_left hmean (abs_nonneg massLimit)
      _ ≤ K * ‖f - g‖ :=
        mul_le_mul_of_nonneg_right habsMassK (norm_nonneg _)
      _ < epsilon / 4 := hKfg
  calc
    dist
        (∫ z, f z ∂(nu n : Measure (UnitAddTorus (Fin r))))
        ((massLimit : ℂ) *
          ∫ z : UnitAddTorus (Fin r), f z) ≤
        dist
          (∫ z, f z ∂(nu n : Measure (UnitAddTorus (Fin r))))
          (∫ z, g z ∂(nu n : Measure (UnitAddTorus (Fin r)))) +
        dist
          (∫ z, g z ∂(nu n : Measure (UnitAddTorus (Fin r))))
          ((massLimit : ℂ) *
            ∫ z : UnitAddTorus (Fin r), f z) :=
      dist_triangle _ _ _
    _ ≤
        dist
          (∫ z, f z ∂(nu n : Measure (UnitAddTorus (Fin r))))
          (∫ z, g z ∂(nu n : Measure (UnitAddTorus (Fin r)))) +
        (dist
          (∫ z, g z ∂(nu n : Measure (UnitAddTorus (Fin r))))
          ((massLimit : ℂ) *
            ∫ z : UnitAddTorus (Fin r), g z) +
        dist
          ((massLimit : ℂ) *
            ∫ z : UnitAddTorus (Fin r), g z)
          ((massLimit : ℂ) *
            ∫ z : UnitAddTorus (Fin r), f z)) := by
      apply add_le_add_right
      exact dist_triangle _ _ _
    _ < epsilon / 4 + (epsilon / 2 + epsilon / 4) := add_lt_add hfirst (add_lt_add hcenter hthird)
    _ = epsilon := by ring

theorem tendsto_finiteMeasure_of_unitTorusFourier
    {r : ℕ} (nu : ℕ → FiniteMeasure (UnitAddTorus (Fin r)))
    (massLimit : ℝ)
    (hmass : Tendsto (fun n ↦ ((nu n).mass : ℝ))
      atTop (nhds massLimit))
    (hnonzero : ∀ mode : Fin r → ℤ, mode ≠ 0 →
      Tendsto
        (fun n ↦ ∫ z, UnitAddTorus.mFourier mode z
          ∂(nu n : Measure (UnitAddTorus (Fin r))))
        atTop (nhds 0)) :
    Tendsto nu atTop
      (nhds (scaledUnitTorusHaarFiniteMeasure
        (r := r) massLimit)) := by
  have hmassNonneg : 0 ≤ massLimit := by
    apply ge_of_tendsto hmass
    filter_upwards with n
    exact NNReal.zero_le_coe
  rw [FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  have hcontinuous :=
    tendsto_integral_unitTorusContinuous_of_fourier
      nu massLimit hmass hnonzero f.toContinuousMap
  convert hcontinuous using 1
  congr 1
  change
    (∫ z, f.toContinuousMap z
      ∂(scaledUnitTorusHaarFiniteMeasure (r := r) massLimit :
        Measure (UnitAddTorus (Fin r)))) = _
  rw [integral_scaledUnitTorusHaarFiniteMeasure
    massLimit hmassNonneg]

def aggregateMovingSignedMarkedFourierTupleSum
    {r : ℕ} {β : Type*} [Fintype β]
    (mu : Measure ℝ) [IsFiniteMeasure mu]
    (N : ℕ) (scale : ℝ)
    (signedLower signedUpper : β → Fin r → ℝ)
    (mode : Fin r → ℤ)
    (tuples : β → Finset (Fin r → ℕ)) : ℂ :=
  ∑ b, movingSignedMarkedFourierTupleSum
    mu N scale (signedLower b) (signedUpper b) mode (tuples b)

def aggregateMovingSignedApproximationTupleMassSum
    {r : ℕ} {β : Type*} [Fintype β]
    (mu : Measure ℝ) [IsFiniteMeasure mu]
    (scale : ℝ)
    (signedLower signedUpper : β → Fin r → ℝ)
    (tuples : β → Finset (Fin r → ℕ)) : ℝ :=
  ∑ b, movingSignedApproximationTupleMassSum
    mu scale (signedLower b) (signedUpper b) (tuples b)

@[simp] theorem aggregateMovingSignedMarkedFourierTupleSum_zero
    {r : ℕ} {β : Type*} [Fintype β]
    (mu : Measure ℝ) [IsFiniteMeasure mu]
    (N : ℕ) (scale : ℝ)
    (signedLower signedUpper : β → Fin r → ℝ)
    (tuples : β → Finset (Fin r → ℕ)) :
    aggregateMovingSignedMarkedFourierTupleSum
        mu N scale signedLower signedUpper
          (fun _i : Fin r ↦ 0) tuples =
      (aggregateMovingSignedApproximationTupleMassSum
        mu scale signedLower signedUpper tuples : ℂ) := by
  unfold aggregateMovingSignedMarkedFourierTupleSum
    aggregateMovingSignedApproximationTupleMassSum
  simp only [movingSignedMarkedFourierTupleSum_zero,
    Complex.ofReal_sum]

end

end Erdos1002

end

-- Erdos1002.EuclideanLocalCorrelation
section

open MeasureTheory Set Filter UnitAddTorus
open scoped Topology ENNReal

namespace Erdos1002
noncomputable section

def euclideanLocalSaw (N j : ℕ) (x : ℝ) : ℝ :=
  sawtooth (euclideanHeight N x j) * sawtooth (euclideanHeight N x (j+1))

private def point (N j : ℕ) (x : ℝ) : EuclideanTorus :=
  ![(euclideanHeight N x j : UnitAddCircle), (euclideanHeight N x (j+1) : UnitAddCircle)]

private theorem point_meas (N j : ℕ) : Measurable (point N j) := by
  have hm (i : ℕ) : Measurable (gaussOrbitProduct i) :=
    Finset.measurable_fun_prod _ fun k _ ↦ measurable_gaussOrbit k
  apply Measurable.of_eval
  intro i
  fin_cases i <;> exact AddCircle.measurable_mk'.comp (measurable_const.mul (hm _))

private def circleSaw (q : UnitAddCircle) := sawtooth ((AddCircle.equivIoc 1 0 q).1)

private theorem circleSaw_coe (x : ℝ) : circleSaw (x : UnitAddCircle) = sawtooth x := by
  have heq : circleSaw = sawtooth_periodic.lift := by
    ext q
    obtain ⟨y, hy, rfl⟩ := by simpa only [Set.mem_image] using
      (AddCircle.coe_image_Ioc_eq (1 : ℝ) 0 ▸ (mem_univ q))
    norm_num at hy
    change sawtooth ((AddCircle.equivIoc 1 0 (y : UnitAddCircle)).1) = _
    rw [Function.Periodic.lift_coe]
    congr 1
    exact congrArg Subtype.val (Equiv.apply_symm_apply (AddCircle.equivIoc 1 0) ⟨y, by simpa using hy⟩)
  rw [heq, Function.Periodic.lift_coe]

private theorem saw_point (N j : ℕ) (x : ℝ) :
    euclideanTorusSawtooth (point N j x) = euclideanLocalSaw N j x :=
  congrArg₂ (· * ·) (circleSaw_coe _) (circleSaw_coe _)

private theorem comp_agree {a b : ℕ → ℕ} (n : ℕ) (hab : ∀ i < n, a i = b i) :
    euclideanTorusComposition a n = euclideanTorusComposition b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [euclideanTorusComposition, euclideanTorusComposition,
      ih (fun i hi ↦ hab i (by omega)), hab n (by omega)]

private theorem word_cons (a : ℕ) (w : List ℕ) :
    euclideanTorusWord (a::w) = euclideanTorusWord w ∘ euclideanTorusStep a := by
  simp only [euclideanTorusWord, List.length_cons, List.reverse_cons, euclideanTorusComposition]
  rw [comp_agree (b := fun i ↦ w.reverse[i]?.getD 0) w.length (by
    intro i hi
    rw [List.getElem?_append_left (by simpa using hi)])]
  simp

private theorem point_word (N j : ℕ) (x : ℝ) {w : List ℕ} (hw : IsPositiveCFWord w)
    (hx : gaussOrbit j x ∈ gaussHalfOpenPrefixCylinder w) :
    point N (j+w.length) x = euclideanTorusWord w (point N j x) := by
  induction w generalizing j with
  | nil => rfl
  | cons a w ih =>
    have ha := hw a (by simp)
    have hy := firstDigitCylinder_subset_unit a ha hx.1
    have hd := (gaussFirstDigit_eq_iff_mem_firstDigitCylinder hy a ha).2 hx.1
    have tail := ih (j+1) (fun b hb ↦ hw b (by simp [hb])) (by simpa [gaussOrbit_succ] using hx.2)
    rw [List.length_cons, show j+(w.length+1) = (j+1)+w.length by omega, tail, word_cons]
    congr 1
    ext i
    fin_cases i
    · rfl
    · have hd' : (a : ℝ) = (gaussOrbit j x)⁻¹ - gaussMap (gaussOrbit j x) := by
        rw [gaussMap, Int.self_sub_fract]
        exact_mod_cast hd.symm
      have hrec : euclideanHeight N x (j+1+1) = euclideanHeight N x j - (a : ℝ) * euclideanHeight N x (j+1) := by
        simp only [euclideanHeight, gaussOrbitProduct_succ, gaussOrbit_succ, hd']
        field_simp [hy.1.ne']; ring
      change ((euclideanHeight N x (j+1+1) : ℝ) : UnitAddCircle) = _
      rw [hrec, AddCircle.coe_sub]
      change _ - ((↑((a : ℝ) * euclideanHeight N x (j+1))) : UnitAddCircle) = _ - _
      congr 1
      change ((↑((a : ℝ) * euclideanHeight N x (j+1))) : UnitAddCircle) = (a : ℤ) • (euclideanHeight N x (j+1) : UnitAddCircle)
      simpa only [zsmul_eq_mul, Int.cast_natCast] using AddCircle.coe_zsmul (p := (1 : ℝ)) (n := (a : ℤ)) (x := euclideanHeight N x (j+1))

private theorem character_point (N j : ℕ) (k : Fin 2 → ℤ) (x : ℝ) :
    mFourier k (point N j x) = euclideanLocalPhase N j (k 0) (k 1) x := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, point, Matrix.cons_val_zero,
    Matrix.cons_val_one, fourier_coe_apply, ← Complex.exp_add, euclideanLocalPhase, oscillatoryPhase, euclideanHeight]
  congr 1; push_cast; ring

private abbrev event (j : ℕ) (w : List ℕ) := gaussOrbit j ⁻¹' gaussHalfOpenPrefixCylinder w
private theorem event_meas (j : ℕ) (w : List ℕ) : MeasurableSet (event j w) :=
  (measurableSet_gaussHalfOpenPrefixCylinder w).preimage (measurable_gaussOrbit j)

private def wordTest (w : List ℕ) (z : EuclideanTorus) :=
  euclideanTorusSawtooth z * euclideanTorusSawtooth (euclideanTorusWord w z)

private theorem word_cont (w : List ℕ) : Continuous (euclideanTorusWord w) := by
  have h (a : ℕ) : Continuous (euclideanTorusStep a) := by
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_apply _
    · exact (continuous_apply _).sub ((continuous_zsmul _).comp (continuous_apply _))
  induction w with
  | nil => exact continuous_id
  | cons a w ih => rw [word_cons]; exact ih.comp (h a)

private theorem test_meas (w : List ℕ) : Measurable (wordTest w) := by
  have hs (i : Fin 2) : Measurable (fun z : EuclideanTorus ↦ circleSaw (z i)) :=
    sawtooth_measurable.comp (measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc 1 0).measurable.comp (measurable_pi_apply i)))
  have hB : Measurable euclideanTorusSawtooth := (hs 0).mul (hs 1)
  exact hB.mul (hB.comp (word_cont w).measurable)

private theorem test_bound (w : List ℕ) (z : EuclideanTorus) : |wordTest w z| ≤ 1 := by
  have h (q : EuclideanTorus) : |euclideanTorusSawtooth q| ≤ 1 := by
    unfold euclideanTorusSawtooth; rw [abs_mul]
    exact (mul_le_mul (abs_sawtooth_le_half _) (abs_sawtooth_le_half _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  simpa only [wordTest, abs_mul, one_mul] using mul_le_mul (h z) (h _) (abs_nonneg _) zero_le_one

private theorem test_ae_cont (w : List ℕ) : ∀ᵐ z ∂euclideanTorusHaar, ContinuousAt (wordTest w) z := by
  have hc (i : Fin 2) : ∀ᵐ z ∂euclideanTorusHaar, ContinuousAt (fun q : EuclideanTorus ↦ circleSaw (q i)) z := by
    have he := measurePreserving_eval (fun _ : Fin 2 ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) i
    filter_upwards [he.quasiMeasurePreserving.ae (AddCircle.haarAddCircle.ae_ne (0 : UnitAddCircle))] with z hz
    change z i ≠ 0 at hz
    let y := (AddCircle.equivIoc 1 0 (z i)).1
    have hy := (AddCircle.equivIoc 1 0 (z i)).2
    have hq : (y : UnitAddCircle) = z i := (AddCircle.equivIoc 1 0).symm_apply_apply _
    have hlt : y < 1 := by
      have : y ≠ 1 := by intro h; apply hz; rw [← hq, h]; exact AddCircle.coe_period _
      exact lt_of_le_of_ne (by simpa [y] using hy.2) this
    have hfl : ⌊y⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hy.1.le, hlt⟩
    have hfract := continuousAt_fract (x := y) (by rw [hfl, Int.cast_zero]; exact hy.1.ne')
    have hs : ContinuousAt circleSaw (z i) := (continuousAt_const.sub hfract).comp (continuous_subtype_val.continuousAt.comp
      (AddCircle.continuousAt_equivIoc 1 0 (by simpa using hz)))
    exact hs.comp (f := fun t : EuclideanTorus ↦ t i) (continuous_apply i).continuousAt
  have hB : ∀ᵐ z ∂euclideanTorusHaar, ContinuousAt euclideanTorusSawtooth z := by
    filter_upwards [hc 0, hc 1] with z h0 h1 using h0.mul h1
  filter_upwards [hB, (euclideanTorusWord_preserving w).quasiMeasurePreserving.ae hB] with z h1 h2 using
    h1.mul (h2.comp (word_cont w).continuousAt)

private def filled (N j : ℕ) (w : List ℕ) : ProbabilityMeasure EuclideanTorus :=
  ⟨(uniform01Measure.restrict (event j w)).map (point N j) + uniform01Measure (event j w)ᶜ • euclideanTorusHaar,
    ⟨by rw [add_apply, Measure.map_apply (point_meas N j) MeasurableSet.univ,
           preimage_univ, Measure.restrict_apply_univ, smul_apply, measure_univ,
           smul_eq_mul, mul_one, measure_add_measure_compl (event_meas j w), measure_univ]⟩⟩

private theorem filled_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N j : ℕ) (w : List ℕ) [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (f : EuclideanTorus → V) (hf : Measurable f)
    (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ z, f z ∂(filled N j w : Measure EuclideanTorus)) =
      (∫ x in event j w, f (point N j x) ∂uniform01Measure) +
      (uniform01Measure.real (event j w)ᶜ) • (∫ z, f z ∂euclideanTorusHaar) := by
  have hi (μ : Measure EuclideanTorus) [IsFiniteMeasure μ] : Integrable f μ :=
    (integrable_const C).mono' hf.aestronglyMeasurable (.of_forall hb)
  change (∫ z, f z ∂(_ + _)) = _
  rw [integral_add_measure (hi _) ((hi euclideanTorusHaar).smul_measure (measure_ne_top _ _)), integral_map (point_meas N j).aemeasurable hf.aestronglyMeasurable,
    integral_smul_measure]; rfl

private abbrev haarProb : ProbabilityMeasure EuclideanTorus := unitTorusHaarProbabilityMeasure

private theorem filled_tendsto {u j : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hj : ∀ n, j n ∈ euclideanBulkIndices (u n)) {w : List ℕ} (hw : IsPositiveCFWord w) :
    Tendsto (fun n ↦ filled (u n) (j n) w) atTop (𝓝 haarProb) := by
  apply (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).2
  have h := tendsto_finiteMeasure_of_unitTorusFourier
    (fun n ↦ (filled (u n) (j n) w).toFiniteMeasure) 1 (by simp)
  simp only [scaledUnitTorusHaarFiniteMeasure, Real.toNNReal_one, one_smul] at h
  apply h
  intro k hk
  have hne : k 0 ≠ 0 ∨ k 1 ≠ 0 := by contrapose! hk; ext i; fin_cases i <;> simp [hk.1, hk.2]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu.eventually (eventually_euclideanLocalPhaseMoment_small hne hε)] with n hn
  change dist (∫ z, mFourier k z ∂(filled (u n) (j n) w : Measure EuclideanTorus)) 0 < ε
  rw [filled_integral (u n) (j n) w _ (mFourier k).continuous.measurable 1 (fun z ↦ (by simp [mFourier])),
    show (∫ z, mFourier k z ∂euclideanTorusHaar) = 0 from (integral_unitAddTorus_mFourier k).trans (ite_eq_right hk),
    smul_zero, add_zero, dist_zero_right]
  simp only [character_point]
  exact hn (j n) (hj n) w hw

private theorem test_integral_tendsto (w : List ℕ) {ν : ℕ → ProbabilityMeasure EuclideanTorus}
    (h : Tendsto ν atTop (𝓝 haarProb)) :
    Tendsto (fun n ↦ ∫ z, wordTest w z ∂(ν n : Measure EuclideanTorus)) atTop
      (𝓝 (∫ z, wordTest w z ∂euclideanTorusHaar)) := by
  let f : EuclideanTorus → Icc (-1 : ℝ) 1 := fun z ↦ ⟨wordTest w z, abs_le.mp (test_bound w z)⟩
  have hf : Measurable f := (test_meas w).subtype_mk
  have hmap : Tendsto (fun n ↦ (ν n).map f) atTop (𝓝 (haarProb.map f)) := by
    apply MeasureTheory.tendsto_of_forall_isClosed_limsup_le'
    intro F hF
    have heq : closure (f ⁻¹' F) =ᵐ[euclideanTorusHaar] f ⁻¹' F := by
      filter_upwards [test_ae_cont w] with z hz
      refine ⟨fun hcl ↦ ?_, fun hmem ↦ subset_closure hmem⟩
      have hfc : ContinuousAt f z := hz.codRestrict _
      exact hF.closure_subset (closure_mono (image_preimage_subset f F) (mem_closure_image hfc hcl))
    simp only [ProbabilityMeasure.map_apply' _ hf.aemeasurable hF.measurableSet]
    calc
      _ ≤ limsup (fun n ↦ (ν n : Measure EuclideanTorus) (closure (f ⁻¹' F))) atTop :=
        limsup_le_limsup (.of_forall fun n ↦ measure_mono subset_closure)
      _ ≤ _ := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h isClosed_closure).trans_eq (measure_congr heq)
  let g : BoundedContinuousFunction (Icc (-1 : ℝ) 1) ℝ := BoundedContinuousFunction.mkOfCompact ⟨Subtype.val, continuous_subtype_val⟩
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap g
  simp only [ProbabilityMeasure.toMeasure_map, integral_map hf.aemeasurable g.continuous.aestronglyMeasurable] at ht
  exact ht

theorem eventually_euclideanLocalSaw_word {w : List ℕ} (hw : IsPositiveCFWord w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ j ∈ euclideanBulkIndices N,
    |(∫ x in gaussOrbit j ⁻¹' gaussHalfOpenPrefixCylinder w,
        euclideanLocalSaw N j x * euclideanLocalSaw N (j+w.length) x ∂uniform01Measure) -
      uniform01Measure.real (gaussOrbit j ⁻¹' gaussHalfOpenPrefixCylinder w) *
        (∫ z, euclideanTorusSawtooth z * euclideanTorusSawtooth (euclideanTorusWord w z) ∂euclideanTorusHaar)| < ε := by
  classical
  by_contra hbad
  obtain ⟨u, hu, hb⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp hbad)
  push Not at hb
  choose j hj hbig using hb
  have ht := test_integral_tendsto w (filled_tendsto hu.tendsto_atTop hj hw)
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp ht ε hε)).exists
  apply (not_lt_of_ge (hbig n))
  let N := u n
  let i := j n
  have hphys : (∫ x in event i w, wordTest w (point N i x) ∂uniform01Measure) =
      ∫ x in event i w, euclideanLocalSaw N i x * euclideanLocalSaw N (i+w.length) x ∂uniform01Measure := by
    apply setIntegral_congr_fun (event_meas i w)
    intro x hx
    change euclideanTorusSawtooth (point N i x) * euclideanTorusSawtooth (euclideanTorusWord w (point N i x)) = _
    rw [← point_word N i x hw hx, saw_point, saw_point]
  rw [Real.dist_eq, filled_integral _ _ w _ (test_meas w) 1 (fun z ↦ by simpa only [Real.norm_eq_abs] using test_bound w z),
    smul_eq_mul, measureReal_compl (event_meas (j n) w), probReal_univ, hphys] at hn
  change |_ - _ * (∫ z, wordTest w z ∂euclideanTorusHaar)| < ε
  convert hn using 2; ring

end
end Erdos1002

end

-- Erdos1002.EuclideanLocalCorrelationSumPartition
section

open MeasureTheory Filter Set
open scoped Topology

namespace Erdos1002.EuclideanWordPartition
noncomputable section

abbrev cell {d : ℕ} (j : ℕ) (w : PositiveDigitWord d) :=
  gaussOrbit j ⁻¹' positivePrefixCylinder d w

abbrev mass {d : ℕ} (j : ℕ) (w : PositiveDigitWord d) := uniform01Measure.real (cell j w)

private theorem measurable_cell {d : ℕ} (j : ℕ) (w : PositiveDigitWord d) :
    MeasurableSet (cell j w) := (measurableSet_positivePrefixCylinder d w).preimage (measurable_gaussOrbit j)

private theorem partition_hasSum (d j : ℕ) {f : ℝ → ℝ} (hf : Integrable f uniform01Measure) :
    HasSum (fun w : PositiveDigitWord d ↦ ∫ x in cell j w, f x ∂uniform01Measure)
      (∫ x, f x ∂uniform01Measure) := by
  have hd : Pairwise (fun v w : PositiveDigitWord d ↦ Disjoint (cell j v) (cell j w)) :=
    fun _ _ h ↦ (pairwise_disjoint_positivePrefixCylinder d h).preimage _
  have h := hasSum_integral_iUnion (μ := uniform01Measure) (measurable_cell j) hd hf.integrableOn
  convert h using 1
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  have hi : ∀ᵐ x ∂uniform01Measure, Irrational x := by
    change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), x ∉ range ((↑) : ℚ → ℝ)
    exact (countable_range ((↑) : ℚ → ℝ)).ae_notMem _
  filter_upwards [hi, ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hu
  intro hn
  have hy := gaussOrbit_mem_Ioo_of_irrational hu hx j
  have hir := irrational_gaussOrbit hx j
  obtain ⟨w, hw⟩ := mem_iUnion.mp (mem_positivePrefixDomain_of_nonterminating (n := d) hy
    fun n ↦ (irrational_gaussOrbit hir n).ne_zero)
  exact (hn (mem_iUnion.mpr ⟨w, hw⟩)).elim

theorem mass_hasSum (d j : ℕ) : HasSum (fun w : PositiveDigitWord d ↦ mass j w) 1 := by
  simpa using partition_hasSum d j (integrable_const (μ := uniform01Measure) (1 : ℝ))

private theorem mass_le_stationary {d : ℕ} (j : ℕ) (w : PositiveDigitWord d) :
    mass j w ≤ (2 * Real.log 2) * gaussMeasure.real (positivePrefixCylinder d w) := by
  have h := uniform01MeasureReal_le_gaussMeasureReal (measurable_cell j w)
  simpa [cell, measureReal_def, (measurePreserving_gaussOrbit j).measure_preimage
    (measurableSet_positivePrefixCylinder d w).nullMeasurableSet] using h

theorem approximate (d : ℕ) (f : ℕ → ℕ → ℝ → ℝ) (c : PositiveDigitWord d → ℝ)
    (hf : ∀ N j, Integrable (f N j) uniform01Measure)
    (hb : ∀ N j x, |f N j x| ≤ 1) (hc : ∀ w, |c w| ≤ 1)
    (hw : ∀ w (δ : ℝ), 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ j ∈ euclideanBulkIndices N,
      |(∫ x in cell j w, f N j x ∂uniform01Measure) - mass j w * c w| < δ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ j ∈ euclideanBulkIndices N,
      |(∫ x, f N j x ∂uniform01Measure) - ∑' w, mass j w * c w| < ε := by
  let P := {p : ℕ × ℕ // p.2 ∈ euclideanBulkIndices p.1}
  let L := comap (fun p : P ↦ p.1.1) atTop
  let I := fun N j (w : PositiveDigitWord d) ↦ ∫ x in cell j w, f N j x ∂uniform01Measure
  let E := fun (p : P) w ↦ I p.1.1 p.1.2 w - mass p.1.2 w * c w
  have hC (j : ℕ) (w : PositiveDigitWord d) : ‖mass j w * c w‖ ≤ mass j w := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    simpa using mul_le_mul_of_nonneg_left (hc w) (measureReal_nonneg : 0 ≤ mass j w)
  have hI (N j : ℕ) (w : PositiveDigitWord d) : ‖I N j w‖ ≤ mass j w := by
    simpa [I] using norm_setIntegral_le_of_norm_le_const (μ := uniform01Measure) (s := cell j w)
      (measure_lt_top _ _) (fun x _ ↦ show ‖f N j x‖ ≤ 1 by simpa using hb N j x)
  have hS := hasSum_integral_iUnion (μ := gaussMeasure) (measurableSet_positivePrefixCylinder d)
    (pairwise_disjoint_positivePrefixCylinder d) (integrable_const (μ := gaussMeasure) (1 : ℝ)).integrableOn
  have hstat : Summable (fun w : PositiveDigitWord d ↦ gaussMeasure.real (positivePrefixCylinder d w)) := by
    simpa using hS.summable
  have ht : Tendsto (fun p : P ↦ ∑' w, E p w) L (𝓝 (∑' _ : PositiveDigitWord d, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (hstat.mul_left (2 * (2 * Real.log 2)))
    · intro w
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      apply eventually_comap.mpr
      filter_upwards [hw w δ hδ] with N hN p hp
      simpa only [Real.dist_eq, sub_zero, ← hp] using hN p.1.2 (hp ▸ p.2)
    · apply Eventually.of_forall
      intro p w
      exact (norm_sub_le _ _).trans (by
        have hi := hI p.1.1 p.1.2 w
        have hc' := hC p.1.2 w
        linarith [mass_le_stationary p.1.2 w])
  have hev := Metric.tendsto_nhds.mp ht ε hε
  filter_upwards [eventually_comap.mp hev] with N hN
  intro j hj
  have h := hN ⟨(N,j),hj⟩ rfl
  have hi := partition_hasSum d j (hf N j)
  have hc' := (mass_hasSum d j).summable.of_norm_bounded (hC j)
  simpa only [E, I, Real.dist_eq, tsum_zero, sub_zero, hi.summable.tsum_sub hc', hi.tsum_eq] using h

end
end Erdos1002.EuclideanWordPartition

end

-- Erdos1002.EuclideanLocalCorrelationSum
section

open MeasureTheory Filter Set

namespace Erdos1002
noncomputable section
open EuclideanWordPartition

private def wordCovariance (w : List ℕ) : ℝ :=
  ∫ z, euclideanTorusSawtooth z * euclideanTorusSawtooth (euclideanTorusWord w z) ∂euclideanTorusHaar

private theorem saw_product_bound (x y : ℝ) : |sawtooth x * sawtooth y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul (abs_sawtooth_le_half x) (abs_sawtooth_le_half y) (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem corr_bound (N j d : ℕ) (x : ℝ) :
    |euclideanLocalSaw N j x * euclideanLocalSaw N (j+d) x| ≤ 1 := by
  rw [abs_mul]
  simpa only [euclideanLocalSaw, one_mul] using mul_le_mul (saw_product_bound _ _) (saw_product_bound _ _)
    (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)

private theorem covariance_bound (w : List ℕ) : |wordCovariance w| ≤ 1 := by
  have hs (z : EuclideanTorus) : |euclideanTorusSawtooth z| ≤ 1 := saw_product_bound _ _
  unfold wordCovariance
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le_const (μ := euclideanTorusHaar) (C := 1) ?_) (by simp)
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs, abs_mul]
  simpa using mul_le_mul (hs z) (hs (euclideanTorusWord w z)) (abs_nonneg _) zero_le_one

theorem eventually_euclideanLocalSaw_word_average (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ j ∈ euclideanBulkIndices N,
      |(∫ x, euclideanLocalSaw N j x * euclideanLocalSaw N (j+d) x ∂uniform01Measure) -
        ∑' w : PositiveDigitWord d, uniform01Measure.real (gaussOrbit j ⁻¹' gaussHalfOpenPrefixCylinder w.1) *
          (∫ z, euclideanTorusSawtooth z * euclideanTorusSawtooth (euclideanTorusWord w.1 z) ∂euclideanTorusHaar)| < ε := by
  apply approximate d (fun N j x ↦ euclideanLocalSaw N j x * euclideanLocalSaw N (j+d) x)
    (fun w ↦ wordCovariance w.1) _ (fun N j x ↦ corr_bound N j d x) (fun w ↦ covariance_bound w.1) _ hε
  · intro N j
    have hm (n : ℕ) : Measurable (gaussOrbitProduct n) :=
      Finset.measurable_fun_prod _ fun i _ ↦ measurable_gaussOrbit i
    apply Integrable.of_bound _ 1 (.of_forall fun x ↦ corr_bound N j d x)
    apply Measurable.aestronglyMeasurable
    unfold euclideanLocalSaw euclideanHeight sawtooth
    fun_prop
  · intro w δ hδ
    simpa only [mass, cell, positivePrefixCylinder, wordCovariance, w.2.1] using
      eventually_euclideanLocalSaw_word w.2.2 hδ

theorem eventually_euclideanLocalSaw_lag {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ d ≥ M, ∀ᶠ N : ℕ in atTop, ∀ j ∈ euclideanBulkIndices N,
      |∫ x, euclideanLocalSaw N j x * euclideanLocalSaw N (j+d) x ∂uniform01Measure| < ε := by
  obtain ⟨M, hM⟩ := euclideanTorusSawtooth_uniform_decorrelation (ε/2) (half_pos hε)
  refine ⟨M, fun d hd ↦ ?_⟩
  filter_upwards [eventually_euclideanLocalSaw_word_average d (half_pos hε)] with N hN
  intro j hj
  have hc (w : PositiveDigitWord d) : |wordCovariance w.1| ≤ ε/2 :=
    (hM w.1 (w.2.1.symm ▸ hd) w.2.2).le
  have hb : |∑' w : PositiveDigitWord d, mass j w * wordCovariance w.1| ≤ ε/2 := by
    rw [← Real.norm_eq_abs]
    apply le_trans (tsum_of_norm_bounded ((mass_hasSum d j).mul_right (ε/2)) ?_) (by simp)
    intro w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hc w) measureReal_nonneg
  have ha := hN j hj
  change |(_ : ℝ) - ∑' w : PositiveDigitWord d, mass j w * wordCovariance w.1| < ε/2 at ha
  linarith [abs_sub_abs_le_abs_sub (∫ x, euclideanLocalSaw N j x * euclideanLocalSaw N (j+d) x ∂uniform01Measure)
    (∑' w : PositiveDigitWord d, mass j w * wordCovariance w.1)]

end
end Erdos1002

end

-- Erdos1002.EuclideanBoundedBulk
section

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal RealInnerProductSpace

namespace Erdos1002
noncomputable section

private abbrev RotationL2 := Lp ℝ 2 uniform01Measure

private theorem saw_norm_le (N j : ℕ) (x : ℝ) : ‖euclideanLocalSaw N j x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, euclideanLocalSaw, abs_mul]
  exact (mul_le_mul (abs_sawtooth_le_half _) (abs_sawtooth_le_half _)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem saw_mem (N j : ℕ) : MemLp (euclideanLocalSaw N j) 2 uniform01Measure := by
  apply MemLp.of_bound _ 1 (.of_forall (saw_norm_le N j))
  have hm (k : ℕ) : Measurable (gaussOrbitProduct k) :=
    Finset.measurable_fun_prod _ fun i _ ↦ measurable_gaussOrbit i
  apply Measurable.aestronglyMeasurable
  unfold euclideanLocalSaw euclideanHeight sawtooth
  fun_prop

private def EuclideanBoundedBulk_sawL2 (N j : ℕ) : RotationL2 := (saw_mem N j).toLp _

private theorem norm_sawL2_le (N j : ℕ) : ‖EuclideanBoundedBulk_sawL2 N j‖ ≤ 1 := by
  rw [EuclideanBoundedBulk_sawL2, Lp.norm_toLp]
  have hb := eLpNorm_le_of_ae_bound (p := (2:ℝ≥0∞)) (saw_mem N j).aestronglyMeasurable
    (.of_forall (saw_norm_le N j))
  have hle : eLpNorm (euclideanLocalSaw N j) 2 uniform01Measure ≤ 1 := by simpa using hb
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans (by simp)

private theorem sawL2_pair (N j k : ℕ) : ⟪EuclideanBoundedBulk_sawL2 N j, EuclideanBoundedBulk_sawL2 N k⟫ =
    ∫ x, euclideanLocalSaw N j x * euclideanLocalSaw N k x ∂uniform01Measure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(saw_mem N j).coeFn_toLp, (saw_mem N k).coeFn_toLp] with x hj hk
  rw [Real.inner_apply]
  exact congrArg₂ (·*·) hj hk

private def row (N j : ℕ) : RotationL2 :=
  if j ∈ euclideanBulkIndices N then (-1:ℝ)^j • EuclideanBoundedBulk_sawL2 N j else 0

private def depth (N : ℕ) : ℕ := ⌊Real.log N / gaussRoofMean⌋₊

private theorem in_depth {N j : ℕ} (hj : j ∈ euclideanBulkIndices N) : j < depth N :=
  (Finset.mem_Ico.mp hj).2.trans_le (Nat.sub_le _ _)

private theorem row_norm (N j : ℕ) : ‖row N j‖ ≤ 1 := by
  by_cases h : j ∈ euclideanBulkIndices N
  · simpa [row, h, norm_smul] using norm_sawL2_le N j
  · simp [row,h]

private theorem row_limit :
    Tendsto (fun N ↦ ‖∑ j ∈ range (depth N), row N j‖ / depth N) atTop (𝓝 0) := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto depth atTop atTop := tendsto_nat_floor_atTop.comp (hL.atTop_div_const gaussRoofMean_pos)
  apply tendsto_blockAverage_of_lag depth hd row row_norm (fun N j hj ↦
    ite_eq_right (fun h ↦ (Nat.not_lt_of_ge hj) (in_depth h)))
  intro δ hδ
  obtain ⟨M,hM⟩ := eventually_euclideanLocalSaw_lag hδ
  refine ⟨M, fun d hdm ↦ ?_⟩
  filter_upwards [hM d hdm] with N hN
  intro j
  by_cases hj : j ∈ euclideanBulkIndices N <;> by_cases hk : j+d ∈ euclideanBulkIndices N
  · simpa only [row, ite_eq_left hj, ite_eq_left hk, real_inner_smul_left,real_inner_smul_right,
      abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,sawL2_pair] using (hN j hj).le
  all_goals simp [row,hj,hk,hδ.le]

theorem tendstoInMeasure_euclideanBoundedBulk : TendstoInMeasure uniform01Measure
    (fun N : ℕ ↦ fun x ↦ (∑ j ∈ euclideanBulkIndices N, (-1:ℝ)^j * euclideanLocalSaw N j x) / Real.log N)
    atTop (fun _ ↦ 0) := by
  let S := fun N ↦ ∑ j ∈ range (depth N), row N j
  let Z := fun N : ℕ ↦ (Real.log (N:ℝ))⁻¹ • S N
  have hL : Tendsto (fun N : ℕ ↦ Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto Z atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcomparison : Tendsto (fun N ↦ ‖S N‖ / depth N / gaussRoofMean) atTop (𝓝 0) := by
      simpa only [zero_div] using row_limit.div_const gaussRoofMean
    apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) _ hcomparison
    filter_upwards [hL.eventually_ge_atTop gaussRoofMean] with N hN
    have hp := gaussRoofMean_pos.trans_le hN
    have ha : 0 < depth N := Nat.floor_pos.mpr ((one_le_div gaussRoofMean_pos).mpr hN)
    have hr : (0:ℝ) < depth N := by exact_mod_cast ha
    have hb : (depth N : ℝ) * gaussRoofMean ≤ Real.log (N:ℝ) :=
      (le_div_iff₀ gaussRoofMean_pos).mp (Nat.floor_le (div_nonneg hp.le gaussRoofMean_pos.le))
    change ‖(Real.log (N:ℝ))⁻¹ • S N‖ ≤ ‖S N‖ / depth N / gaussRoofMean
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), mul_comm, ← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hr gaussRoofMean_pos) hb
  apply TendstoInMeasure.congr _ (Lp.coeFn_zero ℝ 2 uniform01Measure) (tendstoInMeasure_of_tendsto_Lp hlim)
  intro N
  have hSr : ∀ᵐ x ∂uniform01Measure, ∀ j,
      (row N j) x = if j ∈ euclideanBulkIndices N then (-1:ℝ)^j * euclideanLocalSaw N j x else 0 := by
    apply ae_all_iff.mpr
    intro j
    by_cases h : j ∈ euclideanBulkIndices N
    · filter_upwards [Lp.coeFn_smul ((-1:ℝ)^j) (EuclideanBoundedBulk_sawL2 N j), (saw_mem N j).coeFn_toLp] with x hx hs
      simp only [row,ite_eq_left h]
      exact hx.trans (congrArg ((-1:ℝ)^j * ·) hs)
    · simp [row,h]
  filter_upwards [Lp.coeFn_smul (Real.log (N:ℝ))⁻¹ (S N),
    Lp.coeFn_fun_finsetSum (range (depth N)) (row N), hSr] with x hZ hS hr
  change Z N x = _
  change Z N x = (Real.log (N:ℝ))⁻¹ * (S N x) at hZ
  change S N x = _ at hS
  rw [hZ,hS]
  simp_rw [hr]
  rw [← sum_filter, div_eq_inv_mul]
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right,fun h ↦ ⟨in_depth h,h⟩⟩

end
end Erdos1002

end

-- Erdos1002.GaussPrefixDigitMeasurability
section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Erdos1002

noncomputable section

local instance gaussPrefixDigitMeasurabilityPropDecidable (P : Prop) :
    Decidable P := Classical.propDecidable P

def positiveDigitWordDigit {b : ℕ} (n : ℕ) (hn : n < b)
    (w : PositiveDigitWord b) : ℕ :=
  w.1.get ⟨n, by simpa only [w.2.1] using hn⟩

theorem positiveDigitWordDigit_pos
    {b n : ℕ} (hn : n < b) (w : PositiveDigitWord b) :
    0 < positiveDigitWordDigit n hn w := by
  unfold positiveDigitWordDigit
  apply w.2.2
  exact List.get_mem _ _

theorem gaussDigitAt_eq_positiveDigitWordDigit_of_mem
    {b n : ℕ} (hn : n < b) (w : PositiveDigitWord b)
    {x : ℝ} (hxUnit : x ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ positivePrefixCylinder b w) :
    gaussDigitAt n x = positiveDigitWordDigit n hn w := by
  let u : PositiveDigitWord (n + 1) :=
    positiveDigitWordTake (n + 1) (by omega) w
  have hxu : x ∈ positivePrefixCylinder (n + 1) u :=
    mem_positivePrefixCylinder_positiveDigitWordTake
      (by omega) w hxUnit hx
  let q : ℕ := positiveDigitWordDigit n hn w
  have hq : 0 < q := positiveDigitWordDigit_pos hn w
  have hlen : n < w.1.length := by
    rw [w.2.1]
    exact hn
  have huval : u.1 = w.1.take n ++ [q] := by
    simp only [u, positiveDigitWordTake_val]
    symm
    simpa only [q, positiveDigitWordDigit, List.get_eq_getElem, List.concat_eq_append] using
      List.take_concat_get hlen
  change gaussDigitAt n x = q
  have hdigit :=
    gaussDigitAt_eq_of_mem_append_singleton
      (w := w.1.take n) hq hxUnit
      (by simpa only [positivePrefixCylinder, u, huval] using hxu)
  have htakeLength : (w.1.take n).length = n := by
    rw [List.length_take, w.2.1, Nat.min_eq_left hn.le]
  rw [htakeLength] at hdigit
  exact hdigit

theorem gaussDigitAt_eq_positiveDigitWordDigit_selected
    {b n : ℕ} (hn : n < b) {x : ℝ}
    (hxUnit : x ∈ Ioo (0 : ℝ) 1)
    (hxNonterm : ∀ q : ℕ, (gaussMap^[q]) x ≠ 0) :
    gaussDigitAt n x =
      positiveDigitWordDigit n hn (selectedGaussPrefixWord b x) := by
  have hxDomain : x ∈ positivePrefixDomain b :=
    mem_positivePrefixDomain_of_nonterminating hxUnit hxNonterm
  exact gaussDigitAt_eq_positiveDigitWordDigit_of_mem hn
    (selectedGaussPrefixWord b x) ⟨hxUnit.1.le, hxUnit.2⟩
    (selectedGaussPrefixWord_mem hxDomain)

end

end Erdos1002

end

-- Erdos1002.WindowArithmeticEnergy
section

open Filter Finset
open scoped BigOperators Topology

namespace Erdos1002

noncomputable section

private theorem sqrt_cube_eq_rpow_three_halves (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (x ^ 3) = x ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_natCast_mul hx 3 (1 / 2 : ℝ)]
  norm_num

theorem summable_windowCauchyDTerm :
    Summable fun d : ℕ ↦ 1 / Real.sqrt ((d : ℝ) ^ 3) := by
  have hp : Summable fun d : ℕ ↦ 1 / (d : ℝ) ^ (3 / 2 : ℝ) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  apply hp.congr
  intro d
  rw [sqrt_cube_eq_rpow_three_halves (d : ℝ) (by positivity)]

theorem summable_windowDThreeHalfTerm :
    Summable fun d : ℕ ↦
      1 / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
  apply summable_windowCauchyDTerm.congr
  intro d
  rw [show (d : ℝ) ^ 3 = (d : ℝ) ^ 2 * d by ring,
    Real.sqrt_mul (sq_nonneg (d : ℝ)), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (by positivity)]

end

end Erdos1002

end

-- Erdos1002.WindowCarrierSummation
section

open Filter Finset
open scoped BigOperators Topology ComplexConjugate

namespace Erdos1002

noncomputable section

def bernoulliCarrierMajorant (ell : ℤ) : ℝ :=
  if ell = 0 then 1 else 1 / (ell.natAbs : ℝ) ^ 2

theorem norm_bernoulliMarkFourierCoefficient_eq
    {ell : ℤ} (hell : ell ≠ 0) :
    ‖bernoulliMarkFourierCoefficient ell‖ =
      1 / (4 * Real.pi ^ 2 * (ell.natAbs : ℝ) ^ 2) := by
  rw [bernoulliMarkFourierCoefficient, if_neg hell, norm_neg, norm_div]
  simp only [norm_one, norm_mul, norm_pow, Complex.norm_intCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
  have habs : |(ell : ℝ)| = (ell.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
  rw [habs]

theorem norm_bernoulliMarkFourierCoefficient_le_majorant (ell : ℤ) :
    ‖bernoulliMarkFourierCoefficient ell‖ ≤ bernoulliCarrierMajorant ell := by
  by_cases hell : ell = 0
  · subst ell
    norm_num [bernoulliMarkFourierCoefficient, bernoulliCarrierMajorant]
  · rw [norm_bernoulliMarkFourierCoefficient_eq hell]
    rw [bernoulliCarrierMajorant, if_neg hell]
    have hnPos : (0 : ℝ) < (ell.natAbs : ℝ) ^ 2 := by
      positivity
    apply one_div_le_one_div_of_le hnPos
    have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by
      nlinarith [Real.pi_gt_three]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hpi (sq_nonneg (ell.natAbs : ℝ))

theorem bernoulliCarrierMajorant_nonneg (ell : ℤ) :
    0 ≤ bernoulliCarrierMajorant ell := by
  unfold bernoulliCarrierMajorant
  split_ifs <;> positivity

@[simp]
theorem bernoulliCarrierMajorant_neg (ell : ℤ) :
    bernoulliCarrierMajorant (-ell) = bernoulliCarrierMajorant ell := by
  simp only [bernoulliCarrierMajorant, neg_eq_zero, Int.natAbs_neg]

private theorem summable_bernoulliCarrierMajorant_nat :
    Summable fun n : ℕ ↦ bernoulliCarrierMajorant (n : ℤ) := by
  have htail : Summable fun n : ℕ ↦
      bernoulliCarrierMajorant ((n + 1 : ℕ) : ℤ) := by
    have hp :=
      ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).2
        (Real.summable_one_div_nat_pow.mpr (by norm_num)))
    apply hp.congr
    intro n
    have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    rw [bernoulliCarrierMajorant, if_neg hne, Int.natAbs_natCast]
  exact (summable_nat_add_iff 1).mp htail

theorem summable_bernoulliCarrierMajorant :
    Summable bernoulliCarrierMajorant := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact summable_bernoulliCarrierMajorant_nat
  · simpa only [bernoulliCarrierMajorant_neg] using
      summable_bernoulliCarrierMajorant_nat

theorem log_nat_add_one_le_three_sqrt
    (n : ℕ) (hn : 0 < n) :
    Real.log ((n + 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hone : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hnadd : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    push_cast
    exact_mod_cast (by omega : n + 1 ≤ 2 * n)
  have hlogmono : Real.log ((n + 1 : ℕ) : ℝ) ≤
      Real.log (2 * (n : ℝ)) := by
    apply Real.log_le_log
    · positivity
    · exact hnadd
  have hlogTwo : Real.log 2 ≤ Real.sqrt (n : ℝ) := by
    have h : Real.log 2 ≤ 1 := by
      have h' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    exact h.trans hone
  have hlogSqrt : Real.log (Real.sqrt (n : ℝ)) ≤
      Real.sqrt (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hsqrt
  have hlogn : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsquare : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) :=
      Real.sq_sqrt hnR.le
    calc
      Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        rw [← hsquare, Real.log_pow]
        norm_num
      _ ≤ 2 * (Real.sqrt (n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hlogSqrt (by norm_num)
      _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith
  calc
    Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) := hlogmono
    _ = Real.log 2 + Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) hnR.ne']
    _ ≤ 3 * Real.sqrt (n : ℝ) := by linarith

private theorem summable_bernoulliCarrierLogMoment_nat :
    Summable fun n : ℕ ↦
      bernoulliCarrierMajorant (n : ℤ) * Real.log ((n + 1 : ℕ) : ℝ) := by
  have hmajor : Summable fun n : ℕ ↦
      3 * (1 / (((n + 1 : ℕ) : ℝ) *
        Real.sqrt ((n + 1 : ℕ) : ℝ))) := by
    exact (summable_nat_add_iff 1).2
      (summable_windowDThreeHalfTerm.mul_left 3)
  have htail : Summable fun n : ℕ ↦
      bernoulliCarrierMajorant ((n + 1 : ℕ) : ℤ) *
        Real.log (((n + 1) + 1 : ℕ) : ℝ) := by
    apply hmajor.of_nonneg_of_le
    · intro n
      exact mul_nonneg (bernoulliCarrierMajorant_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (n + 1) + 1)))
    · intro n
      have hnPos : 0 < n + 1 := by omega
      have hlog := log_nat_add_one_le_three_sqrt (n + 1) hnPos
      have hnR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hsqrt : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.2 hnR
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
      rw [bernoulliCarrierMajorant, if_neg hne, Int.natAbs_natCast]
      calc
        (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) *
            Real.log (((n + 1) + 1 : ℕ) : ℝ) ≤
          (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) *
            (3 * Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 3 * (1 / (((n + 1 : ℕ) : ℝ) *
            Real.sqrt ((n + 1 : ℕ) : ℝ))) := by
          field_simp
          rw [Real.sq_sqrt hnR.le]
  exact (summable_nat_add_iff 1).mp htail

theorem summable_bernoulliCarrierLogMoment :
    Summable fun ell : ℤ ↦
      bernoulliCarrierMajorant ell *
        Real.log ((ell.natAbs + 1 : ℕ) : ℝ) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa only [Int.natAbs_natCast] using
      summable_bernoulliCarrierLogMoment_nat
  · simpa only [bernoulliCarrierMajorant_neg, Int.natAbs_neg,
      Int.natAbs_natCast] using
      summable_bernoulliCarrierLogMoment_nat

def windowCarrierMassConstant : ℝ :=
  ∑' ell : ℤ, bernoulliCarrierMajorant ell

def windowCarrierLogMomentConstant : ℝ :=
  ∑' ell : ℤ, bernoulliCarrierMajorant ell *
    Real.log ((ell.natAbs + 1 : ℕ) : ℝ)

theorem windowCarrierMassConstant_nonneg : 0 ≤ windowCarrierMassConstant := by
  exact tsum_nonneg bernoulliCarrierMajorant_nonneg

theorem windowCarrierLogMomentConstant_nonneg :
    0 ≤ windowCarrierLogMomentConstant := by
  exact tsum_nonneg fun ell ↦ mul_nonneg
    (bernoulliCarrierMajorant_nonneg ell)
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ell.natAbs + 1)))

theorem sum_bernoulliCarrierMajorant_le (s : Finset ℤ) :
    (∑ ell ∈ s, bernoulliCarrierMajorant ell) ≤
      windowCarrierMassConstant := by
  exact summable_bernoulliCarrierMajorant.sum_le_tsum s
    (fun ell hell ↦ bernoulliCarrierMajorant_nonneg ell)

theorem sum_bernoulliCarrierLogMoment_le (s : Finset ℤ) :
    (∑ ell ∈ s, bernoulliCarrierMajorant ell *
        Real.log ((ell.natAbs + 1 : ℕ) : ℝ)) ≤
      windowCarrierLogMomentConstant := by
  exact summable_bernoulliCarrierLogMoment.sum_le_tsum s
    (fun ell hell ↦ mul_nonneg (bernoulliCarrierMajorant_nonneg ell)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ell.natAbs + 1))))

theorem one_le_windowCarrierMassConstant : 1 ≤ windowCarrierMassConstant := by
  have hterm := summable_bernoulliCarrierMajorant.le_tsum (0 : ℤ)
    (fun ell hell ↦ bernoulliCarrierMajorant_nonneg ell)
  simpa [bernoulliCarrierMajorant, windowCarrierMassConstant] using hterm

end

end Erdos1002

end

-- Erdos1002.NearResonantCarrierSeries
section

open Filter MeasureTheory Set Finset
open scoped BigOperators ComplexConjugate ENNReal Real

namespace Erdos1002

noncomputable section

private theorem paperExp_int_period
    (ell m : ℤ) (x : ℝ) :
    paperExp ((ell : ℝ) * (x + (m : ℝ))) =
      paperExp ((ell : ℝ) * x) := by
  unfold paperExp
  rw [show
      2 * (Real.pi : ℂ) * Complex.I *
          (((ell : ℝ) * (x + (m : ℝ)) : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I *
            ((((ell : ℝ) * x : ℝ) : ℂ)) +
          ((ell * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast
      ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem paperExp_int_mul_eq_fourier_fract (ell : ℤ) (x : ℝ) :
    paperExp ((ell : ℝ) * x) =
      fourier ell ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
  have hx : x = Int.fract x + (Int.floor x : ℝ) :=
    (Int.fract_add_floor x).symm
  rw [hx, paperExp_int_period]
  rw [fourier_coe_apply]
  norm_num
  unfold paperExp
  congr 1
  push_cast
  ring

theorem hasSum_bernoulliMark_pointwiseFourier (x : ℝ) :
    HasSum
      (fun ell : ℤ ↦ bernoulliMarkFourierCoefficient ell *
        paperExp ((ell : ℝ) * x))
      (bernoulliMark x : ℂ) := by
  let y : ℝ := Int.fract x
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hbase := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun
    (k := 2) (by omega) hy
  let c : ℂ := -(1 / (4 * (Real.pi : ℂ) ^ 2))
  have hscaled := hbase.mul_left c
  have hzero : HasSum
      (fun ell : ℤ ↦ if ell = 0 then (1 / 12 : ℂ) else 0)
      (1 / 12 : ℂ) := hasSum_ite_eq 0 (1 / 12 : ℂ)
  have hadd := hzero.add hscaled
  convert hadd using 1
  · funext ell
    rw [paperExp_int_mul_eq_fourier_fract]
    dsimp [y]
    by_cases hell : ell = 0
    · subst ell
      simp [bernoulliMarkFourierCoefficient]
    · rw [bernoulliMarkFourierCoefficient, if_neg hell, if_neg hell]
      dsimp [c]
      ring
  · dsimp [c, y]
    rw [bernoulliFun_two]
    unfold bernoulliMark
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hpi]
    rw [Complex.I_sq]
    ring

end

end Erdos1002

end

-- Erdos1002.EuclideanSmallPhase
section

open MeasureTheory Set Filter
open scoped BigOperators

namespace Erdos1002
noncomputable section

def euclideanSmallDigit (D : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  if (gaussDigitAt j x : ℝ) ≤ D then gaussDigitAt j x else 0

def euclideanSmallPhase (N j : ℕ) (D : ℝ) (v : ℤ) (x : ℝ) : ℂ :=
  euclideanSmallDigit D j x * paperExp ((v : ℝ) * (N * gaussOrbitProduct (j+1) x))

private theorem EuclideanSmallPhase_phase_unit (t : ℝ) : ‖paperExp t‖ = 1 := by
  simp [paperExp, Complex.norm_exp]

theorem euclideanSmallDigit_bounds {D : ℝ} (hD : 0 ≤ D) (j : ℕ) (x : ℝ) :
    0 ≤ euclideanSmallDigit D j x ∧ euclideanSmallDigit D j x ≤ D := by
  unfold euclideanSmallDigit; split <;> constructor <;> first | positivity | assumption | rfl

theorem measurable_euclideanSmallDigit (D : ℝ) (j : ℕ) : Measurable (euclideanSmallDigit D j) :=
  (measurable_gaussDigitAt_cast j).ite (measurableSet_le (measurable_gaussDigitAt_cast j) measurable_const) measurable_const

theorem euclideanSmallPhase_norm {D : ℝ} (hD : 0 ≤ D) (N j : ℕ) (v : ℤ) (x : ℝ) :
    ‖euclideanSmallPhase N j D v x‖ = euclideanSmallDigit D j x := by
  simp [euclideanSmallPhase, norm_mul, EuclideanSmallPhase_phase_unit, abs_of_nonneg (euclideanSmallDigit_bounds hD j x).1]

theorem measurable_euclideanSmallPhase (N j : ℕ) (D : ℝ) (v : ℤ) : Measurable (euclideanSmallPhase N j D v) := by
  have hm (r : ℕ) : Measurable (gaussOrbitProduct r) := Finset.measurable_fun_prod _ fun i _ ↦ measurable_gaussOrbit i
  have hd := measurable_euclideanSmallDigit D j
  unfold euclideanSmallPhase paperExp
  fun_prop

private theorem good_ae : ∀ᵐ x ∂uniform01Measure, x ∈ Ioo (0 : ℝ) 1 ∧ Irrational x := by
  have hi : ∀ᵐ x ∂uniform01Measure, Irrational x := by
    change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), x ∉ range ((↑) : ℚ → ℝ)
    exact (countable_range ((↑) : ℚ → ℝ)).ae_notMem _
  exact (ae_restrict_mem (μ := volume) measurableSet_Ioo).and hi

private theorem partition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Integrable f uniform01Measure) (b : ℕ) :
    HasSum (fun w : PositiveDigitWord b ↦ ∫ x in positivePrefixCylinder b w, f x ∂uniform01Measure)
      (∫ x, f x ∂uniform01Measure) := by
  have h := hasSum_integral_iUnion (μ := uniform01Measure) (f := f)
    (measurableSet_positivePrefixCylinder b) (pairwise_disjoint_positivePrefixCylinder b) hf.integrableOn
  have he : (∫ x in positivePrefixDomain b, f x ∂uniform01Measure) = ∫ x, f x ∂uniform01Measure := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [good_ae] with x hx
    exact fun hn ↦ False.elim (hn (mem_positivePrefixDomain_of_nonterminating hx.1 fun n ↦ (gaussOrbit_irrational hx.2 n).ne_zero))
  exact he ▸ h

private theorem restrict_cell {b : ℕ} (w : PositiveDigitWord b) :
    uniform01Measure.restrict (positivePrefixCylinder b w) = volume.restrict (positivePrefixCylinder b w) := by
  rw [uniform01Measure, Measure.restrict_restrict (measurableSet_positivePrefixCylinder b w)]
  apply Measure.restrict_congr_set
  filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with x h0 h1
  constructor
  · exact fun h ↦ h.1
  · intro h
    have hu := closedGaussPrefixCylinder_subset_unit w.2.2 (gaussHalfOpenPrefixCylinder_subset_closed w.2.2 h)
    exact ⟨h, lt_of_le_of_ne hu.1 h0.symm, lt_of_le_of_ne hu.2 h1⟩

private abbrev denom {b : ℕ} (w : PositiveDigitWord b) (j : ℕ) := cfTerminalDenominator (w.1.take j)
private abbrev digit {b : ℕ} (w : PositiveDigitWord b) (j : ℕ) (hj : j < b) := positiveDigitWordDigit j hj w
private def EuclideanSmallPhase_weight (D : ℝ) (a : ℕ) : ℝ := if (a : ℝ) ≤ D then a else 0
private abbrev freq (v : ℤ) (j q : ℕ) := v * (-1)^j * (q : ℤ)

private theorem mode_cell {b j N : ℕ} (hj : j < b) (w : PositiveDigitWord b) (D : ℝ) (v : ℤ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hi : Irrational x) (hc : x ∈ positivePrefixCylinder b w) :
    euclideanSmallPhase N j D v x = (EuclideanSmallPhase_weight D (digit w j hj) : ℂ) *
      oscillatoryPhase ((N : ℝ) * freq v j (denom w j)) x := by
  rw [euclideanSmallPhase, euclideanSmallDigit, gaussDigitAt_eq_positiveDigitWordDigit_of_mem hj w ⟨hx.1.le,hx.2⟩ hc]
  congr 1
  have hf := fract_int_mul_gaussOrbitProduct_eq_prefixDenominator hx hi (N : ℤ) j
  simp only [Int.cast_natCast] at hf
  rw [gaussPrefixDenominator,selectedGaussPrefixWord_eq_positiveDigitWordTake hj.le w ⟨hx.1.le,hx.2⟩ hc] at hf
  rw [paperExp_int_mul_eq_fourier_fract, hf, ← paperExp_int_mul_eq_fourier_fract]
  unfold paperExp oscillatoryPhase
  congr 1; simp only [positiveDigitWordTake_val, denom]; push_cast; ring

private theorem denom_last {k : ℕ} (w : PositiveDigitWord (k+1)) :
    cfTerminalDenominator w.1 ≤ (1 + digit w k (by omega)) * denom w k := by
  have hlen : k < w.1.length := by rw [w.2.1]; omega
  have h : w.1.take k ++ [digit w k (by omega)] = w.1 := by
    simpa only [digit,positiveDigitWordDigit,List.get_eq_getElem,List.concat_eq_append,
      List.take_of_length_le w.2.1.le] using List.take_concat_get hlen
  have hp : IsPositiveCFWord (w.1.take k) := fun q hq ↦ w.2.2 q (List.mem_of_mem_take hq)
  conv_lhs => rw [← h]
  rw [← gaussPrefixMobius_D_eq_terminalDenominator, gaussPrefixMobius_append_singleton]
  change (gaussPrefixMobius _).C + _ * (gaussPrefixMobius _).D ≤ _
  rw [Nat.add_mul,Nat.one_mul]; dsimp only [denom]; rw [← gaussPrefixMobius_D_eq_terminalDenominator]
  exact Nat.add_le_add_right (gaussPrefixMobius_C_le_D hp) _

private theorem separation {k j : ℕ} (hj : j ≤ k) (w : PositiveDigitWord (k+1)) (u v : ℤ)
    (hv : v ≠ 0) (hgap : 2*u.natAbs ≤ 2^((k-j)/2)) :
    (denom w k : ℝ) ≤ 2 * |((freq u j (denom w j) + freq v k (denom w k) : ℤ) : ℝ)| := by
  let p := positiveDigitWordTake k (by omega) w
  have hg := (Nat.mul_le_mul_right (denom w j) hgap).trans (by
    simpa [p,positiveDigitWordTake_val,List.take_take,Nat.min_eq_left hj] using pow_two_depthGap_mul_cfTerminalDenominator_take_le j hj p)
  have hg' : 2 * |(u : ℝ)| * denom w j ≤ denom w k := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hg
  have hv' : 1 ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs hv
  have hab (s : ℤ) (i q : ℕ) : |((freq s i q : ℤ) : ℝ)| = |(s : ℝ)| * q := by simp [freq, abs_mul, abs_pow]
  have ht := abs_add_le (((freq u j (denom w j) + freq v k (denom w k) : ℤ) : ℝ)) (-((freq u j (denom w j) : ℤ) : ℝ))
  rw [Int.cast_add, show ∀ x y : ℝ, x+y+ -x=y by intros; ring, abs_neg, hab, hab] at ht
  rw [Int.cast_add]
  linarith [mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg (denom w k) (α := ℝ))]

theorem euclideanSmallPhase_pair_integral_le {N j k : ℕ} (hj : j ≤ k) {D τ : ℝ}
    (hD : 0 ≤ D) (hτ : 0 < τ) (u v : ℤ) (hv : v ≠ 0) (hgap : 2*u.natAbs ≤ 2^((k-j)/2)) :
    ‖∫ x, euclideanSmallPhase N j D u x * euclideanSmallPhase N k D v x ∂uniform01Measure‖ ≤
      D^2 * ((2/Real.pi)*(2*(1+D)^2*τ) + uniform01Measure.real {x | τ*N < (gaussPrefixDenominator k x : ℝ)}) := by
  let B := {x | τ*N < (gaussPrefixDenominator k x : ℝ)}
  have hB : MeasurableSet B := measurableSet_lt measurable_const ((measurable_of_countable (f := ((↑) : ℕ → ℝ))).comp (measurable_gaussPrefixDenominator k))
  let δ := 2*(1+D)^2*τ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let c := (2/Real.pi)*δ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let F := fun x ↦ euclideanSmallPhase N j D u x * euclideanSmallPhase N k D v x
  let W := fun x : ℝ ↦ D^2*(c + B.indicator (fun _ ↦ (1 : ℝ)) x)
  have hb (x : ℝ) : ‖F x‖ ≤ D^2 := by
    dsimp [F]; rw [norm_mul, euclideanSmallPhase_norm hD, euclideanSmallPhase_norm hD,pow_two]
    exact mul_le_mul (euclideanSmallDigit_bounds hD _ _).2 (euclideanSmallDigit_bounds hD _ _).2 (euclideanSmallDigit_bounds hD _ _).1 hD
  have hI : Integrable F uniform01Measure := Integrable.of_bound
    ((measurable_euclideanSmallPhase ..).mul (measurable_euclideanSmallPhase ..)).aestronglyMeasurable _ (.of_forall hb)
  have hIB := (integrable_const (μ := uniform01Measure) (1 : ℝ)).indicator hB
  have hW : Integrable W uniform01Measure := ((integrable_const c).add hIB).const_mul _
  have hsum := (partition hI (k+1)).norm_le_of_bounded (partition hW (k+1))
  have hcell (w : PositiveDigitWord (k+1)) : ‖∫ x in positivePrefixCylinder _ w, F x ∂uniform01Measure‖ ≤
      ∫ x in positivePrefixCylinder _ w, W x ∂uniform01Measure := by
    let J := positivePrefixCylinder _ w
    let q := denom w k
    let d := digit w k (by omega)
    let a := digit w j (by omega)
    let Q := freq u j (denom w j) + freq v k q
    let t := EuclideanSmallPhase_weight D a * EuclideanSmallPhase_weight D d
    have hwt (z : ℕ) : 0 ≤ EuclideanSmallPhase_weight D z ∧ EuclideanSmallPhase_weight D z ≤ D := by unfold EuclideanSmallPhase_weight; split <;> constructor <;> first | assumption | positivity | rfl
    have ht0 : 0 ≤ t := mul_nonneg (hwt a).1 (hwt d).1
    have ht : t ≤ D^2 := by rw [pow_two]; exact mul_le_mul (hwt a).2 (hwt d).2 (hwt d).1 hD
    have heq : (∫ x in J, F x ∂uniform01Measure) = (t : ℂ) * ∫ x in J, oscillatoryPhase ((N : ℝ)*Q) x ∂volume := by
      rw [← integral_const_mul, ← restrict_cell w]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae good_ae, ae_restrict_mem (μ := uniform01Measure) (measurableSet_positivePrefixCylinder _ w)] with x hx hcell
      dsimp only [F,t,a,d,Q,q]
      rw [mode_cell (by omega : j < k+1) w D u hx.1 hx.2 hcell,mode_cell (by omega : k < k+1) w D v hx.1 hx.2 hcell]
      simp only [Complex.ofReal_mul,oscillatoryPhase]
      rw [mul_mul_mul_comm,← Complex.exp_add]
      congr 2; push_cast; ring
    have hmass : volume.real J = uniform01Measure.real J := by
      simpa only [measureReal_def,Measure.restrict_apply_univ] using congrArg (fun μ : Measure ℝ ↦ μ.real univ) (restrict_cell w).symm
    by_cases hq : (q : ℝ) ≤ τ*N
    · have hosc : ‖∫ x in J, F x ∂uniform01Measure‖ ≤ D^2*c*uniform01Measure.real J := by
        rw [heq, norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht0]
        by_cases hd : (d : ℝ) ≤ D
        · have hlast : (cfTerminalDenominator w.1 : ℝ) ≤ (1+D)*q := by
            have hnat := denom_last w
            have hreal : (cfTerminalDenominator w.1 : ℝ) ≤ (1+(d : ℝ))*q := by exact_mod_cast hnat
            exact hreal.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
          have hg : (q : ℝ) ≤ 2*|(Q : ℝ)| := separation hj w u v hv hgap
          have hscale : (cfTerminalDenominator w.1 : ℝ)^2 ≤ δ*N*|(Q : ℝ)| := by
            calc
              _ ≤ ((1+D)*q)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlast _
              _ = (1+D)^2*((q : ℝ)*q) := by ring
              _ ≤ (1+D)^2*((τ*N)*(2*|(Q : ℝ)|)) := mul_le_mul_of_nonneg_left (mul_le_mul hq hg (Nat.cast_nonneg _) (by positivity)) (sq_nonneg _)
              _ = _ := by dsimp [δ]; ring
          have h := euclidean_cylinder_oscillation w.2.2 N Q hδ hscale
          change ‖∫ x in J, _‖ ≤ c*volume.real J at h
          rw [hmass] at h
          exact (mul_le_mul ht h (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
        · have hzero : t = 0 := by simp [t,EuclideanSmallPhase_weight,hd]
          rw [hzero,zero_mul]; positivity
      apply hosc.trans
      rw [mul_comm (D^2*c), ← smul_eq_mul, ← setIntegral_const]
      apply integral_mono_ae (integrable_const _) hW.integrableOn
      filter_upwards with x
      dsimp [W]; nlinarith [mul_nonneg (sq_nonneg D) (indicator_nonneg (s := B) (fun _ _ ↦ zero_le_one) x)]
    · have hbad : ∀ᵐ x ∂uniform01Measure.restrict J, x ∈ B := by
        filter_upwards [ae_restrict_of_ae good_ae, ae_restrict_mem (μ := uniform01Measure) (measurableSet_positivePrefixCylinder _ w)] with x hx hmem
        change τ*N < (cfTerminalDenominator (selectedGaussPrefixWord k x).1 : ℝ)
        rw [selectedGaussPrefixWord_eq_positiveDigitWordTake (by omega : k ≤ k+1) w ⟨hx.1.1.le,hx.1.2⟩ hmem]
        exact lt_of_not_ge hq
      apply (norm_setIntegral_le_of_norm_le_const (μ := uniform01Measure) (s := J) (measure_lt_top _ _) (fun x _ ↦ hb x)).trans
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      apply integral_mono_ae (integrable_const _) hW.integrableOn
      filter_upwards [hbad] with x hx
      simp only [W,indicator_of_mem hx]; nlinarith [mul_nonneg (sq_nonneg D) hc]
  apply (hsum hcell).trans_eq
  dsimp only [W]; rw [integral_const_mul,integral_add (integrable_const c) hIB,integral_indicator_const 1 hB]; simp [c,δ,B]

end
end Erdos1002

end

-- Erdos1002.EuclideanRoofExponential
section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Erdos1002
noncomputable section

private abbrev p (y : ℝ) (n : ℕ) := gaussBranchRatio (n+1) y
private abbrev z (y : ℝ) (n : ℕ) := gaussInverseBranch (n+1) y
private abbrev EuclideanRoofExponential_w (m : ℕ) := (527/540 : ℝ)^m * euclideanLogDriftBound
private abbrev v (m : ℕ) (y : ℝ) := (gaussTransfer^[m]) euclideanLogDrift y - gaussRoofMean

private theorem w_pos (m : ℕ) : 0 ≤ EuclideanRoofExponential_w m :=
  mul_nonneg (pow_nonneg (by norm_num) _) euclideanLogDriftBound_nonneg
private theorem w_sum : Summable EuclideanRoofExponential_w :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num : (527/540 : ℝ) < 1)).mul_right _
private theorem v_bound (m : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : |v m y| ≤ EuclideanRoofExponential_w m := by
  simpa only [v, integral_euclideanLogDrift] using abs_gaussTransfer_iterate_sub_integral_le
    euclideanLogDriftBound_nonneg measurable_euclideanLogDrift euclideanLogDrift_nonneg
    euclideanLogDrift_le euclideanLogDrift_lipschitz m hy
private theorem v_sum {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : Summable (fun m ↦ v m y) :=
  w_sum.of_norm_bounded fun m ↦ by simpa only [Real.norm_eq_abs] using v_bound m hy

def gaussRoofCorrector (y : ℝ) := ∑' m, v m y

def gaussRoofCorrectorBound : ℝ := ∑' m, EuclideanRoofExponential_w m

theorem gaussRoofCorrectorBound_nonneg : 0 ≤ gaussRoofCorrectorBound := tsum_nonneg w_pos

theorem abs_gaussRoofCorrector_le {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |gaussRoofCorrector y| ≤ gaussRoofCorrectorBound := by
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm (v_sum hy).norm).trans
  exact (v_sum hy).norm.tsum_le_tsum (fun m ↦ by simpa only [Real.norm_eq_abs] using v_bound m hy) w_sum

theorem measurable_gaussRoofCorrector : Measurable gaussRoofCorrector := by
  apply Measurable.tsum
  intro m
  apply Measurable.sub_const
  induction m with
  | zero => exact measurable_euclideanLogDrift
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact Measurable.tsum fun n ↦ (measurable_gaussBranchRatio (n+1)).mul
      (ih.comp (measurable_gaussInverseBranch (n+1)))

private theorem p_pos {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (n : ℕ) : 0 ≤ p y n :=
  (gaussBranchRatio_pos (Nat.succ_pos n) hy).le
private theorem z_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (n : ℕ) : z y n ∈ Icc (0 : ℝ) 1 :=
  gaussInverseBranch_mem_Icc _ (Nat.succ_pos n) hy

private theorem p_corrector_sum {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Summable fun n ↦ p y n * gaussRoofCorrector (z y n) := by
  apply ((hasSum_gaussBranchRatio y hy).summable.mul_right gaussRoofCorrectorBound).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p_pos hy n)]
  exact mul_le_mul_of_nonneg_left (abs_gaussRoofCorrector_le (z_mem hy n)) (p_pos hy n)

theorem gaussRoofCorrector_poisson {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    gaussRoofCorrector y = euclideanLogDrift y - gaussRoofMean + gaussTransfer gaussRoofCorrector y := by
  let F (n m : ℕ) := p y n * v m (z y n)
  have hs : Summable (fun nm : ℕ × ℕ ↦ F nm.1 nm.2) := by
    apply ((hasSum_gaussBranchRatio y hy).summable.mul_of_nonneg w_sum (p_pos hy) w_pos).of_norm_bounded
    intro ⟨n,m⟩
    change ‖p y n * v m (z y n)‖ ≤ p y n * EuclideanRoofExponential_w m
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p_pos hy n)]
    exact mul_le_mul_of_nonneg_left (v_bound m (z_mem hy n)) (p_pos hy n)
  have hstep (m : ℕ) : (∑' n, F n m) = v (m+1) y := by
    have hb := gaussTransfer_iterate_unit_bounds euclideanLogDrift_nonneg euclideanLogDrift_le m
    have h1 := summable_gaussTransfer_branch_of_unit_bounds hb.1 hb.2 hy
    have h2 := (hasSum_gaussBranchRatio y hy).summable.mul_right gaussRoofMean
    simp only [F, v, mul_sub, h1.tsum_sub h2, tsum_mul_right, (hasSum_gaussBranchRatio y hy).tsum_eq,
      one_mul, Function.iterate_succ_apply']
    rfl
  have hx : gaussTransfer gaussRoofCorrector y = ∑' m, v (m+1) y := by
    calc
      _ = ∑' n, ∑' m, F n m := by simp only [F, gaussTransfer, gaussRoofCorrector, tsum_mul_left, p, z]
      _ = ∑' m, ∑' n, F n m := (Summable.tsum_comm (f := F) hs).symm
      _ = _ := tsum_congr hstep
  rw [hx]
  exact (v_sum hy).tsum_eq_zero_add

def gaussRoofDifference (x : ℝ) : ℝ :=
  -Real.log x - gaussRoofMean + gaussRoofCorrector x - gaussRoofCorrector (gaussMap x)

theorem measurable_gaussRoofDifference : Measurable gaussRoofDifference :=
  ((Real.measurable_log.neg.sub_const _).add measurable_gaussRoofCorrector).sub
    (measurable_gaussRoofCorrector.comp measurable_gaussMap)

private theorem branch_roof (y : ℝ) (n : ℕ) : -Real.log (z y n) = Real.log (((n+1 : ℕ) : ℝ)+y) := by
  simp [z, gaussInverseBranch, one_div]

theorem hasSum_gaussRoofDifference {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n ↦ p y n * gaussRoofDifference (z y n)) 0 := by
  have hc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1,hy.2.le⟩
  have hw := hasSum_gaussBranchRatio y hc
  have h := ((((summable_euclideanLogDrift hc).hasSum.sub (hw.mul_right gaussRoofMean)).add
    (p_corrector_sum hc).hasSum).sub (hw.mul_right (gaussRoofCorrector y)))
  have H := gaussRoofCorrector_poisson hc
  change gaussRoofCorrector y = (∑' n, p y n * Real.log (((n+1 : ℕ) : ℝ)+y)) - gaussRoofMean +
    (∑' n, p y n * gaussRoofCorrector (z y n)) at H
  convert h using 1
  · funext n
    simp only [gaussRoofDifference, branch_roof, z, gaussMap_gaussInverseBranch hy _ (Nat.succ_pos n),
      mul_sub, mul_add, p]
  · dsimp only [p, z] at H ⊢
    linarith

private abbrev EuclideanRoofExponential_K := Real.log 2 + gaussRoofMean + 2 * gaussRoofCorrectorBound
private abbrev EuclideanRoofExponential_tail (n : ℕ) := (((n+1 : ℕ) : ℝ) ^ (-(3/2) : ℝ))
private theorem EuclideanRoofExponential_tail_sum : Summable EuclideanRoofExponential_tail :=
  (Real.summable_nat_rpow.mpr (by norm_num : -(3/2 : ℝ) < -1)).comp_injective Nat.succ_injective

private theorem branch_exp_bound {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    p y n * Real.exp (|gaussRoofDifference (z y n)| / 2) ≤ 2 * Real.exp (EuclideanRoofExponential_K/2) * EuclideanRoofExponential_tail n := by
  let q : ℝ := (n+1 : ℕ)
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast Nat.succ_pos n
  have hp : 0 < q := by linarith
  have hc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1,hy.2.le⟩
  have hg : |gaussRoofDifference (z y n)| ≤ Real.log q + EuclideanRoofExponential_K := by
    have h0 : 0 ≤ Real.log (q+y) := Real.log_nonneg (by linarith [hy.1])
    have hlog : Real.log (q+y) ≤ Real.log 2 + Real.log q := by
      rw [← Real.log_mul (by norm_num) hp.ne']
      exact Real.log_le_log (by linarith [hy.1]) (by linarith [hy.2])
    have hz := abs_gaussRoofCorrector_le (z_mem hc n)
    have hy' := abs_gaussRoofCorrector_le hc
    rw [abs_le] at hz hy' ⊢
    simp only [gaussRoofDifference, branch_roof, z, gaussMap_gaussInverseBranch hy _ (Nat.succ_pos n)]
    change -(Real.log q + EuclideanRoofExponential_K) ≤ Real.log (q+y) - _ + _ - _ ∧ _ ≤ _
    dsimp only [EuclideanRoofExponential_K, z] at *
    constructor <;> linarith [gaussRoofMean_nonneg]
  have hratio : p y n ≤ 2/q^2 := by
    apply (gaussBranchRatio_le_two_div_digit_mul_succ (Nat.succ_pos n) hc).trans
    apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp)
    change q^2 ≤ q*(q+1)
    nlinarith
  have hexp : Real.exp (|gaussRoofDifference (z y n)| / 2) ≤ Real.exp (EuclideanRoofExponential_K/2) * q^(1/2 : ℝ) := by
    rw [Real.rpow_def_of_pos hp, ← Real.exp_add, Real.exp_le_exp]
    linarith
  apply (mul_le_mul hratio hexp (Real.exp_pos _).le (by positivity)).trans_eq
  change 2/q^2 * (Real.exp (EuclideanRoofExponential_K/2) * q^(1/2 : ℝ)) = 2 * Real.exp (EuclideanRoofExponential_K/2) * q^(-(3/2) : ℝ)
  rw [show -(3/2 : ℝ) = 1/2 - (2 : ℕ) by norm_num, Real.rpow_sub_natCast hp.ne']
  ring

private theorem exp_taylor {t : ℝ} (ht : |t| ≤ 1/4) (a : ℝ) :
    Real.exp (t*a) ≤ 1 + t*a + 64 * t^2 * Real.exp (|a|/2) := by
  let s := t*a
  have hs : |s| ≤ |a|/4 := by
    dsimp [s]; rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_right ht (abs_nonneg a)]
  have h1 : Real.exp s - 1 - s ≤ 2 * s^2 * Real.exp |s| := by
    by_cases h : |s| ≤ 1
    · have h' := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h)
      have he := Real.one_le_exp (abs_nonneg s)
      nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg s)]
    · have h' : 1 ≤ s^2 := by nlinarith [sq_abs s, sq_nonneg (|s|-1), abs_nonneg s]
      have he := Real.add_one_le_exp |s|
      have hse := Real.exp_le_exp.mpr (le_abs_self s)
      nlinarith [neg_le_abs s, mul_le_mul_of_nonneg_right h' (Real.exp_pos |s|).le]
  have ha := Real.quadratic_le_exp_of_nonneg (show 0 ≤ |a|/4 by positivity)
  have ha' : a^2 ≤ 32 * Real.exp (|a|/4) := by nlinarith [sq_abs a, abs_nonneg a]
  have hb := mul_le_mul ha' (Real.exp_le_exp.mpr hs) (Real.exp_pos _).le (by positivity)
  have he : Real.exp (|a|/4) * Real.exp (|a|/4) = Real.exp (|a|/2) := by rw [← Real.exp_add]; congr 1 <;> ring
  rw [mul_assoc, he] at hb
  dsimp only [s] at h1 hb
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg t)]

def gaussRoofBernsteinConstant : ℝ := 64 * (2 * Real.exp (EuclideanRoofExponential_K/2)) * ∑' n, EuclideanRoofExponential_tail n

theorem gaussRoofBernsteinConstant_nonneg : 0 ≤ gaussRoofBernsteinConstant := by
  unfold gaussRoofBernsteinConstant
  positivity [show 0 ≤ ∑' n, EuclideanRoofExponential_tail n from tsum_nonneg fun _ ↦ by positivity]

theorem gaussRoofDifference_conditional_mgf {y t : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (ht : |t| ≤ 1/4) :
    gaussTransferENN (fun x ↦ ENNReal.ofReal (Real.exp (t * gaussRoofDifference x))) y ≤
      ENNReal.ofReal (Real.exp (gaussRoofBernsteinConstant * t^2)) := by
  have hc : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1,hy.2.le⟩
  let D := fun n ↦ gaussRoofDifference (z y n)
  let A := 64 * t^2 * (2 * Real.exp (EuclideanRoofExponential_K/2))
  let major := fun n ↦ p y n + t * (p y n * D n) + A * EuclideanRoofExponential_tail n
  have hm : HasSum major (1 + t*0 + A * ∑' n, EuclideanRoofExponential_tail n) :=
    ((hasSum_gaussBranchRatio y hc).add ((hasSum_gaussRoofDifference hy).mul_left t)).add
      (EuclideanRoofExponential_tail_sum.hasSum.mul_left A)
  have hle (n : ℕ) : p y n * Real.exp (t*D n) ≤ major n := by
    have h := mul_le_mul_of_nonneg_left (exp_taylor ht (D n)) (p_pos hc n)
    have h' := mul_le_mul_of_nonneg_left (branch_exp_bound hy n) (show 0 ≤ 64*t^2 by positivity)
    change 64*t^2 * (p y n * Real.exp (|D n|/2)) ≤ _ at h'
    dsimp only [major, A]
    linarith only [h, h']
  have h0 (n : ℕ) : 0 ≤ p y n * Real.exp (t*D n) := mul_nonneg (p_pos hc n) (Real.exp_pos _).le
  have hs := Summable.of_nonneg_of_le h0 hle hm.summable
  calc
    _ = ENNReal.ofReal (∑' n, p y n * Real.exp (t*D n)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg h0 hs]
      exact tsum_congr fun n ↦ (ENNReal.ofReal_mul (p_pos hc n)).symm
    _ ≤ ENNReal.ofReal (1 + gaussRoofBernsteinConstant*t^2) := by
      apply ENNReal.ofReal_le_ofReal
      apply (hs.tsum_le_tsum hle hm.summable).trans_eq
      rw [hm.tsum_eq]
      unfold gaussRoofBernsteinConstant A
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (gaussRoofBernsteinConstant*t^2)])

end
end Erdos1002

end

-- Erdos1002.EuclideanRoofExponentialTail
section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Erdos1002
noncomputable section

private def difSum : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j+1, x => gaussRoofDifference x + difSum j (gaussMap x)

private theorem difSum_meas (j : ℕ) : Measurable (difSum j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih => exact measurable_gaussRoofDifference.add (ih.comp measurable_gaussMap)

private theorem difSum_eq (j : ℕ) (x : ℝ) : difSum j x =
    gaussRoofSum j x - j * gaussRoofMean + gaussRoofCorrector x - gaussRoofCorrector (gaussOrbit j x) := by
  induction j generalizing x with
  | zero => simp [difSum, gaussRoofSum, gaussOrbit_zero]
  | succ j ih =>
    rw [difSum, ih, gaussOrbit_succ_apply_right, gaussRoofSum, gaussRoofSum, Finset.sum_range_succ']
    simp only [← gaussOrbit_succ_apply_right, gaussOrbit_zero, Nat.cast_succ, gaussRoofDifference]
    ring

private abbrev ee (a : ℝ) := ENNReal.ofReal (Real.exp a)
private theorem ee_add (a b : ℝ) : ee (a+b) = ee a * ee b := by
  rw [ee, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos a).le]
private theorem ee_mono {a b : ℝ} (h : a ≤ b) : ee a ≤ ee b :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

private theorem mgf_dif (j : ℕ) {t : ℝ} (ht : |t| ≤ 1/4) :
    (∫⁻ x, ee (t*difSum j x) ∂gaussMeasure) ≤ ee (j*gaussRoofBernsteinConstant*t^2) := by
  have hm (k : ℕ) : Measurable (fun x ↦ ee (t*difSum k x)) :=
    (measurable_const.mul (difSum_meas k)).exp.ennreal_ofReal
  induction j with
  | zero => simp [difSum, ee]
  | succ j ih =>
    let A := ee (gaussRoofBernsteinConstant*t^2)
    let f := fun x ↦ ee (t*gaussRoofDifference x)
    let h := fun x ↦ ee (t*difSum j x)
    calc
      _ = ∫⁻ y, gaussTransferENN (fun x ↦ ee (t*difSum (j+1) x)) y ∂gaussMeasure :=
        (lintegral_gaussTransferENN (hm (j+1))).symm
      _ ≤ ∫⁻ y, A * h y ∂gaussMeasure := by
        apply lintegral_mono_ae
        filter_upwards [gaussMeasure_Ico_ae] with y hy
        calc
          _ = gaussTransferENN f y * h y := by
            unfold gaussTransferENN
            rw [← ENNReal.tsum_mul_right]
            apply tsum_congr
            intro n
            simp only [difSum, mul_add, ee_add, gaussMap_gaussInverseBranch hy _ (Nat.succ_pos n), f, h, mul_assoc]
          _ ≤ _ := mul_le_mul_left (gaussRoofDifference_conditional_mgf hy ht) _
      _ = A * ∫⁻ y, h y ∂gaussMeasure := lintegral_const_mul _ (hm j)
      _ ≤ A * ee (j*gaussRoofBernsteinConstant*t^2) := mul_le_mul_right ih _
      _ = _ := by rw [show ((j+1 : ℕ) : ℝ)*gaussRoofBernsteinConstant*t^2 =
                    gaussRoofBernsteinConstant*t^2 + j*gaussRoofBernsteinConstant*t^2 by push_cast; ring, ee_add]

private abbrev S (j : ℕ) (x : ℝ) := gaussRoofSum j x - j*gaussRoofMean
private theorem measS (j : ℕ) : Measurable (S j) :=
  (Finset.measurable_fun_sum _ fun i _ ↦ Real.measurable_log.neg.comp (measurable_gaussOrbit i)).sub_const _

theorem gaussRoofSum_centered_mgf (j : ℕ) {t : ℝ} (ht : |t| ≤ 1/4) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t * (gaussRoofSum j x - j * gaussRoofMean))) ∂gaussMeasure) ≤
      ENNReal.ofReal (Real.exp (2 * |t| * gaussRoofCorrectorBound + j*gaussRoofBernsteinConstant*t^2)) := by
  let a := 2 * |t| * gaussRoofCorrectorBound
  have hunit : ∀ᵐ x ∂gaussMeasure, gaussOrbit j x ∈ Ioc (0 : ℝ) 1 :=
    (measurePreserving_gaussOrbit j).quasiMeasurePreserving.ae gaussMeasure_unit_ae
  calc
    _ ≤ ∫⁻ x, ee a * ee (t*difSum j x) ∂gaussMeasure := by
      apply lintegral_mono_ae
      filter_upwards [gaussMeasure_unit_ae, hunit] with x hx hj
      rw [← ee_add]
      apply ee_mono
      rw [difSum_eq]
      have h0 := abs_gaussRoofCorrector_le (y := x) ⟨hx.1.le,hx.2⟩
      have h1 := abs_gaussRoofCorrector_le (y := gaussOrbit j x) ⟨hj.1.le,hj.2⟩
      have h : |gaussRoofCorrector (gaussOrbit j x)-gaussRoofCorrector x| ≤
          gaussRoofCorrectorBound + gaussRoofCorrectorBound := by grind [abs_le.mp h0, abs_le.mp h1, abs_le]
      have he := le_abs_self (t*(gaussRoofCorrector (gaussOrbit j x)-gaussRoofCorrector x))
      rw [abs_mul] at he
      replace he := he.trans (mul_le_mul_of_nonneg_left h (abs_nonneg t))
      dsimp only [a]
      linarith only [he]
    _ = ee a * ∫⁻ x, ee (t*difSum j x) ∂gaussMeasure :=
      lintegral_const_mul _ (measurable_const.mul (difSum_meas j)).exp.ennreal_ofReal
    _ ≤ _ := by apply le_trans (mul_le_mul_right (mgf_dif j ht) (ee a)); exact (ee_add ..).symm.le

private theorem one_sided (j : ℕ) {t v : ℝ} (ht : |t| ≤ 1/4) :
    gaussMeasure.real {x | v ≤ t*S j x} ≤
      Real.exp (2 * |t| * gaussRoofCorrectorBound + j*gaussRoofBernsteinConstant*t^2 - v) := by
  have hm : Measurable (fun x ↦ ee (t*S j x)) := (measurable_const.mul (measS j)).exp.ennreal_ofReal
  have h := (mul_meas_ge_le_lintegral (μ := gaussMeasure) hm (ee v)).trans (gaussRoofSum_centered_mgf j ht)
  have hset : {x | ee v ≤ ee (t*S j x)} = {x | v ≤ t*S j x} := by
    ext x
    simp [ee, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le]
  rw [hset] at h
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simp only [ee, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  simpa [measureReal_def, mul_comm] using hr

theorem gaussRoofSum_chernoff (j : ℕ) (u : ℝ) {t : ℝ} (h0 : 0 < t) (ht : t ≤ 1/4) :
    gaussMeasure.real {x | u ≤ |gaussRoofSum j x-j*gaussRoofMean|} ≤
      2*Real.exp (2*t*gaussRoofCorrectorBound + j*gaussRoofBernsteinConstant*t^2 - t*u) := by
  have hpos := one_sided (v := t*u) j (show |t| ≤ 1/4 by rwa [abs_of_pos h0])
  have hneg := one_sided (v := t*u) j (show |-t| ≤ 1/4 by rwa [abs_neg, abs_of_pos h0])
  rw [abs_of_pos h0] at hpos
  rw [abs_neg, abs_of_pos h0, neg_sq] at hneg
  apply (measureReal_mono (μ := gaussMeasure) (s₂ := {x | t*u ≤ t*S j x} ∪ {x | t*u ≤ -t*S j x}) ?_).trans
  · exact (measureReal_union_le ..).trans ((add_le_add hpos hneg).trans_eq (by ring))
  · intro x hx
    change u ≤ |S j x| at hx
    rcases le_abs.mp hx with h | h
    · exact Or.inl (mul_le_mul_of_nonneg_left h h0.le)
    · right; change t*u ≤ -t*S j x; nlinarith [mul_le_mul_of_nonneg_left h h0.le]

theorem gaussRoofSum_bernstein (j : ℕ) {u : ℝ} (hu : 0 < u) :
    gaussMeasure.real {x | u ≤ |gaussRoofSum j x-j*gaussRoofMean|} ≤
      2 * Real.exp (gaussRoofCorrectorBound/2 -
        min (u/8) (u^2 / (4*(gaussRoofBernsteinConstant+1)*(j+1)))) := by
  let V : ℝ := (gaussRoofBernsteinConstant+1)*(j+1)
  have hc := gaussRoofBernsteinConstant_nonneg
  have hV : 0 < V := by dsimp [V]; positivity
  let t := min (1/4 : ℝ) (u/(2*V))
  have h0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht : t ≤ 1/4 := min_le_left ..
  apply (gaussRoofSum_chernoff j u h0 ht).trans
  gcongr 2 * Real.exp ?_
  have hv : j * gaussRoofBernsteinConstant ≤ V := by dsimp [V]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have htu : t*(2*V) ≤ u := (le_div_iff₀ (by positivity)).mp (min_le_right .. : t ≤ u/(2*V))
  have hcost : j*gaussRoofBernsteinConstant*t^2 ≤ t*u/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg t), mul_le_mul_of_nonneg_left htu h0.le]
  have hlim : t*u/2 = min (u/8) (u^2/(4*(gaussRoofBernsteinConstant+1)*(j+1))) := by
    change min _ _ * u / 2 = _
    rw [mul_div_assoc, min_mul_of_nonneg _ _ (by positivity : 0 ≤ u/2)]
    unfold V
    congr 1 <;> field_simp <;> ring
  rw [← hlim]
  nlinarith [mul_le_mul_of_nonneg_right ht gaussRoofCorrectorBound_nonneg]

end
end Erdos1002

end

-- Erdos1002.EuclideanRoofExponentialModerate
section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Erdos1002
noncomputable section

private abbrev roofEvent (j : ℕ) (u : ℝ) : Set ℝ :=
  {x | u ≤ |gaussRoofSum j x - j*gaussRoofMean|}

private theorem measurable_roofEvent (j : ℕ) (u : ℝ) : MeasurableSet (roofEvent j u) := by
  apply measurableSet_le measurable_const
  apply Measurable.abs
  apply Measurable.sub_const
  exact Finset.measurable_fun_sum _ fun i _ ↦ Real.measurable_log.neg.comp (measurable_gaussOrbit i)

theorem gaussRoofSum_moderate_exp {A d : ℝ} (hA : 0 < A) (hd : 0 < d) :
    ∃ b : ℝ, 0 < b ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ (j : ℕ), (j : ℝ) ≤ A*L →
      gaussMeasure.real (roofEvent j (d * L^(3/4 : ℝ))) ≤
        2 * Real.exp (gaussRoofCorrectorBound/2 - b * L^(1/2 : ℝ)) := by
  let V := 4*(gaussRoofBernsteinConstant+1)*(A+1)
  have hC := gaussRoofBernsteinConstant_nonneg
  have hV : 0 < V := by dsimp [V]; positivity
  let b := min (d/8) (d^2/V)
  refine ⟨b, lt_min (by positivity) (by positivity), ?_⟩
  intro L hL j hj
  have hp : 0 < L := by linarith
  have hhalf : 0 ≤ L^(1/2 : ℝ) := Real.rpow_nonneg hp.le _
  have hthree : 0 < L^(3/4 : ℝ) := Real.rpow_pos_of_pos hp _
  apply (gaussRoofSum_bernstein j (mul_pos hd hthree)).trans
  gcongr 2 * Real.exp (_ - ?_)
  apply le_min
  · calc
      b*L^(1/2 : ℝ) ≤ (d/8)*L^(3/4 : ℝ) := mul_le_mul (min_le_left ..)
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) hhalf (by positivity)
      _ = _ := by ring
  · have hden : 0 < 4*(gaussRoofBernsteinConstant+1)*(j+1 : ℝ) := by positivity
    have hden' : 4*(gaussRoofBernsteinConstant+1)*(j+1 : ℝ) ≤ V*L := by
      have hj' : (j+1 : ℝ) ≤ (A+1)*L := by linarith
      dsimp [V]
      nlinarith [mul_le_mul_of_nonneg_left hj' (show 0 ≤ 4*(gaussRoofBernsteinConstant+1) by positivity)]
    have he : (L^(3/4 : ℝ))^2 = L^(1/2 : ℝ)*L := by
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add_one hp.ne']
      norm_num
    calc
      _ ≤ (d^2/V)*L^(1/2 : ℝ) := mul_le_mul_of_nonneg_right (min_le_right ..) hhalf
      _ = (d*L^(3/4 : ℝ))^2 / (V*L) := by rw [mul_pow, he]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hden hden'

theorem gaussRoofSum_moderate_all_powers {A d : ℝ} (hA : 0 < A) (hd : 0 < d) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ (j : ℕ), (j : ℝ) ≤ A*L →
      let E := {x | d * L^(3/4 : ℝ) ≤ |gaussRoofSum j x - j*gaussRoofMean|}
      gaussMeasure.real E ≤ C/L^m ∧ uniform01Measure.real E ≤ (2*Real.log 2)*C/L^m := by
  obtain ⟨b,hb,h⟩ := gaussRoofSum_moderate_exp hA hd
  let C := 2 * Real.exp (gaussRoofCorrectorBound/2) * ((2*m).factorial : ℝ) / b^(2*m)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro L hL j hj
  have hp : 0 < L := by linarith
  have hhalf : 0 < L^(1/2 : ℝ) := Real.rpow_pos_of_pos hp _
  have he := Real.pow_div_factorial_le_exp _ (mul_pos hb hhalf).le (2*m)
  have hid : (L^(1/2 : ℝ))^(2*m) = L^m := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [mul_pow, hid] at he
  have hfac : 0 < ((2*m).factorial : ℝ) := by positivity
  have hpow := (div_le_iff₀ hfac).mp he
  have hdv : (1 : ℝ) / Real.exp (b*L^(1/2 : ℝ)) ≤ ((2*m).factorial : ℝ)/(b^(2*m)*L^m) := by
    rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith only [hpow]
  have hG : gaussMeasure.real (roofEvent j (d*L^(3/4 : ℝ))) ≤ C/L^m := by
    apply (h hL j hj).trans
    rw [Real.exp_sub]
    calc
      _ = (2 * Real.exp (gaussRoofCorrectorBound/2)) * (1 / Real.exp (b*L^(1/2 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdv (by positivity)
      _ = C/L^m := by dsimp [C]; ring
  refine ⟨hG, ?_⟩
  exact (uniform01MeasureReal_le_gaussMeasureReal (measurable_roofEvent j _)).trans
    ((mul_le_mul_of_nonneg_left hG (show 0 ≤ 2*Real.log 2 by positivity)).trans_eq (by ring))

theorem gaussRoofSum_moderate_maximal_log {A d : ℝ} (hA : 0 < A) (hd : 0 < d) (m : ℕ)
    {μ : Measure ℝ} (hμ : μ = gaussMeasure ∨ μ = uniform01Measure) :
    Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ))^m * μ.real
      {x | ∃ j : ℕ, (j : ℝ) ≤ A * Real.log N ∧
        d * (Real.log N)^(3/4 : ℝ) ≤ |gaussRoofSum j x - j*gaussRoofMean|}) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := gaussRoofSum_moderate_all_powers hA hd (m+2)
  let B := (1 + 2*Real.log 2)*C
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let L (N : ℕ) := Real.log (N : ℝ)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  letI : IsFiniteMeasure μ := by rcases hμ with rfl | rfl <;> infer_instance
  apply squeeze_zero' _ _ (hL.const_div_atTop ((A+1)*B))
  · filter_upwards [hL.eventually_ge_atTop 1] with N hN
    exact mul_nonneg (pow_nonneg (by change 0 ≤ L N; linarith) _) measureReal_nonneg
  · filter_upwards [hL.eventually_ge_atTop 1] with N hN
    let l := L N
    have hl : 1 ≤ l := hN
    have hp : 0 < l := by linarith
    let J := ⌊A*l⌋₊
    let E (j : ℕ) := roofEvent j (d*l^(3/4 : ℝ))
    have hcard : (J : ℝ) + 1 ≤ (A+1)*l := by
      have hj := Nat.floor_le (mul_pos hA hp).le
      change (J : ℝ) ≤ A*l at hj
      linarith
    have hstep (j : ℕ) (hj : j ∈ Finset.range (J+1)) : μ.real (E j) ≤ B/l^(m+2) := by
      have hj' : j ≤ J := by simpa using hj
      have hj'' := (Nat.cast_le.mpr hj' : (j : ℝ) ≤ J).trans (Nat.floor_le (mul_pos hA hp).le)
      obtain ⟨hg,hu⟩ := h hl j hj''
      rcases hμ with rfl | rfl
      · apply hg.trans
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp [B]
        nlinarith [mul_nonneg (show 0 ≤ 2*Real.log 2 by positivity) hC.le]
      · apply hu.trans
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp [B]
        linarith
    have hm : μ.real {x | ∃ j : ℕ, (j : ℝ) ≤ A*l ∧ x ∈ E j} ≤
        ((A+1)*l) * (B/l^(m+2)) := by
      apply (measureReal_mono (μ := μ) (s₂ := ⋃ j ∈ Finset.range (J+1), E j) ?_ (measure_ne_top _ _)).trans
      · apply (measureReal_biUnion_finset_le _ _).trans
        apply (Finset.sum_le_sum hstep).trans
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
        exact mul_le_mul_of_nonneg_right hcard (div_nonneg hB (by positivity))
      · rintro x ⟨j,hj,hx⟩
        exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hj)), hx⟩
    apply (mul_le_mul_of_nonneg_left hm (pow_nonneg hp.le m)).trans_eq
    change l^m * ((A+1)*l*(B/l^(m+2))) = (A+1)*B/l
    rw [pow_add]
    field_simp

end
end Erdos1002

end

-- Erdos1002.EuclideanRoofExponentialDenominator
section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Erdos1002
noncomputable section

theorem uniform01_bulk_denominator_tail_le (D m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ j ∈ euclideanBulkIndices N,
      uniform01Measure.real {x | (N : ℝ)/(Real.log N)^D ≤ (gaussPrefixDenominator j x : ℝ)} ≤
        1/(Real.log N)^m := by
  let M := gaussRoofMean
  have hM : 0 < M := gaussRoofMean_pos
  let d := M/2
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨C,hC,h⟩ := gaussRoofSum_moderate_all_powers (inv_pos.mpr hM) hd (m+1)
  let L (N : ℕ) := Real.log (N : ℝ)
  let R (N : ℕ) := (L N)^(3/4 : ℝ)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hR : Tendsto R atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (3/4 : ℝ))).comp hL
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3/4)).tendsto_div_nhds_zero.comp hL
  have hz : Tendsto (fun N ↦ (D : ℝ) * (Real.log (L N)/R N) + Real.log 2/R N) atTop (𝓝 0) := by
    simpa using (hlog.const_mul (D : ℝ)).add (hR.const_div_atTop (Real.log 2))
  filter_upwards [eventually_ge_atTop 1, hL.eventually_ge_atTop 1,
    hL.eventually_ge_atTop ((2*Real.log 2)*C), hz.eventually_le_const hd] with N hN hL1 hLC hsmall
  intro j hj
  have hLN : 0 < L N := by linarith
  have hRN : 0 < R N := Real.rpow_pos_of_pos hLN _
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsmall' : D * Real.log (L N) + Real.log 2 ≤ d * R N := by
    apply (div_le_iff₀ hRN).mp
    convert hsmall using 1
    ring
  have hjtop := (Finset.mem_Ico.mp hj).2
  change j < ⌊L N / M⌋₊ - euclideanTrimDepth N at hjtop
  have hnat : j + euclideanTrimDepth N ≤ ⌊L N / M⌋₊ := by omega
  have hj' := (Nat.cast_le.mpr hnat : ((j + euclideanTrimDepth N : ℕ) : ℝ) ≤ _).trans
    (Nat.floor_le (div_nonneg hLN.le hM.le))
  push_cast at hj'
  have htrim : R N ≤ euclideanTrimDepth N := Nat.le_ceil _
  have hjR : ((j : ℝ) + R N)*M ≤ L N := (le_div_iff₀ hM).mp (by linarith)
  have hjL : (j : ℝ) ≤ M⁻¹ * L N := by rw [mul_comm, ← div_eq_mul_inv]; linarith
  have hprob := (h hL1 j hjL).2
  have hunit : ∀ᵐ x ∂uniform01Measure, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hirr : ∀ᵐ x ∂uniform01Measure, Irrational x := by
    change ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), x ∉ range ((↑) : ℚ → ℝ)
    exact (countable_range ((↑) : ℚ → ℝ)).ae_notMem _
  apply (ENNReal.toReal_mono (measure_ne_top uniform01Measure _) (measure_mono_ae (t :=
    {x | d * R N ≤ |gaussRoofSum j x - j*M|}) ?_)).trans
  · apply hprob.trans
    change (2*Real.log 2)*C/(L N)^(m+1) ≤ 1/(L N)^m
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hLC (pow_nonneg hLN.le m)]
  · filter_upwards [hunit, hirr] with x hx hi
    intro he
    change (N : ℝ)/(L N)^D ≤ (gaussPrefixDenominator j x : ℝ) at he
    have hlogq := Real.log_le_log (div_pos hNp (pow_pos hLN _)) he
    rw [Real.log_div hNp.ne' (pow_ne_zero _ hLN.ne'), Real.log_pow] at hlogq
    change L N - D*Real.log (L N) ≤ _ at hlogq
    have hroof := abs_le.mp (abs_gaussRoofSum_sub_log_gaussPrefixDenominator_le_log_two
      (n := j) hx (fun k ↦ (irrational_gaussOrbit hi k).ne_zero))
    change d * R N ≤ |gaussRoofSum j x - j*M|
    apply le_trans _ (le_abs_self _)
    dsimp only [d] at hsmall' ⊢
    linarith [hroof.1]

theorem uniform01_bulk_denominator_tail (D m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ j ∈ euclideanBulkIndices N,
      uniform01Measure.real {x | (N : ℝ)/(Real.log N)^D < (gaussPrefixDenominator j x : ℝ)} ≤
        1/(Real.log N)^m := by
  filter_upwards [uniform01_bulk_denominator_tail_le D m] with N hN
  intro j hj
  refine le_trans (measureReal_mono (μ := uniform01Measure) ?_) (hN j hj)
  intro x hx
  exact (show (N : ℝ)/(Real.log N)^D < (gaussPrefixDenominator j x : ℝ) from hx).le

end
end Erdos1002

end

-- Erdos1002.EuclideanSmallPhaseVariance
section

open MeasureTheory Set Filter Finset
open scoped BigOperators ComplexConjugate Topology

namespace Erdos1002
noncomputable section

private abbrev EuclideanSmallPhaseVariance_μ := uniform01Measure
private abbrev phase := euclideanSmallPhase
private abbrev dig := euclideanSmallDigit
private abbrev sg (j : ℕ) := (-1 : ℂ)^j
private def block (N : ℕ) (S : Finset ℕ) (D : ℝ) (v : ℤ) (x : ℝ) : ℂ :=
  ∑ j ∈ S, sg j * phase N j D v x

private theorem conj_phase (N j : ℕ) (D : ℝ) (v : ℤ) (x : ℝ) :
    conj (phase N j D v x) = phase N j D (-v) x := by
  simp only [phase,euclideanSmallPhase,paperExp,map_mul,Complex.conj_ofReal,← Complex.exp_conj,
    Complex.conj_I,Int.cast_neg,neg_mul,Complex.ofReal_neg]
  congr 2; norm_num <;> exact Or.inl (map_ofNat _ _)

private def width (v : ℤ) : ℕ := 2 * (Nat.log 2 (2*v.natAbs) + 1)

private theorem gap {j k : ℕ} {v : ℤ} (h : width v ≤ k-j) : 2*v.natAbs ≤ 2^((k-j)/2) := by
  apply (Nat.lt_pow_succ_log_self Nat.one_lt_two (2*v.natAbs)).le.trans
  apply Nat.pow_le_pow_right (by decide); unfold width at h; omega

private theorem width_le (v : ℤ) : (width v : ℝ) ≤ 4+(2/Real.log 2)*Real.log ((v.natAbs+1 : ℕ) : ℝ) := by
  have hlog := Real.natLog_le_logb (2*v.natAbs) 2
  rw [Real.logb] at hlog
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h : v.natAbs = 0
  · norm_num [width,h]
  have hv : 0 < (v.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have h' : Real.log (2*(v.natAbs : ℝ)) = Real.log 2 + Real.log (v.natAbs : ℝ) := Real.log_mul (by norm_num) hv.ne'
  push_cast at hlog ⊢
  rw [h'] at hlog
  have hh := Real.log_le_log hv (show (v.natAbs : ℝ) ≤ v.natAbs+1 by linarith)
  unfold width; push_cast
  field_simp [h2.ne'] at hlog ⊢; nlinarith

private theorem variance_block (N : ℕ) (S : Finset ℕ) {D A B E : ℝ} (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (v : ℤ) (hv : v ≠ 0)
    (diag : ∀ j ∈ S, (∫ x, dig D j x ^ 2 ∂EuclideanSmallPhaseVariance_μ) ≤ A)
    (near : ∀ j ∈ S, ∀ k ∈ S, j < k → (∫ x, dig D j x * dig D k x ∂EuclideanSmallPhaseVariance_μ) ≤ B)
    (far : ∀ j ∈ S, ∀ k ∈ S, j ≤ k → width v ≤ k-j →
      ‖∫ x, phase N j D v x * phase N k D (-v) x ∂EuclideanSmallPhaseVariance_μ‖ ≤ E) :
    (∫ x, ‖block N S D v x‖^2 ∂EuclideanSmallPhaseVariance_μ) ≤ S.card * (A + (2*width v+1 : ℕ)*B + S.card*E) := by
  classical
  let f := fun j x ↦ sg j * phase N j D v x
  let p := fun j k x ↦ f j x * conj (f k x)
  have hf (j x) : ‖f j x‖ = dig D j x := by simp [f,sg,norm_mul,euclideanSmallPhase_norm hD]
  have hp (j k x) : ‖p j k x‖ = dig D j x * dig D k x := by simp [p,norm_mul,hf]
  have hi (j k) : Integrable (p j k) EuclideanSmallPhaseVariance_μ := by
    have hm (j : ℕ) : Measurable (f j) := measurable_const.mul (measurable_euclideanSmallPhase ..)
    apply Integrable.of_bound ((hm j).mul (Complex.continuous_conj.measurable.comp (hm k))).aestronglyMeasurable (D*D)
    exact .of_forall fun x ↦ (hp j k x).le.trans (mul_le_mul (euclideanSmallDigit_bounds hD _ _).2 (euclideanSmallDigit_bounds hD _ _).2 (euclideanSmallDigit_bounds hD _ _).1 hD)
  let c := fun j k ↦ (∫ x, p j k x ∂EuclideanSmallPhaseVariance_μ).re
  have cr (j k) : (∫ x, (p j k x).re ∂EuclideanSmallPhaseVariance_μ) = c j k := integral_re (hi j k)
  have cs (j k) : c j k = c k j := by
    rw [← cr,← cr]; apply integral_congr_ae; filter_upwards with x; simp [p,Complex.mul_re]; ring
  have boundnear (j k) : c j k ≤ ∫ x, dig D j x * dig D k x ∂EuclideanSmallPhaseVariance_μ := by
    apply (Complex.re_le_norm _).trans; apply (norm_integral_le_integral_norm _).trans_eq; simp only [hp]
  have boundfar {j k} (hj : j ∈ S) (hk : k ∈ S) (hjk : j ≤ k) (hgap : width v ≤ k-j) : c j k ≤ E := by
    apply (Complex.re_le_norm _).trans
    have he : (fun x ↦ p j k x) = fun x ↦ (sg j * conj (sg k)) * (phase N j D v x * phase N k D (-v) x) := by
      funext x; simp only [p,f,map_mul,conj_phase]; ring
    rw [he,integral_const_mul,norm_mul]; simpa [sg,norm_mul] using far j hj k hk hjk hgap
  have sqsum (x : ℝ) : ‖block N S D v x‖^2 = ∑ j ∈ S, ∑ k ∈ S, (p j k x).re := by
    have h := congrArg Complex.re (Complex.mul_conj' (block N S D v x))
    simpa only [block,p,f,map_sum,Finset.sum_mul_sum,Complex.re_sum,← Complex.ofReal_pow,Complex.ofReal_re] using h.symm
  have he : (∫ x, ‖block N S D v x‖^2 ∂EuclideanSmallPhaseVariance_μ) = ∑ j ∈ S, ∑ k ∈ S, c j k := by
    simp_rw [sqsum]
    have hir (j k) : Integrable (fun x ↦ (p j k x).re) EuclideanSmallPhaseVariance_μ := (hi j k).re
    rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum S (fun k _ ↦ hir j k))]
    apply sum_congr rfl; intro j hj
    rw [integral_finsetSum _ (fun k _ ↦ hir j k)]
    exact sum_congr rfl fun k _ ↦ cr j k
  rw [he]
  ·
    apply le_trans (Finset.sum_le_sum (g := fun _ : ℕ ↦ A+(2*width v+1 : ℕ)*B+S.card*E) ?_)
    · simp <;> ring_nf <;> rfl
    intro j hj
    let I := Finset.Icc (j-width v) (j+width v)
    have hcard : (S.filter (· ∈ I)).card ≤ 2*width v+1 := by
      apply (Finset.card_le_card (show S.filter (· ∈ I) ⊆ I from fun _ h ↦ (mem_filter.mp h).2)).trans
      simp only [I,Nat.card_Icc]; omega
    calc
      _ ≤ ∑ k ∈ S, ((if k=j then A else 0) + (if k ∈ I then B else 0) + E) := by
        apply sum_le_sum; intro k hk
        by_cases he : k=j
        · subst k; have h := boundnear j j; simp_rw [← sq] at h
          simp only [ite_true]; exact (h.trans (diag j hj)).trans (by split <;> linarith)
        · simp only [ite_eq_right he,zero_add]
          by_cases hI : k ∈ I
          · rw [ite_eq_left hI]
            rcases lt_or_gt_of_ne he with h|h
            · rw [cs]; linarith [boundnear k j,near k hk j hj h]
            · linarith [boundnear j k,near j hj k hk h]
          · rw [ite_eq_right hI,zero_add]; simp only [I,Finset.mem_Icc,not_and_or,not_le] at hI
            rcases hI with h|h
            · rw [cs]; exact boundfar hk hj (by omega) (by omega)
            · exact boundfar hj hk (by omega) (by omega)
      _ ≤ _ := by
        simp only [sum_add_distrib,sum_ite_eq',if_pos hj,← sum_filter,sum_const,nsmul_eq_mul]
        gcongr

def euclideanSmallCenteredSum (N : ℕ) (S : Finset ℕ) (D : ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ S, (-1 : ℝ)^j * dig D j x * (bernoulliMark (euclideanHeight N x (j+1)) - 1/12)

private def coeff (v : ℤ) : ℂ := if v=0 then 0 else bernoulliMarkFourierCoefficient v
private abbrev mass := windowCarrierMassConstant
private abbrev logMass := windowCarrierLogMomentConstant
private abbrev EuclideanSmallPhaseVariance_weight := bernoulliCarrierMajorant

private theorem coeff_bound (v : ℤ) : ‖coeff v‖ ≤ EuclideanSmallPhaseVariance_weight v := by
  by_cases h : v=0
  · simpa only [coeff,ite_eq_left h,norm_zero] using bernoulliCarrierMajorant_nonneg v
  · simpa only [coeff,ite_eq_right h] using norm_bernoulliMarkFourierCoefficient_le_majorant v

private theorem expansion (N : ℕ) (S : Finset ℕ) (D : ℝ) (x : ℝ) :
    HasSum (fun v ↦ coeff v * block N S D v x) (euclideanSmallCenteredSum N S D x : ℂ) := by
  have base (t : ℝ) : HasSum (fun v ↦ coeff v * paperExp ((v : ℝ)*t)) ((bernoulliMark t : ℂ)-1/12) := by
    apply ((hasSum_bernoulliMark_pointwiseFourier t).sub (hasSum_ite_eq (0 : ℤ) (1/12 : ℂ))).congr_fun
    intro v; by_cases h : v=0
    · subst v; simp [coeff,bernoulliMarkFourierCoefficient,paperExp]
    · simp [coeff,h]
  have h (j : ℕ) := (base (euclideanHeight N x (j+1))).mul_left (sg j * (dig D j x : ℂ))
  have hs := hasSum_sum (s := S) (fun j _ ↦ h j)
  convert hs using 1
  · funext v; rw [block,Finset.mul_sum]; apply sum_congr rfl; intro j hj
    unfold phase euclideanSmallPhase euclideanHeight; ring
  · simp only [euclideanSmallCenteredSum,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat]

private theorem block_meas (N : ℕ) (S : Finset ℕ) (D : ℝ) (v : ℤ) : Measurable (block N S D v) :=
  Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.mul (measurable_euclideanSmallPhase ..)

private theorem block_norm (N : ℕ) (S : Finset ℕ) {D : ℝ} (hD : 0 ≤ D) (v : ℤ) (x : ℝ) :
    ‖block N S D v x‖ ≤ S.card * D := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ S, D := sum_le_sum fun j _ ↦ by simpa [sg,euclideanSmallPhase_norm hD] using (euclideanSmallDigit_bounds hD j x).2
    _ = _ := by simp

theorem euclideanSmallCenteredSum_variance_le (N : ℕ) (S : Finset ℕ) {D τ A B P : ℝ}
    (hD : 0 ≤ D) (hτ : 0 < τ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (diag : ∀ j ∈ S, (∫ x, dig D j x ^ 2 ∂EuclideanSmallPhaseVariance_μ) ≤ A)
    (near : ∀ j ∈ S, ∀ k ∈ S, j < k → (∫ x, dig D j x * dig D k x ∂EuclideanSmallPhaseVariance_μ) ≤ B)
    (tail : ∀ k ∈ S, EuclideanSmallPhaseVariance_μ.real {x | τ*N < (gaussPrefixDenominator k x : ℝ)} ≤ P) :
    let E := D^2*((2/Real.pi)*(2*(1+D)^2*τ)+P)
    (∫ x, euclideanSmallCenteredSum N S D x ^ 2 ∂EuclideanSmallPhaseVariance_μ) ≤
      mass * S.card * (mass*(A+9*B+S.card*E) + (4/Real.log 2)*logMass*B) := by
  classical
  intro E
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hm := windowCarrierMassConstant_nonneg
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let U := (S.card : ℝ)*D
  have hU : 0 ≤ U := mul_nonneg (Nat.cast_nonneg _) hD
  let t := fun (V : Finset ℤ) x ↦ ∑ v ∈ V, coeff v * block N S D v x
  have ht (V : Finset ℤ) : Measurable (t V) := Finset.measurable_fun_sum _ fun v _ ↦ measurable_const.mul (block_meas ..)
  have hmV (V : Finset ℤ) : ∑ v ∈ V, ‖coeff v‖ ≤ mass := (sum_le_sum fun v _ ↦ coeff_bound v).trans (sum_bernoulliCarrierMajorant_le V)
  have htU (V x) : ‖t V x‖ ≤ mass*U := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ v ∈ V, ‖coeff v‖ * U := sum_le_sum fun v _ ↦ by rw [norm_mul]; gcongr; exact block_norm N S hD v x
      _ = _ := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hmV V) hU
  have lim : Tendsto (fun V ↦ ∫ x, ‖t V x‖^2 ∂EuclideanSmallPhaseVariance_μ) atTop (𝓝 (∫ x, euclideanSmallCenteredSum N S D x ^ 2 ∂EuclideanSmallPhaseVariance_μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (mass*U)^2)
    · exact .of_forall fun V ↦ ((ht V).norm.pow_const 2).aestronglyMeasurable
    · exact .of_forall fun V ↦ .of_forall fun x ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (htU V x) _
    · exact integrable_const _
    · apply Eventually.of_forall; intro x
      dsimp only [t]
      simpa only [SummationFilter.unconditional_filter,Complex.norm_real,Real.norm_eq_abs,sq_abs] using ((expansion N S D x).norm.pow 2)
  apply le_of_tendsto lim
  apply Eventually.of_forall; intro V
  let r := fun v : ℤ ↦ Real.log ((v.natAbs+1 : ℕ) : ℝ)
  let Z := A+9*B+S.card*E
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hi (v : ℤ) : Integrable (fun x ↦ ‖block N S D v x‖^2) EuclideanSmallPhaseVariance_μ := by
    apply Integrable.of_bound ((block_meas ..).norm.pow_const 2).aestronglyMeasurable (U^2)
    exact .of_forall fun x ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (block_norm N S hD v x) _
  have hi' (v : ℤ) := (hi v).const_mul ‖coeff v‖
  have hti : Integrable (fun x ↦ ‖t V x‖^2) EuclideanSmallPhaseVariance_μ := by
    apply Integrable.of_bound ((ht V).norm.pow_const 2).aestronglyMeasurable ((mass*U)^2)
    exact .of_forall fun x ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (htU V x) _
  have hb (v : ℤ) : ‖coeff v‖ * (∫ x, ‖block N S D v x‖^2 ∂EuclideanSmallPhaseVariance_μ) ≤
      S.card*(EuclideanSmallPhaseVariance_weight v*Z + (4/Real.log 2)*(EuclideanSmallPhaseVariance_weight v*r v)*B) := by
    have hr : 0 ≤ r v := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 v.natAbs)
    by_cases hv : v=0
    · rw [coeff,ite_eq_left hv,norm_zero,zero_mul]; have := bernoulliCarrierMajorant_nonneg v; positivity
    have h := variance_block N S hD hA hB hE v hv diag near (by
      intro j hj k hk hjk hgap
      apply (euclideanSmallPhase_pair_integral_le hjk hD hτ v (-v) (neg_ne_zero.mpr hv) (gap hgap)).trans
      dsimp [E]; gcongr; exact tail k hk)
    have hw := width_le v
    have hu : ((2*width v+1 : ℕ) : ℝ) ≤ 9+(4/Real.log 2)*r v := by
      push_cast; dsimp only [r]; rw [show 4/Real.log 2 = 2*(2/Real.log 2) by ring]; linarith
    calc
      _ ≤ EuclideanSmallPhaseVariance_weight v * (S.card * (A + (2*width v+1 : ℕ)*B + S.card*E)) :=
        mul_le_mul (coeff_bound v) h (integral_nonneg fun _ ↦ sq_nonneg _) (bernoulliCarrierMajorant_nonneg v)
      _ ≤ EuclideanSmallPhaseVariance_weight v * (S.card * (A + (9+(4/Real.log 2)*r v)*B + S.card*E)) := by
        have := bernoulliCarrierMajorant_nonneg v; gcongr
      _ = _ := by dsimp [Z]; ring
  calc
    _ ≤ ∫ x, mass * ∑ v ∈ V, ‖coeff v‖ * ‖block N S D v x‖^2 ∂EuclideanSmallPhaseVariance_μ := by
      apply integral_mono hti ((integrable_finsetSum _ fun v _ ↦ hi' v).const_mul _)
      intro x
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le V _) 2).trans
      simp only [norm_mul]
      apply (sum_sq_le_sum_mul_sum_of_sq_le_mul V (fun v _ ↦ norm_nonneg (coeff v))
        (fun v _ ↦ mul_nonneg (norm_nonneg (coeff v)) (sq_nonneg ‖block N S D v x‖))
        (fun v _ ↦ le_of_eq (by ring))).trans
      exact mul_le_mul_of_nonneg_right (hmV V) (sum_nonneg fun _ _ ↦ by positivity)
    _ = mass * ∑ v ∈ V, ‖coeff v‖ * ∫ x, ‖block N S D v x‖^2 ∂EuclideanSmallPhaseVariance_μ := by
      rw [integral_const_mul,integral_finsetSum V (fun v _ ↦ hi' v)]; simp_rw [integral_const_mul]
    _ ≤ mass * ∑ v ∈ V, S.card*(EuclideanSmallPhaseVariance_weight v*Z + (4/Real.log 2)*(EuclideanSmallPhaseVariance_weight v*r v)*B) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun v _ ↦ hb v) hm
    _ = mass*S.card*((∑ v ∈ V, EuclideanSmallPhaseVariance_weight v)*Z + (4/Real.log 2)*(∑ v ∈ V, EuclideanSmallPhaseVariance_weight v*r v)*B) := by
      simp only [← mul_sum, sum_add_distrib,← sum_mul]; ring
    _ ≤ _ := by gcongr; exacts [sum_bernoulliCarrierMajorant_le V,sum_bernoulliCarrierLogMoment_le V]

end
end Erdos1002

end

-- Erdos1002.EuclideanTruncatedDigit
section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal ProbabilityTheory

namespace Erdos1002
noncomputable section

def euclideanTruncatedDigit (K j : ℕ) (x : ℝ) : ℝ :=
  if gaussDigitAt j x ≤ K then gaussDigitAt j x else 0

def euclideanTruncatedDigitCutoff (η : ℝ) (N : ℕ) : ℕ := ⌊η * Real.log N⌋₊

theorem measurable_euclideanTruncatedDigit (K j : ℕ) : Measurable (euclideanTruncatedDigit K j) :=
  (measurable_gaussDigitAt_cast j).piecewise (measurableSet_le (measurable_gaussDigitAt j) measurable_const) measurable_const

theorem euclideanTruncatedDigit_nonneg (K j : ℕ) (x : ℝ) : 0 ≤ euclideanTruncatedDigit K j x := by
  unfold euclideanTruncatedDigit
  split <;> positivity

theorem euclideanTruncatedDigit_le (K j : ℕ) (x : ℝ) : euclideanTruncatedDigit K j x ≤ K := by
  unfold euclideanTruncatedDigit
  split <;> rename_i h
  · exact_mod_cast h
  · positivity

private def atom (j q : ℕ) := gaussOrbit j ⁻¹' firstDigitCylinder q
private theorem atom_meas (j q : ℕ) : MeasurableSet (atom j q) :=
  measurableSet_Ioc.preimage (measurable_gaussOrbit j)
private theorem atom_mass (j q : ℕ) : gaussMeasure.real (atom j q) = gaussMeasure.real (firstDigitCylinder q) :=
  gaussMeasure_real_gaussOrbit_preimage j measurableSet_Ioc

private theorem digit_atom_eq {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) {q : ℕ} (hq : 0 < q) :
    y ∈ firstDigitCylinder q ↔ gaussFirstDigitNat y = q := by
  rw [← gaussFirstDigit_eq_iff_mem_firstDigitCylinder hy q hq, ← gaussFirstDigitNat_cast hy]
  exact_mod_cast Iff.rfl

private theorem atom_eq (j q : ℕ) (hq : 0 < q) : IsGaussOneDigitEvent (firstDigitCylinder q) := by
  refine ⟨{q}, ?_⟩
  ext y
  constructor
  · intro h
    have hy := firstDigitCylinder_subset_unit q hq h
    exact ⟨hy, (digit_atom_eq hy hq).mp h⟩
  · rintro ⟨hy, hd⟩
    exact (digit_atom_eq hy hq).mpr hd

private def digitLayer (j q : ℕ) (f : ℕ → ℝ) := (atom j q).indicator (fun _ : ℝ ↦ f q)
private theorem layer_int (j q : ℕ) (f : ℕ → ℝ) : Integrable (digitLayer j q f) gaussMeasure :=
  (integrable_const _).indicator (atom_meas j q)

private theorem digit_expand (K j : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) :
    (fun x ↦ if gaussDigitAt j x ≤ K then f (gaussDigitAt j x) else 0) =ᵐ[gaussMeasure]
      fun x ↦ ∑ q ∈ Finset.Icc 1 K, digitLayer j q f x := by
  filter_upwards [(measurePreserving_gaussOrbit j).quasiMeasurePreserving.ae gaussMeasure_unit_ae] with x hx
  have hd := gaussFirstDigitNat_pos hx
  change 0 < gaussDigitAt j x at hd
  have he (q : ℕ) (hq : 0 < q) : x ∈ atom j q ↔ gaussDigitAt j x = q := digit_atom_eq hx hq
  by_cases hk : gaussDigitAt j x ≤ K
  · rw [if_pos hk, Finset.sum_eq_single (gaussDigitAt j x)]
    · simp [digitLayer, (he _ hd).mpr rfl]
    · intro b hb hne
      exact Set.indicator_of_notMem (fun h ↦ hne ((he b (Finset.mem_Icc.mp hb).1).mp h).symm) _
    · exact fun h ↦ (h (Finset.mem_Icc.mpr ⟨hd,hk⟩)).elim
  · rw [if_neg hk, Finset.sum_eq_zero]
    intro b hb
    apply Set.indicator_of_notMem
    intro h
    exact hk (((he b (Finset.mem_Icc.mp hb).1).mp h).trans_le (Finset.mem_Icc.mp hb).2)

private theorem atom_bound {q : ℕ} (hq : 0 < q) :
    gaussMeasure.real (firstDigitCylinder q) ≤ 2 / (q : ℝ)^2 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h : gaussMeasure (firstDigitCylinder q) ≤ ENNReal.ofReal (2 / (q : ℝ)^2) := by
    rw [gaussMeasure_firstDigitCylinder_eq_ratio_lintegral hq]
    calc
      _ ≤ ∫⁻ _ : ℝ in Ico 0 1, ENNReal.ofReal (2 / (q : ℝ)^2) ∂gaussMeasure := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
        apply ENNReal.ofReal_le_ofReal
        apply (gaussBranchRatio_le_two_div_digit_mul_succ hq ⟨hy.1,hy.2.le⟩).trans
        gcongr <;> nlinarith
      _ = _ := by simp [gaussMeasure_Ico_unit]
  simpa [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / (q : ℝ)^2)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem layer_integral (j q : ℕ) (f : ℕ → ℝ) :
    (∫ x, digitLayer j q f x ∂gaussMeasure) = f q * gaussMeasure.real (firstDigitCylinder q) := by
  rw [digitLayer, integral_indicator (atom_meas j q), setIntegral_const, smul_eq_mul, atom_mass, mul_comm]

private theorem square_gauss (K j : ℕ) : (∫ x, euclideanTruncatedDigit K j x ^ 2 ∂gaussMeasure) ≤ 2 * K := by
  have he := digit_expand K j (fun q ↦ (q : ℝ)^2) (by simp)
  have he' : (fun x ↦ euclideanTruncatedDigit K j x ^ 2) =ᵐ[gaussMeasure]
      fun x ↦ ∑ q ∈ Finset.Icc 1 K, digitLayer j q (fun q ↦ (q : ℝ)^2) x := by
    refine EventuallyEq.trans ?_ he
    filter_upwards with x
    unfold euclideanTruncatedDigit
    split <;> simp_all
  rw [integral_congr_ae he', integral_finsetSum _ (fun q _ ↦ layer_int _ _ _)]
  simp_rw [layer_integral]
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 K, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      have hp : 0 < q := (Finset.mem_Icc.mp hq).1
      have hqr : (0 : ℝ) < q := by exact_mod_cast hp
      calc
        _ ≤ (q : ℝ)^2 * (2 / (q : ℝ)^2) := by gcongr; exact atom_bound hp
        _ = _ := by field_simp
    _ = _ := by simp [Nat.card_Icc]; ring

private theorem uniform_integral_le {f : ℝ → ℝ} (hf : Integrable f gaussMeasure) (hpos : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂uniform01Measure) ≤ (2 * Real.log 2) * ∫ x, f x ∂gaussMeasure := by
  have hm : uniform01Measure ≤ ENNReal.ofReal (2 * Real.log 2) • gaussMeasure :=
    Measure.le_iff.mpr fun _ hs ↦ uniform01Measure_le_gaussMeasure hs
  simpa only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.log 2)] using
    integral_mono_measure hm (Eventually.of_forall hpos) (hf.smul_measure ENNReal.ofReal_ne_top)

theorem euclideanTruncatedDigit_sq_integral_le (K j : ℕ) :
    (∫ x, euclideanTruncatedDigit K j x ^ 2 ∂uniform01Measure) ≤ (4 * Real.log 2) * K := by
  have hi : Integrable (fun x ↦ euclideanTruncatedDigit K j x ^ 2) gaussMeasure := by
    apply Integrable.of_bound ((measurable_euclideanTruncatedDigit K j).pow_const 2).aestronglyMeasurable ((K : ℝ)^2)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (euclideanTruncatedDigit_nonneg K j x) (euclideanTruncatedDigit_le K j x) 2
  apply (uniform_integral_le hi (fun x ↦ sq_nonneg _)).trans
  calc
    _ ≤ (2 * Real.log 2) * (2 * K) := by gcongr; exact square_gauss K j
    _ = _ := by ring

open ProbabilityTheory

private abbrev weightedAtom (j q : ℕ) := digitLayer j q (fun k ↦ (k : ℝ))
private abbrev EuclideanTruncatedDigit_weight (q : ℕ) := (q : ℝ) * gaussMeasure.real (firstDigitCylinder q)

private theorem weightedAtom_lp (j q : ℕ) : MemLp (weightedAtom j q) 2 gaussMeasure :=
  (memLp_const (q : ℝ)).indicator (atom_meas j q).nullMeasurableSet

private theorem digit_expansion (K j : ℕ) : euclideanTruncatedDigit K j =ᵐ[gaussMeasure]
    fun x ↦ ∑ q ∈ Finset.Icc 1 K, weightedAtom j q x := digit_expand K j _ (by simp)

theorem memLp_euclideanTruncatedDigit (K j : ℕ) : MemLp (euclideanTruncatedDigit K j) 2 gaussMeasure :=
  (memLp_finsetSum _ (fun q _ ↦ weightedAtom_lp j q)).ae_eq (digit_expansion K j).symm

private theorem weight_sum (K : ℕ) : (∑ q ∈ Finset.Icc 1 K, EuclideanTruncatedDigit_weight q) ≤ 2 * (1 + Real.log ((K : ℝ) + 1)) := by
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 K, 2 * (q : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro q hq
      have hp : 0 < q := (Finset.mem_Icc.mp hq).1
      have hr : (0 : ℝ) < q := by exact_mod_cast hp
      calc
        _ ≤ (q : ℝ) * (2 / (q : ℝ)^2) := mul_le_mul_of_nonneg_left (atom_bound hp) hr.le
        _ = _ := by field_simp
    _ = 2 * (harmonic K : ℝ) := by simp [harmonic_eq_sum_Icc, Finset.mul_sum]
    _ ≤ _ := by
      by_cases h : K = 0
      · simp [h]
      · have hp : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero h
        gcongr
        exact (harmonic_le_one_add_log K).trans (by gcongr; linarith)

private theorem digit_mean (K j : ℕ) : (∫ x, euclideanTruncatedDigit K j x ∂gaussMeasure) =
    ∑ q ∈ Finset.Icc 1 K, EuclideanTruncatedDigit_weight q := by
  rw [integral_congr_ae (digit_expansion K j), integral_finsetSum _ (fun q _ ↦ layer_int _ _ _)]
  simp only [weightedAtom, layer_integral, EuclideanTruncatedDigit_weight]

private theorem atom_cov {i j q r : ℕ} (hij : i < j) (hq : 0 < q) :
    |cov[weightedAtom i q, weightedAtom j r; gaussMeasure]| ≤
      gaussDigitExponentialRate (j-i) * EuclideanTruncatedDigit_weight q * EuclideanTruncatedDigit_weight r := by
  rw [covariance_eq_sub (weightedAtom_lp i q) (weightedAtom_lp j r)]
  have he : weightedAtom i q * weightedAtom j r = (atom i q ∩ atom j r).indicator (fun _ ↦ (q : ℝ) * r) := by
    funext x
    by_cases ha : x ∈ atom i q <;> by_cases hb : x ∈ atom j r <;> simp [weightedAtom, digitLayer, ha, hb]
  rw [he, integral_indicator ((atom_meas i q).inter (atom_meas j r)), setIntegral_const, smul_eq_mul]
  simp only [weightedAtom, layer_integral]
  have hm := gaussMeasureReal_gaussOrbit_oneDigit_inter_later_exponential_error_le
    (atom_eq i q hq) measurableSet_Ioc (B := firstDigitCylinder r) measurableSet_Ioc hij
  change |gaussMeasure.real (atom i q ∩ atom j r) - gaussMeasure.real (atom i q) * gaussMeasure.real (atom j r)| ≤ _ at hm
  simp only [atom_mass, gaussMeasure_real_gaussOrbit_preimage _ (show MeasurableSet (firstDigitCylinder _) from measurableSet_Ioc)] at hm
  calc
    _ = ((q : ℝ)*r) * |gaussMeasure.real (atom i q ∩ atom j r) - gaussMeasure.real (firstDigitCylinder q) * gaussMeasure.real (firstDigitCylinder r)| := by
      conv_rhs => rw [← abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)*r), ← abs_mul]
      congr 1 <;> ring
    _ ≤ _ := by simpa only [EuclideanTruncatedDigit_weight, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (q : ℝ)*r)

private theorem digit_cov (K : ℕ) {i j : ℕ} (hij : i < j) :
    |cov[euclideanTruncatedDigit K i, euclideanTruncatedDigit K j; gaussMeasure]| ≤
      gaussDigitExponentialRate (j-i) * (2 * (1 + Real.log ((K : ℝ)+1)))^2 := by
  have ha := digit_expansion K i
  have hb := digit_expansion K j
  have he : cov[euclideanTruncatedDigit K i, euclideanTruncatedDigit K j; gaussMeasure] =
      cov[fun x ↦ ∑ q ∈ Finset.Icc 1 K, weightedAtom i q x, fun x ↦ ∑ q ∈ Finset.Icc 1 K, weightedAtom j q x; gaussMeasure] := by
    unfold covariance
    rw [integral_congr_ae ha, integral_congr_ae hb]
    apply integral_congr_ae
    filter_upwards [ha,hb] with x hx hy using by rw [hx,hy]
  rw [he, covariance_fun_sum_fun_sum' (fun q _ ↦ weightedAtom_lp i q) (fun r _ ↦ weightedAtom_lp j r)]
  let S := Finset.Icc 1 K
  calc
    _ ≤ ∑ q ∈ S, ∑ r ∈ S, |cov[weightedAtom i q, weightedAtom j r; gaussMeasure]| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ q ∈ S, ∑ r ∈ S, gaussDigitExponentialRate (j-i) * EuclideanTruncatedDigit_weight q * EuclideanTruncatedDigit_weight r :=
      Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r _ ↦ atom_cov hij (Finset.mem_Icc.mp hq).1
    _ = gaussDigitExponentialRate (j-i) * (∑ q ∈ S, EuclideanTruncatedDigit_weight q)^2 := by
      simp only [sq, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun q _ ↦ by positivity [EuclideanTruncatedDigit_weight]) (weight_sum K) 2) (gaussDigitExponentialRate_nonnegative _)

theorem euclideanTruncatedDigit_mul_integral_le (K : ℕ) {i j : ℕ} (hij : i < j) :
    (∫ x, euclideanTruncatedDigit K i x * euclideanTruncatedDigit K j x ∂uniform01Measure) ≤
      (56 * Real.log 2) * (1 + Real.log ((K : ℝ)+1))^2 := by
  have ha := memLp_euclideanTruncatedDigit K i
  have hb := memLp_euclideanTruncatedDigit K j
  have hc := (le_abs_self _).trans (digit_cov K hij)
  rw [covariance_eq_sub ha hb, digit_mean, digit_mean] at hc
  have hr : gaussDigitExponentialRate (j-i) ≤ 6 := by
    simpa [gaussDigitExponentialRate] using gaussDigitExponentialRate_le_of_le (gap := 1) (by decide) (d := j-i) (by omega)
  have hs := pow_le_pow_left₀ (Finset.sum_nonneg fun q (_ : q ∈ Finset.Icc 1 K) ↦ by positivity [EuclideanTruncatedDigit_weight]) (weight_sum K) 2
  apply (uniform_integral_le (ha.integrable_mul hb) (fun x ↦ mul_nonneg (euclideanTruncatedDigit_nonneg ..) (euclideanTruncatedDigit_nonneg ..))).trans
  calc
    _ ≤ (2 * Real.log 2) * (7 * (2 * (1 + Real.log ((K : ℝ)+1)))^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change (∫ x, (euclideanTruncatedDigit K i * euclideanTruncatedDigit K j) x ∂gaussMeasure) ≤ _
      nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (2 * (1 + Real.log ((K : ℝ)+1))))]
    _ = _ := by ring

def euclideanTruncatedDigitSum (K b n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1 : ℝ)^(b+i) * euclideanTruncatedDigit K (b+i) x

private def bulkBound (K : ℕ) : ℝ := 32 * ((K : ℝ) + (1 + Real.log ((K : ℝ)+1))^2)

private theorem ordered_cov_bound (K b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    |cov[euclideanTruncatedDigit K (b+i), euclideanTruncatedDigit K (b+j); gaussMeasure]| ≤
      gaussTransferRate ^ natSymmetricLag i j * bulkBound K := by
  rcases hij.eq_or_lt with rfl | hlt
  · rw [natSymmetricLag_self, pow_zero, one_mul, covariance_self (measurable_euclideanTruncatedDigit ..).aemeasurable,
      abs_of_nonneg (variance_nonneg _ _)]
    apply (variance_le_expectation_sq (measurable_euclideanTruncatedDigit ..).aestronglyMeasurable).trans
    apply (square_gauss K _).trans
    unfold bulkBound
    nlinarith [sq_nonneg (1 + Real.log ((K : ℝ)+1)), Nat.cast_nonneg (α := ℝ) K]
  · have hc := digit_cov K (i := b+i) (j := b+j) (by omega)
    rw [Nat.add_sub_add_left] at hc
    apply hc.trans
    rw [natSymmetricLag_eq_sub_of_le hlt.le]
    obtain ⟨k,hk⟩ : ∃ k, j-i = k+1 := ⟨j-i-1, by omega⟩
    rw [hk, gaussDigitExponentialRate, Nat.add_sub_cancel, pow_succ, gaussTransferRate]
    unfold bulkBound
    calc
      _ = (527/540 : ℝ)^k * (24 * (1 + Real.log ((K : ℝ)+1))^2) := by ring
      _ ≤ (527/540 : ℝ)^k * ((527/540) * (32 * ((K : ℝ) + (1 + Real.log ((K : ℝ)+1))^2))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (1 + Real.log ((K : ℝ)+1)), Nat.cast_nonneg (α := ℝ) K]
      _ = _ := by ring

theorem variance_euclideanTruncatedDigitSum_le (K b n : ℕ) :
    Var[euclideanTruncatedDigitSum K b n; gaussMeasure] ≤
      n * (1093/13 : ℝ) * (32 * ((K : ℝ) + (1 + Real.log ((K : ℝ)+1))^2)) := by
  unfold euclideanTruncatedDigitSum
  rw [variance_fun_sum' (fun i _ ↦ (memLp_euclideanTruncatedDigit K (b+i)).const_mul _)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (gaussGeometricDoubleSum_le n) (show 0 ≤ bulkBound K by unfold bulkBound; positivity))
  unfold gaussGeometricDoubleSum
  simp_rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [covariance_const_mul_left, covariance_const_mul_right]
  apply (le_abs_self _).trans
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rcases le_total i j with h | h
  · exact ordered_cov_bound K b h
  · rw [covariance_comm, natSymmetricLag_comm]
    exact ordered_cov_bound K b h

private theorem alt_bound (b n : ℕ) : |∑ i ∈ Finset.range n, (-1 : ℝ)^(b+i)| ≤ 1 := by
  have he : (∑ i ∈ Finset.range n, (-1 : ℝ)^(b+i)) = (-1 : ℝ)^b * (1 - (-1 : ℝ)^n)/2 := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ, pow_add]; ring
  rw [he, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by norm_num : (0 : ℝ)<2)]
  apply (div_le_iff₀ (by norm_num)).mpr
  have h := abs_sub (1 : ℝ) ((-1 : ℝ)^n)
  norm_num [abs_pow] at h ⊢
  exact h

theorem abs_integral_euclideanTruncatedDigitSum_le (K b n : ℕ) :
    |∫ x, euclideanTruncatedDigitSum K b n x ∂gaussMeasure| ≤ 2 * (1 + Real.log ((K : ℝ)+1)) := by
  unfold euclideanTruncatedDigitSum
  rw [integral_finsetSum _ (fun i _ ↦ ((memLp_euclideanTruncatedDigit K (b+i)).integrable (by norm_num)).const_mul _)]
  simp_rw [integral_const_mul, digit_mean]
  have hw : 0 ≤ ∑ q ∈ Finset.Icc 1 K, EuclideanTruncatedDigit_weight q := Finset.sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  rw [← Finset.sum_mul, abs_mul, abs_of_nonneg hw]
  exact (mul_le_mul_of_nonneg_right (alt_bound b n) hw).trans (by simpa using weight_sum K)

theorem euclideanTruncatedDigitSum_deviation_le (K b n : ℕ) {u : ℝ} (hu : 0 < u) :
    uniform01Measure.real {x | u ≤ |euclideanTruncatedDigitSum K b n x - ∫ y, euclideanTruncatedDigitSum K b n y ∂gaussMeasure|} ≤
      (2 * Real.log 2) * (n * (1093/13 : ℝ) * (32 * ((K : ℝ) + (1 + Real.log ((K : ℝ)+1))^2)) / u^2) := by
  have hm : Measurable (euclideanTruncatedDigitSum K b n) := Finset.measurable_fun_sum _ fun i _ ↦
    measurable_const.mul (measurable_euclideanTruncatedDigit K (b+i))
  have hi : MemLp (euclideanTruncatedDigitSum K b n) 2 gaussMeasure :=
    memLp_finsetSum _ fun i _ ↦ (memLp_euclideanTruncatedDigit K (b+i)).const_mul _
  apply (uniform01MeasureReal_le_gaussMeasureReal (measurableSet_le measurable_const (hm.sub measurable_const).abs)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hi hu)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hc
  exact hc.trans (div_le_div_of_nonneg_right (variance_euclideanTruncatedDigitSum_le K b n) (sq_nonneg _))

end
end Erdos1002

end

-- Erdos1002.EuclideanSmallPhaseDeletion
section

open MeasureTheory Filter Finset
open scoped Topology BigOperators

namespace Erdos1002
noncomputable section

theorem euclideanSmallDigit_eq_truncated (K j : ℕ) (x : ℝ) :
    euclideanSmallDigit K j x = euclideanTruncatedDigit K j x := by
  simp [euclideanSmallDigit,euclideanTruncatedDigit]

def euclideanSmallCenteredBulk (η : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  euclideanSmallCenteredSum N (euclideanBulkIndices N) (euclideanTruncatedDigitCutoff η N) x / Real.log N

private theorem small_log {η : ℝ} (hη : 0 < η) : ∀ᶠ L : ℝ in atTop, ∀ K : ℕ, (K : ℝ) ≤ L →
    (1+Real.log ((K : ℝ)+1))^2 ≤ 8*η*L := by
  have hl : Tendsto (fun L : ℝ ↦ 2*L) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have hh := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1 by norm_num)).bound hη
  filter_upwards [hl.eventually hh, (Real.tendsto_log_atTop.comp hl).eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)] with L h h1 hL
  intro K hK
  have hg : Real.log ((K : ℝ)+1) ≤ Real.log (2*L) := Real.log_le_log (by positivity) (by linarith)
  have h0 : 0 ≤ Real.log ((K : ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg K (α := ℝ)])
  change ‖Real.log (2*L)^(2:ℝ)‖ ≤ η*‖(2*L)^(1:ℝ)‖ at h
  rw [Real.rpow_two, Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,abs_of_nonneg (by linarith)] at h
  change 1 ≤ Real.log (2*L) at h1
  nlinarith [sq_nonneg (Real.log (2*L)),sq_le_sq₀ (by linarith : 0 ≤ 1+Real.log ((K:ℝ)+1)) (by linarith : 0 ≤ 2*Real.log (2*L)) |>.2 (by linarith)]

private theorem far_cost {D L : ℝ} (hD : 0 ≤ D) (hDL : D ≤ L) (hL : 1 ≤ L) :
    D^2*((2/Real.pi)*(2*(1+D)^2*(1/L^6))+1/L^6) ≤ 9/L^2 := by
  have hp : 0 < L := by linarith
  have hpi : 2/Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  calc
    _ ≤ L^2*(1*(2*(2*L)^2*(1/L^6))+1/L^6) := by gcongr <;> linarith
    _ ≤ _ := by field_simp; nlinarith [show 1 ≤ L^2 from one_le_pow₀ hL,show 1 ≤ L^4 from one_le_pow₀ hL]

theorem euclideanSmallCenteredBulk_secondMoment : ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ᶠ N : ℕ in atTop, (∫ x, euclideanSmallCenteredBulk η N x ^ 2 ∂uniform01Measure) ≤ C*η := by
  let M := windowCarrierMassConstant
  let H := windowCarrierLogMomentConstant
  let R := 1/gaussRoofMean
  let a := 4*Real.log 2
  let b := (56*Real.log 2)*8
  let T := M*(a+9*b+1)+(4/Real.log 2)*H*b
  have hM : 0 < M := zero_lt_one.trans_le one_le_windowCarrierMassConstant
  have hH : 0 ≤ H := windowCarrierLogMomentConstant_nonneg
  have hR : 0 < R := one_div_pos.mpr gaussRoofMean_pos
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨M*R*T,by positivity,?_⟩
  intro η hη hη1
  let L := fun N : ℕ ↦ Real.log N
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [uniform01_bulk_denominator_tail 6 6,hL.eventually (small_log hη),hL.eventually_ge_atTop 1,hL.eventually_ge_atTop (9*R/η)] with N htail hlog h1 hlarge
  let K := euclideanTruncatedDigitCutoff η N
  let S := euclideanBulkIndices N
  have hp : 0 < L N := by linarith
  have hK : (K : ℝ) ≤ η*L N := Nat.floor_le (mul_nonneg hη.le hp.le)
  have hKL : (K : ℝ) ≤ L N := hK.trans (mul_le_of_le_one_left hp.le hη1)
  have hS : (S.card : ℝ) ≤ R*L N := by
    have hn : S.card ≤ ⌊L N / gaussRoofMean⌋₊ := by dsimp [S,euclideanBulkIndices,L]; rw [Nat.card_Ico]; omega
    exact (show (S.card : ℝ) ≤ (⌊L N / gaussRoofMean⌋₊ : ℝ) by exact_mod_cast hn).trans
      ((Nat.floor_le (div_nonneg hp.le gaussRoofMean_pos.le)).trans_eq (by dsimp [R]; ring))
  let τ := 1/(L N)^6
  let E := (K : ℝ)^2*((2/Real.pi)*(2*(1+K)^2*τ)+τ)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hSE : S.card*E ≤ η*L N := by
    have hf : E ≤ 9/(L N)^2 := far_cost (Nat.cast_nonneg K) hKL h1
    calc
      _ ≤ R*(L N)*(9/(L N)^2) := mul_le_mul hS hf hE (mul_nonneg hR.le hp.le)
      _ ≤ 9*R := by field_simp; nlinarith [mul_nonneg (sub_nonneg.mpr h1) hR.le]
      _ ≤ _ := by have h := (div_le_iff₀ hη).mp hlarge; linarith
  have hvar := euclideanSmallCenteredSum_variance_le N S (D := (K:ℝ)) (τ := τ) (A := a*(η*L N)) (B := b*(η*L N)) (P := τ)
    (Nat.cast_nonneg _) hτ (by positivity) (by positivity) hτ.le (by
      intro j _; simp_rw [euclideanSmallDigit_eq_truncated]
      exact (euclideanTruncatedDigit_sq_integral_le K j).trans (mul_le_mul_of_nonneg_left hK ha.le)) (by
      intro j _ k _ hjk; simp_rw [euclideanSmallDigit_eq_truncated]
      apply (euclideanTruncatedDigit_mul_integral_le K hjk).trans
      calc
        _ ≤ (56*Real.log 2)*(8*η*L N) := mul_le_mul_of_nonneg_left (hlog K hKL) (by positivity)
        _ = _ := by dsimp [b]; ring) (by
      intro k hk; simpa only [τ,one_div_mul_eq_div, L] using htail k hk)
  change (∫ x, euclideanSmallCenteredSum N S K x ^ 2 ∂uniform01Measure) ≤
    M*S.card*(M*(a*(η*L N)+9*(b*(η*L N))+S.card*E)+(4/Real.log 2)*H*(b*(η*L N))) at hvar
  change (∫ x, (euclideanSmallCenteredSum N S K x / L N)^2 ∂uniform01Measure) ≤ _
  simp_rw [div_pow]; rw [integral_div, div_le_iff₀ (sq_pos_of_pos hp)]
  apply hvar.trans
  calc
    _ ≤ M*(R*L N)*(M*(a*(η*L N)+9*(b*(η*L N))+η*L N)+(4/Real.log 2)*H*(b*(η*L N))) := by gcongr
    _ = _ := by dsimp [T]; ring

theorem measurable_euclideanSmallCenteredBulk (η : ℝ) (N : ℕ) : Measurable (euclideanSmallCenteredBulk η N) := by
  have hm (j : ℕ) : Measurable (gaussOrbitProduct j) := Finset.measurable_fun_prod _ fun i _ ↦ measurable_gaussOrbit i
  unfold euclideanSmallCenteredBulk euclideanSmallCenteredSum
  apply Measurable.div_const; apply Finset.measurable_fun_sum; intro j _
  exact (measurable_const.mul (measurable_euclideanSmallDigit _ j)).mul
    ((bernoulliMark_measurable.comp (measurable_const.mul (hm (j+1)))).sub_const _)

private theorem centered_square_integrable (η : ℝ) (N : ℕ) :
    Integrable (fun x ↦ euclideanSmallCenteredBulk η N x ^ 2) uniform01Measure := by
  let K := euclideanTruncatedDigitCutoff η N
  let S := euclideanBulkIndices N
  apply Integrable.of_bound ((measurable_euclideanSmallCenteredBulk η N).pow_const 2).aestronglyMeasurable
    ((S.card * (K : ℝ) / |Real.log N|)^2)
  apply Eventually.of_forall; intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),← sq_abs (euclideanSmallCenteredBulk η N x)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [euclideanSmallCenteredBulk,abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ S, (K : ℝ) := by
      apply sum_le_sum; intro j _
      have hm := bernoulliMark_nonneg (euclideanHeight N x (j+1))
      have hm' := bernoulliMark_le_one_eighth (euclideanHeight N x (j+1))
      have hmark : |bernoulliMark (euclideanHeight N x (j+1)) - 1/12| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,euclideanSmallDigit_eq_truncated,
        abs_of_nonneg (euclideanTruncatedDigit_nonneg ..)]
      exact (mul_le_of_le_one_right (euclideanTruncatedDigit_nonneg ..) hmark).trans (euclideanTruncatedDigit_le ..)
    _ = _ := by simp

theorem euclideanSmallCenteredBulk_probability : ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      uniform01Measure.real {x | ε ≤ |euclideanSmallCenteredBulk η N x|} ≤ C*η / ε^2 := by
  obtain ⟨C,hC,h⟩ := euclideanSmallCenteredBulk_secondMoment
  refine ⟨C,hC,?_⟩
  intro η hη hη1 ε hε
  filter_upwards [h η hη hη1] with N hN
  have hs : {x | ε ≤ |euclideanSmallCenteredBulk η N x|} = {x | ε^2 ≤ euclideanSmallCenteredBulk η N x^2} := by
    ext x; simpa only [Set.mem_setOf_eq,sq_abs] using (sq_le_sq₀ hε.le (abs_nonneg (euclideanSmallCenteredBulk η N x))).symm
  rw [hs,le_div_iff₀ (sq_pos_of_pos hε),mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg (.of_forall fun x ↦ sq_nonneg (euclideanSmallCenteredBulk η N x))
    (centered_square_integrable η N) _).trans hN

theorem euclideanSmallCenteredBulk_deletion {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ A : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      uniform01Measure.real {x | r ≤ |euclideanSmallCenteredBulk ((A : ℝ)⁻¹) N x|} < δ := by
  obtain ⟨C,hC,h⟩ := euclideanSmallCenteredBulk_probability
  have hz : Tendsto (fun A : ℕ ↦ C*(A : ℝ)⁻¹/r^2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).div_const (r^2)
  filter_upwards [hz.eventually_lt_const hδ,eventually_ge_atTop 1] with A hsmall hA
  have hA' : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  exact (h _ (inv_pos.mpr (zero_lt_one.trans_le hA')) (inv_le_one_of_one_le₀ hA') r hr).mono fun N hN ↦ hN.trans_lt hsmall

end
end Erdos1002

end

-- Erdos1002.EuclideanTruncatedDigitLimit
section

open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace Erdos1002
noncomputable section

private theorem log_square (k : ℕ) : (1 + Real.log ((k : ℝ)+1))^2 ≤ 9 * ((k : ℝ)+1) := by
  let t := (k : ℝ)+1
  have ht : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hs := Real.one_le_sqrt.mpr ht
  have he := Real.sq_sqrt (x := t) (by linarith)
  have hl := Real.log_le_rpow_div (x := t) (by linarith) (by norm_num : (0 : ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow] at hl
  have h := pow_le_pow_left₀ (by linarith [Real.log_nonneg ht] : 0 ≤ 1+Real.log t)
    (by linarith : 1+Real.log t ≤ 3*Real.sqrt t) 2
  change (1 + Real.log t)^2 ≤ 9*t
  nlinarith

theorem euclideanTruncatedDigit_bulk_small_jump {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ A : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      uniform01Measure.real {x | r ≤ |(∑ j ∈ euclideanBulkIndices N, (-1 : ℝ)^j *
        euclideanTruncatedDigit (euclideanTruncatedDigitCutoff ((A : ℝ)⁻¹) N) j x) / Real.log N|} < δ := by
  let C := (2 * Real.log 2) * (1093/13) * 32 * 19 * 4 / (gaussRoofMean * r^2)
  have hA : Tendsto (fun A : ℕ ↦ (A : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hA.eventually_gt_atTop (max (8/r) (C/δ)), eventually_ge_atTop 1] with A hlarge ha
  have ha' : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hmeanA := (div_lt_iff₀ hr).mp ((le_max_left _ _).trans_lt hlarge)
  have hprobA := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hlarge)
  have hL : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hL.eventually_ge_atTop (A : ℝ)] with N hN
  let L := Real.log (N : ℝ)
  let k := euclideanTruncatedDigitCutoff ((A : ℝ)⁻¹) N
  let b := euclideanTrimDepth N
  let n := (⌊L / gaussRoofMean⌋₊ - b) - b
  have hLpos : 0 < L := ha'.trans_le hN
  have hk : (k : ℝ) ≤ L / A := by
    unfold k euclideanTruncatedDigitCutoff
    simpa only [div_eq_inv_mul] using Nat.floor_le (mul_nonneg (inv_nonneg.mpr ha'.le) hLpos.le)
  have hratio : 1 ≤ L / A := (one_le_div ha').mpr hN
  have hn : (n : ℝ) ≤ L / gaussRoofMean := by
    apply le_trans _ (Nat.floor_le (div_nonneg hLpos.le gaussRoofMean_pos.le))
    exact_mod_cast (show n ≤ ⌊L/gaussRoofMean⌋₊ by dsimp [n]; omega)
  have hmean := abs_integral_euclideanTruncatedDigitSum_le k b n
  have hm : |∫ y, euclideanTruncatedDigitSum k b n y ∂gaussMeasure| ≤ r * L / 2 := by
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ)+1)
    have hsmall : 8 * (L / A) ≤ r * L := by
      rw [mul_div_assoc', div_le_iff₀ ha']
      nlinarith [mul_le_mul_of_nonneg_right hmeanA.le hLpos.le]
    linarith
  have hv : (k : ℝ) + (1 + Real.log ((k : ℝ)+1))^2 ≤ 19 * (L/A) := by linarith [log_square k]
  have hu : 0 < r*L/2 := by positivity
  simp only [euclideanBulkIndices, Finset.sum_Ico_eq_sum_range]
  change uniform01Measure.real {x | r ≤ |euclideanTruncatedDigitSum k b n x / L|} < δ
  apply lt_of_le_of_lt (measureReal_mono (s₂ := {x | r*L/2 ≤ |euclideanTruncatedDigitSum k b n x - ∫ y, euclideanTruncatedDigitSum k b n y ∂gaussMeasure|}) ?_ (measure_ne_top _ _))
  · apply lt_of_le_of_lt (euclideanTruncatedDigitSum_deviation_le k b n hu)
    calc
      _ ≤ (2 * Real.log 2) * ((L / gaussRoofMean) * (1093/13) * (32 * (19 * (L/A))) / (r*L/2)^2) := by gcongr <;> positivity [gaussRoofMean_pos]
      _ = C / A := by dsimp [C]; field_simp [ha'.ne', hLpos.ne', hr.ne', gaussRoofMean_pos.ne']; ring
      _ < δ := (div_lt_iff₀ ha').mpr (by linarith)
  · intro x hx
    change r ≤ |euclideanTruncatedDigitSum k b n x / L| at hx
    rw [abs_div, abs_of_pos hLpos, le_div_iff₀ hLpos] at hx
    change r*L/2 ≤ _
    linarith [abs_sub_abs_le_abs_sub (euclideanTruncatedDigitSum k b n x) (∫ y, euclideanTruncatedDigitSum k b n y ∂gaussMeasure)]

end
end Erdos1002

end

-- Erdos1002.ContinuousCompoundPoisson
section

open MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory

namespace Erdos1002

open ProbabilityTheory

noncomputable section

def probabilityConvolutionPow (μ : ProbabilityMeasure ℝ) :
    ℕ → ProbabilityMeasure ℝ
  | 0 => ⟨Measure.dirac 0, inferInstance⟩
  | n + 1 =>
      ⟨(μ : Measure ℝ) ∗
        (probabilityConvolutionPow μ n : Measure ℝ), inferInstance⟩

@[simp]
theorem probabilityConvolutionPow_zero (μ : ProbabilityMeasure ℝ) :
    (probabilityConvolutionPow μ 0 : Measure ℝ) = Measure.dirac 0 :=
  rfl

@[simp]
theorem probabilityConvolutionPow_succ
    (μ : ProbabilityMeasure ℝ) (n : ℕ) :
    (probabilityConvolutionPow μ (n + 1) : Measure ℝ) =
      (μ : Measure ℝ) ∗
        (probabilityConvolutionPow μ n : Measure ℝ) :=
  rfl

theorem charFun_probabilityConvolutionPow
    (μ : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :
    charFun (probabilityConvolutionPow μ n : Measure ℝ) t =
      charFun (μ : Measure ℝ) t ^ n := by
  induction n with
  | zero =>
      simp [charFun_apply_real]
  | succ n ih =>
      rw [probabilityConvolutionPow_succ, charFun_conv, ih, pow_succ]
      exact mul_comm _ _

def continuousCompoundPoissonMeasure
    (r : NNReal) (μ : ProbabilityMeasure ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    (poissonPMF r n) • (probabilityConvolutionPow μ n : Measure ℝ)

instance continuousCompoundPoissonMeasure_isProbability
    (r : NNReal) (μ : ProbabilityMeasure ℝ) :
    IsProbabilityMeasure (continuousCompoundPoissonMeasure r μ) := by
  refine ⟨?_⟩
  rw [continuousCompoundPoissonMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, poissonPMF]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ poissonPMFReal_nonneg)
    (poissonPMFRealSum r).summable, (poissonPMFRealSum r).tsum_eq, ENNReal.ofReal_one]

def continuousCompoundPoissonProbability
    (r : NNReal) (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨continuousCompoundPoissonMeasure r μ, inferInstance⟩

@[simp]
theorem continuousCompoundPoissonProbability_toMeasure
    (r : NNReal) (μ : ProbabilityMeasure ℝ) :
    (continuousCompoundPoissonProbability r μ : Measure ℝ) =
      continuousCompoundPoissonMeasure r μ :=
  rfl

private theorem tsum_poissonPMFReal_mul_pow_eq_exp
    (r : NNReal) (z : ℂ) :
    (∑' n : ℕ, (poissonPMFReal r n : ℂ) * z ^ n) =
      Complex.exp ((r : ℂ) * (z - 1)) := by
  simpa only [integral_poissonMeasure, Complex.real_smul, poissonPMFReal] using
    integral_pow_poissonMeasure r z

theorem charFun_continuousCompoundPoissonProbability
    (r : NNReal) (μ : ProbabilityMeasure ℝ) (t : ℝ) :
    charFun (continuousCompoundPoissonProbability r μ : Measure ℝ) t =
      Complex.exp ((r : ℂ) *
        (charFun (μ : Measure ℝ) t - 1)) := by
  rw [continuousCompoundPoissonProbability_toMeasure, charFun_apply_real]
  have hInt : Integrable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I))
      (continuousCompoundPoissonMeasure r μ) := by
    refine (integrable_const (1 : ℝ)).mono (by fun_prop) ?_
    filter_upwards with x
    rw [Complex.norm_exp]
    simp
  rw [continuousCompoundPoissonMeasure, integral_sum_measure hInt]
  calc
    (∑' n : ℕ,
        ∫ x : ℝ, Complex.exp (t * x * Complex.I)
          ∂(poissonPMF r n) •
            (probabilityConvolutionPow μ n : Measure ℝ)) =
        ∑' n : ℕ, (poissonPMFReal r n : ℂ) *
          charFun (μ : Measure ℝ) t ^ n := by
      apply tsum_congr
      intro n
      rw [integral_smul_measure, poissonPMF_toReal,
        ← charFun_apply_real, charFun_probabilityConvolutionPow]
      rfl
    _ = Complex.exp ((r : ℂ) * (charFun (μ : Measure ℝ) t - 1)) :=
      tsum_poissonPMFReal_mul_pow_eq_exp r
        (charFun (μ : Measure ℝ) t)

end

end Erdos1002

end

-- Erdos1002.AnnularGridPartition
section

open MeasureTheory Set
open scoped Topology

namespace Erdos1002

noncomputable section

def intervalGridPoint (a b : ℝ) (n k : ℕ) : ℝ :=
  a + (k : ℝ) * (b - a) / (n : ℝ)

abbrev IntervalGridIndex (n : ℕ) := Fin (n + 1)

def intervalGridCell (a b : ℝ) (n : ℕ) (i : IntervalGridIndex n) : Set ℝ :=
  if i.1 < n then
    Ico (intervalGridPoint a b n i.1)
      (intervalGridPoint a b n (i.1 + 1))
  else
    {b}

theorem intervalGridPoint_mem_Icc
    {a b : ℝ} {n k : ℕ} (hab : a ≤ b) (hn : 0 < n) (hk : k ≤ n) :
    intervalGridPoint a b n k ∈ Icc a b := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hd : 0 ≤ b - a := sub_nonneg.mpr hab
  have hratio0 : 0 ≤ (k : ℝ) / (n : ℝ) := div_nonneg hk0 hnR.le
  have hratio1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnR).2 hkR
  have hmul0 : 0 ≤ ((k : ℝ) / (n : ℝ)) * (b - a) :=
    mul_nonneg hratio0 hd
  have hmul1 : ((k : ℝ) / (n : ℝ)) * (b - a) ≤ b - a := by
    simpa using mul_le_mul_of_nonneg_right hratio1 hd
  have hreassoc : (k : ℝ) * (b - a) / (n : ℝ) =
      ((k : ℝ) / (n : ℝ)) * (b - a) := by ring
  rw [intervalGridPoint]
  rw [hreassoc]
  constructor <;> nlinarith

theorem intervalGridPoint_succ_sub
    {a b : ℝ} {n k : ℕ} (hn : 0 < n) :
    intervalGridPoint a b n (k + 1) - intervalGridPoint a b n k =
      (b - a) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold intervalGridPoint
  push_cast
  field_simp
  ring

theorem intervalGridPoint_strictMono_step
    {a b : ℝ} {n k : ℕ} (hab : a < b) (hn : 0 < n) :
    intervalGridPoint a b n k < intervalGridPoint a b n (k + 1) := by
  have hwidth : 0 < (b - a) / (n : ℝ) := by
    exact div_pos (sub_pos.mpr hab) (by exact_mod_cast hn)
  linarith [intervalGridPoint_succ_sub (a := a) (b := b) (k := k) hn]

theorem intervalGridCell_subset_Icc
    {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 0 < n)
    (i : IntervalGridIndex n) :
    intervalGridCell a b n i ⊆ Icc a b := by
  intro x hx
  unfold intervalGridCell at hx
  split_ifs at hx with hi
  · have hi1 : i.1 + 1 ≤ n := by omega
    have hleft := intervalGridPoint_mem_Icc hab.le hn (Nat.le_of_lt hi)
    have hright := intervalGridPoint_mem_Icc hab.le hn hi1
    exact ⟨hleft.1.trans hx.1, hx.2.le.trans hright.2⟩
  · have hxEq : x = b := by simpa only [mem_singleton_iff] using hx
    subst x
    exact ⟨hab.le, le_rfl⟩

theorem natFloor_normalized_eq_of_mem_intervalGridCell
    {a b x : ℝ} {n : ℕ} (hab : a < b) (hn : 0 < n)
    (i : IntervalGridIndex n) (hx : x ∈ intervalGridCell a b n i) :
    ⌊(n : ℝ) * (x - a) / (b - a)⌋₊ = i.1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < b - a := sub_pos.mpr hab
  have hxIcc := intervalGridCell_subset_Icc hab hn i hx
  have hy0 : 0 ≤ (n : ℝ) * (x - a) / (b - a) :=
    div_nonneg (mul_nonneg hnR.le (sub_nonneg.mpr hxIcc.1)) hd.le
  unfold intervalGridCell at hx
  split_ifs at hx with hi
  · apply (Nat.floor_eq_iff hy0).2
    constructor
    · apply (le_div_iff₀ hd).2
      have := hx.1
      unfold intervalGridPoint at this
      have hscaled : (i.1 : ℝ) * (b - a) / (n : ℝ) ≤ x - a := by
        linarith
      have hmul := (div_le_iff₀ hnR).1 hscaled
      simpa [mul_comm] using hmul
    · apply (div_lt_iff₀ hd).2
      have := hx.2
      unfold intervalGridPoint at this
      push_cast at this
      have hscaled : x - a < ((i.1 : ℝ) + 1) * (b - a) / (n : ℝ) := by
        linarith
      have hmul := (lt_div_iff₀ hnR).1 hscaled
      simpa [mul_comm] using hmul
  · have hiEq : i.1 = n := by omega
    have hxEq : x = b := by simpa only [mem_singleton_iff] using hx
    subst x
    rw [hiEq]
    have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
    have hd0 : b - a ≠ 0 := hd.ne'
    have hnormalized : (n : ℝ) * (b - a) / (b - a) = (n : ℝ) := by
      exact mul_div_cancel_right₀ (n : ℝ) hd0
    rw [hnormalized]
    exact Nat.floor_natCast n

theorem existsUnique_mem_intervalGridCell
    {a b x : ℝ} {n : ℕ} (hab : a < b) (hn : 0 < n)
    (hx : x ∈ Icc a b) :
    ∃! i : IntervalGridIndex n, x ∈ intervalGridCell a b n i := by
  let y : ℝ := (n : ℝ) * (x - a) / (b - a)
  let q : ℕ := ⌊y⌋₊
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < b - a := sub_pos.mpr hab
  have hy0 : 0 ≤ y := by
    dsimp [y]
    exact div_nonneg (mul_nonneg hnR.le (sub_nonneg.mpr hx.1)) hd.le
  have hyN : y ≤ (n : ℝ) := by
    dsimp [y]
    apply (div_le_iff₀ hd).2
    have hxa : x - a ≤ b - a := sub_le_sub_right hx.2 a
    exact mul_le_mul_of_nonneg_left hxa hnR.le
  have hqle : q ≤ n := by
    have hfloor : (q : ℝ) ≤ y := by
      exact Nat.floor_le hy0
    exact_mod_cast hfloor.trans hyN
  let i : IntervalGridIndex n := ⟨q, Nat.lt_succ_of_le hqle⟩
  have hiMem : x ∈ intervalGridCell a b n i := by
    by_cases hq : q < n
    · unfold intervalGridCell
      change x ∈ if q < n then
        Ico (intervalGridPoint a b n q) (intervalGridPoint a b n (q + 1)) else {b}
      rw [if_pos hq]
      constructor
      · have hfloor : (q : ℝ) ≤ y := Nat.floor_le hy0
        dsimp [y] at hfloor
        unfold intervalGridPoint
        have hmul := (le_div_iff₀ hd).1 hfloor
        have hscaled : (q : ℝ) * (b - a) / (n : ℝ) ≤ x - a := by
          apply (div_le_iff₀ hnR).2
          simpa [mul_comm] using hmul
        linarith
      · have hfloor : y < (q : ℝ) + 1 := Nat.lt_floor_add_one y
        dsimp [y] at hfloor
        unfold intervalGridPoint
        push_cast
        have hmul := (div_lt_iff₀ hd).1 hfloor
        have hscaled : x - a < ((q : ℝ) + 1) * (b - a) / (n : ℝ) := by
          apply (lt_div_iff₀ hnR).2
          simpa [mul_comm] using hmul
        linarith
    · have hqEq : q = n := by omega
      have hyEq : y = (n : ℝ) := by
        apply le_antisymm hyN
        have hfloor : (q : ℝ) ≤ y := Nat.floor_le hy0
        simpa [hqEq] using hfloor
      have hxEq : x = b := by
        dsimp [y] at hyEq
        have heq := (div_eq_iff hd.ne').1 hyEq
        nlinarith
      unfold intervalGridCell
      change x ∈ if q < n then
        Ico (intervalGridPoint a b n q) (intervalGridPoint a b n (q + 1)) else {b}
      rw [if_neg hq]
      simpa only [mem_singleton_iff]
  refine ⟨i, hiMem, ?_⟩
  intro j hj
  apply Fin.ext
  have hiFloor := natFloor_normalized_eq_of_mem_intervalGridCell hab hn i hiMem
  have hjFloor := natFloor_normalized_eq_of_mem_intervalGridCell hab hn j hj
  exact hjFloor.symm.trans hiFloor

end

end Erdos1002

end

-- Erdos1002.CountControlledApproximation
section

open Filter MeasureTheory Set
open scoped Topology

namespace Erdos1002

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [IsProbabilityMeasure μ]

theorem twoParameter_close_of_count_control
    (X : ℕ → Ω → ℝ) (Y : ℕ → ℕ → Ω → ℝ)
    (C : ℕ → Ω → ℕ) (η : ℕ → ℝ)
    (hηnonneg : ∀ m, 0 ≤ η m)
    (hη : Tendsto η atTop (nhds 0))
    (hCtight : ∀ δ > 0, ∃ K : ℕ, ∀ᶠ N : ℕ in atTop,
      μ.real {ω | K < C N ω} < δ)
    (herror : ∀ m N ω,
      |X N ω - Y m N ω| ≤ η m * (C N ω : ℝ)) :
    ∀ r > 0, ∀ δ > 0,
      ∀ᶠ m : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        μ.real {ω | r ≤ ‖X N ω - Y m N ω‖} < δ := by
  intro r hr δ hδ
  obtain ⟨K, hKevent⟩ := hCtight δ hδ
  have hden : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have htarget : 0 < r / ((K : ℝ) + 1) := div_pos hr hden
  have hηevent : ∀ᶠ m : ℕ in atTop,
      η m < r / ((K : ℝ) + 1) := hη (Iio_mem_nhds htarget)
  filter_upwards [hηevent] with m hm
  filter_upwards [hKevent] with N hKN
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans_lt hKN
  intro ω hω
  by_contra hcount
  have hCle : C N ω ≤ K := Nat.le_of_not_gt hcount
  have hηK : η m * (C N ω : ℝ) ≤ η m * (K : ℝ) := by
    apply mul_le_mul_of_nonneg_left
    · exact_mod_cast hCle
    · exact hηnonneg m
  have hηKlt : η m * (K : ℝ) < r := by
    calc
      η m * (K : ℝ) ≤ η m * ((K : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (hηnonneg m)
      _ < (r / ((K : ℝ) + 1)) * ((K : ℝ) + 1) := by
        exact mul_lt_mul_of_pos_right hm hden
      _ = r := by field_simp
  have herrlt : |X N ω - Y m N ω| < r :=
    (herror m N ω).trans_lt (hηK.trans_lt hηKlt)
  simp only [Real.norm_eq_abs] at hω
  exact (not_lt_of_ge hω) herrlt

theorem count_tight_of_uniform_firstMoment
    (C : ℕ → Ω → ℕ)
    (hCint : ∀ N, Integrable (fun ω ↦ (C N ω : ℝ)) μ)
    (M : ℝ) (hM : 0 ≤ M)
    (hmean : ∀ N,
      ∫ ω, (C N ω : ℝ) ∂μ ≤ M) :
    ∀ δ > 0, ∃ K : ℕ, ∀ᶠ N : ℕ in atTop,
      μ.real {ω | K < C N ω} < δ := by
  intro δ hδ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, M / δ < K := exists_nat_gt (M / δ)
  have hKpos : 0 < (K : ℝ) := by
    have hnonneg : 0 ≤ M / δ := div_nonneg hM hδ.le
    exact hnonneg.trans_lt (by exact_mod_cast hK)
  refine ⟨K, Eventually.of_forall fun N ↦ ?_⟩
  let f : Ω → ℝ := fun ω ↦ (C N ω : ℝ)
  have hfnonneg : 0 ≤ᵐ[μ] f :=
    Eventually.of_forall fun _ω ↦ by positivity
  have hfint : Integrable f μ := hCint N
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) hfnonneg hfint (K : ℝ)
  have hset : {ω | K < C N ω} ⊆ {ω | (K : ℝ) ≤ f ω} := by
    intro ω hω
    change (K : ℝ) ≤ (C N ω : ℝ)
    exact_mod_cast (Nat.le_of_lt hω)
  have hmeasure : μ.real {ω | K < C N ω} ≤
      μ.real {ω | (K : ℝ) ≤ f ω} :=
    measureReal_mono hset (measure_ne_top _ _)
  have hmul : (K : ℝ) * μ.real {ω | K < C N ω} ≤ M := by
    calc
      (K : ℝ) * μ.real {ω | K < C N ω} ≤
          (K : ℝ) * μ.real {ω | (K : ℝ) ≤ f ω} := by
        gcongr
      _ ≤ ∫ ω, f ω ∂μ := hmarkov
      _ ≤ M := hmean N
  have hprob : μ.real {ω | K < C N ω} ≤ M / (K : ℝ) := by
    apply (le_div_iff₀ hKpos).2
    simpa only [mul_comm] using hmul
  have hMK : M / (K : ℝ) < δ := by
    apply (div_lt_iff₀ hKpos).2
    have hKr : M / δ < (K : ℝ) := by exact_mod_cast hK
    have hprod : M < (K : ℝ) * δ := (div_lt_iff₀ hδ).1 hKr
    nlinarith
  exact hprob.trans_lt hMK

end

end Erdos1002

end

-- Erdos1002.ConvergingTogether
section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Erdos1002

noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [MeasurableSpace E]
  [SeminormedAddCommGroup E] [SecondCountableTopology E]
  [BorelSpace E] [OpensMeasurableSpace E]

private theorem boundedLipschitz_map_integral_sub_le
    (U V : Ω → E) (hU : AEMeasurable U μ) (hV : AEMeasurable V μ)
    (F : E → ℝ) (M : ℝ) (L : NNReal)
    (hF_bounded : ∀ x y, dist (F x) (F y) ≤ M)
    (hF_lip : LipschitzWith L F) {r : ℝ} (hr : 0 < r) :
    |∫ x, F x ∂(μ.map U) - ∫ x, F x ∂(μ.map V)| ≤
      (L : ℝ) * r + M * μ.real {ω | r ≤ ‖U ω - V ω‖} := by
  let x₀ : E := 0
  have hF_cont : Continuous F := hF_lip.continuous
  have hIntU : Integrable (fun x ↦ F (U x)) μ := by
    refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M)
      (ae_of_all _ fun a ↦ ?_)
    specialize hF_bounded (U a) x₀
    rw [← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub (F (U a)) (F x₀)).trans hF_bounded
  have hIntV : Integrable (fun x ↦ F (V x)) μ := by
    refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M)
      (ae_of_all _ fun a ↦ ?_)
    specialize hF_bounded (V a) x₀
    rw [← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub (F (V a)) (F x₀)).trans hF_bounded
  have hIntNorm : Integrable (fun a ↦ ‖F (U a) - F (V a)‖) μ := by
    rw [integrable_norm_iff (by fun_prop)]
    exact hIntU.sub hIntV
  rw [integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop),
    ← integral_sub hIntU hIntV, ← Real.norm_eq_abs]
  calc
    ‖∫ a, F (U a) - F (V a) ∂μ‖
        ≤ ∫ a, ‖F (U a) - F (V a)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = ∫ a in {x | ‖U x - V x‖ < r}, ‖F (U a) - F (V a)‖ ∂μ +
        ∫ a in {x | r ≤ ‖U x - V x‖}, ‖F (U a) - F (V a)‖ ∂μ := by
      symm
      simp_rw [← not_lt]
      refine integral_add_compl₀ ?_ hIntNorm
      exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
    _ ≤ ∫ _a in {x | ‖U x - V x‖ < r}, (L : ℝ) * r ∂μ +
        ∫ _a in {x | r ≤ ‖U x - V x‖}, M ∂μ := by
      gcongr ?_ + ?_
      · refine setIntegral_mono_on₀ hIntNorm.integrableOn integrableOn_const ?_ ?_
        · exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
        · exact fun x hx ↦ hF_lip.norm_sub_le_of_le hx.le
      · refine setIntegral_mono hIntNorm.integrableOn integrableOn_const fun a ↦ ?_
        rw [← dist_eq_norm]
        exact hF_bounded _ _
    _ = (L : ℝ) * r * μ.real {x | ‖U x - V x‖ < r} +
        M * μ.real {x | r ≤ ‖U x - V x‖} := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        Set.univ_inter, smul_eq_mul]
      ring
    _ ≤ (L : ℝ) * r + M * μ.real {x | r ≤ ‖U x - V x‖} := by
      have hmain :
        (L : ℝ) * r * μ.real {x | ‖U x - V x‖ < r} ≤
            (L : ℝ) * r := by
        calc
          (L : ℝ) * r * μ.real {x | ‖U x - V x‖ < r} ≤
              (L : ℝ) * r * 1 := by
            exact mul_le_mul_of_nonneg_left measureReal_le_one
              (mul_nonneg (by positivity) hr.le)
          _ = (L : ℝ) * r := by ring
      linarith

theorem tendsto_map_of_convergingTogether
    (X : ℕ → Ω → E) (XA : ℕ → ℕ → Ω → E)
    (νA : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (hX : ∀ N, AEMeasurable (X N) μ)
    (hXA : ∀ A N, AEMeasurable (XA A N) μ)
    (hfixed : ∀ A, Tendsto (β := ProbabilityMeasure E)
      (fun N ↦ μ.toProbabilityMeasure.map (XA A N)) atTop (𝓝 (νA A)))
    (hlimit : Tendsto νA atTop (𝓝 ν))
    (hclose : ∀ r > 0, ∀ δ > 0,
      ∀ᶠ A in atTop, ∀ᶠ N in atTop,
        μ.real {ω | r ≤ ‖X N ω - XA A N ω‖} < δ) :
    Tendsto (β := ProbabilityMeasure E) (fun N ↦ μ.toProbabilityMeasure.map (X N)) atTop (𝓝 ν) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro F ⟨M, hMbound⟩ ⟨L, hLlip⟩
  have hM : 0 ≤ M := by
    have := hMbound (0 : E) 0
    simpa using this
  have hL0 : 0 ≤ (L : ℝ) := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r : ℝ := ε / (4 * ((L : ℝ) + 1))
  let δ : ℝ := ε / (4 * (M + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcloseA := hclose r hr δ hδ
  have hνInt := tendsto_iff_forall_lipschitz_integral_tendsto.mp hlimit
  have hνEvent : ∀ᶠ A in atTop,
      |∫ x, F x ∂(νA A : Measure E) - ∫ x, F x ∂(ν : Measure E)| < ε / 4 := by
    have ht := hνInt F ⟨M, hMbound⟩ ⟨L, hLlip⟩
    rw [Metric.tendsto_nhds] at ht
    simpa [Real.dist_eq] using ht (ε / 4) (by positivity)
  obtain ⟨A, hcloseN, hνA⟩ := (hcloseA.and hνEvent).exists
  have hfixedInt := tendsto_iff_forall_lipschitz_integral_tendsto.mp (hfixed A)
  have hfixedEvent : ∀ᶠ N in atTop,
      |∫ x, F x ∂(μ.map (XA A N)) - ∫ x, F x ∂(νA A : Measure E)| < ε / 4 := by
    have ht := hfixedInt F ⟨M, hMbound⟩ ⟨L, hLlip⟩
    rw [Metric.tendsto_nhds] at ht
    simpa [Real.dist_eq] using ht (ε / 4) (by positivity)
  filter_upwards [hcloseN, hfixedEvent] with N hprob happroxLaw
  rw [Real.dist_eq]
  have hmap := boundedLipschitz_map_integral_sub_le
    (X N) (XA A N) (hX N) (hXA A N) F M L hMbound hLlip hr
  have hsmallL : (L : ℝ) * r ≤ ε / 4 := by
    dsimp [r]
    rw [show (L : ℝ) * (ε / (4 * ((L : ℝ) + 1))) =
        ((L : ℝ) * ε) / (4 * ((L : ℝ) + 1)) by ring]
    rw [div_le_iff₀ (by positivity : 0 < 4 * ((L : ℝ) + 1))]
    nlinarith
  have hsmallM : M * δ ≤ ε / 4 := by
    dsimp [δ]
    rw [show M * (ε / (4 * (M + 1))) =
        (M * ε) / (4 * (M + 1)) by ring]
    rw [div_le_iff₀ (by positivity : 0 < 4 * (M + 1))]
    nlinarith
  have hmapδ :
      |∫ x, F x ∂(μ.map (X N)) - ∫ x, F x ∂(μ.map (XA A N))| ≤
        (L : ℝ) * r + M * δ := by
    have hmul := mul_le_mul_of_nonneg_left hprob.le hM
    nlinarith
  calc
    |∫ x, F x ∂(μ.map (X N)) - ∫ x, F x ∂(ν : Measure E)| ≤
        |∫ x, F x ∂(μ.map (X N)) - ∫ x, F x ∂(μ.map (XA A N))| +
        |∫ x, F x ∂(μ.map (XA A N)) - ∫ x, F x ∂(νA A : Measure E)| +
        |∫ x, F x ∂(νA A : Measure E) - ∫ x, F x ∂(ν : Measure E)| := by
      have h₁ := abs_sub_le
        (∫ x, F x ∂(μ.map (X N)))
        (∫ x, F x ∂(μ.map (XA A N)))
        (∫ x, F x ∂(ν : Measure E))
      have h₂ := abs_sub_le
        (∫ x, F x ∂(μ.map (XA A N)))
        (∫ x, F x ∂(νA A : Measure E))
        (∫ x, F x ∂(ν : Measure E))
      nlinarith
    _ < ((L : ℝ) * r + M * δ) + ε / 4 + ε / 4 := by
      nlinarith
    _ ≤ ε := by linarith

end

end Erdos1002

end

-- Erdos1002.FixedCutoffSmallCoordinateAssembly
section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Erdos1002

noncomputable section

local instance probabilityMeasureWeakTopologyFCSA :
    TopologicalSpace (ProbabilityMeasure ℝ) :=
  ProbabilityMeasure.instTopologicalSpace

def smallCoordinateCutoff (m : ℕ) : ℝ :=
  1 / ((m : ℝ) + 1)

theorem smallCoordinateCutoff_nonneg (m : ℕ) :
    0 ≤ smallCoordinateCutoff m := by
  unfold smallCoordinateCutoff
  positivity

theorem tendsto_smallCoordinateCutoff :
    Tendsto smallCoordinateCutoff atTop (nhds 0) := by
  change Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (nhds 0)
  have hden : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop := by
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp hden

end

end Erdos1002

end

-- Erdos1002.LevyContinuity
section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Erdos1002

noncomputable section

theorem levy_continuity_real
    (μSeq : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (hchar : ∀ t : ℝ,
      Tendsto (fun n ↦ charFun (μSeq n : Measure ℝ) t) atTop
        (nhds (charFun (μ : Measure ℝ) t))) :
    Tendsto μSeq atTop (nhds μ) := by
  exact ProbabilityMeasure.tendsto_of_tendsto_charFun hchar

end

end Erdos1002

end

-- Erdos1002.CauchyAnalysis
section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

namespace Erdos1002

noncomputable section

def cauchyLimitDensity (x : ℝ) : ℝ :=
  2 / (1 + (2 * Real.pi * x) ^ 2)

def laplaceKernel (x : ℝ) : ℂ :=
  Real.exp (-|x|)

theorem cauchyLimitDensity_nonneg (x : ℝ) : 0 ≤ cauchyLimitDensity x := by
  unfold cauchyLimitDensity
  positivity

theorem continuous_cauchyLimitDensity : Continuous cauchyLimitDensity := by
  unfold cauchyLimitDensity
  fun_prop (disch := intro x; positivity)

theorem continuous_laplaceKernel : Continuous laplaceKernel := by
  unfold laplaceKernel
  fun_prop

theorem integrable_laplaceKernel : Integrable laplaceKernel := by
  have hreal : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
    rw [← integrableOn_univ,
      ← (Iic_union_Ioi : Iic (0 : ℝ) ∪ Ioi 0 = univ), integrableOn_union]
    constructor
    · refine (integrableOn_exp_mul_Iic (a := (1 : ℝ)) zero_lt_one 0).congr_fun ?_
        measurableSet_Iic
      intro x hx
      dsimp only
      rw [abs_of_nonpos (mem_Iic.mp hx)]
      ring_nf
    · refine (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).congr_fun ?_
        measurableSet_Ioi
      intro x hx
      dsimp only
      rw [abs_of_pos (mem_Ioi.mp hx)]
      ring_nf
  exact hreal.ofReal

theorem integrable_cauchyLimitDensity : Integrable cauchyLimitDensity := by
  have h := integrable_inv_one_add_mul_sq (b := 2 * Real.pi) (by positivity)
  simpa only [cauchyLimitDensity, div_eq_mul_inv] using! h.const_mul (2 : ℝ)

theorem hasDerivAt_cauchyLimitCDF (x : ℝ) :
    HasDerivAt cauchyLimitCDF (cauchyLimitDensity x) x := by
  have hinner :
      HasDerivAt (fun y : ℝ ↦ (2 * Real.pi) * y) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hatan := (Real.hasDerivAt_arctan (2 * Real.pi * x)).comp x hinner
  have hscale := hatan.const_mul (1 / Real.pi)
  have hadd := hscale.const_add ((1 : ℝ) / 2)
  unfold cauchyLimitCDF cauchyLimitDensity
  convert! hadd using 1
  field_simp [Real.pi_ne_zero]

theorem integral_Iic_cauchyLimitDensity (c : ℝ) :
    ∫ x : ℝ in Iic c, cauchyLimitDensity x = cauchyLimitCDF c := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto'
    (a := c) (m := (0 : ℝ))
    (fun (x : ℝ) (_hx : x ∈ Iic c) ↦ hasDerivAt_cauchyLimitCDF x)
    integrable_cauchyLimitDensity.integrableOn tendsto_cauchyLimitCDF_atBot
  simpa using h

def cauchyLimitDensityMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (cauchyLimitDensity x))

theorem cauchyLimitMeasure_eq_withDensity :
    cauchyLimitMeasure = cauchyLimitDensityMeasure := by
  apply Measure.ext_of_Iic
  intro c
  rw [cauchyLimitMeasure, StieltjesFunction.measure_Iic
    cauchyLimitStieltjes tendsto_cauchyLimitCDF_atBot]
  change ENNReal.ofReal (cauchyLimitCDF c - 0) = _
  rw [sub_zero, cauchyLimitDensityMeasure, withDensity_apply _ measurableSet_Iic]
  rw [← ofReal_integral_eq_lintegral_ofReal
    integrable_cauchyLimitDensity.integrableOn
    (Filter.Eventually.of_forall (fun x ↦ cauchyLimitDensity_nonneg x))]
  rw [integral_Iic_cauchyLimitDensity]

private theorem integrable_fourier_laplaceKernel_integrand (w : ℝ) :
    Integrable (fun x : ℝ ↦
      Complex.exp ((-2 * Real.pi * x * w : ℝ) * Complex.I) * laplaceKernel x) := by
  refine integrable_laplaceKernel.bdd_mul (c := 1) (by fun_prop) ?_
  filter_upwards with x
  rw [Complex.norm_exp]
  simp

theorem fourier_laplaceKernel (w : ℝ) :
    FourierTransform.fourier laplaceKernel w = (cauchyLimitDensity w : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  rw [← integral_add_compl measurableSet_Iic
    (integrable_fourier_laplaceKernel_integrand w), compl_Iic]
  have hIic :
      (∫ x : ℝ in Iic 0,
        Complex.exp ((-2 * Real.pi * x * w : ℝ) * Complex.I) * laplaceKernel x) =
        ∫ x : ℝ in Iic 0,
          Complex.exp (((1 : ℂ) - (2 * Real.pi * w : ℝ) * Complex.I) * x) := by
    refine setIntegral_congr_fun measurableSet_Iic ?_
    intro x hx
    simp only [laplaceKernel, abs_of_nonpos (mem_Iic.mp hx), neg_neg,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hIoi :
      (∫ x : ℝ in Ioi 0,
        Complex.exp ((-2 * Real.pi * x * w : ℝ) * Complex.I) * laplaceKernel x) =
        ∫ x : ℝ in Ioi 0,
          Complex.exp (((-1 : ℂ) - (2 * Real.pi * w : ℝ) * Complex.I) * x) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    simp only [laplaceKernel, abs_of_pos (mem_Ioi.mp hx),
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hIic, hIoi]
  rw [integral_exp_mul_complex_Iic (by simp),
    integral_exp_mul_complex_Ioi (by simp)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div]
  unfold cauchyLimitDensity
  push_cast
  have hleft' :
      (1 - (Real.pi : ℂ) * (w : ℂ) * Complex.I * 2) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have hright' :
      (-1 - (Real.pi : ℂ) * (w : ℂ) * Complex.I * 2) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have hdenom' :
      (1 + (Real.pi : ℂ) ^ 2 * (w : ℂ) ^ 2 * 4) ≠ 0 := by
    exact_mod_cast
      (by positivity : (1 + Real.pi ^ 2 * w ^ 2 * 4 : ℝ) ≠ 0)
  ring_nf
  rw [inv_sub_inv hleft' hright']
  field_simp [hdenom']
  ring_nf
  rw [Complex.I_sq]
  ring

theorem integrable_cauchyLimitDensity_complex :
    Integrable (fun x : ℝ ↦ (cauchyLimitDensity x : ℂ)) :=
  integrable_cauchyLimitDensity.ofReal

theorem fourier_cauchyLimitDensity (w : ℝ) :
    FourierTransform.fourier (fun x : ℝ ↦ (cauchyLimitDensity x : ℂ)) w =
      laplaceKernel w := by
  have hpair :
      FourierTransform.fourier laplaceKernel =
        (fun x : ℝ ↦ (cauchyLimitDensity x : ℂ)) :=
    funext fourier_laplaceKernel
  have hInt : Integrable (FourierTransform.fourier laplaceKernel) := by
    rw [hpair]
    exact integrable_cauchyLimitDensity_complex
  have h := congrFun (continuous_laplaceKernel.fourierInv_fourier_eq
    integrable_laplaceKernel hInt) (-w)
  simpa only [Real.fourierInv_eq_fourier_neg, neg_neg, hpair, laplaceKernel, abs_neg] using h

theorem charFun_cauchyLimitDensityMeasure_eq_fourier (t : ℝ) :
    charFun cauchyLimitDensityMeasure t =
      FourierTransform.fourier
        (fun x : ℝ ↦ (cauchyLimitDensity x : ℂ))
        (-t / (2 * Real.pi)) := by
  rw [charFun_apply_real, cauchyLimitDensityMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul
    continuous_cauchyLimitDensity.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (cauchyLimitDensity_nonneg x)]
  simp only [Complex.real_smul, smul_eq_mul]
  rw [mul_comm (cauchyLimitDensity x : ℂ)]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

theorem charFun_cauchyLimitDensityMeasure (t : ℝ) :
    charFun cauchyLimitDensityMeasure t =
      Complex.exp (-(|t| / (2 * Real.pi) : ℝ)) := by
  rw [charFun_cauchyLimitDensityMeasure_eq_fourier,
    fourier_cauchyLimitDensity]
  unfold laplaceKernel
  rw [abs_div, abs_neg, abs_of_pos (mul_pos (by positivity) Real.pi_pos)]
  rw [Complex.ofReal_exp]
  norm_cast

theorem charFun_cauchyLimitMeasure (t : ℝ) :
    charFun cauchyLimitMeasure t =
      Complex.exp (-(|t| / (2 * Real.pi) : ℝ)) := by
  rw [cauchyLimitMeasure_eq_withDensity]
  exact charFun_cauchyLimitDensityMeasure t

theorem charFun_cauchyLimitProbability (t : ℝ) :
    charFun (cauchyLimitProbability : Measure ℝ) t =
      Complex.exp (-(|t| / (2 * Real.pi) : ℝ)) := by
  change charFun cauchyLimitMeasure t = _
  exact charFun_cauchyLimitMeasure t

end

end Erdos1002

end

-- Erdos1002.PoissonCauchyExponent
section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Erdos1002

noncomputable section

private def laplaceCosKernel (s u : ℝ) : ℝ :=
  s * Real.exp (-s * u) * (1 - Real.cos u)

private theorem laplaceCosKernel_nonneg {s u : ℝ} (hs : 0 ≤ s) :
    0 ≤ laplaceCosKernel s u := by
  unfold laplaceCosKernel
  exact mul_nonneg (mul_nonneg hs (Real.exp_pos _).le) (sub_nonneg.mpr (Real.cos_le_one u))

private theorem measurable_laplaceCosKernel :
    Measurable (fun z : ℝ × ℝ ↦ laplaceCosKernel z.1 z.2) := by
  unfold laplaceCosKernel
  fun_prop

private theorem integral_laplace_first (u : ℝ) (hu : 0 < u) :
    ∫ s : ℝ in Ioi 0, laplaceCosKernel s u = (1 - Real.cos u) / u ^ 2 := by
  have hbase := integral_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (q := (1 : ℝ)) (b := u) (by norm_num) (by norm_num) hu
  have hrewrite :
      (fun s : ℝ ↦ laplaceCosKernel s u) =
        fun s : ℝ ↦ (1 - Real.cos u) *
          (s ^ (1 : ℝ) * Real.exp (-u * s ^ (1 : ℝ))) := by
    funext s
    unfold laplaceCosKernel
    simp only [Real.rpow_one]
    have hexp : Real.exp (-s * u) = Real.exp (-u * s) := by
      congr 1
      ring
    rw [hexp]
    ring
  rw [hrewrite, integral_const_mul, hbase]
  norm_num [Real.Gamma_two]
  rfl

private theorem integral_exp_cos_Ioi (s : ℝ) (hs : 0 < s) :
    ∫ u : ℝ in Ioi 0, Real.exp (-s * u) * Real.cos u = s / (s ^ 2 + 1) := by
  let c : ℂ := (-s : ℝ) + Complex.I
  have hc : c.re < 0 := by simp [c, hs]
  have hint : IntegrableOn (fun u : ℝ ↦ Complex.exp (c * u)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi hc 0
  have hfun :
      (fun u : ℝ ↦ (Complex.exp (c * u)).re) =
        fun u : ℝ ↦ Real.exp (-s * u) * Real.cos u := by
    funext u
    rw [Complex.exp_re]
    simp [c]
  calc
    (∫ u : ℝ in Ioi 0, Real.exp (-s * u) * Real.cos u) =
        ∫ u : ℝ in Ioi 0, (Complex.exp (c * u)).re := by rw [hfun]
    _ = (∫ u : ℝ in Ioi 0, Complex.exp (c * u)).re := integral_re hint
    _ = (-Complex.exp (c * (0 : ℝ)) / c).re := by
      rw [integral_exp_mul_complex_Ioi hc]
    _ = s / (s ^ 2 + 1) := by
      simp only [neg_div, Complex.neg_re]
      simp [Complex.normSq, c]
      field_simp

private theorem integral_laplace_second (s : ℝ) (hs : 0 < s) :
    ∫ u : ℝ in Ioi 0, laplaceCosKernel s u = (1 + s ^ 2)⁻¹ := by
  have hexp :
      ∫ u : ℝ in Ioi 0, Real.exp (-s * u) = 1 / s := by
    rw [integral_exp_mul_Ioi (a := -s) (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hs.ne']
  have hExpInt := integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
  have hCosInt : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * Real.cos u) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_exp_cos_Ioi s hs]
    positivity
  unfold laplaceCosKernel
  calc
    (∫ u : ℝ in Ioi 0, s * Real.exp (-s * u) * (1 - Real.cos u)) =
        ∫ u : ℝ in Ioi 0,
          s * (Real.exp (-s * u) - Real.exp (-s * u) * Real.cos u) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      ring
    _ = s * (∫ u : ℝ in Ioi 0,
          Real.exp (-s * u) - Real.exp (-s * u) * Real.cos u) := by
      rw [integral_const_mul]
    _ = s * ((∫ u : ℝ in Ioi 0, Real.exp (-s * u)) -
          ∫ u : ℝ in Ioi 0, Real.exp (-s * u) * Real.cos u) := by
      rw [← integral_sub hExpInt hCosInt]
    _ = (1 + s ^ 2)⁻¹ := by
      rw [hexp, integral_exp_cos_Ioi s hs]
      field_simp [hs.ne']
      ring

private theorem integrableOn_laplace_second (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ laplaceCosKernel s u) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_laplace_second s hs]
  positivity

private theorem integral_one_sub_cos_div_sq :
    ∫ u : ℝ in Ioi 0, (1 - Real.cos u) / u ^ 2 = Real.pi / 2 := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hprod : Integrable (Function.uncurry laplaceCosKernel) (μ.prod μ) := by
    apply (integrable_prod_iff measurable_laplaceCosKernel.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact integrableOn_laplace_second s hs
    · apply integrable_inv_one_add_sq.integrableOn.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      change (1 + s ^ 2)⁻¹ = ∫ u in Ioi 0, ‖laplaceCosKernel s u‖
      simp only [Real.norm_eq_abs, abs_of_nonneg (laplaceCosKernel_nonneg hs.le)]
      exact (integral_laplace_second s hs).symm
  calc
    _ = ∫ u in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), laplaceCosKernel s u :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (integral_laplace_first u hu).symm
    _ = ∫ s in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), laplaceCosKernel s u :=
      (integral_integral_swap hprod).symm
    _ = ∫ s : ℝ in Ioi 0, (1 + s ^ 2)⁻¹ :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ integral_laplace_second s hs
    _ = Real.pi / 2 := by simp

theorem integral_Ioi_cos_inv_sub_one (a : ℝ) (ha : 0 ≤ a) :
    ∫ ξ : ℝ in Ioi 0, (Real.cos (a / ξ) - 1) = -Real.pi * a / 2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hinv := integral_comp_rpow_Ioi
    (g := fun ξ : ℝ ↦ Real.cos (a / ξ) - 1) (p := (-1 : ℝ)) (by norm_num)
  have hinv' :
      (∫ x : ℝ in Ioi 0, (Real.cos (a * x) - 1) / x ^ 2) =
        ∫ ξ : ℝ in Ioi 0, (Real.cos (a / ξ) - 1) := by
    rw [← hinv]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : x ≠ 0 := hx.ne'
    simp only [abs_neg, abs_one, one_mul, sub_eq_add_neg]
    norm_num
    rw [Real.rpow_neg hx.le]
    simp only [Real.rpow_one]
    field_simp [hx0]
  rw [← hinv']
  have hscale := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ (1 - Real.cos u) / u ^ 2) 0 ha
  have hscale' :
      (∫ x : ℝ in Ioi 0, (1 - Real.cos (a * x)) / (a * x) ^ 2) =
        a⁻¹ * (Real.pi / 2) := by
    simpa only [mul_zero, inv_smul_smul₀, smul_eq_mul,
      integral_one_sub_cos_div_sq] using hscale
  calc
    (∫ x : ℝ in Ioi 0, (Real.cos (a * x) - 1) / x ^ 2) =
        -(∫ x : ℝ in Ioi 0, (1 - Real.cos (a * x)) / x ^ 2) := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      ring
    _ = -(a ^ 2 *
        ∫ x : ℝ in Ioi 0, (1 - Real.cos (a * x)) / (a * x) ^ 2) := by
      congr 1
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx0 : x ≠ 0 := hx.ne'
      field_simp [ha.ne', hx0]
    _ = -Real.pi * a / 2 := by
      rw [hscale']
      field_simp [ha.ne']

theorem tendsto_intervalIntegral_cos_inv_sub_one (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun A : ℝ ↦ ∫ ξ : ℝ in 0..A, (Real.cos (a / ξ) - 1)) atTop
      (𝓝 (-Real.pi * a / 2)) := by
  rw [← integral_Ioi_cos_inv_sub_one a ha]
  apply intervalIntegral_tendsto_integral_Ioi 0 _ tendsto_id
  rcases ha.eq_or_lt with rfl | ha
  · simp
  · apply Integrable.of_integral_ne_zero
    rw [integral_Ioi_cos_inv_sub_one a ha.le]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero) ha.ne') (by norm_num)

end

end Erdos1002

end

-- Erdos1002.AnnularCompoundPoisson
section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Erdos1002

noncomputable section

open ProbabilityTheory

def signedAnnulusSet (ε A : ℝ) : Set ℝ :=
  Ioo (-A) (-ε) ∪ Ioo ε A

theorem measurableSet_signedAnnulusSet (ε A : ℝ) :
    MeasurableSet (signedAnnulusSet ε A) := by
  exact measurableSet_Ioo.union measurableSet_Ioo

def signedAnnulusFiniteMeasure (ε A : ℝ) : FiniteMeasure ℝ :=
  ⟨volume.restrict (signedAnnulusSet ε A), by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    refine (measure_union_le (μ := volume)
      (Ioo (-A) (-ε)) (Ioo ε A)).trans_lt ?_
    rw [Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩

@[simp]
theorem signedAnnulusFiniteMeasure_toMeasure (ε A : ℝ) :
    (signedAnnulusFiniteMeasure ε A : Measure ℝ) =
      volume.restrict (signedAnnulusSet ε A) :=
  rfl

theorem disjoint_signedAnnulus_halves {ε A : ℝ} (hε : 0 ≤ ε) :
    Disjoint (Ioo (-A) (-ε)) (Ioo ε A) := by
  rw [Set.disjoint_left]
  intro x hxneg hxpos
  linarith [hxneg.2, hxpos.1]

theorem signedAnnulusFiniteMeasure_mass
    {ε A : ℝ} (hε : 0 ≤ ε) (hεA : ε < A) :
    (signedAnnulusFiniteMeasure ε A).mass =
      Real.toNNReal (2 * (A - ε)) := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass]
  change (volume.restrict (signedAnnulusSet ε A)) univ = _
  rw [Measure.restrict_apply_univ, signedAnnulusSet,
    measure_union (disjoint_signedAnnulus_halves hε) measurableSet_Ioo,
    Real.volume_Ioo, Real.volume_Ioo]
  rw [← ENNReal.ofReal_add (by linarith : 0 ≤ -ε - -A)
    (by linarith : 0 ≤ A - ε)]
  rw [show -ε - -A + (A - ε) = 2 * (A - ε) by ring]
  rfl

theorem signedAnnulusFiniteMeasure_ne_zero
    {ε A : ℝ} (hε : 0 ≤ ε) (hεA : ε < A) :
    signedAnnulusFiniteMeasure ε A ≠ 0 := by
  rw [← FiniteMeasure.mass_nonzero_iff,
    signedAnnulusFiniteMeasure_mass hε hεA]
  exact ne_of_gt (by
    rw [Real.toNNReal_pos]
    linarith)

def signedAnnularMarkProbability (ε A : ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  (signedAnnulusFiniteMeasure ε A).normalize.prod uniform01

def signedAnnularJumpKernel (xu : ℝ × ℝ) : ℝ :=
  markedShotKernel (0, xu.1, xu.2)

theorem measurable_signedAnnularJumpKernel :
    Measurable signedAnnularJumpKernel := by
  exact measurable_markedShotKernel.comp
    (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))

def signedAnnularJumpProbability (ε A : ℝ) : ProbabilityMeasure ℝ :=
  (signedAnnularMarkProbability ε A).map signedAnnularJumpKernel

def annularPoissonRate (ε A : ℝ) : NNReal :=
  Real.toNNReal (2 * (A - ε) / (Real.pi ^ 2 / 6))

def annularCompoundPoissonProbability (ε A : ℝ) : ProbabilityMeasure ℝ :=
  continuousCompoundPoissonProbability (annularPoissonRate ε A)
    (signedAnnularJumpProbability ε A)

def cutoffCompoundPoissonProbability (A : ℝ) : ProbabilityMeasure ℝ :=
  annularCompoundPoissonProbability 0 A

def signedAnnularExponentIntegrand (t : ℝ) (xu : ℝ × ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * signedAnnularJumpKernel xu * Complex.I) - 1

theorem measurable_signedAnnularExponentIntegrand (t : ℝ) :
    Measurable (signedAnnularExponentIntegrand t) := by
  unfold signedAnnularExponentIntegrand
  exact (((measurable_const.mul
    measurable_signedAnnularJumpKernel.complex_ofReal).mul
      measurable_const).cexp).sub measurable_const

private theorem integrable_signedAnnularProbChar_raw
    (ε A t : ℝ) :
    Integrable
      (fun xu : ℝ × ℝ ↦
        Complex.exp ((t : ℂ) * signedAnnularJumpKernel xu * Complex.I))
      ((signedAnnulusFiniteMeasure ε A : Measure ℝ).prod uniform01Measure) := by
  refine (integrable_const (1 : ℝ)).mono
    (((measurable_const.mul
      measurable_signedAnnularJumpKernel.complex_ofReal).mul
        measurable_const).cexp.aestronglyMeasurable) ?_
  filter_upwards with xu
  rw [Complex.norm_exp]
  simp

theorem integrable_signedAnnularExponentIntegrand_raw
    (ε A t : ℝ) :
    Integrable (signedAnnularExponentIntegrand t)
      ((signedAnnulusFiniteMeasure ε A : Measure ℝ).prod uniform01Measure) := by
  exact (integrable_signedAnnularProbChar_raw ε A t).sub
    (integrable_const (1 : ℂ))

theorem signedAnnularMarkProbability_toMeasure
    {ε A : ℝ} (hε : 0 ≤ ε) (hεA : ε < A) :
    (signedAnnularMarkProbability ε A : Measure (ℝ × ℝ)) =
      ((signedAnnulusFiniteMeasure ε A).mass⁻¹ : NNReal) •
        ((signedAnnulusFiniteMeasure ε A : Measure ℝ).prod uniform01Measure) := by
  rw [signedAnnularMarkProbability, ProbabilityMeasure.toMeasure_prod,
    FiniteMeasure.toMeasure_normalize_eq_of_nonzero _
      (signedAnnulusFiniteMeasure_ne_zero hε hεA),
    ]
  change (((((signedAnnulusFiniteMeasure ε A).mass⁻¹ : NNReal) : ENNReal) •
      (signedAnnulusFiniteMeasure ε A : Measure ℝ)).prod uniform01Measure) =
    ((((signedAnnulusFiniteMeasure ε A).mass⁻¹ : NNReal) : ENNReal) •
      ((signedAnnulusFiniteMeasure ε A : Measure ℝ).prod uniform01Measure))
  exact Measure.prod_smul_left _

theorem coe_annularPoissonRate
    {ε A : ℝ} (hεA : ε < A) :
    (annularPoissonRate ε A : ℝ) =
      2 * (A - ε) / (Real.pi ^ 2 / 6) := by
  rw [annularPoissonRate, Real.coe_toNNReal]
  exact div_nonneg (by linarith) (by positivity)

theorem charFun_signedAnnularJumpProbability_sub_one
    {ε A : ℝ} (hε : 0 ≤ ε) (hεA : ε < A) (t : ℝ) :
    charFun (signedAnnularJumpProbability ε A : Measure ℝ) t - 1 =
      (((signedAnnulusFiniteMeasure ε A).mass⁻¹ : NNReal) : ℝ) •
        (∫ xu : ℝ × ℝ, signedAnnularExponentIntegrand t xu
          ∂((signedAnnulusFiniteMeasure ε A : Measure ℝ).prod
            uniform01Measure)) := by
  rw [charFun_apply_real, signedAnnularJumpProbability,
    ProbabilityMeasure.toMeasure_map]
  rw [integral_map measurable_signedAnnularJumpKernel.aemeasurable (by fun_prop)]
  have hExp : Integrable
      (fun xu : ℝ × ℝ ↦
        Complex.exp ((t : ℂ) * signedAnnularJumpKernel xu * Complex.I))
      (signedAnnularMarkProbability ε A : Measure (ℝ × ℝ)) := by
    refine (integrable_const (1 : ℝ)).mono
      (((measurable_const.mul
        measurable_signedAnnularJumpKernel.complex_ofReal).mul
          measurable_const).cexp.aestronglyMeasurable) ?_
    filter_upwards with xu
    rw [Complex.norm_exp]
    simp
  have hOne : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℂ))
      (signedAnnularMarkProbability ε A : Measure (ℝ × ℝ)) :=
    integrable_const (1 : ℂ)
  calc
    (∫ xu : ℝ × ℝ,
        Complex.exp ((t : ℂ) * signedAnnularJumpKernel xu * Complex.I)
        ∂(signedAnnularMarkProbability ε A : Measure (ℝ × ℝ))) - 1 =
        (∫ xu : ℝ × ℝ,
          Complex.exp ((t : ℂ) * signedAnnularJumpKernel xu * Complex.I)
          ∂(signedAnnularMarkProbability ε A : Measure (ℝ × ℝ))) -
          ∫ _xu : ℝ × ℝ, (1 : ℂ)
            ∂(signedAnnularMarkProbability ε A : Measure (ℝ × ℝ)) := by simp
    _ = ∫ xu : ℝ × ℝ, signedAnnularExponentIntegrand t xu
          ∂(signedAnnularMarkProbability ε A : Measure (ℝ × ℝ)) := by
      unfold signedAnnularExponentIntegrand
      exact (integral_sub hExp hOne).symm
    _ = _ := by
      rw [signedAnnularMarkProbability_toMeasure hε hεA,
        integral_smul_nnreal_measure]
      simp only [NNReal.smul_def]

def signedAnnularPoissonExponent (ε A t : ℝ) : ℂ :=
  (1 / (Real.pi ^ 2 / 6) : ℝ) •
    (∫ xu : ℝ × ℝ, signedAnnularExponentIntegrand t xu
      ∂((signedAnnulusFiniteMeasure ε A : Measure ℝ).prod uniform01Measure))

theorem charFun_annularCompoundPoissonProbability
    {ε A : ℝ} (hε : 0 ≤ ε) (hεA : ε < A) (t : ℝ) :
    charFun (annularCompoundPoissonProbability ε A : Measure ℝ) t =
      Complex.exp (signedAnnularPoissonExponent ε A t) := by
  rw [annularCompoundPoissonProbability,
    charFun_continuousCompoundPoissonProbability,
    charFun_signedAnnularJumpProbability_sub_one hε hεA]
  congr 1
  unfold signedAnnularPoissonExponent
  rw [coe_annularPoissonRate hεA,
    signedAnnulusFiniteMeasure_mass hε hεA]
  simp only [Complex.real_smul]
  simp only [NNReal.coe_inv]
  have hm : 0 ≤ 2 * (A - ε) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr hεA.le)
  rw [Real.coe_toNNReal (2 * (A - ε)) hm]
  push_cast
  have hdiffR : A - ε ≠ 0 := ne_of_gt (sub_pos.mpr hεA)
  have hdiffC : ((A - ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdiffR
  have hsubC : (↑A - ↑ε : ℂ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hεA.ne')
  field_simp [hdiffR, hdiffC, hsubC, Real.pi_ne_zero]

theorem antitone_smallCoordinateCutoff :
    Antitone smallCoordinateCutoff := by
  intro m n hmn
  unfold smallCoordinateCutoff
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hden : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hmn 1
  exact one_div_le_one_div_of_le hmpos hden

theorem monotone_signedAnnulusSet_smallCoordinateCutoff (A : ℝ) :
    Monotone (fun m : ℕ ↦ signedAnnulusSet (smallCoordinateCutoff m) A) := by
  intro m n hmn x hx
  have hcut := antitone_smallCoordinateCutoff hmn
  rcases hx with hx | hx
  · exact Or.inl ⟨hx.1, by linarith [hx.2, hcut]⟩
  · exact Or.inr ⟨by linarith [hx.1, hcut], hx.2⟩

theorem iUnion_signedAnnulusSet_smallCoordinateCutoff
    {A : ℝ} (_hA : 0 < A) :
    (⋃ m : ℕ, signedAnnulusSet (smallCoordinateCutoff m) A) =
      signedAnnulusSet 0 A := by
  apply Set.Subset.antisymm
  · rw [iUnion_subset_iff]
    intro m x hx
    have hcut := smallCoordinateCutoff_nonneg m
    rcases hx with hx | hx
    · exact Or.inl ⟨hx.1, by linarith [hx.2, hcut]⟩
    · exact Or.inr ⟨by linarith [hx.1, hcut], hx.2⟩
  · intro x hx
    rcases hx with hx | hx
    · have hxpos : 0 < -x := by linarith [hx.2]
      have he : ∀ᶠ m : ℕ in atTop, smallCoordinateCutoff m < -x :=
        tendsto_smallCoordinateCutoff.eventually_lt_const hxpos
      rcases (eventually_atTop.1 he) with ⟨m, hm⟩
      rw [mem_iUnion]
      exact ⟨m, Or.inl ⟨hx.1, by linarith [hm m le_rfl]⟩⟩
    · have hxpos : 0 < x := by linarith [hx.1]
      have he : ∀ᶠ m : ℕ in atTop, smallCoordinateCutoff m < x :=
        tendsto_smallCoordinateCutoff.eventually_lt_const hxpos
      rcases (eventually_atTop.1 he) with ⟨m, hm⟩
      rw [mem_iUnion]
      exact ⟨m, Or.inr ⟨hm m le_rfl, hx.2⟩⟩

theorem tendsto_integral_signedAnnularExponentIntegrand_smallCoordinateCutoff
    {A : ℝ} (hA : 0 < A) (t : ℝ) :
    Tendsto
      (fun m : ℕ ↦
        ∫ xu : ℝ × ℝ, signedAnnularExponentIntegrand t xu
          ∂((signedAnnulusFiniteMeasure (smallCoordinateCutoff m) A : Measure ℝ).prod
            uniform01Measure))
      atTop
      (nhds (∫ xu : ℝ × ℝ, signedAnnularExponentIntegrand t xu
        ∂((signedAnnulusFiniteMeasure 0 A : Measure ℝ).prod uniform01Measure))) := by
  let s : ℕ → Set (ℝ × ℝ) := fun m ↦
    signedAnnulusSet (smallCoordinateCutoff m) A ×ˢ (univ : Set ℝ)
  have hsmeas : ∀ m, MeasurableSet (s m) := fun m ↦
    (measurableSet_signedAnnulusSet _ _).prod MeasurableSet.univ
  have hsmono : Monotone s := by
    intro m n hmn
    exact Set.prod_mono (monotone_signedAnnulusSet_smallCoordinateCutoff A hmn)
      (Subset.rfl)
  have hsUnion : (⋃ m, s m) = signedAnnulusSet 0 A ×ˢ (univ : Set ℝ) := by
    ext xu
    simp only [s, mem_iUnion, mem_prod, mem_univ, and_true]
    rw [← mem_iUnion]
    exact Set.ext_iff.mp (iUnion_signedAnnulusSet_smallCoordinateCutoff hA) xu.1
  have hInt : IntegrableOn (signedAnnularExponentIntegrand t)
      (⋃ m, s m) (volume.prod uniform01Measure) := by
    rw [hsUnion]
    have hraw := integrable_signedAnnularExponentIntegrand_raw 0 A t
    rw [signedAnnulusFiniteMeasure_toMeasure,
      show uniform01Measure = uniform01Measure.restrict univ by simp,
      Measure.prod_restrict] at hraw
    exact hraw
  have hlim := tendsto_setIntegral_of_monotone hsmeas hsmono hInt
  rw [hsUnion] at hlim
  have hprod (ε : ℝ) :
      (signedAnnulusFiniteMeasure ε A : Measure ℝ).prod uniform01Measure =
        (volume.prod uniform01Measure).restrict
          (signedAnnulusSet ε A ×ˢ (univ : Set ℝ)) := by
    rw [signedAnnulusFiniteMeasure_toMeasure]
    calc
      (volume.restrict (signedAnnulusSet ε A)).prod uniform01Measure =
          (volume.restrict (signedAnnulusSet ε A)).prod
            (uniform01Measure.restrict univ) := by rw [Measure.restrict_univ]
      _ = (volume.prod uniform01Measure).restrict
          (signedAnnulusSet ε A ×ˢ (univ : Set ℝ)) :=
        Measure.prod_restrict _ _
  have hsource :
      (fun m : ℕ ↦
        ∫ xu : ℝ × ℝ, signedAnnularExponentIntegrand t xu
          ∂((signedAnnulusFiniteMeasure (smallCoordinateCutoff m) A : Measure ℝ).prod
            uniform01Measure)) =
      (fun m : ℕ ↦ ∫ xu : ℝ × ℝ in s m,
        signedAnnularExponentIntegrand t xu ∂(volume.prod uniform01Measure)) := by
    funext m
    rw [hprod]
  have htarget :
      (∫ xu : ℝ × ℝ, signedAnnularExponentIntegrand t xu
        ∂((signedAnnulusFiniteMeasure 0 A : Measure ℝ).prod uniform01Measure)) =
      ∫ xu : ℝ × ℝ in signedAnnulusSet 0 A ×ˢ (univ : Set ℝ),
        signedAnnularExponentIntegrand t xu ∂(volume.prod uniform01Measure) := by
    rw [hprod]
  rw [hsource, htarget]
  exact hlim

theorem tendsto_signedAnnularPoissonExponent_smallCoordinateCutoff
    {A : ℝ} (hA : 0 < A) (t : ℝ) :
    Tendsto
      (fun m : ℕ ↦ signedAnnularPoissonExponent
        (smallCoordinateCutoff m) A t)
      atTop (nhds (signedAnnularPoissonExponent 0 A t)) := by
  unfold signedAnnularPoissonExponent
  exact (tendsto_integral_signedAnnularExponentIntegrand_smallCoordinateCutoff hA t).const_smul
    (1 / (Real.pi ^ 2 / 6) : ℝ)

theorem tendsto_annularCompoundPoissonProbability_smallCoordinateCutoff
    {A : ℝ} (hA : 0 < A) :
    Tendsto
      (fun m : ℕ ↦ annularCompoundPoissonProbability
        (smallCoordinateCutoff m) A)
      atTop (nhds (cutoffCompoundPoissonProbability A)) := by
  apply levy_continuity_real
  intro t
  have hcut : ∀ᶠ m : ℕ in atTop, smallCoordinateCutoff m < A :=
    tendsto_smallCoordinateCutoff.eventually_lt_const hA
  have hexp : Tendsto
      (fun m : ℕ ↦ Complex.exp
        (signedAnnularPoissonExponent (smallCoordinateCutoff m) A t))
      atTop (nhds (Complex.exp (signedAnnularPoissonExponent 0 A t))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_signedAnnularPoissonExponent_smallCoordinateCutoff hA t)
  rw [cutoffCompoundPoissonProbability,
    charFun_annularCompoundPoissonProbability (le_refl 0) hA]
  apply hexp.congr'
  filter_upwards [hcut] with m hm
  rw [charFun_annularCompoundPoissonProbability
    (smallCoordinateCutoff_nonneg m) hm]

theorem signedAnnularExponentIntegrand_neg_add
    (t x u : ℝ) :
    signedAnnularExponentIntegrand t (-x, u) +
        signedAnnularExponentIntegrand t (x, u) =
      ((2 * (Real.cos (t * bernoulliMark u / x) - 1) : ℝ) : ℂ) := by
  unfold signedAnnularExponentIntegrand signedAnnularJumpKernel markedShotKernel
  have hdiv : bernoulliMark u / -x = -(bernoulliMark u / x) := by ring
  rw [hdiv]
  push_cast
  rw [show (↑t : ℂ) * (-(↑(bernoulliMark u) / ↑x)) * Complex.I =
      -((↑t : ℂ) * (↑(bernoulliMark u) / ↑x)) * Complex.I by ring]
  have hy : (↑t : ℂ) * (↑(bernoulliMark u) / ↑x) =
      ((t * bernoulliMark u / x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hy]
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

theorem integrableOn_signedAnnularExponentIntegrand_section
    (ε A t u : ℝ) :
    IntegrableOn (fun x : ℝ ↦ signedAnnularExponentIntegrand t (x, u))
      (signedAnnulusSet ε A) volume := by
  have hfinite : volume (signedAnnulusSet ε A) ≠ ∞ := by
    have h := measure_ne_top (signedAnnulusFiniteMeasure ε A : Measure ℝ) univ
    simpa only [signedAnnulusFiniteMeasure_toMeasure,
      Measure.restrict_apply_univ] using h
  apply Measure.integrableOn_of_bounded hfinite
    ((measurable_signedAnnularExponentIntegrand t).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  filter_upwards with x
  unfold signedAnnularExponentIntegrand
  calc
    ‖Complex.exp ((t : ℂ) * signedAnnularJumpKernel (x, u) * Complex.I) - 1‖ ≤
        ‖Complex.exp ((t : ℂ) * signedAnnularJumpKernel (x, u) * Complex.I)‖ +
          ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by
      rw [Complex.norm_exp]
      norm_num

theorem integral_signedAnnularExponentIntegrand_section_zero
    {A : ℝ} (hA : 0 < A) (t u : ℝ) :
    (∫ x : ℝ, signedAnnularExponentIntegrand t (x, u)
      ∂(signedAnnulusFiniteMeasure 0 A : Measure ℝ)) =
      ∫ x : ℝ in 0..A,
        ((2 * (Real.cos (t * bernoulliMark u / x) - 1) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun x ↦ signedAnnularExponentIntegrand t (x, u)
  have hfull : IntegrableOn f (signedAnnulusSet 0 A) volume :=
    integrableOn_signedAnnularExponentIntegrand_section 0 A t u
  have hneg : IntegrableOn f (Ioo (-A) 0) volume := by
    apply hfull.mono_set
    intro x hx
    exact Or.inl (by simpa only [neg_zero] using hx)
  have hpos : IntegrableOn f (Ioo 0 A) volume := by
    apply hfull.mono_set
    intro x hx
    exact Or.inr hx
  have hnegInt : IntervalIntegrable f volume (-A) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr hneg
  have hposInt : IntervalIntegrable f volume 0 A :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hA.le).mpr hpos
  have hnegCompInt : IntervalIntegrable (fun x ↦ f (-x)) volume 0 A := by
    have h := (IntervalIntegrable.iff_comp_neg (f := f) (a := -A) (b := 0)).mp hnegInt
    simpa only [neg_neg, neg_zero] using h.symm
  rw [signedAnnulusFiniteMeasure_toMeasure]
  change (∫ x : ℝ in signedAnnulusSet 0 A, f x) = _
  rw [signedAnnulusSet,
    setIntegral_union (disjoint_signedAnnulus_halves (le_refl 0)) measurableSet_Ioo
      (by simpa only [neg_zero] using hneg) hpos]
  simp only [neg_zero]
  have hnegSet : (∫ x : ℝ in Ioo (-A) 0, f x) = ∫ x : ℝ in -A..0, f x := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have hposSet : (∫ x : ℝ in Ioo 0 A, f x) = ∫ x : ℝ in 0..A, f x := by
    rw [intervalIntegral.integral_of_le hA.le, integral_Ioc_eq_integral_Ioo]
  rw [hnegSet, hposSet]
  have hreflect : (∫ x : ℝ in -A..0, f x) = ∫ x : ℝ in 0..A, f (-x) := by
    simpa only [neg_zero] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := A) f).symm
  rw [hreflect]
  rw [← intervalIntegral.integral_add hnegCompInt hposInt]
  apply intervalIntegral.integral_congr
  intro x _hx
  exact signedAnnularExponentIntegrand_neg_add t x u

theorem integral_signedAnnularExponentIntegrand_zero_eq_cosine
    {A : ℝ} (hA : 0 < A) (t : ℝ) :
    (∫ xu : ℝ × ℝ, signedAnnularExponentIntegrand t xu
      ∂((signedAnnulusFiniteMeasure 0 A : Measure ℝ).prod uniform01Measure)) =
      ((2 * (∫ u : ℝ in 0..1,
        ∫ x : ℝ in 0..A,
          (Real.cos (t * bernoulliMark u / x) - 1)) : ℝ) : ℂ) := by
  have hraw := integrable_signedAnnularExponentIntegrand_raw 0 A t
  calc
    (∫ xu : ℝ × ℝ, signedAnnularExponentIntegrand t xu
        ∂((signedAnnulusFiniteMeasure 0 A : Measure ℝ).prod uniform01Measure)) =
        ∫ u : ℝ, ∫ x : ℝ, signedAnnularExponentIntegrand t (x, u)
          ∂(signedAnnulusFiniteMeasure 0 A : Measure ℝ) ∂uniform01Measure :=
      integral_prod_symm _ hraw
    _ = ∫ u : ℝ,
        (∫ x : ℝ in 0..A,
          ((2 * (Real.cos (t * bernoulliMark u / x) - 1) : ℝ) : ℂ))
        ∂uniform01Measure := by
      apply integral_congr_ae
      filter_upwards with u
      exact integral_signedAnnularExponentIntegrand_section_zero hA t u
    _ = ∫ u : ℝ in 0..1,
        (∫ x : ℝ in 0..A,
          ((2 * (Real.cos (t * bernoulliMark u / x) - 1) : ℝ) : ℂ)) := by
      rw [uniform01Measure]
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    _ = ∫ u : ℝ in 0..1,
        ((2 * (∫ x : ℝ in 0..A,
          (Real.cos (t * bernoulliMark u / x) - 1)) : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro u _hu
      dsimp only
      rw [intervalIntegral.integral_ofReal,
        intervalIntegral.integral_const_mul]
    _ = ((2 * (∫ u : ℝ in 0..1,
        ∫ x : ℝ in 0..A,
          (Real.cos (t * bernoulliMark u / x) - 1)) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_ofReal,
        intervalIntegral.integral_const_mul]

theorem signedAnnularPoissonExponent_zero_eq_cosine
    {A : ℝ} (hA : 0 < A) (t : ℝ) :
    signedAnnularPoissonExponent 0 A t =
      (((2 / (Real.pi ^ 2 / 6)) *
        (∫ u : ℝ in 0..1,
          ∫ x : ℝ in 0..A,
            (Real.cos (t * bernoulliMark u / x) - 1)) : ℝ) : ℂ) := by
  unfold signedAnnularPoissonExponent
  rw [integral_signedAnnularExponentIntegrand_zero_eq_cosine hA t]
  simp only [Complex.real_smul]
  push_cast
  ring

def positiveCosineTruncation (B t u : ℝ) : ℝ :=
  ∫ x : ℝ in Ioo 0 B, (1 - Real.cos (t * bernoulliMark u / x))

theorem integrableOn_positiveCosineIntegrand
    (B t u : ℝ) :
    IntegrableOn (fun x : ℝ ↦ 1 - Real.cos (t * bernoulliMark u / x))
      (Ioo 0 B) volume := by
  apply Measure.integrableOn_of_bounded (M := 2) measure_Ioo_lt_top.ne
    (measurable_const.sub
      (((measurable_const.mul
        (bernoulliMark_measurable.comp measurable_const)).div
          measurable_id).cos)).aestronglyMeasurable
  filter_upwards with x
  change ‖1 - Real.cos (t * bernoulliMark u / x)‖ ≤ (2 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  linarith [Real.neg_one_le_cos (t * bernoulliMark u / x)]

theorem positiveCosineTruncation_eq_neg_intervalIntegral
    {B : ℝ} (hB : 0 ≤ B) (t u : ℝ) :
    positiveCosineTruncation B t u =
      -(∫ x : ℝ in 0..B,
        (Real.cos (t * bernoulliMark u / x) - 1)) := by
  unfold positiveCosineTruncation
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hB,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x _hx
  ring

theorem intervalIntegral_cosine_eq_abs_parameter
    (B t u : ℝ) :
    (∫ x : ℝ in 0..B,
      (Real.cos (t * bernoulliMark u / x) - 1)) =
      ∫ x : ℝ in 0..B,
        (Real.cos ((|t| * bernoulliMark u) / x) - 1) := by
  apply intervalIntegral.integral_congr
  intro x _hx
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · have ht' : t ≤ 0 := le_of_not_ge ht
    rw [abs_of_nonpos ht']
    dsimp only
    rw [show (-t * bernoulliMark u) / x =
      -(t * bernoulliMark u / x) by ring, Real.cos_neg]

theorem tendsto_positiveCosineTruncation_nat (t u : ℝ) :
    Tendsto (fun n : ℕ ↦ positiveCosineTruncation (n : ℝ) t u)
      atTop (nhds (Real.pi * |t| * bernoulliMark u / 2)) := by
  let a : ℝ := |t| * bernoulliMark u
  have ha : 0 ≤ a := mul_nonneg (abs_nonneg t) (bernoulliMark_nonneg u)
  have hbase := (tendsto_intervalIntegral_cos_inv_sub_one a ha).comp
    tendsto_natCast_atTop_atTop
  have hneg := hbase.neg
  have hseq : (fun n : ℕ ↦ positiveCosineTruncation (n : ℝ) t u) =
      (fun n : ℕ ↦ -(∫ x : ℝ in 0..(n : ℝ),
        (Real.cos (a / x) - 1))) := by
    funext n
    rw [positiveCosineTruncation_eq_neg_intervalIntegral (by positivity),
      intervalIntegral_cosine_eq_abs_parameter]
  rw [hseq]
  have hlim : -(-Real.pi * a / 2) =
      Real.pi * |t| * bernoulliMark u / 2 := by
    dsimp [a]
    ring
  simpa only [Function.comp_apply, hlim] using hneg

theorem monotone_positiveCosineTruncation_nat (t u : ℝ) :
    Monotone (fun n : ℕ ↦ positiveCosineTruncation (n : ℝ) t u) := by
  intro n m hnm
  unfold positiveCosineTruncation
  apply setIntegral_mono_set
    (integrableOn_positiveCosineIntegrand (m : ℝ) t u)
  · filter_upwards with x
    exact sub_nonneg.mpr (Real.cos_le_one _)
  · filter_upwards with x hx
    have hcast : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    exact ⟨hx.1, hx.2.trans_le hcast⟩

theorem integrable_positiveCosineTruncation_nat (n : ℕ) (t : ℝ) :
    Integrable (fun u : ℝ ↦ positiveCosineTruncation (n : ℝ) t u)
      uniform01Measure := by
  let μn : Measure ℝ := volume.restrict (Ioo 0 (n : ℝ))
  let F : ℝ × ℝ → ℝ := fun ux ↦
    1 - Real.cos (t * bernoulliMark ux.1 / ux.2)
  have hF : Integrable F (uniform01Measure.prod μn) := by
    refine (integrable_const (2 : ℝ)).mono ?_ ?_
    · exact (measurable_const.sub
        (((measurable_const.mul
          (bernoulliMark_measurable.comp measurable_fst)).div
            measurable_snd).cos)).aestronglyMeasurable
    · filter_upwards with ux
      dsimp [F]
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
      norm_num
      linarith [Real.neg_one_le_cos (t * bernoulliMark ux.1 / ux.2)]
  have hinner := hF.integral_prod_left
  refine hinner.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp [F, μn, positiveCosineTruncation]

theorem integrable_poissonCosineLimit (t : ℝ) :
    Integrable (fun u : ℝ ↦ Real.pi * |t| * bernoulliMark u / 2)
      uniform01Measure := by
  refine (integrable_const (Real.pi * |t| / 16)).mono
    (((measurable_const.mul measurable_const).mul bernoulliMark_measurable).div_const
      2).aestronglyMeasurable ?_
  filter_upwards with u
  simp only [Real.norm_eq_abs]
  have hV := abs_bernoulliMark_le_one_eighth u
  rw [abs_of_nonneg (bernoulliMark_nonneg u)] at hV
  have hc : 0 ≤ Real.pi * |t| := mul_nonneg Real.pi_pos.le (abs_nonneg t)
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hc (bernoulliMark_nonneg u)) (by norm_num)),
    abs_of_nonneg (div_nonneg hc (by norm_num))]
  calc
    Real.pi * |t| * bernoulliMark u / 2 ≤
        Real.pi * |t| * (1 / 8) / 2 := by gcongr
    _ = Real.pi * |t| / 16 := by ring

theorem integral_poissonCosineLimit (t : ℝ) :
    (∫ u : ℝ, Real.pi * |t| * bernoulliMark u / 2
      ∂uniform01Measure) = Real.pi * |t| / 24 := by
  have hfun : (fun u : ℝ ↦ Real.pi * |t| * bernoulliMark u / 2) =
      (fun u : ℝ ↦ (Real.pi * |t| / 2) * bernoulliMark u) := by
    funext u
    ring
  rw [hfun, uniform01Measure]
  change (∫ u : ℝ in Ioo 0 1,
    (Real.pi * |t| / 2) * bernoulliMark u) = _
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_const_mul, integral_bernoulliMark]
  ring

theorem tendsto_integral_positiveCosineTruncation_nat (t : ℝ) :
    Tendsto
      (fun n : ℕ ↦ ∫ u : ℝ, positiveCosineTruncation (n : ℝ) t u
        ∂uniform01Measure)
      atTop (nhds (Real.pi * |t| / 24)) := by
  have h := integral_tendsto_of_tendsto_of_monotone
    (fun n ↦ integrable_positiveCosineTruncation_nat n t)
    (integrable_poissonCosineLimit t)
    (Filter.Eventually.of_forall fun u ↦ monotone_positiveCosineTruncation_nat t u)
    (Filter.Eventually.of_forall fun u ↦ tendsto_positiveCosineTruncation_nat t u)
  rw [integral_poissonCosineLimit] at h
  exact h

theorem doubleCosineInterval_eq_neg_integral_positiveCosineTruncation
    (n : ℕ) (t : ℝ) :
    (∫ u : ℝ in 0..1,
      ∫ x : ℝ in 0..(n : ℝ),
        (Real.cos (t * bernoulliMark u / x) - 1)) =
      -(∫ u : ℝ, positiveCosineTruncation (n : ℝ) t u
        ∂uniform01Measure) := by
  have huniform :
      (∫ u : ℝ, positiveCosineTruncation (n : ℝ) t u
        ∂uniform01Measure) =
      ∫ u : ℝ in 0..1, positiveCosineTruncation (n : ℝ) t u := by
    rw [uniform01Measure]
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  rw [huniform, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u _hu
  dsimp only
  rw [positiveCosineTruncation_eq_neg_intervalIntegral (by positivity)]
  ring

theorem tendsto_doubleCosineInterval_nat (t : ℝ) :
    Tendsto
      (fun n : ℕ ↦ ∫ u : ℝ in 0..1,
        ∫ x : ℝ in 0..(n : ℝ),
          (Real.cos (t * bernoulliMark u / x) - 1))
      atTop (nhds (-Real.pi * |t| / 24)) := by
  have h := (tendsto_integral_positiveCosineTruncation_nat t).neg
  have h' := h.congr' (Filter.Eventually.of_forall fun n ↦
    (doubleCosineInterval_eq_neg_integral_positiveCosineTruncation n t).symm)
  simpa only [neg_div, neg_mul] using h'

theorem tendsto_signedAnnularPoissonExponent_nat (t : ℝ) :
    Tendsto
      (fun A : ℕ ↦ signedAnnularPoissonExponent 0 (A : ℝ) t)
      atTop (nhds (((-|t| / (2 * Real.pi) : ℝ)) : ℂ)) := by
  have hscaled : Tendsto
      (fun A : ℕ ↦ (2 / (Real.pi ^ 2 / 6)) *
        (∫ u : ℝ in 0..1,
          ∫ x : ℝ in 0..(A : ℝ),
            (Real.cos (t * bernoulliMark u / x) - 1)))
      atTop (nhds (-|t| / (2 * Real.pi))) := by
    have h := (tendsto_doubleCosineInterval_nat t).const_mul
      (2 / (Real.pi ^ 2 / 6))
    convert h using 1
    · field_simp [Real.pi_ne_zero]
      ring_nf
  have hcast := hscaled.ofReal
  apply hcast.congr'
  filter_upwards [eventually_ge_atTop 1] with A hA
  rw [signedAnnularPoissonExponent_zero_eq_cosine
    (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hA)) t]

theorem tendsto_cutoffCompoundPoissonProbability_cauchy :
    Tendsto (fun A : ℕ ↦ cutoffCompoundPoissonProbability (A : ℝ))
      atTop (nhds cauchyLimitProbability) := by
  apply levy_continuity_real
  intro t
  have hexp : Tendsto
      (fun A : ℕ ↦ Complex.exp (signedAnnularPoissonExponent 0 (A : ℝ) t))
      atTop (nhds (Complex.exp ((-|t| / (2 * Real.pi) : ℝ) : ℂ))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_signedAnnularPoissonExponent_nat t)
  rw [charFun_cauchyLimitProbability]
  have htarget : Complex.exp (-((|t| / (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.exp (((-|t| / (2 * Real.pi) : ℝ) : ℂ)) := by
    congr 1
    push_cast
    ring
  rw [htarget]
  exact hexp.congr' (by
    filter_upwards [eventually_ge_atTop 1] with A hA
    rw [cutoffCompoundPoissonProbability,
      charFun_annularCompoundPoissonProbability (le_refl 0)
        (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hA))])

end

end Erdos1002

end

-- Erdos1002.EuclideanMarkedPoisson
section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace Erdos1002

noncomputable section

local instance euclideanMarkedDecidable (P : Prop) : Decidable P := Classical.propDecidable P
local instance euclideanMarkedTopology : TopologicalSpace (ProbabilityMeasure ℝ) := ProbabilityMeasure.instTopologicalSpace

def euclideanPrincipalJump (N j : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ)^j * (gaussDigitAt j x : ℝ) * bernoulliMark (euclideanHeight N x (j+1))

theorem measurable_euclideanPrincipalJump (N j : ℕ) : Measurable (euclideanPrincipalJump N j) := by
  have hm : Measurable (gaussOrbitProduct (j+1)) := Finset.measurable_fun_prod _ fun k _ ↦ measurable_gaussOrbit k
  exact (measurable_const.mul (measurable_gaussDigitAt_cast j)).mul
    (bernoulliMark_measurable.comp (measurable_const.mul hm))

theorem ae_euclideanUnitIrrational : ∀ᵐ x ∂uniform01Measure, x ∈ Set.Ioo (0:ℝ) 1 ∧ Irrational x := by
  have hi : ∀ᵐ x ∂uniform01Measure, Irrational x := by
    change ∀ᵐ x ∂volume.restrict (Set.Ioo (0:ℝ) 1), x ∉ Set.range ((↑) : ℚ → ℝ)
    exact (countable_range ((↑) : ℚ → ℝ)).ae_notMem _
  exact (ae_restrict_mem (μ := volume) measurableSet_Ioo).and hi

end
end Erdos1002

end

-- Erdos1002.ConvergenceBridge
section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Erdos1002

noncomputable section

theorem continuous_cauchyLimitCDF : Continuous cauchyLimitCDF := by
  unfold cauchyLimitCDF
  fun_prop

theorem cauchyLimitMeasure_singleton (c : ℝ) :
    cauchyLimitMeasure {c} = 0 := by
  rw [cauchyLimitMeasure, StieltjesFunction.measure_singleton]
  have hcontinuous : Continuous (↑cauchyLimitStieltjes : ℝ → ℝ) := by
    change Continuous cauchyLimitCDF
    exact continuous_cauchyLimitCDF
  rw [hcontinuous.continuousAt.continuousWithinAt.leftLim_eq]
  simp

theorem cauchyLimitProbability_Iic_isContinuitySet (c : ℝ) :
    (cauchyLimitProbability : Measure ℝ) (frontier (Iic c)) = 0 := by
  rw [frontier_Iic]
  exact cauchyLimitMeasure_singleton c

theorem erdos1002Conclusion_of_rotationLaw_tendsto
    (hweak : Tendsto rotationLaw atTop (nhds cauchyLimitProbability)) :
    Erdos1002Conclusion := by
  intro c
  have hmeasure := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hweak (cauchyLimitProbability_Iic_isContinuitySet c)
  simp_rw [← cdf_rotationLaw_eq_distributionValue, ← cdf_cauchyLimitMeasure_apply,
    ProbabilityTheory.cdf_eq_real]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmeasure

end

end Erdos1002

end

-- Erdos1002.EuclideanPrincipalEndpoints
section

open MeasureTheory Filter Set Finset
open scoped Topology

namespace Erdos1002
noncomputable section

def euclideanBulkLargePrincipalSum (N : ℕ) (A x : ℝ) : ℝ :=
  (∑ j ∈ euclideanBulkIndices N, if ⌊Real.log N / A⌋₊ < gaussDigitAt j x then euclideanPrincipalJump N j x else 0) / Real.log N

end
end Erdos1002

end

-- Erdos1002.EuclideanBulkReduction
section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace Erdos1002
noncomputable section

private abbrev EuclideanBulkReduction_L (N : ℕ) := Real.log (N:ℝ)
private abbrev EuclideanBulkReduction_μ := uniform01Measure

private def negligible (f : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ r > 0, ∀ δ > 0, ∀ᶠ A : ℕ in atTop, ∀ᶠ N : ℕ in atTop, EuclideanBulkReduction_μ.real {x | r ≤ |f A N x|} < δ

private theorem negligible_abs {f : ℕ → ℕ → ℝ → ℝ} (hf : negligible f) :
    negligible (fun A N x ↦ |f A N x|) := by simpa only [negligible,abs_abs] using hf

private theorem negligible_add {f g : ℕ → ℕ → ℝ → ℝ} (hf : negligible f) (hg : negligible g) :
    negligible (fun A N x ↦ f A N x + g A N x) := by
  intro r hr δ hδ
  filter_upwards [hf _ (half_pos hr) _ (half_pos hδ), hg _ (half_pos hr) _ (half_pos hδ)] with A hA hA'
  filter_upwards [hA,hA'] with N hN hN'
  have hsub : {x | r ≤ |f A N x + g A N x|} ⊆
      {x | r/2 ≤ |f A N x|} ∪ {x | r/2 ≤ |g A N x|} := by
    intro x hx
    change _ ∨ _
    by_contra! hh
    change r ≤ |f A N x + g A N x| at hx
    have hf' : |f A N x| < r/2 := lt_of_not_ge hh.1
    have hg' : |g A N x| < r/2 := lt_of_not_ge hh.2
    linarith [abs_add_le (f A N x) (g A N x)]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
    ((measureReal_union_le _ _).trans_lt (by linarith))

private theorem negligible_mono {f g : ℕ → ℕ → ℝ → ℝ} (hg : negligible g)
    (hfg : ∀ᶠ A : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ᵐ x ∂EuclideanBulkReduction_μ, |f A N x| ≤ |g A N x|) : negligible f := by
  intro r hr δ hδ
  filter_upwards [hg r hr δ hδ, hfg] with A hA hc
  filter_upwards [hA,hc] with N hN hcomp
  refine lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hN
  filter_upwards [hcomp] with x hx
  exact fun h ↦ h.trans hx

private theorem negligible_inMeasure {f : ℕ → ℕ → ℝ → ℝ}
    (hf : ∀ A, TendstoInMeasure EuclideanBulkReduction_μ (f A) atTop (fun _ ↦ 0)) : negligible f := by
  intro r hr δ hδ
  exact .of_forall fun A ↦ by
    simpa only [Real.dist_eq,sub_zero] using
      ((tendstoInMeasure_iff_measureReal_dist.mp (hf A)) r hr).eventually_lt_const hδ

private theorem alternating_interval (a b : ℕ) : |∑ j ∈ Ico a b, (-1:ℝ)^j| ≤ 2 := by
  by_cases hab : a ≤ b
  · rw [sum_Ico_eq_sub _ hab, neg_one_geom_sum, neg_one_geom_sum]
    split_ifs <;> norm_num
  · norm_num [Finset.Ico_eq_empty_of_le (Nat.le_of_not_ge hab)]

private def endError (N : ℕ) (x : ℝ) := (rotationSum N x - euclideanBulkSum N x) / EuclideanBulkReduction_L N
private def boundedSum (N : ℕ) (x : ℝ) :=
  (∑ j ∈ euclideanBulkIndices N, (-1:ℝ)^j * euclideanLocalSaw N j x) / EuclideanBulkReduction_L N
private def digitSum (A N : ℕ) (x : ℝ) :=
  (∑ j ∈ euclideanBulkIndices N, (-1:ℝ)^j *
    euclideanTruncatedDigit (euclideanTruncatedDigitCutoff ((A:ℝ)⁻¹) N) j x) / EuclideanBulkReduction_L N

private theorem pointwise_error {A N : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational x)
    (hL : 0 < EuclideanBulkReduction_L N) :
    |normalizedRotationSum N x - euclideanBulkLargePrincipalSum N (A:ℝ) x| ≤
      |endError N x| + |boundedSum N x| + |euclideanSmallCenteredBulk ((A:ℝ)⁻¹) N x| + |digitSum A N x| + 4 / EuclideanBulkReduction_L N := by
  let S := euclideanBulkIndices N
  let K := euclideanTruncatedDigitCutoff ((A:ℝ)⁻¹) N
  let H := ∑ j ∈ S, (-1:ℝ)^j * euclideanHeightCost N x j
  let alt := ∑ j ∈ S, (-1:ℝ)^j
  have hK : K = ⌊Real.log N / (A:ℝ)⌋₊ := by unfold K euclideanTruncatedDigitCutoff; rw [div_eq_inv_mul]
  have hs : H / EuclideanBulkReduction_L N = euclideanBulkLargePrincipalSum N (A:ℝ) x + euclideanSmallCenteredBulk ((A:ℝ)⁻¹) N x +
      digitSum A N x / 12 + boundedSum N x - (alt / 4) / EuclideanBulkReduction_L N := by
    unfold euclideanBulkLargePrincipalSum euclideanSmallCenteredBulk euclideanSmallCenteredSum digitSum boundedSum
    change (∑ j ∈ S, (-1:ℝ)^j * euclideanHeightCost N x j) / EuclideanBulkReduction_L N =
      (∑ j ∈ S, if ⌊Real.log N / (A:ℝ)⌋₊ < gaussDigitAt j x then euclideanPrincipalJump N j x else 0) / EuclideanBulkReduction_L N +
      (∑ j ∈ S, (-1:ℝ)^j * euclideanSmallDigit K j x * (bernoulliMark (euclideanHeight N x (j+1))-1/12)) / EuclideanBulkReduction_L N +
      (∑ j ∈ S, (-1:ℝ)^j * euclideanTruncatedDigit K j x) / EuclideanBulkReduction_L N / 12 +
      (∑ j ∈ S, (-1:ℝ)^j * euclideanLocalSaw N j x) / EuclideanBulkReduction_L N - ((∑ j ∈ S, (-1:ℝ)^j)/4)/EuclideanBulkReduction_L N
    rw [div_right_comm _ (EuclideanBulkReduction_L N) 12, ← add_div, ← add_div, ← add_div, ← sub_div]
    congr 1
    rw [Finset.sum_div,Finset.sum_div, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← hK, euclideanSmallDigit_eq_truncated]
    by_cases hd : gaussDigitAt j x ≤ K
    · simp [hd, not_lt.mpr hd, euclideanTruncatedDigit, euclideanHeightCost, euclideanLocalSaw]; ring
    · simp [hd, lt_of_not_ge hd, euclideanTruncatedDigit, euclideanHeightCost, euclideanPrincipalJump, euclideanLocalSaw]; ring
  have hheight : |euclideanBulkSum N x - H| ≤ 13/4 := abs_euclidean_block_sub_height_block N _ _ hx hi
  have halt : |alt| ≤ 2 := alternating_interval _ _
  let e := (euclideanBulkSum N x - H - alt/4) / EuclideanBulkReduction_L N
  have he : |e| ≤ 4/EuclideanBulkReduction_L N := by
    rw [show |e| = |euclideanBulkSum N x - H - alt/4| / EuclideanBulkReduction_L N by simp [e,abs_div,abs_of_pos hL]]
    apply div_le_div_of_nonneg_right _ hL.le
    have h := abs_sub (euclideanBulkSum N x - H) (alt/4)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)] at h
    linarith
  have hid : normalizedRotationSum N x - euclideanBulkLargePrincipalSum N (A:ℝ) x =
      endError N x + boundedSum N x + euclideanSmallCenteredBulk ((A:ℝ)⁻¹) N x + digitSum A N x / 12 + e := by
    unfold normalizedRotationSum endError e
    change _ / EuclideanBulkReduction_L N - _ = _
    linear_combination (norm := ring) hs
  rw [hid]
  have hd : |digitSum A N x / 12| ≤ |digitSum A N x| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<12)]
    linarith [abs_nonneg (digitSum A N x)]
  calc
    _ ≤ |endError N x + boundedSum N x + euclideanSmallCenteredBulk ((A:ℝ)⁻¹) N x + digitSum A N x / 12| + |e| := abs_add_le ..
    _ ≤ _ := by
      linarith [abs_add_le (endError N x) (boundedSum N x),
        abs_add_le (endError N x + boundedSum N x) (euclideanSmallCenteredBulk ((A:ℝ)⁻¹) N x),
        abs_add_le (endError N x + boundedSum N x + euclideanSmallCenteredBulk ((A:ℝ)⁻¹) N x) (digitSum A N x / 12)]

theorem euclidean_rotation_bulkLarge_close {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ A : ℕ in atTop, ∀ᶠ N : ℕ in atTop, EuclideanBulkReduction_μ.real
      {x | r ≤ |normalizedRotationSum N x - euclideanBulkLargePrincipalSum N (A:ℝ) x|} < δ := by
  have hEnds : negligible (fun _ N x ↦ endError N x) := negligible_inMeasure fun _ ↦ tendstoInMeasure_euclideanEndpointDeletion
  have hSaw : negligible (fun _ N x ↦ boundedSum N x) := negligible_inMeasure fun _ ↦ tendstoInMeasure_euclideanBoundedBulk
  have hMark : negligible (fun A N x ↦ euclideanSmallCenteredBulk ((A:ℝ)⁻¹) N x) :=
    fun _ hr _ hδ ↦ euclideanSmallCenteredBulk_deletion hr hδ
  have hDigit : negligible digitSum := fun _ hr _ hδ ↦ euclideanTruncatedDigit_bulk_small_jump hr hδ
  have hlog : Tendsto EuclideanBulkReduction_L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC : negligible (fun _ N _ ↦ 4 / EuclideanBulkReduction_L N) := by
    intro s hs d hd
    exact .of_forall fun _ ↦ by
      filter_upwards [(hlog.const_div_atTop 4).eventually_lt_const hs, hlog.eventually_gt_atTop 0] with N hN hp
      have hz : {x : ℝ | s ≤ |4 / EuclideanBulkReduction_L N|} = ∅ := by ext x; simp [abs_of_nonneg (by positivity : 0 ≤ 4 / EuclideanBulkReduction_L N),hN.not_ge]
      simpa [hz] using hd
  have hsum := negligible_add (negligible_add (negligible_add (negligible_add (negligible_abs hEnds)
    (negligible_abs hSaw)) (negligible_abs hMark)) (negligible_abs hDigit)) hC
  apply negligible_mono hsum _ r hr δ hδ
  exact .of_forall fun A ↦ by
    filter_upwards [hlog.eventually_gt_atTop 0] with N hp
    filter_upwards [ae_euclideanUnitIrrational] with x hx
    exact (pointwise_error hx.1 hx.2 hp).trans (le_abs_self _)

end
end Erdos1002

end

-- Erdos1002.EuclideanFinalReduction
section

open Filter MeasureTheory Set
open scoped Topology

namespace Erdos1002
noncomputable section

local instance : TopologicalSpace (ProbabilityMeasure ℝ) := ProbabilityMeasure.instTopologicalSpace

theorem measurable_euclideanBulkLargePrincipalSum (N : ℕ) (A : ℝ) : Measurable (euclideanBulkLargePrincipalSum N A) := by
  apply Measurable.div_const
  refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
  exact (measurable_euclideanPrincipalJump N j).ite
    (measurableSet_lt measurable_const (measurable_gaussDigitAt j)) measurable_const

theorem erdos1002Conclusion_of_bulkLarge_law
    (hlaw : ∀ A : ℝ, 0 < A → Tendsto (fun N ↦ uniform01.map (euclideanBulkLargePrincipalSum N A))
      atTop (𝓝 (cutoffCompoundPoissonProbability A))) : Erdos1002Conclusion := by
  let cutoff := fun A : ℕ ↦ ((A+1:ℕ):ℝ)
  apply erdos1002Conclusion_of_rotationLaw_tendsto
  apply tendsto_map_of_convergingTogether (μ := uniform01Measure) normalizedRotationSum
    (fun A N ↦ euclideanBulkLargePrincipalSum N (cutoff A))
    (fun A ↦ cutoffCompoundPoissonProbability (cutoff A)) cauchyLimitProbability
    (fun N ↦ (measurable_normalizedRotationSum N).aemeasurable)
    (fun A N ↦ (measurable_euclideanBulkLargePrincipalSum N (cutoff A)).aemeasurable)
    (fun A ↦ hlaw (cutoff A) (by dsimp [cutoff]; positivity))
    (tendsto_cutoffCompoundPoissonProbability_cauchy.comp (Filter.tendsto_add_atTop_nat 1))
  intro r hr δ hδ
  simpa only [cutoff,Real.norm_eq_abs] using
    (Filter.tendsto_add_atTop_nat 1).eventually (euclidean_rotation_bulkLarge_close hr hδ)

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitPoissonGridTorus
section

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace Erdos1002
noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem int_continuous_grid (μ : FiniteMeasure (UnitAddTorus ι)) (f : C(UnitAddTorus ι,ℂ)) :
    Integrable f (μ : Measure _) := Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
      (Eventually.of_forall f.norm_coe_le_norm)

private theorem grid_integral_dist (μ : FiniteMeasure (UnitAddTorus ι)) (f g : C(UnitAddTorus ι,ℂ)) :
    dist (∫ x, f x ∂(μ : Measure _)) (∫ x, g x ∂(μ : Measure _)) ≤ dist f g * (μ.mass : ℝ) := by
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (int_continuous_grid μ f) (int_continuous_grid μ g)]
  refine (norm_integral_le_of_norm_le_const (μ := (μ : Measure _)) (f := fun x ↦ (f-g) x)
    (C := ‖f-g‖) (Eventually.of_forall (f-g).norm_coe_le_norm)).trans_eq ?_
  congr 1

theorem euclideanGrid_torus_fourier_weak (μ : ℕ → FiniteMeasure (UnitAddTorus ι))
    (ν : FiniteMeasure (UnitAddTorus ι))
    (hm : Tendsto (fun N ↦ ((μ N).mass : ℝ)) atTop (𝓝 (ν.mass : ℝ)))
    (hF : ∀ m : ι → ℤ, Tendsto (fun N ↦ ∫ x, UnitAddTorus.mFourier m x ∂(μ N : Measure _)) atTop
      (𝓝 (∫ x, UnitAddTorus.mFourier m x ∂(ν : Measure _)))) : Tendsto μ atTop (𝓝 ν) := by
  classical
  let I (ρ : FiniteMeasure (UnitAddTorus ι)) (f : C(UnitAddTorus ι,ℂ)) := ∫ x, f x ∂(ρ : Measure _)
  have hspan (g : C(UnitAddTorus ι,ℂ)) (hg : g ∈ Submodule.span ℂ (Set.range UnitAddTorus.mFourier)) :
      Tendsto (fun N ↦ I (μ N) g) atTop (𝓝 (I ν g)) := by
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨m,rfl⟩ := hg; exact hF m
    | zero => simp [I]
    | add a b _ _ ha hb => simpa [I,integral_add (int_continuous_grid _ a) (int_continuous_grid _ b)] using ha.add hb
    | smul c a _ ha => simpa [I,integral_const_mul] using ha.const_mul c
  rw [FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  change Tendsto (fun N ↦ I (μ N) f.toContinuousMap) atTop (𝓝 (I ν f.toContinuousMap))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := (ν.mass : ℝ) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : f.toContinuousMap ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]; exact Submodule.mem_top
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hD (ε/(4*K)) (by positivity)
  have herr : dist f.toContinuousMap g * K < ε/4 := by linarith [(lt_div_iff₀ (show 0<4*K by positivity)).mp hfg]
  filter_upwards [hm.eventually_lt_const (show (ν.mass:ℝ)<K by dsimp [K]; linarith),
    Metric.tendsto_nhds.mp (hspan g hg) (ε/2) (half_pos hε)] with N hM hNg
  have h1 := (grid_integral_dist (μ N) f.toContinuousMap g).trans
    (mul_le_mul_of_nonneg_left hM.le dist_nonneg)
  have h2 := (grid_integral_dist ν f.toContinuousMap g).trans
    (mul_le_mul_of_nonneg_left (show (ν.mass:ℝ) ≤ K by dsimp [K]; linarith) dist_nonneg)
  change dist (I (μ N) f.toContinuousMap) (I (μ N) g) ≤ _ at h1
  change dist (I ν f.toContinuousMap) (I ν g) ≤ _ at h2
  linarith [dist_triangle (I (μ N) f.toContinuousMap) (I (μ N) g) (I ν f.toContinuousMap),
    dist_triangle (I (μ N) g) (I ν g) (I ν f.toContinuousMap), dist_comm (I ν g) (I ν f.toContinuousMap)]

theorem euclideanGrid_torus_box {μ : ℕ → FiniteMeasure (UnitAddTorus ι)} {ν : FiniteMeasure (UnitAddTorus ι)}
    (h : Tendsto μ atTop (𝓝 ν)) (hν : ν ≠ 0) {B : Set (UnitAddTorus ι)} (hb : ν.normalize (frontier B) = 0) :
    Tendsto (fun N ↦ ((μ N B : NNReal) : ℝ)) atTop (𝓝 ((ν B : NNReal) : ℝ)) := by
  have hn := ν.tendsto_normalize_of_tendsto h hν
  have hs := h.mass.mul (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hn hb)
  apply NNReal.continuous_coe.continuousAt.tendsto.comp
  simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hs

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitPoissonGridFactorial
section

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace Erdos1002
noncomputable section
open MultivariateFactorialMomentMethod
local instance digitGridEventDecidable (p : Prop) : Decidable p := Classical.propDecidable p

variable {ι : Type*} [Fintype ι]

abbrev DigitGridOccurrence (k : ι → ℕ) := Σ i, Fin (k i)

def digitGridTimes (s : Finset ℕ) (k : ι → ℕ) (allow : ι → ℕ → Prop) : Finset (DigitGridOccurrence k → ℕ) :=
  (Fintype.piFinset fun z : DigitGridOccurrence k ↦ s.filter (allow z.1)).filter Function.Injective

theorem mem_digitGridTimes {s : Finset ℕ} {k : ι → ℕ} {allow : ι → ℕ → Prop} {j : DigitGridOccurrence k → ℕ} :
    j ∈ digitGridTimes s k allow ↔ (∀ z, j z ∈ s ∧ allow z.1 (j z)) ∧ Function.Injective j := by
  simp only [digitGridTimes,mem_filter,Fintype.mem_piFinset]

def digitGridCounts (s : Finset ℕ) (E : ι → ℕ → Set ℝ) (x : ℝ) (i : ι) : ℕ := finiteEventCount s (E i) x

theorem measurable_digitGridCounts (s : Finset ℕ) {E : ι → ℕ → Set ℝ} (hm : ∀ i j, MeasurableSet (E i j)) :
    Measurable (digitGridCounts s E) := by
  apply Measurable.of_eval
  intro i
  exact Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite (hm i j) measurable_const measurable_const

def digitGridCountLaw (s : Finset ℕ) (E : ι → ℕ → Set ℝ) := uniform01.map (digitGridCounts s E)

theorem digitGrid_factorial_expansion (s : Finset ℕ) (k : ι → ℕ) (allow : ι → ℕ → Prop)
    (E : ι → ℕ → Set ℝ) (hm : ∀ i j, MeasurableSet (E i j))
    (hd : ∀ i i', i ≠ i' → ∀ j, Disjoint (E i j) (E i' j))
    (ha : ∀ i j, (E i j).Nonempty → allow i j) :
    mixedFactorialMoment (digitGridCountLaw s E) k = ∑ j ∈ digitGridTimes s k allow,
      uniform01Measure.real (⋂ z : DigitGridOccurrence k, E z.1 (j z)) := by
  classical
  change (∫ v, mixedDescFactorial k v ∂Measure.map (digitGridCounts s E) uniform01Measure) = _
  rw [integral_map (measurable_digitGridCounts s hm).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  rw [show (fun x ↦ mixedDescFactorial k (digitGridCounts s E x)) =
      (fun x ↦ mixedDescFactorial k (fun i ↦ finiteEventCount s (E i) x)) from rfl,
    integral_mixedDescFactorial_finiteEventCount s E k uniform01Measure (fun i j _ ↦ hm i j)]
  let T := ∀ i, Fin (k i) ↪ s
  let flatten (f : T) (z : DigitGridOccurrence k) := (f z.1 z.2 : ℕ)
  let ok (f : T) := Function.Injective (flatten f) ∧ ∀ z : DigitGridOccurrence k, allow z.1 (flatten f z)
  have hflat (f : T) : mixedTupleEvent E f = ⋂ z : DigitGridOccurrence k, E z.1 (flatten f z) := by
    ext x; simp [mixedTupleEvent,tupleEvent,flatten,Sigma.forall]
  rw [← Finset.sum_filter_of_ne (p := ok)]
  · apply Finset.sum_bij (fun f _ ↦ flatten f)
    · intro f hf
      obtain ⟨hinj,ha⟩ := (Finset.mem_filter.mp hf).2
      exact mem_digitGridTimes.mpr ⟨fun z ↦ ⟨(f z.1 z.2).2,ha z⟩,hinj⟩
    · intro f _ g _ h
      funext i; ext a
      exact congrFun h ⟨i,a⟩
    · intro j hj
      obtain ⟨hdom,hinj⟩ := mem_digitGridTimes.mp hj
      let f (i : ι) : Fin (k i) ↪ s := ⟨fun a ↦ ⟨j ⟨i,a⟩,(hdom ⟨i,a⟩).1⟩, fun a b h ↦ by
        have := hinj (congrArg Subtype.val h); simpa using this⟩
      have hfj : flatten f = j := by funext z; rfl
      exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [ok,hfj] using And.intro hinj (fun z ↦ (hdom z).2)⟩,hfj⟩
    · intro f _; rw [hflat]
  · intro f _ hf
    by_contra hn
    have hz : mixedTupleEvent E f = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hn
      ⟨mixedTuple_globally_injective_of_pairwise_disjoint E hd x f hx,fun z ↦
        ha _ _ ⟨x, Set.mem_iInter.mp (hflat f ▸ hx) z⟩⟩
    exact hf (by simp [hz])

theorem digitGrid_factorial_integrable (s : Finset ℕ) (k : ι → ℕ) (E : ι → ℕ → Set ℝ)
    (hm : ∀ i j, MeasurableSet (E i j)) : Integrable (mixedDescFactorial k) (digitGridCountLaw s E : Measure _) := by
  have hE := measurable_digitGridCounts s hm
  have hg : Measurable (mixedDescFactorial k : (ι → ℕ) → ℝ) := measurable_of_countable _
  apply (integrable_map_measure hg.aestronglyMeasurable hE.aemeasurable).mpr
  apply Integrable.of_bound (hg.comp hE).aestronglyMeasurable (∏ i, (s.card.descFactorial (k i) : ℝ))
  filter_upwards with x
  have hbound (i : ι) : digitGridCounts s E x i ≤ s.card := by
    rw [digitGridCounts,finiteEventCount,Finset.sum_boole]; exact Finset.card_filter_le ..
  change ‖mixedDescFactorial k _‖ ≤ _
  simp only [mixedDescFactorial,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ∏ i, (((digitGridCounts s E x i).descFactorial (k i)):ℝ))]
  gcongr with i
  exact hbound i

theorem digitGrid_count_poisson (s : ℕ → Finset ℕ) (E : ℕ → ι → ℕ → Set ℝ) (allow : ι → ℕ → Prop)
    (rates : ι → NNReal) (hm : ∀ N i j, MeasurableSet (E N i j))
    (hd : ∀ N i i', i ≠ i' → ∀ j, Disjoint (E N i j) (E N i' j))
    (ha : ∀ N i j, (E N i j).Nonempty → allow i j)
    (h : ∀ k : ι → ℕ, Tendsto (fun N ↦ ∑ j ∈ digitGridTimes (s N) k allow,
      uniform01Measure.real (⋂ z : DigitGridOccurrence k, E N z.1 (j z))) atTop (𝓝 (∏ i, (rates i : ℝ)^(k i)))) :
    Tendsto (fun N ↦ digitGridCountLaw (s N) (E N)) atTop (𝓝 (independentPoissonProbabilityMeasure rates)) := by
  apply tendsto_independentPoisson_of_mixedFactorialMoments _ _
    (fun N k ↦ digitGrid_factorial_integrable (s N) k (E N) (hm N))
  intro k
  simpa only [digitGrid_factorial_expansion _ _ allow _ (hm _) (hd _) (ha _)] using h k

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitPoissonGrid
section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Erdos1002
noncomputable section
open MultivariateFactorialMomentMethod
local instance digitGridDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance digitGridCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance digitGridCircleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

structure EuclideanDigitGridCell where
  parity : Fin 2
  lo : ℝ
  hi : ℝ
  positive : 0 < lo
  ordered : lo < hi
  arc : Set UnitAddCircle
  measurable : MeasurableSet arc
  frontier_null : (AddCircle.haarAddCircle : Measure UnitAddCircle) (frontier arc) = 0

def EuclideanDigitGridCell.digits (c : EuclideanDigitGridCell) (N : ℕ) : Set ℕ :=
  {a | Real.log N / (a : ℝ) ∈ Set.Ico c.lo c.hi}

def EuclideanDigitGridCell.radialRate (c : EuclideanDigitGridCell) : NNReal :=
  (Real.toNNReal ((c.hi-c.lo)/(2*gaussRoofMean*Real.log 2)))

theorem EuclideanDigitGridCell.coe_radialRate (c : EuclideanDigitGridCell) :
    (c.radialRate : ℝ) = 6 * (c.hi-c.lo)/Real.pi^2 := by
  rw [EuclideanDigitGridCell.radialRate, Real.coe_toNNReal _ (by positivity [sub_nonneg.mpr c.ordered.le,gaussRoofMean_pos]),
    gaussRoofMean_eq_pi_sq_div_log_two]
  field_simp; ring

def EuclideanDigitGridCell.rate (c : EuclideanDigitGridCell) : NNReal :=
  c.radialRate * ((AddCircle.haarAddCircle : Measure UnitAddCircle) c.arc).toNNReal

def digitGridPhase (N j : ℕ) (x : ℝ) : UnitAddCircle := (euclideanHeight N x (j+1) : ℝ)

theorem measurable_digitGridPhase (N j : ℕ) : Measurable (digitGridPhase N j) :=
  (AddCircle.continuous_mk' (1:ℝ)).measurable.comp (measurable_const.mul
    (Finset.measurable_fun_prod (Finset.range (j+1)) fun i _ ↦ measurable_gaussOrbit i))

def EuclideanDigitGridCell.event (c : EuclideanDigitGridCell) (N j : ℕ) : Set ℝ :=
  if (Nat.mod j 2)=c.parity then gaussDigitAt j ⁻¹' c.digits N ∩ digitGridPhase N j ⁻¹' c.arc else ∅

theorem EuclideanDigitGridCell.event_measurable (c : EuclideanDigitGridCell) (N j : ℕ) : MeasurableSet (c.event N j) := by
  unfold EuclideanDigitGridCell.event
  split
  · exact ((Set.to_countable _).measurableSet.preimage (measurable_gaussDigitAt j)).inter
      (c.measurable.preimage (measurable_digitGridPhase N j))
  · exact MeasurableSet.empty

variable {ι : Type*} [Fintype ι]

def digitGridUnmarked {k : ι → ℕ} (c : ι → EuclideanDigitGridCell) (N : ℕ) (j : DigitGridOccurrence k → ℕ) : Set ℝ :=
  ⋂ z : DigitGridOccurrence k, gaussDigitAt (j z) ⁻¹' (c z.1).digits N

def digitGridTuplePhase {κ : Type*} (N : ℕ) (j : κ → ℕ) (x : ℝ) : UnitAddTorus κ := fun z ↦ digitGridPhase N (j z) x

theorem digitGridTuplePhase_measurable {κ : Type*} (N : ℕ) (j : κ → ℕ) : Measurable (digitGridTuplePhase N j) :=
  Measurable.of_eval fun z ↦ measurable_digitGridPhase N (j z)

def digitGridAdmissible (s : Finset ℕ) (c : ι → EuclideanDigitGridCell) (k : ι → ℕ) :=
  digitGridTimes s k fun i j ↦ (Nat.mod j 2)=(c i).parity

def digitGridTupleMeasure (s : Finset ℕ) (c : ι → EuclideanDigitGridCell) (k : ι → ℕ) (N : ℕ) :
    FiniteMeasure (UnitAddTorus (DigitGridOccurrence k)) :=
  ∑ j ∈ digitGridAdmissible s c k, ((uniform01.toFiniteMeasure.restrict (digitGridUnmarked c N j)).map (digitGridTuplePhase N j))

theorem digitGridTupleMeasure_integral (s : Finset ℕ) (c : ι → EuclideanDigitGridCell) (k : ι → ℕ) (N : ℕ)
    (f : C(UnitAddTorus (DigitGridOccurrence k),ℂ)) :
    (∫ z, f z ∂(digitGridTupleMeasure s c k N : Measure _)) =
      ∑ j ∈ digitGridAdmissible s c k, ∫ x in digitGridUnmarked c N j, f (digitGridTuplePhase N j x) ∂uniform01Measure := by
  rw [digitGridTupleMeasure,FiniteMeasure.toMeasure_sum,integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro j _
    rw [FiniteMeasure.toMeasure_map, integral_map (digitGridTuplePhase_measurable N j).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  · intro j _
    exact Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖ (Eventually.of_forall f.norm_coe_le_norm)

private def gridBox (c : ι → EuclideanDigitGridCell) (k : ι → ℕ) : Set (UnitAddTorus (DigitGridOccurrence k)) :=
  Set.univ.pi fun z ↦ (c z.1).arc

private theorem box_measurable (c : ι → EuclideanDigitGridCell) (k : ι → ℕ) : MeasurableSet (gridBox c k) :=
  MeasurableSet.univ_pi fun z ↦ (c z.1).measurable

private theorem box_frontier (c : ι → EuclideanDigitGridCell) (k : ι → ℕ) :
    (volume : Measure (UnitAddTorus (DigitGridOccurrence k))) (frontier (gridBox c k)) = 0 := by
  classical
  let e (z : DigitGridOccurrence k) := (fun v : UnitAddTorus (DigitGridOccurrence k) ↦ v z) ⁻¹' (c z.1).arc
  have hn (z) : (volume : Measure (UnitAddTorus (DigitGridOccurrence k))) (frontier (e z)) = 0 := by
    rw [show frontier (e z) = (fun v : UnitAddTorus (DigitGridOccurrence k) ↦ v z) ⁻¹' frontier (c z.1).arc from
      ((isOpenMap_eval z).preimage_frontier_eq_frontier_preimage (continuous_apply z) _).symm]
    exact ((measurePreserving_eval (fun _ : DigitGridOccurrence k ↦ (volume : Measure UnitAddCircle)) z).measure_preimage
      isClosed_frontier.measurableSet.nullMeasurableSet).trans (c z.1).frontier_null
  have hh (t : Finset (DigitGridOccurrence k)) : volume (frontier (⋂ z ∈ t, e z)) = 0 := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t _ ih =>
      rw [show (⋂ z ∈ insert a t, e z) = e a ∩ ⋂ z ∈ t, e z by ext x; simp]
      exact measure_mono_null (frontier_inter_subset _ _) (measure_union_null
        (measure_inter_null_of_null_left _ (hn a)) (measure_inter_null_of_null_right _ ih))
  convert hh Finset.univ using 3
  ext v; simp [e,gridBox]

private def gridHaar (κ : Type*) [Fintype κ] : ProbabilityMeasure (UnitAddTorus κ) := ⟨volume,inferInstance⟩

private theorem haar_mode {κ : Type*} [Fintype κ] (m : κ → ℤ) :
    (∫ z : UnitAddTorus κ, UnitAddTorus.mFourier m z) = if m=0 then 1 else 0 := by
  classical
  by_cases h : m=0
  · subst m; simp [UnitAddTorus.mFourier_zero]
  rw [if_neg h,UnitAddTorus.mFourier,ContinuousMap.coe_mk,integral_fintype_prod_volume_eq_prod]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle) (@fourier_add_half_inv_index (1:ℝ) (m i) hi (by norm_num))

theorem digitGrid_box_factorial_of_modes (s : ℕ → Finset ℕ) (c : ι → EuclideanDigitGridCell) (k : ι → ℕ)
    (hmass : Tendsto (fun N ↦ ∑ j ∈ digitGridAdmissible (s N) c k, uniform01Measure.real (digitGridUnmarked c N j)) atTop
      (𝓝 (∏ i, ((c i).radialRate : ℝ)^(k i))))
    (hmodes : ∀ m : DigitGridOccurrence k → ℤ, m ≠ 0 → Tendsto (fun N ↦
      ∑ j ∈ digitGridAdmissible (s N) c k, ∫ x in digitGridUnmarked c N j,
        UnitAddTorus.mFourier m (digitGridTuplePhase N j x) ∂uniform01Measure) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ j ∈ digitGridAdmissible (s N) c k,
      uniform01Measure.real (⋂ z : DigitGridOccurrence k, (c z.1).event N (j z))) atTop
      (𝓝 (∏ i, ((c i).rate : ℝ)^(k i))) := by
  classical
  let μ N := digitGridTupleMeasure (s N) c k N
  let p := gridHaar (DigitGridOccurrence k)
  let mass : NNReal := ∏ i, (c i).radialRate^(k i)
  let ν := mass • p.toFiniteMeasure
  have hr (i : ι) : 0 < (c i).radialRate := Real.toNNReal_pos.mpr (div_pos (sub_pos.mpr (c i).ordered)
    (by positivity [gaussRoofMean_pos]))
  have hp : 0 < mass := Finset.prod_pos fun i _ ↦ pow_pos (hr i) _
  have hn : ν ≠ 0 := smul_ne_zero hp.ne' (by intro h; have := congrArg FiniteMeasure.mass h; simp at this)
  have hνmass : ν.mass = mass := by
    change (mass • p.toFiniteMeasure) Set.univ = _
    rw [FiniteMeasure.smul_apply,smul_eq_mul,← FiniteMeasure.mass,ProbabilityMeasure.mass_toFiniteMeasure,mul_one]
  have hμmass (N : ℕ) : ((μ N).mass : ℝ) = ∑ j ∈ digitGridAdmissible (s N) c k, uniform01Measure.real (digitGridUnmarked c N j) := by
    apply Complex.ofReal_injective
    have h := digitGridTupleMeasure_integral (s N) c k N (1 : C(_,ℂ))
    simp only [ContinuousMap.one_apply,integral_const,Complex.real_smul,mul_one,measureReal_restrict_apply_univ, Complex.ofReal_sum] at h ⊢
    exact h
  have hmass' : Tendsto (fun N ↦ ((μ N).mass:ℝ)) atTop (𝓝 (ν.mass:ℝ)) := by simpa only [hμmass,hνmass,mass,NNReal.coe_prod,NNReal.coe_pow] using hmass
  have hν (m : DigitGridOccurrence k → ℤ) : (∫ z, UnitAddTorus.mFourier m z ∂(ν : Measure _)) = (mass:ℂ) * (if m=0 then 1 else 0) := by
    change (∫ z, UnitAddTorus.mFourier m z ∂((mass • p.toFiniteMeasure : FiniteMeasure _) : Measure (UnitAddTorus (DigitGridOccurrence k)))) = _
    rw [FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure]
    change (mass : ℝ) • (∫ z, UnitAddTorus.mFourier m z) = _
    rw [haar_mode,Complex.real_smul]
  have hweak : Tendsto μ atTop (𝓝 ν) := euclideanGrid_torus_fourier_weak μ ν hmass' fun m ↦ by
    rw [hν]; by_cases hm : m=0
    · subst m
      simp only [UnitAddTorus.mFourier_zero,ContinuousMap.one_apply,integral_const,Complex.real_smul,mul_one,ite_true]
      exact_mod_cast Complex.continuous_ofReal.continuousAt.tendsto.comp (by simpa only [hνmass] using hmass' : Tendsto (fun N ↦ ((μ N).mass : ℝ)) atTop (𝓝 (mass:ℝ)))
    · simp only [if_neg hm,mul_zero,μ,digitGridTupleMeasure_integral]
      exact hmodes m hm
  have hnorm : ν.normalize = p := by
    apply ProbabilityMeasure.eq_of_forall_apply_eq
    intro u hu
    rw [FiniteMeasure.normalize_eq_of_nonzero _ hn, hνmass]
    change mass⁻¹ * ((mass • p.toFiniteMeasure) u) = _
    rw [FiniteMeasure.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ hp.ne']; rfl
  have hb := euclideanGrid_torus_box (B := gridBox c k) hweak hn (by
    rw [hnorm, ← ENNReal.coe_eq_zero,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]; exact box_frontier c k)
  convert hb using 1
  · funext N
    change _ = (μ N : Measure (UnitAddTorus (DigitGridOccurrence k))).real (gridBox c k)
    have hsum (a : Finset (DigitGridOccurrence k → ℕ)) (f : (DigitGridOccurrence k → ℕ) → FiniteMeasure (UnitAddTorus (DigitGridOccurrence k))) :
        ((∑ j ∈ a, f j : FiniteMeasure _) : Measure _).real (gridBox c k) = ∑ j ∈ a, (f j : Measure _).real (gridBox c k) := by
      induction a using Finset.induction_on with
      | empty => simp
      | insert b a hb ih => rw [Finset.sum_insert hb,FiniteMeasure.toMeasure_add,measureReal_add_apply, ih,Finset.sum_insert hb]
    simp only [μ,digitGridTupleMeasure,hsum]
    apply Finset.sum_congr rfl
    intro j hj
    have ha := (mem_digitGridTimes.mp hj).1
    rw [FiniteMeasure.toMeasure_map,map_measureReal_apply (digitGridTuplePhase_measurable N j) (box_measurable c k)]
    change _ = (uniform01Measure.restrict _).real _
    rw [measureReal_restrict_apply ((box_measurable c k).preimage (digitGridTuplePhase_measurable N j))]
    congr 1
    ext x
    simp [gridBox,EuclideanDigitGridCell.event,fun z ↦ (ha z).2,digitGridUnmarked,digitGridTuplePhase,forall_and]
    exact and_comm
  · congr 1
    change _ = ((mass • p.toFiniteMeasure : FiniteMeasure _) : Measure (UnitAddTorus (DigitGridOccurrence k))).real (gridBox c k)
    rw [FiniteMeasure.toMeasure_smul,measureReal_nnreal_smul_apply]
    change _ = (mass : ℝ) * (volume : Measure (UnitAddTorus (DigitGridOccurrence k))).real (gridBox c k)
    rw [gridBox,measureReal_def,volume_pi_pi,ENNReal.toReal_prod]
    simp [mass,EuclideanDigitGridCell.rate,Fintype.prod_sigma,mul_pow,Finset.prod_mul_distrib,measureReal_def]
    exact Or.inl rfl

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitPoissonGridCells
section

open Filter MeasureTheory Set Finset
open scoped ENNReal Topology

namespace Erdos1002
noncomputable section
open MultivariateFactorialMomentMethod

abbrev EuclideanShotIndex (n : ℕ) := Fin 2 × Fin n × Fin n

def digitShotBin (a b : ℝ) {n : ℕ} (i : Fin n) := Set.Ico (intervalGridPoint a b n i.val) (intervalGridPoint a b n (i.val+1))

theorem digitShotBin_spec {a b x : ℝ} {n : ℕ} (hab : a < b) (i : Fin n) (hx : x ∈ digitShotBin a b i) :
    x ∈ Set.Ico a b ∧ ⌊(n:ℝ)*(x-a)/(b-a)⌋₊ = i.val := by
  have h := intervalGridPoint_mem_Icc (a:=a) (b:=b) hab.le (Nat.zero_lt_of_lt i.isLt) (show i.val+1 ≤ n by omega)
  exact ⟨⟨(intervalGridPoint_mem_Icc hab.le (Nat.zero_lt_of_lt i.isLt) i.isLt.le).1.trans hx.1, hx.2.trans_le h.2⟩,
    natFloor_normalized_eq_of_mem_intervalGridCell hab (Nat.zero_lt_of_lt i.isLt) i.castSucc (by simpa [intervalGridCell,digitShotBin,i.isLt] using hx)⟩

theorem digitShotBin_exists {a b x : ℝ} {n : ℕ} (hab : a < b) (hn : 0<n) (hx : x ∈ Set.Ico a b) : ∃ i : Fin n, x ∈ digitShotBin a b i := by
  obtain ⟨i,hi,_⟩ := existsUnique_mem_intervalGridCell hab hn ⟨hx.1,hx.2.le⟩
  by_cases h : i.val<n
  · exact ⟨⟨i.val,h⟩,by simpa [intervalGridCell,h,digitShotBin] using hi⟩
  · have : x=b := by simpa [intervalGridCell,h] using hi
    exact (hx.2.ne this).elim

def digitShotArc {n : ℕ} (i : Fin n) : Set UnitAddCircle := (fun x : ℝ ↦ (x : UnitAddCircle)) '' digitShotBin 0 1 i

private theorem arc_iff {n : ℕ} (i : Fin n) (x : ℝ) : (x : UnitAddCircle) ∈ digitShotArc i ↔ Int.fract x ∈ digitShotBin 0 1 i := by
  constructor
  · rintro ⟨y,hy,he⟩
    have hf := congrArg (fun z : UnitAddCircle ↦ ((AddCircle.equivIco 1 0 z).val)) he
    simp only [AddCircle.coe_equivIco_mk_apply,div_one,mul_one] at hf
    rwa [← hf, Int.fract_eq_self.mpr (digitShotBin_spec zero_lt_one i hy).1]
  · intro h; exact ⟨_,h,AddCircle.coe_fract x⟩

private theorem arc_measurable {n : ℕ} (i : Fin n) : MeasurableSet (digitShotArc i) := by
  let f : UnitAddCircle → ℝ := fun z ↦ (AddCircle.equivIco 1 0 z).val
  have hf : Measurable f := measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  rw [show digitShotArc i = f ⁻¹' digitShotBin 0 1 i from by
    ext z; obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
    simpa [f,AddCircle.coe_equivIco_mk_apply] using arc_iff i x]
  exact measurableSet_Ico.preimage hf

private theorem arc_frontier {n : ℕ} (i : Fin n) : AddCircle.haarAddCircle (frontier (digitShotArc i)) = 0 := by
  let q : ℝ → UnitAddCircle := (↑)
  let a := intervalGridPoint 0 1 n i.val
  let b := intervalGridPoint 0 1 n (i.val+1)
  have hcl : closure (digitShotArc i) ⊆ q '' Set.Icc a b := closure_minimal (image_mono Ico_subset_Icc_self) (isCompact_Icc.image (AddCircle.continuous_mk' (1:ℝ))).isClosed
  have hop : q '' Set.Ioo a b ⊆ interior (digitShotArc i) := interior_maximal (image_mono Ioo_subset_Ico_self) (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)
  have hsingle (z : UnitAddCircle) : AddCircle.haarAddCircle {z} = 0 := by
    have h := AddCircle.volume_closedBall (1:ℝ) (x:=z) 0
    rw [AddCircle.volume_eq_smul_haarAddCircle] at h
    simpa [Metric.closedBall_zero] using h
  apply measure_mono_null (t := {q a} ∪ {q b}) _ (measure_union_null (hsingle _) (hsingle _))
  intro z hz
  obtain ⟨y,hy,rfl⟩ := hcl (frontier_subset_closure hz)
  by_cases ha : y=a
  · exact Or.inl (congrArg q ha)
  by_cases hb : y=b
  · exact Or.inr (congrArg q hb)
  exact (hz.2 (hop ⟨y,⟨lt_of_le_of_ne hy.1 (Ne.symm ha),lt_of_le_of_ne hy.2 hb⟩,rfl⟩)).elim

private theorem arc_mass {n : ℕ} (i : Fin n) : AddCircle.haarAddCircle (digitShotArc i) = ENNReal.ofReal (1/(n:ℝ)) := by
  let q : ℝ → UnitAddCircle := (↑)
  have hp : MeasurePreserving q (volume.restrict (Set.Ico 0 1)) AddCircle.haarAddCircle := by
    have hh := UnitAddCircle.measurePreserving_mk 0
    rw [restrict_Ico_eq_restrict_Ioc]
    convert hh using 1 <;> simp [q,AddCircle.volume_eq_smul_haarAddCircle]
  rw [← hp.measure_preimage (arc_measurable i).nullMeasurableSet, Measure.restrict_apply ((arc_measurable i).preimage hp.measurable)]
  rw [show q ⁻¹' digitShotArc i ∩ Set.Ico 0 1 = digitShotBin 0 1 i by
    ext x; constructor
    · intro h; simpa [Int.fract_eq_self.mpr h.2] using (arc_iff i x).mp h.1
    · intro h; have hi := (digitShotBin_spec zero_lt_one i h).1
      exact ⟨(arc_iff i x).mpr (by simpa [Int.fract_eq_self.mpr hi] using h),hi⟩]
  rw [digitShotBin, Real.volume_Ico, intervalGridPoint_succ_sub (Nat.zero_lt_of_lt i.isLt),sub_zero]

def euclideanShotCell {ε A : ℝ} (he : 0<ε) (hA : ε<A) {n : ℕ} (i : EuclideanShotIndex n) : EuclideanDigitGridCell where
  parity := i.1
  lo := intervalGridPoint ε A n i.2.1.val
  hi := intervalGridPoint ε A n (i.2.1.val+1)
  positive := he.trans_le (intervalGridPoint_mem_Icc hA.le (Nat.zero_lt_of_lt i.2.1.isLt) i.2.1.isLt.le).1
  ordered := intervalGridPoint_strictMono_step hA (Nat.zero_lt_of_lt i.2.1.isLt)
  arc := digitShotArc i.2.2
  measurable := arc_measurable _
  frontier_null := arc_frontier _

theorem euclideanShotCell_rate {ε A : ℝ} (he : 0<ε) (hA : ε<A) {n : ℕ} (i : EuclideanShotIndex n) :
    (euclideanShotCell he hA i).rate = Real.toNNReal (6*(A-ε)/Real.pi^2/(n:ℝ)^2) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.2.1.isLt
  apply NNReal.eq
  rw [EuclideanDigitGridCell.rate, NNReal.coe_mul,EuclideanDigitGridCell.coe_radialRate, Real.coe_toNNReal _ (by positivity [sub_pos.mpr hA])]
  simp only [euclideanShotCell,arc_mass,intervalGridPoint_succ_sub (Nat.zero_lt_of_lt i.2.1.isLt)]
  change _ * (ENNReal.ofReal (1/(n:ℝ))).toReal = _
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

def euclideanShotEvent (ε A : ℝ) {n : ℕ} (i : EuclideanShotIndex n) (N j : ℕ) : Set ℝ :=
  {x | (Nat.mod j 2)=i.1.val ∧ Real.log N/(gaussDigitAt j x:ℝ) ∈ digitShotBin ε A i.2.1 ∧ Int.fract (euclideanHeight N x (j+1)) ∈ digitShotBin 0 1 i.2.2}

theorem euclideanShotCell_event {ε A : ℝ} (he : 0<ε) (hA : ε<A) {n : ℕ} (i : EuclideanShotIndex n) (N j : ℕ) :
    (euclideanShotCell he hA i).event N j = euclideanShotEvent ε A i N j := by
  ext x; by_cases hp : (Nat.mod j 2)=i.1.val <;> simp [euclideanShotCell,EuclideanDigitGridCell.event,EuclideanDigitGridCell.digits,
    euclideanShotEvent,digitShotBin,digitGridPhase,arc_iff,hp]

theorem euclideanShotEvent_unique {ε A : ℝ} (hA : ε<A) {n N j : ℕ} {x : ℝ} {i l : EuclideanShotIndex n}
    (hi : x ∈ euclideanShotEvent ε A i N j) (hl : x ∈ euclideanShotEvent ε A l N j) : i=l := by
  apply Prod.ext (Fin.ext (hi.1.symm.trans hl.1)); apply Prod.ext <;> apply Fin.ext
  · exact (digitShotBin_spec hA _ hi.2.1).2.symm.trans (digitShotBin_spec hA _ hl.2.1).2
  · exact (digitShotBin_spec zero_lt_one _ hi.2.2).2.symm.trans (digitShotBin_spec zero_lt_one _ hl.2.2).2

theorem euclideanShotEvent_exists {ε A : ℝ} (hA : ε<A) {n N j : ℕ} (hn : 0<n) {x : ℝ}
    (hx : Real.log N/(gaussDigitAt j x:ℝ) ∈ Set.Ico ε A) : ∃ i : EuclideanShotIndex n, x ∈ euclideanShotEvent ε A i N j := by
  obtain ⟨i,hi⟩ := digitShotBin_exists hA hn hx
  obtain ⟨u,hu⟩ := digitShotBin_exists zero_lt_one hn ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  exact ⟨(⟨(Nat.mod j 2),Nat.mod_lt _ (by norm_num)⟩,i,u),rfl,hi,hu⟩

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitPoissonTarget
section

open Filter MeasureTheory Set
open scoped Topology

namespace Erdos1002
noncomputable section

def euclideanGridTargetWeight (ε A : ℝ) (n : ℕ) (i : Fin 2 × Fin n × Fin n) : ℝ :=
  (-1:ℝ)^i.1.val * bernoulliMark ((i.2.2.val:ℝ)/n) / (ε+(i.2.1.val:ℝ)*(A-ε)/n)

def euclideanGridTargetRate (ε A : ℝ) (n : ℕ) (_ : Fin 2 × Fin n × Fin n) : NNReal :=
  Real.toNNReal (6*(A-ε)/Real.pi^2/(n:ℝ)^2)

private def tag (n : ℕ) (x : ℝ) : ℝ := (⌊x*n⌋₊ : ℝ)/n
private abbrev unitSquare := uniform01Measure.prod uniform01Measure
private def grid (n : ℕ) (z : ℝ × ℝ) := (tag n z.1, tag n z.2)

private theorem tag_meas (n : ℕ) : Measurable (tag n) :=
  ((measurable_of_countable (f := ((↑) : ℕ → ℝ))).comp (Nat.measurable_floor.comp (measurable_id.mul_const _))).div_const _

private theorem tag_integral (n : ℕ) (hn : 0 < n) (f : ℝ → ℂ) :
    (∫ x, f (tag n x) ∂uniform01Measure) = (n : ℂ)⁻¹ * ∑ i : Fin n, f (i.val/n) := by
  let a (k : ℕ) : ℝ := k/n
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hstep (k : ℕ) : a k ≤ a (k+1) := by dsimp [a]; gcongr; exact_mod_cast Nat.le_succ k
  have he (k : ℕ) : (fun x ↦ f (tag n x)) =ᵐ[volume.restrict (Ioo (a k) (a (k+1)))] (fun _ ↦ f (a k)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    have h0 : (0:ℝ) ≤ x*n := (Nat.cast_nonneg k).trans ((div_le_iff₀ hp).mp hx.1.le)
    have hk : ⌊x*n⌋₊ = k := (Nat.floor_eq_iff h0).mpr ⟨(div_le_iff₀ hp).mp hx.1.le,
      by simpa only [Nat.cast_add,Nat.cast_one] using (lt_div_iff₀ hp).mp hx.2⟩
    simp [tag,hk,a]
  have hcell (k : ℕ) : (∫ x in a k..a (k+1), f (tag n x)) = (n:ℂ)⁻¹ * f (a k) := by
    rw [intervalIntegral.integral_of_le (hstep k), integral_Ioc_eq_integral_Ioo, integral_congr_ae (he k), setIntegral_const,
      Real.volume_real_Ioo_of_le (hstep k), Complex.real_smul]
    dsimp [a]; push_cast; ring
  have hi (k : ℕ) : IntervalIntegrable (fun x ↦ f (tag n x)) volume (a k) (a (k+1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hstep k)).mpr ((integrable_congr (he k)).mpr (integrableOn_const (by simp [Real.volume_Ioo])))
  have h := intervalIntegral.sum_integral_adjacent_intervals (n := n) (fun k _ ↦ hi k)
  simp_rw [hcell] at h
  rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range] at h
  simpa only [a, Nat.cast_zero, zero_div, div_self hp.ne', intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, uniform01Measure] using h.symm

private def F (ε A t : ℝ) (s : Fin 2) (z : ℝ × ℝ) :=
  signedAnnularExponentIntegrand t (((-1:ℝ)^s.val)*(ε+(A-ε)*z.1),z.2)

private theorem F_meas (ε A t : ℝ) (s : Fin 2) : Measurable (F ε A t s) :=
  (measurable_signedAnnularExponentIntegrand t).comp ((measurable_const.mul (measurable_const.add
    (measurable_const.mul measurable_fst))).prodMk measurable_snd)

private theorem F_bound (ε A t : ℝ) (s : Fin 2) (z : ℝ × ℝ) : ‖F ε A t s z‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_exp]; norm_num

private theorem F_grid_int (ε A t : ℝ) (s : Fin 2) (n : ℕ) : Integrable (fun z ↦ F ε A t s (grid n z)) unitSquare :=
  (integrable_const (2:ℝ)).mono' ((F_meas ..).comp (((tag_meas n).comp measurable_fst).prodMk ((tag_meas n).comp measurable_snd))).aestronglyMeasurable
    (.of_forall fun _ ↦ F_bound ..)

private theorem F_grid_sum (ε A t : ℝ) (s : Fin 2) (n : ℕ) (hn : 0 < n) :
    (∫ z, F ε A t s (grid n z) ∂unitSquare) = ((n:ℂ)⁻¹)^2 * ∑ i : Fin n, ∑ j : Fin n,
      F ε A t s ((i.val:ℝ)/n,(j.val:ℝ)/n) := by
  rw [integral_prod _ (F_grid_int ..)]
  change (∫ x, (fun v ↦ ∫ y, F ε A t s (v,tag n y) ∂uniform01Measure) (tag n x) ∂uniform01Measure) = _
  rw [tag_integral n hn (fun v ↦ ∫ y, F ε A t s (v,tag n y) ∂uniform01Measure)]
  have hi (v : ℝ) := tag_integral n hn (fun y ↦ F ε A t s (v,y))
  simp_rw [hi]
  rw [← Finset.mul_sum, pow_two, mul_assoc]

private theorem F_grid_tendsto {ε A : ℝ} (hε : 0 < ε) (hA : ε < A) (t : ℝ) (s : Fin 2) :
    Tendsto (fun m : ℕ ↦ ∫ z, F ε A t s (grid (m+1) z) ∂unitSquare) atTop (𝓝 (∫ z, F ε A t s z ∂unitSquare)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ (2:ℝ))
    (fun m ↦ (F_grid_int ..).aestronglyMeasurable) (integrable_const _)
    (fun m ↦ .of_forall fun z ↦ F_bound ..)
  have hu : ∀ᵐ x ∂uniform01Measure, x ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := uniform01Measure)).ae hu,
    (Measure.quasiMeasurePreserving_snd (μ := uniform01Measure)).ae hu] with z hx hy
  have ht {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun m : ℕ ↦ tag (m+1) x) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop hx).comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have hz : Tendsto (fun m : ℕ ↦ grid (m+1) z) atTop (𝓝 z) := (ht hx.1.le).prodMk_nhds (ht hy.1.le)
  have hnon : (-1:ℝ)^s.val * (ε+(A-ε)*z.1) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity [sub_pos.mpr hA, hx.1])
  have hc : ContinuousAt (F ε A t s) z := by
    change ContinuousAt (fun p : ℝ × ℝ ↦ Complex.exp ((t : ℂ) * (↑(bernoulliMark p.2 / ((-1:ℝ)^s.val * (ε+(A-ε)*p.1))) : ℂ) * Complex.I) - 1) z
    have hden : Continuous (fun p : ℝ × ℝ ↦ (-1:ℝ)^s.val * (ε+(A-ε)*p.1)) := by fun_prop
    exact ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      ((continuous_bernoulliMark.comp continuous_snd).continuousAt.div hden.continuousAt hnon))).mul continuousAt_const).cexp.sub continuousAt_const
  exact hc.tendsto.comp hz

private abbrev density (ε A : ℝ) : ℝ := 6*(A-ε)/Real.pi^2

private theorem exponent_identity {ε A : ℝ} (hε : 0 < ε) (hA : ε < A) (t : ℝ) :
    signedAnnularPoissonExponent ε A t = (density ε A : ℂ) * ∑ s : Fin 2, ∫ z, F ε A t s z ∂unitSquare := by
  let g (r : ℝ) := ∫ u, signedAnnularExponentIntegrand t (r,u) ∂uniform01Measure
  have hi := integrable_signedAnnularExponentIntegrand_raw ε A t
  have hg : IntegrableOn g (signedAnnulusSet ε A) := by
    simpa only [g, IntegrableOn, signedAnnulusFiniteMeasure_toMeasure] using hi.integral_prod_left
  have hs (s : Fin 2) : (∫ z, F ε A t s z ∂unitSquare) = ∫ r in 0..1, g (((-1:ℝ)^s.val)*(ε+(A-ε)*r)) := by
    have hf : Integrable (F ε A t s) unitSquare := (integrable_const (2:ℝ)).mono' (F_meas ..).aestronglyMeasurable (.of_forall fun _ ↦ F_bound ..)
    rw [integral_prod _ hf, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rfl
  have ha (k : ℝ → ℂ) : (A-ε) • (∫ r in 0..1, k (ε+(A-ε)*r)) = ∫ r in ε..A, k r := by
    simpa only [mul_zero, add_zero, mul_one, add_sub_cancel] using
      intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) k (A-ε) ε
  have hsum : (∫ z, signedAnnularExponentIntegrand t z ∂((signedAnnulusFiniteMeasure ε A : Measure ℝ).prod uniform01Measure)) =
      (A-ε) • ∑ s : Fin 2, ∫ z, F ε A t s z ∂unitSquare := by
    rw [integral_prod _ hi, signedAnnulusFiniteMeasure_toMeasure]
    change (∫ r in signedAnnulusSet ε A, g r) = _
    rw [signedAnnulusSet, setIntegral_union (disjoint_signedAnnulus_halves hε.le) measurableSet_Ioo
      (hg.mono_set subset_union_left) (hg.mono_set subset_union_right), Fin.sum_univ_two, hs, hs]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul, smul_add]
    rw [ha g, ha (fun r ↦ g (-r)), intervalIntegral.integral_comp_neg g, intervalIntegral.integral_of_le hA.le,
      intervalIntegral.integral_of_le (neg_le_neg hA.le), integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, add_comm]
  rw [signedAnnularPoissonExponent, hsum, smul_smul, Complex.real_smul]
  congr 1
  apply congrArg Complex.ofReal; dsimp only [density]; ring

private theorem finite_exponent {ε A : ℝ} (hA : ε < A) (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (∑ i : Fin 2 × Fin n × Fin n, (euclideanGridTargetRate ε A n i : ℂ) *
      (Complex.exp ((t:ℂ)*(euclideanGridTargetWeight ε A n i)*Complex.I) - 1)) =
      (density ε A : ℂ) * ∑ s : Fin 2, ∫ z, F ε A t s (grid n z) ∂unitSquare := by
  have hcell (s : Fin 2) (i j : Fin n) :
      (Complex.exp ((t:ℂ)*(euclideanGridTargetWeight ε A n (s,i,j))*Complex.I) - 1) =
      F ε A t s ((i.val:ℝ)/n,(j.val:ℝ)/n) := by
    unfold F signedAnnularExponentIntegrand signedAnnularJumpKernel markedShotKernel euclideanGridTargetWeight
    dsimp only
    rw [show (A-ε)*((i.val:ℝ)/n) = (i.val:ℝ)*(A-ε)/n by ring]
    fin_cases s <;> simp only [pow_zero, one_mul, pow_one, neg_one_mul, div_neg, neg_div]
  have hr (i : Fin 2 × Fin n × Fin n) : (euclideanGridTargetRate ε A n i : ℂ) = (density ε A : ℂ) * ((n:ℂ)⁻¹)^2 := by
    change (((Real.toNNReal _ : ℝ) : ℂ)) = _
    rw [Real.coe_toNNReal _ (by positivity [sub_pos.mpr hA])]
    dsimp only [density]; push_cast; ring
  simp only [Fintype.sum_prod_type, hr, hcell, F_grid_sum _ _ _ _ _ hn]
  simp only [Finset.mul_sum, mul_assoc]

theorem tendsto_euclideanGridTarget_law {ε A : ℝ} (hε : 0 < ε) (hA : ε < A) :
    Tendsto (fun m : ℕ ↦ weightedIndependentPoissonLaw (euclideanGridTargetRate ε A (m+1))
      (euclideanGridTargetWeight ε A (m+1))) atTop (𝓝 (annularCompoundPoissonProbability ε A)) := by
  apply levy_continuity_real
  intro t
  rw [charFun_annularCompoundPoissonProbability hε.le hA, exponent_identity hε hA t]
  have ht := (tendsto_finsetSum Finset.univ (fun s _ ↦ F_grid_tendsto hε hA t s)).const_mul (density ε A : ℂ)
  apply (Complex.continuous_exp.continuousAt.tendsto.comp ht).congr'
  filter_upwards with m
  rw [charFun_weightedIndependentPoissonLaw, finite_exponent hA (m+1) (by omega) t]
  rfl

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitPoissonGridShot
section

open Filter MeasureTheory Set Finset
open scoped ENNReal Topology
namespace Erdos1002
noncomputable section
open MultivariateFactorialMomentMethod
local instance digShotDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev digitShotRadius (N j : ℕ) (x : ℝ) : ℝ := Real.log N / (gaussDigitAt j x : ℝ)

def bulkAnnularDigitShot (ε A : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ euclideanBulkIndices N, if digitShotRadius N j x ∈ Set.Ico ε A then
    (-1:ℝ)^j * bernoulliMark (euclideanHeight N x (j+1)) / digitShotRadius N j x else 0

def bulkAnnularDigitCount (ε A : ℝ) (N : ℕ) : ℝ → ℕ := finiteEventCount (euclideanBulkIndices N) fun j ↦ digitShotRadius N j ⁻¹' Set.Ico ε A

private abbrev bulkDigitMeshWeight (ε A : ℝ) {n : ℕ} := euclideanGridTargetWeight ε A n

def bulkDigitMeshShot (ε A : ℝ) (n N : ℕ) (x : ℝ) : ℝ := weightedCountSum (bulkDigitMeshWeight ε A (n:=n))
  (digitGridCounts (euclideanBulkIndices N) (fun i j ↦ euclideanShotEvent ε A i N j) x)

theorem measurable_digitShotRadius (N j : ℕ) : Measurable (digitShotRadius N j) :=
  measurable_const.div ((measurable_of_countable (f:=fun a : ℕ ↦ (a:ℝ))).comp (measurable_gaussDigitAt j))

theorem measurable_bulkAnnularDigitShot (ε A : ℝ) (N : ℕ) : Measurable (bulkAnnularDigitShot ε A N) := by
  apply Finset.measurable_fun_sum
  intro j _
  have hh : Measurable (fun x ↦ euclideanHeight N x (j+1)) := measurable_const.mul (Finset.measurable_fun_prod (Finset.range (j+1)) fun k _ ↦ measurable_gaussOrbit k)
  exact Measurable.ite (measurableSet_Ico.preimage (measurable_digitShotRadius N j))
    ((measurable_const.mul (bernoulliMark_measurable.comp hh)).div (measurable_digitShotRadius N j)) measurable_const

theorem measurable_bulkDigitMeshShot {ε A : ℝ} (he : 0<ε) (hA : ε<A) (n N : ℕ) : Measurable (bulkDigitMeshShot ε A n N) :=
  (continuous_weightedCountSum _).measurable.comp (measurable_digitGridCounts _ fun i j ↦
    (euclideanShotCell_event he hA i N j) ▸ (euclideanShotCell he hA i).event_measurable N j)

theorem bulkDigitMeshShot_law {ε A : ℝ} (he : 0<ε) (hA : ε<A) (n : ℕ)
    (h : ∀ k : EuclideanShotIndex n → ℕ, Tendsto (fun N ↦ ∑ j ∈ digitGridAdmissible (euclideanBulkIndices N) (euclideanShotCell he hA) k,
      uniform01Measure.real (⋂ z : DigitGridOccurrence k, (euclideanShotCell he hA z.1).event N (j z))) atTop
      (𝓝 (∏ i, ((euclideanShotCell he hA i).rate : ℝ)^(k i)))) :
    Tendsto (fun N ↦ uniform01.map (bulkDigitMeshShot ε A n N)) atTop
      (𝓝 (weightedIndependentPoissonLaw (fun _ : EuclideanShotIndex n ↦ Real.toNNReal (6*(A-ε)/Real.pi^2/(n:ℝ)^2)) (bulkDigitMeshWeight ε A))) := by
  let E N (i : EuclideanShotIndex n) j := euclideanShotEvent ε A i N j
  have hm N i j : MeasurableSet (E N i j) := by
    change MeasurableSet (euclideanShotEvent ε A i N j)
    rw [← euclideanShotCell_event he hA]; exact (euclideanShotCell he hA i).event_measurable N j
  have hc := digitGrid_count_poisson euclideanBulkIndices E (fun i j ↦ (Nat.mod j 2)=i.1.val) (fun i ↦ (euclideanShotCell he hA i).rate) hm
    (fun N i l hil j ↦ Set.disjoint_left.mpr fun _ hi hl ↦ hil (euclideanShotEvent_unique hA hi hl))
    (fun N i j ⟨x,hx⟩ ↦ hx.1) (fun k ↦ by simp only [E,← euclideanShotCell_event he hA]; exact h k)
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hc (continuous_weightedCountSum (bulkDigitMeshWeight ε A))
  simp only [euclideanShotCell_rate] at ht
  apply ht.congr' (Eventually.of_forall fun N ↦ ?_)
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map _ (Measure.map _ uniform01Measure) = Measure.map _ uniform01Measure
  rw [Measure.map_map (continuous_weightedCountSum _).measurable (measurable_digitGridCounts _ (hm N))]
  rfl

private theorem ratio_error {r t m p ε d e : ℝ} (he : 0<ε) (ht : ε≤t) (hr : t≤r)
    (hgap : r-t≤d) (hd : 0≤d) (hm : |m-p|≤e) (hp : |p|≤1/8) :
    |m/r - p/t| ≤ e/ε + (1/8)*d/ε^2 := by
  have ht0 := he.trans_le ht
  have hr0 := ht0.trans_le hr
  have h1 : |(m-p)/r| ≤ e/ε := by
    rw [abs_div,abs_of_pos hr0]; exact div_le_div₀ ((abs_nonneg _).trans hm) hm he (ht.trans hr)
  have h2 : |p*((t-r)/(r*t))| ≤ (1/8)*d/ε^2 := by
    rw [abs_mul,abs_div,abs_of_pos (mul_pos hr0 ht0),abs_of_nonpos (sub_nonpos.mpr hr), neg_sub, mul_div_assoc]
    apply mul_le_mul hp _ (div_nonneg (sub_nonneg.mpr hr) (mul_nonneg hr0.le ht0.le)) (by norm_num)
    exact div_le_div₀ hd hgap (sq_pos_of_pos he) (by rw [sq]; gcongr <;> linarith)
  calc
    _ = |(m-p)/r+p*((t-r)/(r*t))| := by congr 1; field_simp; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem digitMesh_kernel_error {ε A : ℝ} (he : 0<ε) (hA : ε<A) {n N j : ℕ} {x : ℝ} {i : EuclideanShotIndex n}
    (hi : x ∈ euclideanShotEvent ε A i N j) :
    |(-1:ℝ)^j*bernoulliMark (euclideanHeight N x (j+1))/digitShotRadius N j x - bulkDigitMeshWeight ε A i| ≤
      (1/(2*ε) + (A-ε)/(8*ε^2))/(n:ℝ) := by
  let t := intervalGridPoint ε A n i.2.1.val
  let p := intervalGridPoint 0 1 n i.2.2.val
  let u := Int.fract (euclideanHeight N x (j+1))
  have hn := Nat.zero_lt_of_lt i.2.1.isLt
  have hR := intervalGridPoint_mem_Icc hA.le hn i.2.1.isLt.le
  have hgap : digitShotRadius N j x-t ≤ (A-ε)/n := by
    have hh := hi.2.1.2.le
    linarith [intervalGridPoint_succ_sub (a:=ε) (b:=A) (k:=i.2.1.val) hn]
  have hphase : u-p ≤ 1/(n:ℝ) := by
    have hh := hi.2.2.2.le
    have hs := intervalGridPoint_succ_sub (a:=(0:ℝ)) (b:=1) (k:=i.2.2.val) hn
    dsimp [u,p]; linarith
  have h := ratio_error he hR.1 hi.2.1.1 hgap (div_nonneg (sub_nonneg.mpr hA.le) (Nat.cast_nonneg n))
    (le_trans (abs_bernoulliMark_sub_le_of_le (a:=p) (b:=u) hi.2.2.1) (div_le_div_of_nonneg_right hphase (by norm_num : (0:ℝ)≤2))) (abs_bernoulliMark_le_one_eighth p)
  have hrw : bernoulliMark (euclideanHeight N x (j+1)) = bernoulliMark u := by simp [u,bernoulliMark]
  have hp : p = (i.2.2.val:ℝ)/n := by simp [p,intervalGridPoint]
  have hsign : (-1 : ℝ)^j = (-1 : ℝ)^i.1.val := calc
    _ = (-1 : ℝ)^(Nat.mod j 2) := neg_one_pow_eq_pow_mod_two j
    _ = _ := congrArg (fun k : ℕ ↦ (-1 : ℝ)^k) hi.1
  rw [bulkDigitMeshWeight,euclideanGridTargetWeight,hsign,hrw,← hp,
    mul_div_assoc,mul_div_assoc,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact h.trans_eq (by ring)

theorem bulkDigitMeshShot_error {ε A : ℝ} (he : 0<ε) (hA : ε<A) {n : ℕ} (hn : 0<n) (N : ℕ) (x : ℝ) :
    |bulkAnnularDigitShot ε A N x - bulkDigitMeshShot ε A n N x| ≤
      ((1/(2*ε) + (A-ε)/(8*ε^2))/(n:ℝ)) * bulkAnnularDigitCount ε A N x := by
  classical
  let E := fun (i : EuclideanShotIndex n) j ↦ euclideanShotEvent ε A i N j
  let s := euclideanBulkIndices N
  have expand : bulkDigitMeshShot ε A n N x = ∑ j ∈ s, ∑ i, if x ∈ E i j then bulkDigitMeshWeight ε A i else 0 := by
    simp only [bulkDigitMeshShot,weightedCountSum,digitGridCounts,finiteEventCount,Nat.cast_sum,Finset.sum_mul]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _
    by_cases hh : x ∈ E i j <;> simp_all only [E,ite_true,ite_false,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul]
  rw [expand,bulkAnnularDigitShot,← Finset.sum_sub_distrib,bulkAnnularDigitCount,finiteEventCount,Nat.cast_sum, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j _
  by_cases h : digitShotRadius N j x ∈ Set.Ico ε A
  · obtain ⟨i,hi⟩ := euclideanShotEvent_exists hA hn h
    have hs : ∑ l, (if x ∈ E l j then bulkDigitMeshWeight ε A l else 0) = bulkDigitMeshWeight ε A i := by
      rw [Finset.sum_eq_single i,if_pos hi]
      · intro l _ hl; exact if_neg (fun h ↦ hl (euclideanShotEvent_unique hA h hi))
      · simp
    simp only [if_pos h,hs,Set.mem_preimage,Nat.cast_one,mul_one]
    exact digitMesh_kernel_error he hA hi
  · have hz (i : EuclideanShotIndex n) : x ∉ E i j := fun hi ↦ h (digitShotBin_spec hA _ hi.2.1).1
    simp [hz,h]

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitFactorization
section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Erdos1002
noncomputable section

private abbrev rho := (527/540 : ℝ)
private abbrev W := gaussLebesguePrefixWeight
private theorem uniform_change (f : ℝ → ℝ) :
    (∫ x, f x ∂uniform01Measure) = ∫ x, W x * f x ∂gaussMeasure := by
  rw [uniform01Measure, restrict_Ioo_eq_restrict_Ioc, ← gaussMeasure_withDensity_lebesgueOverGaussDensity,
    integral_withDensity_eq_integral_toReal_smul measurable_lebesgueOverGaussDensity
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [gaussMeasure_unit_ae] with x hx
  exact congrArg (· * f x) (ENNReal.toReal_ofReal ((Real.log_pos one_lt_two).le.trans
    (gaussLebesguePrefixWeight_bounds ⟨hx.1.le,hx.2⟩).1))
private theorem W0 : GaussUnitNonnegative W := fun _ hx ↦
  (Real.log_pos one_lt_two).le.trans (gaussLebesguePrefixWeight_bounds hx).1
private theorem Wb : GaussUnitUpperBound (2*Real.log 2) W := fun _ hx ↦ (gaussLebesguePrefixWeight_bounds hx).2
private theorem Wlip : GaussUnitLipschitzBound (Real.log 2) W := fun x _ y _ ↦ (abs_gaussLebesguePrefixWeight_sub x y).le
private theorem Wmean : (∫ x, W x ∂gaussMeasure) = 1 := by simpa using (uniform_change (fun _ ↦ 1)).symm

theorem euclidean_uniform_future_relative {E : Set ℝ} (hE : MeasurableSet E) (k : ℕ) :
    |uniform01Measure.real (gaussOrbit k ⁻¹' E) - gaussMeasure.real E| ≤
      ((527/540 : ℝ)^k * Real.log 2) * gaussMeasure.real E := by
  let P := (gaussTransfer^[k]) W
  let g := E.indicator (fun _ : ℝ ↦ (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator hE
  have hpre : (fun x ↦ g (gaussOrbit k x)) = (gaussOrbit k ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) := rfl
  have h := uniform_change (fun x ↦ g (gaussOrbit k x))
  rw [integral_mul_comp_gaussOrbit_eq_gaussTransfer_iterate measurable_gaussLebesguePrefixWeight hg W0 Wb k] at h
  have hi : (fun y ↦ P y * g y) = E.indicator P := by
    funext x; by_cases hx : x ∈ E <;> simp [g,hx]
  change (∫ x, g (gaussOrbit k x) ∂uniform01Measure) = ∫ x, P x*g x ∂gaussMeasure at h
  rw [hpre, hi] at h
  change (∫ x, (gaussOrbit k ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) x ∂uniform01Measure) =
    ∫ x, E.indicator P x ∂gaussMeasure at h
  rw [integral_indicator (hE.preimage (measurable_gaussOrbit k)),setIntegral_const, smul_eq_mul, mul_one,
    integral_indicator hE] at h
  have hone : (∫ _x in E, (1:ℝ) ∂gaussMeasure) = gaussMeasure.real E := by simp
  rw [h, ← hone]
  have hI := integrable_gaussTransfer_iterate_of_unit_bounds measurable_gaussLebesguePrefixWeight W0 Wb k
  rw [← integral_sub hI.integrableOn (integrable_const _)]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ _x in E, rho^k*Real.log 2 ∂gaussMeasure := by
      apply integral_mono_ae (hI.integrableOn.sub (integrable_const _)).abs (integrable_const _)
      filter_upwards [ae_restrict_of_ae gaussMeasure_unit_ae] with x hx
      change |P x - 1| ≤ rho^k*Real.log 2
      simpa only [Wmean] using abs_gaussTransfer_iterate_sub_integral_le (Real.log_pos one_lt_two).le
        measurable_gaussLebesguePrefixWeight W0 Wb Wlip k ⟨hx.1.le,hx.2⟩
    _ = _ := by simp [mul_comm]

def euclideanDigitTuple {r : ℕ} (times : Fin r → ℕ) (cells : Fin r → Set ℕ) : Set ℝ :=
  {x | ∀ i, gaussDigitAt (times i) x ∈ cells i}

def euclideanDigitMass (s : Set ℕ) : ℝ := gaussMeasure.real (gaussFirstDigitNat ⁻¹' s)

theorem measurableSet_euclideanDigitTuple {r : ℕ} (times : Fin r → ℕ) (cells : Fin r → Set ℕ) :
    MeasurableSet (euclideanDigitTuple times cells) := by
  rw [show euclideanDigitTuple times cells = ⋂ i, gaussDigitAt (times i) ⁻¹' cells i by ext; simp [euclideanDigitTuple]]
  exact MeasurableSet.iInter (fun i ↦ (measurable_gaussDigitAt (times i)) (Set.to_countable _).measurableSet)

private abbrev clip (s : Set ℕ) := Ioc (0:ℝ) 1 ∩ gaussFirstDigitNat ⁻¹' s
private theorem clipM (s : Set ℕ) : MeasurableSet (clip s) :=
  measurableSet_Ioc.inter (measurable_gaussFirstDigitNat (Set.to_countable _).measurableSet)
private theorem clipMass (s : Set ℕ) : gaussMeasure.real (clip s) = euclideanDigitMass s := by
  apply measureReal_congr
  filter_upwards [gaussMeasure_unit_ae] with x hx
  exact ⟨And.right, fun h ↦ ⟨hx,h⟩⟩

private theorem stat_mix {r g : ℕ} (hr : 0 < r) (times : Fin r → ℕ) (cells : Fin r → Set ℕ)
    (hg : 0 < g) (hgap : ∀ i j, i < j → times i + g ≤ times j) :
    |gaussMeasure.real (euclideanDigitTuple times cells) - ∏ i, euclideanDigitMass (cells i)| ≤
      ((1 + gaussDigitExponentialRate g)^(r-1) - 1) * ∏ i, euclideanDigitMass (cells i) := by
  let l := List.ofFn fun i ↦ gaussOrbit (times i) ⁻¹' clip (cells i)
  obtain ⟨errs,hM,he⟩ := gaussDigitPsiMixing_exponential times (fun i ↦ clip (cells i)) g
    (fun i ↦ clipM _) (fun i ↦ ⟨cells i,rfl⟩) hg hgap
  have hn : l ≠ [] := fun h ↦ by have := congrArg List.length h; simp [l] at this; omega
  have hl := hM.length_errors_add_one hn
  simp only [List.length_ofFn] at hl
  have heq : errs.length = r-1 := by omega
  have h := hM.abs_measure_intersection_sub_product_le_pow gaussMeasure (gaussDigitExponentialRate_nonnegative g) he
  have hp : eventProbabilityProduct gaussMeasure l = ∏ i, euclideanDigitMass (cells i) := by
    simp only [eventProbabilityProduct,l,List.map_ofFn,Function.comp_apply,List.prod_ofFn,
      gaussMeasure_real_gaussOrbit_preimage _ (clipM _),clipMass]
  have hset : gaussMeasure.real (orderedEventIntersection l) = gaussMeasure.real (euclideanDigitTuple times cells) := by
    apply measureReal_congr
    have hu (i : Fin r) : ∀ᵐ x ∂gaussMeasure, gaussOrbit (times i) x ∈ Ioc (0:ℝ) 1 :=
      (show MeasurePreserving (gaussOrbit (times i)) gaussMeasure gaussMeasure from
        ⟨measurable_gaussOrbit _, map_gaussMap_iterate_gaussMeasure _⟩).quasiMeasurePreserving.ae gaussMeasure_unit_ae
    filter_upwards [ae_all_iff.mpr hu] with x hx
    rw [mem_orderedEventIntersection_ofFn_iff]
    exact ⟨fun h i ↦ (h i).2, fun h i ↦ ⟨hx i,h i⟩⟩
  change |gaussMeasure.real (orderedEventIntersection l) - eventProbabilityProduct gaussMeasure l| ≤ _ at h
  rwa [hset, hp, heq] at h

private theorem pow_error (e : ℝ) (he : 0 ≤ e) (hb : e ≤ 6) (k : ℕ) :
    (1+e)^k - 1 ≤ (k : ℝ)*7^k*e := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : (1+e)^k ≤ 7^k := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h7 : (7 : ℝ)^k ≤ 7^(k+1) := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 7) k]
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right hp he, mul_le_mul_of_nonneg_right h7 (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) he), mul_le_mul_of_nonneg_right h7 he]

theorem euclidean_digit_factorization {r g : ℕ} (hr : 0 < r) (times : Fin r → ℕ) (cells : Fin r → Set ℕ)
    (hg : 0 < g) (hfirst : ∀ i, g-1 ≤ times i) (hgap : ∀ i j, i < j → times i + g ≤ times j) :
    |uniform01Measure.real (euclideanDigitTuple times cells) - ∏ i, euclideanDigitMass (cells i)| ≤
      (Real.log 2 + (1+Real.log 2)*(r-1 : ℕ)*7^(r-1)*6) * (527/540 : ℝ)^(g-1) *
        ∏ i, euclideanDigitMass (cells i) := by
  let k := g-1
  let T := euclideanDigitTuple times cells
  let E := euclideanDigitTuple (fun i ↦ times i-k) cells
  have heq : T = gaussOrbit k ⁻¹' E := by
    ext x; change (∀ i, gaussFirstDigitNat (gaussOrbit (times i) x) ∈ cells i) ↔ _
    change _ ↔ ∀ i, gaussFirstDigitNat (gaussOrbit (times i-k) (gaussOrbit k x)) ∈ cells i
    simp only [← gaussOrbit_add_apply_right, show ∀ i, k+(times i-k)=times i from fun i ↦ by have := hfirst i; dsimp [k]; omega]
  have hE := measurableSet_euclideanDigitTuple (fun i ↦ times i-k) cells
  have hU := euclidean_uniform_future_relative hE k
  rw [← heq] at hU
  have hT : gaussMeasure.real E = gaussMeasure.real T := by rw [heq, gaussMeasure_real_gaussOrbit_preimage _ hE]
  rw [hT] at hU
  let P := ∏ i, euclideanDigitMass (cells i)
  have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
  have hstat := stat_mix hr times cells hg hgap
  let e := gaussDigitExponentialRate g
  have he := gaussDigitExponentialRate_nonnegative g
  have hrho : rho^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hb : e ≤ 6 := by dsimp [e, gaussDigitExponentialRate]; linarith
  have hpe := mul_le_mul_of_nonneg_right (pow_error e he hb (r-1)) hP
  change |gaussMeasure.real T-P| ≤ ((1+e)^(r-1)-1)*P at hstat
  have hs := hstat.trans hpe
  let Q : ℝ := (r-1 : ℕ)*7^(r-1)*6
  have hs' : |gaussMeasure.real T-P| ≤ Q*rho^k*P := by simpa [Q,e,gaussDigitExponentialRate,k,mul_assoc,mul_left_comm,mul_comm] using hs
  have hG : gaussMeasure.real T ≤ P+Q*rho^k*P := by linarith [(abs_le.mp hs').2]
  have hu := hU.trans (mul_le_mul_of_nonneg_left hG (show 0 ≤ rho^k*Real.log 2 by positivity))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hsmall : rho^k*(Q*rho^k*P) ≤ Q*rho^k*P := by
    exact (mul_le_mul_of_nonneg_right hrho (by positivity)).trans_eq (one_mul _)
  have htotal := (abs_sub_le (uniform01Measure.real T) (gaussMeasure.real T) P).trans (add_le_add hu hs')
  change |uniform01Measure.real T-P| ≤ _
  apply htotal.trans
  change _ ≤ (Real.log 2 + (1+Real.log 2)*((r-1 : ℕ):ℝ)*7^(r-1)*6)*rho^k*P
  dsimp only [Q] at *
  nlinarith only [mul_le_mul_of_nonneg_left hsmall (Real.log_pos one_lt_two).le]

private theorem tuple_perm {r : ℕ} (times : Fin r → ℕ) (cells : Fin r → Set ℕ) (σ : Equiv.Perm (Fin r)) :
    euclideanDigitTuple (times ∘ σ) (cells ∘ σ) = euclideanDigitTuple times cells := by
  ext x
  exact (σ.surjective.forall (p := fun i ↦ gaussDigitAt (times i) x ∈ cells i)).symm

theorem euclidean_distinct_digit_product_bound {r : ℕ} (hr : 0 < r) (times : Fin r → ℕ)
    (hinj : Function.Injective times) (cells : Fin r → Set ℕ) :
    uniform01Measure.real (euclideanDigitTuple times cells) ≤
      (1+Real.log 2)*7^(r-1) * ∏ i, euclideanDigitMass (cells i) := by
  let σ := Tuple.sort times
  have hmono := (Tuple.monotone_sort times).strictMono_of_injective (hinj.comp σ.injective)
  have hs := stat_mix hr (times ∘ σ) (cells ∘ σ) (by decide : 0 < 1) (fun i j hij ↦ hmono hij)
  rw [tuple_perm] at hs
  have hprod : (∏ i, euclideanDigitMass ((cells ∘ σ) i)) = ∏ i, euclideanDigitMass (cells i) :=
    Equiv.prod_comp σ (fun i ↦ euclideanDigitMass (cells i))
  rw [hprod] at hs
  norm_num [gaussDigitExponentialRate] at hs
  have hu := euclidean_uniform_future_relative (measurableSet_euclideanDigitTuple times cells) 0
  rw [show gaussOrbit 0 = id from rfl, preimage_id_eq, id_eq, pow_zero, one_mul] at hu
  have hg := (abs_le.mp hs).2
  have hU := (abs_le.mp hu).2
  nlinarith [mul_le_mul_of_nonneg_left hg (Real.log_pos one_lt_two).le]

theorem euclidean_separated_digit_factorization {r g : ℕ} (hr : 0 < r) (times : Fin r → ℕ) (cells : Fin r → Set ℕ)
    (hg : 0 < g) (hfirst : ∀ i, g-1 ≤ times i)
    (hgap : ∀ i j, i ≠ j → g ≤ Nat.dist (times i) (times j)) :
    |uniform01Measure.real (euclideanDigitTuple times cells) - ∏ i, euclideanDigitMass (cells i)| ≤
      (Real.log 2 + (1+Real.log 2)*(r-1 : ℕ)*7^(r-1)*6) * (527/540 : ℝ)^(g-1) *
        ∏ i, euclideanDigitMass (cells i) := by
  let σ := Tuple.sort times
  have hmono := Tuple.monotone_sort times
  have hs := euclidean_digit_factorization hr (times ∘ σ) (cells ∘ σ) hg (fun i ↦ hfirst (σ i))
    (fun i j hij ↦ by
      have h := hgap (σ i) (σ j) (σ.injective.ne hij.ne)
      have hl := hmono hij.le
      change times (σ i) ≤ times (σ j) at hl
      change times (σ i) + g ≤ times (σ j)
      unfold Nat.dist at h
      omega)
  rw [tuple_perm, show (∏ i, euclideanDigitMass ((cells ∘ σ) i)) = ∏ i, euclideanDigitMass (cells i) from
    Equiv.prod_comp σ (fun i ↦ euclideanDigitMass (cells i))] at hs
  exact hs

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitFactorizationTail
section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Erdos1002
noncomputable section

def euclideanDigitWindowCell (L lo hi : ℝ) : Set ℕ := {a | L/(a : ℝ) ∈ Icc lo hi}

theorem euclideanDigitMass_window (L lo hi : ℝ) :
    euclideanDigitMass (euclideanDigitWindowCell L lo hi) = gaussMeasure.real (scaledGaussFirstDigitWindow L lo hi) := by
  apply measureReal_congr
  filter_upwards [gaussMeasure_unit_ae] with x hx
  exact ⟨fun h ↦ ⟨hx,h⟩, And.right⟩

theorem euclideanDigitMass_tail {s : Set ℕ} {b : ℝ} (hb : 1 ≤ b) (hs : ∀ a ∈ s, b ≤ (a:ℝ)) :
    euclideanDigitMass s ≤ 1/(b * Real.log 2) := by
  have hp : 0 < b := by linarith
  have hinc : gaussFirstDigitNat ⁻¹' s ≤ᵐ[gaussMeasure] Ioc (0:ℝ) (1/b) := by
    filter_upwards [gaussMeasure_unit_ae] with x hx
    intro h
    have ha := hs _ h
    have hq : (gaussFirstDigitNat x : ℝ) ≤ x⁻¹ := by
      have hh := Int.floor_le (x⁻¹)
      rw [← gaussFirstDigit, ← gaussFirstDigitNat_cast hx] at hh
      exact_mod_cast hh
    refine ⟨hx.1, (le_div_iff₀ hp).mpr ?_⟩
    have := (le_div_iff₀ hx.1).mp (show b ≤ 1/x by simpa [one_div] using ha.trans hq)
    linarith
  apply (ENNReal.toReal_mono (measure_ne_top gaussMeasure _) (measure_mono_ae hinc)).trans
  change gaussMeasure.real (Ioc (0:ℝ) (1/b)) ≤ _
  rw [gaussMeasure_real_Ioc (by norm_num) (by positivity) ((div_le_one hp).mpr hb)]
  simp only [add_zero, Real.log_one, sub_zero]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+1/b by positivity)
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
  linarith

theorem euclidean_distinct_digit_tail {r : ℕ} (hr : 0 < r) (times : Fin r → ℕ) (hinj : Function.Injective times)
    (cells : Fin r → Set ℕ) {b : ℝ} (hb : 1 ≤ b) (hs : ∀ i a, a ∈ cells i → b ≤ (a:ℝ)) :
    uniform01Measure.real (euclideanDigitTuple times cells) ≤
      (1+Real.log 2)*7^(r-1) / (b*Real.log 2)^r := by
  apply (euclidean_distinct_digit_product_bound hr times hinj cells).trans
  have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i ↦ euclideanDigitMass (cells i))
    (g := fun _ ↦ 1/(b*Real.log 2)) (fun _ _ ↦ measureReal_nonneg) (fun i _ ↦ euclideanDigitMass_tail hb (hs i))
  apply (mul_le_mul_of_nonneg_left h (show 0 ≤ (1+Real.log 2)*7^(r-1) by positivity)).trans_eq
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow, mul_one_div]

theorem tendsto_euclideanDigitMass_window {lo hi : ℝ} (hlo : 0 < lo) (hh : lo < hi) :
    Tendsto (fun L : ℝ ↦ L * euclideanDigitMass (euclideanDigitWindowCell L lo hi)) atTop
      (𝓝 ((hi-lo)/Real.log 2)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _
    ((tendsto_id (x := (atTop : Filter ℝ))).const_div_atTop (2*(hi^2+lo^2)/Real.log 2))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (lo*hi/(hi-lo))] with L hL hlarge
  have h := gaussMeasure_real_scaledGaussFirstDigitWindow_quantitative hL hlo hh ((div_le_iff₀ (sub_pos.mpr hh)).mp hlarge)
  rw [← euclideanDigitMass_window] at h
  rw [Real.norm_eq_abs]
  calc
    _ = L * |euclideanDigitMass (euclideanDigitWindowCell L lo hi) - (hi-lo)/(L*Real.log 2)| := by
      calc
        _ = |L * (euclideanDigitMass (euclideanDigitWindowCell L lo hi) - (hi-lo)/(L*Real.log 2))| := by
          congr 1
          field_simp
        _ = _ := by rw [abs_mul, abs_of_pos hL]
    _ ≤ _ := mul_le_mul_of_nonneg_left h hL.le
    _ = (2*(hi^2+lo^2)/Real.log 2)/L := by field_simp

theorem tendsto_euclideanDigitMass_window_Ico {lo hi : ℝ} (hlo : 0 < lo) (hh : lo < hi) :
    Tendsto (fun L : ℝ ↦ L * euclideanDigitMass {a : ℕ | L/(a:ℝ) ∈ Ico lo hi}) atTop
      (𝓝 ((hi-lo)/Real.log 2)) := by
  have hlog := Real.log_pos one_lt_two
  apply tendsto_order.mpr
  constructor
  · intro q hq
    have hq' := (lt_div_iff₀ hlog).mp hq
    obtain ⟨u,hu,huh⟩ := exists_between (max_lt hh (show q*Real.log 2 + lo < hi by linarith))
    have hlu := (le_max_left ..).trans_lt hu
    have hqu : q < (u-lo)/Real.log 2 :=
      (lt_div_iff₀ hlog).mpr (by linarith [(le_max_right ..).trans_lt hu])
    filter_upwards [eventually_ge_atTop (0:ℝ), (tendsto_order.mp (tendsto_euclideanDigitMass_window hlo hlu)).1 q hqu] with L hL h
    apply h.trans_le (mul_le_mul_of_nonneg_left _ hL)
    apply measureReal_mono (μ := gaussMeasure)
    intro x hx
    exact ⟨hx.1,hx.2.trans_lt huh⟩
  · intro q hq
    filter_upwards [eventually_ge_atTop (0:ℝ), (tendsto_order.mp (tendsto_euclideanDigitMass_window hlo hh)).2 q hq] with L hL h
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left _ hL) h
    apply measureReal_mono (μ := gaussMeasure)
    intro x hx
    exact ⟨hx.1,hx.2.le⟩

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitPoissonGridDeletion
section

open Filter MeasureTheory Set Finset
open scoped Topology
namespace Erdos1002
noncomputable section
open MultivariateFactorialMomentMethod

private abbrev EuclideanDigitPoissonGridDeletion_L (N : ℕ) := Real.log (N:ℝ)
private def EuclideanDigitPoissonGridDeletion_tail (N j : ℕ) (A : ℝ) := {x | EuclideanDigitPoissonGridDeletion_L N / A ≤ (gaussDigitAt j x:ℝ)}
private def EuclideanDigitPoissonGridDeletion_K := (1+Real.log 2)/(gaussRoofMean * Real.log 2)
private theorem Kpos : 0 < EuclideanDigitPoissonGridDeletion_K := by unfold EuclideanDigitPoissonGridDeletion_K; positivity [gaussRoofMean_pos]

private theorem EuclideanDigitPoissonGridDeletion_tail_sum {N : ℕ} {A : ℝ} (hA : 0<A) (hL : A ≤ EuclideanDigitPoissonGridDeletion_L N) :
    ∑ j ∈ euclideanBulkIndices N, uniform01Measure.real (EuclideanDigitPoissonGridDeletion_tail N j A) ≤ EuclideanDigitPoissonGridDeletion_K*A := by
  have hL0 := hA.trans_le hL
  have hcard : ((euclideanBulkIndices N).card : ℝ) ≤ EuclideanDigitPoissonGridDeletion_L N / gaussRoofMean := by
    have h : (euclideanBulkIndices N).card ≤ ⌊EuclideanDigitPoissonGridDeletion_L N / gaussRoofMean⌋₊ := by rw [euclideanBulkIndices, Nat.card_Ico]; dsimp [EuclideanDigitPoissonGridDeletion_L]; omega
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (div_nonneg hL0.le gaussRoofMean_pos.le))
  have ht j : uniform01Measure.real (EuclideanDigitPoissonGridDeletion_tail N j A) ≤ (1+Real.log 2)/((EuclideanDigitPoissonGridDeletion_L N/A)*Real.log 2) := by
    let t := fun _ : Fin 1 ↦ j
    let c := fun _ : Fin 1 ↦ {a : ℕ | EuclideanDigitPoissonGridDeletion_L N / A ≤ (a:ℝ)}
    have h := euclidean_distinct_digit_tail (r:=1) (by decide) t (Function.injective_of_subsingleton _) c ((one_le_div hA).mpr hL) (fun _ _ h ↦ h)
    simpa [euclideanDigitTuple,t,c,EuclideanDigitPoissonGridDeletion_tail] using h
  calc
    _ ≤ ∑ _j ∈ euclideanBulkIndices N, (1+Real.log 2)/((EuclideanDigitPoissonGridDeletion_L N/A)*Real.log 2) := Finset.sum_le_sum fun j _ ↦ ht j
    _ = ((euclideanBulkIndices N).card:ℝ)*((1+Real.log 2)/((EuclideanDigitPoissonGridDeletion_L N/A)*Real.log 2)) := by simp
    _ ≤ (EuclideanDigitPoissonGridDeletion_L N/gaussRoofMean)*((1+Real.log 2)/((EuclideanDigitPoissonGridDeletion_L N/A)*Real.log 2)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by unfold EuclideanDigitPoissonGridDeletion_K; field_simp [hL0.ne',hA.ne',gaussRoofMean_pos.ne',(Real.log_pos one_lt_two).ne']

private theorem active_sub {N j : ℕ} {ε A : ℝ} (he : 0<ε) (hA : 0<A) :
    digitShotRadius N j ⁻¹' Set.Ico ε A ⊆ EuclideanDigitPoissonGridDeletion_tail N j A := by
  intro x hx
  have hd : (gaussDigitAt j x:ℝ) ≠ 0 := by intro h; have := hx.1; simp [digitShotRadius,h] at this; linarith
  have hd' : 0 < (gaussDigitAt j x:ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hd)
  exact (div_le_iff₀ hA).mpr (by simpa [mul_comm] using (div_lt_iff₀ hd').mp hx.2 |>.le)

private theorem bulk_annular_tight {ε A : ℝ} (he : 0<ε) (hA : ε<A) :
    ∀ δ>0, ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, uniform01Measure.real {x | k<bulkAnnularDigitCount ε A N x}<δ := by
  have hAp := he.trans hA
  let C (N : ℕ) x := if A ≤ EuclideanDigitPoissonGridDeletion_L N then bulkAnnularDigitCount ε A N x else 0
  have hmeas (N j : ℕ) : MeasurableSet (digitShotRadius N j ⁻¹' Set.Ico ε A) := measurableSet_Ico.preimage (measurable_digitShotRadius N j)
  have hrep N : (fun x ↦ (bulkAnnularDigitCount ε A N x : ℝ)) = fun x ↦ ∑ j ∈ euclideanBulkIndices N,
      (digitShotRadius N j ⁻¹' Set.Ico ε A).indicator (fun _ ↦ (1:ℝ)) x := by
    funext x; simp [bulkAnnularDigitCount,finiteEventCount,Set.indicator,apply_ite]
  have hi N j := (integrable_const (μ:=uniform01Measure) (1:ℝ)).indicator (hmeas N j)
  have h := count_tight_of_uniform_firstMoment uniform01Measure C (fun N ↦ by
    by_cases h : A≤EuclideanDigitPoissonGridDeletion_L N
    · simp only [C,if_pos h,hrep]; exact integrable_finsetSum _ fun j _ ↦ hi N j
    · simp [C,h]) (EuclideanDigitPoissonGridDeletion_K*A) (mul_nonneg Kpos.le hAp.le) (fun N ↦ by
    by_cases h : A≤EuclideanDigitPoissonGridDeletion_L N
    · simp only [C,if_pos h,hrep]; rw [integral_finsetSum _ fun j _ ↦ hi N j]
      apply le_trans _ (EuclideanDigitPoissonGridDeletion_tail_sum hAp h)
      apply Finset.sum_le_sum; intro j _
      rw [integral_indicator (hmeas N j),setIntegral_const,smul_eq_mul,mul_one]
      exact measureReal_mono (active_sub he hAp) (measure_ne_top _ _)
    · simpa [C,h] using mul_nonneg Kpos.le hAp.le)
  intro δ hδ; obtain ⟨k,hk⟩ := h δ hδ
  refine ⟨k,?_⟩
  filter_upwards [hk,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop A] with N hk hn
  change A ≤ EuclideanDigitPoissonGridDeletion_L N at hn; simpa only [C,if_pos hn] using hk

theorem bulkDigitMeshShot_close {ε A : ℝ} (he : 0<ε) (hA : ε<A) : ∀ r>0, ∀ δ>0,
    ∀ᶠ m : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      uniform01Measure.real {x | r ≤ ‖bulkAnnularDigitShot ε A N x - bulkDigitMeshShot ε A (m+1) N x‖}<δ := by
  apply twoParameter_close_of_count_control uniform01Measure _ _ (bulkAnnularDigitCount ε A)
    (fun m ↦ (1/(2*ε)+(A-ε)/(8*ε^2))/((m+1:ℕ):ℝ)) (fun _ ↦ by positivity [sub_pos.mpr hA])
    _ (bulk_annular_tight he hA) (fun _ _ _ ↦ bulkDigitMeshShot_error he hA (Nat.succ_pos _) _ _)
  exact (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)).const_div_atTop _

theorem bulkAnnularDigitShot_inner_deletion {N : ℕ} {ε A : ℝ} (he : 0<ε) (hA : ε<A) (hL : ε≤EuclideanDigitPoissonGridDeletion_L N) :
    uniform01Measure.real {x | euclideanBulkLargePrincipalSum N A x ≠ bulkAnnularDigitShot ε A N x} ≤ EuclideanDigitPoissonGridDeletion_K*ε := by
  apply le_trans _ (EuclideanDigitPoissonGridDeletion_tail_sum he hL)
  apply le_trans _ (measureReal_biUnion_finset_le (euclideanBulkIndices N) (fun j ↦ EuclideanDigitPoissonGridDeletion_tail N j ε))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  by_contra hn
  apply hx
  rw [euclideanBulkLargePrincipalSum,Finset.sum_div,bulkAnnularDigitShot]
  apply Finset.sum_congr rfl
  intro j hj
  have hAp := he.trans hA
  have hLp := he.trans_le hL
  have ht : (gaussDigitAt j x:ℝ) < EuclideanDigitPoissonGridDeletion_L N / ε := lt_of_not_ge fun h ↦ hn (Set.mem_iUnion₂.mpr ⟨j,hj,h⟩)
  by_cases hd : gaussDigitAt j x=0
  · simp [hd,digitShotRadius,he.not_ge,euclideanPrincipalJump]
  have hd' : 0 < (gaussDigitAt j x:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hr : ε≤digitShotRadius N j x := (le_div_iff₀ hd').mpr (by linarith [(lt_div_iff₀ he).mp ht])
  have ha : ⌊EuclideanDigitPoissonGridDeletion_L N/A⌋₊ < gaussDigitAt j x ↔ digitShotRadius N j x<A := by
    rw [Nat.floor_lt (div_nonneg hLp.le hAp.le), div_lt_iff₀ hd',div_lt_iff₀ hAp]; rw [mul_comm]
  by_cases h : digitShotRadius N j x<A
  · rw [if_pos (ha.mpr h),if_pos (show digitShotRadius N j x ∈ Set.Ico ε A from ⟨hr,h⟩),euclideanPrincipalJump]
    dsimp [digitShotRadius,EuclideanDigitPoissonGridDeletion_L]; field_simp
  · rw [if_neg (ha.not.mpr h),if_neg (fun hmem : digitShotRadius N j x ∈ Set.Ico ε A ↦ h hmem.2),zero_div]

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitPoissonGridMassCounting
section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Erdos1002
noncomputable section

def euclideanGridSeparated {κ : Type*} (H : ℕ) (j : κ → ℕ) : Prop :=
  ∀ i k, i ≠ k → H ≤ Nat.dist (j i) (j k)

theorem card_euclideanGrid_not_separated {κ : Type*} [Fintype κ] (box : Finset (κ → ℕ)) (H D : ℕ)
    (hD : ∀ j ∈ box, ∀ i, j i < D) [DecidablePred (euclideanGridSeparated (κ := κ) H)] :
    (box.filter fun j ↦ ¬euclideanGridSeparated H j).card ≤
      Fintype.card κ * Fintype.card κ * H * D^(Fintype.card κ-1) := by
  classical
  let bad := box.filter fun j ↦ ¬euclideanGridSeparated H j
  have bad_pair (u : ↥bad) : ∃ i k, i ≠ k ∧ u.val i ≤ u.val k ∧ u.val k - u.val i < H := by
    have h := (Finset.mem_filter.mp u.property).2
    unfold euclideanGridSeparated at h
    push Not at h
    obtain ⟨i,k,hne,h⟩ := h
    rcases le_total (u.val i) (u.val k) with hl | hl
    · exact ⟨i,k,hne,hl,by simpa [Nat.dist_eq_sub_of_le hl] using h⟩
    · exact ⟨k,i,hne.symm,hl,by simpa [Nat.dist_eq_sub_of_le_right hl] using h⟩
  choose i k hne hord hgap using bad_pair
  let code (u : ↥bad) : Σ a : κ, Σ b : κ, Fin H × ({j : κ // j ≠ b} → Fin D) :=
    ⟨i u,k u,⟨u.val (k u)-u.val (i u),hgap u⟩,fun j ↦ ⟨u.val j.val,hD u.val (Finset.mem_filter.mp u.property).1 _⟩⟩
  have hInj : Function.Injective code := by
    intro u v he
    have hi : i u = i v := congrArg Sigma.fst he
    have hk : k u = k v := congrArg (fun a ↦ a.2.1) he
    have hd : u.val (k u)-u.val (i u) = v.val (k v)-v.val (i v) :=
      congrArg (fun a ↦ a.2.2.1.val) he
    let readCoord (a : Σ a : κ, Σ b : κ, Fin H × ({j : κ // j ≠ b} → Fin D)) (j : κ) :=
      if h : j ≠ a.2.1 then ((a.2.2.2 ⟨j,h⟩).val) else 0
    have ho (j : κ) (hj : j ≠ k u) : u.val j = v.val j := by
      have hj' : j ≠ k v := hk ▸ hj
      simpa only [readCoord,code,dite_eq_left hj,dite_eq_left hj'] using congrArg (fun a ↦ readCoord a j) he
    have hc := ho (i u) (hne u)
    have h₁ := hord u
    have h₂ := hord v
    apply Subtype.ext
    funext j
    by_cases hj : j = k u
    · subst j
      rw [← hi, ← hk] at hd h₂
      omega
    · exact ho j hj
  calc
    _ = Fintype.card ↥bad := (Fintype.card_coe _).symm
    _ ≤ _ := Fintype.card_le_of_injective code hInj
    _ = _ := by simp [Fintype.card_sigma,Fintype.card_subtype_compl]; ring

private abbrev EuclideanDigitPoissonGridMassCounting_L (N : ℕ) := Real.log (N:ℝ)
private theorem log_top : Tendsto EuclideanDigitPoissonGridMassCounting_L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem euclideanTrimDepth_div_log_zero : Tendsto (fun N ↦ (euclideanTrimDepth N : ℝ)/EuclideanDigitPoissonGridMassCounting_L N) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp log_top
  have h' := h.add (log_top.const_div_atTop 1)
  rw [zero_add] at h'
  apply squeeze_zero' _ _ h'
  · filter_upwards [log_top.eventually_gt_atTop 0] with N hN using div_nonneg (Nat.cast_nonneg _) hN.le
  · filter_upwards [log_top.eventually_gt_atTop 0] with N hN
    have he := (Nat.ceil_lt_add_one (Real.rpow_nonneg hN.le (3/4 : ℝ))).le
    apply (div_le_div_of_nonneg_right he hN.le).trans_eq
    change ((EuclideanDigitPoissonGridMassCounting_L N)^(3/4 : ℝ)+1)/EuclideanDigitPoissonGridMassCounting_L N = (EuclideanDigitPoissonGridMassCounting_L N)^(-(1/4) : ℝ)+1/EuclideanDigitPoissonGridMassCounting_L N
    rw [add_div, show -(1/4 : ℝ) = 3/4-1 by norm_num, Real.rpow_sub_one hN.ne']

theorem euclideanTrimDepth_tendsto_atTop : Tendsto euclideanTrimDepth atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp log_top)

private theorem parity_range (D : ℕ) (p : Fin 2) :
    D/2 ≤ ((Finset.range D).filter (fun n ↦ (Nat.mod n 2)=p.val)).card ∧
    ((Finset.range D).filter (fun n ↦ (Nat.mod n 2)=p.val)).card ≤ D/2+1 := by
  have he : ((Finset.range D).filter (fun n ↦ (Nat.mod n 2)=p.val)) =
      ((Finset.range D).filter (fun n ↦ n ≡ p.val [MOD 2])) := by
    ext n
    simp only [Finset.mem_filter, Nat.ModEq, Nat.mod_eq_of_lt p.isLt] <;> rfl
  rw [he, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (by decide : 0 < 2)]
  split_ifs <;> omega

private theorem parity_trim (D T : ℕ) (p : Fin 2) :
    let n := ((Finset.Ico T (D-T)).filter (fun j ↦ (Nat.mod j 2)=p.val)).card
    2*n ≤ D+2 ∧ D ≤ 2*n + 4*T + 2 := by
  let A := (Finset.range D).filter (fun j ↦ (Nat.mod j 2)=p.val)
  let B := (Finset.Ico T (D-T)).filter (fun j ↦ (Nat.mod j 2)=p.val)
  have hBA : B ⊆ A := by intro j hj; simp only [A,B,Finset.mem_filter,Finset.mem_range,Finset.mem_Ico] at hj ⊢; exact ⟨by omega,hj.2⟩
  have hdiff : A \ B ⊆ Finset.range T ∪ Finset.Ico (D-T) D := by
    intro j hj
    simp only [A,B,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,Finset.mem_union] at hj ⊢
    omega
  have hcard := (Finset.card_le_card hdiff).trans (Finset.card_union_le ..)
  rw [Finset.card_sdiff_of_subset hBA, Nat.card_Ico,Finset.card_range] at hcard
  have h := parity_range D p
  change D/2 ≤ A.card ∧ A.card ≤ D/2+1 at h
  have hm := Finset.card_le_card hBA
  change 2*B.card ≤ D+2 ∧ D ≤ 2*B.card+4*T+2
  omega

theorem tendsto_euclideanBulkParity_card_div_log (p : Fin 2) :
    Tendsto (fun N ↦ (((euclideanBulkIndices N).filter (fun j ↦ (Nat.mod j 2)=p.val)).card : ℝ)/EuclideanDigitPoissonGridMassCounting_L N)
      atTop (𝓝 (1/(2*gaussRoofMean))) := by
  have hM := gaussRoofMean_pos
  have hcost := (euclideanTrimDepth_div_log_zero.const_mul 2).add (log_top.const_div_atTop 2)
  simp only [mul_zero,add_zero] at hcost
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hcost
  filter_upwards [log_top.eventually_gt_atTop 0] with N hN
  let D := ⌊EuclideanDigitPoissonGridMassCounting_L N/gaussRoofMean⌋₊
  let T := euclideanTrimDepth N
  let n := ((euclideanBulkIndices N).filter (fun j ↦ (Nat.mod j 2)=p.val)).card
  have hd := Nat.floor_le (div_nonneg hN.le hM.le)
  have hd' := Nat.lt_floor_add_one (EuclideanDigitPoissonGridMassCounting_L N/gaussRoofMean)
  change (D:ℝ) ≤ _ at hd
  change _ < (D:ℝ)+1 at hd'
  have ht := parity_trim D T p
  change 2*n ≤ D+2 ∧ D ≤ 2*n+4*T+2 at ht
  have hU : 2*(n:ℝ) ≤ (D:ℝ)+2 := by exact_mod_cast ht.1
  have hD : (D:ℝ) ≤ 2*(n:ℝ)+4*(T:ℝ)+2 := by exact_mod_cast ht.2
  change ‖(n:ℝ)/EuclideanDigitPoissonGridMassCounting_L N-1/(2*gaussRoofMean)‖ ≤ 2*((T:ℝ)/EuclideanDigitPoissonGridMassCounting_L N)+2/EuclideanDigitPoissonGridMassCounting_L N
  rw [Real.norm_eq_abs,abs_le]
  have hiden : 1/(2*gaussRoofMean) = (EuclideanDigitPoissonGridMassCounting_L N/gaussRoofMean/2)/EuclideanDigitPoissonGridMassCounting_L N := by field_simp
  rw [hiden, ← sub_div, show 2*((T:ℝ)/EuclideanDigitPoissonGridMassCounting_L N)+2/EuclideanDigitPoissonGridMassCounting_L N = (2*T+2)/EuclideanDigitPoissonGridMassCounting_L N by ring, ← neg_div]
  have hT := Nat.cast_nonneg (α := ℝ) T
  constructor <;> apply (div_le_div_iff_of_pos_right hN).mpr <;> linarith

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitPoissonGridMassComparison
section

open Filter MeasureTheory Set Finset
open scoped BigOperators Topology

namespace Erdos1002
noncomputable section

theorem euclideanGrid_mass_comparison {κ : Type*} [Fintype κ] [Nonempty κ] (box : Finset (κ → ℕ))
    (cells : κ → Set ℕ) (g : ℕ) (hg : 0 < g) (hfirst : ∀ j ∈ box, ∀ i, g-1 ≤ j i)
    [DecidablePred (Function.Injective : (κ → ℕ) → Prop)] [DecidablePred (euclideanGridSeparated (κ := κ) g)] :
    let r := Fintype.card κ
    let P := ∏ i, euclideanDigitMass (cells i)
    let C := Real.log 2 + (1+Real.log 2)*(r-1 : ℕ)*7^(r-1)*6
    let B := (1+Real.log 2)*7^(r-1)+1
    |(∑ j ∈ box.filter Function.Injective, uniform01Measure.real (⋂ i, gaussDigitAt (j i) ⁻¹' cells i)) - box.card*P| ≤
      C*(527/540 : ℝ)^(g-1)*(box.card*P) + B*((box.filter fun j ↦ ¬euclideanGridSeparated g j).card*P) := by
  classical
  let r := Fintype.card κ
  let e := (Fintype.equivFin κ).symm
  let P := ∏ i, euclideanDigitMass (cells i)
  let C := Real.log 2 + (1+Real.log 2)*(r-1 : ℕ)*7^(r-1)*6
  let A := C*(527/540 : ℝ)^(g-1)
  let B := (1+Real.log 2)*7^(r-1)+1
  let Q (j : κ → ℕ) := uniform01Measure.real (⋂ i, gaussDigitAt (j i) ⁻¹' cells i)
  have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
  have hA : 0 ≤ A := by dsimp [A,C]; positivity
  have hB : 1 ≤ B := by dsimp [B]; linarith [show 0 ≤ (1+Real.log 2)*7^(r-1) by positivity]
  have hE (j : κ → ℕ) : euclideanDigitTuple (j ∘ e) (cells ∘ e) = ⋂ i, gaussDigitAt (j i) ⁻¹' cells i := by
    ext x
    rw [mem_iInter]
    exact (e.surjective.forall (p := fun i ↦ gaussDigitAt (j i) x ∈ cells i)).symm
  have hp : (∏ i, euclideanDigitMass ((cells ∘ e) i)) = P := Equiv.prod_comp e (fun i ↦ euclideanDigitMass (cells i))
  have hgood (j : κ → ℕ) (hj : j ∈ box) (hs : euclideanGridSeparated g j) : |Q j-P| ≤ A*P := by
    have h := euclidean_separated_digit_factorization Fintype.card_pos (j ∘ e) (cells ∘ e) hg
      (fun i ↦ hfirst j hj _) (fun i k hik ↦ hs _ _ (e.injective.ne hik))
    rwa [hE,hp] at h
  have hbad (j : κ → ℕ) (hi : Function.Injective j) : |Q j-P| ≤ B*P := by
    have h := euclidean_distinct_digit_product_bound Fintype.card_pos (j ∘ e) (hi.comp e.injective) (cells ∘ e)
    rw [hE,hp] at h
    change Q j ≤ (1+Real.log 2)*7^(r-1)*P at h
    rw [abs_le]; dsimp only [B]
    have hq : 0 ≤ Q j := measureReal_nonneg
    have h0 : 0 ≤ (1+Real.log 2)*7^(r-1)*P := by positivity
    constructor <;> nlinarith
  let F := fun j : κ → ℕ ↦ if Function.Injective j then Q j else 0
  let U := fun j : κ → ℕ ↦ if ¬euclideanGridSeparated g j then B*P else 0
  have hb (j : κ → ℕ) (hj : j ∈ box) : |F j-P| ≤ A*P+U j := by
    by_cases hsep : euclideanGridSeparated g j
    · have hi : Function.Injective j := by
        intro i k heq; by_contra! hne; have h := hsep i k hne; rw [heq,Nat.dist_self] at h; omega
      simpa [F,U,hi,hsep] using hgood j hj hsep
    · have ha := mul_nonneg hA hP
      by_cases hi : Function.Injective j
      · simp only [F,U,ite_eq_left hi,ite_eq_left hsep]; linarith [hbad j hi]
      · simp only [F,U,ite_eq_right hi,ite_eq_left hsep,zero_sub,abs_neg,abs_of_nonneg hP]
        nlinarith [mul_le_mul_of_nonneg_right hB hP]
  change |(∑ j ∈ box.filter Function.Injective, Q j) - box.card*P| ≤ _
  rw [Finset.sum_filter, ← nsmul_eq_mul, ← Finset.sum_const (s := box), ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum hb).trans_eq
  rw [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul]
  have hU : (∑ j ∈ box, U j) = (box.filter (fun j ↦ ¬euclideanGridSeparated g j)).card*(B*P) := by
    unfold U
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hU]
  dsimp only [A,C,B,r,P]
  simp only [Finset.sum_const,nsmul_eq_mul]
  ring

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitPoissonGridMass
section

open Filter MeasureTheory Set Finset
open scoped BigOperators Topology

namespace Erdos1002
noncomputable section

private abbrev EuclideanDigitPoissonGridMass_L (N : ℕ) := Real.log (N:ℝ)
private theorem hL : Tendsto EuclideanDigitPoissonGridMass_L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
private abbrev EuclideanDigitPoissonGridMass_w (c : EuclideanDigitGridCell) := (c.hi-c.lo)/Real.log 2
private theorem mass_scaled (c : EuclideanDigitGridCell) :
    Tendsto (fun N ↦ EuclideanDigitPoissonGridMass_L N * euclideanDigitMass (c.digits N)) atTop (𝓝 (EuclideanDigitPoissonGridMass_w c)) :=
  (tendsto_euclideanDigitMass_window_Ico c.positive c.ordered).comp hL

private abbrev box₁ (c : EuclideanDigitGridCell) (N : ℕ) :=
  (euclideanBulkIndices N).filter (fun j ↦ (Nat.mod j 2)=c.parity.val)
private theorem mass_one (c : EuclideanDigitGridCell) :
    Tendsto (fun N ↦ ((box₁ c N).card:ℝ) * euclideanDigitMass (c.digits N)) atTop (𝓝 (c.radialRate:ℝ)) := by
  have h := (tendsto_euclideanBulkParity_card_div_log c.parity).mul (mass_scaled c)
  have he : 1/(2*gaussRoofMean)*EuclideanDigitPoissonGridMass_w c = (c.radialRate:ℝ) := by
    rw [EuclideanDigitGridCell.radialRate,Real.coe_toNNReal _ (by positivity [sub_nonneg.mpr c.ordered.le,gaussRoofMean_pos])]
    dsimp [EuclideanDigitPoissonGridMass_w]; ring
  rw [← he]
  apply h.congr'
  filter_upwards [hL.eventually_gt_atTop 0] with N hN
  change ((box₁ c N).card:ℝ)/EuclideanDigitPoissonGridMass_L N * (EuclideanDigitPoissonGridMass_L N*_) = _
  field_simp

private theorem normalized_card_bound {r H D b : ℕ} (hr : 0 < r) {l P : ℝ} (hl : 0 < l) (hP : 0 ≤ P)
    (hc : b ≤ r*r*H*D^(r-1)) (hD : (D:ℝ) ≤ l/gaussRoofMean) :
    (b:ℝ)*P ≤ ((r:ℝ)*r*(1/gaussRoofMean)^(r-1)) * (H/l) * (l^r*P) := by
  have hb : (b:ℝ) ≤ (r:ℝ)*r*H*(D:ℝ)^(r-1) := by exact_mod_cast hc
  apply (mul_le_mul_of_nonneg_right hb hP).trans
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) D) hD (r-1)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (show 0 ≤ (r:ℝ)*r*H by positivity)) hP).trans_eq
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [Nat.succ_sub_one,pow_succ,div_pow,one_pow]
  field_simp

set_option maxHeartbeats 800000 in

theorem digitGrid_bulk_unmarked_mass {ι : Type*} [Fintype ι] (c : ι → EuclideanDigitGridCell) (k : ι → ℕ) :
    Tendsto (fun N ↦ ∑ j ∈ digitGridAdmissible (euclideanBulkIndices N) c k,
      uniform01Measure.real (digitGridUnmarked c N j)) atTop (𝓝 (∏ i, ((c i).radialRate:ℝ)^(k i))) := by
  classical
  let κ := DigitGridOccurrence k
  let r := Fintype.card κ
  let S (N : ℕ) := Fintype.piFinset (fun z : κ ↦ box₁ (c z.1) N)
  let P (N : ℕ) := ∏ z : κ, euclideanDigitMass ((c z.1).digits N)
  let mass (N : ℕ) := ∑ j ∈ digitGridAdmissible (euclideanBulkIndices N) c k,
    uniform01Measure.real (digitGridUnmarked c N j)
  let target := ∏ i, ((c i).radialRate:ℝ)^(k i)
  have hfull : Tendsto (fun N ↦ ((S N).card:ℝ)*P N) atTop (𝓝 target) := by
    have h := tendsto_finsetProd Finset.univ (fun (z : κ) _ ↦ mass_one (c z.1))
    have he : (∏ z : κ, ((c z.1).radialRate:ℝ)) = target := by simp [κ,target,Fintype.prod_sigma]
    rw [← he]
    apply h.congr (fun N ↦ ?_)
    simp [S,P,Finset.prod_mul_distrib]
  change Tendsto mass atTop (𝓝 target)
  cases isEmpty_or_nonempty κ with
  | inl hEmpty =>
    apply hfull.congr
    intro N
    have he : digitGridAdmissible (euclideanBulkIndices N) c k = S N := by
      ext j
      exact ⟨fun hj ↦ Fintype.mem_piFinset.mpr fun z ↦ isEmptyElim z,
        fun _ ↦ mem_digitGridTimes.mpr ⟨fun z ↦ isEmptyElim z, fun {z} ↦ isEmptyElim z⟩⟩
    have hE (j : κ → ℕ) : digitGridUnmarked c N j = univ := by
      ext x
      rw [digitGridUnmarked, mem_iInter]
      exact ⟨fun _ ↦ trivial,fun _ (z : κ) ↦ isEmptyElim z⟩
    simp [mass,he,hE,P]
  | inr hne =>
    let C := Real.log 2+(1+Real.log 2)*(r-1:ℕ)*7^(r-1)*6
    let B := (1+Real.log 2)*7^(r-1)+1
    let H := euclideanTrimDepth
    let Bad (N : ℕ) := (S N).filter fun j ↦ ¬euclideanGridSeparated (H N) j
    have hr : 0 < r := Fintype.card_pos
    have hp (N : ℕ) : 0 ≤ P N := Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
    have hscaled : Tendsto (fun N ↦ (EuclideanDigitPoissonGridMass_L N)^r*P N) atTop (𝓝 (∏ z : κ, EuclideanDigitPoissonGridMass_w (c z.1))) := by
      have h := tendsto_finsetProd Finset.univ (fun (z : κ) _ ↦ mass_scaled (c z.1))
      apply h.congr fun N ↦ ?_
      simp [P,r,Finset.prod_mul_distrib]
    have hbad : Tendsto (fun N ↦ ((Bad N).card:ℝ)*P N) atTop (𝓝 0) := by
      let K := (r:ℝ)*r*(1/gaussRoofMean)^(r-1)
      have h := (euclideanTrimDepth_div_log_zero.const_mul K).mul hscaled
      simp only [mul_zero,zero_mul] at h
      apply squeeze_zero' (Eventually.of_forall fun N ↦ mul_nonneg (Nat.cast_nonneg _) (hp N)) _ h
      filter_upwards [hL.eventually_gt_atTop 0] with N hN
      let D := ⌊EuclideanDigitPoissonGridMass_L N/gaussRoofMean⌋₊
      have hd : ∀ j ∈ S N, ∀ z, j z < D := by
        intro j hj z
        have hz := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hj z)).1
        have hu := (Finset.mem_Ico.mp hz).2
        change j z < D - H N at hu
        omega
      apply normalized_card_bound hr hN (hp N) (card_euclideanGrid_not_separated (S N) (H N) D hd)
      exact Nat.floor_le (div_nonneg hN.le gaussRoofMean_pos.le)
    have hpow : Tendsto (fun N ↦ (527/540 : ℝ)^(H N-1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        ((tendsto_sub_atTop_nat 1).comp euclideanTrimDepth_tendsto_atTop)
    have herr := ((hpow.const_mul C).mul hfull).add (hbad.const_mul B)
    simp only [mul_zero,zero_mul,add_zero] at herr
    have hdiff : Tendsto (fun N ↦ mass N - ((S N).card:ℝ)*P N) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ herr
      filter_upwards [euclideanTrimDepth_tendsto_atTop.eventually_ge_atTop 1] with N hN
      have hfirst : ∀ j ∈ S N, ∀ z, H N-1 ≤ j z := by
        intro j hj z
        have h := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hj z)).1).1
        exact (Nat.sub_le ..).trans h
      rw [Real.norm_eq_abs]
      have heq : digitGridAdmissible (euclideanBulkIndices N) c k = (S N).filter Function.Injective := by
        ext j
        rw [digitGridAdmissible, mem_digitGridTimes, mem_filter]
        have hm : j ∈ S N ↔ ∀ z : κ, j z ∈ euclideanBulkIndices N ∧ (Nat.mod (j z) 2)=(c z.1).parity.val := by
          simp only [S,Fintype.mem_piFinset,box₁,mem_filter]
        rw [hm]
      have hcomparison := euclideanGrid_mass_comparison (κ := κ) (S N) (fun z ↦ (c z.1).digits N) (H N) hN hfirst
      change |mass N - (S N).card*P N| ≤ C*(527/540 : ℝ)^(H N-1)*((S N).card*P N) + B*((Bad N).card*P N)
      dsimp only [mass]
      rw [heq]
      change |(∑ j ∈ (S N).filter Function.Injective, uniform01Measure.real (⋂ z : κ, gaussDigitAt (j z) ⁻¹' (c z.1).digits N)) - (S N).card*P N| ≤ _
      exact hcomparison
    simpa only [sub_add_cancel,zero_add] using hdiff.add hfull

end
end Erdos1002

end

-- Erdos1002.EuclideanMarkedFactorization
section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Erdos1002
noncomputable section

def euclideanMarkedCarrier {b : ℕ} (N : ℕ) (Q : PositiveDigitWord b → ℤ)
    (c : PositiveDigitWord b → ℂ) (x : ℝ) : ℂ :=
  let w := selectedGaussPrefixWord b x
  c w * oscillatoryPhase ((N : ℝ) * Q w) x

private theorem word_meas {b : ℕ} {E : Type*} [MeasurableSpace E]
    (f : PositiveDigitWord b → E) : Measurable (fun x ↦ f (selectedGaussPrefixWord b x)) :=
  (measurable_from_top (f := f)).comp (measurable_selectedGaussPrefixWord b)

private theorem carrier_meas {b : ℕ} (N : ℕ) (Q : PositiveDigitWord b → ℤ)
    (c : PositiveDigitWord b → ℂ) : Measurable (euclideanMarkedCarrier N Q c) := by
  have hQ := word_meas (fun w ↦ (Q w : ℝ))
  have hc := word_meas c
  unfold euclideanMarkedCarrier oscillatoryPhase
  apply hc.mul
  apply Complex.continuous_exp.measurable.comp
  exact ((Complex.continuous_ofReal.measurable.comp ((measurable_const.mul (measurable_const.mul hQ)).mul measurable_id)).mul measurable_const)

private theorem EuclideanMarkedFactorization_phase_unit (K x : ℝ) : ‖oscillatoryPhase K x‖ = 1 := by
  simp [oscillatoryPhase, Complex.norm_exp]

private theorem carrier_bound {b : ℕ} (N : ℕ) (Q : PositiveDigitWord b → ℤ)
    {c : PositiveDigitWord b → ℂ} (hc : ∀ w, ‖c w‖ ≤ 1) (x : ℝ) :
    ‖euclideanMarkedCarrier N Q c x‖ ≤ 1 := by
  simpa [euclideanMarkedCarrier, norm_mul, EuclideanMarkedFactorization_phase_unit] using hc (selectedGaussPrefixWord b x)

private theorem word_measure {b : ℕ} (w : PositiveDigitWord b) :
    uniform01Measure.restrict (positivePrefixCylinder b w) = volume.restrict (positivePrefixCylinder b w) := by
  rw [uniform01Measure, Measure.restrict_restrict (measurableSet_positivePrefixCylinder b w)]
  apply Measure.restrict_congr_set
  filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with x h0 h1
  refine ⟨And.left, fun hx ↦ ⟨hx, ?_⟩⟩
  have hu := closedGaussPrefixCylinder_subset_unit w.2.2 (gaussHalfOpenPrefixCylinder_subset_closed w.2.2 hx)
  exact ⟨lt_of_le_of_ne hu.1 h0.symm, lt_of_le_of_ne hu.2 h1⟩

private theorem word_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Integrable f uniform01Measure) (b : ℕ) :
    HasSum (fun w ↦ ∫ x in positivePrefixCylinder b w, f x ∂uniform01Measure) (∫ x, f x ∂uniform01Measure) := by
  have h := hasSum_integral_iUnion (μ := uniform01Measure) (f := f)
    (measurableSet_positivePrefixCylinder b) (pairwise_disjoint_positivePrefixCylinder b) hf.integrableOn
  convert h using 1
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  have he := measure_eq_zero_iff_ae_notMem.mp (volume_unit_diff_positivePrefixDomain b)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo, ae_restrict_of_ae he] with x hu hx
  exact fun hn ↦ (hx ⟨⟨hu.1, hu.2.le⟩, hn⟩).elim

theorem euclideanMarkedCarrier_cancellation {b : ℕ} (N : ℕ) (Q : PositiveDigitWord b → ℤ)
    (c : PositiveDigitWord b → ℂ) (hc : ∀ w, ‖c w‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ‖∫ x, euclideanMarkedCarrier N Q c x ∂uniform01Measure‖ ≤ (2 / Real.pi) * δ +
      uniform01Measure.real {x | δ * N * |(Q (selectedGaussPrefixWord b x) : ℝ)| < (gaussPrefixDenominator b x : ℝ)^2} := by
  let Bad := {w : PositiveDigitWord b | δ * N * |(Q w : ℝ)| < (cfTerminalDenominator w.1 : ℝ)^2}
  let B := (selectedGaussPrefixWord b) ⁻¹' Bad
  have hB : MeasurableSet B := (measurable_selectedGaussPrefixWord b) MeasurableSpace.measurableSet_top
  let a := (2 / Real.pi) * δ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let F := euclideanMarkedCarrier N Q c
  let W := fun x : ℝ ↦ a + B.indicator (fun _ ↦ (1 : ℝ)) x
  have hiB := (integrable_const (μ := uniform01Measure) (1 : ℝ)).indicator hB
  have hiW : Integrable W uniform01Measure := (integrable_const a).add hiB
  have hiF : Integrable F uniform01Measure := Integrable.of_bound (carrier_meas N Q c).aestronglyMeasurable 1
    (Eventually.of_forall (carrier_bound N Q hc))
  have cell (w : PositiveDigitWord b) : ‖∫ x in positivePrefixCylinder b w, F x ∂uniform01Measure‖ ≤
      ∫ x in positivePrefixCylinder b w, W x ∂uniform01Measure := by
    let J := positivePrefixCylinder b w
    have hJ := measurableSet_positivePrefixCylinder b w
    by_cases bad : w ∈ Bad
    · apply (norm_setIntegral_le_of_norm_le_const (μ := uniform01Measure) (s := J) (measure_lt_top _ _)
        (fun x _ ↦ carrier_bound N Q hc x)).trans
      rw [one_mul, ← show (∫ _ : ℝ in J, (1 : ℝ) ∂uniform01Measure) = uniform01Measure.real J by simp]
      apply integral_mono_ae (integrable_const _) hiW.integrableOn
      filter_upwards [ae_restrict_mem (μ := uniform01Measure) hJ] with x hx
      have hxB : x ∈ B := by change selectedGaussPrefixWord b x ∈ Bad; rwa [selectedGaussPrefixWord_eq_of_mem w hx]
      simp [W, hxB, ha]
    · have hs : (cfTerminalDenominator w.1 : ℝ)^2 ≤ δ * N * |(Q w : ℝ)| := le_of_not_gt bad
      have heq : (∫ x in J, F x ∂uniform01Measure) = c w * ∫ x in J, oscillatoryPhase ((N : ℝ) * Q w) x := by
        rw [word_measure w, ← integral_const_mul]
        apply setIntegral_congr_fun hJ
        intro x hx
        simp [F, euclideanMarkedCarrier, selectedGaussPrefixWord_eq_of_mem w hx]
      have hm : uniform01Measure.real J = volume.real J := by
        simpa only [measureReal_def, Measure.restrict_apply_univ] using congrArg (fun μ : Measure ℝ ↦ μ.real univ) (word_measure w)
      rw [heq, norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hc w)).trans
      apply (euclidean_cylinder_oscillation w.2.2 N (Q w) hδ hs).trans
      change a * volume.real J ≤ _
      rw [← hm, mul_comm a, ← smul_eq_mul, ← setIntegral_const]
      apply integral_mono_ae (integrable_const _) hiW.integrableOn
      exact Eventually.of_forall fun x ↦ le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  apply ((word_sum hiF b).norm_le_of_bounded (word_sum hiW b) cell).trans_eq
  rw [show W = _ from rfl, integral_add (integrable_const a) hiB, integral_const, integral_indicator_const 1 hB]
  simp [a, B, Bad, gaussPrefixDenominator]

private theorem uniform_integral (f : ℝ → ℂ) :
    (∫ x, f x ∂uniform01Measure) = ∫ x, (gaussLebesguePrefixWeight x : ℂ) * f x ∂gaussMeasure := by
  have hμ : uniform01Measure = gaussMeasure.withDensity lebesgueOverGaussDensity :=
    (restrict_Ioo_eq_restrict_Ioc (μ := volume)).trans gaussMeasure_withDensity_lebesgueOverGaussDensity.symm
  rw [hμ, integral_withDensity_eq_integral_toReal_smul measurable_lebesgueOverGaussDensity
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [gaussMeasure_unit_ae] with x hx
  have h := (Real.log_pos one_lt_two).le.trans (lebesgueOverGaussDensityReal_bounds ⟨hx.1.le, hx.2⟩).1
  simp [lebesgueOverGaussDensity, gaussLebesguePrefixWeight, ENNReal.toReal_ofReal h, Complex.real_smul]

private theorem word_domain (d : ℕ) : ∀ᵐ x ∂gaussMeasure,
    x ∈ Ico (0 : ℝ) 1 ∧ x ∈ positivePrefixCylinder d (selectedGaussPrefixWord d x) := by
  filter_upwards [gaussMeasure_unit_ae, measure_eq_zero_iff_ae_notMem.mp (gaussMeasure_singleton 1),
    measure_eq_zero_iff_ae_notMem.mp (gaussMeasure_unit_diff_positivePrefixDomain d)] with x hu h1 hd
  exact ⟨⟨hu.1.le, lt_of_le_of_ne hu.2 h1⟩, selectedGaussPrefixWord_mem (not_not.mp (fun h ↦ hd ⟨hu,h⟩))⟩

private theorem weight_bound {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖(gaussLebesguePrefixWeight x : ℂ)‖ ≤ 2 * Real.log 2 := by
  have h := gaussLebesguePrefixWeight_bounds hx
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((Real.log_pos one_lt_two).le.trans h.1)] using h.2

private theorem covariance_unfreeze {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {A F g : ℝ → ℂ} {W : ℝ → ℝ} {C : ℝ}
    (hA : Integrable A μ) (hF : Integrable F μ) (hAg : Integrable (fun x ↦ A x * g x) μ)
    (hFg : Integrable (fun x ↦ F x * g x) μ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hW : Integrable W μ) (hE : ∀ᵐ x ∂μ, ‖A x - F x‖ ≤ W x)
    (hmix : ‖(∫ x, F x * g x ∂μ) - (∫ x, F x ∂μ) * ∫ x, g x ∂μ‖ ≤ C) :
    ‖∫ x, A x * g x ∂μ‖ ≤ 2 * (∫ x, W x ∂μ) + C + ‖∫ x, A x ∂μ‖ := by
  have herr : ‖(∫ x, A x ∂μ) - ∫ x, F x ∂μ‖ ≤ ∫ x, W x ∂μ := by
    rw [← integral_sub hA hF]
    exact norm_integral_le_of_norm_le hW hE
  have herr' : ‖(∫ x, A x * g x ∂μ) - ∫ x, F x * g x ∂μ‖ ≤ ∫ x, W x ∂μ := by
    rw [← integral_sub hAg hFg]
    apply norm_integral_le_of_norm_le hW
    filter_upwards [hE] with x hx
    rw [← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg x)).trans hx
  have hG : ‖∫ x, g x ∂μ‖ ≤ 1 := by simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hg)
  have hprod : ‖(∫ x, F x ∂μ) * ∫ x, g x ∂μ‖ ≤ ‖∫ x, F x ∂μ‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hG
  have htriangle (z w : ℂ) : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z-w) w
  have h₁ := htriangle (∫ x, A x * g x ∂μ) (∫ x, F x * g x ∂μ)
  have h₂ := htriangle (∫ x, F x * g x ∂μ) ((∫ x, F x ∂μ) * ∫ x, g x ∂μ)
  have h₃ := htriangle (∫ x, F x ∂μ) (∫ x, A x ∂μ)
  rw [norm_sub_rev] at h₃
  linarith

theorem euclideanMarkedCarrier_future_bound {b d : ℕ} (hbd : b ≤ d) (N gap : ℕ)
    (Q : PositiveDigitWord b → ℤ) (c : PositiveDigitWord b → ℂ) (hc : ∀ w, ‖c w‖ ≤ 1)
    (g : ℝ → ℂ) (hgM : Measurable[gaussFutureMeasurableSpace (d+gap)] g) (hg : ∀ x, ‖g x‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) {E : Set ℝ} (hEM : MeasurableSet E)
    (hdeep : ∀ᵐ x ∂gaussMeasure, x ∉ E → δ⁻¹ * N * |(Q (selectedGaussPrefixWord b x) : ℝ)| ≤
      (gaussPrefixDenominator d x : ℝ)^2) :
    ‖∫ x, euclideanMarkedCarrier N Q c x * g x ∂uniform01Measure‖ ≤
      2 * (Real.log 2 * (1/4 : ℝ)^(d/2) + (2 * Real.log 2) * (2 * Real.pi * δ) +
        (4 * Real.log 2) * gaussMeasure.real E) +
      4 * (48 * (527/540 : ℝ)^gap) * (2 * Real.log 2) + (2 / Real.pi) * δ +
      uniform01Measure.real {x | δ * N * |(Q (selectedGaussPrefixWord b x) : ℝ)| < (gaussPrefixDenominator b x : ℝ)^2} := by
  let D := 2 * Real.log 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let T := euclideanMarkedCarrier N Q c
  let A := fun x ↦ (gaussLebesguePrefixWeight x : ℂ) * T x
  let frozen (w : PositiveDigitWord d) :=
    let y := gaussPrefixRepresentative w.1
    let v := positiveDigitWordTake b hbd w
    (gaussLebesguePrefixWeight y : ℂ) * (c v * oscillatoryPhase ((N : ℝ) * Q v) y)
  let F := fun x ↦ frozen (selectedGaussPrefixWord d x)
  have hFn (x) : ‖F x‖ ≤ D := by
    let w := selectedGaussPrefixWord d x
    have hy := closedGaussPrefixCylinder_subset_unit w.2.2 (gaussHalfOpenPrefixCylinder_subset_closed w.2.2 (gaussPrefixRepresentative_mem w.2.2))
    dsimp only [F, frozen]; rw [norm_mul, norm_mul, EuclideanMarkedFactorization_phase_unit, mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hc _)).trans (weight_bound hy)
  have hAn : ∀ᵐ x ∂gaussMeasure, ‖A x‖ ≤ D := by
    filter_upwards [gaussMeasure_unit_ae] with x hx
    change ‖_ * T x‖ ≤ _; rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (carrier_bound N Q hc x)).trans (weight_bound ⟨hx.1.le,hx.2⟩)
  have hFM : Measurable[gaussPrefixMeasurableSpace d] F := (measurable_from_top (f := frozen)).comp (comap_measurable _)
  have hgm : Measurable g := hgM.mono (gaussFutureMeasurableSpace_le _) le_rfl
  have hAm := (Complex.continuous_ofReal.measurable.comp measurable_gaussLebesguePrefixWeight).mul (carrier_meas N Q c)
  have hAi : Integrable A gaussMeasure := Integrable.of_bound hAm.aestronglyMeasurable D hAn
  have hFi : Integrable F gaussMeasure := Integrable.of_bound (word_meas frozen).aestronglyMeasurable D (Eventually.of_forall hFn)
  have hgi : Integrable g gaussMeasure := Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall hg)
  have hAgi : Integrable (fun x ↦ A x * g x) gaussMeasure := Integrable.of_bound (hAm.mul hgm).aestronglyMeasurable D
    (hAn.mono fun x hx ↦ by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hg x)).trans hx)
  obtain ⟨hFgi, hmix⟩ := gaussPrefixFuture_covariance_complex d gap hFM hgM hFi hgi
  have avg {f : ℝ → ℂ} {r : ℝ} (h : ∀ x, ‖f x‖ ≤ r) : (∫ x, ‖f x‖ ∂gaussMeasure) ≤ r := by
    simpa using integral_mono_of_nonneg (μ := gaussMeasure) (Eventually.of_forall fun x ↦ norm_nonneg (f x))
      (integrable_const r) (Eventually.of_forall h)
  have hmix' := hmix.trans (mul_le_mul (mul_le_mul_of_nonneg_left (avg hFn) (by positivity))
    (avg hg) (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity))
  let a := Real.log 2 * (1/4 : ℝ)^(d/2) + D * (2*Real.pi*δ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let W := fun x : ℝ ↦ a + E.indicator (fun _ ↦ 2*D) x
  have hi := (integrable_const (μ := gaussMeasure) (2*D)).indicator hEM
  have hiW : Integrable W gaussMeasure := (integrable_const a).add hi
  have err : ∀ᵐ x ∂gaussMeasure, ‖A x - F x‖ ≤ W x := by
    filter_upwards [word_domain d, hAn, hdeep] with x ⟨hu,hx⟩ hAx hs
    by_cases he : x ∈ E
    · simpa [W, he] using (norm_sub_le (A x) (F x)).trans (by linarith [hFn x] : ‖A x‖ + ‖F x‖ ≤ a + 2*D)
    let w := selectedGaussPrefixWord d x
    let v := positiveDigitWordTake b hbd w
    let y := gaussPrefixRepresentative w.1
    let K : ℝ := N * Q v
    have hv : selectedGaussPrefixWord b x = v := selectedGaussPrefixWord_eq_positiveDigitWordTake hbd w hu hx
    have hscale := hs he
    rw [hv] at hscale
    have hphase := euclidean_cylinder_phase_freeze w.2.2 N (Q v) hδ hscale hx (gaussPrefixRepresentative_mem w.2.2)
    have hphase' : ‖oscillatoryPhase K x - oscillatoryPhase K y‖ ≤ 2*Real.pi*δ := by
      apply (norm_oscillatoryPhase_sub_le K x y).trans
      rw [mul_assoc, ← abs_mul]; exact mul_le_mul_of_nonneg_left hphase (by positivity)
    have hy := closedGaussPrefixCylinder_subset_unit w.2.2 (gaussHalfOpenPrefixCylinder_subset_closed w.2.2 (gaussPrefixRepresentative_mem w.2.2))
    let p := fun z ↦ c v * oscillatoryPhase K z
    have hp : ‖p x‖ ≤ 1 := by simpa [p, norm_mul, EuclideanMarkedFactorization_phase_unit] using hc v
    have hpd : ‖p x-p y‖ ≤ 2*Real.pi*δ := by
      change ‖c v * _ - c v * _‖ ≤ _; rw [← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc v)).trans hphase'
    let u := fun z ↦ (gaussLebesguePrefixWeight z : ℂ)
    have hweight : ‖u x - u y‖ ≤ Real.log 2 * (1/4 : ℝ)^(d/2) := by
      simpa [u, ← Complex.ofReal_sub] using prefixWeight_error_at_representative d w hx
    have hex : A x - F x = (u x-u y)*p x + u y*(p x-p y) := by
      change (gaussLebesguePrefixWeight x : ℂ) * (c _ * oscillatoryPhase _ x) - _ = _
      rw [hv]; dsimp [F, frozen, u, p, v, w, K, y]; ring
    rw [hex, show W x = a by simp [W, he]]
    apply (norm_add_le _ _).trans
    rw [norm_mul (u x-u y), norm_mul (u y)]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hp).trans hweight)
      (mul_le_mul (weight_bound hy) hpd (norm_nonneg _) hD)
  have hbound := covariance_unfreeze hAi hFi hAgi hFgi hg hiW err (by simpa using hmix')
  have hrest : (∫ x, A x ∂gaussMeasure) = ∫ x, T x ∂uniform01Measure := (uniform_integral T).symm
  have hstart : (∫ x, T x * g x ∂uniform01Measure) = ∫ x, A x * g x ∂gaussMeasure := by
    rw [uniform_integral]; simp only [A, mul_assoc]
  have hcost : (∫ x, W x ∂gaussMeasure) = a + (2*D)*gaussMeasure.real E := by
    rw [show W = _ from rfl, integral_add (integrable_const a) hi, integral_indicator_const _ hEM]
    simp [mul_comm]
  rw [hrest, hcost] at hbound
  change ‖∫ x, T x * g x ∂uniform01Measure‖ ≤ _
  rw [hstart]
  dsimp only [a, D] at hbound
  linarith [euclideanMarkedCarrier_cancellation N Q c hc hδ]

end
end Erdos1002

end

-- Erdos1002.EuclideanMarkedFactorizationTuple
section

open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Erdos1002
noncomputable section

def euclideanMarkedFrequency {r b : ℕ} (t : Fin r → ℕ) (v : Fin r → ℤ) (w : PositiveDigitWord b) : ℤ :=
  ∑ i, v i * (-1)^(t i) * cfTerminalDenominator (w.1.take (t i))

def euclideanMarkedTupleIntegral {r : ℕ} (N : ℕ) (t : Fin r → ℕ) (v : Fin r → ℤ)
    (S : Fin r → Set ℕ) : ℂ := ∫ x in euclideanDigitTuple t S,
      oscillatoryPhase N (∑ i, v i * gaussOrbitProduct (t i+1) x) ∂uniform01Measure

private theorem phase_int_sub (K x : ℝ) (z : ℤ) : oscillatoryPhase 1 (K*x - z) = oscillatoryPhase K x := by
  unfold oscillatoryPhase
  have h : (((2*Real.pi*1*(K*x-z) : ℝ) : ℂ)*Complex.I) =
      ((2*Real.pi*K*x : ℝ) : ℂ)*Complex.I + (-z : ℤ)*(2*(Real.pi : ℂ)*Complex.I) := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem phase_on_word {r b : ℕ} (N : ℕ) (t : Fin r → ℕ) (v : Fin r → ℤ)
    (hactive : ∀ i, v i ≠ 0 → t i ≤ b) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hi : Irrational x) :
    oscillatoryPhase N (∑ i, v i * gaussOrbitProduct (t i+1) x) =
      oscillatoryPhase ((N : ℝ)*euclideanMarkedFrequency t v (selectedGaussPrefixWord b x)) x := by
  let w := selectedGaussPrefixWord b x
  have hcell : x ∈ positivePrefixCylinder b w := selectedGaussPrefixWord_mem
    (mem_positivePrefixDomain_of_nonterminating hx fun j ↦ (gaussOrbit_irrational hi j).ne_zero)
  let p (i : Fin r) := cfTerminalNumerator (w.1.take (t i))
  let z : ℤ := N * ∑ i, v i * (-1)^(t i) * p i
  let K : ℝ := N * euclideanMarkedFrequency t v w
  have horiz (i : Fin r) : (v i : ℝ) * gaussOrbitProduct (t i+1) x =
      (v i : ℝ) * (-1)^(t i) * (cfTerminalDenominator (w.1.take (t i)) : ℝ)*x - v i*(-1)^(t i)*(p i : ℝ) := by
    by_cases h : v i = 0
    · simp [h]
    let u := positiveDigitWordTake (t i) (hactive i h) w
    have hu := mem_positivePrefixCylinder_positiveDigitWordTake (hactive i h) w ⟨hx.1.le,hx.2⟩ hcell
    have hw := euclideanDigitWord_eq_of_mem u.2.2 hu
    rw [u.2.1] at hw
    rw [gaussOrbitProduct_eq_signed_continuants hx.1 hi, hw]; dsimp [p,u,positiveDigitWordTake]; ring
  have heq : (N : ℝ)*(∑ i, (v i : ℝ)*gaussOrbitProduct (t i+1) x) = K*x-z := by
    simp_rw [horiz]
    dsimp [K,euclideanMarkedFrequency,z]; push_cast; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  convert phase_int_sub K x z using 1
  unfold oscillatoryPhase
  congr 1
  push_cast
  have e := congrArg ((↑) : ℝ → ℂ) heq
  push_cast at e
  linear_combination (2*(Real.pi : ℂ)*Complex.I)*e

theorem euclideanMarkedFrequency_bounds {r b g : ℕ} (t : Fin r → ℕ) (v : Fin r → ℤ) (s : Fin r)
    (hs : t s ≤ b) (hv : v s ≠ 0) (hgap : ∀ i, i ≠ s → v i ≠ 0 → t i + g ≤ t s)
    (hbudget : 2 * (∑ i ∈ Finset.univ.erase s, |(v i : ℝ)|) ≤ (2 : ℝ)^(g/2)) (w : PositiveDigitWord b) :
    let q : ℝ := cfTerminalDenominator (w.1.take (t s))
    q/2 ≤ |(euclideanMarkedFrequency t v w : ℝ)| ∧
      |(euclideanMarkedFrequency t v w : ℝ)| ≤ (∑ i, |(v i : ℝ)|)*q := by
  intro q
  let u := positiveDigitWordTake (t s) hs w
  let qj := fun i : Fin r ↦ (cfTerminalDenominator (w.1.take (t i)) : ℝ)
  let term := fun i ↦ (v i : ℝ)*(-1)^(t i)*qj i
  have qpos : 0 ≤ q := Nat.cast_nonneg _
  have heq : (euclideanMarkedFrequency t v w : ℝ) = ∑ i, term i := by simp [term,qj,euclideanMarkedFrequency]
  have hab (i : Fin r) : |term i| = |(v i : ℝ)| * qj i := by simp [term, qj, abs_mul,abs_pow]
  have hscale (i : Fin r) (his : i ≠ s) (hn : v i ≠ 0) : (2:ℝ)^(g/2)*qj i ≤ q := by
    have hg := hgap i his hn
    have hij : t i ≤ t s := by omega
    have hg' := pow_two_depthGap_mul_cfTerminalDenominator_take_le (t i) hij u
    have hp : (2:ℕ)^(g/2) ≤ 2^((t s-t i)/2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hh := (Nat.mul_le_mul_right _ hp).trans hg'
    simp only [u, positiveDigitWordTake_val, List.take_take, min_eq_left hij] at hh
    dsimp only [qj,q]
    exact_mod_cast hh
  have rest := two_mul_sum_weight_mul_le_of_common_scale (Finset.univ.erase s) (fun i ↦ |(v i : ℝ)|) qj
    (by positivity : 0 < (2:ℝ)^(g/2)) qpos (fun _ _ ↦ abs_nonneg _) (fun i hi ↦ by
      by_cases e : v i = 0
      · exact Or.inl (by simp [e])
      · exact Or.inr (hscale i (Finset.mem_erase.mp hi).1 e)) hbudget
  have hmain : q ≤ |term s| := by
    rw [hab]; exact le_mul_of_one_le_left qpos (by exact_mod_cast Int.one_le_abs hv)
  rw [heq]
  constructor
  · have tr := abs_sub (∑ i, term i) (∑ i ∈ Finset.univ.erase s, term i)
    have decomp := Finset.add_sum_erase Finset.univ term (Finset.mem_univ s)
    rw [← decomp, add_sub_cancel_right] at tr
    rw [decomp] at tr
    have ht := Finset.abs_sum_le_sum_abs term (Finset.univ.erase s)
    simp_rw [hab] at ht
    linarith
  · apply (Finset.abs_sum_le_sum_abs ..).trans
    rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro i _
    rw [hab]; by_cases e : v i = 0
    · simp [e]
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      by_cases his : i = s
      · subst i; rfl
      · apply le_trans _ (hscale i his e)
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))

theorem euclideanMarkedTupleIntegral_split {r b k : ℕ} (N : ℕ) (t : Fin r → ℕ) (v : Fin r → ℤ)
    (S : Fin r → Set ℕ) (hactive : ∀ i, v i ≠ 0 → t i ≤ b)
    (hstrip : ∀ i, b ≤ t i → k ≤ t i) :
    ∃ (c : PositiveDigitWord b → ℂ) (g : ℝ → ℂ), (∀ w, ‖c w‖ ≤ 1) ∧
      Measurable[gaussFutureMeasurableSpace k] g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
      euclideanMarkedTupleIntegral N t v S = ∫ x, euclideanMarkedCarrier N (euclideanMarkedFrequency t v) c x * g x ∂uniform01Measure := by
  classical
  let c (w : PositiveDigitWord b) : ℂ := if ∀ i (h : t i < b), w.1[t i]'(by simpa [w.2.1] using h) ∈ S i then 1 else 0
  let E : Set ℝ := ⋂ (i : Fin r) (_ : b ≤ t i), gaussDigitAt (t i-k) ⁻¹' S i
  have hm : MeasurableSet E := MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    (measurable_gaussDigitAt _) (Set.to_countable _).measurableSet
  let g := fun x ↦ E.indicator (fun _ ↦ (1 : ℂ)) (gaussOrbit k x)
  refine ⟨c, g, fun w ↦ ?_, (measurable_const.indicator hm).comp (comap_measurable _),
    fun x ↦ (norm_indicator_le_norm_self ..).trans_eq norm_one, ?_⟩
  · dsimp only [c]; split <;> simp
  rw [euclideanMarkedTupleIntegral, ← integral_indicator (measurableSet_euclideanDigitTuple t S)]
  apply integral_congr_ae
  have hi : ∀ᵐ x ∂uniform01Measure, Irrational x := by
    change ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), x ∉ range ((↑) : ℚ → ℝ)
    exact (countable_range ((↑) : ℚ → ℝ)).ae_notMem _
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo, hi] with x hx hirr
  let w := selectedGaussPrefixWord b x
  have hw : ∀ i (h : t i < b), gaussDigitAt (t i) x = w.1[t i]'(by simpa [w.2.1] using h) :=
    fun i h ↦ gaussDigitAt_eq_positiveDigitWordDigit_selected h hx fun j ↦ (gaussOrbit_irrational hirr j).ne_zero
  have hf : gaussOrbit k x ∈ E ↔ ∀ i, b ≤ t i → gaussDigitAt (t i) x ∈ S i := by
    simp only [E, mem_iInter, mem_preimage]
    apply forall_congr'; intro i; apply forall_congr'; intro h
    rw [gaussDigitAt, ←gaussOrbit_add_apply_right, Nat.add_sub_of_le (hstrip i h)]; rfl
  have he : x ∈ euclideanDigitTuple t S ↔
      (∀ i (h : t i < b), w.1[t i]'(by simpa [w.2.1] using h) ∈ S i) ∧ gaussOrbit k x ∈ E := by
    rw [hf]; constructor
    · intro H; exact ⟨fun i h ↦ hw i h ▸ H i, fun i _ ↦ H i⟩
    · rintro ⟨a,z⟩ i; by_cases h : t i < b
      · rw [hw i h]; exact a i h
      · exact z i (le_of_not_gt h)
  have hphase := phase_on_word N t v hactive hx hirr
  simp only [Set.indicator, euclideanMarkedCarrier, g, c, he, hphase, w]
  split_ifs <;> simp_all

end
end Erdos1002

end

-- Erdos1002.EuclideanMarkedFactorizationScale
section

open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace Erdos1002
noncomputable section

private abbrev EuclideanMarkedFactorizationScale_L (N : ℕ) := Real.log (N : ℝ)
private abbrev R (N : ℕ) := (EuclideanMarkedFactorizationScale_L N)^(3/4 : ℝ)
private abbrev EuclideanMarkedFactorizationScale_H (N : ℕ) := euclideanTrimDepth N / 16
private abbrev M := gaussRoofMean
private abbrev D (N : ℕ) := ⌊EuclideanMarkedFactorizationScale_L N / M⌋₊
private abbrev Δ (N : ℕ) := M/64 * R N + Real.log 2
private abbrev Bad (N : ℕ) : Set ℝ := {x | ∃ j : ℕ, (j : ℝ) ≤ M⁻¹ * EuclideanMarkedFactorizationScale_L N ∧
  M/64 * R N ≤ |gaussRoofSum j x - j*M|}

private theorem bad_meas (N : ℕ) : MeasurableSet (Bad N) := by
  simp only [Bad, setOf_exists]; apply MeasurableSet.iUnion; intro j
  by_cases hj : (j:ℝ) ≤ M⁻¹*EuclideanMarkedFactorizationScale_L N
  · simp only [hj,true_and]
    apply measurableSet_le measurable_const
    apply Measurable.abs; apply Measurable.sub_const
    exact Finset.measurable_fun_sum _ fun i _ ↦ Real.measurable_log.neg.comp (measurable_gaussOrbit i)
  · simp [hj]

private theorem height_le (N : ℕ) : R N ≤ 16*(EuclideanMarkedFactorizationScale_H N : ℝ)+16 := by
  have hj := Nat.le_ceil (R N)
  have hn : euclideanTrimDepth N ≤ 16*(EuclideanMarkedFactorizationScale_H N)+16 := by dsimp only [EuclideanMarkedFactorizationScale_H]; omega
  exact hj.trans (by exact_mod_cast hn)

private theorem log_small {a : ℝ} (ha : 0 < a) (v w : ℝ) :
    ∀ᶠ N : ℕ in atTop, v * Real.log (EuclideanMarkedFactorizationScale_L N) + w ≤ a*(EuclideanMarkedFactorizationScale_H N : ℝ) := by
  have hL : Tendsto EuclideanMarkedFactorizationScale_L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hR : Tendsto R atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (3/4:ℝ))).comp hL
  have hl := (isLittleO_log_rpow_atTop (by norm_num : 0 < (3/4:ℝ))).tendsto_div_nhds_zero.comp hL
  have hz : Tendsto (fun N ↦ v*(Real.log (EuclideanMarkedFactorizationScale_L N)/R N)+(w+a)/R N) atTop (𝓝 0) := by
    simpa using (hl.const_mul v).add (hR.const_div_atTop (w+a))
  filter_upwards [hz.eventually_le_const (show 0 < a/16 by positivity),hR.eventually_gt_atTop 0] with N hn hp
  have he : (v*Real.log (EuclideanMarkedFactorizationScale_L N)+(w+a))/R N ≤ a/16 := by simpa only [add_div,mul_div_assoc] using hn
  have hh := (div_le_iff₀ hp).mp he
  nlinarith [mul_le_mul_of_nonneg_left (height_le N) ha.le]

private theorem exceptional_small {μ : Measure ℝ} (hμ : μ = gaussMeasure ∨ μ = uniform01Measure) (p : ℕ) :
    ∀ᶠ N : ℕ in atTop, μ.real (Bad N) ≤ 1/(EuclideanMarkedFactorizationScale_L N)^p := by
  have ht := gaussRoofSum_moderate_maximal_log (inv_pos.mpr gaussRoofMean_pos)
    (show 0 < M/64 by positivity [gaussRoofMean_pos]) p hμ
  have hL : Tendsto EuclideanMarkedFactorizationScale_L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ)<1), hL.eventually_gt_atTop 0] with N hn hl
  change (EuclideanMarkedFactorizationScale_L N)^p * μ.real (Bad N) ≤ 1 at hn
  exact (le_div_iff₀ (pow_pos hl _)).mpr ((mul_comm ..).trans_le hn)

private theorem denominator_bounds {N j : ℕ} (hj : (j : ℝ) ≤ M⁻¹ * EuclideanMarkedFactorizationScale_L N) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hi : ∀ k, gaussOrbit k x ≠ 0) (he : x ∉ Bad N) :
    |Real.log (gaussPrefixDenominator j x : ℝ) - j*M| ≤ Δ N := by
  have hr : |gaussRoofSum j x - j*M| < M/64 * R N := lt_of_not_ge (fun h ↦ he ⟨j,hj,h⟩)
  have hq := abs_gaussRoofSum_sub_log_gaussPrefixDenominator_le_log_two (n := j) hx hi
  rw [abs_le] at hq ⊢; rw [abs_lt] at hr
  constructor <;> dsimp only [Δ] <;> linarith [hq.1,hq.2,hr.1,hr.2]

private theorem small_pow (p : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∀ᶠ N : ℕ in atTop, a^(EuclideanMarkedFactorizationScale_H N) ≤ 1/(EuclideanMarkedFactorizationScale_L N)^p := by
  have hn := Real.log_neg ha ha'
  have hL : Tendsto EuclideanMarkedFactorizationScale_L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [log_small (neg_pos.mpr hn) p 0, hL.eventually_gt_atTop 0] with N h hp
  apply (Real.log_le_log_iff (pow_pos ha _) (by positivity)).mp
  rw [Real.log_pow, Real.log_div one_ne_zero (pow_ne_zero _ hp.ne'),Real.log_one,Real.log_pow]
  linarith

private theorem two_scales {N s b d : ℕ} {x F B z : ℝ} (hN : 0 < (N:ℝ)) (hB : 0 < B)
    (hb : |Real.log (gaussPrefixDenominator b x : ℝ)-b*M| ≤ Δ N)
    (hd : |Real.log (gaussPrefixDenominator d x : ℝ)-d*M| ≤ Δ N)
    (hs : |Real.log (gaussPrefixDenominator s x : ℝ)-s*M| ≤ Δ N)
    (hf : (gaussPrefixDenominator s x : ℝ)/2 ≤ F) (hf' : F ≤ B * gaussPrefixDenominator s x)
    (hn : 2*(b:ℝ)*M + 3*Δ N + Real.log 2 + z ≤ EuclideanMarkedFactorizationScale_L N+s*M)
    (hn' : EuclideanMarkedFactorizationScale_L N + s*M + 3*Δ N + Real.log B + z ≤ 2*(d:ℝ)*M) :
    (gaussPrefixDenominator b x : ℝ)^2 ≤ Real.exp (-z) * N * F ∧
      (Real.exp (-z))⁻¹ * N * F ≤ (gaussPrefixDenominator d x : ℝ)^2 := by
  have qp (i : ℕ) : 0 < (gaussPrefixDenominator i x : ℝ) := by
    exact_mod_cast cfTerminalDenominator_pos (selectedGaussPrefixWord i x).2.2
  have hFp : 0 < F := (half_pos (qp s)).trans_le hf
  have hl := Real.log_le_log (half_pos (qp s)) hf
  have hu := Real.log_le_log hFp hf'
  rw [Real.log_div (qp s).ne' (by norm_num)] at hl
  rw [Real.log_mul hB.ne' (qp s).ne'] at hu
  rw [abs_le] at hb hd hs
  constructor
  · apply (Real.log_le_log_iff (pow_pos (qp b) _) (by positivity)).mp
    rw [Real.log_pow, Real.log_mul (by positivity) hFp.ne',Real.log_mul (Real.exp_ne_zero _) hN.ne',Real.log_exp]
    change 2 * Real.log _ ≤ -z+EuclideanMarkedFactorizationScale_L N+Real.log F
    linarith [hb.2,hs.1]
  · apply (Real.log_le_log_iff (by positivity) (pow_pos (qp d) _)).mp
    rw [Real.log_pow, Real.log_mul (by positivity) hFp.ne',Real.log_mul (by positivity) hN.ne',Real.log_inv,Real.log_exp]
    change - -z+EuclideanMarkedFactorizationScale_L N+Real.log F ≤ 2*Real.log _
    linarith [hd.1,hs.2]

theorem euclideanMarkedTuple_good_mode_le {r : ℕ} (v : Fin r → ℤ) (p : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (t : Fin r → ℕ) (s : Fin r) (S : Fin r → Set ℕ),
      v s ≠ 0 → t s ∈ euclideanBulkIndices N →
      (∀ i, i ≠ s → v i ≠ 0 → t i + EuclideanMarkedFactorizationScale_H N ≤ t s) →
      (∀ i, (D N + t s)/2 - EuclideanMarkedFactorizationScale_H N ≤ t i → (D N + t s)/2 + 2*EuclideanMarkedFactorizationScale_H N ≤ t i) →
      ‖euclideanMarkedTupleIntegral N t v S‖ ≤ 1/(EuclideanMarkedFactorizationScale_L N)^p := by
  let B : ℝ := 1+∑ i, |(v i : ℝ)|
  have hB : 0 < B := by dsimp [B]; positivity
  have hM := gaussRoofMean_pos
  let P := p+1
  let C : ℝ := 2*(Real.log 2 + (2*Real.log 2)*(2*Real.pi) + 4*Real.log 2) + 4*48*(2*Real.log 2)+2/Real.pi+1
  have hL : Tendsto EuclideanMarkedFactorizationScale_L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨g,hG⟩ := exists_nat_gt (2*B)
  filter_upwards [log_small hM P (3*M+4*Real.log 2+|Real.log B|+M),
    log_small (show 0 < (1:ℝ) by norm_num) 0 (2*(g:ℝ)+2), exceptional_small (Or.inl rfl) P,
    exceptional_small (Or.inr rfl) P, small_pow P (by norm_num : 0 < (1/4:ℝ)) (by norm_num),
    small_pow P (by norm_num : 0 < (527/540:ℝ)) (by norm_num), hL.eventually_ge_atTop C,
    hL.eventually_gt_atTop 0, eventually_ge_atTop 1] with N hl hg hGbad hUbad hpow hmix hC hLpos hN
  intro t s S hv hbulk hsep hstrip
  let m := D N
  let Hn := EuclideanMarkedFactorizationScale_H N
  let mid := (m+t s)/2
  let b := mid-Hn
  let d := mid+Hn
  let z := (P:ℝ)*Real.log (EuclideanMarkedFactorizationScale_L N)
  let δ := Real.exp (-z)
  have hδ : 0 < δ := Real.exp_pos _
  have hδeq : δ = 1/(EuclideanMarkedFactorizationScale_L N)^P := by
    dsimp [δ,z]; rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hLpos,one_div]
  have htrim : 16*Hn ≤ euclideanTrimDepth N := Nat.mul_div_le ..
  have hbulk' := (Finset.mem_Ico.mp hbulk).2
  change t s < m-euclideanTrimDepth N at hbulk'
  have hsb : t s ≤ b := by dsimp [b, mid]; omega
  have hdm : d ≤ m := by dsimp [d, mid]; omega
  have hdd : Hn ≤ d/2 := by dsimp [d,mid]; omega
  have hbd : b ≤ d := by dsimp [b,d]; omega
  have hbs : 2*b + 2*Hn ≤ m+t s := by dsimp [b, mid]; omega
  have hds : m+t s+2*Hn ≤ 2*d+1 := by dsimp [d,mid]; omega
  have hm₁ := Nat.floor_le (div_nonneg hLpos.le hM.le)
  have hm₂ := Nat.lt_floor_add_one (EuclideanMarkedFactorizationScale_L N/M)
  change (m:ℝ) ≤ EuclideanMarkedFactorizationScale_L N/M at hm₁; change EuclideanMarkedFactorizationScale_L N/M < (m:ℝ)+1 at hm₂
  have hm₃ := (le_div_iff₀ hM).mp hm₁
  have hm₄ := (div_lt_iff₀ hM).mp hm₂
  have hbm (j : ℕ) (hj : j ≤ m) : (j:ℝ) ≤ M⁻¹*EuclideanMarkedFactorizationScale_L N := by rw [mul_comm,←div_eq_mul_inv]; exact (Nat.cast_le.mpr hj).trans hm₁
  have hbs' : 2*(b:ℝ)+2*(Hn:ℝ) ≤ (m:ℝ)+t s := by exact_mod_cast hbs
  have hds' : (m:ℝ)+t s+2*(Hn:ℝ) ≤ 2*(d:ℝ)+1 := by exact_mod_cast hds
  have ha := mul_le_mul_of_nonneg_right hbs' hM.le
  have ha' := mul_le_mul_of_nonneg_right hds' hM.le
  have hh := mul_le_mul_of_nonneg_left (height_le N) hM.le
  have hn : 2*(b:ℝ)*M + 3*Δ N + Real.log 2 + z ≤ EuclideanMarkedFactorizationScale_L N+(t s)*M := by
    dsimp only [Δ,z]; change (P:ℝ)*Real.log (EuclideanMarkedFactorizationScale_L N)+_ ≤ M*(Hn:ℝ) at hl
    nlinarith [abs_nonneg (Real.log B), Real.log_pos one_lt_two, Nat.cast_nonneg Hn (α:=ℝ)]
  have hn' : EuclideanMarkedFactorizationScale_L N+(t s)*M+3*Δ N+Real.log B+z ≤ 2*(d:ℝ)*M := by
    dsimp only [Δ,z]; change (P:ℝ)*Real.log (EuclideanMarkedFactorizationScale_L N)+_ ≤ M*(Hn:ℝ) at hl
    nlinarith [le_abs_self (Real.log B), Real.log_pos one_lt_two, Nat.cast_nonneg Hn (α:=ℝ)]
  have hgg : g ≤ Hn/2 := by
    have : (2*g+2 : ℕ) ≤ Hn := by exact_mod_cast (by simpa only [zero_mul,zero_add,one_mul] using hg : 2*(g:ℝ)+2 ≤ (Hn:ℝ))
    omega
  have budget : 2*(∑ i ∈ Finset.univ.erase s, |(v i : ℝ)|) ≤ (2:ℝ)^(Hn/2) := by
    have he := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset s Finset.univ) (fun i _ _ ↦ abs_nonneg (v i : ℝ))
    have hhg : (g:ℝ) ≤ (2:ℝ)^(Hn/2) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2) (n := g))).trans (Nat.pow_le_pow_right (by decide) hgg)
    dsimp [B] at hG; linarith
  have active (i) (hi : v i ≠ 0) : t i ≤ b := by
    by_cases h : i=s
    · simpa [h] using hsb
    · have := hsep i h hi
      omega
  obtain ⟨c,f,hc,hfM,hf,ht⟩ := euclideanMarkedTupleIntegral_split (b:=b) (k:=d+Hn) N t v S active (by
    intro i hi; simpa only [d, Nat.two_mul, Nat.add_assoc] using hstrip i hi)
  let Q := euclideanMarkedFrequency (b:=b) t v
  have scales {x} (hx : x ∈ Ioo (0:ℝ) 1) (hi : ∀ j, gaussOrbit j x ≠ 0) (he : x ∉ Bad N) :
      (gaussPrefixDenominator b x : ℝ)^2 ≤ δ*N*|(Q (selectedGaussPrefixWord b x) : ℝ)| ∧
      δ⁻¹*N*|(Q (selectedGaussPrefixWord b x) : ℝ)| ≤ (gaussPrefixDenominator d x : ℝ)^2 := by
    let w := selectedGaussPrefixWord b x
    have hw := selectedGaussPrefixWord_mem (mem_positivePrefixDomain_of_nonterminating (n:=b) hx hi)
    have hsel := selectedGaussPrefixWord_eq_positiveDigitWordTake hsb w ⟨hx.1.le,hx.2⟩ hw
    have hq : cfTerminalDenominator (w.1.take (t s)) = gaussPrefixDenominator (t s) x := by rw [gaussPrefixDenominator,hsel]; rfl
    have hfr := euclideanMarkedFrequency_bounds t v s hsb hv hsep budget w
    dsimp only at hfr; rw [hq] at hfr
    have E (j) (hj : j ≤ m) := denominator_bounds (hbm j hj) hx hi he
    apply two_scales (by exact_mod_cast hN : 0 < (N:ℝ)) hB (E b (hbd.trans hdm)) (E d hdm) (E (t s) (hsb.trans (hbd.trans hdm))) hfr.1 _ hn hn'
    exact hfr.2.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Nat.cast_nonneg _))
  have htail : uniform01Measure.real {x | δ*(N:ℝ)*|(Q (selectedGaussPrefixWord b x) : ℝ)| < (gaussPrefixDenominator b x : ℝ)^2} ≤ uniform01Measure.real (Bad N) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    have hi : ∀ᵐ x ∂uniform01Measure, Irrational x := by
      change ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1), x ∉ range ((↑) : ℚ → ℝ)
      exact (countable_range ((↑) : ℚ → ℝ)).ae_notMem _
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,hi] with x hx hi hbad
    by_contra he; exact (not_lt.mpr (scales hx (fun j ↦ (gaussOrbit_irrational hi j).ne_zero) he).1) hbad
  have est := euclideanMarkedCarrier_future_bound hbd N Hn Q c hc f hfM hf hδ (bad_meas N)
    (ae_nonterminating_gaussMeasure.mono fun x hx he ↦ (scales hx.1 hx.2 he).2)
  have hdecay : (1/4:ℝ)^(d/2) ≤ δ := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdd).trans (hδeq ▸ hpow)
  rw [ht]; apply est.trans
  calc
    _ ≤ C*δ := by
      dsimp only [C]; rw [← hδeq] at hGbad hUbad hmix
      have hu := htail.trans hUbad
      linarith only [hu, mul_le_mul_of_nonneg_left hdecay (Real.log_pos one_lt_two).le,
        mul_le_mul_of_nonneg_left hGbad (show 0 ≤ 4*Real.log 2 by positivity),
        mul_le_mul_of_nonneg_right hmix (show 0 ≤ 4*48*(2*Real.log 2) by positivity)]
    _ ≤ 1/(EuclideanMarkedFactorizationScale_L N)^p := by
      rw [hδeq,show P=p+1 from rfl,pow_succ, mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hC (pow_nonneg hLpos.le p)]

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitGridBadTuples
section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Erdos1002
noncomputable section
variable {κ : Type*} [Fintype κ]

def euclideanGridMidClear (D H : ℕ) (t : κ → ℕ) : Prop :=
  ∀ a b, a ≠ b → (D+t a)/2-H ≤ t b → (D+t a)/2+2*H ≤ t b

private theorem card_mid_strip (box : Finset (κ → ℕ)) (H D : ℕ)
    (hD : ∀ t ∈ box, ∀ i, t i < D) (a b : κ) (hab : a ≠ b) :
    (box.filter (fun t ↦ (D+t a)/2-H ≤ t b ∧ t b < (D+t a)/2+2*H)).card ≤
      (3*H)*D^(Fintype.card κ-1) := by
  classical
  let S := box.filter (fun t ↦ (D+t a)/2-H ≤ t b ∧ t b < (D+t a)/2+2*H)
  let code (t : ↥S) : Fin (3*H) × ({i : κ // i ≠ b} → Fin D) :=
    (⟨t.val b - ((D+t.val a)/2-H), by have h := (Finset.mem_filter.mp t.property).2; omega⟩,
      fun i ↦ ⟨t.val i, hD _ (Finset.mem_filter.mp t.property).1 _⟩)
  have hinj : Function.Injective code := by
    intro s t he
    have hread (i : κ) (hi : i ≠ b) : s.val i = t.val i := congrArg (fun z ↦ (z.2 ⟨i,hi⟩).val) he
    have hoff : s.val b - ((D+s.val a)/2-H) = t.val b - ((D+t.val a)/2-H) := congrArg (fun z ↦ z.1.val) he
    apply Subtype.ext
    funext i
    by_cases hi : i = b
    · subst i
      have hs := (Finset.mem_filter.mp s.property).2.1
      have ht := (Finset.mem_filter.mp t.property).2.1
      rw [hread a hab] at hoff hs
      omega
    · exact hread i hi
  calc
    _ = Fintype.card ↥S := (Fintype.card_coe _).symm
    _ ≤ _ := Fintype.card_le_of_injective code hinj
    _ = _ := by simp [Fintype.card_subtype_compl]

theorem card_euclideanGridBadTuples (box : Finset (κ → ℕ)) (H D : ℕ)
    (hD : ∀ t ∈ box, ∀ i, t i < D)
    [DecidablePred fun t : κ → ℕ ↦ ¬(euclideanGridSeparated H t ∧ euclideanGridMidClear D H t)] :
    (box.filter fun t ↦ ¬(euclideanGridSeparated H t ∧ euclideanGridMidClear D H t)).card ≤
      4 * Fintype.card κ ^ 2 * H * D^(Fintype.card κ-1) := by
  classical
  let strips (a b : κ) := if a=b then ∅ else box.filter (fun t ↦ (D+t a)/2-H ≤ t b ∧ t b < (D+t a)/2+2*H)
  have hs (a b : κ) : (strips a b).card ≤ 3*H*D^(Fintype.card κ-1) := by
    by_cases h : a=b
    · simp [strips,h]
    · simpa [strips,h] using card_mid_strip box H D hD a b h
  have hsub : (box.filter fun t ↦ ¬(euclideanGridSeparated H t ∧ euclideanGridMidClear D H t)) ⊆
      (box.filter fun t ↦ ¬euclideanGridSeparated H t) ∪ Finset.univ.biUnion (fun a ↦ Finset.univ.biUnion (strips a)) := by
    intro t ht
    obtain ⟨ht,hbad⟩ := Finset.mem_filter.mp ht
    by_cases h : euclideanGridSeparated H t
    · have hm : ¬euclideanGridMidClear D H t := fun hh ↦ hbad ⟨h,hh⟩
      unfold euclideanGridMidClear at hm
      push_neg at hm
      obtain ⟨a,b,hab,hlo,hhi⟩ := hm
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,by simpa only [strips,if_neg hab,Finset.mem_filter] using And.intro ht (And.intro hlo hhi)⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,h⟩)
  calc
    _ ≤ _ := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
    _ ≤ _ := Nat.add_le_add (card_euclideanGrid_not_separated box H D hD) (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ ↦ Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ ↦ hs a b)))
    _ = _ := by simp; ring

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitGridBadTuplesModes
section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Erdos1002
noncomputable section
variable {ι : Type*} [Fintype ι]

private abbrev modeTerm (c : ι → EuclideanDigitGridCell) {k : ι → ℕ} (v : DigitGridOccurrence k → ℤ)
    (N : ℕ) (t : DigitGridOccurrence k → ℕ) : ℂ :=
  ∫ x in digitGridUnmarked c N t, UnitAddTorus.mFourier v (digitGridTuplePhase N t x) ∂uniform01Measure

private abbrev boundHi (c : ι → EuclideanDigitGridCell) := 1 + ∑ i, (c i).hi
private theorem hi_le (c : ι → EuclideanDigitGridCell) (i : ι) : (c i).hi ≤ boundHi c := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun z ↦ (c z).hi)
    (fun z _ ↦ ((c z).positive.trans (c z).ordered).le) (Finset.mem_univ i)
  unfold boundHi
  linarith

private theorem term_rare (c : ι → EuclideanDigitGridCell) {k : ι → ℕ} (v : DigitGridOccurrence k → ℤ)
    (N : ℕ) (t : DigitGridOccurrence k → ℕ) (hinj : Function.Injective t) (hr : 0 < Fintype.card (DigitGridOccurrence k))
    (hL : boundHi c ≤ Real.log N) :
    ‖modeTerm c v N t‖ ≤ ((1+Real.log 2)*7^(Fintype.card (DigitGridOccurrence k)-1) * (boundHi c / Real.log 2)^Fintype.card (DigitGridOccurrence k)) / (Real.log N)^Fintype.card (DigitGridOccurrence k) := by
  classical
  let r := Fintype.card (DigitGridOccurrence k)
  let e := (Fintype.equivFin (DigitGridOccurrence k)).symm
  let s (i : Fin r) := (c (e i).1).digits N
  have he : digitGridUnmarked c N t = euclideanDigitTuple (t ∘ e) s := by
    ext x
    simp only [digitGridUnmarked, mem_iInter, euclideanDigitTuple, mem_setOf_eq, mem_preimage, Function.comp_apply,s]
    exact ⟨fun h i ↦ h (e i),fun h z ↦ by obtain ⟨i,rfl⟩ := e.surjective z; exact h i⟩
  have hB : 0 < boundHi c := by unfold boundHi; positivity [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ ((c i).positive.trans (c i).ordered).le]
  have ht := euclidean_distinct_digit_tail hr (t ∘ e) (hinj.comp e.injective) s ((one_le_div hB).mpr hL) (by
    intro i a ha
    change Real.log N / (a : ℝ) ∈ Ico (c (e i).1).lo (c (e i).1).hi at ha
    have hp : a ≠ 0 := by rintro rfl; simpa using (lt_of_lt_of_le (c (e i).1).positive ha.1)
    have hq : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero hp
    exact (div_le_iff₀ hB).mpr (by nlinarith [(div_lt_iff₀ hq).mp ha.2, mul_le_mul_of_nonneg_right (hi_le c (e i).1) hq.le]))
  apply (norm_setIntegral_le_of_norm_le_const (μ := uniform01Measure) (s := digitGridUnmarked c N t) (C := 1) (measure_lt_top _ _) (fun x _ ↦ by simpa only [UnitAddTorus.mFourier_norm] using (UnitAddTorus.mFourier v).norm_coe_le_norm (digitGridTuplePhase N t x))).trans
  rw [one_mul,he]
  apply ht.trans_eq
  simp only [div_pow, mul_pow, r]
  ring_nf <;> simp

def EuclideanDigitGridGoodMode (c : ι → EuclideanDigitGridCell) {k : ι → ℕ} (v : DigitGridOccurrence k → ℤ) (p : ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ (t : DigitGridOccurrence k → ℕ) (s : DigitGridOccurrence k), v s ≠ 0 → t s ∈ euclideanBulkIndices N →
    (∀ i, i ≠ s → v i ≠ 0 → t i + euclideanTrimDepth N / 16 ≤ t s) →
    (∀ i, (⌊Real.log N / gaussRoofMean⌋₊ + t s)/2 - euclideanTrimDepth N/16 ≤ t i →
      (⌊Real.log N / gaussRoofMean⌋₊ + t s)/2 + 2*(euclideanTrimDepth N/16) ≤ t i) →
    ‖modeTerm c v N t‖ ≤ 1 / (Real.log N)^p

private theorem good_term (c : ι → EuclideanDigitGridCell) {k : ι → ℕ} (v : DigitGridOccurrence k → ℤ)
    (hv : v ≠ 0) (p : ℕ) (hg : EuclideanDigitGridGoodMode c v p) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ digitGridAdmissible (euclideanBulkIndices N) c k,
    euclideanGridSeparated (euclideanTrimDepth N/16) t → euclideanGridMidClear ⌊Real.log N/gaussRoofMean⌋₊ (euclideanTrimDepth N/16) t →
    ‖modeTerm c v N t‖ ≤ 1/(Real.log N)^p := by
  classical
  filter_upwards [hg,euclideanTrimDepth_tendsto_atTop.eventually_ge_atTop 16] with N hN htrim
  intro t ht hsep hmid
  have hn : (Finset.univ.filter (fun i ↦ v i ≠ 0)).Nonempty := by
    by_contra! h
    apply hv
    ext i
    simpa using not_not.mp (fun hi ↦ (Finset.notMem_empty i) (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩))
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image _ t hn
  have hsb := ((mem_digitGridTimes.mp ht).1 s).1
  apply hN t s (Finset.mem_filter.mp hs).2 hsb
  · intro i his hvi
    have hle := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvi⟩)
    have hgap := hsep i s his
    rw [Nat.dist_eq_sub_of_le hle] at hgap
    omega
  · intro i hlo
    by_cases hi : s = i
    · subst i
      have hh := (Finset.mem_Ico.mp hsb).2
      change t s < ⌊Real.log N / gaussRoofMean⌋₊ - euclideanTrimDepth N at hh
      omega
    · exact hmid s i hi hlo

theorem digitGrid_bulk_modes_of_good (c : ι → EuclideanDigitGridCell) (k : ι → ℕ)
    (hg : ∀ v : DigitGridOccurrence k → ℤ, v ≠ 0 → EuclideanDigitGridGoodMode c v (Fintype.card (DigitGridOccurrence k)+1)) :
    ∀ v : DigitGridOccurrence k → ℤ, v ≠ 0 → Tendsto (fun N ↦
      ∑ t ∈ digitGridAdmissible (euclideanBulkIndices N) c k, ∫ x in digitGridUnmarked c N t,
        UnitAddTorus.mFourier v (digitGridTuplePhase N t x) ∂uniform01Measure) atTop (𝓝 0) := by
  classical
  intro v hv
  let r := Fintype.card (DigitGridOccurrence k)
  have hr : 0 < r := by
    apply Fintype.card_pos_iff.mpr
    by_contra! he
    apply hv
    ext i
    exact isEmptyElim i
  let q := r-1
  have hrq : r = q+1 := by dsimp [q]; omega
  let L (N : ℕ) := Real.log (N : ℝ)
  let M := gaussRoofMean⁻¹
  let C : ℝ := (1+Real.log 2)*7^q * (boundHi c / Real.log 2)^r
  have hB : 0 < boundHi c := by unfold boundHi; positivity [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ ((c i).positive.trans (c i).ordered).le]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM : 0 ≤ M := inv_nonneg.mpr gaussRoofMean_pos.le
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbound : Tendsto (fun N ↦ M^r * (1/L N) + (4*(r:ℝ)^2*M^q*C) * ((euclideanTrimDepth N : ℝ)/L N)) atTop (𝓝 0) := by
    simpa using ((hL.const_div_atTop 1).const_mul (M^r)).add (euclideanTrimDepth_div_log_zero.const_mul (4*(r:ℝ)^2*M^q*C))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hbound
  filter_upwards [good_term c v hv (r+1) (hg v hv),hL.eventually_ge_atTop (boundHi c)] with N hgood hN
  let D := ⌊L N/gaussRoofMean⌋₊
  let H := euclideanTrimDepth N/16
  let S := digitGridAdmissible (euclideanBulkIndices N) c k
  let P (t : DigitGridOccurrence k → ℕ) := euclideanGridSeparated H t ∧ euclideanGridMidClear D H t
  have hp : 0 < L N := hB.trans_le hN
  have hD : (D : ℝ) ≤ M * L N := by
    simpa only [D,M,div_eq_inv_mul] using Nat.floor_le (div_nonneg hp.le gaussRoofMean_pos.le)
  have hdom (t) (ht : t ∈ S) (i) : t i < D := by
    have hh := (Finset.mem_Ico.mp (((mem_digitGridTimes.mp ht).1 i).1)).2
    exact lt_of_lt_of_le hh (Nat.sub_le ..)
  have hcount : S.card ≤ D^r := by
    calc
      _ ≤ (Fintype.piFinset (fun _ : DigitGridOccurrence k ↦ Finset.range D)).card := Finset.card_le_card (fun t ht ↦ Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hdom t ht i))
      _ = _ := by simp [Fintype.card_piFinset,r]
  have hcountGood : ((S.filter P).card : ℝ) ≤ (M*L N)^r := by
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg D) hD r)
    exact_mod_cast (Finset.card_filter_le ..).trans hcount
  have hcountBad : ((S.filter fun t ↦ ¬P t).card : ℝ) ≤ 4*(r:ℝ)^2*(euclideanTrimDepth N : ℝ)*(M*L N)^q := by
    have hh := card_euclideanGridBadTuples S H D hdom
    have hcast : ((S.filter fun t ↦ ¬P t).card : ℝ) ≤ 4*(r:ℝ)^2*(H:ℝ)*(D:ℝ)^q := by exact_mod_cast hh
    apply hcast.trans
    gcongr
    · exact_mod_cast (Nat.div_le_self (euclideanTrimDepth N) 16)
  let f := modeTerm c v N
  have hsum (U : Finset (DigitGridOccurrence k → ℕ)) (z : ℝ) (hu : ∀ t ∈ U, ‖f t‖ ≤ z) :
      ‖∑ t ∈ U, f t‖ ≤ (U.card : ℝ)*z := (norm_sum_le ..).trans (by simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul U (fun t ↦ ‖f t‖) z hu)
  change ‖∑ t ∈ S, f t‖ ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S P]
  apply (norm_add_le ..).trans
  calc
    _ ≤ ((S.filter P).card : ℝ) * (1/(L N)^(r+1)) + ((S.filter fun t ↦ ¬P t).card : ℝ) * (C/(L N)^r) := by
      apply add_le_add (hsum _ _ _) (hsum _ _ _)
      · intro t ht
        obtain ⟨ht,ha,hb⟩ := Finset.mem_filter.mp ht
        exact hgood t ht ha hb
      · intro t ht
        exact term_rare c v N t (mem_digitGridTimes.mp (Finset.mem_filter.mp ht).1).2 hr hN
    _ ≤ (M*L N)^r * (1/(L N)^(r+1)) + (4*(r:ℝ)^2*(euclideanTrimDepth N : ℝ)*(M*L N)^q) * (C/(L N)^r) := by gcongr
    _ = _ := by rw [hrq]; simp only [mul_pow,pow_succ]; field_simp [hp.ne']

end
end Erdos1002

end

-- Erdos1002.EuclideanMarkedFactorizationGrid
section

open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Erdos1002
noncomputable section

private theorem grid_phase {κ : Type*} [Fintype κ] (v : κ → ℤ) (N : ℕ) (t : κ → ℕ) (x : ℝ) :
    UnitAddTorus.mFourier v (digitGridTuplePhase N t x) =
      oscillatoryPhase N (∑ i, v i * gaussOrbitProduct (t i+1) x) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, digitGridTuplePhase, digitGridPhase,
    fourier_coe_apply, ← Complex.exp_sum, oscillatoryPhase, euclideanHeight]
  congr 1
  push_cast
  simp only [div_one, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _; ring

theorem euclideanDigitGrid_good_mode_le {ι : Type*} [Fintype ι] (c : ι → EuclideanDigitGridCell)
    {k : ι → ℕ} (v : DigitGridOccurrence k → ℤ) (p : ℕ) : EuclideanDigitGridGoodMode c v p := by
  classical
  let e := (Fintype.equivFin (DigitGridOccurrence k)).symm
  filter_upwards [euclideanMarkedTuple_good_mode_le (v ∘ e) p] with N hn
  intro t s hv hs hgap hmid
  let S := fun i ↦ (c (e i).1).digits N
  have h := hn (t ∘ e) (e.symm s) S (by simpa using hv) (by simpa using hs)
    (fun i hi hi' ↦ by
      have hne : e i ≠ s := fun he ↦ hi (e.injective (he.trans (e.apply_symm_apply s).symm))
      simpa using hgap (e i) hne hi') (fun i hi ↦ by simpa using hmid (e i) (by simpa using hi))
  have hset : euclideanDigitTuple (t ∘ e) S = digitGridUnmarked c N t := by
    ext x; simp only [euclideanDigitTuple, digitGridUnmarked, mem_iInter, mem_ofPred_eq, Function.comp_apply, mem_preimage]
    exact ⟨fun h i ↦ by simpa [S] using h (e.symm i), fun h i ↦ h (e i)⟩
  change ‖∫ x in digitGridUnmarked c N t, UnitAddTorus.mFourier v (digitGridTuplePhase N t x) ∂uniform01Measure‖ ≤ _
  rw [euclideanMarkedTupleIntegral, hset] at h
  apply le_trans (le_of_eq ?_) h
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by
    dsimp only [Function.comp_apply]
    exact (grid_phase v N t x).trans (congrArg (oscillatoryPhase N) (e.sum_comp (fun i ↦ (v i : ℝ) * gaussOrbitProduct (t i+1) x)).symm)

end
end Erdos1002

end

-- Erdos1002.EuclideanDigitPoissonGridLimit
section

open Filter MeasureTheory Set Finset
open scoped Topology
namespace Erdos1002
noncomputable section

theorem bulkAnnularDigitShot_law_of_gridModes {ε A : ℝ} (he : 0<ε) (ha : ε<A)
    (hm : ∀ (m : ℕ) (k : EuclideanShotIndex (m+1) → ℕ) (v : DigitGridOccurrence k → ℤ), v ≠ 0 →
      EuclideanDigitGridGoodMode (euclideanShotCell he ha) v (Fintype.card (DigitGridOccurrence k)+1)) :
    Tendsto (fun N ↦ uniform01.map (bulkAnnularDigitShot ε A N)) atTop (𝓝 (annularCompoundPoissonProbability ε A)) := by
  apply tendsto_map_of_convergingTogether (μ:=uniform01Measure) (bulkAnnularDigitShot ε A) (fun m ↦ bulkDigitMeshShot ε A (m+1))
    (fun m ↦ weightedIndependentPoissonLaw (euclideanGridTargetRate ε A (m+1)) (euclideanGridTargetWeight ε A (m+1))) _
    (fun N ↦ (measurable_bulkAnnularDigitShot ε A N).aemeasurable) (fun m N ↦ (measurable_bulkDigitMeshShot he ha (m+1) N).aemeasurable)
    _ (tendsto_euclideanGridTarget_law he ha) (bulkDigitMeshShot_close he ha)
  intro m
  apply bulkDigitMeshShot_law he ha (m+1)
  intro k
  exact digitGrid_box_factorial_of_modes euclideanBulkIndices (euclideanShotCell he ha) k (digitGrid_bulk_unmarked_mass _ k)
    (digitGrid_bulk_modes_of_good _ k (hm m k))

theorem bulkLargePrincipal_law_of_gridModes {A : ℝ} (hA : 0<A)
    (hmode : ∀ (ε : ℝ) (he : 0<ε) (ha : ε<A) (m : ℕ) (k : EuclideanShotIndex (m+1) → ℕ) (v : DigitGridOccurrence k → ℤ), v ≠ 0 →
      EuclideanDigitGridGoodMode (euclideanShotCell he ha) v (Fintype.card (DigitGridOccurrence k)+1)) :
    Tendsto (fun N ↦ uniform01.map (euclideanBulkLargePrincipalSum N A)) atTop (𝓝 (cutoffCompoundPoissonProbability A)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (tendsto_smallCoordinateCutoff.eventually_lt_const hA)
  let e m := smallCoordinateCutoff (m+M)
  have hpos m : 0<e m := by dsimp [e,smallCoordinateCutoff]; positivity
  have hlt m : e m<A := hM _ (by omega)
  have he : Tendsto e atTop (𝓝 0) := tendsto_smallCoordinateCutoff.comp (Filter.tendsto_add_atTop_nat M)
  apply tendsto_map_of_convergingTogether (μ:=uniform01Measure) (fun N ↦ euclideanBulkLargePrincipalSum N A)
    (fun m ↦ bulkAnnularDigitShot (e m) A) (fun m ↦ annularCompoundPoissonProbability (e m) A) _ _
    (fun m N ↦ (measurable_bulkAnnularDigitShot (e m) A N).aemeasurable)
    (fun m ↦ bulkAnnularDigitShot_law_of_gridModes (hpos m) (hlt m) (hmode _ _ _))
    ((tendsto_annularCompoundPoissonProbability_smallCoordinateCutoff hA).comp (Filter.tendsto_add_atTop_nat M))
  · intro r hr δ hδ
    let K := (1+Real.log 2)/(gaussRoofMean*Real.log 2)
    have hk : Tendsto (fun m ↦ K*e m) atTop (𝓝 0) := by simpa using he.const_mul K
    filter_upwards [hk.eventually_lt_const hδ] with m hm
    have hL : Tendsto (fun N : ℕ ↦ Real.log (N:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hL.eventually_ge_atTop (e m)] with N hn
    apply lt_of_le_of_lt _ hm
    apply le_trans _ (bulkAnnularDigitShot_inner_deletion (hpos m) (hlt m) hn)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx heq
    change r ≤ ‖euclideanBulkLargePrincipalSum N A x - bulkAnnularDigitShot (e m) A N x‖ at hx
    simpa [heq,hr.not_ge] using hx
  · intro N; apply Measurable.aemeasurable; apply Measurable.div_const
    exact Finset.measurable_fun_sum _ fun j _ ↦ (measurable_euclideanPrincipalJump N j).ite
      (measurableSet_lt measurable_const (measurable_gaussDigitAt j)) measurable_const

theorem tendsto_euclideanBulkLargePrincipalSum_law {A : ℝ} (hA : 0<A) :
    Tendsto (fun N ↦ uniform01.map (euclideanBulkLargePrincipalSum N A)) atTop (𝓝 (cutoffCompoundPoissonProbability A)) :=
  bulkLargePrincipal_law_of_gridModes hA fun _ he ha _ _ v _ ↦ euclideanDigitGrid_good_mode_le (euclideanShotCell he ha) v _

end
end Erdos1002

end

-- Erdos1002.EuclideanCompactVerified
section

open Erdos1002 Filter Set MeasureTheory
open scoped Topology

theorem Conjectures.Erdos.P1002 :
  letI := Classical.propDecidable;
  open Real Set Filter Finset MeasureTheory Topology in
  ∃ g : ℝ → ℝ, Monotone g ∧
      Tendsto g atBot (𝓝 0) ∧
      Tendsto g atTop (𝓝 1) ∧
      letI f :=  fun (α : ℝ) (n : ℕ) ↦
        (1 / log n) * ∑ k ∈ Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k))
      ∀ c : ℝ, Tendsto (fun (n : ℕ) ↦ (volume { α | α ∈ Ioo (0 : ℝ) 1 ∧ f α n ≤ c }).toReal)
        atTop (𝓝 (g c)) := by
  have hLimit : Erdos1002Conclusion :=
    erdos1002Conclusion_of_bulkLarge_law fun _ hA ↦ tendsto_euclideanBulkLargePrincipalSum_law hA
  refine ⟨cauchyLimitCDF, cauchyLimitStieltjes.mono, tendsto_cauchyLimitCDF_atBot, tendsto_cauchyLimitCDF_atTop, ?_⟩
  intro c
  simpa only [distributionValue, normalizedRotationSum, rotationSum, sawtooth, div_eq_mul_inv, mul_comm, one_mul] using hLimit c

end
