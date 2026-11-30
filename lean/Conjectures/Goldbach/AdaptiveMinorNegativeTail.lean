import Mathlib
import Main
import Conjectures.Goldbach.FrontierGrhMediumZones
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

namespace GoldbachAdaptiveMinorTail

open Finset Filter MeasureTheory AddCircle ArithmeticFunction
open GoldbachFourthMoment (phase phase_add primeSum primeWeight)
open GoldbachGRHBudget (narrow cutoff width)
open GoldbachGRHArcs (cap arc center centers radius)
open GoldbachGRHModel (model model_continuous)
open GoldbachGRHKernel (kernel kernel_continuous mass)
open GoldbachGRHWindow (additiveModel additiveModel_eq_moebius)
open GoldbachGRHAnalytic (errorCoeff shifted_error_eq)
open GoldbachExplicitModeledMajor (coefficient localCoefficient ram ram_one_eq_moebius)
open GoldbachWindow (poly)
open GoldbachDensityTransfer (mangoldtConvolution)
open GoldbachDensityCircle (positiveFrequencySeries mangoldtWeight arcModel
  global_error_of_rational_approximations mem_majorArcIndices mangoldtWeight_summable
  arcModel_memLp mangoldt_series_coefficient finite_coefficient_error series_continuous)
open GoldbachDensity (majorProfile majorArcCoefficient truncatedSingular localProduct localTerm
  modulusOf primesThrough rational_arc_error minor_profile_bound combined_arc_energy
  exists_arc_cutoffs majorArcCoefficient_error arcModel_coeff_eq_majorArcCoefficient
  majorProfile_continuous)
open AddCircle (haarAddCircle)
open scoped Interval Topology Classical ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem integral_phase_int (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [phase]
  · rw [ite_eq_right hm]
    let c : ℂ := ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp only [c]
      apply mul_ne_zero _ Complex.I_ne_zero
      exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    let F (t : ℝ) : ℂ := Complex.exp (c * (t : ℂ)) / c
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (phase ((m : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := h1.cexp
      have h3 : HasDerivAt F (Complex.exp (c * (t : ℂ)) * c / c) t := h2.div_const c
      rw [mul_div_cancel_right₀ _ hc] at h3
      have hEq : Complex.exp (c * (t : ℂ)) = phase ((m : ℝ) * t) := by
        unfold phase
        dsimp only [c]
        congr 1
        push_cast
        ring
      rwa [hEq] at h3
    have hint : IntervalIntegrable (fun t : ℝ => phase ((m : ℝ) * t)) volume 0 1 :=
      (show Continuous (fun t : ℝ => phase ((m : ℝ) * t)) by unfold phase; fun_prop).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp (c * (1 : ℂ)) = 1 := by
      have h : c * (1 : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]
        push_cast
        ring
      rw [h]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have h0 : Complex.exp (c * (0 : ℂ)) = 1 := by simp
    dsimp only [F]
    rw [Complex.ofReal_one, Complex.ofReal_zero, h1, h0, sub_self]

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  suffices h : Continuous (fun t => ∑ i ∈ s, f i t) ∧
      (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using continuous_const, by simp⟩
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (mem_insert_self a s)
    obtain ⟨hfs, hsum⟩ := ih (fun i hi => hf i (mem_insert_of_mem hi))
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]
      fun_prop
    · simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add (hfa.intervalIntegrable 0 1) (hfs.intervalIntegrable 0 1), hsum]

private noncomputable def primeConv (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), primeWeight k * primeWeight (n - k)

private theorem primeConv_eq_circle_integral (n : ℕ) :
    ((primeConv n : ℝ) : ℂ) = ∫ t in (0 : ℝ)..1, GoldbachGRHApproximation.integrand n t := by
  have hexpand (t : ℝ) :
      GoldbachGRHApproximation.integrand n t =
        ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1),
          ((primeWeight k * primeWeight j : ℝ) : ℂ) *
            phase ((((k : ℤ) + (j : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
    unfold GoldbachGRHApproximation.integrand primeSum
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hph : phase ((k : ℝ) * t) * phase ((j : ℝ) * t) * phase (-(n : ℝ) * t) =
        phase ((((k : ℤ) + (j : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
      rw [← phase_add, ← phase_add]
      congr 1
      push_cast
      ring
    rw [← hph]
    push_cast
    ring
  simp_rw [hexpand]
  have hcont_inner (k : ℕ) :
      Continuous (fun t => ∑ j ∈ range (n + 1),
        ((primeWeight k * primeWeight j : ℝ) : ℂ) *
          phase ((((k : ℤ) + (j : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) := by
    unfold phase
    fun_prop
  rw [intervalIntegral_finset_sum (range (n + 1)) _ (fun k _ => hcont_inner k)]
  unfold primeConv
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hcont_term (j : ℕ) :
      Continuous (fun t => ((primeWeight k * primeWeight j : ℝ) : ℂ) *
        phase ((((k : ℤ) + (j : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) := by
    unfold phase
    fun_prop
  rw [intervalIntegral_finset_sum (range (n + 1)) _ (fun j _ => hcont_term j)]
  simp_rw [intervalIntegral.integral_const_mul, integral_phase_int]
  rw [Finset.sum_eq_single (n - k)]
  · have hzero : (k : ℤ) + ((n - k : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
    rw [ite_eq_left hzero, mul_one]
  · intro j _ hj
    have hne : (k : ℤ) + (j : ℤ) - (n : ℤ) ≠ 0 := by omega
    rw [ite_eq_right hne, mul_zero]
  · intro hnot
    exact (hnot (mem_range.mpr (by omega))).elim

private theorem minor_eq_primeConv_sub_major (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (cap n (narrow n) (narrow n))ᶜ.indicator
        (GoldbachGRHApproximation.integrand n) t).re =
      primeConv n -
        (∫ t in (0 : ℝ)..1, (cap n (narrow n) (narrow n)).indicator
          (GoldbachGRHApproximation.integrand n) t).re := by
  let A := cap n (narrow n) (narrow n)
  let F := GoldbachGRHApproximation.integrand n
  have hF : Continuous F := by
    unfold F GoldbachGRHApproximation.integrand primeSum phase
    fun_prop
  have hmA : MeasurableSet A := GoldbachGRHArcs.measurable_cap n (narrow n) (narrow n)
  have hintA : IntervalIntegrable (A.indicator F) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact ((hF.intervalIntegrable 0 1).1).indicator hmA
  have hintAc : IntervalIntegrable (Aᶜ.indicator F) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact ((hF.intervalIntegrable 0 1).1).indicator hmA.compl
  have hadd : (∫ t in (0 : ℝ)..1, A.indicator F t) + (∫ t in (0 : ℝ)..1, Aᶜ.indicator F t) =
      ∫ t in (0 : ℝ)..1, F t := by
    rw [← intervalIntegral.integral_add hintA hintAc]
    refine intervalIntegral.integral_congr fun t _ => ?_
    by_cases ht : t ∈ A <;> simp [ht]
  have hre := congrArg Complex.re hadd
  rw [Complex.add_re, ← primeConv_eq_circle_integral n, Complex.ofReal_re] at hre
  linarith

private noncomputable def arcCell (n : ℕ) (i : ℕ × ℕ) : Set ℝ :=
  arc n (narrow n) i ∩ Set.Ioc 0 1

private theorem measurable_arcCell (n : ℕ) (i : ℕ × ℕ) : MeasurableSet (arcCell n i) :=
  (GoldbachGRHArcs.measurable_arc n (narrow n) i).inter measurableSet_Ioc

private theorem arcCell_disjoint {n : ℕ} (hbudget : 2 * narrow n * narrow n < n) :
    (↑(centers (narrow n)) : Set (ℕ × ℕ)).PairwiseDisjoint (arcCell n) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro t hti htj
  exact hij (GoldbachGRHArcs.common_arc_unique hbudget hi hj hti.1 htj.1)

private theorem arcCells_eq (n : ℕ) :
    (⋃ i ∈ centers (narrow n), arcCell n i) = cap n (narrow n) (narrow n) ∩ Set.Ioc 0 1 := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_inter_iff, arcCell, GoldbachGRHArcs.mem_cap, exists_prop]
  constructor
  · rintro ⟨i, hi, ha, hI⟩
    exact ⟨⟨i, hi, ha⟩, hI⟩
  · rintro ⟨⟨i, hi, ha⟩, hI⟩
    exact ⟨i, hi, ha, hI⟩

private theorem integrate_arcs_eq_sum {n : ℕ} (hbudget : 2 * narrow n * narrow n < n)
    (F : ℝ → ℂ) (hF : Continuous F) :
    (∫ t in (0 : ℝ)..1, (cap n (narrow n) (narrow n)).indicator F t) =
      ∑ i ∈ centers (narrow n), ∫ t in arcCell n i, F t := by
  have hm := GoldbachGRHArcs.measurable_cap n (narrow n) (narrow n)
  have hint : IntegrableOn F (Set.Ioc (0 : ℝ) 1) volume := (hF.intervalIntegrable 0 1).1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), setIntegral_indicator hm,
    Set.inter_comm, ← arcCells_eq n]
  exact integral_biUnion_finset (centers (narrow n)) (fun i _ => measurable_arcCell n i)
    (arcCell_disjoint hbudget) (fun i _ => hint.mono_set Set.inter_subset_right)

private noncomputable def signedFactor (n q a : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
    phase (-(n : ℝ) * center (q, a))

private theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  symm
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem model_square_eq (n q a : ℕ) (t : ℝ) :
    model n (q, a) t ^ 2 * phase (-(n : ℝ) * t) =
      signedFactor n q a * (↑(‖kernel n (t - center (q, a))‖ ^ 2) : ℂ) := by
  have hphase : -(n : ℝ) * t =
      -(n : ℝ) * center (q, a) + -(n : ℝ) * (t - center (q, a)) := by ring
  rw [← GoldbachGRHKernel.reflect n (t - center (q, a)), model, hphase, phase_add]
  unfold signedFactor
  ring

private theorem sum_signedFactor (n q : ℕ) :
    (∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), signedFactor n q a) =
      coefficient q n := by
  rw [coefficient, ram_one_eq_moebius, ram, map_sum, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold signedFactor
  congr 1
  have h : -(n : ℝ) * center (q, a) = -((n : ℝ) * a / q) := by
    simp only [center, ← mul_div_assoc, neg_mul, neg_div]
  rw [h, phase_neg]
  rfl

private noncomputable def majorModel (n : ℕ) : ℂ :=
  ∑ i ∈ centers (narrow n),
    ∫ t in arcCell n i, model n i t ^ 2 * phase (-(n : ℝ) * t)

private theorem majorModel_re {n : ℕ} (hQ1 : 1 ≤ narrow n) (hQn : narrow n ≤ n) :
    (majorModel n).re =
      ∑ q ∈ Icc 1 (narrow n), (coefficient q n).re * mass n (radius n (narrow n) q) := by
  have hC :
      majorModel n =
        ∑ q ∈ Icc 1 (narrow n), coefficient q n * ((mass n (radius n (narrow n) q) : ℝ) : ℂ) := by
    unfold majorModel
    rw [GoldbachGRHArcs.sum_centers_eq]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨hq1, _⟩ := mem_Icc.mp hq
    by_cases hqeq : q = 1
    · subst hqeq
      have hset : (range (1 + 1)).filter (fun a => Nat.Coprime a 1) = {0, 1} := by
        decide
      rw [hset, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      have hsf0 : signedFactor n 1 0 = 1 := by
        simp [signedFactor, center, phase]
      have hsf1 : signedFactor n 1 1 = 1 := by
        simp only [signedFactor, ArithmeticFunction.moebius_apply_one, Nat.totient_one,
          center, Int.cast_one, Nat.cast_one, div_one, one_pow, one_mul, mul_one]
        unfold phase
        have h : (((2 * Real.pi * -(n : ℝ) : ℝ) : ℂ) * Complex.I) =
            ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [h]
        exact Complex.exp_int_mul_two_pi_mul_I (-n)
      simp_rw [model_square_eq, MeasureTheory.integral_const_mul, integral_complex_ofReal]
      rw [hsf0, hsf1, one_mul, one_mul, GoldbachExplicitModeledMajor.coefficient_one, one_mul]
      have hr1 : radius n (narrow n) 1 ≤ 1 := by
        unfold radius
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        rw [Nat.cast_one, one_mul]
        exact (div_le_one hnR).mpr (by exact_mod_cast hQn)
      have hI0 := GoldbachGRHArcTransport.clipped_arc_integral_zero n (narrow n)
        (fun t : ℝ => ‖kernel n t‖ ^ 2) hr1
      have hI1 := GoldbachGRHArcTransport.clipped_arc_integral_one n (narrow n)
        (fun t : ℝ => ‖kernel n t‖ ^ 2) hr1
      change (((∫ t in arc n (narrow n) (1, 0) ∩ Set.Ioc 0 1,
          ‖kernel n (t - center (1, 0))‖ ^ 2) : ℝ) : ℂ) +
        (((∫ t in arc n (narrow n) (1, 1) ∩ Set.Ioc 0 1,
          ‖kernel n (t - center (1, 1))‖ ^ 2) : ℝ) : ℂ) = _
      rw [hI0, hI1, ← Complex.ofReal_add, add_comm]
      have hG : Continuous (fun t : ℝ => ‖kernel n t‖ ^ 2) := (kernel_continuous n).norm.pow 2
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hG.intervalIntegrable _ _) (hG.intervalIntegrable _ _)]
      rfl
    · have hq2 : 2 ≤ q := by omega
      have hf : ((range (q + 1)).filter (fun a => Nat.Coprime a q)) =
          (range q).filter (fun a => Nat.Coprime a q) := by
        ext a
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨haq, hcop⟩
          have hne : a ≠ q := by
            intro heq
            subst a
            have h : q = 1 := by simpa [Nat.Coprime] using hcop
            exact hqeq h
          exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp haq) hne, hcop⟩
        · rintro ⟨haq, hcop⟩
          exact ⟨haq.trans (Nat.lt_succ_self q), hcop⟩
      rw [hf, ← sum_signedFactor, Finset.sum_mul]
      refine sum_congr rfl fun a ha => ?_
      obtain ⟨haq, hcop⟩ := mem_filter.mp ha
      simp_rw [model_square_eq]
      rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]
      obtain ⟨hQl, hQr⟩ := GoldbachGRHArcTransport.arc_interior_bounds hQn hq2 (mem_range.mp haq).le hcop
      dsimp only [arcCell]
      rw [GoldbachGRHArcTransport.clipped_arc_integral_of_interior n (narrow n) (q, a)
        (fun t : ℝ => ‖kernel n t‖ ^ 2) hQl hQr]
      rfl
  rw [hC, Complex.re_sum]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem arcCell_l2_le (n : ℕ) (i : ℕ × ℕ) (G : ℝ → ℝ) (hG : Continuous G)
    (hG0 : ∀ t, 0 ≤ G t) :
    (∫ t in arcCell n i, G (t - center i)) ≤
      ∫ t in (-(radius n (narrow n) i.1))..(radius n (narrow n) i.1), G t := by
  have h1 : (∫ t in arc n (narrow n) i, G (t - center i)) =
      ∫ t in (-(radius n (narrow n) i.1))..(radius n (narrow n) i.1), G t := by
    rw [GoldbachGRHArcs.arc_eq_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by
        have hr : 0 ≤ radius n (narrow n) i.1 := by unfold radius; positivity
        linarith)]
    have hs := intervalIntegral.integral_comp_sub_right (f := G)
      (a := center i - radius n (narrow n) i.1) (b := center i + radius n (narrow n) i.1) (center i)
    rw [hs]
    simp [sub_sub_cancel_left, add_sub_cancel_left]
  rw [← h1]
  apply setIntegral_mono_set
  · rw [GoldbachGRHArcs.arc_eq_Icc, integrableOn_Icc_iff_integrableOn_Ioc]
    exact ((hG.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _).1
  · exact Filter.Eventually.of_forall fun t => hG0 (t - center i)
  · exact (Set.inter_subset_left : arcCell n i ⊆ arc n (narrow n) i).eventuallySubset

private theorem eventual_major_cell_l2 (hGRH : Goldbach.GRH) :
    ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ centers (narrow n),
          ∫ t in arcCell n i, ‖primeSum n t - model n i t‖ ^ 2) ≤
        (n : ℝ) ^ (5 / 6 : ℝ) := by
  obtain ⟨C, hC, hfreq⟩ := GoldbachGRHAnalytic.per_denominator_energy hGRH
  have hC1 : 0 < 6 * C := by positivity
  filter_upwards [GoldbachGRHBudget.eventual_geometry,
    GoldbachGRHBudget.eventually_wide_energy (6 * C) hC1] with n hgeo hlarge
  obtain ⟨hn, hQ, hQU, hUn, hHn, _⟩ := hgeo
  have hUH := GoldbachGRHBudget.width_ge_cutoff n hQ
  have hQH : narrow n ≤ width n := hQU.trans hUH
  have hQn : narrow n ≤ n := hQU.trans hUn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hQnR : 24 * (narrow n : ℝ) ≤ (n : ℝ) := by
    have : 24 * narrow n ≤ n := (Nat.mul_le_mul_left 24 hQH).trans hHn
    exact_mod_cast this
  have hlog : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have ht := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hnR
    linarith [Real.log_two_gt_d9]
  let L := Real.log (n : ℝ)
  let D (i : ℕ × ℕ) := ∫ t in arcCell n i, ‖primeSum n t - model n i t‖ ^ 2
  have hq (q : ℕ) (hq : q ∈ Icc 1 (narrow n)) :
      (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), D (q, a)) ≤
        2 * C * (narrow n : ℝ) ^ 2 / (q : ℝ) * L ^ 4 := by
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    let : NeZero q := ⟨(show 0 < q by omega).ne'⟩
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqpos : 0 < (q : ℝ) := by linarith
    let r := radius n (narrow n) q
    have hr : 0 < r := by
      unfold r radius
      have : (0 : ℝ) < (narrow n : ℝ) := by exact_mod_cast hQ
      positivity
    have hr1 : r ≤ 1 / 24 := by
      apply (div_le_iff₀ (by positivity : 0 < (q : ℝ) * (n : ℝ))).2
      have hqn := mul_le_mul_of_nonneg_right hqR hnpos.le
      nlinarith only [hqn, hQnR]
    have hr2 : 1 ≤ ((n + 1 : ℕ) : ℝ) * r := by
      have hqQ' : (q : ℝ) ≤ (narrow n : ℝ) := by exact_mod_cast hqQ
      have hprod := mul_le_mul_of_nonneg_right hqQ' hnpos.le
      have hnon : 0 ≤ (narrow n : ℝ) := by positivity
      dsimp only [r, radius]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by positivity : 0 < (q : ℝ) * (n : ℝ))).2
      push_cast
      nlinarith only [hprod, hnon]
    let E (a : ZMod q) := ∫ β in (-r)..r, ‖poly (n + 1) (errorCoeff a) β‖ ^ 2
    have hE (a : ZMod q) : 0 ≤ E a :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)
    have hcell (a : ℕ) (ha : a ∈ (range (q + 1)).filter (fun a => a.Coprime q)) :
        D (q, a) ≤ E (a : ZMod q) := by
      have hunit := (ZMod.isUnit_iff_coprime a q).2 (Finset.mem_filter.mp ha).2
      let G (β : ℝ) := ‖poly (n + 1) (errorCoeff (a : ZMod q)) β‖ ^ 2
      have hGc : Continuous G := by unfold G poly phase; fun_prop
      have hG0 (t : ℝ) : 0 ≤ G t := by unfold G; positivity
      have ht (t : ℝ) : G (t - center (q, a)) = ‖primeSum n t - model n (q, a) t‖ ^ 2 := by
        unfold G
        rw [shifted_error_eq, additiveModel_eq_moebius _ hunit]
        unfold model
        change ‖primeSum n ((a : ℝ) / q + (t - center (q, a))) -
            (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) *
              kernel n (t - center (q, a))‖ ^ 2 =
          ‖primeSum n t -
            (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) *
              kernel n (t - center (q, a))‖ ^ 2
        have ha' : ((a : ℝ) / q) + (t - center (q, a)) = t := by unfold center; ring
        rw [ha']
      have hc := arcCell_l2_le n (q, a) G hGc hG0
      simpa only [ht, D, G, E, r] using hc
    calc
      _ ≤ ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), E (a : ZMod q) :=
        Finset.sum_le_sum hcell
      _ ≤ 2 * (∑ a : ZMod q, E a) := GoldbachGRHArcs.sum_numerators_le_real q E hE
      _ ≤ 2 * (C * (narrow n : ℝ) ^ 2 / (q : ℝ) * L ^ 4) :=
        mul_le_mul_of_nonneg_left (hfreq n q (narrow n) hn (hqQ.trans hQn) hr hr1 hr2) (by norm_num)
      _ = _ := by ring
  have hlogQ : Real.log (narrow n : ℝ) ≤ L := Real.log_le_log
    (by exact_mod_cast hQ) (by exact_mod_cast hQn)
  have hhar : (∑ q ∈ Icc 1 (narrow n), 1 / (q : ℝ)) ≤ 3 * L := by
    have ht := GoldbachGRHBudget.harmonic_le (narrow n)
    change (1 / 2 : ℝ) ≤ L at hlog
    linarith
  have hscale : 0 ≤ 2 * C * (narrow n : ℝ) ^ 2 * L ^ 4 := by dsimp [L]; positivity
  have hQHsq : (narrow n : ℝ) ^ 2 ≤ (width n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hQH) 2
  calc
    (∑ i ∈ centers (narrow n), D i)
      = ∑ q ∈ Icc 1 (narrow n), ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), D (q, a) :=
        GoldbachGRHArcs.sum_centers_eq (narrow n) D
    _ ≤ ∑ q ∈ Icc 1 (narrow n), 2 * C * (narrow n : ℝ) ^ 2 / (q : ℝ) * L ^ 4 :=
        Finset.sum_le_sum hq
    _ = (2 * C * (narrow n : ℝ) ^ 2 * L ^ 4) * (∑ q ∈ Icc 1 (narrow n), 1 / (q : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
    _ ≤ (2 * C * (narrow n : ℝ) ^ 2 * L ^ 4) * (3 * L) :=
        mul_le_mul_of_nonneg_left hhar hscale
    _ = (6 * C) * (narrow n : ℝ) ^ 2 * L ^ 5 := by ring
    _ ≤ (6 * C) * (width n : ℝ) ^ 2 * L ^ 5 := by
        have hL0 : 0 ≤ L ^ 5 := by dsimp [L]; positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQHsq (by positivity)) hL0
    _ ≤ _ := hlarge

private theorem eventual_major_error (hGRH : Goldbach.GRH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖(∫ t in (0 : ℝ)..1, (cap n (narrow n) (narrow n)).indicator
          (GoldbachGRHApproximation.integrand n) t) - majorModel n‖ ≤ ε * (n : ℝ) := by
  filter_upwards [GoldbachGRHBudget.eventual_geometry, eventual_major_cell_l2 hGRH,
    GoldbachGRHYoungBudget.eventually_young_budget ε hε] with n hgeo hErr hYoung
  obtain ⟨hn, hQ, hQU, _, _, hbudget⟩ := hgeo
  obtain ⟨hη, hYoung⟩ := hYoung
  have hQH : narrow n ≤ width n := hQU.trans (GoldbachGRHBudget.width_ge_cutoff n hQ)
  have hQbudget : 2 * narrow n * narrow n < n :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hQH) hQU) hbudget
  let η := (n : ℝ) ^ (-1 / 12 : ℝ)
  let osc (t : ℝ) := phase (-(n : ℝ) * t)
  have hOsc : Continuous osc := by unfold osc phase; fun_prop
  have hS : Continuous (primeSum n) := by unfold primeSum phase; fun_prop
  have hF : Continuous (GoldbachGRHApproximation.integrand n) := (hS.pow 2).mul hOsc
  rw [integrate_arcs_eq_sum hQbudget _ hF, majorModel, ← Finset.sum_sub_distrib]
  have hsplit (i : ℕ × ℕ) :
      (∫ t in arcCell n i, GoldbachGRHApproximation.integrand n t) -
        (∫ t in arcCell n i, model n i t ^ 2 * osc t) =
      ∫ t in arcCell n i, (primeSum n t ^ 2 - model n i t ^ 2) * osc t := by
    have hpart : arcCell n i ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_right
    have h1 : IntegrableOn (GoldbachGRHApproximation.integrand n) (arcCell n i) volume :=
      (hF.intervalIntegrable 0 1).1.mono_set hpart
    have hm : Continuous (fun t => model n i t ^ 2 * osc t) :=
      ((model_continuous n i).pow 2).mul hOsc
    have h2 : IntegrableOn (fun t => model n i t ^ 2 * osc t) (arcCell n i) volume :=
      (hm.intervalIntegrable 0 1).1.mono_set hpart
    rw [← integral_sub h1 h2]
    simp [GoldbachGRHApproximation.integrand, osc, sub_mul]
  dsimp only [osc] at hsplit
  simp_rw [hsplit]
  apply (norm_sum_le _ _).trans
  apply (GoldbachGRHWindowEnergy.sum_setIntegral_square_difference_le
    (centers (narrow n)) (arcCell n)
    (fun i _ => measurable_arcCell n i)
    (fun _ _ => Set.inter_subset_right) (arcCell_disjoint hQbudget)
    (primeSum n) (model n) osc hS (fun i _ => model_continuous n i) hOsc
    (fun t => le_of_eq (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (-(n : ℝ) * t)))) hη).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hErr (by positivity : 0 ≤ 1 + 1 / η))
    (mul_le_mul_of_nonneg_left (GoldbachGRHAnalytic.prime_sum_energy_le n hn) hη.le)).trans
  simpa only [η, mul_assoc] using hYoung

private theorem eventually_narrow_ge (m : ℕ) : ∀ᶠ n : ℕ in atTop, m ≤ narrow n := by
  filter_upwards [eventually_ge_atTop (2 ^ m : ℕ)] with n hn
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) (hn.trans (by omega : n ≤ n + 2))
  have h1 : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by decide) (by omega)
  have h2 := Nat.mul_le_mul_left (Nat.log 2 (n + 2)) h1
  exact h.trans (by simpa [narrow, pow_two] using h2)

private theorem normalized_loss (n T q : ℕ) (hn : 0 < n) (hT : 0 < T) (hbudget : 24 * T ≤ n) :
    0 ≤ ((n : ℝ) + 1) / (n : ℝ) - GoldbachGRHConcreteFloor.normalized n T q ∧
      ((n : ℝ) + 1) / (n : ℝ) - GoldbachGRHConcreteFloor.normalized n T q ≤
        (max 1 q : ℕ) / (2 * (T : ℝ)) := by
  let r := radius n T (max 1 q)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT
  have hqR : (1 : ℝ) ≤ (max 1 q : ℕ) := by exact_mod_cast le_max_left 1 q
  have hqpos : (0 : ℝ) < ((max 1 q : ℕ) : ℝ) := by linarith
  have hbn : 24 * (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbudget
  have hqp := mul_le_mul_of_nonneg_right hqR hnR.le
  have hr : 0 < r := by unfold r radius; positivity
  have hr' : r ≤ 1 / 2 := by
    apply (div_le_iff₀ (mul_pos hqpos hnR)).2
    nlinarith only [hqp, hbn, hTR]
  have hmass := GoldbachGRHKernel.mass_loss n hr hr'
  change 0 ≤ ((n : ℝ) + 1) / (n : ℝ) - mass n r / (n : ℝ) ∧
    ((n : ℝ) + 1) / (n : ℝ) - mass n r / (n : ℝ) ≤ _
  rw [← sub_div]
  constructor
  · exact div_nonneg hmass.1 hnR.le
  · calc
      _ ≤ (1 / (2 * r)) / (n : ℝ) := div_le_div_of_nonneg_right hmass.2 hnR.le
      _ = _ := by
        unfold r radius
        field_simp [hnR.ne', hqpos.ne', hTR.ne']

private theorem eventually_major_upper (hGRH : Goldbach.GRH) :
    ∀ᶠ n : ℕ in atTop, Even n →
      (∫ t in (0 : ℝ)..1, (cap n (narrow n) (narrow n)).indicator
          (GoldbachGRHApproximation.integrand n) t).re ≤
        (∑ q ∈ Icc 1 (narrow n), (coefficient q n).re) * (n : ℝ) + (1 / 4 : ℝ) * (n : ℝ) := by
  obtain ⟨Q₀, hQ₀⟩ := GoldbachGRHSignedModel.harmonic_tapered_prefix_floor (1 / 16) (by norm_num)
  have hUn : ∀ᶠ n : ℕ in atTop,
      BandTail.universal * (narrow n : ℝ) ≤ (1 / 16 : ℝ) * (n : ℝ) := by
    have h1 := ((isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)).bound
      (show (0 : ℝ) < 1 / (64 * (|BandTail.universal| + 1)) by positivity))
    filter_upwards [eventually_ge_atTop (4 : ℕ), tendsto_natCast_atTop_atTop.eventually h1] with n hn4 hlog
    have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnl : (Nat.log 2 (n + 2) : ℝ) ≤ 2 * Real.log (2 * (n : ℝ)) := by
      have hpow : ((2 : ℝ) ^ (Nat.log 2 (n + 2) : ℕ)) ≤ ((n + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
      have h2n : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
      have hlp := Real.log_le_log (by positivity) (hpow.trans h2n)
      rw [Real.log_pow] at hlp
      have : (Nat.log 2 (n + 2) : ℝ) * (1 / 2) ≤ Real.log (2 * (n : ℝ)) :=
        (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)).trans hlp
      linarith
    have hlog2n : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) hnpos.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ n)]
    have hQle : (narrow n : ℝ) ≤ 16 * (Real.log (n : ℝ)) ^ 2 := by
      unfold narrow
      push_cast
      have h0 : (0 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := Nat.cast_nonneg _
      have h4 : (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log (n : ℝ) := by linarith
      have hsq := pow_le_pow_left₀ h0 h4 2
      linarith
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n)),
      ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] at hlog
    have hlogsq : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (64 * (|BandTail.universal| + 1)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
      rw [mul_pow, Real.sq_sqrt hnpos.le] at hsq
      have heq : (1 / (64 * (|BandTail.universal| + 1))) ^ 2 * (n : ℝ) =
          (n : ℝ) / (64 * (|BandTail.universal| + 1)) ^ 2 := by
        rw [one_div, inv_pow, inv_mul_eq_div]
      linarith
    have hUpos : 0 < |BandTail.universal| + 1 := by positivity
    have hle1 : BandTail.universal ≤ |BandTail.universal| + 1 := by linarith [le_abs_self BandTail.universal]
    calc
      BandTail.universal * (narrow n : ℝ) ≤ (|BandTail.universal| + 1) * (16 * (Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul hle1 hQle (Nat.cast_nonneg _) hUpos.le
      _ ≤ (|BandTail.universal| + 1) * (16 * ((n : ℝ) / (64 * (|BandTail.universal| + 1)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogsq (by norm_num)) hUpos.le
      _ = (n : ℝ) / (256 * (|BandTail.universal| + 1)) := by field_simp; ring
      _ ≤ (1 / 16 : ℝ) * (n : ℝ) := by
        have h256 : (16 : ℝ) ≤ 256 * (|BandTail.universal| + 1) := by
          have := abs_nonneg BandTail.universal
          linarith
        rw [div_le_iff₀ (by positivity)]
        nlinarith
  filter_upwards [GoldbachGRHBudget.eventual_geometry, eventual_major_error hGRH (1 / 16) (by norm_num),
    eventually_narrow_ge Q₀, hUn] with n hgeo hErr hQQ hUsmall
  intro hEven
  obtain ⟨hn, hQ, hQU, hUn', hHn, _⟩ := hgeo
  let Q := narrow n
  let full := ((n : ℝ) + 1) / (n : ℝ)
  let w (q : ℕ) := full - GoldbachGRHConcreteFloor.normalized n Q q
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hUH : cutoff n ≤ width n := GoldbachGRHBudget.width_ge_cutoff n hQ
  have hQbudget : 24 * Q ≤ n := (Nat.mul_le_mul_left 24 (hQU.trans hUH)).trans hHn
  have hQn : Q ≤ n := hQU.trans hUn'
  have hw_nonneg : ∀ q, 0 ≤ w q := fun q => (normalized_loss n Q q hn0 hQ hQbudget).1
  have hw_mono : Monotone w := by
    intro q r hqr
    apply sub_le_sub_left
    unfold GoldbachGRHConcreteFloor.normalized
    apply div_le_div_of_nonneg_right _ hnR.le
    apply GoldbachGRHKernel.mass_mono
    · unfold radius; positivity
    · unfold radius
      apply div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by exact_mod_cast (show 0 < max 1 q by omega)) hnR)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast max_le_max (le_refl 1) hqr) hnR.le
  have hw_cap : w Q ≤ 2 := by
    have hfull : full ≤ 2 := (div_le_iff₀ hnR).2 (by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      linarith)
    have hnon : 0 ≤ GoldbachGRHConcreteFloor.normalized n Q Q := by
      unfold GoldbachGRHConcreteFloor.normalized
      apply div_nonneg _ hnR.le
      exact GoldbachGRHKernel.mass_nonneg _ (by unfold radius; positivity)
    dsimp [w]
    linarith
  have hw_lin : ∀ q ∈ Icc 1 Q, w q ≤ (q : ℝ) / (Q : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have h2 := (normalized_loss n Q q hn0 hQ hQbudget).2
    rw [max_eq_right hq1] at h2
    have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have hqR : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    calc
      w q ≤ (q : ℝ) / (2 * (Q : ℝ)) := h2
      _ ≤ (q : ℝ) / (Q : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hQR]
        nlinarith
  have htaper := hQ₀ Q hQQ n hEven w hw_mono hw_nonneg hw_cap hw_lin
  have htaper' : -(1 / 16 : ℝ) ≤ ∑ q ∈ Icc 1 Q, (coefficient q n).re * w q := by
    refine htaper.trans (le_of_eq (sum_congr rfl fun q hq => ?_))
    have hqpos : 0 < q := (mem_Icc.mp hq).1
    rw [GoldbachGRHSignedModel.coefficient_re_eq n q hqpos]
  have hmod_le :
      (majorModel n).re ≤
        ((n : ℝ) + 1) * (∑ q ∈ Icc 1 Q, (coefficient q n).re) + (1 / 16 : ℝ) * (n : ℝ) := by
    rw [majorModel_re hQ hQn]
    have hsum_eq :
        (∑ q ∈ Icc 1 Q, (coefficient q n).re * w q) * (n : ℝ) =
          ((n : ℝ) + 1) * (∑ q ∈ Icc 1 Q, (coefficient q n).re) -
            ∑ q ∈ Icc 1 Q, (coefficient q n).re * mass n (radius n Q q) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      simp only [w, full, GoldbachGRHConcreteFloor.normalized, max_eq_right hq1]
      field_simp [hnR.ne']
    have hmul := mul_le_mul_of_nonneg_right htaper' hnR.le
    rw [hsum_eq] at hmul
    linarith
  have hsum_abs : (∑ q ∈ Icc 1 Q, (coefficient q n).re) ≤ (1 / 16 : ℝ) * (n : ℝ) := by
    have h1 : (∑ q ∈ Icc 1 Q, (coefficient q n).re) ≤ ∑ q ∈ Icc 1 Q, |BandTail.F n q| := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      rw [GoldbachGRHSignedModel.coefficient_re_eq n q hq1]
      exact (div_le_self (abs_nonneg _) hqR).trans' (div_le_div_of_nonneg_right (le_abs_self _) (by linarith))
    exact h1.trans ((GoldbachGRHSignedModel.absolute_prefix_le n Q).trans hUsmall)
  have herr_re : (∫ t in (0 : ℝ)..1, (cap n Q Q).indicator
      (GoldbachGRHApproximation.integrand n) t).re - (majorModel n).re ≤ (1 / 16 : ℝ) * (n : ℝ) := by
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hErr)).2
    rwa [Complex.sub_re] at h1
  linarith

private theorem truncatedSingular_eq_sum_coeff (n P : ℕ) :
    truncatedSingular n P = ∑ q ∈ Icc 1 P, (coefficient q n).re := by
  have hsf : (∑ q ∈ Icc 1 P, (coefficient q n).re) =
      ∑ q ∈ (Icc 1 P).filter Squarefree, (coefficient q n).re := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    have hqpos : 0 < q := (mem_Icc.mp hq).1
    have hns : ¬Squarefree q := fun hs => hnot (mem_filter.mpr ⟨hq, hs⟩)
    rw [GoldbachExplicitModeledMajor.coefficient_not_squarefree n hqpos hns]
    simp
  rw [hsf, truncatedSingular, ← Finset.sum_filter]
  refine Finset.sum_bij (fun s _ => modulusOf s) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hsP, hmod⟩ := mem_filter.mp hs
    have hsPr : ∀ p ∈ s, p.Prime := fun p hp =>
      (mem_filter.mp ((mem_powerset.mp hsP) hp)).2
    have hpos : 1 ≤ modulusOf s :=
      Finset.one_le_prod fun p hp => (hsPr p hp).one_lt.le
    have hsfq : Squarefree (modulusOf s) := by
      unfold modulusOf
      have hpf : (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hsPr
      rw [← hpf]
      exact Nat.squarefree_prod_primeFactors _
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hmod⟩, hsfq⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hs₁Pr : ∀ p ∈ s₁, p.Prime := fun p hp =>
      (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs₁).1) hp)).2
    have hs₂Pr : ∀ p ∈ s₂, p.Prime := fun p hp =>
      (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs₂).1) hp)).2
    have h1 := Nat.primeFactors_prod hs₁Pr
    have h2 := Nat.primeFactors_prod hs₂Pr
    change ∏ p ∈ s₁, p = ∏ p ∈ s₂, p at heq
    rw [← h1, ← h2, heq]
  · intro q hq
    obtain ⟨hqIcc, hsfq⟩ := mem_filter.mp hq
    obtain ⟨hq1, hqP⟩ := mem_Icc.mp hqIcc
    refine ⟨q.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hsfq⟩
    rw [mem_filter, mem_powerset]
    refine ⟨?_, ?_⟩
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      have hpq : p ≤ q := Nat.le_of_dvd (by omega) hdvd
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hpq.trans hqP)), hpr⟩
    · unfold modulusOf
      rw [Nat.prod_primeFactors_of_squarefree hsfq]
      exact hqP
  · intro s hs
    have hsPr : ∀ p ∈ s, p.Prime := fun p hp =>
      (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs).1) hp)).2
    unfold modulusOf localProduct
    rw [GoldbachExplicitModeledMajor.coefficient_prime_product n s hsPr, Complex.ofReal_re]
    refine Finset.prod_congr rfl fun p _ => ?_
    unfold localTerm localCoefficient
    by_cases hd : p ∣ n <;> simp [hd, neg_div]

private theorem mangoldtConvolution_sub_primeConv_eventually :
    ∀ᶠ n : ℕ in atTop, mangoldtConvolution n - primeConv n ≤ (1 / 16 : ℝ) * (n : ℝ) := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A := max K 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL := (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)).bound
    (div_pos (show (0 : ℝ) < 1 / 16 by norm_num) (mul_pos (by norm_num : (0 : ℝ) < 2) hA))
  filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_natCast_atTop_atTop.eventually hL] with n hn2 hlog
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  let nonprime (k : ℕ) : ℝ := if k.Prime then 0 else vonMangoldt k
  have hnp_sum : ∑ k ∈ range (n + 1), nonprime k = Chebyshev.psi n - Chebyshev.theta n := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
    have hset : range (n + 1) = insert 0 (Ioc 0 n) := by ext k; simp
    rw [hset, sum_insert (by simp)]
    simp only [nonprime, Nat.not_prime_zero, ite_false, ArithmeticFunction.map_zero, zero_add]
    refine sum_congr rfl fun k _ => by by_cases h : k.Prime <;> simp [h]
  have hlog_le : ∀ k : ℕ, k ≤ n → vonMangoldt k ≤ Real.log (n : ℝ) := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using hlogn
    exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk0)
      (by exact_mod_cast hk))
  have hdiff : mangoldtConvolution n - primeConv n ≤
      2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log (n : ℝ) := by
    unfold mangoldtConvolution primeConv
    rw [← Finset.sum_sub_distrib]
    have hpt (k : ℕ) (hk : k ∈ range (n + 1)) :
        vonMangoldt k * vonMangoldt (n - k) - primeWeight k * primeWeight (n - k) ≤
          nonprime k * Real.log (n : ℝ) + nonprime (n - k) * Real.log (n : ℝ) := by
      have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      have hnp0 (j : ℕ) : 0 ≤ nonprime j := by unfold nonprime; split <;> simp [vonMangoldt_nonneg]
      by_cases hp : k.Prime
      · by_cases hq : (n - k).Prime
        · simp only [primeWeight, hp, hq, ite_true, vonMangoldt_apply_prime hp,
            vonMangoldt_apply_prime hq, sub_self, nonprime, ite_true, zero_mul, add_zero, le_refl]
        · simp only [primeWeight, hp, hq, ite_true, ite_false, mul_zero, sub_zero,
            nonprime, zero_mul, zero_add]
          rw [mul_comm (vonMangoldt k)]
          exact mul_le_mul_of_nonneg_left (hlog_le k hkn) vonMangoldt_nonneg
      · simp only [primeWeight, hp, ite_false, zero_mul, sub_zero, nonprime]
        exact (mul_le_mul_of_nonneg_left (hlog_le (n - k) (Nat.sub_le n k)) vonMangoldt_nonneg).trans
          (le_add_of_nonneg_right (mul_nonneg (hnp0 (n - k)) hlogn))
    have href : (∑ k ∈ range (n + 1), nonprime (n - k)) = ∑ k ∈ range (n + 1), nonprime k := by
      simpa using Finset.sum_range_reflect nonprime (n + 1)
    calc
      _ ≤ ∑ k ∈ range (n + 1), (nonprime k * Real.log (n : ℝ) + nonprime (n - k) * Real.log (n : ℝ)) :=
        Finset.sum_le_sum hpt
      _ = 2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log (n : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, href, hnp_sum]
        ring
  simp only [Real.norm_eq_abs, abs_of_nonneg hlogn,
    ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] at hlog
  have hpow := (hK n).trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.sqrt_nonneg _))
  calc
    mangoldtConvolution n - primeConv n
      ≤ 2 * (Chebyshev.psi n - Chebyshev.theta n) * Real.log (n : ℝ) := hdiff
    _ ≤ 2 * (A * Real.sqrt n) * ((1 / 16 : ℝ) / (2 * A) * Real.sqrt n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hlog hlogn (by positivity)
    _ = (1 / 16 : ℝ) * (n : ℝ) := by
      rw [show 2 * (A * Real.sqrt n) * ((1 / 16 : ℝ) / (2 * A) * Real.sqrt n) =
        (1 / 16 : ℝ) * (Real.sqrt n) ^ 2 by field_simp, Real.sq_sqrt (by linarith)]

private theorem eventually_narrow_pow4_le :
    ∀ᶠ n : ℕ in atTop, (narrow n : ℝ) ^ 4 ≤ (n : ℝ) := by
  have h1 := (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 8) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [eventually_ge_atTop (4 : ℕ), tendsto_natCast_atTop_atTop.eventually h1] with n hn4 hlog
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnl : (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have hpow : ((2 : ℝ) ^ (Nat.log 2 (n + 2) : ℕ)) ≤ ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
    have h2n : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith
    have hlp := Real.log_le_log (by positivity) (hpow.trans h2n)
    rw [Real.log_pow] at hlp
    have hlog2n : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) hnpos.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ n)]
    have : (Nat.log 2 (n + 2) : ℝ) * (1 / 2) ≤ 2 * Real.log (n : ℝ) :=
      ((mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)).trans hlp).trans hlog2n
    linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n)),
    abs_of_nonneg (Real.rpow_nonneg hnpos.le _)] at hlog
  have hnl' : (Nat.log 2 (n + 2) : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by linarith
  have hQ : (narrow n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    unfold narrow
    push_cast
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hnl' 2
    calc
      (Nat.log 2 (n + 2) : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := hsq
      _ = (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
        norm_num
  calc
    (narrow n : ℝ) ^ 4 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 4
    _ = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
      norm_num

end GoldbachAdaptiveMinorTail

theorem Conjectures.Goldbach.AdaptiveMinorNegativeTail :
    let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0;
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I);
    let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t));
    let Q := fun n : ℕ => (Nat.log 2 (n+2))^2;
    let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t);
    let A := fun (n : ℕ) (r : ℕ → ℕ → ℝ) => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ r q a * (Q n:ℝ)/((q:ℝ)*(n:ℝ))};
    let T := fun (n : ℕ) (r : ℕ → ℕ → ℝ) => (intervalIntegral (fun t => (A n r)ᶜ.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re;
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X ≥ N, ∃ D : Finset ℕ, (D.card:ℝ) ≤ C*(X:ℝ)^((4:ℝ)/7) ∧
      ∀ n ∈ Finset.Icc X (2*X), Even n → n ∉ D →
        ∃ r : ℕ → ℕ → ℝ, (∀ q a, (1/2:ℝ) ≤ r q a ∧ r q a ≤ 2) ∧ -(3/4:ℝ)*(n:ℝ) ≤ T n r := by
  dsimp only
  classical
  have hη : (0 : ℝ) < (1 / 14 : ℝ) / 3 := by positivity
  obtain ⟨L, hL, Hloc⟩ := GoldbachDensity.rational_arc_error LFunction_eq_zero_re hη
  obtain ⟨B, hB, Hminor⟩ := GoldbachDensity.minor_profile_bound hη
  obtain ⟨D0, hD0, Henergy⟩ := GoldbachDensity.combined_arc_energy hη
  obtain ⟨Aerr, hAerr, Herr⟩ := GoldbachDensity.majorArcCoefficient_error (show (0 : ℝ) < 1 / 16 by norm_num)
  obtain ⟨K₀, hK₀⟩ := GoldbachGRHSignedModel.harmonic_suffix_floor (1 / 8) (by norm_num)
  obtain ⟨P₁, hP₁⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (Filter.eventually_ge_atTop (128 * Aerr * Real.exp 1)))
  let P₀ := max 2 P₁
  obtain ⟨X₀, _, Hcut⟩ := GoldbachDensity.exists_arc_cutoffs P₀
  have hEv := ((GoldbachAdaptiveMinorTail.eventually_major_upper LFunction_eq_zero_re).and
    (GoldbachAdaptiveMinorTail.mangoldtConvolution_sub_primeConv_eventually.and
      ((GoldbachAdaptiveMinorTail.eventually_narrow_ge K₀).and
        GoldbachAdaptiveMinorTail.eventually_narrow_pow4_le)))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hEv
  let Acoeff := (L + B) ^ 2 * D0
  let thresh : ℝ := (1 / 16 : ℝ) * Real.exp (-1)
  have hthresh : 0 < thresh := by dsimp [thresh]; positivity
  let C : ℝ := Acoeff * (2 : ℝ) ^ (2 + (4 : ℝ) / 7) / thresh ^ 2
  have hC : 0 < C := by dsimp [C, Acoeff]; positivity
  refine ⟨C, hC, max N₁ (max 256 (⌈X₀⌉₊)), ?_⟩
  intro X hX
  have hXN1 : N₁ ≤ X := (le_max_left _ _).trans hX
  have hX256 : 256 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXX0 : X₀ ≤ (X : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hX))
  let Y : ℕ := 2 * X
  have hY256 : (256 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 256 ≤ Y by omega)
  have hYX0 : X₀ ≤ (Y : ℝ) := hXX0.trans (by exact_mod_cast (show X ≤ Y by omega))
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by linarith
  have hYp : 0 < (Y : ℝ) := by linarith
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  obtain ⟨M, Qbig, hPQ, hQ, hQM, hMs, hs, hdir, hwidth, hpow, hsize⟩ := Hcut Y hYX0
  have hQY : (Qbig : ℝ) ≤ (Y : ℝ) :=
    ((Nat.cast_le.mpr hQM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr hY1))
  let F := GoldbachDensityCircle.positiveFrequencySeries (GoldbachDensityCircle.mangoldtWeight Y)
  let V := GoldbachDensityCircle.arcModel Y (Qbig : ℝ) Qbig (GoldbachDensity.majorProfile Y)
  let modC (n : ℕ) := fourierCoeff (fun t => (V t) ^ 2) (n : ℤ)
  have hmean :
      ∑ n ∈ Finset.range (Y + 1),
        ‖((Real.exp (-(n : ℝ) / (Y : ℝ)) * GoldbachDensityTransfer.mangoldtConvolution n : ℝ) : ℂ) -
          modC n‖ ^ 2 ≤
      Acoeff * (Y : ℝ) ^ (2 + (4 : ℝ) / 7) := by
    let S := (Y : ℝ) ^ (3 / 4 + (1 / 14 : ℝ) / 3)
    have hsup := GoldbachDensityCircle.global_error_of_rational_approximations F
      (GoldbachDensity.majorProfile Y) hYp (Nat.cast_nonneg Qbig) hs (hQ.trans_le hQM) hQM
      hdir hwidth
      (show 0 ≤ B * S from mul_nonneg hB.le (Real.rpow_nonneg hYp.le _))
      (A := L * S)
      (fun i hi b hb => by
        obtain ⟨hq, hqM, _, ha⟩ := GoldbachDensityCircle.mem_majorArcIndices.mp hi
        exact Hloc Y i b hY256 hq ha ((Nat.cast_le.mpr hqM).trans hMs) hb)
      (fun i hi b _ hminor => by
        obtain ⟨hq, hqM, _, _⟩ := GoldbachDensityCircle.mem_majorArcIndices.mp hi
        exact Hminor hYp hq hQ (((Nat.cast_le.mpr hqM).trans hMs).trans
          (Real.sqrt_le_self_iff.mpr (Or.inr hY1))) hsize hminor)
    have hF : MeasureTheory.MemLp F 2 AddCircle.haarAddCircle :=
      (GoldbachDensityCircle.series_continuous
        (GoldbachDensityCircle.mangoldtWeight_summable hY1)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hV := GoldbachDensityCircle.arcModel_memLp Y (Qbig : ℝ) Qbig _
      (GoldbachDensity.majorProfile_continuous hYp) 2
    have hcoeff := GoldbachDensityCircle.finite_coefficient_error (Finset.range (Y + 1)) F V hF hV
      (Filter.Eventually.of_forall hsup)
    have hco (n : ℕ) : fourierCoeff (fun t => (F t) ^ 2) (n : ℤ) =
        ((Real.exp (-(n : ℝ) / (Y : ℝ)) * GoldbachDensityTransfer.mangoldtConvolution n : ℝ) : ℂ) :=
      GoldbachDensityCircle.mangoldt_series_coefficient hY1 n
    simp only [hco] at hcoeff
    apply hcoeff.trans
    calc
      (L * S + B * S) ^ 2 * ∫ x, ‖F x + V x‖ ^ 2 ∂AddCircle.haarAddCircle
        ≤ (L * S + B * S) ^ 2 * (D0 * (Y : ℝ) ^ (1 + (1 / 14 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (Henergy Y Qbig hY1 hQ hQY hs) (sq_nonneg _)
      _ = Acoeff * ((Y : ℝ) ^ (3 / 4 + (1 / 14 : ℝ) / 3) * (Y : ℝ) ^ (3 / 4 + (1 / 14 : ℝ) / 3) *
            (Y : ℝ) ^ (1 + (1 / 14 : ℝ) / 3)) := by dsimp [Acoeff, S]; ring
      _ = Acoeff * (Y : ℝ) ^ (2 + (4 : ℝ) / 7) := by
          rw [← Real.rpow_add hYp, ← Real.rpow_add hYp]
          congr 2
          ring
  let D : Finset ℕ := (Finset.Icc X (2 * X)).filter (fun n =>
    thresh * (X : ℝ) ≤
      ‖((Real.exp (-(n : ℝ) / (Y : ℝ)) * GoldbachDensityTransfer.mangoldtConvolution n : ℝ) : ℂ) -
        modC n‖)
  refine ⟨D, ?_, ?_⟩
  · have hsub : D ⊆ Finset.range (Y + 1) := fun n hn =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2)
    have ht : (D.card : ℝ) * (thresh * (X : ℝ)) ^ 2 ≤ Acoeff * (Y : ℝ) ^ (2 + (4 : ℝ) / 7) := calc
      (D.card : ℝ) * (thresh * (X : ℝ)) ^ 2
        = ∑ _n ∈ D, (thresh * (X : ℝ)) ^ 2 := by simp
      _ ≤ ∑ n ∈ D, ‖((Real.exp (-(n : ℝ) / (Y : ℝ)) * GoldbachDensityTransfer.mangoldtConvolution n : ℝ) : ℂ) -
            modC n‖ ^ 2 :=
          Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hn).2 2
      _ ≤ ∑ n ∈ Finset.range (Y + 1),
            ‖((Real.exp (-(n : ℝ) / (Y : ℝ)) * GoldbachDensityTransfer.mangoldtConvolution n : ℝ) : ℂ) -
              modC n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ Acoeff * (Y : ℝ) ^ (2 + (4 : ℝ) / 7) := hmean
    have hYpow : (Y : ℝ) ^ (2 + (4 : ℝ) / 7) =
        (2 : ℝ) ^ (2 + (4 : ℝ) / 7) * ((X : ℝ) ^ 2 * (X : ℝ) ^ ((4 : ℝ) / 7)) := by
      have hYeq : (Y : ℝ) = 2 * (X : ℝ) := by dsimp [Y]; push_cast; ring
      rw [hYeq, Real.mul_rpow (by norm_num) hXp.le, Real.rpow_add hXp, Real.rpow_two]
    rw [hYpow] at ht
    dsimp only [C]
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hthresh)]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hXp)
    calc
      (D.card : ℝ) * thresh ^ 2 * (X : ℝ) ^ 2 = (D.card : ℝ) * (thresh * (X : ℝ)) ^ 2 := by ring
      _ ≤ Acoeff * ((2 : ℝ) ^ (2 + (4 : ℝ) / 7) * ((X : ℝ) ^ 2 * (X : ℝ) ^ ((4 : ℝ) / 7))) := ht
      _ = Acoeff * (2 : ℝ) ^ (2 + (4 : ℝ) / 7) * (X : ℝ) ^ ((4 : ℝ) / 7) * (X : ℝ) ^ 2 := by ring
  · intro n hnIcc hEven hnNotD
    refine ⟨fun _ _ => 1, fun _ _ => by norm_num, ?_⟩
    obtain ⟨hnX, hn2X⟩ := Finset.mem_Icc.mp hnIcc
    have hnN1 : N₁ ≤ n := hXN1.trans hnX
    obtain ⟨hMajUp, hConvDiff, hQK0, hQpow4⟩ := hN₁ n hnN1
    have hMaj := hMajUp hEven
    have hn0 : 0 < n := by omega
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    have hXleN : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnX
    have hnleY : (n : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hn2X
    have hclose : ‖((Real.exp (-(n : ℝ) / (Y : ℝ)) * GoldbachDensityTransfer.mangoldtConvolution n : ℝ) : ℂ) -
        modC n‖ < thresh * (X : ℝ) := by
      by_contra hge
      exact hnNotD (Finset.mem_filter.mpr ⟨hnIcc, not_lt.mp hge⟩)
    have hmod_eq : modC n = GoldbachDensity.majorArcCoefficient Y Qbig n := by
      dsimp only [modC, V]
      exact GoldbachDensity.arcModel_coeff_eq_majorArcCoefficient Qbig n hYp hs
        (GoldbachDensity.majorProfile_continuous hYp)
    have hcoeff_err := Herr hYp hQ hn0
    have hP1le : P₁ ≤ Qbig := (le_max_right 2 P₁).trans hPQ
    have hQbigR : (0 : ℝ) < (Qbig : ℝ) := by exact_mod_cast hQ
    have hQbig_pow : 128 * Aerr * Real.exp 1 ≤ (Qbig : ℝ) ^ (1 / 4 : ℝ) := hP₁ Qbig hP1le
    have hn16 : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (Qbig : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (n : ℝ) ≤ (Qbig : ℝ) ^ 4 := hnleY.trans hpow
      calc
        (n : ℝ) ^ (1 / 16 : ℝ) ≤ ((Qbig : ℝ) ^ 4) ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow hnR.le h1 (by norm_num)
        _ = (Qbig : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hQbigR.le]
          norm_num
    have hsqrtQ : Real.sqrt (Qbig : ℝ) = (Qbig : ℝ) ^ (1 / 4 : ℝ) * (Qbig : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hQbigR]
      norm_num
    have harch_small :
        2 * (Y : ℝ) / Real.sqrt (Qbig : ℝ) * (Aerr * (n : ℝ) ^ (1 / 16 : ℝ)) ≤
          (1 / 32 : ℝ) * Real.exp (-1) * (X : ℝ) := by
      have hYeq : (Y : ℝ) = 2 * (X : ℝ) := by dsimp [Y]; push_cast; ring
      have hq14pos : 0 < (Qbig : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hQbigR _
      have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      calc
        2 * (Y : ℝ) / Real.sqrt (Qbig : ℝ) * (Aerr * (n : ℝ) ^ (1 / 16 : ℝ))
          ≤ 2 * (Y : ℝ) / Real.sqrt (Qbig : ℝ) * (Aerr * (Qbig : ℝ) ^ (1 / 4 : ℝ)) := by
            gcongr
        _ = 4 * Aerr * (X : ℝ) / (Qbig : ℝ) ^ (1 / 4 : ℝ) := by
            rw [hYeq, hsqrtQ]
            field_simp [hq14pos.ne']
            norm_num
        _ ≤ 4 * Aerr * (X : ℝ) / (128 * Aerr * Real.exp 1) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity) hQbig_pow
        _ = (1 / 32 : ℝ) * Real.exp (-1) * (X : ℝ) := by
            have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
            field_simp [hAerr.ne', he1]
            rw [mul_assoc, hexp]
            norm_num
    have htot_err :
        ‖((Real.exp (-(n : ℝ) / (Y : ℝ)) * GoldbachDensityTransfer.mangoldtConvolution n : ℝ) : ℂ) -
          ((GoldbachDensity.truncatedSingular n Qbig * ((n : ℝ) * Real.exp (-(n : ℝ) / (Y : ℝ))) : ℝ) : ℂ)‖ ≤
        (3 / 32 : ℝ) * Real.exp (-1) * (X : ℝ) := by
      rw [hmod_eq] at hclose
      calc
        _ ≤ ‖((Real.exp (-(n : ℝ) / (Y : ℝ)) * GoldbachDensityTransfer.mangoldtConvolution n : ℝ) : ℂ) -
              GoldbachDensity.majorArcCoefficient Y Qbig n‖ +
            ‖GoldbachDensity.majorArcCoefficient Y Qbig n -
              ((GoldbachDensity.truncatedSingular n Qbig * ((n : ℝ) * Real.exp (-(n : ℝ) / (Y : ℝ))) : ℝ) : ℂ)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ thresh * (X : ℝ) + 2 * (Y : ℝ) / Real.sqrt (Qbig : ℝ) * (Aerr * (n : ℝ) ^ (1 / 16 : ℝ)) :=
            (add_le_add hclose.le hcoeff_err)
        _ ≤ (1 / 16 : ℝ) * Real.exp (-1) * (X : ℝ) + (1 / 32 : ℝ) * Real.exp (-1) * (X : ℝ) :=
            (add_le_add le_rfl harch_small)
        _ = (3 / 32 : ℝ) * Real.exp (-1) * (X : ℝ) := by ring
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-(n : ℝ) / (Y : ℝ)) := by
      apply Real.exp_le_exp.mpr
      rw [le_div_iff₀ hYp]
      linarith
    have hconv_lower :
        GoldbachDensity.truncatedSingular n Qbig * (n : ℝ) - (3 / 32 : ℝ) * (n : ℝ) ≤
          GoldbachDensityTransfer.mangoldtConvolution n := by
      have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans htot_err)).1
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      have hbound : (3 / 32 : ℝ) * Real.exp (-1) * (X : ℝ) ≤
          (3 / 32 : ℝ) * Real.exp (-(n : ℝ) / (Y : ℝ)) * (n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hexp_ge (show (0 : ℝ) ≤ 3 / 32 by norm_num)
        exact mul_le_mul h1 hXleN hXp.le (by positivity)
      have hfactor : Real.exp (-(n : ℝ) / (Y : ℝ)) *
          (GoldbachDensity.truncatedSingular n Qbig * (n : ℝ) - (3 / 32 : ℝ) * (n : ℝ)) ≤
          Real.exp (-(n : ℝ) / (Y : ℝ)) * GoldbachDensityTransfer.mangoldtConvolution n := by
        linarith
      exact le_of_mul_le_mul_left hfactor (Real.exp_pos _)
    have hQleQbig : GoldbachGRHBudget.narrow n ≤ Qbig := by
      have h1 : (GoldbachGRHBudget.narrow n : ℝ) ^ 4 ≤ (Qbig : ℝ) ^ 4 :=
        hQpow4.trans (hnleY.trans hpow)
      exact_mod_cast le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.cast_nonneg _) h1
    have hsuf : -(1 / 8 : ℝ) ≤
        ∑ q ∈ Finset.Ioc (GoldbachGRHBudget.narrow n) Qbig,
          (GoldbachExplicitModeledMajor.coefficient q n).re := by
      have hh := hK₀ (GoldbachGRHBudget.narrow n) hQK0 n Qbig hEven hQleQbig
      refine hh.trans (le_of_eq (Finset.sum_congr rfl fun q hq => ?_))
      have hqpos : 0 < q := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hq).1
      exact (GoldbachGRHSignedModel.coefficient_re_eq n q hqpos).symm
    have hsplit_sing :
        GoldbachDensity.truncatedSingular n Qbig =
          (∑ q ∈ Finset.Icc 1 (GoldbachGRHBudget.narrow n),
            (GoldbachExplicitModeledMajor.coefficient q n).re) +
          ∑ q ∈ Finset.Ioc (GoldbachGRHBudget.narrow n) Qbig,
            (GoldbachExplicitModeledMajor.coefficient q n).re := by
      rw [GoldbachAdaptiveMinorTail.truncatedSingular_eq_sum_coeff n Qbig]
      have hdisj : Disjoint (Finset.Icc 1 (GoldbachGRHBudget.narrow n))
          (Finset.Ioc (GoldbachGRHBudget.narrow n) Qbig) := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        have := (Finset.mem_Icc.mp h1).2
        have := (Finset.mem_Ioc.mp h2).1
        omega
      have hunion : Finset.Icc 1 (GoldbachGRHBudget.narrow n) ∪
          Finset.Ioc (GoldbachGRHBudget.narrow n) Qbig = Finset.Icc 1 Qbig := by
        ext q
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [← Finset.sum_union hdisj, hunion]
    have hSetEq :
        {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ (Nat.log 2 (n + 2)) ^ 2 ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ (1 : ℝ) * (((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))} =
        GoldbachGRHArcs.cap n (GoldbachGRHBudget.narrow n) (GoldbachGRHBudget.narrow n) := by
      ext t
      change (∃ q a : ℕ, 1 ≤ q ∧ q ≤ (Nat.log 2 (n + 2)) ^ 2 ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (1 : ℝ) * (((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))) ↔
        (∃ q a : ℕ, 1 ≤ q ∧ q ≤ (Nat.log 2 (n + 2)) ^ 2 ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |t - (a : ℝ) / (q : ℝ)| ≤ (((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ)))
      simp only [one_mul]
    have hMin := GoldbachAdaptiveMinorTail.minor_eq_primeConv_sub_major n
    change -(3 / 4 : ℝ) * (n : ℝ) ≤
      (∫ t in (0 : ℝ)..1,
        ({t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ (Nat.log 2 (n + 2)) ^ 2 ∧ a ≤ q ∧ Nat.Coprime a q ∧
          |t - (a : ℝ) / (q : ℝ)| ≤ (1 : ℝ) * (((Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))})ᶜ.indicator
          (GoldbachGRHApproximation.integrand n) t).re
    rw [hSetEq, hMin]
    have hsuf_n := mul_le_mul_of_nonneg_right hsuf hnR.le
    rw [hsplit_sing, add_mul] at hconv_lower
    linarith
