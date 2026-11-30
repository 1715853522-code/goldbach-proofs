import Mathlib.Tactic.FunProp
import Main
import Conjectures.Goldbach.FrontierGrhMediumZones

namespace GoldbachSkirtMediumModuli

open Filter Finset MeasureTheory
open scoped Interval Topology Classical ComplexConjugate

open GoldbachFourthMoment (phase phase_add primeSum primeWeight)
open GoldbachGRHBudget (narrow cutoff width)
open GoldbachGRHArcs (cap arc center centers radius)
open GoldbachGRHModel (model model_continuous)
open GoldbachGRHKernel (kernel kernel_continuous mass)
open GoldbachGRHWindow (additiveModel additiveModel_eq_moebius)
open GoldbachGRHAnalytic (errorCoeff shifted_error_eq)
open GoldbachExplicitModeledMajor (coefficient ram ram_one_eq_moebius)
open GoldbachWindow (poly)

private def highCenters (Q U : ℕ) : Finset (ℕ × ℕ) :=
  (centers U).filter (fun i => Q < i.1)

private noncomputable def skirtCell (n Q H : ℕ) (i : ℕ × ℕ) : Set ℝ :=
  (arc n H i \ arc n Q i) ∩ Set.Ioc 0 1

private theorem measurable_skirtCell (n Q H : ℕ) (i : ℕ × ℕ) :
    MeasurableSet (skirtCell n Q H i) :=
  ((GoldbachGRHArcs.measurable_arc n H i).diff
    (GoldbachGRHArcs.measurable_arc n Q i)).inter measurableSet_Ioc

private theorem skirtCell_subset_cell (n Q H : ℕ) (i : ℕ × ℕ) :
    skirtCell n Q H i ⊆ GoldbachGRHArcs.cell n Q H i := by
  intro t ht
  refine ⟨⟨ht.1.1, ?_⟩, ht.2⟩
  by_cases hq : i.1 ≤ Q
  · rw [if_pos hq]
    exact ht.1.2
  · rw [if_neg hq]
    exact Set.notMem_empty t

private theorem skirtCell_disjoint {n Q U H : ℕ} (hbudget : 2 * H * U < n) :
    (↑(highCenters Q U) : Set (ℕ × ℕ)).PairwiseDisjoint (skirtCell n Q H) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro t hti htj
  exact hij (GoldbachGRHArcs.common_arc_unique hbudget
    (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hti.1.1 htj.1.1)

private theorem skirtCells_eq {n Q U H : ℕ} (hQU : Q ≤ U) (hQH : Q ≤ H)
    (hbudget : 2 * H * U < n) :
    (⋃ i ∈ highCenters Q U, skirtCell n Q H i) =
      ((cap n U H \ cap n U Q) \ (cap n Q H \ cap n Q Q)) ∩ Set.Ioc 0 1 := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨i, hi, ht⟩
    obtain ⟨hiU, hQi⟩ := Finset.mem_filter.mp hi
    refine ⟨⟨⟨GoldbachGRHArcs.mem_cap.mpr ⟨i, hiU, ht.1.1⟩, ?_⟩, ?_⟩, ht.2⟩
    · intro hmid
      obtain ⟨j, hjU, htj⟩ := GoldbachGRHArcs.mem_cap.mp hmid
      have heq := GoldbachGRHArcs.common_arc_unique hbudget hiU hjU ht.1.1
        (GoldbachGRHArcs.arc_mono hQH j htj)
      subst j
      exact ht.1.2 htj
    · intro hlow
      obtain ⟨j, hjQ, htj⟩ := GoldbachGRHArcs.mem_cap.mp hlow.1
      have heq := GoldbachGRHArcs.common_arc_unique hbudget hiU
        (GoldbachGRHArcs.centers_mono hQU hjQ) ht.1.1 htj
      subst j
      have hjle := (GoldbachGRHArcs.mem_centers.mp hjQ).2.1
      omega
  · rintro ⟨⟨⟨htW, htNotM⟩, htNotLow⟩, hunit⟩
    obtain ⟨i, hiU, hti⟩ := GoldbachGRHArcs.mem_cap.mp htW
    have htNotQ : t ∉ arc n Q i := fun hq =>
      htNotM (GoldbachGRHArcs.mem_cap.mpr ⟨i, hiU, hq⟩)
    have hQi : Q < i.1 := by
      by_contra hle
      have hiLe : i.1 ≤ Q := Nat.le_of_not_lt hle
      obtain ⟨h1, _, h3, h4⟩ := GoldbachGRHArcs.mem_centers.mp hiU
      have hiQ : i ∈ centers Q := GoldbachGRHArcs.mem_centers.mpr ⟨h1, hiLe, h3, h4⟩
      have htLowW : t ∈ cap n Q H := GoldbachGRHArcs.mem_cap.mpr ⟨i, hiQ, hti⟩
      have htArc : t ∈ cap n Q Q := by
        by_contra hnotA
        exact htNotLow ⟨htLowW, hnotA⟩
      exact htNotM (GoldbachGRHArcs.cap_mono hQU le_rfl htArc)
    exact ⟨i, Finset.mem_filter.mpr ⟨hiU, hQi⟩, ⟨⟨hti, htNotQ⟩, hunit⟩⟩

private theorem integrate_remSkirt_eq_sum {n Q U H : ℕ}
    (hQU : Q ≤ U) (hQH : Q ≤ H) (hbudget : 2 * H * U < n)
    (F : ℝ → ℂ) (hF : Continuous F) :
    (∫ t in (0 : ℝ)..1,
        ((cap n U H \ cap n U Q) \ (cap n Q H \ cap n Q Q)).indicator F t) =
      ∑ i ∈ highCenters Q U, ∫ t in skirtCell n Q H i, F t := by
  have hm : MeasurableSet ((cap n U H \ cap n U Q) \ (cap n Q H \ cap n Q Q)) :=
    ((GoldbachGRHArcs.measurable_cap n U H).diff (GoldbachGRHArcs.measurable_cap n U Q)).diff
      ((GoldbachGRHArcs.measurable_cap n Q H).diff (GoldbachGRHArcs.measurable_cap n Q Q))
  have hint : IntegrableOn F (Set.Ioc (0 : ℝ) 1) volume :=
    (hF.intervalIntegrable (0 : ℝ) 1).1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), setIntegral_indicator hm,
    Set.inter_comm, ← skirtCells_eq hQU hQH hbudget]
  exact integral_biUnion_finset (highCenters Q U) (fun i _ => measurable_skirtCell n Q H i)
    (skirtCell_disjoint hbudget) (fun i _ => hint.mono_set Set.inter_subset_right)

private theorem sum_highCenters_eq {α : Type*} [AddCommMonoid α] (Q U : ℕ) (f : ℕ × ℕ → α) :
    (∑ i ∈ highCenters Q U, f i) =
      ∑ q ∈ Ioc Q U, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), f (q, a) := by
  have h1 : (∑ i ∈ highCenters Q U, f i) =
      ∑ i ∈ centers U, if Q < i.1 then f i else 0 := by
    unfold highCenters
    rw [Finset.sum_filter]
  rw [h1, GoldbachGRHArcs.sum_centers_eq]
  have h2 : (∑ q ∈ Icc 1 U, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      if Q < q then f (q, a) else 0) =
      ∑ q ∈ (Icc 1 U).filter (fun q => Q < q),
        ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), f (q, a) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : Q < q <;> simp [hq]
  rw [h2]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  omega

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

private theorem skirtCell_kernel_interior {n Q H q a : ℕ} (hQH : Q ≤ H) (hHn : H ≤ n)
    (hq : 2 ≤ q) (ha : a ≤ q) (hcop : Nat.Coprime a q) :
    (∫ t in skirtCell n Q H (q, a), ‖kernel n (t - center (q, a))‖ ^ 2) =
      mass n (radius n H q) - mass n (radius n Q q) := by
  have hEq : skirtCell n Q H (q, a) =
      (arc n H (q, a) ∩ Set.Ioc 0 1) \ (arc n Q (q, a) ∩ Set.Ioc 0 1) := by
    ext t
    simp only [skirtCell, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [hEq]
  have hG : Continuous (fun t : ℝ => ‖kernel n t‖ ^ 2) := (kernel_continuous n).norm.pow 2
  have hGt : Continuous (fun t : ℝ => ‖kernel n (t - center (q, a))‖ ^ 2) :=
    hG.comp (continuous_id.sub continuous_const)
  rw [setIntegral_sdiff ((GoldbachGRHArcs.measurable_arc n Q (q, a)).inter measurableSet_Ioc)
    ((hGt.intervalIntegrable 0 1).1.mono_set Set.inter_subset_right)
    (Set.inter_subset_inter_left _ (GoldbachGRHArcs.arc_mono hQH (q, a)))]
  obtain ⟨hHl, hHr⟩ := GoldbachGRHArcTransport.arc_interior_bounds hHn hq ha hcop
  obtain ⟨hQl, hQr⟩ := GoldbachGRHArcTransport.arc_interior_bounds (hQH.trans hHn) hq ha hcop
  rw [GoldbachGRHArcTransport.clipped_arc_integral_of_interior n H (q, a)
      (fun t : ℝ => ‖kernel n t‖ ^ 2) hHl hHr,
    GoldbachGRHArcTransport.clipped_arc_integral_of_interior n Q (q, a)
      (fun t : ℝ => ‖kernel n t‖ ^ 2) hQl hQr]
  rfl

private noncomputable def skirtModel (n : ℕ) : ℂ :=
  ∑ i ∈ highCenters (narrow n) (cutoff n),
    ∫ t in skirtCell n (narrow n) (width n) i, model n i t ^ 2 * phase (-(n : ℝ) * t)

private theorem skirtModel_re {n Q H U : ℕ} (hQ1 : 1 ≤ Q) (hQH : Q ≤ H) (hHn : H ≤ n) :
    (∑ i ∈ highCenters Q U,
        ∫ t in skirtCell n Q H i, model n i t ^ 2 * phase (-(n : ℝ) * t)).re =
      ∑ q ∈ Ioc Q U, (coefficient q n).re * (mass n (radius n H q) - mass n (radius n Q q)) := by
  have hC :
      (∑ i ∈ highCenters Q U,
          ∫ t in skirtCell n Q H i, model n i t ^ 2 * phase (-(n : ℝ) * t)) =
        ∑ q ∈ Ioc Q U, coefficient q n * ((mass n (radius n H q) - mass n (radius n Q q) : ℝ) : ℂ) := by
    rw [sum_highCenters_eq]
    refine sum_congr rfl fun q hq => ?_
    have hq2 : 2 ≤ q := by
      have := (mem_Ioc.mp hq).1
      omega
    have hqOne : q ≠ 1 := by omega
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
          exact hqOne h
        exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp haq) hne, hcop⟩
      · rintro ⟨haq, hcop⟩
        exact ⟨haq.trans (Nat.lt_succ_self q), hcop⟩
    rw [hf, ← sum_signedFactor, Finset.sum_mul]
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨haq, hcop⟩ := mem_filter.mp ha
    simp_rw [model_square_eq]
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal,
      skirtCell_kernel_interior hQH hHn hq2 (mem_range.mp haq).le hcop]
  rw [hC, Complex.re_sum]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem eventual_skirt_cell_l2 (hGRH : Goldbach.GRH) :
    ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ highCenters (narrow n) (cutoff n),
          ∫ t in skirtCell n (narrow n) (width n) i, ‖primeSum n t - model n i t‖ ^ 2) ≤
        (n : ℝ) ^ (5 / 6 : ℝ) := by
  obtain ⟨C, hC, hfreq⟩ := GoldbachGRHAnalytic.per_denominator_energy hGRH
  have hC1 : 0 < 6 * C := by positivity
  filter_upwards [GoldbachGRHBudget.eventual_geometry,
    GoldbachGRHBudget.eventually_wide_energy (6 * C) hC1] with n hgeo hlarge
  obtain ⟨hn, hQ, hQU, hUn, hHn, _⟩ := hgeo
  have hUH := GoldbachGRHBudget.width_ge_cutoff n hQ
  have hU0 : 1 ≤ cutoff n := hQ.trans hQU
  have hH : 0 < width n := hU0.trans hUH
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hHnR : 24 * (width n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hHn
  have hlog : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have ht := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hnR
    linarith [Real.log_two_gt_d9]
  let L := Real.log (n : ℝ)
  let D (i : ℕ × ℕ) := ∫ t in GoldbachGRHArcs.cell n (narrow n) (width n) i,
    ‖primeSum n t - model n i t‖ ^ 2
  have hDsub (i : ℕ × ℕ) :
      (∫ t in skirtCell n (narrow n) (width n) i, ‖primeSum n t - model n i t‖ ^ 2) ≤ D i := by
    have hcont : Continuous (fun t => ‖primeSum n t - model n i t‖ ^ 2) := by
      have hS : Continuous (primeSum n) := by unfold primeSum phase; fun_prop
      exact (hS.sub (model_continuous n i)).norm.pow 2
    exact setIntegral_mono_set
      ((hcont.intervalIntegrable 0 1).1.mono_set Set.inter_subset_right)
      (Filter.Eventually.of_forall fun _ => by positivity)
      (skirtCell_subset_cell n (narrow n) (width n) i).eventuallySubset
  have hDnonneg (i : ℕ × ℕ) : 0 ≤ D i :=
    setIntegral_nonneg (GoldbachGRHArcs.measurable_cell _ _ _ i) fun _ _ => by positivity
  have hq (q : ℕ) (hq : q ∈ Icc 1 (cutoff n)) :
      (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), D (q, a)) ≤
        2 * C * (width n : ℝ) ^ 2 / (q : ℝ) * L ^ 4 := by
    obtain ⟨hq1, hqU⟩ := Finset.mem_Icc.mp hq
    let : NeZero q := ⟨(show 0 < q by omega).ne'⟩
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqpos : 0 < (q : ℝ) := by linarith
    let r := radius n (width n) q
    have hr : 0 < r := by unfold r radius; positivity
    have hr1 : r ≤ 1 / 24 := by
      apply (div_le_iff₀ (by positivity : 0 < (q : ℝ) * (n : ℝ))).2
      have hqn := mul_le_mul_of_nonneg_right hqR hnpos.le
      nlinarith only [hqn, hHnR]
    have hr2 : 1 ≤ ((n + 1 : ℕ) : ℝ) * r := by
      have hqH : (q : ℝ) ≤ (width n : ℝ) := by exact_mod_cast hqU.trans hUH
      have hprod := mul_le_mul_of_nonneg_right hqH hnpos.le
      have hnon : 0 ≤ (width n : ℝ) := by positivity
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
      have hc := GoldbachGRHArcTransport.cell_l2_le n (narrow n) (width n) (q, a) G hGc hG0
      simpa only [ht, D, G, E, r] using hc
    calc
      _ ≤ ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), E (a : ZMod q) :=
        Finset.sum_le_sum hcell
      _ ≤ 2 * (∑ a : ZMod q, E a) := GoldbachGRHArcs.sum_numerators_le_real q E hE
      _ ≤ 2 * (C * (width n : ℝ) ^ 2 / (q : ℝ) * L ^ 4) :=
        mul_le_mul_of_nonneg_left (hfreq n q (width n) hn (hqU.trans hUn) hr hr1 hr2) (by norm_num)
      _ = _ := by ring
  have hlogU : Real.log (cutoff n : ℝ) ≤ L := Real.log_le_log
    (by exact_mod_cast (show 0 < cutoff n by omega)) (by exact_mod_cast hUn)
  have hhar : (∑ q ∈ Icc 1 (cutoff n), 1 / (q : ℝ)) ≤ 3 * L := by
    have ht := GoldbachGRHBudget.harmonic_le (cutoff n)
    change (1 / 2 : ℝ) ≤ L at hlog
    linarith
  have hscale : 0 ≤ 2 * C * (width n : ℝ) ^ 2 * L ^ 4 := by dsimp [L]; positivity
  calc
    (∑ i ∈ highCenters (narrow n) (cutoff n),
        ∫ t in skirtCell n (narrow n) (width n) i, ‖primeSum n t - model n i t‖ ^ 2)
      ≤ ∑ i ∈ highCenters (narrow n) (cutoff n), D i :=
        Finset.sum_le_sum fun i _ => hDsub i
    _ ≤ ∑ i ∈ centers (cutoff n), D i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hDnonneg i
    _ = ∑ q ∈ Icc 1 (cutoff n), ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), D (q, a) :=
        GoldbachGRHArcs.sum_centers_eq (cutoff n) D
    _ ≤ ∑ q ∈ Icc 1 (cutoff n), 2 * C * (width n : ℝ) ^ 2 / (q : ℝ) * L ^ 4 :=
        Finset.sum_le_sum hq
    _ = (2 * C * (width n : ℝ) ^ 2 * L ^ 4) * (∑ q ∈ Icc 1 (cutoff n), 1 / (q : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
    _ ≤ (2 * C * (width n : ℝ) ^ 2 * L ^ 4) * (3 * L) :=
        mul_le_mul_of_nonneg_left hhar hscale
    _ = (6 * C) * (width n : ℝ) ^ 2 * L ^ 5 := by ring
    _ ≤ _ := hlarge

private theorem eventual_skirt_error (hGRH : Goldbach.GRH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖(∫ t in (0 : ℝ)..1,
          ((cap n (cutoff n) (width n) \ cap n (cutoff n) (narrow n)) \
            (cap n (narrow n) (width n) \ cap n (narrow n) (narrow n))).indicator
            (GoldbachGRHApproximation.integrand n) t) - skirtModel n‖ ≤ ε * (n : ℝ) := by
  filter_upwards [GoldbachGRHBudget.eventual_geometry, eventual_skirt_cell_l2 hGRH,
    GoldbachGRHYoungBudget.eventually_young_budget ε hε] with n hgeo hErr hYoung
  obtain ⟨hn, hQ, hQU, _, _, hbudget⟩ := hgeo
  obtain ⟨hη, hYoung⟩ := hYoung
  have hQH : narrow n ≤ width n := hQU.trans (GoldbachGRHBudget.width_ge_cutoff n hQ)
  let η := (n : ℝ) ^ (-1 / 12 : ℝ)
  let osc (t : ℝ) := phase (-(n : ℝ) * t)
  have hOsc : Continuous osc := by unfold osc phase; fun_prop
  have hS : Continuous (primeSum n) := by unfold primeSum phase; fun_prop
  have hF : Continuous (GoldbachGRHApproximation.integrand n) := (hS.pow 2).mul hOsc
  rw [integrate_remSkirt_eq_sum hQU hQH hbudget _ hF, skirtModel, ← Finset.sum_sub_distrib]
  have hsplit (i : ℕ × ℕ) :
      (∫ t in skirtCell n (narrow n) (width n) i, GoldbachGRHApproximation.integrand n t) -
        (∫ t in skirtCell n (narrow n) (width n) i, model n i t ^ 2 * osc t) =
      ∫ t in skirtCell n (narrow n) (width n) i, (primeSum n t ^ 2 - model n i t ^ 2) * osc t := by
    have hpart : skirtCell n (narrow n) (width n) i ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_right
    have h1 : IntegrableOn (GoldbachGRHApproximation.integrand n)
        (skirtCell n (narrow n) (width n) i) volume :=
      (hF.intervalIntegrable 0 1).1.mono_set hpart
    have hm : Continuous (fun t => model n i t ^ 2 * osc t) :=
      ((model_continuous n i).pow 2).mul hOsc
    have h2 : IntegrableOn (fun t => model n i t ^ 2 * osc t)
        (skirtCell n (narrow n) (width n) i) volume :=
      (hm.intervalIntegrable 0 1).1.mono_set hpart
    rw [← integral_sub h1 h2]
    simp [GoldbachGRHApproximation.integrand, osc, sub_mul]
  dsimp only [osc] at hsplit
  simp_rw [hsplit]
  apply (norm_sum_le _ _).trans
  apply (GoldbachGRHWindowEnergy.sum_setIntegral_square_difference_le
    (highCenters (narrow n) (cutoff n)) (skirtCell n (narrow n) (width n))
    (fun i _ => measurable_skirtCell _ _ _ i)
    (fun _ _ => Set.inter_subset_right) (skirtCell_disjoint hbudget)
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

private theorem eventually_skirt_model_floor (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → -(ε * (n : ℝ)) ≤ (skirtModel n).re := by
  obtain ⟨K₀, hK₀⟩ := GoldbachGRHSignedModel.harmonic_suffix_floor (ε / 4) (by positivity)
  obtain ⟨P, hP⟩ := exists_nat_ge (4 * (|BandTail.universal| + 1) / ε)
  filter_upwards [GoldbachGRHBudget.eventual_geometry, eventually_narrow_ge K₀,
    eventually_narrow_ge P] with n hgeo hQK hQP
  intro hEven
  obtain ⟨hn, hQ, hQU, _, hbudget, _⟩ := hgeo
  let Q := narrow n
  let U := cutoff n
  let H := width n
  let full := ((n : ℝ) + 1) / (n : ℝ)
  let d := 1 / (2 * (H : ℝ))
  let wide := GoldbachGRHConcreteFloor.normalized n H
  let taper (q : ℕ) := full - GoldbachGRHConcreteFloor.normalized n Q q
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hU0 : 1 ≤ U := hQ.trans hQU
  have hUH : U ≤ H := GoldbachGRHBudget.width_ge_cutoff n hQ
  have hQH : Q ≤ H := hQU.trans hUH
  have hH0 : 0 < H := hU0.trans hUH
  have hHn : H ≤ n := by change 24 * H ≤ n at hbudget; omega
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hU' : 0 < (U : ℝ) := by exact_mod_cast hU0
  have hQbudget : 24 * Q ≤ n := (Nat.mul_le_mul_left 24 hQH).trans hbudget
  have hfull : full ≤ 2 := (div_le_iff₀ hnR).2 (by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith)
  have htaper_nonneg : ∀ q, 0 ≤ taper q := fun q =>
    (normalized_loss n Q q hn0 hQ hQbudget).1
  have htaper_mono : Monotone taper := by
    intro q r hqr
    apply sub_le_sub_left
    unfold GoldbachGRHConcreteFloor.normalized
    apply div_le_div_of_nonneg_right _ hnR.le
    apply GoldbachGRHKernel.mass_mono
    · unfold radius; positivity
    · unfold radius
      apply div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by exact_mod_cast (show 0 < max 1 q by omega)) hnR)
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast max_le_max (le_refl 1) hqr) hnR.le
  have htaper_cap : taper U ≤ 2 := by
    have hnon : 0 ≤ GoldbachGRHConcreteFloor.normalized n Q U := by
      unfold GoldbachGRHConcreteFloor.normalized
      apply div_nonneg _ hnR.le
      exact GoldbachGRHKernel.mass_nonneg _ (by unfold radius; positivity)
    unfold taper
    linarith
  have hcost : d * (BandTail.universal * (U : ℝ)) ≤ ε / 2 := by
    have hhQ : (4 * (|BandTail.universal| + 1) / ε : ℝ) ≤ (Q : ℝ) :=
      hP.trans (by exact_mod_cast hQP)
    have hv := (div_le_iff₀ hε).1 hhQ
    have hconst : BandTail.universal ≤ (ε / 2) * (512 * (Q : ℝ)) := by
      have hnon := mul_nonneg hε.le hQ'.le
      nlinarith [le_abs_self BandTail.universal]
    have hval : d * (BandTail.universal * (U : ℝ)) = BandTail.universal / (512 * (Q : ℝ)) := by
      unfold d H width
      push_cast
      change 1 / (2 * (256 * (U : ℝ) * (Q : ℝ))) * (BandTail.universal * (U : ℝ)) = _
      field_simp [hU'.ne', hQ'.ne']
      ring
    rw [hval]
    exact (div_le_iff₀ (show 0 < 512 * (Q : ℝ) by positivity)).2 hconst
  have hwbound : ∀ q ∈ Ioc Q U, |wide q - full| ≤ d * (q : ℝ) := by
    intro q hq
    obtain ⟨h1, h2⟩ := normalized_loss n H q hn0 hH0 hbudget
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    rw [max_eq_right hq1] at h2
    change 0 ≤ full - wide q at h1
    change full - wide q ≤ _ at h2
    rw [abs_sub_comm, abs_of_nonneg h1]
    unfold d
    exact h2.trans_eq (by ring)
  let a (q : ℕ) := (coefficient q n).re
  have hpart1 : -(ε / 2) ≤ ∑ q ∈ Ioc Q U, a q * taper q := by
    have hlen : Q + (U - Q) = U := Nat.add_sub_of_le hQU
    have hws := GoldbachGRHSignedModel.weighted_suffix_lower a (ε / 4) (by positivity)
      (U - Q) Q taper htaper_mono (fun q _ => htaper_nonneg q)
    rw [hlen] at hws
    have hfloor : ∀ k, Q ≤ k → k ≤ U → -(ε / 4) ≤ ∑ q ∈ Ioc k U, a q := by
      intro k hk hkU
      have hh := hK₀ k (hQK.trans hk) n U hEven hkU
      refine hh.trans (le_of_eq (sum_congr rfl fun q hq => ?_))
      have hqpos : 0 < q := (Nat.zero_le k).trans_lt (mem_Ioc.mp hq).1
      exact (GoldbachGRHSignedModel.coefficient_re_eq n q hqpos).symm
    have h1 := hws hfloor
    nlinarith [mul_le_mul_of_nonneg_left htaper_cap (show (0 : ℝ) ≤ ε / 4 by positivity)]
  have hpart2 : -(ε / 2) ≤ ∑ q ∈ Ioc Q U, a q * (wide q - full) := by
    have hterm (q : ℕ) (hq : q ∈ Ioc Q U) :
        -(d * |BandTail.F n q|) ≤ a q * (wide q - full) := by
      have hq0 : 0 < q := (Nat.zero_le Q).trans_lt (mem_Ioc.mp hq).1
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
      have hAbs : |a q * (wide q - full)| ≤ d * |BandTail.F n q| := by
        dsimp [a]
        rw [abs_mul, GoldbachGRHSignedModel.coefficient_re_eq n q hq0, abs_div, abs_of_pos hqR]
        calc
          _ ≤ (|BandTail.F n q| / (q : ℝ)) * (d * (q : ℝ)) :=
            mul_le_mul_of_nonneg_left (hwbound q hq) (div_nonneg (abs_nonneg _) hqR.le)
          _ = _ := by field_simp
      exact (neg_le_neg hAbs).trans (neg_abs_le _)
    have hsub : (∑ q ∈ Ioc Q U, |BandTail.F n q|) ≤ ∑ q ∈ Icc 1 U, |BandTail.F n q| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        rw [mem_Icc]
        have := mem_Ioc.mp hq
        omega
      · intro _ _ _; positivity
    calc
      -(ε / 2) ≤ -(d * (BandTail.universal * (U : ℝ))) := neg_le_neg hcost
      _ ≤ -(d * (∑ q ∈ Icc 1 U, |BandTail.F n q|)) :=
          neg_le_neg (mul_le_mul_of_nonneg_left
            (GoldbachGRHSignedModel.absolute_prefix_le n U) (by unfold d; positivity))
      _ ≤ -(d * (∑ q ∈ Ioc Q U, |BandTail.F n q|)) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hsub (by unfold d; positivity))
      _ = ∑ q ∈ Ioc Q U, -(d * |BandTail.F n q|) := by rw [sum_neg_distrib, mul_sum]
      _ ≤ _ := sum_le_sum hterm
  have hsum : -ε ≤ ∑ q ∈ Ioc Q U, a q * (taper q + (wide q - full)) := by
    have hsplit : (∑ q ∈ Ioc Q U, a q * (taper q + (wide q - full))) =
        (∑ q ∈ Ioc Q U, a q * taper q) + ∑ q ∈ Ioc Q U, a q * (wide q - full) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun q _ => by ring
    rw [hsplit]
    linarith
  unfold skirtModel
  rw [skirtModel_re hQ hQH hHn]
  have hrew :
      (∑ q ∈ Ioc Q U, (coefficient q n).re * (mass n (radius n H q) - mass n (radius n Q q))) =
        (∑ q ∈ Ioc Q U, a q * (taper q + (wide q - full))) * (n : ℝ) := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
    simp only [a, taper, wide, GoldbachGRHConcreteFloor.normalized, max_eq_right hq1]
    field_simp [hnR.ne']
    ring
  rw [hrew]
  calc
    -(ε * (n : ℝ)) = (-ε) * (n : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hnR.le

end GoldbachSkirtMediumModuli

theorem Conjectures.Goldbach.FrontierSkirtMediumModuli :
    let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0;
     let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I);
     let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t));
     let Q := fun n : ℕ => (Nat.log 2 (n+2))^2;
     let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))};
     let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t);
     let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊;
     let H := fun n : ℕ => 256 * Q₁ n * Q n;
     let midArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))};
     let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))};
     let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))};
     let remSkirt := fun n : ℕ => intervalIntegral (fun t => ((wideArcs n \ midArcs n) \ (lowWideArcs n \ arcs n)).indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume;
     ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (remSkirt n).re := by
  dsimp only
  intro ε hε
  have he : 0 < ε / 2 := by positivity
  have h := (GoldbachSkirtMediumModuli.eventual_skirt_error LFunction_eq_zero_re (ε / 2) he).and
    (GoldbachSkirtMediumModuli.eventually_skirt_model_floor (ε / 2) he)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨N, ?_⟩
  intro n hn hEven
  obtain ⟨hErr, hModel⟩ := hN n hn
  have hb := (abs_le.mp ((Complex.abs_re_le_norm _).trans hErr)).1
  rw [Complex.sub_re] at hb
  have hM := hModel hEven
  have hsum := add_le_add hb hM
  rw [sub_add_cancel] at hsum
  have htot : -(ε * (n : ℝ)) ≤ (∫ t in (0 : ℝ)..1,
      ((GoldbachGRHArcs.cap n (GoldbachGRHBudget.cutoff n) (GoldbachGRHBudget.width n) \
        GoldbachGRHArcs.cap n (GoldbachGRHBudget.cutoff n) (GoldbachGRHBudget.narrow n)) \
      (GoldbachGRHArcs.cap n (GoldbachGRHBudget.narrow n) (GoldbachGRHBudget.width n) \
        GoldbachGRHArcs.cap n (GoldbachGRHBudget.narrow n) (GoldbachGRHBudget.narrow n))).indicator
        (GoldbachGRHApproximation.integrand n) t).re := by
    calc
      -(ε * (n : ℝ)) = -(ε / 2 * (n : ℝ)) + -(ε / 2 * (n : ℝ)) := by ring
      _ ≤ _ := hsum
  exact htot
