import Mathlib
import Main
import Conjectures.Goldbach.FrontierGrhMediumZones

namespace WideRemainderOuterFloor

open Filter Finset MeasureTheory
open scoped Interval Topology Classical ComplexConjugate

open GoldbachFourthMoment (phase primeSum primeWeight phase_add)
open GoldbachGRHBudget (narrow cutoff width)
open GoldbachGRHArcs (cap center centers cell radius arc)
open GoldbachGRHModel (model model_continuous)
open GoldbachGRHWindow (additiveModel)
open GoldbachGRHAnalytic (errorCoeff shifted_error_eq)
open GoldbachWindow (poly)
open GoldbachGRHKernel (kernel mass)
open GoldbachExplicitModeledMajor (coefficient ram ram_one_eq_moebius)
open GoldbachGRHApproximation (integrand)

/-- The real inner radius at denominator `q`. -/
noncomputable def innerRad (n q : ℕ) : ℝ :=
  (narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))

/-- The inner arc around a reduced fraction. -/
noncomputable def innerArc (n : ℕ) (i : ℕ × ℕ) : Set ℝ :=
  {t | |t - center i| ≤ innerRad n i.1}

/-- The union of the inner arcs, in the set-builder form of the statement. -/
noncomputable def innerSet (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ cutoff n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))}

/-- The region of the statement. -/
noncomputable def outerRegion (n : ℕ) : Set ℝ :=
  ((cap n (cutoff n) (width n) \ cap n (narrow n) (narrow n)) \
    (cap n (narrow n) (width n) \ cap n (narrow n) (narrow n))) \ innerSet n

/-- One annulus of the region, clipped to the unit interval. -/
noncomputable def outerPiece (n : ℕ) (i : ℕ × ℕ) : Set ℝ :=
  (arc n (width n) i \ innerArc n i) ∩ Set.Ioc 0 1

/-- The centers with denominator above the narrow cutoff. -/
noncomputable def outerIndex (n : ℕ) : Finset (ℕ × ℕ) :=
  (centers (cutoff n)).filter (fun i => narrow n < i.1)

/-- The model sum on the annuli. -/
noncomputable def outerModel (n : ℕ) : ℂ :=
  ∑ i ∈ outerIndex n, ∫ t in outerPiece n i, model n i t ^ 2 * phase (-(n : ℝ) * t)

/-- The signed factor of the squared model. -/
noncomputable def signedFactor (n q a : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
    phase (-(n : ℝ) * center (q, a))

/-- The normalized mass loss of the inner arc, a monotone weight in the denominator. -/
noncomputable def outerWeight (n q : ℕ) : ℝ :=
  ((n : ℝ) + 1 - mass n (innerRad n (max 1 q))) / ((n : ℝ) + 1)

theorem mem_outerIndex {n : ℕ} {i : ℕ × ℕ} :
    i ∈ outerIndex n ↔ i ∈ centers (cutoff n) ∧ narrow n < i.1 := by
  simp only [outerIndex, Finset.mem_filter]

theorem measurable_innerArc (n : ℕ) (i : ℕ × ℕ) : MeasurableSet (innerArc n i) := by
  unfold innerArc
  exact measurableSet_le (show Continuous (fun t : ℝ => |t - center i|) by fun_prop).measurable
    measurable_const

theorem measurable_outerPiece (n : ℕ) (i : ℕ × ℕ) : MeasurableSet (outerPiece n i) :=
  ((GoldbachGRHArcs.measurable_arc n (width n) i).diff (measurable_innerArc n i)).inter
    measurableSet_Ioc

theorem outerPiece_disjoint {n : ℕ} (hbudget : 2 * width n * cutoff n < n) :
    (↑(outerIndex n) : Set (ℕ × ℕ)).PairwiseDisjoint (outerPiece n) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro t hti htj
  exact hij (GoldbachGRHArcs.common_arc_unique hbudget
    (mem_outerIndex.mp (Finset.mem_coe.mp hi)).1 (mem_outerIndex.mp (Finset.mem_coe.mp hj)).1
    hti.1.1 htj.1.1)

theorem mem_outerRegion_iff {n : ℕ} (hQU : narrow n ≤ cutoff n) (hQH : narrow n ≤ width n)
    (hbudget : 2 * width n * cutoff n < n)
    (hrad : ∀ q : ℕ, innerRad n q ≤ radius n (width n) q) (t : ℝ) :
    t ∈ outerRegion n ↔ ∃ i ∈ outerIndex n, t ∈ arc n (width n) i \ innerArc n i := by
  constructor
  · rintro ⟨⟨⟨hw, hna⟩, hnl⟩, hni⟩
    obtain ⟨i, hi, hti⟩ := GoldbachGRHArcs.mem_cap.mp hw
    obtain ⟨h₁, h₂, h₃, h₄⟩ := GoldbachGRHArcs.mem_centers.mp hi
    have hbig : narrow n < i.1 := by
      by_contra hcon
      have hle : i.1 ≤ narrow n := not_lt.mp hcon
      exact hnl ⟨GoldbachGRHArcs.mem_cap.mpr
        ⟨i, GoldbachGRHArcs.mem_centers.mpr ⟨h₁, hle, h₃, h₄⟩, hti⟩, hna⟩
    refine ⟨i, mem_outerIndex.mpr ⟨hi, hbig⟩, hti, ?_⟩
    intro hin
    exact hni ⟨i.1, i.2, h₁, h₂, h₃, h₄, hin⟩
  · rintro ⟨i, hi, hti, hni⟩
    obtain ⟨hiU, hbig⟩ := mem_outerIndex.mp hi
    have huniq : ∀ j ∈ centers (cutoff n), t ∈ arc n (width n) j → i = j := fun j hj htj =>
      GoldbachGRHArcs.common_arc_unique hbudget hiU hj hti htj
    have hlow : ∀ R : ℕ, R ≤ width n → t ∉ cap n (narrow n) R := by
      intro R hR hmem
      obtain ⟨j, hj, htj⟩ := GoldbachGRHArcs.mem_cap.mp hmem
      have he := huniq j (GoldbachGRHArcs.centers_mono hQU hj)
        (GoldbachGRHArcs.arc_mono hR j htj)
      subst he
      have hle := (GoldbachGRHArcs.mem_centers.mp hj).2.1
      omega
    refine ⟨⟨⟨GoldbachGRHArcs.mem_cap.mpr ⟨i, hiU, hti⟩, hlow _ hQH⟩,
      fun h => hlow _ le_rfl h.1⟩, ?_⟩
    rintro ⟨q, a, h₁, h₂, h₃, h₄, h₅⟩
    have hj : (q, a) ∈ centers (cutoff n) :=
      GoldbachGRHArcs.mem_centers.mpr ⟨h₁, h₂, h₃, h₄⟩
    have htj : t ∈ arc n (width n) (q, a) := by
      change |t - center (q, a)| ≤ radius n (width n) q
      exact le_trans h₅ (hrad q)
    have he := huniq (q, a) hj htj
    subst he
    exact hni h₅

theorem integral_outerRegion {n : ℕ} (hQU : narrow n ≤ cutoff n) (hQH : narrow n ≤ width n)
    (hbudget : 2 * width n * cutoff n < n)
    (hrad : ∀ q : ℕ, innerRad n q ≤ radius n (width n) q) (F : ℝ → ℂ) (hF : Continuous F) :
    (∫ t in (0 : ℝ)..1, (outerRegion n).indicator F t) =
      ∑ i ∈ outerIndex n, ∫ t in outerPiece n i, F t := by
  have hint : IntegrableOn F (Set.Ioc (0 : ℝ) 1) volume := (hF.intervalIntegrable (0 : ℝ) 1).1
  have hU : MeasurableSet (⋃ i ∈ outerIndex n, outerPiece n i) :=
    Finset.measurableSet_biUnion _ (fun i _ => measurable_outerPiece n i)
  have hsub : (⋃ i ∈ outerIndex n, outerPiece n i) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro t ht
    simp only [Set.mem_iUnion] at ht
    obtain ⟨i, _, ht⟩ := ht
    exact ht.2
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcongr : (∫ t in Set.Ioc (0 : ℝ) 1, (outerRegion n).indicator F t) =
      ∫ t in Set.Ioc (0 : ℝ) 1, (⋃ i ∈ outerIndex n, outerPiece n i).indicator F t := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change (outerRegion n).indicator F t = (⋃ i ∈ outerIndex n, outerPiece n i).indicator F t
    have hiff : t ∈ outerRegion n ↔ t ∈ ⋃ i ∈ outerIndex n, outerPiece n i := by
      rw [mem_outerRegion_iff hQU hQH hbudget hrad t]
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi, h⟩
        exact ⟨i, hi, h, ht⟩
      · rintro ⟨i, hi, h⟩
        exact ⟨i, hi, h.1⟩
    by_cases h : t ∈ outerRegion n
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.mpr h'))]
  rw [hcongr, setIntegral_indicator hU, Set.inter_eq_right.mpr hsub]
  exact integral_biUnion_finset (outerIndex n) (fun i _ => measurable_outerPiece n i)
    (outerPiece_disjoint hbudget) (fun i _ => hint.mono_set Set.inter_subset_right)

theorem eventually_rad :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, innerRad n q ≤ radius n (width n) q := by
  filter_upwards [GoldbachGRHBudget.eventual_geometry] with n hgeo q
  obtain ⟨hn, hQ, hQU, _, _, _⟩ := hgeo
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hU : 1 ≤ cutoff n := hQ.trans hQU
  have hUR : (1 : ℝ) ≤ (cutoff n : ℝ) := by exact_mod_cast hU
  have h1 : (n : ℝ) ^ (1 / 6 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have h2 : (n : ℝ) ^ (1 / 3 : ℝ) < (cutoff n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQR : (0 : ℝ) ≤ (narrow n : ℝ) := Nat.cast_nonneg _
  have hnum : (narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) ≤ (width n : ℝ) := by
    have hw : (width n : ℝ) = 256 * (cutoff n : ℝ) * (narrow n : ℝ) := by
      unfold width
      push_cast
      ring
    rw [hw]
    have h3 : (n : ℝ) ^ (1 / 6 : ℝ) ≤ 256 * (cutoff n : ℝ) := by linarith
    calc (narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)
        ≤ (narrow n : ℝ) * (256 * (cutoff n : ℝ)) := mul_le_mul_of_nonneg_left h3 hQR
      _ = 256 * (cutoff n : ℝ) * (narrow n : ℝ) := by ring
  unfold innerRad radius
  exact div_le_div_of_nonneg_right hnum (by positivity)

theorem cell_l2 (hGRH : Goldbach.GRH) :
    ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ centers (cutoff n), ∫ t in cell n (narrow n) (width n) i,
        ‖primeSum n t - model n i t‖^2) ≤ (n:ℝ)^(5/6:ℝ) := by
  obtain ⟨C,hC,hfreq⟩ := GoldbachGRHAnalytic.per_denominator_energy hGRH
  have hC₁ : 0 < 6*C := by positivity
  filter_upwards [GoldbachGRHBudget.eventual_geometry,
    GoldbachGRHBudget.eventually_wide_energy (6*C) hC₁] with n hgeo hlarge
  obtain ⟨hn,hQ,hQU,hUn,hHn,_⟩ := hgeo
  have hUH := GoldbachGRHBudget.width_ge_cutoff n hQ
  have hU₀ : 1 ≤ cutoff n := hQ.trans hQU
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith
  have hH : 0 < width n := hU₀.trans hUH
  have hHnR : 24 * (width n:ℝ) ≤ (n:ℝ) := by exact_mod_cast hHn
  have hlog : (1/2:ℝ) ≤ Real.log (n:ℝ) := by
    have ht := Real.log_le_log (by norm_num : 0<(2:ℝ)) hnR
    linarith [Real.log_two_gt_d9]
  let L := Real.log (n:ℝ)
  let D (i : ℕ × ℕ) := ∫ t in cell n (narrow n) (width n) i, ‖primeSum n t - model n i t‖^2
  have hq (q : ℕ) (hq : q ∈ Icc 1 (cutoff n)) :
      (∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), D (q,a)) ≤
        2*C*(width n:ℝ)^2/(q:ℝ)*L^4 := by
    obtain ⟨hq1,hqU⟩ := Finset.mem_Icc.mp hq
    let : NeZero q := ⟨(show 0<q by omega).ne'⟩
    have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq1
    have hqpos : 0 < (q:ℝ) := by linarith
    let r := radius n (width n) q
    have hr : 0 < r := by unfold r radius; positivity
    have hr₁ : r ≤ 1/24 := by
      apply (div_le_iff₀ (by positivity : 0<(q:ℝ)*(n:ℝ))).2
      have hqn := mul_le_mul_of_nonneg_right hqR hnpos.le
      nlinarith only [hqn,hHnR]
    have hr₂ : 1 ≤ ((n+1:ℕ):ℝ)*r := by
      have hqH : (q:ℝ) ≤ (width n:ℝ) := by exact_mod_cast hqU.trans hUH
      have hprod := mul_le_mul_of_nonneg_right hqH hnpos.le
      have hnon : 0 ≤ (width n:ℝ) := by positivity
      dsimp only [r, radius]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by positivity : 0<(q:ℝ)*(n:ℝ))).2
      push_cast
      nlinarith only [hprod,hnon]
    let E (a : ZMod q) := ∫ β in (-r)..r, ‖poly (n+1) (errorCoeff a) β‖^2
    have hE (a : ZMod q) : 0 ≤ E a :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)
    have hcell (a : ℕ) (ha : a ∈ (range (q+1)).filter (fun a => a.Coprime q)) :
        D (q,a) ≤ E (a : ZMod q) := by
      have hunit := (ZMod.isUnit_iff_coprime a q).2 (Finset.mem_filter.mp ha).2
      let G (β : ℝ) := ‖poly (n+1) (errorCoeff (a : ZMod q)) β‖^2
      have hGc : Continuous G := by unfold G poly phase; fun_prop
      have hG₀ (t : ℝ) : 0 ≤ G t := by unfold G; positivity
      have ht (t : ℝ) : G (t - center (q,a)) = ‖primeSum n t - model n (q,a) t‖^2 := by
        unfold G
        rw [shifted_error_eq]
        rw [GoldbachGRHWindow.additiveModel_eq_moebius _ hunit]
        unfold model
        change ‖primeSum n ((a:ℝ)/q + (t-center (q,a))) -
          (ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ) *
             GoldbachGRHKernel.kernel n (t-center (q,a))‖^2 =
          ‖primeSum n t -
          (ArithmeticFunction.moebius q:ℂ)/(q.totient:ℂ) *
             GoldbachGRHKernel.kernel n (t-center (q,a))‖^2
        have ha' : ((a:ℝ)/q) + (t-center (q,a)) = t := by unfold center; ring
        rw [ha']
      have hc := GoldbachGRHArcTransport.cell_l2_le n (narrow n) (width n) (q,a) G hGc hG₀
      simpa only [ht, D, G, E, r] using hc
    calc
      _ ≤ ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), E (a : ZMod q) :=
        Finset.sum_le_sum hcell
      _ ≤ 2*(∑ a : ZMod q, E a) := GoldbachGRHArcs.sum_numerators_le_real q E hE
      _ ≤ 2*(C*(width n:ℝ)^2/(q:ℝ)*L^4) :=
        mul_le_mul_of_nonneg_left (hfreq n q (width n) hn (hqU.trans hUn) hr hr₁ hr₂)
          (by norm_num)
      _ = _ := by ring
  have hlogU : Real.log (cutoff n:ℝ) ≤ L := Real.log_le_log
    (by exact_mod_cast (show 0 < cutoff n by omega)) (by exact_mod_cast hUn)
  have hhar : (∑ q ∈ Icc 1 (cutoff n), 1/(q:ℝ)) ≤ 3*L := by
    have ht := GoldbachGRHBudget.harmonic_le (cutoff n)
    change (1/2:ℝ) ≤ L at hlog
    linarith
  have hscale : 0 ≤ 2*C*(width n:ℝ)^2*L^4 := by dsimp [L]; positivity
  calc
    (∑ i ∈ centers (cutoff n), D i) =
       ∑ q ∈ Icc 1 (cutoff n), ∑ a ∈ (range (q+1)).filter (fun a => a.Coprime q), D (q,a) :=
      GoldbachGRHArcs.sum_centers_eq (cutoff n) D
    _ ≤ ∑ q ∈ Icc 1 (cutoff n), 2*C*(width n:ℝ)^2/(q:ℝ)*L^4 :=
      Finset.sum_le_sum hq
    _ = (2*C*(width n:ℝ)^2*L^4)*(∑ q ∈ Icc 1 (cutoff n), 1/(q:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ ≤ (2*C*(width n:ℝ)^2*L^4)*(3*L) := mul_le_mul_of_nonneg_left hhar hscale
    _ = (6*C)*(width n:ℝ)^2*L^5 := by ring
    _ ≤ _ := hlarge

theorem outerPiece_l2 (hGRH : Goldbach.GRH) :
    ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ outerIndex n, ∫ t in outerPiece n i, ‖primeSum n t - model n i t‖^2) ≤
        (n:ℝ)^(5/6:ℝ) := by
  filter_upwards [cell_l2 hGRH] with n h
  refine le_trans ?_ h
  have hS : Continuous (primeSum n) := by unfold primeSum phase; fun_prop
  calc
    _ ≤ ∑ i ∈ outerIndex n, ∫ t in cell n (narrow n) (width n) i,
          ‖primeSum n t - model n i t‖^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hbig := (mem_outerIndex.mp hi).2
      have hc : Continuous (fun t => ‖primeSum n t - model n i t‖^2) :=
        ((hS.sub (model_continuous n i)).norm.pow 2)
      have hsubset : outerPiece n i ⊆ cell n (narrow n) (width n) i := by
        intro t ht
        refine ⟨⟨ht.1.1, ?_⟩, ht.2⟩
        rw [ite_eq_right (not_le.mpr hbig)]
        exact Set.notMem_empty t
      exact setIntegral_mono_set
        ((hc.intervalIntegrable 0 1).1.mono_set Set.inter_subset_right)
        (Filter.Eventually.of_forall fun t => by positivity) hsubset.eventuallySubset
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i _ _
      exact integral_nonneg (fun t => by positivity)

theorem eventual_error (hGRH : Goldbach.GRH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖(∫ t in (0:ℝ)..1, (outerRegion n).indicator (integrand n) t) - outerModel n‖ ≤
        ε*(n:ℝ) := by
  filter_upwards [GoldbachGRHBudget.eventual_geometry, outerPiece_l2 hGRH,
    GoldbachGRHYoungBudget.eventually_young_budget ε hε, eventually_rad]
    with n hgeo hErr hYoung hrad
  obtain ⟨hn,hQ,hQU,_,_,hbudget⟩ := hgeo
  obtain ⟨hη,hYoung⟩ := hYoung
  have hQH : narrow n ≤ width n := hQU.trans (GoldbachGRHBudget.width_ge_cutoff n hQ)
  let η := (n:ℝ)^(-1/12:ℝ)
  let osc (t : ℝ) := phase (-(n:ℝ)*t)
  have hOsc : Continuous osc := by unfold osc phase; fun_prop
  have hS : Continuous (primeSum n) := by unfold primeSum phase; fun_prop
  have hF : Continuous (integrand n) := (hS.pow 2).mul hOsc
  rw [integral_outerRegion hQU hQH hbudget hrad _ hF, outerModel, ← Finset.sum_sub_distrib]
  have hsplit (i : ℕ × ℕ) :
      (∫ t in outerPiece n i, integrand n t) -
        (∫ t in outerPiece n i, model n i t ^ 2 * osc t) =
      ∫ t in outerPiece n i, (primeSum n t ^ 2 - model n i t ^ 2) * osc t := by
    have hpart : outerPiece n i ⊆ Set.Ioc (0:ℝ) 1 := Set.inter_subset_right
    have h₁ : IntegrableOn (integrand n) (outerPiece n i) volume :=
      (hF.intervalIntegrable 0 1).1.mono_set hpart
    have hm : Continuous (fun t => model n i t ^ 2 * osc t) :=
      ((model_continuous n i).pow 2).mul hOsc
    have h₂ : IntegrableOn (fun t => model n i t ^ 2 * osc t) (outerPiece n i) volume :=
      (hm.intervalIntegrable 0 1).1.mono_set hpart
    rw [← integral_sub h₁ h₂]
    simp only [integrand, osc, sub_mul]
  dsimp only [osc] at hsplit
  simp_rw [hsplit]
  apply (norm_sum_le _ _).trans
  apply (GoldbachGRHWindowEnergy.sum_setIntegral_square_difference_le
    (outerIndex n) (outerPiece n)
    (fun i _ => measurable_outerPiece n i)
    (fun _ _ => Set.inter_subset_right) (outerPiece_disjoint hbudget)
    (primeSum n) (model n) osc hS (fun i _ => model_continuous n i) hOsc
    (fun t => le_of_eq (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (-(n:ℝ)*t)))) hη).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hErr (by positivity : 0≤1+1/η))
    (mul_le_mul_of_nonneg_left (GoldbachGRHAnalytic.prime_sum_energy_le n hn) hη.le)).trans
  simpa only [η, mul_assoc] using hYoung

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  symm
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem model_square_eq (n q a : ℕ) (t : ℝ) :
    model n (q, a) t ^ 2 * phase (-(n : ℝ) * t) =
      signedFactor n q a * (↑(‖kernel n (t - center (q, a))‖ ^ 2) : ℂ) := by
  have hphase : -(n : ℝ) * t =
      -(n : ℝ) * center (q, a) + -(n : ℝ) * (t - center (q, a)) := by ring
  rw [← GoldbachGRHKernel.reflect n (t - center (q, a)), model, hphase, phase_add]
  unfold signedFactor
  ring

theorem set_model_integral (n q a : ℕ) (D : Set ℝ) :
    (∫ t in D, model n (q, a) t ^ 2 * phase (-(n : ℝ) * t)) =
      signedFactor n q a *
        (↑(∫ t in D, ‖kernel n (t - center (q, a))‖ ^ 2) : ℂ) := by
  simp_rw [model_square_eq]
  rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]

theorem sum_signedFactor (n q : ℕ) :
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

theorem clip_closed (S : Set ℝ) (g : ℝ → ℝ) :
    (∫ t in S ∩ Set.Ioc 0 1, g t) = ∫ t in S ∩ Set.Icc 0 1, g t := by
  apply setIntegral_congr_set
  have h : Set.Ioc (0 : ℝ) 1 =ᵐ[volume] Set.Icc (0 : ℝ) 1 := Ioc_ae_eq_Icc
  filter_upwards [h] with t ht
  simp only [Set.mem_inter_iff, ht]

theorem real_arc_integral (c r : ℝ) (hr : 0 ≤ r) (hl : r ≤ c) (hu : c + r ≤ 1) (G : ℝ → ℝ) :
    (∫ t in {t : ℝ | |t - c| ≤ r} ∩ Set.Ioc 0 1, G (t - c)) = ∫ t in (-r)..r, G t := by
  have hset : {t : ℝ | |t - c| ≤ r} = Set.Icc (c - r) (c + r) := by
    ext t
    change |t - c| ≤ r ↔ _
    rw [abs_le, Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [clip_closed {t : ℝ | |t - c| ≤ r} (fun t => G (t - c)), hset,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc (sub_nonneg.mpr hl) hu),
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith only [hr] : c - r ≤ c + r),
    intervalIntegral.integral_comp_sub_right]
  congr 2 <;> ring

theorem outerPiece_kernel {n q a : ℕ} (hHn : width n ≤ n) (hq : 2 ≤ q) (ha : a ≤ q)
    (hcop : Nat.Coprime a q) (hr0 : 0 ≤ innerRad n q)
    (hrad : innerRad n q ≤ radius n (width n) q) :
    (∫ t in outerPiece n (q, a), ‖kernel n (t - center (q, a))‖ ^ 2) =
      mass n (radius n (width n) q) - mass n (innerRad n q) := by
  obtain ⟨hl, hu⟩ := GoldbachGRHArcTransport.arc_interior_bounds hHn hq ha hcop
  have hG : Continuous (fun t : ℝ => ‖kernel n t‖ ^ 2) :=
    (GoldbachGRHKernel.kernel_continuous n).norm.pow 2
  have hset : outerPiece n (q, a) =
      (arc n (width n) (q, a) ∩ Set.Ioc 0 1) \ (innerArc n (q, a) ∩ Set.Ioc 0 1) := by
    ext t
    simp only [outerPiece, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hsub : innerArc n (q, a) ⊆ arc n (width n) (q, a) := by
    intro t ht
    change |t - center (q, a)| ≤ innerRad n q at ht
    change |t - center (q, a)| ≤ radius n (width n) q
    exact ht.trans hrad
  have hint : IntegrableOn (fun t : ℝ => ‖kernel n (t - center (q, a))‖ ^ 2)
      (arc n (width n) (q, a) ∩ Set.Ioc 0 1) volume :=
    ((hG.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 1).1.mono_set
      Set.inter_subset_right
  rw [hset, setIntegral_sdiff ((measurable_innerArc n (q, a)).inter measurableSet_Ioc) hint
    (Set.inter_subset_inter_left _ hsub)]
  have h1 := GoldbachGRHArcTransport.clipped_arc_integral_of_interior n (width n) (q, a)
    (fun t : ℝ => ‖kernel n t‖ ^ 2) hl hu
  have h2 := real_arc_integral (center (q, a)) (innerRad n q) hr0 (hrad.trans hl)
    (by linarith only [hrad, hu]) (fun t : ℝ => ‖kernel n t‖ ^ 2)
  rw [show (∫ t in arc n (width n) (q, a) ∩ Set.Ioc 0 1, ‖kernel n (t - center (q, a))‖ ^ 2) =
      mass n (radius n (width n) q) from h1,
    show (∫ t in innerArc n (q, a) ∩ Set.Ioc 0 1, ‖kernel n (t - center (q, a))‖ ^ 2) =
      mass n (innerRad n q) from h2]

theorem outerModel_eq {n : ℕ} (hQ : 1 ≤ narrow n) (hHn : width n ≤ n)
    (hr0 : ∀ q : ℕ, 0 ≤ innerRad n q)
    (hrad : ∀ q : ℕ, innerRad n q ≤ radius n (width n) q) :
    outerModel n = ∑ q ∈ Ioc (narrow n) (cutoff n),
      coefficient q n *
        ((mass n (radius n (width n) q) - mass n (innerRad n q) : ℝ) : ℂ) := by
  have hL : outerModel n = ∑ q ∈ Icc 1 (cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (if narrow n < q then
          ∫ t in outerPiece n (q, a), model n (q, a) t ^ 2 * phase (-(n : ℝ) * t) else 0) := by
    unfold outerModel outerIndex
    rw [Finset.sum_filter]
    exact GoldbachGRHArcs.sum_centers_eq (cutoff n) (fun i : ℕ × ℕ =>
      if narrow n < i.1 then
        ∫ t in outerPiece n i, model n i t ^ 2 * phase (-(n : ℝ) * t) else 0)
  have hI : Ioc (narrow n) (cutoff n) =
      (Icc 1 (cutoff n)).filter (fun q => narrow n < q) := by
    ext q
    simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hL, hI, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  by_cases hbig : narrow n < q
  · rw [ite_eq_left hbig]
    have hq2 : 2 ≤ q := by omega
    have hf : ((range (q + 1)).filter (fun a => Nat.Coprime a q)) =
        (range q).filter (fun a => Nat.Coprime a q) := by
      ext a
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨haq, hcop⟩
        have hne : a ≠ q := by
          intro heq
          subst a
          have h : q = 1 := (Nat.coprime_self q).mp hcop
          omega
        exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp haq) hne, hcop⟩
      · rintro ⟨haq, hcop⟩
        exact ⟨haq.trans (Nat.lt_succ_self q), hcop⟩
    rw [hf, ← sum_signedFactor, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨haq, hcop⟩ := mem_filter.mp ha
    rw [ite_eq_left hbig, set_model_integral,
      outerPiece_kernel hHn hq2 (mem_range.mp haq).le hcop (hr0 q) (hrad q)]
  · rw [ite_eq_right hbig]
    apply Finset.sum_eq_zero
    intro a _
    rw [ite_eq_right hbig]

theorem innerRad_nonneg (n q : ℕ) : 0 ≤ innerRad n q := by
  unfold innerRad
  positivity

theorem innerRad_pos {n q : ℕ} (hn : 0 < n) (hQ : 1 ≤ narrow n) (hq : 1 ≤ q) :
    0 < innerRad n q := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hQR : 0 < (narrow n : ℝ) := by exact_mod_cast hQ
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hp : 0 < (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hnR _
  unfold innerRad
  exact div_pos (mul_pos hQR hp) (mul_pos hqR hnR)

theorem radius_le_half {n H q : ℕ} (hn : 0 < n) (hbudget : 24 * H ≤ n) (hq : 1 ≤ q) :
    radius n H q ≤ 1 / 2 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hHR : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hbn : 24 * (H : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbudget
  have hqp := mul_le_mul_of_nonneg_right hqR hnR.le
  unfold radius
  apply (div_le_iff₀ (mul_pos hqpos hnR)).2
  nlinarith only [hqp, hbn, hHR, hnR]

theorem loss_bounds {n H q : ℕ} (hn : 0 < n) (hH : 0 < H) (hbudget : 24 * H ≤ n)
    (hq : 1 ≤ q) :
    0 ≤ (n : ℝ) + 1 - mass n (radius n H q) ∧
      (n : ℝ) + 1 - mass n (radius n H q) ≤ (q : ℝ) * (n : ℝ) / (2 * (H : ℝ)) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hHR : 0 < (H : ℝ) := by exact_mod_cast hH
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr : 0 < radius n H q := by
    unfold radius
    exact div_pos hHR (mul_pos hqpos hnR)
  obtain ⟨h1, h2⟩ := GoldbachGRHKernel.mass_loss n hr (radius_le_half hn hbudget hq)
  refine ⟨h1, h2.trans_eq ?_⟩
  unfold radius
  field_simp [hnR.ne', hqpos.ne', hHR.ne']

theorem outerWeight_mono {n : ℕ} (hn : 0 < n) : Monotone (outerWeight n) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  intro q r hqr
  unfold outerWeight
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sub_le_sub_left
  apply GoldbachGRHKernel.mass_mono n (innerRad_nonneg n _)
  unfold innerRad
  apply div_le_div_of_nonneg_left (by positivity)
    (mul_pos (by exact_mod_cast (show 0 < max 1 q by omega)) hnR)
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast max_le_max (le_refl 1) hqr) hnR.le

theorem outerWeight_bounds {n : ℕ} (hn : 0 < n) (hQ : 1 ≤ narrow n)
    (hbudget : 24 * width n ≤ n)
    (hrad : ∀ q : ℕ, innerRad n q ≤ radius n (width n) q) (q : ℕ) :
    0 ≤ outerWeight n q ∧ outerWeight n q ≤ 1 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 1 ≤ max 1 q := le_max_left 1 q
  have hpos := innerRad_pos hn hQ hm
  have hhalf : innerRad n (max 1 q) ≤ 1 / 2 :=
    (hrad _).trans (radius_le_half hn hbudget hm)
  obtain ⟨h1, _⟩ := GoldbachGRHKernel.mass_loss n hpos hhalf
  have h0 := GoldbachGRHKernel.mass_nonneg n hpos.le
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold outerWeight
  constructor
  · exact div_nonneg h1 hden.le
  · apply (div_le_one hden).2
    linarith only [h0]

theorem eventually_narrow_ge (m : ℕ) : ∀ᶠ n : ℕ in atTop, m ≤ narrow n := by
  filter_upwards [eventually_ge_atTop (2^m : ℕ)] with n hn
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) (hn.trans (by omega : n≤n+2))
  have h₁ : 1 ≤ Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
  have h₂ := Nat.mul_le_mul_left (Nat.log 2 (n+2)) h₁
  have h₃ : Nat.log 2 (n+2) ≤ narrow n := by
    unfold narrow
    calc Nat.log 2 (n+2) = Nat.log 2 (n+2) * 1 := (Nat.mul_one _).symm
      _ ≤ Nat.log 2 (n+2) * Nat.log 2 (n+2) := h₂
      _ = (Nat.log 2 (n+2))^2 := (pow_two _).symm
  exact h.trans h₃

theorem eventually_outer_floor (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → -(3 * ε) * (n : ℝ) ≤ (outerModel n).re := by
  obtain ⟨K₀, hK₀⟩ := GoldbachGRHSignedModel.harmonic_suffix_floor ε hε
  obtain ⟨P, hP⟩ := exists_nat_ge (BandTail.universal / (512 * ε))
  filter_upwards [GoldbachGRHBudget.eventual_geometry, eventually_narrow_ge K₀,
    eventually_narrow_ge P, eventually_rad] with n hgeo hQK hQP hrad
  intro hEven
  obtain ⟨hn, hQ, hQU, _, hbudget, _⟩ := hgeo
  have hn₀ : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hU₀ : 1 ≤ cutoff n := hQ.trans hQU
  have hUH : cutoff n ≤ width n := GoldbachGRHBudget.width_ge_cutoff n hQ
  have hH₀ : 0 < width n := hU₀.trans hUH
  have hHn : width n ≤ n := by omega
  have hHR : 0 < (width n : ℝ) := by exact_mod_cast hH₀
  have hQR : 0 < (narrow n : ℝ) := by exact_mod_cast hQ
  have hUR : 0 < (cutoff n : ℝ) := by exact_mod_cast hU₀
  have hHcast : (width n : ℝ) = 256 * (cutoff n : ℝ) * (narrow n : ℝ) := by
    unfold width
    push_cast
    ring
  rw [outerModel_eq hQ hHn (innerRad_nonneg n) hrad, Complex.re_sum]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hA : -ε ≤ ∑ q ∈ Ioc (narrow n) (cutoff n),
      BandTail.F n q / (q : ℝ) * outerWeight n q :=
    GoldbachGRHSignedModel.weighted_suffix_lower_of_le_one
      (fun q => BandTail.F n q / (q : ℝ)) (outerWeight n) ε hε.le hQU (outerWeight_mono hn₀)
      (fun q _ => (outerWeight_bounds hn₀ hQ hbudget hrad q).1)
      (outerWeight_bounds hn₀ hQ hbudget hrad (cutoff n)).2
      (fun k hk hkU => hK₀ k (hQK.trans hk) n (cutoff n) hEven hkU)
  have hcost : BandTail.universal / (512 * (narrow n : ℝ)) ≤ ε := by
    have hPQ : BandTail.universal / (512 * ε) ≤ (narrow n : ℝ) :=
      hP.trans (by exact_mod_cast hQP)
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 512 * ε)).1 hPQ
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 512 * (narrow n : ℝ))).2
    linarith only [h]
  have hB : (∑ q ∈ Ioc (narrow n) (cutoff n),
      BandTail.F n q / (q : ℝ) * ((n : ℝ) + 1 - mass n (radius n (width n) q))) ≤
        ε * (n : ℝ) := by
    calc
      _ ≤ ∑ q ∈ Ioc (narrow n) (cutoff n),
            |BandTail.F n q| * ((n : ℝ) / (2 * (width n : ℝ))) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq1 : 1 ≤ q := by
          have := (Finset.mem_Ioc.mp hq).1
          omega
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        obtain ⟨hl0, hl1⟩ := loss_bounds hn₀ hH₀ hbudget hq1
        calc BandTail.F n q / (q : ℝ) * ((n : ℝ) + 1 - mass n (radius n (width n) q))
            ≤ |BandTail.F n q / (q : ℝ)| * ((n : ℝ) + 1 - mass n (radius n (width n) q)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hl0
          _ = |BandTail.F n q| / (q : ℝ) * ((n : ℝ) + 1 - mass n (radius n (width n) q)) := by
              rw [abs_div, abs_of_pos hqR]
          _ ≤ |BandTail.F n q| / (q : ℝ) * ((q : ℝ) * (n : ℝ) / (2 * (width n : ℝ))) :=
              mul_le_mul_of_nonneg_left hl1 (div_nonneg (abs_nonneg _) hqR.le)
          _ = |BandTail.F n q| * ((n : ℝ) / (2 * (width n : ℝ))) := by
              field_simp [hqR.ne', hHR.ne']
      _ = (∑ q ∈ Ioc (narrow n) (cutoff n), |BandTail.F n q|) *
            ((n : ℝ) / (2 * (width n : ℝ))) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ q ∈ Icc 1 (cutoff n), |BandTail.F n q|) * ((n : ℝ) / (2 * (width n : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          have hq' := Finset.mem_Ioc.mp hq
          exact Finset.mem_Icc.mpr ⟨by omega, hq'.2⟩
        · intro q _ _
          exact abs_nonneg _
      _ ≤ (BandTail.universal * (cutoff n : ℝ)) * ((n : ℝ) / (2 * (width n : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (GoldbachGRHSignedModel.absolute_prefix_le n (cutoff n)) (by positivity)
      _ = BandTail.universal / (512 * (narrow n : ℝ)) * (n : ℝ) := by
        rw [hHcast]
        field_simp [hQR.ne', hUR.ne']
        ring
      _ ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_right hcost hnR.le
  have hterm : ∀ q ∈ Ioc (narrow n) (cutoff n),
      (coefficient q n).re * (mass n (radius n (width n) q) - mass n (innerRad n q)) =
        ((n : ℝ) + 1) * (BandTail.F n q / (q : ℝ) * outerWeight n q) -
          BandTail.F n q / (q : ℝ) * ((n : ℝ) + 1 - mass n (radius n (width n) q)) := by
    intro q hq
    have hq1 : 1 ≤ q := by
      have := (Finset.mem_Ioc.mp hq).1
      omega
    have hden : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [GoldbachGRHSignedModel.coefficient_re_eq n q hq1, outerWeight, max_eq_right hq1]
    field_simp [hden]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hA' := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
  have hε' := mul_le_mul_of_nonneg_left hn1 hε.le
  linarith only [hA', hB, hε']

theorem core_of (hGRH : Goldbach.GRH) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(e * (n : ℝ)) ≤
        (∫ t in (0 : ℝ)..1, (outerRegion n).indicator (integrand n) t).re := by
  intro e he
  have he4 : 0 < e / 4 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventual_error hGRH (e / 4) he4).and (eventually_outer_floor (e / 4) he4))
  refine ⟨N, fun n hn hEven => ?_⟩
  obtain ⟨hErr, hModel⟩ := hN n hn
  have hb := (abs_le.mp ((Complex.abs_re_le_norm _).trans hErr)).1
  rw [Complex.sub_re] at hb
  have hM := hModel hEven
  linarith only [hb, hM]

theorem core :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      -(e * (n : ℝ)) ≤
        (∫ t in (0 : ℝ)..1, (outerRegion n).indicator (integrand n) t).re :=
  core_of LFunction_eq_zero_re

end WideRemainderOuterFloor

theorem Conjectures.Goldbach.WideRemainderOuterFloor : (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowPart := fun n : ℕ => lowWideArcs n \ arcs n; let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n; let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ J n (A n); floor (fun n => remainder n \ inner n)) := by
  dsimp only
  exact WideRemainderOuterFloor.core
