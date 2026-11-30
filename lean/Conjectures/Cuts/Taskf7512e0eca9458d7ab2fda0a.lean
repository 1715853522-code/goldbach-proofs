import Mathlib
import Main
import Conjectures.Goldbach.FrontierSqrtModulusArcBand

namespace Draftf7512e0eAux

open MeasureTheory Filter

/-- Four-times-enlarged square-root denominator cutoff. -/
noncomputable def Q3 (n : ℕ) : ℕ := 4 * SqrtBandGRH.Q2 n

/-- Four-times-enlarged arc width numerator matching Q3. -/
noncomputable def H3 (n : ℕ) : ℕ := 256 * Q3 n * GoldbachGRHBudget.narrow n

/-- Principal model summed over cells at the Q3 level. -/
noncomputable def signedModel3 (n : ℕ) : ℂ :=
  ∑ i ∈ GoldbachGRHArcs.centers (Q3 n),
    ∫ t in GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H3 n) i,
      GoldbachGRHModel.model n i t ^ 2 * GoldbachFourthMoment.phase (-(n : ℝ) * t)

private theorem H3_eq (n : ℕ) : H3 n = 4 * SqrtBandGRH.H2 n := by
  unfold H3 Q3 SqrtBandGRH.H2
  ring

private theorem sqrt3_size :
    ∀ᶠ n : ℕ in atTop,
      (Q3 n : ℝ) * (H3 n : ℝ) * (Real.log (n : ℝ)) ^ 6 ≤ 4096 * (n : ℝ) ∧
        Real.log (n : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by
  filter_upwards [SqrtBandGRH.sqrt_size] with n hs
  obtain ⟨hsz, hlog⟩ := hs
  refine ⟨?_, hlog⟩
  have hQ3 : (Q3 n : ℝ) = 4 * (SqrtBandGRH.Q2 n : ℝ) := by
    unfold Q3
    push_cast
    ring
  have hH3 : (H3 n : ℝ) = 4 * (SqrtBandGRH.H2 n : ℝ) := by
    rw [H3_eq]
    push_cast
    ring
  rw [hQ3, hH3]
  linarith

private theorem sqrt3_geometry :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧
      1 ≤ GoldbachGRHBudget.narrow n ∧
      GoldbachGRHBudget.narrow n ≤ GoldbachGRHBudget.cutoff n ∧
      GoldbachGRHBudget.cutoff n < SqrtBandGRH.Q2 n ∧
      SqrtBandGRH.Q2 n ≤ Q3 n ∧
      SqrtBandGRH.H2 n ≤ H3 n ∧
      Q3 n ≤ H3 n ∧
      GoldbachGRHBudget.width n ≤ SqrtBandGRH.H2 n ∧
      24 * H3 n ≤ n ∧
      2 * H3 n * Q3 n < n ∧
      SqrtBandGRH.Q2 n ≤ SqrtBandGRH.H2 n ∧
      24 * SqrtBandGRH.H2 n ≤ n := by
  have hlog5 : ∀ᶠ n : ℕ in atTop, (5 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (5 : ℝ)
  filter_upwards [SqrtBandGRH.sqrt_geometry, sqrt3_size, hlog5, eventually_ge_atTop 27]
    with n hgeo hsize h5 h27n
  obtain ⟨h2, hN1, hNU, hU2, hQ2H2, hWH, h24_2, _, _⟩ := hgeo
  obtain ⟨hsz3, _⟩ := hsize
  have h3r : (3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h27 : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h27n
    calc
      (3 : ℝ) = ((3 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      _ = (27 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) h27 (by norm_num)
  have hcut3 : 3 ≤ GoldbachGRHBudget.cutoff n := Nat.le_floor h3r
  have hQ2_Q3 : SqrtBandGRH.Q2 n ≤ Q3 n := by
    unfold Q3
    omega
  have hH2_H3 : SqrtBandGRH.H2 n ≤ H3 n := by
    rw [H3_eq]
    omega
  have hQ3_H3 : Q3 n ≤ H3 n := by
    rw [H3_eq]
    unfold Q3
    omega
  have hpow5 : (15625 : ℝ) ≤ (Real.log (n : ℝ)) ^ 6 := by
    calc
      (15625 : ℝ) = (5 : ℝ) ^ 6 := by norm_num
      _ ≤ (Real.log (n : ℝ)) ^ 6 := pow_le_pow_left₀ (by norm_num) h5 6
  have h15625 : (15625 : ℝ) * ((Q3 n : ℝ) * (H3 n : ℝ)) ≤ 4096 * (n : ℝ) := by
    calc
      (15625 : ℝ) * ((Q3 n : ℝ) * (H3 n : ℝ))
          ≤ (Real.log (n : ℝ)) ^ 6 * ((Q3 n : ℝ) * (H3 n : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow5 (by positivity)
      _ = (Q3 n : ℝ) * (H3 n : ℝ) * (Real.log (n : ℝ)) ^ 6 := by ring
      _ ≤ 4096 * (n : ℝ) := hsz3
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbudgetR : 2 * (H3 n : ℝ) * (Q3 n : ℝ) < (n : ℝ) := by linarith
  have hbudget3 : 2 * H3 n * Q3 n < n := by exact_mod_cast hbudgetR
  have hQ3_12 : 12 ≤ Q3 n := by
    unfold Q3
    omega
  have h24_3 : 24 * H3 n ≤ n := by
    have hmul := Nat.mul_le_mul_left (2 * H3 n) hQ3_12
    omega
  exact ⟨h2, hN1, hNU, hU2, hQ2_Q3, hH2_H3, hQ3_H3, hWH, h24_3, hbudget3, hQ2H2, h24_2⟩

private theorem sqrt3_cell_l2 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ GoldbachGRHArcs.centers (Q3 n),
        ∫ t in GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H3 n) i,
          ‖GoldbachFourthMoment.primeSum n t - GoldbachGRHModel.model n i t‖ ^ 2) ≤
        C * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hfreq⟩ := SqrtBandGRH.per_denominator_energy_l2
  refine ⟨8192 * C, by positivity, ?_⟩
  filter_upwards [sqrt3_geometry, sqrt3_size] with n hgeo hsize
  obtain ⟨hn, hN1, hNU, hU2, hQ23, _, hQ3H3, _, h24, hbudget, _, _⟩ := hgeo
  obtain ⟨hsz, _⟩ := hsize
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hH : 0 < H3 n := by omega
  have hHnR : 24 * (H3 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h24
  have hQ3n : Q3 n ≤ n := by
    have h1 : Q3 n ≤ 2 * H3 n * Q3 n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  let L := Real.log (n : ℝ)
  let D (i : ℕ × ℕ) := ∫ t in GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H3 n) i,
    ‖GoldbachFourthMoment.primeSum n t - GoldbachGRHModel.model n i t‖ ^ 2
  have hq (q : ℕ) (hq : q ∈ Finset.Icc 1 (Q3 n)) :
      (∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), D (q, a)) ≤
        2 * (C * (H3 n : ℝ) * L ^ 4) := by
    obtain ⟨hq1, hqU⟩ := Finset.mem_Icc.mp hq
    let : NeZero q := ⟨(show 0 < q by omega).ne'⟩
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqpos : 0 < (q : ℝ) := by linarith
    let r := GoldbachGRHArcs.radius n (H3 n) q
    have hr : 0 < r := by unfold r GoldbachGRHArcs.radius; positivity
    have hr1 : r ≤ 1 / 24 := by
      apply (div_le_iff₀ (by positivity : 0 < (q : ℝ) * (n : ℝ))).2
      have hqn := mul_le_mul_of_nonneg_right hqR hnpos.le
      nlinarith only [hqn, hHnR]
    have hr2 : 1 ≤ ((n + 1 : ℕ) : ℝ) * r := by
      have hqH : (q : ℝ) ≤ (H3 n : ℝ) := by exact_mod_cast hqU.trans hQ3H3
      have hprod := mul_le_mul_of_nonneg_right hqH hnpos.le
      have hnon : 0 ≤ (H3 n : ℝ) := by positivity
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
      let G (β : ℝ) :=
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff (a : ZMod q)) β‖ ^ 2
      have hGc : Continuous G := by
        unfold G GoldbachWindow.poly GoldbachFourthMoment.phase
        fun_prop
      have hG0 (t : ℝ) : 0 ≤ G t := by unfold G; positivity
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
        have ha_eq : ((a : ℝ) / q) + (t - GoldbachGRHArcs.center (q, a)) = t := by
          unfold GoldbachGRHArcs.center
          ring
        rw [ha_eq]
      have hc := GoldbachGRHArcTransport.cell_l2_le n (GoldbachGRHBudget.narrow n) (H3 n) (q, a) G
        hGc hG0
      simpa only [ht, D, G, E, r] using hc
    calc
      _ ≤ ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), E (a : ZMod q) :=
        Finset.sum_le_sum hcell
      _ ≤ 2 * (∑ a : ZMod q, E a) := GoldbachGRHArcs.sum_numerators_le_real q E hE
      _ ≤ 2 * (C * (H3 n : ℝ) * L ^ 4) :=
        mul_le_mul_of_nonneg_left (hfreq n q (H3 n) hn (hqU.trans hQ3n) hr hr1 hr2) (by norm_num)
  have hL2 : 0 < L ^ 2 := by positivity
  have hmain : (Q3 n : ℝ) * (H3 n : ℝ) * L ^ 4 ≤ 4096 * (n : ℝ) / L ^ 2 := by
    rw [le_div_iff₀ hL2]
    calc
      (Q3 n : ℝ) * (H3 n : ℝ) * L ^ 4 * L ^ 2 = (Q3 n : ℝ) * (H3 n : ℝ) * L ^ 6 := by ring
      _ ≤ 4096 * (n : ℝ) := hsz
  calc
    (∑ i ∈ GoldbachGRHArcs.centers (Q3 n), D i) =
        ∑ q ∈ Finset.Icc 1 (Q3 n), ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          D (q, a) := GoldbachGRHArcs.sum_centers_eq (Q3 n) D
    _ ≤ ∑ _q ∈ Finset.Icc 1 (Q3 n), 2 * (C * (H3 n : ℝ) * L ^ 4) := Finset.sum_le_sum hq
    _ = 2 * C * ((Q3 n : ℝ) * (H3 n : ℝ) * L ^ 4) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      simp only [Nat.add_sub_cancel]
      ring
    _ ≤ 2 * C * (4096 * (n : ℝ) / L ^ 2) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 8192 * C * (n : ℝ) / L ^ 2 := by ring

private theorem sqrt3_signed_model_error (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖(∫ t in (0 : ℝ)..1,
          (GoldbachGRHArcs.cap n (Q3 n) (H3 n) \
            GoldbachGRHArcs.cap n (GoldbachGRHBudget.narrow n) (GoldbachGRHBudget.narrow n)).indicator
            (GoldbachGRHApproximation.integrand n) t) - signedModel3 n‖ ≤ ε * (n : ℝ) := by
  obtain ⟨C, hC, hcell⟩ := sqrt3_cell_l2
  filter_upwards [sqrt3_geometry, hcell, SqrtBandGRH.young_budget_sqrt C ε hC hε]
    with n hgeo hErr hYoung
  obtain ⟨hn, _, hNU, hU2, hQ23, _, hQ3H3, _, _, hbudget, _, _⟩ := hgeo
  obtain ⟨hη, hYoung⟩ := hYoung
  have hNQ : GoldbachGRHBudget.narrow n ≤ Q3 n := (hNU.trans hU2.le).trans hQ23
  have hNH : GoldbachGRHBudget.narrow n ≤ H3 n := hNQ.trans hQ3H3
  let osc (t : ℝ) := GoldbachFourthMoment.phase (-(n : ℝ) * t)
  have hOsc : Continuous osc := by unfold osc GoldbachFourthMoment.phase; fun_prop
  have hS : Continuous (GoldbachFourthMoment.primeSum n) := by
    unfold GoldbachFourthMoment.primeSum GoldbachFourthMoment.phase
    fun_prop
  have hF : Continuous (GoldbachGRHApproximation.integrand n) := (hS.pow 2).mul hOsc
  rw [GoldbachGRHArcs.integrate_difference_eq_sum hNQ hNH hbudget _ hF, signedModel3,
    ← Finset.sum_sub_distrib]
  have hsplit (i : ℕ × ℕ) :
      (∫ t in GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H3 n) i,
          GoldbachGRHApproximation.integrand n t) -
        (∫ t in GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H3 n) i,
          GoldbachGRHModel.model n i t ^ 2 * osc t) =
      ∫ t in GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H3 n) i,
        (GoldbachFourthMoment.primeSum n t ^ 2 - GoldbachGRHModel.model n i t ^ 2) * osc t := by
    have hpart : GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H3 n) i ⊆ Set.Ioc (0 : ℝ) 1 :=
      Set.inter_subset_right
    have h1 : IntegrableOn (GoldbachGRHApproximation.integrand n)
        (GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H3 n) i) volume :=
      (hF.intervalIntegrable 0 1).1.mono_set hpart
    have hm : Continuous (fun t => GoldbachGRHModel.model n i t ^ 2 * osc t) :=
      ((GoldbachGRHModel.model_continuous n i).pow 2).mul hOsc
    have h2 : IntegrableOn (fun t => GoldbachGRHModel.model n i t ^ 2 * osc t)
        (GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H3 n) i) volume :=
      (hm.intervalIntegrable 0 1).1.mono_set hpart
    rw [← integral_sub h1 h2]
    simp [GoldbachGRHApproximation.integrand, osc, sub_mul]
  dsimp only [osc] at hsplit
  simp_rw [hsplit]
  apply (norm_sum_le _ _).trans
  apply (GoldbachGRHWindowEnergy.sum_setIntegral_square_difference_le
    (GoldbachGRHArcs.centers (Q3 n))
    (GoldbachGRHArcs.cell n (GoldbachGRHBudget.narrow n) (H3 n))
    (fun i _ => GoldbachGRHArcs.measurable_cell _ _ _ i)
    (fun _ _ => Set.inter_subset_right) (GoldbachGRHArcs.cell_disjoint hbudget)
    (GoldbachFourthMoment.primeSum n) (GoldbachGRHModel.model n) osc hS
    (fun i _ => GoldbachGRHModel.model_continuous n i) hOsc
    (fun t => le_of_eq (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (-(n : ℝ) * t)))) hη).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left hErr
      (add_nonneg zero_le_one (one_div_nonneg.mpr hη.le)))
    (mul_le_mul_of_nonneg_left (SqrtBandGRH.prime_energy_sharp n (by omega)) hη.le)).trans hYoung

private theorem model32_diff_formula :
    ∀ᶠ n : ℕ in atTop,
      signedModel3 n - SqrtBandGRH.signedModel2 n =
        (∑ q ∈ Finset.Icc 1 (SqrtBandGRH.Q2 n),
          GoldbachExplicitModeledMajor.coefficient q n *
            ((GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n (H3 n) q) -
              GoldbachGRHKernel.mass n
                (GoldbachGRHArcs.radius n (SqrtBandGRH.H2 n) q) : ℝ) : ℂ)) +
        ∑ q ∈ Finset.Ioc (SqrtBandGRH.Q2 n) (Q3 n),
          GoldbachExplicitModeledMajor.coefficient q n *
            ((GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n (H3 n) q) : ℝ) : ℂ) := by
  filter_upwards [sqrt3_geometry] with n hgeo
  obtain ⟨_, hN1, hNU, hU2, hQ23, _, hQ3H3, _, h24_3, _, hQ2H2, h24_2⟩ := hgeo
  rw [signedModel3, SqrtBandGRH.signedModel2,
    GoldbachGRHModelAssembly.sum_cell_model (by omega : 1 ≤ Q3 n)
      (by omega : GoldbachGRHBudget.narrow n ≤ H3 n) (by omega : H3 n ≤ n),
    GoldbachGRHModelAssembly.sum_cell_model (by omega : 1 ≤ SqrtBandGRH.Q2 n)
      (by omega : GoldbachGRHBudget.narrow n ≤ SqrtBandGRH.H2 n)
      (by omega : SqrtBandGRH.H2 n ≤ n)]
  have hsplit : Finset.Icc 1 (Q3 n) =
      Finset.Icc 1 (SqrtBandGRH.Q2 n) ∪ Finset.Ioc (SqrtBandGRH.Q2 n) (Q3 n) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (SqrtBandGRH.Q2 n))
      (Finset.Ioc (SqrtBandGRH.Q2 n) (Q3 n)) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · refine Finset.sum_congr rfl fun q _ => ?_
    unfold GoldbachGRHModelAssembly.massDifference
    split_ifs <;> push_cast <;> ring
  · refine Finset.sum_congr rfl fun q hq => ?_
    have hq_gt : ¬ q ≤ GoldbachGRHBudget.narrow n := by
      have := (Finset.mem_Ioc.mp hq).1
      omega
    rw [GoldbachGRHModelAssembly.massDifference, ite_eq_right hq_gt, sub_zero]

private theorem annulus32_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖∑ q ∈ Finset.Icc 1 (SqrtBandGRH.Q2 n),
          GoldbachExplicitModeledMajor.coefficient q n *
            ((GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n (H3 n) q) -
              GoldbachGRHKernel.mass n
                (GoldbachGRHArcs.radius n (SqrtBandGRH.H2 n) q) : ℝ) : ℂ)‖ ≤
        ε * (n : ℝ) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 1 / ε ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1 / ε)
  filter_upwards [sqrt3_geometry, sqrt3_size, hlog] with n hgeo hsize hl
  obtain ⟨hn, hN1, hNU, hU2, hQ23, hH23, hQ3H3, _, h24_3, hbudget, _, _⟩ := hgeo
  obtain ⟨-, hL⟩ := hsize
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hQ2_1 : 1 ≤ SqrtBandGRH.Q2 n := by omega
  have hQ3n : Q3 n ≤ n := by
    have h1 : Q3 n ≤ 2 * H3 n * Q3 n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hQ2n : SqrtBandGRH.Q2 n ≤ n := hQ23.trans hQ3n
  have hQ2R : (1 : ℝ) ≤ (SqrtBandGRH.Q2 n : ℝ) := by exact_mod_cast hQ2_1
  have hQ2_0 : (SqrtBandGRH.Q2 n : ℝ) ≠ 0 := by linarith
  have hL1 : (1 : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) := by
    exact_mod_cast Nat.log_pos (by decide) (by omega)
  have hL0 : (Nat.log 2 (n + 2) : ℝ) ≠ 0 := by linarith
  have hH2eq : (SqrtBandGRH.H2 n : ℝ) =
      256 * (SqrtBandGRH.Q2 n : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 2 := by
    unfold SqrtBandGRH.H2 GoldbachGRHBudget.narrow
    push_cast
    ring
  have hH2pos : 0 < (SqrtBandGRH.H2 n : ℝ) := by rw [hH2eq]; positivity
  have hH3R : 24 * (H3 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h24_3
  have hH23R : (SqrtBandGRH.H2 n : ℝ) ≤ (H3 n : ℝ) := by exact_mod_cast hH23
  have hterm (q : ℕ) (hq : q ∈ Finset.Icc 1 (SqrtBandGRH.Q2 n)) :
      ‖GoldbachExplicitModeledMajor.coefficient q n *
            ((GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n (H3 n) q) -
              GoldbachGRHKernel.mass n
                (GoldbachGRHArcs.radius n (SqrtBandGRH.H2 n) q) : ℝ) : ℂ)‖ ≤
        4 * (1 + Real.log (SqrtBandGRH.Q2 n : ℝ)) *
          ((n : ℝ) / (2 * (SqrtBandGRH.H2 n : ℝ))) := by
    obtain ⟨hq1, hqU⟩ := Finset.mem_Icc.mp hq
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqpos : 0 < (q : ℝ) := by linarith
    have hqn : 0 < (q : ℝ) * (n : ℝ) := by positivity
    have hr1 : 0 < GoldbachGRHArcs.radius n (SqrtBandGRH.H2 n) q := by
      unfold GoldbachGRHArcs.radius; positivity
    have hr12 : GoldbachGRHArcs.radius n (SqrtBandGRH.H2 n) q ≤
        GoldbachGRHArcs.radius n (H3 n) q := by
      unfold GoldbachGRHArcs.radius
      exact div_le_div_of_nonneg_right hH23R hqn.le
    have hr2 : GoldbachGRHArcs.radius n (H3 n) q ≤ 1 / 2 := by
      unfold GoldbachGRHArcs.radius
      rw [div_le_iff₀ hqn]
      nlinarith only [mul_le_mul_of_nonneg_right hqR hnpos.le, hH3R, hnpos]
    have hm := GoldbachGRHKernel.mass_mono n hr1.le hr12
    have hl2 := (GoldbachGRHKernel.mass_loss n (hr1.trans_le hr12) hr2).1
    have hl1 := (GoldbachGRHKernel.mass_loss n hr1 (hr12.trans hr2)).2
    have hinv : 1 / (2 * GoldbachGRHArcs.radius n (SqrtBandGRH.H2 n) q) =
        (q : ℝ) * ((n : ℝ) / (2 * (SqrtBandGRH.H2 n : ℝ))) := by
      unfold GoldbachGRHArcs.radius
      field_simp
    have hc := BandTail.coeff_norm_le q n hq1
    have hrat := SqrtBandGRH.ratio_totient_le q (SqrtBandGRH.Q2 n) hq1 hqU
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc
      _ ≤ 1 / (q.totient : ℝ) *
            ((q : ℝ) * ((n : ℝ) / (2 * (SqrtBandGRH.H2 n : ℝ)))) :=
          mul_le_mul hc (by linarith) (by linarith) (by positivity)
      _ = (q : ℝ) / (q.totient : ℝ) * ((n : ℝ) / (2 * (SqrtBandGRH.H2 n : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrat (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, hH2eq]
  have hlogU : Real.log (SqrtBandGRH.Q2 n : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) :=
    (Real.log_le_log (by linarith) (by exact_mod_cast hQ2n)).trans hL
  have hεL : 1 ≤ ε * (Nat.log 2 (n + 2) : ℝ) := by
    have h := (div_le_iff₀ hε).1 (hl.trans hL)
    linarith
  have e : (SqrtBandGRH.Q2 n : ℝ) *
      (4 * (1 + Real.log (SqrtBandGRH.Q2 n : ℝ)) *
        ((n : ℝ) / (2 * (256 * (SqrtBandGRH.Q2 n : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 2)))) =
      (1 + Real.log (SqrtBandGRH.Q2 n : ℝ)) * (n : ℝ) /
        (128 * (Nat.log 2 (n + 2) : ℝ) ^ 2) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  have h3 : 0 ≤ ε * (n : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 2 := by positivity
  calc
    (1 + Real.log (SqrtBandGRH.Q2 n : ℝ)) * (n : ℝ)
        ≤ 2 * (Nat.log 2 (n + 2) : ℝ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hnpos.le
    _ ≤ 2 * (Nat.log 2 (n + 2) : ℝ) * (n : ℝ) * (ε * (Nat.log 2 (n + 2) : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hεL
    _ ≤ ε * (n : ℝ) * (128 * (Nat.log 2 (n + 2) : ℝ) ^ 2) := by nlinarith only [h3]

private theorem q3_log_bounds :
    ∀ᶠ n : ℕ in atTop,
      GoldbachGRHBudget.cutoff n ≤ SqrtBandGRH.Q2 n ∧
        Real.log ((Q3 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
  filter_upwards [sqrt3_geometry] with n hgeo
  obtain ⟨_, hN1, hNU, hU2, hQ23, _, hQ3H3, _, _, hbudget, _, _⟩ := hgeo
  refine ⟨hU2.le, ?_⟩
  have hQ3pos : 0 < Q3 n := by omega
  have hQ3n : Q3 n ≤ n := by
    have hmul : Q3 n ≤ 2 * H3 n * Q3 n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  exact Real.log_le_log (by exact_mod_cast hQ3pos) (by exact_mod_cast hQ3n)

private theorem coefficient_tail32_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∑ q ∈ Finset.Ioc (SqrtBandGRH.Q2 n) (Q3 n),
        ‖GoldbachExplicitModeledMajor.coefficient q n‖) ≤ ε := by
  obtain ⟨C, hC, hT⟩ := SqrtBandGRH.sqfree_divisor_tail
  filter_upwards [q3_log_bounds, eventually_ge_atTop 3,
    GoldbachGRHBudget.eventually_log_pow_le 2 (1 / 6) (ε / 2048) (by norm_num) (by positivity),
    GoldbachGRHBudget.eventually_log_pow_le 1 (1 / 24) (ε / (128 * C)) (by norm_num)
      (by positivity)] with n hqb hn h1 h2
  obtain ⟨hU2, hUn⟩ := hqb
  have hsub : Finset.Ioc (SqrtBandGRH.Q2 n) (Q3 n) ⊆
      Finset.Ioc (GoldbachGRHBudget.cutoff n) (Q3 n) :=
    Finset.Ioc_subset_Ioc_left hU2
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans ?_
  have hx : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hl1 : 1 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
  have ht1 : 1 ≤ (n : ℝ) ^ (1 / 24 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have e4 : (n : ℝ) ^ (1 / 6 : ℝ) = ((n : ℝ) ^ (1 / 24 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  have e8 : (n : ℝ) ^ (1 / 3 : ℝ) = ((n : ℝ) ^ (1 / 24 : ℝ)) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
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
    rw [hX]
    exact Nat.lt_floor_add_one _
  have hMM : M * M ≤ X := by rw [hM]; exact Nat.sqrt_le X
  have hXM : X + 1 ≤ 4 * M * M := by
    have h := Nat.lt_succ_sqrt X
    rw [← hM] at h
    simp only [Nat.succ_eq_add_one] at h
    nlinarith only [h, hM1]
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hXMr : (X : ℝ) + 1 ≤ 4 * (M : ℝ) * (M : ℝ) := by exact_mod_cast hXM
  have h4 : ((n : ℝ) ^ (1 / 24 : ℝ)) ^ 4 < 2 * (M : ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [e8] at hXr
    nlinarith only [hXr, hXMr]
  have b1 := SqrtBandGRH.sum_inv_totient_le (Q3 n)
  obtain ⟨b4, b2⟩ := SqrtBandGRH.inv_totient_sq_sums M (Q3 n) hM1
  have b3 := hT n M (by omega) hM1
  have hP := SqrtBandGRH.coefficient_pair_bound n X (Q3 n) M (by omega) hMM
  exact hP.trans (SqrtBandGRH.coefficient_tail_small_aux ε C (Real.log (n : ℝ))
    ((n : ℝ) ^ (1 / 24 : ℝ)) (M : ℝ) (Real.sqrt (M : ℝ)) (Real.log ((Q3 n : ℕ) : ℝ))
    _ _ _ _ hε hC hl1 ht1 hMr (Real.sqrt_pos.mpr (by linarith)) (Real.sq_sqrt (by linarith))
    h4 h1 h2 hUn (Finset.sum_nonneg (fun _ _ => by positivity))
    (Finset.sum_nonneg (fun _ _ => by positivity)) b1 b2 b3 b4)

private theorem tail32_term_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖∑ q ∈ Finset.Ioc (SqrtBandGRH.Q2 n) (Q3 n),
          GoldbachExplicitModeledMajor.coefficient q n *
            ((GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n (H3 n) q) : ℝ) : ℂ)‖ ≤
        ε * (n : ℝ) := by
  have h2 : 0 < ε / 2 := by positivity
  filter_upwards [sqrt3_geometry, coefficient_tail32_small (ε / 2) h2] with n hgeo hc
  obtain ⟨hn, hN1, hNU, hU2, hQ23, _, hQ3H3, _, h24, _, _, _⟩ := hgeo
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hH : 0 < H3 n := by omega
  have hHR : (0 : ℝ) < (H3 n : ℝ) := by exact_mod_cast hH
  have h24R : 24 * (H3 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h24
  have hm (q : ℕ) (hq : q ∈ Finset.Ioc (SqrtBandGRH.Q2 n) (Q3 n)) :
      ‖GoldbachExplicitModeledMajor.coefficient q n *
          ((GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n (H3 n) q) : ℝ) : ℂ)‖ ≤
        ‖GoldbachExplicitModeledMajor.coefficient q n‖ * ((n : ℝ) + 1) := by
    obtain ⟨hq1, _⟩ := Finset.mem_Ioc.mp hq
    have hq0 : 1 ≤ q := by omega
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    have hqn : (0 : ℝ) < (q : ℝ) * (n : ℝ) := mul_pos (by linarith) (by linarith)
    have hqn1 : 1 * (n : ℝ) ≤ (q : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hqR (by linarith)
    have hr : 0 < GoldbachGRHArcs.radius n (H3 n) q := div_pos hHR hqn
    have hr2 : GoldbachGRHArcs.radius n (H3 n) q ≤ 1 / 2 := by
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
  calc
    _ ≤ ∑ q ∈ Finset.Ioc (SqrtBandGRH.Q2 n) (Q3 n),
          ‖GoldbachExplicitModeledMajor.coefficient q n *
            ((GoldbachGRHKernel.mass n (GoldbachGRHArcs.radius n (H3 n) q) : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.Ioc (SqrtBandGRH.Q2 n) (Q3 n),
          ‖GoldbachExplicitModeledMajor.coefficient q n‖ * ((n : ℝ) + 1) :=
        Finset.sum_le_sum hm
    _ = (∑ q ∈ Finset.Ioc (SqrtBandGRH.Q2 n) (Q3 n),
          ‖GoldbachExplicitModeledMajor.coefficient q n‖) * ((n : ℝ) + 1) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ ε / 2 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hc (by linarith)
    _ ≤ ε * (n : ℝ) := hfin

private theorem model32_diff_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖signedModel3 n - SqrtBandGRH.signedModel2 n‖ ≤ ε * (n : ℝ) := by
  have h2 : 0 < ε / 2 := by positivity
  filter_upwards [model32_diff_formula, annulus32_small (ε / 2) h2, tail32_term_small (ε / 2) h2]
    with n hf ha ht
  rw [hf]
  calc
    _ ≤ _ + _ := norm_add_le _ _
    _ ≤ ε / 2 * (n : ℝ) + ε / 2 * (n : ℝ) := add_le_add ha ht
    _ = ε * (n : ℝ) := by ring

private theorem shell_norm_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖∫ t in (0 : ℝ)..1,
        (GoldbachGRHArcs.cap n (Q3 n) (H3 n) \
          GoldbachGRHArcs.cap n (SqrtBandGRH.Q2 n) (SqrtBandGRH.H2 n)).indicator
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
  filter_upwards [sqrt3_geometry, sqrt3_signed_model_error (ε / 3) h3,
    model32_diff_small (ε / 3) h3, SqrtBandGRH.sqrt_signed_model_error (ε / 3) h3]
    with n hgeo h1 h2 h4
  obtain ⟨_, _, hNU, hU2, hQ23, hH23, _, _, _, _, hQ2H2, _⟩ := hgeo
  have hNQ2 : GoldbachGRHBudget.narrow n ≤ SqrtBandGRH.Q2 n := hNU.trans hU2.le
  have hNH2 : GoldbachGRHBudget.narrow n ≤ SqrtBandGRH.H2 n := hNQ2.trans hQ2H2
  have hs := SqrtBandGRH.band_split_aux
    (GoldbachGRHArcs.cap n (GoldbachGRHBudget.narrow n) (GoldbachGRHBudget.narrow n))
    (GoldbachGRHArcs.cap n (SqrtBandGRH.Q2 n) (SqrtBandGRH.H2 n))
    (GoldbachGRHArcs.cap n (Q3 n) (H3 n))
    (GoldbachGRHArcs.measurable_cap _ _ _)
    (GoldbachGRHArcs.measurable_cap _ _ _)
    (GoldbachGRHArcs.measurable_cap _ _ _)
    (GoldbachGRHArcs.cap_mono hNQ2 hNH2)
    (GoldbachGRHArcs.cap_mono hQ23 hH23)
    (GoldbachGRHApproximation.integrand n)
    (SqrtBandGRH.band_offdiag_small_aux1 n)
  rw [hs]
  have h := key _ _ _ _ _ h1 h2 h4
  calc
    _ ≤ 3 * (ε / 3 * (n : ℝ)) := h
    _ = ε * (n : ℝ) := by ring

private theorem shell_set_eq :
    ∀ᶠ n : ℕ in atTop,
      (GoldbachGRHArcs.cap n (SqrtBandGRH.Q2 n) (SqrtBandGRH.H2 n) ∪
        GoldbachGRHArcs.cap n (GoldbachGRHBudget.cutoff n) (GoldbachGRHBudget.width n))ᶜ ∩
        GoldbachGRHArcs.cap n (Q3 n) (H3 n) =
      GoldbachGRHArcs.cap n (Q3 n) (H3 n) \
        GoldbachGRHArcs.cap n (SqrtBandGRH.Q2 n) (SqrtBandGRH.H2 n) := by
  filter_upwards [sqrt3_geometry] with n hgeo
  obtain ⟨_, _, _, hU2, _, _, _, hWH, _, _, _, _⟩ := hgeo
  have hsub := GoldbachGRHArcs.cap_mono (n := n) hU2.le hWH
  rw [Set.union_eq_left.mpr hsub, Set.inter_comm, Set.sdiff_eq]

end Draftf7512e0eAux

theorem Conjectures.Cuts.Taskf7512e0eca9458d7ab2fda0a : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x1 x5) : ℂ) * x2 ((↑x5 : ℝ) * x4); have x4 : ℕ → ℕ → ℝ → ℂ := fun (x4 x5 : ℕ) (x6 : ℝ) => x3 x4 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x5 : ℕ → ℕ → Set ℝ := fun (x5 x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x5 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x5 * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => x5 ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊ x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => x5 ⌊√(↑x7 : ℝ) / (↑(Nat.log (2 : ℕ) (x7 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊ x7; have x8 : Set ℝ → ℕ → ℕ → ℂ := fun (x8 : Set ℝ) (x9 x10 : ℕ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), x8.indicator (x4 x9 x10) x11; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → -(x9 / (2 : ℝ) * (↑x12 : ℝ)) ≤ (x8 ((x7 x12 ∪ x6 x12)ᶜ ∩ x5 ((4 : ℕ) * ⌊√(↑x12 : ℝ) / (↑(Nat.log (2 : ℕ) (x12 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊) x12) x12 x12).re) := by
  dsimp only
  intro x9 hx9
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (Draftf7512e0eAux.shell_set_eq.and
      (Draftf7512e0eAux.shell_norm_small (x9 / 2) (by positivity)))
  refine ⟨N, fun n hn _ => ?_⟩
  obtain ⟨hset, hnorm⟩ := hN n hn
  change -(x9 / 2 * (n : ℝ)) ≤ (∫ t in (0 : ℝ)..1,
    ((GoldbachGRHArcs.cap n (SqrtBandGRH.Q2 n) (SqrtBandGRH.H2 n) ∪
      GoldbachGRHArcs.cap n (GoldbachGRHBudget.cutoff n) (GoldbachGRHBudget.width n))ᶜ ∩
      GoldbachGRHArcs.cap n (Draftf7512e0eAux.Q3 n) (Draftf7512e0eAux.H3 n)).indicator
      (GoldbachGRHApproximation.integrand n) t).re
  rw [hset]
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1
