import Mathlib
import Main
import Conjectures.Cuts.Task5aa871ac442c97a2fb9b9b80

namespace WideRemainderInnerFloor

open Filter Finset MeasureTheory

/-- Reduced fractions a/q with Q < q ≤ P, as a finite index set. -/
def idx (Q P : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ioc Q P).sigma (fun q => (range (q + 1)).filter (fun a => a.Coprime q))

/-- The closed arc of radius δ q around a/q. -/
noncomputable def arcI (δ : ℕ → ℝ) (i : Σ _ : ℕ, ℕ) : Set ℝ :=
  Set.Icc ((i.2 : ℝ) / i.1 - δ i.1) ((i.2 : ℝ) / i.1 + δ i.1)

theorem mem_idx {Q P : ℕ} (i : Σ _ : ℕ, ℕ) :
    i ∈ idx Q P ↔ Q < i.1 ∧ i.1 ≤ P ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1 := by
  simp only [idx, Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, by omega, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, by omega, h4⟩

theorem arcs_eq_iUnion (Q P : ℕ) (δ : ℕ → ℝ) :
    {x : ℝ | ∃ q a : ℕ, Q < q ∧ q ≤ P ∧ 1 ≤ q ∧ a ≤ q ∧ a.Coprime q ∧
        |x - (a : ℝ) / q| ≤ δ q} = ⋃ i ∈ idx Q P, arcI δ i := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, arcI, Set.mem_Icc, exists_prop]
  constructor
  · rintro ⟨q, a, h1, h2, -, h4, h5, h6⟩
    refine ⟨⟨q, a⟩, (mem_idx _).2 ⟨h1, h2, h4, h5⟩, ?_⟩
    rw [abs_le] at h6; constructor <;> linarith [h6.1, h6.2]
  · rintro ⟨⟨q, a⟩, hi, hx⟩
    obtain ⟨h1, h2, h4, h5⟩ := (mem_idx _).1 hi
    simp only at h1 h2 h4 h5 hx
    refine ⟨q, a, h1, h2, by omega, h4, h5, ?_⟩
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]

theorem arcI_subset (Q P : ℕ) (δ : ℕ → ℝ) (hQ1 : 1 ≤ Q)
    (hsmall : ∀ q : ℕ, Q < q → q ≤ P → δ q < 1 / (q : ℝ)) :
    ∀ i ∈ idx Q P, arcI δ i ⊆ Set.Ioc 0 1 := by
  intro i hi x hx
  simp only [arcI, Set.mem_Icc] at hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨h1, h2, h3, h4⟩ := (mem_idx i).1 hi
  have hq : (2 : ℝ) ≤ i.1 := by exact_mod_cast (show 2 ≤ i.1 by omega)
  have ha1 : 1 ≤ i.2 := by
    by_contra h0
    have h00 : i.2 = 0 := by omega
    rw [h00, Nat.coprime_zero_left] at h4; omega
  have ha2 : i.2 + 1 ≤ i.1 := by
    by_contra h0
    have h00 : i.2 = i.1 := by omega
    rw [h00, Nat.coprime_self] at h4; omega
  have hs := hsmall i.1 h1 h2
  have hq0 : (0 : ℝ) < i.1 := by linarith
  have ha1' : (1 : ℝ) ≤ i.2 := by exact_mod_cast ha1
  have ha2' : (i.2 : ℝ) + 1 ≤ i.1 := by exact_mod_cast ha2
  have e1 : 1 / (i.1 : ℝ) ≤ (i.2 : ℝ) / i.1 := div_le_div_of_nonneg_right ha1' hq0.le
  have e2 : (i.2 : ℝ) / i.1 + 1 / (i.1 : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one hq0]; exact ha2'
  constructor <;> linarith

theorem one_le_abs_sub_of_ne {m k : ℕ} (h : m ≠ k) : (1 : ℝ) ≤ |(m : ℝ) - k| := by
  rcases lt_or_gt_of_ne h with h | h
  · have h' : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · have h' : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith

theorem arcI_disjoint (Q P : ℕ) (δ : ℕ → ℝ) (hQ1 : 1 ≤ Q)
    (hsep : ∀ q q' : ℕ, Q < q → q ≤ P → Q < q' → q' ≤ P → δ q + δ q' < 1 / ((q : ℝ) * q')) :
    (↑(idx Q P) : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint (arcI δ) := by
  rintro ⟨q, a⟩ hi ⟨q', a'⟩ hj hne
  obtain ⟨h1, h2, h3, h4⟩ := (mem_idx _).1 (Finset.mem_coe.1 hi)
  obtain ⟨h1', h2', h3', h4'⟩ := (mem_idx _).1 (Finset.mem_coe.1 hj)
  simp only at h1 h2 h3 h4 h1' h2' h3' h4'
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq' : (0 : ℝ) < q' := by exact_mod_cast (show 0 < q' by omega)
  have hcross : a * q' ≠ a' * q := by
    intro heq
    have d1 : q ∣ q' := (Nat.Coprime.symm h4).dvd_of_dvd_mul_left ⟨a', by rw [heq]; ring⟩
    have d2 : q' ∣ q := (Nat.Coprime.symm h4').dvd_of_dvd_mul_left ⟨a, by rw [← heq]; ring⟩
    have hqq : q = q' := Nat.dvd_antisymm d1 d2
    subst hqq
    have haa : a = a' := Nat.eq_of_mul_eq_mul_right (by omega) heq
    subst haa
    exact hne rfl
  have hgap : 1 / ((q : ℝ) * q') ≤ |(a : ℝ) / q - (a' : ℝ) / q'| := by
    have h1 := one_le_abs_sub_of_ne hcross
    push_cast at h1
    have hfr : (a : ℝ) / q - (a' : ℝ) / q' = ((a : ℝ) * q' - a' * q) / (q * q') := by
      field_simp
    rw [hfr, abs_div, abs_of_pos (mul_pos hq hq')]
    exact div_le_div_of_nonneg_right h1 (mul_pos hq hq').le
  have hs := hsep q q' h1 h2 h1' h2'
  show Disjoint (arcI δ ⟨q, a⟩) (arcI δ ⟨q', a'⟩)
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [arcI, Set.mem_Icc] at hx hx'
  have hle : |(a : ℝ) / q - (a' : ℝ) / q'| ≤ δ q + δ q' := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  linarith

theorem sum_idx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q P : ℕ) (δ : ℕ → ℝ)
    (hδ0 : ∀ q : ℕ, 0 ≤ δ q) (g : ℕ → ℕ → ℝ → E) :
    (∑ i ∈ idx Q P, ∫ t in arcI δ i, g i.1 i.2 t) =
      ∑ q ∈ Ioc Q P, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        ∫ t in ((a : ℝ) / q - δ q)..((a : ℝ) / q + δ q), g q a t := by
  rw [idx, Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [intervalIntegral.integral_of_le (by linarith [hδ0 q]), ← integral_Icc_eq_integral_Ioc]
  rfl

theorem arcs_integral_idx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q P : ℕ) (δ : ℕ → ℝ) (hQ1 : 1 ≤ Q)
    (hsep : ∀ q q' : ℕ, Q < q → q ≤ P → Q < q' → q' ≤ P → δ q + δ q' < 1 / ((q : ℝ) * q'))
    (hsmall : ∀ q : ℕ, Q < q → q ≤ P → δ q < 1 / (q : ℝ))
    (f : ℝ → E) (hf : Continuous f) :
    ∫ t in (0 : ℝ)..1, {x : ℝ | ∃ q a : ℕ, Q < q ∧ q ≤ P ∧ 1 ≤ q ∧ a ≤ q ∧ a.Coprime q ∧
        |x - (a : ℝ) / q| ≤ δ q}.indicator f t
      = ∑ i ∈ idx Q P, ∫ t in arcI δ i, f t := by
  have hsub : (⋃ i ∈ idx Q P, arcI δ i) ⊆ Set.Ioc 0 1 := by
    intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨i, hi, hx⟩ := hx
    exact arcI_subset Q P δ hQ1 hsmall i hi hx
  have hmeas : MeasurableSet (⋃ i ∈ idx Q P, arcI δ i) :=
    Finset.measurableSet_biUnion _ (fun i _ => measurableSet_Icc)
  rw [arcs_eq_iUnion, intervalIntegral.integral_of_le zero_le_one, integral_indicator hmeas,
    Measure.restrict_restrict hmeas, Set.inter_eq_left.2 hsub]
  exact integral_biUnion_finset (idx Q P) (fun i _ => measurableSet_Icc)
    (arcI_disjoint Q P δ hQ1 hsep) (fun i _ => hf.integrableOn_Icc)

open GoldbachFourthMoment (phase primeSum primeWeight)
open GoldbachGRHBudget (narrow cutoff width)
open GoldbachGRHKernel (kernel)

/-- Inner radius of the arc at denominator q. -/
noncomputable def rho (n q : ℕ) : ℝ := (narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))

/-- Local model of the prime sum on the arc around a/q. -/
noncomputable def mdl (n q a : ℕ) (t : ℝ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ) * kernel n (t - (a : ℝ) / (q : ℝ))

theorem rho_nonneg (n q : ℕ) : 0 ≤ rho n q := by unfold rho; positivity

theorem mdl_continuous (n q a : ℕ) : Continuous (mdl n q a) := by
  unfold mdl
  exact continuous_const.mul
    ((GoldbachGRHKernel.kernel_continuous n).comp (continuous_id.sub continuous_const))

/-- The inner numerator is below the wide width. -/
theorem num_le_width (n : ℕ) (hn : 1 ≤ n) (hU : 1 ≤ cutoff n) :
    (narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) ≤ (width n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsix : (n : ℝ) ^ (1 / 6 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hfloor : (n : ℝ) ^ (1 / 3 : ℝ) < (cutoff n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hge : (1 : ℝ) ≤ (cutoff n : ℝ) := by exact_mod_cast hU
  have hQn : (0 : ℝ) ≤ (narrow n : ℝ) := Nat.cast_nonneg _
  have hw : (width n : ℝ) = 256 * (cutoff n : ℝ) * (narrow n : ℝ) := by
    unfold width; push_cast; ring
  rw [hw]
  nlinarith

theorem fifth_le_cutoff {n : ℕ} (hn : 1 ≤ n) : ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ ≤ cutoff n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))

/-- Mean square of the deviation from the local model on the inner arcs, under GRH. -/
theorem energy (hGRH : Goldbach.GRH) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Finset ℕ, s ⊆ Icc 1 (cutoff n) →
      (∑ q ∈ s, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        ∫ t in ((a : ℝ) / q - rho n q)..((a : ℝ) / q + rho n q),
          ‖primeSum n t - mdl n q a t‖ ^ 2) ≤ (n : ℝ) ^ (5 / 6 : ℝ) := by
  obtain ⟨C, hC, hfreq⟩ := GoldbachGRHAnalytic.per_denominator_energy hGRH
  have hC₁ : 0 < 6 * C := by positivity
  filter_upwards [GoldbachGRHBudget.eventual_geometry,
    GoldbachGRHBudget.eventually_wide_energy (6 * C) hC₁] with n hgeo hlarge
  obtain ⟨hn, hQ, hQU, hUn, hHn, _⟩ := hgeo
  intro s hs
  have hUH := GoldbachGRHBudget.width_ge_cutoff n hQ
  have hU₀ : 1 ≤ cutoff n := hQ.trans hQU
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hH : 0 < width n := hU₀.trans hUH
  have hHR : (0 : ℝ) < (width n : ℝ) := by exact_mod_cast hH
  have hHnR : 24 * (width n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hHn
  have hlog : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have ht := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hnR
    linarith [Real.log_two_gt_d9]
  have hnum := num_le_width n (by omega) hU₀
  let L := Real.log (n : ℝ)
  let D (q a : ℕ) : ℝ := ∫ t in ((a : ℝ) / q - rho n q)..((a : ℝ) / q + rho n q),
    ‖primeSum n t - mdl n q a t‖ ^ 2
  have hD0 (q a : ℕ) : 0 ≤ D q a :=
    intervalIntegral.integral_nonneg (by linarith [rho_nonneg n q]) (fun _ _ => by positivity)
  have hq (q : ℕ) (hq : q ∈ Icc 1 (cutoff n)) :
      (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), D q a) ≤
        2 * C * (width n : ℝ) ^ 2 / (q : ℝ) * L ^ 4 := by
    obtain ⟨hq1, hqU⟩ := Finset.mem_Icc.mp hq
    let : NeZero q := ⟨(show 0 < q by omega).ne'⟩
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqpos : 0 < (q : ℝ) := by linarith
    let r : ℝ := (width n : ℝ) / ((q : ℝ) * (n : ℝ))
    have hr : 0 < r := by dsimp only [r]; positivity
    have hr₁ : r ≤ 1 / 24 := by
      apply (div_le_iff₀ (by positivity : 0 < (q : ℝ) * (n : ℝ))).2
      have hqn := mul_le_mul_of_nonneg_right hqR hnpos.le
      nlinarith only [hqn, hHnR]
    have hr₂ : 1 ≤ ((n + 1 : ℕ) : ℝ) * r := by
      have hqH : (q : ℝ) ≤ (width n : ℝ) := by exact_mod_cast hqU.trans hUH
      have hprod := mul_le_mul_of_nonneg_right hqH hnpos.le
      have hnon : 0 ≤ (width n : ℝ) := by positivity
      dsimp only [r]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by positivity : 0 < (q : ℝ) * (n : ℝ))).2
      push_cast
      nlinarith only [hprod, hnon]
    have hρ0 : 0 ≤ rho n q := rho_nonneg n q
    have hρr : rho n q ≤ r := by
      unfold rho
      dsimp only [r]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    let E (a : ZMod q) : ℝ :=
      ∫ β in (-r)..r, ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff a) β‖ ^ 2
    have hE (a : ZMod q) : 0 ≤ E a :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)
    have hcell (a : ℕ) (ha : a ∈ (range (q + 1)).filter (fun a => a.Coprime q)) :
        D q a ≤ E (a : ZMod q) := by
      have hunit := (ZMod.isUnit_iff_coprime a q).2 (Finset.mem_filter.mp ha).2
      let G (β : ℝ) : ℝ :=
        ‖GoldbachWindow.poly (n + 1) (GoldbachGRHAnalytic.errorCoeff (a : ZMod q)) β‖ ^ 2
      have hGc : Continuous G := by unfold G GoldbachWindow.poly phase; fun_prop
      have hG₀ (t : ℝ) : 0 ≤ G t := by unfold G; positivity
      have ht (t : ℝ) : G (t - (a : ℝ) / q) = ‖primeSum n t - mdl n q a t‖ ^ 2 := by
        unfold G
        rw [GoldbachGRHAnalytic.shifted_error_eq,
          GoldbachGRHWindow.additiveModel_eq_moebius _ hunit]
        unfold mdl
        have ha' : ((a : ℝ) / q) + (t - (a : ℝ) / q) = t := by ring
        rw [ha']
      calc D q a = ∫ t in ((a : ℝ) / q - rho n q)..((a : ℝ) / q + rho n q),
              G (t - (a : ℝ) / q) := by
            simp only [D, ht]
        _ = ∫ β in (-rho n q)..(rho n q), G β := by
            rw [intervalIntegral.integral_comp_sub_right (fun β => G β) ((a : ℝ) / q)]
            congr 1 <;> ring
        _ ≤ ∫ β in (-r)..r, G β :=
            intervalIntegral.integral_mono_interval (neg_le_neg hρr) (by linarith) hρr
              (Eventually.of_forall hG₀) (hGc.intervalIntegrable _ _)
    calc
      _ ≤ ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), E (a : ZMod q) :=
        Finset.sum_le_sum hcell
      _ ≤ 2 * (∑ a : ZMod q, E a) := GoldbachGRHArcs.sum_numerators_le_real q E hE
      _ ≤ 2 * (C * (width n : ℝ) ^ 2 / (q : ℝ) * L ^ 4) :=
        mul_le_mul_of_nonneg_left (hfreq n q (width n) hn (hqU.trans hUn) hr hr₁ hr₂)
          (by norm_num)
      _ = _ := by ring
  have hlogU : Real.log (cutoff n : ℝ) ≤ L := Real.log_le_log
    (by exact_mod_cast (show 0 < cutoff n by omega)) (by exact_mod_cast hUn)
  have hhar : (∑ q ∈ Icc 1 (cutoff n), 1 / (q : ℝ)) ≤ 3 * L := by
    have ht := GoldbachGRHBudget.harmonic_le (cutoff n)
    change (1 / 2 : ℝ) ≤ L at hlog
    linarith
  have hscale : 0 ≤ 2 * C * (width n : ℝ) ^ 2 * L ^ 4 := by dsimp [L]; positivity
  calc
    (∑ q ∈ s, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), D q a)
        ≤ ∑ q ∈ Icc 1 (cutoff n),
            ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), D q a :=
      Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun q _ _ => Finset.sum_nonneg (fun a _ => hD0 q a))
    _ ≤ ∑ q ∈ Icc 1 (cutoff n), 2 * C * (width n : ℝ) ^ 2 / (q : ℝ) * L ^ 4 :=
      Finset.sum_le_sum hq
    _ = (2 * C * (width n : ℝ) ^ 2 * L ^ 4) * (∑ q ∈ Icc 1 (cutoff n), 1 / (q : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ ≤ (2 * C * (width n : ℝ) ^ 2 * L ^ 4) * (3 * L) := mul_le_mul_of_nonneg_left hhar hscale
    _ = (6 * C) * (width n : ℝ) ^ 2 * L ^ 5 := by ring
    _ ≤ _ := hlarge

end WideRemainderInnerFloor

namespace WideRemainderInnerFloor

open Filter Finset MeasureTheory
open GoldbachFourthMoment (phase primeSum primeWeight)
open GoldbachGRHBudget (narrow cutoff width)
open GoldbachGRHKernel (kernel)

/-- The inner arcs with denominators in (narrow n, P]. -/
def zone (n P : ℕ) : Set ℝ :=
  {x : ℝ | ∃ q a : ℕ, narrow n < q ∧ q ≤ P ∧ 1 ≤ q ∧ a ≤ q ∧ a.Coprime q ∧
    |x - (a : ℝ) / q| ≤ rho n q}

/-- Twisted square of the prime sum. -/
noncomputable def fS (n : ℕ) (t : ℝ) : ℂ := primeSum n t ^ 2 * phase (-(n : ℝ) * t)

/-- Sum over the arcs of the integrals of the twisted squared local model. -/
noncomputable def modelSum (n P : ℕ) : ℂ :=
  ∑ q ∈ Ioc (narrow n) P, ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
    ∫ t in ((a : ℝ) / q - rho n q)..((a : ℝ) / q + rho n q),
      mdl n q a t ^ 2 * phase (-(n : ℝ) * t)

/-- Arc separation for large n. -/
theorem eventual_sep : ∀ᶠ n : ℕ in atTop,
    1 ≤ n ∧ 2 * (cutoff n : ℝ) * ((narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) < (n : ℝ) := by
  filter_upwards [GoldbachGRHBudget.eventual_geometry] with n hgeo
  obtain ⟨hn, hQ, hQU, hUn, hHn, hbud⟩ := hgeo
  have hU₀ : 1 ≤ cutoff n := hQ.trans hQU
  have hnum := num_le_width n (by omega) hU₀
  have hbudR : 2 * (width n : ℝ) * (cutoff n : ℝ) < (n : ℝ) := by exact_mod_cast hbud
  have hU0 : (0 : ℝ) ≤ (cutoff n : ℝ) := Nat.cast_nonneg _
  refine ⟨by omega, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hnum hU0
  linarith

theorem sep_aux (w n q q' : ℝ) (hn : 0 < n) (hq : 0 < q) (hq' : 0 < q')
    (k : w * (q + q') < n) : w / (q * n) + w / (q' * n) < 1 / (q * q') := by
  have e1 : w / (q * n) + w / (q' * n) = w * (q + q') / (q * q' * n) := by
    field_simp
    ring
  have e2 : 1 / (q * q') = n / (q * q' * n) := by
    field_simp
  rw [e1, e2]
  exact div_lt_div_of_pos_right k (by positivity)

theorem sep_of (n P : ℕ) (hn : 1 ≤ n) (hP : P ≤ cutoff n)
    (hs : 2 * (cutoff n : ℝ) * ((narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) < (n : ℝ)) :
    (∀ q q' : ℕ, narrow n < q → q ≤ P → narrow n < q' → q' ≤ P →
        rho n q + rho n q' < 1 / ((q : ℝ) * q')) ∧
    (∀ q : ℕ, narrow n < q → q ≤ P → rho n q < 1 / (q : ℝ)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hW0 : (0 : ℝ) ≤ (narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := by positivity
  have hqU : ∀ q : ℕ, q ≤ P → (q : ℝ) ≤ (cutoff n : ℝ) :=
    fun q hq => by exact_mod_cast hq.trans hP
  have key : ∀ q q' : ℕ, q ≤ P → q' ≤ P →
      (narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) * ((q : ℝ) + q') < n := by
    intro q q' hq hq'
    have h1 := hqU q hq
    have h2 := hqU q' hq'
    calc (narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) * ((q : ℝ) + q')
        ≤ (narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) * (2 * (cutoff n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hW0
      _ = 2 * (cutoff n : ℝ) * ((narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) := by ring
      _ < n := hs
  constructor
  · intro q q' h1 h2 h1' h2'
    have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hq' : (0 : ℝ) < q' := by exact_mod_cast (show 0 < q' by omega)
    exact sep_aux _ _ _ _ hnr hq hq' (key q q' h2 h2')
  · intro q h1 h2
    have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have k := key q q h2 h2
    have k' : (narrow n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) < n := by nlinarith
    unfold rho
    rw [div_lt_div_iff₀ (by positivity) hq]
    nlinarith

/-- Under GRH the twisted square integral over the inner arcs with denominators in
(narrow n, P] is the model sum up to o(n), uniformly in P ≤ cutoff n. -/
theorem approx (hGRH : Goldbach.GRH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, P ≤ cutoff n →
      ‖(∫ t in (0 : ℝ)..1, (zone n P).indicator (fS n) t) - modelSum n P‖ ≤ ε * (n : ℝ) := by
  filter_upwards [GoldbachGRHBudget.eventual_geometry, eventual_sep, energy hGRH,
    GoldbachGRHYoungBudget.eventually_young_budget ε hε] with n hgeo hsepn hErr hYoung
  obtain ⟨hn, hQ, hQU, hUn, hHn, hbudget⟩ := hgeo
  obtain ⟨hn1, hs⟩ := hsepn
  obtain ⟨hη, hYoung⟩ := hYoung
  intro P hP
  obtain ⟨hsep, hsmall⟩ := sep_of n P hn1 hP hs
  let η := (n : ℝ) ^ (-1 / 12 : ℝ)
  let osc (t : ℝ) : ℂ := phase (-(n : ℝ) * t)
  have hOsc : Continuous osc := by unfold osc phase; fun_prop
  have hS : Continuous (primeSum n) := by unfold primeSum phase; fun_prop
  have hF : Continuous (fS n) := (hS.pow 2).mul hOsc
  have hint : (∫ t in (0 : ℝ)..1, (zone n P).indicator (fS n) t) =
      ∑ i ∈ idx (narrow n) P, ∫ t in arcI (rho n) i, fS n t :=
    arcs_integral_idx (narrow n) P (rho n) hQ hsep hsmall (fS n) hF
  have hmod : modelSum n P =
      ∑ i ∈ idx (narrow n) P, ∫ t in arcI (rho n) i, mdl n i.1 i.2 t ^ 2 * osc t :=
    (sum_idx (narrow n) P (rho n) (rho_nonneg n) (fun q a t => mdl n q a t ^ 2 * osc t)).symm
  rw [hint, hmod, ← Finset.sum_sub_distrib]
  have hsplit (i : Σ _ : ℕ, ℕ) :
      (∫ t in arcI (rho n) i, fS n t) -
        (∫ t in arcI (rho n) i, mdl n i.1 i.2 t ^ 2 * osc t) =
      ∫ t in arcI (rho n) i, (primeSum n t ^ 2 - mdl n i.1 i.2 t ^ 2) * osc t := by
    have h₁ : IntegrableOn (fS n) (arcI (rho n) i) volume := hF.integrableOn_Icc
    have hm : Continuous (fun t => mdl n i.1 i.2 t ^ 2 * osc t) :=
      ((mdl_continuous n i.1 i.2).pow 2).mul hOsc
    have h₂ : IntegrableOn (fun t => mdl n i.1 i.2 t ^ 2 * osc t) (arcI (rho n) i) volume :=
      hm.integrableOn_Icc
    rw [← integral_sub h₁ h₂]
    simp [fS, osc, sub_mul]
  simp_rw [hsplit]
  apply (norm_sum_le _ _).trans
  have hY := GoldbachGRHWindowEnergy.sum_setIntegral_square_difference_le
    (idx (narrow n) P) (arcI (rho n))
    (fun i _ => measurableSet_Icc)
    (arcI_subset (narrow n) P (rho n) hQ hsmall)
    (arcI_disjoint (narrow n) P (rho n) hQ hsep)
    (primeSum n) (fun i => mdl n i.1 i.2) osc hS (fun i _ => mdl_continuous n i.1 i.2) hOsc
    (fun t => le_of_eq (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (-(n : ℝ) * t)))) hη
  apply hY.trans
  have hE' : (∑ i ∈ idx (narrow n) P,
      ∫ t in arcI (rho n) i, ‖primeSum n t - mdl n i.1 i.2 t‖ ^ 2) ≤ (n : ℝ) ^ (5 / 6 : ℝ) := by
    rw [sum_idx (narrow n) P (rho n) (rho_nonneg n)
      (fun q a t => ‖primeSum n t - mdl n q a t‖ ^ 2)]
    apply hErr
    intro q hq
    rw [Finset.mem_Ioc] at hq
    rw [Finset.mem_Icc]
    exact ⟨by omega, hq.2.trans hP⟩
  apply (add_le_add (mul_le_mul_of_nonneg_left hE' (by positivity : 0 ≤ 1 + 1 / η))
    (mul_le_mul_of_nonneg_left (GoldbachGRHAnalytic.prime_sum_energy_le n hn) hη.le)).trans
  simpa only [η, mul_assoc] using hYoung

end WideRemainderInnerFloor

namespace WideRemainderInnerFloor

open Filter Finset MeasureTheory
open GoldbachFourthMoment (phase primeSum primeWeight)
open GoldbachGRHBudget (narrow cutoff width)
open GoldbachGRHKernel (kernel)

theorem shellLo_eq (n A : ℕ) : GoldbachInnerFloor.shellLo n A = zone n A := by
  ext t
  simp only [GoldbachInnerFloor.shellLo, zone, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, a, h1, h2, h3, h4, h5⟩
    exact ⟨q, a, h1, h2, by omega, h3, h4, h5⟩
  · rintro ⟨q, a, h1, h2, -, h3, h4, h5⟩
    exact ⟨q, a, h1, h2, h3, h4, h5⟩

theorem modelShell_eq (n A : ℕ) : GoldbachInnerFloor.modelShell n A = modelSum n A := by
  rw [← GoldbachInnerFloor.modelShell3_eq_modelShell]
  unfold GoldbachInnerFloor.modelShell3 modelSum
  refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun a _ => ?_))
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  have h1 : GoldbachInnerFloor.ram q 1 = (ArithmeticFunction.moebius q : ℂ) :=
    GoldbachExplicitModeledMajor.ram_one_eq_moebius q
  have h2 : GoldbachInnerFloor.K n (t - (a : ℝ) / (q : ℝ)) = kernel n (t - (a : ℝ) / (q : ℝ)) :=
    (GoldbachGRHKernel.kernel_eq_sum n _).symm
  show (GoldbachInnerFloor.ram q 1 / (q.totient : ℂ) *
      GoldbachInnerFloor.K n (t - (a : ℝ) / (q : ℝ))) ^ 2 * phase (-(n : ℝ) * t) =
    mdl n q a t ^ 2 * phase (-(n : ℝ) * t)
  rw [h1, h2]
  rfl

/-- The model-zone hypothesis of the verified reduction, from GRH. -/
theorem hErr : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      |GoldbachInnerFloor.J n (GoldbachInnerFloor.shellLo n ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊) -
        (GoldbachInnerFloor.modelShell n ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊).re| ≤ e * (n : ℝ) := by
  intro e he
  obtain ⟨N, hN⟩ := eventually_atTop.1 (approx LFunction_eq_zero_re e he)
  refine ⟨max N 1, fun n hn _ => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have h := hN n ((le_max_left _ _).trans hn) _ (fifth_le_cutoff hn1)
  rw [shellLo_eq, modelShell_eq]
  have hre := Complex.abs_re_le_norm
    ((∫ t in (0 : ℝ)..1, (zone n ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊).indicator (fS n) t) -
      modelSum n ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊)
  rw [Complex.sub_re] at hre
  exact hre.trans h

end WideRemainderInnerFloor

theorem Conjectures.Goldbach.WideRemainderInnerFloor : (let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0; let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}; let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t); let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowWideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let lowPart := fun n : ℕ => lowWideArcs n \ arcs n; let remainder := fun n : ℕ => (wideArcs n \ arcs n) \ lowPart n; let inner := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n : ℝ) * (n : ℝ)^(1/6 : ℝ) / ((q:ℝ)*(n:ℝ))}; let J := fun (n : ℕ) (A : Set ℝ) => (intervalIntegral (fun t => A.indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume).re; let floor := fun (A : ℕ → Set ℝ) => ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n:ℝ)) ≤ J n (A n); floor (fun n => remainder n ∩ inner n)) := by
  exact GoldbachInnerFloor.inner_floor_of_mean_square GoldbachInnerFloor.hGeom_proved
    GoldbachInnerFloor.largeSieve_shellHi_budget WideRemainderInnerFloor.hErr
    GoldbachInnerFloor.modelShell_floor
