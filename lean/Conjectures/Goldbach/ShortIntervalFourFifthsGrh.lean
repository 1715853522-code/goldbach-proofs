import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPiAssembly
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace Conjectures.Goldbach.FourFifths

theorem rh_of_right_half_plane
    (h : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) :
    RiemannHypothesis := by
  have right (z : ℂ) (hz : 1 / 2 < z.re) (hz1 : z ≠ 1) : riemannZeta z ≠ 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      h 1 (1 : DirichletCharacter ℂ 1) z hz (Or.inr hz1)
  intro s hs hnontriv hs1
  have hpos : 0 < s.re := by
    by_contra! hle
    exact hnontriv ((riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hs)
  have hneg (n : ℕ) : s ≠ -(n : ℂ) := by
    intro heq
    rw [heq] at hpos
    simp at hpos
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hreflected : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_one_sub hneg hs1, hs, mul_zero]
  have hnotone : 1 - s ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    simp at hre
    linarith
  have hle := le_of_not_gt fun hgt => right s hgt hs1 hs
  have hle' := le_of_not_gt fun hgt => right (1 - s) hgt hnotone hreflected
  rw [Complex.sub_re, Complex.one_re] at hle'
  linarith

def Represented (n : ℕ) : Prop :=
  Even n ∧ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

noncomputable def primeDensity (δ y : ℝ) : ℝ :=
  (Chebyshev.theta ((1 + δ) * y) - Chebyshev.theta y) / (δ * y)

theorem primeDensity_nonneg {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y) :
    0 ≤ primeDensity δ y := by
  have hbound : y ≤ (1 + δ) * y := by nlinarith [mul_nonneg hδ hy]
  exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_mono hbound)) (mul_nonneg hδ hy)

theorem prime_of_density_pos {δ y : ℝ} (hδ : 0 < δ) (hy : 0 < y)
    (h : 0 < primeDensity δ y) :
    ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ (1 + δ) * y ∧
      Real.log p / (δ * y) ≤ primeDensity δ y := by
  classical
  let b := (1 + δ) * y
  have hden := mul_pos hδ hy
  have hyb : y ≤ b := by dsimp [b]; nlinarith
  let primes := Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊y⌋₊
  have hdiff : ∑ p ∈ primes, Real.log p = Chebyshev.theta b - Chebyshev.theta y := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, eq_sub_iff_add_eq]
    exact Finset.sum_sdiff (Nat.primesLE_mono (Nat.floor_mono hyb))
  have hsum : 0 < ∑ p ∈ primes, Real.log p := by
    rw [hdiff]
    exact (div_pos_iff_of_pos_right hden).mp h
  have hnon (p : ℕ) (hp : p ∈ primes) : 0 ≤ Real.log p := by
    apply Real.log_nonneg
    exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2.one_le
  obtain ⟨p, hp, _⟩ := (Finset.sum_pos_iff_of_nonneg hnon).mp hsum
  obtain ⟨hpb, hpy⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hupper, hprime⟩ := Nat.mem_primesLE.mp hpb
  have hlower : y < (p : ℝ) := by
    by_contra! hle
    exact hpy (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hy.le).mpr hle, hprime⟩)
  refine ⟨p, hprime, hlower, (Nat.le_floor_iff (hy.le.trans hyb)).mp hupper, ?_⟩
  apply div_le_div_of_nonneg_right _ hden.le
  rw [← hdiff]
  exact Finset.single_le_sum hnon hp

theorem density_reflection {δ X y : ℝ} (hδ : 0 < δ) (hy : 2 ≤ y) (hz : 2 ≤ X - y)
    (hempty : ¬ ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + δ * X ∧ Represented n) :
    primeDensity δ y = 0 ∨ primeDensity δ (X - y) = 0 := by
  by_contra! h
  have primeAt {t : ℝ} (ht : 2 ≤ t) (hn : primeDensity δ t ≠ 0) :=
    prime_of_density_pos hδ (show 0 < t by linarith)
      (lt_of_le_of_ne (primeDensity_nonneg hδ.le (by linarith)) hn.symm)
  obtain ⟨p, hp, hpy, hpu, _⟩ := primeAt hy h.1
  obtain ⟨q, hq, hqz, hqu, _⟩ := primeAt hz h.2
  have hpo := hp.odd_of_ne_two (ne_of_gt (show 2 < p by exact_mod_cast hy.trans_lt hpy))
  have hqo := hq.odd_of_ne_two (ne_of_gt (show 2 < q by exact_mod_cast hz.trans_lt hqz))
  apply hempty
  refine ⟨p + q, ?_, ?_, hpo.add_odd hqo, p, q, hp, hq, rfl⟩
  · push_cast; linarith
  · push_cast; nlinarith only [add_le_add hpu hqu]

theorem short_side_gain {a b k : ℝ} (ha : 0 ≤ a) (hk : 2 < k)
    (hsize : 0 < a → k ≤ a) (hpair : a = 0 ∨ b = 0) :
    2 * (a + b) - 2 + a * ((k - 2) ^ 2 / k) ≤ (a - 1) ^ 2 + (b - 1) ^ 2 := by
  by_cases haz : a = 0
  · subst a; nlinarith [sq_nonneg (b - 2)]
  have hka := hsize (lt_of_le_of_ne ha (Ne.symm haz))
  obtain rfl := hpair.resolve_left haz
  have hfree : 0 ≤ (a - k) * (a * k - 4) := by
    apply mul_nonneg (sub_nonneg.mpr hka)
    nlinarith [mul_nonneg (sub_nonneg.mpr hka) (show 0 ≤ k by linarith),
      mul_nonneg (show 0 ≤ k - 2 by linarith) (show 0 ≤ k + 2 by linarith)]
  rw [← mul_div_assoc, ← le_sub_iff_add_le']
  apply (div_le_iff₀ (by linarith : 0 < k)).mpr
  nlinarith only [hfree]

theorem reflected_density_gain {δ X y k : ℝ} (hδ : 0 < δ) (hy : 2 ≤ y) (hz : 2 ≤ X - y)
    (hk : 2 < k) (hyield : k ≤ Real.log y / (δ * y))
    (hempty : ¬ ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + δ * X ∧ Represented n) :
    let a := primeDensity δ y
    let b := primeDensity δ (X - y)
    2 * (a + b) - 2 + a * ((k - 2) ^ 2 / k) ≤ (a - 1) ^ 2 + (b - 1) ^ 2 := by
  apply short_side_gain (primeDensity_nonneg hδ.le (by linarith)) hk _
    (density_reflection hδ hy hz hempty)
  intro ha
  have hypos : 0 < y := by linarith
  obtain ⟨p, _, hpy, _, hp⟩ := prime_of_density_pos hδ hypos ha
  exact hyield.trans ((div_le_div_of_nonneg_right (Real.log_le_log hypos hpy.le)
    (mul_nonneg hδ.le hypos.le)).trans hp)

open MeasureTheory

private theorem intervalIntegrable_div_var {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (fun t => f t / t) volume a b := by
  simp only [div_eq_mul_inv]
  apply hf.intervalIntegrable.mul_continuousOn
  exact continuousOn_id.inv₀ fun t ht => ne_of_gt ((lt_min ha hb).trans_le ht.1)

theorem integral_dilated_diff_bounds {f : ℝ → ℝ} (hf : Monotone f) {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hc : 1 ≤ c) :
    (∫ t in a..b, (f (c * t) - f t) / t) ∈
      Set.Icc (Real.log c * (f b - f (c * a))) (Real.log c * (f (c * b) - f a)) := by
  have hb := ha.trans_le hab
  have hcpos : 0 < c := by linarith
  have hca := mul_pos hcpos ha
  have hcb := mul_pos hcpos hb
  let F (t : ℝ) := f t / t
  have hF {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : IntervalIntegrable F volume u v :=
    intervalIntegrable_div_var hf hu hv
  have hscaled : Monotone (fun t : ℝ => f (c * t)) :=
    fun _ _ h => hf (mul_le_mul_of_nonneg_left h hcpos.le)
  have hchange : (∫ t in a..b, f (c * t) / t) = ∫ t in c * a..c * b, F t := by
    calc
      _ = ∫ t in a..b, c * F (c * t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htpos : 0 < t := (lt_min ha hb).trans_le ht.1
        dsimp [F]
        field_simp [hcpos.ne', htpos.ne']
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        exact intervalIntegral.smul_integral_comp_mul_left F c
  have hmass (u : ℝ) (hu : 0 < u) :
      (∫ t in u..c * u, t⁻¹) = Real.log c := by
    rw [integral_inv_of_pos hu (mul_pos hcpos hu), mul_div_cancel_right₀ _ hu.ne']
  have hconst (d : ℝ) {u : ℝ} (hu : 0 < u) :
      IntervalIntegrable (fun t : ℝ => d / t) volume u (c * u) :=
    intervalIntegrable_div_var monotone_const hu (mul_pos hcpos hu)
  have hconstmass (d : ℝ) {u : ℝ} (hu : 0 < u) :
      (∫ t in u..c * u, d / t) = d * Real.log c := by
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, hmass u hu]
  have hup {u : ℝ} (hu : 0 < u) : (∫ t in u..c * u, F t) ≤ f (c * u) * Real.log c := by
    rw [← hconstmass _ hu]
    apply intervalIntegral.integral_mono_on (le_mul_of_one_le_left hu.le hc) (hF hu (mul_pos hcpos hu))
      (hconst _ hu)
    intro t ht
    exact div_le_div_of_nonneg_right (hf ht.2) (hu.le.trans ht.1)
  have hlo {u : ℝ} (hu : 0 < u) : f u * Real.log c ≤ ∫ t in u..c * u, F t := by
    rw [← hconstmass _ hu]
    apply intervalIntegral.integral_mono_on (le_mul_of_one_le_left hu.le hc) (hconst _ hu)
      (hF hu (mul_pos hcpos hu))
    intro t ht
    exact div_le_div_of_nonneg_right (hf ht.1) (hu.le.trans ht.1)
  simp only [sub_div]
  rw [intervalIntegral.integral_sub (intervalIntegrable_div_var hscaled ha hb) (hF ha hb),
    hchange]
  have hcancel := intervalIntegral.integral_interval_sub_interval_comm
    (hF ha hb) (hF hca hcb) (hF ha hca)
  change ((∫ t in c * a..c * b, F t) - ∫ t in a..b, F t) ∈ Set.Icc _ _
  constructor
  · linarith only [hup ha, hlo hb, hcancel]
  · linarith only [hup hb, hlo ha, hcancel]

theorem integral_primeDensity_lower {a b δ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) :
    (Real.log (1 + δ) / δ) * (Chebyshev.theta b - Chebyshev.theta ((1 + δ) * a))
      ≤ ∫ t in a..b, primeDensity δ t := by
  have hbin := (integral_dilated_diff_bounds Chebyshev.theta_mono ha hab
    (show 1 ≤ 1 + δ by linarith)).1
  calc
    _ = δ⁻¹ * (Real.log (1 + δ) * (Chebyshev.theta b - Chebyshev.theta ((1 + δ) * a))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbin (inv_nonneg.mpr hδ.le)
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      simp [primeDensity, div_eq_mul_inv, mul_comm, mul_assoc]

theorem integral_primeDensity_upper {a b δ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) :
    (∫ t in a..b, primeDensity δ t) ≤ Chebyshev.theta ((1 + δ) * b) := by
  have hbin := (integral_dilated_diff_bounds Chebyshev.theta_mono ha hab
    (show 1 ≤ 1 + δ by linarith)).2
  have hcap : δ⁻¹ * Real.log (1 + δ) ≤ 1 := by
    rw [mul_comm, ← div_eq_mul_inv, div_le_one hδ]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + δ by linarith)]
  calc
    _ = δ⁻¹ * ∫ t in a..b, (Chebyshev.theta ((1 + δ) * t) - Chebyshev.theta t) / t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      simp [primeDensity, div_eq_mul_inv, mul_comm, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hbin (inv_nonneg.mpr hδ.le)
    _ ≤ (δ⁻¹ * Real.log (1 + δ)) * Chebyshev.theta ((1 + δ) * b) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (Chebyshev.theta_nonneg a))
        (mul_nonneg (inv_nonneg.mpr hδ.le) (Real.log_nonneg (by linarith)))
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hcap (Chebyshev.theta_nonneg _)

theorem integral_primeDensity_of_theta_bounds {a b δ ε : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hδ : 0 < δ)
    (hl : (1 - ε) * b ≤ Chebyshev.theta b)
    (hu : Chebyshev.theta ((1 + δ) * a) ≤ (1 + ε) * ((1 + δ) * a))
    (hgap : 0 ≤ (1 - ε) * b - (1 + ε) * ((1 + δ) * a)) :
    (1 - δ) * ((1 - ε) * b - (1 + ε) * ((1 + δ) * a))
      ≤ ∫ t in a..b, primeDensity δ t := by
  have hp : 0 < 1 + δ := by linarith
  have hlog : 1 - δ ≤ Real.log (1 + δ) / δ := by
    apply (le_div_iff₀ hδ).mpr
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
    field_simp [hp.ne']
    nlinarith [mul_nonneg (sq_nonneg δ) hδ.le]
  exact (mul_le_mul hlog (sub_le_sub hl hu) hgap
    (div_nonneg (Real.log_nonneg (by linarith)) hδ.le)).trans
    (integral_primeDensity_lower ha hab hδ)

theorem primeDensity_measurable (δ : ℝ) : Measurable (primeDensity δ) := by
  have hθ := Chebyshev.theta_mono.measurable
  exact ((hθ.comp (measurable_const.mul measurable_id)).sub hθ).div
    (measurable_const.mul measurable_id)

private theorem primeDensity_le_on {δ a b t : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    (hlo : a ≤ t) (hhi : t ≤ b) :
    primeDensity δ t ≤ Chebyshev.theta ((1 + δ) * b) / (δ * a) := by
  have hdt := mul_pos hδ (ha.trans_le hlo)
  have hθ := Chebyshev.theta_mono (mul_le_mul_of_nonneg_left hhi
    (show 0 ≤ 1 + δ by linarith))
  refine (div_le_div_of_nonneg_right (le_trans (sub_le_self _ (Chebyshev.theta_nonneg t)) hθ)
    hdt.le).trans ?_
  exact div_le_div_of_nonneg_left (Chebyshev.theta_nonneg _) (mul_pos hδ ha)
    (mul_le_mul_of_nonneg_left hlo hδ.le)

theorem primeDensity_intervalIntegrable {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (primeDensity δ) volume a b := by
  apply IntegrableOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply IntegrableOn.of_bound (measure_Icc_lt_top ..) (primeDensity_measurable δ).aestronglyMeasurable
    (Chebyshev.theta ((1 + δ) * b) / (δ * a))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (primeDensity_nonneg hδ.le (ha.le.trans ht.1))]
  exact primeDensity_le_on hδ ha ht.1 ht.2

private theorem residual_intervalIntegrable {X δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a)
    (hab : a ≤ b) (hbX : b < X) :
    IntervalIntegrable (fun t => (primeDensity δ t + primeDensity δ (X - t) - 2) ^ 2)
      volume a b := by
  have hmeas := primeDensity_measurable δ
  have hsum := (hmeas.add (hmeas.comp ((measurable_const (a := X)).sub measurable_id))).sub
    (measurable_const (a := (2 : ℝ)))
  let A := Chebyshev.theta ((1 + δ) * b) / (δ * a)
  let B := Chebyshev.theta ((1 + δ) * (X - a)) / (δ * (X - b))
  have hA : 0 ≤ A := div_nonneg (Chebyshev.theta_nonneg _) (mul_nonneg hδ.le ha.le)
  have hB : 0 ≤ B := div_nonneg (Chebyshev.theta_nonneg _) (mul_nonneg hδ.le (sub_nonneg.mpr hbX.le))
  apply IntegrableOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply IntegrableOn.of_bound (measure_Icc_lt_top ..) ((hsum.pow_const 2).aestronglyMeasurable)
    ((A + B + 2) ^ 2)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htA : primeDensity δ t ≤ A := primeDensity_le_on hδ ha ht.1 ht.2
  have htB : primeDensity δ (X - t) ≤ B := primeDensity_le_on hδ (sub_pos.mpr hbX)
    (sub_le_sub_left ht.2 _) (sub_le_sub_left ht.1 _)
  have hz1 := primeDensity_nonneg hδ.le (ha.le.trans ht.1)
  have hz2 := primeDensity_nonneg hδ.le (sub_nonneg.mpr (ht.2.trans hbX.le))
  change (primeDensity δ t + primeDensity δ (X - t) - 2) ^ 2 ≤ (A + B + 2) ^ 2
  apply sq_le_sq' <;> linarith

theorem integral_residual_bin {X a b δ k m : ℝ} {w : ℝ → ℝ}
    (hδ : 0 < δ) (ha : 2 ≤ a) (hab : a ≤ b) (hb : 2 ≤ X - b)
    (hk : 2 < k) (hm : 0 ≤ m) (hw : ContinuousOn w (Set.uIcc a b))
    (hweight : ∀ t ∈ Set.Icc a b, m ≤ w t)
    (hyield : ∀ t ∈ Set.Icc a b, k ≤ Real.log t / (δ * t))
    (hempty : ¬ ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + δ * X ∧ Represented n) :
    (m * ((k - 2) ^ 2 / k)) *
      ((Real.log (1 + δ) / δ) * (Chebyshev.theta b - Chebyshev.theta ((1 + δ) * a)))
      ≤ ∫ t in a..b, w t * (primeDensity δ t + primeDensity δ (X - t) - 2) ^ 2 := by
  have ha' : 0 < a := by linarith
  have hk' : 0 ≤ (k - 2) ^ 2 / k := div_nonneg (sq_nonneg _) (by linarith)
  apply (mul_le_mul_of_nonneg_left (integral_primeDensity_lower ha' hab hδ)
    (mul_nonneg hm hk')).trans
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab ((primeDensity_intervalIntegrable hδ ha' hab).const_mul _)
    ((residual_intervalIntegrable hδ ha' hab (by linarith)).continuousOn_mul hw)
  intro t ht
  have hy := ha.trans ht.1
  have hz := hb.trans (sub_le_sub_left ht.2 X)
  have hgain := reflected_density_gain hδ hy hz hk (hyield t ht) hempty
  have hzero := density_reflection hδ hy hz hempty
  have hres : primeDensity δ t * ((k - 2) ^ 2 / k)
      ≤ (primeDensity δ t + primeDensity δ (X - t) - 2) ^ 2 := by
    rcases hzero with h | h <;> simp only [h] at hgain ⊢ <;> nlinarith only [hgain]
  calc
    _ = m * (primeDensity δ t * ((k - 2) ^ 2 / k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hres hm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hweight t ht) (sq_nonneg _)

open Set

theorem centered_density_lower {u v δ E : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hδ : 0 < δ) (hE : 0 ≤ E)
    (hl : v - E ≤ Chebyshev.theta v)
    (hh : Chebyshev.theta ((1 + δ) * u) ≤ (1 + δ) * u + E) :
    -(δ * v + 2 * E) ≤ ∫ t in u..v, (primeDensity δ t - 1) := by
  let r := Real.log (1 + δ) / δ
  have hd : 0 < 1 + δ := by linarith
  have hr0 : 0 ≤ r := div_nonneg (Real.log_nonneg (by linarith)) hδ.le
  have hr1 : r ≤ 1 := by
    dsimp [r]
    apply (div_le_iff₀ hδ).mpr
    linarith [Real.log_le_sub_one_of_pos hd]
  have hr2 : 1 - δ ≤ r := by
    apply (le_div_iff₀ hδ).mpr
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hd)
    field_simp [hd.ne']
    nlinarith [mul_nonneg (sq_nonneg δ) hδ.le]
  have hmain := mul_le_mul_of_nonneg_right hr2 (sub_nonneg.mpr huv)
  have herr := mul_le_mul_of_nonneg_right hr1 (show 0 ≤ δ * u + 2 * E by positivity)
  have hθ : v - u - (δ * u + 2 * E) ≤ Chebyshev.theta v - Chebyshev.theta ((1 + δ) * u) := by
    nlinarith only [hl, hh]
  have hcomp := (mul_le_mul_of_nonneg_left hθ hr0).trans
    (integral_primeDensity_lower hu huv hδ)
  rw [intervalIntegral.integral_sub (primeDensity_intervalIntegrable hδ hu huv)
    intervalIntegrable_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one]
  linarith only [hmain, herr, hcomp]

theorem integral_unimodal_mul_lower {g w : ℝ → ℝ} {a p b D : ℝ}
    (hap : a ≤ p) (hpb : p ≤ b)
    (hw : ContinuousOn w (Icc a b)) (hwa : 0 ≤ w a) (hwb : 0 ≤ w b)
    (hu : MonotoneOn w (Icc a p)) (hd : AntitoneOn w (Icc p b))
    (hg : IntervalIntegrable g volume a b)
    (hD : ∀ u ∈ Icc a p, ∀ v ∈ Icc p b, D ≤ ∫ t in u..v, g t) :
    w p * D ≤ ∫ t in a..b, w t * g t := by
  have hab := hap.trans hpb
  have subInt {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
      IntervalIntegrable g volume u v := by
    apply hg.mono_set
    rw [uIcc_of_le huv, uIcc_of_le hab]
    exact Icc_subset_Icc hau hvb
  have hleft := subInt le_rfl hap hpb
  have hright := subInt hap hpb le_rfl
  obtain ⟨u, hu', hlu⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
    hap hwa hu hleft
  obtain ⟨v, hv', hrv⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    hpb hwb hd hright
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (subInt hu'.1 hu'.2 hpb) (subInt hap hv'.1 hv'.2)
  have hwp := hwa.trans (hu (left_mem_Icc.mpr hap) (right_mem_Icc.mpr hap) hap)
  have hwleft : ContinuousOn w (uIcc a p) := by
    rw [uIcc_of_le hap]
    exact hw.mono (Icc_subset_Icc le_rfl hpb)
  have hwright : ContinuousOn w (uIcc p b) := by
    rw [uIcc_of_le hpb]
    exact hw.mono (Icc_subset_Icc hap le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hleft.continuousOn_mul hwleft)
    (hright.continuousOn_mul hwright), hlu, hrv, ← mul_add, hsum]
  exact mul_le_mul_of_nonneg_left (hD u hu' v hv') hwp

theorem integral_weighted_density_lower {δ a p b E : ℝ} {w : ℝ → ℝ}
    (ha : 0 < a) (hap : a ≤ p) (hpb : p ≤ b) (hδ : 0 < δ) (hE : 0 ≤ E)
    (hw : ContinuousOn w (Icc a b)) (hwa : 0 ≤ w a) (hwb : 0 ≤ w b)
    (hup : MonotoneOn w (Icc a p)) (hdown : AntitoneOn w (Icc p b))
    (hl : ∀ v ∈ Icc p b, v - E ≤ Chebyshev.theta v)
    (hh : ∀ u ∈ Icc a p, Chebyshev.theta ((1 + δ) * u) ≤ (1 + δ) * u + E) :
    w p * (-(δ * b + 2 * E)) ≤ ∫ t in a..b, w t * (primeDensity δ t - 1) := by
  apply integral_unimodal_mul_lower hap hpb hw hwa hwb hup hdown
    ((primeDensity_intervalIntegrable hδ ha (hap.trans hpb)).sub intervalIntegrable_const)
  intro u hu v hv
  apply le_trans _ (centered_density_lower (ha.trans_le hu.1) (hu.2.trans hv.1) hδ hE
    (hl v hv) (hh u hu))
  linarith only [mul_le_mul_of_nonneg_left hv.2 hδ.le]

private theorem integral_fold {f : ℝ → ℝ} {a X : ℝ} (ha : a ≤ X / 2)
    (hf : IntervalIntegrable f volume a (X - a)) :
    (∫ t in a..X - a, f t) = ∫ t in a..X / 2, f t + f (X - t) := by
  have hmid : X / 2 ≤ X - a := by linarith
  have hab := ha.trans hmid
  have hl : IntervalIntegrable f volume a (X / 2) := by
    apply hf.mono_set
    rw [uIcc_of_le ha, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hmid
  have hr : IntervalIntegrable f volume (X / 2) (X - a) := by
    apply hf.mono_set
    rw [uIcc_of_le hmid, uIcc_of_le hab]
    exact Icc_subset_Icc ha le_rfl
  have hp : X - X / 2 = X / 2 := by ring
  have href : IntervalIntegrable (fun t => f (X - t)) volume a (X / 2) := by
    simpa only [sub_sub_cancel, hp] using hr.symm.comp_sub_left X
  rw [intervalIntegral.integral_add hl href, intervalIntegral.integral_comp_sub_left, hp,
    intervalIntegral.integral_add_adjacent_intervals hl hr]

private theorem centered_density_sq_integrable {δ a b : ℝ} (hδ : 0 < δ)
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => (primeDensity δ t - 1) ^ 2) volume a b := by
  let A := Chebyshev.theta ((1 + δ) * b) / (δ * a)
  have hA : 0 ≤ A := div_nonneg (Chebyshev.theta_nonneg _) (mul_nonneg hδ.le ha.le)
  have hm : Measurable (fun t => (primeDensity δ t - 1) ^ 2) :=
    ((primeDensity_measurable δ).sub measurable_const).pow_const 2
  apply IntegrableOn.intervalIntegrable
  rw [uIcc_of_le hab]
  apply IntegrableOn.of_bound (measure_Icc_lt_top ..) hm.aestronglyMeasurable ((A + 1) ^ 2)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htA : primeDensity δ t ≤ A := primeDensity_le_on hδ ha ht.1 ht.2
  have hpos := primeDensity_nonneg hδ.le (ha.le.trans ht.1)
  apply sq_le_sq' <;> linarith

theorem weighted_variance_identity {δ a X : ℝ} {w : ℝ → ℝ}
    (hδ : 0 < δ) (ha : 2 ≤ a) (hmid : a ≤ X / 2)
    (hw : ContinuousOn w (uIcc a (X - a)))
    (hsym : ∀ t ∈ Icc a (X / 2), w (X - t) = w t)
    (hempty : ¬ ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + δ * X ∧ Represented n) :
    (∫ t in a..X - a, w t * (primeDensity δ t - 1) ^ 2) =
      2 * (∫ t in a..X - a, w t * (primeDensity δ t - 1)) + (∫ t in a..X - a, w t) +
        ∫ t in a..X / 2, w t * (primeDensity δ t + primeDensity δ (X - t) - 2) ^ 2 := by
  let g := primeDensity δ
  let f (t : ℝ) := w t * (g t - 1) ^ 2 - 2 * (w t * (g t - 1)) - w t
  have hpos : 0 < a := by linarith
  have hab : a ≤ X - a := by linarith
  have hvar := (centered_density_sq_integrable hδ hpos hab).continuousOn_mul hw
  have hmean : IntervalIntegrable (fun t => w t * (g t - 1)) volume a (X - a) :=
    ((primeDensity_intervalIntegrable hδ hpos hab).sub intervalIntegrable_const).continuousOn_mul hw
  have hfold := integral_fold (f := f) hmid ((hvar.sub (hmean.const_mul 2)).sub hw.intervalIntegrable)
  have hpair : (∫ t in a..X / 2, f t + f (X - t)) =
      ∫ t in a..X / 2, w t * (g t + g (X - t) - 2) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hmid] at ht
    have hy := ha.trans ht.1
    have hz : 2 ≤ X - t := by linarith [ht.2]
    have hzprod := density_reflection hδ hy hz hempty
    dsimp only [f]
    rw [hsym t ht]
    rcases hzprod with h | h
    · change g t = 0 at h
      rw [h]
      ring
    · change g (X - t) = 0 at h
      rw [h]
      ring
  rw [← hpair, ← hfold]
  dsimp only [f]
  rw [intervalIntegral.integral_sub (hvar.sub (hmean.const_mul 2)) hw.intervalIntegrable,
    intervalIntegral.integral_sub hvar (hmean.const_mul 2), intervalIntegral.integral_const_mul]
  dsimp only [g]
  ring

noncomputable def weightedCount (X H : ℝ) (w : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊X + H⌋₊, if Represented n then w n else 0

theorem exists_of_weightedCount_pos {X H : ℝ} (hu : 0 ≤ X + H) {w : ℕ → ℝ}
    (h : 0 < weightedCount X H w) :
    ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + H ∧ Represented n := by
  classical
  by_contra! hn
  refine (ne_of_gt h) (Finset.sum_eq_zero fun n hnmem => ?_)
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hnmem
  have hnot := hn n (Nat.ceil_le.mp hlo) ((Nat.le_floor_iff hu).mp hhi)
  simp [hnot]

theorem four_fifths_of_weighted_positivity
    (hpos : RiemannHypothesis → ∀ X : ℝ, 4 * 10 ^ 18 ≤ X → X ≤ 10 ^ 44 →
      ∃ w : ℕ → ℝ, 0 < weightedCount X (4 / 5 * Real.log X ^ 2) w) :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ X : ℝ, 4 * 10 ^ 18 ≤ X → X ≤ 10 ^ 44 → ∃ n : ℕ,
      X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + 4 / 5 * Real.log X ^ 2 ∧ Even n ∧
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
  intro hGRH X hlo hhi
  obtain ⟨w, hw⟩ := hpos (rh_of_right_half_plane hGRH) X hlo hhi
  have hx : 0 ≤ X := le_trans (by norm_num) hlo
  exact exists_of_weightedCount_pos (add_nonneg hx (by positivity)) hw

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

open private theta_tail_bounds from Conjectures.Goldbach.RhSchoenfeldPiAssembly

theorem logWindowSupportThreshold {X : ℝ} (hX : 4 * 10 ^ 18 ≤ X) :
    (2 : ℝ) ^ 32 ≤ X * Real.exp (-(3 * Real.sqrt (Real.log X))) := by
  have hx : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hlog := Real.log_le_log (by norm_num : 0 < (2 : ℝ) ^ 61)
    (le_trans (by norm_num : (2 : ℝ) ^ 61 ≤ 4 * 10 ^ 18) hX)
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have h42 : 42 ≤ Real.log X := by linarith [Real.log_two_gt_d9]
  have hs0 := Real.sqrt_nonneg (Real.log X)
  have hs2 := Real.sq_sqrt (show 0 ≤ Real.log X by linarith)
  have hs : (32 / 5 : ℝ) ≤ Real.sqrt (Real.log X) :=
    Real.le_sqrt_of_sq_le (by linarith)
  apply (Real.log_le_log_iff (by positivity) (mul_pos hx (Real.exp_pos _))).mp
  rw [Real.log_pow, Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
  norm_num only [Nat.cast_ofNat]
  nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs), Real.log_two_lt_d9]

theorem schoenfeldRelativeError {t : ℝ} (ht : (2 : ℝ) ^ 32 ≤ t) :
    Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi) ≤ (3 / 10000) * t := by
  have ht1 : 1 ≤ t := le_trans (by norm_num) ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hr : 65536 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by norm_num at ht ⊢; exact ht)
  have hbase : Real.log 65536 = 16 * Real.log 2 := by
    rw [← show (2 : ℝ) ^ 16 = 65536 by norm_num, Real.log_pow]
    norm_num
  have he : Real.exp 2 ≤ 65536 := (Real.le_log_iff_exp_le (by norm_num)).mp
    (by rw [hbase]; linarith [Real.log_two_gt_d9])
  have hmono := Real.log_div_sqrt_antitoneOn (show 65536 ∈ Set.Ici (Real.exp 2) from he)
    (show Real.sqrt t ∈ Set.Ici (Real.exp 2) from he.trans hr) hr
  change Real.log (Real.sqrt t) / Real.sqrt (Real.sqrt t) ≤ Real.log 65536 / Real.sqrt 65536 at hmono
  rw [hbase, Real.log_sqrt ht0.le, show Real.sqrt 65536 = 256 by norm_num] at hmono
  have hs0 := Real.sqrt_pos.mpr ht0
  have hrs := Real.sqrt_pos.mpr hs0
  have hlog : Real.log t ≤ (867 / 10000) * Real.sqrt (Real.sqrt t) := by
    have hmono' := (div_le_iff₀ hrs).mp hmono
    have hcoef : 16 * Real.log 2 / 256 ≤ (867 / 20000 : ℝ) := by linarith [Real.log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_right hcoef hrs.le]
  have hsq := pow_le_pow_left₀ (Real.log_nonneg ht1) hlog 2
  rw [mul_pow, Real.sq_sqrt hs0.le] at hsq
  have herr := mul_le_mul_of_nonneg_left hsq hs0.le
  have hconst : (867 / 10000 : ℝ) ^ 2 ≤ (3 / 10000) * (8 * Real.pi) := by
    linarith [Real.pi_gt_d2]
  apply (div_le_iff₀ (mul_pos (by norm_num) Real.pi_pos)).mpr
  calc
    _ ≤ Real.sqrt t * ((867 / 10000 : ℝ) ^ 2 * Real.sqrt t) := herr
    _ = (867 / 10000 : ℝ) ^ 2 * t := by nlinarith only [Real.sq_sqrt ht0.le]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hconst ht0.le]

theorem shortWindowThetaTail (hRH : RiemannHypothesis) {t : ℝ}
    (ht : (2 : ℝ) ^ 24 ≤ t) :
    |Chebyshev.theta t - t| ≤ Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi) := by
  have ht' : (16777216 : ℝ) ≤ t := by simpa only [show (2 : ℝ) ^ 24 = 16777216 by norm_num] using ht
  exact (theta_tail_bounds (x := t) hRH ht').2.2


theorem thetaErrorOnWindow (hRH : RiemannHypothesis) {X t : ℝ}
    (hX : 4 * 10 ^ 18 ≤ X) (ht : X * Real.exp (-(3 * Real.sqrt (Real.log X))) ≤ t) :
    |Chebyshev.theta t - t| ≤ (3 / 10000) * t := by
  have h32 := (logWindowSupportThreshold hX).trans ht
  exact (shortWindowThetaTail hRH ((by norm_num : (2 : ℝ) ^ 24 ≤ 2 ^ 32).trans h32)).trans
    (schoenfeldRelativeError h32)

theorem thetaWindowIncrement (hRH : RiemannHypothesis) {X a b δ : ℝ}
    (hX : 4 * 10 ^ 18 ≤ X) (ha : X * Real.exp (-(3 * Real.sqrt (Real.log X))) ≤ a)
    (hab : a ≤ b) (hδ : 0 ≤ δ) :
    (1 - 3 / 10000) * b - (1 + 3 / 10000) * ((1 + δ) * a) ≤
      Chebyshev.theta b - Chebyshev.theta ((1 + δ) * a) := by
  have h0 : 0 ≤ a := (by norm_num : 0 ≤ (2 : ℝ) ^ 32).trans
    ((logWindowSupportThreshold hX).trans ha)
  have hag : a ≤ (1 + δ) * a := by nlinarith [mul_nonneg hδ h0]
  have hlo := (abs_le.mp (thetaErrorOnWindow hRH hX (ha.trans hab))).1
  have hhi := (abs_le.mp (thetaErrorOnWindow hRH hX (ha.trans hag))).2
  linarith

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

open Complex SchoenfeldRH

theorem shifted_xi_poisson_sum (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    HasSum (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi ρ : ℝ) *
        ((s.re - 1 / 2) / ((s.re - 1 / 2) ^ 2 + (s.im - (ρ : ℂ).im) ^ 2)))
      (deriv riemannXi s / riemannXi s).re := by
  have hz := riemannXi_ne_zero_of_RH hRH hs.ne'
  have h := (Complex.hasSum_re (hasSum_hadamard_riemannXi hz)).sub
    ((hasSum_zero_inv_norm_sq hRH).mul_left (1 / 2))
  convert h using 1
  · funext ρ
    have hr := riemannXi_zero_re_of_RH hRH ρ.2
    have hn : normSq (s - ρ) = (s.re - 1 / 2) ^ 2 + (s.im - (ρ : ℂ).im) ^ 2 := by
      simp only [normSq_apply, sub_re, sub_im, hr, pow_two]
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.add_re, one_div (s - ρ),
      Complex.inv_re, Complex.sub_re, hr, hn, one_div (ρ : ℂ), Complex.inv_re,
      ← Complex.sq_norm, hr]
    ring
  · simp

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

open MeasureTheory Complex SchoenfeldRH

private noncomputable def cauchyWeight (a t : ℝ) := (1 + (t - a) ^ 2)⁻¹

private theorem cauchyWeight_nonneg (a t : ℝ) : 0 ≤ cauchyWeight a t := by
  unfold cauchyWeight
  positivity

private theorem cauchyWeight_integrable (a : ℝ) : Integrable (cauchyWeight a) := by
  exact integrable_inv_one_add_sq.comp_sub_right a

private theorem cauchyWeight_integral (a : ℝ) : (∫ t, cauchyWeight a t) = Real.pi := by
  unfold cauchyWeight
  rw [integral_sub_right_eq_self (fun t : ℝ => (1 + t ^ 2)⁻¹) a]
  exact integral_univ_inv_one_add_sq

private theorem cauchyWeight_product_le (a t : ℝ) :
    cauchyWeight 0 t * cauchyWeight a t ≤
      2 * cauchyWeight 0 a * (cauchyWeight 0 t + cauchyWeight a t) := by
  simp only [cauchyWeight, sub_zero]
  have ha : 0 < 1 + a ^ 2 := by positivity
  have ht : 0 < 1 + t ^ 2 := by positivity
  have hta : 0 < 1 + (t - a) ^ 2 := by positivity
  field_simp
  nlinarith [sq_nonneg (2 * t - a)]

private theorem integrable_test_cauchy {q : ℝ → ℝ} (hq : Continuous q)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t, |q t| ≤ M * cauchyWeight 0 t) (a : ℝ) :
    Integrable (fun t => q t * cauchyWeight a t) ∧
      (∫ t, ‖q t * cauchyWeight a t‖) ≤ 4 * Real.pi * M * cauchyWeight 0 a := by
  let g := fun t => M * (2 * cauchyWeight 0 a) * (cauchyWeight 0 t + cauchyWeight a t)
  have hg : Integrable g :=
    ((cauchyWeight_integrable 0).add (cauchyWeight_integrable a)).const_mul _
  have hm (t : ℝ) : ‖q t * cauchyWeight a t‖ ≤ g t := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cauchyWeight_nonneg _ _)]
    calc
      _ ≤ (M * cauchyWeight 0 t) * cauchyWeight a t :=
        mul_le_mul_of_nonneg_right (hbound t) (cauchyWeight_nonneg _ _)
      _ = M * (cauchyWeight 0 t * cauchyWeight a t) := mul_assoc _ _ _
      _ ≤ _ := by
        dsimp [g]
        rw [mul_assoc M]
        exact mul_le_mul_of_nonneg_left (cauchyWeight_product_le a t) hM
  have hc : Continuous (fun t => q t * cauchyWeight a t) := by
    apply hq.mul
    unfold cauchyWeight
    fun_prop (disch := intros; positivity)
  have hi := hg.mono' hc.aestronglyMeasurable (ae_of_all _ hm)
  refine ⟨hi, (integral_mono hi.norm hg hm).trans_eq ?_⟩
  dsimp only [g]
  rw [integral_const_mul, integral_add (cauchyWeight_integrable 0) (cauchyWeight_integrable a),
    cauchyWeight_integral, cauchyWeight_integral]
  ring

private theorem integrable_tsum_real_zero_test {ι : Type*} [Countable ι] {F : ι → ℝ → ℝ}
    (hF : ∀ i, Integrable (F i)) (hs : Summable fun i => ∫ t, ‖F i t‖) :
    Integrable (fun t => ∑' i, F i t) := by
  have hi := SchoenfeldRH.Lemmas.p8.integrable_tsum_of_summable_integral_norm
    (F := fun i t => ((F i t : ℝ) : ℂ)) (fun i => (hF i).ofReal) (by simpa using hs)
  simpa only [← Complex.ofReal_tsum, Complex.ofReal_re, RCLike.re_to_complex] using hi.re

private theorem xi_test_bounds (hRH : RiemannHypothesis) {q : ℝ → ℝ}
    (hq : Continuous q) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t, |q t| ≤ M / (1 + t ^ 2)) :
    Integrable (fun t : ℝ => q t *
      (deriv riemannXi ⟨3 / 2, t⟩ / riemannXi ⟨3 / 2, t⟩).re) ∧
    HasSum (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi ρ : ℝ) *
        ∫ t : ℝ, q t / (1 + (t - (ρ : ℂ).im) ^ 2))
      (∫ t : ℝ, q t *
        (deriv riemannXi ⟨3 / 2, t⟩ / riemannXi ⟨3 / 2, t⟩).re) := by
  classical
  let Z := {ρ : ℂ // riemannXi ρ = 0}
  let ord (ρ : Z) : ℝ := analyticOrderNatAt riemannXi ρ
  let F (ρ : Z) (t : ℝ) := ord ρ * (q t * cauchyWeight (ρ : ℂ).im t)
  have mod_bound (t : ℝ) : |q t| ≤ M * cauchyWeight 0 t := by
    simpa [cauchyWeight, div_eq_mul_inv] using hbound t
  have estimate (a : ℝ) := integrable_test_cauchy hq hM mod_bound a
  have hi (ρ : Z) : Integrable (F ρ) := (estimate _).1.const_mul _
  have hn (ρ : Z) : 0 ≤ ord ρ := Nat.cast_nonneg _
  have hm (ρ : Z) : (∫ t, ‖F ρ t‖) ≤
      4 * Real.pi * M * (ord ρ / ‖(ρ : ℂ)‖ ^ 2) := by
    have hr := riemannXi_zero_re_of_RH hRH ρ.2
    have hd : cauchyWeight 0 (ρ : ℂ).im ≤ (‖(ρ : ℂ)‖ ^ 2)⁻¹ := by
      rw [norm_sq_of_re_eq_half hr]
      simp only [cauchyWeight, sub_zero]
      exact inv_anti₀ (by positivity) (by linarith)
    simp only [F, norm_mul (ord ρ), Real.norm_of_nonneg (hn ρ), integral_const_mul]
    calc
      _ ≤ ord ρ * (4 * Real.pi * M * cauchyWeight 0 (ρ : ℂ).im) :=
        mul_le_mul_of_nonneg_left (estimate _).2 (hn ρ)
      _ ≤ ord ρ * (4 * Real.pi * M * (‖(ρ : ℂ)‖ ^ 2)⁻¹) := by gcongr
      _ = _ := by ring
  have sum_norm : Summable (fun ρ : Z => ∫ t, ‖F ρ t‖) :=
    Summable.of_nonneg_of_le (fun ρ => integral_nonneg (fun _ => norm_nonneg _)) hm
      ((summable_zero_inv_norm_sq hRH).mul_left (4 * Real.pi * M))
  let : Countable Z := countable_riemannXi_zeros
  have hsum := hasSum_integral_of_summable_integral_norm hi sum_norm
  have kernel (t : ℝ) : (∑' ρ : Z, F ρ t) =
      q t * (deriv riemannXi ⟨3 / 2, t⟩ / riemannXi ⟨3 / 2, t⟩).re := by
    have h := (shifted_xi_poisson_sum (s := ⟨3 / 2, t⟩) hRH
      (by norm_num : (1 / 2 : ℝ) < 3 / 2)).mul_left (q t)
    convert h.tsum_eq using 1
    apply tsum_congr
    intro ρ
    dsimp only [F, ord, cauchyWeight]
    norm_num
    ring
  constructor
  · simpa only [kernel] using integrable_tsum_real_zero_test hi sum_norm
  simp_rw [kernel] at hsum
  convert hsum using 1
  funext ρ
  simp only [F, cauchyWeight, ord, integral_const_mul, div_eq_mul_inv]

theorem hasSum_integrals_test_xi (hRH : RiemannHypothesis) {q : ℝ → ℝ}
    (hq : Continuous q) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t, |q t| ≤ M / (1 + t ^ 2)) :
    HasSum (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi ρ : ℝ) *
        ∫ t : ℝ, q t / (1 + (t - (ρ : ℂ).im) ^ 2))
      (∫ t : ℝ, q t *
        (deriv riemannXi ⟨3 / 2, t⟩ / riemannXi ⟨3 / 2, t⟩).re) :=
  (xi_test_bounds hRH hq hM hbound).2

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

open Complex Real MeasureTheory Set FourierTransform
open scoped FourierTransform

noncomputable def poissonExp (x : ℝ) : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * |x|)

theorem fourier_poissonExp (w : ℝ) :
    𝓕 poissonExp w = ((Real.pi * (1 + w ^ 2))⁻¹ : ℝ) := by
  let A : ℂ := 2 * Real.pi * (1 - (w : ℂ) * Complex.I)
  let B : ℂ := -2 * Real.pi * (1 + (w : ℂ) * Complex.I)
  have ha : 0 < A.re := by simp [A]; positivity
  have hb : B.re < 0 := by simp [B]; positivity
  let F (x : ℝ) : ℂ := Complex.exp ((-2 * Real.pi * x * w : ℝ) * Complex.I) * poissonExp x
  have hpos (x : ℝ) (hx : 0 < x) : F x = Complex.exp (B * x) := by
    simp only [F, poissonExp, abs_of_pos hx, ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [B]
    ring
  have hneg (x : ℝ) (hx : x ≤ 0) : F x = Complex.exp (A * x) := by
    simp only [F, poissonExp, abs_of_nonpos hx, ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [A]
    ring
  have hi : IntegrableOn F (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic ha 0).congr_fun (fun x hx => (hneg x hx).symm) measurableSet_Iic
  have hj : IntegrableOn F (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hb 0).congr_fun (fun x hx => (hpos x hx).symm) measurableSet_Ioi
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x, F x) = _
  have epos : EqOn F (fun x : ℝ => Complex.exp (B * x)) (Ioi (0 : ℝ)) := fun _ hx => hpos _ hx
  rw [← intervalIntegral.integral_Iic_add_Ioi hi hj, setIntegral_congr_fun measurableSet_Iic hneg,
    setIntegral_congr_fun measurableSet_Ioi epos, integral_exp_mul_complex_Iic ha,
    integral_exp_mul_complex_Ioi hb]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
  have hau : A ≠ 0 := by intro h; simp [h] at ha
  have hbu : B ≠ 0 := by intro h; simp [h] at hb
  have hd : ((1 + w ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 1 + w^2).ne'
  push_cast at hd
  field_simp [hau, hbu, hd, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  dsimp [A,B]
  ring_nf
  simp [Complex.I_sq]
  ring

noncomputable def poissonCauchy (x : ℝ) : ℂ := ((Real.pi * (1 + x ^ 2))⁻¹ : ℝ)

private theorem poissonCauchy_integrable : Integrable poissonCauchy := by
  have hi : Integrable (fun x : ℝ => ((Real.pi⁻¹ * (1 + x ^ 2)⁻¹ : ℝ) : ℂ)) :=
    (integrable_inv_one_add_sq.const_mul Real.pi⁻¹).ofReal
  change Integrable (fun x : ℝ => (((Real.pi * (1 + x ^ 2))⁻¹ : ℝ) : ℂ))
  simpa only [mul_inv_rev, mul_comm Real.pi⁻¹] using hi

theorem fourier_poissonCauchy (x : ℝ) : 𝓕 poissonCauchy x = poissonExp x := by
  have hf : Integrable poissonExp := by
    have h := fourier_poissonExp 0
    rw [Real.fourier_real_eq_integral_exp_smul] at h
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
      zero_pow (by decide : 2 ≠ 0), add_zero, mul_one] at h
    by_contra hn
    rw [integral_undef hn] at h
    exact (by exact_mod_cast (inv_ne_zero Real.pi_ne_zero).symm : (0 : ℂ) ≠ (Real.pi⁻¹ : ℝ)) h
  have hc : Continuous poissonExp := by unfold poissonExp; fun_prop
  have he : 𝓕 poissonExp = poissonCauchy := funext fourier_poissonExp
  have ht : Integrable (𝓕 poissonExp) := he ▸ poissonCauchy_integrable
  have hinv := hf.fourierInv_fourier_eq ht (hc.continuousAt (x := -x))
  simpa [he, Real.fourierInv_eq_fourier_neg, poissonExp] using hinv

theorem poisson_integral_fourier {f : ℝ → ℂ} (hf : Integrable f) (γ : ℝ) :
    (∫ t : ℝ, 𝓕 f t * poissonCauchy (t - γ)) =
      𝓕 (fun u => f u * poissonExp u) γ := by
  have hg : Integrable (fun t => poissonCauchy (t - γ)) := poissonCauchy_integrable.comp_sub_right γ
  have hflip : (∫ t : ℝ, 𝓕 f t * poissonCauchy (t - γ)) =
      ∫ u : ℝ, f u * 𝓕 (fun t => poissonCauchy (t - γ)) u := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hf hg
  rw [hflip, Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards with u
  have hshift := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    volume (innerₗ ℝ) poissonCauchy (-γ)) u
  change 𝓕 (poissonCauchy ∘ fun x => x + -γ) u =
    Real.fourierChar (inner ℝ (-γ) u) • 𝓕 poissonCauchy u at hshift
  rw [fourier_poissonCauchy] at hshift
  simpa [Function.comp_def, sub_eq_add_neg, Real.inner_apply, Circle.smul_def,
    smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using congrArg (f u * ·) hshift

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

open MeasureTheory Complex SchoenfeldRH
open scoped FourierTransform

theorem hasSum_fourier_test_xi (hRH : RiemannHypothesis) {f : ℝ → ℂ} (hf : Integrable f)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t, |(𝓕 f t).re| ≤ M / (1 + t ^ 2)) :
    HasSum (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi ρ : ℝ) * (𝓕 (fun u => f u * poissonExp u) (ρ : ℂ).im).re)
      (Real.pi⁻¹ * ∫ t : ℝ, (𝓕 f t).re *
        (deriv riemannXi ⟨3 / 2, t⟩ / riemannXi ⟨3 / 2, t⟩).re) := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have base := (hasSum_integrals_test_xi hRH (Complex.continuous_re.comp hc) hM hbound).mul_left
    Real.pi⁻¹
  convert base using 1 <;> try rfl
  funext ρ
  let a := (ρ : ℂ).im
  have hg := (poissonCauchy_integrable.comp_sub_right a).bdd_mul hc.aestronglyMeasurable
    (ae_of_all _ (Real.norm_fourier_le_integral_norm f))
  have e := congrArg Complex.re (poisson_integral_fourier hf a)
  have hre := integral_re hg
  change (∫ t : ℝ, (𝓕 f t * poissonCauchy (t - a)).re) =
    (∫ t : ℝ, 𝓕 f t * poissonCauchy (t - a)).re at hre
  rw [← hre] at e
  have ee : (𝓕 (fun u => f u * poissonExp u) a).re =
      Real.pi⁻¹ * ∫ t : ℝ, (𝓕 f t).re / (1 + (t - a) ^ 2) := by
    rw [← e, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [poissonCauchy, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      div_eq_mul_inv, mul_inv_rev]
    ring
  change _ * (𝓕 (fun u => f u * poissonExp u) a).re = _
  rw [ee]
  dsimp only [a, Function.comp_apply]
  ring

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

open MeasureTheory Complex ArithmeticFunction
open scoped FourierTransform

noncomputable def primeZetaWeight (σ : ℝ) (n : ℕ) :=
  ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ

private theorem primeZetaWeight_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ primeZetaWeight σ n :=
  div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem primeZetaWeight_summable {σ : ℝ} (hσ : 1 < σ) :
    Summable (primeZetaWeight σ) := by
  have h := LSeriesSummable_vonMangoldt (s := σ) (by simpa using hσ)
  have hn := h.norm
  convert hn using 1
  funext n
  rw [LSeries.norm_term_eq]
  by_cases hz : n = 0
  · simp [primeZetaWeight, hz]
  · simp [primeZetaWeight, hz, abs_of_nonneg vonMangoldt_nonneg]

private theorem phase_term_re (σ t : ℝ) (n : ℕ) :
    (LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ⟨σ, t⟩ n).re =
      primeZetaWeight σ n * Real.cos (t * Real.log n) := by
  by_cases hn : n = 0
  · simp [hn, primeZetaWeight]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_def₀ (by simp), Complex.cpow_def_of_ne_zero hnC, Complex.re_ofReal_mul,
    Complex.exp_re, ← Complex.natCast_log]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [primeZetaWeight, Real.rpow_def_of_pos hnR, div_eq_mul_inv, ← Real.exp_neg]
  ring_nf
  rw [Real.cos_neg]

theorem hasSum_vonMangoldt_cos {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    HasSum (fun n : ℕ => primeZetaWeight σ n * Real.cos (t * Real.log n))
      (-(deriv riemannZeta ⟨σ,t⟩ / riemannZeta ⟨σ,t⟩).re) := by
  have h := (LSeriesSummable_vonMangoldt (s := ⟨σ,t⟩) hσ).LSeriesHasSum
  have h' := Complex.hasSum_re h
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ, neg_div, Complex.neg_re] at h'
  simpa only [phase_term_re] using h'

private theorem prime_test_bounds {q : ℝ → ℝ} (hq : Integrable q) {σ : ℝ} (hσ : 1 < σ) :
    Integrable (fun t : ℝ => q t * (-(deriv riemannZeta ⟨σ,t⟩ / riemannZeta ⟨σ,t⟩).re)) ∧
    HasSum (fun n : ℕ => primeZetaWeight σ n * ∫ t : ℝ, q t * Real.cos (t * Real.log n))
      (∫ t : ℝ, q t * (-(deriv riemannZeta ⟨σ,t⟩ / riemannZeta ⟨σ,t⟩).re)) := by
  let F (n : ℕ) (t : ℝ) := primeZetaWeight σ n * (q t * Real.cos (t * Real.log n))
  have hint (n : ℕ) : Integrable (F n) :=
    (hq.mul_bdd (by fun_prop) (ae_of_all _ (fun _ => Real.abs_cos_le_one _))).const_mul _
  have hnorm (n : ℕ) : (∫ t, ‖F n t‖) ≤ (∫ t, ‖q t‖) * primeZetaWeight σ n := by
    rw [mul_comm, ← integral_const_mul]
    apply integral_mono (hint n).norm (hq.norm.const_mul _)
    intro t
    simp only [F, norm_mul, Real.norm_of_nonneg (primeZetaWeight_nonneg _ _)]
    apply mul_le_mul_of_nonneg_left _ (primeZetaWeight_nonneg _ _)
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hsumnorm := Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    hnorm ((primeZetaWeight_summable hσ).mul_left (∫ t, ‖q t‖))
  have hsum := hasSum_integral_of_summable_integral_norm hint hsumnorm
  have he (t : ℝ) : (∑' n : ℕ, F n t) =
      q t * (-(deriv riemannZeta ⟨σ,t⟩ / riemannZeta ⟨σ,t⟩).re) := by
    convert ((hasSum_vonMangoldt_cos hσ t).mul_left (q t)).tsum_eq using 1
    apply tsum_congr
    intro n
    dsimp [F]
    ring
  constructor
  · have hi := SchoenfeldRH.Lemmas.p8.integrable_tsum_of_summable_integral_norm
      (F := fun i t => ((F i t : ℝ) : ℂ)) (fun i => (hint i).ofReal) (by simpa using hsumnorm)
    simpa only [← Complex.ofReal_tsum, Complex.ofReal_re, RCLike.re_to_complex, he] using hi.re
  simp_rw [he] at hsum
  simpa only [F, integral_const_mul] using hsum

theorem hasSum_test_zeta_prime {q : ℝ → ℝ} (hq : Integrable q) {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℕ => primeZetaWeight σ n * ∫ t : ℝ, q t * Real.cos (t * Real.log n))
      (∫ t : ℝ, q t * (-(deriv riemannZeta ⟨σ,t⟩ / riemannZeta ⟨σ,t⟩).re)) :=
  (prime_test_bounds hq hσ).2

theorem hasSum_fourier_test_zeta_prime {f : ℝ → ℂ} (hc : Continuous f)
    (hf : Integrable f) (hF : Integrable (𝓕 f)) (hreal : ∀ t, (𝓕 f t).im = 0)
    {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℕ => primeZetaWeight σ n * (f (Real.log n / (2 * Real.pi))).re)
      (∫ t : ℝ, (𝓕 f t).re * (-(deriv riemannZeta ⟨σ,t⟩ / riemannZeta ⟨σ,t⟩).re)) := by
  have hs := hasSum_test_zeta_prime (q := fun t => (𝓕 f t).re) hF.re hσ
  convert hs using 1
  funext n
  congr 1
  let y := Real.log n / (2 * Real.pi)
  have he := hf.fourierInv_fourier_eq hF (hc.continuousAt (x := y))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at he
  have hm (t : ℝ) :
      ‖Complex.exp (↑(-2 * Real.pi * t * -y) * Complex.I) • 𝓕 f t‖ = ‖𝓕 f t‖ := by
    simp [Complex.norm_exp]
  have hi : Integrable (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * -y) * Complex.I) • 𝓕 f t) := by
    refine hF.norm.mono' ?_ (ae_of_all _ fun t => (hm t).le)
    have hcont : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
    fun_prop
  have hre := integral_re hi
  simp only [RCLike.re_to_complex] at hre
  rw [← he, ← hre]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul, Complex.mul_re, hreal, mul_zero, sub_zero, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one,
    Real.exp_zero, one_mul]
  have ht : -2 * Real.pi * t * -y = t * Real.log n := by
    dsimp [y]
    field_simp [Real.pi_ne_zero]
  rw [ht, mul_comm]

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

open MeasureTheory Complex SchoenfeldRH
open scoped FourierTransform

noncomputable def weilArchPole (t : ℝ) : ℝ :=
  let s : ℂ := ⟨3 / 2, t⟩
  (1 / s + 1 / (s - 1) - (Real.log Real.pi : ℂ) / 2 + digamma (s / 2) / 2).re

theorem fourier_weil_explicit_formula (hRH : RiemannHypothesis)
    {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f) (hF : Integrable (𝓕 f))
    (hreal : ∀ t, (𝓕 f t).im = 0) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ t, |(𝓕 f t).re| ≤ M / (1 + t ^ 2)) :
    Real.pi * (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
      (analyticOrderNatAt riemannXi ρ : ℝ) * (𝓕 (fun u => f u * poissonExp u) (ρ : ℂ).im).re) +
      (∑' n : ℕ, primeZetaWeight (3 / 2) n * (f (Real.log n / (2 * Real.pi))).re) =
        ∫ t : ℝ, (𝓕 f t).re * weilArchPole t := by
  have hfc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  let q := fun t => (𝓕 f t).re
  have h1 := (xi_test_bounds (q := q) hRH (Complex.continuous_re.comp hfc) hM hbound).1
  have h2 := (prime_test_bounds (q := q) hF.re (by norm_num : (1 : ℝ) < 3 / 2)).1
  rw [(hasSum_fourier_test_xi hRH hf hM hbound).tsum_eq,
    (hasSum_fourier_test_zeta_prime hc hf hF hreal (by norm_num : (1 : ℝ) < 3 / 2)).tsum_eq,
    ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul, ← integral_add h1 h2]
  apply integral_congr_ae
  filter_upwards with t
  let s : ℂ := ⟨3 / 2, t⟩
  have hz := logDeriv_riemannZeta_eq (s := s) (by norm_num [s])
  have harch : deriv riemannXi s / riemannXi s - deriv riemannZeta s / riemannZeta s =
      1 / s + 1 / (s - 1) - (Real.log Real.pi : ℂ) / 2 + digamma (s / 2) / 2 := by
    rw [hz]
    ring
  have harchre := congrArg Complex.re harch
  rw [Complex.sub_re] at harchre
  change q t * (deriv riemannXi s / riemannXi s).re + q t * (-(deriv riemannZeta s / riemannZeta s).re) =
    q t * weilArchPole t
  rw [← mul_add]
  exact congrArg (q t * ·) ((sub_eq_add_neg _ _).symm.trans harchre)

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

open MeasureTheory Complex Real Set
open scoped FourierTransform

noncomputable def cauchyRadial (b t : ℝ) : ℝ := b / (Real.pi * (b ^ 2 + t ^ 2))

noncomputable def poissonExpScaled (b x : ℝ) : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * b * |x|)

theorem fourier_poissonExpScaled {b : ℝ} (hb : 0 < b) (w : ℝ) :
    𝓕 (poissonExpScaled b) w = (cauchyRadial b w : ℂ) := by
  let A : ℂ := 2 * Real.pi * ((b : ℂ) - (w : ℂ) * Complex.I)
  let B : ℂ := -2 * Real.pi * ((b : ℂ) + (w : ℂ) * Complex.I)
  have ha : 0 < A.re := by simp [A]; positivity
  have hb' : B.re < 0 := by simp [B]; positivity
  let F (x : ℝ) : ℂ := Complex.exp ((-2 * Real.pi * x * w : ℝ) * Complex.I) * poissonExpScaled b x
  have hpos (x : ℝ) (hx : 0 < x) : F x = Complex.exp (B * x) := by
    simp only [F, poissonExpScaled, abs_of_pos hx, ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [B]
    ring
  have hneg (x : ℝ) (hx : x ≤ 0) : F x = Complex.exp (A * x) := by
    simp only [F, poissonExpScaled, abs_of_nonpos hx, ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [A]
    ring
  have hi : IntegrableOn F (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic ha 0).congr_fun (fun x hx => (hneg x hx).symm) measurableSet_Iic
  have hj : IntegrableOn F (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hb' 0).congr_fun (fun x hx => (hpos x hx).symm) measurableSet_Ioi
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x, F x) = _
  have epos : EqOn F (fun x : ℝ => Complex.exp (B * x)) (Ioi (0 : ℝ)) := fun _ hx => hpos _ hx
  rw [← intervalIntegral.integral_Iic_add_Ioi hi hj, setIntegral_congr_fun measurableSet_Iic hneg,
    setIntegral_congr_fun measurableSet_Ioi epos, integral_exp_mul_complex_Iic ha,
    integral_exp_mul_complex_Ioi hb']
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, cauchyRadial, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
  have hau : A ≠ 0 := by intro h; simp [h] at ha
  have hbu : B ≠ 0 := by intro h; simp [h] at hb'
  have hd : ((b ^ 2 + w ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < b^2+w^2).ne'
  push_cast at hd
  field_simp [hau, hbu, hd, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  dsimp [A,B]
  ring_nf
  simp [Complex.I_sq]

theorem poissonExpScaled_integrable {b : ℝ} (hb : 0 < b) : Integrable (poissonExpScaled b) := by
  have he := fourier_poissonExpScaled hb 0
  rw [Real.fourier_real_eq_integral_exp_smul] at he
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at he
  by_contra hn
  rw [integral_undef hn] at he
  have hpos : 0 < cauchyRadial b 0 := by unfold cauchyRadial; positivity
  exact (Complex.ofReal_ne_zero.mpr hpos.ne') he.symm

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

open MeasureTheory Complex
open scoped FourierTransform

theorem cauchyRadial_add_one {b : ℝ} (hb : 0 < b) (a : ℝ) :
    (∫ t : ℝ, cauchyRadial b t * cauchyRadial 1 (t - a)) = cauchyRadial (b + 1) a := by
  have he := poisson_integral_fourier (poissonExpScaled_integrable hb) a
  have hmul (u : ℝ) : poissonExpScaled b u * poissonExp u = poissonExpScaled (b + 1) u := by
    simp only [poissonExpScaled, poissonExp, ← Complex.exp_add, Complex.ofReal_add, Complex.ofReal_one]
    congr 1
    ring
  simp_rw [fourier_poissonExpScaled hb, hmul] at he
  rw [fourier_poissonExpScaled (by linarith)] at he
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  convert he using 2 with t
  simp only [poissonCauchy, cauchyRadial, one_pow, one_div, Complex.ofReal_mul]

theorem cauchyRadial_one_integral (a : ℝ) : (∫ t : ℝ, cauchyRadial 1 (t - a)) = 1 := by
  simp only [cauchyRadial, one_pow, one_div, mul_inv_rev, integral_mul_const,
    integral_sub_right_eq_self (fun t : ℝ => (1 + t ^ 2)⁻¹) a, integral_univ_inv_one_add_sq,
    mul_inv_cancel₀ Real.pi_ne_zero]

theorem integrable_cauchyRadial_one (a : ℝ) : Integrable (fun t : ℝ => cauchyRadial 1 (t - a)) := by
  simpa only [cauchyRadial, one_pow, one_div, mul_inv_rev] using
    (integrable_inv_one_add_sq.comp_sub_right a).mul_const Real.pi⁻¹

noncomputable def weilGammaDensity (σ t : ℝ) : ℝ :=
  let s : ℂ := ⟨σ, t⟩
  (1 / s + Complex.digamma (s / 2) / 2).re + Real.eulerMascheroniConstant / 2

private theorem real_inv_shift_zero (σ t a : ℝ) :
    (1 / ((⟨σ,t⟩ : ℂ) - (-a : ℝ))).re = Real.pi * cauchyRadial (a + σ) t := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  simp only [sub_neg_eq_add, sub_zero, cauchyRadial]
  field_simp [Real.pi_ne_zero]
  ring

private theorem gammaDensity_term_nonneg {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (t : ℝ) :
    0 ≤ 1 / a - Real.pi * cauchyRadial (a + σ) t := by
  unfold cauchyRadial
  have h : 0 < (a + σ)^2 + t^2 := by positivity
  field_simp [Real.pi_ne_zero]
  nlinarith [sq_nonneg t, mul_nonneg ha.le hσ.le, sq_nonneg σ]

private theorem gammaDensity_hasSum {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    HasSum (fun k : ℕ => 1 / (2 * ((k : ℝ) + 1)) -
        Real.pi * cauchyRadial (2 * ((k : ℝ) + 1) + σ) t) (weilGammaDensity σ t) := by
  let s : ℂ := ⟨σ,t⟩
  have ht := (Complex.hasSum_re (SchoenfeldRH.Explicit.hasSum_trivZero (s := s) hσ)).neg
  convert ht using 1
  · funext k
    let a := 2 * ((k : ℝ) + 1)
    have htr : SchoenfeldRH.Explicit.trivZero k = ((-a : ℝ) : ℂ) := by simp [SchoenfeldRH.Explicit.trivZero, a]
    rw [htr, Complex.add_re, real_inv_shift_zero, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.ofReal_re]
    rw [div_neg]
    dsimp [a]
    ring
  · rw [show 1 / 2 * Complex.digamma (s / 2) = Complex.digamma (s / 2) / 2 by ring]
    simp only [weilGammaDensity, Complex.neg_re, neg_neg, Complex.add_re,
      Complex.div_ofNat_re, Complex.ofReal_re, s]
    ring

private theorem cauchyRadial_nonneg {b : ℝ} (hb : 0 ≤ b) (t : ℝ) : 0 ≤ cauchyRadial b t := by
  unfold cauchyRadial
  positivity

private theorem cauchyRadial_continuous {b : ℝ} (hb : 0 < b) : Continuous (cauchyRadial b) := by
  unfold cauchyRadial
  fun_prop (disch := intros; positivity)

theorem poisson_gamma_shift {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Integrable (fun t => cauchyRadial 1 (t - x) * weilGammaDensity σ t) ∧
      (∫ t : ℝ, cauchyRadial 1 (t-x) * weilGammaDensity σ t) = weilGammaDensity (σ+1) x := by
  let T (a t : ℝ) := 1/a - Real.pi * cauchyRadial (a + σ) t
  let P := fun t => cauchyRadial 1 (t - x)
  let A (k : ℕ) : ℝ := 2 * ((k : ℝ) + 1)
  let F (k : ℕ) (t : ℝ) := P t * T (A k) t
  have hA (k : ℕ) : 0 < A k := by dsimp [A]; positivity
  have hP (t : ℝ) : 0 ≤ P t := cauchyRadial_nonneg zero_le_one _
  have hcP : Continuous P := (cauchyRadial_continuous zero_lt_one).comp (continuous_id.sub continuous_const)
  have hiP : Integrable P := integrable_cauchyRadial_one x
  have hT {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 ≤ T a t := gammaDensity_term_nonneg ha hσ _
  have hF (k : ℕ) (t : ℝ) : 0 ≤ F k t := mul_nonneg (hP _) (hT (hA k) _)
  have hTP {a : ℝ} (ha : 0 < a) : Integrable (fun t => P t * T a t) := by
    have htc : Continuous (T a) := continuous_const.sub
      (continuous_const.mul (cauchyRadial_continuous (add_pos ha hσ)))
    refine hiP.mul_bdd htc.aestronglyMeasurable (c := 1/a) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (hT ha t)]
    exact sub_le_self _ (mul_nonneg Real.pi_pos.le (cauchyRadial_nonneg (add_pos ha hσ).le t))
  have eval {a : ℝ} (ha : 0 < a) :
      (∫ t : ℝ, P t * T a t) = 1/a - Real.pi * cauchyRadial (a + (σ+1)) x := by
    have hpr : Integrable (fun t => cauchyRadial (a+σ) t * P t) := by
      refine hiP.bdd_mul (cauchyRadial_continuous (add_pos ha hσ)).aestronglyMeasurable
        (c := (a+σ) / (Real.pi * (a+σ)^2)) (ae_of_all _ fun t => ?_)
      rw [Real.norm_of_nonneg (cauchyRadial_nonneg (add_pos ha hσ).le _)]
      unfold cauchyRadial
      apply div_le_div_of_nonneg_left (add_pos ha hσ).le (by positivity)
      gcongr
      exact le_add_of_nonneg_right (sq_nonneg _)
    have eqn (t : ℝ) : P t * T a t = (1/a) * P t - Real.pi * (cauchyRadial (a+σ) t * P t) := by
      dsimp only [T]
      ring
    simp_rw [eqn]
    rw [integral_sub (hiP.const_mul _) (hpr.const_mul _), integral_const_mul, integral_const_mul,
      cauchyRadial_one_integral x, cauchyRadial_add_one (add_pos ha hσ) x, mul_one, add_assoc]
  have hint (k : ℕ) : Integrable (F k) := hTP (hA k)
  have hsum := gammaDensity_hasSum (show 0 < σ+1 by linarith) x
  have hnorm : Summable fun k => ∫ t, ‖F k t‖ := by
    simpa only [Real.norm_of_nonneg (hF _ _), F, eval (hA _), A] using hsum.summable
  have kernel (t : ℝ) : (∑' k, F k t) = P t * weilGammaDensity σ t :=
    ((gammaDensity_hasSum hσ t).mul_left (P t)).tsum_eq
  have hintsum := integrable_tsum_real_zero_test hint hnorm
  have he := integral_tsum_of_summable_integral_norm hint hnorm
  simp_rw [kernel] at hintsum he
  refine ⟨hintsum, he.symm.trans ?_⟩
  simp only [F, eval (hA _), A]
  exact hsum.tsum_eq

private theorem measurable_weilGammaDensity {σ : ℝ} (hσ : 0 < σ) : Measurable (weilGammaDensity σ) := by
  have eqn (t : ℝ) := (gammaDensity_hasSum hσ t).tsum_eq
  rw [← funext eqn]
  apply Measurable.tsum
  intro k
  exact measurable_const.sub (measurable_const.mul
    (cauchyRadial_continuous (show 0 < 2 * ((k : ℝ) + 1) + σ by positivity)).measurable)

private theorem weilGammaDensity_nonneg {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : 0 ≤ weilGammaDensity σ t := by
  rw [← (gammaDensity_hasSum hσ t).tsum_eq]
  exact tsum_nonneg (fun k => gammaDensity_term_nonneg (by positivity) hσ t)

private theorem gamma_shift_test_bounds {q : ℝ → ℝ} (hq : Continuous q) {M : ℝ}
    (hqM : ∀ t, |q t| ≤ M / (1 + t^2)) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ => q t * weilGammaDensity (σ+1) t) ∧
    Integrable (fun y : ℝ => (∫ t : ℝ, q t * cauchyRadial 1 (t-y)) * weilGammaDensity σ y) ∧
    (∫ t : ℝ, q t * weilGammaDensity (σ+1) t) =
      ∫ y : ℝ, (∫ t : ℝ, q t * cauchyRadial 1 (t-y)) * weilGammaDensity σ y := by
  let F (t y : ℝ) := q t * (cauchyRadial 1 (y-t) * weilGammaDensity σ y)
  have he (t : ℝ) : (∫ y : ℝ, F t y) = q t * weilGammaDensity (σ+1) t := by
    dsimp only [F]
    rw [integral_const_mul, (poisson_gamma_shift hσ t).2]
  have hnorm (t : ℝ) : (∫ y : ℝ, ‖F t y‖) = |q t| * weilGammaDensity (σ+1) t := by
    dsimp only [F]
    simp only [norm_mul (q t), Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (cauchyRadial_nonneg zero_le_one _) (weilGammaDensity_nonneg hσ _)),
      integral_const_mul, (poisson_gamma_shift hσ t).2]
  have hg := measurable_weilGammaDensity hσ
  have hG := measurable_weilGammaDensity (show 0 < σ+1 by linarith)
  have hP := (cauchyRadial_continuous zero_lt_one).measurable
  have hmeas : Measurable (Function.uncurry F) :=
    (hq.measurable.comp measurable_fst).mul
      ((hP.comp (measurable_snd.sub measurable_fst)).mul (hg.comp measurable_snd))
  have h_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun t => (poisson_gamma_shift hσ t).1.const_mul (q t)), ?_⟩
    change Integrable (fun t : ℝ => ∫ y, ‖F t y‖)
    simp_rw [hnorm]
    have hmain := (poisson_gamma_shift (show 0 < σ+1 by linarith) 0).1.const_mul (M * Real.pi)
    apply hmain.mono' (hq.abs.measurable.mul hG).aestronglyMeasurable
    apply ae_of_all
    intro t
    have hn := weilGammaDensity_nonneg (show 0 < σ+1 by linarith) t
    change ‖|q t| * weilGammaDensity (σ+1) t‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hn)]
    change _ ≤ M * Real.pi * (cauchyRadial 1 (t-0) * weilGammaDensity (σ+1) t)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hn
    apply (hqM t).trans_eq
    simp only [cauchyRadial, one_pow, sub_zero, one_div]
    field_simp [Real.pi_ne_zero]
  have hr (y : ℝ) : (∫ t, F t y) =
      (∫ t : ℝ, q t * cauchyRadial 1 (t-y)) * weilGammaDensity σ y := by
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    have hK : cauchyRadial 1 (y-t) = cauchyRadial 1 (t-y) := by
      simp only [cauchyRadial, sub_sq_comm y t]
    dsimp only [F]
    rw [hK, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [←he]
    exact h_int.integral_prod_left
  · simp_rw [←hr]
    exact h_int.integral_prod_right
  · simp_rw [←he, ←hr]
    exact integral_integral_swap h_int

private theorem cauchyRadial_integrable {b : ℝ} (hb : 0 < b) : Integrable (cauchyRadial b) := by
  have hi := ProbabilityTheory.integrable_cauchyPDFReal (γ := ⟨b,hb.le⟩) 0
  convert hi using 1
  funext t
  simp only [cauchyRadial, ProbabilityTheory.cauchyPDFReal, sub_zero, div_eq_mul_inv, mul_inv_rev]
  change b * ((b^2+t^2)⁻¹ * Real.pi⁻¹) = Real.pi⁻¹ * b * (t^2+b^2)⁻¹
  rw [add_comm (t^2)]
  ring

theorem fourier_scaled_cauchyRadial {b : ℝ} (hb : 0 < b) (u : ℝ) :
    𝓕 (fun t : ℝ => (cauchyRadial b t : ℂ)) u = poissonExpScaled b u := by
  have hf := poissonExpScaled_integrable hb
  have e := funext (fourier_poissonExpScaled hb)
  have hG : Integrable (𝓕 (poissonExpScaled b)) := e ▸ (cauchyRadial_integrable hb).ofReal
  have hcont : Continuous (poissonExpScaled b) := by unfold poissonExpScaled; fun_prop
  have h := hf.fourierInv_fourier_eq hG (hcont.continuousAt (x := -u))
  simpa [e, Real.fourierInv_eq_fourier_neg, poissonExpScaled] using h

theorem fourier_test_scaled_pole {f : ℝ → ℂ} (hf : Integrable f) {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ, (𝓕 f t).re * cauchyRadial b t) = (∫ u : ℝ, f u * poissonExpScaled b u).re := by
  let p := fun t : ℝ => (cauchyRadial b t : ℂ)
  have hi : Integrable p := (cauchyRadial_integrable hb).ofReal
  have hflip : (∫ t : ℝ, 𝓕 f t * p t) = ∫ u : ℝ, f u * 𝓕 p u := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hf hi
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hp := hi.bdd_mul hc.aestronglyMeasurable (ae_of_all _ (Real.norm_fourier_le_integral_norm f))
  have hre := integral_re hp
  simp only [RCLike.re_to_complex] at hre
  simp only [p, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  simpa only [p, fourier_scaled_cauchyRadial hb] using hre.trans (congrArg Complex.re hflip)

theorem poisson_integral_fourier_re {f : ℝ → ℂ} (hf : Integrable f) (a : ℝ) :
    (∫ t : ℝ, (𝓕 f t).re * cauchyRadial 1 (t-a)) =
      (𝓕 (fun u => f u * poissonExp u) a).re := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hi := (poissonCauchy_integrable.comp_sub_right a).bdd_mul hc.aestronglyMeasurable
    (ae_of_all _ (Real.norm_fourier_le_integral_norm f))
  have hre := integral_re hi
  simp only [RCLike.re_to_complex] at hre
  simp only [poissonCauchy, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  simpa only [cauchyRadial, one_pow, one_div] using hre.trans (congrArg Complex.re (poisson_integral_fourier hf a))

noncomputable def weilCriticalArch (t : ℝ) : ℝ :=
  (Complex.digamma ((⟨1 / 2, t⟩ : ℂ) / 2)).re / 2 - Real.log Real.pi / 2

private theorem real_inv_vertical (b t : ℝ) : (1 / (⟨b,t⟩ : ℂ)).re = Real.pi * cauchyRadial b t := by
  simpa using real_inv_shift_zero b t 0

private theorem arch_upper_decomposition (t : ℝ) :
    weilArchPole t = weilGammaDensity (3 / 2) t + Real.pi * cauchyRadial (1 / 2) t -
      (Real.eulerMascheroniConstant + Real.log Real.pi) / 2 := by
  have h : (⟨3 / 2,t⟩:ℂ) - 1 = ⟨1 / 2, t⟩ := by apply Complex.ext <;> norm_num
  simp only [weilArchPole, weilGammaDensity, h, Complex.add_re, Complex.sub_re,
    Complex.div_ofNat_re, Complex.ofReal_re, real_inv_vertical]
  ring

private theorem arch_lower_decomposition (t : ℝ) :
    weilCriticalArch t = weilGammaDensity (1 / 2) t - Real.pi * cauchyRadial (1 / 2) t -
      (Real.eulerMascheroniConstant + Real.log Real.pi) / 2 := by
  simp only [weilCriticalArch, weilGammaDensity, Complex.add_re, Complex.div_ofNat_re,
    real_inv_vertical]
  ring

private theorem integral_weighted_combination {q A P : ℝ → ℝ} (hQ : Integrable q)
    (hA : Integrable (fun t => q t * A t)) (hP : Integrable (fun t => q t * P t)) (m c : ℝ) :
    (∫ t : ℝ, q t * (A t + m * P t - c)) = (∫ t, q t * A t) + m * (∫ t, q t * P t) -
      c * ∫ t, q t := by
  have h (t : ℝ) : q t * (A t + m * P t - c) = (q t * A t + m * (q t * P t)) - c * q t := by ring
  simp_rw [h]
  have hi : Integrable (fun t => q t * A t + m * (q t * P t)) := hA.add (hP.const_mul m)
  rw [integral_sub hi (hQ.const_mul c), integral_add hA (hP.const_mul m),
    integral_const_mul, integral_const_mul]

private theorem integral_fourier_re {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hF : Integrable (𝓕 f)) : (∫ t : ℝ, (𝓕 f t).re) = (f 0).re := by
  have h := hf.fourierInv_fourier_eq hF (hc.continuousAt (x := 0))
  simp [Real.fourierInv_eq] at h
  exact (integral_re hF).trans (congrArg Complex.re h)

private theorem integrable_fourier_cauchy {f : ℝ → ℂ} (hf : Integrable f) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ => (𝓕 f t).re * cauchyRadial b t) := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  apply (cauchyRadial_integrable hb).bdd_mul (Complex.continuous_re.comp hc).aestronglyMeasurable
    (c := ∫ t : ℝ, ‖f t‖)
  exact ae_of_all _ (fun t => (Complex.abs_re_le_norm _).trans (Real.norm_fourier_le_integral_norm f t))

theorem critical_line_weil_formula (hRH : RiemannHypothesis)
    {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f) (hF : Integrable (𝓕 f))
    (hreal : ∀ t, (𝓕 f t).im = 0) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ t, |(𝓕 f t).re| ≤ M / (1+t^2))
    (hG : Integrable (𝓕 (fun u => f u * poissonExp u))) :
    let g := fun u => f u * poissonExp u
    Real.pi * (∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
      (analyticOrderNatAt riemannXi ρ : ℝ) * (𝓕 g (ρ : ℂ).im).re) +
      (∑' n : ℕ, primeZetaWeight (3 / 2) n * (f (Real.log n / (2 * Real.pi))).re) =
      (∫ t : ℝ, (𝓕 g t).re * weilCriticalArch t) +
        Real.pi * (∫ u : ℝ, f u * poissonExpScaled (1/2) u).re +
        Real.pi * (∫ u : ℝ, g u * poissonExpScaled (1/2) u).re := by
  let g := fun u => f u * poissonExp u
  let q := fun t => (𝓕 f t).re
  let r := fun t => (𝓕 g t).re
  have hfc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hec : Continuous poissonExp := by unfold poissonExp; fun_prop
  have hgi : Integrable g := hf.mul_bdd hec.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun t => by
      simp only [poissonExp, Complex.norm_exp]
      apply Real.exp_le_one_iff.mpr
      simp
      positivity)
  have shift := gamma_shift_test_bounds (q := q) (Complex.continuous_re.comp hfc) hbound
    (by norm_num : (0 : ℝ) < 1/2)
  norm_num only at shift
  have hi (y : ℝ) : (∫ t : ℝ, q t * cauchyRadial 1 (t - y)) = r y := poisson_integral_fourier_re hf y
  simp_rw [hi] at shift
  have hF0 := integral_fourier_re hc hf hF
  have hG0 := integral_fourier_re (hc.mul hec) hgi hG
  have hmass : (∫ t, q t) = ∫ t, r t := by
    rw [show (∫ t, q t) = (f 0).re from hF0, show (∫ t, r t) = (g 0).re from hG0]
    simp [g, poissonExp]
  let P := cauchyRadial (1/2)
  let c := (Real.eulerMascheroniConstant + Real.log Real.pi)/2
  have hiQ : Integrable q := hF.re
  have hiR : Integrable r := hG.re
  have htop := integral_weighted_combination (A := weilGammaDensity (3/2)) (P := P) hiQ shift.1
    (integrable_fourier_cauchy hf (by norm_num : (0 : ℝ) < 1/2)) Real.pi c
  have hbot := integral_weighted_combination (A := weilGammaDensity (1/2)) (P := P) hiR shift.2.1
    (integrable_fourier_cauchy hgi (by norm_num : (0 : ℝ) < 1/2)) (-Real.pi) c
  have high (t : ℝ) : weilGammaDensity (3/2) t + Real.pi * P t - c = weilArchPole t :=
    (arch_upper_decomposition t).symm
  have low (t : ℝ) : weilGammaDensity (1/2) t + -Real.pi * P t - c = weilCriticalArch t := by
    rw [arch_lower_decomposition, neg_mul, ← sub_eq_add_neg]
  simp_rw [high] at htop
  simp_rw [low] at hbot
  have hsum := fourier_weil_explicit_formula hRH hc hf hF hreal hM hbound
  dsimp only
  change _ = (∫ t, r t * weilCriticalArch t) + _ + _
  rw [hsum]
  change (∫ t, q t * weilArchPole t) = _
  rw [htop, hbot, ← fourier_test_scaled_pole hf (by norm_num : (0 : ℝ) < 1/2),
    ← fourier_test_scaled_pole hgi (by norm_num : (0 : ℝ) < 1/2), hmass, shift.2.2]
  change _ = _ + Real.pi * (∫ t, q t * P t) + Real.pi * (∫ t, r t * P t)
  ring

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

open MeasureTheory Real Set

private theorem cosine_half_interval_decay {F : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hF : ContDiff ℝ 2 F) (hend : F D = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℝ, (1+k^2) * |∫ x in (0 : ℝ)..D, F x * Real.cos (k*x)| ≤ M := by
  have hF1 : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF).2.2
  have hd1 (x : ℝ) := (hF.differentiable (by decide) x).hasDerivAt
  have hd2 (x : ℝ) := (hF1.differentiable (by decide) x).hasDerivAt
  let C (k x : ℝ) := Real.cos (k*x)
  let S (k x : ℝ) := Real.sin (k*x)
  have co (k : ℝ) : Continuous (C k) := by unfold C; fun_prop
  have si (k : ℝ) : Continuous (S k) := by unfold S; fun_prop
  have dC (k x : ℝ) : HasDerivAt (C k) (-k * S k x) x := by
    convert (Real.hasDerivAt_cos (k*x)).comp x ((hasDerivAt_id x).const_mul k) using 1 <;>
      simp [C, S, mul_comm, Function.comp_def]
  have dS (k x : ℝ) : HasDerivAt (S k) (k * C k x) x := by
    convert (Real.hasDerivAt_sin (k*x)).comp x ((hasDerivAt_id x).const_mul k) using 1 <;>
      simp [C, S, mul_comm, Function.comp_def]
  let E (H : ℝ → ℝ) := ∫ x in (0 : ℝ)..D, |H x|
  have absint (H : ℝ → ℝ) (hc : Continuous H) (k : ℝ) :
      |∫ x in (0 : ℝ)..D, H x * C k x| ≤ E H := by
    apply (intervalIntegral.abs_integral_le_integral_abs hD).trans
    apply intervalIntegral.integral_mono_on hD ((hc.mul (co k)).abs.intervalIntegrable _ _)
      (hc.abs.intervalIntegrable _ _)
    intro x _
    change |H x * C k x| ≤ |H x|
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  let F2 := deriv (deriv F)
  have hc2 : Continuous F2 := hF1.continuous_deriv le_rfl
  let M := E F + |deriv F D| + |deriv F 0| + E F2
  have hEnon (H : ℝ → ℝ) : 0 ≤ E H := intervalIntegral.integral_nonneg hD (fun _ _ => abs_nonneg _)
  refine ⟨M, by dsimp only [M]; linarith [hEnon F, hEnon F2, abs_nonneg (deriv F D), abs_nonneg (deriv F 0)], ?_⟩
  intro k
  let A := ∫ x in (0 : ℝ)..D, F x * C k x
  let B := ∫ x in (0 : ℝ)..D, deriv F x * S k x
  let J := ∫ x in (0 : ℝ)..D, F2 x * C k x
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := D)
    hF.continuous.continuousOn (si k).continuousOn (fun x _ => hd1 x) (fun x _ => dS k x)
    (hF1.continuous.intervalIntegrable _ _) ((continuous_const.mul (co k)).intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := D)
    hF1.continuous.continuousOn (co k).continuousOn (fun x _ => hd2 x) (fun x _ => dC k x)
    (hc2.intervalIntegrable _ _) ((continuous_const.mul (si k)).intervalIntegrable _ _)
  have h1a (x : ℝ) : F x * (k * C k x) = k * (F x * C k x) := by ring
  have h2a (x : ℝ) : deriv F x * (-k * S k x) = -k * (deriv F x * S k x) := by ring
  simp_rw [h1a] at h1
  simp_rw [h2a] at h2
  rw [intervalIntegral.integral_const_mul, hend, zero_mul, show S k 0 = 0 by simp [S], mul_zero,
    sub_zero, zero_sub] at h1
  rw [intervalIntegral.integral_const_mul, show C k 0 = 1 by simp [C], mul_one] at h2
  change k * A = -B at h1
  change -k * B = deriv F D * C k D - deriv F 0 - J at h2
  have hId : k^2 * A = deriv F D * C k D - deriv F 0 - J := by linear_combination k*h1 + h2
  have hBnd : k^2 * |A| ≤ |deriv F D| + |deriv F 0| + E F2 := calc
    _ = |k^2*A| := by simp only [abs_mul, abs_of_nonneg (sq_nonneg k)]
    _ ≤ |deriv F D * C k D - deriv F 0| + |J| := by rw [hId]; exact abs_sub _ _
    _ ≤ |deriv F D * C k D| + |deriv F 0| + |J| := by gcongr; exact abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul]
      gcongr
      · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      · exact absint F2 hc2 k
  change (1 + k^2) * |A| ≤ M
  dsimp only [M]
  linarith [absint F hF.continuous k]

open Complex
open scoped FourierTransform

noncomputable def reflectProfile (D : ℝ) (F : ℝ → ℝ) (x : ℝ) := if |x| ≤ D then F |x| else 0

private theorem reflectProfile_continuous {D : ℝ} {F : ℝ → ℝ} (hc : Continuous F) (hD : F D = 0) :
    Continuous (reflectProfile D F) := by
  apply Continuous.if_le (hc.comp continuous_abs) continuous_const continuous_abs continuous_const
  intro x hx
  simpa only [Function.comp_apply, hx] using hD

private theorem reflectProfile_compact (D : ℝ) (F : ℝ → ℝ) : HasCompactSupport (reflectProfile D F) := by
  apply HasCompactSupport.intro isCompact_Icc (K := Icc (-D) D)
  intro x hx
  have ho : ¬ |x| ≤ D := fun h => hx (abs_le.mp h)
  simp [reflectProfile, ho]

private theorem reflectProfile_cos {D : ℝ} (hD : 0 ≤ D) {F : ℝ → ℝ} (hc : Continuous F) (he : F D = 0)
    (k : ℝ) : (∫ x : ℝ, reflectProfile D F x * Real.cos (k*x)) =
      2 * ∫ x in (0 : ℝ)..D, F x * Real.cos (k*x) := by
  let g := fun x => reflectProfile D F x * Real.cos (k*x)
  have hc' : Continuous g := (reflectProfile_continuous hc he).mul (by fun_prop)
  have hz (x : ℝ) (hx : x ∉ Icc (-D) D) : g x = 0 := by
    have ha : ¬ |x| ≤ D := fun h => hx (abs_le.mp h)
    simp [g, reflectProfile, ha]
  change (∫ x, g x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (show -D ≤ D by linarith),
    ←intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc'.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)]
  have hneg : (∫ x in (-D)..0, g x) = ∫ x in (0 : ℝ)..D, g x := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg (a := 0) (b := D) g]
    apply intervalIntegral.integral_congr
    intro x _
    simp [g, reflectProfile, mul_neg]
  rw [hneg]
  have eq : (∫ x in (0 : ℝ)..D, g x) = ∫ x in (0 : ℝ)..D, F x * Real.cos (k*x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hD] at hx
    simp [g, reflectProfile, abs_of_nonneg hx.1, hx.2]
  rw [eq, two_mul]

private theorem fourier_of_even_real {g : ℝ → ℝ} (hi : Integrable g) (hg : ∀ x, g (-x) = g x)
    (w : ℝ) : 𝓕 (fun t => ((g t : ℝ) : ℂ)) w = ((∫ x : ℝ, g x * Real.cos (2 * Real.pi * w * x) : ℝ) : ℂ) := by
  let K (x : ℝ) := Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) * (g x : ℂ)
  have hint : Integrable K := by
    have hf : Integrable (fun x => (g x : ℂ)) := hi.ofReal
    refine hf.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ (fun x => ?_))
    simp [Complex.norm_exp]
  have hre (x : ℝ) : (K x).re = g x * Real.cos (2 * Real.pi * w * x) := by
    dsimp only [K]
    simp only [Complex.mul_re, Complex.exp_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one, Real.exp_zero,
      one_mul]
    rw [show -2 * Real.pi * x * w = -(2*Real.pi*w*x) by ring, Real.cos_neg, mul_comm]
  have him (x : ℝ) : (K (-x)).im = -(K x).im := by
    dsimp only [K]
    rw [hg]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.exp_im, Complex.mul_re, Complex.I_re, Complex.I_im, add_zero, sub_zero,
      mul_one, Real.exp_zero, one_mul]
    rw [show -2 * Real.pi * -x * w = -(-2*Real.pi*x*w) by ring, Real.sin_neg, neg_mul]
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x, K x) = _
  apply Complex.ext
  · have h := integral_re hint
    simp only [RCLike.re_to_complex, hre] at h
    exact h.symm
  · have h := integral_im hint
    simp only [RCLike.im_to_complex] at h
    rw [← h, Complex.ofReal_im]
    have he := integral_neg_eq_self (fun x => (K x).im) volume
    simp_rw [him, integral_neg] at he
    linarith

theorem fourier_reflectProfile {D : ℝ} (hD : 0 ≤ D) {F : ℝ → ℝ} (hc : Continuous F) (he : F D = 0)
    (w : ℝ) : 𝓕 (fun x => (reflectProfile D F x : ℂ)) w =
      ((2 * ∫ x in (0 : ℝ)..D, F x * Real.cos (2*Real.pi*w*x) : ℝ) : ℂ) := by
  have hi : Integrable (reflectProfile D F) :=
    (reflectProfile_continuous hc he).integrable_of_hasCompactSupport (reflectProfile_compact D F)
  rw [fourier_of_even_real hi (fun x => by simp [reflectProfile]), reflectProfile_cos hD hc he]

theorem fourier_reflectProfile_decay {D : ℝ} (hD : 0 ≤ D) {F : ℝ → ℝ} (hc : ContDiff ℝ 2 F)
    (he : F D = 0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      ‖𝓕 (fun x => (reflectProfile D F x : ℂ)) t‖ ≤ M / (1+t^2) := by
  obtain ⟨M,hM,hbound⟩ := cosine_half_interval_decay hD hc he
  refine ⟨2*M, by positivity, fun t => ?_⟩
  rw [fourier_reflectProfile hD hc.continuous he, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    le_div_iff₀ (by positivity)]
  have h := hbound (2 * Real.pi * t)
  have hsq : t^2 ≤ (2 * Real.pi * t)^2 := by
    rw [mul_pow]
    have hp := Real.pi_gt_three
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ (2*Real.pi)^2-1 by nlinarith)]
  have := mul_le_mul_of_nonneg_right (add_le_add_left hsq 1)
    (abs_nonneg (∫ x in (0 : ℝ)..D, F x * Real.cos (2 * Real.pi * t * x)))
  nlinarith

noncomputable def cosineProfile (D a x : ℝ) : ℝ :=
  Real.exp (a*x) * ((1 - x / D) * Real.cos (Real.pi * (x / D)) + Real.sin (Real.pi * (x / D)) / Real.pi)

private theorem cosineProfile_smooth (D a : ℝ) : ContDiff ℝ 2 (cosineProfile D a) := by
  unfold cosineProfile
  fun_prop

private theorem cosineProfile_endpoint {D : ℝ} (hD : 0 < D) (a : ℝ) : cosineProfile D a D = 0 := by
  simp [cosineProfile, div_self hD.ne']

noncomputable def cosineEnvelope (D a x : ℝ) : ℂ := (reflectProfile D (cosineProfile D a) x : ℝ)

private theorem cosineEnvelope_data {D : ℝ} (hD : 0 < D) (a : ℝ) :
    Continuous (cosineEnvelope D a) ∧ Integrable (cosineEnvelope D a) ∧ Integrable (𝓕 (cosineEnvelope D a)) ∧
    (∀ t, (𝓕 (cosineEnvelope D a) t).im = 0) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖𝓕 (cosineEnvelope D a) t‖ ≤ M / (1+t^2) := by
  have hf := cosineProfile_smooth D a
  have hend := cosineProfile_endpoint hD a
  have hc := reflectProfile_continuous hf.continuous hend
  have hi : Integrable (reflectProfile D (cosineProfile D a)) := hc.integrable_of_hasCompactSupport (reflectProfile_compact _ _)
  have hI : Integrable (cosineEnvelope D a) := hi.ofReal
  have hFcont : Continuous (𝓕 (cosineEnvelope D a)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hI
  obtain ⟨M,hM,h⟩ := fourier_reflectProfile_decay hD.le hf hend
  have hb (t : ℝ) : ‖𝓕 (cosineEnvelope D a) t‖ ≤ M / (1+t^2) := h t
  refine ⟨Complex.continuous_ofReal.comp hc,hI,?_,?_,M,hM,hb⟩
  · exact (integrable_inv_one_add_sq.const_mul M).mono' hFcont.aestronglyMeasurable (ae_of_all _ fun t => by
      simpa only [div_eq_mul_inv] using hb t)
  · intro t
    change (𝓕 (fun x => (reflectProfile D (cosineProfile D a) x : ℂ)) t).im = 0
    rw [fourier_reflectProfile hD.le hf.continuous hend, Complex.ofReal_im]

noncomputable def windowPhase (γ x : ℝ) := Complex.exp (↑(2 * Real.pi * γ * x) * Complex.I)
noncomputable def modulatedWindow (D a γ x : ℝ) := windowPhase γ x * cosineEnvelope D a x

private theorem windowPhase_continuous (γ : ℝ) : Continuous (windowPhase γ) := by unfold windowPhase; fun_prop
private theorem windowPhase_norm (γ x : ℝ) : ‖windowPhase γ x‖ = 1 := by simp [windowPhase, Complex.norm_exp]

theorem fourier_modulatedWindow (D a γ t : ℝ) :
    𝓕 (modulatedWindow D a γ) t = 𝓕 (cosineEnvelope D a) (t-γ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [modulatedWindow, windowPhase, smul_eq_mul, ←mul_assoc, ←Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem modulatedWindow_data {D : ℝ} (hD : 0 < D) (a γ : ℝ) :
    Continuous (modulatedWindow D a γ) ∧ Integrable (modulatedWindow D a γ) ∧ Integrable (𝓕 (modulatedWindow D a γ)) ∧
    (∀ t, (𝓕 (modulatedWindow D a γ) t).im = 0) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |(𝓕 (modulatedWindow D a γ) t).re| ≤ M / (1+t^2) := by
  obtain ⟨hc,hi,hfi,hreal,M,hM,hb⟩ := cosineEnvelope_data hD a
  have hshift : 𝓕 (modulatedWindow D a γ) = (fun t => 𝓕 (cosineEnvelope D a) (t-γ)) := funext (fourier_modulatedWindow D a γ)
  refine ⟨(windowPhase_continuous γ).mul hc,hi.bdd_mul (windowPhase_continuous γ).aestronglyMeasurable
    (ae_of_all _ (fun t => (windowPhase_norm γ t).le)),hshift ▸ hfi.comp_sub_right γ,?_,2*(1+γ^2)*M,by positivity,?_⟩
  · intro t
    rw [fourier_modulatedWindow]
    exact hreal _
  · intro t
    rw [fourier_modulatedWindow]
    refine (Complex.abs_re_le_norm _).trans ((hb _).trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ht : (1+t^2) ≤ 2*(1+γ^2)*(1+(t-γ)^2) := by
      nlinarith [sq_nonneg (t-2*γ), mul_nonneg (sq_nonneg γ) (sq_nonneg (t-γ))]
    nlinarith [mul_le_mul_of_nonneg_left ht hM]

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

open MeasureTheory Real Complex
open scoped FourierTransform

noncomputable def cosineWindow (V v : ℝ) := reflectProfile V (cosineProfile V 0) v

private theorem cosineWindow_scaled (V x : ℝ) :
    reflectProfile (V/(2*Real.pi)) (cosineProfile (V/(2*Real.pi)) 0) x =
      cosineWindow V (2*Real.pi*x) := by
  have hc : 0 < 2*Real.pi := by positivity
  have he : |x| ≤ V / (2*Real.pi) ↔ |2*Real.pi*x| ≤ V := by
    rw [le_div_iff₀ hc, abs_mul, abs_of_pos hc, mul_comm]
  simp only [abs_mul, abs_of_pos hc] at he
  simp only [cosineWindow, reflectProfile, cosineProfile, zero_mul, Real.exp_zero, one_mul,
    abs_mul, abs_of_pos hc]
  have hr : |x|/(V/(2*Real.pi)) = 2*Real.pi*|x| / V := by
    rw [div_div_eq_mul_div]
    ring
  simp only [hr, he]

private theorem cosineEnvelope_unweight (D x : ℝ) :
    cosineEnvelope D (2*Real.pi) x * poissonExp x = cosineEnvelope D 0 x := by
  have h : Complex.exp (↑(2*Real.pi*|x|) : ℂ) * poissonExp x = 1 := by
    unfold poissonExp
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  by_cases hx : |x| ≤ D
  · simp only [cosineEnvelope, reflectProfile, hx, ite_true, cosineProfile, zero_mul, Real.exp_zero, one_mul]
    let U := ((1 - |x| / D) * Real.cos (Real.pi * (|x| / D))
      + Real.sin (Real.pi * (|x| / D)) / Real.pi)
    change ((Real.exp (2*Real.pi*|x|)*U : ℝ):ℂ) * poissonExp x = (U:ℂ)
    rw [Complex.ofReal_mul,Complex.ofReal_exp]
    calc
      _ = (U:ℂ) * (Complex.exp (↑(2*Real.pi*|x|) : ℂ) * poissonExp x) := by ring
      _ = _ := by rw [h,mul_one]
  · simp [cosineEnvelope, reflectProfile, hx]

private theorem modulatedWindow_unweight (D γ x : ℝ) :
    modulatedWindow D (2*Real.pi) γ x * poissonExp x = modulatedWindow D 0 γ x := by
  simp only [modulatedWindow, mul_assoc, cosineEnvelope_unweight]

private theorem window_prime_value {V : ℝ} (γ : ℝ) (n : ℕ) :
    primeZetaWeight (3/2) n * (modulatedWindow (V/(2*Real.pi)) (2*Real.pi) γ
      (Real.log n/(2*Real.pi))).re =
      ArithmeticFunction.vonMangoldt n / Real.sqrt n * cosineWindow V (Real.log n) * Real.cos (γ * Real.log n) := by
  by_cases hn : n = 0
  · simp [hn,primeZetaWeight]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hl := Real.log_natCast_nonneg n
  let y := Real.log n / (2*Real.pi)
  have hcy : 2*Real.pi*y = Real.log n := by dsimp [y]; field_simp
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hE : cosineEnvelope (V/(2*Real.pi)) (2*Real.pi) y = ((n:ℝ) * cosineWindow V (Real.log n) : ℝ) := by
    rw [←hcy, ←cosineWindow_scaled]
    by_cases h : |y| ≤ V/(2*Real.pi)
    · rw [abs_of_nonneg hy] at h
      simp only [cosineEnvelope, reflectProfile, cosineProfile, zero_mul, Real.exp_zero, one_mul,
        abs_of_nonneg hy, hcy, Real.exp_log hn0]
      simp [h]
    · simp [cosineEnvelope, reflectProfile, h]
  have hphase : (windowPhase γ y).re = Real.cos (γ * Real.log n) := by
    have h' : 2*Real.pi*γ*y = γ*(2*Real.pi*y) := by ring
    simp only [windowPhase, Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      Real.exp_zero, one_mul, h', hcy]
  have hp : (n:ℝ) ^ (3/2:ℝ) = (n:ℝ) * Real.sqrt n := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add hn0, Real.rpow_one, Real.sqrt_eq_rpow]
  change primeZetaWeight (3/2) n * (windowPhase γ y * cosineEnvelope _ _ y).re = _
  rw [hE, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero, hphase, primeZetaWeight, hp]
  field_simp

noncomputable def cosineWindowTransform (V t : ℝ) : ℝ :=
  (2*Real.pi) * (𝓕 (cosineEnvelope (V/(2*Real.pi)) 0) t).re

theorem cosineWindowTransform_integral {V : ℝ} (hV : 0 < V) (t : ℝ) :
    cosineWindowTransform V t = ∫ v : ℝ, cosineWindow V v * Real.cos (t*v) := by
  let c := 2*Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hD := div_pos hV hc
  have hi : Integrable (reflectProfile (V/c) (cosineProfile (V/c) 0)) :=
    (reflectProfile_continuous (cosineProfile_smooth _ _).continuous (cosineProfile_endpoint hD _)).integrable_of_hasCompactSupport (reflectProfile_compact _ _)
  unfold cosineWindowTransform
  change c * (𝓕 (fun x => (reflectProfile (V/c) (cosineProfile (V/c) 0) x : ℂ)) t).re = _
  rw [fourier_of_even_real hi (fun x => by simp [reflectProfile]), Complex.ofReal_re]
  let H (v : ℝ) := cosineWindow V v * Real.cos (t*v)
  have he (x : ℝ) : reflectProfile (V/c) (cosineProfile (V/c) 0) x * Real.cos (2*Real.pi*t*x) = H (c*x) := by
    rw [cosineWindow_scaled]
    dsimp only [H,c]
    ring_nf
  simp_rw [he]
  rw [Measure.integral_comp_mul_left H c, abs_of_pos (inv_pos.mpr hc), smul_eq_mul, ←mul_assoc,
    mul_inv_cancel₀ hc.ne', one_mul]

theorem weil_cosineWindow (hRH : RiemannHypothesis) {V : ℝ} (hV : 0 < V) (γ : ℝ) :
    let D := V/(2*Real.pi)
    let f := modulatedWindow D (2*Real.pi) γ
    let g := modulatedWindow D 0 γ
    (Real.pi * ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℝ) *
        (𝓕 (cosineEnvelope D 0) ((ρ : ℂ).im-γ)).re) +
      (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * cosineWindow V (Real.log n) *
          Real.cos (γ*Real.log n)) =
        (∫ t : ℝ, (𝓕 (cosineEnvelope D 0) (t-γ)).re * weilCriticalArch t) +
        Real.pi * (∫ u : ℝ, f u * poissonExpScaled (1/2) u).re +
        Real.pi * (∫ u : ℝ, g u * poissonExpScaled (1/2) u).re := by
  let D := V/(2*Real.pi)
  let f := modulatedWindow D (2*Real.pi) γ
  let g := modulatedWindow D 0 γ
  have hd : 0 < D := by dsimp [D]; positivity
  obtain ⟨hc,hi,hFi,hr,M,hM,hb⟩ := modulatedWindow_data hd (2*Real.pi) γ
  have hu (x : ℝ) : f x * poissonExp x = g x := modulatedWindow_unweight D γ x
  have hg := (modulatedWindow_data hd 0 γ).2.2.1
  have hG : Integrable (𝓕 (fun x => f x * poissonExp x)) := by simpa only [hu] using hg
  have h := critical_line_weil_formula hRH hc hi hFi hr hM hb hG
  dsimp only at h ⊢
  change _ = _ at h
  simp only [modulatedWindow_unweight, fourier_modulatedWindow, D, window_prime_value] at h
  exact h

private theorem window_env_physical (V a x : ℝ) :
    cosineEnvelope (V/(2*Real.pi)) a x =
      ((Real.exp (a*|x|) * cosineWindow V (2*Real.pi*x) : ℝ) : ℂ) := by
  rw [← cosineWindow_scaled]
  by_cases h : |x| ≤ V/(2*Real.pi)
  · simp [cosineEnvelope,reflectProfile,h,cosineProfile]
  · simp [cosineEnvelope,reflectProfile,h]

private theorem window_phase_re (γ x : ℝ) : (windowPhase γ x).re = Real.cos (2*Real.pi*γ*x) := by
  simp only [windowPhase, Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one,
    Real.exp_zero, one_mul]

private theorem poissonExpScaled_real (b x : ℝ) :
    poissonExpScaled b x = ((Real.exp (-2*Real.pi*b*|x|) : ℝ) : ℂ) := by
  unfold poissonExpScaled
  rw [Complex.ofReal_exp]
  push_cast
  rfl

theorem cosineWindow_pole_integral {V : ℝ} (hV : 0 < V) (γ a : ℝ) :
    (2*Real.pi) * (∫ u : ℝ, modulatedWindow (V/(2*Real.pi)) a γ u * poissonExpScaled (1/2) u).re =
      ∫ v : ℝ, cosineWindow V v * Real.cos (γ*v) * Real.exp ((a/(2*Real.pi)-1/2)*|v|) := by
  let c := 2*Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hi := (modulatedWindow_data (div_pos hV hc) a γ).2.1
  have hs : Integrable (fun u : ℝ => modulatedWindow (V/c) a γ u * poissonExpScaled (1/2) u) := by
    apply hi.mul_bdd (c := 1) (by unfold poissonExpScaled; fun_prop)
    apply ae_of_all
    intro t
    rw [poissonExpScaled_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have h := Real.pi_pos
    nlinarith [mul_nonneg h.le (abs_nonneg t)]
  have hre := integral_re hs
  simp only [RCLike.re_to_complex] at hre
  rw [←hre]
  let P (v : ℝ) := cosineWindow V v * Real.cos (γ*v) * Real.exp ((a/c -1/2) * |v|)
  have he (u : ℝ) : (modulatedWindow (V/c) a γ u * poissonExpScaled (1/2) u).re = P (c*u) := by
    rw [modulatedWindow, window_env_physical, poissonExpScaled_real, Complex.mul_re,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, window_phase_re]
    dsimp only [P]
    rw [abs_mul, abs_of_pos hc]
    have harg : (a/c-1/2)*(c*|u|) = a*|u| + (-2*Real.pi*(1/2)*|u|) := by
      dsimp only [c]
      field_simp [Real.pi_ne_zero]
      ring
    rw [harg, Real.exp_add]
    dsimp only [c]
    ring_nf
  change c * (∫ u : ℝ, (modulatedWindow (V/c) a γ u * poissonExpScaled (1/2) u).re) = _
  simp_rw [he]
  rw [Measure.integral_comp_mul_left P c, abs_of_pos (inv_pos.mpr hc), smul_eq_mul,
    ←mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

theorem cosineWindowTransform_neg {V : ℝ} (hV : 0 < V) (t : ℝ) :
    cosineWindowTransform V (-t) = cosineWindowTransform V t := by
  simp only [cosineWindowTransform_integral hV, neg_mul, Real.cos_neg]

theorem weil_cosineWindow_row (hRH : RiemannHypothesis) {V : ℝ} (hV : 0 < V) (γ : ℝ) :
    (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℝ) *
      cosineWindowTransform V (γ - (ρ : ℂ).im)) =
      (2*Real.pi)⁻¹ * (∫ t : ℝ, cosineWindowTransform V (γ-t) * (2*weilCriticalArch t)) +
      (∫ v : ℝ, cosineWindow V v * Real.cos (γ*v) * Real.exp ((1/2:ℝ)*|v|)) +
      (∫ v : ℝ, cosineWindow V v * Real.cos (γ*v) * Real.exp (-(1/2:ℝ)*|v|)) -
      2 * (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * cosineWindow V (Real.log n) *
        Real.cos (γ * Real.log n)) := by
  let D := V / (2*Real.pi)
  let T := fun t : ℝ => (𝓕 (cosineEnvelope D 0) (t-γ)).re
  let m := fun ρ : {s : ℂ // riemannXi s = 0} => (analyticOrderNatAt riemannXi ρ : ℝ)
  have he (t : ℝ) : cosineWindowTransform V (γ-t) = (2*Real.pi)*T t := by
    rw [←cosineWindowTransform_neg hV (γ-t), neg_sub]
    rfl
  have hz : (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, m ρ * cosineWindowTransform V (γ - (ρ : ℂ).im)) =
      (2*Real.pi) * ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, m ρ * T (ρ : ℂ).im := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro ρ
    rw [he]
    ring
  have ha : (2*Real.pi)⁻¹ * (∫ t : ℝ, cosineWindowTransform V (γ-t) * (2*weilCriticalArch t)) =
      2 * ∫ t, T t * weilCriticalArch t := by
    have hp (t : ℝ) : cosineWindowTransform V (γ-t) * (2*weilCriticalArch t) =
        (2*Real.pi*2)*(T t * weilCriticalArch t) := by rw [he]; ring
    simp_rw [hp]
    rw [integral_const_mul]
    field_simp [Real.pi_ne_zero]
  let Z := ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, m ρ * T (ρ : ℂ).im
  let P := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * cosineWindow V (Real.log n) *
        Real.cos (γ * Real.log n)
  let A := ∫ t, T t * weilCriticalArch t
  let U (a : ℝ) := (∫ u : ℝ, modulatedWindow D a γ u * poissonExpScaled (1/2) u).re
  have h : Real.pi * Z + P = A + Real.pi*U (2*Real.pi) + Real.pi*U 0 := weil_cosineWindow hRH hV γ
  have hu := cosineWindow_pole_integral hV γ (2*Real.pi)
  have hv := cosineWindow_pole_integral hV γ 0
  have hc : 2*Real.pi ≠ 0 := by positivity
  rw [div_self hc, show (1 : ℝ)-1/2 = 1/2 by norm_num] at hu
  rw [zero_div, zero_sub] at hv
  change (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, m ρ * cosineWindowTransform V (γ - (ρ : ℂ).im)) = _
  rw [hz,ha,←hu,←hv]
  change (2*Real.pi) * Z = 2 * A + (2*Real.pi) * U (2*Real.pi) + (2*Real.pi) * U 0 - 2*P
  linarith

end Conjectures.Goldbach.FourFifths

/-
Adapted from Anton Vynohradov, GoldbachRH/Kernel.lean and GoldbachRH/KernelFourier.lean.
Upstream revision 471d1c374c326bb26730940269cca3677e5c0817.
https://github.com/anser-software/goldbach-numbers-in-short-intervals

Copyright (c) 2026 Anton Vynohradov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open Real Set MeasureTheory FourierTransform
namespace Conjectures.Goldbach.FourFifths.Vynohradov

noncomputable def kerProfile (t : ℝ) : ℝ := (1-t)*cos (π*t)+sin (π*t)/π
noncomputable def W (V v : ℝ) : ℝ := if |v| ≤ V then kerProfile (|v|/V) else 0
noncomputable def What (V ξ : ℝ) : ℝ := ∫ v, W V v * cos (ξ*v)

lemma hasDerivAt_kerProfile (t : ℝ) :
    HasDerivAt kerProfile (-(π * (1 - t) * sin (π * t))) t := by
  have hm : HasDerivAt (fun t : ℝ => π * t) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  have hc : HasDerivAt (fun t : ℝ => cos (π * t)) (-sin (π * t) * π) t :=
    (Real.hasDerivAt_cos (π * t)).comp t hm
  have hs : HasDerivAt (fun t : ℝ => sin (π * t)) (cos (π * t) * π) t :=
    (Real.hasDerivAt_sin (π * t)).comp t hm
  have hl : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h := (hl.mul hc).add (hs.div_const π)
  have hfun : kerProfile = (fun t => (1 - t) * cos (π * t) + sin (π * t) / π) := rfl
  rw [hfun]
  convert h using 1
  field_simp
  ring

lemma continuous_kerProfile : Continuous kerProfile := by
  unfold kerProfile; fun_prop

lemma sin_pi_mul_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ sin (π * t) :=
  sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])

lemma kerProfile_antitoneOn : AntitoneOn kerProfile (Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) continuous_kerProfile.continuousOn
  · intro t _; exact (hasDerivAt_kerProfile t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_kerProfile t).deriv]
    have := sin_pi_mul_nonneg ht.1.le ht.2.le
    have : 0 ≤ π * (1 - t) := by nlinarith [pi_pos, ht.2]
    nlinarith

lemma kerProfile_one : kerProfile 1 = 0 := by simp [kerProfile]

lemma kerProfile_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ kerProfile t := by
  have := kerProfile_antitoneOn ⟨h0, h1⟩ ⟨zero_le_one, le_rfl⟩ h1
  rwa [kerProfile_one] at this

/-- (K1) for the profile: `φ(t) ≥ 1 - π² t² / 2` on `[0, 1]`. -/
lemma kerProfile_K1 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 - π ^ 2 * t ^ 2 / 2 ≤ kerProfile t := by
  set g : ℝ → ℝ := fun t => kerProfile t - 1 + π ^ 2 * t ^ 2 / 2 with hg
  have hgd : ∀ t, HasDerivAt g (-(π * (1 - t) * sin (π * t)) + π ^ 2 * t) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => π ^ 2 * t ^ 2 / 2) (π ^ 2 * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (π ^ 2)).div_const 2
      convert this using 1; push_cast; ring
    exact ((hasDerivAt_kerProfile t).sub_const 1).add h2
  have hmono : MonotoneOn g (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (continuous_kerProfile.sub continuous_const).add (by fun_prop) |>.continuousOn
    · intro t _; exact (hgd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hgd t).deriv]
      have hs0 := sin_pi_mul_nonneg ht.1.le ht.2.le
      have hs1 : sin (π * t) ≤ π * t := sin_le (by nlinarith [pi_pos, ht.1])
      have hp := pi_pos
      have : π * (1 - t) * sin (π * t) ≤ π * sin (π * t) := by
        have : 0 ≤ π * t * sin (π * t) := by nlinarith [ht.1]
        nlinarith
      nlinarith
  have h := hmono ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  have hg0 : g 0 = 0 := by simp [hg, kerProfile]
  have hgt : g t = kerProfile t - 1 + π ^ 2 * t ^ 2 / 2 := rfl
  linarith

lemma W_of_mem {V v : ℝ} (_hV : 0 < V) (h0 : 0 ≤ v) (h1 : v ≤ V) : W V v = kerProfile (v / V) := by
  simp [W, abs_of_nonneg h0, h1]

lemma W_nonneg {V : ℝ} (hV : 0 < V) (v : ℝ) : 0 ≤ W V v := by
  unfold W
  split_ifs with h
  · exact kerProfile_nonneg (div_nonneg (abs_nonneg v) hV.le) ((div_le_one hV).2 h)
  · exact le_rfl

lemma W_antitone {V v₁ v₂ : ℝ} (hV : 0 < V) (h0 : 0 ≤ v₁) (h12 : v₁ ≤ v₂) (h2 : v₂ ≤ V) :
    W V v₂ ≤ W V v₁ := by
  rw [W_of_mem hV h0 (h12.trans h2), W_of_mem hV (h0.trans h12) h2]
  apply kerProfile_antitoneOn ⟨div_nonneg h0 hV.le, (div_le_one hV).2 (h12.trans h2)⟩
    ⟨div_nonneg (h0.trans h12) hV.le, (div_le_one hV).2 h2⟩
  exact div_le_div_of_nonneg_right h12 hV.le

/-- (K1): `W_V(v) ≥ 1 - π² v² / (2V²)` for `0 ≤ v ≤ V`. -/
lemma W_K1 {V v : ℝ} (hV : 0 < V) (h0 : 0 ≤ v) (h1 : v ≤ V) :
    1 - π ^ 2 / (2 * V ^ 2) * v ^ 2 ≤ W V v := by
  rw [W_of_mem hV h0 h1]
  have := kerProfile_K1 (div_nonneg h0 hV.le) ((div_le_one hV).2 h1)
  convert this using 1
  field_simp
/-! ### Derivative helpers -/

lemma hasDerivAt_sin_mul (k t : ℝ) : HasDerivAt (fun t => sin (k * t)) (k * cos (k * t)) t := by
  have h := ((hasDerivAt_id t).const_mul k).sin
  simp only [id, mul_one] at h
  convert h using 1; ring

lemma hasDerivAt_cos_mul (k t : ℝ) : HasDerivAt (fun t => cos (k * t)) (-(k * sin (k * t))) t := by
  have h := ((hasDerivAt_id t).const_mul k).cos
  simp only [id, mul_one] at h
  convert h using 1; ring

lemma hd_term (c e : ℝ) {f1 f2 : ℝ → ℝ} {d1 d2 t : ℝ} (h1 : HasDerivAt f1 d1 t)
    (h2 : HasDerivAt f2 d2 t) :
    HasDerivAt (fun t => (c + e * t) * (f1 t * f2 t))
      (e * (f1 t * f2 t) + (c + e * t) * (d1 * f2 t + f1 t * d2)) t := by
  have hl : HasDerivAt (fun t => c + e * t) e t := by
    simpa using ((hasDerivAt_id t).const_mul e).const_add c
  exact hl.mul (h1.mul h2)

lemma hd_quad (t : ℝ) : HasDerivAt (fun t => π ^ 2 * (2 * t - t ^ 2)) (π ^ 2 * (2 - 2 * t)) t := by
  have h := (((hasDerivAt_id t).const_mul 2).sub (hasDerivAt_pow 2 t)).const_mul (π ^ 2)
  simp only [id, mul_one] at h
  convert h using 1; push_cast; ring

lemma continuous_cos_mul (a : ℝ) : Continuous fun t : ℝ => cos (a * t) :=
  continuous_cos.comp (continuous_const.mul continuous_id)

/-! ### (K2) -/

/-- **(K2)**, Lemma 4 (v): `2 ∫₀^V v W(v) dv = 2V²/π²`. -/
theorem K2 {V : ℝ} (hV : 0 < V) : 2 * ∫ v in (0 : ℝ)..V, v * W V v = 2 * V ^ 2 / π ^ 2 := by
  -- antiderivative `V² F(v/V)` with `F(t) = (t - t²) sin πt/π + (1 - 3t) cos πt/π² + 3 sin πt/π³`
  set F : ℝ → ℝ := fun v => V ^ 2 * ((v / V - (v / V) ^ 2) * sin (π * (v / V)) / π
    + (1 - 3 * (v / V)) * cos (π * (v / V)) / π ^ 2 + 3 * sin (π * (v / V)) / π ^ 3) with hF
  have hd : ∀ v, HasDerivAt F (v * kerProfile (v / V)) v := by
    intro v
    have hu : HasDerivAt (fun v : ℝ => v / V) (1 / V) v := by
      simpa using (hasDerivAt_id v).div_const V
    have hs := (hasDerivAt_sin_mul π (v / V)).comp v hu
    have hc := (hasDerivAt_cos_mul π (v / V)).comp v hu
    have h := ((((hu.sub (hu.pow 2)).mul hs).div_const π).add
      (((hu.const_mul 3).const_sub 1).mul hc |>.div_const (π ^ 2))).add
      ((hs.const_mul 3).div_const (π ^ 3)) |>.const_mul (V ^ 2)
    convert h using 1
    · ext y; simp [hF, Function.comp_def]
    · simp only [Function.comp_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat]
      unfold kerProfile
      have := pi_pos.ne'
      have := hV.ne'
      have hVV : V ^ 2 * V⁻¹ = V := by field_simp
      generalize sin (π * (v / V)) = S
      generalize cos (π * (v / V)) = C
      field_simp
      linear_combination (2 * v * π * S) * hVV
  have hcont : Continuous fun v => v * kerProfile (v / V) :=
    continuous_id.mul (continuous_kerProfile.comp (continuous_id.div_const V))
  have hcongr : ∫ v in (0 : ℝ)..V, v * W V v = ∫ v in (0 : ℝ)..V, v * kerProfile (v / V) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hV.le] at hv
    simp only
    rw [W_of_mem hV hv.1 hv.2]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (hcont.intervalIntegrable _ _)]
  simp only [hF, div_self hV.ne', zero_div, mul_one, mul_zero, sin_pi, cos_pi, sin_zero, cos_zero]
  have := pi_pos.ne'
  field_simp
  ring

/-! ### The cosine integrals `I` and `J` -/

/-- `I(a) = ∫₀¹ φ(t) cos(at) dt`. -/
noncomputable def Iint (a : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, kerProfile t * cos (a * t)

/-- The profile of `g = -W''`: `π²(1-t) cos πt - π sin πt`. -/
noncomputable def gProfile (t : ℝ) : ℝ := π ^ 2 * (1 - t) * cos (π * t) - π * sin (π * t)

lemma continuous_gProfile : Continuous gProfile := by unfold gProfile; fun_prop

/-- `J(a) = ∫₀¹ (π²(1-t) cos πt - π sin πt) cos(at) dt`. -/
noncomputable def Jint (a : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, gProfile t * cos (a * t)

lemma Iint_closed (a : ℝ) : (π ^ 2 - a ^ 2) ^ 2 * Iint a = 2 * π ^ 2 * (1 + cos a) := by
  set D := π ^ 2 - a ^ 2
  set H : ℝ → ℝ := fun t =>
    (π * D + (-(π * D)) * t) * (sin (π * t) * cos (a * t))
    + (-(a * D) + a * D * t) * (cos (π * t) * sin (a * t))
    + (-(a * (3 * π ^ 2 - a ^ 2)) / π + 0 * t) * (sin (π * t) * sin (a * t))
    + (-(2 * π ^ 2) + 0 * t) * (cos (π * t) * cos (a * t)) with hH
  have hd : ∀ t, HasDerivAt H (D ^ 2 * (kerProfile t * cos (a * t))) t := by
    intro t
    have h := (((hd_term (π * D) (-(π * D)) (hasDerivAt_sin_mul π t) (hasDerivAt_cos_mul a t)).add
      (hd_term (-(a * D)) (a * D) (hasDerivAt_cos_mul π t) (hasDerivAt_sin_mul a t))).add
      (hd_term (-(a * (3 * π ^ 2 - a ^ 2)) / π) 0 (hasDerivAt_sin_mul π t)
        (hasDerivAt_sin_mul a t))).add
      (hd_term (-(2 * π ^ 2)) 0 (hasDerivAt_cos_mul π t) (hasDerivAt_cos_mul a t))
    convert h using 1
    unfold kerProfile
    have := pi_pos.ne'
    simp only [D]
    field_simp
    ring
  have hcont : Continuous fun t => D ^ 2 * (kerProfile t * cos (a * t)) :=
    continuous_const.mul (continuous_kerProfile.mul (continuous_cos_mul a))
  unfold Iint
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hcont.intervalIntegrable _ _)]
  simp only [hH, mul_one, mul_zero, sin_pi, cos_pi, sin_zero, cos_zero]
  ring

lemma Jint_closed (a : ℝ) : (π ^ 2 - a ^ 2) ^ 2 * Jint a = 2 * a ^ 2 * π ^ 2 * (1 + cos a) := by
  set D := π ^ 2 - a ^ 2
  set H : ℝ → ℝ := fun t =>
    (π ^ 3 * D + (-(π ^ 3 * D)) * t) * (sin (π * t) * cos (a * t))
    + (-(a * π ^ 2 * D) + a * π ^ 2 * D * t) * (cos (π * t) * sin (a * t))
    + (-(a * π * (a ^ 2 + π ^ 2)) + 0 * t) * (sin (π * t) * sin (a * t))
    + (-(2 * a ^ 2 * π ^ 2) + 0 * t) * (cos (π * t) * cos (a * t)) with hH
  have hd : ∀ t, HasDerivAt H (D ^ 2 * (gProfile t * cos (a * t))) t := by
    intro t
    have h := (((hd_term (π ^ 3 * D) (-(π ^ 3 * D)) (hasDerivAt_sin_mul π t)
      (hasDerivAt_cos_mul a t)).add
      (hd_term (-(a * π ^ 2 * D)) (a * π ^ 2 * D) (hasDerivAt_cos_mul π t)
        (hasDerivAt_sin_mul a t))).add
      (hd_term (-(a * π * (a ^ 2 + π ^ 2))) 0 (hasDerivAt_sin_mul π t)
        (hasDerivAt_sin_mul a t))).add
      (hd_term (-(2 * a ^ 2 * π ^ 2)) 0 (hasDerivAt_cos_mul π t) (hasDerivAt_cos_mul a t))
    convert h using 1
    unfold gProfile
    simp only [D]
    ring
  have hcont : Continuous fun t => D ^ 2 * (gProfile t * cos (a * t)) :=
    continuous_const.mul (continuous_gProfile.mul (continuous_cos_mul a))
  unfold Jint
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hcont.intervalIntegrable _ _)]
  simp only [hH, mul_one, mul_zero, sin_pi, cos_pi, sin_zero, cos_zero]
  ring

lemma Iint_pi : Iint π = 1 / 4 := by
  set H : ℝ → ℝ := fun t => (π ^ 2 * (2 * t - t ^ 2)
    + (2 * π + (-(2 * π)) * t) * (sin (π * t) * cos (π * t))
    + (3 + 0 * t) * (sin (π * t) * sin (π * t))) / (4 * π ^ 2) with hH
  have hd : ∀ t, HasDerivAt H (kerProfile t * cos (π * t)) t := by
    intro t
    have h := (((hd_quad t).add (hd_term (2 * π) (-(2 * π)) (hasDerivAt_sin_mul π t)
      (hasDerivAt_cos_mul π t))).add (hd_term 3 0 (hasDerivAt_sin_mul π t)
      (hasDerivAt_sin_mul π t))).div_const (4 * π ^ 2)
    convert h using 1
    rw [← sub_eq_zero]
    have hsc := sin_sq_add_cos_sq (π * t)
    have e : kerProfile t * cos (π * t) - (π ^ 2 * (2 - 2 * t) + (-(2 * π) * (sin (π * t) *
        cos (π * t)) + (2 * π + -(2 * π) * t) * (π * cos (π * t) * cos (π * t) + sin (π * t) *
        -(π * sin (π * t)))) + (0 * (sin (π * t) * sin (π * t)) + (3 + 0 * t) * (π * cos (π * t) *
        sin (π * t) + sin (π * t) * (π * cos (π * t))))) / (4 * π ^ 2)
        = (1 - t) / 2 * (sin (π * t) ^ 2 + cos (π * t) ^ 2 - 1) := by
      unfold kerProfile
      have := pi_pos.ne'
      field_simp
      ring
    rw [e, hsc]; ring
  have hcont : Continuous fun t => kerProfile t * cos (π * t) :=
    continuous_kerProfile.mul (continuous_cos_mul π)
  unfold Iint
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hcont.intervalIntegrable _ _)]
  simp only [hH, mul_one, mul_zero, sin_pi, cos_pi, sin_zero, cos_zero]
  have := pi_pos.ne'
  field_simp
  ring

lemma Jint_pi : Jint π = π ^ 2 / 4 := by
  set H : ℝ → ℝ := fun t => (π ^ 2 * (2 * t - t ^ 2)
    + (2 * π + (-(2 * π)) * t) * (sin (π * t) * cos (π * t))
    + (-1 + 0 * t) * (sin (π * t) * sin (π * t))) / 4 with hH
  have hd : ∀ t, HasDerivAt H (gProfile t * cos (π * t)) t := by
    intro t
    have h := (((hd_quad t).add (hd_term (2 * π) (-(2 * π)) (hasDerivAt_sin_mul π t)
      (hasDerivAt_cos_mul π t))).add (hd_term (-1) 0 (hasDerivAt_sin_mul π t)
      (hasDerivAt_sin_mul π t))).div_const 4
    convert h using 1
    rw [← sub_eq_zero]
    have hsc := sin_sq_add_cos_sq (π * t)
    have e : gProfile t * cos (π * t) - (π ^ 2 * (2 - 2 * t) + (-(2 * π) * (sin (π * t) *
        cos (π * t)) + (2 * π + -(2 * π) * t) * (π * cos (π * t) * cos (π * t) + sin (π * t) *
        -(π * sin (π * t)))) + (0 * (sin (π * t) * sin (π * t)) + (-1 + 0 * t) * (π * cos (π * t) *
        sin (π * t) + sin (π * t) * (π * cos (π * t))))) / 4
        = π ^ 2 * (1 - t) / 2 * (sin (π * t) ^ 2 + cos (π * t) ^ 2 - 1) := by
      unfold gProfile
      ring
    rw [e, hsc]; ring
  have hcont : Continuous fun t => gProfile t * cos (π * t) :=
    continuous_gProfile.mul (continuous_cos_mul π)
  unfold Jint
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hcont.intervalIntegrable _ _)]
  simp only [hH, mul_one, mul_zero, sin_pi, cos_pi, sin_zero, cos_zero]
  ring

/-! ### Radial functions and their cosine transforms -/

/-- `rad V p v = p(|v|/V)` for `|v| ≤ V`, and `0` otherwise. `W V = rad V kerProfile`. -/
noncomputable def rad (V : ℝ) (prof : ℝ → ℝ) (v : ℝ) : ℝ := if |v| ≤ V then prof (|v| / V) else 0

lemma W_eq_rad (V : ℝ) : W V = rad V kerProfile := rfl

section Radial
variable {V : ℝ} {prof : ℝ → ℝ}

lemma continuous_rad (hV : 0 < V) (hp : Continuous prof) (h1 : prof 1 = 0) :
    Continuous (rad V prof) := by
  unfold rad
  refine Continuous.if_le (hp.comp (continuous_abs.div_const V)) continuous_const continuous_abs
    continuous_const ?_
  intro v hv
  simp only [hv, div_self hV.ne', h1]

lemma rad_neg (v : ℝ) : rad V prof (-v) = rad V prof v := by simp [rad, abs_neg]

lemma rad_eq_zero {v : ℝ} (hv : v ∉ Icc (-V) V) : rad V prof v = 0 := by
  have h : ¬ |v| ≤ V := fun h =>
    hv ⟨by linarith [neg_abs_le v], by linarith [le_abs_self v]⟩
  simp only [rad, h, ite_false]

lemma hasCompactSupport_rad : HasCompactSupport (rad V prof) :=
  HasCompactSupport.intro isCompact_Icc fun _ hv => rad_eq_zero hv

/-- The cosine transform of a radial function: `∫ rad(v) cos(ξv) dv = 2V ∫₀¹ p(t) cos(Vξ t) dt`. -/
lemma integral_rad_cos (hV : 0 < V) (hp : Continuous prof) (h1 : prof 1 = 0) (ξ : ℝ) :
    ∫ v, rad V prof v * cos (ξ * v) = 2 * V * ∫ t in (0 : ℝ)..1, prof t * cos (V * ξ * t) := by
  set f : ℝ → ℝ := fun v => rad V prof v * cos (ξ * v) with hf
  have hfc : Continuous f := (continuous_rad hV hp h1).mul (continuous_cos_mul ξ)
  have hzero : ∀ v ∉ Icc (-V) V, f v = 0 := fun v hv => by simp [hf, rad_eq_zero hv]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hfc.intervalIntegrable _ _)
      (hfc.intervalIntegrable _ _)]
  have hneg : ∫ v in (-V)..0, f v = ∫ v in (0 : ℝ)..V, f v := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := V) f
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun v _ => ?_
    show rad V prof (-v) * cos (ξ * -v) = rad V prof v * cos (ξ * v)
    rw [rad_neg, mul_neg, cos_neg]
  have hpos : ∫ v in (0 : ℝ)..V, f v = ∫ v in (0 : ℝ)..V, prof (v / V) * cos (ξ * v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hV.le] at hv
    simp only [hf, rad, abs_of_nonneg hv.1, hv.2, ite_true]
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun v => prof (v / V) * cos (ξ * v)) hV.ne'
  simp only [mul_zero, mul_one] at hsub
  have hsimp : ∀ t : ℝ, prof (V * t / V) * cos (ξ * (V * t)) = prof t * cos (V * ξ * t) := by
    intro t; rw [mul_div_cancel_left₀ t hV.ne']; ring_nf
  simp only [hsimp] at hsub
  rw [hneg, hpos, hsub, smul_eq_mul, ← mul_assoc, mul_assoc 2 V, mul_inv_cancel₀ hV.ne', mul_one,
    two_mul]

end Radial

/-! ### Fourier inversion for cosine transforms -/

/-- For a continuous, even, compactly supported `f` whose cosine transform
`F(ξ) = ∫ f(v) cos(ξv) dv` is integrable, `∫ F = 2π f(0)`. From Mathlib's Fourier inversion. -/
lemma integral_cos_transform {f : ℝ → ℝ} (hc : Continuous f) (hcs : HasCompactSupport f)
    (hev : ∀ v, f (-v) = f v) (hF : Integrable fun ξ => ∫ v, f v * cos (ξ * v)) :
    ∫ ξ, (∫ v, f v * cos (ξ * v)) = 2 * π * f 0 := by
  set F : ℝ → ℝ := fun ξ => ∫ v, f v * cos (ξ * v) with hFdef
  set fC : ℝ → ℂ := fun v => (f v : ℂ) with hfCdef
  have hfC : Continuous fC := Complex.continuous_ofReal.comp hc
  have hfCi : Integrable fC :=
    hfC.integrable_of_hasCompactSupport (hcs.comp_left Complex.ofReal_zero)
  have key : ∀ w, 𝓕 fC w = ((F (2 * π * w) : ℝ) : ℂ) := by
    intro w
    rw [Real.fourier_real_eq]
    set u : ℝ → ℂ := fun v => 𝐞 (-(v * w)) • fC v with hu
    have huc : Continuous u := by rw [hu]; fun_prop
    have hui : Integrable u :=
      hfCi.norm.mono' huc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by simp [hu, Circle.smul_def])
    have h1 : ∫ v, u v = ∫ v, u (-v) := (integral_neg_eq_self u volume).symm
    have hsum : ∀ v, u v + u (-v) = (((2 * (f v * cos (2 * π * w * v))) : ℝ) : ℂ) := by
      intro v
      simp only [hu, hfCdef, Circle.smul_def, Real.fourierChar_apply, hev, smul_eq_mul]
      have e1 : ((2 * π * -(v * w) : ℝ) : ℂ) = -((2 * π * w * v : ℝ) : ℂ) := by push_cast; ring
      have e2 : ((2 * π * -(-v * w) : ℝ) : ℂ) = ((2 * π * w * v : ℝ) : ℂ) := by push_cast; ring
      rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      push_cast
      ring
    calc ∫ v, u v = (1 / 2 : ℂ) * ((∫ v, u v) + ∫ v, u (-v)) := by rw [← h1]; ring
      _ = (1 / 2 : ℂ) * ∫ v, (u v + u (-v)) := by rw [integral_add hui hui.comp_neg]
      _ = (1 / 2 : ℂ) * ∫ v, (((2 * (f v * cos (2 * π * w * v))) : ℝ) : ℂ) := by simp_rw [hsum]
      _ = ((F (2 * π * w) : ℝ) : ℂ) := by
        rw [integral_complex_ofReal, integral_const_mul, hFdef]
        push_cast
        ring
  have hFi : Integrable (𝓕 fC) := by
    rw [show 𝓕 fC = fun w => ((F (2 * π * w) : ℝ) : ℂ) from funext key]
    exact (hF.comp_mul_left' (by positivity : (2 * π : ℝ) ≠ 0)).ofReal
  have h0 := congrFun (hfC.fourierInv_fourier_eq hfCi hFi) 0
  rw [Real.fourierInv_eq] at h0
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at h0
  rw [show 𝓕 fC = fun w => ((F (2 * π * w) : ℝ) : ℂ) from funext key] at h0
  simp only [hfCdef] at h0
  rw [integral_complex_ofReal] at h0
  have h0' : ∫ w, F (2 * π * w) = f 0 := by exact_mod_cast h0
  rw [Measure.integral_comp_mul_left F (2 * π), smul_eq_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)] at h0'
  have := pi_pos.ne'
  field_simp at h0'
  linarith

/-! ### Lemma 4 (ii) -/

lemma Iint_neg (a : ℝ) : Iint (-a) = Iint a := by simp [Iint, neg_mul, cos_neg]
lemma Jint_neg (a : ℝ) : Jint (-a) = Jint a := by simp [Jint, neg_mul, cos_neg]

lemma Iint_nonneg (a : ℝ) : 0 ≤ Iint a := by
  by_cases h : (π ^ 2 - a ^ 2) ^ 2 = 0
  · have ha : a = π ∨ a = -π := by
      have : (π - a) * (π + a) = 0 := by nlinarith [sq_nonneg ((π - a) * (π + a))]
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases ha with rfl | rfl
    · rw [Iint_pi]; norm_num
    · rw [Iint_neg, Iint_pi]; norm_num
  · have hpos : 0 < (π ^ 2 - a ^ 2) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h)
    have := Iint_closed a
    have hc : 0 ≤ 1 + cos a := by linarith [neg_one_le_cos a]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π ^ 2) hc]

/-- `J(a) = a² I(a)`: the transform of `g = -W''` is `ξ² Ŵ`. -/
lemma Jint_eq (a : ℝ) : Jint a = a ^ 2 * Iint a := by
  by_cases h : (π ^ 2 - a ^ 2) ^ 2 = 0
  · have ha : a = π ∨ a = -π := by
      have : (π - a) * (π + a) = 0 := by nlinarith [sq_nonneg ((π - a) * (π + a))]
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases ha with rfl | rfl
    · rw [Jint_pi, Iint_pi]; ring
    · rw [Jint_neg, Iint_neg, Jint_pi, Iint_pi]; ring
  · have h1 := Iint_closed a
    have h2 := Jint_closed a
    apply mul_left_cancel₀ h
    rw [h2, show (π ^ 2 - a ^ 2) ^ 2 * (a ^ 2 * Iint a) = a ^ 2 * ((π ^ 2 - a ^ 2) ^ 2 * Iint a)
      by ring, h1]
    ring

lemma What_eq {V : ℝ} (hV : 0 < V) (ξ : ℝ) : What V ξ = 2 * V * Iint (V * ξ) := by
  unfold What Iint
  rw [W_eq_rad, integral_rad_cos hV continuous_kerProfile kerProfile_one]

/-- **Lemma 4 (ii), first part:** `Ŵ ≥ 0`. -/
theorem What_nonneg {V : ℝ} (hV : 0 < V) (ξ : ℝ) : 0 ≤ What V ξ := by
  rw [What_eq hV]; have := Iint_nonneg (V * ξ); positivity

lemma continuous_Iint : Continuous Iint :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0)
    (f := fun a t => kerProfile t * cos (a * t))
    ((continuous_kerProfile.comp continuous_snd).mul
      (continuous_cos.comp (continuous_fst.mul continuous_snd))) continuous_const

lemma continuous_Jint : Continuous Jint :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0)
    (f := fun a t => gProfile t * cos (a * t))
    ((continuous_gProfile.comp continuous_snd).mul
      (continuous_cos.comp (continuous_fst.mul continuous_snd))) continuous_const

lemma pi_sq_bounds : 9.86 ≤ π ^ 2 ∧ π ^ 2 ≤ 9.87 := by
  have h1 := pi_gt_d6; have h2 := pi_lt_d6
  constructor <;> nlinarith

/-- Decay of `I`: `|I(a)| ≤ 41/(1+a²)`. -/
lemma abs_Iint_le (a : ℝ) : |Iint a| ≤ 41 / (1 + a ^ 2) := by
  obtain ⟨hp1, hp2⟩ := pi_sq_bounds
  rw [abs_of_nonneg (Iint_nonneg a), le_div_iff₀ (by positivity)]
  by_cases ha : a ^ 2 ≤ 4 * π ^ 2
  · have hI : Iint a ≤ 1 := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
        (f := fun t => kerProfile t * cos (a * t)) (by
          intro t ht
          rw [uIoc_of_le zero_le_one] at ht
          have h0 := kerProfile_nonneg ht.1.le ht.2
          have h1 : kerProfile t ≤ 1 := by
            have := kerProfile_antitoneOn ⟨le_refl 0, zero_le_one⟩ ⟨ht.1.le, ht.2⟩ ht.1.le
            have h00 : kerProfile 0 = 1 := by simp [kerProfile]
            linarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
          nlinarith [abs_cos_le_one (a * t), abs_nonneg (cos (a * t))])
      rw [Real.norm_eq_abs] at this
      simp only [sub_zero, abs_one, mul_one] at this
      exact (le_abs_self _).trans this
    have := Iint_nonneg a
    nlinarith
  · push Not at ha
    have hD : (3 / 4 * a ^ 2) ^ 2 ≤ (π ^ 2 - a ^ 2) ^ 2 := by nlinarith
    have hc := Iint_closed a
    have hcos : 1 + cos a ≤ 2 := by linarith [cos_le_one a]
    have hI0 := Iint_nonneg a
    -- `(9/16) a⁴ I ≤ 4π²`
    have h4 : 9 / 16 * a ^ 4 * Iint a ≤ 4 * π ^ 2 := by nlinarith
    nlinarith

/-- Decay of `J`: `|J(a)| ≤ 1700/(1+a²)`. -/
lemma abs_Jint_le (a : ℝ) : |Jint a| ≤ 1700 / (1 + a ^ 2) := by
  obtain ⟨hp1, hp2⟩ := pi_sq_bounds
  have hpi := pi_lt_d2
  have hpi0 := pi_pos
  rw [Jint_eq, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_nonneg (Iint_nonneg a),
    le_div_iff₀ (by positivity)]
  have hc := Iint_closed a
  have hI0 := Iint_nonneg a
  by_cases ha : a ^ 2 ≤ 4 * π ^ 2
  · have hI := abs_Iint_le a
    rw [abs_of_nonneg hI0, le_div_iff₀ (by positivity)] at hI
    have := mul_le_mul ha hI (by positivity) (by positivity)
    nlinarith
  · push Not at ha
    have hD : (3 / 4 * a ^ 2) ^ 2 ≤ (π ^ 2 - a ^ 2) ^ 2 := by nlinarith
    have hcos : 1 + cos a ≤ 2 := by linarith [cos_le_one a]
    have h4 : 9 / 16 * a ^ 4 * Iint a ≤ 4 * π ^ 2 := by nlinarith
    have h5 : 0 ≤ a ^ 2 * Iint a * (a ^ 2 - 1) :=
      mul_nonneg (mul_nonneg (sq_nonneg a) hI0) (by nlinarith)
    nlinarith

lemma integrable_scaled {V C : ℝ} (hV : 0 < V) {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀ a, |g a| ≤ C / (1 + a ^ 2)) : Integrable fun ξ => g (V * ξ) := by
  refine Integrable.mono' ((integrable_inv_one_add_sq.comp_mul_left' hV.ne').const_mul C)
    (hg.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs]
  simpa [div_eq_mul_inv] using hb (V * ξ)

/-- **Lemma 4 (ii), second part:** `(2π)⁻¹ ∫ Ŵ = 1`. -/
theorem integral_What {V : ℝ} (hV : 0 < V) : ∫ ξ, What V ξ = 2 * π := by
  have hF : Integrable fun ξ => ∫ v, W V v * cos (ξ * v) := by
    have := (integrable_scaled hV continuous_Iint abs_Iint_le).const_mul (2 * V)
    refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    rw [← What_eq hV]; rfl
  have hWc : Continuous (W V) := continuous_rad hV continuous_kerProfile kerProfile_one
  have hWs : HasCompactSupport (W V) := hasCompactSupport_rad
  have := integral_cos_transform hWc hWs (fun v => rad_neg v) hF
  have hW0 : W V 0 = 1 := by simp [W, hV.le, kerProfile]
  unfold What
  rw [this, hW0, mul_one]

/-- `g = -W''`, explicitly: `g(v) = V⁻² (π²(1-t) cos πt - π sin πt)`, `t = |v|/V`. -/
noncomputable def gW (V v : ℝ) : ℝ := rad V gProfile v / V ^ 2

lemma gProfile_one : gProfile 1 = 0 := by simp [gProfile]

/-- **Lemma 4 (ii), third part:** `(2π)⁻¹ ∫ ξ² Ŵ(ξ) dξ = σ²` with `σ = π/V`. -/
theorem integral_sq_What {V : ℝ} (hV : 0 < V) :
    ∫ ξ, ξ ^ 2 * What V ξ = 2 * π * (π / V) ^ 2 := by
  have hg : ∀ ξ, ∫ v, gW V v * cos (ξ * v) = ξ ^ 2 * What V ξ := by
    intro ξ
    simp only [gW, div_mul_eq_mul_div]
    rw [integral_div, integral_rad_cos hV continuous_gProfile gProfile_one, What_eq hV]
    rw [show ∫ t in (0 : ℝ)..1, gProfile t * cos (V * ξ * t) = Jint (V * ξ) from rfl, Jint_eq]
    field_simp
  have hgc : Continuous (gW V) := (continuous_rad hV continuous_gProfile gProfile_one).div_const _
  have hgs : HasCompactSupport (gW V) :=
    HasCompactSupport.intro (K := Icc (-V) V) isCompact_Icc fun v (hv : v ∉ Icc (-V) V) => by
      simp [gW, rad_eq_zero hv]
  have hF : Integrable fun ξ => ∫ v, gW V v * cos (ξ * v) := by
    have := (integrable_scaled hV continuous_Jint abs_Jint_le).const_mul (2 / V)
    refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    rw [hg, What_eq hV, Jint_eq]
    field_simp
  have := integral_cos_transform hgc hgs (fun v => by simp [gW, rad_neg]) hF
  simp_rw [hg] at this
  rw [this]
  simp [gW, rad, hV.le, gProfile]
  field_simp
end Conjectures.Goldbach.FourFifths.Vynohradov

namespace Conjectures.Goldbach.FourFifths

open MeasureTheory Real Set

theorem cosineWindow_eq_vynohradov (V v : ℝ) : cosineWindow V v = Vynohradov.W V v := by
  simp [cosineWindow, reflectProfile, cosineProfile, Vynohradov.W, Vynohradov.kerProfile]

theorem cosineWindowTransform_eq_vynohradov {V : ℝ} (hV : 0 < V) :
    cosineWindowTransform V = Vynohradov.What V := by
  funext t
  simp only [cosineWindowTransform_integral hV, cosineWindow_eq_vynohradov, Vynohradov.What]

theorem cosineWindowTransform_moments {V : ℝ} (hV : 0 < V) :
    (∀ t, 0 ≤ cosineWindowTransform V t) ∧
    Integrable (cosineWindowTransform V) ∧
    Integrable (fun t => t^2 * cosineWindowTransform V t) ∧
    (∫ t, cosineWindowTransform V t) = 2*Real.pi ∧
    (∫ t, t^2 * cosineWindowTransform V t) = 2*Real.pi*(Real.pi/V)^2 := by
  rw [cosineWindowTransform_eq_vynohradov hV]
  refine ⟨Vynohradov.What_nonneg hV, ?_, ?_, Vynohradov.integral_What hV, Vynohradov.integral_sq_What hV⟩
  · change Integrable (fun t : ℝ => Vynohradov.What V t)
    simpa only [Vynohradov.What_eq hV] using (Vynohradov.integrable_scaled hV
      Vynohradov.continuous_Iint Vynohradov.abs_Iint_le).const_mul (2*V)
  · have eq (t : ℝ) : t^2 * Vynohradov.What V t = (2/V) * Vynohradov.Jint (V*t) := by
      rw [Vynohradov.What_eq hV, Vynohradov.Jint_eq]
      field_simp
    simp_rw [eq]
    exact (Vynohradov.integrable_scaled hV Vynohradov.continuous_Jint Vynohradov.abs_Jint_le).const_mul _

theorem cosineWindowTransform_first_moment {V : ℝ} (hV : 0 < V) :
    Integrable (fun t => t * cosineWindowTransform V t) ∧ (∫ t, t * cosineWindowTransform V t) = 0 := by
  obtain ⟨hpos,hi,h2,-,-⟩ := cosineWindowTransform_moments hV
  have hc : Continuous (cosineWindowTransform V) := by
    rw [cosineWindowTransform_eq_vynohradov hV]
    have eq := funext (Vynohradov.What_eq hV)
    rw [eq]
    exact continuous_const.mul (Vynohradov.continuous_Iint.comp (continuous_const.mul continuous_id))
  constructor
  · refine (hi.add h2).mono' (continuous_id.mul hc).aestronglyMeasurable (ae_of_all _ (fun t => ?_))
    change ‖t * cosineWindowTransform V t‖ ≤ cosineWindowTransform V t + t^2*cosineWindowTransform V t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hpos _),←one_add_mul]
    apply mul_le_mul_of_nonneg_right _ (hpos _)
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  · have he := integral_neg_eq_self (fun t => t*cosineWindowTransform V t) volume
    simp_rw [cosineWindowTransform_neg hV, neg_mul, integral_neg] at he
    linarith

theorem shifted_cosineWindowTransform_moments {V : ℝ} (hV : 0 < V) (γ : ℝ) :
    Integrable (fun t : ℝ => cosineWindowTransform V (γ-t)) ∧
    (∫ t : ℝ, cosineWindowTransform V (γ-t)) = 2*Real.pi ∧
    Integrable (fun t : ℝ => t^2*cosineWindowTransform V (γ-t)) ∧
    (∫ t : ℝ, t^2*cosineWindowTransform V (γ-t)) = 2*Real.pi*(γ^2+(Real.pi/V)^2) := by
  let W := cosineWindowTransform V
  obtain ⟨_,hW,h2,e0,e2⟩ := cosineWindowTransform_moments hV
  obtain ⟨h1,e1⟩ := cosineWindowTransform_first_moment hV
  have square (u : ℝ) : (γ-u)^2 * W u = γ^2*W u - (2*γ)*(u*W u) + u^2*W u := by ring
  have hle : Integrable (fun u : ℝ => γ^2*W u - (2*γ)*(u*W u)) :=
    (hW.const_mul _).sub (h1.const_mul _)
  have hi : Integrable (fun u : ℝ => (γ-u)^2*W u) := by
    simp_rw [square]
    exact hle.add h2
  have eq (t : ℝ) : t^2*W (γ-t) = (γ-(γ-t))^2*W (γ-t) := by rw [sub_sub_cancel]
  refine ⟨hW.comp_sub_left γ, (integral_sub_left_eq_self W volume γ).trans e0, ?_, ?_⟩
  · change Integrable (fun t : ℝ => t^2*W (γ-t))
    simpa only [sub_sub_cancel] using hi.comp_sub_left γ
  · change (∫ t : ℝ, t^2 * W (γ-t)) = _
    calc
      _ = ∫ u : ℝ, (γ-u)^2 * W u := by
        simpa only [sub_sub_cancel] using integral_sub_left_eq_self (fun u : ℝ => (γ-u)^2*W u) volume γ
      _ = _ := by
        simp_rw [square]
        rw [integral_add hle h2, integral_sub (hW.const_mul _) (h1.const_mul _),
          integral_const_mul, integral_const_mul, e0, e1, e2]
        ring

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

open Real MeasureTheory Set

private noncomputable def profileValue (V x : ℝ) := Vynohradov.kerProfile (x/V)
private noncomputable def profileSlope (V x : ℝ) := -(Real.pi/V) * (1-x/V) * Real.sin ((Real.pi/V)*x)
private noncomputable def profileCurvature (V x : ℝ) :=
  (Real.pi/V)/V * Real.sin ((Real.pi/V)*x) - (Real.pi/V)^2*(1-x/V)*Real.cos ((Real.pi/V)*x)

private theorem profileValue_deriv (V x : ℝ) : HasDerivAt (profileValue V) (profileSlope V x) x := by
  have h := (Vynohradov.hasDerivAt_kerProfile (x/V)).comp x ((hasDerivAt_id x).div_const V)
  convert h using 1
  · rfl
  · simp [profileSlope, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

private theorem profileSlope_deriv (V x : ℝ) : HasDerivAt (profileSlope V) (profileCurvature V x) x := by
  let s := Real.pi/V
  have hlin : HasDerivAt (fun u:ℝ => -s*(1-u/V)) (-s*(-(1/V))) x := by
    exact (((hasDerivAt_id x).div_const V).const_sub 1).const_mul (-s)
  have hsin : HasDerivAt (fun u:ℝ => Real.sin (s*u)) (Real.cos (s*x) * s) x := by
    convert (Real.hasDerivAt_sin (s*x)).comp x ((hasDerivAt_id x).const_mul s) using 1 <;>
      first | rfl | simp
  convert hlin.mul hsin using 1
  · rfl
  · dsimp [profileCurvature,s]
    ring

private theorem profile_derivative_bounds {V x : ℝ} (hV : 0 < V) (hx : x ∈ Icc 0 V) :
    |profileValue V x| ≤ 1 ∧ |profileSlope V x| ≤ Real.pi/V ∧
    |profileCurvature V x| ≤ (Real.pi/V)^2 := by
  let s := Real.pi/V
  have hs : 0 ≤ s := (div_pos Real.pi_pos hV).le
  have ht0 := div_nonneg hx.1 hV.le
  have ht1 := (div_le_one hV).mpr hx.2
  have hlo := Vynohradov.kerProfile_nonneg ht0 ht1
  have htop := Vynohradov.kerProfile_antitoneOn (show (0 : ℝ) ∈ Icc 0 1 by simp) ⟨ht0,ht1⟩ ht0
  have hs0 : 0 ≤ s*x := mul_nonneg hs hx.1
  have hs1 : s*x ≤ Real.pi := by
    dsimp only [s]
    rw [div_mul_eq_mul_div, div_le_iff₀ hV]
    gcongr
    exact hx.2
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hs0 hs1
  have hfrac : 0 ≤ 1-x/V := by linarith
  have hsf : 0 ≤ s/V := div_nonneg hs hV.le
  refine ⟨?_,?_,?_⟩
  · change |Vynohradov.kerProfile (x/V)| ≤ 1
    rw [abs_of_nonneg hlo]
    simpa [Vynohradov.kerProfile] using htop
  · change |-s*(1-x/V)*Real.sin (s*x)| ≤ s
    simp only [abs_mul, abs_neg, abs_of_nonneg hs, abs_of_nonneg hfrac, abs_of_nonneg hsin]
    calc
      _ ≤ s*(1-x/V)*1 := by gcongr; exact Real.sin_le_one _
      _ ≤ _ := by rw [mul_one]; exact mul_le_of_le_one_right hs (by linarith)
  · change |s/V * Real.sin (s*x) - s^2*(1-x/V)*Real.cos (s*x)| ≤ s^2
    apply (abs_sub _ _).trans
    simp only [abs_mul, abs_of_nonneg hsf, abs_of_nonneg hsin, abs_of_nonneg (sq_nonneg s),
      abs_of_nonneg hfrac]
    calc
      _ ≤ s/V*(s*x) + s^2*(1-x/V)*1 := by
        gcongr
        · exact Real.sin_le hs0
        · exact Real.abs_cos_le_one _
      _ = _ := by ring

private theorem cosine_frequency_bound {V : ℝ} (hV : 0 ≤ V) (k : ℝ) {F F1 F2 : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt F (F1 x) x) (hd1 : ∀ x, HasDerivAt F1 (F2 x) x)
    (hc2 : Continuous F2) (hFV : F V = 0) (h10 : F1 0 = 0) (h1V : F1 V = 0) :
    k^2 * |∫ x in (0:ℝ)..V, F x * Real.cos (k*x)| ≤ ∫ x in (0:ℝ)..V, |F2 x| := by
  let S (x : ℝ) := Real.sin (k*x)
  let C (x : ℝ) := Real.cos (k*x)
  have hS (x : ℝ) : HasDerivAt S (k*C x) x := by
    convert (Real.hasDerivAt_sin (k*x)).comp x ((hasDerivAt_id x).const_mul k) using 1 <;>
      simp [S,C,Function.comp_def,mul_comm]
  have hC (x : ℝ) : HasDerivAt C (-k*S x) x := by
    convert (Real.hasDerivAt_cos (k*x)).comp x ((hasDerivAt_id x).const_mul k) using 1 <;>
      simp [S,C,Function.comp_def,mul_comm]
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hcC : Continuous C := by dsimp only [C]; fun_prop
  have derivH (x : ℝ) : HasDerivAt (fun u => k*(F u*S u) + F1 u*C u)
      (k^2*(F x*C x) + F2 x*C x) x := by
    convert (((hd x).mul (hS x)).const_mul k).add ((hd1 x).mul (hC x)) using 1
    ring
  have hi := (hc.mul hcC).intervalIntegrable (μ := volume) (0:ℝ) V
  have h2 := (hc2.mul hcC).intervalIntegrable (μ := volume) (0:ℝ) V
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := V)
    (fun x _ => derivH x) ((hi.const_mul (k^2)).add h2)
  have hsum := intervalIntegral.integral_add (hi.const_mul (k^2)) h2
  change (∫ x in (0:ℝ)..V, k^2*(F x*C x)+F2 x*C x) = _ at hsum
  rw [hsum, intervalIntegral.integral_const_mul, hFV, h10, h1V] at h
  simp only [S, mul_zero, Real.sin_zero, zero_mul, add_zero, sub_zero] at h
  change k^2 * (∫ x in (0:ℝ)..V, F x*C x) + (∫ x in (0:ℝ)..V, F2 x*C x) = 0 at h
  rw [show k^2*|∫ x in (0:ℝ)..V, F x*Real.cos (k*x)| =
      |k^2*(∫ x in (0:ℝ)..V, F x*C x)| by simp only [abs_mul, abs_of_nonneg (sq_nonneg k)]; rfl]
  rw [show k^2*(∫ x in (0:ℝ)..V, F x*C x) = -(∫ x in (0:ℝ)..V, F2 x*C x) by linarith, abs_neg]
  apply (intervalIntegral.abs_integral_le_integral_abs hV).trans
  apply intervalIntegral.integral_mono_on hV ((hc2.mul hcC).abs.intervalIntegrable _ _) (hc2.abs.intervalIntegrable _ _)
  intro x _
  change |F2 x * C x| ≤ |F2 x|
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private noncomputable def poleProfileValue (V x : ℝ) := profileValue V x * Real.cosh (x/2)
private noncomputable def poleProfileSlope (V x : ℝ) :=
  profileSlope V x * Real.cosh (x/2) + profileValue V x * (Real.sinh (x/2)/2)
private noncomputable def poleProfileCurvature (V x : ℝ) :=
  profileCurvature V x * Real.cosh (x/2) + profileSlope V x * Real.sinh (x/2) +
    profileValue V x * (Real.cosh (x/2)/4)

private theorem poleProfile_derivatives (V x : ℝ) :
    HasDerivAt (poleProfileValue V) (poleProfileSlope V x) x ∧
    HasDerivAt (poleProfileSlope V) (poleProfileCurvature V x) x := by
  have harg : HasDerivAt (fun u : ℝ => u/2) (1/2) x := (hasDerivAt_id x).div_const 2
  have hC : HasDerivAt (fun u:ℝ => Real.cosh (u/2)) (Real.sinh (x/2)/2) x := by
    simpa only [mul_one_div] using harg.cosh
  have hS : HasDerivAt (fun u:ℝ => Real.sinh (u/2)) (Real.cosh (x/2)/2) x := by
    simpa only [mul_one_div] using harg.sinh
  constructor
  · change HasDerivAt (fun u => profileValue V u * Real.cosh (u/2))
      (profileSlope V x * Real.cosh (x/2) + profileValue V x * (Real.sinh (x/2)/2)) x
    exact (profileValue_deriv V x).mul hC
  · change HasDerivAt (fun u => profileSlope V u*Real.cosh (u/2) + profileValue V u * (Real.sinh (u/2)/2))
      (profileCurvature V x * Real.cosh (x/2) + profileSlope V x * Real.sinh (x/2) +
        profileValue V x * (Real.cosh (x/2)/4)) x
    convert ((profileSlope_deriv V x).mul hC).add ((profileValue_deriv V x).mul (hS.div_const 2)) using 1
    ring

private theorem poleProfileCurvature_bound {V x : ℝ} (hV : 0 < V) (hx : x ∈ Icc 0 V) :
    |poleProfileCurvature V x| ≤ ((Real.pi/V)^2 + Real.pi/V + 1/4) * Real.cosh (x/2) := by
  obtain ⟨hp,hs,hb⟩ := profile_derivative_bounds hV hx
  have hcn := (Real.cosh_pos (x/2)).le
  have hsn := Real.sinh_nonneg_iff.mpr (show 0 ≤ x/2 by linarith [hx.1])
  have hsc : Real.sinh (x/2) ≤ Real.cosh (x/2) := by
    rw [Real.sinh_eq,Real.cosh_eq]
    linarith [Real.exp_pos (-(x/2))]
  unfold poleProfileCurvature
  apply (abs_add_le _ _).trans
  calc
    _ ≤ (|profileCurvature V x * Real.cosh (x/2)| + |profileSlope V x * Real.sinh (x/2)|) +
        |profileValue V x * (Real.cosh (x/2)/4)| := by gcongr; exact abs_add_le _ _
    _ ≤ (Real.pi/V)^2 * Real.cosh (x/2) + (Real.pi/V) * Real.cosh (x/2) + 1 * (Real.cosh (x/2)/4) := by
      simp only [abs_mul, abs_of_nonneg hcn, abs_of_nonneg hsn, abs_of_nonneg (by positivity : 0 ≤ Real.cosh (x/2)/4)]
      gcongr
    _ = _ := by ring

private theorem integral_cosh_half_le (V : ℝ) : (∫ x in (0:ℝ)..V, Real.cosh (x/2)) ≤ Real.exp (V/2) := by
  have hd (x : ℝ) : HasDerivAt (fun u:ℝ => 2*Real.sinh (u/2)) (Real.cosh (x/2)) x := by
    convert ((Real.hasDerivAt_sinh (x/2)).comp x ((hasDerivAt_id x).div_const 2)).const_mul 2 using 1 <;>
      first | rfl | ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun x:ℝ => Real.cosh (x/2)) by fun_prop).intervalIntegrable _ _)]
  simp only [zero_div, Real.sinh_eq]
  linarith [Real.exp_pos (-(V/2))]

theorem cosineWindow_poles_bound {V γ : ℝ} (hV : 0 < V) (hγ : γ ≠ 0) :
    |(∫ v : ℝ, cosineWindow V v * Real.cos (γ*v) * Real.exp ((1/2:ℝ)*|v|)) +
     (∫ v : ℝ, cosineWindow V v * Real.cos (γ*v) * Real.exp (-(1/2:ℝ)*|v|))| ≤
     4 * ((Real.pi/V)^2 + Real.pi/V + 1/4) * Real.exp (V/2) / γ^2 := by
  let P (a v : ℝ) := cosineWindow V v * Real.cos (γ*v) * Real.exp (a*|v|)
  have hW : Continuous (cosineWindow V) := by
    rw [funext (cosineWindow_eq_vynohradov V)]
    exact Vynohradov.continuous_rad hV Vynohradov.continuous_kerProfile Vynohradov.kerProfile_one
  have hi (a : ℝ) : Integrable (P a) := by
    have hc : Continuous (P a) := (hW.mul (by fun_prop)).mul (by fun_prop)
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro isCompact_Icc (K := Icc (-V) V)
    intro v hv
    have h : ¬ |v| ≤ V := fun (h : |v| ≤ V) => hv (abs_le.mp h)
    simp [P,cosineWindow,reflectProfile,h]
  let F := poleProfileValue V
  have hFc : Continuous F := by unfold F poleProfileValue profileValue Vynohradov.kerProfile; fun_prop
  have hFV : F V = 0 := by simp [F,poleProfileValue,profileValue, div_self hV.ne',Vynohradov.kerProfile_one]
  have point (v : ℝ) : P (1/2) v + P (-(1/2)) v = 2 * (reflectProfile V F v * Real.cos (γ*v)) := by
    dsimp only [P]
    rw [cosineWindow_eq_vynohradov]
    by_cases hv : |v| ≤ V
    · simp only [Vynohradov.W, reflectProfile, hv, ite_true, F, poleProfileValue, profileValue, Real.cosh_eq]
      ring_nf
    · simp [Vynohradov.W,reflectProfile,hv]
  let A := ∫ x in (0:ℝ)..V, F x*Real.cos (γ*x)
  have hsum : ((∫ v, P (1/2) v) + (∫ v, P (-(1/2)) v)) = 4*A := by
    rw [←integral_add (hi _) (hi _)]
    simp_rw [point]
    rw [integral_const_mul, reflectProfile_cos hV.le hFc hFV]
    dsimp only [A]
    ring
  let B := poleProfileCurvature V
  have hBc : Continuous B := by
    unfold B poleProfileCurvature profileCurvature profileSlope profileValue Vynohradov.kerProfile
    fun_prop
  have hf0 : poleProfileSlope V 0 = 0 := by simp [poleProfileSlope,profileSlope]
  have hfV : poleProfileSlope V V = 0 := by
    simp [poleProfileSlope,profileSlope,profileValue,div_self hV.ne',Vynohradov.kerProfile_one]
  have hb := cosine_frequency_bound hV.le γ (fun t => (poleProfile_derivatives V t).1)
    (fun t => (poleProfile_derivatives V t).2) hBc hFV hf0 hfV
  let K := (Real.pi/V)^2 + Real.pi/V + 1/4
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hci : Continuous (fun x : ℝ => Real.cosh (x/2)) := by fun_prop
  have he : (∫ x in (0:ℝ)..V, |B x|) ≤ K * Real.exp (V/2) := calc
    _ ≤ (∫ x in (0:ℝ)..V, K*Real.cosh (x/2)) := by
      apply intervalIntegral.integral_mono_on hV.le (hBc.abs.intervalIntegrable _ _)
        ((hci.intervalIntegrable _ _).const_mul K)
      exact fun _ hx => poleProfileCurvature_bound hV hx
    _ = K*(∫ x in (0:ℝ)..V, Real.cosh (x/2)) := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_cosh_half_le V) hK
  change |(∫ v, P (1/2) v) + ∫ v, P (-(1/2)) v| ≤ 4*K*Real.exp (V/2)/γ^2
  rw [hsum, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4), le_div_iff₀ (sq_pos_of_ne_zero hγ)]
  change γ^2 * |A| ≤ ∫ x in (0:ℝ)..V, |B x| at hb
  linarith

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths
open Complex Conjectures.Goldbach.ZetaZeroCountExplicitAux

private theorem gaussReal_mono_square {a u v : ℝ} (ha : 0 < a) (huv : u^2 ≤ v^2) :
    (Complex.digamma ⟨a,u⟩).re ≤ (Complex.digamma ⟨a,v⟩).re := by
  have hs (t : ℝ) : Summable (GammaSolution.gaussTerm (⟨a,t⟩ : ℂ)) := by
    apply GammaSolution.summable_gaussTerm
    intro n heq
    have hr := congrArg Complex.re heq
    simp only [Complex.neg_re, Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht (t : ℝ) := Complex.hasSum_re (hs t).hasSum
  rw [GammaSolution.digamma_eq_gaussSum (s := ⟨a,u⟩) ha,
    GammaSolution.digamma_eq_gaussSum (s := ⟨a,v⟩) ha]
  simp only [GammaSolution.gaussSum, Complex.add_re, add_le_add_iff_left]
  apply hasSum_le _ (ht u) (ht v)
  intro n
  simp only [GammaSolution.gaussTerm, Complex.sub_re, sub_le_sub_iff_left,
    Complex.inv_re, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.natCast_re, Complex.natCast_im, zero_add]
  have hna : 0 < (n : ℝ) + a := by positivity
  apply div_le_div_of_nonneg_left hna.le
  · nlinarith only [sq_pos_of_pos hna, sq_nonneg u]
  · nlinarith only [huv]

theorem digamma_quarter_upper (t : ℝ) :
    (Complex.digamma (⟨1/4,t⟩ : ℂ)).re ≤ Real.log (t ^ 2 + 110) / 2 := by
  let s := Real.sqrt (t^2 + 100)
  let z : ℂ := ⟨1/4,s⟩
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s^2 = t^2+100 := Real.sq_sqrt (by positivity)
  have hsj : 10 ≤ s := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
  have hz : 0 < z.re := by norm_num [z]
  have hzn : ‖z‖^2 = 1/16 + s^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [z]; ring
  have hlarge := TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling hz
    (show 1/2 ≤ |z.im| by change 1/2 ≤ |s|; rw [abs_of_nonneg hs0]; linarith)
  have hreal := (Complex.re_le_norm _).trans hlarge
  have hpositive : 0 ≤ ((1/2 : ℂ) / z).re := by
    rw [div_eq_mul_inv, Complex.mul_re]
    norm_num [Complex.inv_re, z, Complex.normSq_nonneg]
    positivity
  simp only [Complex.add_re, Complex.sub_re, Complex.log_re] at hreal
  have hlog : 2 * Real.log ‖z‖ = Real.log (1/16 + s^2) := by
    rw [← hzn, Real.log_pow]; norm_num
  have hsize : 0 < 1/16 + s^2 := by positivity
  have hr : 0 < (t^2 + 110)/(1/16 + s^2) := div_pos (by positivity) hsize
  have hratio := Real.one_sub_inv_le_log_of_pos hr
  rw [Real.log_div (by positivity) hsize.ne'] at hratio
  have hpad : 6 / s^2 ≤ 1 - ((t^2 + 110)/(1/16 + s^2))⁻¹ := by
    rw [inv_div]
    have hsp : 0 < s^2 := by nlinarith
    field_simp
    nlinarith [sq_nonneg t]
  have hstep := gaussReal_mono_square (a := (1/4)) (by norm_num)
    (show t^2 ≤ s^2 by linarith)
  change (Complex.digamma (⟨1/4,t⟩ : ℂ)).re ≤ (Complex.digamma z).re at hstep
  change _ ≤ 3 / s^2 at hreal
  have hdouble : 6 / s^2 = 2 * (3 / s^2) := by ring
  linarith only [hstep, hreal, hpositive, hlog, hpad.trans hratio, hdouble]

theorem weil_gamma_upper (t : ℝ) :
    (Complex.digamma (⟨1/4,t/2⟩ : ℂ)).re - Real.log Real.pi ≤
      Real.log (t^2 + 440) / 2 - Real.log (2*Real.pi) := by
  have h := digamma_quarter_upper (t/2)
  have harg : (t/2)^2 + 110 = (t^2 + 440)/(2:ℝ)^2 := by ring
  rw [harg, Real.log_div (by positivity) (by norm_num), Real.log_pow] at h
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero]
  norm_num only [Nat.cast_ofNat] at h
  linarith

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

open MeasureTheory Real Complex

private theorem criticalArch_upper (t : ℝ) :
    2*weilCriticalArch t ≤ Real.log (t^2+440)/2 - Real.log (2*Real.pi) := by
  have hs : (⟨1/2,t⟩:ℂ)/2 = ⟨1/4,t/2⟩ := by apply Complex.ext <;> norm_num
  unfold weilCriticalArch
  rw [hs]
  linarith [weil_gamma_upper t]

private theorem criticalArch_lower (t : ℝ) :
    -(4+Real.eulerMascheroniConstant+Real.log Real.pi) ≤ 2*weilCriticalArch t := by
  have hP : Real.pi * cauchyRadial (1/2) t ≤ 2 := by
    unfold cauchyRadial
    have hd : (0:ℝ) < (1/2)^2+t^2 := by positivity
    field_simp [Real.pi_ne_zero]
    nlinarith [sq_nonneg t]
  rw [arch_lower_decomposition]
  linarith [weilGammaDensity_nonneg (by norm_num : (0:ℝ)<1/2) t]

private theorem criticalArch_measurable : Measurable weilCriticalArch := by
  rw [funext arch_lower_decomposition]
  have hg := measurable_weilGammaDensity (by norm_num : (0:ℝ)<1/2)
  have hp : Measurable (cauchyRadial (1/2)) := by unfold cauchyRadial; fun_prop
  exact (hg.sub (measurable_const.mul hp)).sub measurable_const

theorem cosineWindow_arch_upper {V γ : ℝ} (hV : 0 < V) (hγ : γ ≠ 0) :
    (2*Real.pi)⁻¹ * (∫ t : ℝ, cosineWindowTransform V (γ-t) * (2*weilCriticalArch t)) ≤
      Real.log (|γ|/(2*Real.pi)) + (440 + (Real.pi/V)^2) / (2*γ^2) := by
  let K := fun t : ℝ => cosineWindowTransform V (γ-t)
  let ω := fun t : ℝ => 2*weilCriticalArch t
  let a := Real.log |γ| - Real.log (2*Real.pi) + (440-γ^2)/(2*γ^2)
  let b := 1/(2*γ^2)
  let U := fun t : ℝ => a*K t + b*(t^2*K t)
  have hcn := (cosineWindowTransform_moments hV).1
  obtain ⟨hi,eK,hi2,eK2⟩ := shifted_cosineWindowTransform_moments hV γ
  have hK (t : ℝ) : 0 ≤ K t := hcn _
  have hg := sq_pos_of_ne_zero hγ
  have hlog : Real.log (γ^2) = 2*Real.log |γ| := by rw [Real.log_abs, Real.log_pow]; norm_num
  have hu (t : ℝ) : K t*ω t ≤ U t := by
    have ht : 0 < t^2+440 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos ht hg)
    rw [Real.log_div ht.ne' hg.ne', hlog] at hl
    have hlin : (t^2+440)/γ^2 - 1 = 2*((440-γ^2)/(2*γ^2)+b*t^2) := by
      dsimp only [b]
      field_simp [hγ]
      ring
    rw [hlin] at hl
    have hU : ω t ≤ a+b*t^2 := by
      dsimp only [ω,a]
      linarith only [hl,criticalArch_upper t]
    calc
      _ ≤ K t*(a+b*t^2) := mul_le_mul_of_nonneg_left hU (hK t)
      _ = _ := by dsimp only [U]; ring
  have hU : Integrable U := (hi.const_mul a).add (hi2.const_mul b)
  let c := 4+Real.eulerMascheroniConstant+Real.log Real.pi
  have htest : Integrable (fun t => K t*ω t) := by
    have hm : Integrable (fun t => |U t| + |c| * K t) := hU.abs.add (hi.const_mul _)
    have hw : Measurable ω := measurable_const.mul criticalArch_measurable
    refine hm.mono' (hi.aestronglyMeasurable.mul hw.aestronglyMeasurable) (ae_of_all _ (fun t => ?_))
    change |K t*ω t| ≤ |U t| + |c| * K t
    apply abs_le.mpr
    constructor
    · have hlo : -c ≤ ω t := criticalArch_lower t
      have h1 := mul_le_mul_of_nonneg_left hlo (hK t)
      have h2 := mul_le_mul_of_nonneg_right (le_abs_self c) (hK t)
      linarith [abs_nonneg (U t)]
    · exact (hu t).trans ((le_abs_self _).trans <| le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (hK t)))
  have ha : Integrable (fun t => a*K t) := hi.const_mul a
  have hb : Integrable (fun t => b*(t^2*K t)) := hi2.const_mul b
  change (2*Real.pi)⁻¹ * (∫ t, K t*ω t) ≤ _
  calc
    _ ≤ (2*Real.pi)⁻¹ * ∫ t, U t := mul_le_mul_of_nonneg_left (integral_mono htest hU hu) (by positivity)
    _ = _ := by
      dsimp only [U]
      rw [integral_add ha hb, integral_const_mul, integral_const_mul]
      change (2*Real.pi)⁻¹ * (a*(∫ t, cosineWindowTransform V (γ-t)) +
        b*(∫ t, t^2*cosineWindowTransform V (γ-t))) = _
      rw [eK,eK2,Real.log_div (abs_ne_zero.mpr hγ) (by positivity)]
      dsimp only [a,b]
      field_simp [Real.pi_ne_zero,hγ]
      ring

theorem weil_cosineWindow_row_upper (hRH : RiemannHypothesis) {V γ : ℝ} (hV : 0 < V) (hγ : γ ≠ 0) :
    (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℝ) *
      cosineWindowTransform V (γ - (ρ : ℂ).im)) ≤
      Real.log (|γ|/(2*Real.pi)) + (440 + (Real.pi/V)^2)/(2*γ^2) +
      4*((Real.pi/V)^2+Real.pi/V+1/4)*Real.exp (V/2)/γ^2 -
      2 * (∑' n : ℕ, ArithmeticFunction.vonMangoldt n / Real.sqrt n * cosineWindow V (Real.log n) *
        Real.cos (γ * Real.log n)) := by
  rw [weil_cosineWindow_row hRH hV γ]
  have h := cosineWindow_arch_upper hV hγ
  have hp := (le_abs_self _).trans (cosineWindow_poles_bound hV hγ)
  linarith only [h,hp]

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths
open MeasureTheory Set

noncomputable def mirrorWeight (X : ℝ) (w : ℝ → ℝ) (t : ℝ) := w (min t (X - t))

theorem weighted_cover_lower {X δ a : ℝ} {w : ℝ → ℝ} (hRH : RiemannHypothesis)
    (hX : 4 * 10 ^ 18 ≤ X) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ha : X * Real.exp (-(3 * Real.sqrt (Real.log X))) ≤ a)
    (hmid : a ≤ X / 2) (hw : ContinuousOn w (Icc a (X / 2)))
    (hm : MonotoneOn w (Icc a (X / 2))) (hwa : 0 ≤ w a) (hwp : w (X / 2) ≤ 1)
    (hempty : ¬ ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + δ * X ∧ Represented n) :
    (∫ t in a..X - a, mirrorWeight X w t) - 2 * δ * X -
        Real.sqrt X * Real.log X ^ 2 / (2 * Real.pi) +
        (∫ t in a..X / 2, w t * (primeDensity δ t + primeDensity δ (X - t) - 2) ^ 2)
      ≤ ∫ t in a..X - a, mirrorWeight X w t * (primeDensity δ t - 1) ^ 2 := by
  let p := X / 2
  let b := X - a
  let q := mirrorWeight X w
  have ha32 := (logWindowSupportThreshold hX).trans ha
  have ha2 : 2 ≤ a := (by norm_num : (2 : ℝ) ≤ 2 ^ 32).trans ha32
  have hapos : 0 < a := by linarith
  have hpb : p ≤ b := by dsimp [p,b]; linarith
  have hab := hmid.trans hpb
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hXb : b ≤ X := by dsimp [b]; linarith
  have qleft {t : ℝ} (ht : t ≤ p) : q t = w t := by
    change w (min t (X-t)) = w t
    rw [min_eq_left (by dsimp [p] at ht; linarith)]
  have qright {t : ℝ} (ht : p ≤ t) : q t = w (X - t) := by
    change w (min t (X-t)) = w (X-t)
    rw [min_eq_right (by dsimp [p] at ht; linarith)]
  have refmem {t : ℝ} (ht : t ∈ Icc p b) : X - t ∈ Icc a p := by
    change X / 2 ≤ t ∧ t ≤ X - a at ht
    change a ≤ X - t ∧ X - t ≤ X / 2
    constructor <;> linarith [ht.1, ht.2]
  have hqcont : ContinuousOn q (Icc a b) := by
    apply hw.comp (continuous_id.min (continuous_const.sub continuous_id)).continuousOn
    intro t ht
    change min t (X - t) ∈ Icc a (X / 2)
    by_cases htp : t ≤ p
    · rw [show (min t (X - t)) = t by apply min_eq_left; dsimp [p] at htp; linarith]
      exact ⟨ht.1, htp⟩
    · rw [show min t (X - t) = X-t by apply min_eq_right; dsimp [p] at htp; linarith]
      exact refmem ⟨le_of_not_ge htp, ht.2⟩
  have hqleft : MonotoneOn q (Icc a p) := by
    intro u hu v hv huv
    rw [qleft hu.2, qleft hv.2]
    exact hm hu hv huv
  have hqright : AntitoneOn q (Icc p b) := by
    intro u hu v hv huv
    rw [qright hu.1, qright hv.1]
    exact hm (refmem hv) (refmem hu) (sub_le_sub_left huv X)
  have hqends : 0 ≤ q b := by
    rw [qright hpb, show X - b = a by dsimp [b]; ring]
    exact hwa
  let E := Real.sqrt X * Real.log X ^ 2 / (8 * Real.pi)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hbound {t : ℝ} (hat : a ≤ t) (htX : t ≤ X) : |Chebyshev.theta t - t| ≤ E := by
    have ht24 : (2 : ℝ)^24 ≤ t := (by norm_num : (2 : ℝ)^24 ≤ 2^32).trans (ha32.trans hat)
    have ht1 : 1 ≤ t := by linarith
    apply (shortWindowThetaTail hRH ht24).trans
    dsimp [E]
    exact div_le_div_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt htX)
      (pow_le_pow_left₀ (Real.log_nonneg ht1) (Real.log_le_log (by linarith) htX) _)
      (sq_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
  have hmean := integral_weighted_density_lower hapos hmid hpb hδ hE hqcont
    (show 0 ≤ q a by rw [qleft hmid]; exact hwa) hqends hqleft hqright
    (fun v hv => by linarith [(abs_le.mp (hbound (hmid.trans hv.1) (hv.2.trans hXb))).1])
    (fun u hu => by
      have hus : a ≤ (1 + δ) * u := by nlinarith [hu.1, mul_nonneg hδ.le (hapos.le.trans hu.1)]
      have hup : (1 + δ) * u ≤ X := by
        calc
          _ ≤ 2 * p := mul_le_mul (by linarith) hu.2 (hapos.le.trans hu.1) (by norm_num)
          _ = _ := by dsimp [p]; ring
      linarith [(abs_le.mp (hbound hus hup)).2])
  have hs := weighted_variance_identity hδ ha2 hmid (by rwa [uIcc_of_le hab])
    (fun t _ => by change w (min (X-t) (X-(X-t))) = w (min t (X-t)); rw [sub_sub_cancel, min_comm])
    hempty
  have hwl : (∫ t in a..p, q t * (primeDensity δ t + primeDensity δ (X - t) - 2) ^ 2) =
      ∫ t in a..p, w t * (primeDensity δ t + primeDensity δ (X - t) - 2) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hmid] at ht
    dsimp only
    rw [qleft ht.2]
  change (∫ t in a..b, q t) - 2 * δ * X - Real.sqrt X * Real.log X ^ 2 / (2 * Real.pi) +
    (∫ t in a..p, w t * (primeDensity δ t + primeDensity δ (X-t) - 2) ^ 2) ≤ _
  rw [← hwl, hs]
  change _ ≤ 2 * (∫ t in a..b, q t * (primeDensity δ t - 1)) + (∫ t in a..b, q t) +
    (∫ t in a..p, q t * (primeDensity δ t + primeDensity δ (X-t) - 2)^2)
  have hqcap : q p ≤ 1 := (qleft le_rfl).le.trans hwp
  have hcost : 0 ≤ δ * b + 2 * E := by have hb0 := hapos.le.trans hab; positivity
  have hcoarse := mul_le_mul_of_nonneg_right hqcap hcost
  have hEq : Real.sqrt X * Real.log X ^ 2 / (2 * Real.pi) = 4 * E := by dsimp [E]; ring
  rw [hEq]
  linarith only [hmean, hcoarse, mul_le_mul_of_nonneg_left hXb hδ.le]

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

noncomputable def cosineWindowWeight (t : ℝ) : ℝ :=
  (1 - t) * Real.cos (Real.pi * t) + Real.sin (Real.pi * t) / Real.pi

theorem cosineWindowWeight_hasDerivAt (t : ℝ) : HasDerivAt cosineWindowWeight
    (-(Real.pi * (1 - t) * Real.sin (Real.pi * t))) t := by
  have harg := (hasDerivAt_id' t).const_mul Real.pi
  have h := (((hasDerivAt_id' t).const_sub 1).mul harg.cos).add (harg.sin.div_const Real.pi)
  apply h.congr_deriv
  field_simp [Real.pi_ne_zero]
  ring

theorem cosineWindowWeight_continuous : Continuous cosineWindowWeight :=
  continuous_iff_continuousAt.mpr fun t => (cosineWindowWeight_hasDerivAt t).continuousAt

theorem cosineWindowWeight_antitoneOn : AntitoneOn cosineWindowWeight (Set.Icc 0 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    cosineWindowWeight_continuous.continuousOn (fun x _ => (cosineWindowWeight_hasDerivAt x).hasDerivWithinAt)
  intro x hx
  have hxi := interior_subset hx
  have h0 : 0 ≤ x := hxi.1
  have h1 : x ≤ 1 := hxi.2
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0)
    (show Real.pi * x ≤ Real.pi by simpa using mul_le_mul_of_nonneg_left h1 Real.pi_pos.le)
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h1)) hsin)

theorem cosineWindowWeight_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ cosineWindowWeight t := by
  have h := cosineWindowWeight_antitoneOn (show t ∈ Set.Icc 0 1 from ⟨ht0, ht1⟩)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) ht1
  simpa [cosineWindowWeight] using h

theorem cosineWindowWeight_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cosineWindowWeight t ≤ 1 := by
  have h := cosineWindowWeight_antitoneOn (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
    (show t ∈ Set.Icc 0 1 from ⟨ht0, ht1⟩) ht0
  simpa [cosineWindowWeight] using h

theorem cosineWindowWeight_quadratic_lower {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - Real.pi ^ 2 * t ^ 2 / 2 ≤ cosineWindowWeight t := by
  let f x := cosineWindowWeight x + Real.pi ^ 2 * x ^ 2 / 2
  have hd (x : ℝ) : HasDerivAt f
      (-(Real.pi * (1-x) * Real.sin (Real.pi * x)) + Real.pi ^ 2 * x) x := by
    have h := (cosineWindowWeight_hasDerivAt x).add
      ((((hasDerivAt_id' x).pow 2).const_mul (Real.pi ^ 2)).div_const 2)
    apply h.congr_deriv
    ring
  have hm : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    have hxi := interior_subset hx
    have h0 : 0 ≤ x := hxi.1
    have h1 : x ≤ 1 := hxi.2
    have hs := Real.sin_le (mul_nonneg Real.pi_pos.le h0)
    have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0)
      (show Real.pi * x ≤ Real.pi by simpa using mul_le_mul_of_nonneg_left h1 Real.pi_pos.le)
    have hfactor : (1 - x) * Real.sin (Real.pi * x) ≤ Real.pi * x := by
      nlinarith only [hs, mul_nonneg h0 hs0]
    nlinarith only [mul_le_mul_of_nonneg_left hfactor Real.pi_pos.le]
  have h := hm (show (0 : ℝ) ∈ Set.Icc 0 1 by simp) (show t ∈ Set.Icc 0 1 from ⟨ht0, ht1⟩) ht0
  simpa [f, cosineWindowWeight, sub_le_iff_le_add] using h


private theorem cosineWindowMoment_coefficient :
    Real.pi ^ 2 * (Real.log 2 ^ 2 + 2 * Real.log 2 + 2) / 4 ≤ 955 / 100 := by
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog : Real.log 2 ≤ 6932 / 10000 := by linarith [Real.log_two_lt_d9]
  have hlog2 := pow_le_pow_left₀ hlog0 hlog 2
  have hpoly : Real.log 2 ^ 2 + 2 * Real.log 2 + 2 ≤
      (6932 / 10000 : ℝ) ^ 2 + 2 * (6932 / 10000) + 2 := by linarith
  have hpi : Real.pi ≤ 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hpi2 := pow_le_pow_left₀ Real.pi_pos.le hpi 2
  have hb := mul_le_mul hpi2 hpoly (by positivity) (by positivity)
  linarith only [hb]

theorem cosineWindowWeight_mass_lower {V : ℝ} (hV : Real.log 2 ≤ V) :
    1 / 2 - (955 / 100) / V ^ 2 - Real.exp (-V) ≤
      ∫ v in Real.log 2..V, cosineWindowWeight (v / V) * Real.exp (-v) := by
  have h0 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hV0 := h0.trans_le hV
  let c := Real.pi ^ 2 / (2 * V ^ 2)
  let F (v : ℝ) := (c * (v ^ 2 + 2 * v + 2) - 1) * Real.exp (-v)
  have hder (v : ℝ) : HasDerivAt F ((1 - c * v ^ 2) * Real.exp (-v)) v := by
    have hid := hasDerivAt_id' v
    have hp := (((hid.pow 2).add (hid.const_mul 2)).add_const 2).const_mul c
    have h := (hp.sub_const 1).mul (hid.neg.exp)
    apply h.congr_deriv
    simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply]
    ring
  have hi : IntervalIntegrable (fun v : ℝ => (1 - c * v ^ 2) * Real.exp (-v))
      MeasureTheory.volume (Real.log 2) V :=
    (show Continuous (fun v : ℝ => (1 - c * v ^ 2) * Real.exp (-v)) by fun_prop).intervalIntegrable _ _
  have hwcont : Continuous (fun v : ℝ => cosineWindowWeight (v / V) * Real.exp (-v)) :=
    (cosineWindowWeight_continuous.comp (continuous_id.div_const V)).mul
      (Real.continuous_exp.comp continuous_neg)
  have hcomp : (∫ v in Real.log 2..V, (1 - c * v ^ 2) * Real.exp (-v)) ≤
      ∫ v in Real.log 2..V, cosineWindowWeight (v / V) * Real.exp (-v) := by
    apply intervalIntegral.integral_mono_on hV hi (hwcont.intervalIntegrable _ _)
    intro v hv
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have hscaled : c * v ^ 2 = Real.pi ^ 2 * (v / V) ^ 2 / 2 := by
      dsimp [c]
      field_simp
    rw [hscaled]
    exact cosineWindowWeight_quadratic_lower (div_nonneg (h0.le.trans hv.1) hV0.le)
      ((div_le_one hV0).mpr hv.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hder v) hi] at hcomp
  have hlog : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have htail : 0 ≤ c * (V ^ 2 + 2 * V + 2) * Real.exp (-V) := by dsimp [c]; positivity
  have hc : c * (Real.log 2 ^ 2 + 2 * Real.log 2 + 2) / 2 ≤ (955 / 100) / V ^ 2 := by
    have h := div_le_div_of_nonneg_right cosineWindowMoment_coefficient (sq_nonneg V)
    dsimp [c]
    convert h using 1
    ring
  refine le_trans ?_ hcomp
  dsimp [F]
  rw [hlog]
  nlinarith only [htail, hc]


theorem cosineWindowWeight_first_moment {V : ℝ} (hV : 0 < V) :
    (∫ v in (0 : ℝ)..V, v * cosineWindowWeight (v / V)) = V ^ 2 / Real.pi ^ 2 := by
  let A (t : ℝ) := (t - t ^ 2) * Real.sin (Real.pi * t) / Real.pi +
    (1 - 3 * t) * Real.cos (Real.pi * t) / Real.pi ^ 2 +
    3 * Real.sin (Real.pi * t) / Real.pi ^ 3
  have hder (t : ℝ) : HasDerivAt A (t * cosineWindowWeight t) t := by
    have hid := hasDerivAt_id' t
    have harg := hid.const_mul Real.pi
    have h1 := (((hid.sub (hid.pow 2)).mul harg.sin).div_const Real.pi)
    have h2 := ((((hid.const_mul 3).const_sub 1).mul harg.cos).div_const (Real.pi ^ 2))
    have h3 := ((harg.sin.const_mul 3).div_const (Real.pi ^ 3))
    apply ((h1.add h2).add h3).congr_deriv
    simp only [Pi.sub_apply, Pi.pow_apply]
    dsimp [cosineWindowWeight]
    field_simp [Real.pi_ne_zero]
    ring
  have hchange (t : ℝ) : HasDerivAt (fun v => V ^ 2 * A (v / V))
      (t * cosineWindowWeight (t / V)) t := by
    apply (((hder (t / V)).comp t ((hasDerivAt_id' t).div_const V)).const_mul (V ^ 2)).congr_deriv
    field_simp
  have hint : IntervalIntegrable (fun t : ℝ => t * cosineWindowWeight (t / V))
      MeasureTheory.volume 0 V :=
    (continuous_id.mul (cosineWindowWeight_continuous.comp (continuous_id.div_const V))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hchange v) hint]
  simp [A, hV.ne']
  ring


theorem integral_log_window {X : ℝ} (hX : 0 < X) (w : ℝ → ℝ) (a b : ℝ) :
    (∫ y in X * Real.exp (-b)..X * Real.exp (-a), w (Real.log (X / y))) =
      X * ∫ v in a..b, w v * Real.exp (-v) := by
  let f (v : ℝ) := X * Real.exp (-v)
  have hd (v : ℝ) : HasDerivAt f (-(X * Real.exp (-v))) v := by
    apply (((hasDerivAt_id' v).neg.exp).const_mul X).congr_deriv
    simp
  let g (y : ℝ) := w (Real.log (X / y))
  have hchange := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (f := f) (g := g) (f' := fun v => -(X * Real.exp (-v))) (a := a) (b := b)
    (show Continuous f by dsimp [f]; fun_prop).continuousOn (fun x _ => hd x)
    (fun x _ => neg_nonpos.mpr (mul_nonneg hX.le (Real.exp_pos _).le))
  change (∫ y in f b..f a, g y) = _
  rw [intervalIntegral.integral_symm (f a) (f b), ← hchange, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  have hlog : Real.log (X / (X * Real.exp (-v))) = v := by
    rw [Real.log_div hX.ne' (mul_pos hX (Real.exp_pos _)).ne',
      Real.log_mul hX.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  dsimp [g, f]
  rw [hlog]
  ring

theorem cosineWindowWeight_half_mass {X : ℝ} (hX : 0 < X) (V : ℝ) :
    (∫ y in X * Real.exp (-V)..X / 2, cosineWindowWeight (Real.log (X / y) / V)) =
      X * ∫ v in Real.log 2..V, cosineWindowWeight (v / V) * Real.exp (-v) := by
  have hleft : X * Real.exp (-Real.log 2) = X / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
  rw [← hleft]
  exact integral_log_window hX (fun t => cosineWindowWeight (t / V)) (Real.log 2) V

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths
open MeasureTheory

private theorem intervalIntegrable_logDensityAux {f : ℝ → ℝ} (hf : Monotone f) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) : IntervalIntegrable (fun t => f t / t ^ 2) volume u v := by
  simp only [div_eq_mul_inv]
  apply hf.intervalIntegrable.mul_continuousOn
  apply (continuous_id.pow 2).continuousOn.inv₀
  intro t ht
  exact pow_ne_zero _ ((lt_min hu hv).trans_le ht.1).ne'

theorem dilated_log_density_bounds {f : ℝ → ℝ} (hf : Monotone f) {a b δ ε : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (herr : ∀ t ∈ Set.Icc a ((1 + δ) * b), |f t - t| ≤ ε * t) :
    let J := ∫ t in a..b, ((f ((1 + δ) * t) - f t) / (δ * t)) / t
    (1 - ε) * Real.log (b / a) - 2 * ε * (1 + δ) ≤ J ∧
      J ≤ (1 + ε) * Real.log (b / a) + 2 * ε * (1 + δ) := by
  let c := 1 + δ
  let F (t : ℝ) := f t / t ^ 2
  let J := ∫ t in a..b, ((f (c * t) - f t) / (δ * t)) / t
  change _ ≤ J ∧ J ≤ _
  have hb := ha.trans_le hab
  have hc1 : 1 ≤ c := by dsimp [c]; linarith
  have hc0 : 0 < c := by linarith
  have hca := mul_pos hc0 ha
  have hcb := mul_pos hc0 hb
  have haa : a ≤ c * a := le_mul_of_one_le_left ha.le hc1
  have hbb : b ≤ c * b := le_mul_of_one_le_left hb.le hc1
  have hcc := mul_le_mul_of_nonneg_left hab hc0.le
  have hF {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : IntervalIntegrable F volume u v :=
    intervalIntegrable_logDensityAux hf hu hv
  have hscaled : Monotone (fun t : ℝ => f (c * t)) :=
    fun _ _ h => hf (mul_le_mul_of_nonneg_left h hc0.le)
  have hsplit : δ * J = (∫ t in a..b, f (c * t) / t ^ 2) - ∫ t in a..b, F t := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_logDensityAux hscaled ha hb) (hF ha hb)]
    dsimp [J]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 := (ha.trans_le ((Set.uIcc_of_le hab) ▸ ht).1).ne'
    dsimp [F]
    field_simp [ht0, hδ.ne']
  have hchange : (∫ t in a..b, f (c * t) / t ^ 2) = c * ∫ t in c * a..c * b, F t := by
    calc
      _ = c ^ 2 * ∫ t in a..b, F (c * t) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t ht
        have ht0 := (ha.trans_le ((Set.uIcc_of_le hab) ▸ ht).1).ne'
        dsimp [F]
        field_simp [ht0, hc0.ne']
      _ = _ := by
        rw [intervalIntegral.integral_comp_mul_left F hc0.ne', smul_eq_mul]
        field_simp [hc0.ne']
  have hcancel := intervalIntegral.integral_interval_sub_interval_comm
    (hF ha hb) (hF hca hcb) (hF ha hca)
  have hid : δ * J = δ * (∫ t in a..b, F t) +
      c * ((∫ t in b..c * b, F t) - ∫ t in a..c * a, F t) := by
    rw [hchange] at hsplit
    linear_combination hsplit - c * hcancel
  have hloc {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hv : v ≤ c * b) :
      (1 - ε) * Real.log (v / u) ≤ (∫ t in u..v, F t) ∧
        (∫ t in u..v, F t) ≤ (1 + ε) * Real.log (v / u) := by
    have hu0 := ha.trans_le hau
    have hv0 := hu0.trans_le huv
    have hI (r : ℝ) : IntervalIntegrable (fun t : ℝ => r * t⁻¹) volume u v := by
      apply IntervalIntegrable.const_mul
      apply ContinuousOn.intervalIntegrable
      exact continuousOn_id.inv₀ fun t ht => ((lt_min hu0 hv0).trans_le ht.1).ne'
    have hmass (r : ℝ) : (∫ t in u..v, r * t⁻¹) = r * Real.log (v / u) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hu0 hv0]
    have hpoint (t : ℝ) (ht : t ∈ Set.Icc u v) :
        (1 - ε) * t⁻¹ ≤ F t ∧ F t ≤ (1 + ε) * t⁻¹ := by
      have ht0 := hu0.trans_le ht.1
      obtain ⟨hl, hh⟩ := abs_le.mp (herr t ⟨hau.trans ht.1, ht.2.trans hv⟩)
      dsimp [F]
      constructor
      · apply (le_div_iff₀ (sq_pos_of_pos ht0)).mpr
        calc
          _ = (1 - ε) * t := by field_simp
          _ ≤ _ := by linarith
      · apply (div_le_iff₀ (sq_pos_of_pos ht0)).mpr
        calc
          _ ≤ (1 + ε) * t := by linarith
          _ = _ := by field_simp
    constructor
    · rw [← hmass]
      exact intervalIntegral.integral_mono_on huv (hI _) (hF hu0 hv0) fun t ht => (hpoint t ht).1
    · rw [← hmass]
      exact intervalIntegral.integral_mono_on huv (hF hu0 hv0) (hI _) fun t ht => (hpoint t ht).2
  have hcore := hloc le_rfl hab hbb
  have hleft := hloc le_rfl haa hcc
  have hright := hloc hab hbb le_rfl
  rw [mul_div_cancel_right₀ _ ha.ne'] at hleft
  rw [mul_div_cancel_right₀ _ hb.ne'] at hright
  have hlog : Real.log c ≤ δ := by simpa [c] using Real.log_le_sub_one_of_pos hc0
  have he := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * ε * c by positivity)
  have hpairLo : -(2 * ε * Real.log c) ≤ (∫ t in b..c * b, F t) - ∫ t in a..c * a, F t := by
    linarith only [hleft.2, hright.1]
  have hpairHi : (∫ t in b..c * b, F t) - (∫ t in a..c * a, F t) ≤ 2 * ε * Real.log c := by
    linarith only [hleft.1, hright.2]
  change (1 - ε) * Real.log (b / a) - 2 * ε * c ≤ J ∧ J ≤ (1 + ε) * Real.log (b / a) + 2 * ε * c
  constructor
  · apply (mul_le_mul_iff_right₀ hδ).mp
    nlinarith only [hid, he, mul_le_mul_of_nonneg_left hcore.1 hδ.le, mul_le_mul_of_nonneg_left hpairLo hc0.le]
  · apply (mul_le_mul_iff_right₀ hδ).mp
    nlinarith only [hid, he, mul_le_mul_of_nonneg_left hcore.2 hδ.le, mul_le_mul_of_nonneg_left hpairHi hc0.le]

theorem primeDensity_log_integral_lower {a b δ ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ)
    (hε : 0 ≤ ε) (hθ : ∀ t ∈ Set.Icc a ((1 + δ) * b), |Chebyshev.theta t - t| ≤ ε * t) :
    (1 - ε) * Real.log (b / a) - 2 * ε * (1 + δ) ≤ ∫ t in a..b, primeDensity δ t / t :=
  (dilated_log_density_bounds Chebyshev.theta_mono ha hab hδ hε hθ).1

theorem primeDensity_log_integral_upper {a b δ ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ)
    (hε : 0 ≤ ε) (hθ : ∀ t ∈ Set.Icc a ((1 + δ) * b), |Chebyshev.theta t - t| ≤ ε * t) :
    (∫ t in a..b, primeDensity δ t / t) ≤ (1 + ε) * Real.log (b / a) + 2 * ε * (1 + δ) :=
  (dilated_log_density_bounds Chebyshev.theta_mono ha hab hδ hε hθ).2


theorem integral_exponential_log_measure (g : ℝ → ℝ) {X : ℝ} (hX : 0 < X) (s t : ℝ) :
    (∫ u in s..t, g (X * Real.exp (-u))) =
      ∫ y in X * Real.exp (-t)..X * Real.exp (-s), g y / y := by
  let f (u : ℝ) := X * Real.exp (-u)
  have hd (u : ℝ) : HasDerivAt f (-(f u)) u := by
    apply (((hasDerivAt_id' u).neg.exp).const_mul X).congr_deriv
    simp [f]
  have hc := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (f := f) (g := fun y => g y / y) (f' := fun u => -(f u)) (a := s) (b := t)
    (show Continuous f by dsimp [f]; fun_prop).continuousOn (fun u _ => hd u)
    (fun u _ => neg_nonpos.mpr (mul_nonneg hX.le (Real.exp_pos _).le))
  change (∫ u in s..t, g (f u)) = ∫ y in f t..f s, g y / y
  rw [intervalIntegral.integral_symm (f s) (f t), ← hc, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u _
  have hfu : f u ≠ 0 := (mul_pos hX (Real.exp_pos _)).ne'
  simp [Function.comp_apply, hfu]

theorem primeDensity_log_scale_lower {X s t δ ε : ℝ} (hX : 0 < X) (hst : s ≤ t)
    (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hθ : ∀ y ∈ Set.Icc (X * Real.exp (-t)) ((1 + δ) * (X * Real.exp (-s))),
      |Chebyshev.theta y - y| ≤ ε * y) :
    (1 - ε) * (t - s) - 2 * ε * (1 + δ) ≤ ∫ u in s..t, primeDensity δ (X * Real.exp (-u)) := by
  rw [integral_exponential_log_measure _ hX]
  have ha := mul_pos hX (Real.exp_pos (-t))
  have hb := mul_pos hX (Real.exp_pos (-s))
  have hab := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hst)) hX.le
  have heq : Real.log ((X * Real.exp (-s)) / (X * Real.exp (-t))) = t - s := by
    rw [Real.log_div hb.ne' ha.ne', Real.log_mul hX.ne' (Real.exp_pos _).ne',
      Real.log_mul hX.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  rw [← heq]
  exact primeDensity_log_integral_lower ha hab hδ hε hθ

end Conjectures.Goldbach.FourFifths

section
open Complex MeasureTheory
open SchoenfeldRH.Explicit
namespace GoldbachEnergy

theorem real_cutoff_perron (a : ℕ → ℂ) {c x : ℝ} (hx : 0 < x) (hc : 2 < c)
    (ha : Summable fun m : ℕ => ‖a m‖ / (m : ℝ) ^ c) :
    ∑' m : ℕ, (if m = 0 then 0 else
        if 1 ≤ x / m then a m * ((1 - x / m : ℝ) : ℂ) else 0) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        LSeries a ((c : ℂ) + t * I) * Kmu c (-1) x t := by
  classical
  have hc0 : 0 < c := by linarith
  have hcline : 1 < c + (-1) := by linarith
  let M (m : ℕ) (t : ℝ) : ℂ := if m = 0 then 0 else a m * Kmu c (-1) (x / m) t
  have hpos {m : ℕ} (hm : m ≠ 0) : 0 < x / m :=
    div_pos hx (by exact_mod_cast Nat.pos_of_ne_zero hm)
  have hMi (m : ℕ) : Integrable (M m) := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [M]
    · simpa [M, hm] using (integrable_Kmu hc0 hcline (hpos hm)).const_mul (a m)
  let J := ∫ t : ℝ, ‖1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + (-1 : ℝ))‖
  have hMs : Summable fun m => ∫ t, ‖M m t‖ := by
    refine (ha.mul_right (x ^ c * J)).congr ?_
    intro m
    by_cases hm : m = 0
    · subst m; simp [M, Real.zero_rpow hc0.ne']
    · simp only [M, ite_eq_right hm, norm_mul, norm_Kmu (hpos hm)]
      simp only [integral_const_mul, Real.div_rpow hx.le (Nat.cast_nonneg m)]
      dsimp [J]
      push_cast
      ring
  have hpt (t : ℝ) : LSeries a ((c : ℂ) + t * I) * Kmu c (-1) x t = ∑' m, M m t := by
    rw [LSeries, ← tsum_mul_right]
    apply tsum_congr
    intro m
    by_cases hm : m = 0
    · subst m; simp [M]
    · simp only [M, ite_eq_right hm, LSeries.term_of_ne_zero hm, Kmu]
      have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hmp : (m : ℂ) ^ ((c : ℂ) + t * I) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hmc]
      rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg m)]
      push_cast
      field_simp
  rw [funext hpt, ← integral_tsum_of_summable_integral_norm hMi hMs, ← tsum_mul_left]
  apply tsum_congr
  intro m
  by_cases hm : m = 0
  · subst m; simp [M]
  simp only [M, ite_eq_right hm, integral_const_mul, integral_Kmu _ _ _ (hpos hm) hc0 hcline]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  split_ifs <;> push_cast <;> simp <;> field_simp

end GoldbachEnergy
namespace GoldbachEnergy
open Complex
open scoped ComplexConjugate

noncomputable def zeroWeight (x : ℝ) (ρ : ℂ) : ℂ :=
  ((x : ℂ) ^ ρ - x) / (ρ * (1 - ρ))

theorem zeroWeight_difference {n b : ℝ} (hn : 0 < n) (hb : 0 < b) {ρ : ℂ}
    (hρ : ρ.re = 1 / 2) :
    (1 + (b : ℂ)) * zeroWeight n ρ - zeroWeight (b * n) ρ -
        b * zeroWeight (n / b) ρ =
      (n : ℂ) ^ ρ * (Complex.normSq (((b : ℂ) ^ ρ - 1) / ρ) : ℝ) := by
  have hr : ρ ≠ 0 := by rintro rfl; norm_num at hρ
  have hc : conj ρ = 1 - ρ := by
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, hρ] <;> norm_num
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hB : (b : ℂ) ^ ρ ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hb0]
  have hs : 1 - ρ ≠ 0 := by rw [← hc]; exact (map_ne_zero _).mpr hr
  have hconj : conj ((b : ℂ) ^ ρ) = (b : ℂ) / ((b : ℂ) ^ ρ) := by
    have h := Complex.cpow_conj (b : ℂ) ρ (by simp [Complex.arg_ofReal_of_nonneg hb.le, Real.pi_ne_zero.symm])
    rw [Complex.conj_ofReal] at h
    rw [← h, hc, Complex.cpow_sub _ _ hb0, Complex.cpow_one]
  simp only [zeroWeight, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.mul_cpow_ofReal_nonneg hb.le hn.le, Complex.div_cpow_ofReal_nonneg hn.le hb.le,
    ← Complex.mul_conj, map_div₀, map_sub, map_one, hconj, hc]
  field_simp
  <;> ring

end GoldbachEnergy


open Complex MeasureTheory Filter Set
open scoped Topology
open SchoenfeldRH.Explicit

namespace GoldbachEnergy

private theorem spectral_line_shift (w t : ℝ) (hw : w ∈ Icc (1 : ℝ) 2) :
    let s : ℂ := 3 + (t : ℂ) * I
    ‖(s - 1) / (w * (s - w))‖ ≤ 2 := by
  let s : ℂ := 3 + (t : ℂ) * I
  have hs : (s - (w : ℂ)).re = 3 - w := by simp [s, Complex.sub_re]
  have hn : 1 ≤ ‖s - (w : ℂ)‖ := by linarith [Complex.re_le_norm (s - (w : ℂ)), hw.2]
  have hwp : 0 < w := lt_of_lt_of_le zero_lt_one hw.1
  have hgap : ‖(w : ℂ) - 1‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hw.1)]
    linarith [hw.2]
  have hnum : ‖s - 1‖ ≤ 2 * ‖s - (w : ℂ)‖ := by
    calc
      _ ≤ ‖s - (w : ℂ)‖ + ‖(w : ℂ) - 1‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (s - (w : ℂ)) ((w : ℂ) - 1)
      _ ≤ _ := by linarith
  change ‖(s - 1) / (w * (s - w))‖ ≤ 2
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwp]
  rw [div_le_iff₀ (mul_pos hwp (by linarith))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hw.1) (norm_nonneg (s - (w : ℂ)))]

private theorem pairK_resonance_bound (x t w : ℝ) (hw : w ∈ Icc (1 : ℝ) 2) :
    ‖pairK x 3 (-1) w t‖ ≤ 2 * ‖pairK x 3 (-1) 1 t‖ := by
  let s : ℂ := 3 + (t : ℂ) * I
  have h1 : s - 1 ≠ 0 := by
    intro h; have hh := congrArg Complex.re h; norm_num [s, Complex.sub_re] at hh
  have h2 : s - (w : ℂ) ≠ 0 := by
    intro h; have hh := congrArg Complex.re h; simp [s, Complex.sub_re] at hh
    linarith [hw.2]
  have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hw.1])
  have hf : pairK x 3 (-1) w t = ((s-1)/(w*(s-w))) * pairK x 3 (-1) 1 t := by
    simp only [pairK, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one]
    change (x : ℂ)^s * (-1 / ((w : ℂ) * (s-w) * (s + -1))) =
      (s - 1)/(w*(s-w)) * ((x : ℂ)^s * (-1 / (1 * (s-1) * (s + -1))))
    rw [← sub_eq_add_neg]
    field_simp
  rw [hf, norm_mul]
  exact mul_le_mul_of_nonneg_right (spectral_line_shift w t hw) (norm_nonneg _)

theorem integral_pairK_at_resonance {x : ℝ} (hx : 1 ≤ x) :
    ∫ t : ℝ, pairK x 3 (-1) 1 t = (2 * Real.pi : ℂ) * (-(x * Real.log x : ℝ) : ℝ) := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  let F (w : ℝ) := pairK x 3 (-1) (w : ℂ)
  have hbox : ∀ᶠ w : ℝ in 𝓝[>] 1, w ∈ Ioo (1 : ℝ) 2 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨K, _, hK⟩ := integral_norm_pairK_le (δ := 1) one_pos
  have hint {w : ℝ} (hw : w ∈ Icc (1 : ℝ) 2) : Integrable (F w) := by
    apply (hK x 3 (-1) hxpos (by norm_num) w _ _).1
    · exact Complex.ofReal_ne_zero.mpr (by linarith [hw.1])
    · simp only [Complex.ofReal_re]
      linarith [hw.2]
  have hcont : ∀ t : ℝ, ContinuousAt (fun w : ℝ => F w t) 1 := by
    intro t
    have hden : ((3 : ℂ) + (t : ℂ) * I - 1) ≠ 0 := by
      intro h; have hh := congrArg Complex.re h; norm_num [Complex.sub_re] at hh
    unfold F pairK
    push_cast
    fun_prop (disch := norm_num [hden, ← sub_eq_add_neg])
  have hL : Tendsto (fun w : ℝ => ∫ t, F w t) (𝓝[>] 1) (𝓝 (∫ t, F 1 t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => 2 * ‖F 1 t‖)
    · filter_upwards [hbox] with w hw using (hint ⟨hw.1.le, hw.2.le⟩).aestronglyMeasurable
    · filter_upwards [hbox] with w hw
      exact Eventually.of_forall fun t => pairK_resonance_bound x t w ⟨hw.1.le, hw.2.le⟩
    · exact (hint (w := 1) ⟨le_rfl, by norm_num⟩).norm.const_mul 2
    · exact Eventually.of_forall fun t => (hcont t).tendsto.mono_left nhdsWithin_le_nhds
  have hder := (Real.hasStrictDerivAt_const_rpow hxpos (1 : ℝ)).hasDerivAt.tendsto_slope
  have hwlim : Tendsto (fun w : ℝ => w) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hq := ((hder.mono_left (nhdsGT_le_nhdsNE 1)).neg.div hwlim one_ne_zero)
  simp only [Real.rpow_one, div_one] at hq
  have hR : Tendsto (fun w : ℝ => pairE x (-1) (w : ℂ)) (𝓝[>] 1)
      (𝓝 (-(x * Real.log x : ℝ) : ℝ)) := by
    apply Tendsto.congr' _ (Complex.continuous_ofReal.continuousAt.tendsto.comp hq)
    filter_upwards [hbox] with w hw
    rw [pairE_ofReal hxpos]
    simp [slope, Real.rpow_one, sub_eq_add_neg, div_eq_mul_inv, mul_comm, mul_left_comm]
    ring
  have hI : (fun w : ℝ => ∫ t, F w t) =ᶠ[𝓝[>] 1]
      fun w => (2 * Real.pi : ℂ) * pairE x (-1) (w : ℂ) := by
    filter_upwards [hbox] with w hw
    apply integral_pairK x 3 (-1) hx (by norm_num) (by norm_num) w
    · simp only [Complex.ofReal_re]; linarith [hw.2]
    · exact Complex.ofReal_ne_zero.mpr (by linarith [hw.1])
    · intro h; have hh := congrArg Complex.re h; simp at hh; linarith [hw.1]
  exact tendsto_nhds_unique hL ((tendsto_const_nhds.mul hR).congr' hI.symm)

end GoldbachEnergy
open Complex MeasureTheory ArithmeticFunction SchoenfeldRH SchoenfeldRH.Explicit
namespace GoldbachEnergy

/- The zero summation and integral interchange below adapt the Schoenfeld RH explicit formula
in RhSchoenfeldPsi for a real cutoff and the resonant exponent. Copyright 2026 Andrew V.
Sutherland, 2024 James Sundstrom, 2025 Stefan Kebekus, and 2026 Matteo Cipollina.
Licensed under the Apache License, Version 2.0, as in the repository LICENSE. -/
theorem real_cutoff_explicit_formula {x : ℝ} (hx1 : 1 ≤ x) :
    Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
        (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x (-1) ρ) ∧
    Summable (fun k : ℕ => pairE x (-1) (trivZero k)) ∧
    (∑' m : ℕ, (if m = 0 then 0 else if 1 ≤ x / m then (Λ m : ℂ) * ((1 - x / m : ℝ) : ℂ) else 0)) =
      (-(x * Real.log x : ℝ) : ℝ) - (Real.log (2 * Real.pi) : ℂ) * ((1 - x : ℝ) : ℂ)
        - (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x (-1) ρ)
        - ∑' k : ℕ, pairE x (-1) (trivZero k) := by
  classical
  have : Countable {ρ : ℂ // riemannXi ρ = 0} := countable_riemannXi_zeros
  let c : ℝ := 3
  let μ : ℝ := -1
  have hc : 0 < c := by norm_num [c]
  have hc1 : 1 ≤ c - 1 := by norm_num [c]
  have hcμ : 1 < c + μ := by norm_num [c, μ]
  have hcμ0 : 0 < c + μ := by norm_num [c, μ]
  have hxpos := zero_lt_one.trans_le hx1
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hne (k : ℕ) : trivZero k + μ ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [trivZero, μ] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨K, hK0, hK⟩ := integral_norm_pairK_le (δ := 1) one_pos
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = K * (x : ℝ) ^ c * |μ| * (1 + |μ - 1|) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hKw : ∀ w : ℂ, w ≠ 0 → w.re ≤ c - 1 →
      Integrable (pairK x c μ w) ∧ ∫ t : ℝ, ‖pairK x c μ w t‖ ≤ M * ‖w‖ ^ (-(3 / 2 : ℝ)) := by
    intro w hw0 hw
    rw [hM]
    exact hK x c μ hxpos hcμ w hw0 hw

  have hρ : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      (ρ : ℂ) ≠ 0 ∧ (ρ : ℂ).re ≤ c - 1 ∧ (ρ : ℂ).re < c ∧ (ρ : ℂ) + μ ≠ 0 := by
    intro ρ
    obtain ⟨h0, h1⟩ := riemannXi_zero_re_mem ρ.2
    refine ⟨riemannXi_zero_ne_zero ρ.2, by linarith, by linarith, ?_⟩
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [show μ = -1 by rfl]
  have hτ : ∀ k : ℕ, trivZero k ≠ 0 ∧ (trivZero k).re ≤ c - 1 ∧ (trivZero k).re < c := by
    intro k
    have hr := trivZero_re k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨trivZero_ne_zero k, ?_, ?_⟩ <;> rw [hr] <;> linarith

  have hF1int : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      Integrable (fun t => (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t) :=
    fun ρ => ((hKw ρ (hρ ρ).1 (hρ ρ).2.1).1).const_mul _
  have hF1norm : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      ∫ t, ‖(analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t‖
        = (analyticOrderNatAt riemannXi ρ : ℝ) * ∫ t, ‖pairK x c μ ρ t‖ := by
    intro ρ
    simp_rw [norm_mul, Complex.norm_natCast]
    exact integral_const_mul _ _
  have hsumH := summable_riemannXi_zeros_rpow (τ := 1 + 1 / 2) (by norm_num)
  have hF1sum : Summable fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      ∫ t, ‖(analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t‖ := by
    refine (hsumH.mul_left M).of_nonneg_of_le
      (fun ρ => integral_nonneg fun t => norm_nonneg _) (fun ρ => ?_)
    rw [hF1norm]
    have h := (hKw ρ (hρ ρ).1 (hρ ρ).2.1).2
    have e : ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)) = 1 / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ) := by
      rw [Real.rpow_neg (norm_nonneg _), one_div]; norm_num
    rw [e] at h
    calc (analyticOrderNatAt riemannXi ρ : ℝ) * ∫ t, ‖pairK x c μ ρ t‖
        ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * (M * (1 / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = M * ((analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) := by ring
  have hS1 := hasSum_integral_of_summable_integral_norm hF1int hF1sum
  have hS1' : HasSum
      (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x μ ρ)
      ((1 / (2 * Real.pi) : ℂ) * ∫ t, ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t) := by
    have := hS1.mul_left (1 / (2 * Real.pi) : ℂ)
    convert this using 1
    funext ρ
    rw [integral_const_mul, integral_pairK x c μ hx1 hc hcμ ρ (hρ ρ).2.2.1 (hρ ρ).1 (hρ ρ).2.2.2]
    field_simp
  have hS1i := SchoenfeldRH.Lemmas.p8.integrable_tsum_of_summable_integral_norm hF1int hF1sum

  have hF2int : ∀ k : ℕ, Integrable (fun t => pairK x c μ (trivZero k) t) :=
    fun k => (hKw _ (hτ k).1 (hτ k).2.1).1
  have hsumk : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    have := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hF2sum : Summable fun k : ℕ => ∫ t, ‖pairK x c μ (trivZero k) t‖ := by
    refine (hsumk.mul_left M).of_nonneg_of_le
      (fun k => integral_nonneg fun t => norm_nonneg _) (fun k => ?_)
    refine (hKw _ (hτ k).1 (hτ k).2.1).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [norm_trivZero]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact Real.rpow_le_rpow_of_nonpos hk (by linarith) (by norm_num)
  have hS2 := hasSum_integral_of_summable_integral_norm hF2int hF2sum
  have hS2' : HasSum (fun k : ℕ => pairE x μ (trivZero k))
      ((1 / (2 * Real.pi) : ℂ) * ∫ t, ∑' k : ℕ, pairK x c μ (trivZero k) t) := by
    have := hS2.mul_left (1 / (2 * Real.pi) : ℂ)
    convert this using 1
    funext k
    rw [integral_pairK x c μ hx1 hc hcμ _ (hτ k).2.2 (hτ k).1 (hne k)]
    field_simp
  have hS2i := SchoenfeldRH.Lemmas.p8.integrable_tsum_of_summable_integral_norm hF2int hF2sum
  refine ⟨hS1'.summable, hS2'.summable, ?_⟩

  have hpt : ∀ t : ℝ, LSeries (fun n => (Λ n : ℂ)) ((c : ℂ) + t * I) *
        ((x : ℂ) ^ ((c : ℂ) + t * I) * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ)))
      = pairK x c μ 1 t - (Real.log (2 * Real.pi) : ℂ) * Kmu c μ x t
        - ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t
        - ∑' k : ℕ, pairK x c μ (trivZero k) t := by
    intro t
    have hre : 1 < ((c : ℂ) + t * I).re := by simp; linarith
    have hG : (x : ℂ) ^ ((c : ℂ) + t * I) * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ))
        = Kmu c μ x t := by
      rfl
    rw [hG, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, neg_div, neg_logDeriv_zeta_eq hre]
    rw [sub_mul, sub_mul, sub_mul, ← tsum_mul_right, ← tsum_mul_right]
    have h1 : (1 / ((c : ℂ) + t * I - 1) + 1 / 1) * Kmu c μ x t = pairK x c μ 1 t :=
      pair_mul_kappa hc hcμ0 (by simp; linarith) one_ne_zero t
    rw [div_one] at h1
    have hρK : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * (1 / ((c : ℂ) + t * I - ρ) + 1 / ρ) * Kmu c μ x t
          = (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t := by
      intro ρ
      rw [mul_assoc]
      exact congrArg _ (pair_mul_kappa hc hcμ0 (hρ ρ).2.2.1 (hρ ρ).1 t)
    have hτK : ∀ k : ℕ, (1 / ((c : ℂ) + t * I - trivZero k) + 1 / trivZero k) * Kmu c μ x t
        = pairK x c μ (trivZero k) t := fun k => pair_mul_kappa hc hcμ0 (hτ k).2.2 (hτ k).1 t
    rw [h1]
    simp only [hρK, hτK]
  have hP := real_cutoff_perron (fun n => (Λ n : ℂ)) (c := c) hxpos (by norm_num [c]) ?_
  swap
  · have := (LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simp; linarith))
    rw [LSeriesSummable, ← summable_norm_iff] at this
    refine this.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · subst hn; simp
    · simp
  change _ = _ * ∫ t : ℝ, LSeries (fun n => (Λ n : ℂ)) ((c : ℂ) + t * I) * ((x : ℂ) ^ ((c : ℂ) + t * I) * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ))) at hP
  simp only [hpt] at hP
  have hA : Integrable (pairK x c μ 1) := (hKw 1 one_ne_zero (by simp; linarith)).1
  have hB : Integrable (fun t => (Real.log (2 * Real.pi) : ℂ) * Kmu c μ x t) :=
    (integrable_Kmu hc hcμ hxpos).const_mul _
  have hAB : Integrable (fun t => pairK x c μ 1 t - (Real.log (2 * Real.pi) : ℂ) * Kmu c μ x t) :=
    hA.sub hB
  have hABC : Integrable (fun t => pairK x c μ 1 t - (Real.log (2 * Real.pi) : ℂ) * Kmu c μ x t
      - ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t) :=
    hAB.sub hS1i
  rw [integral_sub hABC hS2i, integral_sub hAB hS1i,
    integral_sub hA hB, integral_const_mul, integral_Kmu _ _ _ hxpos hc hcμ,
    integral_pairK_at_resonance hx1] at hP
  simp only [hx1, ↓reduceIte] at hP
  rw [hS1'.tsum_eq, hS2'.tsum_eq]
  rw [hP]
  simp only [μ, neg_neg, Real.rpow_one]
  field_simp

end GoldbachEnergy

namespace GoldbachEnergy
open Complex
open scoped ComplexConjugate

noncomputable def isolatedWeight (m : ℕ) (x : ℝ) : ℝ :=
  if 0 < m ∧ (m : ℝ) < x then 1 - x / m else 0

theorem isolatedWeight_difference (m n : ℕ) {b : ℝ} (hn : 0 < n) (hb : 1 < b)
    (hshort : (b - 1) * n < 1) :
    (1 + b) * isolatedWeight m n - isolatedWeight m (b * n) -
        b * isolatedWeight m (n / b) = if m = n then b - 1 else 0 := by
  have hb0 : 0 < b := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnb : (n : ℝ) < b * n := by nlinarith [mul_pos (sub_pos.mpr hb) hn0]
  have hdiv : (n : ℝ) / b < n := (div_lt_iff₀ hb0).mpr (by linarith)
  have hu : b * n < n + 1 := by linarith
  have hl : (n : ℝ) - 1 < n / b := by rw [lt_div_iff₀ hb0]; nlinarith only [hshort,hb]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [isolatedWeight, Nat.ne_of_lt hn]
  have hm0 := Nat.pos_of_ne_zero hm
  rcases lt_trichotomy m n with h | rfl | h
  · have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt h)
    have hm1 : (m : ℝ) < n := by linarith
    have hm2 : (m : ℝ) < b * n := hm1.trans hnb
    have hm3 : (m : ℝ) < n / b := by linarith
    simp [isolatedWeight, hm0, hm1, hm2, hm3, h.ne]
    field_simp
    <;> ring
  · simp [isolatedWeight, hm0, hnb, not_lt_of_ge hdiv.le, hb0.ne', hn0.ne']
  · have hnm : (n : ℝ) + 1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt h)
    have hm1 : ¬ (m : ℝ) < n := by linarith
    have hm2 : ¬ (m : ℝ) < b * n := by linarith
    have hm3 : ¬ (m : ℝ) < n / b := by linarith
    simp [isolatedWeight, hm1, hm2, hm3, h.ne']

theorem isolated_weighted_sum (S : Finset ℕ) (w : ℕ → ℝ) {n : ℕ} (hnS : n ∈ S)
    {b : ℝ} (hn : 0 < n) (hb : 1 < b) (hshort : (b - 1) * n < 1) :
    let F := fun (x : ℝ) => ∑ m ∈ S, w m * isolatedWeight m x
    (1 + b) * F n - F (b * n) - b * F (n / b) = (b - 1) * w n := by
  dsimp only
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ m ∈ S, w m * (if m = n then b - 1 else 0) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [← isolatedWeight_difference m n hn hb hshort]
      ring
    _ = _ := by simp [mul_ite, hnS, mul_comm]

theorem pole_weight_difference {n b : ℝ} (hn : 0 < n) (hb : 0 < b) :
    (1 + b) * (-(n * Real.log n)) - (-(b * n * Real.log (b * n))) -
        b * (-(n / b * Real.log (n / b))) = (b - 1) * n * Real.log b := by
  rw [Real.log_mul hb.ne' hn.ne', Real.log_div hn.ne' hb.ne']
  field_simp
  <;> ring

end GoldbachEnergy

open Complex MeasureTheory ArithmeticFunction SchoenfeldRH SchoenfeldRH.Explicit
namespace GoldbachEnergy

noncomputable def primeWeight (x : ℝ) : ℂ :=
  ∑' m : ℕ, if m = 0 then 0 else if 1 ≤ x / m then (Λ m : ℂ) * ((1 - x / m : ℝ) : ℂ) else 0

theorem primeWeight_eq_sum {n : ℕ} {x : ℝ} (hx : x < (n : ℝ) + 1) :
    primeWeight x = ((∑ m ∈ Finset.Icc 1 n, (Λ m : ℝ) * isolatedWeight m x : ℝ) : ℂ) := by
  classical
  have hterm (m : ℕ) : (if m = 0 then (0 : ℂ) else if 1 ≤ x / m then
      (Λ m : ℂ) * ((1 - x / m : ℝ) : ℂ) else 0) = ((Λ m * isolatedWeight m x : ℝ) : ℂ) := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    rcases lt_trichotomy (m : ℝ) x with h | h | h
    · simp [isolatedWeight, hm, Nat.pos_of_ne_zero hm, h, (one_le_div hmpos).mpr h.le]
    · subst x
      simp [isolatedWeight, hm, hmpos.ne']
    · simp [isolatedWeight, hm, h.not_gt, (one_le_div hmpos).not.mpr h.not_ge]
  unfold primeWeight
  simp only [hterm, Complex.ofReal_sum]
  apply tsum_eq_sum
  intro m hm
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hmn : n < m := by
    by_contra! h
    exact hm (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, h⟩)
  have hnx : (n : ℝ) + 1 ≤ m := by exact_mod_cast hmn
  simp [isolatedWeight, not_lt_of_ge (hx.le.trans hnx)]

noncomputable def multiplicativeDiff (b n : ℝ) (f : ℝ → ℂ) : ℂ :=
  (1 + (b : ℂ)) * f n - f (b * n) - b * f (n / b)

theorem primeWeight_diff {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 1 < b)
    (hshort : (b - 1) * n < 1) :
    multiplicativeDiff b n primeWeight = ((b - 1) : ℝ) * (Λ n : ℂ) := by
  have hb0 := zero_lt_one.trans hb
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hbu : b * n < n + 1 := by linarith
  have hnl : (n : ℝ) / b < n + 1 := by
    rw [div_lt_iff₀ hb0]
    nlinarith [mul_pos hnpos (sub_pos.mpr hb)]
  have hF := isolated_weighted_sum (Finset.Icc 1 n) Λ
    (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hn hb hshort
  unfold multiplicativeDiff
  rw [primeWeight_eq_sum (show (n : ℝ) < n + 1 by linarith), primeWeight_eq_sum hbu, primeWeight_eq_sum hnl]
  exact_mod_cast hF

private theorem diff_tsum {ι : Type*} (f : ℝ → ι → ℂ) {n b : ℝ}
    (h0 : Summable (f n)) (h1 : Summable (f (b*n))) (h2 : Summable (f (n/b))) :
    multiplicativeDiff b n (fun x => ∑' i, f x i) =
      ∑' i, multiplicativeDiff b n (fun x => f x i) := by
  unfold multiplicativeDiff
  rw [(h0.mul_left (1+(b:ℂ)) |>.sub h1).tsum_sub (h2.mul_left (b:ℂ)),
    (h0.mul_left (1+(b:ℂ))).tsum_sub h1, tsum_mul_left, tsum_mul_left]

private theorem pairE_resonance_zero (x : ℝ) (ρ : ℂ) : pairE x (-1) ρ = zeroWeight x ρ := by
  simp only [zeroWeight, pairE, Complex.ofReal_neg, Complex.ofReal_one, neg_neg, cpow_one]
  rw [show ρ + -1 = -(1-ρ) by ring, mul_neg, div_neg]
  ring

theorem exact_prime_spectral_difference (hRH : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n)
    {b : ℝ} (hb : 1 < b) (hshort : (b - 1) * n < 1) :
    (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) *
      ((n : ℂ) ^ (ρ : ℂ) * (Complex.normSq (((b : ℂ) ^ (ρ : ℂ) - 1) / ρ) : ℝ))) =
    ((b - 1) * (n : ℝ) * Real.log b : ℝ) - ((b - 1 : ℝ) : ℂ) * (Λ n : ℂ) -
      ∑' k : ℕ, multiplicativeDiff b n (fun x => pairE x (-1) (trivZero k)) := by
  classical
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hb0 := zero_lt_one.trans hb
  have hbn : b < 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hnr)]
  let Z (x : ℝ) (ρ : {ρ : ℂ // riemannXi ρ = 0}) := (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x (-1) ρ
  let T (x : ℝ) (k : ℕ) := pairE x (-1) (trivZero k)
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hhi : 1 ≤ b * (n : ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) hnp.le]
  have hlo : 1 ≤ (n : ℝ)/b := by rw [one_le_div hb0]; linarith
  have h0 := real_cutoff_explicit_formula hn1
  have h1 := real_cutoff_explicit_formula hhi
  have h2 := real_cutoff_explicit_formula hlo
  have hZ := diff_tsum Z h0.1 h1.1 h2.1
  have hT := diff_tsum T h0.2.1 h1.2.1 h2.2.1
  have hterms (ρ : {ρ : ℂ // riemannXi ρ = 0}) :
      multiplicativeDiff b n (fun x => Z x ρ) = (analyticOrderNatAt riemannXi ρ : ℂ) *
        ((n : ℂ)^(ρ : ℂ) * (Complex.normSq (((b : ℂ)^(ρ : ℂ) - 1)/ρ) : ℝ)) := by
    have he := zeroWeight_difference (ρ := ρ) hnp hb0 (riemannXi_zero_re_of_RH hRH ρ.2)
    rw [Complex.ofReal_natCast] at he
    rw [← he]
    simp only [multiplicativeDiff, Z, pairE_resonance_zero]
    ring
  rw [← funext hterms, ← hZ, ← hT]
  have hN := primeWeight_diff (n := n) (by omega) hb hshort
  have hP := congrArg (fun q : ℝ => (q : ℂ)) (pole_weight_difference hnp hb0)
  push_cast at hP
  unfold multiplicativeDiff at hN ⊢
  have ha : (1 + (b : ℂ)) * (1 - (n : ℂ)) - (1 - (b : ℂ) * (n : ℂ)) -
      (b : ℂ) * (1 - (n : ℂ)/(b : ℂ)) = 0 := by
    have hbN : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
    field_simp
    ring
  have hx0 : primeWeight n = _ := h0.2.2
  have hx1 : primeWeight (b*(n:ℝ)) = _ := h1.2.2
  have hx2 : primeWeight ((n:ℝ)/b) = _ := h2.2.2
  rw [hx0, hx1, hx2] at hN
  push_cast at hN ⊢
  dsimp only [Z, T]
  linear_combination (norm := ring1) -hN + hP - (Real.log (2 * Real.pi) : ℂ) * ha

end GoldbachEnergy

open Complex ArithmeticFunction SchoenfeldRH SchoenfeldRH.Explicit
namespace GoldbachEnergy

noncomputable def trivialCorrection (n b : ℝ) (m : ℕ) : ℝ :=
  ((b ^ m - 1) * (b - (b ^ m)⁻¹)) / (n ^ m * m * (1 + m))

private theorem trivialWeight_real (x : ℝ) (m : ℕ) (hm : 0 < m) :
    pairE x (-1) (-(m : ℂ)) = (((x - (x ^ m)⁻¹) / ((m : ℝ)*(1+m)) : ℝ) : ℂ) := by
  rw [pairE_resonance_zero]
  simp only [zeroWeight, cpow_neg, cpow_natCast, sub_neg_eq_add]
  push_cast
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm1 : 1 + (m : ℂ) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
  field_simp
  ring

private theorem diff_trivial_at {n b : ℝ} (hn : 0 < n) (hb : 0 < b) (m : ℕ) (hm : 0 < m) :
    multiplicativeDiff b n (fun x => pairE x (-1) (-(m : ℂ))) = (trivialCorrection n b m : ℝ) := by
  simp only [multiplicativeDiff, trivialWeight_real _ _ hm, trivialCorrection, mul_pow, div_pow]
  push_cast
  have hnc : (n : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn.ne'
  have hbc : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmc1 : 1 + (m : ℂ) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
  field_simp
  ring

private theorem pow_deviation {b : ℝ} (hb : 1 ≤ b) (m : ℕ) :
    b ^ m - 1 ≤ (m : ℝ) * (b - 1) * b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc := mul_le_mul_of_nonneg_right ih (zero_le_one.trans hb)
    have hpos := one_le_pow₀ hb (n := m+1)
    have hlast := mul_le_mul_of_nonneg_left hpos (sub_nonneg.mpr hb)
    rw [pow_succ] at hlast ⊢
    push_cast
    linarith

theorem trivialCorrection_bounds {n b : ℝ} (hn : 0 < n) (hb : 1 ≤ b) {m : ℕ} (hm : 0 < m) :
    0 ≤ trivialCorrection n b m ∧ trivialCorrection n b m ≤ (b-1)^2 * (b/n)^m := by
  have hb0 := zero_lt_one.trans_le hb
  have hB := pow_pos hb0 m
  have hN := pow_pos hn m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hP := one_le_pow₀ hb (n := m)
  have hI : (b^m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP
  have h1 := pow_deviation hb m
  have h2 : b - (b^m)⁻¹ ≤ (1+m)*(b-1) := by
    have h' := (div_le_iff₀ hB).mpr h1
    rw [sub_div, div_self hB.ne', one_div] at h'
    linarith only [h']
  have hprod := mul_le_mul h1 h2 (sub_nonneg.mpr (hI.trans hb))
    (mul_nonneg (mul_nonneg hm'.le (sub_nonneg.mpr hb)) hB.le)
  unfold trivialCorrection
  refine ⟨by positivity [(sub_nonneg.mpr hP), (sub_nonneg.mpr (hI.trans hb))], ?_⟩
  rw [div_le_iff₀ (by positivity), div_pow]
  calc
    _ ≤ _ := hprod
    _ = _ := by field_simp

theorem trivialZero_total {n b : ℝ} (hn : 2 ≤ n) (hb : 1 ≤ b) (hup : b ≤ 101 / 100) :
    ∃ t : ℝ, (∑' k : ℕ, multiplicativeDiff b n (fun x => pairE x (-1) (trivZero k))) = (t : ℂ) ∧
      0 ≤ t ∧ t ≤ (b - 1)^2 := by
  have hn0 : 0 < n := by linarith
  have hb0 := zero_lt_one.trans_le hb
  let r := (b/n)^2
  have r0 : 0 ≤ r := sq_nonneg _
  have hr : r ≤ 1/2 := by
    have hratio : b/n ≤ (2/3 : ℝ) := (div_le_iff₀ hn0).mpr (by linarith)
    have hratio' : 0 ≤ b/n := div_nonneg hb0.le hn0.le
    dsimp [r]
    nlinarith [sq_le_sq' (by linarith : -(2/3 : ℝ) ≤ b/n) hratio]
  have hr1 : r < 1 := by linarith
  let D (k : ℕ) := trivialCorrection n b (2*(k+1))
  have hD (k : ℕ) : 0 ≤ D k ∧ D k ≤ (b-1)^2 * r * r^k := by
    have h := trivialCorrection_bounds hn0 hb (m := 2*(k+1)) (by omega)
    refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [pow_mul, pow_succ]
    dsimp only [r]
    ring
  have hmaj := (summable_geometric_of_lt_one r0 hr1).mul_left ((b-1)^2*r)
  have hsum : Summable D := hmaj.of_nonneg_of_le (fun k => (hD k).1) (fun k => (hD k).2)
  refine ⟨∑' k, D k, ?_, tsum_nonneg (fun k => (hD k).1), ?_⟩
  · rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro k
    have he : trivZero k = -((2*(k+1) : ℕ) : ℂ) := by simp [trivZero]
    rw [he]
    exact diff_trivial_at hn0 hb0 _ (by omega)
  · calc
      _ ≤ ∑' k : ℕ, (b-1)^2*r*r^k := hsum.tsum_le_tsum (fun k => (hD k).2) hmaj
      _ = (b-1)^2*r / (1-r) := by rw [tsum_mul_left, tsum_geometric_of_lt_one r0 hr1, div_eq_mul_inv]
      _ ≤ _ := by
        rw [div_le_iff₀ (sub_pos.mpr hr1)]
        nlinarith [mul_nonneg (sq_nonneg (b-1)) (show 0 ≤ 1 - 2*r by linarith)]

end GoldbachEnergy

open Complex ArithmeticFunction SchoenfeldRH SchoenfeldRH.Explicit
namespace GoldbachEnergy

private theorem real_positive_cpow_re {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hr : ρ.re = 1/2) :
    ((x : ℂ)^ρ).re = Real.sqrt x * Real.cos (ρ.im * Real.log x) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, hr]
  rw [show Real.log x * (1/2) = Real.log x / 2 by ring, Real.exp_half, Real.exp_log hx,
    mul_comm ρ.im]

theorem prime_spectral_error (hRH : RiemannHypothesis) {n : ℕ} (hn : 2 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hcap : δ ≤ 1/100) (hshort : δ * n < 1) :
    ∃ E : ℝ,
      (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℝ) *
        Complex.normSq ((((1+δ : ℝ) : ℂ) ^ (ρ : ℂ) - 1) / ρ) * Real.cos ((ρ : ℂ).im * Real.log n))
        = -(δ * Λ n / Real.sqrt n) + E ∧
      |E| ≤ δ ^ 2 * (Real.sqrt n + 1 / Real.sqrt n) := by
  classical
  let b := 1 + δ
  have hb : 1 < b := by dsimp [b]; linarith
  have hb0 := zero_lt_one.trans hb
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hcap' : b ≤ 101 / 100 := by dsimp [b]; linarith
  have hlow : 1 ≤ (n : ℝ)/b := by rw [one_le_div hb0]; linarith
  have hhigh : 1 ≤ b * (n : ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) hnp.le]
  have hδb : b - 1 = δ := by dsimp [b]; ring
  have hsrc := exact_prime_spectral_difference hRH hn hb (by rwa [hδb])
  obtain ⟨t, ht, ht0, htb⟩ := trivialZero_total (n := (n : ℝ)) hnr hb.le hcap'
  rw [ht] at hsrc
  let A (ρ : {ρ : ℂ // riemannXi ρ = 0}) := (analyticOrderNatAt riemannXi ρ : ℂ) *
    ((n : ℂ) ^ (ρ : ℂ) * (Complex.normSq (((b : ℂ) ^ (ρ : ℂ) - 1) / ρ) : ℝ))
  let W (ρ : {ρ : ℂ // riemannXi ρ = 0}) := (analyticOrderNatAt riemannXi ρ : ℝ) *
    Complex.normSq (((b : ℂ) ^ (ρ : ℂ) - 1) / ρ) * Real.cos ((ρ : ℂ).im * Real.log n)
  have hs : Summable A := by
    have h0 := (real_cutoff_explicit_formula hn1).1.mul_left (1+(b:ℂ))
    have h1 := (real_cutoff_explicit_formula hhigh).1
    have h2 := (real_cutoff_explicit_formula hlow).1.mul_left (b:ℂ)
    have h := (h0.sub h1).sub h2
    apply h.congr
    intro ρ
    have he := zeroWeight_difference (ρ := ρ) hnp hb0 (riemannXi_zero_re_of_RH hRH ρ.2)
    rw [Complex.ofReal_natCast] at he
    simp only [A, ← he, pairE_resonance_zero]
    ring
  have ha (ρ : {ρ : ℂ // riemannXi ρ = 0}) : (A ρ).re = Real.sqrt n * W ρ := by
    have hr := real_positive_cpow_re hnp (riemannXi_zero_re_of_RH hRH ρ.2)
    rw [Complex.ofReal_natCast] at hr
    simp only [A, W, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
      Complex.ofReal_im, hr, mul_zero, zero_mul, sub_zero]
    ring
  change (∑' ρ, A ρ) = _ at hsrc
  have hh := congrArg Complex.re hsrc
  rw [Complex.re_tsum hs, funext ha, tsum_mul_left] at hh
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hh
  have hr := Real.sqrt_pos.mpr hnp
  have hsq := Real.sq_sqrt hnp.le
  refine ⟨δ * Real.sqrt n * Real.log b - t / Real.sqrt n, ?_, ?_⟩
  · change (∑' ρ, W ρ) = _
    rw [hδb] at hh
    field_simp
    linear_combination hh - δ * Real.log b * hsq
  · have hL : Real.log b ≤ δ := by rw [← hδb]; exact Real.log_le_sub_one_of_pos hb0
    have hp := mul_le_mul_of_nonneg_left hL (mul_nonneg hδ.le hr.le)
    have hq := div_le_div_of_nonneg_right (htb.trans_eq (by rw [hδb])) hr.le
    have hlog := Real.log_nonneg hb.le
    have zp : 0 ≤ δ * Real.sqrt (n : ℝ) * Real.log b := by positivity
    have zq : 0 ≤ t / Real.sqrt (n : ℝ) := by positivity
    calc
      _ ≤ |δ * Real.sqrt n * Real.log b| + |t / Real.sqrt n| := abs_sub _ _
      _ = δ * Real.sqrt n * Real.log b + t / Real.sqrt n := by rw [abs_of_nonneg zp, abs_of_nonneg zq]
      _ ≤ δ^2*Real.sqrt n + δ^2/Real.sqrt n := add_le_add (hp.trans_eq (by ring)) hq
      _ = _ := by ring

end GoldbachEnergy


open Complex ArithmeticFunction MeasureTheory Filter Set SchoenfeldRH SchoenfeldRH.Explicit
open scoped Topology
namespace GoldbachEnergy

noncomputable def slopeWindow (ε x : ℝ) (F : ℝ → ℂ) : ℂ :=
  ((1+(ε : ℂ))*F x - F ((1+ε)*x)) / ε

private theorem isolatedWeight_at_or_above {m : ℕ} (hm : 0 < m) {y : ℝ} (hy : (m : ℝ) ≤ y) :
    isolatedWeight m y = 1-y/m := by
  rcases hy.eq_or_lt with he | h
  · subst y
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [isolatedWeight, hm0]
  · simp [isolatedWeight, hm, h]

theorem slopeWindow_primeWeight_eq_psi {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε)
    (hgap : (1+ε)*x < (⌊x⌋₊ : ℝ)+1) :
    slopeWindow ε x primeWeight = (Chebyshev.psi x : ℂ) := by
  let S := Finset.Icc 1 ⌊x⌋₊
  have hx' := Nat.lt_floor_add_one x
  have hxx : x ≤ (1+ε)*x := by nlinarith [mul_nonneg hε.le hx.le]
  have hpsi : Chebyshev.psi x = ∑ m ∈ S, Λ m := by
    unfold Chebyshev.psi
    congr 1
  have hF : (1+ε)*(∑ m ∈ S, (Λ m : ℝ)*isolatedWeight m x) -
      (∑ m ∈ S, (Λ m : ℝ)*isolatedWeight m ((1+ε)*x)) = ε*Chebyshev.psi x := by
    rw [hpsi, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨hm1, hml⟩ := Finset.mem_Icc.mp hm
    have hmpos : 0 < m := hm1
    have hmx : (m : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hml
    rw [isolatedWeight_at_or_above hmpos hmx, isolatedWeight_at_or_above hmpos (hmx.trans hxx)]
    ring
  unfold slopeWindow
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hε.ne'), primeWeight_eq_sum hx', primeWeight_eq_sum hgap]
  rw [mul_comm (Chebyshev.psi x : ℂ)]
  exact_mod_cast hF

theorem eventually_slopeWindow_eq_psi {x : ℝ} (hx : 0 < x) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, slopeWindow ε x primeWeight = (Chebyshev.psi x : ℂ) := by
  let h := ((⌊x⌋₊ : ℝ) + 1 - x)/x
  have hp : 0 < h := div_pos (sub_pos.mpr (Nat.lt_floor_add_one x)) hx
  filter_upwards [Ioo_mem_nhdsGT hp] with ε hε
  apply slopeWindow_primeWeight_eq_psi hx hε.1
  have hu := (lt_div_iff₀ hx).mp hε.2
  linarith

noncomputable def slopeMultiplier (ε : ℝ) (ρ : ℂ) : ℂ :=
  let b : ℂ := (1+ε : ℝ)
  (b - b ^ ρ) / ((ε : ℂ) * (1-ρ))

theorem slopeMultiplier_bound_of_re {ε : ℝ} (hε : 0 < ε) {ρ : ℂ} (hρ : ρ.re ≤ 2)
    (hρne : ρ ≠ 1) :
    ‖slopeMultiplier ε ρ‖ ≤ 1+ε := by
  let b := 1+ε
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hb0 := zero_lt_one.trans_le hb
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
  have hρ1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρne
  have hE : (ρ-2)+1 = ρ-1 := by ring
  have hI : (∫ u : ℝ in 1..b, (u : ℂ)^(ρ-2)) = ((b : ℂ)^(ρ-1) - 1)/(ρ-1) := by
    rw [integral_cpow (.inr ⟨by intro h; exact hρ1 (by linear_combination h),
      notMem_uIcc_of_lt zero_lt_one hb0⟩), hE]
    norm_num
  have hbound : ‖∫ u : ℝ in 1..b, (u : ℂ)^(ρ-2)‖ ≤ b-1 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := b)
      (C := (1 : ℝ)) (f := fun u : ℝ => (u : ℂ)^(ρ-2)) ?_
    · simpa [abs_of_nonneg (sub_nonneg.mpr hb)] using hh
    · intro u hu
      rw [uIoc_of_le hb] at hu
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu.1)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hu.1.le (by simp [Complex.sub_re]; linarith)
  have hid : slopeMultiplier ε ρ = (b/ε : ℝ) * (∫ u : ℝ in 1..b, (u : ℂ) ^ (ρ-2)) := by
    have he : 1-ρ ≠ 0 := by intro hz; exact hρ1 (by linear_combination -hz)
    have heps : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    rw [hI, cpow_sub _ _ hbC, cpow_one, Complex.ofReal_div]
    change ((b : ℂ) - b ^ ρ) / ((ε : ℂ)*(1-ρ)) = _
    field_simp
    ring
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hb0 hε)]
  calc
    _ ≤ b/ε * (b-1) := mul_le_mul_of_nonneg_left hbound (div_pos hb0 hε).le
    _ = _ := by dsimp [b]; field_simp; ring

theorem slopeMultiplier_bound {ε : ℝ} (hε : 0 < ε) {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖slopeMultiplier ε ρ‖ ≤ 1+ε := by
  apply slopeMultiplier_bound_of_re hε (by linarith)
  rintro rfl
  norm_num at hρ

theorem slopeWindow_zeroWeight {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) (ρ : ℂ) :
    slopeWindow ε x (fun y => zeroWeight y ρ) =
      ((x : ℂ)^ρ / ρ) * slopeMultiplier ε ρ := by
  have hb : 0 ≤ 1+ε := by linarith
  simp only [slopeWindow, zeroWeight, slopeMultiplier, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hb hx.le]
  simp only [Complex.ofReal_add, Complex.ofReal_one, div_eq_mul_inv, mul_inv_rev]
  ring

end GoldbachEnergy
open Complex ArithmeticFunction MeasureTheory Filter Set SchoenfeldRH SchoenfeldRH.Explicit
open scoped Topology
namespace GoldbachEnergy

private theorem pairE_eq_zeroWeight_slope (x : ℝ) (ρ : ℂ) : pairE x (-1) ρ = zeroWeight x ρ := by
  simp only [zeroWeight, pairE, Complex.ofReal_neg, Complex.ofReal_one, neg_neg, cpow_one]
  rw [show ρ + -1 = -(1-ρ) by ring, mul_neg, div_neg]
  ring

private theorem slopeWindow_tsum {ι : Type*} (f : ℝ → ι → ℂ) {x ε : ℝ}
    (h : Summable (f x)) (h' : Summable (f ((1+ε)*x))) :
    Summable (fun i => slopeWindow ε x (fun y => f y i)) ∧
    slopeWindow ε x (fun y => ∑' i, f y i) = ∑' i, slopeWindow ε x (fun y => f y i) := by
  unfold slopeWindow
  refine ⟨((h.mul_left (1+(ε:ℂ))).sub h').mul_right ((ε:ℂ)⁻¹), ?_⟩
  simp only [div_eq_mul_inv, tsum_mul_right, (h.mul_left (1+(ε:ℂ))).tsum_sub h', tsum_mul_left]

noncomputable def smoothZero (ε x : ℝ) (ρ : {ρ : ℂ // riemannXi ρ = 0}) : ℂ :=
  (analyticOrderNatAt riemannXi ρ : ℂ) * (((x : ℂ) ^ (ρ : ℂ) / ρ) * slopeMultiplier ε ρ)

noncomputable def smoothTrivial (ε x : ℝ) (k : ℕ) : ℂ :=
  (((x : ℂ) ^ (trivZero k) / trivZero k) * slopeMultiplier ε (trivZero k))

theorem regularized_explicit_psi {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Summable (smoothZero ε x) ∧ Summable (smoothTrivial ε x) ∧
    slopeWindow ε x primeWeight =
      (((1+ε)*Real.log (1+ε)/ε*x : ℝ) : ℂ) - (Real.log (2*Real.pi) : ℂ)
        - (∑' ρ, smoothZero ε x ρ) - ∑' k, smoothTrivial ε x k := by
  let b := 1+ε
  have hb : 1 < b := by dsimp [b]; linarith
  have hb0 := zero_lt_one.trans hb
  have hx0 := zero_lt_one.trans_le hx
  have hbx : 1 ≤ b*x := hx.trans (by nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hb.le)])
  have he0 := real_cutoff_explicit_formula hx
  have he1 := real_cutoff_explicit_formula hbx
  let Z (y : ℝ) (ρ : {ρ : ℂ // riemannXi ρ = 0}) := (analyticOrderNatAt riemannXi ρ : ℂ) * pairE y (-1) ρ
  let T (y : ℝ) (k : ℕ) := pairE y (-1) (trivZero k)
  obtain ⟨hzs, hZ⟩ := slopeWindow_tsum Z (ε := ε) he0.1 he1.1
  obtain ⟨hts, hT⟩ := slopeWindow_tsum T (ε := ε) he0.2.1 he1.2.1
  have hz (ρ : {ρ : ℂ // riemannXi ρ = 0}) :
      slopeWindow ε x (fun y => Z y ρ) = smoothZero ε x ρ := by
    rw [smoothZero, ← slopeWindow_zeroWeight hx0 hε]
    simp only [slopeWindow, Z, pairE_eq_zeroWeight_slope]
    ring
  have ht (k : ℕ) : slopeWindow ε x (fun y => T y k) = smoothTrivial ε x k := by
    rw [smoothTrivial, ← slopeWindow_zeroWeight hx0 hε]
    simp only [slopeWindow, T, pairE_eq_zeroWeight_slope]
  refine ⟨hzs.congr hz, hts.congr ht, ?_⟩
  rw [← funext hz, ← funext ht, ← hZ, ← hT]
  have hpx : primeWeight x = _ := he0.2.2
  have hp' : primeWeight (b*x) = _ := he1.2.2
  unfold slopeWindow
  rw [hpx, hp']
  dsimp only [Z, T, b]
  rw [Real.log_mul hb0.ne' hx0.ne']
  push_cast
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  field_simp
  ring

noncomputable def incrementZero (ε δ y : ℝ) (ρ : {ρ : ℂ // riemannXi ρ = 0}) : ℂ :=
  (analyticOrderNatAt riemannXi ρ : ℂ) * ((y : ℂ) ^ (ρ : ℂ) *
    (((((1+δ : ℝ) : ℂ) ^ (ρ : ℂ) - 1)/ρ) * slopeMultiplier ε ρ))

theorem eventually_psi_increment_formula {y δ : ℝ} (hy : 1 ≤ y) (hδ : 0 ≤ δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Summable (incrementZero ε δ y) ∧
      Summable (fun k => smoothTrivial ε ((1+δ)*y) k - smoothTrivial ε y k) ∧
      ((Chebyshev.psi ((1+δ)*y) - Chebyshev.psi y : ℝ) : ℂ) =
        (((1+ε)*Real.log (1+ε)/ε * (δ*y) : ℝ) : ℂ)
        - (∑' ρ, incrementZero ε δ y ρ)
        - ∑' k, (smoothTrivial ε ((1+δ)*y) k - smoothTrivial ε y k) := by
  have hy0 := zero_lt_one.trans_le hy
  have hc : 0 ≤ 1+δ := by linarith
  have hz : 1 ≤ (1+δ)*y := by nlinarith [mul_nonneg hδ hy0.le]
  filter_upwards [self_mem_nhdsWithin, eventually_slopeWindow_eq_psi hy0,
    eventually_slopeWindow_eq_psi (zero_lt_one.trans_le hz)] with ε hε hyψ hzψ
  have hyf := regularized_explicit_psi hy hε
  have hzf := regularized_explicit_psi hz hε
  have hterm (ρ : {ρ : ℂ // riemannXi ρ = 0}) :
      smoothZero ε ((1+δ)*y) ρ - smoothZero ε y ρ = incrementZero ε δ y ρ := by
    simp only [smoothZero, incrementZero, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc hy0.le]
    ring
  refine ⟨(hzf.1.sub hyf.1).congr hterm, hzf.2.1.sub hyf.2.1, ?_⟩
  rw [← funext hterm, hzf.1.tsum_sub hyf.1, hzf.2.1.tsum_sub hyf.2.1, Complex.ofReal_sub,
    ← hyψ, ← hzψ, hyf.2.2, hzf.2.2]
  push_cast
  ring

end GoldbachEnergy

open Complex ArithmeticFunction MeasureTheory Filter Set SchoenfeldRH SchoenfeldRH.Explicit
open scoped Topology
namespace GoldbachEnergy

private theorem incrementMultiplier_bound {δ : ℝ} (hδ : 0 ≤ δ) {ρ : ℂ} (hρ : ρ.re ≤ 1)
    (h0 : ρ ≠ 0) : ‖((((1+δ : ℝ) : ℂ)^ρ) - 1) / ρ‖ ≤ δ := by
  let c := 1+δ
  have hc : 1 ≤ c := by dsimp [c]; linarith
  have hc0 := zero_lt_one.trans_le hc
  have hI : (∫ u : ℝ in 1..c, (u : ℂ)^(ρ-1)) = ((c : ℂ)^ρ-1)/ρ := by
    rw [integral_cpow (.inr ⟨by intro h; exact h0 (by linear_combination h),
      notMem_uIcc_of_lt zero_lt_one hc0⟩)]
    simp
  change ‖((c : ℂ)^ρ-1)/ρ‖ ≤ δ
  rw [← hI]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := c)
    (C := (1 : ℝ)) (f := fun u : ℝ => (u : ℂ)^(ρ-1)) ?_
  · simpa [c, abs_of_nonneg hδ] using h
  · intro u hu
    rw [uIoc_of_le hc] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu.1)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hu.1.le (by simp [Complex.sub_re]; linarith)

theorem smoothTrivial_increment_bound {ε δ y : ℝ} (hy : 1 < y) (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ‖∑' k, (smoothTrivial ε ((1+δ)*y) k - smoothTrivial ε y k)‖ ≤ (1+ε)*δ/(y^2-1) := by
  have hy0 := zero_lt_one.trans hy
  have hc : 0 ≤ 1+δ := by linarith
  let r := (y^2)⁻¹
  have hY : 1 < y^2 := by nlinarith [sq_nonneg (y-1)]
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hY
  let F (k : ℕ) := smoothTrivial ε ((1+δ)*y) k - smoothTrivial ε y k
  have hterm (k : ℕ) : ‖F k‖ ≤ (1+ε)*δ*r*r^k := by
    let ρ := trivZero k
    have hneg : ρ.re < 0 := by dsimp [ρ]; rw [trivZero_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hne : ρ ≠ 1 := by intro he; rw [he] at hneg; norm_num at hneg
    have hD := slopeMultiplier_bound_of_re hε (ρ := ρ) (by linarith) hne
    have hC := incrementMultiplier_bound hδ (ρ := ρ) (by linarith) (trivZero_ne_zero k)
    have he : F k = (y : ℂ)^ρ * (((((1+δ : ℝ) : ℂ)^ρ - 1)/ρ) * slopeMultiplier ε ρ) := by
      simp only [F, ρ, smoothTrivial, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc hy0.le]
      ring
    have hρ : ρ = -((2*(k+1) : ℕ) : ℂ) := by simp [ρ, trivZero]
    have hw : ‖(y : ℂ)^ρ‖ = r*r^k := by
      rw [hρ, cpow_neg, cpow_natCast, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hy0, pow_mul, ← inv_pow, pow_succ]
      simp [r, mul_comm]
    rw [he, norm_mul, norm_mul, hw]
    calc
      _ ≤ (r*r^k) * (δ * (1+ε)) := by
        gcongr
      _ = _ := by ring
  have hmaj := (summable_geometric_of_lt_one hr0 hr1).mul_left ((1+ε)*δ*r)
  have hnorm := hmaj.of_nonneg_of_le (fun k => norm_nonneg (F k)) hterm
  change ‖∑' k, F k‖ ≤ _
  calc
    _ ≤ ∑' k, ‖F k‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, (1+ε)*δ*r*r^k := hnorm.tsum_le_tsum hterm hmaj
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
      dsimp [r]
      have hyn : y^2 ≠ 0 := by positivity
      have hyd : y^2-1 ≠ 0 := by linarith
      field_simp

end GoldbachEnergy
open Complex ArithmeticFunction MeasureTheory Filter Set SchoenfeldRH SchoenfeldRH.Explicit
open scoped Topology
namespace GoldbachEnergy

private theorem slopeMultiplier_tendsto {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    Tendsto (fun ε : ℝ => slopeMultiplier ε ρ) (𝓝[>] 0) (𝓝 1) := by
  have hpow := (hasDerivAt_ofReal_cpow_const (x := (1:ℝ)) one_ne_zero h0)
  have h := ((hasDerivAt_id (1 : ℝ)).ofReal_comp.sub hpow).tendsto_slope_zero_right
  simp only [Pi.sub_apply, id_eq, Complex.ofReal_one, one_cpow, sub_self, sub_zero, mul_one] at h
  have hlim := h.div_const (1-ρ)
  rw [div_self (sub_ne_zero.mpr h1.symm)] at hlim
  apply hlim.congr'
  filter_upwards with ε
  simp [slopeMultiplier, Complex.real_smul, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

private theorem mainMultiplier_tendsto :
    Tendsto (fun ε : ℝ => (1+ε)*Real.log (1+ε)/ε) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_log (x := 1) one_ne_zero).tendsto_slope_zero_right
  simp only [Real.log_one, sub_zero, inv_one, smul_eq_mul] at h
  have hε : Tendsto (fun ε : ℝ => 1+ε) (𝓝[>] 0) (𝓝 1) := by
    have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hi.const_add 1
  simpa [div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using hε.mul h

private theorem smoothTrivial_tendsto {y : ℝ} (hy : 1 < y) :
    Tendsto (fun ε : ℝ => ∑' k, smoothTrivial ε y k) (𝓝[>] 0)
      (𝓝 ((Real.log (1 - (y^2)⁻¹)/2 : ℝ) : ℂ)) := by
  have hy0 := zero_lt_one.trans hy
  let r := (y^2)⁻¹
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hY : 1 < y^2 := by nlinarith [sq_nonneg (y-1)]
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hY
  let a (k : ℕ) := ((y : ℂ)^trivZero k) / trivZero k
  have hval (k : ℕ) : a k = ((-(r^(k+1)/(k+1))/2 : ℝ) : ℂ) := by
    have he : trivZero k = -((2*(k+1) : ℕ) : ℂ) := by simp [trivZero]
    simp only [a, he, cpow_neg, cpow_natCast, pow_mul, r]
    push_cast
    simp only [inv_pow]
    have hnC : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (show k+1≠0 by omega)
    field_simp
  have hseries : (∑' k, a k) = ((Real.log (1 - (y^2)⁻¹)/2 : ℝ) : ℂ) := by
    have h := (Real.hasSum_pow_div_log_of_abs_lt_one (abs_of_nonneg hr0 ▸ hr1)).neg.div_const 2
    rw [show (∑' k, a k) = ∑' k : ℕ, ((-(r^(k+1)/(k+1))/2 : ℝ) : ℂ) from tsum_congr hval,
      ← Complex.ofReal_tsum, h.tsum_eq]
    simp [r]
  rw [← hseries]
  have hd : ∀ k : ℕ, Tendsto (fun ε : ℝ => smoothTrivial ε y k) (𝓝[>] 0) (𝓝 (a k)) := by
    intro k
    have hne : trivZero k ≠ 1 := by
      intro he
      have hre := congrArg Complex.re he
      simp [trivZero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    simpa [smoothTrivial, a] using (slopeMultiplier_tendsto (trivZero_ne_zero k) hne).const_mul (a k)
  have hdom : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k : ℕ, ‖smoothTrivial ε y k‖ ≤ r*r^k := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
    intro k
    have hre : (trivZero k).re ≤ -2 := by rw [trivZero_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hne : trivZero k ≠ 1 := by intro he; rw [he] at hre; norm_num at hre
    have hM := slopeMultiplier_bound_of_re hε.1 (ρ := trivZero k) (by linarith) hne
    change ‖a k * slopeMultiplier ε (trivZero k)‖ ≤ _
    rw [norm_mul, hval, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_nonneg (div_nonneg (pow_nonneg hr0 _) (by positivity)), abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hk : (1:ℝ) ≤ k+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hp := pow_nonneg hr0 (k+1)
    have ha : r^(k+1)/(k+1) ≤ r^(k+1) := div_le_self hp hk
    have hw : ‖slopeMultiplier ε (trivZero k)‖ ≤ 2 := by linarith [hε.2]
    calc
      _ ≤ r^(k+1)/2*2 := mul_le_mul (by linarith) hw (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  apply tendsto_tsum_of_dominated_convergence ((summable_geometric_of_lt_one hr0 hr1).mul_left r) hd hdom

theorem regularized_spectral_limit {y δ : ℝ} (hy : 1 < y) (hδ : 0 ≤ δ) :
    Tendsto (fun ε : ℝ => ∑' ρ, incrementZero ε δ y ρ) (𝓝[>] 0)
      (𝓝 (((δ*y - (Chebyshev.psi ((1+δ)*y) - Chebyshev.psi y)) +
          (Real.log (1-1/y^2)/2 - Real.log (1-1/((1+δ)*y)^2)/2) : ℝ) : ℂ)) := by
  have hy0 := zero_lt_one.trans hy
  have hz : 1 < (1+δ)*y := by nlinarith [mul_nonneg hδ hy0.le]
  have h := mainMultiplier_tendsto.mul_const (δ*y)
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  have hT := (smoothTrivial_tendsto hz).sub (smoothTrivial_tendsto hy)
  have hfull := (hC.sub_const ((Chebyshev.psi ((1+δ)*y)-Chebyshev.psi y : ℝ) : ℂ)).sub hT
  have hrewrite : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((↑((1+ε)*Real.log (1+ε)/ε * (δ*y)) : ℂ) - (Chebyshev.psi ((1+δ)*y) - Chebyshev.psi y : ℝ)) -
        ((∑' k, smoothTrivial ε ((1+δ)*y) k) - ∑' k, smoothTrivial ε y k) =
        ∑' ρ, incrementZero ε δ y ρ := by
    filter_upwards [self_mem_nhdsWithin, eventually_psi_increment_formula hy.le hδ] with ε hε hE
    have hh := hE.2.2
    rw [(regularized_explicit_psi hz.le hε).2.1.tsum_sub (regularized_explicit_psi hy.le hε).2.1] at hh
    linear_combination -hh
  convert hfull.congr' hrewrite using 2
  push_cast
  simp only [one_mul, one_div]
  ring

end GoldbachEnergy
open Complex ArithmeticFunction MeasureTheory Filter Set SchoenfeldRH SchoenfeldRH.Explicit
open scoped Topology ENNReal
namespace GoldbachEnergy

private theorem moment_fatou {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    (μ : Measure ℝ) (w : ℝ → ℝ) (hw : Measurable w) {F : ι → ℝ → ℂ} {f : ℝ → ℂ}
    (hF : ∀ i, Measurable (F i)) (h : ∀ᵐ y ∂μ, Tendsto (fun i => F i y) l (𝓝 (f y)))
    {B : ι → ℝ≥0∞} {C : ℝ≥0∞} (hlim : Tendsto B l (𝓝 C))
    (hbound : ∀ᶠ i in l, (∫⁻ y, ENNReal.ofReal (‖F i y‖^2 * w y) ∂μ) ≤ B i) :
    (∫⁻ y, ENNReal.ofReal (‖f y‖^2 * w y) ∂μ) ≤ C := by
  let G (i : ι) (y : ℝ) := ENNReal.ofReal (‖F i y‖^2 * w y)
  have hp : ∀ᵐ y ∂μ, liminf (fun i => G i y) l = ENNReal.ofReal (‖f y‖^2*w y) := by
    filter_upwards [h] with y hy
    exact ((ENNReal.continuous_ofReal.tendsto _).comp
      ((((continuous_norm.tendsto _).comp hy).pow 2).mul_const (w y))).liminf_eq
  calc
    _ = ∫⁻ y, liminf (fun i => G i y) l ∂μ := (lintegral_congr_ae hp).symm
    _ ≤ liminf (fun i => ∫⁻ y, G i y ∂μ) l := lintegral_liminf_le' fun i =>
      ((ENNReal.measurable_ofReal.comp (((hF i).norm.pow_const 2).mul hw))).aemeasurable
    _ ≤ liminf B l := Filter.liminf_le_liminf hbound
    _ = C := hlim.liminf_eq

noncomputable def centeredPsi (δ y : ℝ) : ℝ :=
  Chebyshev.psi ((1+δ)*y) - Chebyshev.psi y - δ*y -
    (Real.log (1-1/y^2)/2 - Real.log (1-1/((1+δ)*y)^2)/2)

theorem spectral_energy_of_finite_schur {δ : ℝ} (hδ : 0 ≤ δ) (μ : Measure ℝ)
    (hsupp : ∀ᵐ y ∂μ, 1 < y) (w : ℝ → ℝ) (hw : Measurable w) (C : ℝ≥0∞)
    (hfinite : ∀ ε : ℝ, 0 < ε → ∀ S : Finset {ρ : ℂ // riemannXi ρ = 0},
      (∫⁻ y, ENNReal.ofReal (‖∑ ρ ∈ S, incrementZero ε δ y ρ‖^2*w y) ∂μ)
        ≤ ENNReal.ofReal ((1+ε)^2)*C) :
    (∫⁻ y, ENNReal.ofReal (centeredPsi δ y ^ 2*w y) ∂μ) ≤ C := by
  letI : Countable {ρ : ℂ // riemannXi ρ = 0} := countable_riemannXi_zeros
  have hM (ε : ℝ) (ρ : {ρ : ℂ // riemannXi ρ = 0}) :
      Measurable (fun y : ℝ => incrementZero ε δ y ρ) := by
    unfold incrementZero
    fun_prop
  have hA (ε : ℝ) : Measurable (fun y : ℝ => ∑' ρ, incrementZero ε δ y ρ) :=
    Measurable.tsum (hM ε)
  have hE (ε : ℝ) (hε : 0 < ε) :
      (∫⁻ y, ENNReal.ofReal (‖∑' ρ, incrementZero ε δ y ρ‖^2*w y) ∂μ)
        ≤ ENNReal.ofReal ((1+ε)^2) * C := by
    apply moment_fatou μ w hw (l := (atTop : Filter (Finset {ρ : ℂ // riemannXi ρ = 0})))
      (F := fun S y => ∑ ρ ∈ S, incrementZero ε δ y ρ)
      (fun S => Finset.measurable_sum S fun ρ _ => hM ε ρ) _ tendsto_const_nhds
      (Eventually.of_forall (hfinite ε hε))
    filter_upwards [hsupp] with y hy
    have hz : 1 ≤ (1+δ)*y := by nlinarith [mul_nonneg hδ (zero_lt_one.trans hy).le]
    have hs := (regularized_explicit_psi hz hε).1.sub (regularized_explicit_psi hy.le hε).1
    apply Summable.hasSum
    apply hs.congr
    intro ρ
    have hc : 0 ≤ 1+δ := by linarith
    simp only [incrementZero, smoothZero, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc (zero_lt_one.trans hy).le]
    ring
  have hC : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1+ε)^2)*C) (𝓝[>] 0) (𝓝 C) := by
    have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hc : Tendsto (fun ε : ℝ => ENNReal.ofReal ((1+ε)^2)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hi.const_add 1).pow 2)
    simpa [Function.comp_def] using (ENNReal.continuousAt_mul_const (a := C) (b := 1) (Or.inr one_ne_zero)).tendsto.comp hc
  have hpε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have he := moment_fatou μ w hw hA (f := fun y => (-(centeredPsi δ y) : ℂ)) ?_ hC
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0, _ from hpε.mono
      (fun ε hε => hE ε hε))
  · simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs] using he
  · filter_upwards [hsupp] with y hy
    convert regularized_spectral_limit hy hδ using 2
    unfold centeredPsi
    push_cast
    ring

end GoldbachEnergy

open Complex MeasureTheory
open scoped ComplexConjugate
namespace GoldbachEnergy

private theorem symmetric_schur_sum {ι : Type*} (S : Finset ι) (m a : ι → ℝ)
    (K : ι → ι → ℝ) (hm : ∀ i, 0 ≤ m i) (hn : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) :
    (∑ i ∈ S, ∑ j ∈ S, m i * m j * (a i * a j) * K i j)
      ≤ ∑ i ∈ S, m i * a i ^ 2 * ∑ j ∈ S, m j * K i j := by
  let A (i j : ι) := m i * a i ^ 2 * (m j * K i j)
  have hp (i j : ι) :
      2 * (m i * m j * (a i * a j) * K i j) ≤ A i j + A j i := by
    simp only [A, hs j i]
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (hm i) (hm j)) (hn i j)) (sq_nonneg (a i-a j))]
  have hb := Finset.sum_le_sum (s := S) fun i _ => Finset.sum_le_sum (s := S) fun j _ => hp i j
  have hswap : (∑ i ∈ S, ∑ j ∈ S, A j i) = ∑ i ∈ S, ∑ j ∈ S, A i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hswap] at hb
  have hA : (∑ i ∈ S, ∑ j ∈ S, A i j) = ∑ i ∈ S, m i*a i^2*∑ j ∈ S, m j*K i j := by
    simp [A, Finset.mul_sum]
  linarith only [hb, hA]

theorem weighted_gram_schur {ι : Type*} (S : Finset ι) (μ : Measure ℝ)
    (w : ℝ → ℝ) (u : ι → ℝ → ℂ) (m a : ι → ℝ) (β : ι → ℂ) (K : ι → ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (ha : ∀ i, ‖β i‖ ≤ a i)
    (hint : ∀ i j, Integrable (fun y => (w y : ℂ)*u i y*conj (u j y)) μ)
    (hK : ∀ i j, ‖∫ y, (w y : ℂ)*u i y*conj (u j y) ∂μ‖ ≤ K i j) :
    Integrable (fun y => ‖∑ i ∈ S, (m i : ℂ)*β i*u i y‖ ^ 2 * w y) μ ∧
    (∫ y, ‖∑ i ∈ S, (m i : ℂ)*β i*u i y‖ ^ 2 * w y ∂μ)
      ≤ ∑ i ∈ S, m i * a i ^ 2 * ∑ j ∈ S, m j * K i j := by
  let b (i : ι) := (m i : ℂ)*β i
  let g (i j : ι) (y : ℝ) := (w y : ℂ)*u i y*conj (u j y)
  let P (i j : ι) (y : ℝ) := ((b i * conj (b j))*g i j y).re
  have hP (i j : ι) : Integrable (P i j) μ := (hint i j |>.const_mul (b i * conj (b j))).re
  have hpt (y : ℝ) : ‖∑ i ∈ S, (m i : ℂ)*β i*u i y‖^2*w y = ∑ i ∈ S, ∑ j ∈ S, P i j y := by
    have he : ↑(‖∑ i ∈ S, b i*u i y‖ ^ 2*w y : ℝ) =
        ∑ i ∈ S, ∑ j ∈ S, (b i*conj (b j))*g i j y := by
      rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
        map_sum, Finset.sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_mul, g]
      ring
    have hr := congrArg Complex.re he
    simpa only [Complex.ofReal_re, Complex.re_sum] using hr
  have hi (i : ι) : Integrable (fun y => ∑ j ∈ S, P i j y) μ :=
    integrable_finsetSum S (fun j _ => hP i j)
  rw [funext hpt]
  refine ⟨integrable_finsetSum S (fun i _ => hi i), ?_⟩
  have hnorm (i : ι) : ‖b i‖ = m i*‖β i‖ := by
    simp [b, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm i)]
  have hpair (i j : ι) :
      (∫ y, P i j y ∂μ) ≤ m i * m j * (a i * a j) * K i j := by
    calc
      _ = ((b i * conj (b j)) * ∫ y, g i j y ∂μ).re := by
        rw [← integral_const_mul]
        exact integral_re ((hint i j).const_mul _)
      _ ≤ ‖(b i * conj (b j)) * ∫ y, g i j y ∂μ‖ := Complex.re_le_norm _
      _ = m i * m j * (‖β i‖ * ‖β j‖) * ‖∫ y, g i j y ∂μ‖ := by
        simp [norm_mul, hnorm, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by
        have hNN (k : ι) : 0 ≤ a k := (norm_nonneg _).trans (ha k)
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul (ha i) (ha j) (norm_nonneg _) (hNN i)) (mul_nonneg (hm i) (hm j)))
          (hK i j) (norm_nonneg _) (mul_nonneg (mul_nonneg (hm i) (hm j)) (mul_nonneg (hNN i) (hNN j)))
  rw [integral_finsetSum S (fun i _ => hi i)]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, m i * m j * (a i * a j)*K i j := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_finsetSum S (fun j _ => hP i j)]
      exact Finset.sum_le_sum fun j _ => hpair i j
    _ ≤ _ := symmetric_schur_sum S m a K hm hn hs

end GoldbachEnergy
open Complex MeasureTheory Filter Set SchoenfeldRH
open scoped Topology ENNReal ComplexConjugate
namespace GoldbachEnergy

noncomputable def intervalCoefficient (δ : ℝ) (ρ : ℂ) : ℂ :=
  ((((1+δ : ℝ) : ℂ) ^ ρ - 1) / ρ)

theorem spectral_energy_of_kernel (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 ≤ δ) (μ : Measure ℝ)
    (hsupp : ∀ᵐ y ∂μ, 1 < y) (w : ℝ → ℝ) (hw : Measurable w) (hw0 : ∀ᵐ y ∂μ, 0 ≤ w y)
    (K : ℂ → ℂ → ℝ) (hn : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hint : ∀ i j : {ρ : ℂ // riemannXi ρ = 0},
      Integrable (fun y : ℝ => (w y : ℂ) * (y : ℂ)^(i : ℂ) * conj ((y : ℂ)^(j : ℂ))) μ)
    (hK : ∀ i j : {ρ : ℂ // riemannXi ρ = 0},
      ‖∫ y : ℝ, (w y : ℂ) * (y : ℂ)^(i : ℂ) * conj ((y : ℂ)^(j : ℂ)) ∂μ‖ ≤ K i j)
    (B : ℝ) (hrow : ∀ S : Finset {ρ : ℂ // riemannXi ρ = 0},
      (∑ i ∈ S, (analyticOrderNatAt riemannXi i : ℝ) * ‖intervalCoefficient δ i‖ ^ 2 *
        ∑ j ∈ S, (analyticOrderNatAt riemannXi j : ℝ) * K i j) ≤ B) :
    (∫⁻ y, ENNReal.ofReal (centeredPsi δ y ^ 2 * w y) ∂μ) ≤ ENNReal.ofReal B := by
  apply spectral_energy_of_finite_schur hδ μ hsupp w hw
  intro ε hε S
  let m (i : {ρ : ℂ // riemannXi ρ = 0}) := (analyticOrderNatAt riemannXi i : ℝ)
  let u (i : {ρ : ℂ // riemannXi ρ = 0}) (y : ℝ) := (y : ℂ)^(i : ℂ)
  let β (i : {ρ : ℂ // riemannXi ρ = 0}) := intervalCoefficient δ i * slopeMultiplier ε i
  let a (i : {ρ : ℂ // riemannXi ρ = 0}) := ‖intervalCoefficient δ i‖*(1+ε)
  have ha (i : {ρ : ℂ // riemannXi ρ = 0}) : ‖β i‖ ≤ a i := by
    simp only [β, norm_mul]
    exact mul_le_mul_of_nonneg_left (slopeMultiplier_bound hε (riemannXi_zero_re_of_RH hRH i.2)) (norm_nonneg _)
  have he (i : {ρ : ℂ // riemannXi ρ = 0}) (y : ℝ) : incrementZero ε δ y i = (m i : ℂ)*β i*u i y := by
    simp only [incrementZero, m, β, u, intervalCoefficient, Complex.ofReal_natCast]
    ring
  simp only [he]
  obtain ⟨hi, hle⟩ := weighted_gram_schur S μ w u m a β (fun i j => K i j)
    (fun i => Nat.cast_nonneg _) (fun i j => hn _ _) (fun i j => hs _ _) ha hint hK
  have hnn : 0 ≤ᵐ[μ] fun y => ‖∑ i ∈ S, (m i : ℂ)*β i*u i y‖^2*w y := by
    filter_upwards [hw0] with y hy using mul_nonneg (sq_nonneg _) hy
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply hle.trans
  calc
    _ = (1+ε)^2 * (∑ i ∈ S, m i * ‖intervalCoefficient δ i‖ ^ 2 * ∑ j ∈ S, m j * K i j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [a]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hrow S) (sq_nonneg _)

end GoldbachEnergy

open Complex MeasureTheory Filter Set
open scoped Topology ComplexConjugate
namespace GoldbachEnergy

noncomputable def mellinWeight (X : ℝ) (W : ℝ → ℝ) (y : ℝ) : ℝ :=
  (X/y)^2 * W (Real.log (X/y))

noncomputable def osc (θ v : ℝ) : ℂ := Complex.exp (((θ*v : ℝ) : ℂ) * I)

private theorem osc_sub (θ a b : ℝ) : osc θ (a-b) = osc θ a * osc θ (-b) := by
  rw [osc, osc, osc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_osc (θ v : ℝ) : ‖osc θ v‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem kernel_under_exp {X : ℝ} (hX : 0 < X) (W : ℝ → ℝ) {ρ τ : ℂ}
    (hr : ρ.re = 1/2) (ht : τ.re = 1/2) (v : ℝ) :
    (Real.exp v) • ((mellinWeight X W (Real.exp v) : ℂ) * ((Real.exp v : ℝ) : ℂ)^ρ *
      conj (((Real.exp v : ℝ) : ℂ)^τ)) =
    (X : ℂ)^2 * W (Real.log X - v) * osc (ρ.im-τ.im) v := by
  have hdiff : ρ + conj τ = 1 + (((ρ.im-τ.im : ℝ) : ℂ)*I) := by
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, hr, ht] <;> ring
  have hexp (a : ℂ) : ((Real.exp v : ℝ) : ℂ)^a = Complex.exp ((v : ℂ)*a) := by
    rw [cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'),
      ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
  have hphase : ((Real.exp v : ℝ) : ℂ)^ρ * conj (((Real.exp v : ℝ) : ℂ)^τ) =
      (Real.exp v : ℝ) * osc (ρ.im-τ.im) v := by
    rw [hexp, hexp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, ← Complex.exp_add,
      ← mul_add, hdiff, mul_add, mul_one, Complex.exp_add, ← Complex.ofReal_exp]
    unfold osc
    push_cast
    ring_nf
  rw [mul_assoc (_ : ℂ) _ _, hphase]
  simp only [Complex.real_smul, mellinWeight, Real.log_div hX.ne' (Real.exp_pos v).ne',
    Real.log_exp, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div]
  have h0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'
  field_simp

theorem integral_mellin_gram {X : ℝ} (hX : 0 < X) (W : ℝ → ℝ) {ρ τ : ℂ}
    (hr : ρ.re = 1/2) (ht : τ.re = 1/2) :
    (∫ y in Ioi (0 : ℝ), (mellinWeight X W y : ℂ) * (y : ℂ)^ρ * conj ((y : ℂ)^τ)) =
      ((X : ℂ)^2 * osc (ρ.im-τ.im) (Real.log X)) *
      ∫ v : ℝ, (W v : ℂ) * osc (ρ.im-τ.im) (-v) := by
  rw [← integral_comp_exp]
  simp_rw [kernel_under_exp hX W hr ht]
  let θ := ρ.im-τ.im
  have hshift := integral_sub_left_eq_self (f := fun v : ℝ => (X:ℂ)^2 * W (Real.log X-v) * osc θ v)
    (Real.log X) (μ := volume)
  change (∫ v : ℝ, (X:ℂ)^2 * W (Real.log X-v) * osc θ v) = _
  rw [← hshift]
  simp_rw [sub_sub_cancel, osc_sub θ (Real.log X)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by ring

theorem norm_integral_mellin_gram {X : ℝ} (hX : 0 < X) (W : ℝ → ℝ) {ρ τ : ℂ}
    (hr : ρ.re = 1/2) (ht : τ.re = 1/2) :
    ‖∫ y in Ioi (0 : ℝ), (mellinWeight X W y : ℂ) * (y : ℂ)^ρ * conj ((y : ℂ)^τ)‖ =
      X^2 * ‖∫ v : ℝ, (W v : ℂ)*osc (ρ.im-τ.im) (-v)‖ := by
  rw [integral_mellin_gram hX W hr ht]
  simp [norm_mul, norm_osc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]

private theorem integrable_weighted_osc (W : ℝ → ℝ) (hc : Continuous W) (hk : HasCompactSupport W)
    (θ : ℝ) : Integrable (fun v : ℝ => (W v : ℂ) * osc θ (-v)) := by
  have hW : HasCompactSupport (fun v : ℝ => (W v : ℂ)) := hk.comp_left Complex.ofReal_zero
  apply Continuous.integrable_of_hasCompactSupport _ (hW.mul_right (f' := fun v => osc θ (-v)))
  unfold osc
  fun_prop

theorem integrable_mellin_gram {X : ℝ} (hX : 0 < X) (W : ℝ → ℝ) (hc : Continuous W)
    (hk : HasCompactSupport W) {ρ τ : ℂ} (hr : ρ.re = 1/2) (ht : τ.re = 1/2) :
    IntegrableOn (fun y : ℝ => (mellinWeight X W y : ℂ) * (y : ℂ)^ρ * conj ((y : ℂ)^τ)) (Ioi 0) := by
  rw [← integrable_comp_exp]
  simp_rw [kernel_under_exp hX W hr ht]
  let θ := ρ.im-τ.im
  rw [← integrable_comp_sub_left (fun v : ℝ => (X : ℂ)^2 * W (Real.log X - v) * osc θ v) (Real.log X)]
  simp_rw [sub_sub_cancel, osc_sub θ (Real.log X)]
  convert (integrable_weighted_osc W hc hk θ).const_mul ((X : ℂ)^2*osc θ (Real.log X)) using 1
  funext v
  ring

noncomputable def cosineWeight (W : ℝ → ℝ) (θ : ℝ) := ∫ v, W v * Real.cos (θ*v)

theorem integral_even_osc (W : ℝ → ℝ) (hc : Continuous W) (hk : HasCompactSupport W)
    (he : ∀ v, W (-v) = W v) (θ : ℝ) :
    (∫ v : ℝ, (W v : ℂ)*osc θ (-v)) = (cosineWeight W θ : ℂ) := by
  have hi := integrable_weighted_osc W hc hk θ
  have hrI : (∫ v : ℝ, (W v : ℂ)*osc θ (-v)).re = ∫ v : ℝ, ((W v : ℂ)*osc θ (-v)).re := (integral_re hi).symm
  have hiI : (∫ v : ℝ, (W v : ℂ)*osc θ (-v)).im = ∫ v : ℝ, ((W v : ℂ)*osc θ (-v)).im := (integral_im hi).symm
  apply Complex.ext
  · rw [hrI, Complex.ofReal_re]
    unfold cosineWeight
    apply integral_congr_ae
    exact Eventually.of_forall fun v => by
      simp only [osc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, mul_neg, Real.cos_neg]
  · rw [hiI, Complex.ofReal_im]
    have ht (v : ℝ) : ((W v : ℂ)*osc θ (-v)).im = -(W v * Real.sin (θ*v)) := by
      simp only [osc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, mul_neg, Real.sin_neg]
    change (∫ v : ℝ, ((W v : ℂ)*osc θ (-v)).im) = 0
    simp_rw [ht]
    have hn := integral_neg_eq_self (fun v : ℝ => W v * Real.sin (θ*v)) volume
    simp only [he, mul_neg, Real.sin_neg, integral_neg] at hn
    rw [integral_neg]
    linarith

theorem norm_gram_cosine {X : ℝ} (hX : 0 < X) (W : ℝ → ℝ) (hc : Continuous W)
    (hk : HasCompactSupport W) (he : ∀ v, W (-v) = W v) (hf : ∀ t, 0 ≤ cosineWeight W t)
    {ρ τ : ℂ} (hr : ρ.re = 1/2) (ht : τ.re = 1/2) :
    ‖∫ y in Ioi (0 : ℝ), (mellinWeight X W y : ℂ) * (y : ℂ)^ρ * conj ((y : ℂ)^τ)‖ =
      X^2 * cosineWeight W (ρ.im-τ.im) := by
  rw [norm_integral_mellin_gram hX W hr ht, integral_even_osc W hc hk he,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf _)]

end GoldbachEnergy
open Complex MeasureTheory Set Filter SchoenfeldRH
open scoped ENNReal ComplexConjugate
namespace GoldbachEnergy

private theorem positive_integral_eq_above_one (g : ℝ → ℂ)
    (hz : ∀ y : ℝ, 0 < y → y ≤ 1 → g y = 0) :
    (∫ y in Ioi (1 : ℝ), g y) = ∫ y in Ioi (0 : ℝ), g y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases h : 1 < y
    · simp [Set.indicator, h, zero_lt_one.trans h]
    · by_cases h' : 0 < y
      · simp [Set.indicator, h, h', hz y h' (le_of_not_gt h)]
      · simp [Set.indicator, h, h']

private theorem positive_lintegral_eq_above_one (g : ℝ → ℝ≥0∞)
    (hz : ∀ y : ℝ, 0 < y → y ≤ 1 → g y = 0) :
    (∫⁻ y in Ioi (1 : ℝ), g y) = ∫⁻ y in Ioi (0 : ℝ), g y := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro y
  by_cases h : 1 < y
  · simp [Set.indicator, h, zero_lt_one.trans h]
  · by_cases h' : 0 < y
    · simp [Set.indicator, h, h', hz y h' (le_of_not_gt h)]
    · simp [Set.indicator, h, h']

theorem weighted_spectral_energy (hRH : RiemannHypothesis) {X V δ : ℝ}
    (hX : 0 < X) (hδ : 0 ≤ δ) (hcut : 1 < X * Real.exp (-V))
    (W : ℝ → ℝ) (hc : Continuous W) (hk : HasCompactSupport W) (he : ∀ v, W (-v) = W v)
    (hW : ∀ v, 0 ≤ W v) (hsupp : ∀ v, V ≤ v → W v = 0)
    (hcos : ∀ t, 0 ≤ cosineWeight W t) (B : ℝ)
    (hrows : ∀ S : Finset {ρ : ℂ // riemannXi ρ = 0},
      (∑ i ∈ S, (analyticOrderNatAt riemannXi i : ℝ) * ‖intervalCoefficient δ i‖ ^ 2 *
        ∑ j ∈ S, (analyticOrderNatAt riemannXi j : ℝ) * cosineWeight W (i.val.im - j.val.im)) ≤ B) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (centeredPsi δ y ^ 2 * mellinWeight X W y))
      ≤ ENNReal.ofReal (X^2*B) := by
  let μ := volume.restrict (Ioi (1 : ℝ))
  let w := mellinWeight X W
  let K (i j : ℂ) := X^2 * cosineWeight W (i.im-j.im)
  have hw (y : ℝ) : 0 ≤ w y := mul_nonneg (sq_nonneg _) (hW _)
  have hwZ (y : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) : w y = 0 := by
    have hVX : Real.exp V < X := by
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _), one_mul] at hcut
      exact hcut
    have hv : V ≤ Real.log (X/y) :=
      (Real.le_log_iff_exp_le (div_pos hX hy)).mpr <|
        (le_div_iff₀ hy).mpr ((mul_le_of_le_one_right (Real.exp_pos _).le hy1).trans hVX.le)
    simp [w, mellinWeight, hsupp _ hv]
  have hn (i j : ℂ) : 0 ≤ K i j := mul_nonneg (sq_nonneg _) (hcos _)
  have hs (i j : ℂ) : K i j = K j i := by
    simp only [K, cosineWeight, show j.im-i.im = -(i.im-j.im) by ring, neg_mul, Real.cos_neg]
  have hgram (i j : {ρ : ℂ // riemannXi ρ = 0}) :
      ‖∫ y, (w y : ℂ)*(y : ℂ)^(i : ℂ)*conj ((y : ℂ)^(j : ℂ)) ∂μ‖ ≤ K i j := by
    change ‖∫ y in Ioi (1 : ℝ), _‖ ≤ _
    rw [positive_integral_eq_above_one]
    · exact (norm_gram_cosine hX W hc hk he hcos (riemannXi_zero_re_of_RH hRH i.2)
        (riemannXi_zero_re_of_RH hRH j.2)).le
    · intro y hy hy'
      simp [hwZ y hy hy']
  have hh := spectral_energy_of_kernel hRH hδ μ (ae_restrict_mem measurableSet_Ioi) w
    (by unfold w mellinWeight; fun_prop) (Eventually.of_forall hw) K hn hs
    (fun i j => (integrable_mellin_gram hX W hc hk (riemannXi_zero_re_of_RH hRH i.2)
      (riemannXi_zero_re_of_RH hRH j.2)).mono_set (Ioi_subset_Ioi zero_le_one))
    hgram (X^2*B) ?_
  · rw [← positive_lintegral_eq_above_one]
    · exact hh
    · intro y hy hy'
      change ENNReal.ofReal (_ * w y) = 0
      simp [hwZ y hy hy']
  · intro S
    calc
      _ = X^2 * (∑ i ∈ S, (analyticOrderNatAt riemannXi i : ℝ) * ‖intervalCoefficient δ i‖ ^ 2 *
        ∑ j ∈ S, (analyticOrderNatAt riemannXi j : ℝ) * cosineWeight W (i.val.im - j.val.im)) := by
          simp only [Finset.mul_sum, K]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrows S) (sq_nonneg _)

end GoldbachEnergy

open Complex MeasureTheory Set Filter SchoenfeldRH
open scoped ENNReal
namespace GoldbachEnergy

noncomputable def fullSpectralEnergy (W : ℝ → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ∑' i : {ρ : ℂ // riemannXi ρ = 0},
    ENNReal.ofReal ((analyticOrderNatAt riemannXi i : ℝ) * ‖intervalCoefficient δ i‖^2) *
    ∑' j : {ρ : ℂ // riemannXi ρ = 0},
      ENNReal.ofReal ((analyticOrderNatAt riemannXi j : ℝ)*cosineWeight W (i.val.im-j.val.im))

theorem mean_square_le_full_spectrum (hRH : RiemannHypothesis) {X V δ : ℝ}
    (hX : 0 < X) (hδ : 0 ≤ δ) (hcut : 1 < X * Real.exp (-V))
    (W : ℝ → ℝ) (hc : Continuous W) (hk : HasCompactSupport W) (he : ∀ v, W (-v) = W v)
    (hW : ∀ v, 0 ≤ W v) (hsupp : ∀ v, V ≤ v → W v = 0)
    (hcos : ∀ t, 0 ≤ cosineWeight W t) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (centeredPsi δ y ^ 2 * mellinWeight X W y))
      ≤ ENNReal.ofReal (X^2) * fullSpectralEnergy W δ := by
  by_cases htop : fullSpectralEnergy W δ = ⊤
  · have hx0 : ENNReal.ofReal (X^2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hX)).ne'
    simp [htop, hx0]
  let B := (fullSpectralEnergy W δ).toReal
  have hrows (S : Finset {ρ : ℂ // riemannXi ρ = 0}) :
      (∑ i ∈ S, (analyticOrderNatAt riemannXi i : ℝ) * ‖intervalCoefficient δ i‖ ^ 2 *
        ∑ j ∈ S, (analyticOrderNatAt riemannXi j : ℝ) * cosineWeight W (i.val.im-j.val.im)) ≤ B := by
    apply (ENNReal.ofReal_le_iff_le_toReal htop).mp
    let L (i : {ρ : ℂ // riemannXi ρ = 0}) := (analyticOrderNatAt riemannXi i : ℝ)*‖intervalCoefficient δ i‖^2
    let H (i j : {ρ : ℂ // riemannXi ρ = 0}) := (analyticOrderNatAt riemannXi j : ℝ) *
      cosineWeight W (i.val.im-j.val.im)
    have hL (i) : 0 ≤ L i := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hH (i j) : 0 ≤ H i j := mul_nonneg (Nat.cast_nonneg _) (hcos _)
    change ENNReal.ofReal (∑ i ∈ S, L i * ∑ j ∈ S, H i j) ≤ _
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hL _) (Finset.sum_nonneg fun j _ => hH i j))]
    calc
      _ ≤ ∑ i ∈ S, ENNReal.ofReal (L i) * (∑' j, ENNReal.ofReal (H i j)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [ENNReal.ofReal_mul (hL i), ENNReal.ofReal_sum_of_nonneg (fun j _ => hH i j)]
        gcongr
        exact ENNReal.sum_le_tsum S
      _ ≤ _ := ENNReal.sum_le_tsum S
  have hh := weighted_spectral_energy hRH hX hδ hcut W hc hk he hW hsupp hcos B hrows
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal htop] at hh
  exact hh

end GoldbachEnergy
end

namespace Conjectures.Goldbach.FourFifths
open MeasureTheory Set

theorem integral_monotone_logDensity_lower {a b δ ε : ℝ} {w : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hθ : ∀ t ∈ Icc a ((1 + δ) * b), |Chebyshev.theta t - t| ≤ ε * t)
    (hw : ContinuousOn w (Icc a b)) (hw0 : 0 ≤ w a) (hm : MonotoneOn w (Icc a b)) :
    (1 - ε) * (∫ t in a..b, w t / t) - w b * (2 * ε * (1 + δ))
      ≤ ∫ t in a..b, w t * (primeDensity δ t / t) := by
  let G := primeDensity δ
  let g (t : ℝ) := G t / t - (1 - ε) / t
  have invCont {u : ℝ} (hu : 0 < u) : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc u b) :=
    continuousOn_id.inv₀ fun _ ht => ne_of_gt ((lt_min hu (ha.trans_le hab)).trans_le ht.1)
  have hG {u : ℝ} (hu : 0 < u) (hub : u ≤ b) :
      IntervalIntegrable (fun t => G t / t) volume u b := by
    simp only [div_eq_mul_inv]
    exact (primeDensity_intervalIntegrable hδ hu hub).mul_continuousOn (invCont hu)
  have hunit {u : ℝ} (hu : 0 < u) :
      IntervalIntegrable (fun t : ℝ => (1 - ε) / t) volume u b := by
    simpa only [div_eq_mul_inv] using (invCont hu).intervalIntegrable.const_mul (1 - ε)
  have hwu : ContinuousOn w (uIcc a b) := by rwa [uIcc_of_le hab]
  have hwa : IntervalIntegrable (fun t => w t / t) volume a b := by
    simp only [div_eq_mul_inv]
    exact hwu.intervalIntegrable.mul_continuousOn (invCont ha)
  obtain ⟨u, hu, heq⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
    hab hw0 hm (g := g) ((hG ha hab).sub (hunit ha))
  have hθ' := primeDensity_log_integral_lower (ha.trans_le hu.1) hu.2 hδ hε
    (fun t ht => hθ t ⟨hu.1.trans ht.1, ht.2⟩)
  have hconst : (∫ t in u..b, (1 - ε) / t) = (1 - ε) * Real.log (b / u) := by
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    rw [integral_inv_of_pos (ha.trans_le hu.1) (ha.trans_le hab)]
    rfl
  have herror : -(2 * ε * (1 + δ)) ≤ ∫ t in u..b, g t := by
    dsimp only [g]
    rw [intervalIntegral.integral_sub (hG (ha.trans_le hu.1) hu.2)
      (hunit (ha.trans_le hu.1)), hconst]
    linarith only [hθ']
  have hwb := hw0.trans (hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
  have hlower := mul_le_mul_of_nonneg_left herror hwb
  rw [← heq] at hlower
  have hsplit : (∫ t in a..b, w t * g t) =
      (∫ t in a..b, w t * (G t / t)) - (1 - ε) * ∫ t in a..b, w t / t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hG ha hab).continuousOn_mul hwu) (hwa.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [g]
    ring
  rw [hsplit] at hlower
  linarith only [hlower]

theorem linear_residual_gain {δ X t : ℝ} (hδ : 0 < δ) (ht : 2 ≤ t) (hx : 2 ≤ X-t)
    (hempty : ¬ ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + δ * X ∧ Represented n) :
    primeDensity δ t * (Real.log t / (δ * t) - 4)
      ≤ (primeDensity δ t + primeDensity δ (X-t) - 2)^2 := by
  have hpos : 0 < t := by linarith
  by_cases hn : 0 < primeDensity δ t
  · obtain ⟨p, _, hpt, _, hp⟩ := prime_of_density_pos hδ hpos hn
    have hlog := (div_le_div_of_nonneg_right (Real.log_le_log hpos hpt.le)
      (mul_nonneg hδ.le hpos.le)).trans hp
    have hz := (density_reflection hδ ht hx hempty).resolve_left hn.ne'
    rw [hz, add_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hlog hn.le]
  · have hz := le_antisymm (le_of_not_gt hn) (primeDensity_nonneg hδ.le hpos.le)
    rw [hz, zero_mul]
    positivity

theorem integral_linear_residual {δ X a b ε : ℝ} {w : ℝ → ℝ} (hδ : 0 < δ)
    (ha : 2 ≤ a) (hab : a ≤ b) (hb : 2 ≤ X - b) (hε : 0 ≤ ε)
    (hθ : ∀ t ∈ Icc a ((1 + δ) * b), |Chebyshev.theta t - t| ≤ ε * t)
    (hw : ContinuousOn w (Icc a b)) (hm : MonotoneOn w (Icc a b))
    (hwa : 0 ≤ w a) (hwb : w b ≤ 1)
    (hempty : ¬ ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + δ * X ∧ Represented n) :
    δ⁻¹ * ((1 - ε) * (∫ t in a..b, w t * Real.log t / t)
      - Real.log b * (2 * ε * (1 + δ))) - 4 * ((1 + ε) * ((1 + δ) * b))
      ≤ ∫ t in a..b, w t * (primeDensity δ t + primeDensity δ (X - t) - 2) ^ 2 := by
  let G := primeDensity δ
  let W (t : ℝ) := w t * Real.log t
  have hapos : 0 < a := by linarith
  have hbpos := hapos.trans_le hab
  have hlog {t : ℝ} (h : a ≤ t) : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hw0 {t : ℝ} (ht : t ∈ Icc a b) : 0 ≤ w t :=
    hwa.trans (hm (left_mem_Icc.mpr hab) ht ht.1)
  have hw1 {t : ℝ} (ht : t ∈ Icc a b) : w t ≤ 1 :=
    (hm ht (right_mem_Icc.mpr hab) ht.2).trans hwb
  have hWcont : ContinuousOn W (Icc a b) := hw.mul (Real.continuousOn_log.mono
    (fun t ht => (hapos.trans_le ht.1).ne'))
  have hWmono : MonotoneOn W (Icc a b) := by
    intro u hu v hv huv
    exact mul_le_mul (hm hu hv huv) (Real.log_le_log (hapos.trans_le hu.1) huv)
      (hlog hu.1) (hw0 hv)
  have hcompare := integral_monotone_logDensity_lower hapos hab hδ hε hθ hWcont
    (mul_nonneg hwa (hlog le_rfl)) hWmono
  have hW1 : W b ≤ Real.log b := by simpa using mul_le_mul_of_nonneg_right hwb (hlog hab)
  have hcost : 0 ≤ 2 * ε * (1 + δ) := by positivity
  have hl := mul_le_mul_of_nonneg_right hW1 hcost
  have hnorm : (1 - ε) * (∫ t in a..b, W t / t) - Real.log b * (2*ε*(1+δ))
      ≤ ∫ t in a..b, W t * (G t / t) := by linarith only [hcompare, hl]
  have hwu : ContinuousOn w (uIcc a b) := by rwa [uIcc_of_le hab]
  have hWu : ContinuousOn W (uIcc a b) := by rwa [uIcc_of_le hab]
  have hG := primeDensity_intervalIntegrable hδ hapos hab
  have hGw : IntervalIntegrable (fun t => w t * G t) volume a b := hG.continuousOn_mul hwu
  have hGlog : IntervalIntegrable (fun t => W t * (G t / t)) volume a b := by
    apply IntervalIntegrable.continuousOn_mul _ hWu
    simp only [div_eq_mul_inv]
    exact hG.mul_continuousOn (continuousOn_id.inv₀ fun t ht =>
      ((lt_min hapos hbpos).trans_le ht.1).ne')
  have hcb : a ≤ (1 + δ) * b := hab.trans (le_mul_of_one_le_left hbpos.le (by linarith))
  have hthetaB := (abs_le.mp (hθ _ (right_mem_Icc.mpr hcb))).2
  have hupper : (∫ t in a..b, w t * G t) ≤ (1+ε)*((1+δ)*b) := by
    apply le_trans (intervalIntegral.integral_mono_on hab hGw hG (fun t ht => by
      simpa using mul_le_mul_of_nonneg_right (hw1 ht) (primeDensity_nonneg hδ.le (hapos.le.trans ht.1))))
    linarith only [integral_primeDensity_upper hapos hab hδ, hthetaB]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hδ.le))
    (mul_le_mul_of_nonneg_left hupper (by norm_num : (0:ℝ) ≤ 4))).trans ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hGlog.const_mul _) (hGw.const_mul _)]
  apply intervalIntegral.integral_mono_on hab ((hGlog.const_mul _).sub (hGw.const_mul _))
    ((residual_intervalIntegrable hδ hapos hab (by linarith)).continuousOn_mul hwu)
  intro t ht
  have hres := mul_le_mul_of_nonneg_left
    (linear_residual_gain hδ (ha.trans ht.1) (hb.trans (sub_le_sub_left ht.2 X)) hempty) (hw0 ht)
  dsimp only [G, W] at *
  convert hres using 1 <;> ring

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths
open MeasureTheory Set

theorem cosineWindowWeight_integral {V : ℝ} (hV : 0 < V) :
    (∫ v in (0 : ℝ)..V, cosineWindowWeight (v / V)) = 4 * V / Real.pi ^ 2 := by
  let A (t : ℝ) := (1 - t) * Real.sin (Real.pi * t) / Real.pi -
    2 * Real.cos (Real.pi * t) / Real.pi ^ 2
  have hder (t : ℝ) : HasDerivAt A (cosineWindowWeight t) t := by
    have hid := hasDerivAt_id' t
    have harg := hid.const_mul Real.pi
    have h1 := ((hid.const_sub 1).mul harg.sin).div_const Real.pi
    have h2 := (harg.cos.const_mul 2).div_const (Real.pi ^ 2)
    apply (h1.sub h2).congr_deriv
    dsimp [cosineWindowWeight]
    field_simp [Real.pi_ne_zero]
    ring
  have hchange (v : ℝ) : HasDerivAt (fun t => V * A (t / V))
      (cosineWindowWeight (v / V)) v := by
    apply (((hder (v / V)).comp v ((hasDerivAt_id' v).div_const V)).const_mul V).congr_deriv
    field_simp
  have hint := (cosineWindowWeight_continuous.comp (continuous_id.div_const V)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 V
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hchange v) hint]
  simp [A, hV.ne']
  ring

theorem cosineWindowWeight_log_linear_lower {A V L : ℝ} (hA : 0 ≤ A) (hAV : A ≤ V) (hVL : V ≤ L) :
    L * (4 * V / Real.pi ^ 2 - A) - V ^ 2 / Real.pi ^ 2 ≤
      ∫ v in A..V, cosineWindowWeight (v / V) * (L - v) := by
  have hVn := hA.trans hAV
  rcases eq_or_lt_of_le hVn with hV | hV
  · have hAz : A = 0 := by linarith
    simp [hV.symm, hAz]
  let w (v : ℝ) := cosineWindowWeight (v / V)
  have hw : Continuous w := cosineWindowWeight_continuous.comp (continuous_id.div_const V)
  have hi : Continuous (fun v : ℝ => w v * (L - v)) := hw.mul (continuous_const.sub continuous_id)
  have htotal : (∫ v in (0 : ℝ)..V, w v * (L - v)) =
      L * (4 * V / Real.pi ^ 2) - V ^ 2 / Real.pi ^ 2 := by
    calc
      _ = ∫ v in (0 : ℝ)..V, L * w v - v * w v := by
        apply intervalIntegral.integral_congr
        intro v _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (f := fun v => L * w v) (g := fun v => v * w v)
          ((hw.const_mul L).intervalIntegrable _ _)
          ((continuous_id.mul hw).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
        rw [show (∫ v in (0 : ℝ)..V, w v) = _ from cosineWindowWeight_integral hV,
          show (∫ v in (0 : ℝ)..V, v * w v) = _ from cosineWindowWeight_first_moment hV]
  have hpre : (∫ v in (0 : ℝ)..A, w v * (L - v)) ≤ A * L := by
    calc
      _ ≤ ∫ _v in (0 : ℝ)..A, L := by
        apply intervalIntegral.integral_mono_on hA (hi.intervalIntegrable _ _)
          intervalIntegrable_const
        intro v hv
        have hvV := hv.2.trans hAV
        have hw1 := cosineWindowWeight_le_one (div_nonneg hv.1 hV.le) ((div_le_one hV).mpr hvV)
        calc
          _ ≤ 1 * (L - v) := mul_le_mul_of_nonneg_right hw1 (sub_nonneg.mpr (hvV.trans hVL))
          _ ≤ _ := by linarith [hv.1]
      _ = _ := by simp [smul_eq_mul]
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (μ := MeasureTheory.volume) 0 A)
    (hi.intervalIntegrable (μ := MeasureTheory.volume) A V)
  change (∫ v in (0 : ℝ)..A, w v * (L - v)) + (∫ v in A..V, w v * (L - v)) =
    (∫ v in (0 : ℝ)..V, w v * (L - v)) at hsum
  change _ ≤ ∫ v in A..V, w v * (L - v)
  linarith only [hsum, hpre, htotal]

theorem cosineWindowWeight_log_density_change {X : ℝ} (hX : 0 < X) (A V : ℝ) :
    (∫ y in X * Real.exp (-V)..X * Real.exp (-A),
      cosineWindowWeight (Real.log (X / y) / V) * Real.log y / y) =
      ∫ v in A..V, cosineWindowWeight (v / V) * (Real.log X - v) := by
  rw [← integral_exponential_log_measure (fun y => cosineWindowWeight (Real.log (X / y) / V) * Real.log y) hX A V]
  apply intervalIntegral.integral_congr
  intro v _
  have hexp := Real.exp_pos (-v)
  dsimp only
  rw [Real.log_div hX.ne' (mul_pos hX hexp).ne', Real.log_mul hX.ne' hexp.ne', Real.log_exp]
  simp [sub_eq_add_neg]

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths
open MeasureTheory Set

noncomputable def windowProfile (X V t : ℝ) := cosineWindowWeight (Real.log (X / t) / V)
noncomputable def reflectedWindowEnergy (X V δ : ℝ) :=
  let a := X * Real.exp (-V)
  ∫ t in a..X-a, mirrorWeight X (windowProfile X V) t * (primeDensity δ t - 1)^2

private theorem integral_mirror {X a : ℝ} {w : ℝ → ℝ} (ha : a ≤ X / 2)
    (hw : ContinuousOn w (Icc a (X / 2))) :
    (∫ t in a..X-a, mirrorWeight X w t) = 2 * ∫ t in a..X/2, w t := by
  have hb : a ≤ X - a := by linarith
  have hc : ContinuousOn (mirrorWeight X w) (uIcc a (X-a)) := by
    rw [uIcc_of_le hb]
    apply hw.comp (continuous_id.min (continuous_const.sub continuous_id)).continuousOn
    intro t ht
    change min t (X-t) ∈ Icc a (X/2)
    constructor
    · exact le_min ht.1 (by linarith [ht.2])
    · rcases le_total t (X / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
  rw [integral_fold ha hc.intervalIntegrable, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le ha] at ht
  have h' : t ≤ X - t := by linarith [ht.2]
  dsimp [mirrorWeight]
  rw [sub_sub_cancel, min_eq_left h', min_eq_right h']
  ring

private theorem windowProfile_domain {X V : ℝ} (hx : 0 < X) (hV : 0 < V)
    {t : ℝ} (ht : t ∈ Icc (X * Real.exp (-V)) (X/2)) :
    Real.log (X/t) / V ∈ Icc 0 1 := by
  have ha := mul_pos hx (Real.exp_pos (-V))
  have htpos := ha.trans_le ht.1
  have hlow : 1 ≤ X/t := (one_le_div htpos).mpr (by linarith [ht.2])
  have hu : X/t ≤ Real.exp V := by
    apply (div_le_iff₀ htpos).mpr
    have h := mul_le_mul_of_nonneg_left ht.1 (Real.exp_pos V).le
    rw [Real.exp_neg] at h
    convert h using 1 <;> field_simp
  refine ⟨div_nonneg (Real.log_nonneg hlow) hV.le, (div_le_one hV).mpr ?_⟩
  exact (Real.log_le_log (div_pos hx htpos) hu).trans_eq (Real.log_exp _)

private theorem windowProfile_continuousOn {X V : ℝ} (hx : 0 < X) :
    ContinuousOn (windowProfile X V) (Icc (X * Real.exp (-V)) (X/2)) := by
  intro t ht
  have htpos := (mul_pos hx (Real.exp_pos (-V))).trans_le ht.1
  exact cosineWindowWeight_continuous.continuousAt.comp_continuousWithinAt
    (((continuousWithinAt_const.div continuousWithinAt_id htpos.ne').log
      (div_pos hx htpos).ne').div_const V)

private theorem windowProfile_monotoneOn {X V : ℝ} (hx : 0 < X) (hV : 0 < V) :
    MonotoneOn (windowProfile X V) (Icc (X * Real.exp (-V)) (X/2)) := by
  intro u hu v hv huv
  have hupos := (mul_pos hx (Real.exp_pos (-V))).trans_le hu.1
  have hvpos := hupos.trans_le huv
  apply cosineWindowWeight_antitoneOn (windowProfile_domain hx hV hv) (windowProfile_domain hx hV hu)
  exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos hx hvpos)
    (div_le_div_of_nonneg_left hx.le hupos huv)) hV.le

theorem cosine_cover_with_gain {X δ : ℝ} (hRH : RiemannHypothesis)
    (hX : 4 * 10 ^ 18 ≤ X) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hempty : ¬ ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + δ * X ∧ Represented n) :
    let L := Real.log X
    let V := 3 * Real.sqrt L
    let ε : ℝ := 3/10000
    2 * X * (1/2 - (955/100) / V^2 - Real.exp (-V)) - 2 * δ * X -
        Real.sqrt X * L^2 / (2 * Real.pi) +
        (δ⁻¹ * ((1-ε) * (L * (4*V/Real.pi^2 - 6) - V^2/Real.pi^2) -
          L * (2*ε*(1+δ))) - 4 * ((1+ε)*((1+δ)*(X*Real.exp (-6)))))
      ≤ reflectedWindowEnergy X V δ := by
  let L := Real.log X
  let V := 3 * Real.sqrt L
  let ε : ℝ := 3 / 10000
  let a := X * Real.exp (-V)
  let b := X * Real.exp (-6)
  let w := windowProfile X V
  have hx : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hlog : 9 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^16)
      (le_trans (by norm_num : (2:ℝ)^16 ≤ 4 * 10^18) hX)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    dsimp [L]
    linarith [Real.log_two_gt_d9]
  have hs : 3 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
  have hVL : V ≤ L := by
    dsimp [V]
    nlinarith only [Real.sq_sqrt (show 0 ≤ L by linarith), mul_nonneg (Real.sqrt_nonneg L) (sub_nonneg.mpr hs)]
  have hV6 : 6 ≤ V := by dsimp [V]; linarith
  have hV : 0 < V := by linarith
  have hp2 : Real.log 2 ≤ 6 := by linarith [Real.log_two_lt_d9]
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hV6)) hx.le
  have hbp : b ≤ X / 2 := by
    have hh := Real.exp_le_exp.mpr (neg_le_neg hp2)
    rw [Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
    have h' := mul_le_mul_of_nonneg_left hh hx.le
    simpa only [div_eq_mul_inv] using h'
  have hap := hab.trans hbp
  have ha2 : 2 ≤ a := (by norm_num : (2:ℝ) ≤ 2^32).trans (logWindowSupportThreshold hX)
  have hw := windowProfile_continuousOn (V := V) hx
  have hm := windowProfile_monotoneOn hx hV
  have hweight (t : ℝ) (ht : t ∈ Icc a (X/2)) : 0 ≤ w t ∧ w t ≤ 1 :=
    ⟨cosineWindowWeight_nonneg (windowProfile_domain hx hV ht).1 (windowProfile_domain hx hV ht).2,
      cosineWindowWeight_le_one (windowProfile_domain hx hV ht).1 (windowProfile_domain hx hV ht).2⟩
  have hcov := weighted_cover_lower (w := w) hRH hX hδ hδ1 (a := a) le_rfl hap hw hm
    (hweight _ (left_mem_Icc.mpr hap)).1 (hweight _ (right_mem_Icc.mpr hap)).2 hempty
  have hmass := cosineWindowWeight_mass_lower (hp2.trans hV6)
  have hmassW : 2 * X * (1/2 - (955/100)/V^2 - Real.exp (-V)) ≤
      ∫ t in a..X-a, mirrorWeight X w t := by
    rw [integral_mirror hap hw]
    change _ ≤ 2 * ∫ t in X * Real.exp (-V)..X/2, cosineWindowWeight (Real.log (X/t) / V)
    rw [cosineWindowWeight_half_mass hx]
    linarith only [mul_le_mul_of_nonneg_left hmass hx.le]
  have hxb : 2 ≤ X-b := by linarith
  have hsub : Icc a b ⊆ Icc a (X/2) := Icc_subset_Icc le_rfl hbp
  have hlogY := integral_linear_residual (w := w) (ε := ε) hδ ha2 hab hxb
    (by norm_num [ε]) (fun t ht => thetaErrorOnWindow hRH hX ht.1)
    (hw.mono hsub) (hm.mono hsub)
    (hweight _ (left_mem_Icc.mpr hap)).1 (hweight _ ⟨hab, hbp⟩).2 hempty
  have hchange : (∫ t in a..b, w t * Real.log t / t) =
      ∫ v in (6:ℝ)..V, cosineWindowWeight (v / V) * (L - v) :=
    cosineWindowWeight_log_density_change hx 6 V
  rw [hchange] at hlogY
  have hkernel := cosineWindowWeight_log_linear_lower (by norm_num : (0:ℝ) ≤ 6) hV6 hVL
  have hcostlog : Real.log b ≤ L := Real.log_le_log (mul_pos hx (Real.exp_pos _)) (by linarith)
  have hcost := mul_le_mul_of_nonneg_right hcostlog (show 0 ≤ 2*ε*(1+δ) by dsimp [ε]; positivity)
  have hscaled := mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left hkernel (show 0 ≤ 1-ε by norm_num [ε])) hcost)
    (inv_nonneg.mpr hδ.le)
  let res (t : ℝ) := w t * (primeDensity δ t + primeDensity δ (X-t) - 2)^2
  have hr : (∫ t in a..b, res t) ≤ ∫ t in a..X/2, res t := by
    apply intervalIntegral.integral_mono_interval le_rfl hab hbp
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (hweight _ ⟨ht.1.le, ht.2⟩).1 (sq_nonneg _)
    · apply (residual_intervalIntegrable hδ (by linarith : 0 < a) hap (by linarith)).continuousOn_mul
      rwa [uIcc_of_le hap]
  change _ ≤ ∫ t in a..X-a, mirrorWeight X w t * (primeDensity δ t - 1)^2
  change _ ≤ ∫ t in a..b, res t at hlogY
  change _ + (∫ t in a..X/2, res t) ≤ _ at hcov
  change 2 * X * (1/2 - (955/100)/V^2 - Real.exp (-V)) - 2 * δ * X -
    Real.sqrt X * L^2 / (2 * Real.pi) + (δ⁻¹ * ((1-ε)*(L*(4*V/Real.pi^2-6)-V^2/Real.pi^2) -
    L*(2*ε*(1+δ))) - 4*((1+ε)*((1+δ)*b))) ≤ _
  linarith only [hmassW, hcov, hr, hlogY, hscaled]

end Conjectures.Goldbach.FourFifths



namespace Conjectures.Goldbach.FourFifths


open Complex SchoenfeldRH

theorem xiZero_order_pos {ρ : ℂ} (hρ : riemannXi ρ = 0) : 0 < analyticOrderNatAt riemannXi ρ := by
  have hf := Complex.differentiable_riemannXi
  have hnt := Complex.Hadamard.analyticOrderAt_ne_top_of_exists_ne_zero hf riemannXi_nontrivial ρ
  have hn := (hf.analyticAt ρ).analyticOrderAt_ne_zero.mpr hρ
  apply Nat.pos_of_ne_zero
  intro hz
  apply hn
  rw [← Nat.cast_analyticOrderNatAt hnt, hz]
  rfl

theorem xiZero_norm_sq_lower (hRH : RiemannHypothesis) (ρ : {z : ℂ // riemannXi z = 0}) :
    40 ≤ ‖(ρ : ℂ)‖ ^ 2 := by
  classical
  let term (q : {z : ℂ // riemannXi z = 0}) := (analyticOrderNatAt riemannXi q : ℝ) / ‖(q : ℂ)‖ ^ 2
  have hs : Summable term := summable_zero_inv_norm_sq hRH
  have ht : ∑' q, term q ≤ 1 / 20 := tsum_zero_inv_norm_sq_le hRH
  have hn (q : {z : ℂ // riemannXi z = 0}) : 1 ≤ (analyticOrderNatAt riemannXi q : ℝ) := by
    exact_mod_cast xiZero_order_pos q.2
  have hnorm (q : {z : ℂ // riemannXi z = 0}) := norm_sq_of_re_eq_half (riemannXi_zero_re_of_RH hRH q.2)
  have hd : 0 < ‖(ρ : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (riemannXi_zero_ne_zero ρ.2))
  have hnon (q : {z : ℂ // riemannXi z = 0}) : 0 ≤ term q := by dsimp [term]; positivity
  have hsingle := (hs.sum_le_tsum ({ρ} : Finset _) (fun q _ => hnon q)).trans ht
  simp only [Finset.sum_singleton, term] at hsingle
  have h20 : 20 ≤ ‖(ρ : ℂ)‖ ^ 2 := by linarith only [(div_le_iff₀ hd).mp hsingle, hn ρ]
  have him : (ρ : ℂ).im ≠ 0 := by
    intro hz
    have he := hnorm ρ
    rw [hz] at he
    linarith
  let σ : {z : ℂ // riemannXi z = 0} := ⟨1 - (ρ : ℂ), by rw [riemannXi_one_sub, ρ.2]⟩
  have hσ : (σ : ℂ).im = -(ρ : ℂ).im := by simp [σ]
  have hne : ρ ≠ σ := by
    intro he
    have hi := congrArg (fun p : {z : ℂ // riemannXi z = 0} => (p : ℂ).im) he
    change (ρ : ℂ).im = (σ : ℂ).im at hi
    exact him (by linarith only [hi,hσ])
  have hσn : ‖(σ : ℂ)‖ ^ 2 = ‖(ρ : ℂ)‖ ^ 2 := by rw [hnorm σ, hnorm ρ, hσ, neg_sq]
  have hsum := (hs.sum_le_tsum ({ρ, σ} : Finset _) (fun q _ => hnon q)).trans ht
  simp only [Finset.sum_pair hne, term, hσn, ← add_div] at hsum
  linarith only [(div_le_iff₀ hd).mp hsum, hn ρ, hn σ]

theorem xiZero_im_abs_gt_two_pi (hRH : RiemannHypothesis) (ρ : {z : ℂ // riemannXi z = 0}) :
    2 * Real.pi < |(ρ : ℂ).im| := by
  have hn := xiZero_norm_sq_lower hRH ρ
  rw [norm_sq_of_re_eq_half (riemannXi_zero_re_of_RH hRH ρ.2)] at hn
  by_contra! h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (h.trans (show 2 * Real.pi ≤ 2 * (315 / 100 : ℝ) by linarith [Real.pi_lt_d2])) 2
  rw [sq_abs] at hsq
  linarith only [hn,hsq]

theorem xiZero_inv_im_sq_summable_bound (hRH : RiemannHypothesis) :
    Summable (fun ρ : {z : ℂ // riemannXi z = 0} =>
      (analyticOrderNatAt riemannXi ρ : ℝ) / (ρ : ℂ).im ^ 2) ∧
      ∑' ρ : {z : ℂ // riemannXi z = 0}, (analyticOrderNatAt riemannXi ρ : ℝ) / (ρ : ℂ).im ^ 2 ≤ 8 / 159 := by
  let term (ρ : {z : ℂ // riemannXi z = 0}) := (analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2
  have hs : Summable term := summable_zero_inv_norm_sq hRH
  have hbig := hs.mul_left (160 / 159 : ℝ)
  have hcmp (ρ : {z : ℂ // riemannXi z = 0}) :
      (analyticOrderNatAt riemannXi ρ : ℝ) / (ρ : ℂ).im ^ 2 ≤ (160 / 159) * term ρ := by
    have hn := xiZero_norm_sq_lower hRH ρ
    have he := norm_sq_of_re_eq_half (riemannXi_zero_re_of_RH hRH ρ.2)
    have him : 0 < (ρ : ℂ).im ^ 2 := by linarith
    have hnorm : 0 < ‖(ρ : ℂ)‖ ^ 2 := by linarith
    have hi : (1 : ℝ) / (ρ : ℂ).im ^ 2 ≤ (160 / 159) / ‖(ρ : ℂ)‖ ^ 2 := by
      apply (div_le_div_iff₀ him hnorm).mpr
      linarith only [hn,he]
    have h := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannXi ρ))
    dsimp [term]
    convert h using 1 <;> ring
  have hsmall := Summable.of_nonneg_of_le (fun ρ => by positivity) hcmp hbig
  refine ⟨hsmall, (hsmall.tsum_le_tsum hcmp hbig).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ 160 / 159 * (1 / 20) := mul_le_mul_of_nonneg_left (tsum_zero_inv_norm_sq_le hRH) (by positivity)
    _ = _ := by norm_num


theorem twoPi_log_moment_coefficient :
    (Real.log (2 * Real.pi) ^ 2 + 2 * Real.log (2 * Real.pi) + 2) /
      (4 * Real.pi * (2 * Real.pi)) ≤ 3 / 25 := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (2 * Real.pi) / 8 by positivity)
  rw [Real.log_div hπ.ne' (by norm_num : (8 : ℝ) ≠ 0),
    show Real.log 8 = 3 * Real.log 2 by
      rw [← show (2 : ℝ) ^ 3 = 8 by norm_num, Real.log_pow]; norm_num] at hlog
  have hcap : Real.log (2 * Real.pi) ≤ 187 / 100 := by
    linarith only [hlog, Real.log_two_lt_d9, Real.pi_lt_d4]
  have hnon : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_d2])
  have hsq := pow_le_pow_left₀ hnon hcap 2
  have hπsq := pow_le_pow_left₀ (show 0 ≤ (314 / 100 : ℝ) by norm_num)
    (show (314 / 100 : ℝ) ≤ Real.pi by linarith [Real.pi_gt_d2]) 2
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hsq, hcap, hπsq]



open Complex
open Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.Explicit
open Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundCountIdentity

private theorem backlund_xi_normalization : xiF = fun z => (2 : ℂ) * riemannXi z := by
  funext z
  dsimp [xiF, riemannXi]
  ring

private theorem backlund_xi_zero_iff (z : ℂ) : xiF z = 0 ↔ riemannXi z = 0 := by
  simp [backlund_xi_normalization]

theorem xi_order_eq_zeta_at_zero {z : ℂ} (hz : riemannXi z = 0) :
    analyticOrderNatAt riemannXi z = analyticOrderNatAt riemannZeta z := by
  have h := analyticOrderAt_xi_eq_zeta ((backlund_xi_zero_iff z).mpr hz)
  rw [backlund_xi_normalization] at h
  simp only [analyticOrderAt_fun_const_mul (differentiable_riemannXi.analyticAt z),
    OfNat.ofNat_ne_zero, ite_false] at h
  exact congrArg ENat.toNat h

noncomputable def xiPositiveZeros (T : ℝ) : Finset ℂ :=
  if 0 < T then closedPositiveZeros T else ∅

theorem mem_xiPositiveZeros {T : ℝ} {z : ℂ} :
    z ∈ xiPositiveZeros T ↔ riemannXi z = 0 ∧ 0 < z.im ∧ z.im ≤ T := by
  by_cases hT : 0 < T
  · simp only [xiPositiveZeros, hT, ↓reduceIte, mem_closedPositiveZeros_iff hT]
    constructor
    · rintro ⟨hz, hp, hhi⟩
      exact ⟨(backlund_xi_zero_iff z).mp (xiF_eq_zero_of_zeta_zero hp.ne' hz), hp, hhi⟩
    · rintro ⟨hz, hp, hhi⟩
      have hx := (backlund_xi_zero_iff z).mpr hz
      obtain ⟨h0,h1⟩ := xiF_zero_re_strip hx
      exact ⟨(xiF_eq_zero_iff h0 h1).mp hx, hp, hhi⟩
  · simp only [xiPositiveZeros, hT, ↓reduceIte]
    constructor
    · simp
    · rintro ⟨_, hp, hhi⟩
      exact (hT (hp.trans_le hhi)).elim

noncomputable def xiPositiveCount (T : ℝ) : ℕ :=
  ∑ z ∈ xiPositiveZeros T, analyticOrderNatAt riemannXi z

theorem xiPositiveCount_mono : Monotone xiPositiveCount := by
  intro T U hTU
  apply Finset.sum_le_sum_of_subset
  intro z hz
  obtain ⟨hz,hi,hiT⟩ := mem_xiPositiveZeros.mp hz
  exact mem_xiPositiveZeros.mpr ⟨hz, hi, hiT.trans hTU⟩

theorem xiPositiveCount_rvm {T : ℝ} (hT : 3 ≤ T) :
    |(xiPositiveCount T : ℝ) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)| ≤
      (1 / 5) * Real.log T + 5 := by
  classical
  obtain ⟨Z, hm, hbound⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  have hset : Z = xiPositiveZeros T := by
    ext z
    rw [hm, mem_xiPositiveZeros]
    constructor
    · rintro ⟨_, _, hp, ht, hz⟩
      exact ⟨(backlund_xi_zero_iff z).mp (xiF_eq_zero_of_zeta_zero hp.ne' hz), hp, ht⟩
    · rintro ⟨hz, hp, ht⟩
      have hx := (backlund_xi_zero_iff z).mpr hz
      obtain ⟨h0,h1⟩ := xiF_zero_re_strip hx
      exact ⟨h0,h1,hp,ht,(xiF_eq_zero_iff h0 h1).mp hx⟩
  have hcount : xiPositiveCount T = ∑ z ∈ Z, analyticOrderNatAt riemannZeta z := by
    rw [xiPositiveCount, hset]
    apply Finset.sum_congr rfl
    intro z hz
    exact xi_order_eq_zeta_at_zero (mem_xiPositiveZeros.mp hz).1
  rw [hcount]
  linarith only [hbound]

theorem xiPositiveCount_main_error {T : ℝ} (hT : 2 * Real.pi ≤ T) :
    |(xiPositiveCount T : ℝ) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)| ≤ Real.log T + 4 := by
  have h4 : (4 : ℝ) ≤ T := by linarith [Real.pi_gt_three]
  have hL := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hL
  norm_num at hL
  exact (xiPositiveCount_rvm (by linarith : 3 ≤ T)).trans (by linarith [Real.log_two_gt_d9])



open MeasureTheory

private theorem intervalIntegrable_cutoff {g : ℝ → ℝ} {u v : ℝ}
    (hg : IntervalIntegrable g volume u v) (r : ℝ) :
    IntervalIntegrable (fun x => if r ≤ x then g x else 0) volume u v := by
  rw [intervalIntegrable_iff]
  have hi := (intervalIntegrable_iff.mp hg).indicator
    (measurableSet_Ici (a := r))
  have heq : (fun x => if r ≤ x then g x else 0) = (Set.Ici r).indicator g := by
    funext x
    by_cases hx : r ≤ x <;> simp [hx]
  rw [heq]
  exact hi

private theorem integral_cutoff_deriv {g dg : ℝ → ℝ} {a b r : ℝ}
    (har : a ≤ r) (hrb : r ≤ b) (hd : ∀ x ∈ Set.Icc a b, HasDerivAt g (dg x) x)
    (hc : IntervalIntegrable dg volume a b) : (∫ x in a..b, if r ≤ x then dg x else 0) = g b - g r := by
  have hi := (IntervalIntegrable.trans_iff (Set.mem_uIcc_of_le har hrb)).mp hc
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_cutoff hi.1 r) (intervalIntegrable_cutoff hi.2 r)
  have h0 : (∫ x in a..r, if r ≤ x then dg x else 0) = 0 := by
    calc
      _ = ∫ _x in a..r, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_uIoo
        intro x hx
        rw [Set.uIoo_of_le har] at hx
        simp [not_le.mpr hx.2]
      _ = _ := by simp
  rw [← hsplit, h0, zero_add]
  have hend : (∫ x in r..b, if r ≤ x then dg x else 0) = ∫ x in r..b, dg x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hrb] at hx
    simp [hx.1]
  rw [hend]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi.2
  intro x hx
  rw [Set.uIcc_of_le hrb] at hx
  exact hd x ⟨har.trans hx.1, hx.2⟩

theorem finite_count_partial_summation {ι : Type*} (s : Finset ι) (ord weight : ι → ℝ)
    {a b : ℝ} (hloc : ∀ i ∈ s, ord i ∈ Set.Icc a b)
    {g dg : ℝ → ℝ} (hd : ∀ x ∈ Set.Icc a b, HasDerivAt g (dg x) x)
    (hc : IntervalIntegrable dg volume a b) :
    (∑ i ∈ s, weight i * g (ord i)) =
      (∑ i ∈ s, weight i) * g b -
        ∫ t in a..b, (∑ i ∈ s, if ord i ≤ t then weight i else 0) * dg t := by
  classical
  let K (i : ι) (t : ℝ) := weight i * (if ord i ≤ t then dg t else 0)
  have hi (i : ι) : IntervalIntegrable (K i) volume a b :=
    (intervalIntegrable_cutoff hc (ord i)).const_mul (weight i)
  have hK (t : ℝ) : (∑ i ∈ s, if ord i ≤ t then weight i else 0) * dg t = ∑ i ∈ s, K i t := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : ord i ≤ t <;> simp [K,h]
  simp_rw [hK]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hi i), Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [K]
  rw [intervalIntegral.integral_const_mul, integral_cutoff_deriv (hloc i hi).1 (hloc i hi).2 hd hc]
  ring


theorem xiPositiveCount_partial_summation (hRH : RiemannHypothesis) {B : ℝ} (hB : 2 * Real.pi ≤ B)
    {f df : ℝ → ℝ} (hder : ∀ t ∈ Set.Icc (2 * Real.pi) B, HasDerivAt f (df t) t)
    (hint : IntervalIntegrable df MeasureTheory.volume (2 * Real.pi) B) :
    (∑ z ∈ xiPositiveZeros B, (analyticOrderNatAt Complex.riemannXi z : ℝ) * f z.im) =
      (xiPositiveCount B : ℝ) * f B - ∫ t in 2 * Real.pi..B, (xiPositiveCount t : ℝ) * df t := by
  classical
  have hloc (z : ℂ) (hz : z ∈ xiPositiveZeros B) : z.im ∈ Set.Icc (2 * Real.pi) B := by
    obtain ⟨hz,h0,hb⟩ := mem_xiPositiveZeros.mp hz
    have hl := xiZero_im_abs_gt_two_pi hRH ⟨z,hz⟩
    rw [abs_of_pos h0] at hl
    exact ⟨hl.le,hb⟩
  have hs := finite_count_partial_summation (xiPositiveZeros B) Complex.im
    (fun z => (analyticOrderNatAt Complex.riemannXi z : ℝ)) hloc hder hint
  have hcut (t : ℝ) (ht : t ≤ B) :
      (∑ z ∈ xiPositiveZeros B, if z.im ≤ t then (analyticOrderNatAt Complex.riemannXi z : ℝ) else 0) =
        (xiPositiveCount t : ℝ) := by
    have heq : (xiPositiveZeros B).filter (fun z : ℂ => z.im ≤ t) = xiPositiveZeros t := by
      ext z
      rw [Finset.mem_filter, mem_xiPositiveZeros, mem_xiPositiveZeros]
      constructor
      · rintro ⟨⟨h0,h1,_⟩,h2⟩
        exact ⟨h0,h1,h2⟩
      · rintro ⟨h0,h1,h2⟩
        exact ⟨⟨h0,h1,h2.trans ht⟩,h2⟩
    rw [← Finset.sum_filter, heq, xiPositiveCount, Nat.cast_sum]
  have heq : (∫ t in 2 * Real.pi..B, (∑ z ∈ xiPositiveZeros B,
      if z.im ≤ t then (analyticOrderNatAt Complex.riemannXi z : ℝ) else 0) * df t) =
      ∫ t in 2 * Real.pi..B, (xiPositiveCount t : ℝ) * df t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hB] at ht
    dsimp only
    rw [hcut t ht.2]
  rw [heq] at hs
  simpa only [xiPositiveCount, Nat.cast_sum] using hs

noncomputable def rvmMainTerm (t : ℝ) : ℝ :=
  t / (2 * Real.pi) * Real.log (t / (2 * Real.pi * Real.exp 1)) + 7 / 8

theorem rvmMainTerm_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt rvmMainTerm (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) t := by
  have hid := hasDerivAt_id' t
  have hpi : 0 < 2 * Real.pi := by positivity
  have hp : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hlog := (hid.div_const (2 * Real.pi * Real.exp 1)).log (div_pos ht hp).ne'
  have hd := ((hid.div_const (2 * Real.pi)).mul hlog).add_const (7 / 8 : ℝ)
  apply hd.congr_deriv
  rw [← div_div t (2 * Real.pi) (Real.exp 1),
    Real.log_div (div_pos ht hpi).ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [ht.ne',Real.pi_ne_zero,Real.exp_ne_zero]
  ring

theorem xiPositiveCount_rvm_partial_sum (hRH : RiemannHypothesis) {B : ℝ} (hB : 2 * Real.pi ≤ B)
    {f df : ℝ → ℝ} (h0 : f (2 * Real.pi) = 0)
    (hder : ∀ t ∈ Set.Icc (2 * Real.pi) B, HasDerivAt f (df t) t)
    (hdf : ContinuousOn df (Set.Icc (2 * Real.pi) B)) :
    (∑ z ∈ xiPositiveZeros B, (analyticOrderNatAt Complex.riemannXi z : ℝ) * f z.im) =
      ((xiPositiveCount B : ℝ) - rvmMainTerm B) * f B +
      (∫ t in 2 * Real.pi..B, Real.log (t / (2 * Real.pi)) / (2 * Real.pi) * f t) -
      ∫ t in 2 * Real.pi..B, ((xiPositiveCount t : ℝ) - rvmMainTerm t) * df t := by
  let A := 2 * Real.pi
  have hA : 0 < A := by dsimp [A]; positivity
  have hab : A ≤ B := hB
  have hdf' : ContinuousOn df (Set.uIcc A B) := by simpa only [Set.uIcc_of_le hab] using hdf
  have hint := hdf'.intervalIntegrable (μ := MeasureTheory.volume)
  have hdmain (t : ℝ) (ht : t ∈ Set.uIcc A B) := rvmMainTerm_hasDerivAt (hA.trans_le
    ((Set.uIcc_of_le hab) ▸ ht).1)
  have hdm : ContinuousOn (fun t : ℝ => Real.log (t / A) / A) (Set.uIcc A B) := by
    apply ContinuousOn.div_const
    apply (continuous_id.div_const A).continuousOn.log
    intro t ht
    exact (div_pos (hA.trans_le ((Set.uIcc_of_le hab) ▸ ht).1) hA).ne'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdmain
    (fun t ht => hder t ((Set.uIcc_of_le hab) ▸ ht)) (hdm.intervalIntegrable (μ := MeasureTheory.volume)) hint
  rw [h0,mul_zero,sub_zero] at hibp
  have hmon : Monotone (fun t => (xiPositiveCount t : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (xiPositiveCount_mono h)
  have hmainc := HasDerivAt.continuousOn hdmain
  have hsplit : (∫ t in A..B, (((xiPositiveCount t : ℝ) - rvmMainTerm t) * df t)) =
      (∫ t in A..B, (xiPositiveCount t : ℝ) * df t) - ∫ t in A..B, rvmMainTerm t * df t := by
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub (hmon.intervalIntegrable.mul_continuousOn hdf')
      (hmainc.intervalIntegrable.mul_continuousOn hdf')
  rw [xiPositiveCount_partial_summation hRH hB hder hint, hsplit]
  linarith only [hibp]

theorem xiPositiveCount_rvm_sum_upper (hRH : RiemannHypothesis) {B : ℝ} (hB : 2 * Real.pi ≤ B)
    {f df : ℝ → ℝ} (h0 : f (2 * Real.pi) = 0)
    (hder : ∀ t ∈ Set.Icc (2 * Real.pi) B, HasDerivAt f (df t) t)
    (hdf : ContinuousOn df (Set.Icc (2 * Real.pi) B)) :
    (∑ z ∈ xiPositiveZeros B, (analyticOrderNatAt Complex.riemannXi z : ℝ) * f z.im) ≤
      (Real.log B + 4) * |f B| +
      (∫ t in 2 * Real.pi..B, Real.log (t / (2 * Real.pi)) / (2 * Real.pi) * f t) +
      ∫ t in 2 * Real.pi..B, (Real.log t + 4) * |df t| := by
  let A := 2 * Real.pi
  have hA : 0 < A := by dsimp [A]; positivity
  have hab : A ≤ B := hB
  let Q (t : ℝ) := (xiPositiveCount t : ℝ) - rvmMainTerm t
  have hQ (t : ℝ) (ht : A ≤ t) : |Q t| ≤ Real.log t + 4 := xiPositiveCount_main_error ht
  have hdf' : ContinuousOn df (Set.uIcc A B) := by simpa only [Set.uIcc_of_le hab] using hdf
  have hlog : ContinuousOn Real.log (Set.uIcc A B) := continuousOn_id.log fun t ht =>
    (hA.trans_le ((Set.uIcc_of_le hab) ▸ ht).1).ne'
  have hcM : ContinuousOn rvmMainTerm (Set.uIcc A B) := by
    intro t ht
    exact (rvmMainTerm_hasDerivAt (hA.trans_le ((Set.uIcc_of_le hab) ▸ ht).1)).continuousAt.continuousWithinAt
  have hmon : Monotone (fun t => (xiPositiveCount t : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (xiPositiveCount_mono h)
  have hiQ : IntervalIntegrable (fun t => Q t * df t) MeasureTheory.volume A B :=
    (hmon.intervalIntegrable.sub hcM.intervalIntegrable).mul_continuousOn hdf'
  have hibig : IntervalIntegrable (fun t => (Real.log t + 4) * |df t|) MeasureTheory.volume A B :=
    ((hlog.add continuousOn_const).mul hdf'.abs).intervalIntegrable
  have hboundary : Q B * f B ≤ (Real.log B + 4) * |f B| := by
    calc
      _ ≤ |Q B * f B| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hQ B hab) (abs_nonneg _)
  have hint : -(∫ t in A..B, Q t * df t) ≤ ∫ t in A..B, (Real.log t + 4) * |df t| := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on hab hiQ.neg hibig
    intro t ht
    calc
      _ ≤ |Q t * df t| := neg_le_abs _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hQ t ht.1) (abs_nonneg _)
  rw [xiPositiveCount_rvm_partial_sum hRH hB h0 hder hdf]
  linarith only [hboundary, hint]

theorem xiPositiveCount_rvm_tsum_upper (hRH : RiemannHypothesis) {f df : ℝ → ℝ}
    (h0 : f (2 * Real.pi) = 0) (hf : ∀ t, 2 * Real.pi ≤ t → 0 ≤ f t)
    (hd : ∀ t, 2 * Real.pi ≤ t → HasDerivAt f (df t) t)
    (hdf : ContinuousOn df (Set.Ici (2 * Real.pi)))
    (hboundary : Filter.Tendsto (fun B => (Real.log B + 4) * |f B|) Filter.atTop (nhds 0))
    (hmass : MeasureTheory.IntegrableOn (fun t => Real.log (t / (2 * Real.pi)) / (2 * Real.pi) * f t)
      (Set.Ioi (2 * Real.pi)))
    (herr : MeasureTheory.IntegrableOn (fun t => (Real.log t + 4) * |df t|) (Set.Ioi (2 * Real.pi))) :
    let w (z : {z : ℂ // Complex.riemannXi z = 0 ∧ 0 < z.im}) :=
      (analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) * f (z : ℂ).im
    Summable w ∧ ∑' z, w z ≤
      (∫ t in Set.Ioi (2 * Real.pi), Real.log (t / (2 * Real.pi)) / (2 * Real.pi) * f t) +
      ∫ t in Set.Ioi (2 * Real.pi), (Real.log t + 4) * |df t| := by
  classical
  let Z := {z : ℂ // Complex.riemannXi z = 0 ∧ 0 < z.im}
  let A := 2 * Real.pi
  let W (z : ℂ) := (analyticOrderNatAt Complex.riemannXi z : ℝ) * f z.im
  have hloc {z : ℂ} (hz : Complex.riemannXi z = 0) (hi : 0 < z.im) : A ≤ z.im := by
    have h := xiZero_im_abs_gt_two_pi hRH ⟨z,hz⟩
    rw [abs_of_pos hi] at h
    exact h.le
  have hw (z : Z) : 0 ≤ W z := mul_nonneg (Nat.cast_nonneg _) (hf _ (hloc z.2.1 z.2.2))
  have hbound (s : Finset Z) : (∑ z ∈ s, W z) ≤
      (∫ t in Set.Ioi A, Real.log (t / A) / A * f t) + ∫ t in Set.Ioi A, (Real.log t + 4) * |df t| := by
    have hlim := (hboundary.add (intervalIntegral_tendsto_integral_Ioi A hmass Filter.tendsto_id)).add
      (intervalIntegral_tendsto_integral_Ioi A herr Filter.tendsto_id)
    simp only [zero_add] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop A,
      Filter.eventually_ge_atTop (∑ z ∈ s, |(z : ℂ).im|)] with B hB hbig
    have hsub : s.map (⟨Subtype.val,Subtype.val_injective⟩ : Z ↪ ℂ) ⊆ xiPositiveZeros B := by
      intro q hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hq
      have hi : |(z : ℂ).im| ≤ ∑ y ∈ s, |(y : ℂ).im| :=
        Finset.single_le_sum (s := s) (fun (y : Z) _ => abs_nonneg (y : ℂ).im) hz
      exact mem_xiPositiveZeros.mpr ⟨z.2.1, z.2.2, (le_abs_self _).trans (hi.trans hbig)⟩
    calc
      _ = ∑ z ∈ s.map (⟨Subtype.val,Subtype.val_injective⟩ : Z ↪ ℂ), W z := by simp
      _ ≤ ∑ z ∈ xiPositiveZeros B, W z := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro z hz _
        obtain ⟨hz, hp, _⟩ := mem_xiPositiveZeros.mp hz
        exact mul_nonneg (Nat.cast_nonneg _) (hf _ (hloc hz hp))
      _ ≤ _ := xiPositiveCount_rvm_sum_upper hRH hB h0 (fun t ht => hd t ht.1)
        (hdf.mono (fun _ ht => ht.1))
  exact ⟨summable_of_sum_le hw hbound, Real.tsum_le_of_sum_le hw hbound⟩

theorem xi_order_reflection (z : ℂ) :
    analyticOrderNatAt Complex.riemannXi (1 - z) = analyticOrderNatAt Complex.riemannXi z := by
  let r (x : ℂ) := 1 - x
  have hr : AnalyticAt ℂ r z := by dsimp [r]; fun_prop
  have hdr : deriv r z = -1 := ((hasDerivAt_id' z).const_sub 1).deriv
  have hcomp : Complex.riemannXi ∘ r = Complex.riemannXi := funext Complex.riemannXi_one_sub
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := Complex.riemannXi) hr
    (show deriv r z ≠ 0 by rw [hdr]; norm_num)
  rw [hcomp] at h
  exact congrArg ENat.toNat h.symm

theorem xiZero_reflect_hasSum {f : ℝ → ℝ} {M : ℝ} (hRH : RiemannHypothesis)
    (hM : HasSum (fun z : {z : ℂ // Complex.riemannXi z = 0 ∧ 0 < z.im} =>
      (analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) * f (z : ℂ).im) M) :
    HasSum (fun z : {z : ℂ // Complex.riemannXi z = 0} =>
      (analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) * f |(z : ℂ).im|) (2 * M) := by
  classical
  let P := {z : ℂ // Complex.riemannXi z = 0 ∧ 0 < z.im}
  let Z := {z : ℂ // Complex.riemannXi z = 0}
  let p (x : P) : Z := ⟨(x : ℂ),x.2.1⟩
  let n (x : P) : Z := ⟨1 - (x : ℂ), (Complex.riemannXi_one_sub _).trans x.2.1⟩
  let Φ : P ⊕ P → Z := Sum.elim p n
  have hcn (x : P) : ((n x : Z) : ℂ).im = -(x : ℂ).im := by simp [n]
  have hcross (x y : P) : p x ≠ n y := by
    intro heq
    have h := congrArg (fun z : Z => (z : ℂ).im) heq
    change (x : ℂ).im = ((n y : Z) : ℂ).im at h
    linarith only [h, hcn y, x.2.2, y.2.2]
  have hbi : Function.Bijective Φ := by
    constructor
    · rintro (x|x) (y|y) h
      · apply congrArg Sum.inl
        exact Subtype.ext (congrArg (fun z : Z => (z : ℂ)) h)
      · exact (hcross x y h).elim
      · exact (hcross y x h.symm).elim
      · apply congrArg Sum.inr
        apply Subtype.ext
        have he := congrArg (fun z : Z => (z : ℂ)) h
        change 1 - (x : ℂ) = 1 - (y : ℂ) at he
        exact sub_right_inj.mp he
    · intro z
      by_cases hp : 0 < (z : ℂ).im
      · exact ⟨Sum.inl ⟨(z : ℂ),z.2,hp⟩,rfl⟩
      · have hn : (z : ℂ).im < 0 := by
          have hab := xiZero_im_abs_gt_two_pi hRH z
          rw [abs_of_nonpos (not_lt.mp hp)] at hab
          linarith [Real.pi_pos]
        refine ⟨Sum.inr ⟨1 - (z : ℂ), (Complex.riemannXi_one_sub _).trans z.2, ?_⟩, ?_⟩
        · simpa using neg_pos.mpr hn
        · apply Subtype.ext
          change 1 - (1 - (z : ℂ)) = (z : ℂ)
          simp
  let e := Equiv.ofBijective Φ hbi
  let W (z : Z) := (analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) * f |(z : ℂ).im|
  change HasSum W (2 * M)
  rw [two_mul]
  apply e.hasSum_iff.mp
  apply HasSum.sum
  · convert hM using 1
    funext x
    change (analyticOrderNatAt Complex.riemannXi (x : ℂ) : ℝ) * f |(x : ℂ).im| = _
    rw [abs_of_pos x.2.2]
  · convert hM using 1
    funext x
    change (analyticOrderNatAt Complex.riemannXi (1-(x : ℂ)) : ℝ) * f |(1-(x : ℂ)).im| = _
    simp [xi_order_reflection, abs_of_pos x.2.2]

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

noncomputable def normalizedCoverLower (X : ℝ) :=
  let L := Real.log X
  let V := 3 * Real.sqrt L
  let H := (4 / 5) * L ^ 2
  let δ := H / X
  let ε : ℝ := 3/10000
  1 - (191 / 10) / V^2 - 2 * Real.exp (-V) - 2*δ -
    L^2 / (2*Real.pi*Real.sqrt X) +
    ((1-ε)*(L*(4*V/Real.pi^2-6)-V^2/Real.pi^2) - L*(2*ε*(1+δ))) / H -
    4 * (1+ε)*(1+δ)*Real.exp (-6)

theorem exists_of_reflected_energy_upper {X : ℝ} (hX : 4 * 10^18 ≤ X) (hX' : X ≤ 10^44)
    (hRH : RiemannHypothesis)
    (hupper : reflectedWindowEnergy X (3*Real.sqrt (Real.log X)) ((4/5*Real.log X^2)/X) / X
      < normalizedCoverLower X) :
    ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + 4/5*Real.log X^2 ∧ Represented n := by
  let L := Real.log X
  let V := 3*Real.sqrt L
  let H := 4/5*L^2
  let δ := H/X
  let ε : ℝ := 3/10000
  have hx : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hL : 0 < L := Real.log_pos (lt_of_lt_of_le (by norm_num) hX)
  have hl := Real.log_le_log hx hX'
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hL' : L ≤ 396 := by dsimp [L]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have hHpos : 0 < H := by dsimp [H]; positivity
  have hd : 0 < δ := div_pos hHpos hx
  have hd1 : δ ≤ 1 := by
    apply (div_le_one hx).mpr
    dsimp [H]
    have hs := pow_le_pow_left₀ hL.le hL' 2
    norm_num at hs
    linarith only [hs, hX]
  have hdx : δ * X = H := div_mul_cancel₀ H hx.ne'
  by_contra hno
  have hempty : ¬ ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + δ * X ∧ Represented n := by
    rwa [hdx]
  have hlower := cosine_cover_with_gain hRH hX hd hd1 hempty
  have hroot := Real.sqrt_pos.mpr hx
  have he := Real.sq_sqrt hx.le
  let E := reflectedWindowEnergy X V δ
  change E / X < normalizedCoverLower X at hupper
  have ht := (div_lt_iff₀ hx).mp hupper
  have hnorm : normalizedCoverLower X * X =
      2 * X * (1/2 - (955/100) / V^2 - Real.exp (-V)) - 2 * δ * X -
        Real.sqrt X * L^2 / (2 * Real.pi) +
        (δ⁻¹ * ((1-ε) * (L*(4*V/Real.pi^2 - 6) - V^2/Real.pi^2) -
          L*(2*ε*(1+δ))) - 4*((1+ε)*((1+δ)*(X*Real.exp (-6))))) := by
    have hid : δ⁻¹ = X / H := by dsimp [δ]; rw [inv_div]
    have hs : X / Real.sqrt X = Real.sqrt X := by
      apply (div_eq_iff hroot.ne').mpr
      nlinarith only [he]
    change (1 - (191/10)/V^2 - 2*Real.exp (-V) - 2*δ - L^2/(2*Real.pi*Real.sqrt X) +
      ((1-ε)*(L*(4*V/Real.pi^2-6)-V^2/Real.pi^2)-L*(2*ε*(1+δ)))/H -
      4*(1+ε)*(1+δ)*Real.exp (-6))*X = _
    rw [hid]
    rw [div_eq_mul_inv] at hs
    linear_combination (norm := ring_nf) -(L^2/(2*Real.pi)) * hs
  rw [hnorm] at ht
  exact (not_lt_of_ge hlower) ht

end Conjectures.Goldbach.FourFifths



namespace Conjectures.Goldbach.FourFifths
open MeasureTheory Set Complex

private noncomputable def sincLaplace (s t : ℝ) :=
  (2*s) * (Real.exp ((-(2*s))*t) - Real.exp ((-(2*s))*t) * Real.cos (2*t))

private theorem sincLaplace_right {s : ℝ} (hs : 0 < s) :
    IntegrableOn (sincLaplace s) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), sincLaplace s t) = (1+s^2)⁻¹ := by
  let z : ℂ := ⟨-(2*s),2⟩
  have hz : z.re < 0 := by dsimp [z]; linarith
  have hzint := integrableOn_exp_mul_complex_Ioi hz 0
  have hzer : ∀ t : ℝ, (Complex.exp (z * (t:ℂ))).re =
      Real.exp ((-(2*s))*t) * Real.cos (2*t) := by
    intro t
    simp [Complex.exp_re, Complex.mul_re, Complex.mul_im, z]
  have hcos : IntegrableOn (fun t : ℝ => Real.exp ((-(2*s))*t) * Real.cos (2*t)) (Ioi 0) := by
    simpa only [RCLike.re_to_complex, hzer] using hzint.re
  have hr := integrableOn_exp_mul_Ioi (by linarith : -(2*s) < 0) 0
  refine ⟨(hr.sub hcos).const_mul _, ?_⟩
  have hi : (∫ t in Ioi (0:ℝ), Real.exp ((-(2*s))*t) * Real.cos (2*t)) =
      (-(1:ℂ)/z).re := by
    have h := integral_re hzint.integrable
    simpa only [RCLike.re_to_complex, hzer, integral_exp_mul_complex_Ioi hz, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero] using h
  unfold sincLaplace
  rw [integral_const_mul, integral_sub hr hcos, integral_exp_mul_Ioi (by linarith), hi]
  simp only [mul_zero, Real.exp_zero, neg_div, one_div, Complex.neg_re, Complex.inv_re,
    Complex.normSq_apply, z]
  field_simp
  <;> ring

private theorem sincLaplace_left {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioi (0:ℝ), sincLaplace s t) = (Real.sin t/t)^2 := by
  calc
    _ = ∫ s in Ioi (0:ℝ), (2*(1-Real.cos (2*t))) * (s * Real.exp (-((2*t)*s))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      simp only [sincLaplace, show (-(2*s))*t = -((2*t)*s) by ring]
      ring
    _ = _ := by
      rw [integral_const_mul]
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 2*t)
        (by norm_num) (by positivity)
      norm_num [Real.Gamma_nat_eq_factorial] at h
      rw [h, show 1 - Real.cos (2*t) = 2 * Real.sin t ^ 2 by
        rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq t]]
      ring

theorem sinc_sq_half_line :
    IntegrableOn (fun t : ℝ => (Real.sin t/t)^2) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), (Real.sin t/t)^2) = Real.pi / 2 := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hsmeas : AEStronglyMeasurable (Function.uncurry sincLaplace) (μ.prod μ) :=
    (show Continuous (Function.uncurry sincLaplace) by unfold Function.uncurry sincLaplace; fun_prop).aestronglyMeasurable
  have hp : Integrable (Function.uncurry sincLaplace) (μ.prod μ) := by
    apply (integrable_prod_iff hsmeas).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with s hs
      exact (sincLaplace_right hs).1
    · apply ((integrable_inv_one_add_sq).integrableOn (s := Ioi (0:ℝ))).congr
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with s hs
      refine (sincLaplace_right hs).2.symm.trans (integral_congr_ae ?_)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t _
      have hnn : 0 ≤ sincLaplace s t := by
        unfold sincLaplace
        apply mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hs))
        apply sub_nonneg.mpr
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left (Real.cos_le_one (2*t)) (Real.exp_pos ((-(2*s))*t)).le)
      exact (Real.norm_of_nonneg hnn).symm
  have hleft : (fun t => ∫ s, sincLaplace s t ∂μ) =ᵐ[μ] fun t => (Real.sin t/t)^2 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    exact sincLaplace_left ht
  refine ⟨hp.integral_prod_right.congr hleft, ?_⟩
  rw [← integral_congr_ae hleft, ← integral_integral_swap hp]
  have hr : (fun s => ∫ t, sincLaplace s t ∂μ) =ᵐ[μ] fun s => (1+s^2)⁻¹ := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with s hs
    exact (sincLaplace_right hs).2
  rw [integral_congr_ae hr]
  simpa [μ] using (integral_Ioi_inv_one_add_sq (i := (0:ℝ)))

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths
open MeasureTheory Set

private theorem exp_nat_moment (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioi (0:ℝ), x^n * Real.exp (-(r*x))) =
      (1/r)^(n+1) * (n.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((n+1:ℕ):ℝ)) (r := r) (by positivity) hr
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast,
    Real.Gamma_nat_eq_factorial] at h
  rw [show (n:ℝ)+1 = ((n+1:ℕ):ℝ) by simp, Real.rpow_natCast] at h
  exact h

theorem log_moment_above_one (n : ℕ) :
    (∫ t in Ioi (1:ℝ), (Real.log t)^n / t^2) = n.factorial := by
  have hg := integral_comp_exp_Ioi (fun t => Real.log t ^ n / t^2) 0
  rw [Real.exp_zero] at hg
  rw [← hg]
  calc
    _ = ∫ x in Ioi (0:ℝ), x^n * Real.exp (-(1*x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      simp [Real.log_exp, Real.exp_neg, smul_eq_mul, div_eq_mul_inv, pow_two,
        mul_left_comm, mul_comm]
    _ = _ := by simpa using (exp_nat_moment n (r := 1) (by norm_num))

theorem log_moment_below_one (n m : ℕ) :
    (∫ t in Ioo (0:ℝ) 1, (-Real.log t)^n * t^m) =
      (1/(m+1 : ℝ))^(n+1) * (n.factorial:ℝ) := by
  let f (x : ℝ) := Real.exp (-x)
  let g (t : ℝ) := (-Real.log t)^n * t^m
  have him : f '' Ioi 0 = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨Real.exp_pos _, ?_⟩
      exact Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr hu)
    · intro ht
      refine ⟨-Real.log t, neg_pos.mpr (Real.log_neg ht.1 ht.2), ?_⟩
      dsimp [f]
      rw [neg_neg, Real.exp_log ht.1]
  have hd (x : ℝ) : HasDerivAt f (-Real.exp (-x)) x := by
    simpa [f] using (hasDerivAt_id' x).neg.exp
  have hinj : InjOn f (Ioi 0) := fun _ _ _ _ h => neg_injective (Real.exp_injective h)
  change (∫ t in Ioo (0:ℝ) 1, g t) = _
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (hd x).hasDerivWithinAt) hinj g]
  calc
    _ = ∫ x in Ioi (0:ℝ), x^n * Real.exp (-(((m:ℝ)+1)*x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      simp only [abs_neg, abs_of_pos (Real.exp_pos _), f, g, Real.log_exp, neg_neg, smul_eq_mul]
      rw [← Real.exp_nat_mul]
      have e : -(((m:ℝ)+1)*x) = -x + (m:ℝ)*(-x) := by ring
      rw [e, Real.exp_add]
      ring
    _ = _ := exp_nat_moment n (by positivity)

theorem sinc_near_one_log_bound {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (Real.sin t/t)^2 * Real.log t ≤ (1 - t^2/3)*Real.log t := by
  have hlo : 1-t^2/6 ≤ Real.sin t/t := by
    apply (le_div_iff₀ ht.1).mpr
    linarith only [Real.sin_ge_sub_cube ht.1.le]
  have htn := mul_le_mul_of_nonneg_right ht.2.le ht.1.le
  have hnn : 0 ≤ 1-t^2/6 := by nlinarith [ht.2]
  have hs := sq_le_sq₀ hnn (hnn.trans hlo) |>.mpr hlo
  apply mul_le_mul_of_nonpos_right _ (Real.log_nonpos ht.1.le ht.2.le)
  nlinarith only [hs, sq_nonneg (t^2/6)]

private theorem sinc_log_square_envelope (t : ℝ) (ht : 0 < t) :
    (Real.sin t / t)^2 ≤ 1 ∧ (Real.sin t / t)^2 ≤ 1 / t^2 := by
  rw [div_pow]
  have hsin : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
  have h1 := Real.abs_sin_le_one t
  constructor
  · apply (div_le_one (sq_pos_of_pos ht)).mpr
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin 2
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    simpa using pow_le_pow_left₀ (abs_nonneg _) h1 2

theorem sinc_log_second_upper :
    let F (t : ℝ) := (Real.sin t / t)^2 * Real.log t ^ 2
    IntegrableOn F (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), F t) ≤ 4 := by
  let F (t : ℝ) := (Real.sin t / t)^2 * Real.log t ^ 2
  have hmeas : Measurable F := by dsimp [F]; fun_prop
  have hlo : (∫ t in Ioc (0:ℝ) 1, Real.log t ^ 2) = 2 := by
    rw [integral_Ioc_eq_integral_Ioo]
    simpa using log_moment_below_one 2 0
  have hhi : (∫ t in Ioi (1:ℝ), Real.log t ^ 2 / t^2) = 2 := by
    simpa using log_moment_above_one 2
  have hli : IntegrableOn (fun t : ℝ => Real.log t ^ 2) (Ioc 0 1) := by
    by_contra h
    linarith only [integral_undef h, hlo]
  have hhi' : IntegrableOn (fun t : ℝ => Real.log t ^ 2 / t^2) (Ioi 1) := by
    by_contra h
    linarith only [integral_undef h, hhi]
  have hlow {t : ℝ} (ht : 0 < t) : ‖F t‖ ≤ Real.log t^2 := by
    rw [Real.norm_of_nonneg (show 0 ≤ F t by dsimp [F]; positivity)]
    simpa [F] using mul_le_mul_of_nonneg_right (sinc_log_square_envelope t ht).1
      (sq_nonneg (Real.log t))
  have hhigh {t : ℝ} (ht : 0 < t) : ‖F t‖ ≤ Real.log t^2 / t^2 := by
    rw [Real.norm_of_nonneg (show 0 ≤ F t by dsimp [F]; positivity)]
    simpa [F, div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_right (sinc_log_square_envelope t ht).2 (sq_nonneg (Real.log t))
  have hLowAE : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), ‖F t‖ ≤ Real.log t^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hlow ht.1
  have hHighAE : ∀ᵐ t ∂volume.restrict (Ioi (1:ℝ)), ‖F t‖ ≤ Real.log t^2/t^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hhigh (zero_lt_one.trans ht)
  have hl' : IntegrableOn F (Ioc 0 1) := hli.mono' hmeas.aestronglyMeasurable hLowAE
  have hr' : IntegrableOn F (Ioi 1) := hhi'.mono' hmeas.aestronglyMeasurable hHighAE
  have hset := Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1)
  change IntegrableOn F (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), F t) ≤ 4
  rw [← hset]
  refine ⟨hl'.union hr', ?_⟩
  rw [setIntegral_union (by exact disjoint_left.mpr fun t ht h => (not_lt_of_ge ht.2) h)
    measurableSet_Ioi hl' hr']
  have hleft := integral_mono_ae hl' hli (hLowAE.mono fun t h => (le_abs_self _).trans h)
  have hright := integral_mono_ae hr' hhi' (hHighAE.mono fun t h => (le_abs_self _).trans h)
  linarith only [hleft, hright, hlo, hhi]

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths
open MeasureTheory Set Filter Topology

private noncomputable def tailLog (t : ℝ) := Real.log t / t^2

private theorem tailLog_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt tailLog ((1-2*Real.log t)/t^3) t := by
  apply ((Real.hasDerivAt_log ht.ne').div ((hasDerivAt_id' t).pow 2) (pow_ne_zero _ ht.ne')).congr_deriv
  dsimp
  field_simp
  <;> ring

private theorem tailLog_cos_lower :
    -(3/16 : ℝ) ≤ ∫ t in Ioi (1:ℝ), tailLog t * Real.cos (2*t) := by
  let p := Real.exp (1/2)
  have h1p : 1 ≤ p := Real.one_le_exp (by norm_num)
  have hval : tailLog p ≤ 3/16 := by
    dsimp [tailLog, p]
    rw [Real.log_exp, ← Real.exp_nat_mul]
    norm_num
    have he := Real.exp_one_gt_d9
    field_simp
    linarith
  have hI : IntegrableOn tailLog (Ioi 1) := by
    by_contra h
    have hv := log_moment_above_one 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hv
    change (∫ t in Ioi (1:ℝ), tailLog t) = 1 at hv
    linarith only [integral_undef h, hv]
  have hJ : IntegrableOn (fun t => tailLog t * Real.cos (2*t)) (Ioi 1) := by
    apply hI.mono' (by unfold tailLog; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnon : 0 ≤ tailLog t := div_nonneg (Real.log_nonneg ht.le) (sq_nonneg t)
    simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg hnon] using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2*t)) hnon
  apply ge_of_tendsto (intervalIntegral_tendsto_integral_Ioi 1 hJ tendsto_id)
  filter_upwards [eventually_ge_atTop p] with B hB
  have hmon : MonotoneOn tailLog (Icc 1 p) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (tailLog_deriv (zero_lt_one.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (tailLog_deriv (zero_lt_one.trans_le (interior_subset ht).1)).hasDerivWithinAt)
    intro t ht
    have hu := Real.log_le_log (zero_lt_one.trans_le (interior_subset ht).1) (interior_subset ht).2
    change Real.log t ≤ Real.log (Real.exp (1/2)) at hu
    rw [Real.log_exp] at hu
    exact div_nonneg (by linarith) (pow_nonneg (zero_le_one.trans (interior_subset ht).1) _)
  have hanti : AntitoneOn tailLog (Icc p B) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (tailLog_deriv ((Real.exp_pos _).trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (tailLog_deriv ((Real.exp_pos _).trans_le (interior_subset ht).1)).hasDerivWithinAt)
    intro t ht
    have hl := Real.log_le_log (Real.exp_pos (1/2)) (interior_subset ht).1
    rw [Real.log_exp] at hl
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg ((Real.exp_pos _).le.trans (interior_subset ht).1) _)
  have hj := integral_unimodal_mul_lower (g := fun t => Real.cos (2*t)) (w := tailLog)
    h1p hB (fun t ht => (tailLog_deriv (zero_lt_one.trans_le ht.1)).continuousAt.continuousWithinAt)
    (by simp [tailLog]) (div_nonneg (Real.log_nonneg (h1p.trans hB)) (sq_nonneg B))
    hmon hanti ((show Continuous (fun t : ℝ => Real.cos (2*t)) by fun_prop).intervalIntegrable 1 B)
    (D := -1) (by
      intro u _ v _
      have hd (t : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (2*x)/2) (Real.cos (2*t)) t := by
        convert (((hasDerivAt_id' t).const_mul 2).sin.div_const 2) using 1 <;> simp <;> ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((show Continuous (fun t : ℝ => Real.cos (2*t)) by fun_prop).intervalIntegrable _ _)]
      linarith [Real.neg_one_le_sin (2*v), Real.sin_le_one (2*u)])
  change -(3/16 : ℝ) ≤ ∫ t in (1:ℝ)..B, tailLog t * Real.cos (2*t)
  linarith

theorem sinc_log_first_upper :
    let F (t : ℝ) := (Real.sin t / t)^2 * Real.log t
    IntegrableOn F (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), F t) ≤ -(23/100)*(Real.pi/2) := by
  let F (t : ℝ) := (Real.sin t / t)^2 * Real.log t
  let m := volume.restrict (Ioc (0:ℝ) 1)
  let ν := volume.restrict (Ioi (1:ℝ))
  have hlow : (∫ t, -Real.log t ∂m) = 1 := by
    dsimp [m]
    rw [integral_Ioc_eq_integral_Ioo]
    simpa using log_moment_below_one 1 0
  have hwlow : (∫ t, (-Real.log t)*t^2 ∂m) = 1/9 := by
    dsimp [m]
    rw [integral_Ioc_eq_integral_Ioo]
    convert log_moment_below_one 1 2 using 1 <;> norm_num
  have high : (∫ t, tailLog t ∂ν) = 1 := by simpa [ν, tailLog] using log_moment_above_one 1
  have hloI : Integrable (fun t => -Real.log t) m := by
    by_contra h
    linarith only [integral_undef h, hlow]
  have hwlI : Integrable (fun t : ℝ => (-Real.log t)*t^2) m := by
    by_contra h
    linarith only [integral_undef h, hwlow]
  have hhiI : Integrable tailLog ν := by
    by_contra h
    linarith only [integral_undef h, high]
  have hFm : Measurable F := by dsimp [F]; fun_prop
  have hlowI : IntegrableOn F (Ioc 0 1) := by
    apply hloI.mono' hFm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hlog := Real.log_nonpos ht.1.le ht.2
    simp only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.sin t/t)), abs_of_nonpos hlog]
    simpa using mul_le_mul_of_nonneg_right (sinc_log_square_envelope t ht.1).1 (neg_nonneg.mpr hlog)
  have hhighI : IntegrableOn F (Ioi 1) := by
    apply hhiI.mono' hFm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hlog := Real.log_nonneg ht.le
    simp only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.sin t/t)), abs_of_nonneg hlog]
    simpa [tailLog, div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_right (sinc_log_square_envelope t (zero_lt_one.trans ht)).2 hlog
  have hLoBound : (∫ t, F t ∂m) ≤ -(26/27 : ℝ) := by
    have hmaj := integral_mono_ae hlowI ((hwlI.const_mul (1/3)).sub hloI) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rcases eq_or_lt_of_le ht.2 with he | hlt
      · subst t; simp [F]
      · have hst := sinc_near_one_log_bound (t := t) ⟨ht.1, hlt⟩
        change (Real.sin t/t)^2*Real.log t ≤ 1/3*((-Real.log t)*t^2)-(-Real.log t)
        linarith only [hst])
    change (∫ t, F t ∂m) ≤ ∫ t, (1/3)*(-Real.log t*t^2)-(-Real.log t) ∂m at hmaj
    rw [integral_sub (hwlI.const_mul _) hloI, integral_const_mul, hlow, hwlow] at hmaj
    linarith only [hmaj]
  have hcI : Integrable (fun t => tailLog t * Real.cos (2*t)) ν := by
    apply hhiI.mono' (by unfold tailLog; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnon : 0 ≤ tailLog t := div_nonneg (Real.log_nonneg ht.le) (sq_nonneg t)
    simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg hnon] using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2*t)) hnon
  have hHiBound : (∫ t, F t ∂ν) ≤ 19/32 := by
    have heq : 2 * (∫ t, F t ∂ν) = (∫ t, tailLog t ∂ν) - ∫ t, tailLog t * Real.cos (2*t) ∂ν := by
      rw [← integral_const_mul, ← integral_sub hhiI hcI]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [F, tailLog]
      have hs : 2*Real.sin t^2 = 1-Real.cos (2*t) := by
        rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq t]
      linear_combination (norm := ring_nf) (Real.log t / t^2) * hs
    have hcos := tailLog_cos_lower
    change _ ≤ ∫ t, tailLog t * Real.cos (2*t) ∂ν at hcos
    linarith only [heq, high, hcos]
  change IntegrableOn F (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), F t) ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1)]
  refine ⟨hlowI.union hhighI, ?_⟩
  rw [setIntegral_union (by exact disjoint_left.mpr fun t ht h => (not_lt_of_ge ht.2) h)
    measurableSet_Ioi hlowI hhighI]
  change (∫ t, F t ∂m) + (∫ t, F t ∂ν) ≤ _
  linarith only [hLoBound, hHiBound, Real.pi_lt_d2]

theorem sinc_shifted_log_upper {c : ℝ} (hc : 0 ≤ c) :
    (∫ t in Ioi (0:ℝ), (Real.sin t/t)^2 * (c + Real.log t)^2)
      ≤ Real.pi / 2 * (c^2 - 2*(23/100)*c + 26/10) := by
  let F (t : ℝ) := (Real.sin t/t)^2
  let μ := volume.restrict (Ioi (0:ℝ))
  obtain ⟨h0, he0⟩ := sinc_sq_half_line
  obtain ⟨h1, he1⟩ := sinc_log_first_upper
  obtain ⟨h2, he2⟩ := sinc_log_second_upper
  have heq : (∫ t, F t * (c + Real.log t)^2 ∂μ) = c^2 * (∫ t, F t ∂μ) +
      (2*c) * (∫ t, F t * Real.log t ∂μ) + ∫ t, F t * (Real.log t)^2 ∂μ := by
    calc
      _ = ∫ t, (c^2*F t + (2*c)*(F t * Real.log t)) + F t * Real.log t^2 ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by dsimp only; ring
      _ = _ := by
        change Integrable F μ at h0
        change Integrable (fun t => F t*Real.log t) μ at h1
        change Integrable (fun t => F t*Real.log t^2) μ at h2
        have hleft : Integrable (fun t => c^2*F t + (2*c)*(F t*Real.log t)) μ :=
          (h0.const_mul _).add (h1.const_mul _)
        rw [integral_add hleft h2, integral_add (h0.const_mul _) (h1.const_mul _),
          integral_const_mul, integral_const_mul]
  change (∫ t, F t*(c + Real.log t)^2 ∂μ) ≤ _
  rw [heq, he0]
  have hscaled := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 2*c by linarith)
  have hconst : 4 ≤ Real.pi/2*(26/10) := by linarith [Real.pi_gt_d2]
  change (2*c)*(∫ t, F t * Real.log t ∂μ) ≤ _ at hscaled
  change (∫ t, F t*Real.log t^2 ∂μ) ≤ 4 at he2
  linarith only [hscaled, he2, hconst]

end Conjectures.Goldbach.FourFifths

section
/- Prime-power and trivial-zero error estimates, adapted to a variable window and weight
from the proofs in GoldbachRH.PrimePowers and GoldbachRH.Lemma8 at revision
471d1c374c326bb26730940269cca3677e5c0817. The principal change allows an independent
relative width in the finite interval bound.

Code (scripts/ and lean/): MIT License

Copyright (c) 2026 Anton Vynohradov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open Real MeasureTheory Set Filter
open scoped ENNReal
namespace GoldbachEnergy.PowerError

noncomputable def Pfun (δ y : ℝ) : ℝ :=
  (Chebyshev.psi ((1+δ)*y) - Chebyshev.theta ((1+δ)*y)) - (Chebyshev.psi y - Chebyshev.theta y)

noncomputable def Bfun (δ y : ℝ) : ℝ :=
  log (1-1/y^2)/2 - log (1-1/((1+δ)^2*y^2))/2

noncomputable def Eb (L V δ : ℝ) : ℝ :=
  let u := L-V
  (L+V+1)/log 2 * (1+δ) * log 4 * ((u+2)*exp (-u/2) + u/log 2*(u/2+3/4)*exp (-(2*u)/3)+3*exp (-u))

lemma abs_Bfun_le {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 3 ≤ y) : |Bfun δ y| ≤ 2 * δ / y ^ 2 := by
  have hy0 : 0 < y := by linarith
  have hy2 : 9 ≤ y ^ 2 := by nlinarith
  set b := 1 / y ^ 2 with hb
  set a := 1 / ((1 + δ) ^ 2 * y ^ 2) with ha
  have hb0 : 0 < b := by positivity
  have hb9 : b ≤ 1 / 9 := by
    rw [hb]; exact one_div_le_one_div_of_le (by norm_num) hy2
  have hd1 : 1 ≤ (1 + δ) ^ 2 := by nlinarith
  have hab : a = b / (1 + δ) ^ 2 := by rw [ha, hb]; field_simp
  have ha0 : 0 < a := by positivity
  have hale : a ≤ b := by rw [hab]; exact div_le_self hb0.le hd1
  have hba : b - a ≤ 2 * δ * b := by
    have : b - 2 * δ * b ≤ a := by
      rw [hab, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hb0.le (sq_nonneg δ), mul_nonneg hb0.le (pow_nonneg hδ 3)]
    linarith
  have hpos : 0 < 1 - b := by linarith
  have h1 : log (1 - a) - log (1 - b) ≤ (b - a) / (1 - b) := by
    rw [← log_div (by linarith) hpos.ne']
    have := log_le_sub_one_of_pos (x := (1 - a) / (1 - b)) (div_pos (by linarith) hpos)
    have e : (1 - a) / (1 - b) - 1 = (b - a) / (1 - b) := by field_simp; ring
    linarith
  have h2 : 0 ≤ log (1 - a) - log (1 - b) :=
    sub_nonneg.2 (log_le_log hpos (by linarith))
  have h3 : (b - a) / (1 - b) ≤ 9 / 8 * (b - a) := by
    rw [div_le_iff₀ hpos]; nlinarith
  have hB : Bfun δ y = -(log (1 - a) - log (1 - b)) / 2 := by unfold Bfun; rw [← ha, ← hb]; ring
  rw [hB, abs_div, abs_neg, abs_of_nonneg h2, abs_two, show 2 * δ / y ^ 2 = 2 * δ * b by
    rw [hb]; ring]
  nlinarith

theorem weighted_trivial_square (w : ℝ → ℝ) {x V δ : ℝ}
    (hwpos : ∀ y, 0 ≤ w y) (hwle : ∀ y : ℝ, w y ≤ (x/y)^2)
    (hwz : ∀ y, 0 < y → y ≤ x*exp (-V) → w y = 0) (hx : 0 < x) (hδ : 0 ≤ δ) (hy0 : 3 ≤ x * exp (-V)) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Bfun δ y ^ 2 * w y)
      ≤ ENNReal.ofReal (4 / 5 * δ ^ 2 * x ^ 2 / (x * exp (-V)) ^ 5) := by
  set y0 := x * exp (-V) with hy0def
  have hy00 : 0 < y0 := by linarith
  set C := 4 * δ ^ 2 * x ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  set G : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (C * y ^ (-6 : ℝ)) with hG

  have hpt : ∀ y ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (Bfun δ y ^ 2 * w y) ≤ (Ioi y0).indicator G y := by
    intro y hy
    have hy : 0 < y := hy
    by_cases h : y0 < y
    · rw [indicator_of_mem (show y ∈ Ioi y0 from h), hG]
      apply ENNReal.ofReal_le_ofReal
      have hB := abs_Bfun_le hδ (show 3 ≤ y by linarith)
      have hB2 : Bfun δ y ^ 2 ≤ (2 * δ / y ^ 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
      have hw := hwle y
      have hw0 := hwpos y
      have hr : y ^ (-6 : ℝ) = 1 / y ^ 6 := by
        rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, rpow_neg hy.le, rpow_natCast, one_div]
      calc Bfun δ y ^ 2 * w y ≤ (2 * δ / y ^ 2) ^ 2 * (x / y) ^ 2 := by
            gcongr
        _ = C * y ^ (-6 : ℝ) := by rw [hr, hC]; field_simp; ring
    · rw [indicator_of_notMem (show y ∉ Ioi y0 from h),
        hwz y hy (not_lt.1 h), mul_zero, ENNReal.ofReal_zero]

  have hint : IntegrableOn (fun y : ℝ => C * y ^ (-6 : ℝ)) (Ioi y0) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hy00).const_mul C
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi y0)] fun y : ℝ => C * y ^ (-6 : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy =>
      mul_nonneg hC0 (rpow_nonneg (le_trans hy00.le (le_of_lt hy)) _))
  have hval : ∫ y in Ioi y0, C * y ^ (-6 : ℝ) = 4 / 5 * δ ^ 2 * x ^ 2 / y0 ^ 5 := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hy00,
      show (-6 : ℝ) + 1 = -((5 : ℕ) : ℝ) by norm_num, rpow_neg hy00.le, rpow_natCast, hC]
    field_simp
    ring
  calc ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Bfun δ y ^ 2 * w y)
      ≤ ∫⁻ y in Ioi (0 : ℝ), (Ioi y0).indicator G y := setLIntegral_mono' measurableSet_Ioi hpt
    _ ≤ ∫⁻ y, (Ioi y0).indicator G y := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in Ioi y0, G y := lintegral_indicator measurableSet_Ioi _
    _ = ENNReal.ofReal (∫ y in Ioi y0, C * y ^ (-6 : ℝ)) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = _ := by rw [hval]

noncomputable def cθ (n : ℕ) : ℝ := if n.Prime then log n else 0

lemma theta_eq_sum_cθ (t : ℝ) : Chebyshev.theta t = ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, cθ n := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]; rfl

noncomputable def fk (j : ℕ) (t : ℝ) : ℝ := log t / t ^ (j + 2)

noncomputable def fkd (j : ℕ) (t : ℝ) : ℝ := (1 - (j + 2) * log t) / t ^ (j + 3)

noncomputable def Fk (j : ℕ) (t : ℝ) : ℝ := (-(log t) / (j + 1) - 1 / (j + 1) ^ 2) / t ^ (j + 1)

lemma hasDerivAt_fk (j : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (fk j) (fkd j t) t := by
  have h := (hasDerivAt_log ht.ne').div (hasDerivAt_pow (j + 2) t) (pow_ne_zero _ ht.ne')
  simp only [show j + 2 - 1 = j + 1 by omega] at h
  convert h using 1
  · funext s; simp [fk]
  · unfold fkd
    have := ht.ne'
    field_simp
    push_cast
    ring

lemma hasDerivAt_Fk (j : ℕ) {t : ℝ} (ht : 0 < t) : HasDerivAt (Fk j) (fk j t) t := by
  have hn : HasDerivAt (fun t => -(log t) / (j + 1) - 1 / ((j : ℝ) + 1) ^ 2)
      (-(1 / t) / (j + 1)) t := by
    have := ((hasDerivAt_log ht.ne').neg.div_const ((j : ℝ) + 1)).sub_const (1 / ((j : ℝ) + 1) ^ 2)
    convert this using 1; ring
  have h := hn.div (hasDerivAt_pow (j + 1) t) (pow_ne_zero _ ht.ne')
  simp only [Nat.add_sub_cancel] at h
  convert h using 1
  · funext s; simp [Fk]
  · unfold fk
    have := ht.ne'
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    push_cast
    ring

lemma continuousOn_fkd (j : ℕ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (fkd j) (Icc a b) := by
  intro t ht
  have ht0 : t ≠ 0 := (show (0 : ℝ) < t by linarith [ht.1]).ne'
  apply ContinuousAt.continuousWithinAt
  unfold fkd
  exact (continuousAt_const.sub (continuousAt_const.mul (continuousAt_log ht0))).div
    ((continuous_pow _).continuousAt) (pow_ne_zero _ ht0)

lemma continuousOn_fk (j : ℕ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (fk j) (Icc a b) :=
  fun t ht => (hasDerivAt_fk j (by linarith [ht.1])).continuousAt.continuousWithinAt

lemma fkd_nonpos (j : ℕ) {t : ℝ} (ht : 2 ≤ t) : fkd j t ≤ 0 := by
  unfold fkd
  have hl : log 2 ≤ log t := log_le_log (by norm_num) ht
  have h2 := log_two_gt_d9
  have h1 : 1 - (j + 2) * log t ≤ 0 := by
    have : (2 : ℝ) ≤ j + 2 := by have := j.cast_nonneg (α := ℝ); linarith
    nlinarith
  exact div_nonpos_iff.2 (Or.inr ⟨h1, by positivity⟩)

lemma Fk_nonpos (j : ℕ) {t : ℝ} (ht : 1 ≤ t) : Fk j t ≤ 0 := by
  unfold Fk
  have := log_nonneg ht
  have h : -(log t) / (j + 1) - 1 / ((j : ℝ) + 1) ^ 2 ≤ 0 := by
    have : 0 ≤ log t / ((j : ℝ) + 1) := by positivity
    have : 0 ≤ 1 / ((j : ℝ) + 1) ^ 2 := by positivity
    rw [neg_div]; linarith
  exact div_nonpos_iff.2 (Or.inr ⟨h, by positivity⟩)

lemma abel_bound {C : ℝ} (hC : 0 ≤ C) (hθ : ∀ t : ℝ, 0 < t → Chebyshev.theta t ≤ C * t)
    (j : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, fk j n * cθ n
      ≤ C * (a * fk j a - Fk j a) - fk j a * Chebyshev.theta a := by
  have hpos : ∀ t ∈ Icc a b, 0 < t := fun t ht => by linarith [ht.1]
  have ha0 : 0 < a := by linarith
  have hdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (fk j) t :=
    fun t ht => (hasDerivAt_fk j (hpos t ht)).differentiableAt
  have hderiv : ∀ t ∈ Icc a b, deriv (fk j) t = fkd j t :=
    fun t ht => (hasDerivAt_fk j (hpos t ht)).deriv
  have hint : IntegrableOn (deriv (fk j)) (Icc a b) :=
    ((continuousOn_fkd j ha0).integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm)
      measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul cθ (by linarith) hab hdiff hint
  simp only [← theta_eq_sum_cθ] at habel
  rw [habel]

  have hcongr : ∫ t in Ioc a b, deriv (fk j) t * Chebyshev.theta t
      = ∫ t in Ioc a b, fkd j t * Chebyshev.theta t :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      rw [hderiv t (Ioc_subset_Icc_self ht)]
  rw [hcongr]

  have hθint : IntegrableOn Chebyshev.theta (Icc a b) :=
    (Chebyshev.theta_mono.monotoneOn _).integrableOn_isCompact isCompact_Icc
  have hI1 : IntegrableOn (fun t => fkd j t * Chebyshev.theta t) (Ioc a b) := by
    have := hθint.mul_continuousOn (continuousOn_fkd j ha0) isCompact_Icc
    refine (this.mono_set Ioc_subset_Icc_self).congr_fun (fun t _ => by ring) measurableSet_Ioc
  have hcont2 : ContinuousOn (fun t => fkd j t * (C * t)) (Icc a b) :=
    (continuousOn_fkd j ha0).mul (continuousOn_const.mul continuousOn_id)
  have hI2 : IntegrableOn (fun t => fkd j t * (C * t)) (Ioc a b) :=
    hcont2.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono : ∫ t in Ioc a b, fkd j t * (C * t) ≤ ∫ t in Ioc a b, fkd j t * Chebyshev.theta t :=
    setIntegral_mono_on hI2 hI1 measurableSet_Ioc fun t ht =>
      mul_le_mul_of_nonpos_left (hθ t (by linarith [ht.1])) (fkd_nonpos j (by linarith [ht.1]))

  have hfc := continuousOn_fk j ha0 (b := b)
  have hparts : ∫ t in a..b, (fk j t + t * fkd j t) = b * fk j b - a * fk j a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t * fk j t)]
    · intro t ht
      rw [uIcc_of_le hab] at ht
      have := (hasDerivAt_id' t).mul (hasDerivAt_fk j (hpos t ht))
      convert this using 1; ring
    · exact (hfc.add (continuousOn_id.mul (continuousOn_fkd j ha0))).intervalIntegrable_of_Icc hab
  have hsplit : ∫ t in a..b, (fk j t + t * fkd j t)
      = (∫ t in a..b, fk j t) + ∫ t in a..b, t * fkd j t :=
    intervalIntegral.integral_add (hfc.intervalIntegrable_of_Icc hab)
      ((continuousOn_id.mul (continuousOn_fkd j ha0)).intervalIntegrable_of_Icc hab)
  have hF : ∫ t in a..b, fk j t = Fk j b - Fk j a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hasDerivAt_Fk j (hpos t (by rwa [uIcc_of_le hab] at ht)))
      (hfc.intervalIntegrable_of_Icc hab)
  have hC2 : ∫ t in Ioc a b, fkd j t * (C * t) = C * ∫ t in a..b, t * fkd j t := by
    rw [intervalIntegral.integral_of_le hab, ← integral_const_mul]
    congr 1; ext t; ring
  have hFb := Fk_nonpos j (show 1 ≤ b by linarith)
  have hb0 : 0 ≤ fk j b := by
    unfold fk; have := log_nonneg (show (1 : ℝ) ≤ b by linarith)
    have : 0 < b := by linarith
    positivity
  have hθb : fk j b * Chebyshev.theta b ≤ fk j b * (C * b) :=
    mul_le_mul_of_nonneg_left (hθ b (by linarith)) hb0
  rw [hsplit, hF] at hparts
  rw [hC2] at hmono
  nlinarith [mul_nonneg hC (neg_nonneg.2 hFb)]

lemma fk_mul_cθ_nonneg (j n : ℕ) : 0 ≤ fk j n * cθ n := by
  unfold cθ
  split_ifs with h
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h.one_lt.le
    have := log_nonneg h1
    unfold fk; have : (0 : ℝ) < n := by linarith
    positivity
  · simp

lemma theta_ge_log_two {a : ℝ} (ha : 2 ≤ a) : log 2 ≤ Chebyshev.theta a := by
  rw [theta_eq_sum_cθ]
  have h2 : 2 ∈ Finset.Icc 0 ⌊a⌋₊ := Finset.mem_Icc.2 ⟨by norm_num, Nat.le_floor (by exact_mod_cast ha)⟩
  have := Finset.single_le_sum (f := cθ) (fun n _ => by
    unfold cθ; split_ifs with h
    · exact log_nonneg (by exact_mod_cast h.one_lt.le)
    · exact le_refl 0) h2
  simpa [cθ, Nat.prime_two] using this

lemma sum_k_bound {C : ℝ} (hC : 0 ≤ C) (hθ : ∀ t : ℝ, 0 < t → Chebyshev.theta t ≤ C * t)
    (j : ℕ) (ℓ : ℝ) (M : ℕ) :
    ∑ p ∈ (Finset.Ioc 0 M).filter Nat.Prime,
        (if exp ℓ < (p : ℝ) ^ (j + 2) then log p ^ 2 / (p : ℝ) ^ (j + 2) else 0)
      ≤ C * (max (exp (ℓ / (j + 2))) 2 * fk j (max (exp (ℓ / (j + 2))) 2)
        - Fk j (max (exp (ℓ / (j + 2))) 2)) := by
  set r := exp (ℓ / (j + 2)) with hr
  set a := max r 2 with ha
  set b := max (M : ℝ) a with hb
  have ha2 : 2 ≤ a := le_max_right _ _
  have hab : a ≤ b := le_max_right _ _
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hrk : r ^ (j + 2) = exp ℓ := by
    rw [hr, ← exp_nat_mul]; congr 1; push_cast; field_simp
  have hcond : ∀ n : ℕ, (exp ℓ < (n : ℝ) ^ (j + 2) ↔ r < n) := by
    intro n; rw [← hrk]; exact pow_lt_pow_iff_left₀ hr0 (Nat.cast_nonneg n) (by omega)
  set g : ℕ → ℝ := fun n => if n.Prime ∧ r < n then fk j n * cθ n else 0 with hg
  have hLHS : ∑ p ∈ (Finset.Ioc 0 M).filter Nat.Prime,
      (if exp ℓ < (p : ℝ) ^ (j + 2) then log p ^ 2 / (p : ℝ) ^ (j + 2) else 0)
      = ∑ n ∈ Finset.Ioc 0 M, g n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime
    · by_cases hn : r < n
      · simp [hg, hp, hn, hcond, fk, cθ]; ring
      · simp [hg, hp, hn, hcond]
    · simp [hg, hp]
  have hg_le : ∀ n, g n ≤ fk j n * cθ n := by
    intro n; simp only [hg]; split_ifs
    · exact le_refl _
    · exact fk_mul_cθ_nonneg j n
  rw [hLHS, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 M) (fun n => n ≤ ⌊a⌋₊)]

  have hpart2 : ∑ n ∈ (Finset.Ioc 0 M).filter (fun n => ¬ n ≤ ⌊a⌋₊), g n
      ≤ ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, fk j n * cθ n := by
    refine (Finset.sum_le_sum fun n _ => hg_le n).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => fk_mul_cθ_nonneg j n)
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc, not_le] at hn
    exact Finset.mem_Ioc.2 ⟨hn.2, hn.1.2.trans (Nat.le_floor (le_max_left _ _))⟩

  have hθa0 : 0 ≤ fk j a * Chebyshev.theta a := by
    have := log_nonneg (show (1 : ℝ) ≤ a by linarith)
    have : 0 < a := by linarith
    have := Chebyshev.theta_nonneg a
    unfold fk; positivity
  have hpart1 : ∑ n ∈ (Finset.Ioc 0 M).filter (fun n => n ≤ ⌊a⌋₊), g n
      ≤ fk j a * Chebyshev.theta a := by
    by_cases hr2 : 2 ≤ r
    · have hae : a = r := max_eq_left hr2
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun n hn => ?_)) hθa0
      simp only [Finset.mem_filter] at hn
      have : (n : ℝ) ≤ r := by
        rw [← hae]; exact (Nat.cast_le.2 hn.2).trans (Nat.floor_le (by linarith))
      simp [hg, not_lt.2 this]
    · push Not at hr2
      have hae : a = 2 := max_eq_right hr2.le
      have hfl : ⌊a⌋₊ = 2 := by rw [hae]; norm_num
      have hle : ∀ n ∈ (Finset.Ioc 0 M).filter (fun n => n ≤ ⌊a⌋₊),
          g n ≤ if n = 2 then fk j 2 * log 2 else 0 := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Ioc, hfl] at hn
        rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
        · simp [hg, Nat.not_prime_one]
        · simp only [hg, ite_true]
          split_ifs
          · simp [cθ, Nat.prime_two]
          · exact fk_mul_cθ_nonneg j 2 |>.trans (le_of_eq (by simp [cθ, Nat.prime_two]))
      refine (Finset.sum_le_sum hle).trans ?_
      rw [Finset.sum_ite_eq']
      have h2pos : 0 ≤ fk j 2 * log 2 := by
        have := fk_mul_cθ_nonneg j 2; simpa [cθ, Nat.prime_two] using this
      have hθ2 := theta_ge_log_two (le_refl (2 : ℝ))
      have hfk2 : 0 ≤ fk j 2 := by unfold fk; have := log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); positivity
      rw [hae]
      split_ifs
      · exact mul_le_mul_of_nonneg_left hθ2 hfk2
      · exact mul_nonneg hfk2 (Chebyshev.theta_nonneg 2)
  have habel := abel_bound hC hθ j ha2 hab
  linarith

noncomputable def Gk (j : ℕ) (a : ℝ) : ℝ := a * fk j a - Fk j a

lemma Gk_eq (j : ℕ) {a : ℝ} (ha : 0 < a) :
    Gk j a = (log a * (1 + 1 / (j + 1)) + 1 / (j + 1) ^ 2) / a ^ (j + 1) := by
  unfold Gk fk Fk
  have := ha.ne'
  have : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

noncomputable def Bk (u : ℝ) (j : ℕ) : ℝ := Gk j (max (exp (u / (j + 2))) 2)

lemma Bk_nonneg (u : ℝ) (j : ℕ) : 0 ≤ Bk u j := by
  unfold Bk
  have ha : 2 ≤ max (exp (u / (j + 2))) 2 := le_max_right _ _
  rw [Gk_eq j (by linarith)]
  have := log_nonneg (show (1 : ℝ) ≤ max (exp (u / (j + 2))) 2 by linarith)
  have : 0 < max (exp (u / (j + 2))) 2 := by linarith
  positivity

lemma Bk_zero {u : ℝ} (hu : 2 ≤ u) : Bk u 0 ≤ (u + 2) * exp (-u / 2) := by
  unfold Bk
  simp only [Nat.cast_zero, zero_add]
  have h2 : 2 ≤ exp (u / 2) := by linarith [add_one_le_exp (u / 2)]
  rw [max_eq_left h2, Gk_eq 0 (exp_pos _), log_exp, pow_one, div_eq_mul_inv, ← exp_neg,
    neg_div]
  have : 0 ≤ exp (-(u / 2)) := (exp_pos _).le
  norm_num
  nlinarith

lemma Bk_mid {u : ℝ} (hu : 0 ≤ u) {j : ℕ} (hj : 1 ≤ j) (h2 : 2 ≤ exp (u / (j + 2))) :
    Bk u j ≤ (u / 2 + 3 / 4) * exp (-(2 * u) / 3) := by
  unfold Bk
  rw [max_eq_left h2, Gk_eq j (exp_pos _), log_exp, ← exp_nat_mul, div_eq_mul_inv, ← exp_neg]
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have e1 : u / (j + 2) * (1 + 1 / (j + 1)) = u / (j + 1) := by field_simp; ring
  rw [e1]
  have h1 : u / (j + 1) ≤ u / 2 := div_le_div_of_nonneg_left hu (by norm_num) (by linarith)
  have h1' : 1 / ((j : ℝ) + 1) ^ 2 ≤ 3 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h3 : -(((j + 1 : ℕ) : ℝ) * (u / (j + 2))) ≤ -(2 * u) / 3 := by
    push_cast
    have : 2 * u / 3 ≤ ((j : ℝ) + 1) * (u / ((j : ℝ) + 2)) := by
      rw [show ((j : ℝ) + 1) * (u / ((j : ℝ) + 2)) = (j + 1) * u / (j + 2) by ring,
        le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  exact mul_le_mul (by linarith) (exp_le_exp.2 h3) (exp_pos _).le (by positivity)

lemma Bk_large {u : ℝ} (hu : 23.15 ≤ u) {j : ℕ} (h2 : exp (u / (j + 2)) < 2) :
    Bk u j ≤ 1.5 * (1 / 2) ^ (j + 2) := by
  unfold Bk
  rw [max_eq_right h2.le, Gk_eq j (by norm_num)]
  have hl1 := log_two_lt_d9
  have hl0 := log_two_gt_d9
  have hlt : u / (j + 2) < log 2 := by
    rw [← exp_lt_exp, exp_log (by norm_num)]; exact h2
  have hj : (31 : ℝ) < j := by
    rw [div_lt_iff₀ (by positivity)] at hlt
    nlinarith
  have hjn : 32 ≤ j := by
    have : (31 : ℕ) < j := by exact_mod_cast hj
    omega
  have hj32 : (32 : ℝ) ≤ j := by exact_mod_cast hjn
  have hj1 : 1 / ((j : ℝ) + 1) ≤ 1 / 33 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hj2 : 1 / ((j : ℝ) + 1) ^ 2 ≤ 1 / 1089 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hnum : log 2 * (1 + 1 / ((j : ℝ) + 1)) + 1 / ((j : ℝ) + 1) ^ 2 ≤ 0.75 := by
    have : 0 ≤ 1 / ((j : ℝ) + 1) := by positivity
    nlinarith
  rw [show (1.5 : ℝ) * (1 / 2) ^ (j + 2) = 0.75 / 2 ^ (j + 1) by
    rw [one_div_pow, pow_succ]; field_simp; norm_num]
  exact div_le_div_of_nonneg_right hnum (by positivity)

lemma half_pow_eq (n : ℕ) : (1 / 2 : ℝ) ^ n = exp (-(n * log 2)) := by
  rw [show (1 / 2 : ℝ) = exp (-log 2) by rw [exp_neg, exp_log (by norm_num)]; norm_num,
    ← exp_nat_mul]; ring_nf

lemma sum_Bk_le {u : ℝ} (hu : 23.15 ≤ u) (R : ℕ) :
    ∑ j ∈ Finset.range R, Bk u j
      ≤ (u + 2) * exp (-u / 2) + u / log 2 * (u / 2 + 3 / 4) * exp (-(2 * u) / 3)
        + 3 * exp (-u) := by
  classical
  have hl0 := log_two_gt_d9
  have hl1 := log_two_lt_d9
  have hlog : 0 < log 2 := log_pos (by norm_num)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range R) (fun j : ℕ => 2 ≤ exp (u / ((j : ℝ) + 2))),
    ← Finset.sum_filter_add_sum_filter_not ((Finset.range R).filter
      (fun j : ℕ => 2 ≤ exp (u / ((j : ℝ) + 2)))) (fun j : ℕ => j = 0)]

  have hP0 : ∑ j ∈ ((Finset.range R).filter (fun j : ℕ => 2 ≤ exp (u / ((j : ℝ) + 2)))).filter
      (fun j : ℕ => j = 0), Bk u j ≤ (u + 2) * exp (-u / 2) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := {0}) ?_
      fun j _ _ => Bk_nonneg u j) ?_
    · intro j hj; simp only [Finset.mem_filter] at hj; simp [hj.2]
    · rw [Finset.sum_singleton]; exact Bk_zero (by linarith)

  have hPmid : ∑ j ∈ ((Finset.range R).filter (fun j : ℕ => 2 ≤ exp (u / ((j : ℝ) + 2)))).filter
      (fun j : ℕ => ¬ j = 0), Bk u j ≤ u / log 2 * (u / 2 + 3 / 4) * exp (-(2 * u) / 3) := by
    set S := ((Finset.range R).filter (fun j : ℕ => 2 ≤ exp (u / ((j : ℝ) + 2)))).filter (fun j : ℕ => ¬ j = 0)
    have hsub : S ⊆ Finset.Icc 1 ⌊u / log 2⌋₊ := by
      intro j hj
      simp only [S, Finset.mem_filter] at hj
      refine Finset.mem_Icc.2 ⟨by omega, Nat.le_floor ?_⟩
      have h := log_le_log (by norm_num) hj.1.2
      rw [log_exp, le_div_iff₀ (by positivity)] at h
      rw [le_div_iff₀ hlog]
      have := j.cast_nonneg (α := ℝ)
      nlinarith
    have hcard : (S.card : ℝ) ≤ u / log 2 := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      calc (S.card : ℝ) ≤ ((⌊u / log 2⌋₊ + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast this
        _ = ⌊u / log 2⌋₊ := by simp
        _ ≤ u / log 2 := Nat.floor_le (by positivity)
    have hb : ∀ j ∈ S, Bk u j ≤ (u / 2 + 3 / 4) * exp (-(2 * u) / 3) := by
      intro j hj
      simp only [S, Finset.mem_filter] at hj
      exact Bk_mid (by linarith) (by omega) hj.1.2
    calc ∑ j ∈ S, Bk u j ≤ S.card • ((u / 2 + 3 / 4) * exp (-(2 * u) / 3)) :=
          Finset.sum_le_card_nsmul S _ _ hb
      _ = S.card * ((u / 2 + 3 / 4) * exp (-(2 * u) / 3)) := by rw [nsmul_eq_mul]
      _ ≤ u / log 2 * ((u / 2 + 3 / 4) * exp (-(2 * u) / 3)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring

  have hPlarge : ∑ j ∈ (Finset.range R).filter (fun j : ℕ => ¬ 2 ≤ exp (u / ((j : ℝ) + 2))), Bk u j
      ≤ 3 * exp (-u) := by
    set m0 := ⌊u / log 2⌋₊ - 1
    have hfl : (33 : ℝ) ≤ ⌊u / log 2⌋₊ := by
      have : (33 : ℝ) ≤ u / log 2 := by rw [le_div_iff₀ hlog]; nlinarith
      exact_mod_cast Nat.le_floor (by exact_mod_cast this : ((33 : ℕ) : ℝ) ≤ u / log 2)
    have hsub : (Finset.range R).filter (fun j : ℕ => ¬ 2 ≤ exp (u / ((j : ℝ) + 2))) ⊆ Finset.Ico m0 R := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, not_le] at hj
      refine Finset.mem_Ico.2 ⟨?_, hj.1⟩
      have h := log_lt_log (exp_pos _) hj.2
      rw [log_exp, div_lt_iff₀ (by positivity)] at h
      have h' : u / log 2 < j + 2 := by rw [div_lt_iff₀ hlog]; linarith
      have := Nat.floor_lt (by positivity : 0 ≤ u / log 2) |>.2 (by exact_mod_cast h' :
        u / log 2 < ((j + 2 : ℕ) : ℝ))
      omega
    calc ∑ j ∈ (Finset.range R).filter (fun j : ℕ => ¬ 2 ≤ exp (u / ((j : ℝ) + 2))), Bk u j
        ≤ ∑ j ∈ (Finset.range R).filter (fun j : ℕ => ¬ 2 ≤ exp (u / ((j : ℝ) + 2))),
            1.5 * (1 / 2 : ℝ) ^ (j + 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [Finset.mem_filter, not_le] at hj
          exact Bk_large hu hj.2
      _ ≤ ∑ j ∈ Finset.Ico m0 R, 1.5 * (1 / 2 : ℝ) ^ (j + 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
      _ = 3 / 8 * ∑ j ∈ Finset.Ico m0 R, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      _ ≤ 3 / 8 * ((1 / 2 : ℝ) ^ m0 / (1 - 1 / 2)) := by
          gcongr; exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
      _ = 3 / 4 * (1 / 2 : ℝ) ^ m0 := by ring
      _ ≤ 3 * exp (-u) := by
          rw [half_pow_eq]
          have hm0 : (m0 : ℝ) = ⌊u / log 2⌋₊ - 1 := by
            rw [Nat.cast_sub (by exact_mod_cast (by linarith : (1 : ℝ) ≤ ⌊u / log 2⌋₊))]; simp
          have hfl2 : u / log 2 - 1 < ⌊u / log 2⌋₊ := Nat.sub_one_lt_floor _
          have hlt : -u + 2 * log 2 ≥ -((m0 : ℝ) * log 2) := by
            rw [hm0]
            have : u < (⌊u / log 2⌋₊ + 1) * log 2 := by
              have := (div_lt_iff₀ hlog).1 (show u / log 2 < ⌊u / log 2⌋₊ + 1 by linarith)
              linarith
            nlinarith
          have : exp (-((m0 : ℝ) * log 2)) ≤ exp (-u) * 4 := by
            calc exp (-((m0 : ℝ) * log 2)) ≤ exp (-u + 2 * log 2) := exp_le_exp.2 hlt
              _ = exp (-u) * 4 := by
                rw [exp_add, show 2 * log 2 = log 4 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num, exp_log (by norm_num)]
          linarith
  linarith

def Pset (M : ℕ) : Finset ℕ := (Finset.Ioc 0 M).filter Nat.Prime

noncomputable def Pk (δ : ℝ) (M k : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ Pset M, (if y < (p : ℝ) ^ k ∧ (p : ℝ) ^ k ≤ (1 + δ) * y then log p else 0)

lemma theta_eq_sum_ite {t : ℝ} (ht : 0 ≤ t) {M : ℕ} (hM : t ≤ M) :
    Chebyshev.theta t = ∑ p ∈ Pset M, (if (p : ℝ) ≤ t then log p else 0) := by
  rw [← Finset.sum_filter]
  have h : Chebyshev.theta t = ∑ p ∈ (Finset.Ioc 0 ⌊t⌋₊).filter Nat.Prime, log p := rfl
  rw [h]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Pset, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, h1⟩, hp⟩
    have : (p : ℝ) ≤ t := (Nat.le_floor_iff ht).1 h1
    exact ⟨⟨⟨h0, by exact_mod_cast this.trans hM⟩, hp⟩, this⟩
  · rintro ⟨⟨⟨h0, _⟩, hp⟩, h⟩
    exact ⟨⟨h0, (Nat.le_floor_iff ht).2 h⟩, hp⟩

lemma theta_root_diff {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 1 ≤ y) {k M : ℕ} (hk : 1 ≤ k)
    (hM : (1 + δ) * y ≤ M) :
    Chebyshev.theta (((1 + δ) * y) ^ ((1 : ℝ) / k)) - Chebyshev.theta (y ^ ((1 : ℝ) / k))
      = Pk δ M k y := by
  have hb : 1 ≤ (1 + δ) * y := by nlinarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one hk0]; exact_mod_cast hk
  rw [theta_eq_sum_ite (by positivity) ((rpow_le_self_of_one_le hb hk1).trans hM),
    theta_eq_sum_ite (by positivity) ((rpow_le_self_of_one_le hy hk1).trans (by nlinarith)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hiff : ∀ z : ℝ, 0 ≤ z → ((p : ℝ) ≤ z ^ ((1 : ℝ) / k) ↔ (p : ℝ) ^ k ≤ z) := by
    intro z hz
    rw [one_div, le_rpow_inv_iff_of_pos (Nat.cast_nonneg p) hz hk0, rpow_natCast]
  simp only [hiff _ (show 0 ≤ (1 + δ) * y by positivity), hiff _ (show 0 ≤ y by positivity)]
  by_cases hA : (p : ℝ) ^ k ≤ (1 + δ) * y <;> by_cases hB : (p : ℝ) ^ k ≤ y
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_left_of_eq_true _ _ (eq_true hB), ite_eq_right_of_eq_false _ _ (eq_false (fun h => absurd hB (not_le.2 h.1)))]; ring
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_right_of_eq_false _ _ (eq_false hB), ite_eq_left_of_eq_true _ _ (eq_true ⟨not_le.1 hB, hA⟩)]; ring
  · exact absurd (hB.trans (by nlinarith)) hA
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hA), ite_eq_right_of_eq_false _ _ (eq_false hB), ite_eq_right_of_eq_false _ _ (eq_false (fun h => hA h.2))]; ring

lemma Pfun_eq {δ y : ℝ} (hδ : 0 ≤ δ) (hy : 2 ≤ y) {M N : ℕ} (hM : (1 + δ) * y ≤ M)
    (hN : ⌊log ((1 + δ) * y) / log 2⌋₊ ≤ N) :
    Pfun δ y = ∑ k ∈ Finset.Icc 2 N, Pk δ M k y := by
  have hb : 2 ≤ (1 + δ) * y := by nlinarith
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hNy : ⌊log y / log 2⌋₊ ≤ N :=
    (Nat.floor_le_floor (div_le_div_of_nonneg_right
      (log_le_log (by linarith) (by nlinarith)) hl2.le)).trans hN
  unfold Pfun
  rw [Chebyshev.psi_eq_theta_add_sum_theta' hb hN, Chebyshev.psi_eq_theta_add_sum_theta' hy hNy]
  simp only [add_sub_cancel_left]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact theta_root_diff hδ (by linarith) (by have := (Finset.mem_Icc.1 hk).1; omega) hM

lemma sq_sum_of_unique {s : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ a ∈ s, ∀ b ∈ s, f a ≠ 0 → f b ≠ 0 → a = b) :
    (∑ a ∈ s, f a) ^ 2 = ∑ a ∈ s, f a ^ 2 := by
  by_cases hz : ∃ a ∈ s, f a ≠ 0
  · obtain ⟨a, ha, hfa⟩ := hz
    have h1 : ∑ b ∈ s, f b = f a := Finset.sum_eq_single a
      (fun b hb hba => by by_contra hfb; exact hba (h b hb a ha hfb hfa)) (fun h' => absurd ha h')
    have h2 : ∑ b ∈ s, f b ^ 2 = f a ^ 2 := Finset.sum_eq_single a
      (fun b hb hba => by
        by_contra hfb
        exact hba (h b hb a ha (fun h0 => hfb (by simp [h0])) hfa)) (fun h' => absurd ha h')
    rw [h1, h2]
  · push Not at hz
    rw [Finset.sum_eq_zero hz, Finset.sum_eq_zero (fun a ha => by simp [hz a ha])]; ring

lemma bernoulli_gap {δ : ℝ} {k p q : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hpq : p < q)
    (hδp : δ * p ≤ 2) : (1 + δ) * (p : ℝ) ^ k ≤ (q : ℝ) ^ k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
  have hb := one_add_mul_le_pow (a := 1 / (p : ℝ))
    (by have : 0 < 1 / (p : ℝ) := (by positivity); linarith) k
  have e : ((p : ℝ) + 1) ^ k = (p : ℝ) ^ k * (1 + 1 / p) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  have hkp : 1 + δ ≤ 1 + k * (1 / (p : ℝ)) := by
    have h1 : δ ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
    have h2 : (2 : ℝ) / p ≤ k * (1 / p) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hk) hp0.le
    linarith
  calc (1 + δ) * (p : ℝ) ^ k ≤ (1 + k * (1 / (p : ℝ))) * (p : ℝ) ^ k := by gcongr
    _ ≤ (1 + 1 / (p : ℝ)) ^ k * (p : ℝ) ^ k := by gcongr
    _ = ((p : ℝ) + 1) ^ k := by rw [e]; ring
    _ ≤ (q : ℝ) ^ k := by gcongr

lemma Pk_sq {δ y : ℝ} (hδ : 0 ≤ δ) {M k : ℕ} (hk : 2 ≤ k) (hsmall : δ ^ 2 * ((1 + δ) * y) ≤ 4) :
    Pk δ M k y ^ 2 = ∑ p ∈ Pset M,
      (if y < (p : ℝ) ^ k ∧ (p : ℝ) ^ k ≤ (1 + δ) * y then log p ^ 2 else 0) := by
  unfold Pk
  rw [sq_sum_of_unique]
  · exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  · intro a ha b hb hfa hfb
    have ca : y < (a : ℝ) ^ k ∧ (a : ℝ) ^ k ≤ (1 + δ) * y := by
      by_contra h; simp [h] at hfa
    have cb : y < (b : ℝ) ^ k ∧ (b : ℝ) ^ k ≤ (1 + δ) * y := by
      by_contra h; simp [h] at hfb
    have hpa := (Finset.mem_filter.1 ha).2
    have hpb := (Finset.mem_filter.1 hb).2
    have hδp : ∀ q : ℕ, q.Prime → (q : ℝ) ^ k ≤ (1 + δ) * y → δ * q ≤ 2 := by
      intro q hq hqk
      have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
      have h2 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ k := pow_le_pow_right₀ h1 hk
      have h3 : (δ * q) ^ 2 ≤ 4 := by
        rw [mul_pow]; nlinarith [sq_nonneg δ]
      nlinarith [mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) q)]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := bernoulli_gap hk hpa.one_lt.le hlt (hδp a hpa ca.2)
      nlinarith [ca.1, cb.2]
    · have := bernoulli_gap hk hpb.one_lt.le hlt (hδp b hpb cb.2)
      nlinarith [cb.1, ca.2]

lemma lintegral_window (w : ℝ → ℝ) {x V δ c n : ℝ}
    (hwle : ∀ y, w y ≤ (x/y)^2) (hwz : ∀ y, 0 < y → y ≤ x*exp (-V) → w y = 0) (hx : 0 < x) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hn : 0 < n) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal ((if y < n ∧ n ≤ (1 + δ) * y then c else 0) * w y)
      ≤ ENNReal.ofReal (if x * exp (-V) < n then c * δ * (1 + δ) * x ^ 2 / n else 0) := by
  have hδ1 : 0 < 1 + δ := by linarith
  by_cases h : x * exp (-V) < n
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    set a := n / (1 + δ) with ha_def
    have ha : 0 < a := by positivity
    set K := c * x ^ 2 * (1 + δ) ^ 2 / n ^ 2 with hK
    have hpt : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal ((if y < n ∧ n ≤ (1 + δ) * y then c else 0)
        * w y) ≤ (Ico a n).indicator (fun _ => ENNReal.ofReal K) y := by
      intro y hy
      have hy : 0 < y := hy
      by_cases hc' : y < n ∧ n ≤ (1 + δ) * y
      · have hya : a ≤ y := by rw [ha_def, div_le_iff₀ hδ1]; linarith [hc'.2]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc'), indicator_of_mem (show y ∈ Ico a n from ⟨hya, hc'.1⟩)]
        apply ENNReal.ofReal_le_ofReal
        have hw := hwle y
        have hxy : (x / y) ^ 2 ≤ x ^ 2 * (1 + δ) ^ 2 / n ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          have : n ^ 2 ≤ ((1 + δ) * y) ^ 2 := pow_le_pow_left₀ hn.le hc'.2 2
          nlinarith [sq_nonneg x]
        calc c * w y ≤ c * (x ^ 2 * (1 + δ) ^ 2 / n ^ 2) :=
              mul_le_mul_of_nonneg_left (hw.trans hxy) hc
          _ = K := by rw [hK]; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc'), zero_mul, ENNReal.ofReal_zero]; exact bot_le
    calc _ ≤ ∫⁻ y in Ioi (0 : ℝ), (Ico a n).indicator (fun _ => ENNReal.ofReal K) y :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ ≤ ∫⁻ y, (Ico a n).indicator (fun _ => ENNReal.ofReal K) y :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal K * volume (Ico a n) := lintegral_indicator_const measurableSet_Ico _
      _ = ENNReal.ofReal (K * (n - a)) := by
          rw [Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
      _ = _ := by
          congr 1; rw [hK, ha_def]; field_simp; ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ENNReal.ofReal_zero]
    push Not at h
    refine le_of_eq ?_
    refine (setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_).trans lintegral_zero
    have hy : 0 < y := hy
    by_cases hc' : y < n ∧ n ≤ (1 + δ) * y
    · rw [hwz y hy (hc'.1.le.trans h), mul_zero, ENNReal.ofReal_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc'), zero_mul, ENNReal.ofReal_zero]

lemma measurable_window (w : ℝ → ℝ) (hwm : Measurable w) (δ c n : ℝ) :
    Measurable fun y : ℝ =>
      ENNReal.ofReal ((if y < n ∧ n ≤ (1 + δ) * y then c else 0) * w y) := by
  have hs : MeasurableSet {y : ℝ | y < n ∧ n ≤ (1 + δ) * y} :=
    (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.mul measurable_id))
  exact ENNReal.measurable_ofReal.comp
    ((Measurable.ite hs measurable_const measurable_const).mul hwm)

theorem weighted_prime_power_square (w : ℝ → ℝ) {x V δ : ℝ}
    (hx0 : 0 < x) (hV : 0 < V) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 0.29)
    (hu : 23.15 ≤ log x - V) (hsmall0 : δ^2*(2*(x*exp V)) ≤ 4)
    (hwm : Measurable w) (hwpos : ∀ y, 0 ≤ w y) (hwle : ∀ y, w y ≤ (x/y)^2)
    (hwzlo : ∀ y, 0 < y → y ≤ x*exp (-V) → w y = 0)
    (hwzhi : ∀ y, x*exp V ≤ y → w y = 0) :
    (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (Pfun δ y ^ 2*w y))
      ≤ ENNReal.ofReal (δ*x^2*Eb (log x) V δ) := by
  let L := log x
  let u := L-V
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hy0 : x * exp (-V) = exp u := by
    rw [exp_sub, exp_log hx0, exp_neg, div_eq_mul_inv]
  have hθ : ∀ t : ℝ, 0 < t → Chebyshev.theta t ≤ log 4 * t := fun t ht =>
    Chebyshev.theta_le_log4_mul_x ht.le
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  set Y1 := x * exp V with hY1
  set M : ℕ := ⌊2 * Y1⌋₊ + 1 with hM
  set N : ℕ := ⌊(L + V + 1) / log 2⌋₊ with hN
  have hY1pos : 0 < Y1 := by positivity
  have hlogY1 : log Y1 = L + V := by rw [hY1, log_mul hx0.ne' (exp_pos _).ne', log_exp]
  have hexpu : 3 ≤ exp u := by linarith [add_one_le_exp u]

  set T : ℕ → ℕ → ℝ → ℝ := fun k p y =>
    (if y < (p : ℝ) ^ k ∧ (p : ℝ) ^ k ≤ (1 + δ) * y then (N : ℝ) * log p ^ 2 else 0)
      * w y with hT
  have hTnn : ∀ k p y, 0 ≤ T k p y := by
    intro k p y
    simp only [hT]
    exact mul_nonneg (by split_ifs <;> positivity) (hwpos y)
  have hpt : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (Pfun δ y ^ 2 * w y)
      ≤ ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, ENNReal.ofReal (T k p y) := by
    intro y hy
    have hy : 0 < y := hy
    have hsum : ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, ENNReal.ofReal (T k p y)
        = ENNReal.ofReal (∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, T k p y) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun p _ => hTnn k p y]
      exact Finset.sum_congr rfl fun k _ =>
        (ENNReal.ofReal_sum_of_nonneg fun p _ => hTnn k p y).symm
    rw [hsum]
    apply ENNReal.ofReal_le_ofReal
    by_cases hw : w y = 0
    · rw [hw, mul_zero]
      exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun p _ => hTnn k p y
    have hy0' : exp u < y := by
      rw [← hy0]; by_contra h; exact hw (hwzlo y hy (not_lt.1 h))
    have hyY : y < Y1 := by
      by_contra h; exact hw (hwzhi y (not_lt.1 h))
    have hy2 : 2 ≤ y := by linarith
    have hb2 : (1 + δ) * y ≤ 2 * Y1 := by nlinarith
    have hbM : (1 + δ) * y ≤ M := by
      have := Nat.lt_floor_add_one (2 * Y1)
      rw [hM]; push_cast; linarith
    have hNb : ⌊log ((1 + δ) * y) / log 2⌋₊ ≤ N := by
      apply Nat.floor_le_floor
      apply div_le_div_of_nonneg_right _ hl2.le
      rw [log_mul (by positivity) hy.ne']
      have h1 : log (1 + δ) ≤ δ := by linarith [log_le_sub_one_of_pos (show 0 < 1 + δ by linarith)]
      have h2 : log y ≤ L + V := by rw [← hlogY1]; exact log_le_log hy hyY.le
      linarith
    have hsm : δ ^ 2 * ((1 + δ) * y) ≤ 4 := by
      calc δ ^ 2 * ((1 + δ) * y) ≤ δ ^ 2 * (2 * Y1) := by gcongr
        _ ≤ 4 := hsmall0
    rw [Pfun_eq hδ0 hy2 hbM hNb]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 2 N) (f := fun k => Pk δ M k y)
    have hcard : ((Finset.Icc 2 N).card : ℝ) ≤ N := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : N + 1 - 2 ≤ N)
    have hR : ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, T k p y
        = (N : ℝ) * (∑ k ∈ Finset.Icc 2 N, Pk δ M k y ^ 2) * w y := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Pk_sq hδ0 (Finset.mem_Icc.1 hk).1 hsm, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hT]
      split_ifs <;> ring
    rw [hR]
    have hw0 := hwpos y
    have hsq : (∑ k ∈ Finset.Icc 2 N, Pk δ M k y) ^ 2
        ≤ (N : ℝ) * ∑ k ∈ Finset.Icc 2 N, Pk δ M k y ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hcard
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact mul_le_mul_of_nonneg_right hsq hw0

  have hmeas : ∀ k p, Measurable fun y => ENNReal.ofReal (T k p y) := fun k p =>
    measurable_window w hwm δ _ _
  have hwin : ∀ k ∈ Finset.Icc 2 N, ∀ p ∈ Pset M,
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (T k p y)
        ≤ ENNReal.ofReal (if exp u < (p : ℝ) ^ k then
            (N : ℝ) * log p ^ 2 * δ * (1 + δ) * x ^ 2 / (p : ℝ) ^ k else 0) := by
    intro k _ p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.one_lt.le
    rw [← hy0]
    exact lintegral_window w hwle hwzlo hx0 hδ0 (by positivity) (by positivity)

  set Sk : ℕ → ℝ := fun k => ∑ p ∈ Pset M,
    (if exp u < (p : ℝ) ^ k then log p ^ 2 / (p : ℝ) ^ k else 0) with hSk
  have hSk_le : ∀ k ∈ Finset.Icc 2 N, Sk k ≤ log 4 * Bk u (k - 2) := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by have := (Finset.mem_Icc.1 hk).1; omega⟩
    simp only [hSk, Nat.add_sub_cancel]
    have := sum_k_bound (log_nonneg (by norm_num)) hθ j u M
    simpa [Pset, Bk, Gk] using this
  have hsumB : ∑ k ∈ Finset.Icc 2 N, Bk u (k - 2) ≤ (u + 2) * exp (-u / 2)
      + u / log 2 * (u / 2 + 3 / 4) * exp (-(2 * u) / 3) + 3 * exp (-u) := by
    rw [show Finset.Icc 2 N = Finset.Ico 2 (N + 1) by ext; simp,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    exact sum_Bk_le hu _
  have hreal : ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, (if exp u < (p : ℝ) ^ k then
      (N : ℝ) * log p ^ 2 * δ * (1 + δ) * x ^ 2 / (p : ℝ) ^ k else 0)
      ≤ δ * x ^ 2 * Eb L V δ := by
    have e : ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, (if exp u < (p : ℝ) ^ k then
        (N : ℝ) * log p ^ 2 * δ * (1 + δ) * x ^ 2 / (p : ℝ) ^ k else 0)
        = (N : ℝ) * δ * (1 + δ) * x ^ 2 * ∑ k ∈ Finset.Icc 2 N, Sk k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hSk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    rw [e]
    have hS1 : ∑ k ∈ Finset.Icc 2 N, Sk k ≤ log 4 * ((u + 2) * exp (-u / 2)
        + u / log 2 * (u / 2 + 3 / 4) * exp (-(2 * u) / 3) + 3 * exp (-u)) := by
      calc ∑ k ∈ Finset.Icc 2 N, Sk k ≤ ∑ k ∈ Finset.Icc 2 N, log 4 * Bk u (k - 2) :=
            Finset.sum_le_sum hSk_le
        _ = log 4 * ∑ k ∈ Finset.Icc 2 N, Bk u (k - 2) := by rw [Finset.mul_sum]
        _ ≤ _ := by gcongr
    have hNle : (N : ℝ) ≤ (L + V + 1) / log 2 := Nat.floor_le (by positivity)
    have hSnn : 0 ≤ ∑ k ∈ Finset.Icc 2 N, Sk k :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun p _ => by
        split_ifs
        · have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; positivity
        · exact le_refl 0
    have hEb : δ * x ^ 2 * Eb L V δ = (L + V + 1) / log 2 * δ * (1 + δ) * x ^ 2 * (log 4 *
        ((u + 2) * exp (-u / 2) + u / log 2 * (u / 2 + 3 / 4) * exp (-(2 * u) / 3)
          + 3 * exp (-u))) := by
      unfold Eb; dsimp only [u]; ring
    rw [hEb]
    have hA : 0 ≤ δ * (1 + δ) * x ^ 2 := by positivity
    calc (N : ℝ) * δ * (1 + δ) * x ^ 2 * ∑ k ∈ Finset.Icc 2 N, Sk k
        ≤ (L + V + 1) / log 2 * δ * (1 + δ) * x ^ 2 * ∑ k ∈ Finset.Icc 2 N, Sk k := by
          have := mul_le_mul_of_nonneg_right hNle (mul_nonneg hA hSnn)
          nlinarith [this]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left hS1
          have := hV.le
          positivity
  calc ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Pfun δ y ^ 2 * w y)
      ≤ ∫⁻ y in Ioi (0 : ℝ), ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, ENNReal.ofReal (T k p y) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (T k p y) := by
        rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun p _ => hmeas k p]
        exact Finset.sum_congr rfl fun k _ => lintegral_finsetSum _ fun p _ => hmeas k p
    _ ≤ ∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, ENNReal.ofReal (if exp u < (p : ℝ) ^ k then
          (N : ℝ) * log p ^ 2 * δ * (1 + δ) * x ^ 2 / (p : ℝ) ^ k else 0) :=
        Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun p hp => hwin k hk p hp
    _ = ENNReal.ofReal (∑ k ∈ Finset.Icc 2 N, ∑ p ∈ Pset M, (if exp u < (p : ℝ) ^ k then
          (N : ℝ) * log p ^ 2 * δ * (1 + δ) * x ^ 2 / (p : ℝ) ^ k else 0)) := by
        have hnn : ∀ k p : ℕ, 0 ≤ (if exp u < (p : ℝ) ^ k then
            (N : ℝ) * log p ^ 2 * δ * (1 + δ) * x ^ 2 / (p : ℝ) ^ k else 0) := by
          intro k p; split_ifs
          · have : (0 : ℝ) ≤ p := Nat.cast_nonneg p; positivity
          · exact le_refl 0
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun p _ => hnn k p]
        exact Finset.sum_congr rfl fun k _ =>
          (ENNReal.ofReal_sum_of_nonneg fun p _ => hnn k p).symm
    _ ≤ ENNReal.ofReal (δ * x ^ 2 * Eb L V δ) := ENNReal.ofReal_le_ofReal hreal


end GoldbachEnergy.PowerError


open Real
namespace GoldbachEnergy.PowerError

set_option maxRecDepth 2048 in
theorem log_lower {x : ℝ} (hx : 4*10^18 ≤ x) : (42.8 : ℝ) ≤ log x := by
  have hpow : (2 : ℝ)^247 ≤ x^4 :=
    (show (2:ℝ)^247 ≤ (4*10^18)^4 by norm_num).trans (pow_le_pow_left₀ (by positivity) hx 4)
  have hh := log_le_log (pow_pos (by norm_num : 0 < (2:ℝ)) 247) hpow
  rw [log_pow, log_pow] at hh
  norm_num1 at hh
  linarith only [hh, log_two_gt_d9]

theorem four_fifths_error_parameters {x : ℝ} (hx : 4*10^18 ≤ x) :
    let L := log x
    let V := 3*√L
    let δ := 4/5 * L^2/x
    0 < V ∧ 0 ≤ δ ∧ δ ≤ 0.29 ∧ 23.15 ≤ L-V ∧ δ^2*(2*(x*exp V)) ≤ 4 ∧ 3 ≤ x*exp (-V) := by
  let L := log x
  let V := 3*√L
  let δ := 4/5 * L^2/x
  have hx0 : 0 < x := by linarith
  have hL : 42.8 ≤ L := log_lower hx
  have hL0 : 0 < L := by linarith
  have hxL : exp L = x := exp_log hx0
  have hr := sqrt_nonneg L
  have hr2 := sq_sqrt hL0.le
  have hV0 : 0 < V := mul_pos (by norm_num) (sqrt_pos.mpr hL0)
  have hVhalf : V ≤ L/2 := by
    dsimp [V]
    nlinarith [mul_nonneg (show 0 ≤ L - 36 by linarith) hL0.le,
      sq_nonneg (L/2 - 3*√L)]
  have hu : 23.15 ≤ L - V := by
    by_contra! hp
    have hpos : 0 ≤ L-23.15 := by linarith
    have hlt : L-23.15 < 3*√L := by dsimp [V] at hp; linarith
    have hs := (sq_lt_sq₀ hpos (mul_nonneg (by norm_num) hr)).mpr hlt
    nlinarith [sq_nonneg (L-42.8)]
  have hD0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hD : δ ≤ 0.29 := by
    dsimp only [δ]
    rw [div_le_iff₀ hx0, ← hxL]
    have h3 := pow_div_factorial_le_exp L hL0.le 3
    norm_num [Nat.factorial] at h3
    nlinarith only [h3, mul_nonneg (sq_nonneg L) (show 0 ≤ L-42 by linarith)]
  have hscale : δ^2*(2*(x*exp V)) = (2*(4/5)^2*L^4)/exp (L-V) := by
    rw [exp_sub, hxL]
    dsimp only [δ]
    field_simp
  have h9 := pow_div_factorial_le_exp (x := L/2) (by linarith) 9
  norm_num [Nat.factorial] at h9
  have hp5 : (42 : ℝ)^5 ≤ L^5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  have h4 : (2*(4/5:ℝ)^2*L^4) ≤ 4*exp (L/2) := by
    have hmul := mul_le_mul_of_nonneg_right hp5 (pow_nonneg hL0.le 4)
    nlinarith only [h9, hmul, pow_nonneg hL0.le 4]
  have hsmall : δ^2*(2*(x*exp V)) ≤ 4 := by
    rw [hscale, div_le_iff₀ (exp_pos _)]
    exact h4.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num))
  have hY : 3 ≤ x*exp (-V) := by
    rw [← hxL, ← exp_add]
    linarith [add_one_le_exp (L + -V)]
  exact ⟨hV0,hD0,hD,hu,hsmall,hY⟩

end GoldbachEnergy.PowerError
open Real MeasureTheory Filter Set
open scoped ENNReal
namespace GoldbachEnergy.PowerError

theorem four_fifths_error_moments {x : ℝ} (hx : 4*10^18 ≤ x) (W : ℝ → ℝ)
    (hWm : Measurable W) (hW0 : ∀ v, 0 ≤ W v) (hW1 : ∀ v, W v ≤ 1)
    (hWcut : ∀ v, 3*√(log x) ≤ |v| → W v = 0) :
    let L := log x
    let V := 3*√L
    let δ := 4/5*L^2/x
    let w := fun y : ℝ => (x/y)^2*W (log (x/y))
    (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (Bfun δ y^2*w y))
        ≤ ENNReal.ofReal (4/5*δ^2*x^2/(x*exp (-V))^5) ∧
      (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (Pfun δ y^2*w y))
        ≤ ENNReal.ofReal (δ*x^2*Eb L V δ) := by
  let L := log x
  let V := 3*√L
  let δ := 4/5*L^2/x
  let w := fun y : ℝ => (x/y)^2*W (log (x/y))
  have hx0 : 0 < x := by linarith
  obtain ⟨hV,hd0,hd1,hu,hs,hY⟩ := four_fifths_error_parameters hx
  have hw0 (y : ℝ) : 0 ≤ w y := mul_nonneg (sq_nonneg _) (hW0 _)
  have hwu (y : ℝ) : w y ≤ (x/y)^2 := mul_le_of_le_one_right (sq_nonneg _) (hW1 _)
  have hwm : Measurable w := by dsimp [w]; fun_prop
  have hwlo (y : ℝ) (hy : 0 < y) (hle : y ≤ x*exp (-V)) : w y = 0 := by
    have he : exp V * y ≤ x := by
      calc
        _ ≤ exp V * (x*exp (-V)) := mul_le_mul_of_nonneg_left hle (exp_pos _).le
        _ = _ := by rw [exp_neg]; field_simp
    have hv : V ≤ log (x/y) := (le_log_iff_exp_le (div_pos hx0 hy)).mpr ((le_div_iff₀ hy).mpr he)
    simp [w, hWcut _ (hv.trans (le_abs_self _))]
  have hwhi (y : ℝ) (hle : x * exp V ≤ y) : w y = 0 := by
    have hy := (mul_pos hx0 (exp_pos V)).trans_le hle
    have he := log_le_log (mul_pos hx0 (exp_pos V)) hle
    rw [log_mul hx0.ne' (exp_pos V).ne', log_exp] at he
    have hv : V ≤ -log (x/y) := by rw [log_div hx0.ne' hy.ne']; linarith
    simp [w, hWcut _ (hv.trans (neg_le_abs _))]
  exact ⟨weighted_trivial_square w hw0 hwu hwlo hx0 hd0 hY,
    weighted_prime_power_square w hx0 hV hd0 hd1 hu hs hwm hw0 hwu hwlo hwhi⟩

end GoldbachEnergy.PowerError
end

section
/- The bounded small-integer calculation below uses the least-common-multiple argument
in the public community cut Cut71a746fcfc8bb2e4ed2a63df. The Abel summation
argument below adapts GoldbachRH.Prop13Arith from Anton Vynohradov's
repository revision 471d1c374c326bb26730940269cca3677e5c0817.

Code (scripts/ and lean/): MIT License

Copyright (c) 2026 Anton Vynohradov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open Real Set MeasureTheory
namespace GoldbachEnergy.MangoldtMoment

set_option maxRecDepth 9000 in
set_option maxHeartbeats 500000 in
private theorem lcm_small : ∀ n : Fin 74, Nat.lcmUpto n ^ 2 ≤ 8^(n:ℕ) := by
  decide +kernel

private theorem psi_small {y : ℝ} (hy : 0 ≤ y) (hi : y < 73.2) :
    Chebyshev.psi y ≤ (11/10)*y := by
  let n := ⌊y⌋₊
  have hn : n < 74 := (Nat.floor_lt hy).2 (by norm_num; linarith)
  have h : Nat.lcmUpto n * Nat.lcmUpto n ≤ 8^n := by
    simpa only [sq] using lcm_small ⟨n, hn⟩
  have hR : (Nat.lcmUpto n : ℝ) * Nat.lcmUpto n ≤ (8 : ℝ)^n := by exact_mod_cast h
  have hp : 0 < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  have hl := Real.log_le_log (mul_pos hp hp) hR
  rw [Real.log_mul hp.ne' hp.ne', Real.log_pow, show (8:ℝ) = 2^3 by norm_num,
    Real.log_pow] at hl
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  change log (Nat.lcmUpto n : ℝ) ≤ _
  calc
    _ ≤ (3/2*log 2)*n := by push_cast at hl; linarith
    _ ≤ (11/10 : ℝ)*n := mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hy) (by norm_num)

private theorem log_sq_le_sqrt {x : ℝ} (hx : 1 ≤ x) :
    log x ^ 2 ≤ (9/4)*√x := by
  have ht := log_nonneg hx
  have he := add_one_le_exp (log x / 4 - 1)
  rw [exp_sub] at he
  have he' := (le_div_iff₀ (exp_pos 1)).mp he
  have hh : (8/3 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have ha : (2/3)*log x ≤ exp (log x/4) := by
    nlinarith only [he', mul_nonneg (sub_nonneg.mpr hh) ht]
  have hs := pow_le_pow_left₀ (by positivity) ha 2
  rw [show exp (log x/4) ^ 2 = √x by
    rw [sq, ← exp_add, show log x/4+log x/4=log x/2 by ring,
      exp_half, exp_log (by linarith)]] at hs
  nlinarith

theorem psi_le
    (hRH : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {x : ℝ} (hx : 0 ≤ x) : Chebyshev.psi x ≤ (11/10)*x := by
  by_cases hlo : x < 73.2
  · exact psi_small hx hlo
  have h := Conjectures.Goldbach.RhSchoenfeldPsi hRH x (le_of_not_gt hlo)
  have hset : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by ext n; simp [Nat.succ_le_iff]
  rw [hset, ← Chebyshev.psi] at h
  have hl := log_sq_le_sqrt (x := x) (by linarith)
  have hπ : (9/4 : ℝ) ≤ (4/5)*π := by linarith [pi_gt_three]
  have h1 := mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_right hπ (sqrt_nonneg x))) (sqrt_nonneg x)
  have h2 : √x * log x ^ 2 / (8 * π) ≤ x/10 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [h1, congrArg (fun u : ℝ => π*u) (sq_sqrt hx)]
  linarith [le_abs_self (Chebyshev.psi x - x)]


private noncomputable def g (t : ℝ) := log t/t
private noncomputable def dg (t : ℝ) := (1-log t)/t^2
private theorem deriv_g {t : ℝ} (ht : 0 < t) : HasDerivAt g (dg t) t := by
  have h := (hasDerivAt_log ht.ne').div (hasDerivAt_id' t) ht.ne'
  exact h.congr_deriv (by simp [dg, ht.ne'])

private theorem g_pos {t : ℝ} (ht : 1 ≤ t) : 0 ≤ g t :=
  div_nonneg (log_nonneg ht) (by linarith)

private theorem abel_tail
    (hRH : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {x : ℝ} (hx : exp 1 ≤ x) :
    ∑ n ∈ Finset.Ioc ⌊exp (1:ℝ)⌋₊ ⌊x⌋₊, g n * ArithmeticFunction.vonMangoldt n ≤
      (11/10)*log x ^ 2 /2 + 11/20 := by
  have he1 : 1 ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hp : ∀ t ∈ Icc (exp 1) x, 0 < t := fun t h => (exp_pos 1).trans_le h.1
  have hd : ∀ t ∈ Icc (exp 1) x, deriv g t = dg t := fun t h => (deriv_g (hp t h)).deriv
  have hc : ContinuousOn dg (Icc (exp 1) x) :=
    (continuousOn_const.sub (continuousOn_id.log (fun t h => (hp t h).ne'))).div
      (continuousOn_id.pow 2) (fun t h => pow_ne_zero _ (hp t h).ne')
  have hdi : IntegrableOn (deriv g) (Icc (exp 1) x) :=
    hc.integrableOn_Icc.congr_fun (fun t h => (hd t h).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul (fun n => ArithmeticFunction.vonMangoldt n) (exp_pos 1).le hx
    (fun t h => (deriv_g (hp t h)).differentiableAt) hdi
  simp only [← Chebyshev.psi_eq_sum_Icc] at habel
  rw [habel]
  have hdiPsi : IntegrableOn (fun t => dg t * Chebyshev.psi t) (Ioc (exp 1) x) := by
    have h : IntegrableOn Chebyshev.psi (Icc (exp 1) x) := (Chebyshev.psi_mono.monotoneOn _).integrableOn_isCompact (isCompact_Icc (a := exp 1) (b := x))
    exact ((h.mul_continuousOn hc isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
      (fun t _ => mul_comm _ _) measurableSet_Ioc
  have hC : ContinuousOn (fun t => dg t * ((11/10)*t)) (Icc (exp 1) x) :=
    hc.mul (continuousOn_const.mul continuousOn_id)
  have hInt : (∫ t in Ioc (exp 1) x, dg t * ((11/10)*t)) ≤
      ∫ t in Ioc (exp 1) x, deriv g t * Chebyshev.psi t := by
    have eq' : (∫ t in Ioc (exp 1) x, deriv g t * Chebyshev.psi t) =
        ∫ t in Ioc (exp 1) x, dg t * Chebyshev.psi t :=
      setIntegral_congr_fun measurableSet_Ioc (fun t h => by rw [hd t (Ioc_subset_Icc_self h)])
    rw [eq']
    apply setIntegral_mono_on (hC.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hdiPsi measurableSet_Ioc
    intro t h
    apply mul_le_mul_of_nonpos_left (psi_le hRH ((exp_pos 1).trans h.1).le)
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    linarith [log_le_log (exp_pos 1) h.1.le, log_exp (1:ℝ)]
  have hprim : (∫ t in Ioc (exp 1) x, dg t * ((11/10)*t)) =
      (11/10)*(log x - log x^2/2) - (11/10)*(1-1^2/2) := by
    rw [← intervalIntegral.integral_of_le hx]
    let F : ℝ → ℝ := fun t => (11/10)*(log t - log t^2/2)
    have hh : (∫ t in (exp 1)..x, dg t * ((11/10)*t)) = F x - F (exp 1) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hC.intervalIntegrable_of_Icc hx)
      intro t h
      rw [uIcc_of_le hx] at h
      have ht := hp t h
      have D := hasDerivAt_log ht.ne'
      have D' := (D.sub ((D.pow 2).div_const 2)).const_mul (11/10)
      convert D' using 1
      simp only [dg]; field_simp; ring
    simpa [F] using hh
  have hmain : g x * Chebyshev.psi x ≤ (11/10)*log x := by
    calc
      _ ≤ g x * ((11/10)*x) := mul_le_mul_of_nonneg_left (psi_le hRH ((exp_pos 1).trans_le hx).le) (g_pos (he1.trans hx))
      _ = _ := by unfold g; field_simp [(exp_pos 1).trans_le hx |>.ne']
  have hbase := mul_nonneg (g_pos he1) (Chebyshev.psi_nonneg (exp 1))
  linarith

theorem prefix_le
    (hRH : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {x : ℝ} :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n ^ 2 / (n:ℝ) ≤ (11/10)*log x ^ 2 /2 + 4/5 := by
  have reduce : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n ^ 2 / (n:ℝ) ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n * ArithmeticFunction.vonMangoldt n := by
    apply Finset.sum_le_sum
    intro n h
    have hL := mul_le_mul_of_nonneg_right (@ArithmeticFunction.vonMangoldt_le_log n)
      (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    unfold g; rw [div_mul_eq_mul_div, sq]
    exact div_le_div_of_nonneg_right hL (by positivity)
  apply reduce.trans
  have hfloor : ⌊exp (1:ℝ)⌋₊ = 2 := by
    apply (Nat.floor_eq_iff (exp_pos 1).le).2
    norm_num; constructor <;> linarith [exp_one_gt_d9, exp_one_lt_d9]
  have hsmall : ∑ n ∈ Finset.Icc 1 (2:ℕ), g n * ArithmeticFunction.vonMangoldt n ≤ 1/4 := by
    have hset : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hset]; simp [g, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    nlinarith [mul_nonneg (sub_nonneg.mpr (show log 2 ≤ 7/10 by linarith [log_two_lt_d9]))
      (show 0 ≤ 7/10+log 2 by linarith [log_pos (show (1:ℝ)<2 by norm_num)])]
  by_cases he : exp 1 ≤ x
  · have h2 : 2 ≤ ⌊x⌋₊ := hfloor ▸ Nat.floor_le_floor he
    have hset : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 2 ∪ Finset.Ioc 2 ⌊x⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdis : Disjoint (Finset.Icc 1 2) (Finset.Ioc 2 ⌊x⌋₊) := by
      apply Finset.disjoint_left.2; intro n ha hb
      have := (Finset.mem_Icc.1 ha).2; have := (Finset.mem_Ioc.1 hb).1; omega
    have htail := abel_tail hRH he
    rw [hfloor] at htail
    rw [hset, Finset.sum_union hdis]; linarith
  · have hb : ⌊x⌋₊ ≤ 2 := hfloor ▸ Nat.floor_le_floor (le_of_not_ge he)
    have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 2 := Finset.Icc_subset_Icc_right hb
    have hred := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => g n * ArithmeticFunction.vonMangoldt n) hsub
      (fun n h _ => mul_nonneg (g_pos (by exact_mod_cast (Finset.mem_Icc.1 h).1)) (by positivity))
    nlinarith [sq_nonneg (log x)]

private theorem step_integral {W : ℝ → ℝ} (hcW : Continuous W) {V a b : ℝ}
    (hanti : AntitoneOn W (Icc 0 V)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ V) :
    W b * ((b ^ 2 - a ^ 2) / 2) ≤ ∫ v in a..b, v * W v := by
  have hc : Continuous fun v : ℝ => v * W v := continuous_id.mul hcW
  have h1 : ∫ v in a..b, v * W b = W b * ((b ^ 2 - a ^ 2) / 2) := by
    rw [intervalIntegral.integral_mul_const, integral_id]; ring
  rw [← h1]
  refine intervalIntegral.integral_mono_on hab
    ((continuous_id.mul continuous_const).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) fun v hv => ?_
  exact mul_le_mul_of_nonneg_left (hanti ⟨ha.trans hv.1, hv.2.trans hb⟩ ⟨ha.trans hab, hb⟩ hv.2) (ha.trans hv.1)

theorem weighted_le (hRH : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {W : ℝ → ℝ} (hcW : Continuous W) {V : ℝ} (hV0 : 0 ≤ V)
    (hantiW : AntitoneOn W (Icc 0 V)) (hnonneg : ∀ v, 0 ≤ W v) (hw1 : W 0 ≤ 1)
    (hmass : (∫ v in (0:ℝ)..V, v * W v) ≤ V^2/π^2) :
    ∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, ArithmeticFunction.vonMangoldt n ^ 2 / (n : ℝ) * W (log n) ≤
      4/5 + (11/10)*V^2/π^2 := by
  set N := ⌊exp V⌋₊ with hN
  have hNle : (N : ℝ) ≤ exp V := Nat.floor_le (exp_pos V).le
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using (one_le_exp_iff.mpr hV0))
  let x : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n ^ 2 / (n : ℝ)
  let w : ℕ → ℝ := fun n => W (log n)
  have hx0 : ∀ n, 0 ≤ x n := fun n => by positivity
  have hw0 : ∀ n, 0 ≤ w n := fun n => hnonneg _
  have hc : Continuous fun v : ℝ => v * W v := continuous_id.mul hcW
  have hS : ∀ m : ℕ, 1 ≤ m → ∑ n ∈ Finset.Icc 1 m, x n ≤ (11/10)*log m ^ 2 / 2 + 4/5 := by
    intro m _
    have := prefix_le hRH (x := m)
    rwa [Nat.floor_natCast] at this
  have hlogle : ∀ m : ℕ, 1 ≤ m → m ≤ N → log m ≤ V := by
    intro m hm hmN
    rw [log_le_iff_le_exp (by exact_mod_cast hm)]
    exact (Nat.cast_le.2 hmN).trans hNle
  -- the invariant
  have key : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∑ n ∈ Finset.Icc 1 m, x n * w n
        + ((11/10)*log m ^ 2 / 2 + 4/5 - ∑ n ∈ Finset.Icc 1 m, x n) * w m
        ≤ 4/5 + (11/10)*∫ v in (0 : ℝ)..log m, v * W v := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      have hx1 : x 1 = 0 := by simp [x]
      have hw1 : w 1 ≤ 1 := by simpa [w] using hw1
      simp only [Finset.Icc_self, Finset.sum_singleton, hx1, Nat.cast_one, log_one]
      simp only [intervalIntegral.integral_same]
      nlinarith [hw0 1]
    | succ m hm ih =>
      intro hmN
      have ih' := ih (by omega)
      have ha : (0 : ℝ) ≤ log m := log_nonneg (by exact_mod_cast hm)
      have hab : log (m : ℝ) ≤ log ((m + 1 : ℕ) : ℝ) :=
        log_le_log (by exact_mod_cast hm) (by push_cast; linarith)
      have hb : log ((m + 1 : ℕ) : ℝ) ≤ V := hlogle (m + 1) (by omega) hmN
      have hstep := step_integral hcW hantiW ha hab hb
      have hadd : (∫ v in (0 : ℝ)..log m, v * W v)
          + ∫ v in log (m : ℝ)..log ((m + 1 : ℕ) : ℝ), v * W v
          = ∫ v in (0 : ℝ)..log ((m + 1 : ℕ) : ℝ), v * W v :=
        intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 (log m))
          (hc.intervalIntegrable (log m) (log ((m + 1 : ℕ) : ℝ)))
      have hanti : w (m + 1) ≤ w m := hantiW ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
      have hgap : 0 ≤ (11/10)*log m ^ 2 / 2 + 4/5 - ∑ n ∈ Finset.Icc 1 m, x n := by
        linarith [hS m hm]
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ← hadd]
      have h1 := mul_le_mul_of_nonneg_left hanti hgap
      simp only [w] at hstep h1 ih' ⊢
      nlinarith [h1, hstep, ih']
  have hfin := key N hN1 le_rfl
  have hgapN : 0 ≤ ((11/10)*log N ^ 2 / 2 + 4/5 - ∑ n ∈ Finset.Icc 1 N, x n) * w N :=
    mul_nonneg (by linarith [hS N hN1]) (hw0 N)
  have hlogN : log N ≤ V := hlogle N hN1 le_rfl
  have hlogN0 : (0 : ℝ) ≤ log N := log_nonneg (by exact_mod_cast hN1)
  have htail : 0 ≤ ∫ v in log (N : ℝ)..V, v * W v :=
    intervalIntegral.integral_nonneg hlogN fun v hv =>
      mul_nonneg (hlogN0.trans hv.1) (hnonneg v)
  have hadd : (∫ v in (0 : ℝ)..log N, v * W v) + ∫ v in log (N : ℝ)..V, v * W v
      = ∫ v in (0 : ℝ)..V, v * W v :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (log N)) (hc.intervalIntegrable (log N) V)
  have hsub : ∑ n ∈ Finset.Icc 2 N, x n * w n ≤ ∑ n ∈ Finset.Icc 1 N, x n * w n := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => mul_nonneg (hx0 n) (hw0 n)
    intro n hn
    have := Finset.mem_Icc.1 hn
    exact Finset.mem_Icc.2 ⟨by omega, this.2⟩
  change ∑ n ∈ Finset.Icc 2 N, x n * w n ≤ _
  rw [show (11/10 : ℝ)*V^2/π^2 = (11/10)*(V^2/π^2) by ring]
  linarith only [hmass, hfin, hgapN, hsub, htail, hadd]

end GoldbachEnergy.MangoldtMoment
end

section
namespace Conjectures.Goldbach.FourFifths

noncomputable def zeroWindowNumerator (ell b t : ℝ) : ℝ :=
  (b - 1)^2 + 4*b*Real.sin (t*ell/2)^2

noncomputable def zeroWindowNumeratorD (ell b t : ℝ) : ℝ :=
  4*b*ell*Real.sin (t*ell/2)*Real.cos (t*ell/2)

noncomputable def zeroWindowEnergy (ell b t : ℝ) : ℝ :=
  zeroWindowNumerator ell b t / (t^2 + 1/4)

noncomputable def zeroWindowEnergyD (ell b t : ℝ) : ℝ :=
  (zeroWindowNumeratorD ell b t - 2*t*zeroWindowEnergy ell b t)/(t^2+1/4)

noncomputable def zeroWindowLogWeight (ell b t : ℝ) : ℝ :=
  zeroWindowEnergy ell b t * Real.log (t / (2*Real.pi))

noncomputable def zeroWindowLogWeightD (ell b t : ℝ) : ℝ :=
  zeroWindowEnergyD ell b t * Real.log (t / (2*Real.pi)) + zeroWindowEnergy ell b t / t

theorem zeroWindowEnergy_hasDerivAt (ell b t : ℝ) :
    HasDerivAt (zeroWindowEnergy ell b) (zeroWindowEnergyD ell b t) t := by
  have hid := hasDerivAt_id' t
  have hs := ((hid.mul_const ell).div_const 2).sin
  have hn : HasDerivAt (zeroWindowNumerator ell b) (zeroWindowNumeratorD ell b t) t := by
    apply (((hs.pow 2).const_mul (4*b)).const_add ((b-1)^2)).congr_deriv
    dsimp [zeroWindowNumeratorD]
    ring
  have hp : 0 < t^2 + 1/4 := by positivity
  apply (hn.div ((hid.pow 2).add_const (1/4 : ℝ)) hp.ne').congr_deriv
  dsimp [zeroWindowEnergyD, zeroWindowEnergy]
  field_simp [hp.ne']

theorem zeroWindowLogWeight_hasDerivAt (ell b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (zeroWindowLogWeight ell b) (zeroWindowLogWeightD ell b t) t := by
  have hl := ((hasDerivAt_id' t).div_const (2*Real.pi)).log (by dsimp; positivity)
  apply ((zeroWindowEnergy_hasDerivAt ell b t).mul hl).congr_deriv
  dsimp [zeroWindowLogWeightD]
  field_simp [ht.ne', Real.pi_ne_zero]

theorem zeroWindowEnergy_end_bounds {ell b δ t : ℝ} (hl : 0 ≤ ell) (hle : ell ≤ δ)
    (hb : 1 ≤ b) (hb2 : b ≤ 2) (hbδ : b - 1 ≤ δ) (ht : 1 ≤ t) :
    0 ≤ zeroWindowEnergy ell b t ∧ zeroWindowEnergy ell b t ≤ 3*δ^2 ∧
      zeroWindowEnergy ell b t ≤ 9 / t^2 := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have ht2 : 1 ≤ t^2 := one_le_pow₀ ht
  have hp : 0 < t^2 + 1/4 := by positivity
  have hb0 : 0 ≤ b := by linarith
  have h1 := pow_le_pow_left₀ (sub_nonneg.mpr hb) hbδ 2
  have h2 := mul_le_mul hb2 (pow_le_pow_left₀ hl hle 2) (sq_nonneg ell) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left (Real.sin_sq_le_sq (x := t*ell/2)) (show 0 ≤ 4*b by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
  have h5 := mul_le_mul_of_nonneg_left ht2 (sq_nonneg δ)
  have h6 := pow_le_pow_left₀ (sub_nonneg.mpr hb) (show b-1 ≤ 1 by linarith) 2
  have h7 := mul_le_mul hb2 (Real.sin_sq_le_one (t*ell/2)) (sq_nonneg _) (by norm_num)
  dsimp [zeroWindowEnergy, zeroWindowNumerator]
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_, ?_⟩
  · nlinarith only [h1,h3,h4,h5,sq_nonneg δ]
  · apply (div_le_div_iff₀ hp (sq_pos_of_pos ht0)).mpr
    have hn : (b-1)^2 + 4*b*Real.sin (t*ell/2)^2 ≤ 9 := by nlinarith only [h6,h7]
    nlinarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg t)]

theorem zeroWindowNumeratorD_bounds {ell b δ t : ℝ} (hl : 0 ≤ ell) (hle : ell ≤ δ)
    (hb : 0 ≤ b) (hb2 : b ≤ 2) (ht : 0 ≤ t) :
    |zeroWindowNumeratorD ell b t| ≤ 4*t*δ^2 ∧ |zeroWindowNumeratorD ell b t| ≤ 8*ell := by
  have hcoef : 0 ≤ 4*b*ell := by positivity
  have hmul : |zeroWindowNumeratorD ell b t| ≤ 4*b*ell*|Real.sin (t*ell/2)| := by
    dsimp [zeroWindowNumeratorD]
    rw [abs_mul, abs_mul, abs_of_nonneg hcoef]
    exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have hsin := Real.abs_sin_le_abs (x := t*ell/2)
  rw [abs_of_nonneg (show 0 ≤ t*ell/2 by positivity)] at hsin
  have hbell := mul_le_mul hb2 (pow_le_pow_left₀ hl hle 2) (sq_nonneg ell) (by norm_num)
  constructor
  · have h := mul_le_mul_of_nonneg_right hbell ht
    nlinarith only [hmul, mul_le_mul_of_nonneg_left hsin hcoef, h]
  · have h := abs_le.mpr ⟨Real.neg_one_le_sin (t*ell/2), Real.sin_le_one _⟩
    nlinarith only [hmul, mul_le_mul_of_nonneg_left h hcoef, mul_le_mul_of_nonneg_right hb2 hl]


theorem zeroWindowEnergyD_bounds {ell b δ t : ℝ} (hl : 0 ≤ ell) (hle : ell ≤ δ)
    (hb : 1 ≤ b) (hb2 : b ≤ 2) (hbδ : b-1 ≤ δ) (ht : 1 ≤ t) :
    |zeroWindowEnergyD ell b t| ≤ 10*δ^2/t ∧
      |zeroWindowEnergyD ell b t| ≤ 8*ell/t^2 + 18/t^3 := by
  have ht0 : 0 < t := by linarith
  have hD : 0 < t^2+1/4 := by positivity
  obtain ⟨hE0, hEs, hEl⟩ := zeroWindowEnergy_end_bounds hl hle hb hb2 hbδ ht
  obtain ⟨hNs, hNl⟩ := zeroWindowNumeratorD_bounds hl hle (by linarith) hb2 ht0.le
  have hsub := abs_sub (zeroWindowNumeratorD ell b t) (2*t*zeroWindowEnergy ell b t)
  rw [abs_of_nonneg (show 0 ≤ 2*t*zeroWindowEnergy ell b t by positivity)] at hsub
  dsimp [zeroWindowEnergyD]
  rw [abs_div, abs_of_pos hD]
  have hds (v : ℝ) (hv : 0 ≤ v) : v/(t^2+1/4) ≤ v/t^2 :=
    div_le_div_of_nonneg_left hv (sq_pos_of_pos ht0) (by linarith)
  constructor
  · apply (hds _ (abs_nonneg _)).trans
    apply (div_le_iff₀ (sq_pos_of_pos ht0)).mpr
    have he : 10*δ^2/t*t^2 = 10*t*δ^2 := by field_simp
    rw [he]
    nlinarith only [hsub,hNs,mul_le_mul_of_nonneg_left hEs ht0.le]
  · apply (hds _ (abs_nonneg _)).trans
    apply (div_le_iff₀ (sq_pos_of_pos ht0)).mpr
    have he : (8*ell/t^2 + 18/t^3)*t^2 = 8*ell + 18/t := by field_simp
    rw [he]
    have hT : 2*t*zeroWindowEnergy ell b t ≤ 18/t := by
      apply (le_div_iff₀ ht0).mpr
      nlinarith only [(le_div_iff₀ (sq_pos_of_pos ht0)).mp hEl]
    linarith only [hsub,hNl,hT]

theorem zeroWindowLogWeightD_bounds {ell b δ t : ℝ} (hl : 0 ≤ ell) (hle : ell ≤ δ)
    (hb : 1 ≤ b) (hb2 : b ≤ 2) (hbδ : b-1 ≤ δ) (ht : 2*Real.pi ≤ t) :
    |zeroWindowLogWeightD ell b t| ≤ (10*δ^2/t)*(Real.log t+1) ∧
    |zeroWindowLogWeightD ell b t| ≤ (8*ell/t^2 + 27/t^3)*(Real.log t+1) := by
  have ht1 : 1 ≤ t := by linarith [Real.pi_gt_three]
  have ht0 : 0 < t := by linarith
  have hA : 0 < 2*Real.pi := by positivity
  have hL : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hM : 0 ≤ Real.log (t/(2*Real.pi)) := Real.log_nonneg ((one_le_div hA).mpr ht)
  have hMT : Real.log (t/(2*Real.pi)) ≤ Real.log t := by
    rw [Real.log_div ht0.ne' hA.ne']
    linarith [Real.log_nonneg (show 1 ≤ 2*Real.pi by linarith [Real.pi_gt_three])]
  obtain ⟨hE0,hEs,hEl⟩ := zeroWindowEnergy_end_bounds hl hle hb hb2 hbδ ht1
  obtain ⟨hDs,hDl⟩ := zeroWindowEnergyD_bounds hl hle hb hb2 hbδ ht1
  have hsum := abs_add_le (zeroWindowEnergyD ell b t * Real.log (t/(2*Real.pi))) (zeroWindowEnergy ell b t/t)
  rw [abs_mul, abs_of_nonneg hM, abs_of_nonneg (div_nonneg hE0 ht0.le)] at hsum
  dsimp [zeroWindowLogWeightD]
  constructor
  · apply hsum.trans
    have hprod := mul_le_mul hDs hMT hM (by positivity)
    have hbase := div_le_div_of_nonneg_right hEs ht0.le
    rw [mul_add, mul_one]
    exact add_le_add hprod (hbase.trans (div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg δ]) ht0.le))
  · apply hsum.trans
    have hprod := mul_le_mul hDl hMT hM (by positivity)
    have hbase := div_le_div_of_nonneg_right hEl ht0.le
    rw [show 9/t^2/t = 9/t^3 by ring] at hbase
    have h1 : 0 ≤ 8*ell/t^2 := by positivity
    have h2 : 18/t^3 ≤ 27/t^3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h3 : 9/t^3 ≤ 27/t^3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    rw [mul_add, mul_one]
    exact add_le_add (hprod.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl h2) hL))
      (hbase.trans (h3.trans (le_add_of_nonneg_left h1)))


theorem complex_coefficient_normSq {c : ℝ} (hc : 0 < c) {ρ : ℂ} (hρ : ρ.re = 1/2) :
    Complex.normSq ((((c : ℂ) ^ ρ) - 1) / ρ) =
      zeroWindowEnergy (Real.log c) (Real.sqrt c) ρ.im := by
  have hcn : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hm : Complex.normSq ((c : ℂ) ^ ρ) = (Real.sqrt c)^2 := by
    rw [← Complex.sq_norm, Complex.norm_cpow_eq_rpow_re_of_pos hc, hρ, Real.sqrt_eq_rpow]
  have he : (((c : ℂ) ^ ρ).re) = Real.sqrt c * Real.cos (ρ.im * Real.log c) := by
    rw [Complex.cpow_def_of_ne_zero hcn, ← Complex.ofReal_log hc.le, Complex.exp_re,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, hρ, mul_one_div, ← Real.log_sqrt hc.le,
      Real.exp_log (Real.sqrt_pos.mpr hc), mul_comm (Real.log c) ρ.im]
  have hd : Complex.normSq ρ = ρ.im^2 + 1/4 := by rw [Complex.normSq_apply, hρ]; ring
  have hcos : Real.cos (ρ.im*Real.log c) = 1-2*Real.sin (ρ.im*Real.log c/2)^2 := by
    convert Real.cos_two_mul_eq_one_sub (ρ.im*Real.log c/2) using 2
    ring
  rw [Complex.normSq_div, Complex.normSq_sub, hm, hd]
  simp only [map_one, mul_one, he, hcos]
  dsimp [zeroWindowEnergy, zeroWindowNumerator]
  ring

theorem zeroWindowEnergy_abs (ell b t : ℝ) :
    zeroWindowEnergy ell b |t| = zeroWindowEnergy ell b t := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    simp [zeroWindowEnergy, zeroWindowNumerator, neg_mul, neg_div]

theorem zeroWindowLogWeight_cutoff (ell b : ℝ) : zeroWindowLogWeight ell b (2 * Real.pi) = 0 := by
  simp [zeroWindowLogWeight,Real.pi_ne_zero]

theorem zeroWindowLogWeight_nonneg {ell b t : ℝ} (hb : 0 ≤ b) (ht : 2*Real.pi ≤ t) :
    0 ≤ zeroWindowLogWeight ell b t := by
  have hl := Real.log_nonneg ((one_le_div (show 0 < 2*Real.pi by positivity)).mpr ht)
  dsimp [zeroWindowLogWeight, zeroWindowEnergy, zeroWindowNumerator]
  positivity


theorem zeroWindowLogWeightD_continuousOn {S : Set ℝ} (hS : ∀ x ∈ S, 0 < x) (ell b : ℝ) :
    ContinuousOn (zeroWindowLogWeightD ell b) S := by
  intro t ht
  have ht0 := hS t ht
  apply ContinuousAt.continuousWithinAt
  unfold zeroWindowLogWeightD zeroWindowEnergyD zeroWindowEnergy zeroWindowNumeratorD zeroWindowNumerator
  fun_prop (disch := positivity)

noncomputable def zeroWindowError (ell b t : ℝ) : ℝ :=
  (Real.log t+4)*|zeroWindowLogWeightD ell b t|

noncomputable def zeroWindowErrorPoly (L : ℝ) : ℝ :=
  10*(L+4)*(L+1)*L + 8*(L^2 + 7*L + 11) + 27*(L^2/2 + 3*L + 7/2)

private theorem zeroWindowError_cont {ell b a d : ℝ} (ha : 0 < a) (had : a ≤ d) :
    ContinuousOn (zeroWindowError ell b) (Set.uIcc a d) := by
  rw [Set.uIcc_of_le had]
  have hc := zeroWindowLogWeightD_continuousOn (S := Set.Icc a d) (fun x hx => ha.trans_le hx.1) ell b
  have hlog : ContinuousOn Real.log (Set.Icc a d) :=
    continuousOn_id.log (fun x hx => (ha.trans_le hx.1).ne')
  exact (hlog.add continuousOn_const).mul hc.abs

theorem zeroWindowError_integral_prefix {ell b δ C : ℝ} (hl : 0 ≤ ell) (hle : ell ≤ δ)
    (hb : 1 ≤ b) (hb2 : b ≤ 2) (hbδ : b-1 ≤ δ) (hC : 2*Real.pi ≤ C) :
    (∫ t in 2*Real.pi..C, zeroWindowError ell b t) ≤
      10*δ^2*(Real.log C+4)*(Real.log C+1)*Real.log C := by
  let A := 2*Real.pi
  have hA : 0 < A := by dsimp [A]; positivity
  have hA1 : 1 ≤ A := by dsimp [A]; linarith [Real.pi_gt_three]
  have hC0 := hA.trans_le hC
  have hLC := Real.log_nonneg (hA1.trans hC)
  let K := 10*δ^2*(Real.log C+4)*(Real.log C+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hc : ContinuousOn (fun t : ℝ => K * t⁻¹) (Set.uIcc A C) := by
    apply continuousOn_const.mul
    exact continuousOn_id.inv₀ fun t ht => (hA.trans_le ((Set.uIcc_of_le hC) ▸ ht).1).ne'
  calc
    _ ≤ ∫ t in A..C, K * t⁻¹ := by
      apply intervalIntegral.integral_mono_on hC ((zeroWindowError_cont hA hC).intervalIntegrable)
        hc.intervalIntegrable
      intro t ht
      have ht0 := hA.trans_le ht.1
      have hlog := Real.log_nonneg (hA1.trans ht.1)
      have hlt := Real.log_le_log (hA.trans_le ht.1) ht.2
      have hsd := (zeroWindowLogWeightD_bounds hl hle hb hb2 hbδ ht.1).1
      calc
        _ ≤ (Real.log C+4) * ((10*δ^2/t)*(Real.log C+1)) := by
          exact mul_le_mul (by linarith) (hsd.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
            (abs_nonneg _) (by positivity)
        _ = _ := by dsimp [K]; ring
    _ = K*(Real.log C-Real.log A) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hA hC0, Real.log_div hC0.ne' hA.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.log_nonneg hA1]) hK

private noncomputable def zeroWindowTailPrimitive (ell t : ℝ) : ℝ :=
  8*ell*((Real.log t)^2 + 7*Real.log t + 11)/t +
    27*((Real.log t)^2/2 + 3*Real.log t + 7/2)/t^2

private theorem zeroWindowTailPrimitive_deriv (ell : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => -zeroWindowTailPrimitive ell x)
      ((Real.log t+4)*((8*ell/t^2 + 27/t^3)*(Real.log t+1))) t := by
  have hid := hasDerivAt_id' t
  have hlog := Real.hasDerivAt_log ht.ne'
  have h1 := ((((hlog.pow 2).add (hlog.const_mul 7)).add_const 11).const_mul (8*ell)).div hid ht.ne'
  have h2 := (((((hlog.pow 2).div_const 2).add (hlog.const_mul 3)).add_const (7/2 : ℝ)).const_mul 27).div
    (hid.pow 2) (pow_ne_zero 2 ht.ne')
  apply (h1.add h2).neg.congr_deriv
  dsimp
  field_simp [ht.ne']
  ring

theorem zeroWindowError_integral_bound {ell b δ B : ℝ} (hl : 0 < ell) (hle : ell ≤ δ)
    (hb : 1 ≤ b) (hb2 : b ≤ 2) (hbδ : b-1 ≤ δ) (hC : 2*Real.pi ≤ 1/ell) (hB : 1/ell ≤ B) :
    (∫ t in 2*Real.pi..B, zeroWindowError ell b t) ≤ δ^2 * zeroWindowErrorPoly (Real.log (1/ell)) := by
  let A := 2*Real.pi
  let C := 1/ell
  let L := Real.log C
  have hA : 0 < A := by dsimp [A]; positivity
  have hA1 : 1 ≤ A := by dsimp [A]; linarith [Real.pi_gt_three]
  have hC0 := hA.trans_le hC
  have hB0 := hC0.trans_le hB
  have hL : 0 ≤ L := Real.log_nonneg (hA1.trans hC)
  have hLB := Real.log_nonneg ((hA1.trans hC).trans hB)
  have hpre := zeroWindowError_integral_prefix hl.le hle hb hb2 hbδ hC
  have htail : (∫ t in C..B, zeroWindowError ell b t) ≤ zeroWindowTailPrimitive ell C := by
    let G (t : ℝ) := (Real.log t+4)*((8*ell/t^2+27/t^3)*(Real.log t+1))
    have hG : ContinuousOn G (Set.uIcc C B) := by
      intro t ht
      have ht0 := hC0.trans_le (((Set.uIcc_of_le hB) ▸ ht).1)
      apply ContinuousAt.continuousWithinAt
      dsimp [G]
      fun_prop (disch := positivity)
    calc
      _ ≤ ∫ t in C..B, G t := by
        apply intervalIntegral.integral_mono_on hB (zeroWindowError_cont hC0 hB).intervalIntegrable hG.intervalIntegrable
        intro t ht
        have hlog := Real.log_nonneg ((hA1.trans hC).trans ht.1)
        exact mul_le_mul_of_nonneg_left (zeroWindowLogWeightD_bounds hl.le hle hb hb2 hbδ (hC.trans ht.1)).2 (by positivity)
      _ = -zeroWindowTailPrimitive ell B - -zeroWindowTailPrimitive ell C := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hG.intervalIntegrable
        intro t ht
        exact zeroWindowTailPrimitive_deriv ell (hC0.trans_le (((Set.uIcc_of_le hB) ▸ ht).1))
      _ ≤ _ := by
        have hpos : 0 ≤ zeroWindowTailPrimitive ell B := by dsimp [zeroWindowTailPrimitive]; positivity
        linarith
  have hc : zeroWindowTailPrimitive ell C =
      ell^2*(8*(L^2+7*L+11)+27*(L^2/2+3*L+7/2)) := by
    dsimp [zeroWindowTailPrimitive,L,C]
    simp only [div_eq_mul_inv, one_mul, inv_inv, inv_pow]
    ring
  rw [hc] at htail
  have hw : 0 ≤ 8*(L^2+7*L+11)+27*(L^2/2+3*L+7/2) := by positivity
  have hδ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hle 2) hw
  have hs := intervalIntegral.integral_add_adjacent_intervals
    ((zeroWindowError_cont (ell:=ell) (b:=b) hA hC).intervalIntegrable (μ:=MeasureTheory.volume))
    ((zeroWindowError_cont (ell:=ell) (b:=b) hC0 hB).intervalIntegrable (μ:=MeasureTheory.volume))
  change (∫ t in A..B, zeroWindowError ell b t) ≤ δ^2 * zeroWindowErrorPoly L
  rw [← hs]
  dsimp [zeroWindowErrorPoly]
  change (∫ t in A..C, zeroWindowError ell b t) ≤ 10*δ^2*(L+4)*(L+1)*L at hpre
  linarith only [hpre, htail, hδ]


private theorem integrableOn_Ioi_of_nonnegative_bounds {g : ℝ → ℝ} {A K : ℝ}
    (hc : ContinuousOn g (Set.Ici A)) (hn : ∀ t, A ≤ t → 0 ≤ g t)
    (hb : ∀ᶠ B in Filter.atTop, (∫ t in A..B, g t) ≤ K) :
    MeasureTheory.IntegrableOn g (Set.Ioi A) ∧ (∫ t in Set.Ioi A, g t) ≤ K := by
  have hloc (B : ℝ) : MeasureTheory.IntegrableOn g (Set.Ioc A B) := by
    exact ((hc.mono (Set.Icc_subset_Ici_self : Set.Icc A B ⊆ Set.Ici A)).integrableOn_compact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hfi : MeasureTheory.IntegrableOn g (Set.Ioi A) := by
    apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded K A hloc Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop A, hb] with B hB h
    have he : (∫ t in A..B, ‖g t‖) = ∫ t in A..B, g t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hB] at ht
      exact Real.norm_of_nonneg (hn t ht.1)
    exact he.trans_le h
  exact ⟨hfi, le_of_tendsto (MeasureTheory.intervalIntegral_tendsto_integral_Ioi A hfi Filter.tendsto_id) hb⟩

theorem zeroWindowError_integrable_bound {ell b δ : ℝ} (hl : 0 < ell) (hle : ell ≤ δ)
    (hb : 1 ≤ b) (hb2 : b ≤ 2) (hbδ : b-1 ≤ δ) (hC : 2*Real.pi ≤ 1/ell) :
    MeasureTheory.IntegrableOn (zeroWindowError ell b) (Set.Ioi (2*Real.pi)) ∧
      (∫ t in Set.Ioi (2*Real.pi), zeroWindowError ell b t) ≤ δ^2 * zeroWindowErrorPoly (Real.log (1/ell)) := by
  have hA : 0 < 2*Real.pi := by positivity
  have hA1 : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  apply integrableOn_Ioi_of_nonnegative_bounds
  · have hc := zeroWindowLogWeightD_continuousOn (S := Set.Ici (2*Real.pi)) (fun t ht => hA.trans_le ht) ell b
    have hlog : ContinuousOn Real.log (Set.Ici (2*Real.pi)) := continuousOn_id.log (fun t ht => (hA.trans_le ht).ne')
    exact (hlog.add continuousOn_const).mul hc.abs
  · intro t ht
    have hL := Real.log_nonneg (hA1.trans ht)
    dsimp [zeroWindowError]
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (1/ell)] with B hB
    exact zeroWindowError_integral_bound hl hle hb hb2 hbδ hC hB

theorem zeroWindowLogWeight_boundary {ell b δ : ℝ} (hl : 0 ≤ ell) (hle : ell ≤ δ)
    (hb : 1 ≤ b) (hb2 : b ≤ 2) (hbδ : b-1 ≤ δ) :
    Filter.Tendsto (fun B => (Real.log B+4)*|zeroWindowLogWeight ell b B|) Filter.atTop (nhds 0) := by
  have hL : Filter.Tendsto (fun B : ℝ => Real.log B / B) Filter.atTop (nhds 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop (r:=1) zero_lt_one).tendsto_div_nhds_zero
  have h4 : Filter.Tendsto (fun B : ℝ => (4:ℝ)/B) Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := (4:ℝ))).mul tendsto_inv_atTop_zero
  have hmajor := ((hL.add h4).mul hL).const_mul (9:ℝ)
  simp only [zero_add, mul_zero] at hmajor
  apply squeeze_zero' _ _ hmajor
  · filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with B hB
    have hlog := Real.log_nonneg hB
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (2*Real.pi)] with B hB
    have h1 : 1 ≤ B := by linarith [Real.pi_gt_three]
    have h0 : 0 < B := by linarith
    have hA : 0 < 2*Real.pi := by positivity
    have hL0 := Real.log_nonneg h1
    have hm0 := Real.log_nonneg ((one_le_div hA).mpr hB)
    have hm : Real.log (B/(2*Real.pi)) ≤ Real.log B := by
      rw [Real.log_div h0.ne' hA.ne']
      linarith [Real.log_nonneg (show 1 ≤ 2*Real.pi by linarith [Real.pi_gt_three])]
    obtain ⟨hE,_,hEhi⟩ := zeroWindowEnergy_end_bounds hl hle hb hb2 hbδ h1
    rw [abs_of_nonneg (zeroWindowLogWeight_nonneg (by linarith) hB)]
    calc
      _ ≤ (Real.log B+4)*((9/B^2)*Real.log B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hEhi hm hm0 (by positivity)) (by positivity)
      _ = _ := by ring

private theorem logRatio_sq_tail {A : ℝ} (hA : 0 < A) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.log (t/A)^2/t^2) (Set.Ioi A) ∧
      (∫ t in Set.Ioi A, Real.log (t/A)^2/t^2) ≤ 2/A := by
  let F (t : ℝ) := -(Real.log (t/A)^2+2*Real.log (t/A)+2)/t
  have hc : ContinuousOn (fun t : ℝ => Real.log (t/A)^2/t^2) (Set.Ici A) := by
    intro t ht
    have ht0 := hA.trans_le ht
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt F (Real.log (t/A)^2/t^2) t := by
    have hid := hasDerivAt_id' t
    have hlog := (hid.div_const A).log (div_pos ht hA).ne'
    have hd := ((((hlog.pow 2).add (hlog.const_mul 2)).add_const (2:ℝ)).neg).div hid ht.ne'
    apply hd.congr_deriv
    simp only [Pi.add_apply, Pi.pow_apply, Pi.neg_apply]
    field_simp [ht.ne',hA.ne']
    ring
  apply integrableOn_Ioi_of_nonnegative_bounds hc (fun _ _ => by positivity)
  filter_upwards [Filter.eventually_ge_atTop A] with B hB
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hA.trans_le (((Set.uIcc_of_le hB) ▸ ht).1)))
    ((hc.mono (by rw [Set.uIcc_of_le hB]; exact Set.Icc_subset_Ici_self)).intervalIntegrable)]
  have hL := Real.log_nonneg ((one_le_div hA).mpr hB)
  have hB0 := hA.trans_le hB
  have hF : F B ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (Real.log (B/A))]) hB0.le
  have hFA : F A = -2/A := by simp [F,hA.ne']
  rw [hFA, neg_div, sub_neg_eq_add]
  exact add_le_of_nonpos_left hF

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths
open MeasureTheory Set

private theorem sinc_shifted_log_integrable (c : ℝ) :
    IntegrableOn (fun t : ℝ => (Real.sin t/t)^2 * (c+Real.log t)^2) (Ioi 0) := by
  let F (t : ℝ) := (Real.sin t/t)^2
  let μ := volume.restrict (Ioi (0:ℝ))
  have h0 : Integrable F μ := sinc_sq_half_line.1
  have h1 : Integrable (fun t => F t*Real.log t) μ := sinc_log_first_upper.1
  have h2 : Integrable (fun t => F t*(Real.log t)^2) μ := sinc_log_second_upper.1
  apply (((h0.const_mul (c^2)).add (h1.const_mul (2*c))).add h2).congr
  exact Filter.Eventually.of_forall fun t => by
    simp only [Pi.add_apply]
    dsimp [F]
    ring

theorem zeroWindow_main_integral_bound {ell b δ : ℝ} (hl : 0 < ell) (hle : ell ≤ δ)
    (hb : 1 ≤ b) (hb2 : b ≤ 2) (hbδ : b-1 ≤ δ) (hC : 2*Real.pi ≤ 1/ell) :
    let A := 2*Real.pi
    let c := Real.log (1/(Real.pi*ell))
    let m (t : ℝ) := Real.log (t/A) / A * zeroWindowLogWeight ell b t
    IntegrableOn m (Ioi A) ∧ 2 * (∫ t in Ioi A, m t) ≤
      b*ell*(c^2 - 2*(23/100)*c + 26/10) + (b-1)^2/Real.pi^2 := by
  let A := 2*Real.pi
  let c := Real.log (1/(Real.pi*ell))
  let k := ell/2
  let m (t : ℝ) := Real.log (t/A)/A * zeroWindowLogWeight ell b t
  let p (t : ℝ) := Real.log (t/A)^2/t^2
  let F (t : ℝ) := (Real.sin t/t)^2*(c+Real.log t)^2
  let u := (b-1)^2/A
  let v := b*ell^2/A
  have ha : 0 < A := by dsimp [A]; positivity
  have hb0 : 0 ≤ b := by linarith
  have hA1 : 1 ≤ A := by dsimp [A]; linarith [Real.pi_gt_three]
  have hk : 0 < k := by dsimp [k]; positivity
  have hπl : 0 < Real.pi*ell := mul_pos Real.pi_pos hl
  have hc : 0 ≤ c := by
    apply Real.log_nonneg
    apply (one_le_div hπl).mpr
    have := (le_div_iff₀ hl).mp hC
    linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hF : IntegrableOn F (Ioi 0) := sinc_shifted_log_integrable c
  have hFfull : IntegrableOn (fun t : ℝ => F (k*t)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff F 0 hk).mpr (by simpa using hF)
  have hFshort := hFfull.mono_set (Ioi_subset_Ioi ha.le)
  have hP : IntegrableOn p (Ioi A) := (logRatio_sq_tail ha).1
  have hmajor : IntegrableOn (fun t => u*p t + v*F (k*t)) (Ioi A) :=
    (hP.const_mul u).add (hFshort.const_mul v)
  have hM0 (t : ℝ) (ht : A ≤ t) : 0 ≤ m t := mul_nonneg
    (div_nonneg (Real.log_nonneg ((one_le_div ha).mpr ht)) ha.le)
    (zeroWindowLogWeight_nonneg hb0 ht)
  have hbound (t : ℝ) (ht : A ≤ t) : m t ≤ u*p t + v*F (k*t) := by
    have ht0 := ha.trans_le ht
    have hML : Real.log (t/A) = c+Real.log (k*t) := by
      rw [← Real.log_mul (one_div_pos.mpr hπl).ne' (mul_pos hk ht0).ne']
      congr 1
      dsimp [k,A]
      field_simp [hl.ne',Real.pi_ne_zero]
    have hE : zeroWindowEnergy ell b t ≤ zeroWindowNumerator ell b t / t^2 := by
      apply div_le_div_of_nonneg_left (by dsimp [zeroWindowNumerator]; positivity) (sq_pos_of_pos ht0)
      linarith
    have hmult := mul_le_mul_of_nonneg_right hE (show 0 ≤ Real.log (t/A)^2/A by positivity)
    change Real.log (t/A)/A * (zeroWindowEnergy ell b t * Real.log (t/A)) ≤ _
    calc
      _ = zeroWindowEnergy ell b t * (Real.log (t/A)^2/A) := by ring
      _ ≤ _ := hmult
      _ = _ := by
        dsimp only [u,v,p,F,zeroWindowNumerator]
        rw [← hML]
        dsimp [k]
        rw [show (ell/2)*t = t*ell/2 by ring]
        field_simp [ht0.ne',hl.ne',ha.ne']
        ring
  have hmeas : Measurable m := by
    dsimp [m,zeroWindowLogWeight,zeroWindowEnergy,zeroWindowNumerator]
    fun_prop
  have hmi : IntegrableOn m (Ioi A) := by
    apply hmajor.mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=A))] with t ht
    rw [Real.norm_of_nonneg (hM0 t ht.le)]
    exact hbound t ht.le
  refine ⟨hmi, ?_⟩
  have hint : (∫ t in Ioi A, m t) ≤ u*(2/A) + v*((k⁻¹)* (Real.pi/2*(c^2-2*(23/100)*c+26/10))) := by
    calc
      _ ≤ ∫ t in Ioi A, u*p t + v*F (k*t) :=
        setIntegral_mono_on hmi hmajor measurableSet_Ioi (fun t ht => hbound t ht.le)
      _ = u*(∫ t in Ioi A, p t) + v*(∫ t in Ioi A, F (k*t)) := by
        rw [integral_add (hP.const_mul u) (hFshort.const_mul v),integral_const_mul,integral_const_mul]
      _ ≤ u*(2/A) + v*(∫ t in Ioi 0, F (k*t)) := by
        apply add_le_add (mul_le_mul_of_nonneg_left (logRatio_sq_tail ha).2 hu)
        apply mul_le_mul_of_nonneg_left _ hv
        exact setIntegral_mono_set hFfull (Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
          (Filter.Eventually.of_forall (fun t ht => ha.trans ht))
      _ ≤ _ := by
        rw [integral_comp_mul_left_Ioi F 0 hk, mul_zero, smul_eq_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sinc_shifted_log_upper hc) (inv_nonneg.mpr hk.le)) hv)
  calc
    _ ≤ 2*(u*(2/A) + v*(k⁻¹*(Real.pi/2*(c^2-2*(23/100)*c+26/10)))) :=
      mul_le_mul_of_nonneg_left hint (by norm_num)
    _ = _ := by dsimp [A,v,u,k]; field_simp [hl.ne', Real.pi_ne_zero]; ring

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths
open MeasureTheory Set

theorem xiComplex_log_energy_bound (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ : 0 < δ) (hsmall : δ ≤ 1/100) :
    let ell := Real.log (1+δ)
    let b := Real.sqrt (1+δ)
    let c := Real.log (1/(Real.pi*ell))
    let w (z : {ρ : ℂ // Complex.riemannXi ρ = 0}) :=
      (analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) *
      Complex.normSq (((((1+δ : ℝ) : ℂ) ^ (z : ℂ)) - 1) / (z : ℂ)) *
      Real.log (|(z : ℂ).im|/(2*Real.pi))
    Summable w ∧ ∑' z, w z ≤ b*ell*(c^2 - 2*(23/100)*c + 26/10) +
        (b-1)^2/Real.pi^2 + 2*δ^2*zeroWindowErrorPoly (Real.log (1/ell)) := by
  classical
  let ell := Real.log (1+δ)
  let b := Real.sqrt (1+δ)
  let c := Real.log (1/(Real.pi*ell))
  let f := zeroWindowLogWeight ell b
  let df := zeroWindowLogWeightD ell b
  let A := 2*Real.pi
  let P := {z : ℂ // Complex.riemannXi z = 0 ∧ 0 < z.im}
  let Z := {z : ℂ // Complex.riemannXi z = 0}
  let w (z : Z) := (analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) *
    Complex.normSq (((((1+δ : ℝ) : ℂ) ^ (z : ℂ)) - 1) / (z : ℂ)) *
    Real.log (|(z : ℂ).im|/A)
  change Summable w ∧ _ ≤ _
  have hA : 0 < A := by dsimp [A]; positivity
  have hcpos : 0 < 1+δ := by linarith
  have hl : 0 < ell := Real.log_pos (by linarith)
  have hle : ell ≤ δ := by simpa [ell] using Real.log_le_sub_one_of_pos hcpos
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hbsq : b^2 = 1+δ := Real.sq_sqrt hcpos.le
  have hb : 1 ≤ b := by nlinarith
  have hb2 : b ≤ 2 := by nlinarith
  have hbδ : b-1 ≤ δ := by nlinarith [sq_nonneg (b-1)]
  have hcut : A ≤ 1/ell := by
    apply (le_div_iff₀ hl).mpr
    dsimp [A]
    nlinarith only [mul_le_mul Real.pi_lt_d2.le (hle.trans hsmall) hl.le (by norm_num : 0 ≤ (3.15:ℝ))]
  have hm := zeroWindow_main_integral_bound hl hle hb hb2 hbδ hcut
  have herr := zeroWindowError_integrable_bound hl hle hb hb2 hbδ hcut
  have hbnd := zeroWindowLogWeight_boundary hl.le hle hb hb2 hbδ
  have hdf := zeroWindowLogWeightD_continuousOn (S := Ici A) (fun t ht => hA.trans_le ht) ell b
  have hpos := xiPositiveCount_rvm_tsum_upper (f := f) (df := df) hRH
    (zeroWindowLogWeight_cutoff ell b) (fun t ht => zeroWindowLogWeight_nonneg hb0 ht)
    (fun t ht => zeroWindowLogWeight_hasDerivAt ell b (hA.trans_le ht)) hdf hbnd hm.1 herr.1
  let M := ∑' z : P, (analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) * f (z : ℂ).im
  have hpair := xiZero_reflect_hasSum (f := f) (M := M) hRH hpos.1.hasSum
  have he : w = (fun z : Z => (analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) * f |(z : ℂ).im|) := by
    funext z
    dsimp only [w,f,zeroWindowLogWeight,A,b,ell]
    rw [complex_coefficient_normSq hcpos (SchoenfeldRH.riemannXi_zero_re_of_RH hRH z.2), zeroWindowEnergy_abs]
    ring
  have hall : HasSum w (2*M) := he.symm ▸ hpair
  refine ⟨hall.summable, hall.tsum_eq.trans_le ?_⟩
  let mass := ∫ t in Ioi A, Real.log (t/A) / A * f t
  let err := ∫ t in Ioi A, zeroWindowError ell b t
  have hm' : 2*mass ≤ b*ell*(c^2 - 2*(23/100)*c + 26/10)+(b-1)^2/Real.pi^2 := hm.2
  have he' : err ≤ δ^2*zeroWindowErrorPoly (Real.log (1/ell)) := herr.2
  have hM : M ≤ mass+err := hpos.2
  change 2*M ≤ b*ell*(c^2 - 2*(23/100)*c + 26/10)+(b-1)^2/Real.pi^2+2*δ^2*zeroWindowErrorPoly (Real.log (1/ell))
  linarith only [hM,hm',he']

end Conjectures.Goldbach.FourFifths
end

section
namespace Conjectures.Goldbach.FourFifths

open Complex MeasureTheory Set SchoenfeldRH ArithmeticFunction GoldbachEnergy
open scoped FourierTransform ENNReal
private abbrev XiNode := {ρ : ℂ // riemannXi ρ = 0}
private noncomputable def nodeMass (δ : ℝ) (ρ : XiNode) : ℝ :=
  (analyticOrderNatAt riemannXi ρ : ℝ) * ‖intervalCoefficient δ ρ‖ ^ 2
private theorem nodeMass_nonneg (δ : ℝ) (ρ : XiNode) : 0 ≤ nodeMass δ ρ :=
  mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

private theorem windowRow_summable (hRH : RiemannHypothesis) {V : ℝ} (hV : 0 < V) (γ : ℝ) :
    Summable (fun ρ : XiNode => (analyticOrderNatAt riemannXi ρ : ℝ) *
      cosineWindowTransform V (γ - ρ.val.im)) := by
  obtain ⟨_,_,_,_,M,hM,hb⟩ := modulatedWindow_data (div_pos hV (by positivity : 0 < 2 * Real.pi)) 0 γ
  apply Summable.of_nonneg_of_le (fun ρ => mul_nonneg (Nat.cast_nonneg _) ((cosineWindowTransform_moments hV).1 _)) _ ((xiZero_inv_im_sq_summable_bound hRH).1.mul_left (2*Real.pi*M))
  intro ρ
  have h := (le_abs_self _).trans (hb ρ.val.im)
  rw [fourier_modulatedWindow] at h
  rw [←neg_sub ρ.val.im γ, cosineWindowTransform_neg hV, cosineWindowTransform]
  have hi := norm_sq_of_re_eq_half (riemannXi_zero_re_of_RH hRH ρ.2)
  have hi0 := xiZero_im_abs_gt_two_pi hRH ρ
  have him : ρ.val.im ≠ 0 := abs_pos.mp (by linarith only [hi0,Real.pi_pos])
  have hq : M / (1 + ρ.val.im ^ 2) ≤ M / ρ.val.im ^ 2 :=
    div_le_div_of_nonneg_left hM (sq_pos_of_ne_zero him) (by linarith)
  calc
    _ ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * (2 * Real.pi * (M / ρ.val.im ^ 2)) := by
      gcongr
      exact h.trans hq
    _ = _ := by ring

private theorem nodeMass_summable (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) (hcap : δ ≤ 1/100) :
    Summable (nodeMass δ) := by
  apply Summable.of_nonneg_of_le (nodeMass_nonneg δ) _ ((summable_zero_inv_norm_sq hRH).mul_left 9)
  intro ρ
  have hr := riemannXi_zero_re_of_RH hRH ρ.2
  have hb : 1 ≤ 1+δ := by linarith
  have hc : ‖(((1+δ : ℝ):ℂ)^ρ.val)‖ ≤ 1+δ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < 1+δ)]
    exact (Real.rpow_le_rpow_of_exponent_le hb (by rw [hr]; norm_num : ρ.val.re ≤ 1)).trans_eq (Real.rpow_one _)
  have hsub := norm_sub_le (((1+δ : ℝ):ℂ)^ρ.val) 1
  rw [norm_one] at hsub
  have h3 : ‖(((1+δ : ℝ):ℂ)^ρ.val)-1‖ ≤ 3 := by linarith
  have h3' := pow_le_pow_left₀ (norm_nonneg _) h3 2
  simp only [nodeMass, intervalCoefficient, norm_div, div_pow]
  calc
    _ ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * (3^2 / ‖ρ.val‖^2) := by gcongr
    _ = _ := by ring

private theorem nodeMass_inv_bound (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun ρ : XiNode => nodeMass δ ρ / ρ.val.im^2) ∧
      (∑' ρ : XiNode, nodeMass δ ρ / ρ.val.im^2) ≤ δ^2*(8/159) := by
  obtain ⟨hs,ht⟩ := xiZero_inv_im_sq_summable_bound hRH
  have hb (ρ : XiNode) : nodeMass δ ρ / ρ.val.im^2 ≤ δ^2 * ((analyticOrderNatAt riemannXi ρ : ℝ) / ρ.val.im^2) := by
    have h0 : ρ.val ≠ 0 := by
      intro hz
      have := riemannXi_zero_re_of_RH hRH ρ.2
      rw [hz] at this
      norm_num at this
    have h := incrementMultiplier_bound hδ.le (ρ := ρ.val) (by rw [riemannXi_zero_re_of_RH hRH ρ.2]; norm_num) h0
    change ‖intervalCoefficient δ ρ‖ ≤ δ at h
    dsimp only [nodeMass]
    rw [←mul_div_assoc, mul_comm (δ^2)]
    gcongr
  have ha := Summable.of_nonneg_of_le (fun ρ => div_nonneg (nodeMass_nonneg δ ρ) (sq_nonneg _)) hb (hs.mul_left _)
  refine ⟨ha,(ha.tsum_le_tsum hb (hs.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

private noncomputable def windowPrimeIndex (V : ℝ) := Finset.Icc 2 ⌊Real.exp V⌋₊
private noncomputable def windowPrimeCoef (V : ℝ) (n : ℕ) :=
  Λ n / Real.sqrt n * cosineWindow V (Real.log n)

private theorem windowPrime_cutoff (V γ : ℝ) :
    (∑' n : ℕ, windowPrimeCoef V n * Real.cos (γ*Real.log n)) =
      ∑ n ∈ windowPrimeIndex V, windowPrimeCoef V n * Real.cos (γ*Real.log n) := by
  apply tsum_eq_sum
  intro n hn
  by_cases h2 : 2 ≤ n
  · have hidx : ¬ n ≤ ⌊Real.exp V⌋₊ := fun h => hn (Finset.mem_Icc.mpr ⟨h2,h⟩)
    have hlog : V < Real.log n := (Real.lt_log_iff_exp_lt (by positivity : 0 < (n:ℝ))).mpr
      (lt_of_not_ge (fun h => hidx ((Nat.le_floor_iff (Real.exp_pos _).le).mpr h)))
    have habs : ¬ |Real.log n| ≤ V := not_le.mpr (hlog.trans_le (le_abs_self _))
    simp [windowPrimeCoef,cosineWindow_eq_vynohradov,Vynohradov.W,habs]
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl <;> simp [windowPrimeCoef]

private theorem spectralRow_prime_bound (hRH : RiemannHypothesis) {V δ M : ℝ}
    (hV : 0 < V) (hδ : 0 < δ) (hcap : δ ≤ 1/100) (hshort : δ * Real.exp V < 1)
    (hM : ∀ S : Finset XiNode, ∑ ρ ∈ S, nodeMass δ ρ * Real.log (|ρ.val.im|/(2*Real.pi)) ≤ M) :
    fullSpectralEnergy (cosineWindow V) δ ≤ ENNReal.ofReal
      (M + ((440 + (Real.pi/V)^2)/2 + 4*((Real.pi/V)^2+Real.pi/V+1/4)*Real.exp (V/2)) *
        (δ^2*(8/159)) + ∑ n ∈ windowPrimeIndex V,
        2 * windowPrimeCoef V n * (δ * Λ n / Real.sqrt n + δ^2 * (Real.sqrt n + 1 / Real.sqrt n))) := by
  classical
  let A := nodeMass δ
  let L (i : XiNode) := A i * Real.log (|i.val.im|/(2*Real.pi))
  let H (i : XiNode) := A i / i.val.im^2
  let K (i j : XiNode) := (analyticOrderNatAt riemannXi j : ℝ) * cosineWindowTransform V (i.val.im - j.val.im)
  let R (i : XiNode) := A i * ∑' j, K i j
  let C := (440 + (Real.pi/V)^2)/2 + 4*((Real.pi/V)^2+Real.pi/V+1/4)*Real.exp (V/2)
  let s := windowPrimeIndex V
  let P (n : ℕ) (i : XiNode) := A i * Real.cos (i.val.im * Real.log n)
  let Q (n : ℕ) (i : XiNode) := (2 * windowPrimeCoef V n) * P n i
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : ∀ i, 0 ≤ A i := nodeMass_nonneg δ
  have hAs : Summable A := nodeMass_summable hRH hδ hcap
  have hK : ∀ i j, 0 ≤ K i j := fun _ _ => mul_nonneg (Nat.cast_nonneg _) ((cosineWindowTransform_moments hV).1 _)
  have hKs (i) : Summable (K i) := windowRow_summable hRH hV _
  have hR (i) : 0 ≤ R i := mul_nonneg (hA i) (tsum_nonneg (hK i))
  have hP (n) : Summable (P n) := by
    apply Summable.of_norm_bounded hAs
    intro i
    simp only [P, norm_mul,Real.norm_eq_abs,abs_of_nonneg (hA i)]
    exact mul_le_of_le_one_right (hA i) (Real.abs_cos_le_one _)
  have hQ (n) : Summable (Q n) := (hP n).mul_left _
  have hL (i) : 0 ≤ L i := mul_nonneg (hA i) (Real.log_nonneg
    ((one_le_div (by positivity)).mpr (xiZero_im_abs_gt_two_pi hRH i).le))
  have hLs : Summable L := summable_of_sum_le hL hM
  have hLt : ∑' i, L i ≤ M := hLs.tsum_le_of_sum_le hM
  obtain ⟨hHs,hHt⟩ := nodeMass_inv_bound hRH hδ
  change Summable H at hHs
  change (∑' i, H i) ≤ δ^2*(8/159) at hHt
  have hQs : Summable (fun i => ∑ n ∈ s, Q n i) := summable_sum (fun n _ => hQ n)
  have hmaj := (hLs.add (hHs.mul_left C)).sub hQs
  have hrow (i : XiNode) : R i ≤ L i + C * H i - ∑ n ∈ s, Q n i := by
    have hi : i.val.im ≠ 0 := abs_pos.mp ((show 0 < 2*Real.pi by positivity).trans (xiZero_im_abs_gt_two_pi hRH i))
    have h := mul_le_mul_of_nonneg_left (weil_cosineWindow_row_upper hRH hV hi) (hA i)
    change R i ≤ _ at h
    refine h.trans_eq ?_
    simp only [L,H,Q,P,C]
    change _ = _ + _ - ∑ n ∈ s, 2 * windowPrimeCoef V n * (A i * Real.cos _)
    rw [show (∑' n : ℕ, Λ n / Real.sqrt n * cosineWindow V (Real.log n) * Real.cos (i.val.im * Real.log n)) =
      ∑ n ∈ s, windowPrimeCoef V n * Real.cos (i.val.im * Real.log n) from windowPrime_cutoff ..]
    rw [mul_sub, ←mul_assoc (A i) 2, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro n _
      ring
  have hRs := Summable.of_nonneg_of_le hR hrow hmaj
  have hsum := hRs.tsum_le_tsum hrow hmaj
  change (∑' i, R i) ≤ ∑' i, ((L i + C * H i) - ∑ n ∈ s, Q n i) at hsum
  rw [((hLs.add (hHs.mul_left C)).tsum_sub hQs),hLs.tsum_add (hHs.mul_left C),tsum_mul_left,
    Summable.tsum_finsetSum (fun n _ => hQ n)] at hsum
  have hcoef (n) : 0 ≤ windowPrimeCoef V n := by
    unfold windowPrimeCoef
    rw [cosineWindow_eq_vynohradov]
    exact mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)) (Vynohradov.W_nonneg hV _)
  have hprime (n) (hn : n ∈ s) : -(∑' i, Q n i) ≤
      2*windowPrimeCoef V n * (δ*Λ n / Real.sqrt n + δ^2*(Real.sqrt n + 1/Real.sqrt n)) := by
    obtain ⟨hn2,hnV⟩ := Finset.mem_Icc.mp hn
    have hn' := (Nat.le_floor_iff (Real.exp_pos V).le).mp hnV
    obtain ⟨E,hs,hE⟩ := prime_spectral_error hRH hn2 hδ hcap
      ((mul_le_mul_of_nonneg_left hn' hδ.le).trans_lt hshort)
    simp_rw [←Complex.sq_norm] at hs
    change (∑' i, P n i) = _ at hs
    simp only [Q,tsum_mul_left,←mul_neg]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (hcoef n))
    rw [hs]
    linarith only [(abs_le.mp hE).1]
  have hp := Finset.sum_le_sum hprime
  rw [Finset.sum_neg_distrib] at hp
  have hr : (∑' i, R i) ≤ _ := hsum.trans (sub_le_sub_right (add_le_add hLt (mul_le_mul_of_nonneg_left hHt hC)) _)
  rw [sub_eq_add_neg] at hr
  have hfinal := hr.trans (add_le_add_right hp (M + C * (δ^2 * (8/159))))
  have he (i : XiNode) : ENNReal.ofReal (A i) * (∑' j, ENNReal.ofReal (K i j)) = ENNReal.ofReal (R i) := by
    rw [←ENNReal.ofReal_tsum_of_nonneg (hK i) (hKs i),←ENNReal.ofReal_mul (hA i)]
  change (∑' i : XiNode, ENNReal.ofReal (A i) * ∑' j : XiNode,
    ENNReal.ofReal ((analyticOrderNatAt riemannXi j : ℝ) * cosineWeight (cosineWindow V) (i.val.im-j.val.im))) ≤ _
  have hk (t : ℝ) : cosineWeight (cosineWindow V) t = cosineWindowTransform V t := (cosineWindowTransform_integral hV t).symm
  simp only [hk]
  change (∑' i : XiNode, ENNReal.ofReal (A i) * ∑' j : XiNode, ENNReal.ofReal (K i j)) ≤ _
  simp only [he,←ENNReal.ofReal_tsum_of_nonneg hR hRs]
  exact ENNReal.ofReal_le_ofReal hfinal

private theorem window_weight_le_one {V : ℝ} (hV : 0 < V) (v : ℝ) : cosineWindow V v ≤ 1 := by
  rw [cosineWindow_eq_vynohradov]
  unfold Vynohradov.W
  split_ifs with h
  · have ht0 := div_nonneg (abs_nonneg v) hV.le
    have ht1 := (div_le_one hV).mpr h
    have ht := Vynohradov.kerProfile_antitoneOn (show (0 : ℝ) ∈ Icc 0 1 by simp) ⟨ht0,ht1⟩ ht0
    simpa [Vynohradov.kerProfile] using ht
  · norm_num

private theorem spectral_primes_reduce {V δ D : ℝ} (hV : 0 < V) (hδ : 0 < δ)
    (hD : ∑ n ∈ windowPrimeIndex V, (Λ n)^2 / n * cosineWindow V (Real.log n) ≤ D) :
    (∑ n ∈ windowPrimeIndex V, 2 * windowPrimeCoef V n *
      (δ * Λ n / Real.sqrt n + δ^2 * (Real.sqrt n + 1 / Real.sqrt n))) ≤
      2*δ*D + 2*δ^2 * (Chebyshev.psi (Real.exp V) + D / Real.log 2) := by
  classical
  let s := windowPrimeIndex V
  let W (n : ℕ) := cosineWindow V (Real.log n)
  let d (n : ℕ) := (Λ n)^2 / n * W n
  let u (n : ℕ) := Λ n * W n
  let v (n : ℕ) := u n / n
  have hW (n : ℕ) : 0 ≤ W n := by
    dsimp [W]
    rw [cosineWindow_eq_vynohradov]
    exact Vynohradov.W_nonneg hV _
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he (n : ℕ) (hn : n ∈ s) :
      2 * windowPrimeCoef V n * (δ * Λ n / Real.sqrt n + δ^2 * (Real.sqrt n + 1 / Real.sqrt n)) =
      2*δ*d n + 2*δ^2*(u n + v n) := by
    have hn2 := (Finset.mem_Icc.mp hn).1
    have hn0 : 0 < (n : ℝ) := by positivity
    have hroot := Real.sqrt_pos.mpr hn0
    have hsq := Real.sq_sqrt hn0.le
    dsimp [d,v,u,W,windowPrimeCoef]
    field_simp
    ring_nf
    rw [hsq]
    ring
  have hu : (∑ n ∈ s, u n) ≤ Chebyshev.psi (Real.exp V) := by
    rw [Chebyshev.psi_eq_sum_Icc]
    calc
      _ ≤ ∑ n ∈ s, Λ n := Finset.sum_le_sum (fun n _ => mul_le_of_le_one_right vonMangoldt_nonneg (window_weight_le_one hV _))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn => Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_Icc.mp hn).2⟩)
        (fun _ _ _ => vonMangoldt_nonneg)
  have hv (n : ℕ) (hn : n ∈ s) : v n ≤ d n / Real.log 2 := by
    rw [le_div_iff₀ hl]
    have hn2 := (Finset.mem_Icc.mp hn).1
    have h₁ : Λ n * Real.log 2 ≤ (Λ n)^2 := by
      by_cases hp : IsPrimePow n
      · have hn1 : n ≠ 1 := by omega
        have hfac := (Nat.minFac_prime hn1).two_le
        have hmin := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) (show (2:ℝ) ≤ n.minFac by exact_mod_cast hfac)
        have he : Λ n = Real.log n.minFac := by simp [vonMangoldt_apply,hp]
        rw [←he] at hmin
        exact (mul_le_mul_of_nonneg_left hmin vonMangoldt_nonneg).trans_eq (sq _).symm
      · simp [vonMangoldt_apply,hp]
    calc
      _ = (Λ n * Real.log 2) / n * W n := by dsimp [u,v]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg _)) (hW n)
  have hv' := Finset.sum_le_sum hv
  rw [←Finset.sum_div] at hv'
  have hv'' := hv'.trans (div_le_div_of_nonneg_right hD hl.le)
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ←Finset.mul_sum, ←Finset.mul_sum,Finset.sum_add_distrib]
  exact add_le_add (mul_le_mul_of_nonneg_left hD (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add hu hv'') (by positivity))

theorem cosineWindow_full_spectral_upper (hRH : RiemannHypothesis) {V δ M D : ℝ}
    (hV : 0 < V) (hδ : 0 < δ) (hcap : δ ≤ 1/100) (hshort : δ * Real.exp V < 1)
    (hM : ∀ S : Finset {ρ : ℂ // riemannXi ρ = 0}, ∑ ρ ∈ S,
      (analyticOrderNatAt riemannXi ρ : ℝ) * ‖intervalCoefficient δ ρ‖^2 *
        Real.log (|ρ.val.im|/(2*Real.pi)) ≤ M)
    (hD : ∑ n ∈ Finset.Icc 2 ⌊Real.exp V⌋₊, (Λ n)^2 / n * cosineWindow V (Real.log n) ≤ D) :
    fullSpectralEnergy (cosineWindow V) δ ≤ ENNReal.ofReal
      (M + ((440 + (Real.pi/V)^2)/2 + 4*((Real.pi/V)^2+Real.pi/V+1/4)*Real.exp (V/2)) *
        (δ^2*(8/159)) + (2*δ*D + 2*δ^2*(Chebyshev.psi (Real.exp V) + D / Real.log 2))) := by
  exact (spectralRow_prime_bound hRH hV hδ hcap hshort hM).trans
    (ENNReal.ofReal_le_ofReal (add_le_add_right (spectral_primes_reduce hV hδ hD) _))

end Conjectures.Goldbach.FourFifths
end

section
namespace Conjectures.Goldbach.FourFifths

open Complex SchoenfeldRH ArithmeticFunction GoldbachEnergy
open scoped ENNReal

theorem spectralLogMoment_summable (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) (hcap : δ ≤ 1/100) :
    Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi ρ : ℝ) * ‖intervalCoefficient δ ρ‖^2 * Real.log (|ρ.val.im|/(2*Real.pi))) := by
  have hs := summable_riemannXi_zeros_rpow (τ := 1+1/2) (by norm_num)
  have hlog (ρ : {ρ : ℂ // riemannXi ρ = 0}) : 0 ≤ Real.log (|ρ.val.im|/(2*Real.pi)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (xiZero_im_abs_gt_two_pi hRH ρ).le)
  apply Summable.of_nonneg_of_le (fun ρ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (hlog ρ)) _ (hs.mul_left 18)
  intro ρ
  let r := ‖ρ.val‖
  have hi := xiZero_im_abs_gt_two_pi hRH ρ
  have ha : 0 < |ρ.val.im| := (show 0 < 2*Real.pi by positivity).trans hi
  have hr : 0 < r := ha.trans_le (Complex.abs_im_le_norm _)
  have hc : ‖(((1+δ : ℝ):ℂ)^ρ.val)‖ ≤ 1+δ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < 1+δ)]
    apply (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+δ) _).trans_eq (Real.rpow_one _)
    rw [riemannXi_zero_re_of_RH hRH ρ.2]
    norm_num
  have hsub := norm_sub_le (((1+δ : ℝ):ℂ)^ρ.val) 1
  rw [norm_one] at hsub
  have h3 : ‖(((1+δ : ℝ):ℂ)^ρ.val)-1‖ ≤ 3 := by linarith
  have hc2 : ‖intervalCoefficient δ ρ‖^2 ≤ 9/r^2 := by
    simp only [intervalCoefficient,norm_div,div_pow,r]
    exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq (by norm_num)) (sq_nonneg _)
  have hl : Real.log (|ρ.val.im|/(2*Real.pi)) ≤ 2*Real.sqrt r := by
    have hu : |ρ.val.im|/(2*Real.pi) ≤ r :=
      (div_le_self ha.le (by linarith [Real.pi_gt_three])).trans (Complex.abs_im_le_norm _)
    have h1 := Real.log_le_log (div_pos ha (by positivity)) hu
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr)
    rw [Real.log_sqrt hr.le] at h2
    linarith
  have hpow : r^(1+1/2 : ℝ) = r*Real.sqrt r := by
    rw [Real.rpow_add hr,Real.rpow_one,Real.sqrt_eq_rpow]
  calc
    _ ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * (9/r^2) * (2*Real.sqrt r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc2 (Nat.cast_nonneg _)) hl (hlog _) (by positivity)
    _ = 18 * ((analyticOrderNatAt riemannXi ρ : ℝ) / r^(1+1/2 : ℝ)) := by
      rw [hpow]
      have hroot := Real.sqrt_pos.mpr hr
      have hsq := Real.sq_sqrt hr.le
      field_simp
      ring_nf
      rw [hsq]

theorem cosineWindow_spectral_upper_of_tsum (hRH : RiemannHypothesis) {V δ M D : ℝ}
    (hV : 0 < V) (hδ : 0 < δ) (hcap : δ ≤ 1/100) (hshort : δ * Real.exp V < 1)
    (hM : (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℝ) *
      ‖intervalCoefficient δ ρ‖^2 * Real.log (|ρ.val.im|/(2*Real.pi))) ≤ M)
    (hD : ∑ n ∈ Finset.Icc 2 ⌊Real.exp V⌋₊, (Λ n)^2 / n * cosineWindow V (Real.log n) ≤ D) :
    fullSpectralEnergy (cosineWindow V) δ ≤ ENNReal.ofReal
      (M + ((440 + (Real.pi/V)^2)/2 + 4*((Real.pi/V)^2+Real.pi/V+1/4)*Real.exp (V/2)) *
        (δ^2*(8/159)) + (2*δ*D + 2*δ^2*(Chebyshev.psi (Real.exp V) + D / Real.log 2))) := by
  apply cosineWindow_full_spectral_upper hRH hV hδ hcap hshort _ hD
  intro S
  refine ((spectralLogMoment_summable hRH hδ hcap).sum_le_tsum S (fun ρ _ => ?_)).trans hM
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Real.log_nonneg
    ((one_le_div (by positivity)).mpr (xiZero_im_abs_gt_two_pi hRH ρ).le))

end Conjectures.Goldbach.FourFifths
end

section
open MeasureTheory Set Real
open GoldbachEnergy GoldbachEnergy.PowerError
namespace Conjectures.Goldbach.FourFifths

private theorem log_window_domain {X V y : ℝ} (hX : 0 < X)
    (hy : X*exp (-V) ≤ y) (hyX : y ≤ X) :
    0 ≤ log (X/y) ∧ log (X/y) ≤ V := by
  have hy0 := (mul_pos hX (exp_pos (-V))).trans_le hy
  refine ⟨log_nonneg ((one_le_div hy0).mpr hyX), ?_⟩
  apply (log_le_iff_le_exp (div_pos hX hy0)).mpr
  apply (div_le_iff₀ hy0).mpr
  have hh := mul_le_mul_of_nonneg_left hy (exp_pos V).le
  rw [exp_neg] at hh
  convert hh using 1; field_simp

private theorem mirror_le_window {X V y : ℝ} (hX : 0 < X) (hV : 0 < V)
    (hy : y ∈ Icc (X*exp (-V)) (X-X*exp (-V))) :
    0 ≤ mirrorWeight X (windowProfile X V) y ∧
      mirrorWeight X (windowProfile X V) y ≤ Vynohradov.W V (log (X/y)) := by
  let z := min y (X-y)
  have ha := mul_pos hX (exp_pos (-V))
  have hz : X*exp (-V) ≤ z := le_min hy.1 (by linarith [hy.2])
  have hzy : z ≤ y := min_le_left _ _
  have hyX : y ≤ X := by linarith [hy.2]
  have hd := log_window_domain hX hy.1 hyX
  have hzD := log_window_domain hX hz (hzy.trans hyX)
  have hz0 := ha.trans_le hz
  have hy0 := ha.trans_le hy.1
  have hcmp := log_le_log (div_pos hX hy0) (div_le_div_of_nonneg_left hX.le hz0 hzy)
  change 0 ≤ cosineWindowWeight (log (X/z)/V) ∧ _ ≤ _
  rw [Vynohradov.W_of_mem hV hd.1 hd.2]
  constructor
  · exact cosineWindowWeight_nonneg (div_nonneg hzD.1 hV.le) ((div_le_one hV).mpr hzD.2)
  · exact cosineWindowWeight_antitoneOn
      ⟨div_nonneg hd.1 hV.le, (div_le_one hV).mpr hd.2⟩
      ⟨div_nonneg hzD.1 hV.le, (div_le_one hV).mpr hzD.2⟩ (div_le_div_of_nonneg_right hcmp hV.le)

noncomputable def centeredTheta (δ y : ℝ) :=
  Chebyshev.theta ((1+δ)*y) - Chebyshev.theta y - δ*y

theorem reflected_energy_le_theta {X V δ : ℝ} (hX : 0 < X) (hV : 0 < V) (hδ : 0 < δ)
    (hmid : X*exp (-V) ≤ X/2) :
    ENNReal.ofReal ((δ*X)^2 * reflectedWindowEnergy X V δ) ≤
      ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (centeredTheta δ y^2 * mellinWeight X (Vynohradov.W V) y) := by
  let L := X*exp (-V)
  let f := fun y => (δ*X)^2 * (mirrorWeight X (windowProfile X V) y * (primeDensity δ y - 1)^2)
  have hL : 0 < L := mul_pos hX (exp_pos (-V))
  have hdom : L ≤ X-L := by dsimp [L]; linarith
  have hscale : (δ*X)^2 * reflectedWindowEnergy X V δ = ∫ y in Ioc L (X-L), f y := by
    unfold reflectedWindowEnergy
    rw [intervalIntegral.integral_of_le hdom, ← integral_const_mul]
  rw [hscale]
  by_cases hi : IntegrableOn f (Ioc L (X-L))
  · have hf0 : 0 ≤ᵐ[volume.restrict (Ioc L (X-L))] f := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
      have hn := (mirror_le_window hX hV (Ioc_subset_Icc_self hy)).1
      exact mul_nonneg (sq_nonneg _) (mul_nonneg hn (sq_nonneg _))
    rw [ofReal_integral_eq_lintegral_ofReal hi hf0]
    calc
      _ ≤ ∫⁻ y in Ioc L (X-L), ENNReal.ofReal (centeredTheta δ y^2 * mellinWeight X (Vynohradov.W V) y) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
        apply ENNReal.ofReal_le_ofReal
        have hy0 := hL.trans hy.1
        have hw := (mirror_le_window hX hV (Ioc_subset_Icc_self hy)).2
        have he : f y = centeredTheta δ y^2 * ((X/y)^2 * mirrorWeight X (windowProfile X V) y) := by
          dsimp [f, centeredTheta, primeDensity]; field_simp [hδ.ne', hy0.ne']
        rw [he]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) (sq_nonneg _)
      _ ≤ _ := lintegral_mono_set (fun y h => hL.trans h.1)
  · rw [integral_undef hi]; simp

private theorem three_squares {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (u v w : ℝ) : (u+v-w)^2 ≤ (a+b+c)*(u^2/a+v^2/b+w^2/c) := by
  have hid : (a*b*c)*((a+b+c)*(u^2/a+v^2/b+w^2/c)-(u+v-w)^2) =
      c*(b*u-a*v)^2 + b*(c*u+a*w)^2 + a*(c*v+b*w)^2 := by
    field_simp; ring
  have hh : 0 ≤ (a*b*c)*((a+b+c)*(u^2/a+v^2/b+w^2/c)-(u+v-w)^2) := by
    rw [hid]; positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity))

private theorem center_eq (δ y : ℝ) :
    centeredTheta δ y = centeredPsi δ y + Bfun δ y - Pfun δ y := by
  dsimp [centeredTheta, centeredPsi, Bfun, Pfun]; rw [mul_pow]; ring


private theorem three_moments {μ : Measure ℝ} {f g h w : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (hw : Measurable w)
    (hw0 : ∀ y, 0 ≤ w y) {X a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hfA : (∫⁻ y, ENNReal.ofReal (f y^2*w y) ∂μ) ≤ ENNReal.ofReal (X^2*a^2))
    (hgB : (∫⁻ y, ENNReal.ofReal (g y^2*w y) ∂μ) ≤ ENNReal.ofReal (X^2*b^2))
    (hhC : (∫⁻ y, ENNReal.ofReal (h y^2*w y) ∂μ) ≤ ENNReal.ofReal (X^2*c^2)) :
    (∫⁻ y, ENNReal.ofReal ((f y+g y-h y)^2*w y) ∂μ) ≤ ENNReal.ofReal (X^2*(a+b+c)^2) := by
  let k (x : ℝ) := ENNReal.ofReal ((a+b+c)/x)
  let F (s : ℝ → ℝ) (y : ℝ) := ENNReal.ofReal (s y^2*w y)
  have hFm (s : ℝ → ℝ) (hs : Measurable s) : Measurable (F s) := by dsimp [F]; fun_prop
  have hAdd (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      k a * ENNReal.ofReal x + k b * ENNReal.ofReal y + k c * ENNReal.ofReal z =
      ENNReal.ofReal ((a+b+c)/a*x+(a+b+c)/b*y+(a+b+c)/c*z) := by
    dsimp [k]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  calc
    _ ≤ ∫⁻ y, k a*F f y + k b*F g y + k c*F h y ∂μ := by
      apply lintegral_mono; intro y
      dsimp only [F]
      rw [hAdd (f y^2*w y) (g y^2*w y) (h y^2*w y) (mul_nonneg (sq_nonneg _) (hw0 _))
        (mul_nonneg (sq_nonneg _) (hw0 _)) (mul_nonneg (sq_nonneg _) (hw0 _))]
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_right (three_squares ha hb hc (f y) (g y) (h y)) (hw0 y)
      convert h using 1; ring
    _ = k a*(∫⁻ y, F f y ∂μ) + k b*(∫⁻ y, F g y ∂μ) + k c*(∫⁻ y, F h y ∂μ) := by
      have hm : Measurable (fun y => k a * F f y + k b * F g y) := (measurable_const.mul (hFm f hf)).add (measurable_const.mul (hFm g hg))
      rw [lintegral_add_left hm, lintegral_add_left (show Measurable (fun y => k a * F f y) from measurable_const.mul (hFm f hf)), lintegral_const_mul _ (hFm f hf),
        lintegral_const_mul _ (hFm g hg), lintegral_const_mul _ (hFm h hh)]
    _ ≤ k a*ENNReal.ofReal (X^2*a^2)+k b*ENNReal.ofReal (X^2*b^2)+k c*ENNReal.ofReal (X^2*c^2) := by
      exact add_le_add (add_le_add (mul_le_mul_right hfA _) (mul_le_mul_right hgB _)) (mul_le_mul_right hhC _)
    _ = _ := by
      rw [hAdd _ _ _ (by positivity) (by positivity) (by positivity)]
      congr 1; field_simp

theorem reflected_energy_upper_of_moments {X V δ a b c : ℝ} (hX : 0 < X) (hV : 0 < V)
    (hδ : 0 < δ) (hmid : X*exp (-V) ≤ X/2) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hψ : (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (centeredPsi δ y^2*mellinWeight X (Vynohradov.W V) y))
      ≤ ENNReal.ofReal (X^2*a^2))
    (hB : (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (Bfun δ y^2*mellinWeight X (Vynohradov.W V) y))
      ≤ ENNReal.ofReal (X^2*b^2))
    (hP : (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (Pfun δ y^2*mellinWeight X (Vynohradov.W V) y))
      ≤ ENNReal.ofReal (X^2*c^2)) :
    reflectedWindowEnergy X V δ / X ≤ (a+b+c)^2/(δ^2*X) := by
  let w := mellinWeight X (Vynohradov.W V)
  have hwc : Continuous (Vynohradov.W V) := Vynohradov.continuous_rad hV Vynohradov.continuous_kerProfile Vynohradov.kerProfile_one
  have hψm := Chebyshev.psi_mono.measurable
  have hθm := Chebyshev.theta_mono.measurable
  have hw0 (y : ℝ) : 0 ≤ w y := mul_nonneg (sq_nonneg _) (Vynohradov.W_nonneg hV _)
  have hwm : Measurable w := by
    change Measurable (fun y : ℝ => (X/y)^2 * Vynohradov.W V (log (X/y)))
    exact (measurable_const.div measurable_id |>.pow_const 2).mul (hwc.measurable.comp (measurable_const.div measurable_id).log)
  have hψm' : Measurable (centeredPsi δ) := by unfold centeredPsi; fun_prop
  have hBm' : Measurable (Bfun δ) := by unfold Bfun; fun_prop
  have hPm' : Measurable (Pfun δ) := by unfold Pfun; fun_prop
  have hh := three_moments hψm' hBm' hPm' hwm hw0 ha hb hc hψ hB hP
  simp only [← center_eq] at hh
  have hle := (reflected_energy_le_theta hX hV hδ hmid).trans hh
  have hle' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ X^2*(a+b+c)^2)).mp hle
  apply (div_le_div_iff₀ hX (mul_pos (sq_pos_of_pos hδ) hX)).2
  have hmul : δ^2*reflectedWindowEnergy X V δ ≤ (a+b+c)^2 :=
    (mul_le_mul_iff_right₀ (sq_pos_of_pos hX)).mp (show X^2*(δ^2*reflectedWindowEnergy X V δ) ≤ X^2*(a+b+c)^2 by nlinarith only [hle'])
  nlinarith only [mul_le_mul_of_nonneg_right hmul hX.le]


theorem four_fifths_reflected_upper (hRH : RiemannHypothesis) {X : ℝ} (hX : 4*10^18 ≤ X) :
    let L := log X
    let V := 3*√L
    let δ := 4/5*L^2/X
    ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    fullSpectralEnergy (Vynohradov.W V) δ ≤ ENNReal.ofReal (a^2) →
    4/5 * δ^2/(X*exp (-V))^5 ≤ b^2 →
    δ * Eb L V δ ≤ c^2 →
    reflectedWindowEnergy X V δ / X ≤ (a+b+c)^2/(δ^2*X) := by
  let L := log X
  let V := 3*√L
  let δ := 4/5*L^2/X
  dsimp only
  intro a b c ha hb hc hspec hB hP
  change 4/5*δ^2/(X*exp (-V))^5 ≤ b^2 at hB
  change δ*Eb L V δ ≤ c^2 at hP
  have hx : 0 < X := by linarith
  have hL : 42.8 ≤ L := log_lower hX
  have hL0 : 0 < L := by linarith
  have hvbig : 1 ≤ V := by dsimp [V]; nlinarith only [sqrt_nonneg L, sq_sqrt hL0.le, hL]
  have hV : 0 < V := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hs := four_fifths_error_parameters hX
  obtain ⟨_, _, _, _, _, hlo⟩ := hs
  have hmid : X*exp (-V) ≤ X/2 := by
    rw [exp_neg, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left hx.le (by norm_num)
    linarith only [exp_le_exp.mpr hvbig, exp_one_gt_d9]
  have hwc : Continuous (Vynohradov.W V) := Vynohradov.continuous_rad hV Vynohradov.continuous_kerProfile Vynohradov.kerProfile_one
  have hwcut (v : ℝ) (hv : V ≤ |v|) : Vynohradov.W V v = 0 := by
    rcases hv.eq_or_lt with e | e
    · simp [Vynohradov.W, ← e, hV.ne', Vynohradov.kerProfile_one]
    · simp [Vynohradov.W, not_le.mpr e]
  have hw1 (v : ℝ) : Vynohradov.W V v ≤ 1 := by
    unfold Vynohradov.W
    split_ifs with hv
    · apply cosineWindowWeight_le_one (div_nonneg (abs_nonneg _) hV.le) ((div_le_one hV).mpr hv)
    · norm_num
  have hpsi := mean_square_le_full_spectrum hRH hx hδ.le (show 1 < X*exp (-V) by change 3 ≤ X*exp (-V) at hlo; linarith)
    (Vynohradov.W V) hwc Vynohradov.hasCompactSupport_rad
    (fun v => Vynohradov.rad_neg v) (Vynohradov.W_nonneg hV)
    (fun v hv => hwcut v (hv.trans (le_abs_self _))) (Vynohradov.What_nonneg hV)
  have hpsi' := hpsi.trans (mul_le_mul_right hspec (ENNReal.ofReal (X^2)))
  rw [← ENNReal.ofReal_mul (sq_nonneg X)] at hpsi'
  have herrors := four_fifths_error_moments hX (Vynohradov.W V) hwc.measurable
    (Vynohradov.W_nonneg hV) hw1 hwcut
  apply reflected_energy_upper_of_moments hx hV hδ hmid ha hb hc hpsi'
  · apply herrors.1.trans
    apply ENNReal.ofReal_le_ofReal
    change 4/5*δ^2*X^2/(X*exp (-V))^5 ≤ _
    convert mul_le_mul_of_nonneg_left hB (sq_nonneg X) using 1; ring
  · apply herrors.2.trans
    apply ENNReal.ofReal_le_ofReal
    change δ*X^2*Eb L V δ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hP (sq_nonneg X)]

end Conjectures.Goldbach.FourFifths
end

section
open MeasureTheory Set Real
open GoldbachEnergy GoldbachEnergy.PowerError
namespace Conjectures.Goldbach.FourFifths

theorem four_fifths_reflected_normalized (hRH : RiemannHypothesis) {X M : ℝ}
    (hX : 4*10^18 ≤ X) (hM : 0 < M) :
    let L := log X
    let V := 3*√L
    let δ := 4/5*L^2/X
    let B := (4/5)*δ/(X*exp (-V))^5
    let E := Eb L V δ
    fullSpectralEnergy (Vynohradov.W V) δ ≤ ENNReal.ofReal (δ*M) →
    reflectedWindowEnergy X V δ / X ≤ (√M+(√E+√B))^2/((4/5)*L^2) := by
  let L := log X
  let V := 3*√L
  let H := 4/5*L^2
  let δ := H/X
  let B := (4/5)*δ/(X*exp (-V))^5
  let E := Eb L V δ
  change fullSpectralEnergy (Vynohradov.W V) δ ≤ ENNReal.ofReal (δ*M) →
    reflectedWindowEnergy X V δ / X ≤ (√M+(√E+√B))^2/H
  intro hs
  have hx : 0 < X := by linarith
  have hL : 0 < L := by dsimp [L]; linarith [log_lower hX]
  have hV : 0 < V := by dsimp [V]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hδ : 0 < δ := div_pos hH hx
  have he : δ*X = H := by dsimp [δ]; field_simp
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨_,_,_,hu,_,_⟩ := four_fifths_error_parameters hX
  change 23.15 ≤ L-V at hu
  have hu0 : 0 < L-V := by linarith
  have ht2 : 0 < log 2 := log_pos (by norm_num)
  have ht4 : 0 < log 4 := log_pos (by norm_num)
  have hE : 0 < E := by dsimp [E,Eb]; positivity
  have hA' : (√δ*√M)^2 = δ*M := by rw [mul_pow, sq_sqrt hδ.le, sq_sqrt hM.le]
  have hB' : (√δ*√B)^2 = (4/5)*δ^2/(X*exp (-V))^5 := by
    rw [mul_pow, sq_sqrt hδ.le, sq_sqrt hB.le]; dsimp [B]; ring
  have hE' : (√δ*√E)^2 = δ*Eb L V δ := by rw [mul_pow, sq_sqrt hδ.le, sq_sqrt hE.le]
  have hh := four_fifths_reflected_upper hRH hX (√δ*√M) (√δ*√B) (√δ*√E)
    (by positivity) (by positivity) (by positivity) (by rw [hA']; exact hs) hB'.symm.le hE'.symm.le
  apply hh.trans_eq
  change (√δ*√M+√δ*√B+√δ*√E)^2/(δ^2*X) = _
  rw [show √δ*√M+√δ*√B+√δ*√E = √δ*(√M+(√E+√B)) by ring,
    mul_pow, sq_sqrt hδ.le, ← he]
  field_simp

end Conjectures.Goldbach.FourFifths
end

section
open MeasureTheory Set Real
namespace Conjectures.Goldbach.FourFifths
theorem weighted_vonMangoldt_sq_concrete (hRH : RiemannHypothesis) {V : ℝ} (hV : 0 < V) :
    ∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, ArithmeticFunction.vonMangoldt n ^ 2/(n:ℝ) *
        Vynohradov.W V (log n) ≤ 4/5 + (11/10)*V^2/π^2 := by
  have hhp : ∀ s : ℂ, 1/2<s.re → s≠1 → riemannZeta s≠0 := by
    intro s hs hs1 hz
    have hr := hRH s hz (by
      rintro ⟨n,rfl⟩
      norm_num [Complex.mul_re] at hs
      linarith [Nat.cast_nonneg (α := ℝ) n]) hs1
    linarith
  apply GoldbachEnergy.MangoldtMoment.weighted_le hhp (W := Vynohradov.W V)
    (Vynohradov.continuous_rad hV Vynohradov.continuous_kerProfile Vynohradov.kerProfile_one)
    hV.le (fun x hx y hy hxy => Vynohradov.W_antitone hV hx.1 hxy hy.2) (Vynohradov.W_nonneg hV)
  · simp [Vynohradov.W,hV.le,Vynohradov.kerProfile]
  · calc
      _ = ∫ v in (0:ℝ)..V, v*cosineWindowWeight (v/V) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hV.le] at ht
        change t*Vynohradov.W V t = t*cosineWindowWeight (t/V)
        rw [Vynohradov.W_of_mem hV ht.1 ht.2]; rfl
      _ ≤ _ := (cosineWindowWeight_first_moment hV).le
end Conjectures.Goldbach.FourFifths
end

section
namespace Conjectures.Goldbach.FourFifths
open Real

theorem frozen_log_range {X : ℝ} (hx : 4*10^18 ≤ X) (hxx : X ≤ 10^44) :
    42 ≤ log X ∧ log X ≤ 101.32 := by
  have ht : log (10:ℝ) = log 2 + log 5 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have hl := log_le_log (by norm_num : (0:ℝ) < 4*10^18) hx
  have hh := log_le_log (lt_of_lt_of_le (by norm_num) hx) hxx
  rw [log_mul (by norm_num) (by positivity), log_pow, ht,
    show log (4:ℝ) = 2*log 2 by convert log_pow (2:ℝ) 2 using 1 <;> norm_num] at hl
  rw [log_pow, ht] at hh
  norm_num only [Nat.cast_ofNat] at hl hh
  constructor <;> linarith [log_two_gt_d9, log_five_gt_d9, log_two_lt_d9, log_five_lt_d9]

private theorem exp_decimal_le {k a : ℝ} (j : ℕ) (hj : k ≤ j)
    (hc : (2.718282:ℝ)^j ≤ a*(1+((j:ℝ)-k)/16)^16) :
    exp k ≤ a := by
  have hr : 0 ≤ ((j:ℝ)-k)/16 := by linarith
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1+((j:ℝ)-k)/16)
    (add_one_le_exp (((j:ℝ)-k)/16) |> (fun h => (add_comm _ _).trans_le h)) 16
  rw [← exp_nat_mul] at hp
  norm_num only [Nat.cast_ofNat] at hp
  rw [show (16:ℝ)*(((j:ℝ)-k)/16) = (j:ℝ)-k by ring] at hp
  have hjb : exp (j:ℝ) ≤ (2.718282:ℝ)^j := by
    simpa only [mul_one, exp_nat_mul] using
      (show exp ((j:ℝ)*1) ≤ (2.718282:ℝ)^j by
        rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9]) j)
  apply le_of_mul_le_mul_right (a := (1+((j:ℝ)-k)/16)^16) _ (by positivity)
  calc
    _ ≤ exp k * exp ((j:ℝ)-k) := mul_le_mul_of_nonneg_left hp (exp_pos _).le
    _ = exp (j:ℝ) := by rw [← exp_add]; ring_nf
    _ ≤ _ := hjb.trans hc

private theorem quadratic_interval_negative {a b x A B C : ℝ}
    (hab : a < b) (ha : a ≤ x) (hb : x ≤ b) (hA : 0 ≤ A)
    (h0 : A*a^2+B*a+C < 0) (h1 : A*b^2+B*b+C < 0) : A*x^2+B*x+C < 0 := by
  rcases eq_or_lt_of_le ha with h | h
  · simpa [← h] using h0
  have hp := mul_neg_of_pos_of_neg (sub_pos.mpr h) h1
  have hq := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) h0.le
  have hr : 0 ≤ A*(x-a)*(b-x)*(b-a) := by positivity
  have hsum : (b-a)*(A*x^2+B*x+C) < 0 := by nlinarith only [hp,hq,hr]
  exact neg_of_mul_neg_right hsum (sub_pos.mpr hab).le

private theorem four_fifths_scalar_cell {a b s k d e L M R : ℝ} {j : ℕ}
    (hab : a < b) (ha0 : 0 < a) (ha : a ≤ L) (hb : L ≤ b)
    (hs : s^2 ≤ a) (hj : k ≤ (j:ℝ))
    (hexp : (2.718282:ℝ)^j ≤ (3.1415*(4/5)*a^2)*(1+((j:ℝ)-k)/16)^16)
    (hda : 2.008*a+6.7 ≤ 2*(a-k-0.23)*d) (hd : 2.008 ≤ 2*d)
    (hpos : 0 ≤ a-k-0.23) (he : R ≤ e) (hR : 0 ≤ R)
    (hf : 0 ≤ L-log (π*(4/5)*L^2)-0.23)
    (hM : M ≤ (L-log (π*(4/5)*L^2)-0.23)^2+2.008*L+6.7)
    (h0 : let c := k+0.23-d-e
          (1-(4/5)*0.9899)*a^2+(-2*c-(4/5)*(1.518*s-10.77))*a+c^2 < 0)
    (h1 : let c := k+0.23-d-e
          (1-(4/5)*0.9899)*b^2+(-2*c-(4/5)*(1.518*s-10.77))*b+c^2 < 0) :
    (√M+R)^2 / ((4/5)*L^2) < 0.9899+(1.518*√L-10.77)/L := by
  have hL := ha0.trans_le ha
  have hs' : s ≤ √L := by nlinarith only [hs,ha,Real.sq_sqrt hL.le, sqrt_nonneg L]
  have hpi : (3.1415:ℝ) ≤ π := by linarith [pi_gt_d6]
  have hk : k ≤ log (π*(4/5)*L^2) := by
    apply (le_log_iff_exp_le (by positivity)).mpr
    apply (exp_decimal_le j hj hexp).trans
    gcongr
  have hq := pow_le_pow_left₀ hf (by linarith only [hk] :
    L-log (π*(4/5)*L^2)-0.23 ≤ L-k-0.23) 2
  have had := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd)
  have hsum : √M ≤ L-k-0.23+d := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith only [ha,hpos,hd], by nlinarith only [hq,hM,had,hda,sq_nonneg d]⟩
  let c := k+0.23-d-e
  have hsum2 := pow_le_pow_left₀ (add_nonneg (sqrt_nonneg M) hR)
    (show √M+R ≤ L-c by dsimp [c]; linarith only [hsum,he]) 2
  have hn := quadratic_interval_negative hab ha hb (by norm_num : 0 ≤ 1-(4/5:ℝ)*0.9899) h0 h1
  change (1-(4/5)*0.9899)*L^2+(-2*c-(4/5)*(1.518*s-10.77))*L+c^2 < 0 at hn
  apply (div_lt_iff₀ (by positivity)).mpr
  rw [show (0.9899+(1.518*√L-10.77)/L)*((4/5)*L^2) =
    (4/5)*0.9899*L^2+(4/5)*(1.518*√L-10.77)*L by field_simp <;> ring]
  nlinarith only [hn,hsum2,mul_nonneg (sub_nonneg.mpr hs') hL.le]

set_option maxHeartbeats 1600000 in
theorem four_fifths_scalar_comparison {L M R : ℝ} (hlo : 42 ≤ L) (hhi : L ≤ 101.32)
    (hR : 0 ≤ R) (hsmall : R ≤ 1.001) (hlarge : 80 ≤ L → R ≤ 0.011)
    (hf : 0 ≤ L-log (π*(4/5)*L^2)-0.23)
    (hM : M ≤ (L-log (π*(4/5)*L^2)-0.23)^2+2.008*L+6.7) :
    (√M+R)^2 / ((4/5)*L^2) < 0.9899+(1.518*√L-10.77)/L := by
  by_cases hu0 : L ≤ 50
  · apply four_fifths_scalar_cell (s := 6.48) (k := 8.38) (d := 1.37) (e := 1.001) (j := 9)
      (by norm_num) (by norm_num) hlo hu0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hsmall hR hf hM (by norm_num) (by norm_num)
  have hlo : 50 ≤ L := le_of_not_ge hu0
  by_cases hu1 : L ≤ 56
  · apply four_fifths_scalar_cell (s := 7.07) (k := 8.74) (d := 1.31) (e := 1.001) (j := 9)
      (by norm_num) (by norm_num) hlo hu1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hsmall hR hf hM (by norm_num) (by norm_num)
  have hlo : 56 ≤ L := le_of_not_ge hu1
  by_cases hu2 : L ≤ 62
  · apply four_fifths_scalar_cell (s := 7.48) (k := 8.97) (d := 1.28) (e := 1.001) (j := 9)
      (by norm_num) (by norm_num) hlo hu2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hsmall hR hf hM (by norm_num) (by norm_num)
  have hlo : 62 ≤ L := le_of_not_ge hu2
  by_cases hu3 : L ≤ 67
  · apply four_fifths_scalar_cell (s := 7.87) (k := 9.15) (d := 1.25) (e := 1.001) (j := 10)
      (by norm_num) (by norm_num) hlo hu3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hsmall hR hf hM (by norm_num) (by norm_num)
  have hlo : 67 ≤ L := le_of_not_ge hu3
  by_cases hu4 : L ≤ 72
  · apply four_fifths_scalar_cell (s := 8.18) (k := 9.31) (d := 1.23) (e := 1.001) (j := 10)
      (by norm_num) (by norm_num) hlo hu4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hsmall hR hf hM (by norm_num) (by norm_num)
  have hlo : 72 ≤ L := le_of_not_ge hu4
  by_cases hu5 : L ≤ 76
  · apply four_fifths_scalar_cell (s := 8.48) (k := 9.46) (d := 1.22) (e := 1.001) (j := 10)
      (by norm_num) (by norm_num) hlo hu5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hsmall hR hf hM (by norm_num) (by norm_num)
  have hlo : 76 ≤ L := le_of_not_ge hu5
  by_cases hu6 : L ≤ 78
  · apply four_fifths_scalar_cell (s := 8.71) (k := 9.57) (d := 1.21) (e := 1.001) (j := 10)
      (by norm_num) (by norm_num) hlo hu6 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hsmall hR hf hM (by norm_num) (by norm_num)
  have hlo : 78 ≤ L := le_of_not_ge hu6
  by_cases hu7 : L ≤ 79
  · apply four_fifths_scalar_cell (s := 8.83) (k := 9.63) (d := 1.2) (e := 1.001) (j := 10)
      (by norm_num) (by norm_num) hlo hu7 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hsmall hR hf hM (by norm_num) (by norm_num)
  have hlo : 79 ≤ L := le_of_not_ge hu7
  by_cases hu8 : L ≤ 80
  · apply four_fifths_scalar_cell (s := 8.88) (k := 9.65) (d := 1.2) (e := 1.001) (j := 10)
      (by norm_num) (by norm_num) hlo hu8 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hsmall hR hf hM (by norm_num) (by norm_num)
  have hlo : 80 ≤ L := le_of_not_ge hu8
  have hr80 := hlarge hlo
  by_cases hu9 : L ≤ 89
  · apply four_fifths_scalar_cell (s := 8.94) (k := 9.68) (d := 1.2) (e := 0.011) (j := 10)
      (by norm_num) (by norm_num) hlo hu9 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hr80 hR hf hM (by norm_num) (by norm_num)
  have hlo : 89 ≤ L := le_of_not_ge hu9
  by_cases hu10 : L ≤ 94
  · apply four_fifths_scalar_cell (s := 9.43) (k := 9.89) (d := 1.18) (e := 0.011) (j := 10)
      (by norm_num) (by norm_num) hlo hu10 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hr80 hR hf hM (by norm_num) (by norm_num)
  have hlo : 94 ≤ L := le_of_not_ge hu10
  by_cases hu11 : L ≤ 97
  · apply four_fifths_scalar_cell (s := 9.69) (k := 10.0) (d := 1.17) (e := 0.011) (j := 10)
      (by norm_num) (by norm_num) hlo hu11 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hr80 hR hf hM (by norm_num) (by norm_num)
  have hlo : 97 ≤ L := le_of_not_ge hu11
  by_cases hu12 : L ≤ 98.5
  · apply four_fifths_scalar_cell (s := 9.84) (k := 10.04) (d := 1.17) (e := 0.011) (j := 11)
      (by norm_num) (by norm_num) hlo hu12 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hr80 hR hf hM (by norm_num) (by norm_num)
  have hlo : 98.5 ≤ L := le_of_not_ge hu12
  by_cases hu13 : L ≤ 99.5
  · apply four_fifths_scalar_cell (s := 9.92) (k := 10.07) (d := 1.16) (e := 0.011) (j := 11)
      (by norm_num) (by norm_num) hlo hu13 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hr80 hR hf hM (by norm_num) (by norm_num)
  have hlo : 99.5 ≤ L := le_of_not_ge hu13
  by_cases hu14 : L ≤ 100.2
  · apply four_fifths_scalar_cell (s := 9.97) (k := 10.09) (d := 1.16) (e := 0.011) (j := 11)
      (by norm_num) (by norm_num) hlo hu14 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hr80 hR hf hM (by norm_num) (by norm_num)
  have hlo : 100.2 ≤ L := le_of_not_ge hu14
  by_cases hu15 : L ≤ 100.7
  · apply four_fifths_scalar_cell (s := 10.0) (k := 10.11) (d := 1.16) (e := 0.011) (j := 11)
      (by norm_num) (by norm_num) hlo hu15 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hr80 hR hf hM (by norm_num) (by norm_num)
  have hlo : 100.7 ≤ L := le_of_not_ge hu15
  by_cases hu16 : L ≤ 101.1
  · apply four_fifths_scalar_cell (s := 10.03) (k := 10.12) (d := 1.16) (e := 0.011) (j := 11)
      (by norm_num) (by norm_num) hlo hu16 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hr80 hR hf hM (by norm_num) (by norm_num)
  have hlo : 101.1 ≤ L := le_of_not_ge hu16
  apply four_fifths_scalar_cell (s := 10.05) (k := 10.13) (d := 1.16) (e := 0.011) (j := 11)
      (by norm_num) (by norm_num) hlo hhi (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hr80 hR hf hM (by norm_num) (by norm_num)



private theorem negative_exponential_bound {x b : ℝ} (n : ℕ) (hx : (n:ℝ) ≤ x)
    (hb : 1 ≤ b*(2.718:ℝ)^n) : exp (-x) ≤ b := by
  have hc : (2.718:ℝ)^n ≤ exp (n:ℝ) := by
    simpa only [mul_one] using (show (2.718:ℝ)^n ≤ exp ((n:ℝ)*1) by
      rw [exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have hb0 : 0 ≤ b := by
    by_contra! hn
    linarith only [hb, mul_neg_of_neg_of_pos hn (by positivity : 0 < (2.718:ℝ)^n)]
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  exact hb.trans (mul_le_mul_of_nonneg_left (hc.trans (exp_le_exp.mpr hx)) hb0)

theorem fine_delta_bound {X : ℝ} (hx : 4*10^18 ≤ X) (hxx : X ≤ 10^44) :
    (4/5)*log X^2/X ≤ 10^(-12:ℤ) := by
  obtain ⟨hl,hu⟩ := frozen_log_range hx hxx
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hx)).mpr
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ log X) hu 2
  norm_num at hs ⊢
  linarith only [hx,hs]

theorem normalizedCoverLower_simple {X : ℝ} (hx : 4*10^18 ≤ X) (hxx : X ≤ 10^44) :
    0.9899 + (1.518*√(log X)-10.77)/log X ≤ normalizedCoverLower X := by
  let L := log X
  let V := 3*√L
  let δ := (4/5)*L^2/X
  have hx0 : 0 < X := by linarith
  obtain ⟨hl,hu⟩ := frozen_log_range hx hxx
  change 42 ≤ L at hl
  change L ≤ 101.32 at hu
  have hL : 0 < L := by linarith
  have hV : 18 ≤ V := by dsimp [V]; nlinarith [sq_sqrt hL.le, sqrt_nonneg L]
  have hV2 : V^2 = 9*L := by dsimp [V]; nlinarith [sq_sqrt hL.le]
  have hd := fine_delta_bound hx hxx
  norm_num at hd
  change δ ≤ _ at hd
  have hd0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hXroot : (2*10^9:ℝ) ≤ √X := (le_sqrt (by norm_num) hx0.le).mpr (by nlinarith only [hx])
  have hratio : L^2/(2*π*√X) ≤ 0.000001 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hp := mul_le_mul (show (3:ℝ) ≤ π by linarith [pi_gt_three]) hXroot (by norm_num) pi_pos.le
    nlinarith only [hp, pow_le_pow_left₀ hL.le hu 2]
  have htail := negative_exponential_bound 18 hV (by norm_num : 1 ≤ 0.000001*(2.718:ℝ)^18)
  have h6 := negative_exponential_bound (x := 6) 6 (by norm_num) (by norm_num : 1 ≤ 0.00249*(2.718:ℝ)^6)
  have hcost : 0.9899 ≤ 1 - 2*exp (-V)-2*δ-L^2/(2*π*√X)-4*(1+3/10000)*(1+δ)*exp (-6) := by
    have hprod := mul_le_mul (show 1+δ ≤ 1.000001 by linarith) h6 (exp_pos _).le (by norm_num)
    linarith only [hprod,htail,hd,hratio]
  have hpl : (9.86:ℝ) ≤ π^2 := Vynohradov.pi_sq_bounds.1
  have hpu : π^2 ≤ (9.87:ℝ) := Vynohradov.pi_sq_bounds.2
  have hpc : (1.518:ℝ) ≤ (1-3/10000)*15/π^2 := by
    apply (le_div_iff₀ (by positivity)).mpr; linarith only [hpu]
  have hpn : (1-3/10000)*(45/4)/π^2 ≤ 1.141 := by
    apply (div_le_iff₀ (by positivity)).mpr; linarith only [hpl]
  have hc : 191/90+(1-3/10000)*(15/2)+(1-3/10000)*(45/4)/π^2+(3/4000)*(1+δ) ≤ 10.77 := by
    linarith only [hpn,hd]
  let A := 1-2*exp (-V)-2*δ-L^2/(2*π*√X)-4*(1+3/10000)*(1+δ)*exp (-6)
  have he : normalizedCoverLower X = A + (((1-3/10000)*15/π^2)*√L -
      (191/90+(1-3/10000)*(15/2)+(1-3/10000)*(45/4)/π^2+(3/4000)*(1+δ)))/L := by
    unfold normalizedCoverLower
    change 1-191/10/V^2-2*exp (-V)-2*δ-L^2/(2*π*√X)+
      ((1-3/10000)*(L*(4*V/π^2-6)-V^2/π^2)-L*(2*(3/10000)*(1+δ)))/((4/5)*L^2)-
      4*(1+3/10000)*(1+δ)*exp (-6) = _
    rw [hV2]
    dsimp only [A,V]
    field_simp [hL.ne', pi_ne_zero]
    ring
  rw [he]
  exact add_le_add hcost (div_le_div_of_nonneg_right (sub_le_sub
    (mul_le_mul_of_nonneg_right hpc (sqrt_nonneg L)) hc) hL.le)

private theorem scalar_prime_power_majorant {L V δ a b c : ℝ}
    (hL : 42 ≤ L) (hLu : L ≤ 101.32) (hV : 18 ≤ V) (hVu : V ≤ 31)
    (hu : 0 ≤ L-V) (hd0 : 0 ≤ δ) (hd : δ ≤ 0.000001)
    (ha : exp (-(L-V)/2) ≤ a) (hb : exp (-(2*(L-V))/3) ≤ b) (hc : exp (-(L-V)) ≤ c) :
    GoldbachEnergy.PowerError.Eb L V δ ≤ 270*(86*a+123*43*b+3*c) := by
  let u := L-V
  have hupu : u ≤ 84 := by dsimp [u]; linarith
  have hg : 0 < log 2 := log_pos (by norm_num)
  have hu2 : u/log 2 ≤ 123 := (div_le_iff₀ hg).mpr (by linarith [log_two_gt_d9])
  have hu3 : u/2+3/4 ≤ 43 := by linarith
  have h1 := mul_le_mul (show u+2 ≤ 86 by linarith) ha (exp_pos _).le (by norm_num)
  have h2 := mul_le_mul (mul_le_mul hu2 hu3 (by dsimp [u]; linarith) (by norm_num)) hb
    (exp_pos _).le (by norm_num)
  have hf : 2*(L+V+1)*(1+δ) ≤ 270 := by
    have h := mul_le_mul (show 2*(L+V+1) ≤ 267 by linarith)
      (show 1+δ ≤ 1.000001 by linarith) (by linarith) (by norm_num)
    linarith only [h]
  unfold GoldbachEnergy.PowerError.Eb
  dsimp only
  rw [show log (4:ℝ) = 2*log 2 by convert log_pow (2:ℝ) 2 using 1 <;> norm_num,
    show (L+V+1)/log 2*(1+δ)*(2*log 2) = 2*(L+V+1)*(1+δ) by field_simp]
  apply mul_le_mul hf _ _ (by norm_num)
  · change (u+2)*exp (-u/2)+u/log 2*(u/2+3/4)*exp (-(2*u)/3)+3*exp (-u) ≤ _
    linarith only [h1,h2,hc]
  · positivity

theorem scalar_power_error_radii {X : ℝ} (hx : 4*10^18 ≤ X) (hxx : X ≤ 10^44) :
    let L := log X
    let V := 3*√L
    let δ := (4/5)*L^2/X
    let E := GoldbachEnergy.PowerError.Eb L V δ
    let B := (4/5)*δ/(X*exp (-V))^5
    √E+√B ≤ 1.001 ∧ (80 ≤ L → √E+√B ≤ 0.011) := by
  let L := log X
  let V := 3*√L
  let δ := (4/5)*L^2/X
  let E := GoldbachEnergy.PowerError.Eb L V δ
  let B := (4/5)*δ/(X*exp (-V))^5
  change √E+√B ≤ 1.001 ∧ (80 ≤ L → √E+√B ≤ 0.011)
  obtain ⟨hl,hu⟩ := frozen_log_range hx hxx
  change 42 ≤ L at hl
  change L ≤ 101.32 at hu
  obtain ⟨_,hd0,_,hu23,_,hY⟩ := GoldbachEnergy.PowerError.four_fifths_error_parameters hx
  change 0 ≤ δ at hd0
  change 23.15 ≤ L-V at hu23
  change 3 ≤ X*exp (-V) at hY
  have hd := fine_delta_bound hx hxx
  norm_num at hd
  change δ ≤ _ at hd
  have hV : 18 ≤ V := by dsimp [V]; nlinarith [sq_sqrt (by linarith : 0 ≤ L), sqrt_nonneg L]
  have hVu : V ≤ 31 := by dsimp [V]; nlinarith [sq_sqrt (by linarith : 0 ≤ L), sqrt_nonneg L]
  have hB : √B ≤ 0.001 := by
    apply sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    apply (div_le_iff₀ (pow_pos (by linarith : 0 < X*exp (-V)) _)).mpr
    have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (3:ℝ)) hY 5
    linarith only [hd,hp]
  have major {a b c : ℝ} (ha : exp (-(L-V)/2) ≤ a) (hb : exp (-(2*(L-V))/3) ≤ b)
      (hc : exp (-(L-V)) ≤ c) : E ≤ 270*(86*a+123*43*b+3*c) :=
    scalar_prime_power_majorant hl hu hV hVu (by linarith : 0 ≤ L-V) hd0
      (by linarith : δ ≤ 0.000001) ha hb hc
  have eb {x : ℝ} (j : ℕ) (hj : (j:ℝ) ≤ x) {b : ℝ} (hb : 1 ≤ b*(2.718:ℝ)^j) :
      exp (-x) ≤ b := negative_exponential_bound j hj hb
  constructor
  · have h1 := eb 11 (by norm_num; linarith : (11:ℕ) ≤ (L-V)/2)
      (by norm_num : 1 ≤ 0.000017*(2.718:ℝ)^11)
    have h2 := eb 15 (by norm_num; linarith : (15:ℕ) ≤ (2*(L-V))/3)
      (by norm_num : 1 ≤ 0.00000031*(2.718:ℝ)^15)
    have h3 := eb 23 (by norm_num; linarith : (23:ℕ) ≤ L-V)
      (by norm_num : 1 ≤ 0.000000001*(2.718:ℝ)^23)
    rw [← neg_div] at h1 h2
    have hE : √E ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num, by linarith only [major h1 h2 h3]⟩
    linarith only [hE,hB]
  · intro h80
    have h1 := eb 24 (by norm_num; linarith : (24:ℕ) ≤ (L-V)/2)
      (by norm_num : 1 ≤ 0.00000000004*(2.718:ℝ)^24)
    have h2 := eb 32 (by norm_num; linarith : (32:ℕ) ≤ (2*(L-V))/3)
      (by norm_num : 1 ≤ 0.00000000000002*(2.718:ℝ)^32)
    have h3 := eb 48 (by norm_num; linarith : (48:ℕ) ≤ L-V)
      (by norm_num : 1 ≤ 0.00000000000002*(2.718:ℝ)^48)
    rw [← neg_div] at h1 h2
    have hE : √E ≤ 0.01 := sqrt_le_iff.mpr ⟨by norm_num, by linarith only [major h1 h2 h3]⟩
    linarith only [hE,hB]

end Conjectures.Goldbach.FourFifths
end

section
namespace Conjectures.Goldbach.FourFifths
open Real

theorem frozen_log_energy_normalized {X : ℝ} (hX : 4*10^18 ≤ X) (hX' : X ≤ 10^44) :
    let L := log X
    let H := (4/5)*L^2
    let δ := H/X
    let ell := log (1+δ)
    let b := sqrt (1+δ)
    let f := log (π*H)
    let c := log (1/(π*ell))
    0 ≤ L-f-0.23 ∧
      b*ell*(c^2-2*(23/100)*c+26/10)+(b-1)^2/π^2+2*δ^2*zeroWindowErrorPoly (log (1/ell))
        ≤ δ*((L-f-0.23)^2+2.59) := by
  let L := log X
  let H := (4/5)*L^2
  let δ := H/X
  let ell := log (1+δ)
  let b := sqrt (1+δ)
  let f := log (π*H)
  let lam := L-f
  let c := log (1/(π*ell))
  let T := log (1/ell)
  change 0 ≤ lam-0.23 ∧ b*ell*(c^2-2*(23/100)*c+26/10)+(b-1)^2/π^2+
    2*δ^2*zeroWindowErrorPoly T ≤ δ*((lam-0.23)^2+2.59)
  obtain ⟨hL,hL'⟩ := frozen_log_range hX hX'
  change 42 ≤ L at hL
  change L ≤ 101.32 at hL'
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hH : 2 ≤ H := by dsimp [H]; nlinarith only [hL,sq_nonneg (L-42)]
  have hH0 : 0 < H := by linarith
  have hδ : 0 < δ := div_pos hH0 hX0
  have hδ' : δ ≤ 1/10^12 := by simpa [δ,H,L] using fine_delta_bound hX hX'
  have hδX : X*δ = H := by dsimp [δ]; field_simp
  have hC : 0 < 1+δ := by linarith
  have hl : 0 < ell := log_pos (by linarith)
  have hle : ell ≤ δ := by simpa [ell] using log_le_sub_one_of_pos hC
  have hδl : δ ≤ ell*(1+δ) := by
    have h := mul_le_mul_of_nonneg_right (one_sub_inv_le_log_of_pos hC) hC.le
    have he : (1-(1+δ)⁻¹)*(1+δ)=δ := by field_simp; ring
    rwa [he] at h
  have hT0 : 0 ≤ T := log_nonneg ((one_le_div hl).mpr (by linarith))
  have hTL : T ≤ L := by
    apply log_le_log (one_div_pos.mpr hl)
    calc 1/ell ≤ (1+δ)/δ := by apply (div_le_div_iff₀ hl hδ).mpr; linarith only [hδl]
         _ ≤ X := (div_le_iff₀ hδ).mpr (by rw [hδX]; linarith)
  have hT' : T ≤ 102 := by linarith
  have hf0 : 0 ≤ f := log_nonneg (by nlinarith only [mul_le_mul Real.pi_gt_three.le hH (by norm_num) Real.pi_pos.le])
  have hlam : log (1/(π*δ))=lam := by
    have he : 1/(π*δ)=X/(π*H) := by
      dsimp [δ]
      field_simp [Real.pi_ne_zero,hX0.ne',hH0.ne']
    rw [he,log_div hX0.ne' (mul_pos Real.pi_pos hH0).ne']
  have hlammin : 0.23 ≤ lam := by
    rw [← hlam]
    have hpδ := mul_le_mul Real.pi_lt_d2.le hδ' hδ.le (by norm_num : 0 ≤ (3.15:ℝ))
    have htwo : (2:ℝ) ≤ 1/(π*δ) := (le_div_iff₀ (mul_pos Real.pi_pos hδ)).mpr (by linarith)
    linarith only [log_le_log (by norm_num) htwo, log_two_gt_d9]
  have hlammax : lam ≤ 102 := by dsimp [lam]; linarith
  have hcshift : c = lam + log (δ/ell) := by
    dsimp only [c]
    rw [← hlam,← log_mul (one_div_pos.mpr (mul_pos Real.pi_pos hδ)).ne' (div_pos hδ hl).ne']
    congr 1
    field_simp [Real.pi_ne_zero,hδ.ne',hl.ne']
  have hdlo : 0 ≤ c-lam := by
    rw [hcshift]; linarith only [log_nonneg ((one_le_div hl).mpr hle)]
  have hdhi : c-lam ≤ δ := by
    have hr : δ/ell ≤ 1+δ := (div_le_iff₀ hl).mpr (by linarith only [hδl])
    have ht := (log_le_log (div_pos hδ hl) hr).trans hle
    linarith only [hcshift,ht]
  have hpoly : zeroWindowErrorPoly T ≤ 12000000 := by
    dsimp [zeroWindowErrorPoly]
    calc _ ≤ 10*((102:ℝ)+4)*(102+1)*102 + 8*(102^2+7*102+11)+27*(102^2/2+3*102+7/2) := by
           gcongr
         _ ≤ _ := by norm_num
  have hb0 : 0 ≤ b := sqrt_nonneg _
  have hbsq : b^2 = 1+δ := sq_sqrt hC.le
  have hb : 1 ≤ b := by nlinarith
  have hbδ : b ≤ 1+δ := by nlinarith [sq_nonneg (b-1)]
  let B := (lam-0.23)^2+2.5471
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB : B ≤ 10500 := by
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr hlammin) (show lam-0.23 ≤ 102 by linarith) 2
    dsimp [B]; linarith only [hs]
  have hF : c^2-2*(23/100)*c+26/10 ≤ B+0.0001 := by
    have hlarge : c+lam-0.46 ≤ 205 := by linarith
    have hpos : 0 ≤ c+lam-0.46 := by linarith
    have he := mul_le_mul (hdhi.trans hδ') hlarge hpos (by norm_num)
    dsimp [B]
    nlinarith only [he]
  have hF0 : 0 ≤ c^2-2*(23/100)*c+26/10 := by nlinarith only [sq_nonneg (c-0.23)]
  have hmain : b*ell*(c^2-2*(23/100)*c+26/10) ≤ δ*(B+0.001) := by
    calc _ ≤ ((1+δ)*δ)*(B+0.0001) :=
           mul_le_mul (mul_le_mul hbδ hle hl.le hC.le) hF hF0 (mul_nonneg hC.le hδ.le)
         _ = δ*((1+δ)*(B+0.0001)) := by ring
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_left _ hδ.le
           have he := mul_le_mul hδ' (show B+0.0001 ≤ 10501 by linarith) (by linarith : 0 ≤ B+0.0001) (by norm_num)
           nlinarith only [he]
  have hres : (b-1)^2/π^2 ≤ δ^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr hb) (show b-1 ≤ δ by linarith) 2
    have hp : 1 ≤ π^2 := by nlinarith only [Real.pi_gt_three, sq_nonneg (π-3)]
    nlinarith only [hs, mul_le_mul_of_nonneg_left hp (sq_nonneg δ)]
  have hz := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 2*δ^2 by positivity)
  have hrem : δ^2+2*δ^2*12000000 ≤ δ*0.001 := by
    have hδe : δ*24000001 ≤ 0.001 := by linarith only [hδ']
    nlinarith only [mul_le_mul_of_nonneg_left hδe hδ.le]
  refine ⟨sub_nonneg.mpr hlammin, ?_⟩
  dsimp [B] at hmain
  nlinarith only [hmain,hres,hz,hrem,hδ]

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths

open Real Set MeasureTheory GoldbachEnergy

theorem four_fifths_spectral_parameters {X : ℝ} (hX : 4*10^18 ≤ X) (hXX : X ≤ 10^44) :
    let L := log X
    let V := 3*√L
    let δ := 4/5*L^2/X
    0 < V ∧ 0 < δ ∧ δ ≤ 1/100 ∧ δ*exp V < 1 ∧ δ ≤ 1/10^12 ∧ δ*exp V ≤ 1/1000 ∧ L ≤ 102 := by
  let L := log X
  let V := 3*√L
  let δ := 4/5*L^2/X
  have hX0 : 0 < X := by linarith
  have hL : 42.8 ≤ L := PowerError.log_lower hX
  have hL0 : 0 < L := by linarith
  have ht : log (10:ℝ) = log 2 + log 5 := by
    rw [←log_mul (by norm_num) (by norm_num)]
    norm_num
  have hLhi : L ≤ 102 := by
    have h := log_le_log hX0 hXX
    rw [log_pow,ht] at h
    norm_num only [Nat.cast_ofNat] at h
    dsimp only [L]
    linarith only [h,log_two_lt_d9,log_five_lt_d9]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hsq := pow_le_pow_left₀ hL0.le hLhi 2
  have hcap : δ ≤ 1/10^12 := by
    dsimp only [δ]
    rw [div_le_iff₀ hX0]
    linarith only [hsq,hX]
  obtain ⟨_,_,_,hu,_,_⟩ := PowerError.four_fifths_error_parameters hX
  change 23.15 ≤ L-V at hu
  have hexp : (2:ℝ)^23 ≤ exp (L-V) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith only [exp_one_gt_d9] : 2 ≤ exp 1) 23
    rw [←exp_nat_mul] at h
    exact h.trans (exp_le_exp.mpr (by norm_num; linarith))
  have he : δ*exp V = 4/5*L^2/exp (L-V) := by
    dsimp only [δ]
    rw [exp_sub,exp_log hX0]
    field_simp
  have hDe : δ*exp V ≤ 1/1000 := by
    rw [he,div_le_iff₀ (exp_pos _)]
    linarith only [hsq,hexp]
  exact ⟨hV,hδ,hcap.trans (by norm_num),hDe.trans_lt (by norm_num),hcap,hDe,hLhi⟩

theorem four_fifths_spectral_nonlog_bound {X : ℝ} (hX : 4*10^18 ≤ X) (hXX : X ≤ 10^44)
    (hψ : Chebyshev.psi (exp (3*√(log X))) ≤ 1.1*exp (3*√(log X))) :
    let L := log X
    let V := 3*√L
    let δ := 4/5*L^2/X
    let D := 4/5+(11/10)*V^2/π^2
    ((440+(π/V)^2)/2+4*((π/V)^2+π/V+1/4)*exp (V/2))*(δ^2*(8/159)) +
      (2*δ*D+2*δ^2*(Chebyshev.psi (exp V)+D/log 2)) ≤ δ*(2.008*L+4) := by
  let L := log X
  let V := 3*√L
  let δ := 4/5*L^2/X
  let D := 4/5+(11/10)*V^2/π^2
  let t := π/V
  obtain ⟨hV,hδ,_,_,hcap,hDe,hLhi⟩ := four_fifths_spectral_parameters hX hXX
  change 0 < V at hV
  change 0 < δ at hδ
  change δ ≤ 1/10^12 at hcap
  change δ*exp V ≤ 1/1000 at hDe
  change L ≤ 102 at hLhi
  change Chebyshev.psi (exp V) ≤ 1.1*exp V at hψ
  have hL : 42.8 ≤ L := PowerError.log_lower hX
  have hL0 : 0 ≤ L := by linarith
  have hV2 : V^2 = 9*L := by dsimp [V]; nlinarith only [sq_sqrt hL0]
  have hV1 : π ≤ V := by
    have hs := sqrt_nonneg L
    have hs2 := sq_sqrt hL0
    dsimp [V]
    nlinarith only [hs,hs2, hL, pi_lt_four, sq_nonneg (√L-2)]
  have ht0 : 0 ≤ t := div_nonneg pi_pos.le hV.le
  have ht1 : t ≤ 1 := (div_le_one hV).mpr hV1
  have ht2 : t^2 ≤ 1 := (pow_le_pow_left₀ ht0 ht1 2).trans_eq (by norm_num)
  have hπ2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.1415) pi_gt_d4.le 2
  have hD : 2*D ≤ 1.6+2.008*L := by
    dsimp only [D]
    rw [hV2]
    have hk : (11/10:ℝ)*9*2 ≤ 2.008*π^2 := by linarith only [hπ2]
    have hp := mul_le_mul_of_nonneg_right hk hL0
    have hs : 2*((11/10)*(9*L)/π^2) ≤ 2.008*L := by
      rw [mul_div_assoc',div_le_iff₀ (sq_pos_of_pos pi_pos)]
      linarith only [hp]
    linarith only [hs]
  have hD' : D ≤ 104 := by linarith only [hD,hLhi]
  have hlog : 0.5 ≤ log 2 := by linarith only [log_two_gt_d9]
  have hDlog : D / log 2 ≤ 208 := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hlog)).2
    linarith only [hD',hlog]
  have hψ' : δ * Chebyshev.psi (exp V) ≤ 1.1/1000 := by
    have h := mul_le_mul_of_nonneg_left hψ hδ.le
    linarith only [h,hDe]
  have hDe' : δ * exp (V/2) ≤ 1/1000 :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hδ.le).trans hDe
  have hC1 : δ*((440+t^2)/2) ≤ 221*δ := by
    simpa only [mul_comm δ _] using mul_le_mul_of_nonneg_right (by linarith only [ht2] : (440+t^2)/2 ≤ 221) hδ.le
  have hC2 := mul_le_mul_of_nonneg_right (by linarith only [ht1,ht2] : 4*(t^2+t+1/4) ≤ 9)
    (mul_nonneg hδ.le (exp_pos (V/2)).le)
  have hCd : 0 ≤ δ := hδ.le
  have hCδ : (((440+t^2)/2+4*(t^2+t+1/4)*exp (V/2))*δ)*(8/159) ≤ 1 := by
    linarith only [hC1,hC2,hcap,hDe']
  have hDδ := mul_le_mul_of_nonneg_left hDlog hδ.le
  have hE : 2*δ*(Chebyshev.psi (exp V)+D/log 2) ≤ 1 := by linarith only [hψ',hDδ,hcap]
  have h := add_le_add hCδ (add_le_add hD hE)
  change ((440+t^2)/2+4*(t^2+t+1/4)*exp (V/2))*(δ^2*(8/159)) +
    (2*δ*D+2*δ^2*(Chebyshev.psi (exp V)+D/log 2)) ≤ δ*(2.008*L+4)
  have h' := mul_le_mul_of_nonneg_left h hδ.le
  linarith only [h',hCd]

theorem cosineWindow_prime_square_bound
    (hRight : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) {V : ℝ} (hV : 0 < V) :
    ∑ n ∈ Finset.Icc 2 ⌊exp V⌋₊, ArithmeticFunction.vonMangoldt n ^ 2 / (n : ℝ) *
        cosineWindow V (log n) ≤ 4/5+(11/10)*V^2/π^2 := by
  simp only [cosineWindow_eq_vynohradov]
  apply MangoldtMoment.weighted_le hRight
    (Vynohradov.continuous_rad hV Vynohradov.continuous_kerProfile Vynohradov.kerProfile_one) hV.le
    (fun _ hx _ hy hxy => Vynohradov.W_antitone hV hx.1 hxy hy.2) (Vynohradov.W_nonneg hV)
  · change Vynohradov.W V 0 ≤ 1
    simp [Vynohradov.W,Vynohradov.kerProfile,hV.le]
  · refine le_of_eq (Eq.trans (intervalIntegral.integral_congr fun v hv => ?_) (cosineWindowWeight_first_moment hV))
    rw [uIcc_of_le hV.le] at hv
    change v * Vynohradov.W V v = _
    rw [Vynohradov.W_of_mem hV hv.1 hv.2]
    rfl

theorem four_fifths_window_spectral_log_bound
    (hRH : RiemannHypothesis) (hRight : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {X : ℝ} (hX : 4*10^18 ≤ X) (hXX : X ≤ 10^44) :
    let L := log X
    let V := 3*√L
    let δ := 4/5*L^2/X
    ∀ M : ℝ, (∑' ρ : {z : ℂ // Complex.riemannXi z = 0}, (analyticOrderNatAt Complex.riemannXi ρ : ℝ) *
      ‖intervalCoefficient δ ρ‖^2 * log (|ρ.val.im|/(2*π))) ≤ M →
      fullSpectralEnergy (Vynohradov.W V) δ ≤ ENNReal.ofReal (M+δ*(2.008*L+4)) := by
  let L := log X
  let V := 3*√L
  let δ := 4/5*L^2/X
  let D := 4/5+(11/10)*V^2/π^2
  dsimp only
  intro M hM
  obtain ⟨hV,hδ,hcap,hshort,_,_,_⟩ := four_fifths_spectral_parameters hX hXX
  have hs := cosineWindow_spectral_upper_of_tsum hRH hV hδ hcap hshort hM (cosineWindow_prime_square_bound hRight hV)
  have hψ := MangoldtMoment.psi_le hRight (exp_pos V).le
  have hnum := four_fifths_spectral_nonlog_bound hX hXX (by
    change Chebyshev.psi (exp V) ≤ 1.1 * exp V
    rw [show (1.1:ℝ) = 11/10 by norm_num]
    exact hψ)
  change ((440+(π/V)^2)/2+4*((π/V)^2+π/V+1/4)*exp (V/2))*(δ^2*(8/159)) +
      (2*δ*D+2*δ^2*(Chebyshev.psi (exp V)+D/log 2)) ≤ δ*(2.008*L+4) at hnum
  have heq : cosineWindow V = Vynohradov.W V := funext (cosineWindow_eq_vynohradov V)
  change fullSpectralEnergy (cosineWindow V) δ ≤ _ at hs
  change fullSpectralEnergy (Vynohradov.W V) δ ≤ _
  rw [←heq]
  exact hs.trans (ENNReal.ofReal_le_ofReal (by simpa only [add_assoc] using add_le_add_right hnum M))

end Conjectures.Goldbach.FourFifths

namespace Conjectures.Goldbach.FourFifths
open Real GoldbachEnergy

theorem represented_in_four_fifths_window (hRH : RiemannHypothesis)
    (hRight : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {X : ℝ} (hX : 4*10^18 ≤ X) (hXX : X ≤ 10^44) :
    ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + 4/5*log X^2 ∧ Represented n := by
  let L := log X
  let H := (4/5)*L^2
  let V := 3*√L
  let δ := H/X
  let f := log (π*H)
  let A := (L-f-0.23)^2
  let M := A+2.008*L+6.7
  let B := (4/5)*δ/(X*exp (-V))^5
  let E := PowerError.Eb L V δ
  obtain ⟨hl,hu⟩ := frozen_log_range hX hXX
  change 42 ≤ L at hl
  change L ≤ 101.32 at hu
  have hM : 0 < M := by dsimp [M,A]; linarith only [hl, sq_nonneg (L-f-0.23)]
  obtain ⟨_,hd,hcap,_,_,_,_⟩ := four_fifths_spectral_parameters hX hXX
  change 0 < δ at hd
  change δ ≤ 1/100 at hcap
  obtain ⟨hf,hlog⟩ := frozen_log_energy_normalized hX hXX
  have hzero := ((xiComplex_log_energy_bound hRH hd hcap).2).trans hlog
  have hzero' : (∑' z : {ρ : ℂ // Complex.riemannXi ρ = 0},
      (analyticOrderNatAt Complex.riemannXi z : ℝ)*‖intervalCoefficient δ z‖^2*
      log (|z.val.im|/(2*π))) ≤ δ*(A+2.59) := by
    simpa only [intervalCoefficient, Complex.sq_norm] using hzero
  have hspec := four_fifths_window_spectral_log_bound hRH hRight hX hXX _ hzero'
  have hnorm : fullSpectralEnergy (Vynohradov.W V) δ ≤ ENNReal.ofReal (δ*M) := by
    apply hspec.trans
    apply ENNReal.ofReal_le_ofReal
    change δ*(A+2.59)+δ*(2.008*L+4) ≤ δ*M
    dsimp only [M]; nlinarith only [hd.le]
  have henergy := four_fifths_reflected_normalized hRH hX hM hnorm
  obtain ⟨hsmall,hlarge⟩ := scalar_power_error_radii hX hXX
  have hf' : 0 ≤ L-log (π*(4/5)*L^2)-0.23 := by
    simpa only [mul_assoc] using hf
  have hM' : M ≤ (L-log (π*(4/5)*L^2)-0.23)^2+2.008*L+6.7 := by
    dsimp only [M,A,f,H]; rw [mul_assoc]
  have hscalar := four_fifths_scalar_comparison (M := M) (R := √E+√B) hl hu
    (add_nonneg (sqrt_nonneg E) (sqrt_nonneg B)) hsmall hlarge hf' hM'
  exact exists_of_reflected_energy_upper hX hXX hRH
    (henergy.trans_lt (hscalar.trans_le (normalizedCoverLower_simple hX hXX)))

end Conjectures.Goldbach.FourFifths

theorem Conjectures.Goldbach.ShortIntervalFourFifthsGrh :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ X : ℝ, 4 * 10 ^ 18 ≤ X → X ≤ 10 ^ 44 →
      ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + 4 / 5 * Real.log X ^ 2 ∧
        Even n ∧ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
  intro hGRH X hX hXX
  apply Conjectures.Goldbach.FourFifths.represented_in_four_fifths_window
    (Conjectures.Goldbach.FourFifths.rh_of_right_half_plane hGRH) _ hX hXX
  intro s hs hs1
  simpa only [DirichletCharacter.LFunction_modOne_eq] using
    hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
end
