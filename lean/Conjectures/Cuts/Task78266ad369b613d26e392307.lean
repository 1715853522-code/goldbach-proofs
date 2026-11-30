import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184

namespace Task78266ad3Impl
noncomputable section

open Finset Real Filter Topology MeasureTheory Asymptotics
open scoped Interval
open Mertens

private lemma rh_nonvanishing (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1 hz
  have hntriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
      norm_num
    linarith
  have hhalf := hRH s hz hntriv hs1
  linarith

private lemma exp_43_lt_ten19 : Real.exp 43 < (10 : ℝ) ^ (19 : ℕ) := by
  have h1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : Real.exp 43 = (Real.exp 1) ^ 43 := by
    simp [← Real.exp_nat_mul]
  rw [hpow]
  have h43 : (Real.exp 1) ^ 43 < (2.7183 : ℝ) ^ 43 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  exact h43.trans_le (by norm_num)

private lemma log_ten19_gt_43 : (43 : ℝ) < Real.log ((10 : ℝ) ^ (19 : ℕ)) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  exact exp_43_lt_ten19

private lemma exp_43_ge : (4.7089e18 : ℝ) ≤ Real.exp 43 := by
  have h1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : Real.exp 43 = (Real.exp 1) ^ 43 := by
    simp [← Real.exp_nat_mul]
  rw [hpow]
  have h43 : (2.71828 : ℝ) ^ 43 < (Real.exp 1) ^ 43 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h43.le

private lemma exp_43_half_ge : (2.17e9 : ℝ) ≤ Real.exp (43 / 2) := by
  have hsq : (2.17e9 : ℝ) ^ 2 ≤ (Real.exp (43 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact le_trans (by norm_num) exp_43_ge
  nlinarith [Real.exp_pos (43 / 2)]

private lemma antitone_pow_mul_exp_neg (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα : 0 < α) :
    AntitoneOn (fun u : ℝ => u ^ k * Real.exp (-α * u)) (Set.Ici ((k : ℝ) / α)) := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x ^ k * Real.exp (-α * x))
      ((k : ℝ) * u ^ (k - 1) * Real.exp (-α * u) + u ^ k * (Real.exp (-α * u) * (-α))) u := by
    intro u
    have hp := hasDerivAt_pow k u
    have hlin : HasDerivAt (fun x : ℝ => -α * x) (-α) u := by
      simpa using (hasDerivAt_id u).const_mul (-α)
    have he := (Real.hasDerivAt_exp (-α * u)).comp u hlin
    exact hp.mul he
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · fun_prop
  · intro u _
    exact (hderiv u).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    rw [(hderiv u).deriv]
    have hk_lt : (k : ℝ) < u * α := (div_lt_iff₀ hα).mp hu
    have hu_nn : 0 ≤ u := by
      have h0 : 0 ≤ (k : ℝ) / α := div_nonneg (Nat.cast_nonneg k) hα.le
      exact h0.trans hu.le
    have hfac : (k : ℝ) * u ^ (k - 1) * Real.exp (-α * u) + u ^ k * (Real.exp (-α * u) * (-α))
        = u ^ (k - 1) * ((k : ℝ) - α * u) * Real.exp (-α * u) := by
      cases k with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    rw [hfac]
    have hpow_nn : 0 ≤ u ^ (k - 1) := pow_nonneg hu_nn _
    have hsub_np : (k : ℝ) - α * u ≤ 0 := by linarith
    have hexp_nn : 0 ≤ Real.exp (-α * u) := (Real.exp_pos _).le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpow_nn hsub_np) hexp_nn

private lemma theta_error_sqrt_ge_ten19 (hRH : RiemannHypothesis) :
    ∀ t : ℝ, (10 : ℝ) ^ (19 : ℕ) ≤ t →
      |Chebyshev.theta t - t| ≤ (1 / 20 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
  intro t ht
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have ht2 : (2 : ℝ) ≤ t := le_trans (by norm_num) ht
  have ht73 : (73.2 : ℝ) ≤ t := le_trans (by norm_num) ht
  set u : ℝ := Real.log t
  have hu43 : (43 : ℝ) ≤ u :=
    le_trans log_ten19_gt_43.le (Real.log_le_log (by positivity) ht)
  have hu_pos : 0 < u := by linarith
  have hsqrt_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hpsi := Conjectures.Goldbach.RhSchoenfeldPsi (rh_nonvanishing hRH) t ht73
  have hdiff := Conjectures.Goldbach.ExplicitPsiSubTheta t ht2
  dsimp only at hdiff
  have htheta_eq : (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) = Chebyshev.theta t := by
    have hrng : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by
      ext n
      simp [Nat.succ_le_iff]
    rw [Chebyshev.theta, hrng]
  rw [htheta_eq] at hdiff
  have hpsi_bounds := abs_le.mp hpsi
  have hpi : (24 : ℝ) < 8 * Real.pi := by linarith [Real.pi_gt_three]
  have hterm1 : Real.sqrt t * u ^ 2 / (8 * Real.pi) ≤ (1 / 24 : ℝ) * Real.sqrt t * u ^ 2 := by
    have hinv : 1 / (8 * Real.pi) ≤ 1 / 24 :=
      one_div_le_one_div_of_le (by norm_num) hpi.le
    calc Real.sqrt t * u ^ 2 / (8 * Real.pi)
        = (1 / (8 * Real.pi)) * (Real.sqrt t * u ^ 2) := by ring
      _ ≤ (1 / 24 : ℝ) * (Real.sqrt t * u ^ 2) :=
          mul_le_mul_of_nonneg_right hinv (mul_nonneg hsqrt_nn (sq_nonneg u))
      _ = (1 / 24 : ℝ) * Real.sqrt t * u ^ 2 := by ring
  have hterm2 : Real.log 4 * Real.sqrt t ≤ (1 / 500 : ℝ) * Real.sqrt t * u ^ 2 := by
    have hlog4_le : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hu2 : (1500 : ℝ) ≤ u ^ 2 := by
      have : (43 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu43 2
      linarith
    have hmul : Real.log 4 ≤ (1 / 500 : ℝ) * u ^ 2 := by linarith
    calc Real.log 4 * Real.sqrt t
        ≤ ((1 / 500 : ℝ) * u ^ 2) * Real.sqrt t := mul_le_mul_of_nonneg_right hmul hsqrt_nn
      _ = (1 / 500 : ℝ) * Real.sqrt t * u ^ 2 := by ring
  have hcbrt_le_sqrt : (1000 : ℝ) * t ^ (1 / 3 : ℝ) ≤ Real.sqrt t := by
    have hnonneg : 0 ≤ (1000 : ℝ) * t ^ (1 / 3 : ℝ) := by positivity
    have h6 : ((1000 : ℝ) * t ^ (1 / 3 : ℝ)) ^ 6 ≤ (Real.sqrt t) ^ 6 := by
      have hL : ((1000 : ℝ) * t ^ (1 / 3 : ℝ)) ^ 6 = (10 : ℝ) ^ (18 : ℕ) * t ^ 2 := by
        have hp : (t ^ (1 / 3 : ℝ)) ^ 6 = t ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
          norm_num
        calc ((1000 : ℝ) * t ^ (1 / 3 : ℝ)) ^ 6
            = (1000 : ℝ) ^ 6 * (t ^ (1 / 3 : ℝ)) ^ 6 := by ring
          _ = (10 : ℝ) ^ (18 : ℕ) * t ^ 2 := by rw [hp]; norm_num
      have hR : (Real.sqrt t) ^ 6 = t ^ 3 := by
        calc (Real.sqrt t) ^ 6
            = ((Real.sqrt t) ^ 2) ^ 3 := by ring
          _ = t ^ 3 := by rw [Real.sq_sqrt ht_pos.le]
      rw [hL, hR]
      have ht18 : (10 : ℝ) ^ (18 : ℕ) ≤ t := le_trans (by norm_num) ht
      have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    by_contra hlt
    push Not at hlt
    have h6' : (Real.sqrt t) ^ 6 < ((1000 : ℝ) * t ^ (1 / 3 : ℝ)) ^ 6 :=
      pow_lt_pow_left₀ hlt hsqrt_nn (by norm_num)
    linarith
  have hterm3 : 2 * t ^ (1 / 3 : ℝ) * u ≤ (1 / 500 : ℝ) * Real.sqrt t * u ^ 2 := by
    have h1 : 2 * t ^ (1 / 3 : ℝ) ≤ (1 / 500 : ℝ) * Real.sqrt t := by linarith
    have h2 : 2 * t ^ (1 / 3 : ℝ) * u ≤ ((1 / 500 : ℝ) * Real.sqrt t) * u :=
      mul_le_mul_of_nonneg_right h1 hu_pos.le
    have h3 : ((1 / 500 : ℝ) * Real.sqrt t) * u ≤ ((1 / 500 : ℝ) * Real.sqrt t) * u ^ 2 := by
      have hu_le_u2 : u ≤ u ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hu_le_u2 (by positivity)
    linarith [h2.trans h3]
  have hsum : (1 / 24 : ℝ) * Real.sqrt t * u ^ 2 +
      ((1 / 500 : ℝ) * Real.sqrt t * u ^ 2 + (1 / 500 : ℝ) * Real.sqrt t * u ^ 2) ≤
      (1 / 20 : ℝ) * Real.sqrt t * u ^ 2 := by
    have hnn : 0 ≤ Real.sqrt t * u ^ 2 := mul_nonneg hsqrt_nn (sq_nonneg u)
    nlinarith
  have hdiff_nonneg : 0 ≤ Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * u := by positivity
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hpsi_bounds.1, hdiff.2, hterm1, hterm2, hterm3, hsum]
  · linarith only [hpsi_bounds.2, hdiff.1, hterm1, hterm2, hterm3, hsum, hdiff_nonneg]

private lemma mertens_E2p_bound (hRH : RiemannHypothesis) :
    ∀ a : ℝ, (10 : ℝ) ^ (19 : ℕ) ≤ a →
      |E₂p a| ≤ (1 / 20 : ℝ) * (3 * Real.log a + 6) / Real.sqrt a := by
  intro a ha
  have ha2 : 2 ≤ a := le_trans (by norm_num) ha
  have hl : 1 ≤ Real.log a :=
    le_trans (by norm_num) (le_trans log_ten19_gt_43.le (Real.log_le_log (by positivity) ha))
  have hlim : Tendsto E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂p.bound'
  have hlim' := (hlim.sub_const (E₂p a)).abs
  rw [zero_sub, abs_neg] at hlim'
  apply le_of_tendsto hlim'
  filter_upwards [eventually_ge_atTop a] with b hab
  let E : ℝ → ℝ := fun t => (1 / 20 : ℝ) * Real.sqrt t * (Real.log t) ^ 2
  have pos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t ∧ 0 < Real.log t ∧ 1 ≤ Real.log t := by
    have h := hl.trans (Real.log_le_log (by linarith) ht.1)
    exact ⟨by linarith [ht.1], by linarith, h⟩
  have hE : ContinuousOn E (Set.Icc a b) := by
    intro t ht
    obtain ⟨hp, _, _⟩ := pos t ht
    exact ((continuousAt_const.mul (continuous_sqrt.continuousAt)).mul
      ((continuousAt_log hp.ne').pow 2)).continuousWithinAt
  have hinc := Conjectures.Goldbach.MertensAbelBridge a b E ha2 hab hE (fun t ht => by
    have eq : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by
      ext p
      simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
    simpa only [Chebyshev.theta, eq] using theta_error_sqrt_ge_ten19 hRH t (ha.trans ht.1))
  let F : ℝ → ℝ := fun t => E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
  let G : ℝ → ℝ := fun t => -(1 / 20 : ℝ) * (2 * Real.log t + 6) / Real.sqrt t
  have hint : IntervalIntegrable F volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    obtain ⟨hp, hL, _⟩ := pos t ht
    exact (((hE t ht).mul ((continuousAt_log hp.ne').add_const 1).continuousWithinAt).div
      (((continuousAt_id.pow 2).mul ((continuousAt_log hp.ne').pow 2)).continuousWithinAt)
      (mul_ne_zero (pow_ne_zero 2 hp.ne') (pow_ne_zero 2 hL.ne')))
  have hder (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt G (F t) t := by
    rw [Set.uIcc_of_le hab] at ht
    obtain ⟨hp, hL, _⟩ := pos t ht
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr hp
    have hlog := Real.hasDerivAt_log hp.ne'
    have hnum : HasDerivAt (fun x : ℝ => -(1 / 20 : ℝ) * (2 * Real.log x + 6))
        (-(1 / 20 : ℝ) * (2 * t⁻¹)) t := by
      have h1 := ((hlog.const_mul 2).add_const 6).const_mul (-(1 / 20 : ℝ))
      exact h1
    have hden : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t :=
      Real.hasDerivAt_sqrt hp.ne'
    have hdiv := hnum.div hden hsqrt_pos.ne'
    convert hdiv using 1
    dsimp [F, E]
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt hp.le
    field_simp [hp.ne', hL.ne', hsqrt_pos.ne']
    rw [show Real.sqrt t ^ 4 = (Real.sqrt t ^ 2) ^ 2 by ring, hsq]
    ring
  have hi : (∫ t in a..b, F t) = G b - G a := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  have he (t : ℝ) (ht : t ∈ Set.Icc a b) : E t / (t * Real.log t) = (1 / 20 : ℝ) * Real.log t / Real.sqrt t := by
    obtain ⟨hp, hL, _⟩ := pos t ht
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr hp
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt hp.le
    dsimp [E]
    field_simp [hp.ne', hL.ne', hsqrt_pos.ne']
    nlinarith [hsq]
  have hsum : (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) =
      MertensLowerTransfer.primeSum b - MertensLowerTransfer.primeSum a := by
    unfold MertensLowerTransfer.primeSum
    have eq : (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime =
        (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
    have hdis := (Finset.Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
      (Finset.filter_subset Nat.Prime (Finset.Ioc 0 ⌊a⌋₊))
      (Finset.filter_subset Nat.Prime (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊))
    rw [eq, Finset.sum_union hdis]
    ring
  change _ ≤ E b / (b * Real.log b) + E a / (a * Real.log a) + (∫ t in a..b, F t) at hinc
  rw [hi, he a ⟨le_rfl, hab⟩, he b ⟨hab, le_rfl⟩, hsum] at hinc
  change |E₂p b - E₂p a| ≤ _
  have hid : E₂p b - E₂p a = (MertensLowerTransfer.primeSum b - MertensLowerTransfer.primeSum a) -
      (Real.log (Real.log b) - Real.log (Real.log a)) := by
    unfold E₂p MertensLowerTransfer.primeSum
    ring
  rw [hid]
  apply hinc.trans
  dsimp [G]
  obtain ⟨hb_pos, hLb, _⟩ := pos b ⟨hab, le_rfl⟩
  obtain ⟨ha_pos, hLa, _⟩ := pos a ⟨le_rfl, hab⟩
  have hsqrt_b : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hright_np : (1 / 20 : ℝ) * Real.log b / Real.sqrt b +
      -(1 / 20 : ℝ) * (2 * Real.log b + 6) / Real.sqrt b ≤ 0 := by
    have heq : (1 / 20 : ℝ) * Real.log b / Real.sqrt b +
        -(1 / 20 : ℝ) * (2 * Real.log b + 6) / Real.sqrt b =
        -((1 / 20 : ℝ) * (Real.log b + 6) / Real.sqrt b) := by ring
    rw [heq]
    have hpos_val : 0 ≤ (1 / 20 : ℝ) * (Real.log b + 6) / Real.sqrt b := by positivity
    linarith
  have hleft_eq : (1 / 20 : ℝ) * Real.log a / Real.sqrt a -
      -(1 / 20 : ℝ) * (2 * Real.log a + 6) / Real.sqrt a =
      (1 / 20 : ℝ) * (3 * Real.log a + 6) / Real.sqrt a := by ring
  linarith

theorem main_of_rh (hRH : RiemannHypothesis) :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1);
    ∀ (x2 : ℕ), (10 : ℕ) ^ (19 : ℕ) ≤ x2 →
      ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤
        Real.log (Real.log ↑x2) + x1 + (1 : ℝ) / ((20 : ℝ) * Real.log ↑x2 ^ (3 : ℕ)) +
          (3 : ℝ) / ((16 : ℝ) * Real.log ↑x2 ^ (4 : ℕ)) := by
  dsimp only
  intro x2 hx2
  set a : ℝ := (x2 : ℝ)
  have ha : (10 : ℝ) ^ (19 : ℕ) ≤ a := by
    have ha' : ((10 ^ 19 : ℕ) : ℝ) ≤ (x2 : ℝ) := Nat.cast_le.mpr hx2
    push_cast at ha'
    linarith [show (10 : ℝ) ^ (19 : ℕ) = 10000000000000000000 by norm_num]
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha
  set u : ℝ := Real.log a
  have hu43 : (43 : ℝ) ≤ u :=
    le_trans log_ten19_gt_43.le (Real.log_le_log (by positivity) ha)
  have hu_pos : 0 < u := by linarith
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hexp_u : Real.exp u = a := Real.exp_log ha_pos
  have hsqrt_u : Real.sqrt a = Real.exp (u / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha_pos]
    congr 1
    ring
  have hexp43_inv : Real.exp (-(1 / 2 : ℝ) * 43) ≤ 1 / 2.17e9 := by
    have hneg : -(1 / 2 : ℝ) * 43 = -(43 / 2) := by ring
    rw [hneg, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) exp_43_half_ge
  have hb4 : u ^ 4 * Real.exp (-(1 / 2 : ℝ) * u) ≤ 43 ^ 4 * Real.exp (-(1 / 2 : ℝ) * 43) :=
    antitone_pow_mul_exp_neg 4 (by norm_num) (1 / 2) (by norm_num)
      (show ((4 : ℕ) : ℝ) / (1 / 2) ≤ 43 by norm_num)
      (show ((4 : ℕ) : ℝ) / (1 / 2) ≤ u by linarith) hu43
  have hb3 : u ^ 3 * Real.exp (-(1 / 2 : ℝ) * u) ≤ 43 ^ 3 * Real.exp (-(1 / 2 : ℝ) * 43) :=
    antitone_pow_mul_exp_neg 3 (by norm_num) (1 / 2) (by norm_num)
      (show ((3 : ℕ) : ℝ) / (1 / 2) ≤ 43 by norm_num)
      (show ((3 : ℕ) : ℝ) / (1 / 2) ≤ u by linarith) hu43
  have hu4_val : u ^ 4 * Real.exp (-(1 / 2 : ℝ) * u) ≤ 0.002 := by
    calc u ^ 4 * Real.exp (-(1 / 2 : ℝ) * u)
        ≤ 43 ^ 4 * Real.exp (-(1 / 2 : ℝ) * 43) := hb4
      _ ≤ 43 ^ 4 * (1 / 2.17e9) := by gcongr
      _ ≤ 0.002 := by norm_num
  have hu3_val : u ^ 3 * Real.exp (-(1 / 2 : ℝ) * u) ≤ 0.0001 := by
    calc u ^ 3 * Real.exp (-(1 / 2 : ℝ) * u)
        ≤ 43 ^ 3 * Real.exp (-(1 / 2 : ℝ) * 43) := hb3
      _ ≤ 43 ^ 3 * (1 / 2.17e9) := by gcongr
      _ ≤ 0.0001 := by norm_num
  have hpoly : (3 * u + 6) * u ^ 3 ≤ Real.sqrt a := by
    have hsum_u : (3 * u ^ 4 + 6 * u ^ 3) * Real.exp (-(1 / 2 : ℝ) * u) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hu4_val (by norm_num : (0 : ℝ) ≤ 3)
      have h2 := mul_le_mul_of_nonneg_left hu3_val (by norm_num : (0 : ℝ) ≤ 6)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsum_u hsqrt_pos.le
    have hcancel : Real.exp (-(1 / 2 : ℝ) * u) * Real.sqrt a = 1 := by
      rw [hsqrt_u, ← Real.exp_add]
      have h0 : -(1 / 2 : ℝ) * u + u / 2 = 0 := by ring
      rw [h0, Real.exp_zero]
    have hlhs : ((3 * u ^ 4 + 6 * u ^ 3) * Real.exp (-(1 / 2 : ℝ) * u)) * Real.sqrt a =
        (3 * u + 6) * u ^ 3 := by
      calc ((3 * u ^ 4 + 6 * u ^ 3) * Real.exp (-(1 / 2 : ℝ) * u)) * Real.sqrt a
          = (3 * u ^ 4 + 6 * u ^ 3) * (Real.exp (-(1 / 2 : ℝ) * u) * Real.sqrt a) := by ring
        _ = (3 * u ^ 4 + 6 * u ^ 3) * 1 := by rw [hcancel]
        _ = (3 * u + 6) * u ^ 3 := by ring
    linarith [hmul]
  have herr_bnd : (1 / 20 : ℝ) * (3 * u + 6) / Real.sqrt a ≤ (1 : ℝ) / ((20 : ℝ) * u ^ (3 : ℕ)) := by
    rw [div_le_div_iff₀ hsqrt_pos (by positivity)]
    nlinarith
  have hE2p := (abs_le.mp (mertens_E2p_bound hRH a ha)).2
  have hM_eq : MertensLowerTransfer.mertensConstant = M := MertensLowerTransfer.constant_eq
  have hset : (Finset.range (x2 + 1)).filter Nat.Prime = (Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime := by
    have hfl : ⌊a⌋₊ = x2 := Nat.floor_natCast x2
    rw [hfl]
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hp_le, hp⟩
      exact ⟨⟨hp.pos, hp_le⟩, hp⟩
    · rintro ⟨⟨_, hp_le⟩, hp⟩
      exact ⟨hp_le, hp⟩
  have hprimeSum : (∑ x4 ∈ Finset.range (x2 + 1) with Nat.Prime x4, (1 : ℝ) / ↑x4) =
      MertensLowerTransfer.primeSum a := by
    rw [MertensLowerTransfer.primeSum, hset]
  change MertensLowerTransfer.primeSum a - Real.log (Real.log a) - M ≤ _ at hE2p
  have htail_nn : (0 : ℝ) ≤ (3 : ℝ) / ((16 : ℝ) * u ^ (4 : ℕ)) := by positivity
  have hm_unfold : MertensLowerTransfer.mertensConstant =
      Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1) := rfl
  rw [hprimeSum]
  linarith only [hE2p, herr_bnd, hM_eq, htail_nn, hm_unfold]

end
end Task78266ad3Impl

theorem Conjectures.Cuts.Task78266ad369b613d26e392307 : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (19 : ℕ) ≤ x2 → ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log ↑x2) + x1 + (1 : ℝ) / ((20 : ℝ) * Real.log ↑x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log ↑x2 ^ (4 : ℕ)) := by
  exact Task78266ad3Impl.main_of_rh riemannHypothesis
