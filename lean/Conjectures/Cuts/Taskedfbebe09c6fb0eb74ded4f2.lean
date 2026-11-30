import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Cuts.Task6a8e353356cd9be8910d6a57

section MertensTail17BothAux

open Finset Real Filter Topology MeasureTheory Asymptotics
open scoped Interval
open GoldbachMertensSource

namespace MertensTail17BothAux

private theorem zeta_ne_zero_right :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1
  simpa only [DirichletCharacter.LFunction_modOne_eq] using
    LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)

theorem log_ge_35 {t : ℝ} (ht : (10 : ℝ) ^ (17 : ℕ) ≤ t) : (35 : ℝ) ≤ Real.log t := by
  have hpow : (2 : ℝ) ^ (54 : ℕ) ≤ t := by
    have h1 : (2 : ℝ) ^ (54 : ℕ) ≤ (10 : ℝ) ^ (17 : ℕ) := by norm_num
    linarith
  have hlog : Real.log ((2 : ℝ) ^ (54 : ℕ)) ≤ Real.log t :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith [Real.log_two_gt_d9]

private theorem theta_err_bound {t : ℝ} (ht : (10 : ℝ) ^ (17 : ℕ) ≤ t) :
    |Chebyshev.theta t - t| ≤ (1 / 20 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
  have ht73 : (73.2 : ℝ) ≤ t := by
    have : (73.2 : ℝ) ≤ (10 : ℝ) ^ (17 : ℕ) := by norm_num
    linarith
  have ht2 : (2 : ℝ) ≤ t := by linarith
  have htpos : (0 : ℝ) < t := by linarith
  have hpsi_raw := Conjectures.Goldbach.RhSchoenfeldPsi zeta_ne_zero_right t ht73
  have hdiff_raw := Conjectures.Goldbach.ExplicitPsiSubTheta t ht2
  have hIoc : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hpsi : |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) := by
    simpa only [Chebyshev.psi, hIoc] using hpsi_raw
  have hdiff : 0 ≤ Chebyshev.psi t - Chebyshev.theta t ∧
      Chebyshev.psi t - Chebyshev.theta t ≤ Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t := by
    simpa only [Chebyshev.psi, Chebyshev.theta, hIoc] using hdiff_raw
  have htri : |Chebyshev.theta t - t| ≤ |Chebyshev.psi t - t| + (Chebyshev.psi t - Chebyshev.theta t) := by
    have heq : Chebyshev.theta t - t = (Chebyshev.psi t - t) - (Chebyshev.psi t - Chebyshev.theta t) := by ring
    rw [heq]
    calc
      |(Chebyshev.psi t - t) - (Chebyshev.psi t - Chebyshev.theta t)|
        ≤ |Chebyshev.psi t - t| + |Chebyshev.psi t - Chebyshev.theta t| := abs_sub _ _
      _ = |Chebyshev.psi t - t| + (Chebyshev.psi t - Chebyshev.theta t) := by
          rw [abs_of_nonneg hdiff.1]
  have hlog35 : (35 : ℝ) ≤ Real.log t := log_ge_35 ht
  have hsqrt_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hlog_nn : 0 ≤ Real.log t := by linarith
  have hterm1 : Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) ≤
      (4 / 100 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
    have hpi : (25 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_d2]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi)]
    have hnn : 0 ≤ Real.sqrt t * (Real.log t) ^ 2 := by positivity
    nlinarith only [hpi, hnn]
  have hterm2 : Real.log 4 * Real.sqrt t ≤ (5 / 1000 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
    have hlog4 : Real.log 4 < (2 : ℝ) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have hsq : (2 : ℝ) ≤ (5 / 1000 : ℝ) * (Real.log t) ^ 2 := by nlinarith only [hlog35]
    nlinarith only [hlog4, hsq, hsqrt_nn]
  have hterm3 : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ (5 / 1000 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by
    have h6 : (512 : ℝ) ≤ t ^ (1 / 6 : ℝ) := by
      have hpow : (512 : ℝ) ^ (6 : ℝ) ≤ t := by
        have h1 : (512 : ℝ) ^ (6 : ℝ) ≤ (10 : ℝ) ^ (17 : ℕ) := by norm_num
        linarith
      have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_mul (by positivity)] at hr
      norm_num at hr
      exact hr
    have hsplit : t ^ (1 / 3 : ℝ) * t ^ (1 / 6 : ℝ) = Real.sqrt t := by
      rw [← Real.rpow_add htpos, Real.sqrt_eq_rpow]
      norm_num
    have hprod : (2 : ℝ) ≤ (5 / 1000 : ℝ) * t ^ (1 / 6 : ℝ) * Real.log t := by
      nlinarith only [h6, hlog35]
    have hmul := mul_le_mul_of_nonneg_right hprod (show 0 ≤ t ^ (1 / 3 : ℝ) * Real.log t by positivity)
    calc
      2 * t ^ (1 / 3 : ℝ) * Real.log t
        = 2 * (t ^ (1 / 3 : ℝ) * Real.log t) := by ring
      _ ≤ (5 / 1000 : ℝ) * t ^ (1 / 6 : ℝ) * Real.log t * (t ^ (1 / 3 : ℝ) * Real.log t) := hmul
      _ = (5 / 1000 : ℝ) * (t ^ (1 / 3 : ℝ) * t ^ (1 / 6 : ℝ)) * (Real.log t) ^ 2 := by ring
      _ = (5 / 1000 : ℝ) * Real.sqrt t * (Real.log t) ^ 2 := by rw [hsplit]
  linarith only [htri, hpsi, hdiff.2, hterm1, hterm2, hterm3]

theorem abel_sqrt_bound {a : ℝ} (ha17 : (10 : ℝ) ^ (17 : ℕ) ≤ a) :
    |E₂p a| ≤ (3 * Real.log a + 6) / (20 * Real.sqrt a) := by
  have ha2 : (2 : ℝ) ≤ a := by
    have : (2 : ℝ) ≤ (10 : ℝ) ^ (17 : ℕ) := by norm_num
    linarith
  have hlog_a : (35 : ℝ) ≤ Real.log a := log_ge_35 ha17
  have hlim : Tendsto E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp E₂p.bound'
  have hlim' := (hlim.sub_const (E₂p a)).abs
  rw [zero_sub, abs_neg] at hlim'
  apply le_of_tendsto hlim'
  filter_upwards [eventually_ge_atTop a] with b hab
  let E : ℝ → ℝ := fun t => (1 / 20 : ℝ) * Real.sqrt t * (Real.log t) ^ 2
  have pos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t ∧ 0 < Real.log t ∧ 0 < Real.sqrt t := by
    have ht17 : (10 : ℝ) ^ (17 : ℕ) ≤ t := ha17.trans ht.1
    have ht0 : 0 < t := by linarith [ha2, ht.1]
    exact ⟨ht0, by linarith [log_ge_35 ht17], Real.sqrt_pos.mpr ht0⟩
  have hE : ContinuousOn E (Set.Icc a b) := by
    intro t ht
    obtain ⟨hp, _, _⟩ := pos t ht
    unfold E
    exact (((continuousAt_const.mul (Real.continuous_sqrt.continuousAt)).mul
      ((Real.continuousAt_log hp.ne').pow 2))).continuousWithinAt
  have hinc := Conjectures.Goldbach.MertensAbelBridge a b E ha2 hab hE (fun t ht => by
    have eq : Ioc 0 ⌊t⌋₊ = Icc 1 ⌊t⌋₊ := by
      ext p
      simp only [mem_Ioc, mem_Icc]
      omega
    simpa only [Chebyshev.theta, eq] using theta_err_bound (ha17.trans ht.1))
  let F : ℝ → ℝ := fun t => E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
  let G : ℝ → ℝ := fun t => -(1 / 10 : ℝ) * ((Real.log t + 3) / Real.sqrt t)
  have hint : IntervalIntegrable F volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    obtain ⟨hp, hL, _⟩ := pos t ht
    exact (((hE t ht).mul ((Real.continuousAt_log hp.ne').add_const 1).continuousWithinAt).div
      (((continuousAt_id.pow 2).mul ((Real.continuousAt_log hp.ne').pow 2)).continuousWithinAt)
      (mul_ne_zero (pow_ne_zero 2 hp.ne') (pow_ne_zero 2 hL.ne')))
  have hder (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt G (F t) t := by
    rw [Set.uIcc_of_le hab] at ht
    obtain ⟨hp, hL, hS⟩ := pos t ht
    have hlog := Real.hasDerivAt_log hp.ne'
    have hsqrt := Real.hasDerivAt_sqrt hp.ne'
    have hnum : HasDerivAt (fun y => Real.log y + 3) t⁻¹ t := by
      simpa using hlog.add_const (3 : ℝ)
    have hq := hnum.div hsqrt hS.ne'
    have hG := hq.const_mul (-(1 / 10 : ℝ))
    convert hG using 1
    dsimp [F, E]
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt hp.le
    have hsq4 : Real.sqrt t ^ 4 = t ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    field_simp [hp.ne', hL.ne', hS.ne']
    rw [hsq, hsq4]
    ring
  have hi : (∫ t in a..b, F t) = G b - G a := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  have he (t : ℝ) (ht : t ∈ Set.Icc a b) : E t / (t * Real.log t) = Real.log t / (20 * Real.sqrt t) := by
    obtain ⟨hp, hL, hS⟩ := pos t ht
    dsimp [E]
    have hsq' : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt hp.le
    field_simp [hp.ne', hL.ne', hS.ne']
    nlinarith only [hsq']
  have hsum : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) =
      ExplicitReciprocalTail.primeSum b - ExplicitReciprocalTail.primeSum a := by
    unfold ExplicitReciprocalTail.primeSum
    have eq : (Ioc 0 ⌊b⌋₊).filter Nat.Prime =
        (Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
    have hdis := (Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
      (filter_subset Nat.Prime (Ioc 0 ⌊a⌋₊)) (filter_subset Nat.Prime (Ioc ⌊a⌋₊ ⌊b⌋₊))
    rw [eq, sum_union hdis]
    ring
  change _ ≤ E b / (b * Real.log b) + E a / (a * Real.log a) + (∫ t in a..b, F t) at hinc
  rw [hi, he a ⟨le_rfl, hab⟩, he b ⟨hab, le_rfl⟩, hsum] at hinc
  change |E₂p b - E₂p a| ≤ _
  have hid : E₂p b - E₂p a =
      (ExplicitReciprocalTail.primeSum b - ExplicitReciprocalTail.primeSum a) -
      (Real.log (Real.log b) - Real.log (Real.log a)) := by
    unfold E₂p ExplicitReciprocalTail.primeSum
    ring
  rw [hid]
  apply hinc.trans
  dsimp [G]
  obtain ⟨_, hLb, hSb⟩ := pos b ⟨hab, le_rfl⟩
  obtain ⟨_, _, hSa⟩ := pos a ⟨le_rfl, hab⟩
  have hb_neg : Real.log b / (20 * Real.sqrt b) + -(1 / 10 : ℝ) * ((Real.log b + 3) / Real.sqrt b) ≤ 0 := by
    have : Real.log b / (20 * Real.sqrt b) + -(1 / 10 : ℝ) * ((Real.log b + 3) / Real.sqrt b) =
        -((Real.log b + 6) / (20 * Real.sqrt b)) := by
      field_simp [hSb.ne']
      ring
    rw [this]
    exact neg_nonpos.mpr (by positivity)
  have ha_eq : Real.log a / (20 * Real.sqrt a) - -(1 / 10 : ℝ) * ((Real.log a + 3) / Real.sqrt a) =
      (3 * Real.log a + 6) / (20 * Real.sqrt a) := by
    field_simp [hSa.ne']
    ring
  linarith only [hb_neg, ha_eq]

theorem err_le_target {a : ℝ} (ha17 : (10 : ℝ) ^ (17 : ℕ) ≤ a) :
    (3 * Real.log a + 6) / (20 * Real.sqrt a) + 1 / a ≤ 2964e-9 / Real.log a := by
  have ha_pos : (0 : ℝ) < a := by
    have : (0 : ℝ) < (10 : ℝ) ^ (17 : ℕ) := by positivity
    linarith
  have hlog35 : (35 : ℝ) ≤ Real.log a := log_ge_35 ha17
  have hlog_pos : (0 : ℝ) < Real.log a := by linarith
  have hsqrt_pos : (0 : ℝ) < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hlog17 : Real.log ((10 : ℝ) ^ (17 : ℕ)) ≤ 40 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.718 : ℝ) ^ (40 : ℕ) ≤ (Real.exp 1) ^ (40 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) he 40
    have hexp40 : (Real.exp 1) ^ (40 : ℕ) = Real.exp 40 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hnum : (10 : ℝ) ^ (17 : ℕ) ≤ (2.718 : ℝ) ^ (40 : ℕ) := by norm_num
    linarith
  let c : ℝ := (10 : ℝ) ^ (17 : ℕ)
  have hc_pos : (0 : ℝ) < c := by unfold c; positivity
  let s : ℝ := (a / c) ^ (1 / 4 : ℝ)
  have hu_ge1 : (1 : ℝ) ≤ a / c := (one_le_div hc_pos).mpr ha17
  have hs_ge1 : (1 : ℝ) ≤ s := Real.one_le_rpow hu_ge1 (by norm_num)
  have hs_pos : (0 : ℝ) < s := by linarith
  have hs4 : s ^ (4 : ℕ) = a / c := by
    unfold s
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hs2 : s ^ (2 : ℕ) = Real.sqrt a / Real.sqrt c := by
    have hsq : (s ^ (2 : ℕ)) ^ 2 = (Real.sqrt a / Real.sqrt c) ^ 2 := by
      rw [← pow_mul, show 2 * 2 = 4 by norm_num, hs4, div_pow, Real.sq_sqrt ha_pos.le, Real.sq_sqrt hc_pos.le]
    nlinarith [sq_nonneg (s ^ (2 : ℕ) - Real.sqrt a / Real.sqrt c),
      show 0 ≤ s ^ (2 : ℕ) by positivity, show 0 ≤ Real.sqrt a / Real.sqrt c by positivity]
  have hlog_le_s : Real.log a ≤ 40 * s := by
    have ha_eq : a = c * s ^ (4 : ℕ) := by
      rw [hs4]
      field_simp [hc_pos.ne']
    have hlogc : Real.log c ≤ 40 := hlog17
    rw [ha_eq, Real.log_mul hc_pos.ne' (pow_ne_zero 4 hs_pos.ne'), Real.log_pow s 4]
    push_cast
    have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    linarith only [hlogc, hls, hs_ge1]
  have hsq_c : (316000000 : ℝ) ≤ Real.sqrt c := by
    rw [Real.le_sqrt (by norm_num) hc_pos.le]
    unfold c
    norm_num
  have hlog2_div : (Real.log a) ^ 2 / Real.sqrt a ≤ 1600 / 316000000 := by
    have h1 : (Real.log a) ^ 2 ≤ 1600 * s ^ (2 : ℕ) := by
      have := pow_le_pow_left₀ hlog_pos.le hlog_le_s 2
      nlinarith only [this]
    rw [hs2] at h1
    have hsqrt_c_pos : (0 : ℝ) < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
    have h2 : (Real.log a) ^ 2 / Real.sqrt a ≤ 1600 / Real.sqrt c := by
      rw [div_le_iff₀ hsqrt_pos]
      calc
        (Real.log a) ^ 2 ≤ 1600 * (Real.sqrt a / Real.sqrt c) := h1
        _ = 1600 / Real.sqrt c * Real.sqrt a := by ring
    exact h2.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq_c)
  have hsqrt_ge : (316000000 : ℝ) ≤ Real.sqrt a :=
    hsq_c.trans (Real.sqrt_le_sqrt ha17)
  have hstep1 : (3 * Real.log a + 6) / (20 * Real.sqrt a) * Real.log a ≤
      (16 / 100 : ℝ) * ((Real.log a) ^ 2 / Real.sqrt a) := by
    have h1 : (3 * Real.log a + 6) * Real.log a ≤ (32 / 10 : ℝ) * (Real.log a) ^ 2 := by
      nlinarith only [hlog35]
    have hdiv := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 20 * Real.sqrt a)
    calc
      (3 * Real.log a + 6) / (20 * Real.sqrt a) * Real.log a
        = (3 * Real.log a + 6) * Real.log a / (20 * Real.sqrt a) := by ring
      _ ≤ (32 / 10 : ℝ) * (Real.log a) ^ 2 / (20 * Real.sqrt a) := hdiv
      _ = (16 / 100 : ℝ) * ((Real.log a) ^ 2 / Real.sqrt a) := by ring
  have hstep2 : (1 / a) * Real.log a ≤ (1 / 100 : ℝ) * ((Real.log a) ^ 2 / Real.sqrt a) := by
    have ha_sq : a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha_pos.le).symm
    have h1 : (1 : ℝ) ≤ (1 / 100 : ℝ) * Real.log a * Real.sqrt a := by
      nlinarith only [hlog35, hsqrt_ge]
    have h2 : Real.log a / (Real.sqrt a * Real.sqrt a) ≤
        (1 / 100 : ℝ) * ((Real.log a) ^ 2 / Real.sqrt a) := by
      rw [div_le_iff₀ (mul_pos hsqrt_pos hsqrt_pos)]
      have : (1 / 100 : ℝ) * ((Real.log a) ^ 2 / Real.sqrt a) * (Real.sqrt a * Real.sqrt a) =
          ((1 / 100 : ℝ) * Real.log a * Real.sqrt a) * Real.log a := by
        field_simp [hsqrt_pos.ne']
      rw [this]
      nlinarith only [h1, hlog_pos]
    calc
      (1 / a) * Real.log a = Real.log a / (Real.sqrt a * Real.sqrt a) := by rw [← ha_sq]; ring
      _ ≤ (1 / 100 : ℝ) * ((Real.log a) ^ 2 / Real.sqrt a) := h2
  rw [le_div_iff₀ hlog_pos, add_mul]
  have hnum : (17 / 100 : ℝ) * (1600 / 316000000 : ℝ) ≤ 2964e-9 := by norm_num
  linarith only [hstep1, hstep2, hlog2_div, hnum]

end MertensTail17BothAux

end MertensTail17BothAux

theorem Conjectures.Cuts.Taskedfbebe09c6fb0eb74ded4f2 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → (10 : ℝ) ^ (17 : ℕ) ≤ x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ∧ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2 := by
  dsimp only
  intro x _ hx17
  have hxpos : (0 : ℝ) < x := by
    have : (0 : ℝ) < (10 : ℝ) ^ (17 : ℕ) := by positivity
    linarith
  have hlogpos : (0 : ℝ) < Real.log x := by
    have hlog35 := MertensTail17BothAux.log_ge_35 hx17
    linarith
  have hE := MertensTail17BothAux.abel_sqrt_bound hx17
  have hEnd := ExplicitReciprocalTail.strict_endpoints x hxpos
  have hErr := MertensTail17BothAux.err_le_target hx17
  change |ExplicitReciprocalTail.primeSum x - Real.log (Real.log x) - GoldbachMertensSource.M| ≤ _ at hE
  rw [← ExplicitReciprocalTail.constant_eq] at hE
  have hlo := (abs_le.mp hE).1
  have hhi := (abs_le.mp hE).2
  have h1x : (0 : ℝ) ≤ 1 / x := by positivity
  have h2964_le : 2964e-9 / Real.log x ≤ 6836e-9 / Real.log x :=
    div_le_div_of_nonneg_right (by norm_num) hlogpos.le
  change Real.log (Real.log x) + ExplicitReciprocalTail.mertensConstant - 2964e-9 / Real.log x ≤
      ExplicitReciprocalTail.strictSum x ∧
    ExplicitReciprocalTail.strictSum x ≤
      Real.log (Real.log x) + ExplicitReciprocalTail.mertensConstant + 6836e-9 / Real.log x
  exact ⟨by linarith only [hlo, hEnd.2, hErr], by linarith only [hhi, hEnd.1, hErr, h1x, h2964_le]⟩
