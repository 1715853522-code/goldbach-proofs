import Mathlib
import Main
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Cuts.Refute381823bab84c203ff962aeb2
import Conjectures.Cuts.Taskaf04e0ec70187a1d65c84a11

open Finset Filter Topology MeasureTheory Asymptotics
open scoped Interval

namespace Task270e6b9bAux
noncomputable section

def primeSum (x : ℝ) : ℝ := ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p

def mertensConstant : ℝ :=
  Real.eulerMascheroniConstant +
    ∑' p : Nat.Primes, (Real.log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))

private lemma constant_eq : mertensConstant = Mertens.M := by
  let g : ℕ → ℝ := fun p => Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)
  have hid : (∑' p : Nat.Primes, g p.val) = ∑' n : ℕ, Mertens.M_eq_summand n := by
    change (∑' p : {n : ℕ // n ∈ {k : ℕ | k.Prime}}, g p.val) = _
    rw [tsum_subtype (s := {k : ℕ | k.Prime}) g]
    apply tsum_congr
    intro n
    by_cases h : n.Prime <;> simp [Set.indicator, g, Mertens.M_eq_summand, h]
  rw [mertensConstant,
    show (∑' p : Nat.Primes, (Real.log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))) =
      ∑' p : Nat.Primes, g p.val from rfl,
    hid, Mertens.tsum_M_eq_summand_eq, Mertens.γ.eq_eulerMascheroni]
  ring

private lemma theta_grh_bound {t : ℝ} (ht : (10 : ℝ) ^ (10 : ℕ) ≤ t) :
    |Chebyshev.theta t - t| ≤ √t * Real.log t ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) := by
  have hraw := Conjectures.Cuts.Taskaf04e0ec70187a1d65c84a11 LFunction_ne_zero_of_half_lt_re t ht
  have ht1 : (1 : ℝ) ≤ t := by linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ) by norm_num]
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hnum : √t * (Real.log t ^ (2 : ℕ) - (2 : ℝ) * Real.log t) ≤ √t * Real.log t ^ (2 : ℕ) := by
    have hsqrt : 0 ≤ √t := Real.sqrt_nonneg t
    nlinarith
  have hden : (0 : ℝ) < (8 : ℝ) * Real.pi := by positivity
  exact hraw.trans (div_le_div_of_nonneg_right hnum hden.le)

private lemma mertens_grh_transfer {a : ℝ} (ha : (10 : ℝ) ^ (10 : ℕ) ≤ a) :
    |Mertens.E₂p a| ≤ (3 * Real.log a + 6) / (8 * Real.pi * √a) := by
  have ha2 : (2 : ℝ) ≤ a := by linarith [show (2 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ) by norm_num]
  have hlim : Tendsto Mertens.E₂p atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have hlim' := (hlim.sub_const (Mertens.E₂p a)).abs
  rw [zero_sub, abs_neg] at hlim'
  apply le_of_tendsto hlim'
  filter_upwards [eventually_ge_atTop a] with b hab
  let E : ℝ → ℝ := fun t => √t * Real.log t ^ (2 : ℕ) / (8 * Real.pi)
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t ∧ 0 < Real.log t ∧ 0 < √t := by
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith
    exact ⟨ht0, Real.log_pos ht1, Real.sqrt_pos.2 ht0⟩
  have hE : ContinuousOn E (Set.Icc a b) := by
    intro t ht
    obtain ⟨hp, _, _⟩ := hpos t ht
    exact (((Real.continuous_sqrt.continuousAt.mul
      ((Real.continuousAt_log hp.ne').pow 2)).div_const (8 * Real.pi)).continuousWithinAt)
  have hinc := Conjectures.Goldbach.MertensAbelBridge a b E ha2 hab hE (fun t ht => by
    have eq : Ioc 0 ⌊t⌋₊ = Icc 1 ⌊t⌋₊ := by
      ext p; simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
    simpa only [Chebyshev.theta, eq] using theta_grh_bound (ha.trans ht.1))
  let F : ℝ → ℝ := fun t => E t * (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)
  let G : ℝ → ℝ := fun t => -(2 * Real.log t + 6) / (8 * Real.pi * √t)
  have hint : IntervalIntegrable F volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    obtain ⟨hp, hL, _⟩ := hpos t ht
    exact (((hE t ht).mul ((Real.continuousAt_log hp.ne').add_const 1).continuousWithinAt).div
      (((continuousAt_id.pow 2).mul ((Real.continuousAt_log hp.ne').pow 2)).continuousWithinAt)
      (mul_ne_zero (pow_ne_zero 2 hp.ne') (pow_ne_zero 2 hL.ne')))
  have hder (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt G (F t) t := by
    rw [Set.uIcc_of_le hab] at ht
    obtain ⟨hp, hL, hsq⟩ := hpos t ht
    have hlog := Real.hasDerivAt_log hp.ne'
    have hsqrt := Real.hasDerivAt_sqrt hp.ne'
    have hnum := ((hlog.const_mul (2 : ℝ)).add_const (6 : ℝ)).neg
    have hden := hsqrt.const_mul (8 * Real.pi)
    have hden0 : 8 * Real.pi * √t ≠ 0 := by positivity
    have hq := hnum.div hden hden0
    convert hq using 1
    dsimp [F, E]
    have hsq2 : √t ^ 2 = t := Real.sq_sqrt hp.le
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hp.ne', hL.ne', hsq.ne', hpi]
    have hsq4 : √t ^ 4 = t ^ 2 := by rw [show √t ^ 4 = (√t ^ 2) ^ 2 by ring, hsq2]
    rw [hsq4, hsq2]
    ring
  have hi : (∫ t in a..b, F t) = G b - G a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  have he (t : ℝ) (ht : t ∈ Set.Icc a b) :
      E t / (t * Real.log t) = Real.log t / (8 * Real.pi * √t) := by
    obtain ⟨hp, hL, hsq⟩ := hpos t ht
    dsimp [E]
    have hsq2 : √t ^ 2 = t := Real.sq_sqrt hp.le
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hp.ne', hL.ne', hsq.ne', hpi]
    nlinarith [hsq2]
  have hsum : (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) = primeSum b - primeSum a := by
    unfold primeSum
    have eq : (Ioc 0 ⌊b⌋₊).filter Nat.Prime =
        (Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
      rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hab)]
    have hdis := (Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
      (filter_subset Nat.Prime (Ioc 0 ⌊a⌋₊)) (filter_subset Nat.Prime (Ioc ⌊a⌋₊ ⌊b⌋₊))
    rw [eq, sum_union hdis]
    ring
  change _ ≤ E b / (b * Real.log b) + E a / (a * Real.log a) + (∫ t in a..b, F t) at hinc
  rw [hi, he a ⟨le_rfl, hab⟩, he b ⟨hab, le_rfl⟩, hsum] at hinc
  change |Mertens.E₂p b - Mertens.E₂p a| ≤ _
  have hid : Mertens.E₂p b - Mertens.E₂p a =
      (primeSum b - primeSum a) - (Real.log (Real.log b) - Real.log (Real.log a)) := by
    unfold Mertens.E₂p primeSum
    ring
  rw [hid]
  apply hinc.trans
  dsimp [G]
  obtain ⟨_, hLb, hsqb⟩ := hpos b ⟨hab, le_rfl⟩
  have hneg : 0 ≤ (Real.log b + 6) / (8 * Real.pi * √b) := by positivity
  have hcomb : Real.log b / (8 * Real.pi * √b) + Real.log a / (8 * Real.pi * √a) +
      (-(2 * Real.log b + 6) / (8 * Real.pi * √b) - -(2 * Real.log a + 6) / (8 * Real.pi * √a)) =
      (3 * Real.log a + 6) / (8 * Real.pi * √a) - (Real.log b + 6) / (8 * Real.pi * √b) := by
    ring
  rw [hcomb]
  linarith

private lemma primeSum_eq_range (x : ℝ) :
    ∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p, (1 : ℝ) / p = primeSum x := by
  unfold primeSum
  congr 1
  ext p
  simp only [mem_filter, mem_range, mem_Ioc]
  constructor
  · rintro ⟨hlt, hp⟩
    exact ⟨⟨hp.pos, Nat.lt_succ_iff.mp hlt⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨Nat.lt_succ_iff.mpr hle, hp⟩

private lemma err_le_axler {x : ℝ} (hx : (10 : ℝ) ^ (15 : ℕ) < x) :
    (3 * Real.log x + 6) / (8 * Real.pi * √x) ≤
      (1 : ℝ) / ((20 : ℝ) * Real.log x ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x ^ (4 : ℕ)) := by
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < (10 : ℝ) ^ (15 : ℕ) by norm_num]
  have hexp34 : Real.exp 34 < (10 : ℝ) ^ (15 : ℕ) := by
    have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have h2 : Real.exp 34 = (Real.exp 1) ^ (34 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have hpow : (Real.exp 1) ^ (34 : ℕ) < (2.7182818286 : ℝ) ^ (34 : ℕ) :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have hnum : (2.7182818286 : ℝ) ^ (34 : ℕ) < (10 : ℝ) ^ (15 : ℕ) := by norm_num
    exact hpow.trans hnum
  have hlog34 : (34 : ℝ) < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]
    exact hexp34.trans hx
  have hL : 0 < Real.log x := by linarith
  have hsqrt_pos : 0 < √x := Real.sqrt_pos.2 hx0
  have hterm2 : 0 ≤ (3 : ℝ) / ((16 : ℝ) * Real.log x ^ (4 : ℕ)) := by positivity
  suffices hmain : (3 * Real.log x + 6) / (8 * Real.pi * √x) ≤
      (1 : ℝ) / ((20 : ℝ) * Real.log x ^ (3 : ℕ)) by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul]
  let u : ℝ := Real.log x / 2
  have hu17 : (17 : ℝ) ≤ u := by dsimp [u]; linarith
  let t : ℝ := u - 17
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hLu : Real.log x = 2 * (17 + t) := by dsimp [t, u]; ring
  have hsqrt_eq : √x = Real.exp u := by
    have hsq : (Real.exp u) ^ 2 = x := by
      rw [sq, ← Real.exp_add]
      have h2u : u + u = Real.log x := by dsimp [u]; ring
      rw [h2u, Real.exp_log hx0]
    rw [← hsq, Real.sqrt_sq (Real.exp_pos u).le]
  have hexp17 : (24000000 : ℝ) ≤ Real.exp 17 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : Real.exp 17 = (Real.exp 1) ^ (17 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have hpow : (2.7182818283 : ℝ) ^ (17 : ℕ) ≤ (Real.exp 1) ^ (17 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h1.le 17
    have hnum : (24000000 : ℝ) ≤ (2.7182818283 : ℝ) ^ (17 : ℕ) := by norm_num
    exact hnum.trans hpow
  have hexpt : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 ≤ Real.exp t := by
    have hs := Real.sum_le_exp_of_nonneg ht 5
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have hsqrt_lb : 24000000 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) ≤ √x := by
    rw [hsqrt_eq, show u = 17 + t by dsimp [t]; ring, Real.exp_add]
    have hpoly_nn : 0 ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 := by positivity
    exact mul_le_mul hexp17 hexpt hpoly_nn (Real.exp_pos 17).le
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_mul : 8 * (3.14 : ℝ) * (24000000 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)) ≤
      8 * Real.pi * √x := by
    have hpoly_nn : 0 ≤ 24000000 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) := by positivity
    nlinarith
  rw [hLu]
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
  have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht 4
  have hpoly_cmp : (3 * (2 * (17 + t)) + 6) * (20 * (2 * (17 + t)) ^ (3 : ℕ)) ≤
      8 * (3.14 : ℝ) * (24000000 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)) := by
    nlinarith
  exact hpoly_cmp.trans hpi_mul

end
end Task270e6b9bAux

theorem Conjectures.Cuts.Task270e6b9b47fa19268b26ef00 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → ∑ x4 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x2) + x1 + ((1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ)))) := by
  dsimp only
  intro x hx
  have hx10 : (10 : ℝ) ^ (10 : ℕ) ≤ x := by
    linarith [show (10 : ℝ) ^ (10 : ℕ) ≤ (10 : ℝ) ^ (15 : ℕ) by norm_num]
  have htr := Task270e6b9bAux.mertens_grh_transfer hx10
  have herr := Task270e6b9bAux.err_le_axler hx
  have hupper := (abs_le.mp htr).2
  change Task270e6b9bAux.primeSum x - Real.log (Real.log x) - Mertens.M ≤ _ at hupper
  rw [← Task270e6b9bAux.constant_eq, ← Task270e6b9bAux.primeSum_eq_range x] at hupper
  unfold Task270e6b9bAux.mertensConstant at hupper
  linarith
