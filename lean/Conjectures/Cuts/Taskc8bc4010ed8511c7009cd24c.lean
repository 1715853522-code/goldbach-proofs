import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

-- The bounds for the moduli from nine to fifteen are new here. They reuse, with changed constants,
-- the following parts of Conjectures.Cuts.Task014f4e0f3b36a00d70b79270 (condercx, this repository),
-- which settles the moduli up to eight: the decomposition into rough numbers and products of two
-- primes, the scaled logarithms and their mantissa table, the degree histograms, the wheel sieve,
-- and the window sweep over the moments.
-- That module is adapted from Conjectures.Cuts.Task51ebe2106a7ce7d12ca5fbcf (anctyenly453) in this repository.
-- Wheel sieve portions adapted from Conjectures.Cuts.Task9d6da43c0f7be862d412495e,
-- Garald1/RSBounds (82d7a55f02e52cd071cd8ed800cc889a23ad3e61), and
-- calr3/ternary-goldbach (192ca57362fa3ee737cd83205cb9ea99526c4553, copyright 2026 Charlie Reams).
-- New parts: the comb counts of residue classes, the packed state of fifty classes, the cubic
-- interpolation of the logarithm, the parallel compaction of the joint histograms, and the check
-- of fifty classes at 1274 knots.
-- SPDX-License-Identifier: Apache-2.0 AND MIT
/-
Copyright (c) 2026 SparkInterval contributors
Copyright (c) 2026 Gershon Bialer. All rights reserved.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open scoped BigOperators

namespace GoldbachModFifteen

abbrev cutoff : ℕ := 2500
abbrev upper : ℕ := 9003073536
abbrev knotStep : ℕ := 786432
def pairMax : ℕ := upper / cutoff
def logScale : ℕ := 2 ^ 48
def logMantissa : ℕ := 8192
abbrev logFudge : ℕ := 4194304
abbrev roundError : ℕ := 4200000
abbrev stride : ℕ := 4294967296
abbrev offset : ℕ := 512782
abbrev degErr : ℕ := 1610000000
abbrev pairWidth : ℕ := 2 * stride + 2 * degErr
def digitBase : ℕ := 2 ^ 64
def digitMod : ℕ := digitBase - 1
abbrev smallCap : ℕ := 8441


def pairDivisors (n : ℕ) : Finset ℕ :=
  (n.divisors.erase n).filter fun p =>
    p.Prime ∧ cutoff < p ∧ (n / p).Prime ∧ cutoff < n / p

noncomputable def roughWeight (n : ℕ) : ℝ :=
  if cutoff < n.minFac then Real.log (n : ℝ) else 0

noncomputable def smallWeight (n : ℕ) : ℝ :=
  if n.minFac ≤ cutoff then ArithmeticFunction.vonMangoldt n else 0

theorem properFactorPrime {d m : ℕ} (hd : 1 < d) (hm : 1 < m)
    (hrough : cutoff < (d * m).minFac) (hbound : d * m ≤ upper) : m.Prime := by
  change 2500 < (d * m).minFac at hrough
  have hmd : m.minFac ∣ d * m := (Nat.minFac_dvd m).trans (dvd_mul_left m d)
  have hdd : d.minFac ∣ d * m := (Nat.minFac_dvd d).trans (dvd_mul_right d m)
  have hpm := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : m ≠ 1)).two_le hmd
  have hpd := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : d ≠ 1)).two_le hdd
  have hd' : 2501 ≤ d := (Nat.le_trans (by omega : 2501 ≤ d.minFac) (Nat.minFac_le hd.le))
  have hm' : 2501 ≤ m.minFac := by omega
  by_contra hcomp
  have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hcomp
  have hm'' : 2501 ^ 2 ≤ m := (Nat.pow_le_pow_left hm' 2).trans hs
  have hbad := (Nat.mul_le_mul hd' hm'').trans hbound
  norm_num [upper] at hbad

theorem pairDivisors_of_small {n : ℕ} (hs : n.minFac ≤ cutoff) :
    pairDivisors n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p h
  obtain ⟨hp, pp, hpY, qp, hqY⟩ := Finset.mem_filter.mp h
  have hpn := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hp)).1
  have hn1 : n ≠ 1 := by
    intro e
    rw [e] at hpn
    exact Nat.not_prime_one (Nat.dvd_one.mp hpn ▸ pp)
  have hfac := Nat.minFac_prime hn1
  have hfgt := hfac.one_lt
  have he := Nat.mul_div_cancel' hpn
  have hdiv : n.minFac ∣ p * (n / p) := by rw [he]; exact Nat.minFac_dvd n
  rcases hfac.dvd_mul.mp hdiv with h | h
  · rcases (Nat.dvd_prime pp).mp h with e | e <;> omega
  · rcases (Nat.dvd_prime qp).mp h with e | e <;> omega

theorem mangoldtDecomposition (n : ℕ) (hn : n ≤ upper) :
    ArithmeticFunction.vonMangoldt n =
      roughWeight n - ∑ p ∈ pairDivisors n, Real.log (p : ℝ) + smallWeight n := by
  by_cases h : n.minFac ≤ cutoff
  · simp [roughWeight, smallWeight, h, not_lt.mpr h, pairDivisors_of_small h]
  have hr : cutoff < n.minFac := by omega
  have hn0 : n ≠ 0 := by rintro rfl; norm_num [cutoff] at hr
  have hpairs : ∑ p ∈ pairDivisors n, Real.log (p : ℝ) =
      ∑ p ∈ n.divisors.erase n, ArithmeticFunction.vonMangoldt p := by
    unfold pairDivisors
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hp
    have hpn := (Nat.mem_divisors.mp hd).1
    have hp0 : 0 < p := Nat.pos_of_dvd_of_pos hpn (by omega)
    have he := Nat.mul_div_cancel' hpn
    by_cases hp1 : p = 1
    · subst p; simp
    have hq : 1 < n / p := by
      have hq0 := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp0
      by_contra! hbad
      have he1 : n / p = 1 := by omega
      rw [he1, mul_one] at he
      exact hne he
    have hpprime : p.Prime := properFactorPrime hq (by omega) (by rwa [mul_comm, he]) (by rwa [mul_comm, he])
    have hqprime : (n / p).Prime := properFactorPrime (d := p) (by omega) hq (by rwa [he]) (by rwa [he])
    have hpy := hr.trans_le (Nat.minFac_le_of_dvd hpprime.two_le hpn)
    have hqy := hr.trans_le (Nat.minFac_le_of_dvd hqprime.two_le (show n / p ∣ n by
      exact ⟨p, by simpa only [mul_comm] using he.symm⟩))
    simp [hpprime, hpy, hqprime, hqy, ArithmeticFunction.vonMangoldt_apply_prime hpprime]
  have hlog := ArithmeticFunction.vonMangoldt_sum (n := n)
  have hs := Finset.sum_erase_add n.divisors (fun p => ArithmeticFunction.vonMangoldt p)
    (Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩)
  simp only [roughWeight, smallWeight, ite_eq_left hr, ite_eq_right h, hpairs, add_zero]
  linarith

def residuePrefix (q n a : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => k % q = a

def largePairs (q n a : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun u =>
    u.1.Prime ∧ cutoff < u.1 ∧ u.2.Prime ∧ cutoff < u.2 ∧
      u.1 * u.2 ≤ n ∧ (u.1 * u.2) % q = a

theorem mem_residuePrefix {q m n a : ℕ} :
    m ∈ residuePrefix q n a ↔ m ≤ n ∧ m % q = a := by
  simp [residuePrefix]

theorem mem_largePairs {q p r n a : ℕ} :
    (p, r) ∈ largePairs q n a ↔ p.Prime ∧ cutoff < p ∧ r.Prime ∧ cutoff < r ∧
      p * r ≤ n ∧ (p * r) % q = a := by
  simp only [largePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · exact (Nat.le_mul_of_pos_right p h.2.2.1.pos).trans h.2.2.2.2.1
  · exact (Nat.le_mul_of_pos_left r h.1.pos).trans h.2.2.2.2.1

theorem mem_pairDivisors {m p : ℕ} : p ∈ pairDivisors m ↔
    p ≠ m ∧ p ∣ m ∧ m ≠ 0 ∧ p.Prime ∧ cutoff < p ∧ (m / p).Prime ∧ cutoff < m / p := by
  simp only [pairDivisors, Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors]
  tauto

theorem sum_pairs_by_product (q n a : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ m ∈ residuePrefix q n a, ∑ p ∈ pairDivisors m, f p (m / p)) =
      ∑ u ∈ largePairs q n a, f u.1 u.2 := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun u _ => (u.2, u.1 / u.2)) (fun u _ => ⟨u.1 * u.2, u.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨m, p⟩ h
    obtain ⟨hm, hp⟩ := Finset.mem_sigma.mp h
    obtain ⟨hmn, hma⟩ := mem_residuePrefix.mp hm
    obtain ⟨_, hdiv, _, hpp, hyp, hqp, hyq⟩ := mem_pairDivisors.mp hp
    exact (mem_largePairs (q := q) (n := n) (a := a)).mpr ⟨hpp, hyp, hqp, hyq,
      by rwa [Nat.mul_div_cancel' hdiv], by rwa [Nat.mul_div_cancel' hdiv]⟩
  · intro ⟨p, r⟩ h
    obtain ⟨pp, hp, qp, hq, hle, hmod⟩ := mem_largePairs.mp h
    have hd : p * r / p = r := Nat.mul_div_cancel_left r pp.pos
    apply Finset.mem_sigma.mpr
    refine ⟨mem_residuePrefix.mpr ⟨hle, hmod⟩, mem_pairDivisors.mpr ?_⟩
    exact ⟨by nlinarith [pp.pos, qp.one_lt], dvd_mul_right _ _, Nat.mul_ne_zero pp.ne_zero qp.ne_zero,
      pp, hp, hd.symm ▸ qp, hd.symm ▸ hq⟩
  · intro ⟨m, p⟩ h
    obtain ⟨_, hd, _⟩ := mem_pairDivisors.mp (Finset.mem_sigma.mp h).2
    simp only [Nat.mul_div_cancel' hd]
  · intro ⟨p, r⟩ h
    have hp := (mem_largePairs.mp h).1
    simp only [Nat.mul_div_cancel_left _ hp.pos]
  · intros; rfl

theorem pair_sum_symmetric (q n a : ℕ) :
    (∑ u ∈ largePairs q n a, Real.log (u.1 : ℝ)) =
      ∑ u ∈ largePairs q n a, Real.log (u.2 : ℝ) := by
  refine Finset.sum_bij' (fun u _ => u.swap) (fun u _ => u.swap) ?_ ?_ ?_ ?_ ?_
  · intro ⟨p, r⟩ h
    obtain ⟨pp, hp, qp, hq, hb, hr⟩ := mem_largePairs.mp h
    exact (mem_largePairs (q := q) (n := n) (a := a)).mpr ⟨qp, hq, pp, hp, by rwa [mul_comm], by rwa [mul_comm]⟩
  · intro ⟨p, r⟩ h
    obtain ⟨pp, hp, qp, hq, hb, hr⟩ := mem_largePairs.mp h
    exact (mem_largePairs (q := q) (n := n) (a := a)).mpr ⟨qp, hq, pp, hp, by rwa [mul_comm], by rwa [mul_comm]⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl

theorem prefixDecomposition {q n a : ℕ} (hn : n ≤ upper) :
    (∑ k ∈ residuePrefix q n a, ArithmeticFunction.vonMangoldt k) =
      (∑ k ∈ residuePrefix q n a, roughWeight k) -
      (∑ u ∈ largePairs q n a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 +
      (∑ k ∈ residuePrefix q n a, smallWeight k) := by
  have hlog : (∑ u ∈ largePairs q n a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) =
      (∑ u ∈ largePairs q n a, Real.log (u.1 : ℝ)) + ∑ u ∈ largePairs q n a, Real.log (u.2 : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ⟨p, r⟩ h
    obtain ⟨pp, _, qp, _⟩ := mem_largePairs.mp h
    exact Real.log_mul (by exact_mod_cast pp.ne_zero) (by exact_mod_cast qp.ne_zero)
  calc
    _ = ∑ k ∈ residuePrefix q n a, (roughWeight k -
          (∑ p ∈ pairDivisors k, Real.log (p : ℝ)) + smallWeight k) :=
      Finset.sum_congr rfl fun k hk => mangoldtDecomposition k ((mem_residuePrefix.mp hk).1.trans hn)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        sum_pairs_by_product q n a (fun p _ => Real.log (p : ℝ)), hlog, pair_sum_symmetric]
      ring

theorem log_upper {n : ℕ} (hpos : 0 < n) (hn : n ≤ upper) : Real.log (n : ℝ) ≤ 23 := by
  have hpow : (n : ℝ) ^ 7 ≤ (2 : ℝ) ^ 232 := by
    have hnat : n ^ 7 ≤ 2 ^ 232 := (Nat.pow_le_pow_left hn 7).trans (by decide : upper ^ 7 ≤ 2 ^ 232)
    exact_mod_cast hnat
  have h := Real.log_le_log (pow_pos (by exact_mod_cast hpos) 7) hpow
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

theorem log_pairMax {n : ℕ} (hpos : 0 < n) (hn : n ≤ pairMax) : Real.log (n : ℝ) ≤ 16 := by
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ 23 := by
    exact_mod_cast (hn.trans (by decide : pairMax ≤ 2 ^ 23))
  have h := Real.log_le_log (by exact_mod_cast hpos) hpow
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

noncomputable def noReduce (n : ℕ) : ℕ :=
  Classical.choose (⟨n, rfl⟩ : ∃ v, v = n)

theorem noReduce_eq (n : ℕ) : noReduce n = n :=
  Classical.choose_spec (⟨n, rfl⟩ : ∃ v, v = n)

noncomputable def packed {ι : Type*} (s : Finset ι) (R : ℕ) (deg : ι → ℕ) : ℕ :=
  noReduce (∑ i ∈ s, R ^ deg i)

theorem packed_def {ι : Type*} (s : Finset ι) (R : ℕ) (deg : ι → ℕ) :
    packed s R deg = ∑ i ∈ s, R ^ deg i :=
  noReduce_eq _

theorem packedProduct {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (R : ℕ) (f : ι → ℕ) (g : κ → ℕ) :
    packed s R f * packed t R g = packed (s ×ˢ t) R (fun u => f u.1 + g u.2) := by
  simp only [packed_def, Finset.sum_mul, Finset.mul_sum, ← pow_add, Finset.sum_product]
  exact Finset.sum_comm

theorem packed_union {ι : Type*} [DecidableEq ι] (s t : Finset ι) (h : Disjoint s t)
    (R : ℕ) (f : ι → ℕ) : packed (s ∪ t) R f = packed s R f + packed t R f := by
  simp only [packed_def]
  exact Finset.sum_union h

theorem packedThrough {ι : Type*} (s : Finset ι) (R z : ℕ) (f : ι → ℕ)
    (hR : 1 < R) (hc : s.card < R) :
    packed s R f % (R ^ (z + 1)) = packed (s.filter (fun i => f i ≤ z)) R f := by
  classical
  let a := s.filter (fun i => f i ≤ z)
  let b := s.filter (fun i => ¬ f i ≤ z)
  have split : packed s R f = packed a R f + packed b R f := by
    simp only [packed_def]
    exact (Finset.sum_filter_add_sum_filter_not s (fun i => f i ≤ z) (fun i => R ^ f i)).symm
  have hsmall : packed a R f < R ^ (z + 1) := by
    rw [packed_def]
    calc
      ∑ i ∈ a, R ^ f i ≤ ∑ _i ∈ a, R ^ z := Finset.sum_le_sum fun i hi =>
        Nat.pow_le_pow_right (by omega) (Finset.mem_filter.mp hi).2
      _ = a.card * R ^ z := by simp
      _ < R * R ^ z := Nat.mul_lt_mul_of_pos_right ((Finset.card_filter_le ..).trans_lt hc) (pow_pos (by omega) _)
      _ = _ := by rw [pow_succ, mul_comm]
  have hbig : R ^ (z + 1) ∣ packed b R f := by
    rw [packed_def]
    apply Finset.dvd_sum
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact pow_dvd_pow R (by omega)
  rw [split, Nat.add_mod, Nat.mod_eq_zero_of_dvd hbig, Nat.mod_eq_of_lt hsmall, add_zero, Nat.mod_eq_of_lt hsmall]

theorem pow_digit_expansion (b j : ℕ) :
    ∃ k : ℕ, (b + 1) ^ j = 1 + j * b + b ^ 2 * k := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k * (b + 1) + j, ?_⟩
    rw [pow_succ, hk]
    ring

theorem packed_digit_expansion {ι : Type*} (s : Finset ι) (b : ℕ) (f : ι → ℕ) :
    ∃ k : ℕ, packed s (b + 1) f = s.card + (∑ i ∈ s, f i) * b + b ^ 2 * k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [packed_def]⟩
  | insert i s hi ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨j, hj⟩ := pow_digit_expansion b (f i)
    refine ⟨j + k, ?_⟩
    simp only [packed_def, Finset.sum_insert hi] at hk ⊢
    rw [hk, hj, Finset.card_insert_of_notMem hi]
    ring

theorem unpackMoments {ι : Type*} (s : Finset ι) (b : ℕ) (f : ι → ℕ)
    (hc : s.card < b) (hf : ∑ i ∈ s, f i < b) :
    let v := packed s (b + 1) f % (b ^ 2)
    v % b = s.card ∧ v / b = ∑ i ∈ s, f i := by
  let w := ∑ i ∈ s, f i
  have hw : w < b := hf
  have hpos : 0 < b := by omega
  have hlt : s.card + w * b < b ^ 2 := calc
    s.card + w * b < b + w * b := Nat.add_lt_add_right hc _
    _ = (w + 1) * b := by ring
    _ ≤ b * b := Nat.mul_le_mul_right _ hw
    _ = b ^ 2 := by ring
  obtain ⟨k, hk⟩ := packed_digit_expansion s b f
  change packed s (b + 1) f % (b ^ 2) % b = s.card ∧ packed s (b + 1) f % (b ^ 2) / b = w
  change packed s (b + 1) f = s.card + w * b + b ^ 2 * k at hk
  rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  constructor
  · simpa [Nat.add_mod] using Nat.mod_eq_of_lt hc
  · simp [Nat.add_mul_div_right, hpos, Nat.div_eq_of_lt hc]

def logTerm (a b i : ℕ) : ℕ :=
  (2 * logScale * (a - b) ^ (2 * i + 1)) / ((2 * i + 1) * (a + b) ^ (2 * i + 1))

def logLower (a b : ℕ) : ℕ := ∑ i ∈ Finset.range 16, logTerm a b i

theorem castDivBounds (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧
      (a : ℝ) / (b : ℝ) ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hbR).2
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_le_iff₀ hbR).2
    have h : a ≤ (a / b + 1) * b := by
      have h₁ := Nat.div_add_mod a b
      have h₂ := Nat.mod_lt a hb
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b)]
      omega
    exact_mod_cast h

set_option maxHeartbeats 2000000 in
theorem scaledLogInterval {a b : ℕ} (hb : 0 < b) (hba : b ≤ a)
    (hab : a ≤ 2 * b) :
    (logLower a b : ℝ) ≤ (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) ∧
    (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) ≤ (logLower a b : ℝ) + 17 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hbaR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
  have habR : (a : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hab
  let t : ℝ := ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ))
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hbaR) (by positivity)
  have ht₃ : t ≤ 1 / 3 := by
    apply (div_le_iff₀ (by positivity : 0 < (a : ℝ) + b)).2
    linarith
  have ht : t < 1 := by linarith
  have hratio : (1 + t) / (1 - t) = (a : ℝ) / (b : ℝ) := by
    dsimp [t]
    have habpos : (a : ℝ) + b ≠ 0 := by positivity
    have hdiv : 1 - ((a : ℝ) - (b : ℝ)) / ((a : ℝ) + (b : ℝ)) ≠ 0 := sub_ne_zero.mpr ht.ne'
    field_simp [habpos, ne_of_gt hbR, hdiv]
    ring
  let f : ℕ → ℝ := fun i => 2 * (logScale : ℝ) * (t ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
  have hterms (i : ℕ) :
      (logTerm a b i : ℝ) ≤ f i ∧ f i ≤ (logTerm a b i : ℝ) + 1 := by
    have hden : 0 < (2 * i + 1) * (a + b) ^ (2 * i + 1) := by positivity
    have hfrac :
        ((2 * logScale * (a - b) ^ (2 * i + 1) : ℕ) : ℝ) /
          (((2 * i + 1) * (a + b) ^ (2 * i + 1) : ℕ) : ℝ) = f i := by
      push_cast [Nat.cast_sub hba]
      dsimp [f, t]
      rw [div_pow]
      have hplus : (a : ℝ) + b ≠ 0 := by positivity
      have hi : ((2 * i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hi ⊢
      field_simp [hplus, hi]
    simpa only [logTerm, hfrac] using
      castDivBounds (2 * logScale * (a - b) ^ (2 * i + 1)) _ hden
  have hsumLo : (logLower a b : ℝ) ≤ ∑ i ∈ Finset.range 16, f i := by
    unfold logLower
    push_cast
    exact Finset.sum_le_sum (fun i _ => (hterms i).1)
  have hsumHi : (∑ i ∈ Finset.range 16, f i) ≤ (logLower a b : ℝ) + 16 := by
    calc
      (∑ i ∈ Finset.range 16, f i) ≤ ∑ i ∈ Finset.range 16, ((logTerm a b i : ℝ) + 1) :=
        Finset.sum_le_sum (fun i _ => (hterms i).2)
      _ = (logLower a b : ℝ) + 16 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
        simp only [logLower, Nat.cast_sum, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  have hscale : 0 ≤ 2 * (logScale : ℝ) := by positivity
  have htail : 2 * (logScale : ℝ) * (t ^ 33 / (1 - t ^ 2)) ≤ 1 := by
    have hpow : t ^ 33 ≤ (1 / 3 : ℝ) ^ 33 := pow_le_pow_left₀ ht₀ ht₃ _
    have hsq : t ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ ht₀ ht₃ _
    have hbottom : 0 < 1 - t ^ 2 := by norm_num at hsq; linarith
    rw [← mul_div_assoc, div_le_iff₀ hbottom]
    norm_num [logScale] at hpow hsq ⊢
    linarith
  have hlo := mul_le_mul_of_nonneg_left (Real.sum_range_le_log_div ht₀ ht 16) hscale
  have hhi := mul_le_mul_of_nonneg_left (Real.log_div_le_sum_range_add ht₀ ht 16) hscale
  rw [hratio] at hlo hhi
  rw [mul_add] at hhi
  rw [Finset.mul_sum] at hlo hhi
  change (∑ i ∈ Finset.range 16, f i) ≤ _ at hlo
  change _ ≤ (∑ i ∈ Finset.range 16, f i) + _ at hhi
  constructor
  · have hlocal : (∑ i ∈ Finset.range 16, f i) ≤ (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) := by
      linarith only [hlo]
    exact hsumLo.trans hlocal
  · have hlocal : (logScale : ℝ) * Real.log ((a : ℝ) / (b : ℝ)) ≤
        (∑ i ∈ Finset.range 16, f i) + 1 := by
      linarith only [hhi, htail]
    linarith only [hlocal, hsumHi]

def scaledLog (p : ℕ) : ℕ × ℕ :=
  let e := Nat.log 2 p
  let u := 2 ^ e
  let k := (p * logMantissa) / u
  let r := Nat.mod (p * logMantissa) u
  let z := logScale * r / (u * k)
  let m := e * logLower 2 1 + logLower k logMantissa + z
  (m - logFudge, m + 17 * e + 18)

theorem logResidualBounds {v : ℝ} (hv : 0 ≤ v) :
    v - v ^ 2 ≤ Real.log (1 + v) ∧ Real.log (1 + v) ≤ v := by
  have hpos : 0 < 1 + v := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hlo : v / (1 + v) ≤ Real.log (1 + v) := by
    have heq : v / (1 + v) = 1 - (1 + v)⁻¹ := by field_simp; ring
    rw [heq]
    linarith
  refine ⟨?_, ?_⟩
  · apply le_trans _ hlo
    apply (le_div_iff₀ hpos).mpr
    nlinarith only [mul_nonneg (sq_nonneg v) hv]
  · linarith only [Real.log_le_sub_one_of_pos hpos]

set_option maxHeartbeats 1500000 in
theorem scaledLogSound {p : ℕ} (hp : 0 < p) :
    ((scaledLog p).1 : ℝ) ≤ (logScale : ℝ) * Real.log (p : ℝ) ∧
      (logScale : ℝ) * Real.log (p : ℝ) ≤ ((scaledLog p).2 : ℝ) := by
  let e := Nat.log 2 p
  let u : ℕ := 2 ^ e
  let k := (p * logMantissa) / u
  let r := Nat.mod (p * logMantissa) u
  let z := logScale * r / (u * k)
  let m := e * logLower 2 1 + logLower k logMantissa + z
  have hu : 0 < u := by dsimp [u]; positivity
  have hbase : 0 < logMantissa := by decide
  have hlow : u ≤ p := Nat.pow_log_le_self 2 hp.ne'
  have hhigh : p < 2 * u := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    simpa [u, e, pow_succ, Nat.mul_comm] using hh
  have hklo : logMantissa ≤ k := by
    apply (Nat.le_div_iff_mul_le hu).2
    calc logMantissa * u ≤ logMantissa * p := Nat.mul_le_mul_left _ hlow
      _ = p * logMantissa := Nat.mul_comm _ _
  have hkhi : k ≤ 2 * logMantissa := by
    apply Nat.le_of_lt
    apply (Nat.div_lt_iff_lt_mul hu).2
    calc p * logMantissa < (2 * u) * logMantissa := Nat.mul_lt_mul_of_pos_right hhigh hbase
      _ = (2 * logMantissa) * u := by ring
  have hk : 0 < k := hbase.trans_le hklo
  have hr : r < u := Nat.mod_lt _ hu
  let v : ℝ := (r : ℝ) / ((u : ℝ) * (k : ℝ))
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hvhi : v ≤ (logMantissa : ℝ)⁻¹ := by
    dsimp [v]
    have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hbR : (0 : ℝ) < (logMantissa : ℝ) := by exact_mod_cast hbase
    have hrR : (r : ℝ) ≤ (u : ℝ) := by exact_mod_cast hr.le
    have hkm : (logMantissa : ℝ) ≤ (k : ℝ) := by exact_mod_cast hklo
    rw [← one_div, div_le_div_iff₀ (mul_pos huR hkR) hbR, one_mul]
    exact mul_le_mul hrR hkm (by positivity) huR.le
  have hpEq : (p : ℝ) = (u : ℝ) * ((k : ℝ) / (logMantissa : ℝ)) * (1 + v) := by
    have he : p * logMantissa = u * k + r := (Nat.div_add_mod (p * logMantissa) u).symm
    have heR : (p : ℝ) * (logMantissa : ℝ) = (u : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast he
    have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hbR : (logMantissa : ℝ) ≠ 0 := by exact_mod_cast hbase.ne'
    dsimp [v]
    field_simp [huR, hkR, hbR]
    linear_combination heR
  have heR : 0 ≤ (e : ℝ) := by positivity
  have hscale : 0 ≤ (logScale : ℝ) := by positivity
  have hpLog :
      Real.log (p : ℝ) =
        (e : ℝ) * Real.log 2 + Real.log ((k : ℝ) / (logMantissa : ℝ)) + Real.log (1 + v) := by
    rw [hpEq, Real.log_mul (by positivity) (by linarith : 1 + v ≠ 0),
      Real.log_mul (by positivity) (by positivity)]
    have huEq : (u : ℝ) = 2 ^ e := by dsimp [u]; push_cast; rfl
    rw [huEq, Real.log_pow]
  have hfloor : (z : ℝ) ≤ (logScale : ℝ) * v ∧ (logScale : ℝ) * v ≤ (z : ℝ) + 1 := by
    have h := castDivBounds (logScale * r) (u * k) (Nat.mul_pos hu hk)
    push_cast at h
    simpa [z, v, mul_div_assoc] using h
  have hremSq : (logScale : ℝ) * v ^ 2 ≤ (logFudge : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvhi 2) hscale
    exact h.trans (by norm_num [logScale, logMantissa, logFudge])
  have hzLow : (z : ℝ) - (logFudge : ℝ) ≤ (logScale : ℝ) * Real.log (1 + v) := by
    have h := mul_le_mul_of_nonneg_left (logResidualBounds hv).1 hscale
    linarith only [h, hfloor.1, hremSq]
  have hzHigh : (logScale : ℝ) * Real.log (1 + v) ≤ (z : ℝ) + 1 :=
    (mul_le_mul_of_nonneg_left (logResidualBounds hv).2 hscale).trans hfloor.2
  have htwo := scaledLogInterval (a := 2) (b := 1) (by decide) (by decide) (by decide)
  have htwoLo := mul_le_mul_of_nonneg_left htwo.1 heR
  have htwoHi := mul_le_mul_of_nonneg_left htwo.2 heR
  have hkLog := scaledLogInterval hbase hklo hkhi
  have hmLo : (m : ℝ) - (logFudge : ℝ) ≤ (logScale : ℝ) * Real.log (p : ℝ) := by
    norm_num only [logFudge, Nat.cast_ofNat] at hzLow
    dsimp [m]
    push_cast
    rw [hpLog]
    linarith only [htwoLo, hkLog.1, hzLow]
  have hmHi : (logScale : ℝ) * Real.log (p : ℝ) ≤ (m : ℝ) + 17 * (e : ℝ) + 18 := by
    dsimp [m]
    push_cast
    rw [hpLog]
    linarith only [htwoHi, hkLog.2, hzHigh]
  change ((m - logFudge : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((m + 17 * e + 18 : ℕ) : ℝ)
  refine ⟨?_, by exact_mod_cast hmHi⟩
  by_cases hm : logFudge ≤ m
  · rwa [Nat.cast_sub hm]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hm), Nat.cast_zero]
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact mul_nonneg hscale (Real.log_nonneg hpR)

def Within (P : ℕ → Prop) (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi → P i

theorem withinJoin (P : ℕ → Prop) (lo mid hi : ℕ)
    (l : Within P lo mid) (r : Within P mid hi) : Within P lo hi := by
  intro i hl hr
  by_cases h : i < mid
  · exact l i hl h
  · exact r i (by omega) hr

def natEvery (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, first => if f first then natEvery f n (first + 1) else false

theorem natEvery_cover (f : ℕ → Bool) (len first : ℕ) (checked : natEvery f len first = true) :
    Within (fun i => f i = true) first (first + len) := by
  induction len generalizing first with
  | zero => intro i h h'; omega
  | succ n ih =>
    rw [natEvery] at checked
    cases h : f first with
    | false => simp only [h, Bool.false_eq_true, ite_false] at checked
    | true =>
      simp only [h, ite_true] at checked
      intro i hlo hhi
      by_cases he : i = first
      · simpa only [he] using h
      · exact ih (first + 1) checked i (by omega) (by omega)

def mantissaPage (i : ℕ) : ℕ :=
  (if i < 64 then (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x1f612676e6301ee21e924e101e6312bd09501de402f6d9601d64ef3f7fa01ce5d796bd801c66bbfc54601be79c7005701b6878f192201ae95180bbc01a6a261d436019eaf6c6ea60196bc37d720018ec8c409b60186d511027b017ee11ebd810176eced36db016ef87c6a9a016703cc54cf015f0edcf18a015719ae3cdd014f244032d901472e92cf8b013f38a60f0401374279ed54012f4c0e66880127556376af011f5e7919d60117674f4c0c010f6fe6095e0107783d4dd800ff8055158700f7882d5c7600ef8fc61eb300e7971f584800df9e39054000d7a51321a400cfabada98200c7b20898e000bfb823ebca00b7bdff9e4900afc39bac6500a7c8f81226009fce14cb950097d2f1d4b9008fd78f29990087dbecc63e007fe00aa6ab0077e3e8c6e9006fe78722fd0067eae5b6ec005fee047ebc0057f0e37670004ff3829a0d0047f5e1e598003ff80155150037f9e0e484002ffb808fea0027fce0534b001ffe002aa60017fee011fe000fff8005540007ffe000a9000000000000
 else 0x3f03479111b03e8539df32303e07284c1c803d8912d793603d0af98159803c8cdc4931e03c0ebb2edf403b90963224503b126d52c3e03a94409080b03a160feb1d603997db625ca03919a2f60130389b66a5cd90381d26718460379ee258e86037209a5bbbe036a24e79c1b03623feb2bc1035a5ab066db035275374990034a8f7fd0070342a989f666033ac355b8d60332dce3137b032af632027b03230f4281fe031b28148e27031340a8231a030b58fd3cfc03037113d7f302fb88ebf02002f3a08581a702ebb7e088ae02e3cefd015202dbe5dae7bc02d3fc7a380802cc12daee5b02c428fd06d502bc3ee07d9502b454854ec002ac69eb767402a47f12f0cf029c93fbb9f20294a8a5cdfc028cbd11290a0284d13dc73e027ce52ba4b30274f8dabd88026d0c4b0dd902651f7c91c4025d326f45650255452324d8024d57982c38024569ce57a2023d7bc5a33102358d7e0aff022d9ef78b270225b0321fc3021dc12dc4eb0215d1ea76ba020de26831490205f2a6f0af01fe02a6b106)
 else (if i < 3 then 0x5e6758a002105dea414ecef05d6d262b81705cf00735dde05c72e46da8605bf5bdd2a5405b78936498b05afb652346c05a7e330e73a05a00fd25e3605983c3695a30590685d89c20588944736d20580bff399150578eb62accb057116946e3305694188d98e05616c3feb19055996b99f150551c0f5f1bd0549eaf4df54054214b66412053a3e3a7c39053267812406052a908a57b20522b956137c051ae1e4539f05130a351457050b324851e005035a1e087504fb81b6344e04f3a910d1a704ebd02ddcbb04e3f70d51c204dc1daf2cf604d444136a9104cc6a3a06c804c49022fdd504bcb5ce4bf204b4db3bed5404ad006bde3204a5255e1ac5049d4a129f4004956e8967dd048d92c270ce0485b6bdb64c047dda7b34880475fdfae7ba046e213ccc1404664440ddcc045e670719140456898f7a22044eabd9fd240446cde69e52043eefb559da043711462bf1042f329910c8042753ae048d041f748503750417951e09ae040fb57913680407d5961cd503fff575222103f815161f7e
 else 0x7d8e4b50a4607d1226a44c907c95fe349ed07c19d20160907b9da20a57a07b216e4f49607aa536cffb707a28fb8c335079acbc83b670793079b64a5078b43323b4607837e8cbba1077bb9aae20d0773f48caadf076c2f32126d0764699b150c075ca3c7af140754ddb7dcd6074d176b9aa9074550e2e4e1073d8a1db7d00735c31c0fcb072dfbdde92507263463402f071e6cac113f0716a4b858a4070edc8812b20707141b3bb806ff4b71d00a06f7828bcbf606efb9692bce06e7f009ebe206e0266e088206d85c957dfe06d0928048a206c8c82e64bf06c0fd9fcea406b932d482a006b167cc7cfd06a99c87ba0c06a1d1063618069a0547ed6d0692394cdc5b068a6d14ff2b0682a0a0522b067ad3eed1a40673070079e1066b39d5472f06636c6d35d6065b9ec842230653d0e6685d064c02c7a4ce0644346bf3bf063c65d3517b063496fdba45062cc7eb2a6a0624f89b9e2f061d290f11dd0615594581ba060d893eea0d0605b8fb471c05fde87a952c05f617bcd08505ee46c1f56b))
 else (if i < 6 then (if i < 5 then 0x9c790bd6e6009bfdd62928c09b829cc685109b075faec1909a8c1ee1a5609a10da5ef730999592267e00991a46380080989ef69345a09823a338141097a84c263280972cf15d67d096b192dd7aa0963630a631a095bacab753a0953f6110a72094c3f3b1f2e09448829afd7093cd0dcb8d8093519543696092d6190257f0925a99081f6091df155486c091638de753f090e802c04de0906c73df3ac08ff0e143e1208f754aee07608ef9b0dd73e08e7e1311ed108e02718b39308d86cc491eb08d0b234b63d08c8f7691cee08c13c61c26108b9811ea2fc08b1c59fbb2308aa09e5073608a24dee839d089a91bc2cb80892d54dfee7088b18a3f68f08835bbe1012087b9e9c47d20873e13e9a2c086c23a50385086465cf803b085ca7be0caf0854e970a541084d2ae7464f08456c21ec3a083dad20935f0835ede3381d082e2e69d6d408266eb46bde081eaec2f39d0816ee956a6b080f2e2bcca508076d8616a807ffaca444d007f7eb86537907f02a2c3eff07e8689603bb07e0a6c39e0c
 else 0xbb288117b0b0baae36d738f0ba33e8eff770b9b99761b490b93f422c3860b8c4e94f4b30b84a8ccab4d0b7d02c9e3d90b755c8c9ad60b6db614ccc70b660f62762b0b5e687593820b56c14e214c0b4f19ec1c0d0b47724f803b0b3fca784a5d0b38226676ed0b307a1a026d0b28d192e9590b2128d1282e0b197fd4bb6a0b11d69d9f8b0b0a2d2bd10c0b02837f4c6b0afad9980e230af32f7612b20aeb851956900ae3da81d63a0adc2faf8e2c0ad484a27ae00accd95a98ce0ac52dd7e4710abd821a5a440ab5d621f6bd0aae29eeb65a0aa67d8095900a9ed0d790d70a9723f3a4aa0a8f76d4cd7e0a87c97b07cb0a801be650080a786e16a2ad0a70c00bfc2d0a6911c659030a616345b5a10a59b48a0e7d0a520593600d0a4a5661a6c70a42a6f4df1d0a3af74d05840a33476a16700a2b974c0e560a23e6f2e9a50a1c365ea4d60a14858f3c560a0cd484ac9a0a05233ef21309fd71be093309f5c001ee6d09ee0e0a9e2e09e65bd814eb09dea96a4f1109d6f6c1491209cf43dcff5d)
 else (if i < 7 then 0xd99d8cd15690d9242a811bb0d8aac497e400d8315b157930d7b7edf9a470d73e7d442f60d6c508f4e2f0d64b910b88f0d5d21587ea30d5589669d030d4df13b10450d4658d5d4fb0d3ec036e7bb0d37275e45140d2f8e4be99c0d27f4ffd1e60d205b79fa840d18c1ba60080d1127c0ff040d098d8dd4090d01f320dba90cfa587a12730cf2bd9974fc0ceb227effcf0ce3872aaf800cdbeb9c809d0cd44fd46fb50cccb3d279570cc517969a130cbd7b20ce780cb5de7113110cae418764700ca6a463bf1f0c9f07061faf0c97696e82a80c8fcb9ce49b0c882d9142130c808f4b979b0c78f0cbe1bf0c7152121d0c0c69b31e460b0c6213f059480c5a7488534d0c52d4e630a40c4b3509edd70c4394f387710c3bf4a2f9fa0c34541841fa0c2cb3535bfa0c25125444830c1d711af81e0c15cfa773500c0e2df9b2a30c068c11b29d0bfee9ef6fc30bf74792e69e0befa4fc13b40be8022af38a0be05f1f82a50bd8bbd9bd8b0bd11859a0c10bc9749f28cc0bc1d0aa522e0bba2c7b196c
 else 0xf7d90bc28040f7608df92da0f6e80ca45db0f66f87c3daf0f5f6ff577000f57e735ee760f505e3da0bc0f48d50c8a7a0f414ba2a8560f39c1fff6f90f323824730c0f2aae1019330f2323c2e6160f1b993cd65e0f140e7de6ad0f0c838613af0f04f8555a030efd6cebb6510ef5e14925410eee556da3750ee6c9592d910edf3d0bc03b0ed7b08558170ed023c5f1c60ec896cd89ee0ec1099c1d310eb97c31a8330eb1ee8e27940eaa60b197f70ea2d29bf6010e9b444d3e4d0e93b5c56d830e8c270480400e84980a73270e7d08d742d50e75796aebed0e6de9c56b0d0e6659e6bcd70e5ec9cedde70e57397dcade0e4fa8f3805b0e48182ffaf90e40873337590e38f5fd32180e31648de7d20e29d2e555270e22410376b00e1aaee8490e0e131c93c8d80e0b8a05f2ad0e03f73ec3280dfc643e36e40df4d1044a7c0ded3d90fa8c0de5a9e443ac0dde15fe22770dd681de93870dceed8593780dc758f31edd0dbfc42732530db82f21ca730db099e2e3d30da9046a7b0d0da16eb88cb6)))
 else (if i < 12 then (if i < 10 then (if i < 9 then 0x115dbd5cfae6115643937101114ec992028311474f58ac2c113fd4e76ab411385a3e3ad81130df5d19531129644402e01121e8f2f43a111a6d69ea1d1112f1a8e13f110b75afd65e1103f97ec63110fc7d15ad7410f5007488dc10ed839b552410e6068a0f0510de8940b33610d70bbf3e6f10cf8e05ad6710c81013fcd710c091ea297510b913882ff710b194ee0d1410aa161bbd8210a297113df7109b17ce8b2710939853a1cb108c18a07e93108498b51e38107d18917d6b1075983598e3106e17a16d50106696d4f769105f15d033e1105794931f691050131db6b51048916ff67710410f89db6110398d6b622210320b148771102a888547fb102305bda072101b82bd8d871013ff850beb100c7c14184d1004f86aaf5b0ffd7488cdc70ff5f06e703f0fee6c1b93720fe6e790340f0fdf62cc4ec40fd7ddcfe03e0fd0589ae52c0fc8d32d5a3a0fc14d873c160fb9c7a8876e0fb2419138ed0faabb414d3e0fa334b8c1100f9badf7910b0f9426fdb9dd0f8c9fcb38300f85186008b0
 else 0x133a6be275d41332fff7bd1c132b93d5ee781324277d06b4131cbaed02a113154e25df0c130de12798be130673f22c8912ff0685973712f798e1d59512f02b06e46f12e8bcf4c09212e14eab66ca12d9e02ad3e112d2717304a412cb0283f5db12c3935da45412bc24000cd512b4b46b2c2b12ad449eff2112a5d49b827c129e6460b3091296f3ee8d8f128f83450ed81288126433ab1280a14bf8d112792ffc5b101271be755731126a4cb6e9fb1262dac11035125b6893c6a51253f62f0a12124c8392d741124510bf2afa123d9db4020012362a715919122eb6f72d0b122743457a9a121fcf5c3e8a12185b3b75a01210e6e31c9d1209725330491201fd8bad6511fa888c90b211f31355d6f511eb9de77cf111e428417f6411dcb263db1711d53c4e8cc511cdc601913211c64f7ce51f11bed8c0854d11b761cc6e7b11afeaa09d6911a8733d0ed811a0fba1bf88119983ceac3711920bc3d1a6118a93812c8f11831b06b9b5117ba25475d41174296a5dad116cb0486df8116536eea378)
 else (if i < 11 then 0x1513a9364da9150c4af74ca51504ec81fff014fd8dd6646514f62ef476e414eecfdc344c14e7708d997e14e01108a35814d8b14d4eb914d1515b987a14c9f1337d7f14c290d4faa214bb30400cc314b3cf74b0bb14ac6e72e36c14a50d3aa1ae149dabcbe85f14964a26b45a148ee84b027b14878638cfa0148023f018a01478c170da5914715ebb11a31469fbcebb59146298abd455145b355259731453d1c2478b144c6dfb9b74144509fe520a143da5ca68221436415fda99142edcbea645142777e6c7fd142012d83c981418ad9300f01411481711da1409e2646c2e14027c7b0cc013fb165af06a13f3b00413fe13ec4976745413e4e2b20e4013dd7bb6de9a13d61484e23213cead1c15e213c7457c767913bfdda600cd13b87598b1b413b10d5485ff13a9a4d97a8113a23c278c0f139ad33eb77a13936a1ef991138c00c84f2d1384973ab51c137d2d7628301375c37aa538136e594829091366eedeb071135f843e384113581966bd4a1350ae583c5913494312b2411341d7961bcf
 else 0x16e981fb1dbe16e23135d35516dae03b031e16d38f0aaa0a16cc3da4c50a16c4ec09510e16bd9a384b0716b64831afe116aef5f57c8e16a7a383ae0116a050dc41211698fdff32e31691aaec8033168a57a425fd168304262132167bb0726ebf16745c890b91166d0869f4931665b41526b6165e5f8a9ee316570aca5a07164fb5d4550f164860a88ce516410b46fe771639b5afa6b016325fe28278162b09df8ebc1623b3a6c865161c5d382c6016150693b794160dafb966ea160658a9374e15ff016325a815f7a9e72ee015f052354fdf15e8fa4d858e15e1a22fccd615da49dc229c15d2f15283c815cb9892ed4315c43f9d5bf215bce671ccbe15b58d103c8b15ae3378a84215a6d9ab0cc4159f7fa766fb1598256db3cc1590cafdf01a1589705818ca1582157c2ac3157aba6a22e815735f21fe1b156c03a3b9431564a7ef5142155d4c04c2f91555efe40b4e154e938d272315473700135b153fda3cccd515387d435076153120139b201529c2ada9b215226511790f151b073f0616))
 else (if i < 14 then (if i < 13 then 0x18bc028e6e2f18b4bf11e9ac18ad7b60a10e18a6377a9159189ef35fb78f1897af1010ad18906a8b99b7188925d24fab1881e0e42f8a187a9bc13655187356696109186c10dcaca81864cb1b162d185d85249a9b18563ef936ee184ef898e8261847b203ab3e18406b397d371839243a5b0c1831dd0641bc182a959d2e4218234dff1d9d181c062c0cc71814be23f8bd180d75e6de7d18062d74bb0017fee4cd8b4217f79bf14c3f17f052dffaf217e90999945317e1c01e156017da766d7b1117d32c87c26017cbe26ce84517c4981ce9bf17bd4d97c3c017b602dd734417aeb7edf54617a76cc946bb17a0216f649b1798d5e04be117918a1bf97f178a3e226a711782f1f39bad177ba58f8a27177458f632da176d0c2792b91765bf23a6bc175e71ea6bd61757247bdefe174fd6d7fd2a174888fec34d17413af02e5f1739ecac3b5017329e32e717172b4f842ea6172400a00ef3171cb18684f0171562378d8f170e12b325c61706c2f94a8316ff7309f8be16f822e52d6316f0d28ae569
 else 0x1a8b370aa7c51a8400a701301a7cca0f54221a7593439dac1a6e5c43dae01a67251008cf1a5feda8248a1a58b60c2b1f1a517e3c19a31a4a4637ed211a430dffa2aa1a3bd59337501a349cf2a81e1a2d641df2261a262b1512741a1ef1d8061b1a17b866ca241a107ec15b9f1a0944e7b79a1a020ad9db2219fad097c34319f396216d0d19ec5b76d58a19e52097f9c719dde584d6d119d6aa3d69b119cf6ec1af7719c83311a52c19c0f72d47da19b9bb14948f19b27ec7885219ab4246203219a405905932199cc8a6306419958b87a2ce198e4e34ad78198710ad4d6c197fd2f17fb6197895014158197156dc8f62196a188366d61962d9f5c4bf195b9b33a62519545c3d080d194d1d11e7811945ddb24186193e9e1e132119375e55595c19301e58113b1928de2637c419219dbfc9fd191a5d24c4ed19131c552596190bdb50e8fe19049a180c2918fd58aa8c1e18f6170865df18eed531966f18e793261ad218e050e5f00e18d90e71132318d1cbc7811518ca88e936e518c345d63197)
 else (if i < 15 then 0x1c572b48f66a1c5001cf471e1c48d8224b031c41ae41ff391c3a842e60e31c3359e76d211c2c2f6d21101c2504bf79d41c1dd9de748b1c16aeca0e541c0f838244501c085807139e1c012c58795b1bfa007672a71bf2d460fc9f1beba81814641be47b9bb7111bdd4eebe1c41bd62208919d1bcef4f1c3b81bc7c7a7752f1bc09a29a3201bb96c784aab1bb23e9368e61bab107afaf21ba3e22efdea1b9cb3af6ee71b9584fc4b061b8e56158f611b8726fb39141b7ff7ad453a1b78c82bb0ea1b71987679421b6a688d9b581b63387114481b5c0820e12a1b54d79cff191b4da6e56b2a1b4675fa22791b3f44db221e1b381388672d1b30e201eec41b29b047b5f51b227e59b9db1b1b4c37f78c1b1419e26c1e1b0ce75914a91b05b49bee411afe81aaf5fe1af74e8628f61af01b2d843c1ae8e7a104e81ae1b3e0a8101ada7fec6ac61ad34bc44a1e1acc176843301ac4e2d8530e1abdae1476cb1ab6791cab7b1aaf43f0ee331aa80e913c061aa0d8fd92041a99a335ed441a926d3a4ad3
 else 0x1e1feae31aab1e18ce2576331e11b1353abd1e0a941265751e0376bcf38c1dfc5934e2311df53b7a2e971dee1d8cd5ea1de6ff6cd55b1ddfe11a2a161dd8c294d14d1dd1a3dcc82c1dca84f20be21dc365d4999c1dbc46846e891db5270187d61dae074be2b01da6e7637c431d9fc74851be1d98a6fa604b1d918679a5181d8a65c61d501d8344dfc6201d7c23c69cb11d75027a9e301d6de0fbc7c81d66bf4a16a41d5f9d6587ee1d587b4e18d11d515903c6761d4a36868e091d4313d66cb11d3bf0f35f991d34cddd63ea1d2daa9476cb1d26871895671d1f6369bce81d183f87ea711d111b731b2d1d09f72b4c451d02d2b07ade1cfbae02a4211cf48921c5351ced640ddb401ce63ec6e3681cdf194cdad51cd7f39fbeab1cd0cdbf8c111cc9a7ac402b1cc28165d8211cbb5aec51171cb4343fa8321cad0d5fda981ca5e64ce5691c9ebf06c5cc1c97978d78e61c906fe0fbd81c8948014bc81c821fee65d81c7af7a8472a1c73cf2eece21c6ca68254231c657da27a0c1c5e548f5bc4))))
 else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x1fe581352b491fde710698791fd760a620b61fd05013c13f1fc93f4f77561fc22e5940351fbb1d31191c1fb40bd6ff4b1facfa4aeffe1fa5e88ce8721f9ed69ce5e71f97c47ae5981f90b226e4c31f899fa0e0a41f828ce8d6791f7b79fec37b1f7466e2a4e91f6d539477fe1f66401439f61f5f2c61e80c1f58187d7f7c1f510466fd7f1f49f01e5f501f42dba3a22b1f3bc6f6c3491f34b217bfe31f2d9d0695361f2687c340781f1f724dbee51f185ca60db51f1146cc2a201f0a30c011601f031a81c0ac1efc0411353e1ef4ed6e6c4b1eedd699630e1ee6bf9216bb1edfa858848d1ed890eca9b91ed1794e83751eca617e0ef71ec3497b49791ebc3146302e1eb518dec04c1eae0044f70a1ea6e778d19c1e9fce7a4d371e98b54967111e919be61c5f1e8a82506a531e8368884e231e7c4e8dc5031e753460cc261e6e1a0160c01e66ff6f80061e5fe4ab27271e58c9b453581e51ae8b01ce1e4a932f2fb61e4377a0da481e3c5bdffeb01e353fec9a241e2e23c6a9d31e27076e2af0
 else 0x21a7f95f473421a0f593b9762199f196f5302192ed68f7af218be909be3e2184e479462a217ddfb78cc22176dac48f53216fd5a04b252168d04abd882161cac3e3c8215ac50bbb2f2153bf224108214cb907729f2145b2bb4d3d213eac3dce312137a58ef2c121309eaeb83d2129979d1be92122905a1b11211b88e5b3002114813fe0ff210d7968a2562106715ff44d20ff6925d43220f860ba3f4520f1581d32d520ea4f4eac2820e3464ea88820dc3d1d253820d533ba1f8320ce2a2594af20c7205f820420c01667e4c620b90c3eba3f20b201e3ffb320aaf757b26820a3ec99cfa5209ce1aa54af2095d6893ecb208ecb368b3f2087bfb2374e2080b3fc403f2079a814a35620729bfb5dd6206b8fb06d0220648333ce23205d76857e77205669a57b45204f5c93c1ce20484f504f55204141db211f203a343434692033265b867b202c1851149420250a14dbf6201dfba6d9e42016ed070b9d200fde356e642008cf31ff7b2001bffcbc201ffab095a1931ff3a0fcad151fec9131dbe8)
 else (if i < 19 then 0x23675e4738c4236066b389b523596eef4ef7235276fa85e8234b7ed52be52344867f3e45233d8df8ba65233695419da0232f9c59e54e2328a3418ecb2321a9f89770231ab07efc972313b6d4bb9c230cbcf9d1d52305c2ee3c9b22fec8b1f94922f7ce45053722f0d3a75dba22e9d8d9002e22e2ddd9e9ea22dbe2aa184722d4e749889822cdebb8383a22c6eff6248022bff4034ac422b8f7dfa85a22b1fb8b3a9722aaff05fed622a4024ff26b229d056912ab229608515ceb228f0b08ce8322880d8f64c522810fe51d09227a1209f49e227313fde8e0226c15c0f71e226517531cae225e18b456e3225719e4a31322501ae3fe8c22491bb266a622421c4fd8b5223b1cbc520622341cf7cfef222d1d024fc322261cdbced4221f1c844a7022181bfbbfed22111b422c9b220a1a578dcb2203193be0ce21fc17ef22f221f51671518d21ee14c269ec21e712e2695f21e010d14d3721d90e8f12c121d20c1bb75221cb0977383221c406a192b521bd039ac42821b60062c9db21aefcf9a11b
 else 0x2523ba9a0abd251ccf13f3e62515e35df8ca250ef77816d525080b624b6c25011f1c93fa24fa32a6ede724f34601569b24ec592bcb7f24e56c2649fa24de7ef0cf7324d7918b595224d0a3f5e4fd24c9b6306fdd24c2c83af75624bbda1578d324b4ebbff1b424adfd3a5f6524a70e84bf4a24a01f9f0ec6249930894b41249241437221248b51cd80ca24846227749f247d72514b072476824b0166246f9214951d2468a1ae03962461b1174a31245ac05066512453cf59555a244cde3214b22445ecdaa1b9243efb52f9d12438099b1a5f243117b300c2242a259aaa5d242333521495241c40d93cca24154e30205b240e5b56bcad2407684d0f1e24007513150f23f981a8cbe323f28e0e30fa23eb9a4341af23e4a647fb6923ddb21c5b8223d6bdc05f5c23cfc934045823c8d47747d423c1df8a272e23baea6c9fc323b3f51eaef523acffa0521f23a609f186a2239f141249da23981e029925239127c271e0238a3151d16823833ab0b519237c43df1a5423754cdcfe70236e55aa5ecc))
 else (if i < 22 then (if i < 21 then 0x26dd18cd8fa826d6392ba48326cf595a792926c8795a0b0e26c1992a57a826bab8cb5c6e26b3d83d16d426acf77f844d26a61692a256269f35766e5d2698542ae5db269172b00644268a9105cd092683af2c379f267ccd2343802675eaeaee19266f088334e2266825ec154c266143258cca265a602f98d126537d0a36d2264c99b564412645b6311e90263ed27d632f2637ee9a2f9426310a87812e262a26455570262341d3a9c9261c5d327bae26157861c88d260e93618dd62607ae31c8fd2600c8d2776f25f9e343969e25f2fd8523fb25ec17971cf125e531797ef525de4b2c477325d764af73de25d07e03019d25c99726ee2725c2b01b36e625bbc8dfd94b25b4e174d2bf25adf9da20b725a7120fc09b25a02a15afd9259941ebebe225925992721e258b71093fff2584885052ee257d9f67a8592576b64f3daa256fcd0710512568e38f1db42561f9e76342255b100fde68255426088c8f254d3bd16b212546516a778b253f66d3af3825387c0d0f8e2531911695fa252aa5f03fe7
 else 0x28938321dc18288caf3b84442885db268d02287f06e2f3d228783270b63928715dcfd1b8286a890043d42863b4020a0c285cded521e72856097988e3284f33ef3c8428485e363a492841884e7fb6283ab2380a4c2833dbf2d78b282d057ee4f328262edc3008281f580ab6482818810a75332811a9db6a49280ad27d930a2803faf0ecf827fd2335758f27f64b4b2a4e27ef733208b827e89aea0e4827e1c273387e27dae9cd84d927d410f8f0d727cd37f579f427c65ec31db227bf8561d98927b8abd1aafa27b1d2128f8327aaf82484a127a41e0787cc279d43bb968527966940ae49278f8e96cc922788b3bdeedc2781d8b612a2277afd7f3564277422195499276d46846dbe27666ac07e4d275f8ecd83c02758b2ab7b942751d65a6344274af9da384627441d2af818273d404ca0312736633f2e0d272f86029f232728a896f0ee2721cafc20e5271aed322c8227140f39113f270d3110cc91270652b95bf326ff7432bcdd26f8957cecc326f1b697e92226ead783af6c26e3f8403d1c)
 else (if i < 23 then 0x2a4703a2b4662a403b5025ff2a3972cf95c02a32aa21013a2a2be14465fb2a251839c1922a1e4f0111912a17859a53832a10bc0584fa2a09f242a3842a032851acae29fc5e329e0929f593e5752029eec96a2f8229e7fec0cabd29e133e9445d29da68e399f329d39dafc90929ccd24dcf2b29c606bda9e729bf3aff56ca29b86f12d35f29b1a2f81d3629aad6af31d429a40a380ecb299d3d92b1a4299670bf17e9298fa3bd3f262988d68d24e82982092ec6b7297b3ba2221e29746de734a7296d9ffdfbdf2966d1e6754e296003a09e7c2959352c74f629526689f645294b97b91fee2944c8b9ef7d293df98c627b29372a30766e29305aa628e029298aed775d2922bb065f67291beaf0de8a29151aacf249290e4a3a983129077999cdc42900a8ca908d28f9d7ccde1028f306a0b3d528ec35460f6128e563bcee3f28de92054ded28d7c01f2bf828d0ee0a85e028ca1bc7592d28c34955a36528bc76b5620e28b5a3e692a928aed0e932bc28a7fdbd3fcd28a12a62b760289a56d996f7
 else 0x2bf7a428ee4d2bf0e743287f2bea2a2ffb5a2be36cef64752bdcaf81616f2bd5f1e5efe32bcf341d0d6d2bc87626b7a92bc1b802ec2f2bbaf9b1a89c2bb43b32ea8c2bad7c86af942ba6bdacf5562b9ffea5b9662b993f70f9622b92800eb2e22b8bc07ee37f2b8500c188d42b7e40d6a0772b7780be28062b70c0781d162b6a00047d3f2b633f63461d2b5c7e9475452b55bd9808522b4efc6dfcd92b483b1650732b41799100b72b3ab7de0b3b2b33f5fd6d9b2b2d33ef25692b2671b3303d2b1faf498bb02b18ecb235522b1229ed2ac12b0b66fa698d2b04a3d9ef502afde08bb99b2af71d0fc6072af0596612292ae9958e9b932ae2d1895fde2adc0d565c9b2ad548f58f612ace8466f5c22ac7bfaa8d552ac0fac053aa2aba35a846582ab3706262f02aacaaeea7072aa5e54d102d2a9f1f7d9bfb2a98598047fd2a91935511c92a8accfbf6f42a840674f5092a7d3fc0099e2a7678dd32452a6fb1cc6c8f2a68ea8db60c2a6223210c512a5b5b866cea2a5493bdd56c2a4dcbc74365)))
 else (if i < 28 then (if i < 26 then (if i < 25 then 0x2da56e5bc6f32d9ebcbc8cbc2d980af082a62d9158f7a6582d8aa6d1f5792d83f47f6db22d7d42000ca72d768f53d0022d6fdc7ab56b2d692974ba862d627641dcfe2d5bc2e21a752d550f5570932d4e5b9bdcfe2d47a7b55d5b2d40f3a1ef522d3a3f6190882d338af43e9f2d2cd659f7412d262192b80f2d1f6c9e7eb12d18b77d48cb2d12022f13ff2d0b4cb3ddf42d04970ba44c2cfde13664ad2cf72b341cb82cf07504ca132ce9bea86a602ce3081efb452cdc51687a602cd59a84e5562ccee37439cb2cc82c3675612cc174cb95b82cbabd3398752cb4056e7b372cad4d7c3ba12ca6955cd7572c9fdd104bf42c99249697212c926befb6772c8bb31ba79c2c84fa1a682f2c7e40ebf5d02c7787904e1f2c70ce076ebe2c6a1451554b2c635a6dff642c5ca05d6aad2c55e61f94c22c4f2bb47b422c48711c1bcc2c41b65674002c3afb63817a2c34404341d92c2d84f5b2c02c26c97ad1c42c200dd29c8c2c1951fd10ae2c1295fa2bca2c0bd9c9eb812c051d6c4d6a2bfe60e14f24
 else 0x2f506bb22dd22f49c53400e92f431e8998a92f3c77b2f2c52f35d0b00cee2f2f2980e4db2f288225783a2f21da9dc4c32f1b32e9c8262f148b0980172f0de2fcea462f073ac404662f00925ecc2c2ef9e9cd3f472ef3410f5b672eec98251e3f2ee5ef0e85822edf45cb8edd2ed89c5c38062ed1f2c07eab2ecb48f8607b2ec49f03db282ebdf4e2ec622eb74a9591db2eb0a01bc93f2ea9f57590402ea34aa2e48d2e9c9fa3c3d42e95f4782bc72e8f49201a102e889d9b8c642e81f1ea806c2e7b460cf3da2e749a02e45a2e6dedcc4f9c2e674169334a2e6094d98d162e59e81d5aaa2e533b3499b62e4c8e1f47e62e45e0dd62e62e3f336ee8642e3885d3d60c2e31d80c298a2e2b2a17e08a2e247bf6f8ba2e1dcda96fc32e171f2f43512e10708871132e09c1b4f6af2e0312b4d1d32dfc6388002b2df5b42e7f5f2def04a84d1b2de854f567092de1a515cad52ddaf50976222dd444d066a32dcd946a99fc2dc6e3d80ddb2dc03318bfe32db9822cadc02db2d113d51e2dac1fce339f)
 else (if i < 27 then 0x30f8a57404e530f209f220ce30eb6e44930930e4d26b595630de3666717130d79a35d91c30d0fdd98e1530ca61518e1730c3c49dd6e230bd27be663230b68ab339cb30afed7c4f6230a95019a4ba30a2b28b378e309c14d1059b309576eb0ca0308ed8d94a5630883a9bbc7a30819c3260cc307afd9d350430745edc36e0306dbfef641b306720d6ba6e30608192379b3059e221d957305342859d60304ca2bd816f304602c98342303f62a9a0913038c25dd716303221e6248b302b814286ac3024e072fb32301e3f777fd430179e50124e3010fcfcb05a300a5b7d57af3003b9d206092ffd17fab91e2ff675f76ea42fefd3c824592fe9316cd7f22fe28ee587282fdbec322fb22fd54952cf492fcea64763a52fc8030fea792fc15fac61822fbabc1cc6732fb4186117022fad747950ea2fa6d06571de2fa02c2577952f9987b95fc62f92e32128252f8c3e5cce692f85996c50492f7ef44fab782f784f06ddab2f71a991e4982f6b03f0bdf42f645e2367742f5db829decc2f57120421ae
 else 0x329e24bb568a32979411abd23291033ce64b328a723d03c03283e11201fa327d4fbbdec33276be3a97e532702c8e2b2832699ab69655326308b3d738325c7685eb943255e42cd135324f51a885e63248bef9076c32422c1e538c323b99186815323505e742c9322e728ae1723227df0341d632214b5061be321ab7723ef032142368d734320d8f34284d3206fad4300632006648ec2331f9d1925a6a31f33cb078a331eca7a3449031e6126abbfa31df7d06dca631d8e777a45931d251bd10d631cbbbd71fe631c525c5cf4b31be8f891cc931b7f921062731b1628d892831aacbcea38f31a434e45320319d9dce95a13197068d68d331906f20ca7e3189d788b86031833fc5303e317ca7d62fd931760fbbb4f8316f7775bd5a3168df0446c0316246674ef2315bad9ed3ad315514aad2b4314e7b8b49ca3147e24036b0314148c99727313aaf2768f031341559a9c9312d7b60577a3126e13b6fbd312046eaf0553119ac6ed704311311c72187310c76f3cda03105dbf4d90d30ff40ca418e))
 else (if i < 30 then (if i < 29 then 0x3440f2758184343a6c80b1243433e661521b342d601762403426d9a2df6734205303c7633419cc3a180934134545cf2d340cbe26eaa4340636dd684033ffaf6945d533f927ca813633f2a001183633ec180d08a833e58fee506133df07a4ed3033d87f30dcec33d1f6921d6333cb6dc8ac6933c4e4d487d133be5bb5ad6c33b7d26c1b0c33b148f7ce7f33aabf58c59c33a4358efe32339dab9a76103397217b2b0a339097311aee338a0cbc438d3383821ca2b8337cf752364133766c5cfbf4336fe13cf1a2336955f2151d3362ca7c6433335c3edbdcb43355b3107c6d334f271a412e33489af928c933420ead3107333b823657bb3334f5949ab2332e68c7f7b93327dbd06ca033214eadf733331ac1609540331433e84494330da64502ff33071876ce4a33008a7da44632f9fc5982be32f36e0a677c32ecdf90505232e650eb3b0932dfc21b256d32d933200d4932d2a3f9f06c32cc14a8cc9f32c5852c9faf32bef585676732b865b3219132b1d5b5cbf732ab458d646832a4b539e8a9
 else 0x35e117645b6a35da9c01b24f35d42075040d35cda4be4e8335c728dd8f8d35c0acd2c50c35ba309dece035b3b43f04e435ad37b60af935a6bb02fcfa35a03e25d8cc3599c11e9c45359343ed4547358cc691d1ad3586490c3f57357fcb5c8c2135794d82b5e83572cf7eba89356c515097e03565d2f84bcb355f5475d4243558d5c92ecb355256f25998354bd7f15269354558c6171a353ed970a585353859f0fb883531da4716fe352b5a72f5be3524da7495a7351e5a4bf4923517d9f9105b3511597be6db350ad8d475eb35045802bb6a34fdd706b52d34f755e0610e34f0d48fbcea34ea5314c69a34e3d16f7bf534dd4f9fdad434d6cda5e11134d04b818c8534c9c932db0834c346b9ca7534bcc41658a034b64148836534afbe50489934a93b2da61234a2b7e099b1349c346921433495b0c73aa6348f2cfae3ac3488a9041a30348224e2dc09347ba097270a34751c20f90c346e97804fe2346812b5296a34618dbf8372345b089f5bd534548354b066344dfddf7efa3447783fc567)
 else (if i < 31 then 0x377e9c1f49fa37782b2cbcb73771ba10b134376b48cb255b3764d75c1716375e65c3844e3757f4016aec37518215c8d6374b10009bf837449dc1e23a373e2b5999823737b8c7bfbb3731460c52cb372ad327509a37246018b70f371dece084153717797eb58f371105f34965370a923e3d8237041e5f8fc736fdaa573e1c36f73625466d36f0c1c9a69836ea4d445c8a36e3d895662736dd63bcc15336d6eeba6bf536d0798e63f336ca0438a73136c38eb9339536bd1910070636b6a33d1f6836b02d407a9d36a9b71a168d36a340c9f11a369cca50082a369653ac59a1368fdcdee362368965e7a3523682eec69753367c777bbd48367600071317366f886896a3366910a045cd366298ae1e79365c20921e883655a84c43e0364f2fdc8c603648b742f5ec36423e7f7e64363bc59223b036354c7ae3aa362ed339bc37362859ceab393621e039ae8e361b667ac41c3614ec91e9c1360e727f1d5e3607f8425cd336017ddba60235fb034af6ca35f488904d0c35ee0daba6a835e7929d017c
 else 0x391989145391391322707a24390cbba3a6da390654add7a738ffed8f0a8338f986473d5a38f31ed66e2238ecb73c9ace38e64f79c15038dfe78ddf9b38d97f78f3a138d3173afb5438ccaed3f4a538c64643dd8738bfdd8ab3eb38b974a875c538b30b9d210238aca268b39638a6390b2b70389fcf848684389965d4c2c23892fbfbde17388c91f9d675388627cea9cf387fbd7a5613387952fcd92f3872e8563118386c7d865bb83866128d5703385fa76b20e538593c1fb74e3852d0ab182e384c650d41743845f946310c383f8d55e4e73839213c5af33832b4f99120382c488d85583825dbf8358b381f6f399fa838190251c19b381295409951380c280624b93805baa261bf37ff4d154e5137f8df5ee85a37f2717f2dc837ec03761c8637e59543b28237df26e7eda837d8b862cbe637d249b44b2437cbdadc694e37c56bdb245237befcb07a1b37b88d5c689337b21ddeeda537abae38073e37a53e67b345379ece6defaa37985e4aba543791edfe112a378b7d87f21f37850ce85b15)))))
 else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0x3ab1e68927273aab8a1338ef3aa52d74d2c93a9ed0adf2b23a9873be96aa3a9216a6bca83a8bb96662b03a855bfd86b73a7efe6c26bd3a78a0b240bd3a7242cfd2b33a6be4c4da9e3a65869156763a5f283544373a58c9b0a1de3a526b036d643a4c0c2da4c63a45ad2f45fe3a3f4e084f093a38eeb8bddd3a328f40907a3a2c2f9fc4d73a25cfd658ed3a1f6fe44ab93a190fc998343a12af863f563a0c4f1a3e1b3a05ee85927c39ff8dc83a7139f92ce233f439f2cbd37cff39ec6a9c138839e6093bf58939dfa7b320fd39d9460193d839d2e4274c1639cc822447ad39c61ff8849439bfbda400c639b95b26ba3a39b2f880aee339ac95b1dcbe39a632ba41be399fcf99dbde39996c50a90f399308dea74d398ca543d48f398641802ec5397fdd93b3ec3979797e61f93973154036de396cb0d9309439664c494d0f395fe7908a47395982aee62e39531da45eba394cb870f1e3394653149d9a393fed8f5fd8393987e1368e3933220a1fb0392cbc0a1934392655e1210d391fef8f3531
 else 0x3c47bc9c1c203c416a33ebee3c3b17a3c3583c34c4eba0643c2e720b81143c281f0363743c21cbd345863c1b787b25513c1524fb00dd3c0ed152d62c3c087d82a3463c02298a66303bfbd56a1cee3bf58121c5873bef2cb15dfd3be8d818e4563be2835856993bdc2e6fb2c83bd5d95ef6e73bcf842620fe3bc92ec52f0c3bc2d93c1f183bbc838aef233bb62db19d343bafd7b0274c3ba981868b703ba32b34c7a23b9cd4bad9e53b967e18c03d3b90274e78ab3b89d05c01323b83794157d63b7d21fe7a973b76ca9367783b7073001c7b3b6a1b4497a33b63c360d6ef3b5d6b54d8633b5713209a003b50bac419c63b4a623f55b83b4409924bd43b3db0bcfa1d3b3757bf5e943b30fe9977363b2aa54b42083b244bd4bd093b1df235e6373b17986ebb933b113e7f3b1c3b0ae46762d33b048a2730b73afe2fbea2c83af7d52db7023af17a746b693aeb1f92bdf83ae4c488acad3ade695635893ad80dfb56893ad1b2780dae3acb56cc58f23ac4faf836593abe9efba3d93ab842d69f74)
 else (if i < 35 then 0x3ddb13452a3d3dd4cacb22863dce82299f9b3dc839609f883dc1f07020613dbba75820343db55e189d103daf14b195023da8cb23061c3da2816cee6e3d9c378f4c013d95ed8a1cea3d8fa35d5f363d89590910f23d830e8d302c3d7cc3e9baf23d76791eaf523d702e2c0b5d3d69e311cd1c3d6397cff29f3d5d4c6679f13d5700d561233d50b51ca6403d4a693c47553d441d34426d3d3dd10495973d3784ad3edf3d31382e3c513d2aeb878bfb3d249eb92be53d1e51c31a1e3d1804a554b23d11b75fd9a93d0b69f2a7133d051c5dbaf83cfecea113673cf880bcae673cf232b08a053cebe47ca44b3ce59620fb433cdf479d8cf83cd8f8f257783cd2aa1f58c73ccc5b248ef33cc60c01f8023cbfbcb792033cb96d455afc3cb31dab50fa3caccde972013ca67dffbc1b3ca02dee2d563c99ddb4c3b73c938d537d483c8d3cca58113c86ec1952193c809b40696a3c7a4a3f9c0d3c73f916e8083c6da7c64b653c67564dc4283c6104ad505c3c5ab2e4ee083c5460f49b333c4e0edc55e2
 else 0x3f6bf256da013f65b3abf9243f5f74da17f63f5935e134973f52f6c14d1a3f4cb77a5f9b3f46780c6a323f4038776af53f39f8bb5ffd3f33b8d847633f2d78ce1f403f27389ce5a73f20f84498b43f1ab7c5367b3f14771ebd173f0e36512a9d3f07f55c7d243f01b440b2c33efb72fdc98f3ef53193bfa23eeef00293103ee8ae4a41f13ee26c6aca593edc2a642a603ed5e836601a3ecfa5e1699e3ec9636545013ec320c1f05a3ebcddf769bc3eb69b05af3e3eb057ecbef43eaa14ac96f33ea3d145354e3e9d8db6981d3e974a00bd733e910623a3653e8ac21f48063e847df3a9693e7e39a0c5a53e77f5269aca3e71b08526ef3e6b6bbc68273e6526cc5c823e5ee1b502183e589c7656f83e52571059383e4c118306e93e45cbce5e1c3e3f85f25ce83e393fef015b3e32f9c449883e2cb37233853e266cf8bd5f3e202657e52c3e19df8fa8f73e1398a006da3e0d5188fcdf3e070a4a891d3e00c2e4a9a13dfa7b575c7d3df433a29fc33dedebc671823de7a3c2cfcb3de15b97b8af))
 else (if i < 38 then (if i < 37 then 0x40fa617f2db040f42c85026140edf7644f7240e7c21d130540e18caf4b3b40db571af63640d52160121940ceeb7e9cff40c8b576950f40c27f47f86840bc48f2c52b40b61276f97440afdbd4936a40a9a50b912a40a36e1bf0d3409d3705b0884096ffc8ce684090c8654892408a90db1d264084592a4a40407e2152ce044077e954a68e4071b12fd202406b78e44e79406540721a14405f07d932f14058cf19972f4052963344ee404c5d263a4b404623f27563403fea97f4544039b116b53d4033776eb63a402d3d9ff56a402703aa70ea4020c98e26d9401a8f4b1551401454e13a6f400e1a5094514007df9921134001a4baded53ffb69b5cbaf3ff52e89e5bf3feef3372b203fe8b7bd99f13fe27c1d304a3fdc4055ec4b3fd60467cc0c3fcfc852cda63fc98c16ef3d3fc34fb42ee63fbd132a8aba3fb6d67a00da3fb099a28f5d3faa5ca4345d3fa41f7eedf83f9de232ba453f97a4bf975e3f916725835f3f8b29647c623f84eb7c807c3f7ead6d8dd13f786f37a2713f7230dabc78
 else 0x42866848835d42803ce1292f427a1153bde44273e5a03fa4426db9c6ac9942678dc702ef426161a140cb425b3555645c425508e36bc7424edc4b553a4248af8d1eda424282a8c6d4423c559e4b4d4236286daa72422ffb16e26a4229cd99f15942239ff6d570421d722d8cd24217443e15a9421116286e1b420ae7ec94524204b98a867441fe8b0242ac41f85c53c71c41f22d7f11f341ebfe84215041e5cf62f36041dfa01b864841d970add82f41d34119e73b41cd115fb19641c6e17f356141c0b17870c441ba814b61e941b450f806f441ae207e5e0641a7efde654d41a1bf181aeb419b8e2b7d0541955d1889be418f2bdf3f3f4188fa7f9bae4182c8f99d2c417c974d41e14176657a87f0417033816d7f416a0161f0b14163cf1c0fab415d9cafc89341576a1d19874151376400b2414b04847c344144d17e8a32413e9e5228cf41386aff562f413237861073412c03e655c14125d020243c411f9c337a0341196820553c411333e6b409410cff86948c4106cafff4e741009652d33e)
 else (if i < 39 then 0x44100e1a701e4409ec288c244403ca110b6d43fda7d3ec2b43f785712c9143f162e8cace43eb403ac51a43e51d6719a343defa6dc69d43d8d74eca3643d2b40a22a543cc909fce1943c66d0fcac143c0495a16d443ba257eb07f43b4017d95f243addd56c56343a7b90a3cfd43a19497faf5439b6ffffd7943954b4242ba438f265ec8e7438901558e354382dc2690ce437cb6d1cee64376915746aa43706bb6f64c436a45f0dbf943642004f5e3435df9f342354357d3bbbf244351ad5e6ada434b86db438843456032475c433f396374844339126ec9314332eb54438d432cc413e1cc43269cada21843207521829d431a4d6f8190431425979d14430dfd99d3614307d576229f4301ad2c88fa42fb84bd04a442f55c2793c642ef336c348f42e90a8ae52942e2e183a3c442dcb8566e8a42d68f0343a842d0658a214c42ca3beb059f42c41225eecf42bde83adb0542b7be29c87042b193f2b53c42ab69959f9042a53f12859b429f146965874298e99a3d7f4292bea50baf428c9389ce3f
 else 0x45975a3a94be459141a1523e458b28e2e54f45850fff4c2c457ef6f685104578ddc88e374572c47565d6456caafd0a2e4566915f79754560779cb1e4455a5db4b1ba455443a7772c454e2975007545480f1d4bd14541f4a05775453bd9fe219e4535bf36a884452fa449ea5c45298937e56745236e0097d7451d52a3ffe9451737221bd245111b7ae9cc450affae680e4504e3bc94d444fec7a56e5044f8ab68f2bd44f28f07205344ec727ff54c44e655d36fdd44e039018e3944da1c0a4e9d44d3feedaf4044cde1abae5844c7c4444a1a44c1a6b780bf44bb8905507c44b56b2db78744af4d30b41944a92f0e446744a310c666a5449cf259190b4496d3c659cf4490b50e2727448a96307f464484772d6063447e5804c8b6447838b6b66f4472194327c5446bf9aa1af04465d9eb8e23445fba077f8f445999fded6d445379ced5ef444d597a374b444739000fb5444118605d61443af79b1e814434d6b05149442eb59ff3ef4428946a04a44422730e819e441c518d690d44162fe6b927)))
 else (if i < 44 then (if i < 42 then (if i < 41 then 0x471c53cd6c18471644707961471034eecc86470a254863c74704157d3d6846fe058d57ac46f7f578b0d046f1e53f471f46ebd4e118d546e5c45e243746dfb3b6678646d9a2e9e10346d391f88ef046cd80e26f9046c76fa7812246c15e47c1e946bb4cc3302646b53b19ca1a46af294b8e0446a917587a2846a305408cc6469cf303c41d4696e0a21e6d4690ce1b99f8468abb7034ff4684a89fedc0467e95aac27b46788290b17146726f51b8e1466c5bedd70b466648650a2e466034b7508b465a20e4a85e46540ced0fe6464df8d085664647e48f07194641d0289340463bbb9d28194635a6ecc3e1462f921764d846297d1d093b462367fdaf49461d52b9553f46173d4ff95d461127c199df460b120e35014604fc35c90245fee638542145f8d015d49945f2b9ce48a745eca361ae8a45e68cd0047a45e0761948ba45da5f3d798245d4483c951145ce311699a345c819cb857145c2025b56bb45bbeac60bbc45b5d30ba2ad45afbb2c19ce45a9a3276f5645a38afda186459d72aeae96
 else 0x489f01d7135d4898fb9a9eb54892f539de37488ceeb4d02e4886e80b72e04880e13dc49c487ada4bc3ab4874d3356e58486ecbfac2ea4868c49bbfac4862bd1862e9485cb570aaec4856ada495fa4850a5b4225f484a9d9f4e65484495661853483e8d087e74483884867f1248327be01874482c731548e048266a260ea2482061126804481a57da534948144e7dcebf480e44fcd8a748083b576f514802318d90fd47fc279f3bf947f61d8c6e8d47f0135526f947ea08f9638c47e3fe79228747ddf3d4623647d7e90b20df47d1de1d5cc647cbd30b143547c5c7d4457347bfbc78eec347b9b0f90e6b47b3a554a2b647ad998ba9e647a78d9e224547a1818c0a14479b75555f9b479568fa2120478f5c7a4ce747894fd5e1394783430cdc57477d361f3c894777290d001247711bd62537476b0e7aaa3f476500fa8d6b475ef355cd034758e58c674b4752d79e5a84474cc98ba4f74746bb5444e44740acf8388f473a9e777e3f47348fd21435472e8107f8b6472872192a0547226305a664)
 else (if i < 43 then 0x4a1f6b3c0c824a196e04c1244a1370a9964f4a0d732a8a574a0775879b8e4a0177c0c84349fb79d60ecc49f57bc76d7849ef7d94e29a49e97f3e6c8449e380c4098449dd8225b7f149d78363761649d1847d424749cb85731ad449c58644fe1149bf86f2ea4c49b9877cddd649b387e2d6fd49ad8824d41549a78842d36c49a1883cd355499b8812d21c499587c4ce15498f8752c58c498986bcb6d249838602a037497d8524800c49778422549c497182fc1c39496b81b1d531496580437dd5495f7eb1147049597cfa975649537b2004d0494d79215b30494776fe98c3494174b7bbd6493b724cc2ba49356fbdabbd492f6d0a752949296a331d4e49236737a27a491d641802fa491760d43d1c49115d6c4f2b490b59e037774905562ff44b48ff525b83f648f94e62e4c348f34a4614fe48ed460512f748e7419fdcf448e13d16714a48db3868ce3d48d53396f21f48cf2ea0db3548c9298687d448c32447f64348bd1ee524c948b7195e11ba48b113b2bb5c48ab0de31ffa48a507ef3de0
 else 0x4b9d96c1faf54b97a274fe284b91ae048c634b8bb970a4004b85c4b943584b7fcfde68c64b79dae012a14b73e5be3f444b6df078ed084b67fb101a454b620583c5544b5c0fd3ec8f4b561a008e4c4b502409a8e74b4a2def3ab54b4437b142114b3e414fbd524b384acaaad24b32542208e64b2c5d55d5e64b266666102c4b206f52b60e4b1a781bc5e34b1480c13e054b0e89431cc94b0891a160874b0299dc07954afca1f3104b4af6a9e678fd4af0b1b640054aeab96263bb4ae4c0eae2714adec84fba804ad8cf90ea3d4ad2d6ae6ffe4accdda84a1a4ac6e47e76e64ac0eb30f4bb4abaf1bfc1e74ab4f82adcca4aaefe7243b04aa90495f4f54aa30a95eee84a9d10722fe24a97162ab6384a911bbf803e4a8b21308c474a85267dd8aa4a7f2ba763bb4a7930ad2bcf4a73358f2f374a6d3a4d6c4d4a673ee7e15e4a61435e8cc44a5b47b16ccd4a554be07fd24a4f4febc4224a4953d338134a435796d9f64a3d5b36a8244a375eb2a0ea4a31620ac29e4a2b653f0b914a25684f7a16))
 else (if i < 46 then (if i < 45 then 0x4d198b105aeb4d139f9349304d0db3f32b274d07c82fff2c4d01dc49c3a24cfbf04076ec4cf6041417654cf017c4a3724cea2b5219734ce43ebc77c64cde5203bccc4cd86527e6e74cd27828f4734ccc8b06e3d64cc69dc1b36a4cc0b05961914cbac2cdecac4cb4d51f53164caee74d93334ca8f958ab5f4ca30b4099f94c9d1d055d624c972ea6f3f84c9140255c1a4c8b518094244c8562b89a794c7f73cd6d734c7984bf0b734c73958d72d74c6da638a1fb4c67b6c097414c61c72551014c5bd766cd9e4c55e7850b714c4ff78008dc4c4a0757c43a4c44170c3be94c3e269d6e444c38360b59aa4c324555fc774c2c547d55084c26638161ba4c20726220e94c1a811f90f34c148fb9b0324c0e9e307d054c08ac83f5c64c02bab418d04bfcc8c0e4804bf6d6aa57344bf0e4706f454beaf2132b0f4be4ff9288ee4bdf0cee873a4bd91a2724534bd3273c5e934bcd342e34534bc740fca3f04bc14da7abc34bbb5a2f4a254bb566937d754baf72d4440b4ba97ef19c3f4ba38aeb8471
 else 0x4e934eb1334d4e8d6bea1da94e878900628e4e81a5f400624e7bc2c4f5914e75df7340824e6ffbfedf9a4e6a1867d1424e6434ae13e34e5e50d1a5e24e586cd285a94e5288b0b19e4e4ca46c28294e46c004e7ad4e40db7aee974e3af6ce3b484e3511fecc2a4e2f2d0c9fa34e2947f7b41c4e2362c007f44e1d7d6599974e1797e8676a4e11b2486fd54e0bcc85b1364e05e6a029fe4e000097d88c4dfa1a6cbb454df4341ed0914dee4dae16d44de8671a8c734de280642fd54ddc998aff5c4dd6b28ef9714dd0cb701c744dcae42e66cf4dc4fcc9d6e24dbf15426b124db92d9821c24db345caf95c4dad5ddaf0414da775c804d34da18d9235774d9ba53980914d95bcbde4864d8fd41f5fb94d89eb5df08b4d84027995624d7e19724ca24d78304814a84d7246faebe04d6c5d8ad0a54d6673f7c1614d608a41bc704d5aa068c0374d54b66ccb184d4ecc4ddb784d48e20befb64d42f7a706344d3d0d1f1d564d372274337e4d3137a6470c4d2b4cb556644d2561a15fe54d1f766a61f2)
 else (if i < 47 then 0x500ae811c2ac50050de72bef4fff339a54d54ff9592b3bc84ff37e99df3d4feda3e63d9f4fe7c910555b4fe1ee1824e54fdc12fdaaa94fd637c0e5154fd05c61d2954fca80e0719b4fc4a53cc0944fbec976bdee4fb8ed8e68154fb31183bd794fad3556bc874fa7590763ac4fa17c95b1554f9ba001a3f24f95c34b39eb4f8fe67271b44f8a097749b44f842c59c05b4f7e4f19d4144f7871b7834e4f729432cc754f6cb68badf34f66d8c226374f60fad633aa4f5b1cc7d4bd4f553e9707d74f4f6043cb684f4981ce1dda4f43a335fd984f3dc47b690f4f37e59e5eaa4f32069edcd24f2c277ce1f84f2648386c814f2068d17adb4f1a89480b6f4f14a99c1cac4f0ec9cdacf94f08e9dcbac14f0309c9446f4efd299348704ef7493ac5294ef168bfb9084eeb882222754ee5a761ffdb4edfc67f4fa54ed9e57a103a4ed4045240064ece2307dd744ec8419ae6e84ec2600b5ace4ebc7e5937924eb69c847b984eb0ba8d254d4eaad87333154ea4f636a3604e9f13d774914e993155a513
 else 0x51805d832728517a8bdc01665174ba12fea4516ee8281d575169161b5bf9516343ecb8fd515d719c32d951579f29c8025151cc9576ef514bf9df3e11514627071be15140540d0ed2513a80f1155c5134adb32df0512eda535704512906d18f0d5123332dd480511d5f6825d051178b8081705111b776e5d8510be34b517951060efdc2cc51003a8e383c50fa65fcb04250f49149295150eebc73a1e050e8e77c185b50e312628b3b50dd3d26f8f250d767c95ff250d19249beaf50cbbca8139b50c5e6e45d2a50c010fe99cd50ba3af6c7f950b464cce61d50ae8e80f2ae50a8b812ec1f50a2e182d0de509d0ad09f63509733fc561950915d05f378508b85ed75ed5085aeb2dbee507fd75623e95079ffd74c51507428365398506e5073382c5068788df8815062a0869305505cc85d062d5056f0115068505117a37026504b3f1363d95045666129ee503f8d8cc0d85039b49627095033db7d5aed502e02425af8502828e5259650224f65b93b501c75c4145150169c00354d5010c21a1a9b))))
 else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0x52f3b53b01a952edebfeaba952e822a0da5e52e259218c4352dc8f80bfd452d6c5be738b52d0fbdaa5e752cb31d5556452c567ae807d52bf9d6625af52b9d2fc437352b40870d84952ae3dc3e2aa52a872f5611152a2a80551fa529cdcf3b3e3529711c085405291466bc493528b7af570545285af5d86ff527fe3a4070c527a17c8eef852744bcc3d3e526e7fadf0585268b36e06be5262e70c7eef525d1a89576052574de48e8e5251811e22f2524bb43613055245e72c5d4252401a010022523a4cb3fa2052347f4549b2522eb1b4ed545228e402e37f5223162f2aaa521d4839c15152177a22a5ea5211abe9d6f1520bdd8f52db52060f13182252004075253f51fa71b578ac51f4a2d410de51eed3d0ec4f51e904ac097551e3356566ca51dd65fd02c551d79672dbe051d1c6c6f08e51cbf6f93f4c51c62709c68c51c056f884c951ba86c5787751b4b670a01051aee5f9fa0b51a9156184df51a344a73eff519d73cb26e75197a2cd3b085191d1ad79db518c006be1d951862f087176
 else 0x5464f5541477545f346a574f5459735f7ee95453b23389c6544df0e6766954482f78435554426de8ef0e543cac3878165436ea66dcef543128741c19542b6660341a5425a42b2375541fe1d4e8a7541a1f5d823554145cc4eea4540e9a0b2c705408d7303a1b54031434162c53fd5116bf2053f78dd8337a53f1ca7871b953ec06f7786353e6435545f453e07f91d8ee53dabbad2fd553d4f7a7492853cf3380236753c96f37bd1253c3aace14aa53bde64328ae53b82196f7a353b25cc9800553ac97dac05553a6d2cab71353a10d9962bf539b4846c1d8539582d2d2e0538fbd3d94545389f78704b1538431af227d537e6bb5ec335378a59b60545372df5f7d5d536d190241cd53675283ac2453618be3bae1535bc5226c835355fe3fbf865350373bb26a534a701643ae5344a8cf71d1533ee1673b4e533919dd9ea4533352329a52532d8a662cd75327c27854ad5321fa691055531c32385e4b531669e63d0b5310a172ab15530ad8dda6e7530510272efb52ff474f41ce52f97e55dde0)
 else (if i < 51 then 0x55d423cedd6655ce6b1fea1155c8b25039ef55c2f95fcb8855bd404e9d6a55b7871cae1a55b1cdc9fc2055ac1456860755a65ac24a5955a0a10d479d559ae7377c5d55952d40e71f558f7329866e5589b8f158d35583fe985cd2557e441e90f755788983f3c85572cec883cd556d13ec3f91556758ef259955619dd1346d555be2926a9355562732c69655506bb246fa554ab010ea495544f44eaf07553f386b93be55397c6796f45533c042b72c552e03fcf2f65528479648cf55228b0eb745551cce663cdb5517119cd814551154b2877d550b97a749985505da7b1ceb55001d2dfffd54fa5fbff15654f4a230ef7854eee480f8e954e926b00c3354e368be27d454ddaaab4a5954d7ec77724454d22e229e1a54cc6faccc6054c6b115fb9954c0f25e2a4d54bb3385570254b5748b803954afb570a47954a9f634c24254a436d7d820549e7759e4925498b7bae61e5492f7fadb45548d3819c290548778179a7f5481b7f46199547bf7b0165e5476374ab752547076c442fc546ab61cb7dc
 else 0x574146922bae573b960698c05735e55aa5e45730348e51ac572a83a19aa75724d2947f65571f2166fe735719701916625713beaac5c2570e0d1c0b1e57085b6ce5085702a99d520d56fcf7ad50c156f7459cdfab56f1936bfd5f56ebe11aa86956e62ea8df5456e07c16a0b656dac963eb1956d51690bd0956cf639d151656c9b088f1cd56c3fd5451bd56be49ff337356b89689957f56b2e2f3766856ad2f3cd4c056a77b65af1556a1c76e03f2569c1355d1e456965f1d17785690aac3d33b568af64a03bb568541afa784567f8cf4bd205679d819431f5674231d380d566e6e009a755668b8c368e356630365a1e4565d4de74404565798484dca5651e288bdcc564c2ca8928d564676a7ca9b5640c0866482563b0a445ecb563553e1b805562f9d5e6ebc5629e6ba817756242ff5eec4561e7910b52b5618c20ad33856130ae44777560d539d107356079c352cb35601e4ac9ac555fc2d03593055f67539668355f0bd4ec14355eb054367fd55e54d17593a55df94ca938455d9dc5d1565))
 else (if i < 54 then (if i < 53 then 0x58ac636bb1aa58a6baec790d58a1124d3bdd589b698df8ae5895c0aeae14589017af5aa8588a6e8ffcfe5884c55093a9587f1bf11d405879727198555873c8d20384586e1f125d5a58687532a4735862cb32d75c585d2112f4b0585776d2fb005851cc72e8e3584c21f2bce95846775275aa5840cc9211bb583b21b18faa583576b0ee12582fcb902b83582a204f4693582474ee3dd1581ec96d0fd558191dcbbb325813720a3e79580dc628984058081a26c71658026e04c99457fcc1c29e4a57f7156043c957f168ddb8a857ebbc3afb7557e60f780ac657e06294e52b57dab591893757d5086df57e57cf5b2a289357c9adc6210357c40041dd6757be529d5c4c57b8a4d89c4457b2f6f39be257ad48ee59b857a79ac8d45857a1ec830a50579c3e1cfa3657968f96a2975790e0f00208578b3229171a57858341e059577fd43a5c5a577a251289ad577475ca66e2576ec661f28b576916d92b3a576367300f79575db7669ddf5758077cd4f957525772b357574ca748378b5746f6fd6022
 else 0x5a15801092795a0fdf870f485a0a3edde15d5a049e15074d59fefd2c7fba59f95c24493759f3bafc626759ee19b4c9e359e8784d7e4459e2d6c67e2659dd351fc82659d793595add59d1f17334e559cc4f6d54da59c6ad47b95559c10b0260f459bb689d4a4d59b5c61873fd59b02373dc9d59aa80af82c759a4ddcb6515599f3ac78223599997a3d8885993f46066e0598e50fd2bbf5988ad7a25c7598309d7538c597d6614b3ab5977c23244b859721e300551596c7a0df40b5966d5cc0f825961316a564f595b8ce8c70a5955e847604a5950438620a9594a9ea506c15944f9a41128593f54833e785939af428d4a593409e1fc30592e646189cb5928bec134ad59231900fb71591d7320dcac5917cd20d6f759122700e8e9590c80c1111a5906da614e22590133e19e9758fb8d42011258f5e682742b58f03fa2f67258ea98a3868658e4f18422fa58df4a44ca6658d9a2e57b6058d3fb66347e58ce53c6f45858c8ac07b98358c30428829758bd5c294e2658b7b40a1acb58b20bcae719)
 else (if i < 55 then 0x5b7ca21debe35b770973d8445b7170aa72465b6bd7c1b88c5b663eb9a9b55b60a59244635b5b0c4b87385b5572e570d55b4fd95fffda5b4a3fbb32e85b44a5f708a05b3f0c137fa55b39721096915b33d7ee4c0b5b2e3dac9eb15b28a34b8d225b2308cb16005b1d6e2b37eb5b17d36bf1815b12388d41655b0c9d8f26355b0702719e905b016734a91b5afbcbd8446c5af6305c6f295af094c127f45aeaf9066d655ae55d2c3e205adfc13298c05ada25197bea5ad488e0e63a5aceec88d64d5ac950114ac25ac3b37a423a5abe16c3bb525ab879edb4ac5ab2dcf82ce25aad3fe322905aa7a2ae945d5aa2055a80df5a9c67e6e6b85a96ca53c4845a912ca118e45a8b8ecee2715a85f0dd1fcc5a8052cbcf935a7ab49af05f5a75164a80d25a6f77da7f895a69d94aeb215a643a9bc2355a5e9bcd03645a58fcdead495a535dd0be835a4dbea335ac5a481f5611625a427fe950445a3ce05cf0eb5a3740b0f1f55a31a0e552005a2c00fa0fa55a2660ef29805a20c0c49e305a1b207a6c4e
 else 0x5ce1cf195c5f5cdc3e38cf6f5cd6ad39470d5cd11c1ac1e55ccb8add3e9a5cc5f980bbd55cc06805383c5cbad66ab2785cb544b1292b5cafb2d89aff5caa20e106995ca48eca6aa35c9efc94c5bd5c996a4016915c93d7cc5bc55c8e453993fe5c88b287bde35c831fb6d8185c7d8cc6e1475c77f9b7d8115c726689bb1b5c6cd33c89105c673fd0408f5c61ac44e0425c5c189a66cb5c5684d0d2d35c50f0e822fc5c4b5ce055ea5c45c8b96a435c4034735ead5c3aa00e31cb5c350b89e2445c2f76e66eba5c29e223d5d35c244d4216325c1eb8412e7c5c1923211d545c138de1e1605c0df88379445c086305e3a05c02cd691f1d5bfd37ad2a5c5bf7a1d204005bf20bd7aaac5bec75be1d085be6df8559b25be1492d5f515bdbb2b62c845bd61c1fbff35bd0856a18415bcaee9534095bc557a111f65bbfc08db0a75bba295b0ec25bb492092ae65baefa9803b55ba9630797d45ba3cb57e5e45b9e3388ec885b989b9aaa625b93038d1e115b8d6b60463c5b87d31421815b823aa8ae83)))
 else (if i < 60 then (if i < 58 then (if i < 57 then 0x5e450c7185805e3f8344f1525e39f9f9b73b5e34708fd5e75e2ee7074c085e295d6018425e23d39a39485e1e49b5adc45e18bfb274625e1335908bcf5e0dab4ff2b45e0820f0a7c25e029672a9a15dfd0bd5f6fc5df7811a8e855df1f6406ede5dec6b4796bb5de6e03004c55de154f9b7a45ddbc9a4ae045dd63e30e6955dd0b29e5ffe5dcb26ed18ea5dc59b1d10055dc00f2e43f95dba8320b3725db4f6f45d195daf6aa93f9a5da9de3f599d5da451b6a9d15d9ec50f2edc5d993848e76b5d93ab63d2255d8e1e5fedb65d88913d38c85d8303fbb2065d7d769b58175d77e91c29a65d725b7e255d5d6ccdc149e55d673fe595e85d61b1eb080e5d5c23d19f025d569599596a5d51074235f45d4b78cc33465d45ea3750085d405b838ae65d3accb0e2845d353dbf55905d2faeaee2ad5d2a1f7f88885d24903145c75d1f00c419145d19713801155d13e18cfc755d0e51c309da5d08c1da27ed5d0331d255515cfda1ab90b55cf81165d8bd5cf281012c115cecf07d89585ce75fdaef3b
 else 0x5fa65f7e8adb5fa0ddf0ba865f9b5c4498705f95da7a234d5f90589159cb5f8ad68a3a9c5f855464c4765f7fd220f6085f7a4fbece025f74cd3e4b1b5f6f4a9f6bfc5f69c7e22f605f64450693ef5f5ec20c98635f593ef43b685f53bbbd7bad5f4e386857e75f48b4f4cec75f433162defc5f3dadb287385f3829e3c62b5f32a5f69a835f2d21eb02f55f279dc0fe2f5f2219788ae25f1c9511a7bc5f17108c53715f118be88caf5f0c072652265f068245a2845f00fd467c795efb7828deba5ef5f2ecc7f15ef06d9236cf5eeae8192a065ee56281a0445edfdccb98345eda56f710885ed4d10407f15ecf4af27d1f5ec9c4c26ebc5ec43e73db7b5ebeb806c20a5eb9317b21135eb3aad0f74c5eae2408435f5ea89d2103fe5ea3161b37d15e9d8ef6dd8a5e9807b3f3d95e92805279695e8cf8d26ceb5e877133cd095e81e97698755e7c619acdda5e76d9a06be75e71518771485e6bc94fdcac5e6640f9acbf5e60b884e02d5e5b2ff175a95e55a73f6bdb5e501e6ec1725e4a957f751b)
 else (if i < 59 then 0x6105cd828d8c6100537ea34560fad95cba0e60f55f1cd09660efe4bee59c60ea6a42f7d360e4efa905f660df74f10ebc60d9fa1b10d760d47f270b0260cf0414fbf260c988e4e25f60c40d96bcff60be922a8a8860b916a049b160b39af7f93160ae1f3197bf60a8a34d240e60a3274a9cd8609dab2a00d060982eeb4ead6092b28e8526608d3613a2ef6087b97aa6c060823cc38f4f607cbfee5b4c607742fb09736071c5e99875606c48ba070c6066cb6c53e860614e007dc1605bd076834d605652ce63406050d5081c4c604b5723ad2b6045d921148e60405b00512a603adcc161b660355e6444e4602fdfe8f968602a614f7dfb6024e297d14a601f63c1f20f6019e4cddefc601465bb96c5600ee68b181d6009673c61ba6003e7cf724f5ffe6844488c5ff8e89ae32b5ff368d340db5fede8ed60525fe868e940415fe2e8c6df5d5fdd68863c585fd7e82755e35fd267aa2ab75fcce70eb9815fc7665500f75fc1e57cffcc5fbc6486b4b05fb6e3721e585fb1623f3b755fabe0ee0aba
 else 0x62635baa2472625de91b97ac6258766f5d70625303a57479624d90bddb8862481db891546242aa959499623d3754e4196237c3f67e8d6232507a62af622cdce08f3f6227692902f76221f553bc93621c8160bace62170d4ffc65621199218013620c24d544946206b06b48a362013be38afe61fbc73e0a5a61f6527ac57861f0dd99bb1261eb689ae9e261e5f37e50a261e07e43ee0f61db08ebc0e561d59375c7da61d01de201ae61caa8306d1861c5326108d361bfbc73d39d61ba4668cc2a61b4d03ff13761af59f9418261a9e394bbc061a46d125eaf619ef672290461997fb4197d619408d82ed3618e91de67bf61891ac6c2fb6183a3913f40617e2c3ddb476178b4cc95ca61733d3d6d84616dc590612d61684dc56f7d6162d5dc972c615d5dd5d6f66157e5b12d9261526d6e99ba614cf50e1a2661477c8fad8f614203f352ac613c8b39083861371260cceb6131996a9f7c612c20567ea26126a724691861212dd45d96611bb4665acf61163ada5f816110c1306a61610b47687a27))
 else (if i < 62 then (if i < 61 then 0x63bf0f0cd12d63b9a3df6cce63b43894ab2963aecd2c8b0663a961a70b1f63a3f6042a3a639e8a43e71663991e6640786393b26b351f638e4652c3cc6388da1ceb3f63836dc9aa3c637e0158ff83637894cae9d36373281f67ee636dbb56789763684e701a8d6362e16c4c8f635d744b0d5f6358070c5bbc635299b0366b634d2c369c276347be9f8bb3634250eb03d1633ce319033b6337752988b56332071c92fe632c98f220d963272aaa31016321bc44c237631c4dc1d33c6316df2162cd631170636fac630c0187f8976306928efc4f63012378799162fbb4446f1d62f644f2dbb162f0d583be0f62eb65f714f162e5f64cdf1a62e086851b4862db169fc83662d5a69ce4a862d0367c6f5862cac63e670762c555e2ca7462bfe569985962ba74d2cf7762b5041e6e8d62af934c745962aa225cdf9562a4b14faf04629f4024e1606299cedc756862945d7669da628eebf2bd7462897a516ef1628408927d11627e96b5e68f627924bbaa296273b2a3c69d626e406e3aa76268ce1b0504
 else 0x6518ecad7211651388cd52b0650e24d024f86508c0b5e7b465035c7e99a764fdf82a399964f893b8c65264f32f2a3e9564edca7ea12d64e865b5ecdb64e300d0206964dd9bcd3a9a64d836ad3a3564d2d1701e0364cd6c15e4c664c8069e8d4864c2a10a164964bd3b587e9464b7d589c4ea64b26f9de81564ad0994e6d764a7a36ebff664a23d2b7236649cd6cafc606497704d5d37649209b29381648ca2fa9dff64873c257b7c6481d5332ab6647c6e23aa77647706f6f98364719fad169c646c384600886466d0c1b60a6461692035e9645c01617ee5645699858fc96451318c6754644bc976044b6446614265706440f8f1898c643b90836f5b643627f815a76430bf4f7b33642b56899ec16425eda67f12642084a61af0641b1b8871166415b24d8051641048f5475a640adf7fc4fc640575ecf7f464000c3cdf0c63faa26f78ff63f53884c49363efce7cc08f63ea64576bac63e4fa14c4b563df8fb4ca6963da25377b8963d4ba9cd6db63cf4fe4db1f63c9e50f871763c47a1cd987)
 else (if i < 63 then 0x6670f97ab117666b9cd443466666401114d06660e3312486665b8634712e6656291af9976650cbe4bc8c664b6e91b8d566461121ed436640b395589d663b55ebf9af6635f825cf4666309a42d829662b3c4313266625de267f0766207fed1a97661b2196e4a06615c323dbec66106493ff47660b05e74d7b6605a71dc55166004837659365fae9342d0e65f58a141a8a65f02ad72cd265eacb7d62b065e56c06baea65e00c73344e65daacc2cda765d54cf585bc65cfed0b5b5665ca8d044d4165c52ce05a4365bfcc9f812a65ba6c41c0b865b50bc717bc65afab2f850165aa4a7b074765a4e9a99d63659f88bb4614659a27b000266594c687ca65658f6542a395658a03e08a7f6584a2617dec657f40c57ca86579df0c857865747d369723656f1b43b0756569b933d03365645706f525655ef4bd1e176559925649ca65542fd2770e654ecd31a4a465496a73d15565440798fbeb653ea4a1232c6539418c45e06533de5a62ce652e7b0b78bc6529179f86736523b4168aba651e50708457
 else 0x67c73a4f6ff167c1e4cf6e8f67bc8f32f90767b7397a0e2967b1e3a4acc567ac8db2d3ad67a737a481b067a1e179b5a1679c8b326e48679734ceaa7c6791de4e690c678c87b1a8c7678730f8687b6781da22a6fd677c8330631567772c219b986771d4f64f54676c7dae7d186767264a23b46761cec941f6675c772bd6af67571f71e0ab6751c79b5ebd674c6fa84fb167471798b2546741bf6c857b673c6723c7f167370ebe78856731b63c9605672c5d9e1f3d672704e313026721ac0b701e671c5317355c6716fa0661926711a0d8f389670c478eea126706ee2843f5670194a5000766fc3b051d1266f6e14899e366f1876f754966ec2d79ae1366e6d367430e66e17938330666dc1eec7cc666d6c4841f2166d169ff18e266cc0f5d68d466c6b49f0dc666c159c4068566bbfecc51dc66b6a3b7ee9a66b14886db8b66abed39177c66a691cea13866a13647778e669bdaa3994a66967ee3053666912305ba21668bc70bb6d466866af4fa1f66810ec182cb667bb2714fa8667656045f7e))))))
 else (if i < 96 then (if i < 80 then (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then 0x691bb3f3313669166586a3d7691116fdeda1690bc8590d606906799801f469012abaca3268fbdbc164e568f68cabd0e968f13d7a0d1368ebee2c183268e69ec1f12368e14f3b96b468dbff9907bc68d6afda430f68d15fff477f68cc100813e468c6bff4a71168c16fc4ffd868bc1f791d1068b6cf10fd8c68b17e8ca01e68ac2dec039c68a6dd2f26da68a18c5608a8689c3b60a7df6896ea4f034f6891992119cc688c47d6ea286886f67073376881a4edb3cf687c534eaac26877019356e26871afbbb701686c5dc7c9f368670bb78e8b6861b98b039b685c674227f7685714dcfa706851c25b79da684c6fbda50768471d037acb6841ca2cf9f5683c773a215b6837242aefca6831d0ff6419682c7db77d1a68272a53399b6821d6d2986e681c8335986a68172f7c385e6811dba6771a680c87b45372680733a5cc356801df7ae03767fc8b338e4867f736cfd53967f1e24fb3dd67ec8db3290467e738fa337d67e1e424d21d67dc8f3303af67d73a24c70e67d1e4fa1b0067cc8fb2fe5c
 else 0x6a6e6b1a7efd6a6923aeb84f6a63dc2712ec6a5e94838dac6a594cc427696a5404e8defe6a4ebcf1b3436a4974dea3126a442cafad446a3ee464d0b26a399bfe0c376a34537b5eac6a2f0adcc6e56a29c22243c16a24794bd4196a1f305976c16a19e74b2a966a149e20ee6e6a0f54dac1236a0a0b78a18f6a04c1fa8e8869ff786086e669fa2eaa898569f4e4d8953b69ef9aeaa8de69ea50e0c34869e506bae35469dfbc7907d669da721b2fa669d527a159a069cfdd0b849469ca9259af6169c5478bd8de69bffca1ffe069bab19c233f69b5667a41d269b01b3c5a7269aacfe26bf469a5846c753169a038da7500699aed2c6a386995a16253ae6990557c303c698b0979feb56985bd5bbdf4698071216cce697b24cb0a186975d85894ad69708bca0b5c696b3f1f6d056965f258b8766960a575ec89695b5877081469560b5c09ed6950be24f0e9694b70d1bbdf6946236269a36940d5d6f911693b882f68f869363a6bb82f6930ec8be58d692b9e8fefe869265077d6146921024396e6)
 else (if i < 67 then 0x6bbf64674eb36bba23e9eaf66bb4e350f1816bafa29c61386baa61cc38f46ba520e077956b9fdfd91bf56b9a9eb624f96b955d77917d6b901c1d605a6b8adaa790716b85991620a36b8057690fca6b7b15a05cc16b75d3bc06696b7091bc0b9e6b6b4fa06b3f6b660d6924276b60cb1635366b5b88a79d476b56461d5b366b5103776de46b4bc0b5d4276b467dd88ce36b413adf96f16b3bf7caf12e6b36b49a9a776b31714e91a96b2c2de6d5a16b26ea6365396b21a6c43f4f6b1c630962be6b171f32ce646b11db40811d6b0c973279c36b075308b7336b020ec3384a6afcca61fbe36af785e500da6af2414c460a6aecfc97ca4e6ae7b7c78c836ae272db8b866add2dd3c62e6ad7e8b03b596ad2a370e9e36acd5e15d0a66ac8189eee7c6ac2d30c42446abd8d5dcad56ab84793870a6ab301ad75c26aadbbab95d46aa8758de6186aa32f5465706a9de8ff12b16a98a28decb86a935c00f2606a8e1558227f6a88ce937bf46a8387b2fd986a7e40b6a6456a78f99e74d26a73b26a681b
 else 0x6d0ea46962726d096ac845f36d04310bdba36cfef73422636cf9bd4119156cf48332be9c6cef490911da6cea0ec411b16ce4d463bd046cdf99e812b76cda5f5111a66cd5249eb8b96ccfe9d106d16ccaaee7fad06cc573e393976cc038c3d0046cbafd88af026cb5c2322f696cb086c050206cab4b3310076ca60f8a6e006ca0d3c668ef6c9b97e6ffae6c965bec31276c911fd5fc336c8be3a45fb96c86a7575a986c816aeeebb26c7c2e6b11e66c76f1cbcc156c71b51119226c6c783af7ec6c673b4967536c61fe3c663a6c5cc113f3806c5783d00e046c524670b4a96c4d08f5e64c6c47cb5fa1d16c428dade6176c3d4fe0b1fc6c3811f804626c32d3f3dc296c2d95d438306c28579917596c231942787f6c1ddad05a866c189c42bc4b6c135d999cb06c0e1ed4fa936c08dff4d4d46c03a0f92a4f6bfe61e1f9e96bf922af427d6bf3e36102ed6beea3f73a136be96471e6d46be424d1080d6bdee5149c9a6bd9a53ca35d6bd465491b346bcf253a02fc6bc9e50f59926bc4a4c91ddb))
 else (if i < 70 then (if i < 69 then 0x6e5c2f9ea7dc6e56fcc7fd886e51c9d64c2f6e4c96c992b46e4763a1d0026e42305f02fb6e3cfd012a876e37c988458e6e3295f452f66e2d624551a36e282e7b407f6e22fa961e726e1dc695ea606e18927aa32c6e135e4447c16e0e29f2d7036e08f5864fd76e03c0feb1266dfe8c5bf9d46df9579e28c86df422c53ce76deeedd135176de9b8c2103a6de48397cd3d6ddf4e526b016dda18f1e86b6dd4e37644626dcfaddf7dcc6dca782d93896dc5426084866dc00c784fa56dbad674f3c66db5a0566fd96db06a1cc2b86dab33c7eb4c6da5fd57e87e6da0c6ccb92a6d9b90265c3c6d965964d0966d912288151b6d8beb9028b46d86b47d0a406d817d4eb8a86d7c460532c96d770ea077926d71d72085de6d6c9f855c946d6767cefa9a6d622ffd5ed26d5cf810881f6d57c00875666d5287e5258d6d4d4fa697736d48174cca006d42ded7bc136d3da6476c8f6d386d9bda5f6d3334d504606d2dfbf2e9776d28c2f588856d2389dce0716d1e50a8f01c6d191759b6676d13ddef3239
 else 0x6fa80a7394946fa2de55cc836f9db21d43286f9885c9f7646f93595be82f6f8e2cd314676f89002f7aff6f83d3711ae06f7ea697f2f56f7979a402266f744c9547636f6f1f6bc1936f69f2276fa16f64c4c850796f5f974e63046f5a69b9a62a6f553c0a18dd6f500e3fb9ff6f4ae05a887f6f45b25a83446f40843fa93c6f3b5609f94f6f3627b972656f30f94e136c6f2bcac7db496f269c26c8e76f216d6adb356f1c3e9411176f170fa269786f11e095e33f6f0cb16e7d596f07822c36af6f0252cf0e2a6efd235702b16ef7f3c4132f6ef2c4163e8e6eed944d83b46ee86469e18f6ee3346b57036ede0451e2fb6ed8d41d845d6ed3a3ce3a176ece7364030c6ec942dede296ec4123eca536ebee183c6776eb9b0add1786eb47fbcea416eaf4eb10fbc6eaa1d8a40c96ea4ec487c5b6e9fbaebc1546e9a89740e9c6e9557e1631e6e902633bdbe6e8af46b1d666e85c28780fd6e809088e76b6e7b5e6f4f966e762c3ab8696e70f9eb20c86e6bc780879c6e6694faebcb6e61625a4c3e)
 else (if i < 71 then 0x70f23943805670ed13cd4e6970e7ee3c9fdd70e2c891739d70dda2cbc89b70d87ceb9dc670d356f0f20970ce30dbc45970c90aac13a370c3e461ded470bebdfd24db70b9977de4ab70b470e41d2e70af4a2fcd5770aa2360f40f70a4fc779049709fd573a0f1709aae5524f87095871c1b4a70905fc882d7708b385a5a8c708610d1a15a7080e92e562a707bc17077f0707699980595707171a4fe08706c4997603a7067216f2b157061f92c5d87705cd0cef6807057a856f4ee70527fc457bb704d57171dd770482e4f462f7043056ccfb0703ddc6fb9467038b35801e270338a25a86d702e60d8abd8702937710b0c70240deec4f9701ee451d88a7019ba9a44ad701490c8084d700f66db225a700a3cd391be700512b155666fffe8746c3e6ffabe1cd5326ff593aa8f306ff0691d99256feb3e75f1fb6fe613b398a06fe0e8d68bfe6fdbbddecb036fd692cc549c6fd1679f27b06fcc3c57432f6fc710f4a6046fc1e5774f1b6fbcb9df3d5e6fb78e2c6fba6fb2625ee5196fad36769c69
 else 0x723ac058fcd87235a17957627230827f78ed722b636b606c7226443d0cdc722124f47d26721c0591b0447216e614a5237211c67d5abc720ca6cbd0027207870003e172026719f55471fd4719a34871f826ff0cb271f306ca308571ede67b0db571e8c611a33471e3a58deff171de84eff2e171d96437aaf871d44365172571cf2278365d71ca0171079171c4e04f89b471bfbf13bbb671ba9dbd9c8c71b57c4d2b2571b05ac2667671ab391d4d7071a6175ddf0171a0f5841a22719bd38ffdbb7196b18188c571918f58ba2e718c6d1590ec71874ab80bea718228402a1f717d05adea797177e3014be97172c03a4d61716d9d58edd171687a5d2c2e716357470764715e34167e67715910cb90267153ed663b93714ec9e67f9f7149a64c5b3771448297cd52713f5ec8d4da713a3adf70c4713516db9ffd712ff2bd6178712ace84b4247125aa3196f2712085c408d1711b613c08b071163c999582711117dcae36710bf30551ba7106ce137efc7101a90734f470fc83e0728a70f75e9f36b1)))
 else (if i < 76 then (if i < 74 then (if i < 73 then 0x7381a3ee2b7c737c8b9449e17377732071eb73725a92a298736d41eadad87368292919a87363104d5dfa735df757a6cb7358de47f3117353c51e41c0734eabda91ce7349927ce2377344790531ed733f5f737fea733a45c7cb2573352c021294733012225528732af82891df7325de14c7af7320c3e6f589731ba99f1a6a73168f3d3542731174c1450b730c5a2b48ba73073f7b3f48730224b127a472fd09cd00ca72f7eecec9b072f2d3b6814872edb884268c72e89d37b87072e381d135e672de66509de872d94ab5ef6d72d42f01296472cf13324ac772c9f749528d72c4db463fa972bfbf29110e72baa2f1c5b772b586a05c9072b06a34d49872ab4daf2cc072a6310f63f872a11455793d729bf7816b7d7296da9339b17291bd8ae2cd728ca06865c57287832bc18f728265d4f51d727d4863ff6172782ad8df5672730d3393ed726def741c1b7268d19a76d17263b3a6a307725e95989fb0725977706bc07254592e0629724f3ad16de1724a1c5aa1dc7244fdc9a10a723fdf1e6a63
 else 0x74c6e82d10d074c1d6486a4c74bcc44a0f1974b7b231fe2c74b2a000368774ad8db4b72374a87b4f7efa74a368d08d08749e5637e0487499438577b5749430b95249748f1dd36f00748a0ad3ccd47484f7ba6ac2747fe48747c1747ad13a62ce7475bdd3bae17470aa534ef8746b96b91e0a74668305271674616f376912745c5b4fe2fa7457474e93c4745233337a71744d1efe95fa74480aafe5527442f647677a743de1c51b6a7438cd2900197433b8731485742ea3a357a674298eb9c875742479b665ea741f64992f03741a4f6222b574153a113ffc741024a685cf740b0f21f3287405f98387057400e3cb405973fbcdf91e1d73f6b80d1f4c73f1a20742e173ec8be787d173e775aded1973e25f5a71ae73dd48ed148a73d83265d4a573d31bc4b0f973ce0509a87e73c8ee34ba2d73c3d745e4fc73bec03d27e673b9a91a81e173b491ddf1e873af7a8776ef73aa63170ff473a54b8cbbe873a033e879c9739b1c2a488b7396045227297390ec601499738bd4540fd07386bc2e17cb)
 else (if i < 75 then 0x760a912fe617760585b0307776007a1706d375fb6e64682f75f66298538575f156b2c7d875ec4ab3c42475e73e9b476a75e2326950a975dd261ddee175d819b8f10c75d30d3a862b75ce00a29d3d75c8f3f1354075c3e7264d3675beda41e41b75b9cd43f8ea75b4c02c8aa475afb2fb984975aaa5b120d575a5984d234775a08acf9e9b759b7d3891d575966f87fbec759161bddbe1758c53da30b1758745dcf95b758237c634de757d2995e23175781b4c005975730ce88e4f756dfe6b8b157568efd4f5a37563e124ccf9755ed25b10177559c377bdf67554b47ad593754fa56455f2754a96343e04754586ea8cd2754077874153753b680a5a8575365873d762753148c3b6eb752c38f9f81c7527291699ef752219199b61751d0902fb747517f8d2b9197512e888d35a750dd825492b7508c7a8198a7503b711437174fea660c5e374f995969fd374f484b2d04574ef73b5562f74ea629e309074e5516d5e6574e04022dea774db2ebeb05574d61d40d26774d10ba943d974cbf9f803a9
 else 0x774ca30168b977479dd6971b774298929138773d9335561177388dbee4ad7733882f3c0c772e82865b3177297cc4411b772476e8ecd4771f70f45d59771a6ae691b1771564bf88d677105e7f41d4770b5825bba8770651b2f55577014b26ede176fc4481a44976f73dc3179176f236eb46ba76ed2ffa30c976e828efd4bc76e321cc319676de1a8f465b76d91339120b76d40bc993a876cf0440ca3476c9fc9eb4b076c4f4e3521e76bfed0ea17f76bae520a1d376b5dd19521e76b0d4f8b16076abccbebe9a76a6c46b78cf76a1bbfedefd769cb378f0257697aad9ab497692a2210f6e768d994f1b8f76889063ceb07683875f27d0767e7e4125f276797509c81376746bb90d38766f624ef45d766a58cb7c8676654f2ea4b2766045786be0765b3ba8d112765631bfd34a765127bd7183764c1da1aac27647136c7e057642091dea4b763cfeb5ee967637f43489e57632e999bb35762ddee581897628d417dbe27623c930c93c761ebe3048997619b31658f77614a7e2f957760f9c9628b8))
 else (if i < 78 then (if i < 77 then 0x788d219d27d4788822b7697c788323b8b5b1787e24a10b757879257069ca78742626cfbf786f26c43c56786a2748ae94786527b4258378602806a029785b28401d88785628609cac785128681c96784c28569c4f7847282c1ada784227e89740783d278c10867838271685b278332687f5c9782e25e05fd17829251fc2cc782424461dc7781f23536fc4781a2247b7c578152122f4d678101fe525f6780b1e8e4a2e78061d1e608278011b9567f677fc19f35f9377f71838465977f216641b5277ed1476dd7f77e812708be777e31051258d77de0e18a97877d90bc716aa77d4095c6c2c77cf06d8a8fd77ca043bcc2477c50185d4a977bffeb6c18b77bafbce91d177b5f8cd447d77b0f5b2d89877abf27f4d2377a6ef32a12077a1ebccd396779ce84de3897797e4b5cffe7792e10497f7778ddd3a3a747788d956b67f7783d55a0b1c777ed144374a7779cd153a0f7774c8cd1270776fc46bbf6d776abff1400c7765bb5d934f7760b6b0b83a775bb1eaadd07756ad0b73187751a813070d
 else 0x79cc10efcfe179c7183f8f1179c21f7696ac79bd2694e5bd79b82d9a7b4e79b33487566d79ae3b5b762179a94216d97479a448b97f73799f4f436722799a55b48f9279955c0cf7c57990624c9ecc798b687383aa79866e81a56e798174770321797c7a539bc7797780176e6f797285c27a20796d8b54bde6796890ce38c87963962ee9ce795e9b76d0027959a0a5ea707954a5bc381b794faab9b813794aaf9e695d7945b46a4b037940b91d5c0b793bbdb79b807936c239086c7931c6a1a1d6792ccaf166c87927cf2856477922d3466f5f791dd74bb1187918db381a797913df0baa89790ee2c660557909e6683ae07904e9f1393578ffed615a5d78faf0b89d5c78f5f3f7013e78f0f71c850878ebfa2927c478e6fd1ce87a78e1fff7c63178dd02b9bfee78d80562d4bb78d307f303a278ce0a6a4ba778c90cc8abd378c40f0e232a78bf113ab0b878ba134e538278b515490a9278b0172ad4ea78ab18f3b19578a61aa39f9778a11c3a9dfc789c1db8abc778971f1dc7fe78922069f1ac)
 else (if i < 79 then 0x7b0974d7748e7b04824d554e7aff8faabb7a7afa9cefa6217af5aa1c14517af0b73005137aebc42b777a7ae6d10e6a917ae1ddd8dd697adcea8acf0a7ad7f7243e857ad303a52ae77ace100d93397ac91c5d768f7ac42894d3f27abf34b3aa707aba40b9f9157ab54ca7bef07ab0587cfb0e7aab6439ac797aa66fddd23f7aa17b696b717a9c86dc77137a979236f43c7a929d78e1ed7a8da8a23f3f7a88b3b30b337a83beab44dc7a7ec98aeb487a79d451fd7f7a74df007a8d7a6fe99661827a6af413b1687a65fe78694a7a6108c488377a5c12f80d357a571d12f7577a52271545a67a4d30fef72e7a483ad00afb7a43448880187a3e4e28558d7a3957af8a707a34611e1dc27a2f6a740e927a2a73b15bed7a257cd604df7a2085e2086e7a1b8ed565ac7a1697b01ba27a11a07229587a0ca91b8ddc7a07b1ac48367a02ba24577879fdc283baa479f8caca70cf79f3d2f878f979eedb0dd23379e9e30a7b8679e4eaee73ff79dff2b9baa479dafa6c4e8379d602062ea779d109875a18
 else 0x7c455123d8b77c4064b0b7d07c3b782558757c368b81b9b77c319ec5daa77c2cb1f1ba537c27c50557d07c22d800b2307c1deae3c8807c18fdae99d27c14106125387c0f22fb69c37c0a357d66827c0547e71a857c005a3884e17bfb6c71a4a27bf67e9278de7bf1909b009e7beca28b3af87be7b46326f97be2c622c3b57bddd7ca10397bd8e9590b987bd3facfb4de7bcf0c2e0b207bca1d740d6a7bc52ea1bacf7bc03fb7125d7bbb50b413267bb66198bc357bb172650c9f7bac831903727ba793b49fbc7ba2a437e0907b9db4a2c4fc7b98c4f54c0f7b93d52f74d67b8ee5513e667b89f55aa7c97b85054bb0127b801524564e7b7b24e4998d7b76348c78df7b71441bf3527b6c539307f47b6762f1b5d77b627237fc077b5d8165d9947b58907b4d8c7b539f7856ff7b4eae5cf4fa7b49bd29268d7b44cbdceac67b3fda7840b47b3ae8fb27697b35f7659dea7b3105b7a34e7b2c13f136a07b27221256ee7b22301b03457b1d3e0b3ab57b184be2fc517b1359a2471f7b0e67491a2e))))
 else (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 0x7d7fa996b4c17d7ac32ba69e7d75dca895497d70f60d7fd57d6c0f5a65597d67288f44e77d6241ac1d967d5d5ab0ee777d58739db6a17d538c7275297d4ea52f29207d49bdd3d19f7d44d6606db67d3feed4fc7a7d3b07317cfd7d361f75ee597d3137a24fa07d2c4fb69fe17d2767b2de337d227f9709ad7d1d9763215e7d18af17245b7d13c6b311b77d0ede36e88a7d09f5a2a7e27d050cf64ed57d002431dc787cfb3b554fda7cf65260a8107cf16953e42f7cec802f034b7ce796f204747ce2ad9ce6bf7cddc42fa93d7cd8daaa4b067cd3f10ccb267ccf075728b57cca1d8962c17cc533a378637cc049a568ab7cbb5f8f32ac7cb67560d5767cb18b1a501e7caca0bba1b67ca7b644c9527ca2cbb5c6017c9de10e96d77c98f64f3aeb7c940b77b1467c8f2087f9017c8a3580112c7c854a5ff8d97c805f27af1a7c7b73d733007c76886e83a37c719ceda00c7c6cb15487527c67c5a338857c62d9d9b2b87c5dedf7f4fe7c5901fdfe647c5415ebcdfe7c4f29c162df7c4a3d7ebc15
 else 0x7eb881e3fb437eb3a1724ae17eaec0e8d1b37ea9e0478ed57ea4ff8e815f7ea01ebda8687e9b3dd503087e965cd490577e917bbc4f6d7e8c9a8c3f5f7e87b9445f4a7e82d7e4ae3f7e7df66d2b5b7e7914ddd5b27e743336ac5f7e6f5177ae777e6a6fa0db0e7e658db2313f7e60ababb0267e5bc98d56cf7e56e757245a7e52050917dd7e4d22a3306d7e4840256d1d7e435d8fcd087e3e7ae24f497e39981cf2f17e34b53fb7187e2fd24a9ad57e2aef3d9d417e260c18bd6d7e2128dbfa777e1c4587536d7e17621ac76b7e127e9655877e0d9af9fcd77e08b745bc717e03d37993677dfeef9580d57dfa0b9983d27df527859b6e7df04359c6c47deb5f1604e97de67aba54ee7de19646b5f17ddcb1bb27027dd7cd17a73a7dd2e85c35ac7dce0388d1707dc91e9d799a7dc4399a2d3f7dbf547eeb747dba6f4bb3517db58a0083ee7db0a49d5c587dabbf223bac7da6d98f20fa7da1f3e40b597d9d0e20f9df7d982845eba07d934252dfb47d8e5c47d52b7d897624cb1e7d848fe9c09c)
 else (if i < 83 then 0x7fefddb21bfa7feb032b49d97fe6288ce8857fe14dd6f71b7fdc730974b47fd79824606b7fd2bd27b95f7fcde2137ea37fc906e7af5c7fc42ba44a9c7fbf50494f847fba74d6bd2d7fb5994c92b27fb0bdaacf2c7fabe1f171b67fa70620796d7fa22a37e56c7f9d4e37b4cb7f98721fe6a47f9395f07a147f8eb9a96e337f89dd4ac21e7f8500d474ee7f80244685bb7f7b47a0f3a37f766ae3bdc07f718e0ee32a7f6cb12262fa7f67d41e3c4c7f62f7026e3a7f5e19cef7df7f593c83d8507f545f210eac7f4f81a69a0c7f4aa41479857f45c66aac387f40e8a931387f3c0ad007a27f372cdf2e907f324ed6a5197f2d70b66a577f28927e7d667f23b42edd5c7f1ed5c789567f19f74880667f1518b1c1ac7f103a034c3f7f0b5b3d1f377f067c5f39ae7f019d699abf7efcbe5c417d7ef7df372d057ef2fffa5c707eee20a5ced67ee94139834e7ee461b578f47edf8219aedd7edaa26624237ed5c29ad7e17ed0e2b7c92a7ecc02bcf71d7ec722aa60cb7ec2428005537ebd623de3c6
 else 0x8125c09a453b8120ebf0066b811c172e712e81174255849f81126d653fe2810d985da2138108c33eaa528103ee0857ba80ff18baa96b80fa43559e8480f56dd9362280f098456f6580ebc29a496980e6ecd7c34a80e216fddc2b80dd410c932980d86b03e75d80d394e3d7e980cebeac63ea80c9e85d8a7c80c511f74ac180c03b79a3d280bb64e494ce80b68e381cd280b1b7743afb80ace098ee6d80a809a6363c80a3329c118a809e5b7a7f72809984417f148094acf10f8d808fd5892ff8808afe09df6f808626731d1880814ec4e809807c76ff3f6080779f22223b8072c72d8fb8806def2186f1806916fe070380643ec30f0c805f66709e26805a8e06b3748055b5854e098050dcec6d0c804c043c0f8e80472b7434b480425294db96803d799e03548038a08fab068033c769d1cb802eee2c76be802a14d798fb80253b6b379b802061e751c1801b884be6848016ae98f4fe8011d4ce7c52800cfaec7b95800820f2f1e4800346e1de5c7ffe6cb940187ff9927916367ff4b8215fcb))
 else (if i < 86 then (if i < 85 then 0x825a2e28a3da82555f4ce0ed82509059ff8f824bc14ffedd8246f22eddfb824222f69c0a823d53a7382c82388440b1838233b4c3072e822ee52e3850822a1582440b822545bf297e822075e4e7ce821ba5f37e188216d5eaeb81821205cb2f24820d359448298208654635ae820394e0f6d381fec4648ab981f9f3d0f08481f52326275181f052642e4381eb818b047881e6b09aa91381e1df931b3581dd0e7459fb81d83d3e648b81d36bf13a0181ce9a8cd98081c9c911422581c4f77e731481c025d46b6b81bb54132a4c81b6823aaed381b1b04af82581acde44056181a80c25d5a381a339f0680e819e67a3bbc68199953fcfe48194c2c4a38b818ff03235d8818b1d8885f081864ac792ef818177ef5bf3817ca4ffe01e8177d1f91e908172fedb1665816e2ba5c6c1816958592ec3816484f54d86815fb17a222d815adde7abd781560a3de9a08151367cdaa7814c62a47e1281478eb4d2fa8142baadd880813de68f8dbf81391259f1da81343e0d03ef812f69a8c31c812a952d2e84
 else 0x838d29dca180838860c175a08383978f6281837ece466745837a04e6830d83753b6fb503837071e1fc48836ba83d58018366de81c753836214af4965835d4ac5dd56835880c582508353b6ae3774834eec7ffbe5834a223acecb834557deaf4883408d6b9c82833bc2e1959a8336f84099b583322d88a7fa832d62b9bf8b832897d3df888323ccd7071b831f01c33564831a3698698a83156b56a2ac83109ffddfef830bd48e207b83070907636d83023d69a7f282fd71b4ed2282f8a5e9322982f3da06762382ef0e0cb83a82ea41fbf78e82e575d4334382e0a9956a7d82dbdd3f9c5f82d710d2c80982d2444eec9e82cd77b4094882c8ab021d2182c3de39275382bf115926fd82ba44621b4482b57754034782b0aa2ede2d82abdcf2ab1582a70f9f692582a24235177a829d74b3b53d8298a71b418d8293d96bbb8e828f0ba52261828a3dc7752982856fd2b3078280a1c6db1d827bd3a3ec9182770569e68282723718c811826d68b0906082689a313e958263cb9ad1d0825efced4931)
 else (if i < 87 then 0x84beb72921a184b9f3c0d99f84b53041e0c684b06cac364184aba8ffd93384a6e53cc8c684a221630424849d5d728a708498996b5ad58493d54d7478848f1118d681848a4ccd80188485886b70688480c3f2a691847bff6321c184773abce11a847275ffe3c6846db12c28ed8468ec41afb5846427407743845f62287ec1845a9cf9c5568455d7b44a27845112580c5b844c4ce50b198447875b45888442c1babad1843dfc036a16843936355281843470507338842faa54cb61842ae4425a2284261e191ea3842157d9180a841c9182457c8417cb14a62084130490391e840e3df4fd9884097742f2b88404b07a17a483ffe99a6b7e83fb22a3ed7183f65b969ca083f19472783183eccd377f4c83e805e5b11683e33e7d0cb383de76fd914a83d9af673e0183d4e7ba11fc83d01ff60c6383cb581b2c5a83c69029710683c1c820d98e83bd0001651683b837cb12c383b36f7de1bb83aea719d12583a9de9ee02383a5160d0ddd83a04d645977839b84a4c2158396bbce46de8391f2e0e6f4
 else 0x85eed974bd0185ea1bb1d65e85e55dd8749285e09fe896c485dbe1e23c2185d723c563d385d265920d0485cda74836df85c8e8e7e08f85c42a71094085bf6be3b01b85baad3fd44885b5ee8574f585b12fb4914b85ac70cd287485a7b1cf399b85a2f2bac3e9859e338fc68b8599744e40a68594b4f63167858ff58797fa858b3602738785867666c3368581b6b48635857cf6ebbbaa8578370c62c1857377167aa2856eb70a02798569f6e6f96e856536ad5eab8560765d3159855bb5f670a18556f5791bae855234e531a9854d743ab1bc8548b3799b0e8543f2a1eccb853f31b3a61a853a70aec6278535af934c168530ee613716852c2d18864a85276bb938e18522aa434e03851de8b6c4d4851927139c8285146559d431850fa3896b0f850ae1a2603f85061fa4b2f185015d90624584fc9b656d6c84f7d923d38884f316cb93c584ee545cad4b84e991d71f4084e4cf3ae8ce84e00c88092084db49be7f5984d686de4aa484d1c3e76a2984cd00d9dd0f84c83db5a28184c37a7ab9a4)))
 else (if i < 92 then (if i < 90 then (if i < 89 then 0x871d9419fbdd8718dbef23ec871423ae05c3870f6b56a088870ab2e8f36a8705fa64fd99870141cabe4186fc891a349086f7d0535fb186f317763ed686ee5e82d12986e9a57915da86e4ec590c1386e03322b30386db79d609d886d6c0730fbd86d206f9c3e386cd4d6a257386c893c4339b86c3da07ed8a86bf2035526c86ba664c616d86b5ac4d19b886b0f2377a8086ac380b82ec86a77dc9322c86a2c370876a869e090181d486994e7c2097869493e062de868fd92e47d8868b1e65ceb086866386f6928681a891beab867ced862627867832642c328673772bcffb866ebbdd10aa866a0077ed6c866544fc656e8660896a77de865bcdc223e68657120368b18652562e456b864d9a42b9428648de40c3618644222862f2863f65f99723863aa9b45f1e8635ed58ba12863130e6a724862c745e25868627b7bf345f8622fb09d2df861e3e3e002c8619815bbb758614c46303e286100753d8a4860b4a2e38e486068cf223c98601cf9f988185fd1236963885f854b71c1985f39721294c
 else 0x884aea678ea4884637c7a1b288418511a2b7883cd24590df88381f636b6188336c6b3168882eb95ce22b882a06387cd5882552fe009a88209fad6ca6881bec46c02c881738c9fa5b881285371a66880dd18e1f7b88091dcf08ca880469f9d58387ffb60e84d787fb020d15f887f64df5881187f199c7da5687ece5840bf287e8312a1c1c87e37cba09fc87dec833d4c787da13977bac87d55ee4fdda87d0aa1c5a7e87cbf53d90cb87c740489ff087c28b3d871d87bdd61c457e87b920e4da4487b46b9744a387afb63383c187ab00b996d687a64b297d0d87a195833596879cdfc6bf9d879829f41a578793740b44ee878ebe0c3e91878a07f70673878551cb9bc387809b89fda9877be5322b5b87772ec424028772783fe6d3876dc1a572f487690af4c79d8764542de3f7875f9d50c732875ae65d707b87562f53df038751783411f5874cc0fe0884874809b1c1da8743524f3d26873e9ad679968739e347765c87352ba232a2873073e6ad99872bbc14e66a8727042cdc4787224c2e8e5e)
 else (if i < 91 then 0x8976dfa0859a8972327e8e01896d8546b7d58968d7f9025389642a956caa895f7d1bf60d895acf8c9db1895621e762cb8951742c4489894cc65b4223894818745aca89436a778db1893ebc64da0d893a0e3c3f0d89355ffdbbe58930b1a94fcd892c033ef9f1892754beb98b8922a6288dc7891df77c75db891948ba70fc891499e27e56890feaf49d22890b3bf0cc8d89068cd70bd08901dda75a1888fd2e61b69988f87f06208788f3cf94971488ef200d196f88ea706fa6cd88e5c0bc3e6288e110f2df5b88dc611388f088d7b11e3a4e88d30112f2ac88ce50f1b13688c9a0ba752388c4f06d3da388c0400a09e788bb8f90d92388b6df01aa8588b22e5c7d4588ad7da1508e88a8ccd0239588a41be8f58d889f6aebc5a3889ab9d8930f889608af5cfa88915770229c888ca61ae3238887f4af9dc38883432e51ad887e9196fe108879dfe9a22188752e263d0a88707c4cce04886bca5d543b88671857cee18862663c3d29885db40a9e41885901c2f15e88544f6535ab884f9cf16a5e
 else 0x8aa176fc86f68a9ccf4bbc4a8a98278545da8a937fa922de8a8ed7b7528b8a8a2fafd4158a858792a6b68a80df5fc9a38a7c37173c128a778eb8fd368a72e6450c468a6e3dbb687c8a69951c110a8a64ec6705258a60439c44058a5b9abbcce18a56f1c59eeb8a5248b9b95a8a4d9f981b668a48f660c4428a444d13b3208a3fa3b0e73c8a3afa385fcc8a3650aa1bff8a31a7061b0c8a2cfd4c5c2b8a28537cde918a23a997a1718a1eff9ca4018a1a558be5778a15ab6565078a11012921e48a0c56d71b488a07ac6f50648a0301f1c06d89fe575e6a9d89f9acb54e2289f501f66a3289f05721be0689ebac3748ce89e7013709c289e25621001389ddaaf52af889d8ffb389a589d4545c1b5089cfa8eedf2b89cafd6bd46b89c651d2fa4489c1a6244fed89bcfa5fd49589b84e85877489b3a29567bd89aef68f74a689aa4a73ad5f89a59e42112389a0f1fa9f1b899c459d56858997992a36918992eca13e74898e40026d5e8989934dc2878984e6833d21898039a2dc60897b8cac9f78))
 else (if i < 94 then (if i < 93 then 0x8bcab3a803f58bc6115bca418bc16efa16e48bbccc82e9178bb829f6400d8bb387541b068baee49c793a8baa41cf59e08ba59eecbc328ba0fbf49f678b9c58e702b88b97b5c3e55e8b93128b46938b8e6f3d258c8b89cbd981858b85286059b58b8084d1ad538b7be12d7b9a8b773d73c3c18b7299a485018b6df5bfbe908b6951c56fa98b64adb597838b60099035568b5b655548598b56c104cfc68b521c9ecad38b4d782338bb8b48d39218b18b442eeb69f18b3f8a2f2bb18b3ae55d5d2a8b364075fd938b319b790c248b2cf66688138b28513e70998b23ac00c4ef8b1f06ad84488b1a6144adde8b15bbc640ea8b1116323ca38b0c7088a03e8b07cac96af68b0324f49bfd8afe7f0a328f8af9d90a2de38af532f48d298af08cc94fa18aebe688747e8ae74031faf88ae299c5e2448addf344299b8ad94cacd0348ad4a5ffd5458acfff3d38038acb5864f7a88ac6b17713688ac20a738a7d8abd635a5c198ab8bc2b87748ab414e70bc68aaf6d8ce8488aaac61d1c2d8aa61e97a6a8
 else 0x8cf298c46caa8cedfbd053958ce95ec6f2438ce4c1a847f18ce0247453d68cdb872b15348cd6e9cc8b3f8cd24c58b5358ccdaecf92578cc9113121dc8cc4737d62ff8cbfd5b454fb8cbb37d5f7098cb699e2486c8cb1fbd948568cad5dbaf60b8ca8bf8750be8ca4213e57af8c9f82e00a178c9ae46c67338c9645e36e3a8c91a7451e6b8c8d089176ff8c8869c8772f8c83caea1e398c7f2bf66b578c7a8ced5dc58c75edcef4b98c714e9b2f6f8c6caf520d238c680ff38d138c63707fae718c5ed0f670808c5a3157d2738c5591a3d3898c50f1da72fc8c4c51fbb0058c47b20789df8c4311fdffc48c3e71df10ec8c39d1aabc948c35316101f48c309101e0488c2bf08d56c98c27500364ae8c22af6409388c1e0eaf439b8c196de513128c14cd0576d58c102c106e228c0b8b05f82f8c06e9e614378c0248b0c1738bfda765ff1f8bf90605cc738bf4649028a78befc30512f38beb21648a968be67fae8ec48be1dde31ebb8bdd3c0239b08bd89a0bdedd8bd3f8000d7b8bcf55dec4c8)
 else (if i < 95 then 0x8e19296862a18e1491c024aa8e0ffa02cf3a8e0b6230618e8e06ca48dae48e02324c3a7a8dfd9a3a7f8c8df90213a95c8df469d7b7278defd186a8288deb39207ba08de6a0a530cc8de20814c6ea8ddd6f6f3d388dd8d6b492f38dd43de4c75b8dcfa4ffd9ab8dcb0c05c9218dc672f694fc8dc1d9d23c7b8dbd4098bed78db8a74a1b518db40de651268daf746d5f938daadadf45d38da6413c03288da1a78396cb8d9d0db5fffd8d9873d33df88d93d9db4ffa8d8f3fce35458d8aa5abed0e8d860b7476968d817127d11c8d7cd6c5fbdb8d783c4ef6118d73a1c2bef88d6f072155cf8d6a6c6ab9d38d65d19eea408d6136bde6528d5c9bc7ad4a8d5800bc3e5c8d53659b98cd8d4eca65bbd78d4a2f1aa6b68d4593ba58a58d40f844d0e48d3c5cba0ead8d37c11a113d8d332564d7d08d2e899a619f8d29edbaadef8d2551c5bbf38d20b5bb8aee8d1c199c1a178d177d6768aa8d12e11d75ea8d0e44be410b8d09a849c94c8d050bc00dec8d006f210e218cfbd26cc92c8cf735a33e45
 else 0x8f3e689fea5e8f39d6376c1c8f3543ba067a8f30b127b8bb8f2c1e80821f8f278bc461e78f22f8f357518f1e660d61a38f19d31280188f154002b1f18f10acddf6768f0c19a44cdf8f078655b4728f02f2f22c6b8efe5f79b40d8ef9cbec4a988ef53849ef4d8ef0a492a16a8eec10c660308ee77ce52ae38ee2e8ef00bc8ede54e3e1018ed9c0c3caf08ed52c8ebdc98ed09844b8ce8ecc03e5bb3c8ec76f71c4548ec2dae8d3538ebe464ae7808eb9b19800148eb51cd01c558eb087f33b798eabf3015cc98ea75dfa7f828ea2c8dea2e38e9e33adc62a8e999e67e8988e95090d096c8e90739d27e98e8bde1843488e87487e5acb8e82b2cf6db58e7e1d0b7b3f8e79873282ad8e74f144833c8e705b417c2c8e6bc5296cbd8e672efc542c8e6298ba31b88e5e026304a08e596bf6cc278e54d57587858e503edf36008e4ba833d6d18e471173693b8e427a9dec7a8e3de3b35fcb8e394cb3c2718e34b59f13aa8e301e7552b28e2b87367eca8e26efe297308e2258799b228e1dc0fb89db)))))
 else (if i < 112 then (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then 0x9062596c9bd9905dcc37eb3290593eee82a49054b19061729050241d86de904b9695f231904708f9a2a890427b489787903ded82d01590395fa84b969034d1b90944903043b50869902bb59c484c9027276ec8269022992c8740901e0ad584dd90197c69c03e9014ede938a790105f53ed59900bd0a9dd99900741eb08aa9002b3176dcd8ffe242f0c438ff99531e3508ff5061ff23d8ff076f938408febe7bdb4a68fe7586d66ac8fe2c9084d968fde398e68a88fd9a9ffb7208fd51a5c38448fd08aa3eb558fcbfad6cf948fc76af4e4478fc2dafe28ac8fbe4af29c078fb9bad23d998fb52a9d0ca78fb09a53086f8fac09f430328fa7798083378fa2e8f800bb8f9e585aa8058f99c7a878518f9536e170e68f90a60591008f8c1514d7e78f87840f44d88f82f2f4d7178f7e61c58de28f79d081687f8f753f28662a8f70adba86298f6c1c37c7be8f678aa02a268f62f8f3aca68f5e67324e7d8f59d55c0eef8f554370ed398f50b170e89f8f4c1f5c00628f478d3233c08f42faf381ff
 else 0x9184fec5d1c0918076b92531917bee97ef979177666230339172de17e64a916e55b911219169cd45afff916544bdc22d9160bc2146ec915c33703d849157aaaaa53b915321d07d53914e98e1c517914a0fde7bc6914586c6a0aa9140fd9a3307913c745932229137eb039d449133619973ae912ed81ab4a3912a4e875f729125c4df735691213b22ef97911cb151d37d9118276c1e4c91139d71cf47910f1362e5b4910a893f60d89105ff073ffa910174ba825a90fcea59274190f85fe32df390f3d55895b190ef4ab95dc590eac005857390e6353d0bfd90e1aa5ff0a790dd1f6e32bc90d89467d17890d4094ccc2390cf7e1d220190caf2d8d25b90c6677fdc7090c1dc123f8390bd508ffade90b8c4f90dc190b4394d777190afad8d373590ab21b84c4c90a695ceb5fd90a209d0738c909d7dbd843f9098f195e754909465599c17908fd908a1c4908b4ca2f7a69086c0289cf8908233999106907da6f5d31190791a3d625e90748d703e299070008e65c2906b7397d8669066e68c9556)
 else (if i < 99 then 0x92a65b98d7cc92a1d8a88dbf929d55a3e8df9298d28ae86b92944f5d8bb3928fcc1bd1fd928b48c5ba8f9286c55b44b7928241dc6fb7927dbe493ad992793aa1a5649274b6e5aea39270331555dd926baf309a5892672b377b5f9262a729f838925e2308102992599ed1c27a92551a870e7992509627f366924c11b4708d92478d2c85349243089030a4923e83df72229239ff1a48f892357a40b46b9230f552b3c5922c7050464d9227eb396b479223660e2200921ee0ce69be921a5b7a41c49215d611a95a921150949fcc920ccb03245d9208455d36569203bfa2d4fb91ff39d3ff9991fab3f0b57091f62df8f5cb91f1a7ecbff091ed21cc132591e89b96eeb591e4154d51e191df8eef3bf591db087cac3391d681f5a1e291d1fb5a1c4b91cd74aa1ab791c8ede59c6791c4670ca0a391bfe01f26b691bb591d2de191b6d206b56b91b24adbbc9d91adc39c42bc91a93c48470f91a4b4dfc8d991a02d62c765919ba5d141f791971e2b37d591929670a844918e0ea1928c918986bdf5f4
 else 0x93c672c9180d93c1f4e9b61393bd76f626de93b8f8ee69bc93b47ad27df693affca262d393ab7e5e17a393a700059bb093a28198ee40939e03180ea493998482fc22939505d9b6069390871c3b99938c084a8c2893878964a6f993830a6a8b5a937e8b5c3895937a0c39adf493758d02eabd93710db7ee40936c8e58b7c593680ee5469693638f5d99fa935f0fc1b140935a90118baf9356104d2892935190748732934d1087a6d79348908686d0934410712666933f904784db933b1009a18293368fb77b9e93320f51127a932d8ed6656693290e4773a293248da43c8093200cecbf44931b8c20fb3793170b40efa493128a4c9bd5930e0943ff149309882718a9930506f5e7dc930085b06bfa92fc0456a44892f782e8901192f301662e9c92ee7fcf7f3592e9fe24812492e57c6533b292e0fa91962792dc78a9a7cd92d7f6ad67eb92d3749cd5cc92cef277f0b992ca703eb7fb92c5edf12ad692c16b8f489892bce919108692b8668e81ec92b3e3ef9c0f92af613c5e3e92aade74c7b8))
 else (if i < 102 then (if i < 101 then 0x94e54730472794e0ce56795294dc5568ab4494d7dc66dc5094d363510bc394ceea2738e594ca70e9630a94c5f797897a94c17e31ab8394bd04b7c87094b88b29df9594b41187f03494af97d1f9a394ab1e07fb2a94a6a429f41594a22a37e3b4949db031c95394993617a43d9494bbe973c1949041a73726948bc750edbf94874ce696d39482d26831b3947e57d5bdaa9479dd2f3a0194756274a6089470e7a60109946c6cc34a539467f1cc8131946376c1a4ee945efba2b4d6945a806fb035945605289658945189cd668e944d0e5e201d944892dac253944417434c81943f9b97bde8943b1fd815dd9436a40453a99432281c7698942dac207df594293010690c9424b3ec3728942037b3e797941bbb6779a094173f06ec939412c2923fb9940e4609725e9409c96c83cd94054cbb73539400cff6403993fc531ce9cd93f7d62f6f5693f3592dd02393eedc180b7e93ea5eee20b593e5e1b00f0c93e1645dd5d593dce6f7745793d8697ce9dd93d3ebee35b693cf6e4b572993caf0944d81
 else 0x9602db9e8fb495fe67bf27e695f9f3cbec5495f57fc4dc4995f10ba9f71695ec977b3c0f95e82338aa7c95e3aee241ae95df3a7800f995dac5f9e7a895d65167f50d95d1dcc2287495cd6808812e95c8f33afe8a95c47e599fd395c00964645e95bb945b4b7a95b71f3e546f95b2aa0d7e9495ae34c8c93195a9bf70339895a54a03bd1b95a0d4836501959c5eef2aa09597e9470d449593738b0c38958efdbb26d1958a87d75c58958611dfac2095819bd41574957d25b497a49578af8131ff95743939e3d3956fc2deac6c956b4c6f8b1c9566d5ec7f2e95625f5587f3955de8aaa4b6955971ebd4c89554fb191776955084326c10954c0d37d1e095479629483595431f06ce62953ea7d063af953a3086076c9535b927b8e7953141b5776c952cca2f424c9528529518d39523dae6fa4e951f6324e610951aeb4edb5c95167364d9899511fb66dfe0950d8354edb195090b2f0248950492f51cf295001aa73cfe94fba24561b994f729cf8a6f94f2b145b66f94ee38a7e50294e9bff6157d)
 else (if i < 103 then 0x971f32dabc98971ac3eab1e5971654e6ff4a9711e5cfa413970d76a49f9497090765f12397049813980e970028ad93a296fbb933e33896f749a6861f96f2da057ba696ee6a50c32196e9fa885be196e58aac453796e11abc7e7496dcaab906ea96d83aa1ddec96d3ca7702c696cf5a3874cb96cae9e6335096c679803da496c20906931596bd987932f996b927d81c9d96b4b7234f5596b0465aca6e96abd57e8d3b96a7648e971196a2f38ae738969e82737d09969a114857cf9695a00976df96912eb6d986968cbd507f1696884bd666e39683da489039967f68a6fa6a967af6f1a4c5967685288e9e9672134bb742966da15b1e0496692f56c2319664bd3ea31e96604b12c018965bd8d3186f9657667fab749652f4187878964e819d7eca964a0f0ebdbb96459c6c3499964129b5e2b6963cb6ebc7649638440de1ef9633d11c31a8962f5e16b5de962aeafd6de4962677d059079622048f769b961d913ac5e796191dd246439614aa55f6fc961036c5d760960bc321e6c196074f6a246e
 else 0x983a4fa262779835e596d07c98317b77c1e0982d114535f89828a6ff2c1898243ca5a394981fd2389bbd981b67b813ed9816fd240b729812927c81a1980e27c175ce9809bcf2e74f98055210d5759800e71b3f9497fc7c12250097f810f5850c97f3a5c55f0a97ef3a81b25097eacf2a7e3297e663bfc20397e1f8417d1497dd8cafaeb997d9210a564897d4b551731197d04985046497cbdda509a097c771b1820f97c305aa6d0497be998fc9d297ba2d6197d197b5c11fd65097b154ca84a497ace861a21c97a87be52e1097a40f5527d0979fa2b18eb1979b35fa62029796c92fa11997925c514b47978def5f5fe097898259de3497851540c5989780a8141562977c3ad3ccdc9777cd7feb5f97736018703d976ef29d5ac7976a850eaa4c9766176c5e239761a9b675a1975d3becf0119758ce0fccc89754601f0b19974ff21aaa5a974b8402a9d6974715d708e39742a797c6d1973e3944e2f79739cade5ca297355c6433249730edd665d3972c7f34f3fe9728107fdcf59723a1b7200c)))
 else (if i < 108 then (if i < 106 then (if i < 105 then 0x995434aa085e994fcf782e9c994b6a3302f6994704da84c099429f6eb356993e39ef8e079939d45d143099356eb7451f993108fe2031992ca331a4b899283d51d20c9923d75ea77f991f7158246f991b0b3e48289916a511120899123ed0815d990dd87c9584990972154dd099050b9aa9949900a50ca82998fc3e6b48e398f7d7b68b1698f370ee6e1b98ef0a12f14598eaa32413ea98e63c21d56298e1d50c34fd98dd6de3321698d906a6cbff98d49f57020998d037f3d39598cbd07d3fed98c768f3466c98c30155e66398be99a51f2c98ba31e0f01998b5ca09587f98b1621e57b498acfa1fed0b98a8920e17dc98a429e8d77b989fc1b02b3a989b596412729896f1048c73989288919897988e200b362f9889b771649198854ec423139880e6037108987c7d2f4dbf98781447b8979873ab4cb0dd986f423e35ec986ad91c471298666fe6e3a79862069e0afc985d9d41bc69985933d1f7419854ca4ebad6985060b80682984bf70dd99598478d5033619843237f133d983eb99a7880
 else 0x9a6ce49d4f5a9a68843a90a09a6423c4aa329a5fc33b9b669a5b629f63989a5701f0021f9a52a12d76529a4e4057bf8a9a49df6edd229a457e72ce6e9a411d6392c59a3cbc4129879a385b0b92029a33f9c2cb959a2f9866d5979a2b36f7af599a26d575583b9a2273dfcf959a1e123714b89a19b07b27039a154eac05c79a10ecc9b0649a0c8ad4262a9a0828cb66709a03c6af709699ff648043ed99fb023ddfd099f69fe8439399f23d7f6e9099eddb03601b99e97874179299e515d1944799e0b31bd59199dc5052dacb99d7ed76a34a99d38a872e6299cf27847b7399cac46e89ce99c6614558c899c1fe08e7bc99bd9ab9360299b9375642ed99b4d3e00dd999b07056961899ac0cb9db0499a7a909dbf399a34546983d999ee1700f35999a7d864035999619892a949991b578cda9998d515528c89988ed1e3b49998488d404869980247683cf997bc005b87f99775b81a1ed9972f6ea3f6c996e923f9057996a2d8193ff9965c8b049bf996163cbb0ee995cfed3c8dd995899c890e4)
 else (if i < 107 then 0x9b84621f196b9b800680fb359b7baacfdef29b774f0bc3fd9b72f334a9ad9b6e974a8f609b6a3b4d74709b65df3d58369b61831a3a0b9b5d26e4194d9b58ca9af5529b546e3ecd779b5011cfa1189b4bb54d6f899b4758b8382a9b42fc0ffa539b3e9f54b55c9b3a428668a29b35e5a5137b9b3188b0b5479b2d2ba94d5b9b28ce8edb109b2471615dc79b201420d4d19b1bb6cd3f8d9b1759669d559b12fbeced7e9b0e9e602f689b0a40c062659b05e30d85d59b01854799109afd276e9b6f9af8c9828c4c9af46b836afd9af00d7136e19aebaf4bef4e9ae75113939d9ae2f2c823299ade94699d4d9ada35f8015c9ad5d7734eb79ad178db84af9acd1a30a2a69ac8bb72a7ed9ac45ca193e19abffdbd65da9abb9ec61d359ab73fbbb9459ab2e09e39689aae816d9cf19aaa2229e33f9aa5c2d30baa9aa1636915859a9d03ec002f9a98a45bcaff9a9444b8754c9a8fe501fe709a8b853865c49a87255baaa39a82c56bcc5e9a7e6568ca579a7a0552a3de9a75a52958529a7144ece70a
 else 0x9c9aafc9af7d9c9658e5d9679c9201ef2e609c8daae5adca9c8953c956fc9c84fc9a295a9c80a55824369c7c4e0346f69c77f69b90f39c739f2101869c6f4793980e9c6aeff353e99c66984034729c62407a39039c5de8a160fb9c5990b5abb49c5538b718919c50e0a5a6e09c4c8881560b9c48304a25699c43d80014529c3f7fa322289c3b27334e419c36ceb097ff9c32761afebc9c2e1d7281d39c29c4b7209c9c256be8da7a9c211307aec29c1cba139cd59c18610ca40d9c1407f2c3c69c0faec5fb5a9c0b55864a259c06fc33af819c02a2ce2acd9bfe4955bb659bf9efca60a09bf5962c19db9bf13c7ae6729bece2b6c5c39be888dfb7229be42ef5b9f29bdfd4f8cd8c9bdb7ae8f1479bd720c624869bd2c690669d9bce6c47b6ea9bca11ec14c99bc5b77d7f939bc15cfbf6a59bbd026779579bb8a7c007089bb44d059f0d9baff23840c89bab9757eb909ba73c649ebd9ba2e15e59b19b9e86451bc29b9a2b18e44c9b95cfd9b2a79b91748786309b8d19225e409b88bdaa3a36))
 else (if i < 110 then (if i < 109 then 0x9dafd02ee6b49dab7dfb21db9da72bb4b0ad9da2d95b928b9d9e86efc6d49d9a34714ce19d95e1e024149d918f3c4bce9d8d3c85c36c9d88e9bc8a499d8496e09fc69d8043f203429d7bf0f0b41b9d779ddcb1ac9d734ab5fb5b9d6ef77c907c9d6aa43070759d6650d19aa39d61fd600e609d5da9dbcb0e9d595644d00c9d55029b1cb39d50aedeb0649d4c5b0f8a819d48072daa5f9d43b3390f629d3f5f31b8e69d3b0b17a64b9d36b6ead6ec9d3262ab4a299d2e0e58ff5c9d29b9f3f5ea9d25657c2d299d2110f1a47a9d1cbc545b3b9d1867a450c99d1412e184809d0fbe0bf5c09d0b6923a3e69d0714288e4c9d02bf1ab4569cfe69fa155b9cfa14c6b0bc9cf5bf8085d59cf16a2794069ced14bbdaa89ce8bf3d59189ce469ac0eb99ce01407fae19cdbbe511cf69cd7688774499cd312ab00429ccebcbbc0389cca66b9b38a9cc610a4d9969cc1ba7d31b79cbd6442bb4a9cb90df575ac9cb4b795603b9cb061227a539cac0a9cc34e9ca7b4043a919ca35d58df6d9c9f069ab14a
 else 0x9ec3c5d844c99ebf784a7b459ebb2aaa2d849eb6dcf75ae69eb28f3202cf9eae415a249e9ea9f36fbfb19ea5a572d3699ea157635f299e9d094162539e98bb0cdc3f9e946cc5cc569e901e6c31f39e8bd0000c7b9e8781815b4e9e8332f01dc69e7ee44c53499e7a9595fb379e7646cd14eb9e71f7f19fca9e6da9039b329e695a0306889e650aefe1259e60bbca2a6d9e5c6c91e1bf9e581d4706789e53cde998009e4f7e7995af9e4b2ef6fee89e46df61d30a9e428fba11759e3e3fffb98a9e39f032caa59e35a05344299e31506125789e2d005c6deb9e28b0451ce89e24601b31c99e200fdeabf09e1bbf8f8abd9e176f2dcd919e131eb973c99e0ece327cc39e0a7d98e7e29e062cecb4849e01dc2de2089dfd8b5c6fcc9df93a785d329df4e981a9979df09878545a9dec475c5cdc9de7f62dc27a9de3a4ec84959ddf5398a28c9ddb02321bbc9dd6b0b8ef879dd25f2d1d489dce0d8ea4619dc9bbdd842f9dc56a19bc119dc118434b6a9dbcc65a31939db8745e6def9db4224fffd9)
 else (if i < 111 then 0x9fd6934723cd9fd24a55601c9fce01513fc69fc9b83ac2309fc56f11e6b79fc125d6acc09fbcdc8913af9fb893291ae79fb449b6c1c39fb0003207ae9fabb69aec089fa76cf16e329fa323358d8e9f9ed96749809f9a8f86a16a9f96459394ae9f91fb8e22b19f8db1764acf9f89674c0c6f9f851d0f66f29f80d2c059b99f7c885ee4239f783deb059d9f73f364bd7d9f6fa8cc0b2c9f6b5e20ee089f67136365779f62c89370d69f5e7db10f8c9f5a32bc40f59f55e7b504789f519c9b59759f4d516f3f4c9f490630b5609f44badfbb149f406f7c4fc99f3c240672e09f37d87e23bb9f338ce361b89f2f41362c3f9f2af57682ab9f26a9a464659f225dbfd0c99f1e11c8c7369f19c5bf47119f1579a34fbd9f112d74e0979f0ce133f9069f0894e098669f04487abe199efffc0269849efbaf779a029ef762da4ef99ef3162a87c69eeec96843d09eea7c9382749ee62fac43129ee1e2b2850e9edd95a647c49ed948878a999ed4fb564cf19ed0ae128e259ecc60bc4d999ec813538ab1
 else 0xa0e83af4d507a0e3f6954188a0dfb2237881a0db6d9f7950a0d72909435aa0d2e460d607a0ce9fa630b6a0ca5ad952d0a0c615fa3bb6a0c1d108ead1a0bd8c055f82a0b946ef992ea0b501c79737a0b0bc8d5904a0ac7740ddf8a0a831e2257aa0a3ec712eeda09fa6edf9b0a09b6158852ea0971bb0d0c9a092d5f6dbe6a08e902aa5e6a08a4a4c2e2ea086045b7424a081be587727a07d784336a0a079321bb1f5a074ebe1e883a070a595d9b1a06c5f3784e1a06818c6e97ca063d24406e1a05f8baedc74a05b4507699aa056fe4dadb7a052b781a82ca04e70a35861a04a29b2bdb5a045e2afd78fa0419b9aa54fa03d5473265ba0390d395a19a034c5ed3fe4a0307e8ed727a02c371e1f41a027ef9b1799a023a805bf91a01f605e168aa01b18a41beaa016d0d7cf13a01288f92f6aa00e41083c51a009f904f525a005b0ef5953a00168c768369ffd208d21379ff8d84083b69ff48fe18f169ff0477042bb9febfeec9e059fe7b656a05c9fe36dae491c9fdf24f397b19fdadc268b73))))
 else (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 0xa1f8bf52c333a1f47f7ba9a4a1f03f928123a1ebff974917a1e7bf8a00e7a1e37f6aa7fba1df3f393db6a1dafef5c17fa1d6bea032bfa1d27e3890daa1ce3dbedb38a1c9fd331140a1c5bc953252a1c17be53ddea1bd3b233341a1b8fa4f11e6a1b4b968d932a1b07870888da1ac37661f5aa1a7f6499d01a1a3b51b00e9a19f73da4a75a19b3287790ba196f1228c15a192afab82f2a18e6e225d0ea18a2c8719cfa185ead9b897a181a91a38cea17d674899d8a1792564db1aa174e36efbfda170a166fbe9a16c5f4cda3ba1681d20965da163dae22fb7a15f9891a5aba15b562ef7a1a15713ba24fea152d1332d23a14e8e9a0f7da14a4beecb6aa14609316056a141c661cda2a13d838012b5a139408c2ef1a134fd8621c1a130ba6dea84a12c774388a4a1283406fb84a123f0b84289a11fad575d18a11b69e44a98a117265f0a6ca112e2c79bfaa10e9f1dfea4a10a5b6231d3a106179434eaa101d3b40750a0fd8fc1a862a0f94bbd1791a0f507a65438a0f0c37d5dc3a0ec7f42338f
 else 0xa30822ca940da303e7725cf0a2ffac083d08a2fb708c33b6a2f734fe4068a2f2f95e6282a2eebdac996fa2ea81e8e494a2e64613435ea2e20a2bb533a2ddce32397ba2d99226cf9ca2d556097705a2d119da2f16a2ccdd98f73ca2c8a145cedda2c464e0b561a2c02869aa31a2bbebe0acb5a2b7af45bc55a2b37298d878a2af35da0086a2aaf90933e9a2a6bc267204a2a27f31ba44a29e422b0c0ea29a051266caa295c7e7c9dea2918aab34b6a28d4d5ca6b6a2890ffc1f47a284d2899dd0a280950521bca27c576eaa6da27819c6374da273dc0bc7c4a26f9e3f5b37a26b6060f112a267227088b9a262e46e2192a25ea659bb07a25a6833547ea25629faed62a251ebb08513a24dad541b00a2496ee5ae8ba24530653f1ba240f1d2cc1aa23cb32e54eca2387477d8fca23435af57afa22ff6d4d06aa22bb7e84295a22778e9ad97a22339d910daa21efab66bc3a21abb81bdb6a2167c3b061ea2123ce2445ea20dfd7777dfa209bdfaa004a2057e6bbc3ca2013ecacbe8a1fcff17ce6b)
 else (if i < 115 then 0xa41667be4906a41230db7b3da40df9e6ea4ba409c2e095a1a4058bc87ca5a401549e9ec0a3fd1d62fb5fa3f8e61591efa3f4aeb661d3a3f077456a77a3ec3fc2ab49a3e8082e23b0a3e3d087d318a3df98cfb8e8a3db6105d48aa3d7292a256ca3d2f13caaf4a3ceb93d648da3ca812c51a0a3c64909719ba3c210d4c3e5a3bdd88e47e4a3b9a035fd06a3b567cbe2b6a3b12f4ff859a3acf6c23d5da3a8be22b126a3a485715326a3a04cae22bea39c13d91f5da397daf24869a393a1f99d4fa38f68ef1d76a38b2fd2c848a386f6a49d2fa382bd649b93a37e8412c2e0a37a4aaf127aa376113989cda371d7b22846a36d9e18ed4aa369646dd844a3652ab0e89aa360f0e21dbaa35cb7017708a3587d0ef3f1a354430a93dea35008f45633a34bcecc3a5ca34794923fc6a3435a4665d6a33f1fe8abf3a33ae579118aa336aaf795ffa332706438c1a32e35bef933a329fb07d6c2a325c03ed0d3a3218563e6d3a31d4a771823a3190f786433a314d467ca69a31099454a32a30c5e10e2f0
 else 0xa52390885f82a51f5e119fb4a51b2b8941f8a516f8ef45b2a512c643aa53a50e93866f46a50a60b793f7a5062dd717cea501fae4fa3ea4fdc7e13aafa4f994cbd88ca4f561a4d347a4f12e6c2a41a4ecfb21dcf1a4e8c7c5eabda4e49458530ea4e060d91556a4dc2d4830fca4d7f9a5a571a4d3c5f1721ba4cf922b9669a4cb5e5411c6a4c72a6ae39ba4c2f6700b54a4bec2638862a4ba8e455a2da4b65a15801da4b225d3f9a3a4adf180c625a4a9bd1be511a4a588a555d6a4a1541d17d9a49d1f832a8ba498ead78d51a494b61a3f9aa490814b40d1a48c4c6a9061a48817782db6a483e2741839a47fad5e4f55a47b7836d27aa47742fda10ca4730db2ba7ba46ed8561e30a46aa2e7cb94a4666d67c216a46237d6011da45e02328817a459cc7d566ea45596b66b8ba45160ddc6dda44d2af367c9a448f4f74dbda444bee97824a44088c9e666a43c529897f0a4381c558c2ca433e600c287a42faf9a3a67a42b7921f339a4274297ec68a4230bfc255ba41ed54e9d7ea41a9e8f5440))
 else (if i < 118 then (if i < 117 then 0xa62f9f7bf042a62b71680075a62743429775a623150bb4b2a61ee6c35797a61ab8697f90a61689fe2c0da6125b815c7ca60e2cf31048a609fe5346e3a605cfa1ffb9a601a0df3a37a5fd720af5cca5f9432531e4a5f5142dededa5f0e5252956a5ecb60ae389a5e886df1bf7a5e457a1d20ca5e028530539a5dbf8f2b4e6a5d7c980e080a5d399fd877aa5cf6a68a93ea5cb3ac2453aa5c70b0a5ad9a5c2db40e98ea5beab65f0c0a5ba7b796fe0a5b64b7b6659a5b21b6bd39aa5adeb4ab70fa5a9bb181021a5a58ad3de46a5a15a7e20e3a59d2a16d76ba598f99e0147a594c9139de8a5909877acb7a58c67ca2d1ea588370b1e90a584063a807aa57fd5585245a57ba464935fa577735f4338a57342486138a56f111feccba56adfe5e564a566ae9a4a68a5627d3d1b4aa55e4bce5773a55a1a4dfe50a555e8bc0f4ea551b71889dda54d85636d63a549539cb951a54521c46d11a540efda8810a53cbddf09bba5388bd1f17da53459b33ec6a5302782f0fca52bf5410791a527c2ed81f0
 else 0xa73a96e4ce42a7366d2a8d56a732435ef780a72e19820c32a729ef93cae1a725c59432f5a7219b8343dfa71d7160fd12a719472d5dfca7151ce86608a710f29214a9a70cc82a6954a7089db1636fa70473270270a700488b45c2a6fc1dde2cd8a6f7f31fb71ea6f3c84fe405a6ef9d6eb2fda6eb727c2373a6e7477834dba6e31c62e69ea6def13c382ea6dac60428fba6d69abab872a6d26f5fe604a6ce43f3b121a6ca18761936a6c5ece71dafa6c1c146be00a6bd9594f995a6b969d1cfe2a6b53dfd404fa6b112174a4fa6ace61fed4fa6a8ba1728c0a6a48dfcfc08a6a061d166a7a69c359467fea6980945ff7ea693dce62c97a68fb074eeb9a68b83f24551a687575e2fcda6832ab8ad9ca67efe01be2ea67ad13960f1a676a45f9551a67277745abea66e4a77b0a8a66a1d69967ca665f04a0ba9a661c3190f9ca65d95d6a1c3a6596882c18ea6553b1d6e6ca6510da6a7c8a64ce01e6d12a648b284bdb8a64484d99928a640571cfed2a63c294eee22a637fb6f6685a633cd7e676b)
 else (if i < 119 then 0xa8447907a4eca840539e0e20a83c2e234648a83808974cd6a833e2fa213aa82fbd4bc2e6a82b978c314fa82771bb6be1a8234bd97211a81f25e6434da81affe1df07a816d9cc44b2a812b3a573c1a80e8d6d6b9fa80a67242bc2a80640c9b39ba8021a5e0298a7fdf3e1182da7f9cd52f3c8a7f5a6b394dfa7f18002fadca7ed59412537a7e9326e135ba7e50b89c4bda7e0e49438cda7dcbd8d6ef9a7d8967566b5a7d46f4c1f73a7d04811989fa7cc20c5d1ada7c7f968ca0da7c3d1fa8132a7bfaa7af688a7bb82ea2981a7b75b48198ea7b33394c620a7af0bd02eaba7aae3fa5299a7a6bc13315ea7a2941aca6ba79e6c111d2ea79a43f62918a7961bc9ed9da791f38c6a29a78dcb3d9e2ca789a2dd8919a7857a6c2a60a78151e9816fa77d29558dbaa77900b04eafa774d7f9c3bda770af31ec56a76c8658c7e8a7685d6e55e4a764347295bca7600b6586dda75be24728b8a757b9177ac0a7538fd67c60a74f66842d09a74b3d208c2fa74713ab993ca742ea2553a3a73ec08dbad7
 else 0xa94d482215bca9492700403fa94505cd5d21a940e4896bdca93cc3346bdba938a1ce5c97a93480573d80a9305ecf0e09a92c3d35cda6a9281b8b7bc9a923f9d017e6a91fd803a16fa91bb62617d7a91794377a91a9137237c912a90f502702caa90b2e05272fa9070bd235aea902e98e2dbfa8fec7390ed1a8faa4d2d85aa8f6825b89cca8f25fd3229aa8ee3d39a234a8ea1a8f080ea8e5f7d3539aa8e1d506844ca8ddb2289994a8d98f3992e9a8d56c396fbaa8d149282f79a8cd2605d19ba8c902d25592a8c4df8dbacda8c0bc3800bea8bc98d126dea8b875592c98a8b451d01164a8b02e35d4b2a8ac0a8a75f1a8a7e6cdf493a8a3c3005011a89f9f2187d9a89b7b319b5fa89757308a10a893331e5363a88f0efaf6c5a88aeac673afa886c680c98ba882a229f7d2a87e7dc1fdf1a87a5948db5ea87634be8f87a872102319e1a86deb7679dba869c6b8aee6a865a1e9b878a8617d0995fea85d581846efa8593315cab7a8550e0220cca850e8dd489ca84cc3a7419ca8489e600b3b)))
 else (if i < 124 then (if i < 122 then (if i < 121 then 0xaa55066ad52faa50e987f3afaa4ccc94278eaa48af8f7045aa449279cd41aa4075533e02aa3c581bc1f5aa383ad35892aa341d7a014baa30000fbb98aa2be29486ebaa27c50862baaa23a76b4e79aa1f89bd499aaa1b6bfe5397aa174e2e6be1aa13304d91eeaa0f125bc530aa0af459051faa06d645512eaa02b820a8cfa9fe99eb0b7aa9fa7ba478a0a9f65d4cefb9a9f23ee47036a9ee206af98da9ea01e08b2fa9e5e3452496a9e1c498c532a9dda5db6c79a9d9870d19dca9d5682dccd4a9d1493d84d1a9cd2a3c414aa9c90b2a01b2a9c4ec06c57aa9c0ccd28c1ba9bcad8d5506a9b88e371faea9b46ecfeb89a9b04f57b80ba9ac2fce84a5a9a8103450cfa9a3f0891bf9a99fd0cce59aa99bb0ffad23a99791217208a993713233bda98f5131f1b8a98b3120ab6ba98710fe6047a982f0cb0fc3a97ed086b951a97ab0315c66a9768fcaf872a9726f538ceda96e4ecb1949a96a2e319cf5a9660d87176ba961eccb881ba95dcbfeee7aa959ab2149f9a9558a329a09a9516932de26
 else 0xab5bb611c746ab579d652777ab5384a7bf9cab4f6bd98f2eab4b52fa95a1ab473a0ad26cab43210a450aab3f07f8eceaab3aeed6c986ab36d5a3da59ab32bc601ecfab2ea30b9665ab2a89a64095ab2670301cccab2256a92a86ab1e3d116938ab1a2368d857ab1609af775aab11efe545baab0dd60a42e8ab09bc1e6e5cab05a221c790ab0188144df5aafd6df600ffaaf953c6e029aaf53986eaeaaaf11f3620b3aaed04d480fcaae8ea620b3baae4cfdebee7aae0b54a9b74aadc9aa5a058aad87fefcd09aad4652920fcaad04a519ba9aacc2f693c84aac814700303aac3f965ee9aaabfde4afec4aabbc31f32ecaab7a7e28a94aab38c950527aaaf7136a224aaab55c760f9aaa73a47411caaa31eb64207aa9f0314632daa9ae761a401aa96cb9e03feaa92afc98294aa8e93e41f38aa8a77edd966aa865be6b08baa823fcea420aa7e23a5b399aa7a076bde6faa75eb212413aa71cec583f9aa6db258fd9aaa6995db906baa65794d3bdfaa615cadff68aa5d3ffdda81aa59233ccc9c)
 else (if i < 123 then 0xac6159401b51ac5d44c12585ac59303189d9ac551b9147c5ac5106e05ec3ac4cf21ece45ac48dd4c95cfac44c869b4ceac40b3762abeac3c9e71f713ac38895d194fac34743790e0ac305f015d42ac2c49ba7defac283462f259ac241efab9fcac200981d44cac1bf3f840c8ac17de5dfee3ac13c8b30e14ac0fb2f76dd3ac0b9d2b1d9aac07874e1cdeac0371606b18abff5b6207c1abfb4552f24dabf72f332a36abf31902aef1abef02c17ffdabeaec6f9cc8abe6d60d04cfabe2bf99b786abdea915b467abda9280fae8abd67bdb8a84abd2652562acabce4e5e82dbabca3786ea87abc6209e992dabc209a58e3aabbdf29bc92dabb9db81497babb5c4560e9babb1ad1a1800abad95cd652baba97e6ff588aba56701c896aba14f82ddc7ab9d37f33496ab992052cc76ab9508a1a4e2ab90f0dfbd4fab8cd90d1532ab88c129ac04ab84a935813dab8091309450ab7c791ae4baab7860f471e9ab7448bd3b5cab7030754084ab6c181c80dbab67ffb2fbd6ab63e738b0edab5fcead9f96
 else 0xad65f2186744ad61e1be9dfdad5dd154509dad59c0d97e97ad55b04e2768ad519fb24a8bad4d8f05e777ad497e48fda7ad456d7b8c94ad415c9d93b8ad3d4baf128cad393ab00889ad3529a0752dad31188057ecad2d074fb043ad28f60e7daaad24e4bcbf9bad20d35a758bad1cc1e79ef7ad18b0643b5dad149ed04a2dad108d2bcae9ad0c7b76bd04ad0869b11ffbad0457daf345ad0045f4365dacfc33fce8bbacf821f509d9acf40fdc992faceffdb39635acebeb7a0066ace7d92fd73dace3c6d51a2facdfb469c8b6acdba1ede24dacd78f61666cacd37cc4548baccf6a16ac23accb57586cadacc7448995a3acc331aa267cacbf1eba1eb4acbb0bb97dc0acb6f8a84318acb2e5866e3aacaed253fe9aacaabf10f3b5aca6abbd4cfeaca2985909f0ac9e84e42a06ac9a715eacb6ac965dc89179ac924a21d7c8ac8e366a7f1dac8a22a286eeac860ec9eeb2ac81fae0b5e4ac7de6e6dbffac79d2dc6075ac75bec142c4ac71aa958260ac6d96591ec5ac69820c176aac656dae6bc6))
 else (if i < 126 then (if i < 125 then 0xae6982b6c27aae657679c203ae616a2c5ed1ae5d5dce9857ae5951606e13ae5544e1df82ae513852ec1eae4d2bb39361ae491f03d4c9ae451243afd1ae41057323eeae3cf89230a6ae38eba0d568ae34de9f11baae30d18ce510ae2cc46a4ee8ae28b7374ebaae24a9f3e406ae209ca00e45ae1c8f3bccefae1881c71f82ae1474420577ae1066ac7e4cae0c59068977ae084b502675ae043d8954c3ae002fb213dbadfc21ca6334adf813d2424fadf405c9b0a3adeff7b0ada6adebe98738dcade7db4d51baade3cd02f7bdaddfbea82a5baddbb03ce915add7a1c1335eadd3933508b8adcf8498689badcb75eb527fadc7672dc5e1adc3585fc23badbf49814706adbb3a9253bbadb72b92e7dbadb31c8302daadaf0d62a432adaafe31cb63ada6eef077e2ada2df9ea929ad9ed03c5eb6ad9ac0c99802ad96b1465483ad92a1b293b7ad8e920e5519ad8a82599822ad8672945c49ad8262bea10aad7e52d865e2ad7a42e1aa48ad7632da6db7ad7222c2afa6ad6e129a6f90ad6a0261acf3
 else 0xaf6c0d30dff5af6805085df8af63fccf9a33af5ff4869426af5bec2d4b47af57e3c3bf16af53db49ef11af4fd2bfdab5af4bca25817eaf47c17ae2e8af43b8bffe6eaf3faff4d393af3ba71961cdaf379e2da89baf339531a77caf2f8c255de9af2b8308cb60af2779dbef5faf23709ec962af1f675158e0af1b5df39d60af1754859654af134b074342af0f4178a39eaf0b37d9b6e8af072e2a7c9faf03246af438aeff1a9b1d37aefb10baf714aef706ca814caef2fcc9bb5faeeef2b8a4c1aeeae8973cf6aee6de658375aee2d42377bfaedec9d1194baedabf6e6799aed6b4fb6223aed2aa780868aece9fe459e0aeca95405608aec68a8bfc5eaec27fc74c59aebe74f2457daeba6a0ce73faeb65f17311eaeb254112296aeae48fabb21aeaa3dd3fa3aaea6329cdf62aea227556a10ae9e1bfd99c0ae9a10956decae96051ce617ae91f99401b6ae8dedfac048ae89e2512145ae85d697242cae81caccc878ae7dbef20da3ae79b306f329ae75a70b7886ae719aff9d35ae6d8ee360b5)
 else (if i < 127 then 0xb06d9396280eb0698f79f32bb0658b4d9d15b06187112548b05d82c48b45b0597e67ce8db05579faee96b051757deae7b04d70f0c2fbb0496c53764fb04567a60464b04162e86cb5b03d5e1aaec3b039593cca0bb035544ebe0ab0314f508a42b02d4a422e2bb0294523a949b0253ff4fb18b0213ab62312b01d356720bdb0193007f393b0152a989b10b011251916b3b00d1f8965fab00919e98865b00514397d71b0010e79449aaffd08a8dd5faff902c8473daff4fcd781b4aff0f6d68c42afecf0c56661afe8eaa40f93afe4e4728750afe0de30cd1cafdcd7dee070afd8d17cc0cdafd4cb0a6daeafd0c487e692afccbdf52af6afc8b7523a59afc4b09f1438afc0a9dbb80bafbca3082559afb89c245b97afb495305a46afb08e2c20e6afac8717aef1afa87ff303e4afa478be1f3cafa07179007aaf9c6a23a715af9862be1295af945b48426baf9053c2361aaf8c4c2bed20af88448566faaf843ccea321af803507a113af7c2d306053af782548e059af741d5120a3af70154920ae
 else 0xb16e17efd1b1b16a17d7d11cb16617afcf88b1621777cc73b15e172fc75db15a16d7bfc6b156166fb530b15215f7a719b14e156f9502b14a14d77e6bb146142f62cfb142137741b3b13e12af1a97b13a11d6ecf8b13610eeb855b1320ff67c31b12e0eee380bb12a0dd5eb62b1260cad95b2b1220b75367fb11e0a2ccd4bb11a08d4598db116076bdaccb11205f35085b10e046aba36b10a02d2175eb10601296781b101ff70aa1ab0fdfda7dea9b0f9fbcf04afb0f5f9e61babb0f1f7ed231cb0edf5e41a80b0e9f3cb0158b0e5f1a1d722b0e1ef689b5cb0dded1f4d89b0d9eac5ed25b0d5e85c79b0b0d1e5e2f2a9b0cde359578fb0c9e0bfa7e3b0c5de15e320b0c1db5c08cab0bdd892185bb0b9d5b81155b0b5d2cdf336b0b1cfd3bd7cb0adccc96faab0a9c9af0937b0a5c68489aab0a1c349f07db09dbfff3d2fb099bca46f41b095b9398633b091b5be817fb08db23360a7b089ae982327b085aaecc882b081a7315032b07da365b9b9b0799f8a0493b0759b9e303fb07197a23c3f)))))))



def mantissaRead (i : ℕ) : ℕ :=
  (mantissaPage (i / 64) >>> (48 * (Nat.mod i 64))) &&& 0xffffffffffff

def mantissaMatches (i : ℕ) : Bool :=
  Nat.beq (mantissaRead i) (logLower (8192 + i) 8192)

abbrev LogTableOK := Within (fun i => mantissaMatches i = true) 0 8192

def mantissaFast (k : ℕ) : ℕ :=
  if 8192 ≤ k ∧ k < 16384 then mantissaRead (k - 8192) else logLower k 8192

theorem mantissaFast_eq (h : LogTableOK) (k : ℕ) :
    mantissaFast k = logLower k logMantissa := by
  unfold mantissaFast
  split
  · rename_i hk
    have he := Nat.eq_of_beq_eq_true (h (k - 8192) (Nat.zero_le _) (by omega))
    simpa only [Nat.add_sub_of_le hk.1, logMantissa] using he
  · rfl

def fastLog (p : ℕ) : ℕ × ℕ :=
  let e := p.log2
  let u := 2 ^ e
  let k := (p * logMantissa) / u
  let r := Nat.mod (p * logMantissa) u
  let z := logScale * r / (u * k)
  let m := e * 195103586505159 + mantissaFast k + z
  (m - logFudge, m + 17 * e + 18)

theorem fastLog_eq (h : LogTableOK) (p : ℕ) :
    fastLog p = scaledLog p := by
  have hf : mantissaFast = fun x => logLower x logMantissa := funext (mantissaFast_eq h)
  have hc : logLower 2 1 = 195103586505159 := by decide +kernel
  unfold fastLog
  rw [← hc, hf, Nat.log2_eq_log_two]
  rfl

structure Moments where
  count : ℕ
  degreeSum : ℕ

def momentsAt (b polynomial z : ℕ) : Moments :=
  let digits := polynomial % ((b + 1) ^ (z + 1))
  let totals := digits % (b ^ 2)
  ⟨totals % b, totals / b⟩

theorem momentsAt_eq {ι : Type*} (s : Finset ι) (b z : ℕ) (f : ι → ℕ)
    (hc : s.card < b) (hm : ∑ i ∈ s, f i < b) :
    momentsAt b (packed s (b + 1) f) z =
      ⟨(s.filter (fun i => f i ≤ z)).card, ∑ i ∈ s.filter (fun i => f i ≤ z), f i⟩ := by
  let t := s.filter (fun i => f i ≤ z)
  have hct : t.card < b := (Finset.card_filter_le ..).trans_lt hc
  have hmt : ∑ i ∈ t, f i < b :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans_lt hm
  have hd := unpackMoments t b f hct hmt
  dsimp only [momentsAt]
  rw [packedThrough s (b + 1) z f (by omega) (by omega)]
  exact congrArg₂ Moments.mk hd.1 hd.2

def weightUnits (off st : ℕ) (m : Moments) : ℕ :=
  st * (off * m.count + m.degreeSum)

theorem filterReconstruct {ι : Type*} (s : Finset ι) (b off st width lo hi : ℕ)
    (f : ι → ℕ) (w : ι → ℝ) (keep : ι → Prop) [DecidablePred keep]
    (hc : s.card < b) (hm : ∑ i ∈ s, f i < b)
    (hlo : ∀ i ∈ s, f i ≤ lo → keep i) (hhi : ∀ i ∈ s, keep i → f i ≤ hi)
    (hl : ∀ i ∈ s, (st : ℝ) * (off + (f i : ℝ)) ≤ w i)
    (hu : ∀ i ∈ s, w i ≤ (st : ℝ) * (off + (f i : ℝ)) + width) :
    let l := momentsAt b (packed s (b + 1) f) lo
    let h := momentsAt b (packed s (b + 1) f) hi
    (weightUnits off st l : ℝ) ≤ ∑ i ∈ s.filter keep, w i ∧
      ∑ i ∈ s.filter keep, w i ≤ ↑(weightUnits off st h + width * h.count) := by
  classical
  dsimp only
  rw [momentsAt_eq s b lo f hc hm, momentsAt_eq s b hi f hc hm]
  have formula (t : Finset ι) :
      (weightUnits off st ⟨t.card, ∑ i ∈ t, f i⟩ : ℝ) =
        ∑ i ∈ t, (st : ℝ) * (off + (f i : ℝ)) := by
    simp only [weightUnits, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum,
      mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have nn (i : ι) (his : i ∈ s) : 0 ≤ w i :=
    (show (0 : ℝ) ≤ st * (off + (f i : ℝ)) by positivity).trans (hl i his)
  constructor
  · rw [formula]
    calc
      _ ≤ ∑ i ∈ s.filter (fun i => f i ≤ lo), w i :=
        Finset.sum_le_sum fun i hi' => hl i (Finset.mem_filter.mp hi').1
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hx => by obtain ⟨hs, hi'⟩ := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨hs, hlo i hs hi'⟩)
        (fun i hi' _ => nn i (Finset.mem_filter.mp hi').1)
  · rw [Nat.cast_add, formula, Nat.cast_mul]
    calc
      _ ≤ ∑ i ∈ s.filter (fun i => f i ≤ hi), w i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hx => by obtain ⟨hs, hi'⟩ := Finset.mem_filter.mp hx; exact Finset.mem_filter.mpr ⟨hs, hhi i hs hi'⟩)
          (fun i hi' _ => nn i (Finset.mem_filter.mp hi').1)
      _ ≤ ∑ i ∈ s.filter (fun i => f i ≤ hi), ((st : ℝ) * (off + (f i : ℝ)) + width) :=
        Finset.sum_le_sum fun i hi' => hu i (Finset.mem_filter.mp hi').1
      _ = _ := by rw [Finset.sum_add_distrib]; simp only [Finset.sum_const, nsmul_eq_mul]; ring

theorem scaledLog_gap {p : ℕ} (hp : p ≤ upper) :
    (scaledLog p).2 ≤ (scaledLog p).1 + roundError := by
  have he : Nat.log 2 p ≤ 34 :=
    (Nat.log_monotone (b := 2) hp).trans (by decide : Nat.log 2 upper ≤ 34)
  unfold scaledLog
  dsimp only
  change _ + 17 * Nat.log 2 p + 18 ≤ _ - 4194304 + 4200000
  omega

/-- A cubic interpolation of the logarithm inside a short block of integers. -/
def aLogAt (K l p0 e : ℕ) : ℕ :=
  l - 790000000 + e * (logScale / p0) + e ^ 3 / 2 ^ K * (logScale * 2 ^ K / (3 * p0 ^ 3)) -
    e ^ 2 * (logScale / (2 * p0 ^ 2))

def aBase (p : ℕ) : ℕ :=
  if p < 12288 then 96 * (p / 96) else if p < 270336 then 192 * (p / 192) else 6144 * (p / 6144)

def aPrec (p : ℕ) : ℕ := if p < 270336 then 0 else 20

def aLog (p : ℕ) : ℕ := aLogAt (aPrec p) (scaledLog (aBase p)).1 (aBase p) (p - aBase p)

theorem log_cubic {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 25) :
    |Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)| ≤ 1 / 375000 := by
  have hx : |(-x)| < 1 := by rw [abs_neg, abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  rw [abs_neg, abs_of_nonneg h0] at h
  have e : Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3) =
      (-x) ^ (0 + 1) / ((0 : ℕ) + 1) + (-x) ^ (1 + 1) / ((1 : ℕ) + 1) + (-x) ^ (2 + 1) / ((2 : ℕ) + 1) +
        Real.log (1 - -x) := by
    rw [sub_neg_eq_add]; push_cast; ring
  rw [e]
  refine h.trans ?_
  have h4 : x ^ (3 + 1) ≤ (1 / 25) ^ 4 := pow_le_pow_left₀ h0 h1 4
  rw [div_le_iff₀ (by linarith)]
  norm_num at h4 ⊢
  linarith

set_option maxHeartbeats 1000000 in
theorem aLog_bounds {p : ℕ} (hp : cutoff < p) (hu : p ≤ upper) :
    (aLog p : ℝ) ≤ (logScale : ℝ) * Real.log p ∧
      (logScale : ℝ) * Real.log p ≤ (aLog p : ℝ) + degErr := by
  have hp' : 2500 < p := hp
  have hb1 : 2496 ≤ aBase p := by unfold aBase; split_ifs <;> omega
  have hb2 : aBase p ≤ p := by unfold aBase; split_ifs <;> omega
  have hb3 : ((p - aBase p ≤ 383 ∧ aPrec p = 0) ∨ (p - aBase p ≤ 6143 ∧ 270336 ≤ aBase p ∧ aPrec p = 20)) ∧
      25 * (p - aBase p) ≤ aBase p := by
    unfold aBase aPrec; split_ifs <;> omega
  have hl := scaledLogSound (show 0 < aBase p by omega)
  have hg := scaledLog_gap (hb2.trans hu)
  have hval : aLog p = (scaledLog (aBase p)).1 - 790000000 + (p - aBase p) * (logScale / (aBase p)) +
      (p - aBase p) ^ 3 / 2 ^ aPrec p * (logScale * 2 ^ aPrec p / (3 * aBase p ^ 3)) -
      (p - aBase p) ^ 2 * (logScale / (2 * aBase p ^ 2)) := rfl
  set K := aPrec p with hK
  set p0 := aBase p with hp0
  set e := p - p0 with he
  have hpe : p = p0 + e := by omega
  have hp0R : (2496 : ℝ) ≤ p0 := by exact_mod_cast hb1
  have he6 : e ≤ 6143 := by rcases hb3.1 with h | h <;> omega
  have heR : (e : ℝ) ≤ 6143 := by exact_mod_cast he6
  have he25 : 25 * (e : ℝ) ≤ p0 := by exact_mod_cast hb3.2
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  set x : ℝ := (e : ℝ) / p0 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 25 := by
    rw [hx, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hlog : Real.log p = Real.log p0 + Real.log (1 + x) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    congr 1
    rw [hx, hpe, Nat.cast_add]
    have : (p0 : ℝ) ≠ 0 := by linarith
    field_simp
  have hc := abs_le.mp (log_cubic hx0 hx1)
  have hs : (logScale : ℝ) = 281474976710656 := by norm_num [logScale]
  have h1b := castDivBounds logScale p0 (by omega)
  have h2b := castDivBounds logScale (2 * p0 ^ 2) (by positivity)
  have h3b := castDivBounds (logScale * 2 ^ K) (3 * p0 ^ 3) (by positivity)
  have h4b := castDivBounds (e ^ 3) (2 ^ K) (by positivity)
  set r1 := logScale / p0 with hr1
  set r2 := logScale / (2 * p0 ^ 2) with hr2
  set r3 := logScale * 2 ^ K / (3 * p0 ^ 3) with hr3
  set g := e ^ 3 / 2 ^ K with hg3
  push_cast at h2b h3b h4b
  rw [hs] at h1b h2b h3b
  have hpne : (p0 : ℝ) ≠ 0 := by linarith
  have m1 : (e : ℝ) * (281474976710656 / p0) = 281474976710656 * x := by rw [hx]; ring
  have m2 : (e : ℝ) ^ 2 * (281474976710656 / (2 * p0 ^ 2)) = 281474976710656 * (x ^ 2 / 2) := by
    rw [hx]; field_simp
  have hK0 : (0 : ℝ) < 2 ^ K := by positivity
  have m3 : ((e : ℝ) ^ 3 / 2 ^ K) * (281474976710656 * 2 ^ K / (3 * p0 ^ 3)) = 281474976710656 * (x ^ 3 / 3) := by
    rw [hx]; field_simp
  have e2 : (e : ℝ) ^ 2 ≤ 37736449 := by
    have := pow_le_pow_left₀ he0 heR 2
    norm_num at this ⊢
    linarith
  -- the cubic term
  have hG : (e : ℝ) ^ 3 / 2 ^ K ≤ 56181887 ∧ 281474976710656 * (2 : ℝ) ^ K / (3 * p0 ^ 3) ≤ 10000 := by
    rcases hb3.1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · have h1R : (e : ℝ) ≤ 383 := by exact_mod_cast h1
      have h4 := pow_le_pow_left₀ he0 h1R 3
      have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2496) hp0R 3
      rw [h2]
      constructor
      · norm_num at h4 ⊢; linarith
      · rw [div_le_iff₀ (by positivity)]
        norm_num at h5 ⊢; linarith
    · have h4 := pow_le_pow_left₀ he0 heR 3
      have h2R : (270336 : ℝ) ≤ p0 := by exact_mod_cast h2
      have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 270336) h2R 3
      rw [h3]
      constructor
      · rw [div_le_iff₀ (by norm_num)]
        norm_num at h4 ⊢; linarith
      · rw [div_le_iff₀ (by positivity)]
        norm_num at h5 ⊢; linarith
  have cub1 : (g : ℝ) * r3 ≤ 281474976710656 * (x ^ 3 / 3) := by
    rw [← m3]
    exact mul_le_mul h4b.1 h3b.1 (Nat.cast_nonneg _) (by positivity)
  have cub2 : 281474976710656 * (x ^ 3 / 3) ≤ (g : ℝ) * r3 + 56300000 := by
    rw [← m3]
    set G : ℝ := (e : ℝ) ^ 3 / 2 ^ K
    set R : ℝ := 281474976710656 * (2 : ℝ) ^ K / (3 * p0 ^ 3)
    have hR0 : 0 ≤ R := by positivity
    have h1 : (G - 1) * R ≤ (g : ℝ) * R := mul_le_mul_of_nonneg_right (by linarith [h4b.2]) hR0
    have h2 : (g : ℝ) * R ≤ (g : ℝ) * (r3 + 1) := mul_le_mul_of_nonneg_left h3b.2 (Nat.cast_nonneg _)
    linarith [h4b.1, hG.1, hG.2]
  have a1 := mul_le_mul_of_nonneg_left h1b.1 he0
  have b1 := mul_le_mul_of_nonneg_left h1b.2 he0
  have a2 := mul_le_mul_of_nonneg_left h2b.1 (pow_nonneg he0 2)
  have b2 := mul_le_mul_of_nonneg_left h2b.2 (pow_nonneg he0 2)
  rw [m1] at a1 b1
  rw [m2] at a2 b2
  have hlog1 : (1 : ℝ) ≤ Real.log p0 := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set l := (scaledLog p0).1 with hldef
  have hl1 : (l : ℝ) ≤ 281474976710656 * Real.log p0 := by rw [← hs]; exact hl.1
  have hl2 : 281474976710656 * Real.log p0 ≤ (l : ℝ) + 4200000 := by
    have h1 := hl.2
    rw [hs] at h1
    have h2 : ((scaledLog p0).2 : ℝ) ≤ (l : ℝ) + 4200000 := by exact_mod_cast hg
    linarith
  have hx2 : x ^ 2 ≤ (1 / 25) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
  have hlbig : 790000000 ≤ l := by
    have : (790000000 : ℝ) ≤ l := by linarith
    exact_mod_cast this
  have hsub : e ^ 2 * r2 ≤ l - 790000000 + e * r1 + g * r3 := by
    have h1 : ((e ^ 2 * r2 : ℕ) : ℝ) ≤ (l : ℝ) - 790000000 := by
      push_cast
      norm_num at hx2
      linarith
    have h2 : e ^ 2 * r2 ≤ l - 790000000 := by
      have h3 : ((l - 790000000 : ℕ) : ℝ) = (l : ℝ) - 790000000 := by rw [Nat.cast_sub hlbig, Nat.cast_ofNat]
      rw [← h3] at h1
      exact_mod_cast h1
    omega
  have hvalR : (aLog p : ℝ) = (l : ℝ) - 790000000 + e * r1 + (g : ℝ) * r3 - (e : ℝ) ^ 2 * r2 := by
    rw [hval, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_add, Nat.cast_sub hlbig]
    push_cast
    ring
  rw [hvalR, hlog, hs]
  have hdeg : ((degErr : ℕ) : ℝ) = 1610000000 := by norm_num [degErr]
  rw [hdeg]
  constructor
  · linarith [hc.1]
  · linarith [hc.2]

theorem aBase_pos {p : ℕ} (hp : cutoff < p) : 2496 ≤ aBase p := by
  have hp' : 2500 < p := hp
  unfold aBase; split_ifs <;> omega

def degree (p : ℕ) : ℕ := aLog p / stride - offset
def totalDegree (u : ℕ × ℕ) : ℕ := degree u.1 + degree u.2

theorem offset_le_div {p : ℕ} (hp : cutoff < p) (hu : p ≤ upper) :
    offset ≤ aLog p / stride := by
  have h1 : offset * stride + degErr ≤ (scaledLog (cutoff + 1)).1 := by decide +kernel
  have h2 : ((scaledLog (cutoff + 1)).1 : ℝ) ≤ (logScale : ℝ) * Real.log ((cutoff : ℝ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (scaledLogSound (by decide : 0 < cutoff + 1)).1
  have h3 := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num [cutoff]) (by exact_mod_cast hp : ((cutoff : ℝ) + 1) ≤ p))
    (by positivity : (0 : ℝ) ≤ logScale)
  have h4 := (aLog_bounds hp hu).2
  have h1R : (offset : ℝ) * stride + degErr ≤ ((scaledLog (cutoff + 1)).1 : ℝ) := by exact_mod_cast h1
  have hle : (offset : ℝ) * stride ≤ (aLog p : ℝ) := by linarith only [h1R, h2, h3, h4]
  have hnat : offset * stride ≤ aLog p := by exact_mod_cast hle
  exact (Nat.le_div_iff_mul_le (by decide : 0 < stride)).mpr hnat

theorem degreeBounds {p : ℕ} (hp : cutoff < p) (hu : p ≤ upper) :
    (stride : ℝ) * (offset + (degree p : ℝ)) ≤ (logScale : ℝ) * Real.log (p : ℝ) ∧
    (logScale : ℝ) * Real.log (p : ℝ) ≤ (stride : ℝ) * (offset + (degree p : ℝ) + 1) + degErr := by
  have hs := aLog_bounds hp hu
  have hoff := offset_le_div hp hu
  have hsum : offset + degree p = aLog p / stride := by unfold degree; omega
  have hreal : (offset : ℝ) + (degree p : ℝ) = ((aLog p / stride : ℕ) : ℝ) := by exact_mod_cast hsum
  have hl : (aLog p / stride) * stride ≤ aLog p := Nat.div_mul_le_self ..
  have hu' : aLog p ≤ (aLog p / stride + 1) * stride := by
    have h1 := Nat.div_add_mod (aLog p) stride
    have h2 := Nat.mod_lt (aLog p) (by decide : 0 < stride)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (aLog p / stride)]
    omega
  rw [hreal]
  have hlR : ((aLog p / stride : ℕ) : ℝ) * stride ≤ aLog p := by exact_mod_cast hl
  have huR : (aLog p : ℝ) ≤ (((aLog p / stride : ℕ) : ℝ) + 1) * stride := by exact_mod_cast hu'
  constructor
  · linarith [hs.1]
  · have h9 := hs.2
    refine h9.trans ?_
    rw [mul_comm (stride : ℝ)]
    exact add_le_add huR le_rfl

def primeBoxAllAt (M : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter fun p => cutoff < p ∧ p.Prime

def primeBoxAt (M q a : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter fun p => cutoff < p ∧ p.Prime ∧ p % q = a

def allPairBoxAt (M q a : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter fun u =>
    cutoff < u.1 ∧ u.1.Prime ∧ cutoff < u.2 ∧ u.2.Prime ∧ (u.1 * u.2) % q = a

abbrev primeBoxAll : Finset ℕ := primeBoxAllAt pairMax
abbrev primeBox (q a : ℕ) : Finset ℕ := primeBoxAt pairMax q a
abbrev allPairBox (q a : ℕ) : Finset (ℕ × ℕ) := allPairBoxAt pairMax q a

theorem box_mem_at {M q p r a : ℕ} : (p, r) ∈ allPairBoxAt M q a ↔
    p ≤ M ∧ r ≤ M ∧ cutoff < p ∧ p.Prime ∧ cutoff < r ∧ r.Prime ∧ (p * r) % q = a := by
  simp only [allPairBoxAt, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  tauto

theorem box_mem {q p r a : ℕ} : (p, r) ∈ allPairBox q a ↔
    p ≤ pairMax ∧ r ≤ pairMax ∧ cutoff < p ∧ p.Prime ∧ cutoff < r ∧ r.Prime ∧ (p * r) % q = a :=
  box_mem_at

theorem box_selected {q n a : ℕ} (hn : n ≤ upper) :
    (allPairBox q a).filter (fun u => u.1 * u.2 ≤ n) = largePairs q n a := by
  ext ⟨p, r⟩
  rw [Finset.mem_filter, box_mem, mem_largePairs]
  constructor
  · rintro ⟨⟨_, _, hp, pp, hr, pr, hmod⟩, hle⟩
    exact ⟨pp, hp, pr, hr, hle, hmod⟩
  · rintro ⟨pp, hp, pr, hr, hprod, hmod⟩
    have hpc : p * cutoff ≤ upper := (Nat.mul_le_mul_left p hr.le).trans (hprod.trans hn)
    have hrc : r * cutoff ≤ upper := by
      calc r * cutoff ≤ r * p := Nat.mul_le_mul_left _ hp.le
           _ = p * r := Nat.mul_comm _ _
           _ ≤ upper := hprod.trans hn
    exact ⟨⟨(Nat.le_div_iff_mul_le (by decide)).2 hpc, (Nat.le_div_iff_mul_le (by decide)).2 hrc,
      hp, pp, hr, pr, hmod⟩, hprod⟩

theorem box_capacity_at (M q a : ℕ) (hM : M ≤ pairMax) :
    (allPairBoxAt M q a).card < digitMod ∧ ∑ u ∈ allPairBoxAt M q a, totalDegree u < digitMod := by
  have hcard : (allPairBoxAt M q a).card ≤ (M + 1) * (M + 1) := by
    apply (Finset.card_filter_le ..).trans
    simp only [Finset.card_product, Finset.card_range, le_refl]
  have hcardP : (allPairBoxAt M q a).card ≤ (pairMax + 1) * (pairMax + 1) :=
    hcard.trans (Nat.mul_le_mul (Nat.succ_le_succ hM) (Nat.succ_le_succ hM))
  have hd {p : ℕ} (hp : cutoff < p) (hN : p ≤ M) : degree p ≤ 540000 := by
    have hN' := hN.trans hM
    have hu := hN'.trans (by decide : pairMax ≤ upper)
    have h := (degreeBounds hp hu).1
    have hlog := log_pairMax (by omega : 0 < p) hN'
    norm_num only [stride, offset, logScale, Nat.cast_ofNat] at h
    exact_mod_cast (show (degree p : ℝ) ≤ 540000 by linarith)
  refine ⟨hcardP.trans_lt (by norm_num [pairMax, upper, cutoff, digitMod, digitBase]), ?_⟩
  calc
    _ ≤ ∑ _u ∈ allPairBoxAt M q a, (1080000 : ℕ) := by
      apply Finset.sum_le_sum
      rintro ⟨p, r⟩ hu
      obtain ⟨hP, hR, hp, _, hr, _, _⟩ := (box_mem_at (M := M) (q := q) (p := p) (r := r) (a := a)).mp hu
      exact Nat.add_le_add (hd hp hP) (hd hr hR)
    _ = (allPairBoxAt M q a).card * 1080000 := by simp
    _ ≤ ((pairMax + 1) * (pairMax + 1)) * 1080000 := Nat.mul_le_mul_right _ hcardP
    _ < digitMod := by norm_num [pairMax, upper, cutoff, digitMod, digitBase]

theorem pair_enclosure {p r : ℕ} (hp : cutoff < p) (hr : cutoff < r)
    (hP : p ≤ pairMax) (hR : r ≤ pairMax) :
    let v := (logScale : ℝ) * Real.log ((p : ℝ) * r)
    let base := (stride : ℝ) * ((2 * offset : ℕ) + (totalDegree (p, r) : ℝ))
    base ≤ v ∧ v ≤ base + pairWidth := by
  dsimp only
  have hlim : pairMax ≤ upper := by decide
  have h1 := degreeBounds hp (hP.trans hlim)
  have h2 := degreeBounds hr (hR.trans hlim)
  rw [Real.log_mul (by exact_mod_cast (show p ≠ 0 by omega)) (by exact_mod_cast (show r ≠ 0 by omega))]
  simp only [totalDegree, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pairWidth]
  norm_num only [stride, offset, degErr, Nat.cast_ofNat] at h1 h2 ⊢
  constructor <;> linarith only [h1.1, h2.1, h1.2, h2.2]

def loCut (n : ℕ) : ℕ := (scaledLog n).1 / stride - (2 * offset + 3)
def hiCut (n : ℕ) : ℕ := (scaledLog n).2 / stride - 2 * offset

def pairBounds (poly n : ℕ) : ℕ × ℕ :=
  let l := momentsAt digitMod poly (loCut n)
  let h := momentsAt digitMod poly (hiCut n)
  (weightUnits (2 * offset) stride l, weightUnits (2 * offset) stride h + pairWidth * h.count)

theorem pairBounds_sound_at_M (M q n a : ℕ) (hM : M ≤ pairMax) (hn : n ≤ upper) (hn0 : 0 < n)
    (hm : 2 * offset + 3 ≤ (scaledLog n).1 / stride)
    (hselected : (allPairBoxAt M q a).filter (fun u => u.1 * u.2 ≤ n) = largePairs q n a) :
    let bounds := pairBounds (packed (allPairBoxAt M q a) digitBase totalDegree) n
    (bounds.1 : ℝ) ≤ (logScale : ℝ) * ∑ u ∈ largePairs q n a, Real.log ((u.1 : ℝ) * u.2) ∧
    (logScale : ℝ) * (∑ u ∈ largePairs q n a, Real.log ((u.1 : ℝ) * u.2)) ≤ (bounds.2 : ℝ) := by
  have hsize := box_capacity_at M q a hM
  have hs := scaledLogSound hn0
  let keep (u : ℕ × ℕ) := u.1 * u.2 ≤ n
  let weight (u : ℕ × ℕ) := (logScale : ℝ) * Real.log ((u.1 : ℝ) * u.2)
  have hscale : (0 : ℝ) < logScale := by norm_num [logScale]
  have hL : ∀ u ∈ allPairBoxAt M q a, totalDegree u ≤ loCut n → keep u := by
    rintro ⟨p, r⟩ hbox hk
    obtain ⟨hP, hR, hp, pp, hr, pr, _⟩ := (box_mem_at (M := M) (q := q) (p := p) (r := r) (a := a)).mp hbox
    have hb := (pair_enclosure hp hr (hP.trans hM) (hR.trans hM)).2
    have he : (2 * offset + 3) + loCut n = (scaledLog n).1 / stride := by unfold loCut; omega
    have he' : 2 * offset + totalDegree (p, r) + 3 ≤ (scaledLog n).1 / stride := by omega
    have hw : (2 * offset + totalDegree (p, r) + 3 : ℕ) * stride ≤ (scaledLog n).1 :=
      (Nat.le_div_iff_mul_le (by norm_num [stride])).mp he'
    have hrR : ((2 * offset : ℕ) + (totalDegree (p, r) : ℝ) + 3) * (stride : ℝ) ≤ ((scaledLog n).1 : ℝ) := by
      exact_mod_cast hw
    have hh : pairWidth ≤ 3 * stride := by norm_num [pairWidth, stride, degErr]
    have hh' : (pairWidth : ℝ) ≤ 3 * (stride : ℝ) := by exact_mod_cast hh
    have hl : (logScale : ℝ) * Real.log ((p : ℝ) * r) ≤ (logScale : ℝ) * Real.log n := by
      linarith only [hb, hrR, hh', hs.1]
    have hl' := (mul_le_mul_iff_right₀ hscale).mp hl
    have hprod : (p : ℝ) * r ≤ n :=
      (Real.log_le_log_iff (mul_pos (by exact_mod_cast pp.pos) (by exact_mod_cast pr.pos)) (by exact_mod_cast hn0)).mp hl'
    exact_mod_cast hprod
  have hU : ∀ u ∈ allPairBoxAt M q a, keep u → totalDegree u ≤ hiCut n := by
    rintro ⟨p, r⟩ hbox hk
    obtain ⟨hP, hR, hp, pp, hr, pr, _⟩ := (box_mem_at (M := M) (q := q) (p := p) (r := r) (a := a)).mp hbox
    have hprod : (p : ℝ) * r ≤ n := by exact_mod_cast (show p * r ≤ n from hk)
    have hl := mul_le_mul_of_nonneg_left
      (Real.log_le_log (mul_pos (by exact_mod_cast pp.pos) (by exact_mod_cast pr.pos)) hprod) hscale.le
    have low := (pair_enclosure hp hr (hP.trans hM) (hR.trans hM)).1
    have hrc : ((2 * offset : ℕ) + (totalDegree (p, r) : ℝ)) * (stride : ℝ) ≤ ((scaledLog n).2 : ℝ) := by
      linarith only [hs.2, hl, low]
    have hc : (2 * offset + totalDegree (p, r)) * stride ≤ (scaledLog n).2 := by exact_mod_cast hrc
    have hdiv := (Nat.le_div_iff_mul_le (by norm_num [stride])).mpr hc
    unfold hiCut; omega
  have h := filterReconstruct (allPairBoxAt M q a) digitMod (2 * offset) stride pairWidth (loCut n) (hiCut n)
    totalDegree weight keep hsize.1 hsize.2 hL hU
    (by rintro ⟨p, r⟩ hm'; obtain ⟨hP, hR, hp, _, hr, _⟩ := (box_mem_at (M := M) (q := q) (p := p) (r := r) (a := a)).mp hm'; exact (pair_enclosure hp hr (hP.trans hM) (hR.trans hM)).1)
    (by rintro ⟨p, r⟩ hm'; obtain ⟨hP, hR, hp, _, hr, _⟩ := (box_mem_at (M := M) (q := q) (p := p) (r := r) (a := a)).mp hm'; exact (pair_enclosure hp hr (hP.trans hM) (hR.trans hM)).2)
  have hbase : digitMod + 1 = digitBase := by norm_num [digitMod, digitBase]
  dsimp only [keep, weight] at h
  rw [hbase, hselected, ← Finset.mul_sum] at h
  exact h

theorem pairBounds_sound_at (q n a : ℕ) (hn : n ≤ upper) (hn0 : 0 < n)
    (hm : 2 * offset + 3 ≤ (scaledLog n).1 / stride) :
    let bounds := pairBounds (packed (allPairBox q a) digitBase totalDegree) n
    (bounds.1 : ℝ) ≤ (logScale : ℝ) * ∑ u ∈ largePairs q n a, Real.log ((u.1 : ℝ) * u.2) ∧
    (logScale : ℝ) * (∑ u ∈ largePairs q n a, Real.log ((u.1 : ℝ) * u.2)) ≤ (bounds.2 : ℝ) :=
  pairBounds_sound_at_M pairMax q n a le_rfl hn hn0 hm (box_selected hn)

namespace Wheel
universe u

def brk {α : Sort u} (x : α) : α := x

noncomputable def forceNat {α : Sort u} (x : Nat) (k : Nat → α) : α :=
  Bool.rec (k x) (k 0) (Nat.beq x 0)

theorem brk_eq {α : Sort*} (x : α) : brk x = x := rfl

theorem forceNat_eq {α : Sort*} (x : Nat) (k : Nat → α) : forceNat x k = k x := by
  unfold forceNat
  cases hb : Nat.beq x 0
  · rfl
  · rw [Nat.eq_of_beq_eq_true hb]

noncomputable def repK (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun x _ => x)
    (fun _ ih x s =>
      let y := Nat.lor x (Nat.shiftLeft x s)
      brk (ih y (Nat.add s s))) k

noncomputable def swarMask (L r : Nat) : Nat :=
  let s := Nat.shiftLeft 1 r
  repK (Nat.succ (Nat.log2 (Nat.shiftRight L (Nat.succ r))))
    (Nat.sub (Nat.shiftLeft 1 s) 1) (Nat.add s s)

noncomputable def mkSwarMasks (L : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, r => swarMask L r :: mkSwarMasks L w (r + 1)

noncomputable def swarWithMasks : List Nat → Nat → Nat → Nat
  | [], _, x => x
  | M :: ms, r, x =>
    let s := Nat.shiftLeft 1 r
    let x' := Nat.add (Nat.land x M) (Nat.land (Nat.shiftRight x s) M)
    Bool.rec (brk (swarWithMasks ms (Nat.succ r) x')) (brk (swarWithMasks ms (Nat.succ r) 0)) (Nat.beq x' 0)

noncomputable def swarK (L : Nat) (w : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun x _ => x)
    (fun _ ih x r =>
      let s := Nat.shiftLeft 1 r
      let M := swarMask L r
      let x' := Nat.add (Nat.land x M) (Nat.land (Nat.shiftRight x s) M)
      Bool.rec (brk (ih x' (Nat.succ r))) (brk (ih 0 (Nat.succ r))) (Nat.beq x' 0)) w

theorem swarWithMasks_eq (L : Nat) : ∀ w r x,
    swarWithMasks (mkSwarMasks L w r) r x = swarK L w x r
  | 0, _, _ => rfl
  | w + 1, r, x => by
    dsimp only [mkSwarMasks, swarWithMasks, swarK]
    cases Nat.beq (Nat.add (Nat.land x (swarMask L r)) (Nat.land (Nat.shiftRight x (Nat.shiftLeft 1 r)) (swarMask L r))) 0
    · exact congrArg brk (swarWithMasks_eq L w (r + 1) _)
    · exact congrArg brk (swarWithMasks_eq L w (r + 1) 0)

theorem repK_zero (x s : ℕ) : repK 0 x s = x := rfl
theorem repK_succ (k x s : ℕ) : repK (k + 1) x s = repK k (x ||| (x <<< s)) (s + s) := rfl

theorem testBit_repK (k : ℕ) : ∀ x s i : ℕ,
    (repK k x s).testBit i = true ↔ ∃ t < 2 ^ k, s * t ≤ i ∧ x.testBit (i - s * t) = true := by
  induction k with
  | zero =>
    intro x s i
    simp only [repK_zero, pow_zero, Nat.lt_one_iff]
    constructor
    · intro h; exact ⟨0, rfl, by simp, by simpa using h⟩
    · rintro ⟨t, rfl, -, h⟩; simpa using h
  | succ k ih =>
    intro x s i
    rw [repK_succ, ih]
    constructor
    · rintro ⟨t, ht, hle, hb⟩
      have e1 : (s + s) * t = 2 * (s * t) := by ring
      rw [e1] at hle hb
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_iff] at hb
      rcases hb with hb | ⟨hs, hb⟩
      · refine ⟨2 * t, by rw [pow_succ]; omega, ?_, ?_⟩
        · rw [show s * (2 * t) = 2 * (s * t) by ring]; exact hle
        · rw [show s * (2 * t) = 2 * (s * t) by ring]; exact hb
      · refine ⟨2 * t + 1, by rw [pow_succ]; omega, ?_, ?_⟩
        · rw [show s * (2 * t + 1) = 2 * (s * t) + s by ring]; omega
        · rw [show s * (2 * t + 1) = 2 * (s * t) + s by ring,
            show i - (2 * (s * t) + s) = i - 2 * (s * t) - s by omega]; exact hb
    · rintro ⟨t, ht, hle, hb⟩
      rcases Nat.even_or_odd' t with ⟨u, rfl | rfl⟩
      · refine ⟨u, by rw [pow_succ] at ht; omega, ?_, ?_⟩
        · rw [show (s + s) * u = s * (2 * u) by ring]; exact hle
        · rw [Nat.testBit_or, show (s + s) * u = s * (2 * u) by ring, hb, Bool.true_or]
      · refine ⟨u, by rw [pow_succ] at ht; omega, ?_, ?_⟩
        · rw [show (s + s) * u = 2 * (s * u) by ring]
          rw [show s * (2 * u + 1) = 2 * (s * u) + s by ring] at hle; omega
        · rw [show s * (2 * u + 1) = 2 * (s * u) + s by ring] at hle hb
          rw [Nat.testBit_or, Nat.testBit_shiftLeft, show (s + s) * u = 2 * (s * u) by ring]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff]
          right
          refine ⟨by omega, ?_⟩
          rw [show i - 2 * (s * u) - s = i - (2 * (s * u) + s) by omega]; exact hb

def fld (t x k : ℕ) : ℕ := (x >>> (t * k)) % 2 ^ t

def cnt (x a n : ℕ) : ℕ := ∑ j ∈ Finset.range n, (x.testBit (a + j)).toNat

theorem cnt_add (x a n m : ℕ) : cnt x a (n + m) = cnt x a n + cnt x (a + n) m := by
  unfold cnt; rw [Finset.sum_range_add]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_; rw [Nat.add_assoc]

theorem cnt_le (x a n : ℕ) : cnt x a n ≤ n := by
  unfold cnt
  calc ∑ j ∈ Finset.range n, (x.testBit (a + j)).toNat ≤ ∑ _j ∈ Finset.range n, 1 :=
        Finset.sum_le_sum fun j _ => Bool.toNat_le _
    _ = n := by simp

theorem fld_one (x k : ℕ) : fld 1 x k = cnt x k 1 := by
  unfold fld cnt
  rw [Finset.sum_range_one, add_zero, one_mul, Nat.testBit, pow_one]
  rcases Nat.mod_two_eq_zero_or_one (x >>> k) with h | h <;> simp [h, Nat.one_and_eq_mod_two]

theorem fld_shiftRight (t x k : ℕ) : fld t (x >>> t) k = fld t x (k + 1) := by
  unfold fld; rw [← Nat.shiftRight_add]; congr 2; ring

theorem testBit_fld (t x k j : ℕ) :
    (fld t x k).testBit j = (decide (j < t) && x.testBit (t * k + j)) := by
  unfold fld; rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem fld_add (t : ℕ) : ∀ k a b : ℕ, (∀ j ≤ k, fld t a j + fld t b j < 2 ^ t) →
    fld t (a + b) k = fld t a k + fld t b k := by
  intro k
  induction k with
  | zero =>
    intro a b h
    have h0 := h 0 le_rfl
    simp only [fld, mul_zero, Nat.shiftRight_zero] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ k ih =>
    intro a b h
    have h0 := h 0 (Nat.zero_le _)
    simp only [fld, mul_zero, Nat.shiftRight_zero] at h0
    have hsplit : (a + b) >>> t = (a >>> t) + (b >>> t) := by
      simp only [Nat.shiftRight_eq_div_pow]
      rw [Nat.add_div (by positivity), ite_eq_right (show ¬ 2 ^ t ≤ a % 2 ^ t + b % 2 ^ t by omega), add_zero]
    rw [← fld_shiftRight, hsplit, ih, fld_shiftRight, fld_shiftRight]
    intro j hj
    rw [fld_shiftRight, fld_shiftRight]
    exact h (j + 1) (by omega)

def HalfMask (s C M : ℕ) : Prop := ∀ i < C, M.testBit i = decide (i % (2 * s) < s)

theorem fld_land_mask {s C M x k : ℕ} (hM : HalfMask s C M) (hk : 2 * s * (k + 1) ≤ C) :
    fld (2 * s) (x &&& M) k = fld s x (2 * k) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_fld, testBit_fld, Nat.testBit_and]
  by_cases hj : j < s
  · have h2 : j < 2 * s := by omega
    rw [hM _ (by nlinarith)]
    have : (2 * s * k + j) % (2 * s) = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    simp [h2, hj, this, show s * (2 * k) = 2 * s * k by ring]
  · by_cases h2 : j < 2 * s
    · rw [hM _ (by nlinarith)]
      have : (2 * s * k + j) % (2 * s) = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
      simp [hj, this]
    · simp [h2, hj]

theorem fld_shift_land_mask {s C M x k : ℕ} (hM : HalfMask s C M) (hk : 2 * s * (k + 1) ≤ C) :
    fld (2 * s) ((x >>> s) &&& M) k = fld s x (2 * k + 1) := by
  rw [fld_land_mask hM hk]
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_fld, testBit_fld, Nat.testBit_shiftRight]
  congr 2; ring

theorem fld_swar_round {s C M x k : ℕ} (hM : HalfMask s C M) (hk : 2 * s * (k + 1) ≤ C)
    (hsmall : ∀ j ≤ k, fld s x (2 * j) + fld s x (2 * j + 1) < 2 ^ (2 * s)) :
    fld (2 * s) ((x &&& M) + ((x >>> s) &&& M)) k = fld s x (2 * k) + fld s x (2 * k + 1) := by
  rw [fld_add, fld_land_mask hM hk, fld_shift_land_mask hM hk]
  intro j hj
  have hj' : 2 * s * (j + 1) ≤ C := le_trans (Nat.mul_le_mul_left _ (by omega)) hk
  rw [fld_land_mask hM hj', fld_shift_land_mask hM hj']
  exact hsmall j hj

theorem halfMask_repK (K s : ℕ) (hs : 0 < s) :
    HalfMask s (2 * s * 2 ^ K) (repK K (2 ^ s - 1) (s + s)) := by
  intro i hi
  have h2s : 0 < 2 * s := by omega
  rw [Bool.eq_iff_iff, testBit_repK, decide_eq_true_iff]
  constructor
  · rintro ⟨t, ht, hle, hb⟩
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff] at hb
    have e : i = 2 * s * t + (i - (s + s) * t) := by
      rw [show (s + s) * t = 2 * s * t by ring] at hle ⊢; omega
    rw [e, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; exact hb
  · intro hmod
    refine ⟨i / (2 * s), ?_, ?_, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul h2s).mpr (by rw [mul_comm]; exact hi)
    · rw [show s + s = 2 * s by ring]; exact Nat.mul_div_le i (2 * s)
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff, show s + s = 2 * s by ring,
        ← Nat.mod_eq_sub_mul_div]; exact hmod

theorem swarK_zero (L x r : ℕ) : swarK L 0 x r = x := rfl

noncomputable def swarRound (L r x : ℕ) : ℕ :=
  let s := Nat.shiftLeft 1 r
  let M := swarMask L r
  Nat.add (Nat.land x M) (Nat.land (Nat.shiftRight x s) M)

theorem swarRound_eq (L r x : ℕ) : swarRound L r x =
    (x &&& repK (Nat.log2 (L >>> (r + 1)) + 1) (2 ^ (2 ^ r) - 1) (2 ^ r + 2 ^ r)) +
      ((x >>> 2 ^ r) &&& repK (Nat.log2 (L >>> (r + 1)) + 1) (2 ^ (2 ^ r) - 1) (2 ^ r + 2 ^ r)) := by
  have h1 : Nat.shiftLeft 1 r = 2 ^ r := Nat.one_shiftLeft r
  have h2 : Nat.shiftLeft 1 (2 ^ r) = 2 ^ (2 ^ r) := Nat.one_shiftLeft _
  unfold swarRound swarMask; dsimp only; rw [h1, h2]; rfl

theorem swarK_succ (L w x r : ℕ) : swarK L (w + 1) x r = swarK L w (swarRound L r x) (r + 1) := by
  show Bool.rec (motive := fun _ => ℕ) (brk (swarK L w (swarRound L r x) (r + 1)))
    (brk (swarK L w 0 (r + 1))) (Nat.beq (swarRound L r x) 0) = _
  cases hb : Nat.beq (swarRound L r x) 0
  · rfl
  · show brk (swarK L w 0 (r + 1)) = _
    rw [brk_eq, Nat.eq_of_beq_eq_true hb]

theorem swar_cover (L r : ℕ) :
    L < 2 * 2 ^ r * 2 ^ (Nat.log2 (L >>> (r + 1)) + 1) := by
  rw [Nat.shiftRight_eq_div_pow]
  have h1 := @Nat.lt_log2_self (L / 2 ^ (r + 1))
  have h2 : 0 < 2 ^ (r + 1) := by positivity
  have h3 := Nat.lt_mul_div_succ L h2
  calc L < 2 ^ (r + 1) * (L / 2 ^ (r + 1) + 1) := h3
    _ ≤ 2 ^ (r + 1) * 2 ^ (Nat.log2 (L / 2 ^ (r + 1)) + 1) := Nat.mul_le_mul_left _ h1
    _ = 2 * 2 ^ r * 2 ^ (Nat.log2 (L / 2 ^ (r + 1)) + 1) := by ring

theorem swarK_fld (L X : ℕ) : ∀ w r x : ℕ,
    (∀ k, 2 ^ r * (k + 1) ≤ L → fld (2 ^ r) x k = cnt X (2 ^ r * k) (2 ^ r)) →
    ∀ k, 2 ^ (r + w) * (k + 1) ≤ L →
      fld (2 ^ (r + w)) (swarK L w x r) k = cnt X (2 ^ (r + w) * k) (2 ^ (r + w)) := by
  intro w
  induction w with
  | zero => intro r x h k hk; simpa [swarK_zero] using h k hk
  | succ w ih =>
    intro r x h k hk
    rw [swarK_succ, show r + (w + 1) = (r + 1) + w by ring]
    apply ih
    · intro k' hk'
      set s := 2 ^ r
      have hs : 0 < s := by positivity
      have hM := halfMask_repK (Nat.log2 (L >>> (r + 1)) + 1) s hs
      have hcov : L < 2 * s * 2 ^ (Nat.log2 (L >>> (r + 1)) + 1) := swar_cover L r
      have h2 : 2 ^ (r + 1) = 2 * s := by rw [pow_succ]; ring
      rw [h2] at hk' ⊢
      rw [swarRound_eq, fld_swar_round hM (by nlinarith)]
      · rw [h (2 * k') (by nlinarith), h (2 * k' + 1) (by nlinarith),
          show s * (2 * k' + 1) = 2 * s * k' + s by ring, show s * (2 * k') = 2 * s * k' by ring,
          show 2 * s = s + s by ring, cnt_add]
      · intro j hj
        rw [h (2 * j) (by nlinarith), h (2 * j + 1) (by nlinarith)]
        have := cnt_le X (s * (2 * j)) s
        have := cnt_le X (s * (2 * j + 1)) s
        have : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
        omega
    · rwa [show r + (w + 1) = r + 1 + w by ring] at hk

theorem swarK_block (L X w k : ℕ) (hk : 2 ^ w * (k + 1) ≤ L) :
    ((swarK L w X 0 >>> (2 ^ w * k)) &&& (2 ^ (2 ^ w) - 1)) = cnt X (2 ^ w * k) (2 ^ w) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have := swarK_fld L X w 0 X (fun k _ => by simpa using fld_one X k) k (by simpa using hk)
  simpa [fld] using this

def val6 (A j : ℕ) : ℕ := A + 3 * j + 1 + j % 2

theorem val6_add (A j k : ℕ) : val6 A (j + 2 * k) = val6 A j + 6 * k := by unfold val6; omega
theorem val6_base (b j : ℕ) : val6 (6 * b) j = val6 0 (j + 2 * b) := by unfold val6; omega
theorem val6_mod2 (A j : ℕ) (hA : A % 2 = 0) : val6 A j % 2 = 1 := by unfold val6; omega
theorem val6_mod3 (A j : ℕ) (hA : A % 3 = 0) : val6 A j % 3 ≠ 0 := by unfold val6; omega

theorem repK_seed_testBit {k per j1 j5 i : ℕ} (hper : 0 < per) (h1 : j1 < per) (h5 : j5 < per) :
    (repK k (1 <<< j1 ||| 1 <<< j5) per).testBit i = true ↔
      i / per < 2 ^ k ∧ (i % per = j1 ∨ i % per = j5) := by
  rw [testBit_repK]
  simp only [Nat.one_shiftLeft]
  constructor
  · rintro ⟨t, ht, hle, hbit⟩
    rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_iff, decide_eq_true_iff] at hbit
    rcases hbit with hb | hb
    · have e : i = j1 + per * t := by omega
      refine ⟨?_, Or.inl ?_⟩
      · rw [e, Nat.add_mul_div_left _ _ hper, Nat.div_eq_of_lt h1]; omega
      · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · have e : i = j5 + per * t := by omega
      refine ⟨?_, Or.inr ?_⟩
      · rw [e, Nat.add_mul_div_left _ _ hper, Nat.div_eq_of_lt h5]; omega
      · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h5]
  · rintro ⟨hlt, hm⟩
    refine ⟨i / per, hlt, Nat.mul_div_le i per, ?_⟩
    have e : i - per * (i / per) = i % per := by
      have := Nat.div_add_mod i per; omega
    rw [e, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_iff, decide_eq_true_iff]
    rcases hm with h | h
    · left; exact h.symm
    · right; exact h.symm

noncomputable def pat6XK (Lp d j1 j5 : Nat) : Nat :=
  let per := Nat.mul 2 d
  let n := Nat.succ (Nat.div Lp per)
  let k := Nat.log2 n
  let u := repK k (Nat.lor (Nat.shiftLeft 1 j1) (Nat.shiftLeft 1 j5)) per
  Nat.lor u (Nat.shiftLeft u (Nat.mul (Nat.sub n (Nat.shiftLeft 1 k)) per))

theorem pat6XK_testBit {Lp d j1 j5 i : ℕ} (hd : 0 < d) (h1 : j1 < 2 * d) (h5 : j5 < 2 * d)
    (hi : i < Lp) :
    (pat6XK Lp d j1 j5).testBit i = true ↔ (i % (2 * d) = j1 ∨ i % (2 * d) = j5) := by
  unfold pat6XK
  have hper : 0 < 2 * d := by omega
  set n := Lp / (2 * d) + 1 with hn
  set k := Nat.log2 n with hk
  have hn0 : n ≠ 0 := by rw [hn]; exact Nat.succ_ne_zero _
  have hk1 : 2 ^ k ≤ n := Nat.log2_self_le hn0
  have hk2 : n < 2 ^ (k + 1) := Nat.lt_log2_self
  have hk2' : n < 2 * 2 ^ k := by rw [pow_succ] at hk2; omega
  change ((repK k (1 <<< j1 ||| 1 <<< j5) (2 * d)) |||
    ((repK k (1 <<< j1 ||| 1 <<< j5) (2 * d)) <<< ((n - 1 <<< k) * (2 * d)))).testBit i = true ↔ _
  rw [Nat.one_shiftLeft k, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_iff, repK_seed_testBit hper h1 h5,
    repK_seed_testBit hper h1 h5]
  have hq : i / (2 * d) ≤ n - 1 := by
    have : i / (2 * d) ≤ Lp / (2 * d) := Nat.div_le_div_right hi.le
    omega
  constructor
  · rintro (⟨-, h⟩ | ⟨hge, -, h⟩)
    · exact h
    · have e : i = (i - (n - 2 ^ k) * (2 * d)) + (2 * d) * (n - 2 ^ k) := by
        have : (n - 2 ^ k) * (2 * d) = (2 * d) * (n - 2 ^ k) := Nat.mul_comm _ _
        omega
      rw [e, Nat.add_mul_mod_self_left]; exact h
  · intro h
    by_cases hlt : i / (2 * d) < 2 ^ k
    · exact Or.inl ⟨hlt, h⟩
    · right
      have hge' : (n - 2 ^ k) * (2 * d) ≤ i := by
        have h1' : n - 2 ^ k ≤ i / (2 * d) := by omega
        calc (n - 2 ^ k) * (2 * d) ≤ (i / (2 * d)) * (2 * d) := Nat.mul_le_mul_right _ h1'
          _ ≤ i := Nat.div_mul_le_self i (2 * d)
      have e : i = (i - (n - 2 ^ k) * (2 * d)) + (2 * d) * (n - 2 ^ k) := by
        have : (n - 2 ^ k) * (2 * d) = (2 * d) * (n - 2 ^ k) := Nat.mul_comm _ _
        omega
      refine ⟨hge', ?_, ?_⟩
      · have hdiv : i / (2 * d) = (i - (n - 2 ^ k) * (2 * d)) / (2 * d) + (n - 2 ^ k) := by
          conv_lhs => rw [e]
          rw [Nat.add_mul_div_left _ _ hper]
        omega
      · have hmod : i % (2 * d) = (i - (n - 2 ^ k) * (2 * d)) % (2 * d) := by
          conv_lhs => rw [e]
          rw [Nat.add_mul_mod_self_left]
        rw [← hmod]; exact h

def SeedOk (d j1 j5 : ℕ) : Prop :=
  j1 % 2 = 0 ∧ j5 % 2 = 1 ∧ j1 < 2 * d ∧ j5 < 2 * d ∧ d ∣ val6 0 j1 ∧ d ∣ val6 0 j5

theorem seed_dvd_iff {d j1 j5 : ℕ} (hd : 0 < d) (hc : Nat.Coprime d 6) (hs : SeedOk d j1 j5)
    (i : ℕ) : d ∣ val6 0 i ↔ (i % (2 * d) = j1 ∨ i % (2 * d) = j5) := by
  obtain ⟨he1, ho5, hl1, hl5, hd1, hd5⟩ := hs
  have h2d : 0 < 2 * d := by omega
  have hi : i = i % (2 * d) + 2 * (d * (i / (2 * d))) := by
    have := Nat.div_add_mod i (2 * d)
    have e : 2 * d * (i / (2 * d)) = 2 * (d * (i / (2 * d))) := by ring
    omega
  have hval : val6 0 i = val6 0 (i % (2 * d)) + d * (6 * (i / (2 * d))) := by
    conv_lhs => rw [hi]
    rw [val6_add]; ring
  have hred : d ∣ val6 0 i ↔ d ∣ val6 0 (i % (2 * d)) := by
    rw [hval]; exact (Nat.dvd_add_iff_left (Dvd.intro _ rfl)).symm
  rw [hred]
  set r := i % (2 * d) with hr
  have hrl : r < 2 * d := Nat.mod_lt _ h2d
  have key : ∀ a c : ℕ, a < 2 * d → c < 2 * d → a % 2 = c % 2 → d ∣ val6 0 a → d ∣ val6 0 c →
      a ≤ c → a = c := by
    intro a c ha hc' hpar hda hdc hac
    have e : val6 0 c = val6 0 a + 6 * ((c - a) / 2) := by unfold val6; omega
    have h6 : d ∣ 6 * ((c - a) / 2) := by
      rw [e] at hdc; exact (Nat.dvd_add_right hda).mp hdc
    have h7 : d ∣ (c - a) / 2 := hc.dvd_of_dvd_mul_left h6
    have h8 : (c - a) / 2 < d := by omega
    have h9 : (c - a) / 2 = 0 := Nat.eq_zero_of_dvd_of_lt h7 h8
    omega
  constructor
  · intro hdr
    rcases Nat.mod_two_eq_zero_or_one r with hp | hp
    · left
      rcases le_total r j1 with h | h
      · exact key r j1 hrl hl1 (by omega) hdr hd1 h
      · exact (key j1 r hl1 hrl (by omega) hd1 hdr h).symm
    · right
      rcases le_total r j5 with h | h
      · exact key r j5 hrl hl5 (by omega) hdr hd5 h
      · exact (key j5 r hl5 hrl (by omega) hd5 hdr h).symm
  · rintro (h | h)
    · rw [h]; exact hd1
    · rw [h]; exact hd5

noncomputable def comb6K (b L d j1 j5 : Nat) : Nat :=
  Nat.shiftRight (pat6XK (Nat.add L (Nat.mul 2 d)) d j1 j5) (Nat.mul 2 (Nat.mod b d))

theorem comb6K_testBit {b L d j1 j5 j : ℕ} (hd : 0 < d) (hc : Nat.Coprime d 6)
    (hs : SeedOk d j1 j5) (hj : j < L) :
    (comb6K b L d j1 j5).testBit j = true ↔ d ∣ val6 (6 * b) j := by
  unfold comb6K
  change ((pat6XK (L + 2 * d) d j1 j5) >>> (2 * (b % d))).testBit j = true ↔ _
  have hbd : b % d < d := Nat.mod_lt _ hd
  rw [Nat.testBit_shiftRight, pat6XK_testBit hd hs.2.2.1 hs.2.2.2.1 (by omega),
    ← seed_dvd_iff hd hc hs, val6_base]
  have e : val6 0 (j + 2 * b) = val6 0 (2 * (b % d) + j) + d * (6 * (b / d)) := by
    have hb := Nat.div_add_mod b d
    have : j + 2 * b = (2 * (b % d) + j) + 2 * (d * (b / d)) := by omega
    rw [this, val6_add]; ring
  rw [e, ← Nat.dvd_add_iff_left (Dvd.intro _ rfl)]

noncomputable def sieve6K (b L hi : Nat) (l : List (Nat × Nat × Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun e _ ih acc =>
      Bool.rec acc
        (let acc' := Nat.lor acc (comb6K b L e.1 e.2.1 e.2.2)
         Bool.rec (brk (ih acc')) (brk (ih 0)) (Nat.beq acc' 0))
        (Nat.ble (Nat.mul e.1 e.1) hi)) l

theorem sieve6K_nil (b L hi acc : ℕ) : sieve6K b L hi [] acc = acc := rfl

theorem sieve6K_cons_stop {b L hi acc : ℕ} {e : ℕ × ℕ × ℕ} {es : List (ℕ × ℕ × ℕ)}
    (h : hi < e.1 * e.1) : sieve6K b L hi (e :: es) acc = acc := by
  show Bool.rec (motive := fun _ => ℕ) _ _ (Nat.ble (Nat.mul e.1 e.1) hi) = _
  rw [show Nat.ble (Nat.mul e.1 e.1) hi = false from by
    rw [Bool.eq_false_iff]; intro h'
    exact absurd (Nat.le_of_ble_eq_true h' : e.1 * e.1 ≤ hi) (by omega)]

theorem sieve6K_cons_go {b L hi acc : ℕ} {e : ℕ × ℕ × ℕ} {es : List (ℕ × ℕ × ℕ)}
    (h : e.1 * e.1 ≤ hi) : sieve6K b L hi (e :: es) acc =
      sieve6K b L hi es (acc ||| comb6K b L e.1 e.2.1 e.2.2) := by
  show Bool.rec (motive := fun _ => ℕ) _ _ (Nat.ble (Nat.mul e.1 e.1) hi) = _
  rw [show Nat.ble (Nat.mul e.1 e.1) hi = true from Nat.ble_eq_true_of_le h]
  show Bool.rec (motive := fun _ => ℕ)
    (brk (sieve6K b L hi es (acc ||| comb6K b L e.1 e.2.1 e.2.2)))
    (brk (sieve6K b L hi es 0)) (Nat.beq (acc ||| comb6K b L e.1 e.2.1 e.2.2) 0) = _
  cases hb : Nat.beq (acc ||| comb6K b L e.1 e.2.1 e.2.2) 0
  · rfl
  · have : acc ||| comb6K b L e.1 e.2.1 e.2.2 = 0 := Nat.eq_of_beq_eq_true hb
    show brk (sieve6K b L hi es 0) = _
    rw [brk_eq, this]

theorem sieve6K_testBit {b L hi : ℕ} : ∀ (l : List (ℕ × ℕ × ℕ)),
    l.Pairwise (fun a c => a.1 < c.1) → ∀ (acc i : ℕ),
    (sieve6K b L hi l acc).testBit i = true ↔
      acc.testBit i = true ∨
        ∃ e ∈ l, e.1 * e.1 ≤ hi ∧ (comb6K b L e.1 e.2.1 e.2.2).testBit i = true := by
  intro l
  induction l with
  | nil => intro _ acc i; simp [sieve6K_nil]
  | cons d ds ih =>
    intro hl acc i
    rw [List.pairwise_cons] at hl
    by_cases h : d.1 * d.1 ≤ hi
    · rw [sieve6K_cons_go h, ih hl.2, Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro ((h1 | h1) | ⟨e, he, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨d, List.mem_cons_self, h, h1⟩
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h2⟩
      · rintro (h1 | ⟨e, he, h2, h3⟩)
        · exact Or.inl (Or.inl h1)
        · rcases List.mem_cons.mp he with rfl | he
          · exact Or.inl (Or.inr h3)
          · exact Or.inr ⟨e, he, h2, h3⟩
    · rw [sieve6K_cons_stop (by omega)]
      constructor
      · intro h1; exact Or.inl h1
      · rintro (h1 | ⟨e, he, h2, -⟩)
        · exact h1
        · exfalso
          rcases List.mem_cons.mp he with rfl | he
          · exact h h2
          · have := hl.1 e he
            exact h (le_trans (Nat.mul_le_mul this.le this.le) h2)

end Wheel

theorem prime_iff_rough {p : ℕ} (hl : cutoff < p) (hu : p ≤ pairMax) :
    p.Prime ↔ cutoff < p.minFac := by
  constructor
  · intro hp; rwa [hp.minFac_eq]
  · intro hr
    by_contra hc
    have h := Nat.minFac_sq_le_self (by omega : 0 < p) hc
    have hs : 2501 ^ 2 ≤ p := (Nat.pow_le_pow_left hr 2).trans h
    exact (by decide : ¬ 2501 ^ 2 ≤ pairMax) (hs.trans hu)


def seeds6 : List (ℕ × ℕ × ℕ) :=
  (2447,4078,815) ::   (2459,4098,819) ::   (2467,822,4111) ::   (2473,824,4121) ::   (2477,4128,825) ::  []

def seeds5 : List (ℕ × ℕ × ℕ) :=
  (1999,666,3331) ::   (2003,3338,667) ::   (2011,670,3351) ::   (2017,672,3361) ::   (2027,3378,675) ::   (2029,676,3381) ::   (2039,3398,679) ::   (2053,684,3421) ::
  (2063,3438,687) ::   (2069,3448,689) ::   (2081,3468,693) ::   (2083,694,3471) ::   (2087,3478,695) ::   (2089,696,3481) ::   (2099,3498,699) ::   (2111,3518,703) ::
  (2113,704,3521) ::   (2129,3548,709) ::   (2131,710,3551) ::   (2137,712,3561) ::   (2141,3568,713) ::   (2143,714,3571) ::   (2153,3588,717) ::   (2161,720,3601) ::
  (2179,726,3631) ::   (2203,734,3671) ::   (2207,3678,735) ::   (2213,3688,737) ::   (2221,740,3701) ::   (2237,3728,745) ::   (2239,746,3731) ::   (2243,3738,747) ::
  (2251,750,3751) ::   (2267,3778,755) ::   (2269,756,3781) ::   (2273,3788,757) ::   (2281,760,3801) ::   (2287,762,3811) ::   (2293,764,3821) ::   (2297,3828,765) ::
  (2309,3848,769) ::   (2311,770,3851) ::   (2333,3888,777) ::   (2339,3898,779) ::   (2341,780,3901) ::   (2347,782,3911) ::   (2351,3918,783) ::   (2357,3928,785) ::
  (2371,790,3951) ::   (2377,792,3961) ::   (2381,3968,793) ::   (2383,794,3971) ::   (2389,796,3981) ::   (2393,3988,797) ::   (2399,3998,799) ::   (2411,4018,803) ::
  (2417,4028,805) ::   (2423,4038,807) ::   (2437,812,4061) ::   (2441,4068,813) ::  seeds6

def seeds4 : List (ℕ × ℕ × ℕ) :=
  (1543,514,2571) ::   (1549,516,2581) ::   (1553,2588,517) ::   (1559,2598,519) ::   (1567,522,2611) ::   (1571,2618,523) ::   (1579,526,2631) ::   (1583,2638,527) ::
  (1597,532,2661) ::   (1601,2668,533) ::   (1607,2678,535) ::   (1609,536,2681) ::   (1613,2688,537) ::   (1619,2698,539) ::   (1621,540,2701) ::   (1627,542,2711) ::
  (1637,2728,545) ::   (1657,552,2761) ::   (1663,554,2771) ::   (1667,2778,555) ::   (1669,556,2781) ::   (1693,564,2821) ::   (1697,2828,565) ::   (1699,566,2831) ::
  (1709,2848,569) ::   (1721,2868,573) ::   (1723,574,2871) ::   (1733,2888,577) ::   (1741,580,2901) ::   (1747,582,2911) ::   (1753,584,2921) ::   (1759,586,2931) ::
  (1777,592,2961) ::   (1783,594,2971) ::   (1787,2978,595) ::   (1789,596,2981) ::   (1801,600,3001) ::   (1811,3018,603) ::   (1823,3038,607) ::   (1831,610,3051) ::
  (1847,3078,615) ::   (1861,620,3101) ::   (1867,622,3111) ::   (1871,3118,623) ::   (1873,624,3121) ::   (1877,3128,625) ::   (1879,626,3131) ::   (1889,3148,629) ::
  (1901,3168,633) ::   (1907,3178,635) ::   (1913,3188,637) ::   (1931,3218,643) ::   (1933,644,3221) ::   (1949,3248,649) ::   (1951,650,3251) ::   (1973,3288,657) ::
  (1979,3298,659) ::   (1987,662,3311) ::   (1993,664,3321) ::   (1997,3328,665) ::  seeds5

def seeds3 : List (ℕ × ℕ × ℕ) :=
  (1093,364,1821) ::   (1097,1828,365) ::   (1103,1838,367) ::   (1109,1848,369) ::   (1117,372,1861) ::   (1123,374,1871) ::   (1129,376,1881) ::   (1151,1918,383) ::
  (1153,384,1921) ::   (1163,1938,387) ::   (1171,390,1951) ::   (1181,1968,393) ::   (1187,1978,395) ::   (1193,1988,397) ::   (1201,400,2001) ::   (1213,404,2021) ::
  (1217,2028,405) ::   (1223,2038,407) ::   (1229,2048,409) ::   (1231,410,2051) ::   (1237,412,2061) ::   (1249,416,2081) ::   (1259,2098,419) ::   (1277,2128,425) ::
  (1279,426,2131) ::   (1283,2138,427) ::   (1289,2148,429) ::   (1291,430,2151) ::   (1297,432,2161) ::   (1301,2168,433) ::   (1303,434,2171) ::   (1307,2178,435) ::
  (1319,2198,439) ::   (1321,440,2201) ::   (1327,442,2211) ::   (1361,2268,453) ::   (1367,2278,455) ::   (1373,2288,457) ::   (1381,460,2301) ::   (1399,466,2331) ::
  (1409,2348,469) ::   (1423,474,2371) ::   (1427,2378,475) ::   (1429,476,2381) ::   (1433,2388,477) ::   (1439,2398,479) ::   (1447,482,2411) ::   (1451,2418,483) ::
  (1453,484,2421) ::   (1459,486,2431) ::   (1471,490,2451) ::   (1481,2468,493) ::   (1483,494,2471) ::   (1487,2478,495) ::   (1489,496,2481) ::   (1493,2488,497) ::
  (1499,2498,499) ::   (1511,2518,503) ::   (1523,2538,507) ::   (1531,510,2551) ::  seeds4

def seeds2 : List (ℕ × ℕ × ℕ) :=
  (677,1128,225) ::   (683,1138,227) ::   (691,230,1151) ::   (701,1168,233) ::   (709,236,1181) ::   (719,1198,239) ::   (727,242,1211) ::   (733,244,1221) ::
  (739,246,1231) ::   (743,1238,247) ::   (751,250,1251) ::   (757,252,1261) ::   (761,1268,253) ::   (769,256,1281) ::   (773,1288,257) ::   (787,262,1311) ::
  (797,1328,265) ::   (809,1348,269) ::   (811,270,1351) ::   (821,1368,273) ::   (823,274,1371) ::   (827,1378,275) ::   (829,276,1381) ::   (839,1398,279) ::
  (853,284,1421) ::   (857,1428,285) ::   (859,286,1431) ::   (863,1438,287) ::   (877,292,1461) ::   (881,1468,293) ::   (883,294,1471) ::   (887,1478,295) ::
  (907,302,1511) ::   (911,1518,303) ::   (919,306,1531) ::   (929,1548,309) ::   (937,312,1561) ::   (941,1568,313) ::   (947,1578,315) ::   (953,1588,317) ::
  (967,322,1611) ::   (971,1618,323) ::   (977,1628,325) ::   (983,1638,327) ::   (991,330,1651) ::   (997,332,1661) ::   (1009,336,1681) ::   (1013,1688,337) ::
  (1019,1698,339) ::   (1021,340,1701) ::   (1031,1718,343) ::   (1033,344,1721) ::   (1039,346,1731) ::   (1049,1748,349) ::   (1051,350,1751) ::   (1061,1768,353) ::
  (1063,354,1771) ::   (1069,356,1781) ::   (1087,362,1811) ::   (1091,1818,363) ::  seeds3

def seeds1 : List (ℕ × ℕ × ℕ) :=
  (307,102,511) ::   (311,518,103) ::   (313,104,521) ::   (317,528,105) ::   (331,110,551) ::   (337,112,561) ::   (347,578,115) ::   (349,116,581) ::
  (353,588,117) ::   (359,598,119) ::   (367,122,611) ::   (373,124,621) ::   (379,126,631) ::   (383,638,127) ::   (389,648,129) ::   (397,132,661) ::
  (401,668,133) ::   (409,136,681) ::   (419,698,139) ::   (421,140,701) ::   (431,718,143) ::   (433,144,721) ::   (439,146,731) ::   (443,738,147) ::
  (449,748,149) ::   (457,152,761) ::   (461,768,153) ::   (463,154,771) ::   (467,778,155) ::   (479,798,159) ::   (487,162,811) ::   (491,818,163) ::
  (499,166,831) ::   (503,838,167) ::   (509,848,169) ::   (521,868,173) ::   (523,174,871) ::   (541,180,901) ::   (547,182,911) ::   (557,928,185) ::
  (563,938,187) ::   (569,948,189) ::   (571,190,951) ::   (577,192,961) ::   (587,978,195) ::   (593,988,197) ::   (599,998,199) ::   (601,200,1001) ::
  (607,202,1011) ::   (613,204,1021) ::   (617,1028,205) ::   (619,206,1031) ::   (631,210,1051) ::   (641,1068,213) ::   (643,214,1071) ::   (647,1078,215) ::
  (653,1088,217) ::   (659,1098,219) ::   (661,220,1101) ::   (673,224,1121) ::  seeds2

def seeds0 : List (ℕ × ℕ × ℕ) :=
  (5,8,1) ::   (7,2,11) ::   (11,18,3) ::   (13,4,21) ::   (17,28,5) ::   (19,6,31) ::   (23,38,7) ::   (29,48,9) ::
  (31,10,51) ::   (37,12,61) ::   (41,68,13) ::   (43,14,71) ::   (47,78,15) ::   (53,88,17) ::   (59,98,19) ::   (61,20,101) ::
  (67,22,111) ::   (71,118,23) ::   (73,24,121) ::   (79,26,131) ::   (83,138,27) ::   (89,148,29) ::   (97,32,161) ::   (101,168,33) ::
  (103,34,171) ::   (107,178,35) ::   (109,36,181) ::   (113,188,37) ::   (127,42,211) ::   (131,218,43) ::   (137,228,45) ::   (139,46,231) ::
  (149,248,49) ::   (151,50,251) ::   (157,52,261) ::   (163,54,271) ::   (167,278,55) ::   (173,288,57) ::   (179,298,59) ::   (181,60,301) ::
  (191,318,63) ::   (193,64,321) ::   (197,328,65) ::   (199,66,331) ::   (211,70,351) ::   (223,74,371) ::   (227,378,75) ::   (229,76,381) ::
  (233,388,77) ::   (239,398,79) ::   (241,80,401) ::   (251,418,83) ::   (257,428,85) ::   (263,438,87) ::   (269,448,89) ::   (271,90,451) ::
  (277,92,461) ::   (281,468,93) ::   (283,94,471) ::   (293,488,97) ::  seeds1

abbrev seeds : List (ℕ × ℕ × ℕ) := seeds0


def seedTest (e : ℕ × ℕ × ℕ) : Bool :=
  Nat.ble 5 e.1 && Nat.ble e.1 cutoff &&
    Nat.beq (Nat.mod e.2.1 2) 0 && Nat.beq (Nat.mod e.2.2 2) 1 &&
    Nat.blt e.2.1 (2 * e.1) && Nat.blt e.2.2 (2 * e.1) &&
    Nat.beq (Nat.mod (Wheel.val6 0 e.2.1) e.1) 0 && Nat.beq (Nat.mod (Wheel.val6 0 e.2.2) e.1) 0

set_option maxRecDepth 100000 in
theorem seeds_checked : seeds.all seedTest = true := by decide +kernel

def fastPrime (p : ℕ) : Bool :=
  Nat.ble 2 p && (List.range 51).all (fun d =>
    Nat.blt d 2 || Nat.blt p (d * d) || decide (Nat.mod p d ≠ 0))

theorem fastPrime_iff {p : ℕ} (hm : p ≤ cutoff) : fastPrime p = true ↔ p.Prime := by
  simp only [fastPrime, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.blt_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨h2, ht⟩
    by_contra hc
    have hmin := Nat.minFac_prime (by omega : p ≠ 1)
    have hsq := Nat.minFac_sq_le_self (by omega) hc
    have hl : p.minFac < 51 := by
      by_contra! h
      have hbad := (Nat.pow_le_pow_left h 2).trans (hsq.trans hm)
      exact (by decide : ¬ 51 ^ 2 ≤ cutoff) hbad
    have ht' := ht p.minFac hl
    have hd : Nat.mod p p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
    have hh := hmin.two_le
    rw [pow_two] at hsq
    rcases ht' with (h1 | h2) | h3
    · omega
    · omega
    · exact h3 hd
  · intro hp; refine ⟨hp.two_le, ?_⟩; intro d hd
    by_cases h₂ : d < 2
    · tauto
    by_cases hs : p < d * d
    · tauto
    have hmod : Nat.mod p d ≠ 0 := by
      intro hm'
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm') with he | he
      · omega
      · subst d; nlinarith [hp.two_le]
    tauto

set_option maxRecDepth 100000 in
theorem seeds_primes : seeds.map Prod.fst =
    (List.range (cutoff + 1)).filter (fun p => Nat.ble 5 p && fastPrime p) := by
  apply eq_of_beq
  decide +kernel

theorem seeds_sorted : seeds.Pairwise (fun x y => x.1 < y.1) := by
  apply List.pairwise_map.mp
  rw [seeds_primes]
  exact List.Pairwise.filter _ List.pairwise_lt_range

theorem seed_valid {e : ℕ × ℕ × ℕ} (h : e ∈ seeds) :
    e.1.Prime ∧ 5 ≤ e.1 ∧ e.1 ≤ cutoff ∧ Wheel.SeedOk e.1 e.2.1 e.2.2 := by
  have hp : e.1 ∈ seeds.map Prod.fst := List.mem_map.mpr ⟨e, h, rfl⟩
  rw [seeds_primes] at hp
  have hp₁ := List.mem_filter.mp hp
  have hp' := (fastPrime_iff (Nat.le_of_lt_succ (List.mem_range.mp hp₁.1))).mp
    (Bool.and_eq_true_iff.mp hp₁.2).2
  have hw := List.all_eq_true.mp seeds_checked e h
  simp only [seedTest, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at hw
  rcases hw with ⟨⟨⟨⟨⟨⟨⟨h5, hc⟩, h1⟩, h2⟩, h3⟩, h4⟩, h6⟩, h7⟩
  exact ⟨hp', h5, hc, h1, h2, h3, h4, Nat.dvd_of_mod_eq_zero h6, Nat.dvd_of_mod_eq_zero h7⟩

theorem seed_complete {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hc : p ≤ cutoff) :
    ∃ e ∈ seeds, e.1 = p := by
  apply List.mem_map.mp
  rw [seeds_primes]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hc),
    Bool.and_eq_true_iff.mpr ⟨(by simpa only [Nat.ble_eq] using h5), (fastPrime_iff hc).mpr hp⟩⟩

theorem smallWeight_bounds {q n a : ℕ} (hn : 1 ≤ n) (hu : n ≤ upper) :
    0 ≤ ∑ k ∈ residuePrefix q n a, smallWeight k ∧
    (∑ k ∈ residuePrefix q n a, smallWeight k) ≤ (smallCap : ℝ) := by
  classical
  let P := (Finset.range (cutoff + 1)).filter Nat.Prime
  let T := (residuePrefix q n a).filter (fun k => IsPrimePow k ∧ k.minFac ≤ cutoff)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hrepr {k : ℕ} (hk : k ∈ T) : k.minFac ∈ P ∧
      ∃ j ∈ Finset.Icc 1 (Nat.log k.minFac n), k.minFac ^ j = k := by
    obtain ⟨hkn, hpow, hy⟩ := Finset.mem_filter.mp hk
    have hle := (mem_residuePrefix.mp hkn).1
    obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff k).mp hpow
    rw [Nat.pow_minFac hj.ne', hp.minFac_eq] at hy ⊢
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hy), hp⟩,
      j, Finset.mem_Icc.mpr ⟨hj, Nat.le_log_of_pow_le hp.one_lt hle⟩, rfl⟩
  have hfiber (p : ℕ) (hp : p ∈ P) :
      (∑ k ∈ T.filter (fun k => k.minFac = p), ArithmeticFunction.vonMangoldt k) ≤ Real.log n := by
    have hprime := (Finset.mem_filter.mp hp).2
    let F := T.filter (fun k => k.minFac = p)
    have sub : F ⊆ (Finset.Icc 1 (Nat.log p n)).image (fun j => p ^ j) := by
      intro k hk
      obtain ⟨hT, he⟩ := Finset.mem_filter.mp hk
      have hw := (hrepr hT).2
      rw [he] at hw
      exact Finset.mem_image.mpr hw
    have hc : F.card ≤ Nat.log p n := by
      simpa [Nat.card_Icc] using (Finset.card_le_card sub).trans Finset.card_image_le
    change (∑ k ∈ F, ArithmeticFunction.vonMangoldt k) ≤ _
    calc
      _ = ∑ _k ∈ F, Real.log (p : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨hT, he⟩ := Finset.mem_filter.mp hk
        rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left (Finset.mem_filter.mp hT).2.1, he]
      _ ≤ (Nat.log p n : ℝ) * Real.log p := by
        simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right
          (show (F.card : ℝ) ≤ Nat.log p n by exact_mod_cast hc)
          (Real.log_nonneg (by exact_mod_cast hprime.one_le))
      _ = Real.log ((p : ℝ) ^ Nat.log p n) := (Real.log_pow _ _).symm
      _ ≤ Real.log n := Real.log_le_log (by exact_mod_cast pow_pos hprime.pos _)
        (by exact_mod_cast Nat.pow_log_le_self p (by omega))
  have hc : P.card ≤ 367 := by
    let S := insert 2 (insert 3 (seeds.map Prod.fst).toFinset)
    have hsub : P ⊆ S := by
      intro p hp
      obtain ⟨hpN, hpr⟩ := Finset.mem_filter.mp hp
      have hpN' : p ≤ cutoff := Nat.le_of_lt_succ (Finset.mem_range.mp hpN)
      by_cases h5 : 5 ≤ p
      · obtain ⟨e, he, rfl⟩ := seed_complete hpr h5 hpN'
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)))
      · have h2 := hpr.two_le
        have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
        rcases this with rfl | rfl | rfl
        · exact Finset.mem_insert_self 2 _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self 3 _)
        · exact absurd hpr (by decide)
    have hcardS : S.card ≤ 367 := by
      calc S.card ≤ (insert 3 (seeds.map Prod.fst).toFinset).card + 1 := Finset.card_insert_le _ _
        _ ≤ (seeds.map Prod.fst).toFinset.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ (seeds.map Prod.fst).length + 2 := by have := List.toFinset_card_le (seeds.map Prod.fst); omega
        _ = 367 := by decide +kernel
    exact (Finset.card_le_card hsub).trans hcardS
  have heq : (∑ k ∈ residuePrefix q n a, smallWeight k) = ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := by
    rw [show T = _ from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h₁ : IsPrimePow k
    · simp [smallWeight, h₁]
    · simp [smallWeight, h₁, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h₁]
  rw [heq]
  refine ⟨Finset.sum_nonneg (fun k _ => ArithmeticFunction.vonMangoldt_nonneg), ?_⟩
  calc
    _ = ∑ p ∈ P, ∑ k ∈ T.filter (fun k => k.minFac = p), ArithmeticFunction.vonMangoldt k :=
      (Finset.sum_fiberwise_of_maps_to (fun k hk => (hrepr hk).1) _).symm
    _ ≤ ∑ _p ∈ P, Real.log n := Finset.sum_le_sum hfiber
    _ = (P.card : ℝ) * Real.log n := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 367 * 23 := mul_le_mul (by exact_mod_cast hc) (log_upper hn hu) hlog (by norm_num)
    _ ≤ smallCap := by norm_num [smallCap]

def rawSurvivor (n : ℕ) : Prop := n = 1 ∨ cutoff < n.minFac

theorem prime_coprime_six {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p.Coprime 6 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hm := Nat.le_of_dvd (by decide : 0 < 6) h
  have he : p = 5 ∨ p = 6 := by omega
  rcases he with rfl | rfl
  · exact (by decide : ¬ (5 : ℕ) ∣ 6) h
  · exact (by decide : ¬ Nat.Prime 6) hp

def allBits (L : ℕ) : ℕ := (1 <<< L) - 1

noncomputable def survivorMask (b L : ℕ) : ℕ :=
  let all := allBits L
  all ^^^ ((Wheel.sieve6K b L (cutoff ^ 2) seeds 0) &&& all)

theorem survivor_bit {b L j : ℕ} (hj : j < L) :
    (survivorMask b L).testBit j = true ↔ rawSurvivor (Wheel.val6 (6 * b) j) := by
  let n := Wheel.val6 (6 * b) j
  have h2 : n % 2 = 1 := Wheel.val6_mod2 _ _ (by omega)
  have h3 : n % 3 ≠ 0 := Wheel.val6_mod3 _ _ (by omega)
  have hmark : (Wheel.sieve6K b L (cutoff ^ 2) seeds 0).testBit j = true ↔
      ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ≤ cutoff ∧ p ∣ n := by
    rw [Wheel.sieve6K_testBit seeds seeds_sorted, Nat.zero_testBit]
    simp only [Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨e, he, _, hbit⟩
      obtain ⟨hp, h5, hc, hs⟩ := seed_valid he
      exact ⟨e.1, hp, h5, hc, (Wheel.comb6K_testBit hp.pos (prime_coprime_six hp h5) hs hj).mp hbit⟩
    · rintro ⟨p, hp, h5, hc, hd⟩
      obtain ⟨e, he, rfl⟩ := seed_complete hp h5 hc
      have hs := (seed_valid he).2.2.2
      refine ⟨e, he, ?_, (Wheel.comb6K_testBit hp.pos (prime_coprime_six hp h5) hs hj).mpr hd⟩
      simpa [pow_two] using Nat.mul_le_mul hc hc
  have hrough : rawSurvivor n ↔ ¬ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ≤ cutoff ∧ p ∣ n := by
    constructor
    · rintro (h1 | hmin) ⟨p, hp, _, hc, hd⟩
      · rw [h1] at hd; exact hp.ne_one (Nat.dvd_one.mp hd)
      · exact (Nat.not_lt_of_ge (Nat.minFac_le_of_dvd hp.two_le hd)) (hc.trans_lt hmin)
    · intro h
      by_cases h1 : n = 1
      · exact Or.inl h1
      apply Or.inr
      by_contra! hc
      have hp := Nat.minFac_prime h1
      have hd := Nat.minFac_dvd n
      have h5 : 5 ≤ n.minFac := by
        by_contra! hsmall
        have ht := hp.two_le
        have es : n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 := by omega
        rcases es with h' | h' | h'
        · rw [h'] at hd; have := Nat.mod_eq_zero_of_dvd hd; omega
        · rw [h'] at hd; have := Nat.mod_eq_zero_of_dvd hd; omega
        · rw [h'] at hp; exact (by decide : ¬ Nat.Prime 4) hp
      exact h ⟨_, hp, h5, hc, hd⟩
  unfold survivorMask allBits
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  change _ ↔ rawSurvivor n
  rw [hrough, ← hmark]
  cases hm : (Wheel.sieve6K b L (cutoff ^ 2) seeds 0).testBit j <;> simp [hj, hm]

-- Periodic residue masks on the 6-wheel: val6 (6 * b) j = val6 0 (j + 2 * b)
theorem val6_period_mod {d q b j : ℕ} (hd : 0 < d) (hq : q ∣ 6 * d) :
    Wheel.val6 (6 * b) j % q = Wheel.val6 0 ((2 * (b % d) + j) % (2 * d)) % q := by
  rw [Wheel.val6_base]
  have hb := Nat.div_add_mod b d
  have h1 : j + 2 * b = (2 * (b % d) + j) + 2 * (d * (b / d)) := by omega
  rw [h1, Wheel.val6_add]
  have h2 : (2 * (b % d) + j) = (2 * (b % d) + j) % (2 * d) + 2 * (d * ((2 * (b % d) + j) / (2 * d))) := by
    have := Nat.div_add_mod (2 * (b % d) + j) (2 * d)
    have : 2 * d * ((2 * (b % d) + j) / (2 * d)) = 2 * (d * ((2 * (b % d) + j) / (2 * d))) := by ring
    omega
  conv_lhs => rw [h2, Wheel.val6_add]
  obtain ⟨k, hk⟩ := hq
  have hmul1 : 6 * (d * ((2 * (b % d) + j) / (2 * d))) = q * (k * ((2 * (b % d) + j) / (2 * d))) := by
    calc _ = (6 * d) * ((2 * (b % d) + j) / (2 * d)) := by ring
         _ = (q * k) * _ := by rw [hk]
         _ = _ := by ring
  have hmul2 : 6 * (d * (b / d)) = q * (k * (b / d)) := by
    calc _ = (6 * d) * (b / d) := by ring
         _ = (q * k) * (b / d) := by rw [hk]
         _ = _ := by ring
  rw [hmul1, hmul2, Nat.add_assoc, ← Nat.mul_add, Nat.add_mul_mod_self_left]

theorem pat6XK_res_bit {L b d q a j1 j5 j : ℕ} (hd : 0 < d) (hq : q ∣ 6 * d)
    (h1 : j1 < 2 * d) (h5 : j5 < 2 * d) (hj : j < L)
    (hiff : ∀ r < 2 * d, Wheel.val6 0 r % q = a ↔ r = j1 ∨ r = j5) :
    ((Wheel.pat6XK (L + 2 * d) d j1 j5) >>> (2 * (b % d))).testBit j = true ↔
      Wheel.val6 (6 * b) j % q = a := by
  have hbd : b % d < d := Nat.mod_lt _ hd
  rw [Nat.testBit_shiftRight, Wheel.pat6XK_testBit hd h1 h5 (by omega),
    val6_period_mod hd hq, hiff _ (Nat.mod_lt _ (by omega))]


noncomputable def roughIndex (q a j : ℕ) : ℝ :=
  let n := Wheel.val6 0 j
  if n % q = a then roughWeight n else 0

noncomputable def roughPrefix (q a len : ℕ) : ℝ :=
  ∑ j ∈ Finset.range len, roughIndex q a j

theorem roughPrefix_eq {q a : ℕ} (len : ℕ) :
    roughPrefix q a len = ∑ k ∈ residuePrefix q (3 * len) a, roughWeight k := by
  classical
  have h1 : roughPrefix q a len =
      ∑ j ∈ (Finset.range len).filter (fun j => Wheel.val6 0 j % q = a),
        roughWeight (Wheel.val6 0 j) := by
    unfold roughPrefix roughIndex
    rw [Finset.sum_filter]
  rw [h1]
  have hrough_nz {m : ℕ} (h : roughWeight m ≠ 0) : m % 6 = 1 ∨ m % 6 = 5 := by
    unfold roughWeight at h
    by_cases hr : cutoff < m.minFac
    · have hm0 : m ≠ 0 := by rintro rfl; norm_num [cutoff] at hr
      have hm1 : m ≠ 1 := by
        intro e; subst e; simp [hr] at h
      have h2 : m % 2 ≠ 0 := by
        intro e; have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) (Nat.dvd_of_mod_eq_zero e)
        change 2500 < m.minFac at hr; omega
      have h3 : m % 3 ≠ 0 := by
        intro e; have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) (Nat.dvd_of_mod_eq_zero e)
        change 2500 < m.minFac at hr; omega
      omega
    · simp [hr] at h
  refine Finset.sum_bij_ne_zero (fun j _ _ => Wheel.val6 0 j) ?_ ?_ ?_ ?_
  · intro j hj _
    obtain ⟨hjl, hmod⟩ := Finset.mem_filter.mp hj
    have hlt := Finset.mem_range.mp hjl
    exact mem_residuePrefix.mpr ⟨by unfold Wheel.val6; omega, hmod⟩
  · intro j1 _ _ j2 _ _ he
    unfold Wheel.val6 at he; omega
  · intro k hk hne
    obtain ⟨hkle, hkmod⟩ := mem_residuePrefix.mp hk
    have h6 := hrough_nz hne
    refine ⟨k / 3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_, ?_⟩
    · omega
    · have : Wheel.val6 0 (k / 3) = k := by unfold Wheel.val6; omega
      rwa [this]
    · have : Wheel.val6 0 (k / 3) = k := by unfold Wheel.val6; omega
      rwa [this]
    · unfold Wheel.val6; omega
  · intros; rfl


/-! Residue classes modulo 9, ..., 15. -/

def clsQ (c : ℕ) : ℕ :=
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 => 9
  | 6 | 7 | 8 | 9 => 10
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => 11
  | 20 | 21 | 22 | 23 => 12
  | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 => 13
  | 36 | 37 | 38 | 39 | 40 | 41 => 14
  | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 => 15
  | _ => 15

def clsA (c : ℕ) : ℕ :=
  match c with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 5
  | 4 => 7
  | 5 => 8
  | 6 => 1
  | 7 => 3
  | 8 => 7
  | 9 => 9
  | 10 => 1
  | 11 => 2
  | 12 => 3
  | 13 => 4
  | 14 => 5
  | 15 => 6
  | 16 => 7
  | 17 => 8
  | 18 => 9
  | 19 => 10
  | 20 => 1
  | 21 => 5
  | 22 => 7
  | 23 => 11
  | 24 => 1
  | 25 => 2
  | 26 => 3
  | 27 => 4
  | 28 => 5
  | 29 => 6
  | 30 => 7
  | 31 => 8
  | 32 => 9
  | 33 => 10
  | 34 => 11
  | 35 => 12
  | 36 => 1
  | 37 => 3
  | 38 => 5
  | 39 => 9
  | 40 => 11
  | 41 => 13
  | 42 => 1
  | 43 => 2
  | 44 => 4
  | 45 => 7
  | 46 => 8
  | 47 => 11
  | 48 => 13
  | 49 => 14
  | _ => 14

def clsPhi (c : ℕ) : ℕ :=
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 => 6
  | 6 | 7 | 8 | 9 => 4
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => 10
  | 20 | 21 | 22 | 23 => 4
  | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 => 12
  | 36 | 37 | 38 | 39 | 40 | 41 => 6
  | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 => 8
  | _ => 8

def clsP (c : ℕ) : ℕ :=
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 => 18
  | 6 | 7 | 8 | 9 => 20
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => 22
  | 20 | 21 | 22 | 23 => 20
  | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 => 26
  | 36 | 37 | 38 | 39 | 40 | 41 => 28
  | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 => 20
  | _ => 20

def clsR (c : ℕ) : List ℕ :=
  match c with
  | 0 => [0, 6, 12]
  | 1 => [3, 9, 15]
  | 2 => [4, 10, 16]
  | 3 => [1, 7, 13]
  | 4 => [2, 8, 14]
  | 5 => [5, 11, 17]
  | 6 => [0, 3, 10, 13]
  | 7 => [4, 7, 14, 17]
  | 8 => [2, 5, 12, 15]
  | 9 => [6, 9, 16, 19]
  | 10 => [0, 7]
  | 11 => [4, 11]
  | 12 => [8, 15]
  | 13 => [12, 19]
  | 14 => [1, 16]
  | 15 => [5, 20]
  | 16 => [2, 9]
  | 17 => [6, 13]
  | 18 => [10, 17]
  | 19 => [14, 21]
  | 20 => [0, 4, 8, 12, 16]
  | 21 => [1, 5, 9, 13, 17]
  | 22 => [2, 6, 10, 14, 18]
  | 23 => [3, 7, 11, 15, 19]
  | 24 => [0, 17]
  | 25 => [13, 22]
  | 26 => [9, 18]
  | 27 => [5, 14]
  | 28 => [1, 10]
  | 29 => [6, 23]
  | 30 => [2, 19]
  | 31 => [15, 24]
  | 32 => [11, 20]
  | 33 => [7, 16]
  | 34 => [3, 12]
  | 35 => [8, 25]
  | 36 => [0, 9, 14, 23]
  | 37 => [5, 10, 19, 24]
  | 38 => [1, 6, 15, 20]
  | 39 => [7, 12, 21, 26]
  | 40 => [3, 8, 17, 22]
  | 41 => [4, 13, 18, 27]
  | 42 => [0, 10]
  | 43 => [5, 15]
  | 44 => [6, 16]
  | 45 => [2, 12]
  | 46 => [7, 17]
  | 47 => [3, 13]
  | 48 => [4, 14]
  | 49 => [9, 19]
  | _ => [9, 19]



/-! The rough part: a sieve over the wheel with fifty residue classes. -/

theorem cls_facts1 : ∀ c < 50, 0 < clsP c ∧ clsP c % 2 = 0 ∧ clsQ c ∣ 3 * clsP c ∧ clsP c ≤ 28 ∧ 18 ≤ clsP c := by
  decide +kernel

theorem cls_facts2 : ∀ c < 50, clsA c < clsQ c ∧ (clsA c).Coprime (clsQ c) ∧
    Nat.totient (clsQ c) = clsPhi c ∧ 0 < clsPhi c := by
  decide +kernel

theorem cls_facts3 : ∀ c < 50, (clsR c).Nodup ∧ ∀ r ∈ clsR c, r < clsP c := by
  decide +kernel

theorem cls_facts4 : ∀ c < 50, ∀ r < clsP c, Wheel.val6 0 r % clsQ c = clsA c ↔ r ∈ clsR c := by
  decide +kernel

theorem mod_shift {P s t r : ℕ} (hs : s < P) (ht : t < P) (hr : r < P) :
    t = (r + (P - s)) % P ↔ (s + t) % P = r := by
  have e1 : (r + (P - s)) % P = if r + (P - s) < P then r + (P - s) else r + (P - s) - P := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have e2 : (s + t) % P = if s + t < P then s + t else s + t - P := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2]
  split_ifs <;> omega

theorem val6_mod_period {P q : ℕ} (h2 : P % 2 = 0) (hq : q ∣ 3 * P) (j : ℕ) :
    Wheel.val6 0 j % q = Wheel.val6 0 (j % P) % q := by
  have e : Wheel.val6 0 j = Wheel.val6 0 (j % P) + (3 * P) * (j / P) := by
    have h := Nat.div_add_mod j P
    obtain ⟨m, rfl⟩ : ∃ m, P = 2 * m := ⟨P / 2, by omega⟩
    have hp : j % 2 = j % (2 * m) % 2 := (Nat.mod_mod_of_dvd j (dvd_mul_right 2 m)).symm
    unfold Wheel.val6
    rw [← hp]
    have : 3 * (2 * m) * (j / (2 * m)) = 3 * (2 * m * (j / (2 * m))) := by ring
    omega
  obtain ⟨k, hk⟩ := hq
  rw [e, hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]

def blockLen : ℕ := 2097152

/-- The number of survivors of class `c` in a range of wheel positions. -/
noncomputable def ccount (c b idx width : ℕ) : ℕ :=
  ∑ j ∈ Finset.range width,
    if (survivorMask b blockLen).testBit (idx + j) = true ∧
      Wheel.val6 0 (2 * b + idx + j) % clsQ c = clsA c then 1 else 0

theorem roughIndex_bit {b j c : ℕ} (hj : j < blockLen) :
    roughIndex (clsQ c) (clsA c) (2 * b + j) =
      if (survivorMask b blockLen).testBit j = true ∧ Wheel.val6 0 (2 * b + j) % clsQ c = clsA c
        then Real.log (Wheel.val6 (6 * b) j : ℝ) else 0 := by
  have he : Wheel.val6 0 (2 * b + j) = Wheel.val6 (6 * b) j := by rw [Wheel.val6_base, Nat.add_comm]
  unfold roughIndex
  rw [he]
  have hb := survivor_bit (b := b) (L := blockLen) hj
  by_cases hmod : Wheel.val6 (6 * b) j % clsQ c = clsA c
  · rw [ite_eq_left hmod]
    by_cases hr : cutoff < (Wheel.val6 (6 * b) j).minFac
    · rw [ite_eq_left ⟨hb.mpr (Or.inr hr), hmod⟩, roughWeight, ite_eq_left hr]
    · rw [roughWeight, ite_eq_right hr]
      by_cases hp1 : Wheel.val6 (6 * b) j = 1
      · simp [hp1]
      · rw [ite_eq_right]
        rintro ⟨h, _⟩
        exact (hb.mp h).elim hp1 hr
  · rw [ite_eq_right hmod, ite_eq_right]
    rintro ⟨_, h⟩
    exact hmod h

theorem rough_field_bound {b idx width c : ℕ} (hl : idx + width ≤ blockLen) :
    ((ccount c b idx width * (scaledLog (3 * (2 * b + idx) + 1)).1 : ℕ) : ℝ) ≤
      (logScale : ℝ) * (roughPrefix (clsQ c) (clsA c) (2 * b + idx + width) - roughPrefix (clsQ c) (clsA c) (2 * b + idx)) ∧
    (logScale : ℝ) * (roughPrefix (clsQ c) (clsA c) (2 * b + idx + width) - roughPrefix (clsQ c) (clsA c) (2 * b + idx)) ≤
      ((ccount c b idx width * (scaledLog (3 * (2 * b + idx + width))).2 : ℕ) : ℝ) := by
  have hterm (off : ℕ) (ho : off < width) :
      (((if (survivorMask b blockLen).testBit (idx + off) = true ∧
        Wheel.val6 0 (2 * b + idx + off) % clsQ c = clsA c then 1 else 0 : ℕ)) : ℝ) *
          ((scaledLog (3 * (2 * b + idx) + 1)).1 : ℝ) ≤
        (logScale : ℝ) * roughIndex (clsQ c) (clsA c) (2 * b + idx + off) ∧
      (logScale : ℝ) * roughIndex (clsQ c) (clsA c) (2 * b + idx + off) ≤
        (((if (survivorMask b blockLen).testBit (idx + off) = true ∧
        Wheel.val6 0 (2 * b + idx + off) % clsQ c = clsA c then 1 else 0 : ℕ)) : ℝ) *
          ((scaledLog (3 * (2 * b + idx + width))).2 : ℝ) := by
    have hi := roughIndex_bit (b := b) (c := c) (by omega : idx + off < blockLen)
    rw [← Nat.add_assoc] at hi
    rw [hi]
    by_cases h : (survivorMask b blockLen).testBit (idx + off) = true ∧
        Wheel.val6 0 (2 * b + idx + off) % clsQ c = clsA c
    · rw [ite_eq_left h, ite_eq_left h, Nat.cast_one, one_mul, one_mul]
      have hlow : 3 * (2 * b + idx) + 1 ≤ Wheel.val6 (6 * b) (idx + off) := by unfold Wheel.val6; omega
      have hhigh : Wheel.val6 (6 * b) (idx + off) ≤ 3 * (2 * b + idx + width) := by unfold Wheel.val6; omega
      have hpos : 0 < 3 * (2 * b + idx) + 1 := by omega
      have hs : (0 : ℝ) ≤ logScale := Nat.cast_nonneg _
      exact ⟨(scaledLogSound hpos).1.trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hlow)) hs),
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (hpos.trans_le hlow))
          (by exact_mod_cast hhigh)) hs).trans (scaledLogSound ((hpos.trans_le hlow).trans_le hhigh)).2⟩
    · rw [ite_eq_right h, ite_eq_right h, Nat.cast_zero, zero_mul, zero_mul, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
  unfold ccount
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum]
  unfold roughPrefix
  rw [Finset.sum_range_add, add_sub_cancel_left, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun o ho => (hterm o (Finset.mem_range.mp ho)).1,
    Finset.sum_le_sum fun o ho => (hterm o (Finset.mem_range.mp ho)).2⟩

theorem ccount_le (c b idx width : ℕ) : ccount c b idx width ≤ width := by
  unfold ccount
  calc _ ≤ ∑ _j ∈ Finset.range width, 1 := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
    _ = width := by simp

/-! Counting bits in one residue class by a residue modulo `2 ^ P - 1`. -/

noncomputable def combM (W P : ℕ) : ℕ := Wheel.repK (Nat.succ (Nat.log2 (W / P))) 1 P

noncomputable def resCount (F M P off : ℕ) : ℕ := Nat.mod ((F >>> off) &&& M) (2 ^ P - 1)

theorem comb_sum (P : ℕ) (hP : 0 < P) (f : ℕ → Bool) : ∀ n,
    (∑ u ∈ Finset.range n, (f u).toNat * 2 ^ (P * u)) < 2 ^ (P * n) ∧
    ∀ i, (∑ u ∈ Finset.range n, (f u).toNat * 2 ^ (P * u)).testBit i =
      (decide (i % P = 0) && decide (i / P < n) && f (i / P)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.sum_range_succ]
    have hlt : (f n).toNat * 2 ^ (P * n) + 2 ^ (P * n) ≤ 2 ^ (P * (n + 1)) := by
      have hb : (f n).toNat ≤ 1 := Bool.toNat_le _
      have h3 : (f n).toNat * 2 ^ (P * n) ≤ 1 * 2 ^ (P * n) := Nat.mul_le_mul_right _ hb
      have h4 : 2 ^ (P * (n + 1)) = 2 ^ P * 2 ^ (P * n) := by rw [← pow_add]; ring_nf
      have h5 : 2 * 2 ^ (P * n) ≤ 2 ^ P * 2 ^ (P * n) :=
        Nat.mul_le_mul_right _ (by calc 2 = 2 ^ 1 := rfl
                                     _ ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hP)
      omega
    refine ⟨by omega, fun i => ?_⟩
    rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ h1]
    by_cases hi : i < P * n
    · rw [ite_eq_left hi, h2 i]
      have : i / P < n := (Nat.div_lt_iff_lt_mul hP).mpr (by rwa [Nat.mul_comm])
      simp [this, Nat.lt_succ_of_lt this]
    · rw [ite_eq_right hi]
      have hge : n ≤ i / P := (Nat.le_div_iff_mul_le hP).mpr (by rw [Nat.mul_comm]; omega)
      have hmod := Nat.div_add_mod i P
      by_cases he : i = P * n
      · subst he
        rw [Nat.sub_self, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hP]
        cases f n <;> simp
      · have hz : ((f n).toNat).testBit (i - P * n) = false := by
          apply Nat.testBit_lt_two_pow
          calc (f n).toNat ≤ 1 := Bool.toNat_le _
            _ < 2 ^ (i - P * n) := Nat.one_lt_two_pow (by omega)
        rw [hz]
        symm
        rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff]
        by_cases hm : i % P = 0
        · left; right
          rw [decide_eq_false_iff_not]
          intro hl
          have : i / P = n := by omega
          rw [this, hm] at hmod
          exact he (by omega)
        · left; left; simpa using hm

theorem comb_mod (P n : ℕ) (f : ℕ → Bool) :
    (∑ u ∈ Finset.range n, (f u).toNat * 2 ^ (P * u)) ≡ ∑ u ∈ Finset.range n, (f u).toNat [MOD 2 ^ P - 1] := by
  induction n with
  | zero => exact Nat.ModEq.refl _
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine Nat.ModEq.add ih ?_
    have h1 : 2 ^ P ≡ 1 [MOD 2 ^ P - 1] := by
      have : 1 ≤ 2 ^ P := Nat.one_le_two_pow
      exact ((Nat.modEq_iff_dvd' this).mpr dvd_rfl).symm
    have h2 := (h1.pow n).mul_left (f n).toNat
    rwa [← pow_mul, one_pow, mul_one] at h2

/-- The number of set bits of `F` in one residue class. -/
noncomputable def stepCount (F P off n : ℕ) : ℕ :=
  ∑ u ∈ Finset.range n, (F.testBit (off + P * u)).toNat

theorem resCount_eq {F W P off : ℕ} (hP : 0 < P) (hF : F < 2 ^ W)
    (hW : W / P + 1 < 2 ^ P - 1) :
    resCount F (combM W P) P off = stepCount F P off (W / P + 1) := by
  unfold resCount
  change ((F >>> off) &&& combM W P) % (2 ^ P - 1) = _
  have hcov : W / P + 1 ≤ 2 ^ Nat.succ (Nat.log2 (W / P)) := Nat.lt_log2_self
  have hzero : ∀ u, W / P + 1 ≤ u → F.testBit (off + P * u) = false := by
    intro u hu
    apply Nat.testBit_lt_two_pow
    apply hF.trans_le
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.lt_mul_div_succ W hP
    have h2 : P * (W / P + 1) ≤ P * u := Nat.mul_le_mul_left _ hu
    omega
  have hval : (F >>> off) &&& combM W P =
      ∑ u ∈ Finset.range (W / P + 1), (F.testBit (off + P * u)).toNat * 2 ^ (P * u) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [(comb_sum P hP (fun u => F.testBit (off + P * u)) (W / P + 1)).2 i, Nat.testBit_and,
      Nat.testBit_shiftRight]
    have hm : (combM W P).testBit i = true ↔ i % P = 0 ∧ i / P < 2 ^ Nat.succ (Nat.log2 (W / P)) := by
      unfold combM
      rw [Wheel.testBit_repK]
      constructor
      · rintro ⟨t, ht, hle, hb⟩
        have h0 : i - P * t = 0 := by
          by_contra hne
          have : (1 : ℕ).testBit (i - P * t) = false :=
            Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hne)
          rw [this] at hb; exact Bool.false_ne_true hb
        have : i = P * t := by omega
        subst this
        exact ⟨Nat.mul_mod_right P t, by rwa [Nat.mul_div_cancel_left _ hP]⟩
      · rintro ⟨h0, h1⟩
        refine ⟨i / P, h1, Nat.mul_div_le i P, ?_⟩
        have := Nat.div_add_mod i P
        have e : i - P * (i / P) = 0 := by omega
        rw [e]; decide
    have hdiv := Nat.div_add_mod i P
    by_cases h0 : i % P = 0
    · have hi : off + P * (i / P) = off + i := by omega
      by_cases h1 : i / P < W / P + 1
      · have h2 := hm.mpr ⟨h0, by omega⟩
        rw [h2, hi]; simp [h0, h1]
      · have h3 := hzero (i / P) (by omega)
        rw [hi] at h3
        rw [h3]; simp [h1]
    · have h2 : (combM W P).testBit i = false := by
        rw [Bool.eq_false_iff]; intro h; exact h0 (hm.mp h).1
      rw [h2]; simp [h0]
  rw [hval, comb_mod P (W / P + 1) (fun u => F.testBit (off + P * u))]
  apply Nat.mod_eq_of_lt
  refine lt_of_le_of_lt ?_ hW
  calc _ ≤ ∑ _u ∈ Finset.range (W / P + 1), 1 := Finset.sum_le_sum fun u _ => Bool.toNat_le _
    _ = W / P + 1 := by simp

theorem stepCount_eq {F W P off : ℕ} (hP : 0 < P) (hF : F < 2 ^ W) (ho : off < P) :
    stepCount F P off (W / P + 1) =
      ∑ j ∈ Finset.range W, if F.testBit j = true ∧ j % P = off then 1 else 0 := by
  classical
  unfold stepCount
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 : (∑ u ∈ Finset.range (W / P + 1), (F.testBit (off + P * u)).toNat) =
      ((Finset.range (W / P + 1)).filter (fun u => F.testBit (off + P * u) = true)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro u _
    cases F.testBit (off + P * u) <;> rfl
  rw [h1]
  refine Finset.card_bij (fun u _ => off + P * u) ?_ ?_ ?_
  · intro u hu
    obtain ⟨_, hb⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hb, ?_⟩
    · by_contra hge
      have : F.testBit (off + P * u) = false := by
        apply Nat.testBit_lt_two_pow
        exact hF.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [this] at hb; exact Bool.false_ne_true hb
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ho]
  · intro u _ v _ h
    have : P * u = P * v := by omega
    exact Nat.eq_of_mul_eq_mul_left hP this
  · intro j hj
    obtain ⟨hjW, hb, hm⟩ := Finset.mem_filter.mp hj
    have hd := Nat.div_add_mod j P
    have e : off + P * (j / P) = j := by omega
    refine ⟨j / P, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by rw [e]; exact hb⟩, e⟩
    have := Nat.div_le_div_right (c := P) (Finset.mem_range.mp hjW).le
    omega

/-- The count of class `c` in a field `F` of `W` bits which starts at wheel position `S`. -/
noncomputable def clsCount (c S F W : ℕ) : ℕ :=
  (clsR c).foldr (fun r acc => resCount F (combM W (clsP c)) (clsP c)
    (Nat.mod (r + (clsP c - Nat.mod S (clsP c))) (clsP c)) + acc) 0

theorem foldr_sum {α : Type*} (l : List α) (f : α → ℕ) :
    l.foldr (fun r acc => f r + acc) 0 = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem clsCount_eq {c b idx width F : ℕ} (hc : c < 50) (hw : width ≤ 262144)
    (hF : F < 2 ^ width)
    (hbit : ∀ j < width, F.testBit j = (survivorMask b blockLen).testBit (idx + j)) :
    clsCount c (2 * b + idx) F width = ccount c b idx width := by
  classical
  obtain ⟨hP, h2, hq, hP28, hP18⟩ := cls_facts1 c hc
  obtain ⟨hnd, hRlt⟩ := cls_facts3 c hc
  have hR := cls_facts4 c hc
  set P := clsP c with hPdef
  set S := 2 * b + idx with hS
  have hcap : width / P + 1 < 2 ^ P - 1 := by
    have h1 : width / P ≤ 262144 / 18 := Nat.div_le_div hw hP18 (by decide)
    have h3 : 2 ^ 18 ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hP18
    have h4 : (262144 : ℕ) / 18 = 14563 := by decide
    have h5 : (2 : ℕ) ^ 18 = 262144 := by decide
    omega
  have hSP : S % P < P := Nat.mod_lt _ hP
  let o : ℕ → ℕ := fun r => (r + (P - S % P)) % P
  have hoff : ∀ r < P, ∀ j, j % P = o r ↔ (S + j) % P = r := by
    intro r hr j
    have e1 : (S + j) % P = (S % P + j % P) % P := Nat.add_mod _ _ _
    rw [e1]
    exact mod_shift hSP (Nat.mod_lt _ hP) hr
  have h1 : clsCount c S F width = ((clsR c).map fun r =>
      ∑ j ∈ Finset.range width, if F.testBit j = true ∧ j % P = o r then 1 else 0).sum := by
    unfold clsCount
    rw [foldr_sum]
    congr 1
    apply List.map_congr_left
    intro r hr
    change resCount F (combM width P) P (o r) = _
    rw [resCount_eq hP hF hcap, stepCount_eq hP hF (Nat.mod_lt _ hP)]
  rw [h1]
  have h3 : ((clsR c).map fun r =>
      ∑ j ∈ Finset.range width, if F.testBit j = true ∧ j % P = o r then 1 else 0).sum =
      ∑ r ∈ (clsR c).toFinset, ∑ j ∈ Finset.range width,
        if F.testBit j = true ∧ j % P = o r then 1 else 0 := by
    rw [List.sum_toFinset _ hnd]
  rw [h3, Finset.sum_comm]
  unfold ccount
  apply Finset.sum_congr rfl
  intro j hj
  have hjw := Finset.mem_range.mp hj
  rw [hbit j hjw]
  have hm : Wheel.val6 0 (2 * b + idx + j) % clsQ c = clsA c ↔ (S + j) % P ∈ clsR c := by
    rw [val6_mod_period h2 hq (2 * b + idx + j)]
    exact hR _ (Nat.mod_lt _ hP)
  by_cases hs : (survivorMask b blockLen).testBit (idx + j) = true
  · simp only [hs, true_and]
    by_cases hin : (S + j) % P ∈ clsR c
    · rw [ite_eq_left (hm.mpr hin)]
      rw [Finset.sum_eq_single ((S + j) % P)]
      · rw [ite_eq_left]
        exact (hoff _ (Nat.mod_lt _ hP) j).mpr rfl
      · intro r hr hne
        rw [ite_eq_right]
        intro h
        exact hne ((hoff r (hRlt r (List.mem_toFinset.mp hr)) j).mp h).symm
      · intro h; exact absurd (List.mem_toFinset.mpr hin) h
    · rw [ite_eq_right (fun h => hin (hm.mp h))]
      apply Finset.sum_eq_zero
      intro r hr
      rw [ite_eq_right]
      intro h
      have hr' := List.mem_toFinset.mp hr
      have := (hoff r (hRlt r hr') j).mp h
      rw [this] at hin
      exact hin hr'
  · simp [hs]

/-! Lanes of 128 bits. -/

def lane (P i : ℕ) : ℕ := (P >>> (128 * i)) &&& (2 ^ 128 - 1)

def packN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => packN f n + f n <<< (128 * n)

theorem packN_lt (f : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, f i < 2 ^ 128) : packN f n < 2 ^ (128 * n) := by
  induction n with
  | zero => simp [packN]
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    rw [packN, Nat.shiftLeft_eq, show 128 * (n + 1) = 128 * n + 128 by ring, pow_add]
    have h3 : (f n + 1) * 2 ^ (128 * n) ≤ 2 ^ 128 * 2 ^ (128 * n) := Nat.mul_le_mul_right _ h2
    rw [add_mul, one_mul] at h3
    rw [mul_comm (2 ^ (128 * n)) (2 ^ 128)]
    omega

theorem lane_packN (f : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, f i < 2 ^ 128) :
    ∀ i < n, lane (packN f n) i = f i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    have hn := packN_lt f n (fun i hi => h i (by omega))
    unfold lane
    rw [Nat.and_two_pow_sub_one_eq_mod, packN, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    by_cases he : i = n
    · subst he
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hn, zero_add,
        Nat.mod_eq_of_lt (h i (by omega))]
    · have hi' : i < n := by omega
      have h1 := ih (fun i hi => h i (by omega)) i hi'
      unfold lane at h1
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow] at h1
      obtain ⟨k, hk⟩ : ∃ k, n = i + 1 + k := ⟨n - i - 1, by omega⟩
      have e : f n * 2 ^ (128 * n) = (f n * 2 ^ (128 * k) * 2 ^ 128) * 2 ^ (128 * i) := by
        rw [hk]; ring
      rw [e, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right, h1]

theorem packN_add_mul (f g : ℕ → ℕ) (m n : ℕ) :
    packN f n + packN g n * m = packN (fun i => f i + g i * m) n := by
  induction n with
  | zero => simp [packN]
  | succ n ih =>
    simp only [packN, Nat.shiftLeft_eq] at ih ⊢
    rw [← ih]; ring

theorem packN_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) : packN f n = packN g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [packN, packN, ih (fun i hi => h i (by omega)), h n (by omega)]

/-! Logarithms in units of `2 ^ (-20)`. -/

def tabLo (ls : ℕ → ℕ × ℕ) (start : ℕ) : ℕ := (ls (3 * start + 1)).1 >>> 28
def tabHi (ls : ℕ → ℕ × ℕ) (stop : ℕ) : ℕ := ((ls (3 * stop)).2 >>> 28) + 1

def tabEntry (ls : ℕ → ℕ × ℕ) (S W : ℕ) : ℕ :=
  tabLo ls S + (tabHi ls (S + W) - tabLo ls S) * 2 ^ 60

/-- The state of one class: `lo + d * 2 ^ 60`. -/
def Holds (c J v : ℕ) : Prop :=
  ∃ lo d : ℕ, v = lo + d * 2 ^ 60 ∧ d ≤ 33554432 * J ∧
    (lo : ℝ) ≤ 2 ^ 20 * roughPrefix (clsQ c) (clsA c) J ∧
    2 ^ 20 * roughPrefix (clsQ c) (clsA c) J ≤ (lo : ℝ) + d

theorem tab_bounds (start stop : ℕ) :
    (tabLo scaledLog start : ℝ) * 2 ^ 28 ≤ ((scaledLog (3 * start + 1)).1 : ℝ) ∧
    ((scaledLog (3 * stop)).2 : ℝ) ≤ (tabHi scaledLog stop : ℝ) * 2 ^ 28 := by
  unfold tabLo tabHi
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  constructor
  · exact_mod_cast Nat.div_mul_le_self _ _
  · have h1 := Nat.div_add_mod (scaledLog (3 * stop)).2 (2 ^ 28)
    have h2 := Nat.mod_lt (scaledLog (3 * stop)).2 (show 0 < 2 ^ 28 by positivity)
    have h3 : (scaledLog (3 * stop)).2 ≤ ((scaledLog (3 * stop)).2 / 2 ^ 28 + 1) * 2 ^ 28 := by
      rw [add_mul, one_mul, mul_comm]; omega
    exact_mod_cast h3

theorem tabLo_le_tabHi {start stop : ℕ} (h : start < stop) :
    tabLo scaledLog start ≤ tabHi scaledLog stop := by
  have h1 := tab_bounds start stop
  have h2 := (scaledLogSound (by omega : 0 < 3 * start + 1)).1
  have h3 := (scaledLogSound (by omega : 0 < 3 * stop)).2
  have h4 : Real.log ((3 * start + 1 : ℕ) : ℝ) ≤ Real.log ((3 * stop : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < 3 * start + 1)) (by exact_mod_cast (by omega : 3 * start + 1 ≤ 3 * stop))
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg logScale : (0 : ℝ) ≤ logScale)
  have h6 : (tabLo scaledLog start : ℝ) * 2 ^ 28 ≤ (tabHi scaledLog stop : ℝ) * 2 ^ 28 := by linarith
  have h7 : (tabLo scaledLog start : ℝ) ≤ (tabHi scaledLog stop : ℝ) := le_of_mul_le_mul_right h6 (by positivity)
  exact_mod_cast h7

theorem tabHi_lt {stop : ℕ} (h : 0 < stop) (hu : 3 * stop ≤ upper) : tabHi scaledLog stop < 33554432 := by
  have hp : 0 < 3 * stop := by omega
  have h1 := (scaledLogSound hp).1
  have h2 := scaledLog_gap hu
  have h3 := log_upper hp hu
  have h4 : ((scaledLog (3 * stop)).1 : ℝ) ≤ (2 ^ 48 * 23 : ℕ) := by
    refine h1.trans ?_
    have h9 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg logScale : (0 : ℝ) ≤ logScale)
    refine h9.trans ?_
    norm_num [logScale]
  have h5 : (scaledLog (3 * stop)).1 ≤ 2 ^ 48 * 23 := by exact_mod_cast h4
  unfold tabHi
  rw [Nat.shiftRight_eq_div_pow]
  have h6 : (scaledLog (3 * stop)).2 ≤ 2 ^ 48 * 23 + roundError := by omega
  have h7 : (scaledLog (3 * stop)).2 / 2 ^ 28 ≤ (2 ^ 48 * 23 + roundError) / 2 ^ 28 := Nat.div_le_div_right h6
  have h8 : (2 ^ 48 * 23 + roundError) / 2 ^ 28 + 1 < 33554432 := by decide
  omega

theorem holds_step {b idx width c v : ℕ} (hw : 0 < width) (hl : idx + width ≤ blockLen)
    (hu : 3 * (2 * b + blockLen) ≤ upper) (hv : Holds c (2 * b + idx) v) :
    Holds c (2 * b + idx + width) (v + ccount c b idx width * tabEntry scaledLog (2 * b + idx) width) := by
  obtain ⟨lo, d, rfl, h0, h1, h2⟩ := hv
  have hf := rough_field_bound (b := b) (c := c) hl
  have ht := tab_bounds (2 * b + idx) (2 * b + idx + width)
  have hle := tabLo_le_tabHi (show 2 * b + idx < 2 * b + idx + width by omega)
  have hlt := tabHi_lt (show 0 < 2 * b + idx + width by omega)
    (le_trans (Nat.mul_le_mul_left 3 (by omega)) hu)
  have hn := ccount_le c b idx width
  unfold tabEntry
  set n := ccount c b idx width
  set l := tabLo scaledLog (2 * b + idx)
  set h := tabHi scaledLog (2 * b + idx + width)
  refine ⟨lo + n * l, d + n * (h - l), by ring, ?_, ?_, ?_⟩
  · have h3 : n * (h - l) ≤ width * 33554432 := Nat.mul_le_mul hn (by omega)
    calc d + n * (h - l) ≤ 33554432 * (2 * b + idx) + width * 33554432 := Nat.add_le_add h0 h3
      _ = 33554432 * (2 * b + idx + width) := by ring
  · have a1 : ((n * l : ℕ) : ℝ) * 2 ^ 28 ≤ ((n * (scaledLog (3 * (2 * b + idx) + 1)).1 : ℕ) : ℝ) := by
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg n)
    have a2 := a1.trans hf.1
    norm_num only [logScale, Nat.cast_pow, Nat.cast_ofNat] at a2
    push_cast at a2 ⊢
    linarith
  · have a1 : ((n * (scaledLog (3 * (2 * b + idx + width))).2 : ℕ) : ℝ) ≤ ((n * h : ℕ) : ℝ) * 2 ^ 28 := by
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg n)
    have a2 := hf.2.trans a1
    norm_num only [logScale, Nat.cast_pow, Nat.cast_ofNat] at a2
    push_cast [Nat.cast_sub hle] at a2 ⊢
    linarith


/-! The block machine. -/

def fieldOf (surv W k : ℕ) : ℕ := (surv >>> (W * k)) &&& (2 ^ W - 1)

noncomputable def countPack (S F W : ℕ) : ℕ := packN (fun c => clsCount c S F W) 50

noncomputable def fieldsFold (surv S0 W : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, P => P
  | n + 1, k, P =>
    Wheel.forceNat (fieldOf surv W k) fun F =>
      Wheel.forceNat (P + countPack (S0 + W * k) F W * tabEntry fastLog (S0 + W * k) W) fun P' =>
        fieldsFold surv S0 W n (k + 1) P'

def bandOK (R ctr v : ℕ) : Bool :=
  Nat.ble (ctr * 4096 * 2 ^ 20) (Nat.mod v (2 ^ 60) + R * 2 ^ 20) &&
    Nat.ble (Nat.mod v (2 ^ 60) + v / 2 ^ 60) ((ctr * 4096 + R) * 2 ^ 20)

def firstKnot : ℕ := 10172
def lastKnot : ℕ := 11445

def clsBand (c : ℕ) : ℕ := 2100 + 72000 / clsPhi c

def bandsOK (ctr : ℕ → ℕ → ℕ) (i P : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => if bandOK (clsBand c) (ctr i c) (lane P c) then bandsOK ctr i P c else false

def knotTest (ctr : ℕ → ℕ → ℕ) (i P : ℕ) : Bool :=
  if Nat.ble firstKnot i && Nat.ble i lastKnot then bandsOK ctr i P 50 else true

noncomputable def segWalk (ctr : ℕ → ℕ → ℕ) (surv W m t : ℕ) : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, P, k => k P
  | n + 1, s, P, k =>
    Wheel.forceNat (fieldsFold surv (2 * (1048576 * t)) W m (m * s) P) fun P' =>
      if knotTest ctr (8 * t + s + 1) P' then segWalk ctr surv W m t n (s + 1) P' k else false

def widthOf (t : ℕ) : ℕ :=
  if Nat.beq t 0 then 4096 else if Nat.blt t 20 then 16384 else if Nat.blt t 160 then 65536 else if Nat.blt t 600 then 131072 else 262144

noncomputable def blockLoop (ctr : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, P, k => k P
  | n + 1, t, P, k =>
    Wheel.forceNat (survivorMask (1048576 * t) blockLen) fun surv =>
      segWalk ctr surv (widthOf t) (262144 / widthOf t) t 8 0 P fun P' =>
        blockLoop ctr n (t + 1) P' k

/-! Soundness. -/

def StateAt (J P : ℕ) : Prop := ∃ f : ℕ → ℕ, P = packN f 50 ∧ ∀ c < 50, Holds c J (f c)

theorem fieldsFold_sound (tableOK : LogTableOK) {b W N : ℕ}
    (hW : 0 < W) (hWN : W * N = blockLen) (hW2 : W ≤ 262144) (hu : 3 * (2 * b + blockLen) ≤ upper) :
    ∀ n k P, k + n ≤ N → StateAt (2 * b + W * k) P →
      StateAt (2 * b + W * (k + n)) (fieldsFold (survivorMask b blockLen) (2 * b) W n k P) := by
  have hf : fastLog = scaledLog := funext (fastLog_eq tableOK)
  intro n
  induction n with
  | zero => intro k P _ hP; simpa [fieldsFold] using hP
  | succ n ih =>
    intro k P hk hP
    have hk1 : W * k + W ≤ blockLen := by
      rw [← hWN, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    rw [fieldsFold, Wheel.forceNat_eq, Wheel.forceNat_eq, show k + (n + 1) = (k + 1) + n by omega, hf]
    apply ih (k + 1) _ (by omega)
    obtain ⟨f, hPf, hfc⟩ := hP
    unfold countPack
    rw [hPf, packN_add_mul]
    refine ⟨_, rfl, fun c hc => ?_⟩
    have hF : fieldOf (survivorMask b blockLen) W k < 2 ^ W := by
      unfold fieldOf
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by positivity)
    have hbit : ∀ j < W, (fieldOf (survivorMask b blockLen) W k).testBit j =
        (survivorMask b blockLen).testBit (W * k + j) := by
      intro j hj
      unfold fieldOf
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simp [hj]
    rw [clsCount_eq hc hW2 hF hbit]
    have e : 2 * b + W * (k + 1) = 2 * b + W * k + W := by ring
    rw [e]
    exact holds_step (b := b) (idx := W * k) (width := W) hW hk1 hu (hfc c hc)

theorem roughIndex_bounds (q a : ℕ) {j J : ℕ} (hj : j < J) (hu : 3 * J ≤ upper) :
    0 ≤ roughIndex q a j ∧ roughIndex q a j ≤ 23 := by
  unfold roughIndex roughWeight
  have h1 : 0 < Wheel.val6 0 j := by unfold Wheel.val6; omega
  have h2 : Wheel.val6 0 j ≤ upper := by unfold Wheel.val6; omega
  have h3 := log_upper h1 h2
  have h4 : 0 ≤ Real.log (Wheel.val6 0 j : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
  dsimp only
  split_ifs <;> constructor <;> first | assumption | norm_num

theorem roughPrefix_le (q a : ℕ) {J : ℕ} (hu : 3 * J ≤ upper) : roughPrefix q a J ≤ J * 23 := by
  unfold roughPrefix
  calc _ ≤ ∑ _j ∈ Finset.range J, (23 : ℝ) :=
        Finset.sum_le_sum fun j hj => (roughIndex_bounds q a (Finset.mem_range.mp hj) hu).2
    _ = _ := by simp

theorem holds_lo {c J lo : ℕ} (hu : 3 * J ≤ upper)
    (h1 : (lo : ℝ) ≤ 2 ^ 20 * roughPrefix (clsQ c) (clsA c) J) : lo < 1152921504606846976 := by
  have h3 := roughPrefix_le (clsQ c) (clsA c) hu
  have h4 : (J : ℝ) ≤ 3001024512 := by
    have : J ≤ 3001024512 := by unfold upper at hu; omega
    exact_mod_cast this
  have h7 : roughPrefix (clsQ c) (clsA c) J ≤ 3001024512 * 23 := by linarith
  have h8 : (2 : ℝ) ^ 20 = 1048576 := by norm_num
  rw [h8] at h1
  have h5 : (lo : ℝ) < 1152921504606846976 := by linarith
  exact_mod_cast h5

theorem holds_lt {c J v : ℕ} (hu : 3 * J ≤ upper) (hv : Holds c J v) : v < 2 ^ 128 := by
  obtain ⟨lo, d, rfl, h0, h1, _⟩ := hv
  have h2 := holds_lo hu h1
  have h3 : J ≤ 3001024512 := by unfold upper at hu; omega
  have h4 : d ≤ 33554432 * 3001024512 := h0.trans (Nat.mul_le_mul_left _ h3)
  have h5 : d * 2 ^ 60 ≤ 33554432 * 3001024512 * 2 ^ 60 := Nat.mul_le_mul_right _ h4
  have h6 : 1152921504606846976 + 33554432 * 3001024512 * 2 ^ 60 < 2 ^ 128 := by norm_num
  omega

theorem holds_decode {c J v : ℕ} (hu : 3 * J ≤ upper) (hv : Holds c J v) :
    ((v % 2 ^ 60 : ℕ) : ℝ) ≤ 2 ^ 20 * roughPrefix (clsQ c) (clsA c) J ∧
    2 ^ 20 * roughPrefix (clsQ c) (clsA c) J ≤ ((v % 2 ^ 60 + v / 2 ^ 60 : ℕ) : ℝ) := by
  obtain ⟨lo, d, rfl, _, h1, h2⟩ := hv
  have h60 : 2 ^ 60 = 1152921504606846976 := by norm_num
  have h6 : lo < 2 ^ 60 := by rw [h60]; exact holds_lo hu h1
  have e1 : (lo + d * 2 ^ 60) % 2 ^ 60 = lo := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h6]
  have e2 : (lo + d * 2 ^ 60) / 2 ^ 60 = d := by
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h6, zero_add]
  rw [e1, e2]
  exact ⟨h1, by rw [Nat.cast_add]; exact h2⟩

/-- The statement which is proved at every knot. -/
def RoughAt (ctr : ℕ → ℕ → ℕ) (c i : ℕ) : Prop :=
  |roughPrefix (clsQ c) (clsA c) (262144 * i) - (ctr i c : ℝ) * 4096| ≤ (clsBand c : ℝ)

theorem bandOK_sound {ctr : ℕ → ℕ → ℕ} {c i v : ℕ} (hu : 3 * (262144 * i) ≤ upper)
    (hv : Holds c (262144 * i) v) (h : bandOK (clsBand c) (ctr i c) v = true) : RoughAt ctr c i := by
  have hmod : Nat.mod v (2 ^ 60) = v % 2 ^ 60 := rfl
  simp only [bandOK, hmod, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨d1, d2⟩ := holds_decode hu hv
  unfold RoughAt
  generalize clsBand c = R at h ⊢
  have e1 : ((ctr i c * 4096 * 2 ^ 20 : ℕ) : ℝ) ≤ ((v % 2 ^ 60 + R * 2 ^ 20 : ℕ) : ℝ) := by exact_mod_cast h.1
  have e2 : ((v % 2 ^ 60 + v / 2 ^ 60 : ℕ) : ℝ) ≤ (((ctr i c * 4096 + R) * 2 ^ 20 : ℕ) : ℝ) := by exact_mod_cast h.2
  generalize hA : v % 2 ^ 60 = A at e1 e2 d1 d2
  generalize hD : v / 2 ^ 60 = D at e1 e2 d1 d2
  push_cast at e1 e2 d1 d2
  rw [abs_le]
  constructor <;> linarith

theorem bandsOK_sound {ctr : ℕ → ℕ → ℕ} {i P : ℕ} (hu : 3 * (262144 * i) ≤ upper)
    (hP : StateAt (262144 * i) P) : ∀ n ≤ 50, bandsOK ctr i P n = true → ∀ c < n, RoughAt ctr c i := by
  obtain ⟨f, hPf, hf⟩ := hP
  rw [hPf]
  have hl := lane_packN f 50 (fun c hc => holds_lt hu (hf c hc))
  intro n
  induction n with
  | zero => intro _ _ c hc; omega
  | succ n ih =>
    intro hn h c hc
    rw [bandsOK] at h
    by_cases hb : bandOK (clsBand n) (ctr i n) (lane (packN f 50) n) = true
    · rw [ite_eq_left hb] at h
      by_cases he : c = n
      · subst he
        rw [hl c (by omega)] at hb
        exact bandOK_sound hu (hf c (by omega)) hb
      · exact ih (by omega) h c (by omega)
    · rw [ite_eq_right hb] at h; exact absurd h (by decide)

theorem segWalk_sound (tableOK : LogTableOK) {ctr : ℕ → ℕ → ℕ} {t W m : ℕ}
    (hW : 0 < W) (hWm : W * m = 262144) (hu : 3 * (2 * (1048576 * t) + blockLen) ≤ upper) (k : ℕ → Bool) :
    ∀ n s P, s + n = 8 → StateAt (2 * (1048576 * t) + 262144 * s) P →
      segWalk ctr (survivorMask (1048576 * t) blockLen) W m t n s P k = true →
      (∀ c < 50, ∀ i, 8 * t + s < i → i ≤ 8 * t + 8 → firstKnot ≤ i → i ≤ lastKnot → RoughAt ctr c i) ∧
      ∃ P', StateAt (2 * (1048576 * t) + blockLen) P' ∧ k P' = true := by
  have hW2 : W ≤ 262144 := by
    rw [← hWm]; apply Nat.le_mul_of_pos_right
    by_contra h0
    have : m = 0 := by omega
    rw [this] at hWm; omega
  have hWN : W * (m * 8) = blockLen := by rw [← Nat.mul_assoc, hWm]; rfl
  have hbl : blockLen = 2097152 := rfl
  intro n
  induction n with
  | zero =>
    intro s P hs hP h
    have : s = 8 := by omega
    subst this
    exact ⟨fun c _ i h1 h2 => by omega, P, hP, h⟩
  | succ n ih =>
    intro s P hs hP h
    rw [segWalk, Wheel.forceNat_eq] at h
    have hstep := fieldsFold_sound tableOK hW hWN hW2 hu m (m * s) P
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega))
      (by rw [← Nat.mul_assoc W m s, hWm]; exact hP)
    rw [← Nat.mul_succ, ← Nat.mul_assoc W m _, hWm] at hstep
    generalize fieldsFold (survivorMask (1048576 * t) blockLen) (2 * (1048576 * t)) W m (m * s) P = P' at h hstep
    by_cases hk : knotTest ctr (8 * t + s + 1) P' = true
    · rw [ite_eq_left hk] at h
      obtain ⟨r1, r2⟩ := ih (s + 1) P' (by omega) hstep h
      refine ⟨fun c hc i h1 h2 h3 h4 => ?_, r2⟩
      by_cases hi : i = 8 * t + s + 1
      · subst hi
        have e : 2 * (1048576 * t) + 262144 * (s + 1) = 262144 * (8 * t + s + 1) := by ring
        rw [e] at hstep
        have hb : bandsOK ctr (8 * t + s + 1) P' 50 = true := by
          unfold knotTest at hk
          rw [ite_eq_left (by simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨h3, h4⟩)] at hk
          exact hk
        refine bandsOK_sound ?_ hstep 50 le_rfl hb c hc
        rw [hbl] at hu
        calc 3 * (262144 * (8 * t + s + 1)) ≤ 3 * (2 * (1048576 * t) + 2097152) := by clear * - hs; omega
          _ ≤ upper := hu
      · exact r1 c hc i (by omega) h2 h3 h4
    · rw [ite_eq_right hk] at h; exact absurd h (by decide)

theorem width_facts (t : ℕ) : 0 < widthOf t ∧ widthOf t * (262144 / widthOf t) = 262144 := by
  unfold widthOf
  split_ifs <;> decide

theorem blockLoop_sound (tableOK : LogTableOK) {ctr : ℕ → ℕ → ℕ} (k : ℕ → Bool) :
    ∀ n t P, t + n ≤ 1431 → StateAt (2097152 * t) P → blockLoop ctr n t P k = true →
      (∀ c < 50, ∀ i, 8 * t < i → i ≤ 8 * (t + n) → firstKnot ≤ i → i ≤ lastKnot → RoughAt ctr c i) ∧
      ∃ P', StateAt (2097152 * (t + n)) P' ∧ k P' = true := by
  intro n
  induction n with
  | zero => intro t P _ hP h; exact ⟨fun c _ i h1 h2 => by omega, P, hP, h⟩
  | succ n ih =>
    intro t P ht hP h
    rw [blockLoop, Wheel.forceNat_eq] at h
    obtain ⟨w1, w2⟩ := width_facts t
    have hu : 3 * (2 * (1048576 * t) + blockLen) ≤ upper := by
      have hbl : blockLen = 2097152 := rfl
      rw [hbl]; unfold upper; omega
    obtain ⟨r1, P', hP', hk⟩ := segWalk_sound tableOK w1 w2 hu _ 8 0 P rfl
      (by rw [show 2 * (1048576 * t) + 262144 * 0 = 2097152 * t by ring]; exact hP) h
    have e : 2 * (1048576 * t) + blockLen = 2097152 * (t + 1) := by
      have hbl : blockLen = 2097152 := rfl
      rw [hbl]; ring
    rw [e] at hP'
    obtain ⟨s1, s2⟩ := ih (t + 1) P' (by omega) hP' hk
    rw [show t + (n + 1) = t + 1 + n by omega]
    refine ⟨fun c hc i h1 h2 h3 h4 => ?_, s2⟩
    by_cases hi : i ≤ 8 * (t + 1)
    · exact r1 c hc i (by omega) (by omega) h3 h4
    · exact s1 c hc i (by omega) h2 h3 h4


/-! Histograms of the large primes, as packed integers. -/

theorem prime_mod_coprime (q : ℕ) {p : ℕ} (hp : p.Prime) (hy : cutoff < p)
    (hq : 2 ≤ q) (hq8 : q ≤ 2500) : (p % q).Coprime q := by
  have hc : p.Coprime q := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have h1 := Nat.le_of_dvd (by omega) hd
    have h2 : 2500 < p := hy
    omega
  unfold Nat.Coprime at hc ⊢
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact hc

noncomputable def histogramAt (q a : ℕ) : ℕ := packed (primeBoxAt pairMax q a) digitBase degree

/-- An encoded span: the origin in the low 32 bits, the digits above. -/
def spanVal (x : ℕ) : ℕ := (x >>> 32) * digitBase ^ (x % 4294967296)

noncomputable def mergeSpan (x y : ℕ) : ℕ :=
  if Nat.beq x 0 then y else if Nat.beq y 0 then x else
    if Nat.ble (Nat.mod x 4294967296) (Nat.mod y 4294967296) then
      ((x >>> 32) + ((y >>> 32) <<< (64 * (Nat.mod y 4294967296 - Nat.mod x 4294967296)))) <<< 32 +
        Nat.mod x 4294967296
    else
      ((y >>> 32) + ((x >>> 32) <<< (64 * (Nat.mod x 4294967296 - Nat.mod y 4294967296)))) <<< 32 +
        Nat.mod y 4294967296

theorem spanVal_enc {d o : ℕ} (ho : o < 4294967296) : spanVal (d <<< 32 + o) = d * digitBase ^ o := by
  unfold spanVal
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt ho, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho]

theorem digitBase_pow_shift (x k : ℕ) : x <<< (64 * k) = x * digitBase ^ k := by
  rw [Nat.shiftLeft_eq, pow_mul]; rfl

theorem mergeSpan_val (x y : ℕ) : spanVal (mergeSpan x y) = spanVal x + spanVal y := by
  have h0 : spanVal 0 = 0 := by simp [spanVal]
  have hm (z : ℕ) : Nat.mod z 4294967296 = z % 4294967296 := rfl
  have hl (z : ℕ) : z % 4294967296 < 4294967296 := Nat.mod_lt _ (by norm_num)
  unfold mergeSpan
  by_cases hx : Nat.beq x 0 = true
  · rw [ite_eq_left hx, Nat.eq_of_beq_eq_true hx, h0, zero_add]
  · rw [ite_eq_right hx]
    by_cases hy : Nat.beq y 0 = true
    · rw [ite_eq_left hy, Nat.eq_of_beq_eq_true hy, h0, add_zero]
    · rw [ite_eq_right hy]
      simp only [hm]
      by_cases hle : Nat.ble (x % 4294967296) (y % 4294967296) = true
      · rw [ite_eq_left hle, spanVal_enc (hl x), digitBase_pow_shift]
        have h1 := Nat.le_of_ble_eq_true hle
        unfold spanVal
        rw [add_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel h1]
      · rw [ite_eq_right hle, spanVal_enc (hl y), digitBase_pow_shift]
        have h1 : y % 4294967296 ≤ x % 4294967296 := by
          rw [Nat.ble_eq] at hle; omega
        unfold spanVal
        rw [add_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel h1, add_comm]

theorem degree_lt {p : ℕ} (hy : cutoff < p) (hu : p ≤ pairMax) : degree p < 1048576 := by
  have h := (degreeBounds hy (hu.trans (by decide : pairMax ≤ upper))).1
  have hlog := log_pairMax (by omega : 0 < p) hu
  norm_num only [stride, offset, logScale, Nat.cast_ofNat] at h
  have : (degree p : ℝ) < 1048576 := by linarith
  exact_mod_cast this

/-- The wheel positions of the large primes: positions `1, ..., 1200409`. -/
def rangeMask : ℕ := 2 ^ 1200410 - 2

theorem rangeMask_bit (j : ℕ) : rangeMask.testBit j = true ↔ 1 ≤ j ∧ j < 1200410 := by
  have e : rangeMask = (2 ^ 1200409 - 1) <<< 1 := by
    unfold rangeMask
    rw [Nat.shiftLeft_eq, pow_one, Nat.sub_mul, one_mul, show (1200410 : ℕ) = 1200409 + 1 by rfl, pow_succ]
  rw [e, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_iff,
    decide_eq_true_iff]
  omega

/-! Joint histograms of the large primes. -/

theorem boolRec_eq {α : Sort*} (x y : α) (b : Bool) : (Bool.rec x y b : α) = if b = true then y else x := by
  cases b <;> rfl


/-- A vector of 64-bit words. -/
noncomputable def vec (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (nat_lit 0)
    (fun k ih => Wheel.forceNat (Nat.add ih (Nat.shiftLeft (f k) (Nat.mul (nat_lit 64) k))) fun x => x) n

def posE (i : ℕ) : ℕ := 3 * i + 1 + i % 2

/-- The tags of the primes: one small field for every class. -/
noncomputable def tagOf (ch : ℕ → ℕ) (w : ℕ) (n : ℕ) (p : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun k ih => ih + if Nat.beq (p % clsQ (ch k)) (clsA (ch k)) = true then 2 ^ (w * k) else 0) n

/-- The contribution of one position of a word. -/
noncomputable def termOf (D A o i : ℕ) : ℕ :=
  Nat.shiftLeft (Nat.land (Nat.shiftRight A (Nat.mul (nat_lit 64) i)) (nat_lit 18446744073709551615))
    (Nat.mul (nat_lit 64) (Nat.sub (Nat.div (Nat.land (Nat.shiftRight D (Nat.mul (nat_lit 64) i))
      (nat_lit 18446744073709551615)) (nat_lit 4294967296)) o))

noncomputable def wordTotal (D A o bits : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 64, if bits.testBit i = true then termOf D A o i else 0

def bitTable : ℕ := 0x218868f01f892dc5a234e5595fbabc9d6fd27fd52e8b58e980805bf7b19cd47aa73cf9128d004d984e9ed03035e83c29c1000

noncomputable def collect (D A n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun o bits acc => acc + wordTotal D A o bits)
    (fun _ ih o bits acc =>
      Bool.rec (motive := fun _ => ℕ)
        (Wheel.forceNat (Nat.land bits (Nat.sub (nat_lit 18446744073709551616) bits)) fun t =>
          Wheel.forceNat (Nat.land (Nat.shiftRight bitTable (Nat.mul (nat_lit 6) (Nat.mod t (nat_lit 67)))) (nat_lit 63)) fun i =>
          Bool.rec (motive := fun _ => ℕ) (acc + wordTotal D A o bits)
            (Wheel.forceNat (Nat.add acc (termOf D A o i)) fun a =>
              Wheel.forceNat (Nat.xor bits t) fun b => ih o b a)
            (Nat.beq (Nat.shiftLeft (nat_lit 1) i) t))
        acc (Nat.beq bits (nat_lit 0))) n

/-- The degrees of one word. -/
noncomputable def degVec (V0 V1 V2 V3 l p0 : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub l (nat_lit 790000000)) V0)
    (Nat.mul (Nat.div (nat_lit 281474976710656) p0) V1))
    (Nat.mul (Nat.div (nat_lit 281474976710656) (Nat.mul (nat_lit 3) (Nat.pow p0 (nat_lit 3)))) V3))
    (Nat.mul (Nat.div (nat_lit 281474976710656) (Nat.mul (nat_lit 2) (Nat.pow p0 (nat_lit 2)))) V2)

noncomputable def wordSpan (V0 V1 V2 V3 U P L w bits : ℕ) : ℕ :=
  Wheel.forceNat (Nat.mul (Nat.mul (nat_lit 3) L) w) fun p0 =>
  Wheel.forceNat (fastLog p0).1 fun l =>
    Wheel.forceNat (Nat.div (Nat.sub l (nat_lit 790000000)) (nat_lit 4294967296)) fun o' =>
    Wheel.forceNat (Bool.rec (motive := fun _ => ℕ) offset o' (Nat.ble offset o')) fun o =>
    Wheel.forceNat (degVec V0 V1 V2 V3 l p0) fun D =>
    Wheel.forceNat (Nat.land (Nat.shiftRight U (Nat.mul (nat_lit 64) (Nat.mod (Nat.mul L w) P)))
      (Nat.mul V0 (nat_lit 18446744073709551615))) fun A =>
      Nat.add (Nat.shiftLeft (collect D A L o bits (nat_lit 0)) (nat_lit 32)) (Nat.sub o offset)

noncomputable def tree (leaf : ℕ → ℕ → ℕ) (L d : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun w bits =>
      Bool.rec (motive := fun _ => ℕ) (leaf w bits) (nat_lit 0) (Nat.beq bits (nat_lit 0)))
    (fun d ih w bits =>
      Bool.rec (motive := fun _ => ℕ)
        (Wheel.forceNat (Nat.land bits (Nat.sub (Nat.shiftLeft (nat_lit 1) (Nat.mul L (Nat.pow (nat_lit 2) d))) (nat_lit 1))) fun b0 =>
          Wheel.forceNat (ih w b0) fun x =>
          Wheel.forceNat (Nat.add w (Nat.pow (nat_lit 2) d)) fun w' =>
          Wheel.forceNat (Nat.shiftRight bits (Nat.mul L (Nat.pow (nat_lit 2) d))) fun b' =>
          Wheel.forceNat (ih w' b') fun y => mergeSpan x y)
        (nat_lit 0) (Nat.beq bits (nat_lit 0))) d

noncomputable def primeBits : ℕ := survivorMask 0 blockLen &&& rangeMask

/-- One round of the parallel compaction. -/
noncomputable def rounds (V0 : ℕ) (n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ X _ => X)
    (fun _ ih b X M =>
      Wheel.forceNat (Nat.mul (Nat.land (Nat.shiftRight M b) V0) (nat_lit 18446744073709551615)) fun K =>
      Wheel.forceNat (Nat.land X K) fun XK =>
      Wheel.forceNat (Nat.land M K) fun MK =>
      Wheel.forceNat (Nat.mul (nat_lit 64) (Nat.pow (nat_lit 2) b)) fun s =>
      Wheel.forceNat (Nat.add (Nat.xor X XK) (Nat.shiftRight XK s)) fun X' =>
      Wheel.forceNat (Nat.lor (Nat.xor M MK) (Nat.shiftRight MK s)) fun M' =>
      Wheel.forceNat (Nat.add b (nat_lit 1)) fun b' => ih b' X' M') n

noncomputable def spread (bits : ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (nat_lit 0)
    (fun k ih => Wheel.forceNat (Nat.add ih (Nat.shiftLeft
      (Nat.land (Nat.shiftRight bits (Nat.mul (nat_lit 64) k)) (nat_lit 18446744073709551615))
      (Nat.mul (nat_lit 4096) k))) fun x => x) n

noncomputable def blockX (V0 V1 V2 V3 VI PK CK HM O64 U P w bits D : ℕ) : ℕ :=
  Wheel.forceNat (Nat.land (Nat.shiftRight D (nat_lit 32)) (Nat.mul V0 (nat_lit 4294967295))) fun Q =>
  Wheel.forceNat (Nat.land Q (nat_lit 18446744073709551615)) fun o =>
  Wheel.forceNat (Nat.sub (Nat.add VI (Nat.mul o V0)) Q) fun M =>
  Wheel.forceNat (spread bits 32) fun W =>
  Wheel.forceNat (Nat.shiftRight (Nat.land (Nat.add (Nat.land (Nat.mul W O64) PK) CK) HM) (nat_lit 63)) fun B =>
  Wheel.forceNat (Nat.land (Nat.mul B (nat_lit 18446744073709551615))
    (Nat.shiftRight U (Nat.mul (nat_lit 64) (Nat.mod (Nat.mul (nat_lit 2048) w) P)))) fun X =>
  Wheel.forceNat (rounds V0 11 (nat_lit 0) X M) fun Y =>
  Nat.add (Nat.shiftLeft Y (nat_lit 32)) (Nat.sub o offset)

noncomputable def degVec20 (V0 V1 V2 V3 l p0 : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub l (nat_lit 790000000)) V0)
    (Nat.mul (Nat.div (nat_lit 281474976710656) p0) V1))
    (Nat.mul (Nat.div (nat_lit 295147905179352825856) (Nat.mul (nat_lit 3) (Nat.pow p0 (nat_lit 3)))) V3))
    (Nat.mul (Nat.div (nat_lit 281474976710656) (Nat.mul (nat_lit 2) (Nat.pow p0 (nat_lit 2)))) V2)

noncomputable def blockSpan (V0 V1 V2 V3 VI PK CK HM O64 U P w bits : ℕ) : ℕ :=
  Wheel.forceNat (Nat.mul (nat_lit 6144) w) fun p0 =>
  Wheel.forceNat (fastLog p0).1 fun l =>
  Wheel.forceNat (degVec20 V0 V1 V2 V3 l p0) fun D =>
  blockX V0 V1 V2 V3 VI PK CK HM O64 U P w bits D

noncomputable def lowTree (L d U P s : ℕ) : ℕ :=
  Wheel.forceNat (vec (fun _ => 1) L) fun V0 =>
  Wheel.forceNat (vec posE L) fun V1 =>
  Wheel.forceNat (vec (fun i => posE i ^ 2) L) fun V2 =>
  Wheel.forceNat (vec (fun i => posE i ^ 3) L) fun V3 =>
  tree (wordSpan V0 V1 V2 V3 U P L) L d 0 s

noncomputable def lowPart (U P s : ℕ) : ℕ :=
  Wheel.forceNat (s &&& (2 ^ 4096 - 1)) fun s1 =>
  Wheel.forceNat ((s &&& (2 ^ 90112 - 1)) >>> 4096 <<< 4096) fun s2 =>
  Wheel.forceNat (lowTree 32 7 U P s1) fun x =>
  Wheel.forceNat (lowTree 64 11 U P s2) fun y =>
  mergeSpan x y

noncomputable def highPart (U P s : ℕ) : ℕ :=
  Wheel.forceNat (vec (fun _ => 1) 2048) fun V0 =>
  Wheel.forceNat (vec posE 2048) fun V1 =>
  Wheel.forceNat (vec (fun i => posE i ^ 2) 2048) fun V2 =>
  Wheel.forceNat (vec (fun i => posE i ^ 3 / 2 ^ 20) 2048) fun V3 =>
  Wheel.forceNat (vec (fun i => i) 2048) fun VI =>
  Wheel.forceNat (vec (fun i => 2 ^ (i % 64)) 2048) fun PK =>
  Wheel.forceNat (vec (fun i => 2 ^ 63 - 2 ^ (i % 64)) 2048) fun CK =>
  Wheel.forceNat (V0 * 9223372036854775808) fun HM =>
  Wheel.forceNat (vec (fun _ => 1) 64) fun O64 =>
  Wheel.forceNat (s >>> 90112 <<< 90112) fun s3 =>
  tree (blockSpan V0 V1 V2 V3 VI PK CK HM O64 U P) 2048 10 0 s3

/-- Words of 32 positions first, then words of 64 positions, then blocks of 2048 positions. -/
noncomputable def joint (tg : ℕ → ℕ) (P : ℕ) : ℕ :=
  Wheel.forceNat primeBits fun s =>
  Wheel.forceNat (vec (fun j => tg (Wheel.val6 0 j)) P) fun U0 =>
  Wheel.forceNat (Wheel.repK 4 U0 (64 * P)) fun U =>
  Wheel.forceNat (lowPart U P s) fun x =>
  Wheel.forceNat (highPart U P s) fun y =>
  Wheel.forceNat (mergeSpan x y) fun z => (z >>> 32) <<< (64 * Nat.mod z 4294967296)

/-! Vectors of 64-bit words. -/

def V (g : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, g i * 2 ^ (64 * i)

theorem V_succ (g : ℕ → ℕ) (n : ℕ) : V g (n + 1) = V g n + g n * 2 ^ (64 * n) := Finset.sum_range_succ _ _

theorem V_congr {g h : ℕ → ℕ} {n : ℕ} (e : ∀ i < n, g i = h i) : V g n = V h n :=
  Finset.sum_congr rfl fun i hi => by rw [e i (Finset.mem_range.mp hi)]

theorem V_mul (g : ℕ → ℕ) (n c : ℕ) : V g n * c = V (fun i => g i * c) n := by
  unfold V; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring

theorem V_add (g h : ℕ → ℕ) (n : ℕ) : V g n + V h n = V (fun i => g i + h i) n := by
  unfold V; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

theorem V_sub {g h : ℕ → ℕ} {n : ℕ} (hle : ∀ i < n, h i ≤ g i) : V g n - V h n = V (fun i => g i - h i) n := by
  have e : V (fun i => g i - h i) n + V h n = V g n := by
    rw [V_add]; exact V_congr fun i hi => Nat.sub_add_cancel (hle i hi)
  omega

theorem vec_eq (f : ℕ → ℕ) (n : ℕ) : vec f n = V f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [V_succ, ← ih]
    show Wheel.forceNat (Nat.add (vec f n) (Nat.shiftLeft (f n) (Nat.mul 64 n))) (fun x => x) = _
    rw [Wheel.forceNat_eq]
    show vec f n + f n <<< (64 * n) = _
    rw [Nat.shiftLeft_eq]

theorem V_lt {g : ℕ → ℕ} {n : ℕ} (hg : ∀ i < n, g i < 2 ^ 64) : V g n < 2 ^ (64 * n) := by
  induction n with
  | zero => simp [V]
  | succ n ih =>
    rw [V_succ]
    have h1 := ih fun i hi => hg i (by omega)
    have h2 := hg n (by omega)
    have h3 : 2 ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by rw [← pow_add]; congr 1; ring
    rw [h3]
    calc V g n + g n * 2 ^ (64 * n) < 2 ^ (64 * n) + g n * 2 ^ (64 * n) := Nat.add_lt_add_right h1 _
      _ = (g n + 1) * 2 ^ (64 * n) := by ring
      _ ≤ 2 ^ 64 * 2 ^ (64 * n) := Nat.mul_le_mul_right _ h2

theorem fld_V {g : ℕ → ℕ} {n : ℕ} (hg : ∀ i < n, g i < 2 ^ 64) (k : ℕ) :
    Wheel.fld 64 (V g n) k = if k < n then g k else 0 := by
  induction n with
  | zero => simp [V, Wheel.fld]
  | succ n ih =>
    have hlt := V_lt fun i (hi : i < n) => hg i (by omega)
    have ih' := ih fun i hi => hg i (by omega)
    have hn := hg n (by omega)
    rw [V_succ]
    unfold Wheel.fld at ih' ⊢
    rw [Nat.shiftRight_eq_div_pow] at ih' ⊢
    rcases lt_trichotomy k n with h | h | h
    · rw [ite_eq_left h] at ih'
      rw [ite_eq_left (by omega)]
      obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
      have e : g (k + 1 + d) * 2 ^ (64 * (k + 1 + d)) = 2 ^ (64 * k) * (2 ^ 64 * (g (k + 1 + d) * 2 ^ (64 * d))) := by
        rw [show 64 * (k + 1 + d) = 64 * k + (64 + 64 * d) by ring, pow_add, pow_add]; ring
      rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left, ih']
    · subst h
      rw [ite_eq_left (by omega), Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add,
        Nat.mod_eq_of_lt hn]
    · rw [ite_eq_right (by omega), Nat.div_eq_of_lt, Nat.zero_mod]
      calc V g n + g n * 2 ^ (64 * n) = V g (n + 1) := (V_succ g n).symm
        _ < 2 ^ (64 * (n + 1)) := V_lt hg
        _ ≤ 2 ^ (64 * k) := Nat.pow_le_pow_right (by decide) (by omega)

theorem eq_of_fld {a b : ℕ} (h : ∀ i, Wheel.fld 64 a i = Wheel.fld 64 b i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 := congrArg (fun x => x.testBit (i % 64)) (h (i / 64))
  simp only [Wheel.testBit_fld] at h1
  have h2 : i % 64 < 64 := Nat.mod_lt _ (by decide)
  simpa only [h2, decide_true, Bool.true_and, Nat.div_add_mod] using h1

theorem fld_lt (a i : ℕ) : Wheel.fld 64 a i < 2 ^ 64 := Nat.mod_lt _ (by positivity)

theorem fld_land (a b i : ℕ) : Wheel.fld 64 (a &&& b) i = Wheel.fld 64 a i &&& Wheel.fld 64 b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Wheel.testBit_fld, Wheel.testBit_fld, Wheel.testBit_fld, Nat.testBit_and]
  cases decide (j < 64) <;> simp

theorem fld_lor (a b i : ℕ) : Wheel.fld 64 (a ||| b) i = Wheel.fld 64 a i ||| Wheel.fld 64 b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Wheel.testBit_fld, Wheel.testBit_fld, Wheel.testBit_fld, Nat.testBit_or]
  cases decide (j < 64) <;> simp

theorem fld_xor (a b i : ℕ) : Wheel.fld 64 (a ^^^ b) i = Wheel.fld 64 a i ^^^ Wheel.fld 64 b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Wheel.testBit_fld, Wheel.testBit_fld, Wheel.testBit_fld, Nat.testBit_xor]
  cases decide (j < 64) <;> simp

theorem fld_shr (a s i : ℕ) : Wheel.fld 64 (a >>> (64 * s)) i = Wheel.fld 64 a (i + s) := by
  unfold Wheel.fld
  rw [← Nat.shiftRight_add, ← Nat.mul_add, Nat.add_comm s i]

theorem land_mask (x : ℕ) : x &&& 18446744073709551615 = x % 2 ^ 64 :=
  Nat.and_two_pow_sub_one_eq_mod x 64

theorem fld_mask (a i : ℕ) : (a >>> (64 * i)) &&& 18446744073709551615 = Wheel.fld 64 a i := land_mask _

theorem V_land {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ 64) (Y : ℕ) :
    V f n &&& Y = V (fun i => f i &&& Wheel.fld 64 Y i) n := by
  apply eq_of_fld
  intro i
  rw [fld_land, fld_V hf, fld_V (fun i hi => (Nat.and_le_left).trans_lt (hf i hi))]
  by_cases h : i < n <;> simp [h]

theorem V_eq_fld {a n : ℕ} (h : ∀ i, n ≤ i → Wheel.fld 64 a i = 0) : a = V (fun i => Wheel.fld 64 a i) n := by
  apply eq_of_fld
  intro i
  rw [fld_V (fun i _ => fld_lt a i)]
  by_cases hi : i < n
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi]; exact h i (by omega)

/-! One word. -/

theorem erase_bit {bits j : ℕ} (hj : j < 64) (hb : bits.testBit j = true) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range 64, if bits.testBit i = true then f i else 0) =
      f j + ∑ i ∈ Finset.range 64, if (bits ^^^ 2 ^ j).testBit i = true then f i else 0 := by
  have hpoint (i : ℕ) :
      (if bits.testBit i = true then f i else 0) =
      (if (bits ^^^ 2 ^ j).testBit i = true then f i else 0) + (if i = j then f j else 0) := by
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases he : i = j
    · subst i; simp [hb]
    · simp [he, Ne.symm he]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, add_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_range, if_pos hj]

theorem collect_succ (D A n o bits acc : ℕ) : collect D A (n + 1) o bits acc =
    if Nat.beq bits 0 = true then acc else
      (fun t => (fun i => if Nat.beq (1 <<< i) t = true then
          collect D A n o (bits ^^^ t) (acc + termOf D A o i) else acc + wordTotal D A o bits)
        ((bitTable >>> (6 * (t % 67))) &&& 63)) (bits &&& (18446744073709551616 - bits)) := by
  rw [← boolRec_eq]
  simp only [← boolRec_eq]
  show Bool.rec (motive := fun _ => ℕ)
        (Wheel.forceNat (bits &&& (18446744073709551616 - bits)) fun t =>
          Wheel.forceNat ((bitTable >>> (6 * (Nat.mod t 67))) &&& 63) fun i =>
          Bool.rec (motive := fun _ => ℕ) (acc + wordTotal D A o bits)
            (Wheel.forceNat (acc + (termOf D A o i)) fun a =>
              Wheel.forceNat (bits ^^^ t) fun b => collect D A n o b a)
            (Nat.beq (1 <<< i) t))
        acc (Nat.beq bits 0) = _
  simp only [Wheel.forceNat_eq]
  rfl

theorem collect_val (D A o : ℕ) : ∀ n bits acc,
    collect D A n o bits acc = acc + wordTotal D A o bits := by
  intro n
  induction n with
  | zero => intro bits acc; rfl
  | succ n ih =>
    intro bits acc
    rw [collect_succ]
    by_cases h0 : Nat.beq bits 0 = true
    · rw [ite_eq_left h0, Nat.eq_of_beq_eq_true h0]
      simp [wordTotal]
    · rw [ite_eq_right h0]
      dsimp only
      set t := bits &&& (18446744073709551616 - bits) with ht
      set i := (bitTable >>> (6 * (t % 67))) &&& 63 with hi
      by_cases h1 : Nat.beq (1 <<< i) t = true
      · rw [ite_eq_left h1, ih]
        have h2 := Nat.eq_of_beq_eq_true h1
        rw [Nat.one_shiftLeft] at h2
        have hi64 : i < 64 := by
          have : i ≤ 63 := Nat.and_le_right
          omega
        have hb : bits.testBit i = true := by
          have h3 : t.testBit i = true := by rw [← h2]; exact Nat.testBit_two_pow_self
          rw [ht, Nat.testBit_and, Bool.and_eq_true] at h3
          exact h3.1
        unfold wordTotal
        rw [erase_bit hi64 hb, ← h2]
        omega
      · rw [ite_eq_right h1]

theorem val6_word (L w i : ℕ) (hL : L % 2 = 0) : Wheel.val6 0 (L * w + i) = 3 * L * w + posE i := by
  unfold Wheel.val6 posE
  have h1 : (L * w) % 2 = 0 := by rw [Nat.mul_mod, hL]; simp
  have h2 : 3 * L * w = 3 * (L * w) := by ring
  rw [h2]
  generalize L * w = m at h1
  omega

/-- Lower bound of the logarithm of the base point. -/
theorem base_log {p0 : ℕ} (h0 : 2496 ≤ p0) (hu : p0 ≤ upper) : 281000000000000 ≤ (scaledLog p0).1 := by
  have hl := scaledLogSound (show 0 < p0 by omega)
  have hg := scaledLog_gap hu
  have hlog1 : (1 : ℝ) ≤ Real.log p0 := by
    have : (2496 : ℝ) ≤ p0 := by exact_mod_cast h0
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h1 := hl.2
  have hs : (logScale : ℝ) = 281474976710656 := by norm_num [logScale]
  rw [hs] at h1
  have h2 : ((scaledLog p0).2 : ℝ) ≤ ((scaledLog p0).1 : ℝ) + 4200000 := by exact_mod_cast hg
  have h3 : (281000000000000 : ℝ) ≤ ((scaledLog p0).1 : ℝ) := by linarith
  exact_mod_cast h3

theorem base_log_le {p0 : ℕ} (h0 : 0 < p0) (hu : p0 ≤ upper) : (scaledLog p0).1 ≤ 281474976710656 * 23 := by
  have hl := (scaledLogSound h0).1
  have h3 := log_upper h0 hu
  have hs : (logScale : ℝ) = 281474976710656 := by norm_num [logScale]
  rw [hs] at hl
  have : ((scaledLog p0).1 : ℝ) ≤ 281474976710656 * 23 := by linarith
  exact_mod_cast this

/-- The value of the lane which belongs to the offset `e`. -/
def laneVal (K l p0 e : ℕ) : ℕ :=
  l - 790000000 + e * (281474976710656 / p0) + e ^ 3 / 2 ^ K * (281474976710656 * 2 ^ K / (3 * p0 ^ 3)) -
    e ^ 2 * (281474976710656 / (2 * p0 ^ 2))

theorem quad_le {p0 e : ℕ} (h0 : 2496 ≤ p0) (he : 25 * e ≤ p0) :
    e ^ 2 * (281474976710656 / (2 * p0 ^ 2)) ≤ 281474976710656 / 1250 := by
  rw [Nat.le_div_iff_mul_le (by decide)]
  calc e ^ 2 * (281474976710656 / (2 * p0 ^ 2)) * 1250 = (281474976710656 / (2 * p0 ^ 2)) * (1250 * e ^ 2) := by ring
    _ ≤ (281474976710656 / (2 * p0 ^ 2)) * (2 * p0 ^ 2) := by
        apply Nat.mul_le_mul_left
        have h1 : (25 * e) ^ 2 ≤ p0 ^ 2 := Nat.pow_le_pow_left he 2
        have h2 : (25 * e) ^ 2 = 625 * e ^ 2 := by ring
        omega
    _ ≤ 281474976710656 := Nat.div_mul_le_self _ _

theorem laneVal_lt {K p0 e : ℕ} (h0 : 2496 ≤ p0) (hu : p0 ≤ upper) (he : 25 * e ≤ p0) :
    laneVal K (scaledLog p0).1 p0 e < 2 ^ 53 := by
  have h1 := base_log_le (show 0 < p0 by omega) hu
  have h2 : e * (281474976710656 / p0) ≤ 281474976710656 := by
    calc e * (281474976710656 / p0) ≤ p0 * (281474976710656 / p0) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 281474976710656 := Nat.mul_div_le _ _
  have h3 : e ^ 3 / 2 ^ K * (281474976710656 * 2 ^ K / (3 * p0 ^ 3)) ≤ 281474976710656 := by
    have hp : 0 < 3 * p0 ^ 3 := by positivity
    have a1 : e ^ 3 / 2 ^ K * 2 ^ K ≤ e ^ 3 := Nat.div_mul_le_self _ _
    have a2 : e ^ 3 ≤ p0 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    apply Nat.le_of_mul_le_mul_right _ hp
    calc e ^ 3 / 2 ^ K * (281474976710656 * 2 ^ K / (3 * p0 ^ 3)) * (3 * p0 ^ 3)
        = e ^ 3 / 2 ^ K * ((281474976710656 * 2 ^ K / (3 * p0 ^ 3)) * (3 * p0 ^ 3)) := by ring
      _ ≤ e ^ 3 / 2 ^ K * (281474976710656 * 2 ^ K) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = 281474976710656 * (e ^ 3 / 2 ^ K * 2 ^ K) := by ring
      _ ≤ 281474976710656 * (3 * p0 ^ 3) := Nat.mul_le_mul_left _ (by omega)
  unfold laneVal
  generalize e * (281474976710656 / p0) = a at h2 ⊢
  generalize e ^ 3 / 2 ^ K * (281474976710656 * 2 ^ K / (3 * p0 ^ 3)) = b at h3 ⊢
  generalize e ^ 2 * (281474976710656 / (2 * p0 ^ 2)) = c
  have : (2 : ℕ) ^ 53 = 9007199254740992 := by norm_num
  omega

theorem V_lane (K l p0 n : ℕ)
    (hsub : ∀ i < n, posE i ^ 2 * (281474976710656 / (2 * p0 ^ 2)) ≤ l - 790000000 +
      posE i * (281474976710656 / p0) + posE i ^ 3 / 2 ^ K * (281474976710656 * 2 ^ K / (3 * p0 ^ 3))) :
    (l - 790000000) * V (fun _ => 1) n + (281474976710656 / p0) * V posE n +
      (281474976710656 * 2 ^ K / (3 * p0 ^ 3)) * V (fun i => posE i ^ 3 / 2 ^ K) n -
      (281474976710656 / (2 * p0 ^ 2)) * V (fun i => posE i ^ 2) n =
    V (fun i => laneVal K l p0 (posE i)) n := by
  rw [Nat.mul_comm (l - 790000000), Nat.mul_comm (281474976710656 / p0),
    Nat.mul_comm (281474976710656 * 2 ^ K / (3 * p0 ^ 3)), Nat.mul_comm (281474976710656 / (2 * p0 ^ 2)),
    V_mul, V_mul, V_mul, V_mul, V_add, V_add, V_sub]
  · exact V_congr fun i _ => by unfold laneVal; rw [one_mul]
  · intro i hi
    have := hsub i hi
    rwa [one_mul]

theorem aLog_eq_lane {p p0 e K : ℕ} (h1 : aBase p = p0) (h2 : p = p0 + e) (h3 : aPrec p = K) :
    aLog p = laneVal K (scaledLog p0).1 p0 e := by
  unfold aLog aLogAt laneVal
  rw [h1, h3, h2, Nat.add_sub_cancel_left]
  rfl

theorem degVec_val {p0 n : ℕ} (h0 : 2496 ≤ p0) (hu : p0 ≤ upper) (he : ∀ i < n, 25 * posE i ≤ p0) :
    degVec (V (fun _ => 1) n) (V posE n) (V (fun i => posE i ^ 2) n) (V (fun i => posE i ^ 3) n) (scaledLog p0).1 p0 =
      V (fun i => laneVal 0 (scaledLog p0).1 p0 (posE i)) n := by
  have hb := base_log h0 hu
  have h := V_lane 0 (scaledLog p0).1 p0 n (fun i hi => by
    have := quad_le h0 (he i hi)
    generalize posE i * (281474976710656 / p0) = a
    generalize posE i ^ 3 / 2 ^ 0 * _ = b
    generalize posE i ^ 2 * _ = c at this ⊢
    omega)
  rw [← h]
  simp only [pow_zero, Nat.div_one, Nat.mul_one]
  rfl

theorem degVec20_val {p0 n : ℕ} (h0 : 2496 ≤ p0) (hu : p0 ≤ upper) (he : ∀ i < n, 25 * posE i ≤ p0) :
    degVec20 (V (fun _ => 1) n) (V posE n) (V (fun i => posE i ^ 2) n) (V (fun i => posE i ^ 3 / 2 ^ 20) n)
      (scaledLog p0).1 p0 = V (fun i => laneVal 20 (scaledLog p0).1 p0 (posE i)) n := by
  have hb := base_log h0 hu
  have h := V_lane 20 (scaledLog p0).1 p0 n (fun i hi => by
    have := quad_le h0 (he i hi)
    generalize posE i * (281474976710656 / p0) = a
    generalize posE i ^ 3 / 2 ^ 20 * _ = b
    generalize posE i ^ 2 * _ = c at this ⊢
    omega)
  rw [← h]
  have e : 281474976710656 * 2 ^ 20 = 295147905179352825856 := by norm_num
  rw [e]
  rfl

/-- The packed tags. -/
def TagVec (tg : ℕ → ℕ) (P U : ℕ) : Prop :=
  0 < P ∧ (∀ p, tg p < 2 ^ 53) ∧ (∀ j k, tg (Wheel.val6 0 (j % P + k)) = tg (Wheel.val6 0 (j + k))) ∧
    2048 + P ≤ 16 * P ∧ ∀ j < 16 * P, Wheel.fld 64 U j = tg (Wheel.val6 0 j)

theorem TagVec.lane {tg : ℕ → ℕ} {P U : ℕ} (h : TagVec tg P U) (j i : ℕ) (hi : i < 2048) :
    Wheel.fld 64 (U >>> (64 * (j % P))) i = tg (Wheel.val6 0 (j + i)) := by
  obtain ⟨hP, _, hper, hlen, hU⟩ := h
  have := Nat.mod_lt j hP
  rw [fld_shr, hU _ (by omega), Nat.add_comm i, hper]

def Good (lo hi p : ℕ) : Prop := cutoff < p ∧ p ≤ pairMax ∧ lo ≤ p ∧ p < hi

def LeafOK (tg : ℕ → ℕ) (lo hi L : ℕ) (leaf : ℕ → ℕ → ℕ) : Prop :=
  ∀ w bits, bits < 2 ^ L → bits ≠ 0 →
    (∀ i, bits.testBit i = true → Good lo hi (Wheel.val6 0 (L * w + i))) →
    spanVal (leaf w bits) = ∑ i ∈ Finset.range L,
      if bits.testBit i = true then tg (Wheel.val6 0 (L * w + i)) *
        digitBase ^ degree (Wheel.val6 0 (L * w + i)) else 0

theorem tree_zero (leaf : ℕ → ℕ → ℕ) (L w bits : ℕ) : tree leaf L 0 w bits =
    if Nat.beq bits 0 = true then 0 else leaf w bits := by
  rw [← boolRec_eq]; rfl

theorem tree_succ (leaf : ℕ → ℕ → ℕ) (L d w bits : ℕ) : tree leaf L (d + 1) w bits =
    if Nat.beq bits 0 = true then 0 else
      mergeSpan (tree leaf L d w (bits &&& (1 <<< (L * 2 ^ d) - 1)))
        (tree leaf L d (w + 2 ^ d) (bits >>> (L * 2 ^ d))) := by
  rw [← boolRec_eq]
  show Bool.rec (motive := fun _ => ℕ) (Wheel.forceNat (bits &&& (1 <<< (L * 2 ^ d) - 1)) fun b0 =>
          Wheel.forceNat (tree leaf L d w b0) fun x =>
          Wheel.forceNat (w + 2 ^ d) fun w' =>
          Wheel.forceNat (bits >>> (L * 2 ^ d)) fun b' =>
          Wheel.forceNat (tree leaf L d w' b') fun y => mergeSpan x y)
        0 (Nat.beq bits 0) = _
  simp only [Wheel.forceNat_eq]

theorem tree_val {tg : ℕ → ℕ} {lo hi L : ℕ} {leaf : ℕ → ℕ → ℕ} (hleaf : LeafOK tg lo hi L leaf) :
    ∀ d w bits, bits < 2 ^ (L * 2 ^ d) →
    (∀ i, bits.testBit i = true → Good lo hi (Wheel.val6 0 (L * w + i))) →
    spanVal (tree leaf L d w bits) = ∑ i ∈ Finset.range (L * 2 ^ d),
      if bits.testBit i = true then tg (Wheel.val6 0 (L * w + i)) *
        digitBase ^ degree (Wheel.val6 0 (L * w + i)) else 0 := by
  intro d
  induction d with
  | zero =>
    intro w bits hb hp
    rw [tree_zero]
    rw [pow_zero, Nat.mul_one] at hb ⊢
    by_cases h0 : Nat.beq bits 0 = true
    · rw [ite_eq_left h0, Nat.eq_of_beq_eq_true h0]
      simp [spanVal]
    · rw [ite_eq_right h0]
      exact hleaf w bits hb (fun h => h0 (by rw [h]; rfl)) hp
  | succ d ih =>
    intro w bits hb hp
    rw [tree_succ]
    by_cases h0 : Nat.beq bits 0 = true
    · rw [ite_eq_left h0, Nat.eq_of_beq_eq_true h0]
      simp [spanVal]
    · rw [ite_eq_right h0, mergeSpan_val, Nat.one_shiftLeft]
      have hs : L * 2 ^ (d + 1) = L * 2 ^ d + L * 2 ^ d := by rw [pow_succ]; ring
      rw [hs] at hb ⊢
      have hidx : ∀ i, L * (w + 2 ^ d) + i = L * w + (L * 2 ^ d + i) := fun i => by ring
      rw [ih w _ (by rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)) (by
          intro i hi
          rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Bool.and_eq_true] at hi
          exact hp i hi.2),
        ih (w + 2 ^ d) _ (by
          rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
          exact hb) (by
          intro i hi
          rw [Nat.testBit_shiftRight] at hi
          have := hp _ hi
          rw [hidx]
          exact this)]
      rw [Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
        simp only [hi', decide_true, Bool.true_and]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Nat.testBit_shiftRight, hidx]

theorem wordSpan_eq (V0 V1 V2 V3 U P L w bits : ℕ) : wordSpan V0 V1 V2 V3 U P L w bits =
    (fun p0 => (fun l => (fun o =>
      (collect (degVec V0 V1 V2 V3 l p0) ((U >>> (64 * ((L * w) % P))) &&& (V0 * 18446744073709551615)) L o bits 0)
        <<< 32 + (o - offset))
      (if Nat.ble offset ((l - 790000000) / 4294967296) = true then (l - 790000000) / 4294967296 else offset))
      (fastLog p0).1) (3 * L * w) := by
  unfold wordSpan
  simp only [Wheel.forceNat_eq, boolRec_eq]
  rfl

theorem termOf_eq (D A o i : ℕ) : termOf D A o i =
    Wheel.fld 64 A i * digitBase ^ (Wheel.fld 64 D i / 4294967296 - o) := by
  rw [← fld_mask, ← fld_mask, ← digitBase_pow_shift]
  rfl

theorem degree_eq (p : ℕ) : degree p = aLog p / 4294967296 - 512782 := rfl

theorem wordSpan_ok (tableOK : LogTableOK) {tg : ℕ → ℕ} {P U lo hi L : ℕ} (hU : TagVec tg P U)
    (hL : L ≤ 64) (hL2 : L % 2 = 0)
    (hreg : ∀ w i, i < L → Good lo hi (Wheel.val6 0 (L * w + i)) →
      aBase (Wheel.val6 0 (L * w + i)) = 3 * L * w ∧ aPrec (Wheel.val6 0 (L * w + i)) = 0 ∧
      25 * (3 * L) ≤ 3 * L * w ∧ 2496 ≤ 3 * L * w) :
    LeafOK tg lo hi L (wordSpan (V (fun _ => 1) L) (V posE L) (V (fun i => posE i ^ 2) L)
      (V (fun i => posE i ^ 3) L) U P L) := by
  intro w bits hb h0 hp
  have hlim : pairMax ≤ upper := by decide
  obtain ⟨i0, hi0⟩ := Nat.exists_testBit_of_ne_zero h0
  have hlt : ∀ i, bits.testBit i = true → i < L := by
    intro i hi
    by_contra hc
    rw [Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at hi
    exact Bool.false_ne_true hi
  have hposE : ∀ i < L, posE i < 3 * L := by intro i hi; unfold posE; omega
  obtain ⟨_, _, hp25, hp2496⟩ := hreg w i0 (hlt i0 hi0) (hp i0 hi0)
  have hg0 := hp i0 hi0
  rw [wordSpan_eq]
  dsimp only
  rw [fastLog_eq tableOK]
  have hpu : 3 * L * w ≤ upper := by
    have h1 := hg0.2.1
    rw [val6_word L w i0 hL2] at h1
    omega
  set p0 := 3 * L * w with hp0
  set l := (scaledLog p0).1 with hl
  set o := if Nat.ble offset ((l - 790000000) / 4294967296) = true then (l - 790000000) / 4294967296 else offset with ho
  have h25 : ∀ i < L, 25 * posE i ≤ p0 := fun i hi => by have := hposE i hi; omega
  rw [degVec_val hp2496 hpu h25, collect_val, zero_add]
  set D := V (fun i => laneVal 0 l p0 (posE i)) L with hD
  set A := (U >>> (64 * (L * w % P))) &&& (V (fun _ => 1) L * 18446744073709551615) with hA
  have hDi : ∀ i < L, Wheel.fld 64 D i = laneVal 0 l p0 (posE i) := by
    intro i hi
    rw [hD, fld_V (fun i hi => (laneVal_lt hp2496 hpu (h25 i hi)).trans (by norm_num)), ite_eq_left hi]
  have hAi : ∀ i < L, Wheel.fld 64 A i = tg (Wheel.val6 0 (L * w + i)) := by
    intro i hi
    rw [hA, fld_land, hU.lane (L * w) i (by omega), V_mul, fld_V (fun _ _ => by norm_num), ite_eq_left hi, one_mul,
      land_mask, Nat.mod_eq_of_lt ((hU.2.1 _).trans (by norm_num))]
  have key : ∀ i, bits.testBit i = true →
      termOf D A o i * digitBase ^ (o - offset) =
      tg (Wheel.val6 0 (L * w + i)) * digitBase ^ degree (Wheel.val6 0 (L * w + i)) ∧
      o - offset ≤ degree (Wheel.val6 0 (L * w + i)) := by
    intro i ht
    have hi := hlt i ht
    have hg := hp i ht
    obtain ⟨hB, hK, _, _⟩ := hreg w i hi hg
    have hlane : aLog (Wheel.val6 0 (L * w + i)) = laneVal 0 l p0 (posE i) :=
      aLog_eq_lane hB (val6_word L w i hL2) hK
    have hoff := offset_le_div hg.1 (hg.2.1.trans hlim)
    have hmono : (l - 790000000) / 4294967296 ≤ aLog (Wheel.val6 0 (L * w + i)) / stride := by
      apply Nat.div_le_div_right
      rw [hlane]
      unfold laneVal
      have hr : posE i ^ 2 * (281474976710656 / (2 * p0 ^ 2)) ≤ posE i * (281474976710656 / p0) := by
        have h1 : posE i * (281474976710656 / (2 * p0 ^ 2)) ≤ 281474976710656 / p0 := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          calc posE i * (281474976710656 / (2 * p0 ^ 2)) * p0
              = (281474976710656 / (2 * p0 ^ 2)) * (posE i * p0) := by ring
            _ ≤ (281474976710656 / (2 * p0 ^ 2)) * (2 * p0 ^ 2) := by
                apply Nat.mul_le_mul_left
                have h2 := h25 i hi
                have h3 : posE i * p0 ≤ p0 * p0 := Nat.mul_le_mul_right _ (by omega)
                have h4 : 2 * p0 ^ 2 = 2 * (p0 * p0) := by ring
                omega
            _ ≤ 281474976710656 := Nat.div_mul_le_self _ _
        calc posE i ^ 2 * (281474976710656 / (2 * p0 ^ 2)) = posE i * (posE i * (281474976710656 / (2 * p0 ^ 2))) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h1
      generalize posE i ^ 2 * (281474976710656 / (2 * p0 ^ 2)) = a at hr ⊢
      generalize posE i * (281474976710656 / p0) = b at hr ⊢
      generalize posE i ^ 3 / 2 ^ 0 * _ = c
      omega
    have hoD : o ≤ aLog (Wheel.val6 0 (L * w + i)) / stride := by
      rw [ho]; split_ifs
      · exact hmono
      · exact hoff
    have hoo : offset ≤ o := by
      rw [ho]; split_ifs with h
      · exact Nat.le_of_ble_eq_true h
      · exact le_rfl
    have hdeg : degree (Wheel.val6 0 (L * w + i)) = aLog (Wheel.val6 0 (L * w + i)) / stride - offset := rfl
    constructor
    · rw [termOf_eq, hDi i hi, hAi i hi, ← hlane, mul_assoc, ← pow_add, hdeg]
      have e9 : aLog (Wheel.val6 0 (L * w + i)) / 4294967296 - o + (o - offset) =
          aLog (Wheel.val6 0 (L * w + i)) / stride - offset := by
        have : aLog (Wheel.val6 0 (L * w + i)) / 4294967296 = aLog (Wheel.val6 0 (L * w + i)) / stride := rfl
        omega
      rw [e9]
    · rw [hdeg]; omega
  have hoo : o - offset < 4294967296 := by
    have h1 := (key i0 hi0).2
    have h2 := degree_lt hg0.1 hg0.2.1
    omega
  rw [spanVal_enc hoo]
  unfold wordTotal
  rw [Finset.sum_mul]
  clear_value l o D A
  have hsub : Finset.range L ⊆ Finset.range 64 := Finset.range_subset_range.mpr hL
  rw [← Finset.sum_subset hsub (fun i _ hni => by
    have : bits.testBit i = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      exact hni (Finset.mem_range.mpr (hlt i hc))
    rw [this]; simp)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ht : bits.testBit i = true
  · simp only [ht, ite_true]
    exact (key i ht).1
  · simp only [ht, ite_false, zero_mul, Bool.false_eq_true]

/-! One block: parallel compaction. -/

theorem rounds_zero (V0 b X M : ℕ) : rounds V0 0 b X M = X := rfl

theorem rounds_succ (V0 n b X M : ℕ) : rounds V0 (n + 1) b X M =
    (fun K => rounds V0 n (b + 1) ((X ^^^ (X &&& K)) + ((X &&& K) >>> (64 * 2 ^ b)))
      ((M ^^^ (M &&& K)) ||| ((M &&& K) >>> (64 * 2 ^ b)))) (((M >>> b) &&& V0) * 18446744073709551615) := by
  show Wheel.forceNat (((M >>> b) &&& V0) * 18446744073709551615) (fun K =>
      Wheel.forceNat (X &&& K) fun XK =>
      Wheel.forceNat (M &&& K) fun MK =>
      Wheel.forceNat (64 * 2 ^ b) fun s =>
      Wheel.forceNat ((X ^^^ XK) + (XK >>> s)) fun X' =>
      Wheel.forceNat ((M ^^^ MK) ||| (MK >>> s)) fun M' =>
      Wheel.forceNat (b + 1) fun b' => rounds V0 n b' X' M') = _
  simp only [Wheel.forceNat_eq]

theorem V_xor {f g : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ 64) (hg : ∀ i < n, g i < 2 ^ 64) :
    V f n ^^^ V g n = V (fun i => f i ^^^ g i) n := by
  apply eq_of_fld
  intro i
  rw [fld_xor, fld_V hf, fld_V hg, fld_V (fun i hi => Nat.xor_lt_two_pow (hf i hi) (hg i hi))]
  by_cases h : i < n <;> simp [h]

theorem V_lor {f g : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ 64) (hg : ∀ i < n, g i < 2 ^ 64) :
    V f n ||| V g n = V (fun i => f i ||| g i) n := by
  apply eq_of_fld
  intro i
  rw [fld_lor, fld_V hf, fld_V hg, fld_V (fun i hi => Nat.or_lt_two_pow (hf i hi) (hg i hi))]
  by_cases h : i < n <;> simp [h]

theorem V_shr {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ 64) (s : ℕ) :
    V f n >>> (64 * s) = V (fun i => if i + s < n then f (i + s) else 0) n := by
  apply eq_of_fld
  intro i
  rw [fld_shr, fld_V hf, fld_V (fun i _ => by split_ifs with h <;> [exact hf _ h; norm_num])]
  by_cases h : i < n
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- The mask of one round. -/
theorem round_mask {mm : ℕ → ℕ} {n b : ℕ} (hb : b < 64) (hm : ∀ i < n, mm i < 2 ^ 64) :
    ((V mm n >>> b) &&& V (fun _ => 1) n) * 18446744073709551615 =
      V (fun i => (mm i / 2 ^ b % 2) * 18446744073709551615) n := by
  rw [Nat.and_comm, V_land (fun _ _ => by norm_num), V_mul]
  apply V_congr
  intro i hi
  congr 1
  rw [Nat.and_comm, Nat.and_one_is_mod]
  have h1 := congrArg (fun x => x.testBit b) (fld_V hm i)
  rw [ite_eq_left hi] at h1
  simp only [Wheel.testBit_fld] at h1
  have h2 : (Wheel.fld 64 (V mm n >>> b) i).testBit 0 = (mm i).testBit b := by
    rw [← h1, Wheel.testBit_fld, Nat.testBit_shiftRight]
    simp [hb, Nat.add_comm]
  rw [Nat.testBit_zero, Nat.testBit_eq_decide_div_mod_eq] at h2
  have h3 := Nat.mod_two_eq_zero_or_one (Wheel.fld 64 (V mm n >>> b) i)
  have h4 := Nat.mod_two_eq_zero_or_one (mm i / 2 ^ b)
  have h5 := decide_eq_decide.mp h2
  omega

theorem bit_mask {u x : ℕ} (hu : u % 2 = u) (hx : x < 2 ^ 64) :
    x &&& (u * 18446744073709551615) = if u = 1 then x else 0 := by
  have h4 := Nat.mod_two_eq_zero_or_one u
  rcases h4 with h | h
  · have : u = 0 := by omega
    subst this; simp
  · have : u = 1 := by omega
    subst this
    rw [ite_eq_left rfl, one_mul, land_mask, Nat.mod_eq_of_lt hx]

/-- Positions after `b` rounds. -/
def posAt (a : ℕ → ℕ) (b j : ℕ) : ℕ := j - a j % 2 ^ b

structure Moves (a : ℕ → ℕ) (n : ℕ) : Prop where
  le : ∀ j < n, a j ≤ j
  mono : ∀ j j', j ≤ j' → j' < n → a j ≤ a j' ∧ a j' - a j ≤ j' - j

theorem Moves.coll {a : ℕ → ℕ} {n b j j' : ℕ} (h : Moves a n) (hj : j < n) (hj' : j' < n)
    (he : posAt a b j = posAt a b j') : a j / 2 ^ b = a j' / 2 ^ b := by
  wlog hle : j ≤ j' generalizing j j'
  · exact (this hj' hj he.symm (by omega)).symm
  obtain ⟨m1, m2⟩ := h.mono j j' hle hj'
  have l1 := h.le j hj
  have l2 := h.le j' hj'
  unfold posAt at he
  have d1 := Nat.div_add_mod (a j) (2 ^ b)
  have d2 := Nat.div_add_mod (a j') (2 ^ b)
  have e1 : a j % 2 ^ b ≤ a j := Nat.mod_le _ _
  have e2 : a j' % 2 ^ b ≤ a j' := Nat.mod_le _ _
  apply le_antisymm (Nat.div_le_div_right m1)
  have h3 : 2 ^ b * (a j' / 2 ^ b) ≤ 2 ^ b * (a j / 2 ^ b) := by
    generalize 2 ^ b * (a j' / 2 ^ b) = u at d2 ⊢
    generalize 2 ^ b * (a j / 2 ^ b) = v at d1 ⊢
    generalize a j % 2 ^ b = r at *
    generalize a j' % 2 ^ b = r' at *
    omega
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

theorem posAt_succ {a : ℕ → ℕ} {n : ℕ} (h : Moves a n) (b : ℕ) {j : ℕ} (hj : j < n) :
    posAt a b j = posAt a (b + 1) j + (if a j / 2 ^ b % 2 = 1 then 2 ^ b else 0) := by
  have l1 := h.le j hj
  unfold posAt
  have e := Nat.mod_pow_succ (b := 2) (k := b) (x := a j)
  have e1 : a j % 2 ^ (b + 1) ≤ a j := Nat.mod_le _ _
  have h2 := Nat.mod_two_eq_zero_or_one (a j / 2 ^ b)
  rcases h2 with h2 | h2
  · rw [h2, Nat.mul_zero, Nat.add_zero] at e
    rw [ite_eq_right (by omega), e, Nat.add_zero, Nat.add_zero]
  · rw [h2, Nat.mul_one] at e
    rw [ite_eq_left h2]
    generalize a j % 2 ^ (b + 1) = r at *
    generalize a j % 2 ^ b = r' at *
    generalize 2 ^ b = q at *
    omega

/-- The state of the compaction. -/
def RoundInv (x a : ℕ → ℕ) (n b X M : ℕ) : Prop :=
  X = V (fun i => ∑ j ∈ Finset.range n, if posAt a b j = i then x j else 0) n ∧
  ∃ mm : ℕ → ℕ, M = V mm n ∧ (∀ i < n, mm i < 2 ^ 64) ∧
    (∀ j < n, mm (posAt a b j) / 2 ^ b = a j / 2 ^ b) ∧
    (∀ i < n, (∀ j < n, posAt a b j ≠ i) → mm i = 0)

theorem lane_sum_lt {x : ℕ → ℕ} {n : ℕ} (hn : n ≤ 2048) (hx : ∀ j < n, x j < 2 ^ 53) (p : ℕ → Prop)
    [DecidablePred p] : (∑ j ∈ Finset.range n, if p j then x j else 0) < 2 ^ 64 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; norm_num
  · calc (∑ j ∈ Finset.range n, if p j then x j else 0) ≤ ∑ _j ∈ Finset.range n, (2 ^ 53 - 1) := by
          apply Finset.sum_le_sum
          intro j hj
          have := hx j (Finset.mem_range.mp hj)
          split_ifs <;> omega
      _ = n * (2 ^ 53 - 1) := by simp
      _ ≤ 2048 * (2 ^ 53 - 1) := Nat.mul_le_mul_right _ hn
      _ < 2 ^ 64 := by norm_num

theorem round_step {x a : ℕ → ℕ} {n b X M : ℕ} (hn : n ≤ 2048) (hb : b < 64) (ha : Moves a n)
    (hx : ∀ j < n, x j < 2 ^ 53) (h : RoundInv x a n b X M) :
    RoundInv x a n (b + 1)
      ((X ^^^ (X &&& (((M >>> b) &&& V (fun _ => 1) n) * 18446744073709551615))) +
        ((X &&& (((M >>> b) &&& V (fun _ => 1) n) * 18446744073709551615)) >>> (64 * 2 ^ b)))
      ((M ^^^ (M &&& (((M >>> b) &&& V (fun _ => 1) n) * 18446744073709551615))) |||
        ((M &&& (((M >>> b) &&& V (fun _ => 1) n) * 18446744073709551615)) >>> (64 * 2 ^ b))) := by
  obtain ⟨hX, mm, hM, hm, hpart, hzero⟩ := h
  set s := 2 ^ b with hs
  have hpos_lt : ∀ c, ∀ j < n, posAt a c j < n := fun c j hj => (Nat.sub_le _ _).trans_lt hj
  set g : ℕ → ℕ := fun i => ∑ j ∈ Finset.range n, if posAt a b j = i then x j else 0 with hg
  have hgl : ∀ i < n, g i < 2 ^ 64 := fun i _ => lane_sum_lt hn hx _
  set u : ℕ → ℕ := fun i => mm i / s % 2 with hu
  have hu2 : ∀ i, u i % 2 = u i := fun i => Nat.mod_mod _ _
  have hKl : ∀ i < n, u i * 18446744073709551615 < 2 ^ 64 := by
    intro i _
    have : u i < 2 := Nat.mod_lt _ (by decide)
    have : u i = 0 ∨ u i = 1 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  have hK : ((M >>> b) &&& V (fun _ => 1) n) * 18446744073709551615 = V (fun i => u i * 18446744073709551615) n := by
    rw [hM]; exact round_mask hb hm
  rw [hK]
  -- generic lane identities
  have lane (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ 64) :
      V f n &&& V (fun i => u i * 18446744073709551615) n = V (fun i => if u i = 1 then f i else 0) n := by
    rw [V_land hf]
    apply V_congr
    intro i hi
    rw [fld_V hKl, ite_eq_left hi, bit_mask (hu2 i) (hf i hi)]
  have lanel (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ 64) : ∀ i < n, (if u i = 1 then f i else 0) < 2 ^ 64 := by
    intro i hi; split_ifs <;> [exact hf i hi; norm_num]
  have lanex (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ 64) :
      V f n ^^^ V (fun i => if u i = 1 then f i else 0) n = V (fun i => if u i = 1 then 0 else f i) n := by
    rw [V_xor hf (lanel f hf)]
    apply V_congr
    intro i _
    by_cases h1 : u i = 1 <;> simp [h1]
  have hub : ∀ j < n, u (posAt a b j) = a j / s % 2 := by
    intro j hj
    show mm (posAt a b j) / s % 2 = _
    rw [hpart j hj]
  have hsucc : ∀ j < n, posAt a b j = posAt a (b + 1) j + (if a j / s % 2 = 1 then s else 0) :=
    fun j hj => posAt_succ ha b hj
  constructor
  · rw [hX]
    rw [lane g hgl, lanex g hgl, V_shr (lanel g hgl), V_add]
    apply V_congr
    intro i hi
    have e1 : (if u i = 1 then 0 else g i) =
        ∑ j ∈ Finset.range n, if posAt a b j = i ∧ a j / s % 2 ≠ 1 then x j else 0 := by
      by_cases h1 : u i = 1
      · rw [ite_eq_left h1]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        rw [ite_eq_right]
        rintro ⟨h2, h3⟩
        exact h3 (by rw [← hub j (Finset.mem_range.mp hj), h2, h1])
      · rw [ite_eq_right h1]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h2 : posAt a b j = i
        · have h3 : a j / s % 2 ≠ 1 := by rw [← hub j (Finset.mem_range.mp hj), h2]; exact h1
          simp [h2, h3]
        · simp [h2]
    have e2 : (if i + s < n then (if u (i + s) = 1 then g (i + s) else 0) else 0) =
        ∑ j ∈ Finset.range n, if posAt a b j = i + s ∧ a j / s % 2 = 1 then x j else 0 := by
      by_cases h0 : i + s < n
      · rw [ite_eq_left h0]
        by_cases h1 : u (i + s) = 1
        · rw [ite_eq_left h1]
          apply Finset.sum_congr rfl
          intro j hj
          by_cases h2 : posAt a b j = i + s
          · have h3 : a j / s % 2 = 1 := by rw [← hub j (Finset.mem_range.mp hj), h2]; exact h1
            simp [h2, h3]
          · simp [h2]
        · rw [ite_eq_right h1]
          symm
          apply Finset.sum_eq_zero
          intro j hj
          rw [ite_eq_right]
          rintro ⟨h2, h3⟩
          exact h1 (by rw [← h2, hub j (Finset.mem_range.mp hj), h3])
      · rw [ite_eq_right h0]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        rw [ite_eq_right]
        rintro ⟨h2, _⟩
        have := hpos_lt b j (Finset.mem_range.mp hj)
        omega
    rw [e1, e2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have h2 := hsucc j (Finset.mem_range.mp hj)
    by_cases h3 : a j / s % 2 = 1
    · rw [ite_eq_left h3] at h2
      by_cases h4 : posAt a (b + 1) j = i
      · rw [ite_eq_right (by tauto), ite_eq_left ⟨by omega, h3⟩, ite_eq_left h4, zero_add]
      · rw [ite_eq_right (by tauto), ite_eq_right (by rintro ⟨h5, _⟩; omega), ite_eq_right h4]
    · rw [ite_eq_right h3, Nat.add_zero] at h2
      rw [h2]
      by_cases h4 : posAt a (b + 1) j = i
      · simp [h4, h3]
      · simp [h4, h3]
  · rw [hM, lane mm hm, lanex mm hm, V_shr (lanel mm hm)]
    have f1 : ∀ i < n, (if u i = 1 then 0 else mm i) < 2 ^ 64 := by
      intro i hi; split_ifs <;> [norm_num; exact hm i hi]
    have f2 : ∀ i < n, (if i + s < n then (if u (i + s) = 1 then mm (i + s) else 0) else 0) < 2 ^ 64 := by
      intro i hi
      by_cases h : i + s < n
      · rw [ite_eq_left h]; exact lanel mm hm _ h
      · rw [ite_eq_right h]; norm_num
    rw [V_lor f1 f2]
    refine ⟨_, rfl, fun i hi => Nat.or_lt_two_pow (f1 i hi) (f2 i hi), ?_, ?_⟩
    · intro j hj
      have hbig : ∀ v : ℕ, v / 2 ^ (b + 1) = v >>> (b + 1) := fun v => (Nat.shiftRight_eq_div_pow v _).symm
      -- both contributions are either zero or have the right high part
      have c1 : (if u (posAt a (b + 1) j) = 1 then 0 else mm (posAt a (b + 1) j)) = 0 ∨
          (if u (posAt a (b + 1) j) = 1 then 0 else mm (posAt a (b + 1) j)) / 2 ^ (b + 1) = a j / 2 ^ (b + 1) := by
        by_cases h1 : u (posAt a (b + 1) j) = 1
        · left; rw [ite_eq_left h1]
        · rw [ite_eq_right h1]
          by_cases h2 : ∀ j' < n, posAt a b j' ≠ posAt a (b + 1) j
          · left; exact hzero _ (hpos_lt _ _ hj) h2
          · right
            push Not at h2
            obtain ⟨j', hj', h3⟩ := h2
            have h4 : a j' / s % 2 ≠ 1 := by rw [← hub j' hj', h3]; exact h1
            have h5 := hsucc j' hj'
            rw [ite_eq_right h4, Nat.add_zero] at h5
            have h6 := ha.coll hj' hj (b := b + 1) (by rw [← h5, h3])
            rw [← h6, ← h3, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hpart j' hj']
      have c2 : (if posAt a (b + 1) j + s < n then (if u (posAt a (b + 1) j + s) = 1 then mm (posAt a (b + 1) j + s) else 0) else 0) = 0 ∨
          (if posAt a (b + 1) j + s < n then (if u (posAt a (b + 1) j + s) = 1 then mm (posAt a (b + 1) j + s) else 0) else 0) / 2 ^ (b + 1) =
            a j / 2 ^ (b + 1) := by
        by_cases h0 : posAt a (b + 1) j + s < n
        · rw [ite_eq_left h0]
          by_cases h1 : u (posAt a (b + 1) j + s) = 1
          · rw [ite_eq_left h1]
            by_cases h2 : ∀ j' < n, posAt a b j' ≠ posAt a (b + 1) j + s
            · left; exact hzero _ h0 h2
            · right
              push Not at h2
              obtain ⟨j', hj', h3⟩ := h2
              have h4 : a j' / s % 2 = 1 := by rw [← hub j' hj', h3]; exact h1
              have h5 := hsucc j' hj'
              rw [ite_eq_left h4] at h5
              have h6 := ha.coll hj' hj (b := b + 1) (by omega)
              rw [← h6, ← h3, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hpart j' hj']
          · left; rw [ite_eq_right h1]
        · left; rw [ite_eq_right h0]
      -- at least one is present
      have c3 : (if u (posAt a (b + 1) j) = 1 then 0 else mm (posAt a (b + 1) j)) / 2 ^ (b + 1) = a j / 2 ^ (b + 1) ∨
          (if posAt a (b + 1) j + s < n then (if u (posAt a (b + 1) j + s) = 1 then mm (posAt a (b + 1) j + s) else 0) else 0) / 2 ^ (b + 1) =
            a j / 2 ^ (b + 1) := by
        have h5 := hsucc j hj
        by_cases h4 : a j / s % 2 = 1
        · right
          rw [ite_eq_left h4] at h5
          have h6 : u (posAt a (b + 1) j + s) = 1 := by rw [← h5, hub j hj, h4]
          have h7 : posAt a (b + 1) j + s < n := by rw [← h5]; exact hpos_lt _ _ hj
          rw [ite_eq_left h7, ite_eq_left h6, ← h5, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hpart j hj]
        · left
          rw [ite_eq_right h4, Nat.add_zero] at h5
          have h6 : u (posAt a (b + 1) j) ≠ 1 := by rw [← h5, hub j hj]; exact h4
          rw [ite_eq_right h6, ← h5, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hpart j hj]
      generalize (if u (posAt a (b + 1) j) = 1 then 0 else mm (posAt a (b + 1) j)) = v1 at c1 c3 ⊢
      generalize (if posAt a (b + 1) j + s < n then (if u (posAt a (b + 1) j + s) = 1 then mm (posAt a (b + 1) j + s) else 0) else 0) = v2 at c2 c3 ⊢
      simp only [hbig] at c1 c2 c3 ⊢
      rw [Nat.shiftRight_or_distrib]
      rcases c3 with h | h
      · rcases c2 with h2 | h2
        · rw [h2, h]; simp
        · rw [h, h2, Nat.or_self]
      · rcases c1 with h2 | h2
        · rw [h2, h]; simp
        · rw [h, h2, Nat.or_self]
    · intro i hi hno
      have z1 : (if u i = 1 then 0 else mm i) = 0 := by
        by_cases h1 : u i = 1
        · rw [ite_eq_left h1]
        · rw [ite_eq_right h1]
          apply hzero i hi
          intro j hj h3
          have h4 : a j / s % 2 ≠ 1 := by rw [← hub j hj, h3]; exact h1
          have h5 := hsucc j hj
          rw [ite_eq_right h4, Nat.add_zero] at h5
          exact hno j hj (by rw [← h5, h3])
      have z2 : (if i + s < n then (if u (i + s) = 1 then mm (i + s) else 0) else 0) = 0 := by
        by_cases h0 : i + s < n
        · rw [ite_eq_left h0]
          by_cases h1 : u (i + s) = 1
          · rw [ite_eq_left h1]
            apply hzero _ h0
            intro j hj h3
            have h4 : a j / s % 2 = 1 := by rw [← hub j hj, h3]; exact h1
            have h5 := hsucc j hj
            rw [ite_eq_left h4] at h5
            exact hno j hj (by omega)
          · rw [ite_eq_right h1]
        · rw [ite_eq_right h0]
      rw [z1, z2, Nat.or_self]

theorem rounds_inv {x a : ℕ → ℕ} {n : ℕ} (hn : n ≤ 2048) (ha : Moves a n) (hx : ∀ j < n, x j < 2 ^ 53) :
    ∀ k b X M, b + k ≤ 64 → RoundInv x a n b X M →
      rounds (V (fun _ => 1) n) k b X M =
        V (fun i => ∑ j ∈ Finset.range n, if posAt a (b + k) j = i then x j else 0) n := by
  intro k
  induction k with
  | zero => intro b X M _ h; rw [rounds_zero]; exact h.1
  | succ k ih =>
    intro b X M hb h
    rw [rounds_succ]
    dsimp only
    rw [ih (b + 1) _ _ (by omega) (round_step hn (by omega) ha hx h), show b + 1 + k = b + (k + 1) by omega]

/-- The compacted vector. -/
theorem rounds_val {x a : ℕ → ℕ} {n : ℕ} (hn : n ≤ 2048) (ha : Moves a n) (hx : ∀ j < n, x j < 2 ^ 53) :
    rounds (V (fun _ => 1) n) 11 0 (V x n) (V a n) = ∑ j ∈ Finset.range n, x j * digitBase ^ (j - a j) := by
  have ha2 : ∀ j < n, a j < 2 ^ 11 := fun j hj => by
    have := ha.le j hj
    have : (2 : ℕ) ^ 11 = 2048 := by norm_num
    omega
  have hp0 : ∀ j, posAt a 0 j = j := fun j => by simp [posAt, Nat.mod_one]
  have h0 : RoundInv x a n 0 (V x n) (V a n) := by
    refine ⟨?_, a, rfl, fun i hi => (ha2 i hi).trans (by norm_num), fun j _ => by rw [hp0], ?_⟩
    · apply V_congr
      intro i hi
      simp only [hp0]
      rw [Finset.sum_ite_eq']
      simp [hi]
    · intro i hi hno
      exact absurd (hp0 i) (hno i hi)
  rw [rounds_inv hn ha hx 11 0 _ _ (by norm_num) h0]
  have hp : ∀ j < n, posAt a (0 + 11) j = j - a j := fun j hj => by
    unfold posAt
    rw [Nat.zero_add, Nat.mod_eq_of_lt (ha2 j hj)]
  unfold V
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [Finset.sum_eq_single (j - a j)]
  · rw [ite_eq_left (hp j hj')]
    congr 1
    unfold digitBase
    rw [← pow_mul]
  · intro i _ hne
    rw [ite_eq_right (by rw [hp j hj']; exact fun h => hne h.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt hj')) h

theorem spread_val (bits n : ℕ) : spread bits n = ∑ k ∈ Finset.range n, Wheel.fld 64 bits k * 2 ^ (4096 * k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    show Wheel.forceNat (spread bits n + ((bits >>> (64 * n)) &&& 18446744073709551615) <<< (4096 * n)) (fun x => x) = _
    rw [Wheel.forceNat_eq, fld_mask, Nat.shiftLeft_eq]

theorem spread_mul (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Finset.range n, f k * 2 ^ (4096 * k)) * V (fun _ => 1) 64 = V (fun i => f (i / 64)) (n * 64) := by
  induction n with
  | zero => simp [V]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    unfold V
    rw [show (n + 1) * 64 = n * 64 + 64 by ring, Finset.sum_range_add, add_right_inj]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have e1 : (n * 64 + i) / 64 = n := by omega
    have e2 : 64 * (n * 64 + i) = 4096 * n + 64 * i := by ring
    dsimp only
    rw [e1, e2, pow_add]
    ring

/-- The lanes of one bit each. -/
theorem bit_lanes (bits : ℕ) :
    ((((spread bits 32 * V (fun _ => 1) 64) &&& V (fun i => 2 ^ (i % 64)) 2048) + V (fun i => 2 ^ 63 - 2 ^ (i % 64)) 2048) &&&
      (V (fun _ => 1) 2048 * 9223372036854775808)) >>> 63 =
    V (fun i => if bits.testBit i = true then 1 else 0) 2048 := by
  have hp : ∀ i : ℕ, 2 ^ (i % 64) ≤ 2 ^ 63 := fun i =>
    Nat.pow_le_pow_right (by decide) (by have := Nat.mod_lt i (show 0 < 64 by decide); omega)
  have hp' : ∀ i : ℕ, 2 ^ (i % 64) < 2 ^ 64 := fun i => (hp i).trans_lt (by norm_num)
  rw [spread_val, spread_mul, show 32 * 64 = 2048 by norm_num, V_land (fun i _ => fld_lt _ _)]
  have e1 : V (fun i => Wheel.fld 64 bits (i / 64) &&& Wheel.fld 64 (V (fun i => 2 ^ (i % 64)) 2048) i) 2048 =
      V (fun i => if bits.testBit i = true then 2 ^ (i % 64) else 0) 2048 := by
    apply V_congr
    intro i hi
    rw [fld_V (fun i _ => hp' i), ite_eq_left hi, Nat.and_comm]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Wheel.testBit_fld]
    have h64 := Nat.mod_lt i (show 0 < 64 by decide)
    by_cases hj : i % 64 = j
    · subst hj
      have : 64 * (i / 64) + i % 64 = i := Nat.div_add_mod i 64
      rw [this]
      by_cases hb : bits.testBit i = true
      · simp [hb, h64]
      · simp [hb]
    · by_cases hb : bits.testBit i = true
      · simp [hb, hj]
      · simp [hb, hj]
  rw [e1, V_add, V_mul, V_land (by
    intro i _
    have := hp i
    have h3 : (2 : ℕ) ^ 63 < 2 ^ 64 := by norm_num
    have h4 : 2 ^ 63 - 2 ^ (i % 64) ≤ 2 ^ 63 := Nat.sub_le _ _
    split_ifs
    · rw [Nat.add_sub_cancel' this]; exact h3
    · rw [zero_add]; exact h4.trans_lt h3)]
  have e2 : V (fun i => ((if bits.testBit i = true then 2 ^ (i % 64) else 0) + (2 ^ 63 - 2 ^ (i % 64))) &&&
      Wheel.fld 64 (V (fun _ => 1 * 9223372036854775808) 2048) i) 2048 =
      V (fun i => if bits.testBit i = true then 1 else 0) 2048 * 2 ^ 63 := by
    rw [V_mul]
    apply V_congr
    intro i hi
    rw [fld_V (fun _ _ => by norm_num), ite_eq_left hi]
    have h63 : 1 * 9223372036854775808 = 2 ^ 63 := by norm_num
    rw [h63]
    have h0 : 0 < 2 ^ (i % 64) := by positivity
    have hpi := hp i
    by_cases hb : bits.testBit i = true
    · rw [ite_eq_left hb, ite_eq_left hb, Nat.add_sub_cancel' hpi, Nat.and_self, one_mul]
    · rw [ite_eq_right hb, ite_eq_right hb, zero_add, zero_mul]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hj : 63 = j
      · subst hj
        rw [Nat.testBit_lt_two_pow (by omega)]
        rfl
      · simp [hj]
  rw [e2, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity)]

theorem high_half {d : ℕ → ℕ} {n : ℕ} (hd : ∀ i < n, d i < 2 ^ 53) :
    (V d n >>> 32) &&& (V (fun _ => 1) n * 4294967295) = V (fun i => d i / 4294967296) n := by
  have hd64 : ∀ i < n, d i < 2 ^ 64 := fun i hi => (hd i hi).trans (by norm_num)
  rw [Nat.and_comm, V_mul, V_land (fun _ _ => by norm_num)]
  apply V_congr
  intro i hi
  have h32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have hm : 1 * 4294967295 = 2 ^ 32 - 1 := by norm_num
  rw [hm, Nat.and_comm, ← h32, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Wheel.testBit_fld, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hj : j < 32
  · have h1 := congrArg (fun x => x.testBit (32 + j)) (fld_V hd64 i)
    simp only [ite_eq_left hi, Wheel.testBit_fld] at h1
    have h2 : 32 + j < 64 := by omega
    have h3 : j < 64 := by omega
    simp only [h2, decide_true, Bool.true_and] at h1
    simp only [hj, h3, decide_true, Bool.true_and, Bool.and_true]
    rw [← h1]
    congr 1
    ring
  · have h4 : (d i).testBit (32 + j) = false :=
      Nat.testBit_lt_two_pow ((hd i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h4]
    simp [hj]

theorem blockX_eq (V0 V1 V2 V3 VI PK CK HM O64 U P w bits D : ℕ) :
    blockX V0 V1 V2 V3 VI PK CK HM O64 U P w bits D =
    (fun Q => (fun o => (rounds V0 11 0
        ((((((spread bits 32 * O64) &&& PK) + CK) &&& HM) >>> 63) * 18446744073709551615 &&& (U >>> (64 * ((2048 * w) % P))))
        (VI + o * V0 - Q)) <<< 32 + (o - offset)) (Q &&& 18446744073709551615)) ((D >>> 32) &&& (V0 * 4294967295)) := by
  unfold blockX
  simp only [Wheel.forceNat_eq]
  rfl

/-- The value of a block. -/
theorem blockX_val {d : ℕ → ℕ} {tg : ℕ → ℕ} {P U w bits : ℕ} (hU : TagVec tg P U)
    (hd : ∀ i < 2048, d i < 2 ^ 53)
    (hstep : ∀ i, i + 1 < 2048 → d i ≤ d (i + 1) ∧ d (i + 1) ≤ d i + 4294967296)
    (ho : offset ≤ d 0 / 4294967296) :
    spanVal (blockX (V (fun _ => 1) 2048) (V posE 2048) (V (fun i => posE i ^ 2) 2048) (V (fun i => posE i ^ 3 / 2 ^ 20) 2048)
      (V (fun i => i) 2048) (V (fun i => 2 ^ (i % 64)) 2048) (V (fun i => 2 ^ 63 - 2 ^ (i % 64)) 2048)
      (V (fun _ => 1) 2048 * 9223372036854775808) (V (fun _ => 1) 64) U P w bits (V d 2048)) =
    ∑ i ∈ Finset.range 2048, if bits.testBit i = true then
      tg (Wheel.val6 0 (2048 * w + i)) * digitBase ^ (d i / 4294967296 - offset) else 0 := by
  rw [blockX_eq, bit_lanes, high_half hd]
  set q : ℕ → ℕ := fun i => d i / 4294967296 with hq
  have hq64 : ∀ i < 2048, q i < 2 ^ 64 := fun i hi => (Nat.div_le_self _ _).trans_lt ((hd i hi).trans (by norm_num))
  have ho0 : V q 2048 &&& 18446744073709551615 = q 0 := by
    have h := fld_mask (V q 2048) 0
    rw [Nat.mul_zero, Nat.shiftRight_zero, fld_V hq64, ite_eq_left (by norm_num)] at h
    exact h
  dsimp only
  rw [ho0]
  have hstepq : ∀ i, i + 1 < 2048 → q i ≤ q (i + 1) ∧ q (i + 1) ≤ q i + 1 := by
    intro i hi
    obtain ⟨h1, h2⟩ := hstep i hi
    show d i / 4294967296 ≤ d (i + 1) / 4294967296 ∧ d (i + 1) / 4294967296 ≤ d i / 4294967296 + 1
    omega
  have hmono : ∀ t i, i + t < 2048 → q i ≤ q (i + t) ∧ q (i + t) ≤ q i + t := by
    intro t
    induction t with
    | zero => intro i _; simp
    | succ t ih =>
      intro i hi
      have h1 := ih i (by omega)
      have h2 := hstepq (i + t) (by omega)
      rw [← Nat.add_assoc]
      omega
  have hq0 : ∀ i < 2048, q 0 ≤ q i ∧ q i ≤ q 0 + i := by
    intro i hi
    have := hmono i 0 (by omega)
    rwa [Nat.zero_add] at this
  have hM : V (fun i => i) 2048 + q 0 * V (fun _ => 1) 2048 - V q 2048 = V (fun i => i + q 0 - q i) 2048 := by
    rw [Nat.mul_comm, V_mul, V_add, V_sub (fun i hi => by have := hq0 i hi; omega)]
    exact V_congr fun i _ => by rw [one_mul]
  rw [hM]
  have hX : V (fun i => if bits.testBit i = true then 1 else 0) 2048 * 18446744073709551615 &&&
      (U >>> (64 * (2048 * w % P))) =
      V (fun i => if bits.testBit i = true then tg (Wheel.val6 0 (2048 * w + i)) else 0) 2048 := by
    rw [V_mul, V_land (by intro i _; split_ifs <;> norm_num)]
    apply V_congr
    intro i hi
    rw [hU.lane (2048 * w) i hi]
    by_cases hb : bits.testBit i = true
    · rw [ite_eq_left hb, ite_eq_left hb, one_mul, Nat.and_comm, land_mask,
        Nat.mod_eq_of_lt ((hU.2.1 _).trans (by norm_num))]
    · rw [ite_eq_right hb, ite_eq_right hb, zero_mul, Nat.zero_and]
  rw [hX]
  have hmoves : Moves (fun i => i + q 0 - q i) 2048 := by
    constructor
    · intro j hj
      have := hq0 j hj
      show j + q 0 - q j ≤ j
      omega
    · intro j j' hle hj'
      have h1 := hmono (j' - j) j (by omega)
      rw [Nat.add_sub_cancel' hle] at h1
      have h2 := hq0 j (by omega)
      have h3 := hq0 j' hj'
      show j + q 0 - q j ≤ j' + q 0 - q j' ∧ j' + q 0 - q j' - (j + q 0 - q j) ≤ j' - j
      omega
  rw [rounds_val le_rfl hmoves (by
    intro j _
    split_ifs
    · exact hU.2.1 _
    · norm_num)]
  have hoo : q 0 - offset < 4294967296 := by
    have h1 := hd 0 (by norm_num)
    have h2 : (2 : ℕ) ^ 53 = 9007199254740992 := by norm_num
    show d 0 / 4294967296 - offset < 4294967296
    omega
  rw [spanVal_enc hoo, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h1 := hq0 i hi'
  have ho' : offset ≤ q 0 := ho
  by_cases hb : bits.testBit i = true
  · rw [ite_eq_left hb, ite_eq_left hb, mul_assoc, ← pow_add]
    have e9 : i - (i + q 0 - q i) + (q 0 - offset) = q i - offset := by omega
    rw [e9]
  · rw [ite_eq_right hb, ite_eq_right hb, zero_mul, zero_mul]

theorem lane_step {p0 i : ℕ} (h0 : 270336 ≤ p0) (hu : p0 ≤ upper) (hi : i + 1 < 2048) :
    laneVal 20 (scaledLog p0).1 p0 (posE i) ≤ laneVal 20 (scaledLog p0).1 p0 (posE (i + 1)) ∧
    laneVal 20 (scaledLog p0).1 p0 (posE (i + 1)) ≤ laneVal 20 (scaledLog p0).1 p0 (posE i) + 4294967296 := by
  have hb := base_log (show 2496 ≤ p0 by omega) hu
  obtain ⟨δ, hδ, hδ4⟩ : ∃ δ, posE (i + 1) = posE i + δ ∧ δ ≤ 4 := by
    refine ⟨posE (i + 1) - posE i, ?_, ?_⟩ <;> unfold posE <;> omega
  have he : posE i + δ ≤ 6143 := by rw [← hδ]; unfold posE; omega
  rw [hδ]
  generalize posE i = e at he
  generalize (scaledLog p0).1 = l at hb
  have q1 := quad_le (p0 := p0) (e := e) (by omega) (by omega)
  have q2 := quad_le (p0 := p0) (e := e + δ) (by omega) (by omega)
  have r1le : 281474976710656 / p0 ≤ 1041204193 := by
    calc 281474976710656 / p0 ≤ 281474976710656 / 270336 := Nat.div_le_div_left h0 (by decide)
      _ ≤ 1041204193 := by norm_num
  have r3le : 281474976710656 * 2 ^ 20 / (3 * p0 ^ 3) ≤ 5000 := by
    calc 281474976710656 * 2 ^ 20 / (3 * p0 ^ 3) ≤ 281474976710656 * 2 ^ 20 / (3 * 270336 ^ 3) :=
          Nat.div_le_div_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h0 3)) (by norm_num)
      _ ≤ 5000 := by norm_num
  have r2r1 : (2 * e + δ) * (281474976710656 / (2 * p0 ^ 2)) ≤ 281474976710656 / p0 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc (2 * e + δ) * (281474976710656 / (2 * p0 ^ 2)) * p0
        = (281474976710656 / (2 * p0 ^ 2)) * ((2 * e + δ) * p0) := by ring
      _ ≤ (281474976710656 / (2 * p0 ^ 2)) * (2 * p0 ^ 2) := by
          apply Nat.mul_le_mul_left
          have h3 : (2 * e + δ) * p0 ≤ p0 * p0 := Nat.mul_le_mul_right _ (by omega)
          have h4 : 2 * p0 ^ 2 = 2 * (p0 * p0) := by ring
          omega
      _ ≤ 281474976710656 := Nat.div_mul_le_self _ _
  have c1 : e ^ 3 / 2 ^ 20 ≤ (e + δ) ^ 3 / 2 ^ 20 :=
    Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 3)
  have c2 : (e + δ) ^ 3 / 2 ^ 20 ≤ e ^ 3 / 2 ^ 20 + 433 := by
    have h1 : (e + δ) ^ 3 ≤ e ^ 3 + 453000000 := by
      have e1 : (e + δ) ^ 3 = e ^ 3 + δ * (3 * e * (e + δ) + δ * δ) := by ring
      have e2 : 3 * e * (e + δ) ≤ 3 * 6143 * 6143 := Nat.mul_le_mul (by omega) he
      have e3 : δ * δ ≤ 4 * 4 := Nat.mul_le_mul hδ4 hδ4
      have e4 : δ * (3 * e * (e + δ) + δ * δ) ≤ 4 * (3 * 6143 * 6143 + 4 * 4) := Nat.mul_le_mul hδ4 (by omega)
      rw [e1]
      norm_num at e4
      omega
    have h2 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    rw [h2]
    generalize e ^ 3 = u at h1 ⊢
    generalize (e + δ) ^ 3 = v at h1 ⊢
    omega
  have s1 : (e + δ) * (281474976710656 / p0) = e * (281474976710656 / p0) + δ * (281474976710656 / p0) := by ring
  have s2 : (e + δ) ^ 2 * (281474976710656 / (2 * p0 ^ 2)) = e ^ 2 * (281474976710656 / (2 * p0 ^ 2)) +
      δ * ((2 * e + δ) * (281474976710656 / (2 * p0 ^ 2))) := by ring
  have s3 : δ * ((2 * e + δ) * (281474976710656 / (2 * p0 ^ 2))) ≤ δ * (281474976710656 / p0) := Nat.mul_le_mul_left _ r2r1
  have s4 : δ * (281474976710656 / p0) ≤ 4 * 1041204193 := Nat.mul_le_mul hδ4 r1le
  have t1 : e ^ 3 / 2 ^ 20 * (281474976710656 * 2 ^ 20 / (3 * p0 ^ 3)) ≤
      (e + δ) ^ 3 / 2 ^ 20 * (281474976710656 * 2 ^ 20 / (3 * p0 ^ 3)) := Nat.mul_le_mul_right _ c1
  have t2 : (e + δ) ^ 3 / 2 ^ 20 * (281474976710656 * 2 ^ 20 / (3 * p0 ^ 3)) ≤
      e ^ 3 / 2 ^ 20 * (281474976710656 * 2 ^ 20 / (3 * p0 ^ 3)) + 433 * 5000 := by
    calc _ ≤ (e ^ 3 / 2 ^ 20 + 433) * (281474976710656 * 2 ^ 20 / (3 * p0 ^ 3)) := Nat.mul_le_mul_right _ c2
      _ = e ^ 3 / 2 ^ 20 * (281474976710656 * 2 ^ 20 / (3 * p0 ^ 3)) + 433 * (281474976710656 * 2 ^ 20 / (3 * p0 ^ 3)) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ r3le) _
  unfold laneVal
  rw [s1, s2] at *
  generalize e ^ 3 / 2 ^ 20 * (281474976710656 * 2 ^ 20 / (3 * p0 ^ 3)) = A at *
  generalize (e + δ) ^ 3 / 2 ^ 20 * (281474976710656 * 2 ^ 20 / (3 * p0 ^ 3)) = B at *
  generalize e * (281474976710656 / p0) = C at *
  generalize δ * (281474976710656 / p0) = Dd at *
  generalize e ^ 2 * (281474976710656 / (2 * p0 ^ 2)) = E at *
  generalize δ * ((2 * e + δ) * (281474976710656 / (2 * p0 ^ 2))) = F at *
  clear r1le r3le r2r1 c1 c2
  omega

theorem blockSpan_ok (tableOK : LogTableOK) {tg : ℕ → ℕ} {P U : ℕ} (hU : TagVec tg P U) :
    LeafOK tg 270336 (pairMax + 1) 2048 (blockSpan (V (fun _ => 1) 2048) (V posE 2048) (V (fun i => posE i ^ 2) 2048)
      (V (fun i => posE i ^ 3 / 2 ^ 20) 2048)
      (V (fun i => i) 2048) (V (fun i => 2 ^ (i % 64)) 2048) (V (fun i => 2 ^ 63 - 2 ^ (i % 64)) 2048)
      (V (fun _ => 1) 2048 * 9223372036854775808) (V (fun _ => 1) 64) U P) := by
  intro w bits hb h0 hp
  have hlim : pairMax ≤ upper := by decide
  obtain ⟨i0, hi0⟩ := Nat.exists_testBit_of_ne_zero h0
  have hlt : ∀ i, bits.testBit i = true → i < 2048 := by
    intro i hi
    by_contra hc
    rw [Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at hi
    exact Bool.false_ne_true hi
  have hval : ∀ i, Wheel.val6 0 (2048 * w + i) = 6144 * w + posE i := fun i => by
    rw [val6_word 2048 w i (by norm_num)]
  have hposE : ∀ i < 2048, posE i ≤ 6143 := by intro i hi; unfold posE; omega
  have hg0 := hp i0 hi0
  have hpm : pairMax = 3601229 := by decide
  have hw : 44 ≤ w := by
    have h1 := hg0.2.2.1
    rw [hval] at h1
    have := hposE i0 (hlt i0 hi0)
    omega
  have hw2 : 6144 * w ≤ 3601229 := by
    have h1 := hg0.2.1
    rw [hval, hpm] at h1
    omega
  have hp0u : 6144 * w ≤ upper := by unfold upper; omega
  have h25 : ∀ i < 2048, 25 * posE i ≤ 6144 * w := fun i hi => by have := hposE i hi; omega
  have hspan : ∀ U' P', blockSpan (V (fun _ => 1) 2048) (V posE 2048) (V (fun i => posE i ^ 2) 2048)
      (V (fun i => posE i ^ 3 / 2 ^ 20) 2048)
      (V (fun i => i) 2048) (V (fun i => 2 ^ (i % 64)) 2048) (V (fun i => 2 ^ 63 - 2 ^ (i % 64)) 2048)
      (V (fun _ => 1) 2048 * 9223372036854775808) (V (fun _ => 1) 64) U' P' w bits =
      blockX (V (fun _ => 1) 2048) (V posE 2048) (V (fun i => posE i ^ 2) 2048)
      (V (fun i => posE i ^ 3 / 2 ^ 20) 2048)
      (V (fun i => i) 2048) (V (fun i => 2 ^ (i % 64)) 2048) (V (fun i => 2 ^ 63 - 2 ^ (i % 64)) 2048)
      (V (fun _ => 1) 2048 * 9223372036854775808) (V (fun _ => 1) 64) U' P' w bits
      (V (fun i => laneVal 20 (scaledLog (6144 * w)).1 (6144 * w) (posE i)) 2048) := by
    intro U' P'
    unfold blockSpan
    simp only [Wheel.forceNat_eq]
    rw [← degVec20_val (show 2496 ≤ 6144 * w by omega) hp0u h25, fastLog_eq tableOK]
    rfl
  rw [hspan]
  have hlane : ∀ i < 2048, aLog (6144 * w + posE i) = laneVal 20 (scaledLog (6144 * w)).1 (6144 * w) (posE i) := by
    intro i hi
    have h1 := hposE i hi
    apply aLog_eq_lane
    · unfold aBase
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
    · rfl
    · unfold aPrec
      rw [ite_eq_right (by omega)]
  have hcut : ∀ i, cutoff < 6144 * w + posE i := fun i => by unfold cutoff; omega
  rw [blockX_val hU (fun i hi => laneVal_lt (by omega) hp0u (h25 i hi))
    (fun i hi => lane_step (by omega) hp0u hi) (by
      have h1 := hlane 0 (by norm_num)
      have h2 := offset_le_div (hcut 0) (show 6144 * w + posE 0 ≤ upper by unfold upper posE; omega)
      rw [h1] at h2
      exact h2)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  by_cases ht : bits.testBit i = true
  · rw [ite_eq_left ht, ite_eq_left ht]
    have e9 : degree (Wheel.val6 0 (2048 * w + i)) =
        laneVal 20 (scaledLog (6144 * w)).1 (6144 * w) (posE i) / 4294967296 - offset := by
      rw [hval]
      unfold degree
      rw [hlane i hi']
    rw [e9]
  · rw [ite_eq_right ht, ite_eq_right ht]

/-! The whole joint histogram. -/

theorem rangeMask_bits {j : ℕ} :
    primeBits.testBit j = true ↔
      j < 1200410 ∧ cutoff < Wheel.val6 0 j ∧ (Wheel.val6 0 j).Prime := by
  have hbl : blockLen = 2097152 := rfl
  unfold primeBits
  rw [Nat.testBit_and, Bool.and_eq_true, rangeMask_bit]
  constructor
  · rintro ⟨hs, h1, h2⟩
    rw [survivor_bit (show j < blockLen by omega)] at hs
    have hval : 6 * 0 = 0 := rfl
    rw [hval] at hs
    have hne : Wheel.val6 0 j ≠ 1 := by unfold Wheel.val6; omega
    have hr := hs.resolve_left hne
    have hle : Wheel.val6 0 j ≤ pairMax := by
      have hp : pairMax = 3601229 := by decide
      rw [hp]; unfold Wheel.val6; omega
    have hgt : cutoff < Wheel.val6 0 j := hr.trans_le (Nat.minFac_le (by unfold Wheel.val6; omega))
    exact ⟨h2, hgt, (prime_iff_rough hgt hle).mpr hr⟩
  · rintro ⟨h2, hgt, hp⟩
    rw [survivor_bit (show j < blockLen by omega)]
    refine ⟨Or.inr (by rw [Nat.mul_zero, hp.minFac_eq]; exact hgt), ?_, h2⟩
    by_contra h0
    have : j = 0 := by omega
    subst this
    have : Wheel.val6 0 0 = 1 := rfl
    rw [this] at hgt
    exact absurd hgt (by decide)

/-- The sum over the positions in an interval. -/
def segSum (tg : ℕ → ℕ) (s n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if s.testBit j = true then tg (Wheel.val6 0 j) * digitBase ^ degree (Wheel.val6 0 j) else 0

theorem tree_seg {tg : ℕ → ℕ} {lo hi L d s : ℕ} {leaf : ℕ → ℕ → ℕ} (hleaf : LeafOK tg lo hi L leaf)
    (hlt : s < 2 ^ (L * 2 ^ d)) (hs : ∀ i, s.testBit i = true → Good lo hi (Wheel.val6 0 i)) :
    spanVal (tree leaf L d 0 s) = segSum tg s (L * 2 ^ d) := by
  rw [tree_val hleaf d 0 s hlt (fun i hi => by rw [Nat.mul_zero, Nat.zero_add]; exact hs i hi)]
  unfold segSum
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_zero, Nat.zero_add]

theorem segSum_extend {tg : ℕ → ℕ} {s n m : ℕ} (hlt : s < 2 ^ n) (hnm : n ≤ m) : segSum tg s m = segSum tg s n := by
  unfold segSum
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hnm)
  intro i _ hni
  have h1 : n ≤ i := by
    by_contra h; exact hni (Finset.mem_range.mpr (by omega))
  rw [Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) h1))]
  simp

theorem shr_shl_bit (s k i : ℕ) : ((s >>> k) <<< k).testBit i = (decide (k ≤ i) && s.testBit i) := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : k ≤ i
  · simp [h, Nat.add_sub_cancel' h]
  · simp [h]

theorem tagVec_of {tg : ℕ → ℕ} {P : ℕ} (hP : 0 < P) (hlen : 2048 + P ≤ 16 * P) (htg : ∀ p, tg p < 2 ^ 53)
    (hper : ∀ j, tg (Wheel.val6 0 (j + P)) = tg (Wheel.val6 0 j)) :
    TagVec tg P (Wheel.repK 4 (V (fun j => tg (Wheel.val6 0 j)) P) (64 * P)) := by
  have hper2 : ∀ t j, tg (Wheel.val6 0 (j + t * P)) = tg (Wheel.val6 0 j) := by
    intro t
    induction t with
    | zero => intro j; rw [Nat.zero_mul, Nat.add_zero]
    | succ t ih => intro j; rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  have hmod : ∀ j k, tg (Wheel.val6 0 (j % P + k)) = tg (Wheel.val6 0 (j + k)) := by
    intro j k
    have h1 := hper2 (j / P) (j % P + k)
    rw [← h1]
    congr 2
    have := Nat.mod_add_div j P
    rw [Nat.mul_comm] at this
    omega
  have h64 : ∀ i < P, tg (Wheel.val6 0 i) < 2 ^ 64 := fun i _ => (htg _).trans (by norm_num)
  refine ⟨hP, htg, hmod, hlen, ?_⟩
  intro j hj
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Wheel.testBit_fld]
  by_cases hb : b < 64
  · simp only [hb, decide_true, Bool.true_and]
    have hfl := congrArg (fun x => x.testBit b) (fld_V h64 (j % P))
    rw [ite_eq_left (Nat.mod_lt j hP)] at hfl
    simp only [Wheel.testBit_fld, hb, decide_true, Bool.true_and] at hfl
    have hm0 := hmod j 0
    rw [Nat.add_zero, Nat.add_zero] at hm0
    rw [← hm0, ← hfl, Bool.eq_iff_iff, Wheel.testBit_repK]
    have hdm := Nat.mod_add_div j P
    constructor
    · rintro ⟨t, ht, hle, hbit⟩
      have h1 : V (fun j => tg (Wheel.val6 0 j)) P < 2 ^ (64 * P) := V_lt h64
      have h2 : 64 * j + b - 64 * P * t < 64 * P := by
        by_contra hc
        rw [Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at hbit
        exact Bool.false_ne_true hbit
      have h3 : t = j / P := by
        symm
        rw [Nat.div_eq_iff hP]
        have e : 64 * P * t = 64 * (t * P) := by ring
        rw [e] at hle h2
        constructor <;> omega
      have e : 64 * j + b - 64 * P * t = 64 * (j % P) + b := by
        rw [h3]
        have e1 : 64 * P * (j / P) = 64 * (P * (j / P)) := by ring
        rw [e1]; omega
      rw [← e]; exact hbit
    · intro h
      have e1 : 64 * P * (j / P) = 64 * (P * (j / P)) := by ring
      refine ⟨j / P, ?_, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hP]
        norm_num
        omega
      · rw [e1]; omega
      · rw [e1, show 64 * j + b - 64 * (P * (j / P)) = 64 * (j % P) + b by omega]
        exact h
  · simp only [hb, decide_false, Bool.false_and]
    symm
    exact Nat.testBit_lt_two_pow ((htg _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem lowTree_val (tableOK : LogTableOK) {tg : ℕ → ℕ} {P U lo hi L d s : ℕ} (hU : TagVec tg P U)
    (hL : L ≤ 64) (hL2 : L % 2 = 0)
    (hreg : ∀ w i, i < L → Good lo hi (Wheel.val6 0 (L * w + i)) →
      aBase (Wheel.val6 0 (L * w + i)) = 3 * L * w ∧ aPrec (Wheel.val6 0 (L * w + i)) = 0 ∧
      25 * (3 * L) ≤ 3 * L * w ∧ 2496 ≤ 3 * L * w)
    (hlt : s < 2 ^ (L * 2 ^ d)) (hs : ∀ i, s.testBit i = true → Good lo hi (Wheel.val6 0 i)) :
    spanVal (lowTree L d U P s) = segSum tg s (L * 2 ^ d) := by
  unfold lowTree
  simp only [Wheel.forceNat_eq, vec_eq]
  exact tree_seg (wordSpan_ok tableOK hU hL hL2 hreg) hlt hs

theorem joint_eq (tableOK : LogTableOK) {tg : ℕ → ℕ} {P : ℕ} (hP : 0 < P) (hlen : 2048 + P ≤ 16 * P)
    (htg : ∀ p, tg p < 2 ^ 53) (hper : ∀ j, tg (Wheel.val6 0 (j + P)) = tg (Wheel.val6 0 j)) :
    joint tg P = ∑ p ∈ primeBoxAll, tg p * digitBase ^ degree p := by
  classical
  have hU := tagVec_of hP hlen htg hper
  have hpm : pairMax = 3601229 := by decide
  have hbit := fun j => @rangeMask_bits j
  have hgood : ∀ j, primeBits.testBit j = true → cutoff < Wheel.val6 0 j ∧ Wheel.val6 0 j ≤ pairMax := by
    intro j hj
    obtain ⟨h1, h2, _⟩ := (hbit j).mp hj
    refine ⟨h2, ?_⟩
    rw [hpm]; unfold Wheel.val6; omega
  have hlt20 : primeBits < 2 ^ 1200410 := by
    unfold primeBits
    apply (Nat.and_le_right).trans_lt
    unfold rangeMask
    generalize hk : (1200410 : ℕ) = k
    exact Nat.sub_lt (by positivity) (by decide)
  set U := Wheel.repK 4 (V (fun j => tg (Wheel.val6 0 j)) P) (64 * P) with hUdef
  set s1 := primeBits &&& (2 ^ 4096 - 1) with hs1
  set s2 := (primeBits &&& (2 ^ 90112 - 1)) >>> 4096 <<< 4096 with hs2
  set s3 := primeBits >>> 90112 <<< 90112 with hs3
  have b1 : ∀ i, s1.testBit i = (decide (i < 4096) && primeBits.testBit i) := by
    intro i; rw [hs1, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
  have b2 : ∀ i, s2.testBit i = (decide (4096 ≤ i) && (decide (i < 90112) && primeBits.testBit i)) := by
    intro i; rw [hs2, shr_shl_bit, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
  have b3 : ∀ i, s3.testBit i = (decide (90112 ≤ i) && primeBits.testBit i) := by
    intro i; rw [hs3, shr_shl_bit]
  have l1 : s1 < 2 ^ 4096 := by
    rw [hs1, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
  have l2 : s2 < 2 ^ 90112 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [b2]; simp [Nat.not_lt.mpr hi]
  have l3 : s3 < 2 ^ 1200410 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [b3, Nat.testBit_lt_two_pow (hlt20.trans_le (Nat.pow_le_pow_right (by decide) hi))]; simp
  have e1 : spanVal (lowTree 32 7 U P s1) = segSum tg s1 1200410 := by
    rw [lowTree_val tableOK hU (lo := 0) (hi := 12288) (by norm_num) (by norm_num) ?_ (by norm_num; exact l1) ?_]
    · rw [← segSum_extend (n := 32 * 2 ^ 7) (m := 1200410) (by norm_num; exact l1) (by norm_num)]
    · intro w i hi hg
      obtain ⟨g1, _, _, g4⟩ := hg
      have hv := val6_word 32 w i (by norm_num)
      have g1' : 2500 < Wheel.val6 0 (32 * w + i) := g1
      have hpe : posE i ≤ 95 := by unfold posE; omega
      unfold aBase aPrec
      rw [ite_eq_left g4, ite_eq_left (by omega)]
      omega
    · intro i hi
      rw [b1, Bool.and_eq_true, decide_eq_true_iff] at hi
      obtain ⟨h1, h2⟩ := hgood i hi.2
      refine ⟨h1, h2, Nat.zero_le _, ?_⟩
      unfold Wheel.val6; omega
  have e2 : spanVal (lowTree 64 11 U P s2) = segSum tg s2 1200410 := by
    have l2' : s2 < 2 ^ (64 * 2 ^ 11) := l2.trans_le (Nat.pow_le_pow_right (by decide) (by norm_num))
    rw [lowTree_val tableOK hU (lo := 12288) (hi := 270336) (by norm_num) (by norm_num) ?_ l2' ?_]
    · rw [← segSum_extend (n := 64 * 2 ^ 11) (m := 1200410) l2' (by norm_num)]
    · intro w i hi hg
      obtain ⟨_, _, g3, g4⟩ := hg
      have hv := val6_word 64 w i (by norm_num)
      have hpe : posE i ≤ 191 := by unfold posE; omega
      unfold aBase aPrec
      rw [ite_eq_right (by omega), ite_eq_left g4, ite_eq_left g4]
      omega
    · intro i hi
      rw [b2, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hi
      obtain ⟨h1, h2⟩ := hgood i hi.2.2
      refine ⟨h1, h2, ?_, ?_⟩ <;> unfold Wheel.val6 <;> omega
  have e3 : spanVal (highPart U P primeBits) = segSum tg s3 1200410 := by
    have l3' : s3 < 2 ^ (2048 * 2 ^ 10) := l3.trans_le (Nat.pow_le_pow_right (by decide) (by norm_num))
    have e0 : highPart U P primeBits = tree (blockSpan (V (fun _ => 1) 2048) (V posE 2048) (V (fun i => posE i ^ 2) 2048)
      (V (fun i => posE i ^ 3 / 2 ^ 20) 2048)
      (V (fun i => i) 2048) (V (fun i => 2 ^ (i % 64)) 2048) (V (fun i => 2 ^ 63 - 2 ^ (i % 64)) 2048)
      (V (fun _ => 1) 2048 * 9223372036854775808) (V (fun _ => 1) 64) U P) 2048 10 0 s3 := by
      unfold highPart
      simp only [Wheel.forceNat_eq, vec_eq]
      rfl
    rw [e0, tree_seg (blockSpan_ok tableOK hU) l3' ?_]
    · rw [← segSum_extend (n := 1200410) (m := 2048 * 2 ^ 10) l3 (by norm_num)]
    · intro i hi
      rw [b3, Bool.and_eq_true, decide_eq_true_iff] at hi
      obtain ⟨h1, h2⟩ := hgood i hi.2
      refine ⟨h1, h2, ?_, by omega⟩
      unfold Wheel.val6; omega
  have hj : joint tg P = spanVal (lowTree 32 7 U P s1) + spanVal (lowTree 64 11 U P s2) +
      spanVal (highPart U P primeBits) := by
    unfold joint lowPart
    simp only [Wheel.forceNat_eq, vec_eq]
    rw [← mergeSpan_val, ← mergeSpan_val, digitBase_pow_shift]
    rfl
  rw [hj, e1, e2, e3]
  have hsum : segSum tg s1 1200410 + segSum tg s2 1200410 + segSum tg s3 1200410 = segSum tg primeBits 1200410 := by
    unfold segSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [b1, b2, b3]
    by_cases hp : primeBits.testBit i = true
    · by_cases h1 : i < 4096
      · have h2 : ¬ 4096 ≤ i := by omega
        have h3 : ¬ 90112 ≤ i := by omega
        simp [hp, h1, h2, h3]
      · by_cases h2 : i < 90112
        · have h3 : 4096 ≤ i := by omega
          have h4 : ¬ 90112 ≤ i := by omega
          simp [hp, h1, h2, h3, h4]
        · have h4 : 90112 ≤ i := by omega
          simp [hp, h1, h2, h4]
    · simp [hp]
  rw [hsum]
  unfold segSum
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => Wheel.val6 0 j) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hjr, hb⟩ := Finset.mem_filter.mp hj
    obtain ⟨h2, h3, h4⟩ := (hbit j).mp hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h3, h4⟩
    rw [hpm]; unfold Wheel.val6; omega
  · intro j1 _ j2 _ h
    unfold Wheel.val6 at h; omega
  · intro p hp
    obtain ⟨hpr, h3, h4⟩ := Finset.mem_filter.mp hp
    have hlt := Finset.mem_range.mp hpr
    rw [hpm] at hlt
    have h3' : 2500 < p := h3
    have h6 : p % 2 ≠ 0 := by
      intro h
      rcases (Nat.dvd_prime h4).mp (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
    have h7 : p % 3 ≠ 0 := by
      intro h
      rcases (Nat.dvd_prime h4).mp (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
    have hv : Wheel.val6 0 (p / 3) = p := by unfold Wheel.val6; omega
    refine ⟨p / 3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, hv⟩
    · omega
    · refine (hbit _).mpr ?_
      rw [hv]
      exact ⟨by omega, h3, h4⟩
  · intro j _; rfl

/-! Channels of the joint histogram. -/

theorem mem_boxAll {p : ℕ} : p ∈ primeBoxAll ↔ p ∈ Finset.range (pairMax + 1) ∧ cutoff < p ∧ p.Prime :=
  Finset.mem_filter

theorem mem_boxAt {q a p : ℕ} : p ∈ primeBoxAt pairMax q a ↔
    p ∈ Finset.range (pairMax + 1) ∧ cutoff < p ∧ p.Prime ∧ p % q = a := Finset.mem_filter

theorem tagOf_eq (ch : ℕ → ℕ) (w n p : ℕ) : tagOf ch w n p =
    ∑ k ∈ Finset.range n, if p % clsQ (ch k) = clsA (ch k) then 2 ^ (w * k) else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    show tagOf ch w n p + (if Nat.beq (p % clsQ (ch n)) (clsA (ch n)) = true then 2 ^ (w * n) else 0) = _
    congr 1
    by_cases h : p % clsQ (ch n) = clsA (ch n)
    · rw [ite_eq_left h, ite_eq_left (by rw [h]; exact Nat.beq_refl _)]
    · rw [ite_eq_right h, ite_eq_right (fun hb => h (Nat.eq_of_beq_eq_true hb))]

theorem tagOf_lt {ch : ℕ → ℕ} {w n : ℕ} (hw : 1 ≤ w) (hn : 1 ≤ n) (h : w * (n - 1) + 1 ≤ 53) (p : ℕ) :
    tagOf ch w n p < 2 ^ 53 := by
  have key : ∀ m, ∑ k ∈ Finset.range (m + 1), (if p % clsQ (ch k) = clsA (ch k) then 2 ^ (w * k) else 0) <
      2 ^ (w * m + 1) := by
    intro m
    induction m with
    | zero =>
      rw [Finset.sum_range_one]
      split_ifs <;> norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 : 2 ^ (w * m + 1) ≤ 2 ^ (w * (m + 1)) := Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_succ]; omega)
      have h2 : (if p % clsQ (ch (m + 1)) = clsA (ch (m + 1)) then 2 ^ (w * (m + 1)) else 0) ≤ 2 ^ (w * (m + 1)) := by
        split_ifs <;> simp
      have h3 : 2 ^ (w * (m + 1) + 1) = 2 ^ (w * (m + 1)) + 2 ^ (w * (m + 1)) := by rw [pow_succ]; ring
      rw [h3]
      omega
  rw [tagOf_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (key m).trans_le (Nat.pow_le_pow_right (by decide) (by simpa using h))

theorem tagOf_period {ch : ℕ → ℕ} {w n P : ℕ} (hP2 : P % 2 = 0) (hq : ∀ k < n, clsQ (ch k) ∣ 3 * P) (j : ℕ) :
    tagOf ch w n (Wheel.val6 0 (j + P)) = tagOf ch w n (Wheel.val6 0 j) := by
  rw [tagOf_eq, tagOf_eq]
  apply Finset.sum_congr rfl
  intro k hk
  have hv : Wheel.val6 0 (j + P) = Wheel.val6 0 j + 3 * P := by unfold Wheel.val6; omega
  obtain ⟨c, hc⟩ := hq k (Finset.mem_range.mp hk)
  rw [hv, hc, Nat.add_mul_mod_self_left]

theorem same_degree_close {p r : ℕ} (hp : cutoff < p) (hr : cutoff < r)
    (hP : p ≤ pairMax) (hR : r ≤ pairMax) (hpr : p ≤ r) (hdeg : degree p = degree r) :
    r < p + 77 := by
  have hlim : pairMax ≤ upper := by decide
  have b1 := (degreeBounds hp (hP.trans hlim)).1
  have b2 := (degreeBounds hr (hR.trans hlim)).2
  rw [hdeg] at b1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hlog : (logScale : ℝ) * Real.log ((r : ℝ) / p) ≤ (stride : ℝ) + degErr := by
    rw [Real.log_div hr0.ne' hp0.ne', mul_sub]
    linarith only [b1, b2]
  have hineq : ((r : ℝ) - p) / r ≤ Real.log ((r : ℝ) / p) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hp0 hr0)
    rw [Real.log_div hp0.ne' hr0.ne'] at h
    rw [Real.log_div hr0.ne' hp0.ne']
    have e : ((r : ℝ) - p) / r = 1 - p / r := by field_simp
    linarith only [h, e]
  have hmul := mul_le_mul_of_nonneg_left hineq (by positivity : (0 : ℝ) ≤ logScale)
  have hle : (logScale : ℝ) * (((r : ℝ) - p) / r) ≤ (stride : ℝ) + degErr := hmul.trans hlog
  have hmulR : (logScale : ℝ) * ((r : ℝ) - p) ≤ (r : ℝ) * ((stride : ℝ) + degErr) := by
    have hle' : (logScale : ℝ) * ((r : ℝ) - p) / r ≤ (stride : ℝ) + degErr := by rwa [← mul_div_assoc] at hle
    have := (div_le_iff₀ hr0).mp hle'
    linarith
  have hrMax : (r : ℝ) ≤ pairMax := by exact_mod_cast hR
  have hnum : (logScale : ℝ) * ((r : ℝ) - p) < (logScale : ℝ) * 77 := by
    have h1 : (r : ℝ) * ((stride : ℝ) + degErr) ≤ (pairMax : ℝ) * ((stride : ℝ) + degErr) :=
      mul_le_mul_of_nonneg_right hrMax (by positivity)
    have h2 : (pairMax : ℝ) * ((stride : ℝ) + degErr) < (logScale : ℝ) * 77 := by
      norm_num [pairMax, upper, cutoff, stride, degErr, logScale]
    linarith only [hmulR, h1, h2]
  have hlt : (r : ℝ) - p < 77 := lt_of_mul_lt_mul_left hnum (by positivity)
  have hlt' : (r : ℝ) < (p + 77 : ℕ) := by push_cast; linarith
  exact_mod_cast hlt'

/-- The step between candidates of one class. -/
def clsStep (c : ℕ) : ℕ := if clsQ c % 2 = 0 then clsQ c else 2 * clsQ c

theorem cls_range : ∀ c < 50, 9 ≤ clsQ c ∧ clsQ c ≤ 15 := by decide +kernel

theorem step_dvd {c p L : ℕ} (hc : c < 50) (hp2 : p % 2 = 1) (hL2 : L % 2 = 1) (hle : L ≤ p)
    (hm : p % clsQ c = L % clsQ c) : (p - L) % clsStep c = 0 := by
  obtain ⟨h9, h15⟩ := cls_range c hc
  unfold clsStep
  generalize clsQ c = q at *
  interval_cases q <;> norm_num <;> omega

def binCard (c d : ℕ) : ℕ := ((primeBox (clsQ c) (clsA c)).filter (fun p => degree p = d)).card

theorem binCard_le {c : ℕ} (hc : c < 50) (d : ℕ) : binCard c d ≤ 76 / clsStep c + 1 := by
  unfold binCard
  set S := (primeBox (clsQ c) (clsA c)).filter (fun p => degree p = d) with hS
  have hstep : 0 < clsStep c := by
    obtain ⟨h9, _⟩ := cls_range c hc
    unfold clsStep; split_ifs <;> omega
  by_cases hem : S = ∅
  · simp [hem]
  · obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hem
    set L := S.min' ⟨p0, hp0⟩ with hL
    have hfacts : ∀ p ∈ S, p ≤ pairMax ∧ cutoff < p ∧ p % 2 = 1 ∧ p % clsQ c = clsA c ∧ degree p = d := by
      intro p hp
      obtain ⟨hbox, hdeg⟩ := Finset.mem_filter.mp hp
      obtain ⟨hP, hcut, hpr, hmod⟩ := Finset.mem_filter.mp hbox
      refine ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hP), hcut, ?_, hmod, hdeg⟩
      rcases hpr.eq_two_or_odd with h | h
      · have : 2500 < p := hcut
        omega
      · exact h
    have hLf := hfacts L (Finset.min'_mem S ⟨p0, hp0⟩)
    have hclose : ∀ p ∈ S, L ≤ p ∧ p - L ≤ 76 ∧ (p - L) % clsStep c = 0 := by
      intro p hp
      have hf := hfacts p hp
      have hle : L ≤ p := Finset.min'_le S p hp
      have := same_degree_close hLf.2.1 hf.2.1 hLf.1 hf.1 hle (hLf.2.2.2.2.trans hf.2.2.2.2.symm)
      exact ⟨hle, by omega, step_dvd hc hf.2.2.1 hLf.2.2.1 hle (hf.2.2.2.1.trans hLf.2.2.2.1.symm)⟩
    calc S.card ≤ (Finset.range (76 / clsStep c + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun p => (p - L) / clsStep c)
          · intro p hp
            have := hclose p hp
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right this.2.1)))
          · intro p hp r hr he
            have h1 := hclose p hp
            have h2 := hclose r hr
            have e1 := Nat.div_add_mod (p - L) (clsStep c)
            have e2 := Nat.div_add_mod (r - L) (clsStep c)
            simp only at he
            rw [h1.2.2, he] at e1
            rw [h2.2.2] at e2
            omega
      _ = _ := Finset.card_range _

/-- Grouping by the degree. -/
theorem group_degree_gen (N : ℕ) (g : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, degree p < N) :
    ∑ p ∈ s, g p * digitBase ^ degree p =
      V (fun d => ∑ p ∈ s.filter (fun p => degree p = d), g p) N := by
  unfold V
  rw [← Finset.sum_fiberwise_of_maps_to (g := degree) (t := Finset.range N)
    (fun p hp => Finset.mem_range.mpr (hs p hp))]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [(Finset.mem_filter.mp hp).2]
  unfold digitBase
  rw [← pow_mul]

theorem group_degree (g : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, degree p < 1048576) :
    ∑ p ∈ s, g p * digitBase ^ degree p =
      V (fun d => ∑ p ∈ s.filter (fun p => degree p = d), g p) 1048576 := group_degree_gen _ g s hs

theorem hist_V (c : ℕ) : histogramAt (clsQ c) (clsA c) = V (binCard c) 1048576 := by
  unfold histogramAt
  rw [packed_def]
  have h := group_degree (fun _ => 1) (primeBoxAt pairMax (clsQ c) (clsA c)) (by
    intro p hp
    obtain ⟨hP, hcut, _, _⟩ := Finset.mem_filter.mp hp
    exact degree_lt hcut (Nat.lt_succ_iff.mp (Finset.mem_range.mp hP)))
  simp only [one_mul] at h
  rw [h]
  apply V_congr
  intro d _
  rw [← Finset.card_eq_sum_ones]
  rfl

theorem digit_sum {w : ℕ} {c : ℕ → ℕ} : ∀ n, (∀ k < n, c k < 2 ^ w) →
    (∑ k ∈ Finset.range n, c k * 2 ^ (w * k)) < 2 ^ (w * n) ∧
    ∀ k < n, (∑ k ∈ Finset.range n, c k * 2 ^ (w * k)) / 2 ^ (w * k) % 2 ^ w = c k := by
  intro n
  induction n with
  | zero => intro _; exact ⟨by simp, fun k hk => by omega⟩
  | succ n ih =>
    intro hc
    obtain ⟨h1, h2⟩ := ih fun k hk => hc k (by omega)
    have hcn := hc n (by omega)
    rw [Finset.sum_range_succ]
    constructor
    · calc _ < 2 ^ (w * n) + c n * 2 ^ (w * n) := Nat.add_lt_add_right h1 _
        _ = (c n + 1) * 2 ^ (w * n) := by ring
        _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ hcn
        _ = 2 ^ (w * (n + 1)) := by rw [← pow_add]; congr 1; ring
    · intro k hk
      by_cases he : k = n
      · subst he
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add, Nat.mod_eq_of_lt hcn]
      · have hkn : k < n := by omega
        obtain ⟨e, rfl⟩ : ∃ e, n = k + 1 + e := ⟨n - (k + 1), by omega⟩
        have e1 : c (k + 1 + e) * 2 ^ (w * (k + 1 + e)) = 2 ^ (w * k) * (2 ^ w * (c (k + 1 + e) * 2 ^ (w * e))) := by
          rw [show w * (k + 1 + e) = w * k + (w + w * e) by ring, pow_add, pow_add]; ring
        rw [e1, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left, h2 k hkn]

theorem V_shr_mask {f : ℕ → ℕ} {n s w : ℕ} (hf : ∀ i < n, f i < 2 ^ 64) (hs : s + w ≤ 64) :
    (V f n >>> s) &&& V (fun _ => 2 ^ w - 1) n = V (fun i => f i / 2 ^ s % 2 ^ w) n := by
  have hw : 2 ^ w - 1 < 2 ^ 64 := by
    have h1 : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 0 < 2 ^ w := by positivity
    omega
  rw [Nat.and_comm, V_land (fun _ _ => hw)]
  apply V_congr
  intro i hi
  rw [Nat.and_comm, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Wheel.testBit_fld, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases hj : j < w
  · have h1 := congrArg (fun x => x.testBit (s + j)) (fld_V hf i)
    simp only [ite_eq_left hi, Wheel.testBit_fld] at h1
    have h2 : s + j < 64 := by omega
    have h3 : j < 64 := by omega
    simp only [h2, decide_true, Bool.true_and] at h1
    simp only [hj, h3, decide_true, Bool.true_and, Bool.and_true]
    rw [← h1]
    congr 1
    ring
  · simp [hj]

theorem repK_mask {x : ℕ} (hx : x < 2 ^ 64) (K : ℕ) : Wheel.repK K x 64 = V (fun _ => x) (2 ^ K) := by
  apply eq_of_fld
  intro i
  rw [fld_V (fun _ _ => hx)]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Wheel.testBit_fld]
  by_cases hb : b < 64
  · simp only [hb, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, Wheel.testBit_repK]
    constructor
    · rintro ⟨t, ht, hle, hbit⟩
      have h2 : 64 * i + b - 64 * t < 64 := by
        by_contra hc
        rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))] at hbit
        exact Bool.false_ne_true hbit
      have h3 : t = i := by omega
      subst h3
      rw [ite_eq_left ht]
      rwa [Nat.add_sub_cancel_left] at hbit
    · intro h
      by_cases hi : i < 2 ^ K
      · rw [ite_eq_left hi] at h
        exact ⟨i, hi, by omega, by rwa [Nat.add_sub_cancel_left]⟩
      · rw [ite_eq_right hi, Nat.zero_testBit] at h
        exact absurd h Bool.false_ne_true
  · simp only [hb, decide_false, Bool.false_and]
    symm
    split_ifs
    · exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact Nat.zero_testBit _

/-- One channel of a joint histogram. -/
noncomputable def channel (J M w k : ℕ) : ℕ := Nat.land (Nat.shiftRight J (Nat.mul w k)) M

structure GroupOK (ch : ℕ → ℕ) (w n P : ℕ) : Prop where
  w1 : 1 ≤ w
  n1 : 1 ≤ n
  len : w * (n - 1) + 1 ≤ 53
  len2 : w * n ≤ 64
  P0 : 0 < P
  P1 : 2048 + P ≤ 16 * P
  P2 : P % 2 = 0
  dvd : ∀ k < n, clsQ (ch k) ∣ 3 * P
  lt : ∀ k < n, ch k < 50
  bin : ∀ k < n, 76 / clsStep (ch k) + 1 < 2 ^ w

theorem channel_eq (tableOK : LogTableOK) {ch : ℕ → ℕ} {w n P k : ℕ} (hG : GroupOK ch w n P) (hk : k < n) :
    channel (joint (tagOf ch w n) P) (Wheel.repK 20 (2 ^ w - 1) 64) w k =
      histogramAt (clsQ (ch k)) (clsA (ch k)) := by
  classical
  have hw64 : w ≤ 64 := by
    have := hG.len2; have := hG.n1
    calc w = w * 1 := (Nat.mul_one w).symm
      _ ≤ w * n := Nat.mul_le_mul_left _ hG.n1
      _ ≤ 64 := hG.len2
  have hmask : 2 ^ w - 1 < 2 ^ 64 := by
    have h1 : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw64
    have h2 : 0 < 2 ^ w := by positivity
    omega
  rw [joint_eq tableOK hG.P0 hG.P1 (tagOf_lt hG.w1 hG.n1 hG.len) (tagOf_period hG.P2 hG.dvd), repK_mask hmask]
  rw [group_degree (tagOf ch w n) primeBoxAll (by
    intro p hp
    obtain ⟨hP, hcut, _⟩ := Finset.mem_filter.mp hp
    exact degree_lt hcut (Nat.lt_succ_iff.mp (Finset.mem_range.mp hP)))]
  have hbin : ∀ d, (∑ p ∈ primeBoxAll.filter (fun p => degree p = d), tagOf ch w n p) =
      ∑ k ∈ Finset.range n, binCard (ch k) d * 2 ^ (w * k) := by
    intro d
    simp only [tagOf_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    refine congrArg (fun z => z * 2 ^ (w * k)) (congrArg Finset.card ?_)
    ext p
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, mem_boxAll, show primeBox (clsQ (ch k)) (clsA (ch k)) = primeBoxAt pairMax (clsQ (ch k)) (clsA (ch k)) from rfl, mem_boxAt]
    constructor
    · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
      exact ⟨⟨h1, h2, h3, h5⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3, h5⟩, h4⟩
      exact ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
  have hbd : ∀ d, ∀ k < n, binCard (ch k) d < 2 ^ w := fun d k hk =>
    (binCard_le (hG.lt k hk) d).trans_lt (hG.bin k hk)
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  unfold channel
  show (V _ 1048576 >>> (w * k)) &&& V (fun _ => 2 ^ w - 1) (2 ^ 20) = _
  rw [h20, V_shr_mask (by
      intro d _
      rw [hbin d]
      exact ((digit_sum n (hbd d)).1).trans_le (Nat.pow_le_pow_right (by decide) hG.len2))
    (by
      calc w * k + w = w * (k + 1) := by ring
        _ ≤ w * n := Nat.mul_le_mul_left _ hk
        _ ≤ 64 := hG.len2), hist_V]
  apply V_congr
  intro d _
  rw [hbin d]
  exact (digit_sum n (hbd d)).2 k hk

/-! Products of two histograms. -/

/-- The class of a residue. -/
def clsOf (q r : ℕ) : ℕ := ((List.range 50).find? (fun c => Nat.beq (clsQ c) q && Nat.beq (clsA c) r)).getD 0

/-- The class which completes `c1` to the class `c`. -/
def partner (c c1 : ℕ) : ℕ :=
  ((List.range 50).find? (fun c2 => Nat.beq (clsQ c2) (clsQ c) &&
    Nat.beq ((clsA c1 * clsA c2) % clsQ c) (clsA c))).getD 0

theorem clsOf_facts : ∀ c < 50, ∀ r < clsQ c, r.Coprime (clsQ c) →
    clsOf (clsQ c) r < 50 ∧ clsQ (clsOf (clsQ c) r) = clsQ c ∧ clsA (clsOf (clsQ c) r) = r := by
  decide +kernel

theorem clsOf_self : ∀ c < 50, clsOf (clsQ c) (clsA c) = c := by decide +kernel

theorem partner_facts : ∀ c < 50, ∀ c1 < 50, clsQ c1 = clsQ c →
    partner c c1 < 50 ∧ clsQ (partner c c1) = clsQ c ∧ (clsA c1 * clsA (partner c c1)) % clsQ c = clsA c := by
  decide +kernel

def clsMates (c : ℕ) : Finset ℕ := (Finset.range 50).filter (fun c1 => clsQ c1 = clsQ c)

theorem pair_poly {c : ℕ} (hc : c < 50) :
    packed (allPairBox (clsQ c) (clsA c)) digitBase totalDegree =
      ∑ c1 ∈ clsMates c, histogramAt (clsQ c1) (clsA c1) *
        histogramAt (clsQ (partner c c1)) (clsA (partner c c1)) := by
  classical
  obtain ⟨h9, h15⟩ := cls_range c hc
  set q := clsQ c with hq
  have hcop : ∀ p ∈ primeBoxAll, (p % q).Coprime q ∧ p % q < q := by
    intro p hp
    obtain ⟨_, hcut, hpr⟩ := Finset.mem_filter.mp hp
    exact ⟨prime_mod_coprime q hpr hcut (by omega) (by omega), Nat.mod_lt _ (by omega)⟩
  have h1 : packed (allPairBox q (clsA c)) digitBase totalDegree =
      ∑ p ∈ primeBoxAll, ∑ r ∈ primeBoxAll, if (p * r) % q = clsA c then digitBase ^ degree p * digitBase ^ degree r else 0 := by
    rw [packed_def, ← Finset.sum_product', ← Finset.sum_filter]
    have hset : allPairBox q (clsA c) = (primeBoxAll ×ˢ primeBoxAll).filter (fun u => (u.1 * u.2) % q = clsA c) := by
      ext ⟨p, r⟩
      rw [box_mem, Finset.mem_filter, Finset.mem_product, mem_boxAll, mem_boxAll, Finset.mem_range, Finset.mem_range,
        Nat.lt_succ_iff, Nat.lt_succ_iff]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
        exact ⟨⟨⟨h1, h3, h4⟩, ⟨h2, h5, h6⟩⟩, h7⟩
      · rintro ⟨⟨⟨h1, h3, h4⟩, ⟨h2, h5, h6⟩⟩, h7⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rw [hset]
    apply Finset.sum_congr rfl
    rintro ⟨p, r⟩ _
    unfold totalDegree
    rw [pow_add]
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (s := primeBoxAll) (t := clsMates c) (g := fun p => clsOf q (p % q)) (by
    intro p hp
    obtain ⟨hco, hlt⟩ := hcop p hp
    obtain ⟨f1, f2, _⟩ := clsOf_facts c hc (p % q) hlt hco
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr f1, f2⟩)]
  apply Finset.sum_congr rfl
  intro c1 hc1
  obtain ⟨hc1r, hc1q⟩ := Finset.mem_filter.mp hc1
  have hc150 := Finset.mem_range.mp hc1r
  obtain ⟨p1, p2, p3⟩ := partner_facts c hc c1 hc150 hc1q
  have hA1 := cls_facts2 c1 hc150
  have hA2 := cls_facts2 _ p1
  have hfib : primeBoxAll.filter (fun p => clsOf q (p % q) = c1) = primeBoxAt pairMax (clsQ c1) (clsA c1) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, he⟩
      obtain ⟨hco, hlt⟩ := hcop p hp
      obtain ⟨_, _, f3⟩ := clsOf_facts c hc (p % q) hlt hco
      obtain ⟨hr, hcut, hpr⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨hr, hcut, hpr, ?_⟩
      rw [hc1q, ← f3, he]
    · intro hp
      obtain ⟨hr, hcut, hpr, hm⟩ := Finset.mem_filter.mp hp
      refine ⟨Finset.mem_filter.mpr ⟨hr, hcut, hpr⟩, ?_⟩
      rw [hc1q] at hm
      rw [hm, hq, ← hc1q]
      exact clsOf_self c1 hc150
  have hbox2 : primeBoxAt pairMax (clsQ (partner c c1)) (clsA (partner c c1)) =
      primeBoxAll.filter (fun r => r % q = clsA (partner c c1)) := by
    ext r
    rw [Finset.mem_filter, mem_boxAll, mem_boxAt, p2]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, h3, h4⟩
  unfold histogramAt
  rw [packed_def, packed_def, Finset.sum_mul_sum, hfib, hbox2]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨_, _, _, hm⟩ := Finset.mem_filter.mp hp
  rw [hc1q] at hm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨_, hlt⟩ := hcop r hr
  have hiff : (p * r) % q = clsA c ↔ r % q = clsA (partner c c1) := by
    have e1 : (p * r) % q = (clsA c1 * (r % q)) % q := by
      rw [Nat.mul_mod, hm]
    rw [e1]
    have hco1 : Nat.Coprime q (clsA c1) := by
      have := hA1.2.1
      rw [hc1q] at this
      exact this.symm
    have hA2lt : clsA (partner c c1) < q := by have h5 := hA2.1; rw [p2] at h5; exact h5
    constructor
    · intro h
      have h2 : clsA c1 * (r % q) ≡ clsA c1 * clsA (partner c c1) [MOD q] := by
        unfold Nat.ModEq; rw [h, p3]
      have h3 := Nat.ModEq.cancel_left_of_coprime hco1 h2
      unfold Nat.ModEq at h3
      rwa [Nat.mod_mod, Nat.mod_eq_of_lt hA2lt] at h3
    · intro h
      rw [h, p3]
  by_cases h : r % q = clsA (partner c c1)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h2 => h (hiff.mp h2)), ite_eq_right h]



/-! The sweep over the knots, for one class. -/

def digitMod2 : ℕ := digitMod * digitMod
abbrev capPos : ℕ := 480000
def knotN (i : ℕ) : ℕ := 786432 * i

def cutDigits (x k : ℕ) : ℕ := x &&& ((1 <<< (64 * k)) - 1)
def dropDigits (x k : ℕ) : ℕ := x >>> (64 * k)

theorem cutDigits_eq (x k : ℕ) : cutDigits x k = x % digitBase ^ k := by
  unfold cutDigits digitBase
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, pow_mul]

theorem dropDigits_eq (x k : ℕ) : dropDigits x k = x / digitBase ^ k := by
  unfold dropDigits digitBase
  rw [Nat.shiftRight_eq_div_pow, pow_mul]

theorem cutDigits_nested (x a b : ℕ) (h : a ≤ b) :
    cutDigits (cutDigits x b) a = cutDigits x a := by
  simp only [cutDigits_eq]
  exact Nat.mod_mod_of_dvd x (pow_dvd_pow digitBase h)

theorem dropDigits_add (x a b : ℕ) :
    dropDigits (dropDigits x a) b = dropDigits x (a + b) := by
  unfold dropDigits
  rw [← Nat.shiftRight_add, ← Nat.mul_add]

theorem dropDigits_cutDigits (x a b : ℕ) (h : a ≤ b) :
    dropDigits (cutDigits x b) a = cutDigits (dropDigits x a) (b - a) := by
  simp only [cutDigits_eq, dropDigits_eq]
  have h1 : digitBase ^ b = digitBase ^ a * digitBase ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  rw [h1, Nat.mod_mul_right_div_self]

theorem cutDigits_split (x a b : ℕ) :
    cutDigits x (a + b) = cutDigits x a + digitBase ^ a * cutDigits (dropDigits x a) b := by
  simp only [cutDigits_eq, dropDigits_eq]
  have hdiv := (Nat.div_add_mod x (digitBase ^ a)).symm
  have h1 : x / digitBase ^ a = digitBase ^ b * (x / digitBase ^ a / digitBase ^ b) + (x / digitBase ^ a) % digitBase ^ b :=
    (Nat.div_add_mod _ _).symm
  have h2 : x = digitBase ^ (a + b) * (x / digitBase ^ a / digitBase ^ b) +
      (x % digitBase ^ a + digitBase ^ a * ((x / digitBase ^ a) % digitBase ^ b)) := by
    conv_lhs => rw [hdiv, h1]
    rw [pow_add]; ring
  have hlt : x % digitBase ^ a + digitBase ^ a * ((x / digitBase ^ a) % digitBase ^ b) < digitBase ^ (a + b) := by
    have hdb : 0 < digitBase := by norm_num [digitBase]
    have ha := Nat.mod_lt x (pow_pos hdb a)
    have hb := Nat.mod_lt (x / digitBase ^ a) (pow_pos hdb b)
    rw [pow_add]
    calc _ < digitBase ^ a + digitBase ^ a * ((x / digitBase ^ a) % digitBase ^ b) := Nat.add_lt_add_right ha _
      _ = digitBase ^ a * ((x / digitBase ^ a) % digitBase ^ b + 1) := by ring
      _ ≤ digitBase ^ a * digitBase ^ b := Nat.mul_le_mul_left _ hb
  conv_lhs => rw [h2]
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

def remStep (r part pos : ℕ) : ℕ :=
  Wheel.brk (Nat.mod (r + (Nat.mod part digitMod2) * (1 + digitMod * pos)) digitMod2)

theorem digitBase_pow_mod (pos : ℕ) :
    digitBase ^ pos % digitMod2 = (1 + digitMod * pos) % digitMod2 := by
  obtain ⟨k, hk⟩ := pow_digit_expansion digitMod pos
  have hbase : digitMod + 1 = digitBase := by norm_num [digitMod, digitBase]
  rw [hbase] at hk
  rw [hk, show digitMod ^ 2 = digitMod2 by rw [pow_two]; rfl]
  rw [show 1 + pos * digitMod + digitMod2 * k = (1 + digitMod * pos) + digitMod2 * k by ring,
    Nat.add_mul_mod_self_left]

theorem remStep_sound (P pos k : ℕ) :
    remStep (cutDigits P pos % digitMod2) (cutDigits (dropDigits P pos) k) pos =
      cutDigits P (pos + k) % digitMod2 := by
  unfold remStep
  rw [Wheel.brk_eq, cutDigits_split P pos k]
  change (cutDigits P pos % digitMod2 +
      (cutDigits (dropDigits P pos) k % digitMod2) * (1 + digitMod * pos)) % digitMod2 =
    (cutDigits P pos + digitBase ^ pos * cutDigits (dropDigits P pos) k) % digitMod2
  rw [Nat.add_mod (cutDigits P pos % digitMod2), Nat.mod_mod,
      Nat.mul_mod (cutDigits (dropDigits P pos) k % digitMod2), Nat.mod_mod,
      ← digitBase_pow_mod pos, ← Nat.mul_mod, Nat.mul_comm _ (digitBase ^ pos), ← Nat.add_mod]

structure WinSweep where
  pos : ℕ
  win : ℕ
  winLeft : ℕ
  suf : ℕ
  rem : ℕ

def TracksWin (P : ℕ) (s : WinSweep) : Prop :=
  s.win = cutDigits (dropDigits P s.pos) s.winLeft ∧
  s.suf = dropDigits P (s.pos + s.winLeft) ∧
  s.rem = cutDigits P s.pos % digitMod2

def initWinSweepAt (poly p0 : ℕ) : WinSweep :=
  let P := cutDigits poly capPos
  let initRem := Nat.mod (cutDigits P p0) digitMod2
  let suf0 := dropDigits P p0
  ⟨p0, 0, 0, suf0, initRem⟩

theorem initWinSweepAt_tracks (poly p0 : ℕ) :
    TracksWin (cutDigits poly capPos) (initWinSweepAt poly p0) := by
  unfold TracksWin initWinSweepAt
  simp only [Nat.add_zero, cutDigits_eq, pow_zero, Nat.mod_one, true_and]
  rfl

def winAdv (s : WinSweep) (steps : ℕ) : WinSweep × Bool :=
  if Nat.beq steps 0 then (s, true) else
  if Nat.ble steps s.winLeft then
    let part := cutDigits s.win steps
    (⟨s.pos + steps, dropDigits s.win steps, s.winLeft - steps, s.suf, remStep s.rem part s.pos⟩, true)
  else
    let need := steps - s.winLeft
    if Nat.ble need 128 then
      let rem1 := remStep s.rem s.win s.pos
      let pos1 := s.pos + s.winLeft
      let newWin := cutDigits s.suf 128
      let suf1 := dropDigits s.suf 128
      let part2 := cutDigits newWin need
      (⟨pos1 + need, dropDigits newWin need, 128 - need, suf1, remStep rem1 part2 pos1⟩, true)
    else (s, false)

theorem winAdv_tracks {P : ℕ} {s : WinSweep} {steps : ℕ}
    (ht : TracksWin P s) (hok : (winAdv s steps).2 = true) :
    TracksWin P (winAdv s steps).1 ∧ (winAdv s steps).1.pos = s.pos + steps := by
  obtain ⟨hwin, hsuf, hrem⟩ := ht
  unfold winAdv at hok ⊢
  by_cases hz : steps = 0
  · subst hz; simp [TracksWin, hwin, hsuf, hrem]
  · have hzf : Nat.beq steps 0 = false := Bool.eq_false_iff.mpr fun h => hz (Nat.eq_of_beq_eq_true h)
    rw [hzf] at hok ⊢; simp only [Bool.false_eq_true, ite_false] at hok ⊢
    by_cases hle : steps ≤ s.winLeft
    · rw [Nat.ble_eq_true_of_le hle] at hok ⊢; simp only [ite_true] at hok ⊢
      refine ⟨⟨?_, ?_, ?_⟩, trivial⟩
      · rw [hwin, dropDigits_cutDigits _ _ _ hle, dropDigits_add]
      · rw [hsuf, show s.pos + steps + (s.winLeft - steps) = s.pos + s.winLeft by omega]
      · rw [hwin, hrem, cutDigits_nested _ _ _ hle, remStep_sound]
    · have hlef : Nat.ble steps s.winLeft = false := Bool.eq_false_iff.mpr fun h => hle (Nat.le_of_ble_eq_true h)
      rw [hlef] at hok ⊢; simp only [Bool.false_eq_true, ite_false] at hok ⊢
      by_cases h128 : steps - s.winLeft ≤ 128
      · rw [Nat.ble_eq_true_of_le h128] at hok ⊢; simp only [ite_true] at hok ⊢
        refine ⟨⟨?_, ?_, ?_⟩, by omega⟩
        · rw [hsuf, dropDigits_cutDigits _ _ _ h128, dropDigits_add]
        · rw [hsuf, dropDigits_add, show s.pos + s.winLeft + (steps - s.winLeft) + (128 - (steps - s.winLeft)) =
            s.pos + s.winLeft + 128 by omega]
        · rw [hwin, hsuf, hrem, remStep_sound, cutDigits_nested _ _ _ h128, remStep_sound]
      · have h128f : Nat.ble (steps - s.winLeft) 128 = false := Bool.eq_false_iff.mpr fun h => h128 (Nat.le_of_ble_eq_true h)
        rw [h128f] at hok; simp at hok


theorem knotN_le {i : ℕ} (h : i ≤ lastKnot) : knotN i ≤ upper := by
  unfold knotN upper; unfold lastKnot at h; omega

noncomputable def pairSum (c i : ℕ) : ℝ := ∑ u ∈ largePairs (clsQ c) (knotN i) (clsA c), Real.log ((u.1 : ℝ) * u.2)

def MomentsAt (c i : ℕ) (low high : Moments) : Prop :=
  (weightUnits (2 * offset) stride low : ℝ) ≤ (logScale : ℝ) * pairSum c i ∧
  (logScale : ℝ) * pairSum c i ≤ ((weightUnits (2 * offset) stride high + pairWidth * high.count : ℕ) : ℝ)

def sweepStepAux (fit : ℕ → Moments → Moments → Bool) (j : ℕ) (rL rH : WinSweep × Bool)
    (k : WinSweep → WinSweep → Bool) : Bool :=
  if rL.2 then
    if rH.2 then
      if fit j ⟨Nat.mod rL.1.rem digitMod, rL.1.rem / digitMod⟩ ⟨Nat.mod rH.1.rem digitMod, rH.1.rem / digitMod⟩ then
        k rL.1 rH.1
      else false
    else false
  else false

def sweepStepCond (fit : ℕ → Moments → Moments → Bool) (j : ℕ) (sL sH : WinSweep) (lg : ℕ × ℕ)
    (k : WinSweep → WinSweep → Bool) : Bool :=
  let l := lg.1 / stride - (2 * offset + 3)
  let h := lg.2 / stride - 2 * offset
  if Nat.ble (2 * offset + 3) (lg.1 / stride) && Nat.ble sL.pos (l + 1) &&
     Nat.ble sH.pos (h + 1) && Nat.ble (h + 1) capPos && Nat.ble l h then
    sweepStepAux fit j (winAdv sL (l + 1 - sL.pos)) (winAdv sH (h + 1 - sH.pos)) k
  else false

def sweepKnots (fit : ℕ → Moments → Moments → Bool) : ℕ → ℕ → WinSweep → WinSweep → Bool
  | 0, _, _, _ => true
  | len + 1, j, sL, sH => sweepStepCond fit j sL sH (fastLog (knotN j)) (sweepKnots fit len (j + 1))

theorem if_eq_true_elim {b f : Bool} (h : (if b then f else false) = true) :
    b = true ∧ f = true := by
  cases b
  · simp at h
  · simpa using h

theorem sweepStepAux_sound {fit : ℕ → Moments → Moments → Bool} {c j poly l h : ℕ} {sL sH : WinSweep}
    {rL rH : WinSweep × Bool} {k : WinSweep → WinSweep → Bool}
    (hj_le : j ≤ lastKnot) (hj0 : 0 < j)
    (hp : poly = packed (allPairBox (clsQ c) (clsA c)) digitBase totalDegree)
    (hm' : 2 * offset + 3 ≤ (scaledLog (knotN j)).1 / stride)
    (hl_eq : l = loCut (knotN j)) (hh_eq : h = hiCut (knotN j))
    (hLle : sL.pos ≤ l + 1) (hHle : sH.pos ≤ h + 1) (hcap : h + 1 ≤ capPos) (hlh : l ≤ h)
    (hrL : rL = winAdv sL (l + 1 - sL.pos)) (hrH : rH = winAdv sH (h + 1 - sH.pos))
    (hTL : TracksWin (cutDigits poly capPos) sL) (hTH : TracksWin (cutDigits poly capPos) sH)
    (hok : sweepStepAux fit j rL rH k = true) :
    (∃ low high, MomentsAt c j low high ∧ fit j low high = true) ∧ ∃ sL' sH', TracksWin (cutDigits poly capPos) sL' ∧
      TracksWin (cutDigits poly capPos) sH' ∧ k sL' sH' = true := by
  unfold sweepStepAux at hok
  obtain ⟨hokL, hok⟩ := if_eq_true_elim hok
  obtain ⟨hokH, hok⟩ := if_eq_true_elim hok
  obtain ⟨hfit, hok⟩ := if_eq_true_elim hok
  subst hrL hrH
  have htL' := winAdv_tracks hTL hokL
  have htH' := winAdv_tracks hTH hokH
  have hposL : (winAdv sL (l + 1 - sL.pos)).1.pos = l + 1 := by rw [htL'.2, Nat.add_sub_of_le hLle]
  have hposH : (winAdv sH (h + 1 - sH.pos)).1.pos = h + 1 := by rw [htH'.2, Nat.add_sub_of_le hHle]
  have hlcap : l + 1 ≤ capPos := (Nat.succ_le_succ hlh).trans hcap
  have hdb : digitMod + 1 = digitBase :=
    Nat.sub_add_cancel (Nat.one_le_pow 64 2 (by decide))
  have hdm2 : digitMod ^ 2 = digitMod2 := pow_two digitMod
  have hremL : (winAdv sL (l + 1 - sL.pos)).1.rem = poly % (digitMod + 1) ^ (l + 1) % digitMod ^ 2 := by
    have := htL'.1.2.2
    rw [hposL, cutDigits_nested poly (l + 1) capPos hlcap, cutDigits_eq] at this
    rw [hdb, hdm2]; exact this
  have hremH : (winAdv sH (h + 1 - sH.pos)).1.rem = poly % (digitMod + 1) ^ (h + 1) % digitMod ^ 2 := by
    have := htH'.1.2.2
    rw [hposH, cutDigits_nested poly (h + 1) capPos hcap, cutDigits_eq] at this
    rw [hdb, hdm2]; exact this
  have hupper : knotN j ≤ upper := knotN_le hj_le
  have hposn : 0 < knotN j := by unfold knotN; omega
  have hpb := pairBounds_sound_at (clsQ c) (knotN j) (clsA c) hupper hposn hm'
  rw [← hp] at hpb
  have hmL_eq : (⟨Nat.mod (winAdv sL (l + 1 - sL.pos)).1.rem digitMod,
      (winAdv sL (l + 1 - sL.pos)).1.rem / digitMod⟩ : Moments) = momentsAt digitMod poly (loCut (knotN j)) := by
    rw [← hl_eq, momentsAt, hremL]; rfl
  have hmH_eq : (⟨Nat.mod (winAdv sH (h + 1 - sH.pos)).1.rem digitMod,
      (winAdv sH (h + 1 - sH.pos)).1.rem / digitMod⟩ : Moments) = momentsAt digitMod poly (hiCut (knotN j)) := by
    rw [← hh_eq, momentsAt, hremH]; rfl
  rw [hmL_eq, hmH_eq] at hfit
  exact ⟨⟨_, _, ⟨hpb.1, hpb.2⟩, hfit⟩, _, _, htL'.1, htH'.1, hok⟩

theorem sweepStepCond_sound {fit : ℕ → Moments → Moments → Bool} {c j poly : ℕ} {sL sH : WinSweep} {lg : ℕ × ℕ}
    {k : WinSweep → WinSweep → Bool}
    (hj_le : j ≤ lastKnot) (hj0 : 0 < j)
    (hp : poly = packed (allPairBox (clsQ c) (clsA c)) digitBase totalDegree)
    (hfl : lg = scaledLog (knotN j))
    (hTL : TracksWin (cutDigits poly capPos) sL)
    (hTH : TracksWin (cutDigits poly capPos) sH)
    (hok : sweepStepCond fit j sL sH lg k = true) :
    (∃ low high, MomentsAt c j low high ∧ fit j low high = true) ∧ ∃ sL' sH', TracksWin (cutDigits poly capPos) sL' ∧
      TracksWin (cutDigits poly capPos) sH' ∧ k sL' sH' = true := by
  unfold sweepStepCond at hok
  obtain ⟨hc, hok⟩ := if_eq_true_elim hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨hm, hLle⟩, hHle⟩, hcap⟩, hlh⟩ := hc
  exact sweepStepAux_sound hj_le hj0 hp (hfl ▸ hm)
    (by unfold loCut; rw [hfl]) (by unfold hiCut; rw [hfl])
    hLle hHle hcap hlh rfl rfl hTL hTH hok

theorem sweepKnots_sound (tableOK : LogTableOK) {fit : ℕ → Moments → Moments → Bool} {c poly : ℕ}
    (hp : poly = packed (allPairBox (clsQ c) (clsA c)) digitBase totalDegree) :
    ∀ len j sL sH, 0 < j → j + len ≤ lastKnot + 1 →
      TracksWin (cutDigits poly capPos) sL → TracksWin (cutDigits poly capPos) sH →
      sweepKnots fit len j sL sH = true →
      ∀ i, j ≤ i → i < j + len → ∃ low high, MomentsAt c i low high ∧ fit i low high = true := by
  intro len
  induction len with
  | zero => intro j _ _ _ _ _ _ _ i hl hr; omega
  | succ n ih =>
    intro j sL sH hj0 hlen hTL hTH hok
    obtain ⟨hnow, sL', sH', htL', htH', hk⟩ :=
      sweepStepCond_sound (by omega) hj0 hp (fastLog_eq tableOK (knotN j)) hTL hTH hok
    have hrest := ih (j + 1) sL' sH' (by omega) (by omega) htL' htH' hk
    intro i hi1 hi2
    by_cases he : i = j
    · exact he ▸ hnow
    · exact hrest i (by omega) (by omega)

/-- The whole sweep of one class. -/
def sweepClass (fit : ℕ → Moments → Moments → Bool) (poly : ℕ) : Bool :=
  let s := initWinSweepAt poly ((fastLog (knotN firstKnot)).1 / stride - (2 * offset + 3))
  sweepKnots fit 1274 firstKnot s s

theorem sweepClass_sound (tableOK : LogTableOK) {fit : ℕ → Moments → Moments → Bool} {c poly : ℕ}
    (hp : poly = packed (allPairBox (clsQ c) (clsA c)) digitBase totalDegree) (hok : sweepClass fit poly = true) :
    ∀ i, firstKnot ≤ i → i ≤ lastKnot → ∃ low high, MomentsAt c i low high ∧ fit i low high = true := by
  intro i h1 h2
  exact sweepKnots_sound tableOK hp 1274 firstKnot _ _ (by decide) (by decide)
    (initWinSweepAt_tracks poly _) (initWinSweepAt_tracks poly _) hok i h1 (by unfold firstKnot; unfold lastKnot at h2; omega)

/-! The final comparison at one knot. -/

/-- `clsPhi c` times the admissible error. -/
def phiE (c : ℕ) : ℕ := 357770 * clsPhi c - 786432

def knotFit (ctr : ℕ → ℕ → ℕ) (c i : ℕ) (low high : Moments) : Bool :=
  Nat.ble (2 * clsPhi c * 281474976710656 * (ctr i c * 4096 + clsBand c + smallCap))
    (2 * 281474976710656 * (knotN i + phiE c) + clsPhi c * weightUnits (2 * offset) stride low) &&
  Nat.ble (2 * 281474976710656 * knotN i + clsPhi c * (weightUnits (2 * offset) stride high + pairWidth * high.count) +
      2 * clsPhi c * 281474976710656 * clsBand c)
    (2 * clsPhi c * 281474976710656 * (ctr i c * 4096) + 2 * 281474976710656 * phiE c)

noncomputable def psiAP (q n a : ℕ) : ℝ :=
  ∑ k ∈ residuePrefix q n a, ArithmeticFunction.vonMangoldt k

theorem phi_facts : ∀ c < 50, 4 ≤ clsPhi c ∧ clsPhi c ≤ 12 := by decide +kernel

theorem knotFit_sound {ctr : ℕ → ℕ → ℕ} {c i : ℕ} {low high : Moments} (hc : c < 50)
    (hi0 : 0 < i) (hi : i ≤ lastKnot) (hr : RoughAt ctr c i) (hm : MomentsAt c i low high)
    (hf : knotFit ctr c i low high = true) :
    |psiAP (clsQ c) (knotN i) (clsA c) - (knotN i : ℝ) / clsPhi c| ≤ 357770 - 786432 / clsPhi c := by
  obtain ⟨hphi4, _⟩ := phi_facts c hc
  have hd := prefixDecomposition (q := clsQ c) (n := knotN i) (a := clsA c) (knotN_le hi)
  have hs := smallWeight_bounds (q := clsQ c) (n := knotN i) (a := clsA c) (by unfold knotN; omega) (knotN_le hi)
  have hre := roughPrefix_eq (q := clsQ c) (a := clsA c) (262144 * i)
  rw [show 3 * (262144 * i) = knotN i by unfold knotN; ring] at hre
  unfold RoughAt at hr
  rw [hre] at hr
  have hr' := abs_le.mp hr
  obtain ⟨hm1, hm2⟩ := hm
  unfold pairSum at hm1 hm2
  unfold psiAP
  rw [hd]
  set A := ∑ k ∈ residuePrefix (clsQ c) (knotN i) (clsA c), roughWeight k
  set B := ∑ u ∈ largePairs (clsQ c) (knotN i) (clsA c), Real.log ((u.1 : ℝ) * u.2)
  set D := ∑ k ∈ residuePrefix (clsQ c) (knotN i) (clsA c), smallWeight k
  simp only [knotFit, Bool.and_eq_true, Nat.ble_eq] at hf
  have hE : ((phiE c : ℕ) : ℝ) = 357770 * (clsPhi c : ℝ) - 786432 := by
    unfold phiE
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have f1 : (2 * (clsPhi c : ℝ) * 281474976710656 * ((ctr i c : ℝ) * 4096 + clsBand c + smallCap)) ≤
      2 * 281474976710656 * ((knotN i : ℝ) + phiE c) + (clsPhi c : ℝ) * (weightUnits (2 * offset) stride low : ℕ) := by
    exact_mod_cast hf.1
  have f2 : 2 * 281474976710656 * (knotN i : ℝ) + (clsPhi c : ℝ) *
      ((weightUnits (2 * offset) stride high + pairWidth * high.count : ℕ) : ℝ) +
      2 * (clsPhi c : ℝ) * 281474976710656 * clsBand c ≤
      2 * (clsPhi c : ℝ) * 281474976710656 * ((ctr i c : ℝ) * 4096) + 2 * 281474976710656 * phiE c := by
    exact_mod_cast hf.2
  rw [hE] at f1 f2
  have hlogs : (logScale : ℝ) = 281474976710656 := by norm_num [logScale]
  rw [hlogs] at hm1 hm2
  have hphi0 : (0 : ℝ) < clsPhi c := by exact_mod_cast (show 0 < clsPhi c by omega)
  set F : ℝ := (clsPhi c : ℝ) with hF
  set C : ℝ := (ctr i c : ℝ) with hC
  set R : ℝ := (clsBand c : ℝ) with hR
  set N : ℝ := (knotN i : ℝ) with hN
  set PL : ℝ := ((weightUnits (2 * offset) stride low : ℕ) : ℝ) with hPL
  set PH : ℝ := ((weightUnits (2 * offset) stride high + pairWidth * high.count : ℕ) : ℝ) with hPH
  set sc : ℝ := ((smallCap : ℕ) : ℝ) with hsc
  clear_value F C R N PL PH sc
  have g1 : F * PL ≤ F * (281474976710656 * B) := mul_le_mul_of_nonneg_left hm1 hphi0.le
  have g2 : F * (281474976710656 * B) ≤ F * PH := mul_le_mul_of_nonneg_left hm2 hphi0.le
  have u1 : F * (A - B / 2 + D) ≤ N + (357770 * F - 786432) := by
    have k1 : F * (A - C * 4096) ≤ F * R := mul_le_mul_of_nonneg_left hr'.2 hphi0.le
    have k2 : F * D ≤ F * sc := mul_le_mul_of_nonneg_left hs.2 hphi0.le
    linarith only [f1, g1, k1, k2]
  have u2 : N - (357770 * F - 786432) ≤ F * (A - B / 2 + D) := by
    have k1 : F * (-R) ≤ F * (A - C * 4096) := mul_le_mul_of_nonneg_left hr'.1 hphi0.le
    have k2 : F * 0 ≤ F * D := mul_le_mul_of_nonneg_left hs.1 hphi0.le
    linarith only [f2, g2, k1, k2]
  rw [abs_le]
  constructor
  · have e : -(357770 - 786432 / F) = (N - (357770 * F - 786432)) / F - N / F := by field_simp; ring
    rw [e]
    have : (N - (357770 * F - 786432)) / F ≤ A - B / 2 + D := by
      rw [div_le_iff₀ hphi0]; linarith
    linarith
  · have e : 357770 - 786432 / F = (N + (357770 * F - 786432)) / F - N / F := by field_simp; ring
    rw [e]
    have : A - B / 2 + D ≤ (N + (357770 * F - 786432)) / F := by
      rw [le_div_iff₀ hphi0]; linarith
    linarith

theorem psiAP_mono (q a : ℕ) {m n : ℕ} (h : m ≤ n) : psiAP q m a ≤ psiAP q n a := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨hk1, hk2⟩ := mem_residuePrefix.mp hk
    exact mem_residuePrefix.mpr ⟨hk1.trans h, hk2⟩
  · intro k _ _; exact ArithmeticFunction.vonMangoldt_nonneg

theorem four_sqrt_ge {n : ℕ} (hlo : 8000000000 ≤ n) :
    (357770 : ℝ) ≤ 4 * √(n : ℝ) := by
  have hnR : (8000000000 : ℝ) ≤ n := by exact_mod_cast hlo
  have hsq : (357770 : ℝ) ^ 2 ≤ (4 * √(n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

theorem between_knots {c : ℕ} (hc : c < 50)
    (hk : ∀ i, firstKnot ≤ i → i ≤ lastKnot →
      |psiAP (clsQ c) (knotN i) (clsA c) - (knotN i : ℝ) / clsPhi c| ≤ 357770 - 786432 / clsPhi c)
    {n : ℕ} (h1 : 8000000000 ≤ n) (h2 : n ≤ 9000000000) :
    |psiAP (clsQ c) n (clsA c) - (n : ℝ) / clsPhi c| ≤ 357770 := by
  obtain ⟨hphi4, _⟩ := phi_facts c hc
  have hphi0 : (0 : ℝ) < clsPhi c := by exact_mod_cast (show 0 < clsPhi c by omega)
  set i := n / 786432 with hi
  have i1 : firstKnot ≤ i := by unfold firstKnot; omega
  have i2 : i + 1 ≤ lastKnot := by unfold lastKnot; omega
  have bL := abs_le.mp (hk i i1 (by omega))
  have bR := abs_le.mp (hk (i + 1) (by omega) i2)
  have nl : knotN i ≤ n := by unfold knotN; omega
  have nr : n ≤ knotN (i + 1) := by unfold knotN; omega
  have mL := psiAP_mono (clsQ c) (clsA c) nl
  have mR := psiAP_mono (clsQ c) (clsA c) nr
  have e1 : (n : ℝ) / clsPhi c - (knotN i : ℝ) / clsPhi c ≤ 786432 / clsPhi c := by
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hphi0.le
    have : n ≤ knotN i + 786432 := by unfold knotN; omega
    have : (n : ℝ) ≤ (knotN i : ℝ) + 786432 := by exact_mod_cast this
    linarith
  have e2 : (knotN (i + 1) : ℝ) / clsPhi c - (n : ℝ) / clsPhi c ≤ 786432 / clsPhi c := by
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ hphi0.le
    have : knotN (i + 1) ≤ n + 786432 := by unfold knotN; omega
    have : (knotN (i + 1) : ℝ) ≤ (n : ℝ) + 786432 := by exact_mod_cast this
    linarith
  rw [abs_le]
  constructor <;> linarith only [bL.1, bL.2, bR.1, bR.2, mL, mR, e1, e2]

theorem class_of : ∀ q < 16, ∀ a < 16, (9 ≤ q ∧ a < q ∧ a.Coprime q) →
    clsOf q a < 50 ∧ clsQ (clsOf q a) = q ∧ clsA (clsOf q a) = a ∧ clsPhi (clsOf q a) = Nat.totient q := by
  decide +kernel

theorem final_from {ctr : ℕ → ℕ → ℕ}
    (hrough : ∀ c < 50, ∀ i, firstKnot ≤ i → i ≤ lastKnot → RoughAt ctr c i)
    (hpairs : ∀ c < 50, ∀ i, firstKnot ≤ i → i ≤ lastKnot →
      ∃ low high, MomentsAt c i low high ∧ knotFit ctr c i low high = true) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (15 : ℕ) → (8 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 →
      (8000000000 : ℕ) ≤ x3 → x3 ≤ (9000000000 : ℕ) →
      |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 := by
  intro q a n _ _ hq15 hq8 ha hcop hlo hhi
  obtain ⟨f1, f2, f3, f4⟩ := class_of q (by omega) a (by omega) ⟨by omega, ha, hcop⟩
  have h := between_knots f1 (fun i i1 i2 => by
    obtain ⟨low, high, hm, hf⟩ := hpairs _ f1 i i1 i2
    exact knotFit_sound f1 (by unfold firstKnot at i1; omega) i2 (hrough _ f1 i i1 i2) hm hf) hlo hhi
  rw [f2, f3, f4] at h
  have hlog : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hset : residuePrefix q n a = (Finset.range (n + 1)).filter (fun k => k % q = a % q) := by
    ext k
    rw [mem_residuePrefix, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.mod_eq_of_lt ha]
  unfold psiAP at h
  rw [hset] at h
  exact h.trans ((four_sqrt_ge hlo).trans (by linarith))

/-- The polynomial of one class from the channels of its group; the channels of one modulus start at `s`. -/
noncomputable def polyN (E : ℕ → ℕ) (c : ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun k ih acc =>
      Bool.rec (motive := fun _ => ℕ) (ih acc)
        (Wheel.forceNat (Nat.add acc (Nat.mul (E (Nat.min k (partner c k))) (E (Nat.max k (partner c k))))) fun a => ih a)
        (Nat.beq (clsQ k) (clsQ c))) n

theorem polyN_val (E : ℕ → ℕ) (c : ℕ) : ∀ n acc, polyN E c n acc =
    acc + ∑ k ∈ (Finset.range n).filter (fun k => clsQ k = clsQ c), E k * E (partner c k) := by
  intro n
  induction n with
  | zero => intro acc; simp [polyN]
  | succ n ih =>
    intro acc
    have hstep : polyN E c (n + 1) acc = if Nat.beq (clsQ n) (clsQ c) = true then
        polyN E c n (acc + E (Nat.min n (partner c n)) * E (Nat.max n (partner c n))) else polyN E c n acc := by
      rw [← boolRec_eq]
      show Bool.rec (motive := fun _ => ℕ) (polyN E c n acc)
        (Wheel.forceNat (acc + E (Nat.min n (partner c n)) * E (Nat.max n (partner c n))) fun a => polyN E c n a)
        (Nat.beq (clsQ n) (clsQ c)) = _
      rw [Wheel.forceNat_eq]
    rw [hstep, Finset.range_add_one, Finset.filter_insert]
    by_cases h : clsQ n = clsQ c
    · rw [ite_eq_left (by rw [h]; exact Nat.beq_refl _), ite_eq_left h, ih, Finset.sum_insert (by simp)]
      have hmm : E (Nat.min n (partner c n)) * E (Nat.max n (partner c n)) = E n * E (partner c n) := by
        rcases Nat.le_total n (partner c n) with hle | hle
        · rw [show Nat.min n (partner c n) = n from Nat.min_eq_left hle,
            show Nat.max n (partner c n) = partner c n from Nat.max_eq_right hle]
        · rw [show Nat.min n (partner c n) = partner c n from Nat.min_eq_right hle,
            show Nat.max n (partner c n) = n from Nat.max_eq_left hle, Nat.mul_comm]
      rw [hmm, Nat.add_assoc]
    · rw [ite_eq_right (fun hb => h (Nat.eq_of_beq_eq_true hb)), ite_eq_right h, ih]

/-- The checks for the classes `s, ..., s + n - 1`. -/
noncomputable def polyChecks (ctr : ℕ → ℕ → ℕ) (E : ℕ → ℕ) (s : ℕ) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun k ih => Bool.rec (motive := fun _ => Bool) false ih
      (Wheel.forceNat (polyN E (s + k) 50 0) fun P => sweepClass (knotFit ctr (s + k)) P)) n

/-- All the checks of one group. -/
noncomputable def groupCheck (ctr : ℕ → ℕ → ℕ) (ch inv : ℕ → ℕ) (w n P : ℕ) (k : (ℕ → ℕ) → Bool) : Bool :=
  Wheel.forceNat (joint (tagOf ch w n) P) fun J =>
  Wheel.forceNat (Wheel.repK 20 (2 ^ w - 1) 64) fun M =>
  k (fun c => channel J M w (inv c))

theorem polyChecks_sound (tableOK : LogTableOK) {ctr : ℕ → ℕ → ℕ} {E : ℕ → ℕ} {s : ℕ} :
    ∀ n, s + n ≤ 50 →
    (∀ c, s ≤ c → c < s + n → ∀ c1 < 50, clsQ c1 = clsQ c → E c1 = histogramAt (clsQ c1) (clsA c1)) →
    polyChecks ctr E s n = true →
    ∀ c, s ≤ c → c < s + n → ∀ i, firstKnot ≤ i → i ≤ lastKnot →
      ∃ low high, MomentsAt c i low high ∧ knotFit ctr c i low high = true := by
  intro n
  induction n with
  | zero => intro _ _ _ c h1 h2; omega
  | succ n ih =>
    intro hn hE hok c h1 h2 i i1 i2
    have hstep : polyChecks ctr E s (n + 1) =
        if (Wheel.forceNat (polyN E (s + n) 50 0) fun P => sweepClass (knotFit ctr (s + n)) P) = true then
          polyChecks ctr E s n else false := by
      rw [← boolRec_eq]; rfl
    rw [hstep, Wheel.forceNat_eq] at hok
    obtain ⟨hs1, hs2⟩ := if_eq_true_elim hok
    by_cases he : c = s + n
    · subst he
      refine sweepClass_sound tableOK ?_ hs1 i i1 i2
      rw [pair_poly (by omega), polyN_val, Nat.zero_add]
      unfold clsMates
      apply Finset.sum_congr rfl
      intro c1 hc1
      obtain ⟨hr, hq⟩ := Finset.mem_filter.mp hc1
      have hc150 := Finset.mem_range.mp hr
      obtain ⟨p1, p2, _⟩ := partner_facts (s + n) (by omega) c1 hc150 hq
      rw [hE (s + n) (by omega) (by omega) c1 hc150 hq, hE (s + n) (by omega) (by omega) _ p1 p2]
    · exact ih (by omega) (fun c h1 h2 => hE c h1 (by omega)) hs2 c h1 (by omega) i i1 i2

theorem groupCheck_sound (tableOK : LogTableOK) {ctr : ℕ → ℕ → ℕ} {ch inv : ℕ → ℕ} {w n P : ℕ}
    (hG : GroupOK ch w n P) {k : (ℕ → ℕ) → Bool} (hok : groupCheck ctr ch inv w n P k = true) :
    ∃ E : ℕ → ℕ, k E = true ∧ ∀ c, inv c < n → ch (inv c) = c → E c = histogramAt (clsQ c) (clsA c) := by
  unfold groupCheck at hok
  rw [Wheel.forceNat_eq, Wheel.forceNat_eq] at hok
  refine ⟨_, hok, fun c h1 h2 => ?_⟩
  show channel _ _ _ _ = _
  rw [channel_eq tableOK hG h1, h2]




/-! Centres for the rough sums at the knots. -/

def ctrPage (i : ℕ) : ℕ :=
  (if Nat.blt i 40 then (if Nat.blt i 20 then (if Nat.blt i 10 then (if Nat.blt i 5 then (if Nat.blt i 2 then (if Nat.blt i 1 then 0x1f1d1f1d211b1d1e2824272826291514151414151314141514143b39393a17171916171818161918393a3a3b2827262729271f1d1f1c201a1d1d2925272927291514141414151213141514133b393a3a17171916181819161918393b3a3b282826272a271f1d1f1d211b1d1e2824272826281514141314151213141513133b3a393917181917181919161919393b3a3b2727262629271f1d1f1c201b1c1d2924272926281514151415151314141514143b3a393a17171816181819161918393a3a3b2828262729271f1d1f1c201b1d1e2925282926281514151314151214141513133b3b3a3b171819161819191619193b3b3b3c282827272928201e1f1d211c1d1e2925282926291615151415161314151514153b3b3a3b181819171819191719193a3b3b3c282927272a281f1d1f1c201b1d1e2825272826281514151315151214141513143b3b3a3b171719161818191619183a3b3b3c2728262629271f1e1f1d211c1d1e2925272926291514141314151213141513143b3a3a3b181719171818191719193a3b3b3b2829272729271f1d1f1c201b1d1e2926272926291515151315161314151514143b3a3a3b18181917191919171a193a3b3b3c2829272729271f1e1f1d211c1d1e29272829262a1515151315151213151514143b3b3a3b171719161818191719193a3b3b3b282927282928201e201e221c1e1f2927282a272a1615161415161314151614153c3c3b3c181819171819191719193b3d3c3c292927282a28201e1f1d211c1d1e2926272926291515151315161314151514143c3c3b3b181819171919191819193b3c3c3c282827272927201e201e211d1e1f2927282927291514151314151213151514143c3c3b3c171818171819191719193b3c3c3c2929272829281f1e1f1d211c1d1e2a27282a27291615161415161314151614143c3c3b3c181819171919191719193b3c3c3c292927292a281f1f201e211c1e1f2927282a282a1515161415161314151614143c3c3b3c1918191719191a171a1a3b3c3c3c292927292a291f1e1f1d201c1d1e2926282927291514151314151313141513143c3b3b3c181818171819191719193b3b3c3c282927282a28
      else 0x1d1b1e1b1e181b1c2623252524261413131214141111121311113836353716161815171817151818353737392526232428241d1c1e1b1f191b1d2623252624261514141314141112131412123836363716161815161717141717353736392526232428251d1c1e1a1e181c1d26232526252614131412141411121314121238363537161618151717171517183537363a2626242528251d1c1e1b1f191b1d27232626252715141413141412121414131239373638171719151718171618183638383a2626242528251d1c1f1c1f191c1d2622252525261513141314141112131412123937363816161815161717151717363838392526232528241d1b1e1b1f191b1c2722252625261513141213141111131312123937363816161815161717151718363937392626242528241d1c1e1c20191c1d2723262625271514141314141213131413133937373817171916171818161818363938392626242529251d1c1e1b1f191b1c2723262725271513141313141212131413123937373816171815161717151718363838392626252628251d1c1e1c1f191c1d2823272724261513151314141212131512133a373838161718161717171618183638393a2727252629251e1d1f1c201a1d1d2723262725271513141313141212131513133a38383917171916171817161818373a393a2626242628251e1c1e1c20191c1d2723262825271513141313141112131413133a38383916171816171817151817373a393a2726252628251f1c1f1c201a1d1e2724262826281514151414151213141513133a383839161719161718181618183739393a2727252629251e1c1e1c1f191c1d2824272826281513151313141213141513133a383839171719161818181619183739393a2827252729261f1c1f1c201a1c1d2723262725271413141314141212131513143a383839161718161718171519183839393a2726252628261f1d201d201a1d1e2724272825281514151414151213141513143b39393a17171916181818161918393a3a3b2827252629261f1c1f1c201a1c1d2824272826281514141314141213141413133b39393917181916181819161918393a3a3b282725272926)
     else (if Nat.blt i 3 then 0x1c1a1c191d171a1b2421232323241412131113131011111210113533323315151614151616131716323433342324222226231c1a1c191c181b1b2422242322241412141214121111101310123634343315151714161717141717323435362324222326221c1a1c1a1d171a1b2421232422241512131113131111111311113634343415141613151616131616333535362324222226231c1a1c1a1e181b1b2421232423241512131113131011111310113534333515151713161616131717333534362324222226231b1a1c1a1d181a1b2422232523241512141113141112111311123634333516151714161717141717333535362425222326241c1b1d1a1e181a1b2522242523251512131113131011111311113634333515151614151716131717333535362425222326241b1a1c191d181b1b2421232423241412131114131011111411123634333515151714151716141717333535362325222226231c1b1d1a1e181a1c2522242524241512131214141112111311123735343616151815161717141717343536382425222326231c1b1d1b1d181b1c2522242524241412131213131112111311113735343615151714151716141616343636372425222327241c1b1d1a1e181a1c2522242524251513141214141112121412123735343616151715161717141717343636372426222427241c1b1d1b1e181b1c2623252525251513131214141112111411123735343616161815161817151717343736382526232428231c1a1d1a1e181b1c2522242524251513131114131011111411123735343616151714151716141717333636382425232327231c1b1e1b1e181b1c2523242624251513141214141112121411123735353616161714161717151717333636382426232327241c1b1e1b1e191c1d2523252624251413131214131112121311113836363716161815161717151818343836392526232428241c1b1e1b1e181b1c2623252625261514141314141112131412123836363715151715161716151717343736392526232428241d1c1e1b1f191b1d262424252425151314121414111212131212383635371616181516171715171735373739252523242724
      else (if Nat.blt i 4 then 0x1b181c181c161919211f222221221412121011130f11111210103231323014131412151514121515303131342121212024201a181c181c1618192120222221221411121011120e10111110103331323114141512151515131615303231342122212025211b181c191c17191a2220222222231412121111120f11121210103231323114141513151615131516303231342122212125211a181b181c1618192220222222231412121111120f11111210103232323114141513151614121615313231342223222125211b181c181c17191a2220222121221411111012120f11111310113231323114141513151615121615313231332222202024211a191b181c161a1a2220222222231412121112130f11111211113232323114151613151715131616313231352223212125211b191c181c17191a2220232222231412121011130f11111210103333333214141513151614121615323332352323212125211b191c191c171a1a2321232322241512121112121011121311113433333214151613151615131616323332352323212125221b191c181c17191a2321232222231412121112130f11111211103433323215151614151615141716323332352222222224211b191c191d181a1a2220222322231412121012120f11111310113432323214151513141615131616323332352223212125221b191b181c17191a2320232322241512121112131011111211113433323215151614151615131616323332342323212125221b191c191c171a1a2321232323241412121012121011111211103532333215151614151715131716323332352323212225221c1a1c191c181a1b2321232323241513131112121011111310113533333314151613151615131616333433352423222226231c191c191c171a1a2320232222241512131112131011111311113533333314151614151715131616333433352323212125221c1a1c191d181b1b2321232323241412121112121011111211113533333315161714151716141717333433352323212126221b191b191c171a1a242123232324151213111313101111131111343333331415161315161613161632353335232422222523
       else 0x19161a181b151618201e202120211411111010110f0f10100f0f2f2f302e141314121415131214142d2f2f31201f1f20231f19171b181a161718201e20201f201310111010120e101010100f2f2f302e131313121315131115142e2f2f311f1e2020221f19171b171b151718201e1f2120211310111011110e1010110f102f2f302e141314121415131115142e2f2f31201f1f20231f19171b171b161718201e1f2120211310121011120f101010100f2f2f2f2d141314121515131214142e2f2e31201f1f20232019171a171a151818201e1f2120211310111010110e0f1010100f302f302d141314121415121115142e2f2e31201f1f20232019171b181b151717211f202021211310121111110f0f0f110f103030302e141314121415131215142e30303120201f20241f1a181b181b161718201e1f2020211310121010120f10101110103030302e141414131415131215142e303031201f1f1f231f19171b171b151718201e1f2120221310111011110e1010110f103030302e131314121415131115142f302f3220201f2024201a181b181b151718211f202121211411121010120f10111110103130302e141414131415141215142e30303220201f20242019171b181b151817211f202221211311121010110f1011110f103130302e141415131516141215152e3030312021202024201a181b181c1617182120202120211310121011110f1010110f103131312e131314121415141216142e3031322121202025201a181c181b161819211f202120211411121010120f11111110103131312f141314131415141216152f31303320211f1f24201a171b171c151718211f202120211311110f10120f1010110f103130312f141415131516151215152f3130322021201f24201a171c181c161819211f212220221412121011120f11111210103130312f131314121415141215152f312f332021202024201a171b181b1618182120222221221411111011120f11111110103130312f141315121516141216152f3130332121212025211a181c181c1618192220212220221411111011120f101112101031303130141415131516151315152f313033202121202420)))
    else (if Nat.blt i 7 then (if Nat.blt i 6 then 0x18151917191416161e1c1d1e1e20110f100e10100d0f0f100e0f2d2c2d2a121113111213121115132b2d2b2d1d1d1e1c211e17141917191415161e1c1e1e1e201210110f0f110e0f0f0f0f0f2d2c2d2a121114121313121114132b2c2c2d1e1d1e1d211e18151917191416171f1c1e1e1e20120f100e0f110e0f0f0f0f0e2c2c2d29121113111213121115122b2c2c2f1e1d1e1d221e18151917191516171f1d1e1e1e1f110f110f10110e0e0f0f0e0f2d2d2e29121114111213121115132a2c2d2e1e1e1e1e221d17151917191416171e1c1e1e1e201210110f0f110e0f0f0f0f0f2e2d2e2b121214121313131114132c2d2d2f1e1e1e1d211d18151a17191516171f1c1e1e1e201210100f10110d0f0f100f0f2e2d2e2a121214111213121015122c2d2d2e1e1e1e1e221d181519171a1416161f1d1f1f1e201310110f10110e0f0f100f0f2e2d2e2b121214121313121115132c2d2d2f1e1e1e1e221e18151a171a1416171f1d1f201f201210100f0f110e0f0f100f0f2e2d2d2b131214121313131114132b2e2d2e1e1f1f1e221e171619171a1417171f1d1e1f1e1f1210100f10110f0e0f100f0f2e2d2d2b121214121213121115132b2e2d2f1e1e1e1e211d18161a171a1416171f1d1e201f201310110f10120e0f10100f0f2f2e2e2c131214121314131115132c2e2e301e1e1e1e221e18161a17191517171f1d1e201e201210100f0f110e0f0f0f0f0f2f2e2e2c131314121413131114142d2e2e2f1f1e1e1f221e181619171a1516171f1d1f201f211310111010110f1010100f0f2e2e2e2c121213121313131015132d2e2e2f1f1e1f1f221f18171a181a151717201e1f1f1e201310110f10110e0f10100f0f2f2e2f2c131313121414131115132d2e2e2f1f1f1f20231e18161a171a1517171f1d1e201f211210100f10110e0f10100f102e2d2f2d131314121413131214142d2e2e301f1e1e1f221e18161a181b151718201d1f201f211311111010120f101010100f2f2e302d131313121314131115142c2e2e311f1e1f20221e19171b171a151718201e1f2020211310100f10110e1010100f0f2f2f302d131313121315131115142d2e2f311f1f1f20231f
      else 0x16131714181215141c1a1c1c1d1e110e0f0e0e100e0f0e0e0d0d29292a27101012101012110f1412282a282a1c1c1c1b1f1b16131715181315151c1b1d1c1c1e100e0f0d0e100e0e0e0f0d0e29292b27111013101113110f1412282a292b1b1b1d1c1f1b17141814181316151b1a1c1c1c1e110f0f0e0e110d0f0e0f0e0d2b292b281111130f101211101412282a292b1c1c1c1a1f1c16131815181315151b1a1c1d1d1f100e0f0d0f100d0e0e0f0e0e2b292b28111012101112110f1412292b292b1c1c1c1b1f1c17141815181315151c1a1c1d1d1f110f100e0e100e0e0d0f0d0e2b292b28101013101113110f1413292b292b1c1c1d1b201c17141715181315151c1b1d1c1c1e110e0f0e0e110e0f0e0f0e0e2b292a2911111310101211101413292b292b1d1c1d1c201c17141815191315151d1b1c1c1d1f110e0f0d0f100e0e0d0f0e0e2b2a2a29101012101013110f1412292b292b1c1c1c1b1f1c16141815181316161c1b1d1d1d1f110f100e0e110e0f0e0f0e0e2c2a2b2911111311111311101513292b292c1c1c1d1c201d17141815191415151c1b1d1d1d20110e100e0e100e0f0e0e0e0e2c2b2b2a121113101012121014132a2b2a2c1d1c1d1c201d17141916181416161d1b1d1d1e20110f100e0f100e0e0e0f0e0e2c2b2c29111012101113110f14132a2c2a2c1d1c1d1c201d17141815191315151d1b1e1d1c1f110f100e0f110e0f0f0f0e0e2c2b2b29111113111113121015132a2c2a2c1c1c1e1d1f1d17141916191415161d1b1d1d1d1f110f100d0f100d0e0e0f0e0f2c2b2b29111113101113121114132a2c2a2c1c1c1d1c1f1d16131815191416151d1c1d1d1d1f120f110e0f110e0f0f0f0f0e2c2b2b2a111112111113111015122a2c2a2c1d1d1d1c201e17141916191416161e1c1d1e1d1f110f100e0f110d0e0f0e0f0e2d2b2c29111113111114121015132a2c2a2d1d1d1e1c211e17151917191416161e1c1e1d1e20110f110f0f100e0e0e0f0f0e2d2c2d2a121113121213121114132b2c2b2d1d1d1e1d211d17141916191415161e1c1d1d1d1f120f110f0f110d0f0f0f0f0e2d2c2d2a111113111113111015132b2d2b2e1d1d1d1c211d)
     else (if Nat.blt i 8 then 0x15121614161214141a181a1a1a1d100e0d0d0d100d0e0d0e0e0d28262925110f120f0e11100f1311252726291b1b1a181d1a15131613151314141b181a1a1a1d0f0e0d0c0e100d0d0d0e0d0e27272926100f110f0e12100e1311272727281b1b1a191d1a15121614161213131b191b1a1b1d100e0e0d0d0f0d0d0c0e0d0d27272926110f120f0e12110e1311272827281b1b1a191e1b15131614151214141b191b1a1a1d100e0e0c0d100d0e0d0e0e0d272729261110120f0e11110f1312272727281b1b1a191d1a14121614161215131a181a1a1a1d100e0d0c0d0f0c0e0d0f0d0d27272926100f110f0e12100e1311262727281b1b1a181d1a15131714161214141b191b1b1b1d100e0e0d0d0f0d0e0e0e0e0d27272926110f120f0f12100f13122628272a1b1b1a191e1b14141614161215151b191b1b1b1e100e0e0d0c100d0e0e0e0d0d29272a261110120f0f12100f13122628272a1b1b1b191e1b15131714161214141b1a1b1a1c1e0f0e0f0d0d0f0d0e0d0e0d0d29282927100f120f0f12100e14122728282a1b1c1b1a1f1a15131715161315151b1a1a1b1b1d100e0e0d0d100d0f0e0e0d0d28272927110f120f0f12100f13122729282a1b1b1a191e1b15131614161214141b191b1b1b1d100d0e0d0e0f0d0e0e0f0d0e292829271110120f0e12110f13122728282a1b1b1b191e1b15131714161214151b1a1b1b1c1d100e0f0d0d0f0e0f0e0f0e0d28282927110f120f0f12100e14122728282a1b1c1b191e1c15141714171215151b1a1b1c1c1e100e0e0d0d100d0e0e0e0d0d29282827110f12101012110f13122729282b1b1c1b1a1f1c15131714171214151b1a1c1b1c1d100d0f0e0e0f0e0e0d0f0d0e2a282a271110120f0f12110f14122728292b1b1c1c1a1f1b16141815171315151b191b1b1c1d110e0f0e0d100d0f0e0e0e0d2a282a28101011101012110f1412282a292b1b1b1c1a1e1b16131714181214151b1a1c1c1c1e100e0e0d0e100d0f0e0f0d0e29292a28111012101013110f1412282a282b1b1c1c1a1f1c16141715171315151b1a1c1c1c1e110f0f0e0e0f0e0f0e0e0e0e29292a27111113100f1211101412282a292b1c1c1c1a1f1c
      else (if Nat.blt i 9 then 0x131215121511121219171917191b0e0d0d0c0d0e0d0d0c0c0b0c242425240f0e100e0e110f0e111023242425181919171c19131115121511121219171918191a0f0d0d0c0c0f0c0d0d0c0c0c252425240f0e0f0e0e100f0f121124252526181819181b19131215131511121318161918191b0e0d0d0c0d0e0c0d0c0d0c0d242425240f0e0f0e0e100f0e121024252526181918171b19131115121511131218161918191b0f0e0e0c0d0e0d0d0d0c0c0c252425240f0f100f0e110f0f111024252425191919171c19141215131511121319161a191a1b0f0d0d0c0d0f0c0d0c0c0c0c25242524100e0f0e0e100f0f121123252427191a19171c1a141216121511131319171a18191b0e0d0d0c0d0e0d0d0c0d0b0c262526230f0e100e0e110e0e121024252527191a19171d1914121512151113121a1719181a1b0f0d0d0c0d0f0c0d0d0d0c0c26252624100e100f0e110f0e111125262527191919171c191412161315121313191719191a1c0f0d0d0c0e0f0c0d0d0e0c0d26252625100e100e0e110f0f121125262526191a19181c1913121512151113131a1719191a1c0f0e0d0c0d0e0d0c0c0e0b0c26252625100e100e0e110f0e121024262527191a19181c1a14121613151213131a171a181a1d0f0d0d0c0d0f0c0d0d0d0c0c26252625100f110f0e110f0e1211252625271a1a19181d1913131513151114141a181a191a1c0f0d0d0b0e0e0d0d0d0e0c0d27252725100e100e0e11100f121125262528191a1a191c1914121613161113131a1719191a1d0f0e0d0c0d0f0d0e0d0e0d0d27262725100f110f0e110f0e1311242626281a1a19181c1915131614161214131a181a191a1d0f0d0d0c0e0f0c0d0d0e0d0d27262725100f110f0e120f0e1211252826281a1b1a181c1914121513161114131a181a191a1d100e0e0c0e0e0d0d0c0e0d0d26262825100f110e0e11100f1211252826271b1b1a181c1a15131614151214131b181b191a1c0f0e0d0c0d0f0d0d0d0e0d0d272628250f0f110f0e11100e1311252726271b1c1a191d1914121613161214131b191a191a1c0f0d0d0c0d0f0d0d0d0e0d0d27262825101012100e12100e1211252727281a1b1a181c1a
       else 0x11111312130f10101715171618180e0b0b0b0d0d0b0c0c0c0b0c232222210e0d0e0d0e0f0d0d100f2022232317171715191712111412130f11111715171618190e0c0c0b0c0d0b0c0b0c0a0c222222200e0e0f0d0e100e0e100f20222323171817151a1711101412140f11101716181618190e0c0c0b0c0e0b0c0c0c0b0b222222200f0d0e0d0e0f0e0e100f20222323171817151a1611111412130f11111716181617190d0b0b0b0d0d0b0c0c0c0b0c232223200e0e0f0d0e100e0d100f20222324171717161a1712111512141011111716171618190e0c0c0b0c0d0b0d0c0c0b0c232323200e0e0f0e0e100e0e100f20222424171817151a17111014131410111117161816181a0e0c0c0b0d0e0b0c0c0c0b0c232323200f0d0f0d0d0f0e0e100f21232424171817151a17121115131310111118161816181a0f0c0d0c0c0d0c0c0c0c0b0c232323210e0e0f0e0d100e0e110f21232324171817161b18111014121410121118161916171a0e0c0c0b0c0d0c0d0c0c0c0c232323210e0e100e0e100e0e100f21232324181918161b17121115121410111118161817171a0e0c0c0b0d0d0c0d0b0c0b0c232323210f0e0f0d0d100e0e101021232325171817151a18121114121410121218151817181a0e0d0d0c0c0d0c0d0c0c0c0c242324210e0e0f0d0e100e0e110f21232325181817161a18121015121511111118161917181a0e0c0c0b0d0e0c0d0c0c0c0d242424220f0e100e0e100e0e101023232425181818161a18131115121411121219161917191b0d0c0d0c0d0e0c0d0b0c0c0c242424220f0e0f0e0d0f0e0f111023242425181918171b18121114121410121119171917181a0e0d0d0b0c0e0c0d0c0b0c0c242424220f0e100e0e100e0e111023242425171819171b18121115131411121218161817181a0e0c0c0b0d0e0c0d0c0c0c0d242324220f0e100e0e100e0e111022242424181818161a19121214121510131218161917191b0e0d0d0c0d0e0c0e0c0c0c0c232424220f0e0f0d0d100f0f111022242425181818171b19131115121510121218161917191b0e0d0d0c0d0e0c0d0c0c0c0d242426220f0e0f0e0e100e0e121022242526181818171b19))))
   else (if Nat.blt i 15 then (if Nat.blt i 12 then (if Nat.blt i 11 then 0x110f1211110e10101614151415160d0b0b0a0b0d0a0c0b0a0a09201f1f1d0d0c0d0c0c0f0d0d0f0f1e1f2020151615141814100f1111120e10101615151415170c0b0b0a0c0d0a0c0b0b0a0a201f1f1d0c0c0d0c0c0f0d0c0e0e1e1f2021151615131715100f1211110e0f101514151415170d0c0b0b0b0c0a0c0b0b0b0a211f201d0c0c0d0c0d0e0d0d0f0f1e1f2021151615131815110f1311120f10101514161516170c0b0b0a0c0d090b0b0b0a0b2120201e0d0c0d0c0c0f0d0d0f0f1e1f2121151715141815100f1211120e0f101615161417170c0b0c0b0c0d0a0b0b0b0a0a2120201e0d0c0d0c0d0f0d0c0f0e1f1f212116171614181411101312120f0f101615161516170d0c0b0b0b0d0a0c0b0a0a0a2120201e0d0d0e0d0d0e0d0d0f0f1f1f2121151616141815100f1211120e10101615161516170c0b0b0b0c0d0a0b0b0b0a0b2120201e0d0c0d0c0c0f0d0d0f0f1e1f2121161615131815110f1312110e10101614151616170d0c0b0b0c0d0a0c0c0b0b0a211f201e0c0d0d0d0d0f0d0d100f1e1f212216161613181612101312120f10111615161617170d0b0b0b0c0d0a0c0c0b0a0b2220211e0d0d0e0d0d0f0d0d0f0f1e1f2322161716131916110f1312120f0f101615171517170c0b0b0b0c0d0b0c0b0b0a0b2220211f0d0c0d0d0d0f0e0d0f0f201f222217171714191512101312120f10111715171517170d0c0b0b0c0d0a0c0c0b0b0b2220211f0d0c0d0d0d0f0d0d100f20202222161617141816110f1312130e10101615161617170d0b0b0b0c0d0a0c0c0b0a0c2220211f0d0d0e0e0e0f0d0d0f0f1f20222216171614191612101412120f10101615171618170e0c0c0c0c0d0a0b0b0b0a0b2220221f0e0c0d0d0d0f0e0e10101f20222217171714191611101312130e11111615171518180d0c0b0b0d0d0a0c0c0b0b0c2320221f0d0d0e0d0d100d0d100f2020222317171714191612101312130f10101716171617170d0b0c0c0c0d0b0c0b0b0a0b2321221f0d0d0e0d0e0f0d0e0f0f1f202323171817151a1612111411130f11111716171618180e0c0c0c0c0e0b0c0c0b0b0b232123200e0d0e0d0d0f0e0e101020212323161717141917
      else 0xf0f110f120c100f1413131415160d0a0b090b0c090b0b0a0a091e1e1e1b0c0c0d0c0c0d0d0c0e0e1b1e1e1e131514121714100e1110110d0f0e1413131415160d0a0b090b0c080c0b0a0a0a1f1f1e1b0c0b0c0b0b0e0c0b0e0e1c1e1f1e141514121714100e110f120d0f0f1413141314150c0a0b0a0b0c090b0a0a0a0a1f1f1e1b0c0b0d0b0c0e0c0c0d0e1d1e1e1e141514131713100e1010120d0f0e1514141415150d0a0b090b0d090c0b0a0a091f1f1e1b0c0c0d0c0c0d0d0c0e0e1d1f1f1d141515131713100f1110110d0f0f1413131415150c0a0a090b0c090c0a0a0a0a1f1e1e1c0c0b0c0b0b0e0c0b0e0e1d1f1f1d141514121713100f1110120d100f1513141415160d0a0b0a0a0c090b0a0a0a0a1e1e1e1c0c0c0d0b0c0f0d0c0d0d1d1e1f1f141514121714100f1110110d0f0e1514141415160c0a0b0a0b0d090c0a0b0a0a1f1e1f1c0c0c0d0c0c0e0d0c0e0e1d1f1f1e141614131813110f1110110e100f1514141414160c0a0c0a0b0c090c0a0a0a0a201f1f1b0c0b0d0b0c0e0c0c0e0e1d1e201e151615141813100e1110120d0f0f1515141415160d0b0b0a0b0c090c0b0a0a091f1f1f1d0c0c0d0b0c0f0c0c0d0e1e1e1f1e141514131814110f1111120e0f0f1414141415160c0a0b090c0d080c0a0b0a0a1f1f1f1d0d0c0d0c0c0e0d0d0e0e1d1f201e141614131814100e1110120d100f1414141515160d0b0b0a0b0c090b0a0a0a091f1f1f1c0d0b0d0b0c0e0d0d0e0f1d1f1f1e141615131814110f1111110e0f0f1514151415160c0b0b0a0c0d090c0b0b0a0a1f1f1f1c0c0c0d0b0c0e0c0c0e0e1d1f1f1f141615141813100f1110120d10101514151415160c0a0b0a0b0d0a0c0a0b0a0a201f201c0c0d0d0c0d0e0d0d0e0e1d1f1f20141515141813100f1111110e0f0f1615141415170d0b0b0a0b0c090c0b0a0b0a201f201d0d0c0d0b0c0e0d0d0f0f1d1f2020141615131814110f1210120e10101514141516170c0b0b0a0c0d090c0b0b0a0a20201f1d0c0c0d0c0c0f0d0c0e0e1e1e2020141615131815100e1111120e10101514151516170d0b0c0b0b0c0a0c0a0a0a0a201f1f1d0c0c0d0c0d0e0d0d0f0e1e1f2020151615131815)
     else (if Nat.blt i 13 then 0xf0c100e100c0e0e1312121212140b090a09090b090a0a0a09091d1d1b180c0b0c0b0a0d0c0b0c0c1a1c1b1c131513101512100d100d110c0e0e1312111313140c0a0a08090b080b0a0a0a081d1c1b1a0c0b0c0b0a0c0c0c0c0d1b1c1b1c1214131015120f0d100e110c0f0e1311121313150b0a0a080a0b080b0a0a09091d1c1b1a0b0b0b0b0a0d0b0b0d0d1b1d1c1c121513101613100e100e110c0e0e1312121313150c0a0a09090b090a0a0a09091d1c1b1a0b0b0c0c0b0d0c0c0c0c1b1d1c1c1215131016130f0e100e110b0f0e1312121314150c0a0a080a0c080b0a0b09091d1c1b190c0b0c0b0a0c0c0c0d0d1a1d1b1d1215131116120f0d100e110c0e0d1412131213140b0909080a0c090b0a0a09091e1c1c190b0a0c0b0a0d0b0b0d0d1a1d1b1d121414111612100e110e110c0f0e1412121213150c0a0a09090b080b0b0a0a081e1d1c190c0b0c0b0a0d0c0c0c0c1a1d1c1d121413101613100d100e110c0e0e1312121314150c0a0a080a0c080b0a0a09091e1d1c1a0c0b0c0b0a0d0c0c0d0d1b1d1d1d121513101613100e110f110c0f0e1413131214150b090a090a0c090b0a0a09091e1d1d1a0b0a0c0b0b0d0c0b0e0d1b1e1c1c1315141117120f0d100e110c100d1413131213140c0a0a080b0c080b0b0a0a0a1d1d1d1a0c0b0c0c0b0d0c0c0d0d1b1e1c1c131514111712100e100f110c0f0e1413131214150c090a080b0c090b0b0a09091d1d1d1a0c0b0c0b0a0d0c0c0d0d1b1e1d1d1314141216130f0e100e120c0f0e1413121314150d0a0b090a0c080c0b0a0a091e1d1d1a0c0b0c0b0b0e0c0b0d0e1b1e1c1d1315131117130f0d100f110c0f0e1413131314150c090a080b0c080c0b0a0a091e1e1e1a0c0b0c0b0b0e0c0b0d0d1b1e1e1d131513111714100e1110110d0f0f1413131315160c090b090b0c090b0a0a09091e1e1e1b0c0c0d0c0b0d0d0c0e0d1c1f1e1e141514121813100e110f120c100e1413141314150d0a0a090a0d080c0b090a091e1e1e1b0c0b0c0b0b0d0c0b0e0e1c1e1e1e131415121713100e1110110d0f0e1513131314160c090a080b0c090b0b0a0a0a1e1e1e1b0c0b0d0b0b0e0c0c0d0d1c1e1e1d131414121714
      else (if Nat.blt i 14 then 0xe0c0f0c0f0b0d0d1110111111130b080807090b070a090909091b1b19170a0a0a0a090b0a0a0b0d181a191a1112110f13110e0c0e0d0f0b0e0d1110111112130b080907090b080a090908091b1b19170b0b0b0b0a0c0b0b0b0c191a1a1a1213120f13100e0c0f0d0f0b0e0d1211111111130c0909070a0b070a0a0909091b1a19170b0b0b0a090b0b0b0b0c191b19191213121014110e0c0e0d100b0e0d1211111111130b0908070a0b080a0a0909091b1a18170b0a0b0a090b0a0a0c0d181b191a1112121013110e0c0f0d0f0b0d0d1110111112130c090907090a080a090908081c1a19170b0b0b0b090c0a0b0b0c181a1a1a1113120f13110f0c0f0d0f0c0e0d1111111212140b0909070a0b080a0a0a09091c1b1a170b0b0b0a090b0b0c0c0c181a1a1a1213120f14110e0c0f0d0f0b0e0d1111111113140b090a08090b090a090908091c1b19180b0a0b0a0a0c0a0b0c0c191a1a1a1214120f14110f0d0f0e0f0b0e0d1211121112130b0a09070a0b080a0a0a09091c1b1a180b0b0b0b0a0c0b0b0c0c191b1a1b1214131014110e0d0f0d100b0e0e1211111212140a0909070a0b090a0a0a08091c1a1a180b0b0b0b090b0b0b0c0c191b1a1c1213120f14110f0c0f0e0f0b0e0e1111111213140b0a0a08090b0909090908091d1b1b180b0a0b0b090c0b0a0c0d191b1a1c1213131014110f0d100d100c0e0e1211111213140b0909070a0b080a0a0a09091c1c1b180b0b0b0b0a0c0b0a0c0c191b1b1c1214131014110f0c0f0e0f0b0e0e1212121212140b090a080a0b090a0a0909091c1c1b190c0b0c0b090b0c0b0c0d1a1b1b1c1214131015110f0d100e100c0e0e1212121213140c0a0908090b080b0a0909081c1c1b190b0a0b0b0a0c0b0a0d0d1a1c1b1c1114131114110e0c0f0d110b0f0d1312111212150b0909080a0b090a0a0a09091c1c1b180c0b0b0b0a0c0b0b0c0c1a1c1a1c1214130f15120f0c100e100c0e0e1211121213150c0a0a08090b080a090a09091c1c1b190c0b0c0b090c0c0b0c0d1a1c1a1d1215131015120f0d0f0d110b0f0e1212121213150c0a0a080a0c080b0a0a09091d1b1b190b0b0c0b0a0c0b0b0d0d1a1c1a1c121513101512
       else 0xc0b0e0b0e090d0c100f10110f110b0908070a09060a090908081a1816150b0a0a09090b0a0a0b0c161817191012110e130f0d0b0f0c0d0a0d0c10100f1110110a0808070909070a080808081a1816150a0a090a090b09090a0c1618171a0f12110d120f0d0c0e0b0e0a0d0d100f101110110b09090709090709080807081b1817150a0a0a0a090c0a090b0b1618171a1012110d12100d0c0e0c0d0a0d0c100f101010120b080807090a070a090908091b1917150a0b0a09090b0a0a0b0c161818191012120e120f0e0c0f0b0e0b0d0d100f101110110b0809070909070a080808081b1917160a0a090a090b0a090b0c181818191012120e130f0d0b0e0c0d0a0e0c110f111110120b0809070a09070a090908091b1917160a0a0a0a0a0c0a090b0b1719181a1012120f12100e0c0f0c0e0b0d0d1110101111120b080807090a080a090908081a1917160b0a0a0a090b0b0a0b0c171918191012110e12100d0c0e0c0e0a0d0d100f101111120b0909070909070a080808081b1917160a0a0a0a090b0a090b0c1719181a1012110e13100d0c0f0c0e0a0d0c110f101111120b080907090a070a090909081c1917150a0a0a0b0a0c0a0a0b0b1719181a1013110f130f0e0c0f0c0f0b0d0d1110101110120b080908090a080a090908081b1a18150a0b0b0a090b0b0a0b0c1719191a1113120f13100e0b0f0c0e0b0d0c1110111111120b0809070909070b090809081b1a17160a0a0a0a090b0a0a0b0c181818191012121012100e0c0f0c0f0b0d0d110f101111120b080907090a070a090908091b1a17160a0b0a0b090c0a0a0b0b1819181a1012110f13110d0b0e0c0f0a0d0c110f101211130c090907090a080a080908081a1a18160a0b0b0a090b0b0a0b0c181919191112110f13110e0c0f0d0f0b0d0d110f111111120b0809070a0b070a090909091a1a18160a0b0a0b090b0a0a0b0c171a181a1112110f13100d0c0e0c0f0a0d0d1210111111120b080806090b080a090908091b1a19150a0b0b0b090c0a0a0b0c171a181a1112120f13110e0c0e0d0f0b0d0d1210111111120b090907090a070b0a0909081b1b19160b0b0b0a090b0b0b0b0c1819191a1112110f1311)))
    else (if Nat.blt i 17 then (if Nat.blt i 16 then 0xc0a0d0c0d0a0c0b0e0e0e100f100b0808070709050907080707181615140a0a0909090a08080a0b141616180e11100c110f0b0b0d0b0d090c0c0e0e0f1010100a080807080a050908080708181616140a0a0908080b09090b0b141616180e11110c110f0c0a0e0b0d090b0b0e0f0f100f100a080908080906090808070818171614090a0908090b08080a0b141617170f11110c110f0c0b0e0b0d0a0c0c0f0f10100f100b0808070809050a08090808181716150a0a0909090a09090a0b151616180e11110d110f0c0a0e0b0d090c0b0f0f0f110f100a0808070809060908080708181716140a0a0a08090a09090b0b151717180f11110c11100d0b0e0b0d0a0c0c0f0e0f110f110b08090708090609080807081817161509090909090b09080a0c151716180f11110c11100c0b0e0b0e090c0c0f0f10100f100b0808070909050a08080808181715140a0a0a09090a09080a0b151716190f11110d110f0c0a0e0c0d090c0b0f0f10100f100a0708060809060a08080708191616140a0a0a08090a09090a0b151716180e10110d110f0d0b0e0b0d0a0c0c0f100f100f100b080907080905090808070819171614090a0909090a09090a0b151617180f11110c110f0c0a0e0c0d090d0b0e0f10110f100a0808060809050a08080808191716140a0a09090a0a09090a0b151617180f11110d120f0d0b0e0c0d0a0c0c0f0f10100f100a0809070809060908080708191716140a0a0a08090a090a0b0b161717180f11110d120f0c0b0d0b0d090d0d0f0f10100f100b0808070908060a08090808191716140a0a0909090b09090a0c151716190f11110d120f0d0a0e0c0d0a0c0c0f0f10100f110a08080609090709080808081a1717140a0a0909090a09090b0b151716190e11110e110f0c0b0e0b0e090c0d10100f1110110b09080708090609080807081a1717140b0a0a09090b09090b0b151716190f11110d120f0d0b0e0b0d090c0c0f0f0f1110110b0808070909060a090908081a1816140a0a0909090b09080a0c151717190f11110d120f0d0b0f0b0e0a0c0c0f0f101110120a08090709090709080808081a1817150a0a090a090a0a090a0b161717190f12120e120f
      else 0xa0a0c0b0c080c0a0d0e0e0e0e0e0908070507090509070707071813131209080808080a08080a0b121515150e0e0f0c0f0e0b090c0b0c090b0a0e0e0d0e0f0f0a08080608090508070706081814131209080808090908080a0a121515150e0f0e0b100d0b0a0d0b0c090c0a0d0d0d0f0f0f0a0807060709050907070707181413130a080808080a09080a0b131515150e0f0e0b100e0a090c0b0c080c0a0d0d0e0e0f0f0908080607090508060706071814131309080808080a0807090b131615150f100e0b110d0b0a0d0b0c090b0a0d0e0e0f0e0f0a08080607080509070707081714131209080808080a09080a0b121615160f100f0b110d0a0a0c0b0d080c0b0e0e0e0f0e0f090807060709060907070607181414130a080807080a09080a0b121615160e100f0b100e0b0a0c0b0c090b0a0e0e0d0f0f100a09080707090508070706071814141209080907080a08080a0b131515160e100f0b100e0b0a0d0b0c090b0b0e0d0d0f0f100908080707090509070706081815141209090908080a09080a0b131516160e100f0b100e0b0a0d0b0c090c0a0e0e0e0e0f10090808070709050907070607181514130a080808080a09080a0b141516150f11100b100d0b0a0d0c0c090b0b0e0e0e0f0f100a08080708090509080807081815141309090908080b0808090c141616150f11100c110e0b0a0c0b0d090c0b0e0e0d0f0f100908080707090609080806071715141309090908080a08080a0b141616160e100f0b100e0b0a0d0c0c090b0b0e0e0e0f0f100a0808070709050907080607181515130a090808080a09090a0c131616170e10100b100e0c0b0d0b0d090c0b0e0e0e0f10100a08080708090509080807071816151309090908080b0808090c131516170f11100c100d0b0a0d0b0c090c0b0e0e0e0f0f1009080807080906090808060718161514090a0909080a09080a0b141616170f11100c110e0c0a0d0b0d090c0b0e0f0e100f100a0808070808050908080708181614140a090808080a09080a0c141616160e10110c100f0b0a0d0b0c090c0b0f0f0e100f100a08080608090609080807081816151409090908080b08080a0c141616170e11100b100f)
     else (if Nat.blt i 18 then 0xa080b0a0b070b0a0c0d0c0e0e0e090807060708040807060706161311110907070607080809090a101313140d0e0d0a0f0d0a080c0a0c070a0a0c0d0c0d0e0e090708060708050807060605161312110808080608080808090a111314140e0e0d0b100c0a080b0b0b070b0a0c0d0c0d0e0e0a08070607080408070607061613111109080807080808080909111414140e0f0e0b100c0a080c0b0b080a0a0d0d0c0e0e0e0908070507090508070606061613111109080806070809080a09111413150d0e0e0b0f0c0a090b0a0c080b0b0d0d0c0e0e0e0a0808060608050807060606171312110908080608090808090a111413150d0e0d0b0f0d0a080c0b0b080a0a0c0d0c0d0e0f090807050709040807060707171412100908080708080808090a111414150e0f0e0b0f0c0b080c0a0c090b0a0d0d0c0d0d0e0908080607080508070606061614121109080806080909080a0a111314140e0f0e0b0f0c0a080c0a0b080b0a0d0d0d0e0e0e0a0807060708050908070707161412110808080708090808090a121414150d0e0e0b0f0d0a090c0b0c080a0a0d0e0c0e0e0e090807050708050807060706161412110908080708080908090a121414160e0e0d0b0f0d09090c0a0b080b0b0c0d0d0e0d0e0a09080606080508070606061613111109080806080908080a0a111413150e0e0e0b0f0d0a090c0b0c080a0a0d0d0d0d0e0f0a0807060708050908060707181412110808080708090808090b111414150e0f0e0b0f0c0b090d0a0c090b0a0d0d0d0e0e0e090708060709050807060606171412110908090708090808090a111414150e0f0e0c100d0a090d0b0b080b0a0e0e0d0e0e0e0a08080607080508070706071814121209080807080a08080a0a121414160e0f0e0c0f0d0b090d0b0c080b0b0e0e0d0e0e0f0a08080607090509070706071814121208090807080a0808090b121514150f0f0e0b0f0d0a0a0c0b0b080b0b0d0e0d0e0f0e090708060709050807060606171312120909090808090808090a121514160e0f0e0b100c0b090d0b0c090b0a0d0e0d0e0e0e0a08080607080509080707071713121209080807080909080a0b121515150f0f0e0c100d
      else (if Nat.blt i 19 then 0x8070b090b0809090b0c0c0c0c0c08080605060704070606040613120f0f080807060607070808090f1111120b0e0c0a0d0b08080b090a070a0a0b0c0b0c0c0c08070604060804080706050513120f0f080706060607080807090f1211130c0e0b090d0b08070b0a0b0709090b0b0b0d0c0c09080705060704080705050513120f0f0707070706080707080a0f1211130c0e0c0a0d0b08080a090b070a0a0b0c0b0c0c0d0807070507070408070606061412100f080808060607080808090f1211130d0e0c0a0e0a09070a0a0b070a090c0b0c0d0c0c0806070606080508060605051413100e0807070606080808070a0f1212130d0e0c0a0e0b09070b090b080a0a0c0c0c0d0c0c08070705070704080606050614120f100807070706080807080a101211130c0d0c0b0d0b09070b090a070a090c0c0b0d0c0d08070705060805080706060614120f1008070806060708080809101112120c0e0c0a0e0b09080b0a0b08090a0b0b0c0c0d0d080707050607040807060505141210100807070706080908080a101212140d0e0c0a0e0b09080a0a0a070a0a0c0c0c0c0c0c080707050707040807060606151211100807070707080807080a101212130d0e0c0a0f0b0a080b0a0b07090a0c0c0c0d0d0d0807070507080408070606051511111008080807070708080909101212130c0e0d0b0e0b0a080b090b080a0a0c0c0b0d0d0d090707060707040706070606151211100807070607080908080a101213130c0e0c0a0e0c09080b0a0b070a090b0b0c0d0d0e080706050708040807070606151210110808070607080808080a111212130c0e0d0a0e0c0a080b0a0b080a0a0c0c0c0d0e0e0807070606080408060606051512101108080807070708080909101313130c0e0d0a0f0b09090b0a0b070a0a0c0c0c0d0d0d090807060708040907070606151210110908070606080909080a101313140d0f0d0b0f0c0a080b0a0b080a0a0c0c0d0d0d0d080707050608050807060606161211110808070707080808090a101313140c0e0d0b0e0d0a090c0a0c080a0a0c0d0c0e0d0e090807060708050806070606161311110808080708080808090a101313140d0e0d0a0e0d
       else 0x7070909090709080a0a0a0b0b0c07060605050602070605040511100e0d070606070705060707090d1010110b0c0a080d0a07070909090708080a0a0a0b0a0b07070605060602080705040511100e0d070707060606060707080d100f100a0c0b080d0a07070908090608080b0a0a0b0a0b07060605060603080605040511100e0d070606060606070806080d0f0f100a0c0b090c0b07070a080a0709080b0a0a0c0b0c07070605060603070605040611110f0d070706070607060707090d1010110a0c0b090c0b08070b080a0709080b0b090c0b0c07070605060703080705050611110f0e070707060606070707080e1010110b0d0a080d0b07070a08090709080b0a0a0c0b0c07070705050703070604040511110f0d070607060607070807090e1010110b0d0b080d0a08070a090a0709090b0b0a0c0a0c07070605060603080705050611110e0d070607070707060707090e1110120b0d0b090d0b07070a08090709090b0b0b0c0b0c07070605050703080605040612110f0d070707060606070707080e1010120b0c0b090d0b08070a090a0708090b0b0a0d0b0c08070705060703080606040612120f0d080706060607070807080e1011120b0c0b090d0b08070b080a0709090a0a0b0c0b0c07070705060703080705040612120f0d070707070707060707090e1010120b0d0b090d0a07060a090a0709090a0a0b0c0b0b07070705050703080605040512120f0d080707060607070707090e1010120c0d0b090d0a08070b090a0809090b0b0b0c0b0b08080705060703080705050612120f0e080707060607070807090e1110130c0e0b0a0e0a08070b090a0709090b0b0b0c0b0c08070604060804080705040512120f0d070707070708070707090e1110130b0d0c0a0e0b08070b090b0709090c0c0b0d0c0c0808070506070408060604061312100e080708060607070808090e1210130c0d0b090e0b08070b090b0709090b0b0b0b0c0c08080604060703080705050613120f0e080707070607080807090e1111130c0d0b090e0a08070b090b070a090b0b0c0c0b0b08070705060804080705050513120f0e070707070607070807090d1111130c0e0b0a0e0b)))))
  else (if Nat.blt i 30 then (if Nat.blt i 25 then (if Nat.blt i 22 then (if Nat.blt i 21 then 0x7070908080607080a090a0b0a0a060606050405030707050405110f0d0d060606060607060707080c0e0f100b0b0a090b0907070a07080708080a09090c0a0a07070705050503070605030611100d0d050606060606060707070c0e10100a0c09080b0a07070908090708070909090b0a0b07070604050502080705040510100d0c060707060606060707070c0e100f0b0c09080b0907070a070907080809090a0b0a0a06060705040603070704040510100d0d060606060606060806080d0e0f100b0c09090c09060709080806080809090a0b0a0a07070605050502070605030510100d0c050606060706060707070d0f0f100b0c0a090c0907070a08080708080a090a0c0a0b070606040506030707050405100f0d0c060606060606060707080d0e0f110a0c0a090c0906070908080708080a0a090c0b0b080707050505020706060306110f0e0c060606060607060807080d0e0f100a0c09080c0a07060a08090709080909090b0b0b07070605050502080705040511100e0c060606060706060707080d0e10100b0c0a080c0907070a08090708080a09090b0a0b07060705050602070605040511100d0c060607060606060707080d0e10100b0c0a080c0907060a08090709070a090a0b0b0b07070705060502070606030611100d0d070606060607070807080e0e0f100a0c0a090c0a07070a09090708080a0a090c0b0b07070605050602070705040511100d0d060706070606060707070d0f0f110b0c0a080c0a07070a08090608080b0b0a0b0b0b07060705060602070606040612100e0d060707060606070707080d100f110b0c0a080c0a07060a090a0708080a0a0a0b0b0c08070605060501080705040611100e0c070606060606070807080d100f110b0c0a090d0a07070a080a0708080a0a0a0b0a0b07060705050602070705040511110e0c060707060605060707080d0f10110b0c0a090d0a07060a080a0709080b0a0a0b0a0b08070605060602070606040611110e0d070707060606070707080e0f10100a0b0b090c0b07070a080a0708080b0a090c0a0c07060605060703080705040511110e0d070606060606070806080d0f10100a0c0a080c0b
      else 0x7060907080607070809090a090a0606050404050207060504050f0e0c0b060705050506050705070b0d0e0e0a0b08070b08070609070806070709090a0a09090605060504060307060403050f0e0c0b060605060606060706070c0d0e0e0a0b08080b0907060907080607070909090a09090706060504050207050503050f0e0c0c050605060606050706060c0c0e0e0a0a08080a0807070907080607070a09090b09090606060404060307060504040f0e0c0c060606050606060706070d0d0e0f0a0b08070b0907060908080607070a09090a090a0605060505050307060503050f0e0d0c060605060606060806070c0d0e0f0a0b08080b0906070807080607080909090a090a0706060404050207060504050f0e0c0c050606060606050707070c0d0e0f0a0b08080b0907060908080608070909090a09090706060504050307060404040f0e0c0c060706050506060707070c0c0e0f0b0c09080b0907070907080707080a09090b0909070706050505020606050405100e0c0d060605060606060806080d0d0f0f0a0b09090b0906060907080608070a09090b090a070606040406030706050405100f0b0d050606060606050706070c0d0e0f0a0b08080b0a07070908080607070908090a090b060607050505030706050406100e0b0c050706050606060707070c0e0e100b0b09080b0907070907070608080a09090b090a070606040505020807050405110e0d0c060605060607060706070d0d0f0f0b0b09080c0907060908080608070a090a0b090a060606040405030706040405100e0d0c050606060606060606070d0d0e0f0a0b09090a0907070a07080708080a090a0b090a070706050505020706050305100f0d0c060706050606060707070c0d0f0f0a0b0a090b0907060908080608070a09090b0a0a060606050405030707050405100e0c0d060605060606060706070d0d0f0f0b0b09080b0a07070907080707080a080a0b0a0b060607050405020707040305100f0c0d050606060606060607070d0d0f100b0b09080b0906070907080608080a090a0b090a070706050505020807050405100f0c0d060606060606060707070d0e0f100b0c0a090b09)
     else (if Nat.blt i 23 then 0x5050906080607060908080a09090606060404050305050502050e0e0a0b050605050606040606060b0d0c0d090a0808090806060906090607060908070a09090606050403050306050503050e0d0a0b050606040606050605070b0d0c0e090a08070a080506080608060807080708090a090505060504050306050503050e0d0b0b060605050606050706070b0d0c0e0a0a08070a0806050807080607060808080a08090606050503050206060503050f0d0b0b050605050606050606060b0d0c0e0a0a08070a0805060807070507070907080a09090505050403060306060503050f0c0b0b050606050606050605060b0d0c0e09090908090806050807080608060908090a09090606060504050206050503050f0d0b0a050605050606050606070a0c0d0e090a09080a08060609060806070709080809090a0606050503050307060503050e0d0b0c050605050606050606060b0c0d0e0a0a08070a080606080608050807080708090a0a0505060504050206050503050e0d0b0b050606050606050605060b0c0c0f0a0a08070a0806050907080507070907080a080a0606050504050206050503050f0d0b0b060505050606060605070b0d0c0e0a0a09070a0906060806080507070908090a090a0606050503060307060404050f0d0c0b050605060606050606060b0d0c0e090a08080a0906060907080508060908080a090a0706050504050206050503050f0e0c0b050606050606050605070b0d0d0e0a0a08070a0907060906070607070a090909090a0606050504050307060404050f0e0c0b060505060606060705070b0c0e0e0a0a08070b0806060907080607060908090a08090505060503060306060404050e0e0b0c050605060606050606070b0c0e0e0a0b08070a0906060906080607070808090a090a0606050504060206050503050f0e0b0c060606050606050705070b0c0d0f0a0b09070b0906060807080507070909090a09090606050404060306060504050f0d0b0c060605060606060705070b0d0d0f090a09080a0907060907080608070909090a090a070606050405030605050305100d0c0c050605060605050706070c0d0d0f0a0b08070b09
      else (if Nat.blt i 24 then 0x5050806080606050706070908080406060404050205050502040d0c090a040504040506030505070a0b0b0c08080707090704050706070506060706070a08070506050404050204050402040c0b0909040505040505040605060a0b0b0c08090807090605040806070607060706080a08080506050303050305050403030d0c0a09050605040506040605070a0b0b0c07080808090706040806070606060707070a09070506050404050205050502040d0d0a0904050504050603050507090b0b0c07090707090705040706070507060807070909080506050404040306050403040d0d090905050505060503060506090b0b0c08090707090606050805080606060706070908070505060404040205050503040d0c090a050505040506040605070a0b0b0c09090707090705050806070507070806080a09080506050404040205050502040d0c090a040505040506030505070b0b0b0d09090807090705050806080606060807080a09080506050403050306050403040e0c0a0a050505040606040605070a0c0b0d08090808090805050706070506070807070b09080606060504050205050503040d0c0a0a050605040506040605070a0c0b0d09090707090806040806080607060706070a09090606050403040206060503040d0d0a0a040505040507030605080a0c0b0d090a0707090706050906070606060707080a09080506060503050206050403040d0d0a0a050605050606030606060a0c0c0d090a07080a0705050806080607070807080a09080606050403050205050503040d0d0a0b050606040506040705070b0c0c0e09090808090705050907080606060807080a09080606050403040306050503040d0d0a0b040505040506030606070a0d0b0e09090808090805050806080507070808080909090506060404050206050503050e0d0b0a050605050605040606060a0d0b0e090a0707090706050806080607060807080a09090506050403050206060503040e0d0a0a050605040506040705070a0d0b0d090a0807090806050906080607060807080a08090506060503050306050403040e0e0b0a050505040606040606070a0d0c0d0a0a08080a08
       else 0x3040607070405050605060908070405050303030305050402030c0a080904050403050504050405070b0b0a07080707070604040607080506050606060808080404060303040204040502030c09080903050404050503040506070b0a0a07090606080504040706070505050606060908070405050303030305050403030b0a080904060403040403050505070a0b0a07080606080604040706070506040605060907070405060404040204050503030b0a080904050404050504050505070a0b0a07090706080604040706070505050606070907060505060303040204040502030b0a080a04050404050503050505080a0b0b06080706070604050606070405050606070a08070405050303030205050403030b0a070a0405050304040305060508090b0b07080807070604040706080506050706060908070405060404040204050502030c0a080a04050404040504050505090a0a0b07080706080604050606070405050605070907060405060303040105050403030c0a080a04050404050503050506080b0b0a07090707080604040707080506050605070908070405060403050205050403030c0b080905050504050503050505080b0b0a07090707090605040806070505050705070a08070506060304040204040402030c0b080905050403040504050506080b0b0a07080807080604050706080506050706070a09070406050304040305050403030c0b080a04050504050503050506090b0b0c07080707080705040807080505050706070909070405060404050205050502040c0b080a04060504050504050505090b0b0c08080707080604050706070506050705070a08070506050304040206050403040d0a090a05050404050504060506090b0b0c08090707090605050706070506050706070a08070506060403050205050403030d0b090a04050504050504050506090b0b0b07080807090705050806070606050706070a08070506050404040205040402040d0b090905060504060504050506090b0c0b07080808090704040706070606050806070908080506050303040306050403040d0c090a050504030505040604060a0a0c0b080807070906)))
    else (if Nat.blt i 27 then (if Nat.blt i 26 then 0x4040506070305040604050807050505040102020205050403030908080703050402040403030405060909080707050607050404060507040504060405080706040404020303020405040303090908080304040304050304050506090a080707050608060304050607030504060405080706050504020303020404040203090908080305040305040303050506090a080606050707060404050506040404060405090706050504010202020405030303080907090305040204040303040507090a0806070406070603050405070305050704050807060404040203030204040402030809070803050403040503040405060a0a0807070506070504040506070406040603050807060505040203030104040402030909080802050403050403030405070a0a0807070506070604040605070405040604060807060404050302030204050303030a0808080306040204040304040506090a0807070506080604040506070405040604060907060505040303030204040402030a09070803050403040404040405060a0b0806070607070604040605070405040605050807070405040203030304050403030a0907090305040304040303050507090b0806070506070504040606070305050604050808070405050303030204040402030a0908090306040304040304040407090a0907070606080604040606070405040604050807060405050303030204040402030a09080903050403040503050405070a0a0907080606080604040506070405050605050908070405040203040204050403030b09080903060403050503040506080a0a0906070607070604040606080405050605060908070505050303030204050402030a0a080903060403040503040505070a0b0906080607070704040606070504050705050908070405050303030305050403030a0a07090405040304050305040507090b0907080606070604040606070405050605050907060404050303040204050503030a0a080903050403050403040506080a0b0a07080606080604040606080505050605060907070405050303040204040402030b09080a04060503040403040505080a0b0a070807070806
      else 0x40405040504040306040408060405030402020301040404020309070606020404030403020304050607090605060605060403050505060305030604040707050503040202020204040303020907060703050502030303030304060709070606050406040304060405040403060404080705040304020203020404040303090706070304040304040304040406070a07060705050604030505050503040306030408060405030402020301040404020209070707020404030403020304050608090706070505070403040505060405030604040807040403030102020205040303020907060703050402030302040304060809070506060506040404050505040403060404080705050404020203020404040203090806070304040303040304040505080a070607060606050304050506030503060403070706040303020202020405040302080806070304040304030203040505080a070607050506040304050405040404060304070704040304020303020404040303080806080305040203040204030406080908060705050604030405050603050406030407070504040402020202040404020208070607030404020304030404050607090806070505070404040505060305040604050807050403030202020204050303020908070703050403040402030406060809080606060606050304050506030504060404070706040304020303020404040202090807070305040203040303040506080908060705050604030405050603050306040407070604040302020203050504030208090707030403030304030404050608090706070505060503040504060405040603040707050404040203030204050402030809070702040303040403030405050909070707050506050305050506030504060405080706040504020202020404040203080907080305040303040303040506080a080606050606050404050506040504060405080706040403010202030505030302080907080304030304050304040506080a080606060606060304050506030504060404070806040404020303020405040203090908070304040304040303040506090a08060705060705)
     else (if Nat.blt i 28 then 0x304050405030403050403060604040303020203020404040203080705060203040303040304030406060807060604040604030305040504040305040307060405030302020201030303020308070506020404030403030303050606080706070404070403040504050304030504040706040403030201020204040303030907060603040503030303030204060708070506040406040303050505030503050403060605040203020203020404040203090706060303040303040304030406070806050604040603040405040504040305050307070504030302010202040403030308080606020404030303030303050607090606070404060403030405050304030403040706040403040202030204040403030808060503040403030303030304050709060607040406040303050405030403050404070605040303020202020303040203080705060304040303030304030406070807050704040604030404040503040405040407060504030301010202040404030207070506020404030303020304050607080705070504050403030505050305030504040707050403040202030104040402030907060603040503030302030304060708070607040306040303040505030503040304070605040304020202010303040203090606060303040303040304030406080807060704040704030305050603050204030407060504030402020302040404030309070606030404040303020304050507090606070504070404030505050404030504040807050503040202030103040402030907060603040503030303030304050709060507050406040304050505030504060403070705040303010202020404040302080706070304040303030304040506070907050705040604030305040504050306040307070504030402020302040404020309070607030405030303020304050607090706070504060403040505050305030503040706040403030202030104030402030907060703050503030302030304060809070607050407040303050506040503060404080605040304030302020404040303090807070304040303040304030406080a07070705050704
      else (if Nat.blt i 29 then 0x403050304030402050303060603040202010102020304030202070604040204040203030203030306040706040505040604030304040403030205030306060304020202020201030404020308060504020303030303030303040606070604060403060303030404050304020603030605020402020102020203030301020806040402040303040202030404060507050406040306030403040304040303050303060503040203020202020304040203080704040204040203030203030305050705050604040603030404040403040305030306060305030301020201030404010207070404020303030303030303030505070604060404050304030403040403020503040606030403020102020203040302020706040602030303030302030304060508050506040405030303040404030303050403060603040203020202020304040202080605050304040303020203030306050706050604040503030304040403040205030306050304030201020201030403010208060505030303030303030403030506070606070404050304030504040403030503040606030403030202020204040402030807050502040303040202030404060608060606040406030303050405030402050304060604050303020202010303030203080605050204040303030303030305060805050605040504030305030404030206040306060404030301020202040403020208060406030403030303030403040606080605060404050303030404050303030504030605030402030202030103030402030706040602040403040302020304060507060506040405030303050304030402050304060503050303010203010303030203080605060204040203030303020406050706060604040604030305040503040305040406060404030201020202030404020308060606020404030303030303040607070605060504050403030504050304020504040606040402030202030103030302030807050602040403040303030305050708060506050406030403050405040403050403060605040303020202020404030303080705050204050303030303020405070806060604030604
       else 0x203040304030301040303050403040202010202010203030201070604040203030303020203030305050604040604030502020204040504040104030306040303020302020102030403030207070404020304030302020403030505070404060503050303030503040403010403040604030402030202020102030303020706040402020303030303040303050507040305050405030303040405030401050403050503040203010102020304030302070604030203030304020203030305050704040504030502030205040404040105040305040203020302020202030303030207060405020303020303020403030605070404060403060302030404050303010403030605030402020101020103030303020806050403020303030302040403060507040406050306030302040404040401040303060503040202010202020303040303080504040203030303020203030305060704040505030503030304040504030105030406050303020302020201030303020307070405030303020303020403030606080404060504050303030404050404010504030606030402020102020203040303020706040403030302030302040403050508040406040306030303040404040301060403060502030203020203020304040203070604050203030304020203030406050805050604040603030304040403040205030306050304030201020201030303020307060405020403020303020303030605070505060404060303030404040404010503040706030402020102020203040402030806050503030302030302040403060607050406050405030303040404030302050403060603030203020202010304040203080605040203030304020203030305060705040504030603030304040503040105040306060304030202010202030303010207070504030403020303020303030506080404060403060303030504040303020403030605030402030202020203040402030807040403030302030303030304050608060406050306030303050404030302050303060603040302010202010303040202080604050204030304020203030406050706040505040503))))
   else (if Nat.blt i 35 then (if Nat.blt i 32 then (if Nat.blt i 31 then 0x202040303030301050203040402020203010102020203020202060603030202020302020203040304040604030404040402020204030303030105030205050303020201010102020202020106060302010302030202010203030404060504040303040202030403040303020503020404020202030202010202030302020606030302030303020202020302050406050304040305020203040203030301050202050402030203020102020203020202050603030202020303020203040204040604040504040503020304030303030205030305040203020201020202020303020206060403010202030302020303030403060503040404040302020403030403010503030504030301030202020202030302020606040302030302030302030303050405050305040405020303040304040202050402050503030203020202020202020201060604040202020303020303030305040704030504030503020304030403030204030305040203020302020202020303030206060403020202030302020303040504060503060404050303020402040403010503030604020402030202020102030302020606040402030303030302030403060406050205040405030203040304030302050303050403030202010202020303030302070604040202020303020303040305040605030505040502030304030404030105030206040303020302020202020303030207060404020202030302020303030505060403050403050202030403040303010504030603020402030201020202020202010705040402030303030302030302050506040405040305020202040304030401040303060402030203020202020303030302060604040302020303020204030305050604040605030503020305030404030104030306040304030302010202020302020206060403020303030302010303030405070503050503040302030403050303010503040505030402020101020203030203010606040402030302030302030303050506040406050404020302040304040301050403050403030203020202020303030202070604040202030303020204030306050604040604030402
      else 0x302030203030201030202040402020202020200020202030202050502020201020201030202030203030504040403020303020303020302030204020204040202020201020102020203020205050203020203020202020303030404050403030303030303020301030303010402030304020202010102010302020302020505030301020301010201020303040304030303030303020202030203020301040202030502020102020201020202030201050503030202030102020203030205040403040403020303030203020303040105020204040103020101020103020203020105050302020202020202020303030404040304040302040303020402030303010402020404020202020202000202020302020505030201020301020201030303040405020404040204030203030203020401040203040402030302010201020202030201050503020102030202030203030203040504030304020303020204010302040004020303040202020201020002030203020204050302020102020202020303020404050303030403040202030302040203010402020404020202020102010202020301020605030201020202010301030203040405030404030204020202030303020300050302040301030202010101030202020101050503020102030201030203030204040502040403020403030304020303030104020204040202020301020102020303020205060302020202030202020303020404060304040302040302020302030204010502030504020302020102010202020202010505030201020302010201030303030406030404040303030303040203030301050302040402030202010101030303020201050603020103030302020203030204040604040403020402020303030302030205030205030202020202020202030302020205060302020202030202020303030403060404040302040202020402030303010402020504020302020101020102020202020606040301020203020201030303040306040405040304030202030303030302040203050402020202010201020303030202060504030103030302030203030205040504030404030403)
     else (if Nat.blt i 33 then 0x203030103010201040202030302020101010201020303030202040401020102030101020102030203010403020203030202030203010202020004020103040201010101020001020203020205040202010102010103020203010401040202020202030202030201030101010402010303020201010101010202020201020404020202010201020202030202030204020303020203020302030202020200030102030302020101020201020203030202040502020102030101020102020203020502030303030303030303010302010104020203030102010101020101020203010204050202010102010202020202020302050302020303030202030302030202010402020304020201010102010202020301020405010202010202020202030202030205030203020203030302030103030201050202030401020102010200020202030202040401030102030101020202020304020403030302030303020302020302020104010204040102020101020101020202020205040203020102010202020302020402040303040303030302020302030302010402020404010201010102010202020302020504020302010302020202030302040304030203030303030302030103030201040202030402020101010201020202030101050501020102030101020102020304030502020303030303020303020302020204020203040202010101020102020202010105050202020103010202020302020303050303030202030302020301030303010502020304010201020202010202020302010405010302010302020102030302040304030303020203030202030203020201040102040401030201010201020202030201060402030102030101020102020304020403030303020403020203010303030104010204040102010101020102020203020205040202020102020102010303020403040302030303030402030302030202010402030404020201020102010202020302010505020202020302020202030303040404030303030303030202030203020301040202040502020202010201030202030101050602020102030101020102030304040503030403020303
      else (if Nat.blt i 34 then 0x302030102020200040202040400020202010102030102020101050302020101020101020302030204010402030303020302020302010301020103010204040102010101020102020203020205030202010202010102020203020403040202020303020303020202020202000302020304020101020101020101020302010504020201010101010302020302040205020202030303020302030103020200030201030402020102010201020102030102050301020201020102020203030204020402030202020302030302010301020104020103030101010201010101010203010104030102010102010102010203020402040202030302030203020301030202000301010404010202020101010101020201010503020301010101010302020302040204020203030304020303020103010200030202040301020201010201020202030202050302020201020102020303020204020401020203030303030202020202030003010203040201010201020201010202020105030202010202000102020203020403040102020403030203020301030202000302010403010202010101010201020201010504020201010201010302030302040305010202030203020303020202020301040202030302010202020201020202020202040302020201020101020203020204030402030203020302030203010302030003010204040202020201020101020202010105030202010202010103020203020403040202010303030302020201030102010301020304020102010103010102030302020503020201010201010302030302040204020202040303020302030103020200040201030403010102010201010203020101050302020201020101020203020204020402030202020302030303010302010104020103030202020101020102010202010105030102010202010102020203020303040203030203030202020302020102000301010303020101020203010102020302020504010201010201010302030302030205020303030303020303030103020200030101030302020201010201010202020101040401020201020101020203020203020502020203030202
       else 0x202010102010201020202030301010102010102000101020101040302010101010100010202030203020302010203020301020202020102020203020103030001020200020201010103010103040101010101020102010103020302040201030202030102020201020202010302010303000101030101010102020302010303010101020201000201020302020104020203020204010202020202020201030102040300020202010102000102020201030301020101010101030202040104010402010202020302030102010202020103020203030101020200020101020203020104030202010101020102010103020401040202020303030102020202030101010302010304010101020101010101020202000403020201020201000202020302040103020103020203010301030202020101030201040300010202010101010102020100040302020101010200020202030203010302020302020301030103010202000103010104030001010301020101010203020103040102010202020002010103020301040302030202030202020202020201020301010403010202020101020101020201010304010201020201000202010303030104030102030302020302020102020201030202030401020202000201010002030101030401020101010100020202030204010402010203030302020201010301010103020103040101010201010101010202020104030202020201020101030203020401040202030203030203020202020202010402020303000202020101010201020201000403020201020201000202010303040204020203020303020302020102020101030102040301020102010101010203030201040401020101010201020201030204020401030302030302030302010202020104010203030101010201010201020202010104040102010102020102030203020302040202030203030103020201030202000302020304010202020002010201020301010304010201020201010202010302030204020203030303020303020203010101040201040300010202010101020202020101030302030101010101030202030204010402020302020302)))
    else (if Nat.blt i 37 then (if Nat.blt i 36 then 0x101020201020201020202030200000102010201000101020201020302000101010100020101020302010302020302010301020102010102030101010203020101020201010200010102020002030100010001010001010203020101030202020201020101010201010102010201020203010102010102020000010201010202010101010102010101010202020103020202020202010201020101010301020101030301000102010101000101020201030202010101020100020101020202010301020202010301010201010101020102020103020001020101010201000102010003020201020101010001020203010201030102030201030102010202010102000101020403000002020101010101020202010303020101010102010201010202020104010203020103010202020102010301020002030301000102010102000102020201030301000101020100020101030202010402010302010300020201010101020102000203030101020101010201000102010103020100010001020101010203010101030101030201030002010201020103000200010302000001020101010001020202000402020101010102010201010202020103010202020103010101020202010201030102030300010202010102010001020100040202010101020100020101030202010301020302010401020102020201020002000204030101020100020100010203020104020201020001010001020203020202030101020201030202020201020202010200020303010101020101020001020202010303020101010102010101010201020204010102030203010202020201010201030101030301010202000202010101030101030302010101020100020202030202020402010202010301030202010201030103010203020001010201010100010203020102030201020001010001020203010201040201030202040102020202020102010201020302010202020001020001020201010303020101010102000201020302020104020103030204020201020102010201020102030301010201000101010202030101030302010101020100020202030203010302010203020301
      else 0x201010001020301020102020202010201000202010101020100010301000101010000010101020202010201010202020301020101010101020202020102020100020201010200020102010002030201010101010001010103030301020101020101030102010100010203010201010202010102010001020101000201000202020101010101010101010202020102010103010103010101010001010201010101020201000201000202010201020100010202000101010101010001020202010201010101020202010201010101020201010201020100010200010100010102010001030100010102000101010103020201020101010102020102010200010202010201000202010102010002020001000201010103010001010101010101010202020002010102010102010102010101010201020101020200000102010201000201020100010301000001010101010101020201010201010201010201020102000102020102010102020101020100010200010002010002020201010102010101010102020200020102020101030101010101020102010201010102010002010002020102010201010202020101000101010101010202020102010102020202010101010101020201020102020201000201010101000101020100010201010001010101010101020202010201010202020201010102010202010102010102010001020100020201010103010102030101010102000102010102020101030201020101020101020101010102020202010302010002010102020001010202010203010001010101010102020102010103020203010103020101020101020301010101030201010201010103000101020101020301010001010201010101020202010301010202010202010101010201020102010203020100020100020201010002010102020201010101010102010102020201030101020201030101010101010202010201020302010001020102010001010202010203020001000101010102020202020003010102020203010201020101020201020202030200010201010202010101030101020302010101010201020101020202010401020302010301)
     else (if Nat.blt i 38 then 0x10001010202020201020101010201010102010100010100020101010102010101000201010201010102010201010301010001000101030101020001010101020100010201000001000102010101000201000001010101020101010100010101020100000100020002010202000102010002010101010001000101000201010100020101010101010102010200010002020102010101010001010302020200010101010201010202010000020101010201010101010101010102010101020102010201010201010001000101030102020001010100020101010100010102010101020000000201010001010101020001010201020101030100010100010102010101010201010103010101020001000101000102000100020201000101010202010101010001010201010100010001010301010101010101010200010102000000020001020101010101010101010102010201010101010201010201010100000201030102010102020200020101010100010101010002010101000101000001010101020101010001020202020101000101010103010201000201010103010102020101000200010203010101020201000101010203010202010102010103010101010002010301020201020201010201010102010101020101020300000101010101010101010201020201010201010302010101010101030101010101020200020101010300010101010002030000000201000001010102030102020101020101020101010100010204010201010102020102010002020101000200000203020101020101000201010203020202010102020202010101000001010301020101020202000201010102010101020100020302000101010101010101020202020201010201010301020101000101030102010102010201020100020201010103010102030200010101000001000102020201010101020101030102010100020202010200010201010002020102020102020201000203010001020201000101010302020203000103010203010102010101010302020102010202000101000102000101020100020301000101010101010101020202020201000202020301
      else (if Nat.blt i 39 then 0x201010001010200000201020201000101010102000101010101020101010102010101020201010102000100020201020201020102000102020101030002010100020101010201010002010202020101010100010101020101010201020102010001020101010100010102010103000201010001010101020002010201010201010100020001000101010101010101020202010102010200020001020301000201010201000001010001000100010101010101000102010100010201020202010101020001010201010101000101020100020101020100010101010201010002010102010101010100020100020101010201010101010102020102000100010102010102000101010001010101020001010101010201010100020001000101010102020001010201000102010101010002010201000201020101010101010102010100020102020001010102010101010201010201010101020200010202010101010101030101030102020100010102010201010101010102010101010200010100020101010102020202020101030202010100010103010102000102010001010100010001000101010201010100020101000102010102010102010101010102010101010101000202010201020202010101010102010100020102020100000102010101010201010201010201010101010201010001010101030101020002010100010201010100010101010103010101010101010100020101010101020101020100030101000101000002010102000201010102010101020101000201010301010100020101000101000101010101010202010103010100010001010301000101010101010201010101000101020101020101010102020100010100010201010001000101010200020001000101030101020101010100010101010100010001010002010000010101020100020100010102010201010101020001000101010103020102000101020102010101010100000201010201000001020101000101000102010101020102010002010100010001020301010201020001000201010101000101010100020100000102010101010101010200010101010201000201
       else 0x201020101010301020301020101000201010102010201010101010202010101010100010201010101010202020202010202010101010101020101020102020100020101010100010100000102010201020001010101020101010101030202010201010102000101010103010102010201020002010002020101010100010101010002010101010103010100010102010201020101010101010101000201010200020101000201010102000201010101020102010101010100010201010002000201020101000201010002000101020102030002010101020001020201010101000202010201010102010102020102010100010103020101020101010100000002010102000101010002000001020101010100010101020102010101010103010100010002010201010101010101010101010201010201010102000201010101000101010001010201010101010101010200010001010202020102010101020102000101030101020101020200020000020201010101000201020101010201010102020101010101020202020201010101010101010102020202000101010002010101010101010101020102010101010101010102020100010102020302010001020101010001010201020300010201010200000202010101020102010202020102010100020201010001010201030301010102010101010101020100020101020100020000010201010101000201010201010201010102020101010100020102010101010101000100010102000102010102020001010101010001010101010101010101010001010103020000010001010202010101010101010002020301010300010101000201000102010101010102000201010002010000010201010101010201020200000102010201000101020101030002010100010101010201010101010201020101010201010102030101010101020102020001020201010100010102010002010202010102010101020001010101010102000201010001010103020100020102010202010102020101010001010201000201010201000101000102010100010102020101010102010000010201010102000201020201010101))))))
 else (if Nat.blt i 60 then (if Nat.blt i 50 then (if Nat.blt i 45 then (if Nat.blt i 42 then (if Nat.blt i 41 then 0x101010102010202010101010203010200000202010101010002010201010200020202010201010100020202030102030102010001000201030101020001020300020100010101020201010101020100010102010101020101010002020103010102010101010101010102020202010202030103000002020101010101020202020202000101010002010001010202010302010202020100010002010201000101010203010200000102010101010001010101010200010101000302010101010201020101020101010101010100030101010101020300020001010201020101010101010101010102010101020101010101010202010202010201010101020102020101000102020102000002020101010100020102010101000101010002020001010202010201010101020200010102010201020101010202000200010102010202010101010201010201010101010202010101020201020101010202010101010101020102020100020300010001020101010101010202010202010102000001020101010202020102020201020102000100020102010101010102030102000001020101000100010201020102000101010002020000020102010201020201010101010001000201010101010203000100010101010201010101020101020200010101010202010102010100020102020201020101010201020102020101010201020001020202010101010202020101010102010001020101010202020202010101020102010201020103010202010102020002010101020102010101010202010102000201010002020100010203020302020102020101010101010201010101010202000200010101010101010101010101010200020101010202010101020202020102010101020101000101030101020101020201020000010201010101010102010201010102010001020101010201020102010201020101010101010103010102000201010002010101010102010101010201020102000101000102020000020102010202010002020200010001010301010201020101010200010202010101010001020102010201010101010302010102010101020202010201
      else 0x100020103020301020202010203000101000201010202020202030302010200020201010201000102030202030202030202010001010302020102010201020201020000010201010102010203030202020102020102020201010303020102010303010201000201030203010202020203030102010101010002020102010203020202010301010202010101020302020201030301030100020102020301020201020202010201000102010101020202020301020200020201010202000102020202020102020203010101020301020202020202020200020101010201020202020101030201020002020102030201010103020202010202020301000201030203010101020102020002000102010002020202020103010101000201010202010102010302020201020201020100010103010201020102010203000200000102000101020101020302010100020201010201000102030101020102020102010002010301030102010201020200020101010100020201020102020201020002020101030200020103020102010302020201000101030002010202010102020102000002020101020201020202020101000201010102010102010301010202010202020101010103010202020201020202000201000102010101010101010301010200020101000302000101030202030202020202010002010301030101010201020200010100010100020200010101030101020002010201030200010103020202010202010101010101020102020101020102020002010002020101010101020103010101010201010102010101010302020201020201020200010103010301020101010202000201000102000202010101020202010200010101000202000101020201030201010102010101010200020102020102020201020100020201020101010201020201020002010100020200010102020103020102010201000100020102000101010102020002000002020101010100010201010101000201010102010101010201010201020200010201020003010301010101010203000201000101000202000101010201010200010101000201000101030201020102020101)
     else (if Nat.blt i 43 then 0x1010202020301010202020202010201010102000202010101030302020100020102020201020201030301030102030203000001010302030101020102020301030001020300020202010102030102020002020101020101010103020203010103020301000202020203010202010202030102010101020002010100010203010202010202020202010201010303020302010202020001010203010302010102020203000201010202000202020101020301020101020201020101020100030302020102030102000001020302030102010202030301030001020200020102000102030102020101020201020101010103030102010203010300000102030102020201010202020003010101020002020101010303010202010202020102020101010302020201010201030100010103020301020202020202010300010202010201020101030201020101020101020101010202030201030101020203000001010201030202020202020200030001010200010101010103020102010101020101020101010203010202010102010201000102030203020201030202020002010101020002010101010203010202010203020102020102020302020201020302030100020103020302020203020102010301010102010201020102020301020101020201020101010201030203020102030203010001020302020202020202010200030101010200020101010103030202020002020201020201010103020203010103020301000201030203010202020302020103000102010102010201020303020202010202020102020101020302020301010302030000010102010202020102010202010200000102010101020101030301020101020201010201020202030102020002030203010101010302030202020202020300020101010101020201020102020202020002020201020201010203010202010203020302000101020203010202010202020102000002020102010202020204010202010202020102020101020402020201010202030100010202020302020202020202010201010102010202010201020301010201020101020202010202030202030102030203
      else (if Nat.blt i 44 then 0x2020103030401030302030202010200010103010202010102040202030200020102020202020102030302030102030102010103010203040102020203030200020002020200020202010203030203020102020203010101020204030203010203010200010202030204010302020302010103000102030102020201020302020302000202030202010101010403020302030302030001020103030401030201030202000201020102000202010102040302020200020202020202020201040302040201020203000102020202030103030103030201030001020201020202010203030203010003020202020101020204030204030202020300000201030204010202010303020103000102020001020101020302020302000202020102010101020302020301020201020100020202030401020202030302000201020102000202010101030302020200020102020202020102030302040202030102010101020302040202020103020201030001020301010202010203030202020002020202020101020204030204020102020201000201020304010202010302020002010201020002020102010203010202000202020102010101010402020402010202030001010202020301020201020202000201020202010102010102030302020200020101020202010201040301040202020202000001010302040101010202020301030001020300010101000103030202020002010202010102020203020103010203010200010101020204010201020203030002010201020002020101010203020202000202020102010101020302010301020301030001010102020302020201030202010300010203000202010101020302020200020102020201010101030302030101020103010102010202030102020103020300020102020200010201010102030102010102020202010102010103030203020102020300010102020203020202020202030002010202010002020201010203010202000202020202010101010303020301020301020100010203020301010102020203010200010202000202020101030302030200020101020202010102030302020102030202
       else 0x201020202030501030203020302010301010203010202020102050402020200020303030201010203050402050203040202010102020203040203020203030201020102010301020101010104040202020002020203030102020304030205030203020301010202030304010403020204020002010102020102020202020504020101010303030202000103020404020603020302020101010202020401030102020402010200010203010202020102050402020200020303020201010203040302050202030102020202010203050103020303040301020102010301030201020105040202020002020203030102030304030206020203020202010202020305010302020303020103000102030102020201020504020101000302030302010102030304020502020302020101010202020401040202030302000201020202010202010102050301020200020303020201010203040402050202030202020102010203050103020202040200020001020201020202010204030102020002020203020202020304030204020203010201020102020204010301020204020103000101030102020201020503020301000302030302010103040403010402020402020201020103030401030203030302000201020103000203010202050302030200020203030201020203040302040203040202010101020202040103020203030201030001020201020202010204030203020002010203020202020304030204020103020301020201020304020302020203020103010202030001020101020404020302000202030302010102030304020402020302020201020101030401020202030302000201020202000202020102040302020200020203020201010203030402040102030202010102020202040103020203030201030001020301020202010204030202020002020203020202020204030204010304020201000201030304010302010302010002010201030002030102010402020402000202020301010102030303020402020302020001020202020401030302040202010300010202010202020102040202040200020303020201010103040202040202030203)))
    else (if Nat.blt i 47 then (if Nat.blt i 46 then 0x202020203030402030402030303010201020303010302020102050401030202020304020200010203040402040201040302020102020203040102030203040302020001030301020201010105040204020102030403020101020404040204020204030201020202030205020203020403020102010202030003020102010504020301010203030301000102030404020402020403030202020203030402020301040303020301010302010302010101050402030201020303020201010203040403050301030303020102020303040103030103030301020102020301020201010105050203020101030403030101020304040205030203030202020202030204020202020304030102010103030003020202020504020202010202030303010102030504020402020402020201020202030401030302040403010300010303010202020101060403020201020304020201010303050402050202040302020202030302040103030104030301020102020301020201020106040303020102030403020101020405040205030203030202010202030204010303010403020203010103020102020202020504020303010202030303010102030404010503010303030102010203020501030401030303020300010203010101010101050402030202020304020201000203040402040202040302020202020302040203020203030301020102030301020202020205040203020102030402030101020305040204020204030202010202030304010302030303030203000102030102020201020504010203010202030303010102030504020403020403020102020203020402030202030303020201020203010203010201060402030201030303020200000303050402050302040203010102020303040103030202030301020102020201020202020205040203020102030303020101020304040205030204030101010202030205020403020304030203000102030102020101010504020303010202020303010102030403020402020402020102020103020402030202020403010201020203000203020202050502020201020303020200010303040403050202040202
      else 0x201030203030302040403030303010301020203000302010201070502040101030203030201020304040404050403040303010203020302040204040203030302030102030301030202020206050204020104030402020202030304050405040203040402030302040204030405020304030203010102030002020201010605020302000203040202020202030404040403020403030202030203030402030402030404010202020303000302020202060502040101030304030101020203040504040303040303010203030302030203040203030302030102030401020202010206050203020103030402020101030304050404030304030302010302030304020304020303030102020202030003020202010604020302010304040202010102030404030502020303030102020303020402030402020303010201010303010302020102060402030101030304030201010203040403050302030302010203020303040203040203040301020101020400020102010106040203010103030402020101020304040404020204030202020303020304020203030304030102010203030003020302020605020302010203040202020102030305030402030403030102020303030402030303030302020301010303010202020102050501030101030303030101020203040503040203040303020202020204040103030204040202020102020300020102010105040103020203030402020101020304050304030203040301020202030304020303020304030102010103030103020202020604020302010204040202010102030505030403020404030102020203030401030302030403020201010204000301010101060302040201020303030200020203040502040202040303010202020202040102030203040301020102030400030202020206030204020203030402020001020304040304020204030301020202030204020303010403020203010103030103020201020504010402010203040302010202030405030402010403030202020203030401030402040303020201020203000202010101050401030101020303030100020203040502040301040403)
     else (if Nat.blt i 48 then 0x202020204030502050503040303020301020304000202020103060503040201030205020303020205060404040302040403030203020403040204040304030401020102030300030303020306060304010103020503020201020505050405030304030403020302040304020405030403030203010203030002020201030606030402020302050203020203050505040503030504040302020204030402040502040303010301030304000202020102050603040201030305030303020205060503050302040405030203020304040205050303030301030102030301020302020306060304010103020403020101030405050305040204040402020202040305020505030303030103010103040002020201020605030402020302050203010103050504030503030403040302030204030402040403030303010301020303000303030203060503040201020305030302020205050404050303040303030203030304040204040303030301030102030301020202020206050304010203020403020101030404050405030203030402020303040303020404030303030103020202030102020101020605020402020303040203010203040505040504030303030302030203030401040502030304010301020303010202020203070503040201020304030302020304050503040303030203020202030403030204040303030402030101030301020201020207050304010203030303020101030405050305030304020403010302040303010404030302030103020203030003030202030705020401020303030202020203050404030503030403040202020203020402040403040303020301020303010302020202060402040201030304020302020204040404050303030304020203020303030305040302030301030202020400020201010206050204010103020403020101030404050405040303030303020302020303020504030303030102020203030103020202020605020402020303040202010103040405040403030303030202030303020302040403030304020301010304000202020102070503030201030304030202020203040504040303040303
      else (if Nat.blt i 49 then 0x302030305030403050403040304020301020403010302030103070604050201030305030202030305060605050402040604030203030503040205040303040402020203030400020203010306060304020103030503030303020407060505040304050403020204050304030505040304040202010303030103030301030706040401010303050302020203050605040403030404040301030304040402040404040404020301020304010202020103070604040200020305030202030305060504050303040405020202030403040205040404030302020203030300030303020407060405020103030503030303020606050405030305050503020302050304030504030403040303010203030003020201030605030502010302050302020203050604040503020405050302030304040402050503030304020202030303000202020103060603050200020305020202030305050505050402040504030203030504030305050303040502020202030301030303020306060305020102030503030303030506050505030205040403010303040404020404030404040303010203030102020201030706040402010302050302020203050605040503030505040201030304040402040404040303020202030404000303030204060604050201020205020202030406060404050403050504030203020404040305050303030402020102030301020202020306060405020102030502030303030605040505040204050402020303040304020505030303040203020303040102020201030605040401020202050302020203050504040403020404040202030204030402040403040304020201020303000302020203060603040201020205020202020305050504040303040404030203020404040104040404030302030102030301020202010306060304020102030502030303020506050305040304040403020303040304020404030403030203020303030002020201020705040401020302050302020203040605040504020404040302030203030401050502040303010201020303010302020103070503040201020205020202020305050403050402040403
       else 0x301040305050402060404030406010201030504010302030204080703050102040305040202020306070605050403040504020204040504040205030504040602020103040401030202010309070405010103030504030202030507060505040404050503010403050404020503050403050202020305040103020301040906030602010303040403030303060705050505040505050202040405040402050404030406020201030504010302030103090603060102040205050202020306070506050503040504030204030604040205040404040602020203040401020202010308060305020103030504030203030607050505040304040403020404050404020604040404060202020305040203030301040807030502010303040403030302060607050504040504040202040405040403050404040405020301030403010202020103080603050102040305040202030305070605050504050504030104040504040205040304040502020203050401020203000409060405010103030503030203030507060405050304050402010304050305020504040404050202010304040103030301030806040502010303040403020402060706040605030405040302030404040403050404040406020301030404000302020103080604050102040305040202030206060505050403040504030204040504040204040404040602020203050400030303010307070405010103030503030204030506060405040404050403020303050404020504040403050203010304030103030301030707040401010303040303020402060506040504040505040302030404040402050403050305020202030304000202020103080604040102030305040202030305060604050403040505030203040503040205040404030501020203040301030303010307060504020102030503030203030506060405040304050303010303040404020604040404050203010203040103020201030706040502010303050403020303060605040404030505040201030304030502050404040304020202030404000302030104070604050202030305030202030306060505050403050504))))
   else (if Nat.blt i 55 then (if Nat.blt i 52 then (if Nat.blt i 51 then 0x4030404060405030605050604060303030305050103020302040a080507020304040504040303030608070606050405060604020503060405020605050504060202020205040204020302040a070508010304040604030203030708070606050405050503020404070405030606050505070303020205050103020302030907040802020304060403030304070906070605040605050403040306040403050505050507020303020504010402030204090804070203040305040303030306080706050505060505040204040604050305050505040603030202050401030203020409070407010304040603030203030608070606050506050503020404070404030604040405060303030305040103020302040907050702020304060403020304060906060605040505050302040306040503060505040507020202020504020403030204090705060202040305040303040306090606060505050505030204040604050306050504050603030202040501030202020409070407010304040604030203030609060605050405040503030403060405030504050504060202020205040104030303040907040701020304060403020304060806060505040605050302040406050503050406050406030302020404010302030204080804060203030305040303040306080706060504060506030204030604050305040504040602020303040501030202010308080406010204030504030203040608070506050405050503020404060505020604040405060202020305040104030302040907040601020304060403020304060906050504040504050202040406040502050305040407020202020404010302020103090704050202030305040303030305080605060404050504030204030505050305030505040602010203050401040303020409070406010204030504020203030608060606040405050502020304050405020504040504060202020305040103020301030906040501010303060403020304060706060605030405050302040306040403050404040406020202040404010302020103080704050201040305050303030206070606060503040504
      else 0x4040504070404030706060505070303030304040104030303030a08050903020304060404030403070a080706060507050503030504080405030605070505060303030305040104030403040a08050903030404060404030303070a070706060507060604040504070405030605070505060404030304040104030303040a0805090203040406040403040407090807060606070606040306040704050307050604050703030304050501030204020409080508020304040604040304040609080707060506060503040504070405030705060505070203030304040204030403040a08060803030403050404030304060a080706050507050504030503070505030705060505070304020304040203020303030a080508020304040604040204040609080706060507050603030504070405030604060604070303030304050103020402040a080509020304040604040304040709070806060607050604040503070404030605050505070304020304040204030303040a07050903030404050404030303070907080606050605060403050407050503070505050507030303030405010302030203090805080203050406030302040407090807060605060605030305040704040307050505050702030203050502050304030409080507020304040604040304040709070705050507050504030504060405030605060505070303020304040104030302030a080607020304040504040303030609080706050606050503030504070405030605060504070303030305050104020402040a080508020304040504040203040709070706050607050604040504060405030705050505070203030305040204030302040a080508020203040604040304040709070706060506060504030504070505030705060505070303030304050103020302040a080508030304040604040303030709070707060506060504030503070404030705050505070303020305050204030302040908050702030404060403020303070807070605050605050403050406040502060505050406030302030404020302030204090804070203030406040303030406090706060505060505)
     else (if Nat.blt i 53 then 0x4040505080506030705060705080302030305050304030403030a09060902040505050405030404090b080707070507070504040504080506030705060806080303040406060204030403040a0a060903030405060505040504090b0a0707080507070605040505080606020705060706080302030405060304030403040b09060903040504050505040403080b090707060507070604040505090506030704060705070303030304050204030303030b09070902040504060404030404080c090606060607070604030504080505020705070805070303030405050203020402040b09060803030405060404030404070b090706070608070604040505080506030705060605070303030305050204030403030b08060a03030504060505040404080b090707070507070504040504070505030705060705070303040404060204020302030a09060902030504060404030404080b090707070507070504030504080505020806060705070203030305050204030403040a09060902020404060404040404080a090606060507060504030505080406030705060705060303030304040204030303030b09070803030504050404040403070b080707060607060604030504080505020705070705060303030405050103030402040a08060802030504060404030404070b070606060607060604030504090405030705060606060303030304050204030403040a09060903030404060404030404080b070807070507060504040504080505030805060606070303030304040204030302030a08060903030403060505040403080b080706060507050605030604080505020805070606070303030404050204030403040a09060802030404060404030404070a080706060507060604040503080404030705070604060304030304040204030403030909050802030404060404030404070a080706060607060604030504080505020705060505070303030405050104020402040a08060903030403060405040403070a080706070506060503040504080405030705060505070303030304040204030403030a08060802030404060404030403060a0806070705060605
      else (if Nat.blt i 54 then 0x5040504080605040806070807080302040405050304040404040b0b070903040505050605040404090b0a0806070708070705040605080606030704060806070403040305040304040403030c0b070902040605050605030404090c090806070708070704040505090606030805070806080403040405050203030403040b0a080902040506060605040404090c090707070708070705050505080606040805060707080302040405040304040404040b0a070a030405050506050404040a0c090807070608070604040505080506030805060707090403040305040203030304040c0a070902040505060505030404090b090806060607070605040605070506030805060707080302040405050304040304040b0a070803040505060505030504090b0a0806060708070605040605080606030804070806070403030404050304030303030b0a070903040505050605030404090b090706070708070604040505080507030704060706080303040405050203030403040c0a070802040505050504030404080c090806070607080504030605080606030705060706080302040405050304040404040b0a070803030505060505030504080c090807080607080504040505080507030805070707080403030305040204030303030b0a070903040505050505030404090c090806070608070604040504080506040704070706070303040405050203030403040b0a060902040605050404030404090b080806070608070604030605080606030705070806070403030305040304030403030b0b060903030505060505030504080b090806080608070604040504070605030705060706070303040405050203030403040a0b060903040504050505040404080b090707080507070504030505080606030705060706070302040405050304040403040b0a070802040505050404030404080b090706070507060603040505080506030705060706080303030305040204030303030b0a060802040405060505030504070b090706070607070604040504080506040704070805070303040405050203030402040a0a070903040504050505040404090b0908060706070706
       else 0x5050605090806030806070807090404050406040304040403050b0d090b030406060607050403050a0d0b0807090709070704060506090707030806080807090403050405040404050404050c0c080b030506050506050404050a0d0b0807090709080605060605080806040906080807090404040405040304040304050c0c080b030507060506050404050b0c0b0906080709070704050505090707030805080807080403050406040304040403050c0c080b030406060606050403050b0c0b0807080709080705050605080706040805080907090404050405040304040404050b0d080b040406060506050404050b0c0b0807090709070705050605080806030806070807090403050506050304040403050b0c070a030406060506050304050b0b0b0808090609070704050605080706030806070807090303050405040304040404050c0c080a030406060506050404050a0c0a0807080709060705040605080705030806070808090403040405040304040303040c0c080a040406050506050404040a0c0a0807080709070704040605090606030805070807080303050505050203040404050c0c070a030406060505040404050b0c090907070709070705050605080705040805060807080302040405040304040304040b0b070a040406060506050403050a0c0a0807080608070605040705080706030806060808080303050506050304040404040b0c070a040406050506050404050a0b0a0807080708070604050604080606030806070807080302050405050304040405040c0b080a030406050506040304050a0b0a0806070708060705040605090706030906070806080403040405040304040304040c0b080a04040506060605040405090c0a0807070708060704050605090606030805070806080402040405050303040403040c0b070903040605050605040405090c0a0907070709070705050605080605040805060707080302040405040304040404040c0a070a030406050506050304050a0b090907080708070605040605090606030805060807080403050406040304040403050b0c070a03040506060605040505090c0a09080807080707)))
    else (if Nat.blt i 57 then (if Nat.blt i 56 then 0x5060607090708040a070809080b0605040305050404050404040d0d0a0c040405070707060505050b0e0d0a080a080a0907050707060808070409060809070a0504050406050404040504050d0d0a0c040505060607060504050c0d0d0a0809080a0907050606060907080409060808070b0404050405050404050404050d0c0a0c040506060606060505040c0d0d0a080a080a090605060706080807040a060708070b0505050406040404050504050d0d0a0c040606060607060405040b0d0d0a080a0809090706060706080807030a070809070b0505050406040404050405040d0d0a0c040506060607060504040c0d0d0908090809090705060607080708040a07080907090505040305040404050404040d0c0a0b040506060606060504040b0d0c0908090809090705060706080707040906080a07090504050406040303050404050d0c0a0b030506070607050405040b0d0c0a0809080a0907050606060807070409060709070a0404050406040404050404040c0c090c040506060507060404040c0c0c0a070908090907050707050808060409070709070a0504050407030404050404050c0d090b040506060606060505040c0c0d0a080908090907060607050808070309070709080a0504050406040404060405040c0d090b040506060607050405040c0c0c09070908090808050606050707070408060709070a0505040405040304050304040c0d0a0b040405060507050504050b0b0c090708080a080705060605080806030806070807090504050406040303050403050c0c090b040506060606050404040b0c0c080709080a0807050606060807070309060708070a0404040405040404050404050c0c090c030506060607050404050c0c0c09080908090807050606050808060409070708080a0504040406030304050404060c0c090b030506070607050404050c0c0c09070808090707060606060808060309070808070a0504050405040403040403050c0d080b040506060506060404040b0c0c0907080809070705060605080707040806080906090504040405030304050304050b0d080b030506060606050404050b0c0c080709080a0707
      else 0x6070807090807050a07080a080c0504050405060405060405050f0d0b0d050607060707070505050d0e0d0c090a090a0a07070609070a0808040a07080a090c0505050506060304050505060f0e0b0d040506060807060506050d0e0e0c090b090a0a0706070806090708040a07080a090c0504050506060404050404050f0e0b0c040506060708070505060c0e0e0b080a0a0a090706060806090807040a08080a080b0605050405060404060405050f0f0b0c040606060707070505050c0e0e0b080a0a0b0a07060607070807080509070809080c0505050406060304050405050f0e0b0c040506070707060406050c0e0d0b080b090b0a0606070806090707050a070809080c0505050406060405060405050f0e0b0d040606060607060505060d0e0d0c090b090a0a0706060806090708040a07080a080c0605040406050304050405060f0d0b0d040607060707070505050d0e0d0c080a090a090706070806090807040a08080a080b0505050406060404050405060e0e0b0c040506060707060506050d0e0e0b080a0a0a0a0706060806090808040a07090a080b0605040405060405060405050e0e0b0c040506060607070505050d0e0e0b080a0a0a0a0806070706080708040a070709080b0505050406060304050505050f0e0b0c040507060707070505050c0e0d0b080a090a0a0706070806080807050a070809080b0504050406050404060405050e0e0b0b030506060707060506050c0e0d0b080a090a0a0705060706090708040a07080a080b0605040306050404050505050e0e0b0c040506060607060505050d0e0d0b0809090a090706070706080807040a08080a070a0505050406050403050404050e0e0a0c040607060607070505040c0d0d0a080a090a090706070706080808040a060809070a0504040305050404060405050d0e0a0c040506060707060405050c0d0e0a080a090a0a0605070706080708040a070709080b0505050406040304050504060d0e0a0c040506060607060505050c0d0e0a080a08090a0706060706080808030a070809080b0504050405050404050405050e0d0b0c040506060606070505040c0e0d09070909090907)
     else (if Nat.blt i 58 then 0x80709080a0908050b0a0a0a080c06050605050704050506040610100d0e060607070708060506060f0f100d090b0b0c0a0807070807090909050a090a0b080c07050504050704050606050610100c0e050607080807060506050f0f100d0a0b0b0c0b09080709080a0908050b090b0a090d060506050606040505060507100f0d0e050507080808060506060e0f0f0c0a0b0b0c0b0807070808090808050b090a0a090c060506040507040506060506100f0d0d060607070708070605060e100f0d0a0b0a0c0b08070808070a0808060b090a0a090d060505040606040506060507100f0d0f050607070808060506050f0f0f0d090b0a0b0a08070708080a0808050b090a0a080c060506040607040405060407100e0c0e050507070808060506060e0f0f0d090b0a0b0b0807070807090809050a080a0a090c050405040506040506050506100f0c0e050506070708070505060e0f0f0c0a0b0a0b0b07070708080a0908050b08090a090c060506040606040405060507100f0d0e040607070808060506050e0f100c0a0c0a0b0b0707070708090808050b08090a090c050505040607040506050606100f0c0e040506070808070506060e100f0b090b090b0a0807070807090808060b080a0a090d060505040606040405060507100e0c0d050507060708070505060d0f0e0c090b090b0a08060708080a0808050a080a0a080c060505050607040405050506100e0c0e040607060808060406050e0f0e0c090b0a0b0b0807070807090807050a080a09080c050505040506040506050506100e0b0e040506070808070506050e0f0e0c090b0a0b0b08070708070a0808040a08090a090c0605060506060304050605060f0f0b0e040607060708070505060e0f0f0c090b0a0a0b0807070806090808050a08090a080d050505050506040506050506100e0c0d050607070807070605050e0e0e0b080b0a0a0a0807060807090808040a08090a070c0605050405060404060405050f0e0c0c040506070807060506050d0f0e0b080a0a0b0a0806070807090708050a07090a080c050505050606030405050506100e0b0c040506060707070505050c0f0e0c090b0a0a0a08
      else (if Nat.blt i 59 then 0x70909090a0809060b0a0b0a0b0d06060705060704050607050711110f0f060608080908070506060e10120e0b0a0b0c0b0a08080a090a0808060b0a0b0a0b0d06050705060805050706050612110f0f070608070808070606060e10120f0a0a0c0c0a0a070809090a0809060b0a0b0b0b0d06060604060704050607050711100e0f060608070908060506060e10110f0a0a0c0c0a0b070909080a0808070c0a0b0b0a0d06050705060805040607050711100e10060508070908070506060f10110f0a0b0c0d0a0a080809080b0909060b090b0a0a0d06050704050704050606060611100e10070608070808070606060f10110e0b0b0b0d0b0a070909080a0809060b0a0a0a0b0d07050705060704050607050710110e0f060608070808060506050f10120e0b0b0b0c0b0a080809080b0908050b0a0b0b0b0d06050705050705040506050611110e0f060607080908070605060f10110d0a0b0b0d0b0a070809090a0809060b0a0b0b0a0c07050604060704050607060710110e0f060608070809070606060e11110d0a0b0b0d0b0a070909080a0808060a090b0a0a0d06050705060704050606050710100e0e050608070808060506060e10110e0a0b0b0d0b09070809080b0809050b090a0a0a0d06050605060704050606050611100e0f060607080908070605060f10100e0b0b0a0c0b09070809080a0808050b0a0a0a0a0d06050705060704050606050710110d0f060607070808070605060e10110d0b0c0a0c0b09070809080b0909050b0a0a0a0a0d06050605060704040506040610100d0f050608080807060506050e10100d0a0b0b0c0a09070809070a0809050c0a0a0a090c07060605050704050606050611100d0e060507080908060505060e10100d0a0b0b0c0b09070809080a0808060b090b0a090c060506050606040506060507110f0d0e060607070808070506060e10100e0a0b0b0c0b08070708080a0808050b090a0a090d060506050507040506050506110f0d0f050607080807060506050f100f0d0a0b0a0b0b08070809070a0808050b0a0a0a090d060505040607040506060507110f0d0f050507080808060505060f100f0d090b0b0b0a08
       else 0x8090a090c0909070c0b0d0c0b0d0707070507080506070606071212101106070808090808050806101212100c0c0d0c0c0c0808090a0b0909070b0b0c0c0b0d06060705060705050706060711111010070608080909080507070f1212100b0c0c0d0c0b08090a090b0909070b0b0c0b0b0d0606070506080506070607071111101107070808080808060707101211100c0c0b0c0c0b09080a090c0909060b0b0c0c0b0d0606070606070505070606081112101106070808090807050806101212100c0c0c0c0c0b080909080b090a070c0b0c0c0c0d06060705060805050606050811120f11070607090909080507071012120f0b0b0c0d0b0c090809090b0909060c0b0d0c0b0d06060705070805050607060812121011070608080909080607071011120f0b0b0c0d0b0c080909090b090a070b0a0d0b0b0d06060705060705050606060711111010060708080908070507061013120f0b0b0d0d0c0b080909090b0909070b0b0c0c0b0e06060705050805060706060711111010070608090a09070507070f12120f0c0c0c0c0c0b080809090a0809070c0b0c0c0b0e06060605060805050607060811111010070608080909080507071012120f0b0b0d0c0b0c080909090b0909070c0b0c0c0b0d06060705060805040606050711120f11060708080908070507061011120f0b0b0c0c0b0c09080a090b0909070b0a0c0c0b0d07060705050805050706060712121010070608090a08080506060f11120f0b0b0d0d0b0c080909080b0809070b0a0c0b0b0d06060705060805050606050711121010070608080909080607070f11120f0b0c0d0d0b0b080909090b0809070b0a0c0b0b0e06060705060805050706060711111010060708080908070507060f11120f0c0b0c0c0c0b080909090a0809070c0a0b0b0c0e07060604060804050707050711110f10060608090908070506060f11120f0b0b0c0d0b0b080909090a0808070c0b0c0b0b0d06060705060805040606050711110f10070608080909080607060f11120f0b0b0c0d0b0b0808090a0b0909060b0a0c0a0b0e06050705050805050706050611110f10060708080908070507060f11130f0b0b0c0d0b0a)))))
  else (if Nat.blt i 70 then (if Nat.blt i 65 then (if Nat.blt i 62 then (if Nat.blt i 61 then 0x9090a0b0c090a070d0c0e0d0b0f07060806070806060807070713131312070709080a0809070907111514110c0e0e0d0e0c090a0a0a0d0a09080d0c0e0d0c0f08060705070806060707060813131213060809080a0909070907121413110b0d0e0e0d0c0a090b0a0c0b0a070e0c0e0d0b0e08060706070806050707060813141213070709080a0909070807131314110c0d0e0e0d0c09090a090c0a0a080e0d0e0c0b0e0705070508080606070707081413131307070908090809070906121414110c0d0f0e0d0c09080a0a0d0a0a070d0c0e0c0b0e08060806070806050707060813131212070809080a0908060907121313100c0d0f0e0d0c09090a0a0c090a070d0c0d0c0b0f07060706070807060706070813121212070708090a0909070807111413110c0d0e0e0e0c0a090a0a0d0a09070d0c0e0c0b0f0706070507080606070706081312121207080808090809070806121413100b0c0e0e0d0c09080a0a0c090a070e0c0e0c0b0e07060806070807050706060813121112060809080a0808060806121413100b0c0e0e0d0c09090a090c0a0a070d0b0e0c0b0e06050705060806060706070713131112070708090a0909070807121314100c0d0e0e0d0b0a090a0a0c0a0a070d0c0c0c0b0e0706080607070605070707081313121107070808090809070806121313100c0d0d0d0d0c09090a090c090a070d0c0d0c0c0e0606070607080605060606081312121106070908090808060906121213100b0c0d0d0c0c0a090a090c0a09080d0c0d0c0c0e07060705070806050706060813121111060708080a0908060807121312100b0c0e0d0c0c0909090a0b0909070d0c0d0c0b0e0606070607080705070606081312111207070908090809070806121212100c0c0d0d0c0c090909090c090a070c0b0d0b0b0e0605070506080606070606071211101106070908090808050806121212100c0c0d0d0d0b09080a090c0a09060c0b0c0c0b0e06060806070805050707060712121011070608080909080607071112130f0c0d0c0c0d0c080909090b0909070c0b0c0c0c0e06060805060806050606060713121011070708070908080607061112130f0b0c0c0d0b0c
      else 0x90b0c0a0e0a0b090f0c100e0c1008070907080707060707060814141316080709090a0a09070a08131615130d0e0e0f0e0f0a0a0c0b0d0b0a080e0c100d0c1008060906080807070808070914151215080809090a090a080a07131516130d0f0e0f0e0e090b0b0a0d0a0b080e0c0f0d0c10080609070808070607070608151413150708090a0a0909070908121516130d0e0e0e0e0e090b0c0a0d0a0a090e0c0f0d0c100706090608080706060706081414131508070908090909070a07121415130d0d0d0e0d0e080a0b0b0d0a0a080e0c100d0b1008060806080807060707060814141314080809080a0909070a07111515130d0e0e0f0d0e090b0b0a0d0a0a090f0c100d0b1008060907070707060707060813141315070809090a0909070907121515130d0e0e0f0d0e090a0c0a0d0b0a080e0c100c0b100806080607080706070707081315131508070908090909070a08121515130d0f0e0f0e0d090a0b0a0d0a0b090e0c0f0d0c1008070907070806060708060813151215080809090a080a070a07121515130d0f0e0e0e0d090a0b0a0e0a0a080e0d0f0d0c1008060807070907050707060714141315070809090a0909060a07121515120c0e0e0f0d0e090a0b0a0d0a0b080e0d0f0d0b0f080608060709060608080708131413140707090a0a0909070908121515130c0e0e0f0d0e090a0b0a0d0a0a080e0d0f0c0b0f080608070708070507070608131413130807090909080a070907111614120c0e0e0f0d0c090a0a0b0d0a0a070e0c0f0c0b0f07050806070907060807070813131314070809090a0909070a07121514120d0f0f0f0d0c090a0b0a0d0a0b080e0c0f0d0b0f08060806070806050707060813141214070709090a0909070907121415120d0e0e0e0d0d0a090b0a0d0b0a070e0c0f0d0c0f08060806070906050707060813131314070709080a0809080906121415110d0d0e0e0d0d090a0a0a0c0a0a080e0c0f0d0b0f08060805080906060807070813131313070809080a0909070907121414110c0e0e0e0d0d0a0a0b0a0d0a0a080d0c0f0d0b0f08060806070806050707060813131313070709090a0909070807121514120c0e0f0e0d0c)
     else (if Nat.blt i 63 then 0xc0b0d0c0d0c0a09100e100e0e1108080a070809080708080709161715170709090a0b0a0b080a09151618150f0f0e10110f0b0c0c0b0e0b0b09100e110e0e1208070907080a080708070708171715170808090a0b0a0b080a09151618150e0f0e10100f0b0c0d0b0e0b0a0a100e110e0d11080809060909080708080709161715160808090a0b0a0b080a09151618150e0f0e11110f0b0c0c0c0e0b0b09100f100e0e1108070a0708080807080707091617151608090a0b0b0a0a070a09151717150e0f0e11110f0b0c0c0b0e0b0b0a100d110e0e11070709070809080708070709161715170808090a0a0b0a080a09161617150e100f11110e0c0c0d0b0d0c0b09100e100e0e1108080a070809080708070709151715170808090a0b0a0b080b08151618150e100e10110f0b0c0c0b0e0b0b09100e100e0e12070809070809080708070609171615160809090a0b0a0a080a08151618140e0f0e10100f0b0b0d0b0e0c0a08100e100e0d11080809060809080708080709161715160808090a0a0b0a080a09151617140e100e10100f0a0c0c0b0e0b0b090f0d100e0d11080709070808070708070609161615160808090a0a0a0a080a08141617150e100f10100e0b0c0c0b0e0b0a090f0d0f0e0d110707090608090807080707091616141608080a0a0b0a09080a08141617150e0f0e0f100f0a0b0c0b0d0a0b090f0d100e0d1208070906080807070807070916151416080809090a0a0a080a08141617140d0e0e0f100f0a0c0c0b0d0b0b090f0d100e0c1108070a060809080607070709151613160808090a0a090a080a08141517140d0f0e0f100f0a0b0d0b0d0b0a090f0d100e0c110707090608080707080707091516141507080a0a0a0909070a08131517140d0f0e0f100e0a0c0c0a0d0b0b080f0d100e0c1108070a07080807060707070815161415080709090a0a0a080a09141517140d0f0f0f100e0a0c0c0b0d0b0a090f0c0f0e0c1107070906080807060707060815151415080809090a090a080a08131516140d0f0e0e100e090b0b0b0d0a0b080f0c100e0d1108070906080807060708070915151316070809090a0909070a08131516140d0e0e0f0f0e
      else (if Nat.blt i 64 then 0xc0d0e0c0f0c0b0a120f1210101109090a08080a08080909080918191818090a0a0a0b0a0c090c09171719180f10101212110c0d0e0d0f0d0a0a110e120f101108080b09080a0708090907091818181808090a0b0c0a0b080b0a17171a180f10101212100b0d0e0d0e0d0b09110e110f101208080a08080b0807090807081818171808090a0a0b0a0b090b0a171719170f100f1112100c0d0e0c0f0d0c0a120f110f111208080a08080a08080908080918181719090a0a0b0b0a0c090b09171819170f100f1211100c0c0f0c0e0d0b09120f11100f1108080b08080a08070908070917191618080a0b0b0c0a0b080b0a171719170f100f1211100c0d0e0c0f0c0b0a120f110f0f1107080a08080a0807090808091818171808090a0a0b0a0b090b0a171719160f100f12120f0c0d0e0c0f0c0b0a110e110f101208080b0808090707090807091818171709090a0a0b090c090b09161619170f101012120f0b0d0e0c0e0c0b0a110e110f101208070b08080a08070908070918181717080a0b0b0b0a0b090a0a161719170f100f11120f0b0d0e0c0e0c0c0a110e110f101208080a07080a0807090807091717161808090a0a0b0a0c090b0a171718170e0f0f11110f0a0c0d0c0e0c0b09110f110f0f1108080b08080908060908070917171618080a0a0a0b0a0c090b09161718170f100f1211100b0c0e0b0e0c0c0a110f110e0f1208080a07080a08070908080a17181518080a0a0b0c0a0b080a09161719160f101012110f0b0c0e0c0e0c0b09100e110e0f1209080a080809080708080709181716170809090a0b0a0b080a0a151618160f101012110f0b0c0d0b0e0b0b09100e110e0f1208080a07070a080608080709171716170809090a0b090b090b09151618160e0f0f11100f0b0c0d0b0e0c0a0a100e110e0e11080809070809080708080709171715160809090b0b0a0b080a09151718160e0f0e11100f0b0b0d0c0e0b0b09100e120e0f1108080a070809090708080709171715170808090a0b0a0b080a09161717160e0f0f11110f0b0c0d0b0e0c0b0a100d110e0e11080709070809080708080809171715170809090a0b0a0b080b09161618160f0f0f11110f
       else 0xe0e100d100e0c0b12101213111309080a09090a09080a0907091b19191a090a0b0c0b0a0c090d0b19191a1a1112111313110d0d0f0d0f0d0c0a1210121311130a080a09090a09080a09080a1b19191a090a0b0c0b0a0d0a0e0b19191a191111111313110e0d0f0c100e0c0b13101213101209080b09090a09080a0908091a19191b08090a0c0c0b0c090d0b1a191a191111121313110e0d100d0f0e0c0a13101311101309080a09090a09080a0a080a1a19181a090a0a0b0b0a0c090d0b1a181b191111121313100e0d0f0c100d0c0b120f131211130a080b09090a08080a0908091b19191a090a0b0c0c0a0d0a0d0b1a191a191111121413100e0d0f0d100e0c0b12101212111309080b09080a0908090907091b19191a08090a0c0c0b0c090c0b1a191a191111111314110d0d0f0d0f0d0c0a1210121210120a080a09090a08090a09080a1a19191a090a0a0b0c0b0c0a0d0b19191a191010111313110d0d0f0d100d0c0b13101211101209080b0908090908090907091a19181a090a0a0b0c0b0c0a0d0a1a191a191010111313100e0c0f0d0f0e0c0a110f1312101209080a09090a08090a0a080a1a19181a0809090c0c0b0c090c0b19191a181010111413100d0d0f0c0f0d0c0a120f1211111309080b09090a08080a0907091a19191a090a0a0b0b0b0c090c0b19191a181110111313100d0c0f0d0f0e0b0a110f1211101309080b09080a0908090907091a191919090a0a0b0c0b0c0a0c0a191819180f10111312110d0d0e0c0f0d0c0a120f1211101209080a08080a0808090a0709191918190909090b0c0b0c090c0a191819180f10111312110d0d0f0c0f0d0b0a120f1210101209080a09080a0908090907091919181809090a0b0b0b0c090c0a181819180f10111313100c0d0e0d0f0d0b0a120f1210101309080a09090b0808090a080918191719090a0a0b0b0a0c0a0c0a191819180f11111313100c0d0f0c0f0d0b0a120f1111101309080b09080a080809090709181a171908090a0b0c0a0c090b0a18171a1810110f1213110d0c0f0c0f0d0b09120f1211101209080a09080a0808090907091919181909090a0a0b0a0c090c0a18171a170f1010121211)))
    else (if Nat.blt i 67 then (if Nat.blt i 66 then 0xe0e100e100e0e0c1411141313140a090b0a09090b090b0a080a1d1b1b1d090b0b0d0d0c0d0a0d0b1c1b1c1c1213121415110e0e100d100f0e0c1411141312150a090a090a0b0a090b0b090a1d1c1a1d0a0c0b0c0c0b0d0a0d0c1c1b1d1b1213131415120f0e110e100f0d0b1310131312140b090b0a090a0a090b0a080a1d1b1b1c0a0c0b0d0c0b0d0b0d0b1b1b1c1b1213121415110e0e100d100e0e0b1411131313140a090b0a09090a080a0a080a1d1b1a1c090b0a0d0d0b0c0a0d0b1b1b1c1c1212121414120e0e100d0f0e0d0c1411131311140b090a09090a0a090a0a090a1d1b1a1b0a0b0a0c0c0a0d0a0d0c1b1a1c1b1213121414120e0e100e100e0d0b1411131211140a090b0a090a0a090a0a080a1d1a1a1b0a0b0b0c0d0b0d0a0c0b1b1b1c1b1212121414110e0e100d100d0e0c1310131211140a080a0a0a0a0a080a0a080a1d1a1a1b090b0a0d0d0b0c0a0d0b1b1b1b1b1213131315110f0e110d0f0e0d0b1310131312140a080b0a090a09090a0a09091c1b191b090b0a0c0c0a0d0a0d0b1b1a1c1b1213111314120e0e100d100d0d0b1310131312140a080a0a090a0a080a0908091d1a1a1b0a0b0b0c0c0a0d0a0c0b1a1a1c1a1212121314110e0e100d0f0e0d0c1411131211140a080a0a0a0a09090a0a090a1d1a1a1b090a0a0d0d0b0c0a0d0b1a1a1b1b1212121314110e0d100d100d0d0b1411131211140a090a0a090a0a090a0908091c1a1a1b090a0b0c0c0a0d0a0d0b1a1a1b1b1212121314110e0e100d100d0d0b1310121212140a080a0a0a0a09080a0a080a1c1a1a1a090b0b0c0c0b0d0a0c0b1a1a1b1b1212111314110d0d0f0d0f0d0c0b1310121211140a090a09090a09090a0908091b19191b090a0a0c0c0b0c090d0b1a1a1a1a1111111313120e0e100c100d0d0b1211121311130a080a0a090a0a080a0908091b1a191b090a0b0b0c0a0c090d0c1a191b1a1111121313120e0d100d0f0e0c0a13101312111309080a090a0a09090a0a080a1c1a191a090b0b0c0c0a0d0a0d0b1a191b1a1112121313110d0d100c0f0d0d0b1210131211130a080b09090a09080a09080a1c19191b090a0a0c0c0b0c090d0b19191b1a121112131311
      else 0xf0f110e130e0f0d1511151414160b0a0c0b0a0a0b0b0b0b090a1e1d1d1e0a0d0c0d0d0d0e0c0e0c1d1f1f1d141413151714100e120e120f0f0c1512151414150b090b0b0a090b0a0b0a090a1f1d1d1e090c0c0d0d0d0d0b0e0c1d1e1e1d1313131416140f0f110e120e0f0c1512151313150a090b0a0a0a0b0b0c0b090a1f1c1d1e090c0b0d0d0c0e0b0e0d1c1e1d1e1414131415130f0f110e110e0e0d1512141413160b0a0b0a0a0a0b0a0b0a080a1f1c1d1d0a0c0c0d0d0c0e0b0e0c1c1e1d1d1414141415140f0e110e120e0f0c1511151413160b090b0a0a0b0b0a0b0b080b1e1c1c1d090c0b0d0d0c0d0b0e0c1c1e1d1d1414141516140f0f110e120e0f0d1512131413160b0a0b090a0a0a0a0c0a080a1e1c1c1e0a0c0b0c0d0c0e0b0e0c1c1e1c1c1313131415130f0e110e110f0f0c1512141413150b090b0a0a0a0b0a0b0a080a1e1c1c1e0a0c0c0d0d0c0e0b0d0b1c1e1d1c1313131415130e0e110e120e0f0c1512141313150a090b0a0a0a0b0a0c0a090a1f1c1c1d090c0b0d0d0c0d0b0d0c1c1e1d1c1314131415120f0f110e110f0e0d1411141313150b090b0b0a0a0a0a0b0a090a1e1c1c1d0a0c0b0d0d0b0d0b0d0c1b1d1d1d1314131515120e0e100d110e0f0c1411141314150b090b0a0a0a0b0a0a0a080b1e1c1c1d0a0d0c0d0d0c0e0b0d0b1c1d1d1d1314131415130f0f110e120f0f0d1511141414150b0a0a0a0a0a0b0a0b0a090a1e1c1b1d0a0c0b0d0d0c0d0a0e0c1b1d1c1c1313131415130f0e110e110f0e0c1511141312140b090b0a0a090b0a0b0a08091d1b1b1d0a0c0b0c0d0b0e0b0e0c1c1d1c1c1213131415120e0e110e110e0f0c1511141413140a090a0a0a0a0b0a0b0b090a1d1c1b1d0a0d0c0d0d0c0e0b0d0b1c1d1d1c1313131515120f0e110e100f0e0c1411141413150b090b0a0a0a0a0a0b0a090a1e1c1c1d0a0b0b0d0d0c0d0a0d0b1b1c1d1c1313131516120e0e100e100e0e0c1411131413150a090b0a090a0b090b0a080a1e1b1c1d0a0c0b0c0c0b0d0b0d0c1b1c1d1d1313121416120e0f110e110f0e0d1411131412140b090a090a0a0a0a0b0b090a1d1b1b1c0a0c0b0d0d0b0e0b0d0b1b1c1d1c121312141512)
     else (if Nat.blt i 68 then 0x1010130f1311110f1814161616180b0b0c0c0c0c0c0c0c0b0a0a22201f210b0e0c0d0e0d0f0c100e1f221f211616151717161010130f1310110e1814161616180c0b0c0c0b0c0d0b0c0b090a22201f200b0e0d0e0f0d0f0d0f0d1f211f211616151717161010130f1311120e1713151616180b0b0c0c0c0b0d0b0b0c090a21201f200a0d0c0d0e0d0f0c0f0e1f211f20161614161816100f120f1310110e1713151616180c0b0c0b0b0b0c0b0c0b090a211f1f200b0e0c0e0e0c0f0c100e1f221e201515151616161010120e1310110e1713161515170c0b0c0b0b0b0d0b0c0a080a201e1e200b0e0c0e0e0c0f0c0f0d1f211e1f151514161715100f130f1311100d1713161515170b0a0c0b0b0c0c0b0c0b090a211f1f200a0d0c0d0d0d0e0c0f0e1f211f1f1515151617151010120e1310100d1612171515170c0b0c0c0b0b0c0b0c0b090a211f1f200b0d0c0e0d0d0e0d0f0e1f201f1f161515161715100f120f1210100e1612151515170b0b0c0b0b0b0c0a0b0b090a201e1e200b0d0c0e0e0d0f0d0e0d1e201e1f1515141517150f0f120e1310100d1612161615160c0b0b0b0b0b0b0b0c0b090a201e1e1f0a0d0b0e0e0d0e0c0f0d1e201e1f1515141516150f10120e1310100e1612161515160b0a0c0b0a0b0c0a0c0a0909201e1d200a0d0c0d0d0d0e0c0f0e1e201e1f151514161615100f120f13100f0d1613151515170b0a0b0b0b0c0c0a0b0b080a201f1d200a0e0c0e0d0d0e0d0e0d1e201f1e1515151616150f0f120e130f100d1512141515170b0a0c0b0a0b0b0b0b0b090a201e1d1f090d0b0e0e0d0d0c0e0d1d1f1f1e1515131516151010120f120f0f0d1512151515170b0a0c0b0a0b0c0b0b0a0809201e1e1f0a0d0c0e0d0c0e0c0f0d1d1f1f1e1414141516150f0f110e120f0f0d1512151515160b0a0b0a0a0b0c0b0c0b090a201e1d1f0a0d0c0e0d0c0e0c0e0d1d1f1f1e1414141516150f0f120f120f100d1612151414160b0a0c0b0a0a0c0b0b0a090a1f1d1d1e0a0c0b0e0e0d0d0b0e0d1c201e1e1414141516140f0f110f120e0f0c1511151414160b090b0b0a0a0b0a0b0b080b1f1c1d1f0a0d0b0d0d0c0d0b0e0d1d201e1d141414151614
      else (if Nat.blt i 69 then 0x101014111411110f1814171817190c0c0c0c0d0c0c0b0c0c090c232121220b0e0d0e0f0f100d100e20222223181715171a17101114111311120f1814171817180d0c0c0c0c0d0c0c0c0c0a0b232121220c0e0d0f0f0e100d0f0e1f222223171716171917101014111411110f1915171717180d0c0d0d0b0c0c0b0c0c0a0b232121220b0f0e0f0f0e0f0c100d21232222171716171916101114101411110f1914171717180c0b0c0c0c0c0c0b0b0c090b232120220b0e0d0e0e0f0f0d100e20222222171816171816111015111311110e1814171717180d0c0d0c0c0c0b0b0c0c0a0b232121210b0e0d0e0f0e100d100e20222222181716171916101014101411110f1914161718180d0c0c0c0c0c0c0b0c0c090b232121210c0f0d0f0f0e100d0f0d20222222171615171817101114101311120f1814161617180c0b0c0c0c0d0c0b0d0b0a0b232120210b0e0c0e0e0e0f0d100e1f222122171715171816101013111410110f1914171617180d0c0d0d0b0c0d0b0c0b090b232120210b0f0d0e0f0e100d100e1f232122171715171816101113101411110f1813171617180c0b0c0c0c0c0c0b0c0c090b23211f220c0f0d0e0f0e100d100d20222021171715171917101014101311110e1813161617180d0c0d0d0b0c0c0b0d0b090b22211f220b0e0c0e0e0e0f0c100d202221211717141619170f1013101411110f1813161717170c0b0c0c0b0b0c0b0c0b090a23211f210b0e0d0e0f0e0f0d100e1f222121161614171817101113101311100f1813161616180b0b0c0c0c0c0c0c0c0c0a0b23211f210c0e0d0e0f0e100d100d1f2121211616151718161010130f1310110e1813161616180c0b0c0c0b0c0d0b0c0b0a0a23201f210b0e0c0d0e0e0f0c100d1f2120211616151718161010130f1211110f1812171616180b0b0c0c0c0c0c0b0c0c090b22201f200b0e0c0d0e0d0f0d100e1f2220211716161718170f1013101310110e1813161617180c0b0c0b0b0c0c0b0c0b0a0a22201e210c0e0d0e0f0e100d0f0d1f221f211615151617161010130f1410110f1713161616180c0b0c0c0b0b0c0b0c0b090a21201e210b0d0c0d0e0e0f0c100e1f222021161615171716
       else 0x11121412141313111a161819181a0d0c0e0d0d0d0d0c0d0c0a0b252322240c0f0f0f1010100e100e222423241718181a1b1811111412141213101a161919181a0d0c0d0d0e0d0d0c0c0c090c262322250c0e0f0f0f0f100e110f232523241818181a1b18111114111512141119161819191a0d0c0e0e0d0d0c0d0d0c0a0c262322250c0f0f0f0f0f110e100f23252324181817191b1811121412141213111a15181918190d0c0d0d0e0d0d0d0d0c090c262322240b0f10100f0f100e100e22252325171717191b1811111411141213101a16181818190d0b0c0c0d0d0c0d0d0c0a0c252322240c0f0f0f0e0f100e100e21242324171717191b1711111412141214101a15191818190d0c0d0d0d0d0d0d0d0c0a0b252223230c0f0f0f0f0f100e0f0e22242323181717191b1710111312141213101915191818190d0c0c0d0d0c0d0c0c0c090c242222230c0f0f0f0f0f0f0d100e21252223181717191b17111114111312131019151819181a0d0c0c0d0d0d0c0c0c0c0a0c242222240c0e0e0f0f0f100e100e22242223181716181a17111015111312130f1915181917190d0c0d0d0c0c0d0c0c0c0a0b252223230c0f0e0f0f0f100e0f0e21242323181716191a1810111411141213101915181818190d0c0c0d0d0d0c0c0d0d0a0c242323230b0f0e0f100f100d100e21242324181716191a1711111411131212111a15181818190d0c0d0d0c0d0d0c0c0c0a0c242222230c0e0e0f0f0f100d100e21232224181817191a1710111311141212101914171818190d0c0c0d0d0c0c0c0c0d090c232222230c0e0e0f0f0e100e0f0f21232223181816181a1711111411131213101814171918190d0c0c0c0c0d0c0c0c0c0a0b242121220b0f0e0f0f0f0f0d0f0e20242222181716181917111014111312120f1814171817180d0c0c0d0c0c0d0b0c0c090b232121230c0e0e0e0e0f100d100e21232122181716181916111013111411120f1815171817180c0b0c0c0c0d0c0b0b0c090c242122230c0e0e0f0f0e100d0f0e2123222218171618191611111411141111101814181817180d0c0d0d0c0c0c0b0c0c0a0b242122220b0e0e0f0f0e0f0d0f0d20232223181716181916))))
   else (if Nat.blt i 75 then (if Nat.blt i 72 then (if Nat.blt i 71 then 0x13121513151214121b17191b1a1b0e0e0e0e0e0e0d0d0e0d0b0c282525270e1010101010110f1110252725271a19191a1b1a13121512161314121b171a1a191a0e0e0e0e0e0e0e0c0e0d0a0d282626270e1010101110110f120f252726261a19191a1b1913131613151313131b171a1a191a0e0d0e0e0e0f0e0d0e0d0b0c282525260e0f100f1010110f120f242625271a1a191a1b1913121512161214121c171a1a1a1a0e0e0e0e0d0e0e0d0d0c0a0b272525260e0f100f10101110110f242625271a19191a1b1913121612151314121b17191a1a1a0e0d0e0e0e0e0e0c0d0d0a0c282425260d1010101010110f110f242624271a19181a1c1912111513151213121b17191a19190e0d0d0e0e0e0e0d0d0d0a0b272424250d0f100f1010110f110f232724261918181a1b1912121512141314121b171a1919190e0d0e0e0d0d0e0c0d0c0a0b272424260e0f100f1010110f100f242725261918181a1b1813111613151313111b171a1a19190e0d0e0e0e0e0d0c0c0d0a0c282425260d1010101010100f100f242625261918191a1c1812121512151214121b171a1a191a0e0d0e0e0d0e0e0d0d0d0a0b282324260d0f100f0f0f110f110f242524271a18191a1c1913121512141214121b17181a191a0e0d0e0e0e0d0d0c0c0d0a0c282324250d0f100f0f10110f100f232524261a1818191c1912111512151213111b16191a18190e0d0d0d0e0e0d0d0d0d0a0c272323250c0f10101010110e110e23252426191818191b1912121512141214111b161919181a0e0d0e0e0d0d0d0c0d0c0a0b272323240c0f0f0f0f0f110f110f23262425191818191b1813111512141313111b171919191a0d0c0d0d0e0e0d0c0d0c090c262423250d0f0f0f100f110f100f242525251918181a1b1912121412151313111a161919191b0e0d0e0e0e0e0d0d0d0c0a0c272423250c0f0f101010100e100e232524251918181a1b1912121512141313121a16181a191b0e0c0d0d0e0d0d0c0d0d0a0c262423250c0f0f0f0f0f110e110e23242425181717191b1911111411141213111a16191918190d0c0d0d0e0e0d0d0d0c0a0c262323250c0f0f0f0f0f110e100f232524251718171a1b18
      else 0x14151713161415131d191b1b1c1c0e0e0e0e0f0f0d0d0e0e0c0d2a2828290e101110101112101311272929281c1c1b1c1c1a14151713161415131d1a1c1b1c1d0f0f0f0f0f0e0e0e0e0d0c0d2a2828290e101110111112101211272929291c1c1b1c1d1b14141613171415131c191b1c1c1d0e0e0f0f0f0e0e0d0e0e0c0e292827290e101010111212101211272928291c1c1a1c1d1b14151613161416131c191b1c1b1c0f0f0e0f0f0f0e0d0e0e0c0d292727290e101010111112101211262928281b1b1a1c1c1b14141613171315121c191b1b1b1c0f0e0e0f0f0e0e0d0e0e0c0e292727280e101010111212101211262927281b1b1a1c1c1a14141613161315131d191b1b1b1c0e0e0e0e0f0e0e0d0d0e0b0d292826280e111010111211101211262928281b1b1b1c1d1a15141713161314131c181b1b1b1c0f0f0f0f0e0e0d0d0e0d0c0d292827280e101010101112101311262927291b1b1b1c1d1a14141612171314131c191a1b1c1d0e0e0e0f0f0e0e0d0d0e0b0d292727280e101010111112101211262827291a1b191c1c1a14141613161315131c181a1b1b1c0e0e0e0e0f0f0e0d0e0d0c0d292726280d1010101111110f1210262827281a1b191b1c1913131512161314121c191a1a1b1c0e0e0f0e0e0e0e0d0d0d0c0c282625270e0f10101010120f1210262726281a1b191b1c1a14131613151315131c191b1b1b1c0e0e0e0e0e0e0e0c0d0d0b0d282625280e1010101011120f1211262826271b1b1a1b1c1a14131613161414121b181a1b1b1c0e0e0f0f0e0e0e0d0e0d0c0c292726280d1010101111110f1210262828271b1b191b1d1a13131513161315131b181a1b1a1b0e0e0e0f0e0e0e0c0e0e0b0d282626270e0f100f1011120f1210252727281a1a191b1c1a13131513151415131b181b1b1a1b0d0d0e0e0e0f0e0d0e0d0b0d282626270e101010101112101210252727271a1a191b1c1913131513161314121c181a1b1a1b0e0e0e0f0e0e0e0c0e0d0b0c282625270d1010101111110f120f252727271b1a191b1c1914131513151314131b171a1b1a1b0e0d0e0e0e0e0e0c0e0d0a0d282525260e0f100f1010110f120f252826271b1a191b1c1a)
     else (if Nat.blt i 73 then 0x16161814181416151d1c1c1e1e1e0f0f0f10100f0f0e0f0f0c0f2c2a2a2c0f111111121313101312292c2a2c1c1d1b1d1e1d16161714181416141d1b1c1d1d1d0f0e0f0f0f100f0e0f0e0d0e2b292a2c0f111210111213111212282b2a2b1d1d1c1d1d1c16161714181416141d1b1c1d1d1e0f0f0f0f100f0f0e0f0f0d0f2b29292b10111210121213111313282b2a2a1d1d1c1d1e1c15151714181315141d1c1c1d1d1e0f0e0f0f100f0f0d0e0e0c0e2b28292c0f111110121313101312282b292b1d1d1c1d1e1c15161713171416141d1b1b1d1d1e0f0f0f100f0f0f0e0f0e0d0e2b292a2b0f111110111213111212282b2a2a1d1d1b1c1e1c16161814171415141d1b1b1d1c1d0f0f0f0f100f0f0d0f0f0d0e2b29292b0f111210111213111212282a2a2b1c1c1c1c1d1c15151713181316141d1b1b1c1d1d0f0e0f0f0f0f0e0e0f0f0d0e2b29292a0f101111111213101211282b292b1d1d1c1c1d1b16151714171416141d1b1c1c1d1d0f0f0f0f0f0f0f0e0e0e0c0e2b28292a0f101110111213111212272a292b1d1d1c1c1d1c15151713171316141e1b1c1c1d1d0f0e0f0f0f0e0f0d0e0f0c0e2b28282a0f111110111213111212272a292a1d1d1c1c1d1c15151713171416141d1a1b1c1d1e0f0f0f100f0f0e0d0f0e0c0e2a28282b0e101111121312101211282b282a1c1c1b1c1c1b15141814171415131d1a1c1b1c1d0f0f0f0f0f0f0e0d0e0f0c0e2b28292b0f101110111212111211282b292a1c1c1b1c1c1b15141713171416131d1a1b1b1d1d0e0e0e0f0f0f0e0d0e0f0c0e2b28282a0f101110111213111212272a292a1c1c1c1c1d1b15151814171416131d1a1c1c1c1d0f0f0f0f0f0f0e0d0e0e0c0d2b27282a0e101111111212101311272a292a1c1c1c1c1d1b14141713171315131c1a1c1c1c1d0f0f0f0f0f0e0e0d0e0f0c0e2a27282a0e101110101212101311272928291c1d1c1c1d1b14151713171415131c191b1c1c1c0f0f0e0e0f0f0d0e0e0e0c0d2a2727290f101110111212101212262a28291b1b1b1c1c1b15141714171415121c191b1b1c1c0f0f0f0f0f0e0e0d0e0f0c0e2a28272a0e101010111212101211272a29291b1c1b1c1c1a
      else (if Nat.blt i 74 then 0x17171815191518151f1d1f201f1f101010101011110f10100d102e2c2c2e111213111313141214142b2e2d2d1e1f1e1f1f1e17181815181618161f1d1f1f1f1f100f0f101010100e0f100d0f2e2c2b2e111212111314131114132b2e2c2d1e201e1f1f1e17171715191518151e1c1e201f1f111010111011100f0f0f0e0f2e2c2b2e111212111313131213132b2f2c2c1e1f1d1d1f1e17171815181518151e1c1e1f1e1f100f10101010100e0f100d0f2f2c2c2e111213111313141214132b2e2c2e1e1f1e1d1f1d17171915191518161e1d1e1f1f1f100f10101010100e0f100d0f2e2c2c2d101112121413131114132a2e2c2e1e201e1d1f1d16161815191417151e1d1e1f1f1f100f10100f11100f0f0f0d0e2e2b2c2d111213111313141113132a2d2c2d1e201e1d1f1d17171815191518161d1c1e1f1f1f100f10101010100e0f100d0f2d2a2b2d11121311131314121313292d2b2d1e1f1e1d1f1e16161714191417141d1c1d1f1e1e100f0f0f0f110f0f0f0f0d0e2d2b2b2c10111211131313111313292d2b2c1d1e1d1c1e1e16161815181517151d1c1d1e1e1e100f10101011100e0f100c0f2c2b2a2d111112101212131113132a2d2c2c1d1f1d1c1e1d17171815181516151d1d1d1e1e1e0f0e0f0f0f100f0e0e0f0c0e2d2b2a2c111213101213131113132a2c2b2c1d1f1d1d1e1d16161714191416151d1d1d1d1e1e100f10100f10100e0f0f0d0e2d2b2a2c101112111213131113122a2c2b2c1d1f1d1d1f1d16171715181517151d1c1c1e1f1f0f0f101010100f0e0e0f0c0f2c2b2a2c10111210121213111313292c2b2c1d1f1c1c1f1e16161714181416151d1c1c1d1d1e0f0f0f0f10100f0e0f0f0d0e2c2a2a2c10121210121313111313292b2b2c1c1e1c1c1e1d16161714181416151d1c1c1d1d1e0f0f1010100f0f0e0f0f0d0f2b2a292b0f111211121313101312292c2a2b1d1e1c1d1e1c16161815181516141d1c1d1e1e1e0f0f0f0f100f0f0e0e0f0c0e2b2b292c0f111210121213111213292c2b2b1d1e1c1d1e1d16161714181416141c1c1d1e1e1e100f10100f0f0f0e0f0f0d0e2c2a2a2c10121210121313111313292c2b2c1d1e1d1d1e1d
       else 0x19191a161a171917201f202120201211101010130f1011110f10312e2e30131313121414151314152e302f301f212020212019181a171a181817211f20212020111011111112101010110e11312f2e31131414121514151414152f30303020212020211f19181a161a171917211f202121211110101111120f0f10110e11312f2f31121313111413151315142f302f3020212020211f19191a171a171917211f21212120111011111012101010110e10312e2e31121313121414151314142e302f3020212021221f191819161a161817201e20212121111011101112100f10120e11312e2e31131313121414151314152e302f3020211f20221f191819171a171917201f20201f20110f10101012101010110f10302d2e30121313111414151314142e2f2f2f1f201f20211f181819171a161816211f20202020111011111112101010110e11302d2e30121313121414151313142d302f2f1f202020211f1918191619161817201f20201f20110f10101111100f0f110e10312e2e30121313121414151314142e302f2e20212020211e191819171a161917201f20202020111011111012100f10100e0f312d2e2f111212111414141214132d302f2f1f202020211f18181916191518161f1e1f202020110f10111111100f10110e10302d2e2f121312121414141313142c2f2e2f1f1f1f1f201e18171916191618171f1d1f201f1f100f101010120f1010100e10302d2d2f121313121414151313142c2f2d2f1f201f1f201e18171815191518161f1e1f201f1f111010111111100f10110e102f2c2d2e111212111314141214132c2f2d2e1f201f1f201e18181815191618161f1e1f201f1f101010101010100f0f100d102f2c2c2f121212121413141213132d2f2d2e1f201f1f201e18171916191618161f1d1f201f201110111110110f0f10100e0f302d2d2f121213121414141214142c2f2e2e1f201f1f201e18181815191518161f1d1e201f1f101010101011100f0f110d102f2c2c2f111112111314131214132c2e2d2e1e1f1e1e1f1f18181815191618161f1d1f1f1e1f100f0f101011100e0f100d0f2e2c2c2e111213111313141213132b2e2d2e1e1f1e1e1f1e)))
    else (if Nat.blt i 77 then (if Nat.blt i 76 then 0x1b1a1c181c181918232123232222111112101113101011130f113432323414141413141616141615323333332223222224211a1a1c181b181a182321232322231212131111131111121310113432323414141413151616141615313332342323222324211b1a1c181c181a18222122232121111112111213101011130f123431323315151413151617151616313331342222212223211a191b171b171918222022222122111111101113101011130f113330313314141413141516141615303231332122212223201b191b181c181918222122222222121112111213111012130f123330313314141313141516141515303231332223212223201a191b181c171917232122232122111012101112101011130f113330313314151413151616141515313231322123222224201a191b171b1719182220222321221211121111131011121210113330313314141313141516131614313231332123222224211b191b181b181a19222021222121121111111113101011130f113330313314141413151516141515303231332122212123201a191a171a171918222021222121111011101012101011120f113330303314141413151516141515303131322122212123201a191b171b171918222022222122121112111113101011130f11332f3032131313121414151316142f3130322122212123201a191b161b171917222122222121111011111112101011120f11332f3032141413131514161315152f3130322122212123201a191b171a171918212021222122121112111013101011120f10322f2f3214141413151516131515303230312021202022211a191b171b181918212021212021111011111112111011120f11332f3033131313121414151316142f31313220212021222019191a161a171917212021212121111011101112100f10120e10322f2f32141314121415151315142f31303220222021222019191b171a171918222021212121121111111113101011120f11322f2f31141314131515161315152f30303120222021222018181a161a171917212021212121111011111112100f10120e11312f2f31131313121413151315142e302f31212220212220
      else 0x1d1b1c181d181b192522242423241312131212131112121411123734353515161514161817161817343635362424222325221d1c1d191d181c1a2522242423231211121112131111111310113634353514151413151717151716333634352424222326221c1b1c181d181b192523242523231312131212141112121411123534343514151414151717161717333534352425222325221d1b1c181d181b192523242423241212131112131111121310123533343415151414161718161717333533342425222325221d1a1c191d191a182422232523241312131211141012121311113533333514141414151617151616343633342425212226221c1b1b181d181b192422232422231312131112141111121411123633343514141414161717151616333534342424212325211d1b1c191d191b192522232422231211121112131111121310113633333515141414161717161717333534342425212325211c1a1b181c181a192422242423231312131112131111121411123533333514141314151716151616333533342425222325221c1b1c181d191b192522242423231211121112131111121311123533333515141414161717151616333433342425222425221c1a1b171d181a192421232322221211121012141111121311113533323415151414161717151616333333342324212324211c1b1b181c181a192321232322221211121112131111121310123533333514141314151616141616333434342324212324211c1b1c181c191a192422232422231211121012131110111310123533333514141414151617151616333433352324212324211b1a1b181c181a192422232323231212121112141111121310123432333414141414161717151616323333342424212324221c1b1c181c181a192321222323231211121112131111121310123432323414141313151616141516323333342424212224221b1a1b171c181a182321232322221111121011141012121310113431323414141314151616141616323332332223212224211b1a1c181c181a18232123232222121112111213111112131012343132331414141415161715161631333233232321222421)
     else (if Nat.blt i 78 then 0x1e1d1d1c1e1b1d1c2825262625261414141213151313131513133937373816161716161818171818373838382627252627251d1c1d1b1e1a1c1b2825272625261414141213141212131412133936373817161716171819171818363838372627252628251e1c1d1b1e1a1c1b2724262524251313141113151212131413123836373816151615161718161717353837372526242527241e1c1d1b1f1a1c1b2724262524251414141213141212131512133837373816151616161719161818363838372526242527241d1c1c1a1e191c1b2724262524251313131212141212121412123836373716161616161819171818353837372526242527241e1c1d1b1e1a1c1b2724262524251414141213141212131512133836373715151515161718161717353737372526252527241d1b1c1a1d191c1b2623262624251313131213141212121412133736373616151515161818161717353736372526252527241d1c1d1a1e191c1b2623252523241313131112131112121411123736363616151615161818171818353736362525242426231d1b1c191e181b1a2623252523241313131213141212131411123735353515151514151717161717343635362525242426231d1c1c1a1d181c1a2623252523241313131112131212121411123836363615151515161818161717353736362525242526231d1c1d1a1e191c1a2623252523241313141213141212121411133735363515161515161718161817343736362525242526231d1b1c191d191b1a2522252523241313131213131212121411123735353515151414151718151716343636362425232426231d1c1d191d191c1a2523252423241212131112131111111411123735353515151514161718161717343635362425232426221d1b1c191e181b192623252523241313131213141212121411123734353515151515161818161717343635352424232426231d1b1d191d181b1a2623252423241312131112131111121411123633343514151414151717151716333634352525242426221d1c1d191d191c1a262325252424131314121214121212131111373435361515141415171716171634363536252523242622
      else (if Nat.blt i 79 then 0x1e1d1f1c1f1c1d1d2826282827271514151214151213131513143b3a3a3b17181717171919171918393a3a3c2728272728271e1d1f1d1f1c1e1e2826282827281514151314151313141513153a3a3a3a18181717181919181919383a3a3b2729272728271f1e1f1d1f1c1e1e2826282827281514151214151212131613143c3b3a3a18181717181919181919393a3b3c2728272728271e1d1f1c1f1b1d1d2926282827281515151315151313141613153c3a3a3a17171717171919171818393a3a3b2828272729271f1d1f1d1f1c1e1d2825272826271515141314151312131613143b3a3a3a17171717171919171919383a3a3b2727262628261e1d1e1c1e1b1d1d2825272826271414141214151212131512143b393a3a18171717171919181919383a3a3b2727262628261e1d1e1c1f1c1d1d2825272826271514151314151313131613143a393939171617161718181718183839393a2728262728261d1c1d1c1f1b1d1c28252728262714141413141412121315131439383939171717171719181719183739393a2728262728261e1d1e1c1e1b1d1d2925272826271514151314151313131613143a383a3a1717181717191917191838393a3a2828262728261e1d1e1c1e1b1e1d2825262725261514141314151212131513143a38393a1716171616181817181837393a3a2727252627251d1d1e1c1e1a1d1c2825262625271414141213141212121512133938393a171617171719181718183739393a2627262627251e1d1e1c1e1b1d1c2825262726261514141314151212131513143937393917171717171918171918373839392627262628251d1c1d1b1e1a1c1c2825262726271414141213141212121513133937383916161616161818171817363838392627262627261e1d1d1c1e1a1c1c2724262726271415141313151113131413123937383a17161716161818171818373939382728252528261e1d1d1c1e1b1d1c2724262625261414141213141213131512133a37383917161717171819171818373839392627252527251d1c1d1b1e1a1c1b272526262526141414121314121212141212393738391616161616171816181736383938262725252725
       else 0x201f201e211d1e1f2a27292a282a1615161415161414151614153d3c3c3d19191918191a1a181a1a3c3c3d3d292a28292b29201e1f1d201d1e1e2927282a28281515161414151414141614153d3c3b3d1818181818191a1819193b3c3c3d282927282a28201e1f1e211d1e1f2927282a28291514151314151313141613143d3c3b3c1819181819191a1819193b3c3c3d282927292a281f1e1f1d201c1e1e2927282a28291615161414151414141614153d3c3b3c1919181819191a18191a3a3c3c3d282927292a281f1e1f1d201d1f1e2a27282a28291515161314151314141514143c3b3b3c1818171718191a1819193a3b3b3c282a27292a281f1d1f1c1f1c1e1e2926272928281514151314151313131513143c3b3b3b1818181818191a181919393b3b3c2829262829271f1e1f1d201c1e1e2927272928281615161314151313141614143c3c3c3c18191818181a1a1819193a3c3c3d2829272829271f1e1f1d201d1e1e2926282927281514151314151313131513143c3b3b3c181817171719191819183a3b3b3c2829272829281f1d1e1d1f1c1e1e2927282927291615161315151314141614143b3b3b3c1818171718191a1819193a3b3b3c2829272829281f1e1f1d1f1c1e1e2927282927291514151314151313141513143b3b3b3b1818181718191a181919393a3b3c282928282928)))))))

def ctrRow (t : ℕ) : ℕ := (ctrPage (t / 16) >>> (400 * Nat.mod t 16)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def ctrBase : ℕ := 0x5dc6f0005dc6f0005dc6d0005dc720005dc6d0005dc730005dc700005dc720007d0970007d09a0007d0940007d0930007d0940007d0940003e84c0003e84b0003e8450003e84c0003e84c0003e84b0003e8480003e8490003e84a0003e84f0003e84b0003e84a000bb8df000bb8de000bb8e1000bb8e40004b05b0004b05a0004b05a0004b0590004b0570004b05a0004b05a0004b05c0004b0550004b05a000bb8e2000bb8df000bb8e0000bb8e00007d0920007d0950007d0960007d0960007d0960007d096

def ctrSlope : ℕ := 0x27963800279605002796380027966c0027970600279638002795d1002796050034c7e40034c7e40034c8180034c8b20034c87f0034c87f001a6459001a6459001a6425001a6425001a638b001a64c0001a63f2001a648c001a648c001a638b001a648c001a638b004f2c3d004f2c71004f2c3d004f2ca4001fab22001fab56001fab56001fab89001fab89001fabbd001fab22001fab22001fac24001faaef004f2ca4004f2cd8004f2c71004f2c0a0034c84b0034c84b0034c8180034c8180034c84b0034c8b2

def ctr (i c : ℕ) : ℕ :=
  ((ctrBase >>> (32 * c)) &&& 4294967295) + (((ctrSlope >>> (32 * c)) &&& 4294967295) * (i - 10172)) / 65536 +
    ((ctrRow (i - 10172) >>> (8 * c)) &&& 255)


def ch1 (k : ℕ) : ℕ := if Nat.ble 12 k then k - 12 else 24 + k
def inv1 (c : ℕ) : ℕ := if Nat.ble 24 c then c - 24 else c + 12
def ch2 (k : ℕ) : ℕ := if Nat.ble 10 k then 32 + k else 10 + k
def inv2 (c : ℕ) : ℕ := if Nat.ble 42 c then c - 32 else c - 10
def ch3 (k : ℕ) : ℕ := if Nat.ble 10 k then 10 + k else if Nat.ble 6 k then k else 36 + k
def inv3 (c : ℕ) : ℕ := if Nat.ble 36 c then c - 36 else if Nat.ble 20 c then c - 10 else c

theorem group1 : GroupOK ch1 3 18 234 := by
  constructor <;> decide +kernel
theorem group2 : GroupOK ch2 3 18 220 := by
  constructor <;> decide +kernel
theorem group3 : GroupOK ch3 4 14 140 := by
  constructor <;> decide +kernel




/-! The log table. -/

def MP : ℕ → Prop := fun i => mantissaMatches i = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC0 : Within MP 0 512 := natEvery_cover mantissaMatches 512 0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC1 : Within MP 512 1024 := natEvery_cover mantissaMatches 512 512 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC2 : Within MP 1024 1536 := natEvery_cover mantissaMatches 512 1024 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC3 : Within MP 1536 2048 := natEvery_cover mantissaMatches 512 1536 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC4 : Within MP 2048 2560 := natEvery_cover mantissaMatches 512 2048 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC5 : Within MP 2560 3072 := natEvery_cover mantissaMatches 512 2560 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC6 : Within MP 3072 3584 := natEvery_cover mantissaMatches 512 3072 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC7 : Within MP 3584 4096 := natEvery_cover mantissaMatches 512 3584 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC8 : Within MP 4096 4608 := natEvery_cover mantissaMatches 512 4096 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC9 : Within MP 4608 5120 := natEvery_cover mantissaMatches 512 4608 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC10 : Within MP 5120 5632 := natEvery_cover mantissaMatches 512 5120 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC11 : Within MP 5632 6144 := natEvery_cover mantissaMatches 512 5632 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC12 : Within MP 6144 6656 := natEvery_cover mantissaMatches 512 6144 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC13 : Within MP 6656 7168 := natEvery_cover mantissaMatches 512 6656 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC14 : Within MP 7168 7680 := natEvery_cover mantissaMatches 512 7168 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mC15 : Within MP 7680 8192 := natEvery_cover mantissaMatches 512 7680 (by decide +kernel)
theorem tableOK : LogTableOK := (withinJoin MP 0 7680 8192 (withinJoin MP 0 7168 7680 (withinJoin MP 0 6656 7168 (withinJoin MP 0 6144 6656 (withinJoin MP 0 5632 6144 (withinJoin MP 0 5120 5632 (withinJoin MP 0 4608 5120 (withinJoin MP 0 4096 4608 (withinJoin MP 0 3584 4096 (withinJoin MP 0 3072 3584 (withinJoin MP 0 2560 3072 (withinJoin MP 0 2048 2560 (withinJoin MP 0 1536 2048 (withinJoin MP 0 1024 1536 (withinJoin MP 0 512 1024 mC0 mC1) mC2) mC3) mC4) mC5) mC6) mC7) mC8) mC9) mC10) mC11) mC12) mC13) mC14) mC15)

/-! The rough sums at the knots. -/

def StepOK (t t' R : ℕ) : Prop := StateAt (2097152 * t') R ∧
    ∀ c < 50, ∀ i, 8 * t < i → i ≤ 8 * t' → firstKnot ≤ i → i ≤ lastKnot → RoughAt ctr c i

theorem loop_step {n t t' P R : ℕ} (ht : t + n = t') (h1 : t' ≤ 1431) (hP : StateAt (2097152 * t) P)
    (h : blockLoop ctr n t P (fun P' => Nat.beq P' R) = true) :
    StepOK t t' R := by
  subst ht
  obtain ⟨r1, P', hP', he⟩ := blockLoop_sound tableOK _ n t P h1 hP h
  rw [← Nat.eq_of_beq_eq_true he]
  exact ⟨hP', r1⟩

theorem packN_zero : ∀ n, packN (fun _ => 0) n = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [packN, ih, Nat.zero_shiftLeft]

theorem state_zero : StateAt (2097152 * 0) 0 := by
  refine ⟨fun _ => 0, (packN_zero 50).symm, fun c _ => ⟨0, 0, rfl, Nat.zero_le _, ?_, ?_⟩⟩ <;>
    simp [roughPrefix]

def cp1 : ℕ := 0xba6560ed00006d450921937000000000b680bbac00006d4445025a5000000000b83b4d6200006d43da4b6ff000000000b897a93500006d4550067f3000000000b9c5493700006d46586481a000000000b50610a700006d3d94398e9000000000b56be2ad00006d462eb77de000000000b5a34a7500006d503199683000000000f1fc2cf9000091b1e7f1986000000000f36f89f7000091b5afad34b000000000f1b41cdb000091ad2fd32df000000000f694e6c8000091b7e1a2fdf000000000f7345a5f000091b0a671b05000000000f6aa853e000091af75de29e00000000079a221b1000048d870ff71d0000000007c2a020e000048da17c3bc800000000077f48f54000048d96f608720000000007900592f000048d1235c71f0000000007943adaa000048d9905343d0000000007b677602000048db474580300000000079691421000048d3fbc2cd90000000007bb8fdbd000048dde377d0b0000000007dc0712d000048e3f4b12850000000007aba06dd000048db0cb4933000000000793bc416000048d148db1c2000000000794f1c44000048d8a8d071e000000001716811b90000da8cafa14eb000000001705489d00000da8829953500000000016f3c28780000da87b289b1c0000000016a9ad62f0000da9039a49db00000000092be0b2600005769a43cbb40000000009413b8f900005763c4afbef00000000094541c7a0000577128fb1ad00000000093081f710000576b0d6323f0000000009472d1640000576e9bcbfe300000000090d63b920000576550b1a24000000000939914c5000057690950af20000000009053125400005770d419f39000000000911bfb060000576e3144bd700000000093146b11000057672aed19a0000000016f6b71940000da829d5b2200000000016f312be40000da8c871bff80000000016f1864e10000da899508d980000000016dde97d70000da940be4d82000000000f5ebe4ed000091b71e093ea000000000f34f9060000091b4ec11e1a000000000f5633305000091a9b71209e000000000f4a82d0f000091b123e7221000000000f555223f000091b38d0fb7f000000000f2f7a290000091b25340cf0
def cp2 : ℕ := 0xcd1226c90000e73f07cdd68000000000c92d88650000e740066f4e5000000000cae86c140000e742b5eb364000000000cb46c36e0000e74da6f879e000000000cc72baec0000e7476ca9b3c000000000c7b50f5e0000e7482cf5443000000000c81982840000e748a99fc6b000000000c84e2ae20000e742c85b20d0000000010ae5437b0001346b09af4600000000010c556400000134583e698790000000010a9ccfe40001345ce446b660000000010f7a638500013459c59fa7a000000001101b7a5d0001345d08b2aec0000000010f91011f000134537c08da10000000008615a47c00009a2f8dc7e7c000000000889e768800009a31d7a92490000000008467f7a000009a2e1e32b780000000008574975100009a2b8faff0300000000085b6220300009a2936a875d00000000087d9acb000009a2a8ad668400000000085de705300009a32905c754000000000882cc39b00009a39127e00a0000000008a31ebd600009a2ad5ec12c000000000872be7b300009a2443191e100000000085b0f8b400009a2dd89a0f500000000085c3dd8d00009a330d6e6c500000000196c27ffa0001ce87e6b18bf00000000195b0116c0001ce8ae6af914000000001949858d50001ce90279fc160000000018ff36c250001ce8781b9d5d000000000a1b053160000b90b396fe0b000000000a304b23f0000b8f8a8f34c1000000000a344478a0000b905b1f69f3000000000a1fb891b0000b9121e3b4e0000000000a36281a30000b901581a5bd0000000009fc99b990000b90eba664de000000000a288e3430000b8f89ed212b0000000009f4148250000b8f9c958f18000000000a00d2f260000b90a18809bb000000000a206089c0000b90230f950e00000000194c736270001ce8734c31ab000000001948c3d700001ce9016497a700000000194744bd30001ce8dad67c83000000001933696f60001ce857e465710000000010ed215040001345a7c1c1c10000000010c35a1e70001345c52a9c860000000010e4c5fa60001345d12613b00000000010d90f8cd00013466c8812810000000010e3c6425000134607fd3f640000000010bdce2dd0001344f4d3e76a
def cp3 : ℕ := 0xe705b4d700016606502482b000000000e3205e1d000166061bdf1fb000000000e4dd48cf000166083ad8e93000000000e537687200016601fd6051b000000000e665efea0001660779eeee9000000000e1a8b1570001660b09ba0c8000000000e20b1791000166019910e49000000000e241751c000165ff325046a0000000012d79fc5f0001dd5c6ca553a0000000012eebee7b0001dd50f77574b0000000012d37574b0001dd5d9dc4f87000000001321483730001dd56db6ee0b00000000132b592fc0001dd6615810ed000000001322e998f0001dd620077534000000000975dbdf20000ee9f634a55000000000099e85ab90000eeac0113cb500000000095b6d60a0000eeb3a1da8a400000000096c181480000eea99f3365a0000000009703f5f10000eeaa139b8ff000000000992558c70000eeaa3a0eb2b000000000972bc54b0000eeb5e2815c40000000009978f7720000eeba99a06860000000009b8070f80000eeb06a30271000000000987bb0440000eeb389b102300000000096f93fd60000ee9e23df1940000000009714159f0000eeba6c4ea99000000001caa932b70002cc0912203a2000000001c993c2350002cc0936856ac000000001c87c4af20002cc090f4e680000000001c3dcb2450002cc0e9b52f6a000000000b6709c1800011e67dd23ec9000000000b7c5d60200011e62ce553d7000000000b808e11c00011e70a6fe03a000000000b6bb2d7400011e6cb982f55000000000b8282fbc00011e72f47a08b000000000b48af06f00011e679ae9c18000000000b749c49800011e5d3e993e6000000000b407b7dc00011e6e8df0be8000000000b4cf12ce00011e6d51c6b63000000000b6c7c20c00011e6e3998635000000001c8ae662e0002cc1159de8f3000000001c871077b0002cc0912ffd32000000001c857c68f0002cc08193f716000000001c71ebdeb0002cc076d292fd000000001316a7d270001dd50e8d9e6b0000000012ece4f880001dd5c1a3785000000000130e555d40001dd5e3ce78a20000000013027d11a0001dd556d64bcd00000000130d5aaae0001dd62fbad3150000000012e7a53d80001dd664a3c1f9
def cp4 : ℕ := 0x1067e0a1b0001e7b622521e70000000010299555d0001e7b7a96930f0000000010458f2880001e7c5afbc7d200000000104b277f40001e7bc39169e200000000105e148d00001e7c49ca870e000000001011cb5f60001e7a7ce2a15f0000000010185ef4d0001e7b99cb8c7000000000101bba13b0001e7b6cfcea25000000001576cb00000028a395ba6ab800000000158e5b4b600028a49f4e351700000000157301ca800028a53765c18c0000000015c0e7a4900028a5260d93490000000015caa916b00028a4d5fb9ea80000000015c26cc3000028a56046f260000000000ac5ac7380001451cbe9eaa7000000000aee59e4800014529c7ecc6d000000000aab0248e00014523abd4080000000000abbe8cbe000145272154d9f000000000ac013d31000145283e452d8000000000ae1ffbb80001451cf1438a2000000000ac28a55e000145335a51bc5000000000ae724e580001452939f5c78000000000b07cf2910001452b8c33257000000000ad74b35a0001451ff8e1754000000000abf653660001451c1de368d000000000ac0f1c8600014531d16bc8a000000002099ebf7c0003cf7ab1e9d470000000020887c9a90003cf7576f1af00000000020770a4680003cf76f5f42c400000000202cb2bb50003cf656d18ab1000000000cf9bebe1000186201ee5ae1000000000d0f701b500018631d570085000000000d137fea3000186386628d03000000000cfe865c60001862cb01b526000000000d1544dc30001862d897c932000000000cdba8b650001862f8dc3853000000000d07c6f7100018633d51025e000000000cd3446ba0001862dcd41cde000000000cdfa230500018624ed0b7a8000000000cff554eb00018631dab0fb4000000002079ac0110003cf5df07c3460000000020767381d0003cf7e396137e000000002074bcd510003cf73e27fcf1000000002061493c30003cf7c7f8b1f70000000015b61298600028a3cab8497300000000158c6194c00028a4ecdd52380000000015ade490400028a55b02b3f50000000015a1efe6200028a45c4286730000000015acff15a00028a5f4c2e2a3000000001586dddb000028a46520ccf6
def cp5 : ℕ := 0x11efd76d800026b8f953b3160000000011b1996ba00026b94e87d4460000000011cd68e8100026b94a7aa3350000000011d31f1ad00026b969b4ce280000000011e62547700026ba77cce821000000001199fc7ac00026b93717e6250000000011a0790cf00026b9ff65cff90000000011a3b88fd00026b93d8140450000000017818e46f00033a10c00d3dd000000001798fd8aa00033a181f3ed2700000000177da8e7400033a23ad334f50000000017cb90d9400033a22ca8c0b00000000017d57b83000033a2bd94a5650000000017cd0b25e00033a234d17b2f000000000bcb1587700019d0aeb3402a000000000bf3b75b700019d1392283f9000000000bb08fa2300019d1f5bb2b8e000000000bc16143400019d1c1127caa000000000bc57155a00019d126d73251000000000be762d2500019d09534336d000000000bc7cd94900019d16f65ef06000000000bec433f300019d001f7b4cc000000000c0d0a7a700019d0b0762d08000000000bdcb548800019d0f64ff886000000000bc4d3c5200019d0dc0abd69000000000bc615eee00019d098f97e5b0000000023a9fe48d0004d73b05c65640000000023987e8250004d7304e696ae000000002386da3480004d71fc8c8f0800000000233cf53b50004d7336074c23000000000e338bbdd0001efafa7cec2a000000000e492836a0001efb9096660e000000000e4cfd7140001efabc23a9ff000000000e38034d30001efa04b74139000000000e4edd4650001efa998362e5000000000e15573eb0001efb4288def2000000000e4143a8e0001efa84fa4b32000000000e0cd342b0001efa7e46a2b3000000000e195662c0001efaac6189ce000000000e38f5b4c0001efb1039e043000000002389d3e840004d72306b993b0000000023869e5460004d747732b81a000000002384b88670004d72b83ca26e0000000023712177e0004d7287fbe37a0000000017c110ded00033a2900c20cc0000000017972836200033a285a063b40000000017b86832f00033a197aeba290000000017acb21e600033a1e331fcdb0000000017b75f6b900033a1852e19770000000017919969200033a1d21b8242
def cp6 : ℕ := 0x1330f6f7e0002f11d0febf700000000012f2b92430002f12181cf34000000000130e698e60002f11406e26b5000000001314247ef0002f1191142859000000001326fdc270002f11930107850000000012db29d1c0002f12740aad410000000012e174a490002f11eb8b90000000000012e4cde090002f11c833a4d900000000192d9d5fe0003ec17a4f54320000000019451c4d30003ec258b93fb5000000001929c5a180003ec2fdda90b6000000001977b0ebd0003ec3110fffd400000000198167ff80003ec248d311ca0000000019791008d0003ec24aa2b522000000000ca1184c80001f60be9e8c1b000000000cc9cf51b0001f61db0cb738000000000c866c3de0001f611714b333000000000c976c78f0001f62159ad70b000000000c9b6dc2e0001f611008ea92000000000cbd630e70001f60a4b105f9000000000c9ddc3460001f61cd0164f6000000000cc25a2420001f60a81fb1f6000000000ce31f2640001f61538248ec000000000cb2b771a0001f60e67b5142000000000c9ad9e560001f6109708439000000000c9c3046a0001f6141c4f7ee00000000262bf2ce00005e237b85065800000000261a864a00005e235896a48500000000260906dbc0005e23128798260000000025bf284ef0005e248ec5a85a000000000f3444ced00025a7431ee84b000000000f49d9d5c00025a7af0eb92f000000000f4de44d500025a83fee0ecc000000000f38ecff000025a79594aec4000000000f4fb4bd900025a7a7ef876b000000000f1619ff300025a7c8fa1710000000000f422e5ae00025a80dd8a862000000000f0da662500025a783f4c3a6000000000f1a344aa00025a7f72ca6b6000000000f39e08d400025a8b3d4db1a00000000260c20c9a0005e2445096cb1000000002608726700005e237e8c9785000000002606dda320005e23a9311b990000000025f3376ef0005e2308a1cb8e00000000196d09ae50003ec268d99ece0000000019433d2740003ec32b6aa284000000001964750b40003ec1e2f88f1d000000001958cd8550003ec2a193658d0000000019637af030003ec2423a709300000000193da3ec60003ec21a5e44ce
def cp7 : ℕ := 0x1440f7864000378083e7065e000000001402a4bc600037801f3b479300000000141e612f6000377fa0a82c21000000001424418c4000378119ceaa1f000000001436c7604000377e91b7e2e30000000013eb14ece00037806d2f7f860000000013f17991b0003780a6fb67e10000000013f4d64930003780b1e475c6000000001a9867e840004a0090d139e8000000001aafc27b20004a0062a5096e000000001a94499a50004a0001ffe0d9000000001ae246bc00004a00a211cb79000000001aebf84ba00049ffa9e40c4c000000001ae3b820f0004a0073f4684d000000000d566cfd900024ffddf135b5000000000d7f1651b0002500859aa788000000000d3bc0170000250029e2c8c0000000000d4cac89000025008528d7f9000000000d50cf18600025008463b265000000000d72b87be00024ffc277d3aa000000000d53221ae00025007d2717b0000000000d779606800024fef0298dfd000000000d987cb7e0002500a558246b000000000d68140b800025003b489846000000000d5013ff100024ff3d93bdfb000000000d5196bef0002500d0683fe300000000284c019650006f0134a67a9300000000283a601db0006eff873f673c000000002829123d40006f00b0b2c9ec0000000027def73500006f0048c7b88600000000100dbcf360002c6528bfae700000000010238ccef0002c6752e6de7800000000102786c910002c67686093a90000000010128b5e10002c66b8022e98000000001029469690002c66482ede1c000000000fef96bea0002c65cb9d0a6b00000000101bd7ac00002c677ceb7b70000000000fe7413370002c666f22baee000000000ff3c14b30002c667bc7438b00000000101357bd00002c669db5b2a800000000282c0c7320006f00f11685e400000000282840f1f0006eff38b34ac4000000002826e648a0006f013909f1b2000000002813377890006f00528ca1e7000000001ad7b65460004a009be53bca000000001aada93a900049ff64c7296e000000001acf3c8990004a00f43e82c9000000001ac35335400049ffb339a0fc000000001ace20f5a0004a00553585ec000000001aa85ae2e0004a00b8065558
def cp8 : ℕ := 0x152cda4010004000d3bc11b40000000014eea2f230004001658f437500000000150a62bb500040010b0cee9b00000000151022ec500040016287945a000000001522cb83200040000e5922330000000014d70805e00040015df938e90000000014dd8482b0004002667b6e7a0000000014e0e0abc00040027c058149000000001bd31d576000555831c90e75000000001bea700500005557ac8f3ed1000000001bcedb8c600055564347b594000000001c1ce90710005557858dc1e2000000001c268d06f0005555f2e4a170000000001c1e5c9a900055575ba0bcd1000000000df3bf6900002aab506516e0000000000e1c58d400002aab6f8fb2bf000000000dd9278e00002aac65e16557000000000dea0bcef0002aac772c393e000000000dee1bcf20002aabc456bc05000000000e100b4330002aab4eae02ee000000000df0780f60002aac16268833000000000e150011e0002aab4ca7e003000000000e35bd1ba0002aab73bf2307000000000e054e65d0002aaad0ddfe78000000000ded623f70002aaa8b166646000000000deee302f0002aac132a0bdb000000002a23d3a6d0008002408e66c6000000002a126408a00080025f8c5cfd000000002a0110c390008003673d9c5d0000000029b6f31e50008002ee5ac2dd0000000010ca98394000333381d74d1c0000000010e046411000333492dcdf770000000010e44381a0003334afdd4d190000000010cf4c7b3000333440dea3050000000010e6055470003333ab4187760000000010ac6a60c0003333eb5704530000000010d88e35100033349b30b13c0000000010a41bab10003334d6e36b310000000010b08b36b000333442a80aa70000000010d0284e30003334a4ee536f000000002a03e245f000800231b54a9d000000002a005005d000800274d490ad0000000029fec5de80008002c816d7cf0000000029eb43671000800387126fe4000000001c127e4090005558d3bec08d000000001be86ed0300055578510edd3000000001c09c500e0005556db474d49000000001bfdeee9600055564aaddfa2000000001c08a128f0005555f8c5f54d000000001be2f96d600055577e285265
def cp9 : ℕ := 0x15fd4e181000489283c6455b0000000015bf0a329000489291fd6f980000000015dab41bd00048914dc36f5b0000000015e08302d000489245c9b02c0000000015f3355f8000489150de92330000000015a7621430004891f8bd54850000000015ade882f00048937a89dd3c0000000015b13a5d100048931d7eea1e000000001ce8d579b00060c2d92c096f000000001d004413000060c384cb2d50000000001ce4a960a00060c1ca04b2a0000000001d32d0b1500060c4241c967b000000001d3c7191600060c255cae068000000001d34448cf00060c3e912224a000000000e7ea1b760003060eb2477c7000000000ea74fb6f0003061d948a6df000000000e641c2820003062b6b74072000000000e74f166f00030621e86690e000000000e78f69be0003061090f2499000000000e9aebc960003060dea6a83e000000000e7b7337b0003062a75b5e58000000000e9fe79190003061124bb420000000000ec0a5a5c00030614f03e463000000000e903926e0003060bfde44c2000000000e7861af1000306148fc7735000000000e79cd1560003061f80f3abd000000002bc49762b0009124270a89e5000000002bb3391060009124f38e2443000000002ba1d656f00091256ad2b839000000002b57a2f2f0009124058a1c2b0000000011714b3c20003a0dc2c6cebd000000001186fcdcd0003a0f0224c89800000000118af60f00003a0ef250bd6b000000001176074db0003a0ed8fc76e100000000118cc723b0003a0e95bcedd400000000115328dba0003a0eb9a1823500000000117f3b8fb0003a0ea5b0eb8900000000114abaa8d0003a0e52f85fdb00000000115730f880003a0e004ff05c000000001176ed1700003a0fb2650b22000000002ba4b02c400091247c8399e0000000002ba11de270009124cb686f6f000000002b9f8d3560009124d7c71fc4000000002b8bee78e00091246b425979000000001d2847a7d00060c42f29ece4000000001cfe3853200060c2e0656712000000001d1fa0ae900060c301a1fc21000000001d13cd26b00060c2763e238d000000001d1e8563400060c261115919000000001cf8d689800060c3a274b5cf
def cp10 : ℕ := 0x16b7e7707000513177784f1f000000001679b6d300005132650bc69900000000169540e82000512fa797e25700000000169b2fd7500051321a117a160000000016ade2bda000513130987a35000000001661f30180005130776dc9990000000016687daca0005132441aea3100000000166bd54d900051321ff6dd04000000001de1abc4f0006c41e255e12b000000001df92b6bf0006c4362da5e35000000001ddd7db240006c40b6300fa3000000001e2b83dbb0006c418e9c2fd0000000001e3551c730006c41d079213d000000001e2d0d3630006c424fcfdd18000000000efb0573f000362016534181000000000f23bc3f70003621715d69e9000000000ee076ed0000362177bfb340000000000ef159107000362179361bd8000000000ef574272000362164ff3cf9000000000f1750e2d0003620177b7576000000000ef7c0a600003620c5c5ba28000000000f1c51ee70003620955f753d000000000f3d21f6b0003621a3cec2e0000000000f0ca80af00036206a48653a000000000ef4d658e00036214d0a5214000000000ef62e1280003620fedda6a4000000002d39d69ab000a2629b419bc5000000002d2891870000a26493883802000000002d16ff41d000a262e1faf9f8000000002cccd058b000a2619980af69000000001206a73b600040f43c72325400000000121c41b5900040f46e2eaca10000000012204b72200040f52a5d829f00000000120b482fc00040f414497cda0000000012220954200040f3e68a3bcb0000000011e8652bc00040f3bf323a6500000000121481de700040f41b63b8250000000011e00c09500040f45647da480000000011ec849ff00040f42468f47500000000120c3a21d00040f5852ca1a8000000002d19da71f000a261eee618b8000000002d16606a4000a26374b36466000000002d14e6aa5000a2647f1d40af000000002d011635b000a261c78ebf5b000000001e20f98110006c418817e6fc000000001df707dff0006c419851e757000000001e187b5fc0006c4241ec4125000000001e0cb7f360006c4264915727000000001e1760fbb0006c41b3386d9c000000001df1a20c60006c423025a8ed
def cp11 : ℕ := 0x1760e7c0a00059dda0fc148d00000000172298e4700059dd05cf366600000000173e490b000059dc4139e5640000000017442d25e00059de2880b761000000001756e348600059dd69c1327d00000000170af411c00059dcac4b8ed3000000001711727eb00059dde6c7730b000000001714ba5f700059dceb92980f000000001ec2f225100077d15cb14957000000001eda6308c00077d21fdd90fe000000001ebede91d00077d187084eb4000000001f0ce67a400077d274acc71b000000001f16a5ea000077d1fe46b1ce000000001f0e3aea500077d082621230000000000f6bafcc40003be82fad5ec7000000000f9463ef70003be964eb76d2000000000f512132d0003be98fdad47f000000000f61ff6910003be95c816ad3000000000f6624fd50003be9d65fac1f000000000f880324b0003be89bad574e000000000f686f3b90003be90e6dfe6d000000000f8cdd56a0003be71bf9bfbf000000000fadb55600003be8968749ec000000000f7d4f7650003be860a354c1000000000f657a0d20003be913cdf607000000000f66d32900003be8d08a48ea000000002e8bd1971000b3baba8e30de000000002e7a5c903000b3ba3a03ca90000000002e68fed92000b3bb36eff37f000000002e1ece0dd000b3b9cd6ac53500000000128decfef00047e5558b89330000000012a3765ab00047e4a3f0fb780000000012a769bec00047e44e1f64660000000012927c80e00047e43bc65bfe0000000012a9406ef00047e438fc07ce00000000126f8ed3a00047e36b2b9c2f00000000129bb4af400047e4369f681a0000000012674c10a00047e522b683f40000000012739cb9500047e2e17ccd8700000000129344b9300047e396901181000000002e6bdbd26000b3ba4d47a360000000002e6855c71000b3bb5088a588000000002e66c60a5000b3bb2e4fedc7000000002e53036a7000b3b92ccc7d73000000001f025576e00077d220ca6a98000000001ed850b6500077d12f5b3bf9000000001ef9c1c2300077d1b85775a8000000001eee046e200077d228b358ef000000001ef8b937200077d2185c441d000000001ed2d579900077d0af5ffadd
def cp12 : ℕ := 0x17fb44ada000629468f83b730000000017bcee958000629356817f610000000017d8bf21100062946c6054d50000000017de7bf7e00062941d94f2490000000017f155f9c00062955e7799b80000000017a5733ee00062955940b6df0000000017abdb13a0006295566637070000000017af24832000629468a94aa3000000001f90daf7100083710cb29079000000001fa84effc0008371f3fc2660000000001f8cb2535000836ffde0e7ed000000001fdac0fea0008371533a95f0000000001fe47be1100083709c97e674000000001fdc1e01a000836fd1d4b909000000000fd2a61b400041b8221480bf000000000ffb4c91000041b88ab87b63000000000fb80c89800041b8de1a6843000000000fc8e2fd100041b84668dc0f000000000fcd0b8ac00041b8e5e0321a000000000feee0edc00041b72bc28a3a000000000fcf67e3a00041b91ef2fb42000000000ff3d6b2a00041b7393c579a000000001014a7ce700041b84c310175000000000fe43c68200041b7c43ae9da000000000fcc6dccc00041b8e44c51d1000000000fcdd7e6900041b9905c476f000000002fc098b99000c52904d89149000000002faf2221c000c5285db48eca000000002f9dc220a000c529447b284f000000002f53ba2f8000c52a192e8bd10000000013097013a0004ede3dca854700000000131efa20e0004edd9a39cfe8000000001322e703b0004edce9c5411600000000130e056060004edd788dd8a7000000001324cf0100004eddca58c1a40000000012eb1a3030004edccf2ffb7d00000000131747a9a0004ede05ab98770000000012e2c74580004edd958024ac0000000012ef1735c0004edb4636ba0000000000130ed13cd0004edd0af43103000000002fa0b7ec8000c529c238f252000000002f9d310d6000c52ab4ddd0bf000000002f9b6a8d6000c527741671aa000000002f87e3a43000c528d5099f78000000001fd01d1e6000836ff5989323000000001fa637f1c0008370c4ab1a61000000001fc7a72e000083713488b2f0000000001fbbe00100008371028270d0000000001fc6968dd00083711f327385000000001fa0c45e80008370afb58f6a
def cp13 : ℕ := 0x188965d010006b55d414785e00000000184b0f3550006b54bcc1d358000000001866dcab60006b55ae82d28600000000186ca02130006b55ba2b266b00000000187f762890006b56ca5959a00000000018338536c0006b55dbbea29f000000001839ebc920006b55c737cf1f00000000183d52bd80006b56aa33a49800000000204e563e40008f1d3fdc60c4000000002065b7d840008f1d0d315d7a00000000204a3d0be0008f1d2ec425390000000020983aca10008f1d6d026b220000000020a1f7abf0008f1cddedace9000000002099ae1f80008f1d4a45b91b00000000103164020000478e40c4253400000000105a0ed3a000478ee9c6c85a000000001016c48d9000478ea1b6e47200000000102798eb3000478de3c91ff900000000102bd6f60000478fdbf69bbb00000000104da9ea6000478df92e816c00000000102e1e592000478ec3dfb3a8000000001052a0788000478e15fa493800000000107362b3f000478e3ab79337000000001042fe7ea000478e28c50e4f00000000102b26284000478eb4ee94d200000000102c945cb000478f999272450000000030dcd8869000d6abc1294d940000000030cb76fe8000d6ac6876f1800000000030b9f5df3000d6ab42d0f2da00000000306fe653a000d6aba49682af00000000137b1efde00055df185b3132000000001390c00e300055dfd9918c060000000013949727c00055ddcf52a50600000000137fb984300055dea2c4656100000000139681e0700055dee58f5ee500000000135cb6d3000055dc7bbe273e000000001388ee29000055de5c9627570000000013547d67f00055dede10f7a8000000001360d1f0800055dcd6efb59f00000000138085cb000055de3a1f923d0000000030bceb06d000d6abafd31afd0000000030b961f1b000d6ac919128bf0000000030b7af568000d6aa76ecf9c30000000030a42f68e000d6ac58b6771e00000000208d8fb480008f1ba2af1080000000002063c31de0008f1debeee9e3000000002085273630008f1db504d3a000000000207964ded0008f1dd6f568fd000000002084177b10008f1dac465c4e00000000205e355570008f1c4a29214f
def cp14 : ℕ := 0x190d0e81e000742068de48d90000000018cebb589000741f8d49b06f0000000018ea8761d00074206198d48a0000000018f05a70000074216d7ffc010000000019031b5fe0007421235f9c510000000018b73a1a300074213a4e81360000000018bda574f0007421786e2d0a0000000018c0ff66b00074217e51e5890000000020fdf07e90009ad6ee62d94c000000002115589cb0009ad73e311f000000000020f9cc3160009ad632a65a77000000002147cedf40009ad6ba0fa0e800000000215187f5b0009ad5ef6de4d100000000214939e060009ad610f72171000000001089353060004d6b5ca99c780000000010b1cd6c70004d6ad534700100000000106ea3dd70004d6cbb15adab00000000107f626110004d6a8625bb810000000010839977c0004d6c056ed7350000000010a567ebe0004d69d5122e07000000001085e68ba0004d6b4dee77470000000010aa64a0a0004d6a58bd4a2d0000000010cb344300004d6b6392d2b300000000109acf7100004d6b4a2e4d1a000000001082fb2b20004d6c12eba1f700000000108451b7a0004d6b64bbfbd40000000031e4333d9000e8417d96cab00000000031d2d3b0a000e8425089a0b10000000031c1628b1000e84232ce7bbe0000000031773c88b000e84118c012ce0000000013e487cb50005ce8f27af1590000000013fa158d20005ce8694085170000000013fdecfcd0005ce666b98c720000000013e904ecb0005ce68af037db0000000013ffe8ab30005ce89d7692510000000013c60dba80005ce524f1c3b80000000013f2441030005ce6f69880210000000013bdcc2980005ce6fa13c8070000000013ca361b10005ce666595bdf0000000013e9da0590005ce6b2dbc5200000000031c4489c1000e841a32cca0f0000000031c0c0d4d000e8429bcdc95b0000000031bf15c89000e840fac9ac700000000031ab86c88000e841dfeaba1300000000213d2fc590009ad5bc541d920000000021135cb340009ad79efd10ef000000002134bc9740009ad71cf841a0000000002128f3c690009ad6d45abf83000000002133a96bd0009ad6d718e73c00000000210dbfbf80009ad4f5f1e30d
def cp15 : ℕ := 0x1987baa6c0007cf420b5942200000000194960e980007cf2cd58143e00000000196527ca10007cf33b40884c00000000196b081a70007cf54420e8af00000000197dbf3d10007cf44228350e000000001931e27340007cf4a95c54c60000000019384f7300007cf50a1592a500000000193b98be30007cf3d8922e470000000021a17f936000a69bce4534570000000021b8da940000a69b2ba7232e00000000219d67d72000a69bfebeceee0000000021eb5372c000a69adc0f18030000000021f504fd9000a6997cfd268a0000000021ecbae77000a699e9e3ff1b0000000010daf3a91000534d26d8ade9000000001103944ce000534d3b02579a0000000010c06f1ee000534f6fe451130000000010d11d7db000534c0f1cedcd0000000010d5649d1000534ebbb6c9ce0000000010f736858000534cc31bb05a0000000010d7ade35000534db208399c0000000010fc19d1b000534b77f718e800000000111cf1823000534d197169300000000010ec97391000534dc09c77130000000010d4c1c72000534e6e5382b20000000010d61369d000534d698bf0170000000032d98de03000f9e91cac83d90000000032c814d41000f9e810f9e4e30000000032b6ac1e1000f9e88d8013e900000000326c8683f000f9e78074e7760000000014469dfb800063f7ca22be2900000000145c2e6e200063f76d506f4600000000146007e8600063f5890e072a00000000144b2a57a00063f67490bd9d0000000014620638600063f7f44a8b16000000001428320dc00063f504cf2b3700000000145460a8100063f6424248ff00000000141fe6d9100063f627595eff00000000142c637a400063f6e802a9e000000000144bf36b200063f5bbd169ba0000000032b99d1a0000f9e8ca11e8e80000000032b60eb01000f9e94c3dc7b30000000032b46903f000f9e81178fced0000000032a0c0884000f9e713d2b6930000000021e0c8d0b000a69b5be092290000000021b6cda3a000a69a580fee820000000021d839346000a69aac3be0930000000021cc89345000a69c26f27c030000000021d737f93000a69ba21025060000000021b144801000a699126c61d4
def cp16 : ℕ := 0x19fa8b91300085cfece16e4a0000000019bc331fa00085ceb05236240000000019d80320300085cfceb0648a0000000019ddd9b7700085d11a4b924a0000000019f093dfc00085d0487067de0000000019a4b3a0400085d07540348f0000000019ab0bbdb00085cf434ce73c0000000019ae6e1b600085cff7a6816600000000223a8ac5f000b26aa843ecb6000000002251f162d000b26ae2b60ee000000000223674cf3000b26af7447c220000000022846cd71000b26ac38c4dca00000000228e2e677000b26aa9eacf1b000000002285d0ab1000b2698f1e0bb400000000112780ee100059352e2ee1800000000011501cf720005934df66b42200000000110cf634e0005936fafe3c1300000000111dad41200059343f095e80000000001121f4a5f0005936fb6e13e2000000001143beaf600059345bebc40b000000001124421e400059364237e451000000001148a8ed800059339b10a4080000000011697db0d0005934f8391d650000000011391c7af000593529362c490000000011213f12e000593536e37f8b000000001122a3e6a0005935aa41469d0000000033bf26de70010ba006e7bf4e0000000033adac5220010b9ed45c238600000000339c4d4810010ba012428d0c0000000033523c68e0010ba0914d30710000000014a273ab00006b0da4af60c00000000014b808cb20006b0daac4628e0000000014bbecd180006b0c8f003b110000000014a7063e90006b0cd35921a30000000014bddaa480006b0db67d5b6f0000000014841675b0006b0c0b42f6710000000014b03106a0006b0bb7f62d9700000000147bbf40d0006b0c34fd4ec100000000148839fbb0006b0cd89c06b70000000014a7d1fe00006b0c45b6ab6000000000339f3f3170010ba06221a2d900000000339b9f9d70010b9f8bbd4f1a00000000339a0cd710010b9fca9dc86e000000003386713b90010b9fc656e5f0000000002279e1c95000b26b4e81738900000000224fe702b000b26a4a5b10650000000022714c595000b26a1a43be21000000002265985ef000b26b4032e8cd0000000022704603e000b26ab0651ab000000000224a69596000b269db1b5ac5
def cp17 : ℕ := 0x1a6667b410008eb2245b4b75000000001a28249010008eb2b3c3d032000000001a43ee7000008eb351e54238000000001a49c9fcc0008eb4fe93e7db000000001a5c7db260008eb3a76ba966000000001a109bbc10008eb3b45fa2ac000000001a16fce940008eb340482e19000000001a1a673870008eb4921944670000000022ca71227000be44cd7bfadc0000000022e1e0604000be45ba2c858b0000000022c665a1c000be45f93b89ff0000000023144a4ee000be443164b2ef00000000231e0822d000be43c976099c000000002315b8aae000be43db063d5b00000000116f68cee0005f214f5c343a0000000011980fdf20005f21e4d6e97d000000001154f00030005f24982d91310000000011659e76d0005f212b44dfdc000000001169e69880005f23f45dc4f100000000118bba7dd0005f22261f73e500000000116c3456e0005f2345a6668b0000000011909c50e0005f20b2d9d2a80000000011b16fcc40005f21f7b5e6290000000011810af760005f21de5694dd000000001169395e40005f22da55864000000000116a953c10005f229bc00239000000003496f9b5e0011d66b4474de00000000034858c6280011d669d8ba35a000000003474235430011d6700d555c100000000342a18d470011d68041cbd510000000014f8cdf62000722a62f87ea900000000150e5e24e000722a0bdc0c400000000015124e55d0007229ea0c54ef0000000014fd590620007228fd2f34f70000000015142b0fc0007229a389c0820000000014da68ed300072282aaf0bdb0000000015069030a0007228e0f3cf310000000014d2106250007228356bb0f60000000014de890670007228a9653f050000000014fe3133c000722972b763f4000000003477037020011d65d8baee210000000034737a9ba0011d66e7b3d77f000000003471ee8cd0011d67b257b80d00000000345e55a870011d67e3fe869f000000002309c85d7000be457cf5a0ec0000000022dfd0558000be44b94119cf0000000023012c17f000be43ae2497620000000022f5855a6000be45ed580dda0000000023002894b000be448a026b530000000022da4f871000be43fb0f3902
def cp18 : ℕ := 0x1acc41507000979dfdbacc67000000001a8dececb000979d044aa9b4000000001aa9b6ba6000979da27a14d0000000001aaf86da0000979e55b7f5de000000001ac23fcb1000979d6bab2cb2000000001a76614d9000979dc72004fe000000001a7ccd7b4000979e50e57e5d000000001a802b248000979e8784dbe3000000002352161d3000ca26702910b30000000023699f1e3000ca299ecfa44e00000000234e1af72000ca290ad0908b00000000239bf9f60000ca26be24779c0000000023a5d26b3000ca28b0df622600000000239d68f63000ca267c9fed6b0000000011b348b130006513488e4ec30000000011dbeab8e000651374ccf9ff000000001198c3632000651578c074530000000011a97b1740006512e0685e860000000011adb876c0006514b373eadc0000000011cf9a3a2000651424e265340000000011b0091130006514468c20980000000011d47e20e0006512d7deab470000000011f54ca5c0006513b6289e2a0000000011c4eb2510006513e8c4581e0000000011ad13930000651456cda5cb0000000011ae6e64b0006514026d391c0000000035629664e0012f3c727dba4c0000000035510f6470012f3a098b7aea00000000353fb5fb30012f3bd4549b260000000034f5a9c560012f3cb50f3c5d00000000154a3582b000794bc2c6412600000000155fc3bb3000794b4142eb0f000000001563b0a9c000794ad1f2204d00000000154ec842b000794b0c32f65a0000000015659e582000794c0b43f14000000000152be402a000794b4585bf29000000001558000cf000794afb709ef50000000015237c1220007949f89db66000000000152ffb7dc000794aff1e3f9c00000000154f99680000794adf488483000000003542a29e00012f3bc4dad16500000000353f0d4650012f3bbc90ab0f00000000353d73c6b0012f3b5a029f92000000003529e1dee0012f3c29fef0b300000000239175251000ca27d16449c800000000236776ea0000ca267a9cb03e000000002388f6cf8000ca289fe1dd1800000000237d37046000ca28a9d0282c000000002387e06b8000ca27d58c2e920000000023620b3b7000ca279a2ddedd
def cp19 : ℕ := 0x1b2c90ace000a08e9191c868000000001aee45fc1000a08e72f561a6000000001b0a15ea1000a08fa312ab26000000001b0fdbeac000a08f663efb8e000000001b2296648000a08ea4581d22000000001ad6badba000a08f40263f3e000000001add23c8a000a08f7b15e3d3000000001ae0802aa000a08f9d802a260000000023d28ecc2000d613350526370000000023ea08787000d614f7accfbc0000000023ce9676c000d61612b82e3500000000241c6a0b3000d612b43ecd290000000024263f762000d61466e8dea200000000241de6748000d613b05b6b280000000011f38b5a40006b0a42063cda00000000121c2e41f0006b0a82e3844a0000000011d8fcd760006b0b96c332920000000011e9b5b950006b09197cd2680000000011edf26ea0006b0adfbefbb300000000120fd05de0006b09f1860a1b0000000011f04013b0006b0a2d35d233000000001214b6d680006b08e122b25e00000000123584f0b0006b09ba67a8440000000012051f70f0006b098abcc9f10000000011ed483190006b0a01e9b0160000000011eeab3a60006b0a6f17c8530000000036233671b001411dab992eb3000000003611bf14b001411cb7a0f6160000000036006fd8a001411f6a60243c0000000035b658522001411f3d52f2160000000015975136e0008074049c875c0000000015accbe350008071b25e8a800000000015b0bfd8f0008071ec37f9d400000000159bdb4d900080728630285f0000000015b2b86d2000807424fa3e8f000000001578ead860008071965a01e40000000015a5167070008072beb2da2e0000000015709739000080723433b2d300000000157d0aace000807216abb41f00000000159ca9d4a00080721ca385790000000036034b888001411dd1b807a60000000035ffba2d2001411e1f6e00f50000000035fe21e6d001411dd9345d340000000035ea9614b001411f4092d54c000000002411e2a80000d6138daa978d0000000023e7f2ece000d6139389617300000000240966efc000d6149cd60c330000000023fda6f81000d6149d8527660000000024085cb29000d614eb78af2f0000000023e27d81e000d613c3e55f53
def cp20 : ℕ := 0x1b8801b83000a98662cc3db6000000001b49add93000a98561d853d9000000001b6579478000a98620056e2c000000001b6b52bf4000a987c58e38ed000000001b7e10463000a98751601caa000000001b3229a73000a986d6f671b0000000001b3887e32000a9860766c93c000000001b3beb252000a986d8a07bef00000000244c7ac28000e2084944eb55000000002463e48ac000e2088177c0be0000000024487d537000e20aaade91980000000024965d363000e2087daee7160000000024a027021000e2090683ae33000000002497c7b4d000e207b8c839390000000012308060e0007104b385fd4e0000000012591e7a700071047950306a000000001215ee5ca0007105b45abc9a000000001226ad89d0007103d4f2ba5500000000122ae702d0007105484e441400000000124cc491c00071044cf9674600000000122d323ea000710456430a62000000001251a62bf0007102c9c38d3200000000127275f740007103c59afd630000000012420f3d900071037582d11200000000122a405a30007104c51993f700000000122ba43de000710546ecc22c0000000036da1278b001530cbbe0cdd00000000036c89d4b5001530bfce685220000000036b743296001530d93e5e03b00000000366d35a06001530e65e8d9000000000015e073b9b00087a038604b3d0000000015f5edd56000879dd52ab4fe0000000015f9ece79000879f1fc662c80000000015e4fd0e9000879eaa972c860000000015fbd5b09000879fd4c1c88f0000000015c21feb1000879f994875c40000000015ee3bc46000879f36f55c7e0000000015b9b2188000879da46c645d0000000015c630db2000879ea24231c80000000015e5c8b4f000879deeff4bae0000000036ba2b5f6001530d39c2af660000000036b698295001530d58c6e5e60000000036b500987001530d27668cc60000000036a1646ca001530cf8a5ea1b00000000248bc9748000e2082084cef7000000002461d592b000e207bd912beb00000000248350fca000e20985468d720000000024778dd5a000e20935ba3eb20000000024823b30f000e208a9fb51a200000000245c6f836000e2096f83f385
def cp21 : ℕ := 0x1c359bb16000b284265e38d4000000001bf7399c1000b28263f1a3fc000000001c1309fba000b28369b6f9f9000000001c18e15f7000b284f55dfec5000000001c2b995c1000b28430748d33000000001bdfc393f000b2849d485767000000001be60d77d000b282bbd175d7000000001be97f256000b284512b8b3f000000002533d01e5000ee0386e822a000000000254b5d898000ee0591d3892600000000252fef1f2000ee075b3389d400000000257db482d000ee03d132b4d00000000025878b468000ee05094c102d00000000257f4da57000ee0575b0c0a70000000012a42a9a200077024b2416290000000012cccb41900077022ff33cfd000000001289aa70d000770436a79ba100000000129a60d000007701e695864000000000129e96cfa0007703272d19c70000000012c0830c00007702f3cc62d60000000012a0f0ddf0007702fd0990be0000000012c565665000770172e1f0550000000012e62420500077018d10e2e50000000012b5d1e240007702543178c700000000129df95c200077032097cb9100000000129f499aa00077029f0b214a00000000383540f000016507fa5c2ccb000000003823b32f70016505f47e05ce00000000381253944001650746e87a9e0000000037c86282000165098e5c0e0700000000166b477cc0008ed0ed31ae6e000000001680cc76e0008ecf1741081b000000001684d77fb0008ed0febfea4200000000166fd5ad60008ecf9ef266ee000000001686b63380008ed13390eabb00000000164cebf6e0008ecfe64580480000000016791d3740008ed09d4e77f40000000016448820b0008ece75b3fcba000000001651047e40008ecf4ae7f6530000000016709d1470008eceaa38dd810000000038155f4550016508c3a6903b000000003811a6d3e0016506ec46030a0000000038101afb80016507594fa2c10000000037fc892100016507bae2853800000000257330bec000ee0448cabbb30000000025494c6e7000ee04b41d8f0800000000256aa0a6c000ee04764f5cf900000000255ee8f0e000ee04bd3166bb000000002569c31ec000ee06822a8ebd000000002543e0522000ee06118b1e12
def cp22 : ℕ := 0x1cdb2937e000bb8750e6b874000000001c9cd62e8000bb865791fe3d000000001cb88f6c6000bb8621bce639000000001cbe66e0c000bb87aa9c68c6000000001cd1296f2000bb87789af98e000000001c8546faf000bb87349c2ebb000000001c8bb1ce9000bb8718ab9f5b000000001c8f12f82000bb87d172b96f00000000261091246000fa07f24ae4d800000000262827a48000fa0a864327b900000000260ca6f25000fa0b447d887000000000265a73e07000fa082273faa00000000026644824b000fa0940fca1df00000000265c0f23f000fa09ebab554300000000131298d0a0007d0546c281c000000000133b230d30007d03ecc0f3750000000012f8087040007d0647e3cfb4000000001308bfd830007d0408d458ea00000000130ceca9b0007d04c49a110100000000132edb4e40007d04b878012600000000130f4f3080007d0510c78d2c000000001333d5ce00007d048b07e9e60000000013549627c0007d04b7371a5a0000000013242a0f30007d041793847d00000000130c53e860007d05072cfdce00000000130da5a840007d049912c3120000000039805e2ce001770e6681c3bf00000000396ef2241001770e2f19565e00000000395d7326b001770dcf69e30f000000003913676ca001770ea72289970000000016efbe95f0009606f46add3a000000001705289350009603a6ca036a0000000017094b74f0009606dc80fe7e0000000016f43eca70009604e743dcdf00000000170b1632b0009605fb1e6be90000000016d15de110009605a4aef53b0000000016fd95bd50009606bc2152420000000016c9078bd0009604f36f87160000000016d58468c0009605cdbba6a70000000016f523b6000096059013e99f0000000039607032d001770e8582e72f00000000395cdb3db001770e914698e900000000395b3d0f4001770e022e6703000000003947a2648001770df32f9fa800000000264ff2d43000fa08c7e5a0ab0000000026260a071000fa08f0c471b00000000026475761f000fa085571521d00000000263ba8a74000fa09166197fb000000002646871d7000fa0b1894b406000000002620a6e26000fa0acf15d64a
def cp23 : ℕ := 0x1d7954ca7000c48f1011d9dc000000001d3b03fe2000c48e3739a5d6000000001d56d4fac000c48f57e7b7dc000000001d5c8570e000c48ea8bed12c000000001d6f55a7b000c48f3cb815ce000000001d2381790000c48fcea3bd98000000001d29eb0e7000c48f9f1d7775000000001d2d4a0c7000c490333221810000000026e39cd120010614773b31970000000026fafdd1e00106140188864b0000000026df8e66e0010615c2014ef100000000272d60e1a0010612e7370e670000000027373b4b900106146924259c00000000272efa38b00106149a7d3a4000000000137c0d204000830a8881085a0000000013a4905300008308cd09e2900000000013617ad4e000830b6fadfed9000000001372419f8000830a137144f10000000013766ddf9000830ac09328ea00000000139866203000830b454743cd000000001378bc9ab0008309f0faf7af00000000139d63325000830b43174d140000000013be02f7b00083098e3cfe2d00000000138da5c810008309c997dae9000000001375c1f0d0008309f080e588000000001377070ad0008308cab0d64a000000003abcba80c001891e2c3a1e8e000000003aab5b2fe001891eac667174000000003a99dfc3c001891e839bbbcb000000003a4fc9fb6001891ec961294900000000176e430500009d400bca4781000000001783bad430009d3d8c453d17000000001787c531d0009d3f5baf2597000000001772e77530009d401bf2fa3f000000001789a17350009d3f79a2f79b00000000174ff9d3a0009d4016d983a800000000177c1dece0009d40168ffd920000000017479ac340009d3ee5e82db60000000017540e7ea0009d3f40be05bc000000001773b279e0009d3f48392461000000003a9cd6437001891edeb59774000000003a9940b62001891edbd58d43000000003a97896f0001891cdff87702000000003a841f073001891f8b19d95d000000002722dcb9d001061365d906e10000000026f8fe18d001061423398eed00000000271a515bc0010613db2df13c00000000270e95e850010613e315c0230000000027196c2ef00106156ecee23c0000000026f3912a200106156f784bad
def cp24 : ℕ := 0x1e10cd08e000cd9be34095dc000000001dd286c04000cd9bab048f23000000001dee4b6a5000cd9c0fb33d1d000000001df4142af000cd9ccf3f2499000000001e06cabdc000cd9bda2fe376000000001dbb09c85000cd9d974e0108000000001dc169814000cd9ccad24bb6000000001dc4cc857000cd9d9da13bc50000000027adaef2c001122740e13af10000000027c5101750011226cc72b7d70000000027a97e17900112267c11821c0000000027f75a12a00112242f8a3dcd0000000028012bcf20011225331ae83f0000000027f8fae7c00112265b1e57be0000000013e1138e20008913c2cc81500000000014098ac0c0008911535245530000000013c6819660008914b4abb4c50000000013d74805200089135078db2e0000000013db65282000891317dc0edb0000000013fd6ff980008914b522b97f0000000013ddc28dc00089132623331800000000140256224000891355101cfd0000000014230dd1c00089130dcbd2060000000013f29b27900089120175691a0000000013dabcab6000891277f149580000000013dc028a700089115c80ff31000000003bebc2c490019b3936b62476000000003bda595900019b391cdff0a1000000003bc8d35ad0019b38564f1ed2000000003b7ece72c0019b399d43bec50000000017e76200b000a47ca796515c0000000017fcfa38f000a47c16e281bb000000001800fd678000a47d7a0a05180000000017ec1bc52000a47e025439ab000000001802e381d000a47e34f206480000000017c921f68000a47d41194aa40000000017f551f40000a47df6482e980000000017c0d3699000a47d09582ec50000000017cd4412d000a47d3694adc20000000017ecd99c3000a47c601184c9000000003bcbd6d130019b397a8e96e4000000003bc8343f00019b38a5022f2c000000003bc69aeb30019b387a43b3bc000000003bb317efc0019b39ad5478e20000000027ece38a100112258485831a0000000027c304164001122630bb38ef0000000027e446e360011224ee06c4630000000027d894f310011225883c29a30000000027e36bb1f00112271a78fbcb0000000027bd8ec270011227012c4cd4
def cp25 : ℕ := 0x1ea2266a3000d6ae03f85817000000001e63eae89000d6ae75a835be000000001e7fa400c000d6ae2092c4fa000000001e857a79f000d6afb7d16477000000001e982acc0000d6ae64cc3b3f000000001e4c66c92000d6aff02e4e39000000001e52be012000d6ae98eb1c22000000001e561f896000d6af56e7c08300000000286f816060011e3fc4b06c7a000000002886dbc130011e3ee50eac3100000000286b41e080011e3e1c99d5800000000028b943a700011e3e2862b6720000000028c2f49de0011e3d22030d3a0000000028bac7a620011e3e86136b8c000000001441f7efa0008f1fb83c101700000000146a6c4ce0008f1d1af5e0d800000000142769ccb0008f20e8fb5268000000001438407d30008f208e9a702d00000000143c51d440008f1f9001c45700000000145e64a380008f21ad882b1b00000000143ea2d6c0008f1eda294681000000001463348ef0008f1eef1178d8000000001483ef1180008f1ed2db4547000000001453733b80008f1d2fe4dde000000000143bac2c10008f1f220d1ec500000000143cf41030008f1e20787928000000003d0e7d825001ad5ded66b98d000000003cfd06e13001ad5d07c9db1b000000003ceb8563b001ad5c87e0e41d000000003ca19525e001ad5f19c0a49e00000000185bac45a000abbe84cfc96000000000187153329000abbede486a74000000001875468fe000abbf4396bd9a0000000018605d692000abbf562e7faa00000000187716ad7000abbea142639700000000183d6bb02000abbf17e38691000000001869a21ae000abc0305cd25000000000183517a2d000abbe8c9ffe76000000001841a09c0000abc0379756140000000018611ec4a000abbdec3a9b49000000003cee8d335001ad5df426a650000000003ceae8cd2001ad5cfdb75761000000003ce965628001ad5e2d799a35000000003cd5c38a2001ad5d777a857d0000000028aeb96740011e3e3f561be5000000002884d78260011e3ec9b846a70000000028a617f990011e3d5cf486cd00000000289a6a2bd0011e3e3b42ba4c0000000028a5318530011e3ed8fcfaf800000000287f5a58e0011e3f1c8f7ec6
def cp26 : ℕ := 0x1f2dcac28000dfc43bc3cf53000000001eef9c76a000dfc589a838a7000000001f0b65007000dfc632b0a415000000001f1138cab000dfc7a2e1e5e3000000001f23f08c9000dfc6cdcd0da8000000001ed81554f000dfc6d7d7a342000000001ede6c629000dfc579e7305d000000001ee1d1cab000dfc67d90daba000000002929c1b310012a5e71c2444700000000294120eeb0012a5ddf4dae230000000029259a4e30012a5e58071a29000000002973897780012a5d2e845dd600000000297d3ee860012a5c76ecf9f600000000297503c330012a5ce992e99400000000149f2747900095300bc00a590000000014c7992d2000952d48a0f45c0000000014848ae7100095304f43d1050000000014955d8b6000952fb0ab33bb0000000014996fca3000952ec1ddd0190000000014bb8564500095310bd6e9b100000000149bc078d000952e06c0eff30000000014c063410000952f356623540000000014e10fbf9000952e2fd629940000000014b0977dc000952cc672a0e4000000001498cf9d2000952eafa2bb6000000000149a10692000952d3403f795000000003e25da512001bf8bb0a78ed1000000003e147dd3d001bf8c8253430a000000003e02fa9f1001bf8bda95fad7000000003db8f64f0001bf8d2a8a81410000000018cb7900f000b304f19d31e50000000018e10a0d1000b303dd52a5440000000018e4fe733000b30450f3e1c70000000018d027ca8000b3059d10a1a60000000018e6ed976000b305b0467b950000000018ad31630000b3050d4d05ec0000000018d9664c6000b3060e3fed290000000018a4de7ba000b3049717e19c0000000018b151bf6000b304db0c6aa40000000018d0ea459000b3043d2f3873000000003e05e0177001bf8b139b7295000000003e025cef2001bf8c47b43e05000000003e00d5415001bf8d2c8a1e8a000000003ded36cb2001bf8cb0417ecf000000002968e5e7b0012a5b9f5a58f000000000293f315120012a5f20e0ae8c0000000029606984c0012a5d24f75e6e000000002954b671d0012a5daf9f3e4800000000295f8583c0012a5ec6ebd24a0000000029398c5fe0012a5cdc5dd777
def cp27 : ℕ := 0x1fb447e86000e8e08a828037000000001f76215fa000e8e25a2e402e000000001f91d5d77000e8e1a5e39b3c000000001f97ad387000e8e357e35027000000001faa68572000e8e2c0abb362000000001f5e7c8e2000e8e1ab26e9ed000000001f64deca5000e8e10b710cba000000001f68490e2000e8e264880d8c0000000029dd0c7b10013683bb37c2ba0000000029f46c45800136832dd7566b0000000029d8d763c0013682b11c9825000000002a26cd4780013681fdcfe687000000002a308b30f0013681d3cedd87000000002a285078d00136825278ee050000000014f8c97730009b4278ab78570000000015213e2350009b3fe62469bd0000000014de2d41c0009b42c0312a5e0000000014ef060af0009b428671175a0000000014f3148120009b415cdc2fa3000000001515199aa0009b4285cd4c690000000014f5590d80009b3fce41632600000000151a05b950009b41a217496c00000000153ab97ef0009b411d58ff7700000000150a424970009b3fc3993a9e0000000014f2710dd0009b410e0406140000000014f3c475a0009b40d6d8d6ca000000003f32d01df001d1c3f718a603000000003f21657d1001d1c3dcc987b9000000003f0fd9a4a001d1c29ca1d251000000003ec5e9d5f001d1c54dbf6350000000001936fffa6000ba4daed6b45f00000000194c9ccde000ba4d660d1c410000000019509b131000ba4e845ee5f800000000193bb1ef0000ba4e8eb9a8670000000019528ba9d000ba5000cf4bd5000000001918bf717000ba4e3dbaeb16000000001944f83d5000ba4f85c1e7d50000000019106bfdd000ba4dc7f6df3500000000191ce6e55000ba4e8b1b232500000000193c790f9000ba4d7ee8e344000000003f12c4768001d1c235a96a24000000003f0f47217001d1c3cc1cc01c000000003f0dce981001d1c5b2119055000000003efa1ee59001d1c40a6ba8c8000000002a1c35878001368138c696030000000029f26dfff00136837615af93000000002a13a6226001368173654143000000002a07fc7e10013682a0dfb7c9000000002a12ce18b0013683e78ea10e0000000029ece4d500013683139383ad
def cp28 : ℕ := 0x2035e0641000f2008b53b65d000000001ff7c4949000f203208d071100000000201373b11000f20206bca5af0000000020192cf22000f2019d8240cc00000000202bf262f000f201c290fc65000000001fe014e77000f201ac14193a000000001fe66f74e000f200824c9933000000001fe9d168c000f201415a1417000000002a89cf1b100142adcbe0b983000000002aa13677d00142adc74b2fc5000000002a85a40d900142ad75ec3a75000000002ad38f07d00142ac05859ca8000000002add408b100142aaf92793c1000000002ad51490800142ac7aa612ac00000000154f24264000a1570c037f84000000001577ad98e000a155ec4f323c000000001534890d7000a15769fbd5120000000015456c52c000a157e8396b2900000000154973d7e000a156431253a400000000156b67869000a156318b1c3700000000154bbd0a3000a155073fdd8800000000157068f53000a156c9d527310000000015911f1a7000a156760c60f5000000001560afefe000a155a8e1b669000000001548d1389000a15601429afd00000000154a2503d000a155d2004de8000000004036034a7001e40422f94a8000000000402499219001e4041a37f1f8000000004012ed31b001e4008ee5eb8b000000003fc904262001e403b6543ecf00000000199e9a2de000c1992a6c4a8b0000000019b448324000c19a113d38260000000019b83d8e5000c19a93397e900000000019a35228b000c19a736fe4090000000019ba35199000c19c90ac965200000000198077631000c19bcc944a7c0000000019aca45af000c19c40dd1e3400000000197811b3c000c19a0de870670000000019849dbb1000c19c0bb4f9de0000000019a41b665000c199885d1841000000004015f54b8001e4023767cf9700000000401261d7d001e40244dd9598000000004010f186b001e404be0f47dd000000003ffd4519d001e4034816b9c6000000002ac8fce2d00142aba301c2e1000000002a9f3765a00142adffb55a1e000000002ac066f7600142ab5effa070000000002ab4ca46500142ad7ef7cf19000000002abf8ca1f00142adafddd2ba000000002a999b9bc00142ac51df0790
def cp29 : ℕ := 0x20b2f783a000fb24e4e27972000000002074c9a29000fb2628cc68010000000020907d239000fb255de1515300000000209643988000fb25edd5ad5b0000000020a904d49000fb25c27069c600000000205d290c6000fb25ce5508c800000000206385238000fb24bd64df26000000002066f6560000fb269d402b5c000000002b308cfb50014edd64d1d3db000000002b47f062d0014edd1a9c1a01000000002b2c6fb630014ede16a6ef24000000002b7a4fb590014edbda0f9ff1000000002b840d2a70014edba6dfa902000000002b7be14860014edd2dcc373e0000000015a287717000a76f2a2e684b0000000015cb0a9fc000a76d9697d375000000001587e31d9000a76edfaf564f000000001598d246f000a77039e06bbc00000000159ce30ce000a76f415688680000000015bebe6d5000a76d6a8e844b00000000159f22a07000a76d52558d380000000015c3d53c1000a76f92186e2b0000000015e48086d000a76e74c059180000000015b40923e000a76d0a9ab08900000000159c35c52000a76e3734d59d00000000159d8b008000a76e239778120000000041302718c001f64c104cc0ef00000000411eb0803001f64b227b1feb00000000410d164a7001f648ddb196570000000040c33d595001f64d3456e600000000001a02b0773000c8e9b6385f1c000000001a184b53b000c8e9369929e8000000001a1c4e54f000c8eab9ab24a3000000001a0761f20000c8ea875e0b5f000000001a1e41234000c8ec619125de0000000019e47d1e8000c8eb24147556000000001a10bdc5a000c8ed0ac60e640000000019dc2b547000c8ead8f5ea450000000019e8b68eb000c8ecc9a91c8d000000001a0821406000c8e8e3eaf3c100000000411020900001f64ab337823a00000000410c89f81001f64a7fd548ec00000000410b0d3b1001f64c16a2155c0000000040f773799001f64bfb217caf000000002b6fc656b0014edc18277b3c000000002b45fe8a00014ede4ac396a0000000002b6739d160014edc83655591000000002b5b80be70014edc94783103000000002b663d3b20014edc52718679000000002b406e9110014edd77963e48
def cp30 : ℕ := 0x212bd6759001044d59c8c7910000000020edaad22001044ec7f54d8d00000000210962a21001044e52e4044900000000210f18215001044d9b8b36fb000000002121db5f3001044d9becb0d70000000020d6011bc001044dbf545cc50000000020dc6a8f2001044db3d338e20000000020dfc9e5a001044e39f3c6f2000000002bd1b57890015b13480bfbde000000002be9070e20015b11a3f24c05000000002bcd9d1e90015b145cff6955000000002c1b6c7720015b10dd015c9b000000002c253d4a70015b121de99c3b000000002c1d0993f0015b13154cb3c40000000015f320b8a000ad8a7ed95cc500000000161ba4087000ad88e9b71ca70000000015d870d99000ad895552148b0000000015e9669b5000ad8b2e1eb4560000000015ed73a60000ad89ed084d3500000000160f44efd000ad875027dd7c0000000015efafaab000ad87b803f52c0000000016145b8a1000ad897a9ab1660000000016351c6cc000ad89fceae512000000001604a88c1000ad88d608df450000000015eccb9a7000ad8949f0d49a0000000015ee1c670000ad88e080b151000000004221e3c5f002089ce67f93cc00000000421065606002089b624bb8330000000041fed8022002089a158ba7eb0000000041b4ebd25002089cfade69e8000000001a636811d000d03dad6a31d4000000001a78ff80b000d03ced34eecc000000001a7cfea17000d03e2249df40000000001a681f46c000d03eec10558e000000001a7eef7df000d03fa9697ec1000000001a45203da000d03d90bf81b4000000001a7167884000d03ff6052fda000000001a3cdbc0e000d03e46ebdc50000000001a49552ff000d03edc7b4fa3000000001a68df4b7000d03d5ca6ac22000000004201d7915002089b191d24560000000041fe45ee5002089b4fbfe9b90000000041fcc2f37002089c638084880000000041e92c87b002089c8cd7cb3b000000002c10ea3c70015b11a2f40cec000000002be7258840015b140f8c33d4000000002c086bb540015b131caf0225000000002bfc9b4410015b1170078b71000000002c0765d660015b123c682ca6000000002be1906660015b12dd9662d6
def cp31 : ℕ := 0x21a0b84a30010d78b1bdcac900000000216292b530010d7a9565409800000000217e43c5f0010d79981625cc00000000218407b200010d7a04fee93c000000002196cd3f30010d7a3677315c00000000214ae88540010d7980bd58550000000021515b7540010d7a2f7149ea000000002154b182c0010d7a02165e23000000002c6d9f998001674e7f4fe016000000002c84df330001674b6b7a15e9000000002c697485e001674e18b9bf60000000002cb758b1e001674c3e966bd7000000002cc128881001674d6a41042d000000002cb8e4a77001674d209926c400000000164107264000b3a6f2411f5f0000000016699fd17000b3a70acf55db0000000016265c0fa000b3a62c0c7dfa0000000016374eb58000b3a7c6b260ea00000000163b6f735000b3a80f7c9e5800000000165d34026000b3a46f58c7d500000000163da3d07000b3a53fcdd25f0000000016624544a000b3a632db1266000000001683032de000b3a67b19a8890000000016529760a000b3a5f56ee47400000000163ace55c000b3a7f5d3a67c00000000163c1207f000b3a6854a799e00000000430bb0f050021af44c7005450000000042fa26b7b0021af1db99b8b40000000042e8ae4710021af231d41e7600000000429ed344b0021af673166fb8000000001ac0fae11000d794e7a3902d000000001ad68c7c0000d793aef811e2000000001ada7a169000d793846aef28000000001ac5b34d3000d7963f724a06000000001adc7364b000d795b784ce43000000001aa2b0310000d7948e028cc6000000001acee3a56000d79568252b36000000001a9a63ce3000d794ab0f96c1000000001aa6dac75000d7950cf836ea000000001ac65ea26000d7930cc71d000000000042eba0cf70021af2327b231e0000000042e828b470021af465e87b460000000042e69a6730021af49a6429d40000000042d2f548b0021af39a2c83ef000000002cacd4697001674cda2ed6c2000000002c83021fc001674e3518bb66000000002ca4481b0001674d3ce30872000000002c98818e9001674c5c02b1e7000000002ca342b2f001674c67324487000000002c7d764e1001674dbd94bb1f
def cp32 : ℕ := 0x2211f163b00116a87dfe559a0000000021d3c44ed00116a9c2ab54190000000021ef7cded00116a964650a090000000021f5442bb00116aa1770077a000000002207fbc0f00116a926fe335a0000000021bc21cd600116a94cdb990e0000000021c29ba4100116aa8bf10cb00000000021c5db29900116a88b3c8bb7000000002d0495077001738e1e281194000000002d1bd9605001738b6977e543000000002d005c29a001738c956a7d17000000002d4e5208e001738c2e285e4e000000002d581070d001738beef9a031000000002d4fde0de001738d0d59ad9800000000168c8cabb000b9c7a16347770000000016b5038ee000b9c4fd90c8ce000000001671df9a0000b9c6b387bfdc000000001682d38e3000b9c8673f9562000000001686eb3de000b9c7f6cbc5cc0000000016a8abb4e000b9c3fdbff319000000001689278a1000b9c5c71806a30000000016adbf08b000b9c5ed07c52b0000000016ce72ce5000b9c5641d0a6800000000169e089a4000b9c4fe35cb7f00000000168642e01000b9c740af1d5e0000000016878be81000b9c6421d428a0000000043ee27b720022d54419b5e310000000043dc8d39c0022d507dc524310000000043cb265b20022d524429159c0000000043812fccf0022d5443fc8807000000001b1b8d1f5000deee2fd762ce000000001b3113c9a000deec14c72078000000001b3511c65000deed3bbe83ac000000001b2038825000deee7af270aa000000001b370e1b4000deefb297e5a1000000001afd4b8d6000deee9213d2d1000000001b29756d6000deeea7063bc3000000001af4ee368000deed51b4b30e000000001b017143d000deeeaddeeaea000000001b20f1571000deec60f1163c0000000043ce133110022d51cad9eea80000000043ca976500022d53b2ef400a0000000043c9087a80022d53da1b5b930000000043b5580860022d51efa195c0000000002d43de5fd001738e2354d926000000002d19f6f59001738dc11a8d58000000002d3b358f6001738c363309de000000002d2f5f383001738a08cc9f17000000002d3a3a231001738c2c3c90c9000000002d1466d8f001738cf7da7fc9
def cp33 : ℕ := 0x227faf2f00011fdb69bfd06d0000000022419259b0011fde0deb6acd00000000225d404bc0011fdcca34e430000000002262f6aaa0011fdc0dc28c6e000000002275b56370011fdbb888bebf000000002229d5b8b0011fdb673ae1c00000000022305613b0011fdd3024f246000000002233992e80011fdb79918c29000000002d96dd0310017fd125c7cbc1000000002dae200720017fce4fcc1e41000000002d92b0da40017fd0aa167e94000000002de0b31680017fd152f8ab90000000002dea614240017fcfb020e02f000000002de230a030017fd0f658d6710000000016d5af246000bfe90097ccea0000000016fe31991000bfe757820dfe0000000016bb01991000bfe80ae78af70000000016cbf4280000bfe99eb275340000000016d007ccd000bfe8d97503650000000016f1d2717000bfe5bdffdd820000000016d24e93d000bfe78df0e2150000000016f6f3d22000bfe8da3f57c80000000017179c7c3000bfe76142262a0000000016e73a63c000bfe7aa5ae4800000000016cf6d524000bfe94c4686880000000016d0bb888000bfe8bfe043bd0000000044c9a74d00023fba6c8810140000000044b80a4370023fb6793cdfbe0000000044a694ec10023fb70554233d00000000445cac60e0023fba2e03b7b7000000001b7366639000e64b52856ce6000000001b88e2dfb000e6485cab53b4000000001b8ce4e88000e649d9cb34f6000000001b77ff9f5000e64a167190f5000000001b8ed118e000e64af95b934a000000001b55067e3000e64926f90482000000001b8139942000e64a05a40bb0000000001b4cc4537000e64a2dfebb53000000001b5936de1000e64a26bd0116000000001b78b8b5a000e647fefae45c0000000044a984e7b0023fb6d0fab22d0000000044a60b7720023fb8e8adb1050000000044a4890450023fba1badf73b000000004490d97a40023fb843c67059000000002dd6254fc0017fd1130f2101000000002dac472b10017fd17a81d569000000002dcd83ebd0017fcfc3a41699000000002dc1c1bbc0017fcf494e55e3000000002dcc92fd80017fd09b28fbb7000000002da6adbd80017fcfe3706c29
def cp34 : ℕ := 0x22ea30100001291263842e6a0000000022ac0a8bf0012914487990f90000000022c7c85f50012914608f35370000000022cd7f8840012913b8200d320000000022e0380a80012912d8ba77b10000000022945458900129122e7b16e800000000229ac7aee0012912d8a0feb100000000229e1413d0012911efdd7d35000000002e24d7dfa0018c19e83f951a000000002e3c18d5f0018c16e10831a4000000002e20b124c0018c19e147cdda000000002e6ea764c0018c1984c48a09000000002e7869ef70018c199fd2a1fd000000002e70377ac0018c1ac53a4bad00000000171cad785000c60d750ec8df00000000174536036000c60c54e5fd88000000001701ff85c000c60c74b2c201000000001712fb904000c60edba820d400000000171710bd3000c60e378793c8000000001738d5f67000c60aa4964d4a00000000171946a04000c60b75a6faae00000000173de953f000c60c8e4da7fa00000000175ea0113000c60c4676235e00000000172e331de000c60ba35a4bb2000000001716735d5000c60e6c10652e000000001717aee36000c60c441e0b1700000000459e9ddef00252276a7dc34f00000000458d03d920025223b6afe64000000000457ba1c780025225ea56ac35000000004531a729b002522788dcb687000000001bc89e187000edaad455d8d8000000001bde10fe6000eda70b6e8ce1000000001be20dedd000eda81bd34617000000001bcd27da6000eda8447397b6000000001be402658000eda9ed1937db000000001baa3e484000eda8a754cd6d000000001bd66c956000eda91e89325f000000001ba1f4129000eda8fb05adea000000001bae7a318000edaaafb64f6d000000001bcdea431000eda6f6a293c700000000457e84689002522491ff455200000000457affb960025225b15b76620000000045798a143002522800999e2b000000004565dc7320025226506cb26c000000002e6427c300018c1a7b7e5ee9000000002e3a3714c0018c194739614d000000002e5b8926c0018c1967b32014000000002e4fc0e430018c186b649a12000000002e5a8ebcb0018c1971a2f087000000002e34b309e0018c198ceea168
def cp35 : ℕ := 0x23519cc1a001324c2f0d472a0000000023137407a001324dcc3f468e00000000232f26553001324cde761317000000002334e70ce001324d1177c256000000002347a179e001324c59cae8f00000000022fbc8bc2001324cad99b9ca0000000023023a66a001324d312feac800000000230585e8e001324c331bafe6000000002eaeae65a0019865910f4eae000000002ec5fe79c0019863e237d498000000002eaaa4b93001986824536ad5000000002ef89a3890019867b7fd73a1000000002f0249d96001986624367f82000000002efa130650019866e31c1f4f00000000176194d74000cc32f11cf53800000000178a1f371000cc31fb745171000000001746eb46c000cc32545b76dc000000001757f8711000cc36424c142300000000175c09160000cc3537c57a0f00000000177dbc6f4000cc300ca1406d00000000175e4c926000cc33ad25904c000000001782daba8000cc32f067750d0000000017a3957b9000cc3302e43e650000000017731f85f000cc31946d4a6500000000175b68e14000cc352b373de000000000175ca635d000cc332f35486600000000466d600620026498f5e8d5e200000000465bf0ab800264990c9e122100000000464a84843002649a5a42317d000000004600737b00026499fa21870d000000001c1b57c19000f50bf1560489000000001c30d7718000f5094fb4bad9000000001c34bf808000f5087e97fdd3000000001c1fdd61e000f509019cf6eb000000001c36bb5d9000f50afb7d1e08000000001bfd01081000f50a93c6c4e7000000001c292e06e000f50aec4359e0000000001bf4c0eec000f50bcc09a833000000001c012b0ce000f50b054d03c2000000001c20a6334000f50848cd03a900000000464d657dc0026498dca700f4000000004649dbe0800264998afad3b80000000046485b148002649addb708e4000000004634ac3e100264991191c2fd000000002eee149660019868271cb9d3000000002ec4209da0019866a00f9b4a000000002ee562ae500198655875869a000000002ed9abd8f0019865eb1630c8000000002ee46d45a0019865d098c6f2000000002ebe97aff00198667b99cd1c
def cp36 : ℕ := 0x23b628d220013b89ebc1d89e000000002377fcfff0013b8b43e461b3000000002393bc41b0013b8b82f099030000000023995d4f90013b88d0648aab0000000023ac18a960013b882c9526950000000023605eaf30013b8b54bfc58e000000002366cde7e0013b8b9f12d70600000000236a0c26b0013b896ae3a3b0000000002f34c3649001a4b8531d2a90000000002f4c1f669001a4b7c425a1e9000000002f30a0b99001a4b89f64093f000000002f7e9d274001a4b8d6e980a0000000002f88653e1001a4b9867098d2000000002f800ae07001a4b6fa45d5ae0000000017a4a31ad000d25caed74b3f0000000017cd23834000d25ac949e67c000000001789f8272000d25bf0d5e8dc00000000179afffe7000d25f6183d3d500000000179f0d7f1000d25e0c70fec80000000017c0c72fb000d2597516a9a50000000017a148aaf000d25bbf7bc4890000000017c5dcc7d000d25b8d238c690000000017e69383e000d25b3fb7054d0000000017b62e96c000d25b64c9148d00000000179e6a060000d25db2aaefb900000000179fabc4b000d25c1e79d37a00000000473684e6600277159af46e89000000004724f51bc0027712c06c24c50000000047138b64e0027714433564c90000000046c98b63700277156fb0ccc1000000001c6bc3a52000fc70291654c4000000001c813def1000fc6d063f3312000000001c8532cbf000fc6d63691878000000001c70580c8000fc6e963e2daa000000001c87206d9000fc6e8e058c67000000001c4d70356000fc6f175add37000000001c7991cdc000fc6e6441f660000000001c4529078000fc6fa7d5f4cb000000001c51a1a79000fc703b7a4b93000000001c71173e1000fc6cf857568400000000471687815002771540819e2c000000004712e69140027713cba7fd9b0000000047115a4f800277141448ec5e0000000046fdc86860027714edd43cb3000000002f7419027001a4b968947f08000000002f4a2c063001a4b8880fffe6000000002f6b83a60001a4b93795fa44000000002f5fab1a2001a4b6b4d68665000000002f6a73a2d001a4b73dff5a06000000002f44a95ee001a4b8f3366b3b
def cp37 : ℕ := 0x2417ec34600144c9a94131470000000023d9c7a4100144cbaea84d830000000023f58b78800144cc5f1ce63e0000000023fb2e37900144c9d05471a800000000240ddf95200144c83e03d7ad0000000023c224a0d00144cb4a040b740000000023c89a5f200144cc35caddf90000000023cbcd3b400144c8ec3523a4000000002fb72dfe7001b10edffdea87000000002fce6fadf001b10bd525118a000000002fb309668001b10f0064ca3e000000003000f4c6a001b10d9927ca1d00000000300acb749001b10faf90dd68000000003002720ac001b10d33224d9a0000000017e5d0924000d8873750d20200000000180e5319b000d88588864aba0000000017cb29499000d886d55da20a0000000017dc31aba000d88a5209a8c90000000017e03dafe000d888d790e6a0000000001801fd5d1000d884d02a25e30000000017e27aed6000d886bbed0c280000000018070f4f6000d8869199121e000000001827c380b000d886058a1ed70000000017f75bf23000d885ebefd9d10000000017df9f507000d888f9c896e40000000017e0d6aab000d88669a0998a0000000047fa1c41a0028996a5d6dbd70000000047e883b580028992f49405b60000000047d72401f002899568a68b4f00000000478d155fc00289952e514e92000000001cb9fd54d00103d6b341fbc6000000001ccf77a6b00103d38efe1dd9000000001cd37529100103d4bee1ff70000000001cbe849c500103d3e1bc1dac000000001cd55fd7900103d5a438bb8f000000001c9ba5fe800103d545aaabb8000000001cc7d335c00103d5aa6b7c2f000000001c936817e00103d6b355a27f000000001c9fd74fa00103d665b07b0f000000001cbf5224a00103d3a12f83af0000000047da10d530028994f3453cbb0000000047d679f44002899473ceb5a60000000047d4f5dba00289957efcbf2b0000000047c158b3c00289954b5209e2000000002ff67fb81001b10f9c4dbc2a000000002fcc8da42001b10e3e58cdb8000000002feddead5001b10e4f5c682f000000002fe206c7e001b10bd5b2e509000000002fece1de3001b10e22d342cd000000002fc704a94001b10e0ed9a187
def cp38 : ℕ := 0x24771bdc90014e0d00643825000000002438f202a0014e0e8197b310000000002454ae0330014e0e6f2201c500000000245a615240014e0d7a1bdb3500000000246d09db50014e0b0fa9960c0000000024215921d0014e0f1938c521000000002427c5f3a0014e0f2768912400000000242b0afaf0014e0da26949a200000000303611f5d001bd680a773c4e00000000304d69c68001bd6729b8c97a000000003031e7ba9001bd67a18d637100000000307fdb722001bd670919f2aa000000003089aed5d001bd68ce2d659f00000000308163618001bd67b0e93ca0000000001825421b6000deb3c28f1d3300000000184dcce89000deb2dffc206500000000180aa273e000deb41cd3837f00000000181ba571d000deb716c5d7f400000000181f9d116000deb39b80b7bd0000000018417553f000deb1fe767b63000000001821eeda0000deb384a753ec0000000018468b628000deb4227c42c100000000186734766000deb282206225000000001836d9e82000deb3afae4d1a00000000181f13d07000deb5d29ede200000000018204b65f000deb342410deb0000000048b86b6790029c1bc3a9ed120000000048a6ea7b00029c1a5dbb063a00000000489585be10029c1c4d60b93100000000484b757fb0029c1bef2851a5000000001d062347d0010b3fbeab27ab000000001d1b9c8270010b3c827b6be6000000001d1fa364f0010b3e9bf7ab12000000001d0aa67330010b3c8a91665a000000001d21877a00010b3edbd18a0a000000001ce7c9a750010b3e164ea7bc000000001d13f74610010b3e8cc17040000000001cdf87fcc0010b3f27fc2e3b000000001cebf590a0010b3eb3aa0acd000000001d0b818930010b3d9bb67e1700000000489874fe60029c1c199cfd46000000004894cfcef0029c1a371227300000000048935354e0029c1bfbb38e4500000000487fb8fe20029c1c118b4b6700000000307557b61001bd679ff00d7700000000304b709b2001bd6753a19b0500000000306cca25a001bd6834b5eb2d000000003060fae60001bd6691ff923900000000306bcf49f001bd683c64ad9f000000003045f4799001bd6867422aa1
def cp39 : ℕ := 0x24d3dde790015753d2bd4e18000000002495b08030015754f64b7ec00000000024b16a4490015754abb890050000000024b7203720015753f817cb760000000024c9d4f690015752c92ad20600000000247e18f320015755addbe08c0000000024848164800157554d286a31000000002487c42c800157538ec34fc60000000030b1b40e6001c9c5527ecfab0000000030c90a820001c9c44f06fd880000000030ad902b9001c9c58e13eac00000000030fb883ff001c9c561b2b48e000000003105664cf001c9c83e5010830000000030fd0f155001c9c5f02f17d80000000018631c3c1000e4e34e6380be00000000188b99148000e4e1086efb670000000018487a81d000e4e376027cb9000000001859741b9000e4e57c8fe6b800000000185d70a9c000e4e28050df9000000000187f4a22b000e4e10202232600000000185fc9cbd000e4e32a159b3500000000188463860000e4e37a2f2da70000000018a50e6bc000e4e20b67cc48000000001874ad5c8000e4e291d78fec00000000185cdc3b2000e4e39ad2678f00000000185e284e9000e4e317bd25f1000000004971e83b1002aea8a90445fb00000000496075d77002aea8b96da31700000000494f018cb002aea91ab1cdc9000000004904ecbef002aea842a7de01000000001d5045edd00112a9c682e2ce000000001d65d571800112a8c3aa08a6000000001d69d958200112aa93c00231000000001d54dc5f800112a87f96182f000000001d6bbb1b200112aa960d406e000000001d31ed5c000112a837798e7c000000001d5e3032d00112aacf69ab15000000001d29bb73200112aae0fd3ad8000000001d3632a4a00112ab5e690c84000000001d55b485800112a945f1cdad000000004951f6dab002aea980992ea400000000494e565b1002aea816533c3700000000494cd0b75002aea8ee634a360000000049392e711002aea83a7bdfcb0000000030f1036b0001c9c5d9b0c2dd0000000030c71e56a001c9c5c5a555ea0000000030e875233001c9c66413a2ec0000000030dca3703001c9c47fcd660c0000000030e771399001c9c585f1adfb0000000030c1a0cf9001c9c6b6a2c522
def cp40 : ℕ := 0x252e4a238001609dd50177e00000000024f00ec12001609d89f27f1800000000250bd0810001609e1184e02d000000002511858ef001609d471fb2bd00000000252443882001609d0d272fd10000000024d87f7db001609f1d06971f0000000024dee5d50001609e815b11f30000000024e22e6d3001609d5b8155f800000000312a3c0f1001d627286880fc000000003141991ba001d626d5b7f1cb00000000312619e28001d6278eb91f790000000031740ed45001d6270c9bf4a100000000317de4c81001d6291a00fb45000000003175a3930001d6290b2c369700000000189f5cf7c000eb13e251995a0000000018c7dc7b2000eb11e08ae4ce000000001884c39b7000eb14e56d11b4000000001895b9cff000eb1693aa696c000000001899c1833000eb14bf3c4a340000000018bb90a65000eb122e8391a100000000189c08b47000eb13909c4f590000000018c0a40f8000eb1408ca9b150000000018e15c332000eb13f5e31f950000000018b0ea396000eb12c17d09cd00000000189922786000eb14bf41a07700000000189a678c0000eb1384e62f59000000004a26b86a7002c13bd4e01d0c000000004a15420df002c13b81102207000000004a03cd9e0002c13bda20ffb10000000049b9be263002c13b8e9179f9000000001d9899db00011a17e9787c9a000000001dae3213f0011a17ca026761000000001db22a1bb0011a1863ad7ed8000000001d9d2c7d60011a163b5e0e19000000001db40c9bc0011a187a150be1000000001d7a43bc10011a169aae0030000000001da67e60a0011a185c7f16b1000000001d720cd5b0011a18c10aa0c4000000001d7e83d6c0011a193a828986000000001d9e044fb0011a16ff4cfac5000000004a06c9a13002c13cf2080eff000000004a03295d2002c13b8e8241c4000000004a0194501002c13ad11231d50000000049edfeee3002c13b6d0636250000000031698665b001d6272866f91400000000313fb0838001d628a73a7b1800000000316109897001d6297c551c82000000003155294db001d6261d70ff9d00000000315ff6195001d6270a45072700000000313a2662f001d6284af6214b
def cp41 : ℕ := 0x25867844000169e9e94b24f30000000025483877f00169e9270cbc10000000002563fe97e00169ea289e7e23000000002569af6ac00169e8e9a0a4f100000000257c73c9300169e95c6bef5f000000002530b681a00169ec23eccbe00000000025371570800169eac3758a6200000000253a6100e00169e9e9d9dfbe00000000319fd090e001e28cc74e1b6e0000000031b72927b001e28bfd63983e00000000319bb976b001e28e5863a9530000000031e9a5dd3001e28cf14ca84f0000000031f370678001e28dcd52f3420000000031eb3606d001e28e748a30e60000000018da2d59d000f14757f1914a000000001902a8d3a000f144e83e18ac0000000018bf8933a000f147384b7e4e0000000018d0801b8000f148f94fbb040000000018d47ede9000f14633c4e7eb0000000018f65f5a8000f145794f01c10000000018d6dbc80000f1474ff0d07f0000000018fb64583000f145c98fc33700000000191c22de7000f146691198610000000018ebb356e000f14572214f6f0000000018d3ec900000f14787eebe9a0000000018d53edfa000f147b4be2262000000004ad70f372002d3d36fb5e380000000004ac59b78d002d3d36027e298000000004ab42c800002d3d44f49eee9000000004a6a284ad002d3d531177475000000001ddf1f5f100121875e8eeaae000000001df4bb88e0012187aa6678dc000000001df8ae0b70012187af593ecf000000001de3bd43d0012186df39d9ed000000001dfa961c400121885a608645000000001dc0d1c970012186f4db2ac0000000001ded1480d0012189954aa3d5000000001db89c82b001218948db28aa000000001dc50cdac00121890ed604ae000000001de4937fa00121877c7f2afe000000004ab72ec5a002d3d60d37f0d3000000004ab38939b002d3d41fe179c1000000004ab1e7e2b002d3d210ad6101000000004a9e5f98c002d3d412785de10000000031df1ccfd001e28cfe5446eb0000000031b5446cc001e28e3617acc60000000031d699501001e28ea0314e250000000031cabc6d1001e28b96d3e96d0000000031d585974001e28c207a3d590000000031afc2e9d001e28ec453c0da
def cp42 : ℕ := 0x25dc987ed001733a2eb1ae8a00000000259e4773d001733791c365f10000000025ba0b2ed001733850389f350000000025bfcde65001733902d23cd20000000025d28d30e0017338e603dc2b000000002586ce27f001733b7eae8d1000000000258d2655800173396275266a000000002590788d800173394089fa240000000032129e985001eef6fc5f2d8a000000003229eda3e001eef52e6b50d700000000320e88210001eef8a305c04500000000325c6d03b001eef6695878e00000000032663c28b001eef7c622886c00000000325df5ba0001eef71de63a590000000019138b201000f77b73a6fc6c00000000193c12f2d000f77a5a0262360000000018f8eed5e000f77c2bf23d20000000001909e9ccd000f77e5efb365200000000190de57d1000f77b4394c6b500000000192fbe6f4000f779ba9e559400000000191040840000f77c2b70b0a2000000001934cc36e000f77afda91e060000000019557bf6d000f77a041371c2000000001925235b1000f77b861f8bc900000000190d4bf71000f77bd14b408600000000190ea09de000f77c3fcf7f35000000004b8339f40002e671a8859e16000000004b71cd3a1002e6725748f707000000004b605df57002e6733bac12e5000000004b164e201002e672dfb6d249000000001e23fba5b00128f9ab4e7de4000000001e399e3dc00128faaaf2a795000000001e3d9778700128fb68f6ed16000000001e2899aa800128f9300a1662000000001e3f74eac00128faefa2d70e000000001e05a98c500128f8c797c4bd000000001e31f053100128fbd75a6108000000001dfd7e0ee00128fc2be60df9000000001e09eae0000128fb9156c6d4000000001e297084300128f9e01d7fba000000004b6366a6c002e675ad603b9a000000004b5fb3866002e67248790295000000004b5e155a2002e6709495a2c3000000004b4a83bc5002e67190c29959000000003251f2288001eef7ff5637ac0000000032280f6cd001eef81976f6e3000000003249578b9001eef722c8a9a000000000323d7d0d9001eef4584e5fc60000000032484e356001eef5c212cfaf0000000032228edfc001eef8c53a72a7
def cp43 : ℕ := 0x2630a317a0017c8bb1c3cdb80000000025f2506190017c88e471796100000000260e17a860017c8a0620cce7000000002613df0c80017c8b3f139b190000000026269e9990017c8b24d357d70000000025dad810b0017c8ced8944890000000025e12d08d0017c8a732d75090000000025e47bfd60017c89f4a8f691000000003282a7246001fb630accfca0000000003299fbf4f001fb61e09ee32100000000327e90f3b001fb64b963c24a0000000032cc7fb3e001fb6394516db10000000032d64f696001fb6504029f990000000032ce06b44001fb64187907be00000000194b9c8eb000fdb2eebd31100000000019740fa36000fdaf8bc7fbcb000000001930f82d0000fdb2c168546c000000001941f2d47000fdb4eb0f4ca7000000001945f0f29000fdb215780448000000001967c8994000fdb066e82b1500000000194843c16000fdb21527659000000000196cd11b0000fdb117aa014600000000198d82f53000fdb057c54f4100000000195d29d9e000fdb1cc71926300000000194553be5000fdb23a70c9e8000000001946a3b57000fdb226c6a766000000004c2b56879002f9157e9a5e5d000000004c19dc659002f914b1666eb8000000004c08704dc002f915eb8b4c64000000004bbe66a3a002f9163a109d9a000000001e673b3bf001306e7e51e37d000000001e7ce0d88001306fd80cec53000000001e80cc004001306f0748d192000000001e6bd5dff001306da7f40dcc000000001e82abca8001306ece54790e000000001e48eaa6f001306dc9b37940000000001e752f355001307098ef7741000000001e40b3b46001306fe4ee5925000000001e4d238e3001306fa04260fc000000001e6caf009001306e99d8e435000000004c0b7b285002f9189f4d1241000000004c07cba26002f9159800cce0000000004c062f6e1002f9142385147a000000004bf293a5c002f913fac9c3780000000032c1fe426001fb64727046e2000000003298192cf001fb644802e02d0000000032b96b06f001fb646482d8ca0000000032ad85d0c001fb60693b82d90000000032b85d8c0001fb6293328b15000000003292a40b8001fb663a38a94c
def cp44 : ℕ := 0x2682bec4000185df57b4b28a00000000264471f0c00185dd323a4af10000000026603228d00185dd8a6e20b30000000026660224300185dfbaaf6f02000000002678c490500185dff267c20400000000262cf1fcf00185e05ad532bc0000000026334364300185dd7bb34acb000000002636ab93d00185dfd9c5859c0000000032f021b6e00207d2968064e30000000033078375700207d2e77e55af0000000032ec057f300207d397c13cc5000000003339f703400207d2c4c91687000000003343d980100207d6579cd7c400000000333b8f58300207d53f9c6cb50000000019825bc2300103eaedbd252b0000000019aad653200103e8632b2b7f000000001967c14c800103ebe018916f000000001978aec1100103ec894332ec00000000197ca657100103e8fa5e90f700000000199e8b6c500103e8d18dbb4a00000000197f020c800103e9f7ea176a0000000019a38d8dd00103e8c76c3df20000000019c446ae800103e8dc03c1fc000000001993e2b1300103e913554be500000000197c15d3800103ea8b66ae5000000000197d67d3400103eab17bdf84000000004ccf984110030bbdf7903300000000004cbe1b5260030bbcd0043840000000004cac9e3420030bbc20f55a0a000000004c62b8bf70030bc089388d0d000000001ea8f25d700137e56fd9f50b000000001ebe8fba400137e5dd22d9a1000000001ec27d86a00137e554d08cfd000000001ead892de00137e42b3afc60000000001ec45d1a400137e517d74591000000001e8a9fc4800137e482d5a0ab000000001eb6e84ea00137e7c71a2229000000001e826258d00137e5e338f8ae000000001e8ed645d00137e610b0c3e2000000001eae63eed00137e54f093559000000004cafb0c0f0030bbfb289e546000000004cac07f480030bbd6e1b0ccf000000004caa7414f0030bbcece9b9f3000000004c96ddbca0030bbd6433a64f00000000332f7c15b00207d461d41994000000003305a6a3d00207d5f80fd70c000000003326d5a7e00207d224a173b700000000331b0c91f00207d157f92325000000003325e4b7a00207d3920fffbf00000000330020dc100207d60933cb1c
def cp45 : ℕ := 0x26d304c700018f35570a7a2b000000002694c3ac30018f349240307c0000000026b08eb200018f362d6de9cd0000000026b652cbe0018f36fa6a50be0000000026c90d32c0018f364400be8d00000000267d423cd0018f378e8462a400000000268391ac90018f3476e81ed9000000002686f9d2a0018f36d39e9dd900000000335b27f88002144510144bf5000000003372903ad002144621407f29000000003357257aa00214490ee6dada0000000033a50e7ee002144741bd208c0000000033aeedfda002144a7bcdf43f0000000033a6aab56002144a306808520000000019b7e84d90010a2540fd1e590000000019e058e0d0010a218e6a70db00000000199d4953f0010a25b25aa5300000000019ae39b340010a26b03183300000000019b230b3b0010a230fc784370000000019d418da10010a23428f7d3b0000000019b488f6c0010a23a5bfb9470000000019d91a1f10010a231d6f8dc80000000019f9ca45d0010a22279953240000000019c972b2b0010a23cf9442bc0000000019b1a60550010a254d070bbc0000000019b2f108e0010a24a2802164000000004d703180d0031e6b8629d49d000000004d5eba0220031e6b02d63eff000000004d4d4670a0031e6b6fa0fef2000000004d0352ec40031e6e358db087000000001ee92ff2b0013f5e1885a3c8000000001efed77440013f5fb31a8cfe000000001f02c19ae0013f5ebf42986d000000001eedc30910013f5c6585c28e000000001f049af860013f5dc9d9f223000000001ecada9970013f5cd7f9be2a000000001ef722ed00013f60184e1fb3000000001ec2a559c0013f5f2be113f4000000001ecf1c2900013f5fb237bc94000000001eee9ed360013f5da58b96cc000000004d504703d0031e6ce58edccf000000004d4c9edf50031e6abae8dd66000000004d4b167810031e6b8caa813a000000004d378884a0031e6d010c87a600000000339a84b6f002144722b0a7ae000000003370aa21400214481f7d59f0000000003391fbc240021448542bedd10000000033862acbe00214469c0f8feb000000003390f778400214477eee3e1000000000336b38014002144a7cd705ab
def cp46 : ℕ := 0x272196ae7001988fb04d22450000000026e352eea001988e9c1d6f640000000026ff111e1001988eade985fa000000002704dad2d00198902a3c1f270000000027179bbd30019890358f65290000000026cbc9c460019890ab537bbb0000000026d21f97d001988e56f8addf0000000026d585b9400198907456f3c40000000033c3e7e6000220bd35dc67800000000033db5019800220be445491e60000000033bfd9bc600220bfd6a22a2700000000340dcd6f000220bf4b51ab52000000003417a75cc00220c1de70b19500000000340f59d8f00220c0562d38dd0000000019ec3dd20001106016b79e48000000001a14b8f88001105da61aaa440000000019d1aa70f0011061ea5e15420000000019e29695a0011062684040950000000019e68fc03001105f087419fb000000001a0870129001105e4a043fbe0000000019e8e63e4001105f65b288d4000000001a0d78472001105ef9c899d9000000001a2e2c461001105e7a8fed730000000019fdcabe9001105ef20abe270000000019e6021d90011060eb6c6da40000000019e7511530011060b757854a000000004e0d3f8bf003311da214475b000000004dfbd2604003311e58a94a4c000000004dea62ab3003311f3d572dea000000004da06bc93003312198adf9c0000000001f2806c9600146d90f6038d3000000001f3dabb1500146da5d40aa8f000000001f418cc0800146d85559aac6000000001f2c9cead00146d7bc1f6ac0000000001f437378b00146d8f3f375e4000000001f09b423500146d822624573000000001f35fa24900146db19fa4277000000001f017d51900146da41a2b56b000000001f0deac9500146d9b2be1283000000001f2d7a5f200146d92df7faad000000004ded6072d00331205ba09e00000000004de9bb550003311e8c881308000000004de82dc17003311ec6598e8b000000004dd496d75003311f224079be000000003403446cd00220bf431b80150000000033d96bef000220c07c68b0120000000033faaf87400220bf0baafec60000000033eee2d1b00220bdd2190f9d0000000033f9ae43100220be90a4f66a0000000033d3ef68c00220c1a2d5845d
def cp47 : ℕ := 0x276e67651001a1e9db3ee39600000000273033323001a1eaadd6d69000000000274bf51b1001a1eb365957a5000000002751af76e001a1ead2a6af600000000027647b9bc001a1ec39cef352000000002718aec09001a1ed50138b8c00000000271f05106001a1eb0a865f38000000002722562c7001a1ea99f5cb5800000000342a6c9490022d387e9b6e16000000003441d9e7a0022d3a2ede0da00000000034264a65b0022d38af03c1d000000000347442fd70022d38bed70c8c00000000347e21e160022d3be8f2ed2f000000003475cf01a0022d39bc2d3358000000001a1f82572001169e01f5d530000000001a47f6fb7001169ac2e33dd8000000001a04eb480001169f5ece8539000000001a15d0c89001169f0fd2db7c000000001a19d274b001169cb847e6f0000000001a3bb4d36001169c392a751a000000001a1c22b9b001169c51edfc67000000001a40b465e001169bdb4b36f6000000001a61648d0001169ae5809f84000000001a3104f78001169b998ec105000000001a193c5c9001169d95b8d6df000000001a1a8b168001169d5986300d000000004ea6fc10800343d54834ccdf000000004e958aa3700343d5751384c2000000004e8414f6e00343d5a6907cf4000000004e3a2917800343d95c9b9c04000000001f658bc320014e56812d31d7000000001f7b2c2270014e573ec01c8a000000001f7f08e870014e54b14ca6eb000000001f6a1c9b20014e5486b84776000000001f80edd0b0014e5518adb6df000000001f4728b600014e53925decef000000001f73778ee0014e579e660eb1000000001f3efb7f60014e56db9fd28c000000001f4b636540014e55a0183f07000000001f6afa5f00014e56035869c5000000004e871625a00343d72b526f22000000004e8380ac200343d74455528a000000004e81e2a9100343d5807d85f0000000004e6e4b47800343d5d04f22fd000000003469c0b1b0022d3987917d9100000000343fec2410022d3b3a4480df0000000034612ae090022d39312666880000000034556315e0022d3892b3446d000000003460257520022d38360d65ba00000000343a648100022d3b04b75b7a
def cp48 : ℕ := 0x27b9ad087001ab4826e010d300000000277b726dd001ab482dafd0570000000027972dd60001ab47e65add2800000000279d00719001ab4a86a6ae840000000027afbca3e001ab49f539cab8000000002763f072b001ab4b1faa2c2d00000000276a43637001ab486f73e86000000000276d9faaa001ab496068830f00000000348ec1cf500239b547cc630d0000000034a633f7800239b7906fe1a900000000348aa1c0e00239b5bb8fbcfb0000000034d8a35be00239b6e82e293f0000000034e277dea00239b8c8f881900000000034da2b20400239b7615f22aa000000001a51a9e1f0011cdc0404ca9a000000001a7a233580011cd95ac0fbeb000000001a37151450011cdda866ef26000000001a4800bb80011cde1d06901f000000001a4bfe8110011cdb495f92da000000001a6de41b40011cdb30cd8790000000001a4e545d50011cdb95263c69000000001a72dfd230011cda580d0d8c000000001a938b2e60011cd8cdfb6f7b000000001a63346b40011cda995ff854000000001a4b6dea80011cdcd798825d000000001a4cb6ab40011cdbdbca3ad5000000004f3d79fce0035690391e3433000000004f2c170c6003569230e034e2000000004f1aa4b690035692ca3750ac000000004ed0a822a0035694721c1569000000001fa1b8ee600155d3d4d5cbef000000001fb75bbe300155d4df4f9b99000000001fbb464f200155d40b4c6372000000001fa652fbf00155d2fde95bba000000001fbd279d400155d3fe903263000000001f836700a00155d308bb025e000000001fafa79e900155d54ddfa922000000001f7b2f84100155d509fbdb35000000001f879acf500155d4390b79d8000000001fa72f5b000155d450c47586000000004f1d9d7b20035693468a3d00000000004f1a00075003569264adb318000000004f1872df60035692b4567edb000000004f04cd80a003569146c360370000000034ce1d5fb00239b73fb0011d0000000034a4451f100239b87cf6056d0000000034c582af400239b6485e5b670000000034b9bec8100239b6279f16760000000034c47ea4800239b57b47285b00000000349ebb47e00239b7fe672e68
def cp49 : ℕ := 0x280365276001b4a8a29c9e1c0000000027c531ff3001b4a99f4ef4460000000027e0e8e76001b4a8c4b28bd40000000027e6a88fe001b4a8f3415d480000000027f9770c5001b4aabc8f81cf0000000027adaaf0f001b4abeb116b140000000027b3fefcb001b4a95c8f65820000000027b752110001b4a921b075750000000034f10aa0a0024635a99a73ef00000000350879ec700246379908127d0000000034ecf1ba7002463709d586a300000000353aee90700246379b11ad82000000003544be6770024638e1ccc94c00000000353c7869600246385669bf7b000000001a82c92f0001231b90da87c8000000001aab489790012319ab63f068000000001a683bd23001231e25978eaf000000001a792688e001231e7deec3f4000000001a7d230ed001231b81b8fdf5000000001a9f0a3f7001231b99ba31d6000000001a7f71d6f001231ae6788c2c000000001aa40417f001231a86f81175000000001ac4b5aa00012319c62a4f33000000001a94613e4001231bdbce8525000000001a7c949c6001231d53745b12000000001a7dd8c56001231bc1aa7baf000000004fd0e1735003695010a17b1b000000004fbf908dc00369545afa8f8a000000004fae142800036953a67e719f000000004f64157fb00369550da5c714000000001fdcafc260015d53db9796c5000000001ff2604ac0015d56a3ed73c7000000001ff635aeb0015d531ee6ee6d000000001fe15397a0015d544391c24b000000001ff825d200015d54f47acabf000000001fbe5f4f20015d533ecf2226000000001fea9cc530015d551bf1012f000000001fb6253090015d54e99752bf000000001fc29a2490015d5554dfb21c000000001fe22119e0015d53b0109525000000004fb11018500369548dae0930000000004fad760900036954191ee751000000004fabda8f100369529290518e000000004f983af860036951e66301490000000035305aadc00246362c8c4700000000003506828d700246376f5a8488000000003527c88be00246364600f4ad00000000351c1edf3002463983754cca000000003526d261b00246374492b10d00000000350104a0d002463875d0854c
def cp50 : ℕ := 0x284ba6c65001be0bfe1867be00000000280d6a282001be0bbfb16d6300000000282925e35001be0b860f292f00000000282ee9ea4001be0c46adedc1000000002841b35fe001be0d6844061b0000000027f5df3e8001be0d8b03524a0000000027fc37086001be0b761590aa0000000027ff92e44001be0c60c015d70000000035515532f00252b876f3a67c000000003568d46ea00252bc744cc93100000000354d41b5700252ba89a593ab00000000359b38c8b00252ba59703d120000000035a50afe000252bbf007f67c00000000359cce29500252bc9645b411000000001ab2f5dc9001295deb899806000000001adb7de66001295d2784ed76000000001a985ed4e001295f3fd44df7000000001aa952ad50012960c5b368b9000000001aad47e4c001295cd8da2a67000000001acf2f0ec001295cf0e7daee000000001aaf98ff0001295c8c128ac9000000001ad42f7cd001295cb7c5c066000000001af4d54eb001295a702cea4b000000001ac488a3c001295d881e8079000000001aacbcefd001295f1c1010ae000000001aadfdb05001295d1a17e2d500000000506164d740037c16cb95577a00000000504ffab750037c17cf97a3da00000000503e88c500037c187555b7de000000004ff494f370037c1b442137c50000000020167ce3900164d66910616c00000000202c2dcc100164d93efe8fa400000000202ffe98600164d521184d5000000000201b167f200164d57f0c1851000000002031edeb000164d6db99bb10000000001ff82e22200164d603b0eeda0000000020246400600164d6e823835a000000001feff094900164d73ce1b513000000001ffc6224900164d73ab6f16700000000201beab9400164d5cd69c0880000000050418604d0037c19891bba0800000000503dea6840037c18de5996c500000000503c541260037c18065f5b24000000005028b8c790037c17e6cf3f06000000003590b207800252baa2861b19000000003566e07aa00252bcbc3fea7d0000000035881e54200252ba85c6f16400000000357c6533100252bbc00b79f10000000035871d40a00252ba189e02db00000000356149fd100252ba976d7731
def cp51 : ℕ := 0x289271029001c7705de3e63c0000000028543bf08001c7711b271edb00000000286ffc558001c771812ecef5000000002875b81a0001c77129b346bc0000000028887d5ad001c771ba5f02b000000000283cbb4b9001c77443a55aec0000000028430db92001c7717ac4b9df000000002846618b8001c771529b15700000000035afc206d0025f3f9628a2ba0000000035c73a9be0025f42b2cfc8500000000035abb21ca0025f42241471c70000000035f9aa76f0025f421b0599ea0000000036037f2010025f4406dc9f000000000035fb30f740025f42606231f8000000001ae2304950012fa2069f5f55000000001b0aae8b80012f9ff18281db000000001ac78dc250012fa1ccc5f1bc000000001ad88bac10012fa4abe47580000000001adc80ce20012fa0bc4f6126000000001afe690840012fa0fbc66c21000000001adeca4770012f9f6e65fe68000000001b0368e9d0012fa0ae3dbba4000000001b240b87b0012f9df62fabaa000000001af3c19060012fa16fc975de000000001adbf6a6a0012fa31a9ff8ab000000001add304410012fa029325dc10000000050ef0ef130038ee265f25ad30000000050dda05e00038ee2ce3daa670000000050cc243a00038ee21d985af900000000508235c460038ee59d88e78000000000204f1c3080016c59910d2ac5000000002064ce99b0016c5c991790ef000000002068a80360016c59a24fb6c4000000002053c41c30016c5a8e5bb71400000000206a95b910016c5b23eddd68000000002030dab0a0016c5aee7cff3500000000205d0d3e00016c5b629621b500000000202897fcf0016c5b7a6e63b6000000002035060d80016c5affc2f87100000000205496b1b0016c5aa54ec3ae0000000050cf2c4e20038ee4a18941280000000050cb8b13f0038ee33523bc8f0000000050c9f40a80038ee244da65970000000050b65de100038ee2d3c9e4650000000035ef187c00025f40ed50dbc60000000035c5493c50025f4351528b9d0000000035e6909690025f425cf27a990000000035dacffa60025f42961d54e40000000035e58a18a0025f4139475f6d0000000035bfbcebb0025f428456b166
def cp52 : ℕ := 0x28d7e1de7001d0d77671e5c7000000002899aba79001d0d80f3afc3f0000000028b567045001d0d7c3b640160000000028bb2b2e2001d0d890e686840000000028cdeaff2001d0d865347d750000000028822ab00001d0db2e42958f00000000288884b3d001d0d96805cb1400000000288bd1f6e001d0d85ae51f0500000000360c5ab840026bc959041692000000003623d1e6c0026bcc44f32cb10000000036084b0a40026bcbf1d1faa60000000036563d03f0026bcb0a9336cc000000003660160e50026bcd90d8c565000000003657c156c0026bcb05766ba3000000001b1083b0400135e7deb87475000000001b38f396200135e3d860033b000000001af5dc06400135e6f07fab6d000000001b06d7de000135e98958cb48000000001b0ac86b400135e4f868fc2e000000001b2cae23400135e4e298ee64000000001b0d17d4d00135e47b33b711000000001b31b430600135e56b1aa9f0000000001b5258c5500135e2f6c48d1e000000001b220b38a00135e5f51b4734000000001b0a3cc1100135e7260604c8000000001b0b7d94f00135e52c8492ab000000005179ec380003a1affe0857ec0000000051687e6c2003a1b084297a830000000051570c8cb003a1b1350c1f8900000000510d14e17003a1b3796db3c5000000002086ad57000173dfbec6ce8a00000000209c5c00200173e243557d820000000020a039f4600173dfeb0f513f00000000208b5283400173e05e9fe2830000000020a22433900173e0f58df4d300000000206865ddd00173e04b8547550000000020949f82d00173e1b633629b00000000206018b5500173df6c69d98c00000000206c9250900173e082b80bed00000000208c21a9700173dffe77a1b300000000515a0c8e7003a1b2a4b47b560000000051566fb2f003a1b1cd3a4889000000005154d6d5b003a1b0a02182c300000000514138fb3003a1b01e9b5f1b00000000364bac6880026bca0c5134ed000000003621dc7980026bcc5c10ba980000000036432d6350026bccac9277df0000000036376d63b0026bccfe417a4f0000000036421ef8e0026bca7a30caa900000000361c497060026bcaa344f961
def cp53 : ℕ := 0x291bfc093001da3fa0094f070000000028ddca035001da40cf31046d0000000028f996117001da42d029dc770000000028ff4db72001da41e0a0191200000000291209556001da411fbc988d0000000028c64791f001da43b80e9aef0000000028cc9e11a001da4173a56e740000000028cfeede2001da40e3513b470000000036672f7b600278553877c82600000000367ea682800278581dbec2a30000000036631b63e0027857356e6b760000000036b10f2dc0027856920aec150000000036baea67a0027859616f9e640000000036b29cb500027857cfa6a57c000000001b3df36f50013c2e8b987c8d000000001b6660a870013c2a265e8584000000001b23454d20013c2cbafa6969000000001b343c2090013c2ea24679bd000000001b382b4430013c29dc5bcaf1000000001b5a1cf8a0013c2b6eec45ba000000001b3a813b40013c2a49d1e153000000001b5f134090013c29cb815b7f000000001b7fcd8fd0013c2a580aaad3000000001b4f74a960013c2bc3ae2306000000001b37a9eb60013c2d7987db14000000001b38e94980013c2b49b24a9300000000520231b34003b482b1f5276d0000000051f0bf00e003b4828905cd6b0000000051df4c302003b48312838b970000000051954ac7e003b4840147a5c50000000020bd2c8090017b66cd2f70fd0000000020d2d2dff0017b682e4459ff0000000020d6c0b5e0017b68074a7dcc0000000020c1ccd860017b66c214d0850000000020d89f6050017b6776e5496300000000209eeb2790017b6832cfa7dc0000000020cb1e62e0017b68b9bb10e300000000209696e6e0017b66561cfd3f0000000020a31758b0017b68635abd920000000020c2a39310017b676d0b4ff40000000051e2439b2003b4835817e9f60000000051dea7670003b482936207010000000051dd17ba7003b482afd11d7f0000000051c984ef9003b483b37b17be0000000036a680af00027855d76d096d00000000367caa28b00278574223610e00000000369e04b160027858e85d729f0000000036924123c0027858ba8b0ba000000000369cf8830002785704ae36f80000000036771e7c500278568d9f0682
def cp54 : ℕ := 0x295ed747c001e3aaa3c8ea19000000002920a9ec7001e3ac7ca7197400000000293c6a1bd001e3acd0c17b5200000000294230a90001e3adfd5c01b1000000002954e5aa7001e3ac4986c848000000002909202c0001e3ae5e2314df00000000290f82892001e3adc55c09eb000000002912ccd67001e3ac4a1c1e960000000036c054b5c00284e407d8be580000000036d7ca8b800284e6c1a3a0370000000036bc40ff600284e613bf11bb00000000370a3537a00284e582009c570000000037141566d00284e90486fef500000000370bc64ff00284e741ec7aa2000000001b6a8713b00142761952e46f000000001b92f0f1200142713b4d82c7000000001b4fd51da0014273be3c0d2f000000001b60cded70014275eedfa468000000001b64be33700142715036f766000000001b86b58a80014273afb6bbbe000000001b6714d870014271d6256a40000000001b8ba567000142712009b48d000000001bac659ec0014272848e08d9000000001b7c056d40014272ecff024b000000001b643c4220014274d91d44cc000000001b6580d3a0014273632c4b8a000000005287e44cf003c7583077a8f40000000052767b08e003c7595c3308ce0000000052651048c003c75b06cac81300000000521b01907003c75a123a0c630000000020f2ad86600182f04ab5599a0000000021085686000182f20acee29500000000210c3d76500182f0efad3d390000000020f74969000182efa0e9aa6200000000210e1544100182ef64105d430000000020d46df8d00182f1f0135b8e0000000021009313600182f07b6965950000000020cc1d3ef00182f09458aa140000000020d8961f700182f192392a8d0000000020f81c94b00182efc9756f67000000005267f773c003c75901ebfef800000000526468339003c75a0ee2d233000000005262da957003c75a7a031b2500000000524f36f24003c7591add99e80000000036ffae26d00284e5d2bf6e150000000036d5c97db00284e53dc755e90000000036f72b99500284e7f79a6cde0000000036eb684ef00284e7d1d6322c0000000036f61ad5900284e56ce896140000000036d04accb00284e65ecf8d1c
def cp55 : ℕ := 0x29a083d32001ed19365fe33b0000000029624babb001ed198149953300000000297e09045001ed196e2b22b9000000002983cc896001ed1a2b677c9400000000299680ab3001ed185852555d00000000294ac95bf001ed1c7699c7a30000000029512240e001ed1a8222c09800000000295475c96001ed1a5bbf831c000000003717d4e0c002917516ed2d1800000000372f50c060029178af7d525d000000003713d0bcf00291795e92be6f000000003761b6ecb0029176c8bdc0e400000000376b96a09002917a383144c4000000003763433290029177d81e34e3000000001b96459db00148be671df73f000000001bbeb548c00148ba5b8ba141000000001b7b9680a00148bc732b0135000000001b8c88b2600148bdb386bf0b000000001b907ed4500148b9ea0b11fa000000001bb272fde00148bbd62ab51a000000001b92d7c5800148bac8578abf000000001bb7681bb00148ba08ba1d96000000001bd82ac4a00148bbc6d14e72000000001ba7c8f9400148bbf4eb7927000000001b9001f8e00148be2fc1b578000000001b91459a500148bc97e9333500000000530b236df003da319c31971f0000000052f9c4552003da344032e1940000000052e85833c003da35b5e3ac0100000000529e47271003da346bc253bb000000002127301730018a7adeddd15100000000213cd92780018a7ca46e560f000000002140bd6430018a7b2646f99700000000212bc1f3f0018a78c65c2af6000000002142a1e050018a7b6b1949b5000000002108f12050018a7c9cd370f30000000021351820f0018a7b6d66d5cd0000000021009d3b40018a7acad7998d00000000210d112d90018a7b16e823b100000000212ca4fcb0018a7b3707decf0000000052eb4d2f1003da35acf9aade0000000052e7a2ec1003da32da7515f50000000052e618351003da33acb111c70000000052d27ecdb003da33c9eaa5d5000000003757361f5002917801cb74a500000000372d4c2860029176a7d38cb600000000374eabea6002917909498842000000003742eeaab0029179c3a37c6d00000000374d99980002917647004639000000003727d0a920029178407e2c2c
def cp56 : ℕ := 0x29e0f711a001f68767d342560000000029a2c6c9b001f688d9af97390000000029be80927001f688441f5f0f0000000029c446bfa001f689605d59db0000000029d704168001f688e6a5b1f500000000298b4532a001f68bea35a16d000000002991a5f46001f68b1b5380eb000000002994f18f0001f689cc9f96b900000000376dcf2890029e09a9b7f0820000000037854a7400029e0d2c8fd66b000000003769ccf260029e0e3ae4cbf40000000037b7b6ffc0029e0c37ddc4b60000000037c18be3e0029e0e0e22a8ba0000000037b93c8750029e0c47a0fd2e000000001bc14527e0014f090a2dcf33000000001be9af7ed0014f0435739cc3000000001ba692bea0014f069c041721000000001bb7851520014f07e1e77456000000001bbb80add0014f04e4305cb1000000001bdd72ad10014f068024e0a8000000001bbdd28300014f04b6adfb5f000000001be2643b40014f042c104d0e000000001c03253c40014f05aba2f7ff000000001bd2c9d830014f06cbb61a32000000001bbafc9850014f0819f6b82c000000001bbc43b990014f0708ddb5ef00000000538c1f944003ed1127c5e6e500000000537ab91cd003ed12baa4945500000000536944c3d003ed12ffdd954600000000531f48850003ed14bc85ecff00000000215ac6e5400192074f304f12000000002170724c800192096d0bfa6e000000002174558920019207c8f2ef1600000000215f5b7b700192059ca6be0f00000000217631af50019206d6692a9f00000000213c89c56001920953e64235000000002168b338500192087e1c66b8000000002134335b000192071fec6e1b000000002140a9c6e0019207c9e368f00000000021602ff4b0019205eabc5c4300000000536c3c444003ed135208e3c3000000005368aa0ae003ed1401f932e00000000053670d895003ed123a0cf11400000000535372217003ed1210bef5c80000000037ad31c800029e0ccb1c9c790000000037834e30f0029e0c5adbd5680000000037a4a6a9e0029e0dadc71cdb000000003798e878e0029e0e462de5b50000000037a38be630029e09aebfc2d700000000377dcaf800029e0cd620c637
def cp57 : ℕ := 0x2a2051122001fff9586b1d130000000029e224d16001fffb63fd20c00000000029fddafc3001fffa47c6ef6b000000002a0398200001fffa0905fd9b000000002a1657897001fff9e10cbbc00000000029ca97a48001fffcbd188fc90000000029d0fdeb5001fffcbfa84e150000000029d4477d3001fffb23795ecf0000000037c24459c002aaa12c64eab50000000037d9bfeea002aaa4ba1fa12d0000000037be3b6ba002aaa4bc6c611e00000000380c26407002aaa2d75c8d3100000000381607808002aaa685bff46300000000380db0213002aaa38e6eb4b2000000001beb80fb30015554fa749bf7000000001c13e4583001554f1f48174d000000001bd0cc37700155522fbe0218000000001be1bf6e200155539bd04dd5000000001be5ba65b001555085a023bc000000001c07ab3ac0015551f33878ae000000001be80ff520015550e2c073cb000000001c0ca081300155502b45a802000000001c2d61ca10015551b720cf21000000001bfd00f8700155520858c735000000001be53608c0015553b08304d3000000001be67dbb30015552b255ccb500000000540ad27e4003fff4e2d579990000000053f95f93f003fff49c4790690000000053e7ef9b6003fff5860ade9500000000539dfbe89003fff889543aaf00000000218d7841300199961b03e6c90000000021a31cc6e0019997324d56500000000021a7012ae0019995bc754e5b0000000021920fb720019994d97b384a0000000021a8e374e0019995afb5504100000000216f2cdb30019995fe165ba400000000219b53d530019994cbd45474000000002166e3e4d0019995cc6bd51b00000000217350a6800199950716f9c3000000002192defb800199945e1790510000000053eae8b6a003fff61583acdc0000000053e75574c003fff6a0b509d50000000053e5bcf16003fff56d031e5b0000000053d222796003fff56b404e3a000000003801a231a002aaa398e5cfc20000000037d7c1e0b002aaa3a5d4a3320000000037f91f786002aaa5b9e4d4b20000000037ed5c838002aaa59bfa02720000000037f8006fa002aaa11615b3ba0000000037d23d185002aaa3e3cd2574
def cp58 : ℕ := 0x2a5e95fb7002096d95be1dcd000000002a205f716002096e126576bd000000002a3c19d5c002096d9834f026000000002a41d7a64002096d7607aa2b000000002a5490681002096c4cbb86bb000000002a08d87bb00209705de6b46d000000002a0f35706002096ef4dfa843000000002a1281412002096db29d34df00000000381540d28002b73aa0b1fdb200000000382cb7b21002b73d795c25f000000000381138c45002b73e52c6a4e000000000385f28668002b73d2c6a6a68000000003868faa0d002b73e8fec0b19000000003860b22de002b73ddf540922000000001c14f81ce0015ba09ece4491000000001c3d62bbe0015b9be1a431b3000000001bfa470ad0015b9e65dd425a000000001c0b3c7890015ba027a5a918000000001c0f3d2c80015b9df0ce2a2b000000001c3127c850015b9e6d6a2bd0000000001c1194afc0015b9e9a230271000000001c36206770015b9d26cb90b3000000001c56e23860015b9ec87f69d9000000001c268361d0015b9f68b83cac000000001c0eb10710015b9febf8e370000000001c0ff774b0015b9ebe32725b0000000054875582700412dc56b0b9fd000000005475d308800412d9b3a068de0000000054646765600412db4229a66400000000541a768dc00412debc047de60000000021bf48f8e001a1264bd3ce420000000021d4de9ec001a12521e263930000000021d8c9499001a1249faaa78a0000000021c3da70c001a12422d5d81c0000000021dab0631001a1254ee1027e0000000021a0ff7f3001a12679d1454c0000000021cd1bf65001a123af02c82f000000002198b10f6001a12573aa1e0c0000000021a518796001a123de08c6590000000021c4a5cad001a1230ee0a14c0000000054676e77200412ddf3a4d23a000000005463c5d8700412db419b2efe0000000054623717a00412db886d20e800000000544e9b16e00412db4ad225050000000038549fcde002b73d3a253e3b00000000382ab8432002b73c2e95748900000000384c16c06002b73e660f665d0000000038405fbfd002b7401e04772500000000384b06599002b73bf8a5bbc900000000382531935002b73c230afb16
def cp59 : ℕ := 0x2a9bcbdd700212e34db04b29000000002a5d93e6400212e392890506000000002a794bd2c00212e2b63a95ed000000002a7f0c49d00212e2fcfd01e9000000002a91c85d600212e257db9e17000000002a460905100212e542abf503000000002a4c667b000212e3ee22880d000000002a4fb9f8100212e3dbda7a09000000003866e17f5002c3d8217d395b00000000387e576ce002c3dad3f4ee34000000003862cf0ae002c3da37f532f40000000038b0be70f002c3d9098c6e010000000038ba99bdc002c3dbd387d2080000000038b249900002c3d9ed79e2a9000000001c3dc94c000161ef8094467e000000001c6631ff800161ea771bfa17000000001c2318f5b00161ed62d9c505000000001c3410cc300161ef857428dc000000001c38064f400161eb924d0fd2000000001c59f7c1a00161ed1f80de88000000001c3a5fd1900161ec8c15b9f8000000001c5ee97dd00161eac865ea23000000001c7fab9ac00161ec76569f39000000001c4f480be00161ec5be85119000000001c3780d5d00161ee98ae007f000000001c38c8cbb00161eda6c0cb79000000005501b13a100425c54d1008b30000000054f04267f00425c5b2b488c60000000054ded93af00425c7a1fa6259000000005494dcd8d00425c9563689630000000021f0403a1001a8b7910cd916000000002205d4e45001a8b63f9f737e000000002209c0491001a8b5de2fb0ff0000000021f4d21c5001a8b579d7ac4300000000220ba1a38001a8b5a86fa5980000000021d1f0882001a8b6cb38dc1a0000000021fe1a3eb001a8b60d133ef20000000021c9a4839001a8b62482326b0000000021d61310e001a8b5a779837f0000000021f59e334001a8b4828a5cd10000000054e1d4e2800425c8905c402c0000000054de2ed8600425c645fe26240000000054dca030100425c68f8606ef0000000054c905cad00425c692150ff60000000038a63f15a002c3da80466dda00000000387c5a290002c3d9e07607cb00000000389da74f5002c3d96a77c843000000003891f5886002c3dbeee1b84c00000000389ca4101002c3d9044c34ef000000003876cf8f6002c3d939935212
def cp60 : ℕ := 0x2ad7eb75c0021c58c4dc0822000000002a99c02dc0021c5b07ac0bb9000000002ab5792af0021c5a571774cc000000002abb37c610021c5a517a4449000000002acdf02740021c59163efb91000000002a822fd8f0021c5bdc5547a0000000002a88925ae0021c5b5196e2dc000000002a8bdc6b60021c59c43d1c8d0000000038b719d35002d076fa725b810000000038ce885ea002d078839900870000000038b303454002d0786a7a36db000000003900f7a96002d078047c036a00000000390ac8e33002d0793f0d7a9f00000000390285573002d0795172fe9e000000001c65e3b15001683ea6264a59000000001c8e4911c001683915a6d923000000001c4b37cbf001683d3c7026c5000000001c5c29f1c001683e788a8491000000001c6024095001683b3c19b5cc000000001c8213098001683c6b4b6418000000001c6279418001683b8b648271000000001c86fecc900168391e9a3554000000001ca7cc04d001683c8d305efa000000001c776065e001683b2ce0179c000000001c5f99f67001683d8bcdbd69000000001c60e7583001683d75783b1000000000557a01c9700438b2f4383a6a0000000055688df2200438b28eaddcee0000000055572cf8300438b5cacc69a900000000550d2ea7300438b72fcf8e890000000022205cdcb001b04942fe1323000000002235f9aea001b04938eede6a000000002239da0da001b0471c4b8fad000000002224f7cd5001b048995dfe6700000000223bc6f13001b048b9153f2600000000220211a73001b04933f90d6d00000000222e322f9001b04702f8fc6a0000000021f9c5128001b04874c405bd0000000022063058b001b04774d760ec000000002225c2c19001b0477248e04300000000555a1b4eb00438b4a1314fc20000000055568282200438b467d5de6d000000005554f7f3d00438b5592650020000000055415596500438b41b5491590000000038f675a67002d07913af9be20000000038cc82961002d07639c002a30000000038edde76a002d078150cbea20000000038e230d1e002d07b3d077e970000000038ecdaa49002d0779648498f0000000038c709316002d07847b5ea3d
def cp61 : ℕ := 0x2b131c8d200225d22450488d000000002ad4f26cd00225d49852d4cb000000002af0a1d5000225d260030201000000002af66821300225d3945bbe23000000002b091aa4500225d167831193000000002abd5c01500225d4748f7ba9000000002ac3c623f00225d52107ad0b000000002ac70eb7600225d354eeecc5000000003905fca35002dd175438c68900000000391d6fdc6002dd199dc376ce000000003901ebcf4002dd19ac30d2b000000000394fe0194002dd1944d000a3000000003959b5bc8002dd1b32442558000000003951764c6002dd1bedc9ce86000000001c8d594510016e8f7fc3d798000000001cb5c110d0016e8a500e284c000000001c72adb260016e8e20d9dd5f000000001c8395fbe0016e8dc79bcdd5000000001c879bc100016e8c6d03884c000000001ca98b4c90016e8db0a4f64f000000001c89f1a560016e8cd4be1361000000001cae7a8a20016e8af1dbdfad000000001ccf383b10016e8be5c74010000000001c9ed20770016e8b612db4d7000000001c870af5e0016e8da79d5cbe000000001c885df780016e8e77ee96220000000055f065cd90044ba5ffa968620000000055def0d780044ba56d203dd60000000055cd86d9b0044ba73a0d4d5a00000000558386f250044ba85c3410f600000000224fb71ec001b7dd892b09e100000000226554df4001b7dda3f08c310000000022693673b001b7dbb865e8730000000022544db4e001b7dc2b65a25400000000226b1c031001b7dc28fd5ca20000000022316a525001b7dd373e292700000000225d8ca0a001b7db4fe591fd00000000222922c51001b7dd461165a300000000223587a74001b7db3eb5445c00000000225516e83001b7dabd3c21ea0000000055d0788e70044ba698dfc4360000000055cce0c840044ba6888abe9e0000000055cb5a8e00044ba82cae92ee0000000055b7b08c60044ba5b4f1eec60000000039455bec4002dd19fcb0e2a600000000391b66153002dd16abfe60da00000000393cd1b6f002dd1b0ce2b57100000000393116a02002dd1c11925c8600000000393bbf041002dd1830231da5000000003915fb148002dd1b0bc3916c
def cp62 : ℕ := 0x2b4d52b480022f4c5119fe23000000002b0f24d440022f4e2ac7b1cb000000002b2ae16fc0022f4e1baaeb87000000002b309c3e50022f4d6f436e02000000002b4355fbf0022f4c71a7101e000000002af79634f0022f4f4aa6510a000000002afdf94bf0022f4ed2d89a09000000002b014b2a60022f4e8aaae0130000000039539fb4f002e9bb25a346b400000000396b11c47002e9bd3de7df4300000000394f8bd77002e9bcfd108a0600000000399d7d21c002e9bc180eadc60000000039a7518a9002e9bdd45e801000000000399f19e0e002e9bfd39806e8000000001cb42c47e00174e1a4882fe7000000001cdc9123400174dbfca3263c000000001c9975de200174de82e8bdb4000000001caa616ec00174deb22e5873000000001cae6c58700174de2e0cb51f000000001cd05c8cd00174df8d0d45bc000000001cb0c5e2300174df2c01eb03000000001cd54d68400174dd112448c0000000001cf60942300174ddb88f0943000000001cc5a8eac00174de2879bc3c000000001caddb2a600174df59b0d4e4000000001caf279f000174df1764af70000000005664cf6690045e99ed6ec6240000000056536682d0045e9b5168ed61000000005641fa47f0045e9cc1722b910000000055f7f5acb0045e9d205705a500000000227e4b704001bf72e5fbd1d3000000002293e884f001bf72e831ed28000000002297ca499001bf7102161c2b000000002282de33e001bf70ec873571000000002299af27d001bf7158b5e55300000000226000233001bf72d2dec26800000000228c1fc19001bf707b87871e000000002257b8541001bf72dc4c447d00000000226416d86001bf6fc50c6714000000002283ab326001bf701b60f9ba000000005644e8e970045e9b9bc04f2d0000000056414f47e0045e9b447faa2700000000563fc11290045e9b9a0b1fcd00000000562c2c9a20045e9ca655cb9a0000000039930001a002e9bdf9cd30d6000000003969103e5002e9bba4548ce500000000398a69fb8002e9bd1b8469fd00000000397eb2681002e9beb0edad270000000039895fb16002e9bb998f56e200000000396399892002e9be1c7db8fa
def cp63 : ℕ := 0x2b869c7e100238c87f106214000000002b486fadf00238ca888b7f60000000002b64287e400238c9d82462ae000000002b69ebc3e00238ca933aa66c000000002b7c9f02c00238c8818389fe000000002b30e70f300238cca6958bf7000000002b374c69a00238cc8e8dfd9f000000002b3a922a000238ca447a5d9f0000000039a0028ca002f660cc396a3c0000000039b781199002f664f83ddd4200000000399bf101c002f6630607bcbb0000000039e9da49d002f660d0ed73670000000039f3bb507002f664a38326f30000000039eb7ad18002f6652f2cbd2e000000001cda5e4da0017b3494a1dcbd000000001d02c35f10017b2ef4d86ead000000001cbfabcfa0017b32186289cb000000001cd0952410017b31e7f70ee5000000001cd49aeaf0017b308907a7a8000000001cf68fb380017b32acee0337000000001cd6fb7c50017b32b0fb1dff000000001cfb860230017b31154136cb000000001d1c3c8540017b30d8611a67000000001cebd80c30017b309ab40ee5000000001cd40b4e10017b31f7adfbee000000001cd55676e0017b317d5352c40000000056d769a1100471936439a31a0000000056c5ffe360047194a8ce7ab70000000056b49388c004719614c3c5b300000000566a8806800471954c50783d0000000022ac20d7f001c7099651e0eb0000000022c1bc609001c70954252c200000000022c59cdcf001c707376b92f70000000022b0b727e001c7082f1618da0000000022c785ad7001c70834b3705400000000228dd3eeb001c7093c2044bf0000000022b9fdee6001c7089e48286f00000000228589eee001c708e8b2e36c000000002291edcb5001c706b2d262360000000022b18491b001c70772827fc10000000056b7838d4004719525a5ee0b0000000056b3eb6c600471951011879d0000000056b25b71d00471951bc625cc00000000569ebaa8400471941c9ec04d0000000039df61dfd002f6637ba0dd3a0000000039b57744c002f661fdfdd7280000000039d6cdb10002f662e8690c050000000039cb17430002f664b0612f640000000039d5cd990002f66314f37f8e0000000039aff9622002f66346bfec68
def cp64 : ℕ := 0x2bbf0932b00242477c4f35b4000000002b80db2400024249532fa8f6000000002b9c89f890024246f298caf4000000002ba252bce002424897793f34000000002bb506afe0024246a6a7efef000000002b69515c8002424b3e9903a7000000002b6fb4997002424acaf3ddf8000000002b72fc6b20024248d9ce3a960000000039eb369010030308da3b9ec6000000003a02b491a003030ced9217650000000039e72dfc8003030c98762197000000003a3511d4500303096cf5f973000000003a3eeb299003030bfd005841000000003a36b4010003030e1959cb80000000001cfff2b190018187a980e43f000000001d285ee1100181833c195a97000000001ce54addd0018186fa3b4b44000000001cf63453f0018186cc89288c000000001cfa3d17f0018185ef8e5e8d000000001d1c27e1f001818661c2f673000000001cfc9d59d00181880b28a244000000001d211747d0018183a2b2f0f1000000001d41d024b0018183cb150b83000000001d11781380018185a16cab74000000001cf9a6cda00181863d9dc166000000001cfaf0b7600181858de8e1be00000000574837007004848f5592d35b000000005736d4dbf0048491e692db280000000057256381200484927bc24a790000000056db5abf900484922babfbfa0000000022d93c107001cea0f2e6c4980000000022eede774001cea1d57110550000000022f2bb56d001ce9f20f22e340000000022dddb645001cea10d550e310000000022f498931001ce9e2c40ba9a0000000022bafe78a001cea32bef03f60000000022e719361001ce9ffadb47160000000022b2ae718001cea1d346bf290000000022bf14c9b001cea0082a872f0000000022dea55d5001ce9fbe7897a60000000057285a8f30048492bae8395b000000005724bb4950048491719bcde70000000057232de0e0048491eaa8e82a00000000570f8663b004848fcc67058a000000003a2a940ef003030b38e5e90b000000003a00adc94003030a753afa19000000003a2204cdb003030b7589f529000000003a1657330003030ebdf02ce6000000003a2101a4f003030b22e53fa00000000039fb2a9f4003030adf13b023
def cp65 : ℕ := 0x2bf69b44e0024bc944fb261e000000002bb863a700024bc974cf123a000000002bd40d9880024bc640255e20000000002bd9d7cec0024bc823e693f8000000002bec8c5130024bc64bbd8e2a000000002ba0cfe2f0024bc9acf91b2e000000002ba738aec0024bca2fbfd94e000000002baa80aa10024bc842be5ca1000000003a35412db0030fb392cb8dd3000000003a4cbbd2f0030fb717d4e594000000003a3131c240030fb625238c78000000003a7f204e00030fb4d08dc915000000003a88eee5b0030fb58b3129b2000000003a80bbe980030fb85d881711000000001d24f5ef000187dcab755090000000001d4d638b100187d87d03aa51000000001d0a49eae00187db461dfe6d000000001d1b36f3000187dbb1ab17b7000000001d1f3cac300187da541aef5a000000001d412f8ce00187dc2609bc37000000001d219efce00187dcc8a99daf000000001d461ca3100187d901b63b2e000000001d66d3bda00187d8dec5a462000000001d367e04400187db190d612f000000001d1eabcb300187db8c30eb44000000001d1ffa22100187dba040836f0000000057b747c84004978f94eb0cd30000000057a5d7656004978faeb6a0a00000000057947192a004979243dbe4b100000000574a691fd0049792018d7793000000002305ad0ac001d63b4d44d2d700000000231b4628c001d63a9c1a1d1300000000231f2670c001d6387749acb000000000230a436c5001d639e1a742cd0000000023210a842001d638b28699e50000000022e765541001d63bcd9e117f00000000231383e16001d63940c4ffd60000000022df1f9ea001d63c38b030320000000022eb77785001d637efc1be1000000000230b11ff0001d6395d5f90d40000000057976b27d0049792f1f4414c000000005793c4fff00497907b7d67780000000057923b75c004979198b5a63200000000577e8e429004978e82e3bac1000000003a74a085c0030fb64397a963000000003a4ab73bb0030fb4fb1ceff2000000003a6c118080030fb68c878615000000003a605779f0030fb7b2c57275000000003a6b0754a0030fb508a7c20c000000003a4531cf90030fb50261b5cc
def cp66 : ℕ := 0x2c2d46e530025549d36abcd2000000002bef1716d002554b5f1eb66b000000002c0abca5200255476681737e000000002c108a4e20025549e0e6d76b000000002c2343db70025548ed972307000000002bd77f0b3002554ada3c2578000000002bddeaf90002554be75fc788000000002be1351e1002554a5a37dac8000000003a7e36f560031c61ebb23fac000000003a95aa7230031c64318fdb7e000000003a7a196170031c62095ccbbe000000003ac80b5090031c614a0a5aca000000003ad1d8a760031c61d2143575000000003ac9a92c00031c65409f31ce000000001d496c4500018e330e940cb8000000001d71daec40018e2f0eb91244000000001d2eb5c7f0018e2fd62b6bd2000000001d3fb2a760018e330488daaf000000001d43b2cae0018e30adab814f000000001d65a37980018e321b7823ba000000001d4614c430018e3311c5854e000000001d6a977b10018e302cc9e7f8000000001d8b495580018e2f2262e9c1000000001d5af2aee0018e31322deaad000000001d4325d210018e3290e2d039000000001d4473f250018e329e348c82000000005824a507c004aa91bcbafbdb00000000581346018004aa94df45c049000000005801d3c9b004aa954577d3680000000057b7c91a0004aa94a1e4196900000000233174351001ddd735bd25b4000000002347089bf001ddd5b194cf9000000000234ae61dd001ddd30ec45de10000000023360450b001ddd4b14e8bea00000000234cc71f7001ddd2c0fa37f500000000231320978001ddd5a3ff1c7f00000000233f4d631001ddd58e95862200000000230add1fa001ddd66eed9acc0000000023174211a001ddd46d83aa7a000000002336cc623001ddd30bf7aa0a000000005804c5f06004aa94ada6e24a0000000058012ed47004aa94d4f6ea8f0000000057ffa164f004aa9540058dd60000000057ebf1c33004aa91c0b94e46000000003abd84be40031c618e71db9c000000003a93a8c220031c6298591420000000003ab4fb55e0031c62d1efaa7a000000003aa9439d00031c646321e502000000003ab3f8bd50031c62a1d1492d000000003a8e22bc60031c6285aee090
def cp67 : ℕ := 0x2c6328ed50025eccbfcd7485000000002c24fbab90025ecec008b87e000000002c409ebb30025eca542b68b3000000002c466f4fa0025ecd522fedba000000002c5920e1c0025ecaf7cff8f1000000002c0d61f1e0025ecdee575c1d000000002c13d11520025ecf8e28032c000000002c171aa260025ecde599ebcf000000003ac60d1580032910254ee3df000000003add803c700329125d98b9dc000000003ac1f736e00329119dbd1176000000003b0fe8a6e0032910cb58e416000000003b19b42000032910fd001042000000003b117fdf20032913971d23f0000000001d6d58bd1001948a6a78144a000000001d95c6e450019486560d1692000000001d52a495800194879e6330a9000000001d639cebd0019489fdc8daba000000001d67a0767001948840627dda000000001d899297e0019489ed2283b7000000001d6a01975001948a7b494c8a000000001d8e83247001948767d5baca000000001daf36d2d0019486ab7d4919000000001d7ee1ef700194890ac7f3f8000000001d6711d890019489daf8c019000000001d685da74001948981878b2b0000000058906b9c0004bd9805d3be6800000000587f0507d004bd99d5d6ba8900000000586d9c714004bd9bee7d0fb60000000058239419c004bd9bb5f33ed200000000235c8e590001e572f45b01f300000000237223f25001e571a87d423400000000237604fb7001e56fa609cb200000000023612476b001e5717f64abe8000000002377d68ee001e56c9bc53d4700000000233e3f99e001e57240c28cf200000000236a63b6a001e570a07ca583000000002336001da001e573bde3a5360000000023425c221001e57029704717000000002361ef525001e570597bb0410000000058708adf3004bd9aae24d0a200000000586cf1f6e004bd9a85f7fc1d00000000586b6afb3004bd9c1238a638000000005857b95d9004bd9839c55482000000003b05567a7003290f0146c2df000000003adb844770032911c767a95c000000003afcd89b200329124dac7ef1000000003af11b38e0032912e1641632000000003afbd8f7b0032912a55d8c4e000000003ad5f9a140032910e2fe39cd
def cp68 : ℕ := 0x2c9843a3200268524f79f9de000000002c5a09fec002685213bd465c000000002c75b6974002684f5d41c3b2000000002c7b820420026851725106af000000002c8e3cf8a0026850c7f087fb000000002c4275819002685234d76053000000002c48ebc660026855184e17c2000000002c4c36c300026853b19685d1000000003b0cdd63500335c2971fcc72000000003b244bca500335c3f2777685000000003b08bd35900335c232002177000000003b56b2ea200335c2269c5ad1000000003b607b4d000335c1cb0207c8000000003b5846a6800335c44c40c975000000001d90c32e00019ae40ad257e3000000001db92cce30019adf275374eb000000001d760645c0019adface17976000000001d87044c80019ae3151798c5000000001d8b01a980019ae038fb7c5d000000001dacf79230019ae29556336d000000001d8d677900019ae349d588c2000000001db1e83d70019ae0140e4289000000001dd299e3d0019adef7bb8bdc000000001da24704b0019ae1b4311f00000000001d8a787850019ae2cbd8d573000000001d8bbe5f70019ae1615cb60f0000000058fa9f218004d0a2ca9376ac0000000058e937959004d0a46d72061a0000000058d7c8e36004d0a56cc7655500000000588dbba66004d0a454a9ae6100000000238706ca1001ed106934516400000000239c9a19e001ed0eb25af0aa0000000023a0796a0001ed0c6056e1a700000000238b97b13001ed0e017030590000000023a251108001ed0a6dd8d1ba000000002368bf0cd001ed10f68ffbaa000000002394dac40001ed0dd20e4d5f00000000236079385001ed114e26259c00000000236cd7156001ed0e0bfca2ea00000000238c6e12b001ed0eeb8659250000000058dab924b004d0a484515a310000000058d728bf0004d0a5e03e9fbd0000000058d58c02e004d0a3860e4d0b0000000058c1ed5a4004d0a30ed84983000000003b4c2611200335c14dd32bb4000000003b224493400335c1588b6fcf000000003b439ef8700335c2f53eddf6000000003b37e751700335c48ef0fb6f000000003b42a2fb500335c3f448d257000000003b1cc757400335c2da9f493d
def cp69 : ℕ := 0x2ccc8b1bc00271d7374347ab000000002c8e5b37400271d8c1cfc1ed000000002caa0a9fb00271d68db2ad6a000000002cafd11c200271d7bab71a0e000000002cc28144a00271d51b8192ee000000002c76cab4b00271d99c3a3c63000000002c7d3ebf900271dc15e53868000000002c80854de00271d9e1545b11000000003b5298ad500342750683cdba000000003b6a0a7530034276fb7710cb000000003b4e79d960034274d821e391000000003b9c7284300342755b8bb889000000003ba636128003427419570d3b000000003b9e0c8300034278a172ac00000000001db399ebb001a13bfc711d4a000000001ddc0bcfa001a1389d67991f000000001d98f2dc1001a13b9bc6ca1f000000001da9db8e1001a13b20d706ee000000001dade27e0001a13a016c09fd000000001dcfd9440001a13c89ccbc23000000001db042e20001a13c17236b9b000000001dd4c702f001a1397c6b7448000000001df57abf6001a138c194a891000000001dc528a7e001a13ba30dda0c000000001dad4fde0001a13adba6d830000000001daea503f001a13c3aeaab940000000059634076a004e3aff274d014000000005951d6fa9004e3b13974065300000000594065208004e3b1a31d77770000000058f65583e004e3b0216be5fc0000000023b0d88e4001f4adbf57f04d0000000023c67700b001f4ae0deef3410000000023ca520c5001f4aaf650d4ae0000000023b574b28001f4ad6280a87d0000000023cc2bb24001f4a9628c0b5200000000239293a15001f4aed1dac0740000000023beb1fb7001f4ac28e8e8a400000000238a49bad001f4ae6aa027ea000000002396b8925001f4ae3db380a70000000023b6482bb001f4adc4b6762600000000594355d07004e3b0d37d840e00000000593fc0043004e3b13166cb5600000000593e2c536004e3b07c86dbfb00000000592a8fed9004e3b06f07087b000000003b91e986f003427533c3abfd000000003b6807f5c00342753ea2a6b3000000003b896015400342766ecd8daf000000003b7d9d87000342760cb33728000000003b885bfaf0034275f3010ddf000000003b628701b00342760f8a0e74
def cp70 : ℕ := 0x2d0016cd10027b5e42a47622000000002cc1f32540027b6212379d90000000002cdd9ea4e0027b5f24b831d9000000002ce3647b20027b6034e5b672000000002cf614ccc0027b5d9df1e4ec000000002caa5ac670027b6179d618f2000000002cb0d01860027b642d2a15a3000000002cb417df00027b62350d29c7000000003b975c5ec0034f2ad595fdb3000000003baec8fcc0034f2bd8bfe28b000000003b9341bfe0034f2b6fa2845c000000003be1390380034f2bae5e838a000000003beaf66c10034f294e9767b5000000003be2ce11f0034f2e0d8ae96c000000001dd5fb1fa001a796c5aa7e4b000000001dfe6b760001a7931c80d1de000000001dbb4f430001a795826ebddd000000001dcc41f5c001a796e1618894000000001dd043c25001a794cd7ceec1000000001df23b1a8001a79772adb99f000000001dd2a4e27001a79705828cd9000000001df72bcc7001a794f17c2b07000000001e17dcb4e001a793affbd96d000000001de789908001a7965ea0c4d7000000001dcfadaef001a795058dd916000000001dd1094e8001a7979729cb110000000059ca63742004f6c032f11ad60000000059b8fab76004f6c19abb80000000000059a786915004f6c1967b593a00000000595d7fe01004f6c1c45145350000000023da18a77001fc4da2ee90380000000023efb1953001fc4cedfad4030000000023f392b66001fc4af2adfa730000000023deb44d6001fc4d32ec19470000000023f56c11d001fc4956ae003e0000000023bbd817e001fc4f87aec2a50000000023e7f8257001fc4d2e62a3d10000000023b392265001fc4fdc9874e00000000023bffc28d001fc4ec62445460000000023df88be4001fc4dc279a0760000000059aa71938004f6bfbc7a8f140000000059a6e4e52004f6c1cb1bfa8f0000000059a557a06004f6c2471d5402000000005991b683e004f6c159c55ba0000000003bd6ac0b40034f2aca7153f6000000003bacc56a10034f29e7c7424e000000003bce20d3d0034f2bb31e623f000000003bc269f730034f2d7d34d06e000000003bcd1d2660034f2b4bdcbddb000000003ba74b3630034f2bfa10b279
def cp71 : ℕ := 0x2d32f190f00284e8db176f16000000002cf4c8b8d00284ebaf2adc57000000002d107aeac00284ea04a5aeab000000002d163d54000284ea6d125487000000002d28ead9600284e7538faca6000000002cdd2f15700284ead8dd02d5000000002ce39d49b00284ec38bf8eef000000002ce6eedf400284ec15417e03000000003bdb2860c0035be330274320000000003bf293fa90035be3fd9272f6000000003bd70f0960035be402722fcb000000003c24fa3c60035be202d1ce7b000000003c2ebe22c0035be0d83dc63b000000003c2694dc70035be56b2c9075000000001df7e389c001adf3623a7b68000000001e204d921001adee8d766cc0000000001ddd2a514001adef9d2337a3000000001dee2b274001adf3a5cebd0a000000001df229d00001adf100463af4000000001e141dd91001adf30347d418000000001df48f481001adf405165ae8000000001e190c353001adf00e9a2d36000000001e39c4884001adf033d20c80000000001e096f67e001adf28512b8ca000000001df198296001adf2093877e3000000001df2e2cc2001adf16a6959e0000000005a300d58c00509d331984d5c000000005a1ea71ec00509d50e307cfa000000005a0d39c0a00509d653f6b3db0000000059c32a68200509d4e2a88cdb000000002402c19a300203ee931900360000000024186167900203ef253af56d00000000241c3de8f00203ec4b4e741e0000000024075d21300203ee1c366ff200000000241e1daf000203ebe31987d50000000023e481bbb00203f0976c0754000000002410a0b2900203ee09f2c2690000000023dc3cebc00203f124c074060000000023e8aa28e00203f0a831492b0000000024083362800203ef05252296000000005a1020a6600509d3b3f471eb000000005a0c8823100509d38c4f3b95000000005a0b060cd00509d61c3d30de0000000059f769ca000509d619e72cae000000003c1a78f6a0035be34e383a0b000000003bf0913d40035be238b0780b000000003c11f34190035be53eb4f20c000000003c06349ce0035be592ef331d000000003c10dae130035be0f8a1d520000000003beb0bacc0035be225395ead
def cp72 : ℕ := 0x2d6511d760028e73ddd82cee000000002d26e12cc0028e75364b29cd000000002d429a8ba0028e74e7adb641000000002d485e0a80028e75872866fb000000002d5b0f9310028e732cc3fd6f000000002d0f50c750028e7621aaa326000000002d15bb9280028e76db1f0d64000000002d191202c0028e77a15d3820000000003c1dfd294003689c5d8dd24c000000003c3564581003689c50289105000000003c19eaf52003689e88f2e658000000003c67cbccd003689a9205d1fd000000003c7196530003689aaa9b684c000000003c696af3a003689eda99d61e000000001e194d64e001b44fde04bbca000000001e41b7e6d001b44b20b80480000000001dfe9aa89001b44d5554e427000000001e0f96b50001b45072c59ffb000000001e1393a10001b44d7ace7927000000001e3586e2a001b44f574f34c0000000001e15f508e001b44fbc504a27000000001e3a7b100001b44d7c78088b000000001e5b2e7cf001b44cb52bfe61000000001e2ada3c3001b44f31083bb6000000001e12ff384001b44dfceb95d7000000001e145052c001b44e9907451d000000005a944faab0051ce98d9c30b5000000005a82ea1570051ceb8b2374a7000000005a71765550051ceb9a3126d9000000005a27697470051cea9af38ddb00000000242ad79a50020b9040e673460000000024407b5240020b919394544600000000244457c4c0020b8eb5723aaf00000000242f7a99f0020b9137d586a800000000244638a2f0020b8e817d958300000000240c9a5df0020b92c3af3476000000002438b85aa0020b900a3770ce00000000240454a2d0020b93266ceba6000000002410c5f7f0020b9372a6822f0000000024304e4860020b91a3aa2891000000005a74629eb0051ce9ff82d014000000005a70cb2590051cea07e30ad3000000005a6f3f3740051ceabd7390c8000000005a5bac8e60051cec890aee61000000003c5d51f47003689d444ca92a000000003c3369b3f003689c1a300f01000000003c54c742f003689e49c15c83000000003c4908bbf003689e9c7f7b7e000000003c53acc8a003689999bf51e1000000003c2de11a0003689b6f677803
def cp73 : ℕ := 0x2d968614500298005ee91e64000000002d585b35f0029802d5a40109000000002d740bfb80029800dc4d704f000000002d79d20610029801f914c2ee000000002d8c823e200297ff5f60610a000000002d40c351c00298024bfe2730000000002d473895c00298050af0f970000000002d4a87e3e00298047242beef000000003c5fec8780037557833de259000000003c775457f0037557957a844b000000003c5bda1c50037559a4f8d92e000000003ca9c16cc0037556ebed3ec3000000003cb38769900375562439f3ba000000003cab61834003755b64a920f4000000001e3a4a0fa001baae66689f8f000000001e62b5e0c001baa9eb449fee000000001e1f95af1001baab8ca0e82b000000001e308b3f1001baad6ad60241000000001e348b4aa001baab0cf5ead3000000001e567b78f001baac52100f19000000001e36f3173001baae8c62d411000000001e5b70daa001baaab26e6d5c000000001e7c25e52001baaa3829358a000000001e4bd1de4001baacc069d56e000000001e33f47b9001baab1b89f8eb000000001e354d828001baad37692a1e000000005af73ea100053003cda8585d000000005ae5d10bf00530043ec08ef8000000005ad45e0aa00530047193f2b4000000005a8a579dc0053004b484b93a00000000245269aba002133436b6066c0000000024680a67d0021334f4c2c44f00000000246be8f2d00213327dc5d4850000000024570825e0021334502c8df900000000246dca69f00213326820fd040000000024342b34500213367b9a82b40000000024604de5c0021334ac14b91800000000242be9171002133793fd779000000000243854ecf0021336d120973b000000002457dea13002133544281e6f000000005ad7496610053002aae74594000000005ad3bad3e00530046a515a7a000000005ad22d3c00053004ceb8c3f7000000005abe93df600530054e902f3e000000003c9f3efdc0037557f652f708000000003c755e9420037558531de528000000003c96b5d800037559477b691f000000003c8af83a30037559c7aa7613000000003c95a7d5e0037557016deaea000000003c6fd1db60037556d87cecf7
def cp74 : ℕ := 0x2dc750259002a18f3278ce9c000000002d891ce2b002a19006b3a8d2000000002da4d82d2002a1901cb42457000000002daa97004002a18fd3812f93000000002dbd486d2002a18d70c8cab4000000002d7188e7c002a19041e0af49000000002d780073d002a19371ce67f0000000002d7b50154002a192e84ce8e9000000003ca0f0a06003821420cf1354000000003cb85d07600382151a5fed15000000003c9ce8ee000382185b9b428b000000003ceacdb67003821523e95a4f000000003cf4913b70038213e46e2017000000003cec688bf00382189704d8d4000000001e5acd850001c10cfc14181a000000001e833a0bb001c108a62f6290000000001e40193fb001c10a26751d0b000000001e5113dfe001c10d037312b8000000001e55122b0001c10a4d64b537000000001e7703c91001c10bda16611c000000001e5770d85001c10c051b2e20000000001e7bf4b44001c1095b75a272000000001e9cabec1001c10950d2aea4000000001e6c54bae001c10b392f89de000000001e547b16a001c10a4f9ad16b000000001e55d2252001c10c0851faef000000005b58d293700543216c93595d000000005b475f4950054320c0b86757000000005b35ed335005432127e93119000000005aebdf038005431fe0f1a461000000002479708430021ad96f1bb79300000000248f0eca70021ad9b3f98cf9000000002492edbe60021ad75304efc500000000247e103a40021ad9c94e8032000000002494d205a0021ad7c870de8900000000245b2adbb0021ada4c996811000000002487538600021ad9ac171e48000000002452f18ca0021add21cc7d5e00000000245f5a2ad0021adbbc78cdd000000000247ee4ad90021ada5757319b000000005b38d90d5005431f74597de5000000005b3548e0f0054320e29732a4000000005b33b3e2f005431fda34d865000000005b2028426005432305010d40000000003ce04bfbe00382164f47bed1000000003cb6661f800382159fa0f265000000003cd7c37160038217c5b338bf000000003ccbfea780038216d8ea5572000000003cd6b059800382147f8192e6000000003cb0d985d0038214291ec3e1
def cp75 : ℕ := 0x2df7719b7002ab1e9c12a7f2000000002db94013e002ab1fccac0008000000002dd4f532a002ab1ea454357d000000002ddab9eb6002ab1f88eea5b1000000002ded6d773002ab1d8d7cfcae000000002da1ab492002ab1fdd241af2000000002da825dd5002ab23a759b279000000002dab771c1002ab23708a2725000000003ce128ef90038ed5ad64166e000000003cf88c0060038ed4c8bdfc5d000000003cdd10e2e0038ed6a698a4d7000000003d2afc6ac0038ed4ca2441e7000000003d34c355e0038ed43847dc1f000000003d2c90f390038ed6f95f9ebe000000001e7ae1880001c76c250acfb3000000001ea35972d001c76a133415d1000000001e602d11d001c76945c0ed51000000001e712ec5a001c76d88f32b75000000001e752cf3f001c76acd674507000000001e9718f97001c76b3cd7cdfe000000001e7787527001c76bab759d06000000001e9c0e5fc001c769a02f1c24000000001ebcbea4b001c76834d5dd7c000000001e8c70c99001c76bfcbc3f40000000001e74920c9001c76a0bf243ff000000001e75e29a6001c76a7e2b4932000000005bb913865005563fddf02abc000000005ba7a2fe4005563fbd58cd75000000005b9633107005564092bf0add000000005b4c2cf200055640ea7e715800000000249ff2cee002227f95f471ec0000000024b58eb3f002227f645905910000000024b9735c3002227e24c3e0010000000024a49461f00222804f3c9b5f0000000024bb4ead3002227cd09ac06a000000002481b52e200222820b5501bb0000000024add178a002227ef7ea86720000000024797019200222828d452528000000002485de78c00222824d7f248b0000000024a5696040022280fb99ef3f000000005b991ce49005563e7936c2e4000000005b9593548005564134d6af27000000005b93f9ff4005563f559aa5b9000000005b806c4eb005564214de5ca2000000003d207e2130038ed6a1a593f3000000003cf69a8010038ed661ab9db4000000003d17efa090038ed6e7a93160000000003d0c2cb820038ed65ca0b741000000003d16d8d500038ed2e7607046000000003cf108b810038ed3e98ae9d8
def cp76 : ℕ := 0x2e56055b2002b4afbff2b657000000002e17cefd9002b4b07323273f000000002e3389677002b4afd775553c000000002e394bf9d002b4b082216a16000000002e4c05bbf002b4af27f90089000000002e0036e98002b4b02f8032c9000000002e06bb521002b4b4f7636189000000002e0a06c56002b4b42d1d408a000000003d5f3e8030039b96ba469203000000003d76a4e660039b962b089b60000000003d5b185990039b96434869ae000000003da917a350039b96692bcfdd000000003db2e770d0039b96bab59246000000003daaada290039b98bc2d7919000000001eb9de8d7001cdcb44f78f6d000000001ee2637b9001cdca8653de5a000000001e9f3f19a001cdca891d8297000000001eb043760001cdcf12a7a791000000001eb42b416001cdca0e716b3d000000001ed62d4bc001cdccb899aa2e000000001eb68fb47001cdcbf3d967fb000000001edb19602001cdca2abe36f9000000001efbcae1b001cdc8df18b550000000001ecb822bf001cdcd2cb24e3f000000001eb3a05b7001cdcaebfb61e4000000001eb4f4d37001cdcbc42cc08c000000005c763acfa005696221950b93000000005c64bf9940056960ed5c55d8000000005c535b3ed0056962ef57cb9f000000005c0952cf200569630a5d45430000000024eb9cb190022a26f31a7cc80000000025014dc5c0022a28e6401aa50000000025050d3f30022a23e2f05ac10000000024f0327b00022a267bbb8a7d0000000025070083f0022a24fc966f2f0000000024cd523d10022a281c467b2d0000000024f97dcf00022a2695ea07d00000000024c51eb170022a2a624c5e250000000024d17f48e0022a28c05aa4e90000000024f10fbb00022a27ff320068000000005c563c44a005695fef72e920000000005c52c10e000569641f5c6212000000005c511af760056960f5449155000000005c3d902cd0056964049295c6000000003d9e9bf660039b987e954058000000003d74a36270039b96267668d2000000003d9602ecc0039b97baa84ad4000000003d8a496f80039b981f685529000000003d94f72b50039b94d7af4c06000000003d6f259670039b95b1dadd20
def cp77 : ℕ := 0x2eb3524bf002be4139a0c9b2000000002e751c9fa002be41fec09ac2000000002e90dfb7e002be424544549d000000002e96ace12002be44080c3087000000002ea961e79002be42305601be000000002e5d849a7002be41b9a08ae8000000002e64148ca002be47b3e2b9c9000000002e67618b9002be471303dc03000000003ddba62ec003a858cded7fb3000000003df323677003a85a96ae24ec000000003dd78e9ca003a859d399421a000000003e25883a9003a85965dc0410000000003e2f5598b003a85978141381000000003e272218b003a85c206a0dc0000000001ef81dcf1001d42d7adbb5fc000000001f20977d7001d42b92207579000000001edd74b9a001d42bbfb50fbf000000001eee7b15d001d43081f19520000000001ef271ffa001d42d08299136000000001f146e8bc001d42f2178f0e3000000001ef4c2bac001d42ceb1cbc02000000001f19502ee001d42b811b9d35000000001f3a073a0001d42ac9160651000000001f09bcc13001d42ee7bf5c1b000000001ef1db2c0001d42cac929d69000000001ef32066a001d42bf4a96091000000005d30f06c00057c87ebe7aa84000000005d1f6b5930057c85b2ea9471000000005d0e030590057c874eec5e1b000000005cc3f95400057c8748d06efa0000000025364a34400231cf82761b6b00000000254bf33ac00231d0a123a12d00000000254fb983c00231cc4fb668dc00000000253ae4afd00231cf85de2295000000002551b14fa00231cde176940b000000002517f662b00231cfb780562200000000254428aaf00231cee03c6ac500000000250fc8caf00231d297f8749a00000000251c2d02b00231d153cb3aaf00000000253bb651500231cfd869bfc6000000005d10d6e660057c82f341549a000000005d0d767430057c89e438bb87000000005d0bc980c0057c8606cccb49000000005cf8414370057c89584830a0000000003e1b0ea96003a85bb3e9adf6000000003df114ae0003a85936821bbc000000003e127a975003a85b71a8d6fa000000003e06b93fa003a85b049a6334000000003e116a30e003a858154183af000000003deb96bf9003a858c09e847b
def cp78 : ℕ := 0x2f0f72c51002c7d5597d85db000000002ed131f00002c7d4f46f88b6000000002eecfa741002c7d5cbed9d12000000002ef2d0e13002c7d8888fc967000000002f05752de002c7d4f30d4b03000000002eb9b19ce002c7d7277f1b3d000000002ec02e751002c7db24766195000000002ec3799f1002c7da54ada90b000000003e567a362003b51e1a2a1168000000003e6df65c7003b51fc5f8ecb7000000003e525c699003b51e7a42edc6000000003ea05ca10003b51ebd35334f000000003eaa3128d003b51f8de42260000000003ea1e4234003b51f909ba456000000001f3589058001da903f5f638e000000001f5e0c1a4001da8f5342a94c000000001f1ada807001da8df60eb4fc000000001f2bdc902001da9245be3f23000000001f2fd4899001da8ee8f6fb4f000000001f51d642c001da91897b3ab3000000001f322da97001da8fa8b2098f000000001f56b6de1001da8dcee50b3f000000001f77696af001da8ca03b7375000000001f47240f8001da9144ac1737000000001f2f48905001da8fadd4c403000000001f308d5a5001da8eeae64b72000000005de9294fe0058faf55b204d9000000005dd7a6d640058fad6320a3ee000000005dc6433f80058faf7cbf4910000000005d7c2b8390058fae0088f41300000000258008b21002397a58449001000000002595a32a10023979f30c589b0000000025996c9f10023975f5cbaa2d0000000025848f07d00239784427bb0100000000259b5747b00239762bcd0243000000002561a725b00239791f75f37000000000258ddb37500239787892836a0000000025597c77c002397c4d3ec308000000002565defb3002397adcf00365000000002585624e90023978c2d25896000000005dc92461f0058fac80fca118000000005dc5a3a2f0058fb01783ac98000000005dc402d130058fad7cff521d000000005db0741320058fb0209b461d000000003e95de49f003b5208c3eaedd000000003e6bea5aa003b51eaef3ce8c000000003e8d4a7e1003b5204e1954da000000003e818a974003b520092051bb000000003e8c43c76003b51df8194a32000000003e665d67f003b51cab9577ba
def cp79 : ℕ := 0x2f6a63834002d16a27432246000000002f2c26b49002d16a2f3df620000000002f47ef007002d16b014403bc000000002f4dc428c002d16d9b660959000000002f6075f02002d16b6fa9bbe8000000002f14a6a90002d16c6935754b000000002f1b1da51002d16fca3113a0000000002f1e6cd87002d16f6618d8a8000000003ecfcafbf003c1e62c10cde8000000003ee731e5c003c1e59c24dff6000000003ecb9c06c003c1e4bd9b85d8000000003f19adacd003c1e6d779aca1000000003f2373822003c1e61a6901f2000000003f1b2a604003c1e684a060ad000000001f722f4d5001e0f4112dc994000000001f9ab1cbb001e0f31471244a000000001f577e33f001e0f17e8a57ee000000001f687bde1001e0f55a4a14f6000000001f6c70b96001e0f1a7d3e812000000001f8e846a2001e0f62e93cc64000000001f6ec8d00001e0f24bf4d8b5000000001f93608f9001e0f1fbc1b1b7000000001fb4101eb001e0f07ba2fd8c000000001f83c735f001e0f4bf516b48000000001f6be64aa001e0f297912af7000000001f6d2d2a5001e0f20d3d1587000000005e9f0913a005a2d8c67da11a000000005e8da19bb005a2d9a8d81bbf000000005e7c2b3de005a2d9c7a0a1e1000000005e320e8a7005a2d7c55de43c0000000025c8c0c360024123b1360d050000000025de6b5f00024125006dd3770000000025e235243002412108a399210000000025cd4399400241213c57661e0000000025e41dd4e00241210a2e27ce0000000025aa67eb300241236497de0b0000000025d69a21800241228938d4660000000025a2363170024125d3c69e3c0000000025aeaf2a40024126c05eaf510000000025ce3a5a9002412579913b6f000000005e7f0a2c4005a2d690789791000000005e7b93953005a2db39dacf88000000005e79eadd5005a2d7caa3ff79000000005e665bd8e005a2da675cdc64000000003f0f2930b003c1e800ce371c000000003ee532765003c1e5d61434b2000000003f068861e003c1e6626f5117000000003efad66e7003c1e797e65547000000003f0582bef003c1e42ae0bac8000000003edfa7416003c1e4003b7602
def cp80 : ℕ := 0x2fc440bf8002db023d9ea6ee000000002f85f507c002db00af52fcd3000000002fa1ba56c002db013145c08b000000002fa794620002db044ea9f6a3000000002fba3ed27002db015bf3ccc9000000002f6e75a36002db02f9ebc5e9000000002f74e30db002db05544ebf47000000002f783667e002db05645844cf000000003f4784832003ceae63c241e3000000003f5efab25003ceaf73c160ca000000003f4358618003cead3fe01d11000000003f9167ca2003ceaf1ce9f6ed000000003f9b2d3dc003ceae590d5e6f000000003f92e5cc9003ceaeee0cdc9d000000001fae03a86001e75747a5b8d2000000001fd6914a3001e7577aeb59f0000000001f9372c52001e75823d98e4f000000001fa456ba0001e759419acc3e000000001fa84ff76001e75605fc7552000000001fca5e03e001e759f35ba0c0000000001faaaaf26001e756f8d09224000000001fcf373f9001e755705ae908000000001feff1a34001e7551ad0976b000000001fbfab74f001e759a7bdee49000000001fa7c3674001e756bd18e3ac000000001fa9034d1001e755713789ca000000005f52a2060005b605607a6335000000005f412c0ab005b604b7a6381a000000005f2fd07ff005b607b162ba2e000000005ee5b3dac005b605b1e49c3a000000002610940f400248cec337fd870000000026264153800248d058e0475200000000262a174fa00248cdb24cc0b20000000026152336d00248cd9f8abc2600000000262bf5b5000248cc9884f74d0000000025f246ec600248cfb457c46800000000261e7060200248cdeccd76f20000000025ea0f16600248d17dc5c3250000000025f678ff900248d0cffc125e0000000026160d6ac00248d0860c27dc000000005f32b662e005b605378a6cd7000000005f2f21e02005b606b0428c10000000005f2d8969c005b604fdfcf376000000005f19f0bea005b606959e055a000000003f86e2854003ceb032f91e98000000003f5ce79e1003cead958eecf5000000003f7e3bcd5003ceadf017f9d8000000003f7293a99003ceb034767db8000000003f7d54336003ceaeeecc04f3000000003f57649dd003ceac9f8569a7
def cp81 : ℕ := 0x301cefa17002e4996d41e9a2000000002fdeabef4002e498befffbce000000002ffa6e32a002e498eb2e6c710000000030003e037002e49aee8d3801000000003012f5ed1002e4996fbf5c2c000000002fc72c1cd002e49afe931783000000002fcd97b2b002e49d246831a5000000002fd0e2f09002e49c53043543000000003fbdc949c003db78a9ab53d1000000003fd53b979003db794dd9140d000000003fb995889003db76ac92a074000000004007a8f0b003db78fc80e7f600000000401178733003db794e832f5500000000400928a62003db78fca144dc000000001fe92aadf001edbce9d54cda000000002011aa60b001edbb9cbc5bdf000000001fce94d38001edbd3a525639000000001fdf73305001edbdbffab360000000001fe377c75001edbbbe3745cc0000000020057627e001edbdfae93e98000000001fe5d17eb001edbc8d20f13e00000000200a63cff001edbbaa8a04ea00000000202b14ab4001edba4e552357000000001ffac816c001edbe28e2fe5a000000001fe2e2693001edbb837b3061000000001fe424f87001edba7f5ee58900000000600403f97005c93433e73094000000005ff28bd9a005c933526d5c07000000005fe12f90c005c936377e8f25000000005f9725101005c9362de948b900000000265782e29002507a89a6049000000000266d2ca5d002507bbd281f1d0000000026710ae5e0025079fd7fe25300000000265c181d3002507a101ea7dc000000002672f206f0025079d44f837300000000263942633002507cda058aff0000000026656ba60002507b0b812d5100000000263109210002507e79f2f0cc00000000263d692dd002507cbbbdae7f00000000265cff898002507ca7c8db8f000000005fe41bbe4005c9346bd50125000000005fe08d9fc005c93694278dd1000000005fdee9f2b005c933ad8d33cf000000005fcb51233005c9353e32a1b4000000003ffd180cc003db78ceecb346000000003fd332bc7003db78883ffedd000000003ff4856e9003db78b95a4fbe000000003fe8c9c3f003db78e27b96b6000000003ff3960ee003db78e31ebcb5000000003fcdb4695003db78159b0f2d
def cp82 : ℕ := 0x30748b2fb002ee326bde24590000000030364d9aa002ee32664c229d000000003052056d2002ee316d2fa1e9000000003057e8103002ee3581028c4e00000000306a8ecec002ee32222e9f1e00000000301ed0008002ee34e2b0e64500000000302533570002ee3622fd05e0000000003028847d9002ee35f8f1b45e00000000403293fd0003e8441eb09a1300000000404a1d792003e8474fe95c6b00000000402e6b6af003e8435e70f81000000000407c7cb11003e84572f8220b00000000408642cb1003e844bb4c83cf00000000407e008e4003e845e5db206600000000202392e19001f422f6b1302c00000000204c1234e001f4219d1df09e000000002009046eb001f4241552ccb5000000002019da86b001f423b3ee502800000000201de3965001f4222eb9c3e700000000203fd0472001f4227abd70740000000020203f7d0001f4233bd4a26a000000002044d5b57001f422c51d504b00000000206585c73001f4215437602e000000002035333fa001f4248754a71800000000201d461ca001f4210fa6e72000000000201e90ac5001f420ee7e61b10000000060b34cacc005dc6819592b460000000060a1cda2c005dc66778fbc780000000060905f574005dc6763b42d2a0000000060466344b005dc68ec8d9fe600000000269d96f1e0025827e964800f0000000026b34611a0025829b245a0510000000026b733692002582999ed0ab50000000026a22b40e002582756f187280000000026b90d16e0025827f87dc91b00000000267f4f16000258296a375f1c0000000026ab84c7e0025828f846623b00000000267722d2a002582c75f0e86e00000000268382537002582aa9f208c50000000026a31b232002582ad9c386ec0000000060935b303005dc674e8f0a9e00000000608fc225c005dc68452ba4fe00000000608e35aad005dc67e74eaeeb00000000607a89eab005dc6766215647000000004071eccea003e8455e2fb2c900000000404810855003e84618e3865400000000406951a45003e8445c215eca00000000405d9b4e3003e8451934089a0000000040686d911003e845c2bc46dd0000000040428513f003e8443205cd70
def cp83 : ℕ := 0x30cb05910002f7ca80fdbf6300000000308cd125b002f7cb7e3e2d340000000030a89d69a002f7ccca8148d80000000030ae775f7002f7cfe7ec7c4f0000000030c124c70002f7cd45611d5a00000000307563d84002f7cfc8e8462c00000000307bb8d2b002f7cf70e588ef00000000307f19128002f7d0f6ca7e680000000040a604009003f512af572cdc0000000040bd7a9ee003f513c61a67e70000000040a1d8cf4003f511a460040a0000000040efdfe4e003f512979670da0000000040f9a6630003f511e99df1600000000040f1684da003f5138c9d219400000000205d46943001fa89c6ae942c000000002085cdbf0001fa8947a7346c000000002042b325c001fa8a53e009920000000020538b211001fa8a29ddc3530000000020579a7be001fa89572c403600000000207985d9a001fa897dd8cf8d000000002059ea607001fa890fd106c100000000207e816fb001fa88b0a985bb00000000209f4110c001fa88f7d93e8e00000000206eea428001fa8bb298ff1a000000002056ff93f001fa8882f525fc0000000020583c5d6001fa86d8a8873b00000000616059ad6005ef9af21edb7200000000614eebbf4005ef9b37a5575400000000613d797f6005ef9bb23232070000000060f387183005ef9e4bacb7ce0000000026e2dfe000025fd7aea7a4400000000026f88370c0025fd82cae8a010000000026fc69d1b0025fd75136dae60000000026e7734e00025fd7034e9a9c0000000026fe461c60025fd5fbed0c1a0000000026c484cd30025fd70f7d08760000000026f0c42fa0025fd7af9da4370000000026bc651d30025fdb7ef65b8f0000000026c8bcb230025fd8d2be2e4d0000000026e854ab30025fd8eb0b363500000000614069694005ef9a49e6058f00000000613cdd99b005ef9cb646a64900000000613b48852005ef9b662aa983000000006127b67c2005ef9dc14bc7400000000040e555cca003f51324b3fb2f0000000040bb6f6d7003f512c25093750000000040dcb0306003f510fd410ccd0000000040d10cf5b003f513d7903d010000000040dbcd2fc003f512825c057d0000000040b5f6745003f512e9713eac
def cp84 : ℕ := 0x31208ee9900301669ddc82910000000030e25db6f0030167fabc1f9d0000000030fe1f0c700301680e096df2000000003103ff552003016be0dc5016000000003116adc6400301695a027ca90000000030caef29a003016c22c989fe0000000030d13cebc003016af99651880000000030d4a5504003016d699244f400000000411814d8f00401e358ffa04500000000412f7e65800401e2f70e153a000000004113e411d00401e1ad6d8f20000000004161edb0c00401e2e5d61b9400000000416ba791100401e0ce6c68400000000041637d9be00401e4b5b534e6000000002096452e400200f0ff97f2ba0000000020becfe8700200f0e87824c500000000207bb5c2900200f1ffb710db00000000208c8642800200f101ed8159000000002090a322a00200f1b18797760000000020b29479700200f283ed34d5000000002092edb6b00200f0d1e00ef10000000020b78efba00200f199b528130000000020d8511db00200f228ef9fc10000000020a7ea46300200f313a63dfc0000000020900530a00200f084a4d420000000002091442f500200ef1b799e7a00000000620b6d59200602d34d23fd990000000061fa04bb600602d42c79e69e0000000061e87cddc00602d23934948800000000619e9b3bb00602d6b4a0849a00000000272753592002678868f71b0200000000273cfc36200267897dfb455e000000002740d745a00267875e5ba8b800000000272bd817d00267861899859c000000002742b49d7002678628feb54d000000002708eac600026786449128dc0000000027353420400267880360d205000000002700d6174002678bf1369d0400000000270d2da530026789438b2e4000000000272cb4012002678763d8f3330000000061eb7e13300602d2c0a60c8f0000000061e7eab2000602d45398ce310000000061e65d0c100602d3db986fb30000000061d2c45cb00602d5779bb2e60000000041575b37000401e28357244b00000000412d8396900401e3c8cbee8300000000414ebefac00401e169f9386d0000000041431d37d00401e46f32359b00000000414dd005200401e199083569000000004127ff28b00401e2a91c471a
def cp85 : ℕ := 0x31751a85f0030b04cc5ceb5a000000003136db7070030b0497816214000000003152a4c690030b05922d9bf600000000315885ce90030b0979cc750c00000000316b2b4a00030b05ecf6232400000000311f640b60030b07b9880442000000003125c17780030b0859a74759000000003129232750030b0a07afc2fb000000004188b5dbf0040eb365980f380000000041a0226a10040eb35af757f600000000418499bf20040eb414ddd49f0000000041d2a161e0040eb5103343130000000041dc557ca0040eb253fb2f130000000041d42b9c10040eb63e11e2370000000020ce9d93f0020759eb39aec70000000020f71aa680020758466cad8e0000000020b40c83d002075abda6d6810000000020c4ebd73002075b6d64bedc0000000020c8f9d8b002075a6cb004120000000020eae76d0002075ad3153d640000000020cb504cb002075ae77d234f0000000020efdb75b002075928180e46000000002110a320c002075a5c4ffcac0000000020e040f07002075bcd64929a0000000020c8567b10020758a05dacb70000000020c99c55f0020758018eef700000000062b47ee9c006160f0550e3fe0000000062a2f1528006160bb16b251600000000629187a8d006160d2cad5fb70000000062479c9aa00616109444275f00000000276ae74950026f38754dc617000000002780930d40026f39ded9f39900000000278474cf40026f38812575a800000000276f7446f0026f371498c1830000000027864aee90026f367929607c00000000274c8a2940026f379ed0cc09000000002778cb6b80026f3870a8b959000000002744746c70026f3d2a25055d000000002750c7f5d0026f3a082a4453000000002770542d60026f38d2d56fc10000000062947e915006160c85e4ef9c000000006290ecc18006160e469d6a7d00000000628f613f0006160e114dd72000000000627bc7ede006160f99dd5ef10000000041c80c6d30040eb465a6d3cb00000000419e292ca0040eb45a6b2c850000000041bf74b000040eb3d2cd8c100000000041b3b1bcf0040eb30f6602380000000041be857560040eb3f989e3da000000004198b30390040eb4dbde1db8
def cp86 : ℕ := 0x31c8acfa400314a3f9019b6d00000000318a6a07100314a3510dad1b0000000031a62ec6700314a3c6a9b7cb0000000031ac09a1d00314a6f5ea2b690000000031beadf5d00314a347cbb3cf000000003172f293a00314a671b9dce300000000317949e3100314a65d92880c00000000317cb3b0600314a8fb767c480000000041f8122710041b859663668d00000000420f8bee00041b87142f7fcd0000000041f3f6fe70041b8665a1d844000000004242112f80041b8981cab21200000000424bbf42e0041b8612b38787000000004243880090041b88747ec88b0000000021064e7840020dc354bffc4b00000000212ec35da0020dc0c021d7340000000020ebc37080020dc4db7456da0000000020fc991720020dc46c2924a2000000002100ac6da0020dc406a9d4ec000000002122974150020dc41cb06922000000002102fd0520020dc3d8691aac0000000021279869c0020dc3f5f55e77000000002148568170020dc40f4fc172000000002117f2a700020dc5514a1ef30000000021000d3fb0020dc2b731965c0000000021014fa300020dc1b32e43d500000000635b902db006294b1b15ebff00000000634a0ed0000629492e4273630000000063389f17e0062949f8121aae0000000062eeaf70e006294cd7c746b20000000027adb82e800276e9c5d999d60000000027c35c82100276ea52eb698c0000000027c748a5c00276ea279b2f3d0000000027b24b08200276e9127912620000000027c923a1900276e8ae78954500000000278f5f11600276e963c9bff40000000027bbada1a00276ebbdf58d1d0000000027874f69900276efa1e2708500000000279395b8200276eafbc825bd0000000027b32fb1c00276eb5876032900000000633b9f8de006294a6abb7850000000006337f7d8e0062949a55e3bdb00000000633673a8e006294a46f7d884000000006322e276d006294cc2203413000000004237735100041b87cfcef17200000000420d8e9770041b879829e39300000000422ec97b10041b852895ae69000000004223252ed0041b87ed2f980100000000422df27980041b881ac366d20000000042080a7aa0041b8680b03e81
def cp87 : ℕ := 0x321b3e92d0031e436b7d02100000000031dd03ee10031e43b8fd15cc0000000031f8b6ca90031e421b577f080000000031fe992d90031e4629e9e78a000000003211482140031e43b812ae020000000031c58f5060031e472faf38e80000000031cbe4b060031e46e2abe4460000000031cf4c2fd0031e4938608b7a00000000426630c62004285b02b811a900000000427db196d004285d5364b4ef00000000426213667004285b8dedfe5d0000000042b02cc40004285e956e97a10000000042b9d772e004285abe33a5370000000042b1a0d09004285d34dcd34b00000000213d685e0002142f45c81460000000002165d42b9002142ba5816c18000000002122c2de4002142db7242072000000002133aa95b002142f63829cc5000000002137b96d8002142e7782591c000000002159a1745002142e38dcd03e00000000213a0e99d002142ed11efcb700000000215ea1892002142df3a6230100000000217f6d068002142f9f5a2b7200000000214efcfa4002142f71a4926900000000213721b0a002142e075edfec0000000021385a173002142bd917b090000000006400ae3420063c8965f96e7e0000000063ef406fb0063c89bcf0db5b0000000063ddc50730063c892d70de6a000000006393e71fd0063c8e1c2eacd50000000027efc8cf30027e9cd2fc81640000000028056c02c0027e9d402d7ac2000000002809597700027e9d3a44e4350000000027f45bd100027e9c23bc24da00000000280b3bc3d0027e9c9c5128780000000027d17450b0027e9cfa37b4420000000027fdb79f20027e9e04b974470000000027c95da2c0027ea266e182260000000027d5a8e4f0027e9e53d15f880000000027f5427590027e9ea5699d340000000063e0cde330063c8a9b2c3af80000000063dd2cd1a0063c8a9abe92480000000063db9d1ba0063c89e2e6fd560000000063c802fa60063c8b53b80a820000000042a58f34d004285cebaacbd700000000427ba8aa9004285c7b27a9b600000000429ce469b004285a275e172b0000000042914cbcd004285e6109b24900000000429bff9cd004285b806169e600000000427632282004285cfcee2c31
def cp88 : ℕ := 0x326ce168c00327e433d5305b00000000322ea837500327e4af1d965900000000324a5bcb100327e32644021a0000000032503705500327e65ae9969a000000003262e900800327e446243e7e0000000032172f33600327e7a21a046f00000000321d84d3400327e75d5d3297000000003220ee97b00327e9f2ce28fe0000000042d303ace0043530a925ac7d0000000042ea8d7960043534088a92070000000042cef6fa800435332c47657b00000000431cfe7bd00435341941ee49000000004326a8a7800435302feb466600000000431e78cb300435337565253c000000002173d567d0021a9a86bcbc3d00000000219c32a960021a952e76b80b00000000215933d460021a996c9773cc00000000216a110ee0021a99dc7e7bdc00000000216e25dc10021a99a4f5b03a000000002190108fe0021a99b6ddc9880000000021707ae3e0021a99f8fd49e90000000021950c17d0021a98e83441c70000000021b5dbfc50021a9b19228a25000000002185728be0021a9bb1dfef2c00000000216d8e1530021a9934d75bc500000000216ec115d0021a966161bf720000000064a3f6c360064fcb4c9365cf000000006492866f20064fcb58bd43c8000000006481024900064fc9c5cc95d70000000064372893c0064fcf316cbe7c000000002831172ff00286509233d216000000002846bdb01002865164bb68c900000000284aa240200286505196c112000000002835a829a002864fa5df7a5a00000000284c88cc8002865034b57873000000002812ce74a00286521cb68ca100000000283eff83900286510040844800000000280aa9b9d0028655e0ace62b000000002816f60d10028651ec1e28120000000028369239f00286528facf006000000006484109c20064fcbd5ef34ca0000000064806dd3c0064fcba381711500000000647edf3ca0064fcb0a072cf300000000646b4a62c0064fcd19122b180000000043126e518004353401e07ec10000000042e8917820043534b7b34b53000000004309bbfa300435305b732ad70000000042fe2075400435341da92467000000004308cec0b0043530b50c520e0000000042e2fd1580043531b4cd928a
def cp89 : ℕ := 0x32bd8cbd400331854527137c00000000327f53fca0033185ce54078400000000329b04dd40033183f4f9f8a60000000032a0f355f0033189766778de0000000032b39d81a0033186715949b1000000003267e37530033189c4f6123a00000000326e3667c0033189312249e8000000003271a1d77003318bf717d87700000000433e95ac10044207c526ac0c00000000435620add004420b4b886b9b00000000433a91146004420b3f6df02c0000000043889e81c004420ce3d0d4da0000000043923f6230044207daf653e300000000438a0cd0e004420ace81da3e0000000021a9981bc0022105546a9cf80000000021d20827c0022102399e2bf500000000218efe72200221052be4897500000000219fe321d00221067f81864c0000000021a3e691a00221043430d4130000000021c5dd0c50022105b07ff2090000000021a64957300221062e5009480000000021cad71b90022104b4079fbc0000000021eba4a8600221069cc1b31d0000000021bb3d20800221077139e3d70000000021a35830a0022104e4e7ee400000000021a4924170022102ea0b3dcc00000000654558368006630ebde55a57000000006533e96c7006630ef67081130000000065226321b006630d23c574910000000064d88d5e70066313054abad3000000002871ad5c00028e0630810a74000000002887470c90028e057ceb908700000000288b23d1c0028e037c501e6200000000287639fe50028e04c1b3060a00000000288d1dd350028e05b1b9bc8000000000285358a670028e064dcfab1500000000287f88a1c0028e051171233d00000000284b39c0f0028e0ac38a241500000000285786b180028e06e3d80e85000000002877205c80028e0739998dfb00000000652570327006630f0a1d25b6000000006521d3e96006630fa27b939900000000652047529006630f44bb806200000000650ca6b4b006630fec11d11d00000000437dfce3b004420ab5cec65e00000000435426cdb004420c3a7d79b700000000437557ecc0044208a90d30ed000000004369b4571004420b7299e9110000000043746687c004420882ced79d00000000434e9ba62004420a4ea3d91e
def cp90 : ℕ := 0x330d5e6330033b28b968ed410000000032cf1de010033b2853a1fd270000000032eada6a80033b27e2180dfc0000000032f0bf11f0033b2c34ab31af0000000033036a02d0033b29473b59970000000032b7b41f30033b2d1aa4f7b50000000032be081400033b2ca83406930000000032c16b6a60033b2e72b0d82f0000000043a8fc8c50044ee0ff8a56e20000000043c0893250044ee4b683f6500000000043a4f63040044ee43c8c2b3b0000000043f305a670044ee623c19ea80000000043fcaa3e10044ee1926a46e30000000043f47b8cb0044ee4f7ccfc290000000021ded32af0022772dbacd38f00000000220743b5e002276fd02f4aa80000000021c431dea0022771c86109600000000021d51bcea0022773bffd85c20000000021d91c720002277118da2fa90000000021fb10d9800227725818a7100000000021db7de3c0022772ec25f6500000000022000773c0022770f0a4785f000000002220dd6930022773dd22ad760000000021f0702ad002277402a6df330000000021d8827f5002277065f1845b0000000021d9c01bb002276ed8e0565c0000000065e4fa7dd006765587da6f810000000065d37f33600676543ccd42df0000000065c20575d0067653f085c3fe000000006578283910067658eb65e3c30000000028b1803e100295bb306cb41e0000000028c72901500295bc4b6447df0000000028caff1c900295b97e895e8a0000000028b6102d700295ba26fd7ab20000000028ccf4bbb00295bb2d3e70b900000000289333e9000295bc50163bee0000000028bf6184a00295baca1cd96e00000000288b0f25100295c00fcb2d250000000028975a7e600295bbfe21d89f0000000028b6fb09f00295bd29dcf90f0000000065c5128260067655d40de4f60000000065c17216d0067655ef6f602a0000000065bfdcf200067654884d2ed60000000065ac45d4e006765654c8e62b0000000043e867b6c0044ee467a727ba0000000043be8fb2e0044ee5b09203ae0000000043dfc04fe0044ee212b4779b0000000043d410eaa0044ee36c0ca5ab0000000043ded7ed00044ee2fe04942a0000000043b906cef0044ee40b947d49
def cp91 : ℕ := 0x335c5901700344ce7b3fa5ea00000000331e10b7000344cd22474c9d000000003339ca3f400344cc523bb43900000000333fae20c00344d08bbe6d5800000000335258cee00344cd95f1908e000000003306a329300344d1731f331700000000330cf32d600344d0839446900000000033105eb3600344d34f37220b000000004412416720045bbcdea6025a000000004429bda430045bbe9340c26f00000000440e41b5d0045bc0ec126e6b00000000445c48df10045bc1cf68ea92000000004465e65b10045bbc5fa03bd100000000445dbff600045bc0ca5ae6c1000000002213704ad0022de0252212d800000000223beceab0022dde951bfcfa0000000021f8d56d50022ddfd9ec192d000000002209bb3880022de151aa239b00000000220dba4600022dde79f27ffe00000000222fae1fe0022ddfa719e9570000000022101ba540022de04a6ff5a9000000002234a9e570022ddedf725c730000000022557ca7b0022de1694c4c070000000022251216b0022de1e23ca37800000000220d23d0d0022dde30917cb900000000220e619630022ddcaa7fcc15000000006682ddb37006899ed5dd35b40000000066716dad6006899eea6eb16c00000000665fe6db6006899d06f0d857000000006615fdb5100689a0902080e10000000028f0accfd0029d72b4caf8680000000029064cca40029d72bdebfea200000000290a1da1a0029d6f4b9ee5690000000028f53ec640029d71eb48fb2400000000290c18d4f0029d71aaebccff0000000028d2630680029d742506d5b30000000028fe8f73e0029d727af043b10000000028ca2beeb0029d75a6b655b90000000028d67ed460029d7282b793d10000000028f623dcf0029d74396d98d4000000006662fc2aa006899fee5ed90100000000665f4bfc4006899e1985d71e00000000665dbed7c006899dae05b9f500000000664a28f2a006899fa172d644000000004451a7b170045bbfaf363c60000000004427cc9cd0045bc096c9d807000000004449039650045bbdbfbe432100000000443d535560045bbf0010f01f000000004448194710045bbe6dd98e8a0000000044224b7040045bbfe3b46a27
def cp92 : ℕ := 0x33aa62f540034e724f0f716800000000336c2c1760034e731cb49e1a000000003387e63750034e72601cdc1900000000338dc7f880034e76558336cb0000000033a07bb630034e747f9c5dff000000003354bc0930034e771e4d27d200000000335b0fd630034e76a92796bf00000000335e6eb670034e77e2e2668c00000000447a61d700046899af055a19000000004491d9f79004689addf68a5e00000000447664a38004689e08e52d2e0000000044c469690004689e9faefe670000000044ce0760000468993f3f75a30000000044c5e24d6004689dd6881fd30000000022478a2b4002344fbe8d771000000000226ff8cd3002344c72e2c6ba00000000222ce77a9002344e7a5c984000000000223dc7b11002344f42f8092a000000002241cfafa002344d857c6f50000000002263b6e2c002344d2225d1e6000000002244250e1002344dda56c2da000000002268c23b0002344e46c996920000000022898b443002344f9ebbf6e3000000002259253450023450a587fc860000000022413101a002344c36a85cd5000000002242720ed002344b18e3db6e00000000671f0f6240069cea2c49714a00000000670d9ed850069cea2eb90f510000000066fc119900069ce7818da9c10000000066b233b4e0069cec6ec77b2600000000292f2674e002a52a5b7de08a000000002944d367b002a52c004c919600000000294899a21002a5273edd3cac000000002933bb83a002a529f629634a00000000294a90fea002a529252a56f1000000002910dcf70002a52bd586c7fc00000000293d00262002a529075b28a60000000029089f229002a52c83d0cc57000000002914fa14e002a52a5e4d70570000000029349d330002a52bd65c0f2b0000000066ff1efe70069ce96d5c993a0000000066fb8b8c60069ceb28c3f4be0000000066f9f40fe0069ce97237d4e50000000066e654edc0069cea42ff42a50000000044b9c30e1004689bdce4717300000000448fe80a5004689cc7322fa50000000044b124ce0004689aa645c2420000000044a575f0f004689c11c0239b0000000044b0391f3004689b2aace75600000000448a7491f004689dc48e3737
def cp93 : ℕ := 0x33f7a4cb800358199fdc695c0000000033b960d9a0035818c94f0a230000000033d526ea3003581989e2ea830000000033db043f0003581cf2c6ca8b0000000033edb888e003581b31d24c610000000033a1f4df7003581d4da686830000000033a85768b003581eb1897c4d0000000033abae6b1003581eef761a700000000044e1574ec004757729288c2a0000000044f8dfe92004757a61b73f1d0000000044dd5f5ed004757c24535a8700000000452b66074004757cf9ba619c0000000045350e1310047578deeb9a7b00000000452cd9596004757b7e74704900000000227aff7320023abdce6ba1b70000000022a3797870023abbec712ae1000000002260682e70023abdf3d6d3960000000022714ba060023abf237adf5b0000000022755310d0023abd555230d000000000229737d890023abca406723e0000000022779e21f0023abc6061ae1800000000229c3d2790023abd08c2c37e0000000022bd07e2c0023abe958610b300000000228c9e2e30023abf25fd79c9000000002274b5eff0023abc371f7930000000002275f51c40023abadefefa550000000067b98f478006b03854cb43540000000067a808acc006b035946990ad0000000067969815e006b0367944576300000000674cb4004006b03aa3d466ca00000000296ce0e37002ace0ecc131ba0000000029829397b002ace34a9e99b60000000029866906d002ace0702f4e5500000000297185471002ace274030e8c000000002988617c8002ace27944348200000000294ea8399002ace482b011ce00000000297acf6b0002ace2347d89ab000000002946738e0002ace653b79f06000000002952c845a002ace368a397b40000000029726c4cb002ace4fdee632800000000679999aaf006b036ed82efdf0000000067960ff19006b039e35bc8ae0000000067946518a006b035bc15d4ae000000006780d5554006b038795904f3000000004520c2821004757a915899c20000000044f6dd917004757a3e7978970000000045182b824004757a4311a21c00000000450c71f18004757a584ce20d000000004517395910047579f9a55ed90000000044f16d2a1004757ba1779cd3
def cp94 : ℕ := 0x34440d73300361c16bdde881000000003405cc32500361c0ee6b10d7000000003421997e800361c298dec9120000000034276c22000361c4a883a17500000000343a1ff8f00361c2d6dfa4020000000033ee5460300361c3f288085f0000000033f4c07e800361c68ce074d20000000033f810bbf00361c5f1aa29cc000000004547383810048256e5b0322500000000455ebcad800482599b7ab85800000000454348380004825ce3cfb52200000000459145fb8004825c979adccf00000000459ae53f70048257623f0843000000004592bc811004825b84c92a2d0000000022adf3ecd002412e2f945a1d0000000022d664742002412b1b5550a9000000002293585bb002412dc9c5f9c10000000022a436b91002412e53c189e60000000022a841393002412ce85ff9890000000022ca2a22c002412cbe2893440000000022aa91972002412ca185aeb40000000022cf25b70002412be8489d080000000022effc571002412ef6a9a5900000000022bf8e282002412ef37b26780000000022a7aa38e002412c92afd34c0000000022a8e601c002412ace0108940000000068526e066006c389a355c774000000006840d46a2006c3847ba2e0ca00000000682f658bd006c38596cb00660000000067e57cdd4006c3892dda063a0000000029aa1127f002b49c5b09d9390000000029bfb1208002b49c5b691b900000000029c384af5002b4994520645d0000000029aea8591002b49c3866a5d80000000029c577763002b49a9512bcf500000000298bc0ce6002b49cf36dc0580000000029b7f4eea002b49c4565447c0000000029838dedf002b49efeeee8e700000000298fed35e002b49d678220690000000029af8d31c002b49e7b4ce4c700000000683261d36006c3855e65f0e000000000682ee0777006c38963c018d400000000682d38545006c38596eeb24c000000006819aa3a7006c3888a88f2de000000004586aca27004825b7930c41600000000455cbc9100048259bdbb4c0000000000457e0b21c0048259d8aac3800000000045724ecc6004825991f982c600000000457d1bce00048259e845404400000000455745ea0004825a59c8183e
def cp95 : ℕ := 0x348faf5b60036b6b971ac517000000003451693c70036b6a79857e1e00000000346d3071e0036b6b610752bf00000000347303fca0036b6d8c7ec3a4000000003485b27720036b6b0cc47e74000000003439f04d50036b6d5da22d2d0000000034404eb670036b6e37901c1e000000003443aa2080036b6f066ae0ef0000000045ac03ddd0048f383c367b000000000045c388f300048f3b057ded3b0000000045a813ab90048f3e3637e6cf0000000045f615d680048f3e77f842c70000000045ffaec270048f38732369050000000045f7838c60048f3c438007700000000022e056d74002479e7cd9679d000000002308c9e4d002479bb95f868e0000000022c5c67f4002479f83e4cce00000000022d69e94d002479f3fc25f9e0000000022daa536b002479d5878ee7e0000000022fc925a1002479db817f7540000000022dcf4dc7002479cf9eb978300000000230183ec6002479b998b24160000000023225ec7b002479f333b2c880000000022f1f09bf002479f3007a5490000000022da0e85b002479d0c7d457f0000000022db548eb002479c98e02ee20000000068e9a4f07006d6dc581917040000000068d80c84d006d6d75492800a0000000068c68d8fe006d6d66417e09400000000687ca99c9006d6da95c48aa40000000029e68e25e002bc571f318b840000000029fc2e000002bc571b68aced000000002a000029a002bc53d452ad0a0000000029eb27809002bc5740bd550a000000002a01f95fc002bc55f7f7909e0000000029c83e217002bc57c2bd152e0000000029f46bc44002bc563fa1dd270000000029c004d0b002bc58fa8c1bcd0000000029cc5c282002bc56601b81f60000000029ec00936002bc5801dfa70b0000000068c99fa8b006d6d8f4bcf2440000000068c6012d9006d6d944549a920000000068c46d391006d6d8060441c20000000068b0da926006d6da677233ae0000000045eb717e40048f3bf3b4415c0000000045c1866110048f3ad85dc3300000000045e2dadfa0048f3bb4e5e3340000000045d71b2560048f3afed46eb70000000045e1e62270048f3b1396d3080000000045bc149af0048f3c1324d8c7
def cp96 : ℕ := 0x34da83fb90037516318773a800000000349c4650600375162bfec03e0000000034b7f66a40037514169c6c510000000034bdde7620037518e89aa4a10000000034d0894570037515efa5009f000000003484bfa240037517488522e400000000348b1db58003751815dbd48900000000348e768d00037518912c079500000000460fceb680049c1c4fe35a820000000046274e3170049c1e5e8380d800000000460bc6d8c0049c1f3ad73b4d000000004659df4640049c225f260b0f0000000046636bd540049c1abdd38c4200000000465b4d7a50049c2035b796810000000023123b9820024e106efae64200000000233ab3a000024e0e4ff0dfe10000000022f7abab00024e11855e8ee60000000023087d9840024e1075d5f19000000000230c8980d0024e0f3cb9282900000000232e755f10024e0f728a31bd00000000230ed84ba0024e0ec0dc1b96000000002333677a50024e0d6344130c0000000023543b7ce0024e101cae157d000000002323cf6f80024e106083c9d900000000230be9efc0024e0dcc26f29800000000230d305930024e0d6512a36a00000000697f3b46c006ea2f1b5a63ad00000000696dbfc53006ea2dd39f813400000000695c3b4ab006ea2c2b3ff57600000000691245ffe006ea2e21b56a22000000002a2265e59002c412152a55c9000000002a380ccac002c412fb7c036d000000002a3be35b5002c410454e5773000000002a2703349002c412b9b3d675000000002a3dc9b23002c40ff8b475ea000000002a041970a002c4132f287bf1000000002a30451b1002c4116c0021540000000029fbe2f9a002c414c5b371a5000000002a083c243002c412688e1bcd000000002a27dbbaa002c4136a281cba00000000695f439dd006ea2d7a0c968c00000000695ba6faf006ea2e0580d52800000000695a24c68006ea2f149964df0000000069466cf74006ea2ca7c873e600000000464f2e3a60049c1e333fbbe90000000046255437c0049c1f506888a40000000046469960f0049c1e2ef0a13400000000463adb2510049c1da9a24c6a000000004645aef620049c1ee469fc0600000000461fd66840049c1efb4a1648
def cp97 : ℕ := 0x35248805b0037ec0882dad660000000034e64eda70037ec1194297da000000003502089480037ec0473ad3a5000000003507e38500037ec360b0c1c000000000351a9d7340037ec261be4f260000000034ceca4070037ec27a0409250000000034d52a8890037ec3940b7a7a0000000034d8828350037ec3f0b04ad50000000046728d1cb004a9014f7fec1700000000468a01763004a901e87238ba00000000466e880b2004a904966fab320000000046bc967d9004a9066c3cc2f80000000046c62c3cd004a8fffef820cf0000000046bdfe60d004a90370434475000000002343a0a820025483b1edd7b500000000236c11d740025480ae41602a00000000232906be8002548379c5cd50000000002339d078c002548157a32fa500000000233de6eed0025481809580ba00000000235fca96a0025480a531f52b00000000234032ed40025480a8bb2a16000000002364cbc5f00254808d1d9cc300000000238598cdd00254825c5b55c10000000023552e9940025482deef324b00000000233d4c4110025480b31be4f300000000233e8a21d002547f2e3b19ae000000006a134d00b006fd850d7351f6000000006a01ce7e9006fd835ffc3fd30000000069f051a71006fd82b6b16b4f0000000069a66a92e006fd8685b8fb27000000002a5da3a4b002cbce834fe8a1000000002a7346bca002cbcee95f9975000000002a771d8b2002cbcc3d027096000000002a62421e1002cbcf4d7b3a49000000002a79066ea002cbcc429927dd000000002a3f5b44b002cbd0275110b4000000002a6b7b249002cbccd84d26bb000000002a3716edf002cbcfec3ad364000000002a437d1ab002cbcf3dd5e44a000000002a631cce3002cbd04664b4500000000069f352462006fd830231b68b0000000069efc7fbd006fd85f5c9c9a00000000069ee325f7006fd8479f3599a0000000069da8b17d006fd8437eb1e7a0000000046b1ea126004a902daf968ed0000000046880dbf0004a903aa263f530000000046a95183b004a9025d6c032a00000000469da109c004a903a2c098e60000000046a86311b004a9028bbf512e0000000046828a48b004a90298ce62c1
def cp98 : ℕ := 0x356dcaa6a003886c1cc0ce8800000000352f983d9003886d9116eec400000000354b4c447003886bfea852660000000035512b872003886faa817fdf000000003563da3e1003886d31afb6a600000000351816778003886f538a55a400000000351e7929a0038870be7494a0000000003521cd1160038870927077770000000046d4463a8004b5e78634e0420000000046ebb84b1004b5e7d3db59e70000000046d03a557004b5e9e59080bb00000000471e45b6d004b5eb58834bad000000004727e4abf004b5e620cc43b200000000471fae629004b5e874305daf0000000023747c3ff0025af6ade8e80100000000239cf3bec0025af47fa31760000000002359e08ae0025af639d377de00000000236ab0cfc0025af4f2966ac500000000236ebca630025af3b51f4b65000000002390a1f060025af312f567b00000000023710a65a0025af316715f6e0000000023959cdf20025af2256c2a800000000023b6743120025af54ff3b25000000000238608ab20025af5a74f741700000000236e2997e0025af3e9b21c7200000000236f63f790025af1ee434612000000006aa5ddc8700710ddbba5dd49000000006a945f23600710dc0a096659000000006a82ddd3600710dac8b95824000000006a38f6e1200710de9eb80c2c000000002a984e8b3002d38cfb2342b8000000002aade5891002d38bc9f1e11b000000002ab1b6688002d38854bf0c05000000002a9cdf4c0002d38bf4d31ab1000000002ab3a808f002d389808fc4e1000000002a79fdb48002d38d82a4e783000000002aa61a6bb002d389c834a1e0000000002a71ad341002d38bac1aad1d000000002a7e1c781002d38c3089d6e0000000002a9dbe025002d38d766b8b28000000006a85e11e200710db704b242c000000006a825367b00710ddf0244b46000000006a80c3c4b00710dd3b986ea3000000006a6d1955d00710dc9118c9dd000000004713a04c2004b5e8b00bd9b60000000046e9c51b3004b5e9a7b32ac800000000470b00faa004b5e75093b3df0000000046ff5264f004b5e8d4b20d9000000000470a1a551004b5e883bfa7d80000000046e43e846004b5e82c5c3a2d
def cp99 : ℕ := 0x35b660efa003921acf04403e00000000357821359003921a7c838a3d000000003593d8e3f00392196648d884000000003599b95db003921d3a8a29860000000035ac6728c003921aa30d2382000000003560a597a003921d10375aba000000003566fe7b2003921d2dad621c00000000356a64885003921f6d30fa0e000000004734fd500004c2ce25b3ca4400000000474c7ea1d004c2d07a645ea4000000004730f88e3004c2d177d3708c00000000477f01110004c2d286464e030000000047889ccda004c2cce335c09800000000478071cc0004c2d0b915fedc0000000023a4dea87002616ae8c00a260000000023cd4eda30026167c0baa02900000000238a3ce280026169a635864900000000239b112d70026168e64fc0df00000000239f1fcc2002616807b1b5400000000023c1008420026166c7cddb710000000023a1704ce0026167c95ae4a10000000023c5f59ed00261651432742f0000000023e6cee28002616881ae5ab90000000023b66343b0026168d4d8b8e500000000239e8a6010026167eb558bb000000000239fc5d5e002616615942ca5000000006b36f0ed40072437bc5730df000000006b257af79007243732836c88000000006b1400bf20072436e12d7385000000006aca1786b007243a6a7595ff000000002ad253750002db4a36bf6a5f000000002ae7f38d0002db4a3b3c76b0000000002aebba1f9002db4566636ec0000000002ad6f2241002db4b0d921cdb000000002aedb8f0d002db4853838fbc000000002ab403e1a002db4ae9702660000000002ae023cb3002db479d447e91000000002aabb76bd002db499d035cc7000000002ab82ef08002db4b3b4f92f3000000002ad7c9eb1002db4ba20115da000000006b17068740072437df3b9af8000000006b1365a3e0072437d0ba859e000000006b11da9340072437b70db3c3000000006afe3d6c40072438d379d29200000000477460a87004c2d08ae3919200000000474a7b9a2004c2d0324476c900000000476bae49a004c2cca1348e2400000000476017643004c2d14ea22de400000000476ae2ba5004c2d1716c84ae000000004744ff7ff004c2d01c125dda
def cp100 : ℕ := 0x35fe2cefc0039bc89ed25a100000000035bff35500039bc91d9aa4560000000035dbb19f70039bc8ec5cd5bf0000000035e1878720039bcb52d9ee000000000035f4377d20039bc9082217160000000035a87c2da0039bcc4c4d57860000000035aed14120039bcbe688b2460000000035b2399660039bce75a0beb3000000004794c163b004cfb727492a960000000047ac3f59d004cfb90996ea56000000004790c536a004cfbba59c3d920000000047dec09e2004cfbaee69a68a0000000047e860d5e004cfb5e372e5c00000000047e030857004cfb903e3c2f20000000023d4b3a2a00267dda81591ae0000000023fd337cd00267dc9ae09b960000000023ba1c28300267ddc81a953c0000000023caf25e200267dd49d250140000000023cef8e6e00267db56d815850000000023f0e7d3b00267dbfe15a1530000000023d15431000267dc88f5b9280000000023f5daf7900267da07822a0a000000002416bd7bb00267deb60b32a50000000023e647dcf00267ddaf047a3a0000000023ce6b6c700267dc4c0f82160000000023cfa19fa00267d9c0d4c627000000006bc692dc00073794b1d5aa70000000006bb52027f007379497af1653000000006ba3a47b7007379412bc25a5000000006b59c06e300737984ffbbb52000000002b0bcadf2002e3097604be93000000002b2167d45002e3090f064519000000002b2530d66002e3048de0c24f000000002b1065936002e309c12eef3a000000002b2729ee9002e306b63c4e71000000002aed80fed002e30aed877ec3000000002b199d2fc002e30720e367cf000000002ae52c07e002e3087a8b8cca000000002af1a1efd002e309e1074f4b000000002b1138bb9002e309b7e7db6d000000006ba6a91d60073794eb1fb196000000006ba308be40073794eeaac95c000000006ba17adc2007379470749256000000006b8deb35d007379761fd94720000000047d420034004cfb8eaaf8b6e0000000047aa3c38e004cfb8bd30509d0000000047cb77fb8004cfb667b6e7800000000047bfde5ac004cfbab4c835f50000000047ca9f58b004cfb9722b5d270000000047a4c6028004cfb975b24b13
def cp101 : ℕ := 0x364548565003a57845bef4860000000036070defe003a578aa006144000000003622cd561003a578a14c85d2000000003628a294a003a57af005cdf400000000363b544a7003a578e14d77b00000000035ef92348003a57b381810300000000035f5e8e97003a57b0b8d692d0000000035f95b199003a57ef0cd2fb50000000047f390ff7004dca16bf272bb00000000480b10f3a004dca3914ae58b0000000047ef92a8d004dca59d71b40300000000483d946a6004dca5c5b873400000000048472d5c1004dc9fb9cb5ecc00000000483efa508004dca27c9eebfd0000000024041f8330026e53576de1b200000000242c9a8a30026e51a146701f0000000023e984f8d0026e530d5b754b0000000023fa58b2b0026e52387298400000000023fe6b20c0026e51e5af230600000000242051c290026e516a68ede9000000002400b957e0026e514dafb5930000000024253b7280026e4e2a54d45d00000000244620b6b0026e533938d970000000002415ad2230026e527802a5660000000023fdd0e420026e511bf530d20000000023ff088f40026e4ec302206f000000006c54ce2ae0074af4a1b26832000000006c434f5dd0074af2dc24309d000000006c31d2ff90074af240ec4947000000006be8002a90074af8d80ee83c000000002b44aba2c002eac8eb704756000000002b5a4ad1c002eac8d2a8e19f000000002b5e1c5f8002eac57b00dc6d000000002b49459ce002eac91d74c432000000002b600db7a002eac6945e2765000000002b2660f76002eaca45a0d691000000002b52812e1002eac7076e21fd000000002b1e13047002eac8c7079e3e000000002b2a83ba6002eac97c306af1000000002b4a11a61002eac81b9dd79c000000006c34da8ad0074af37dd704b6000000006c313d33e0074af3ecdae0dd000000006c2fb08480074af39a062f38000000006c1c286fa0074af79219b587000000004832e798e004dca216a117bf0000000048090c362004dca30cfb516800000000482a463a2004dca07ce7d66400000000481ead793004dca4e5d5db3d00000000482973577004dca44f15c35600000000480395d91004dca3c161ec34
def cp102 : ℕ := 0x368bb0808003af292d1ef84200000000364d76678003af2999b3f6970000000036693468b003af29617877ac00000000366f0308c003af2ac85bddd4000000003681b3f5c003af289f1ed139000000003635f4e55003af2b6008c6f500000000363c51adf003af2c07ce342800000000363fc4a3e003af300a7c916a00000000485169818004e98c3b993835000000004868f16f1004e98f78503baa00000000484d72108004e9916027418800000000489b6b8d1004e99065d794930000000048a50c793004e98b72bfa20200000000489cd87f0004e98e1571b61d0000000024330dc4b00274c905ca323f00000000245b8503400274c6c81869530000000024187399f00274c8c9ba27110000000024294832200274c8122241e200000000242d568dd00274c730dd1d7500000000244f44d8800274c7c1d275bf00000000242fa42c100274c683ddcaba0000000024542c12f00274c42c87c91d00000000247511f9e00274c951bdd042000000002444993f600274c7dc5d34a100000000242cc51c600274c79d4dfeec00000000242df2f7600274c3e9dc72ba000000006ce1966e50075e55535b6cb2000000006cd0149b90075e532509f47e000000006cbea33190075e540b661538000000006c74cf4ae0075e5a7e4e2bb1000000002b7cf9a74002f288e9df41fd000000002b929f9bc002f289be8e2f63000000002b96681a6002f2852869782a000000002b8192ed7002f28905953763000000002b9861bd6002f287645501e3000000002b5eb1f79002f28aab6a0f64000000002b8ad6964002f2880b25e78b000000002b5666c1e002f2898ea23f75000000002b62d48fd002f289ddcd594c000000002b82639ea002f288a458ef99000000006cc1a565d0075e548d27bf37000000006cbe05a3b0075e54a6ed0561000000006cbc797040075e54620fd46b000000006ca8f90c90075e596bf50916000000004890c680c004e98dc72fe007000000004866f3af8004e98fecb8363300000000488825a3e004e98c3e2d846600000000487c8a08f004e99043f4f2390000000048874d7b4004e98f59641d7d000000004861662e0004e98d72aaf7c3
def cp103 : ℕ := 0x36d16fe92003b8db54f5bdc30000000036932c0dc003b8da6411f5530000000036aef0c81003b8db1daf928e0000000036b4bd310003b8dc364e8a310000000036c77672a003b8db36cff2e700000000367bb285f003b8dd4a66cbda00000000368207606003b8dcd65eb58700000000368583b78003b8e2288d97690000000048ae605cc004f6789d4531eb0000000048c5eb26b004f67c400185250000000048aa6ecab004f67e92170f7c0000000048f863202004f67ce0af3d480000000049020d6be004f6793e74f80b0000000048f9d3264004f67afea6dfa70000000024618a70a0027b3f629d526100000000248a05b930027b3db4f47e5d000000002446f4c1f0027b3fc8cba79d000000002457c7ae40027b3ed398e5df00000000245bd4e270027b3dcb42e53400000000247dc006a0027b3de990c65000000000245e20aa20027b3cd9b3309c000000002482aa9df0027b3acc7a7e850000000024a38ef290027b3fbb37a09e00000000247315f6e0027b3e39337c9c00000000245b4138d0027b3de695f72100000000245c6b1300027b39a3300e4c000000006d6d124ad00771b938c609ea000000006d5b8f9b300771b6efecd040000000006d4a12f7c00771b6468c861f000000006d004922a00771be1de97b3d000000002bb4c65f7002fa4ab1e2623e000000002bca63940002fa4a4ed481b4000000002bce3705c002fa473eb2d00a000000002bb95737b002fa499fab68f2000000002bd028a43002fa485d75ad8c000000002b967b8ca002fa4c03932be5000000002bc29b052002fa48ac42342c000000002b8e374f2002fa4be10e90fc000000002b9aa4185002fa4c0a7f1829000000002bba2b322002fa49b53b07d6000000006d4d226f100771b89f5c899d000000006d497dd3000771b80d2ea86e000000006d47e93ec00771b69a607f84000000006d34747f900771bd463d29f70000000048edbf7df004f67a744b5bf50000000048c3f33b0004f67d83469b5d0000000048e521bcf004f6795b207c8a0000000048d987d3c004f67d9d109dde0000000048e44407b004f67bafe6b78a0000000048be5daf1004f679ed7f1242
def cp104 : ℕ := 0x371686c57003c28f3f785ad80000000036d83a800003c28d2084fcce0000000036f3f72f2003c28cba1182150000000036f9c390b003c28dcfe73b2a00000000370c8ef1b003c28f5c1587be0000000036c0b798a003c28eb74ac4f00000000036c71c65f003c2907dc1a08b0000000036ca925ef003c294ec059df300000000490a71ca50050366ac336f7f00000000492205732005036b8c55423a00000000490689441005036de833f5ef000000004954702de005036a519275d000000000495e1d5c300503671837cc42000000004955e348e0050368dc96b65700000000248f8ca1b00281b57fd719ce0000000024b80a18d00281b420769cd4000000002474fa6b300281b6611320d4000000002485d4f2100281b67df1388d000000002489def0800281b502f6d1250000000024abcfc0800281b5ec07135f00000000248c2a6e500281b404cbfc0b0000000024b0b26e500281b1b309c0d40000000024d19ab4400281b731de3fff0000000024a12724700281b670ca159b000000002489426ba00281b3df6edbca00000000248a7b6ac00281b1bee0bd47000000006df72e23d007851e8a8ae492000000006de5b5969007851db17ae970000000006dd42fc76007851bbca7d410000000006d8a5dd2b00785226e6ffdff000000002bec0db43003020e14bbf311000000002c01a315c003020c9a052c57000000002c0572c27003020905222038000000002bf09539b003020bb5c35bc4000000002c076182b0030209bafbcb2c000000002bcdba0c4003020e2798fa52000000002bf9e43e9003020c5512f29f000000002bc569ff4003020c5d6e6229000000002bd1df470003020dbbf24ccb000000002bf16f7aa003020cac6e9d9c000000006dd73e5e1007851df6c31fc8000000006dd3ab57a007851fd9d72849000000006dd1fe10b007851af06c37f8000000006dbe898e10078521a6172008000000004949d39a10050368df6695b700000000492002a7f005036b4c4fad580000000049412f1d00050366da04cd4500000000493598a20005036b943403d40000000049405b342005036a8dc755a600000000491a781f500503693f673643
def cp105 : ℕ := 0x375ae492a003cc41d954e74e00000000371caa932003cc425454714f00000000373859071003cc3fe840a1bc00000000373e295b5003cc418cb965d1000000003750ef936003cc425ee4ddd3000000003705259c4003cc439f91ab2b00000000370b84b04003cc4494250f8700000000370efb097003cc4911d1e8e30000000049659c8f100510554085de5f00000000497d3f168005105c39d39dc6000000004961c06e3005105e3d8d86ee0000000049afa411b005105a2e90b83f0000000049b94eff30051056a1587f730000000049b1174cd0051058bf40a6cd0000000024bd279f5002882d936ad6c30000000024e5a7c9b002882c975fe3ff0000000024a28ef81002882d8c6be3660000000024b3725f1002882eeb13b1800000000024b77a804002882d2b8e8ae70000000024d968297002882da4b9b8730000000024b9c389c002882bd6ac72820000000024de4e7150028829eaf59d6c0000000024ff33667002882ef5c3c8010000000024cec4317002882ecff137fa0000000024b6d8ab7002882b46ecb1d20000000024b810c940028829063a8cd5000000006e7ff5c6500798857420d545000000006e6e886e300798863517cb4a000000006e5cf5def00798826e53291d000000006e13325e0007988b2f8517e6000000002c22bb60c00309cfa3663cb9000000002c3857fde00309cf2b7c5ba5000000002c3c27d4700309cb9f082ffb000000002c2757ce100309d03949d6ce000000002c3e1d66100309cd4c831f38000000002c046e41f00309d0a14e8d28000000002c30a475400309d083445b59000000002bfc243c600309cfb2c9a795000000002c08945c500309d055d572da000000002c282aba600309d026272043000000006e600a2ee007988578e69279000000006e5c7443a0079886f309ed5a000000006e5ad3ee70079883e10dd720000000006e47541080079888fa128a9f0000000049a4fe5e300510576f7b6f0b00000000497b3dfd6005105c3a2f00b500000000499c647780051056ed9da0db000000004990cc814005105b7144296e00000000499b88cf90051059855aee7c000000004975b04d90051059b929b90d
def cp106 : ℕ := 0x379eadc6a003d5f80c6c1cea000000003760621bc003d5f6024d6ccb00000000377c17d05003d5f49ea1bbc3000000003781e709c003d5f61bf81617000000003794a865f003d5f63affa104000000003748e159f003d5f7e776110900000000374f3e1a7003d5f8852d4b3c000000003752bd3a5003d5fe4635c4fb0000000049bff46460051d46cae2376f0000000049d78b4700051d4c1962d66b0000000049bc0c3b70051d4e107e0a8c000000004a09f676d0051d4af235346b000000004a13a36cb0051d47adbe390a000000004a0b6e06c0051d4a227597f80000000024ea51bc70028ea618420911000000002512cbbe40028ea43814a1e00000000024cfaffa90028ea4c14f0b710000000024e09a7100028ea722ec2dc70000000024e4a71640028ea6088903ac0000000025068a1c30028ea4fca14d570000000024e6ef88c0028ea4a01482f900000000250b8304d0028ea3ef421eb400000000252c5a51c0028ea7050bd5b60000000024fbeb7410028ea6e8f426fc0000000024e4015000028ea3952142130000000024e5411500028ea26af80835000000006f0773bfd007abeef0599abe000000006ef601dad007abef0ad2f928000000006ee476fb5007abec5bd99f42000000006e9aa73b2007abf36025eaab000000002c58ef1e20031193a0438316000000002c6e86f090031192768aa21c000000002c7259268003118f43b63494000000002c5d84bd100311933d0de614000000002c74542450031191b7e86c32000000002c3aa05a900311946088dd58000000002c66d3d110031193e093fd85000000002c325bdba00311943e67dcc5000000002c3ec2e1200311939453d104000000002c5e58d22003119353d8e921000000006ee78f209007abeff3e22df3000000006ee3e6806007abeec02cec40000000006ee249258007abec1e4582e2000000006eced50aa007abf2e4d780be0000000049ff5a05e0051d4985c976a60000000049d58dd910051d4ca17ae8910000000049f6ad5710051d4651e433840000000049eb1e6ba0051d4c2424cdc40000000049f5e35e30051d4b74858fd60000000049cffcd140051d49a5592d7e
def cp107 : ℕ := 0x37e1cd89d003dfae2179a4750000000037a3845c1003dfac7255a56d0000000037bf31073003dfa9c16e99660000000037c5081a8003dfac6200bf3f0000000037d7cd1fb003dfad0a48672900000000378bfe9d3003dfad9eb299c20000000037925f9fd003dfaedc117310000000003795cbb1e003dfb1d89256c8000000004a196cdfe0052a3886a68b61000000004a31110940052a3fc09667b3000000004a15840b20052a3fb5e24c95000000004a6362de70052a3aef538bb1000000004a6d26eea0052a3b02608640000000004a64f654d0052a3e260a1bb00000000025171626f002952025fe6a9500000000253f8a40a002951d69fb52f70000000024fc6a46e002951d57c484be00000000250d55b01002951fdc67798f000000002511686e0002951fa37110990000000025334af4f002951e855bf3fa000000002513b11a7002951e44c72c9f0000000025383db92002951c924c3c7f0000000025591888c00295202bba9f61000000002528a525b002951f6798f814000000002510bbb0e002951c2fd9155e0000000025120621d002951c8daa96ed000000006f8db897a007bf5be14819b3000000006f7c39757007bf5a0ed372e2000000006f6aadb3b007bf573fb25677000000006f20e2556007bf5ee50f8a3e000000002c8e9f48d003195815c039ad000000002ca43aef50031957780247e8000000002ca80975c0031953bd66c2da000000002c93340c700319579258ab55000000002caa08df40031956d5609ce9000000002c7052a980031959246b0c5d000000002c9c81e220031958063723be000000002c680f26f00319592815fd95000000002c747274f0031957f1f9602c000000002c940b55100319581d4952c1000000006f6dcc270007bf5bc02c3e37000000006f6a2cbf8007bf5be659da39000000006f688c769007bf58d45664ac000000006f54fcb91007bf5b9a00f02e000000004a58d59490052a3bb5c2e717000000004a2f148940052a406bba6618000000004a50332c30052a39fbe9bdb2000000004a448fb6e0052a3cd474c9ed000000004a4f5d8a90052a3d6f4dcb61000000004a29778ab0052a3bb3b3cd1b
def cp108 : ℕ := 0x382447d99003e9646152671d0000000037e5fb06e003e9622a52b803000000003801b3013003e96121da732700000000380785556003e96310818f7200000000381a4accf003e963c82975540000000037ce768f8003e96387c4790f0000000037d4d9689003e965085880910000000037d849c6a003e968a5e4d3a2000000004a721ac15005372d1bcb1d87000000004a89b2936005373288daac9d000000004a6e245d100537324d14f812000000004abc15dee0053730444cec86000000004ac5c4ccd005372d415d50f5000000004abd93653005373044c7649e0000000025436516c0029b9944cecbdd00000000256be27700029b97e5926396000000002528c57930029b984092d1ef000000002539a90730029b99a076b1eb00000000253db5d830029b9888c3af0e00000000255f973430029b973f4759e500000000253ffbd330029b96c6b2dc3300000000256494acb0029b96dcd5a432000000002585600c80029b9833c6ecb9000000002554fd5d30029b99e1c1a08000000000253d139eb0029b96a03aa79600000000253e5b1fe0029b968f6af2db000000007012b51bf007d2c98889c6700000000070012ed32007d2c6ad5c3dd3000000006fefa47cc007d2c4137d23d7000000006fa5d756d007d2cb72c93c35000000002cc3c7f8a003211c38071612000000002cd96cc98003211cf019d3e8000000002cdd36fcf003211892f20b2b000000002cc8643c9003211ccb617a38000000002cdf3d46e003211caca8f222000000002ca581802003211e2b051215000000002cd1b0046003211cf511a881000000002c9d3c315003211dece32577000000002ca9a661c003211db87c0b58000000002cc93e689003211dc399176b000000006ff2be691007d2c7e916e02c000000006fef24358007d2c8d081f5e5000000006fed805c4007d2c53ad44775000000006fd9fcc7d007d2c9c7bf46c9000000004ab17a1e4005372eeca8b625000000004a87b94710053733a84641b8000000004aa8dc551005372ddf219794000000004a9d30b0f005372f86385e46000000004aa8032560053730d03c9c8e000000004a821c31f005372ef1a6da0a
def cp109 : ℕ := 0x38662f956003f31ccd117b29000000003827e7cf3003f31b5334334500000000384399d7d003f3196a8791b900000000384968349003f31ac1ca5db100000000385c2b33b003f31b1e7598630000000038105bf7d003f31b99c2cf8a000000003816bbb75003f31ca4a52cc900000000381a29928003f31fe456beb7000000004ac9f141f0054421a79e7bad000000004ae188a94005442700ec26f4000000004ac5ff9bd0054427896df9dc000000004b13f13260054425836957f0000000004b1da36b10054423000cc772000000004b1577c1d0054426d85d356600000000256f527e3002a213d9d292b1000000002597d00fb002a212830cc84d000000002554b2171002a212b835dd13000000002565918c8002a2137df4c1e7000000002569a134a002a212d3974ce800000000258b8bc43002a212e2c03dbf00000000256be98b5002a211685f8df700000000259080693002a21132cb6e3e0000000025b152acb002a2139143b89c000000002580ebac2002a21499cef268000000002568ff0f7002a210ec6861d700000000256a4b5f4002a21191c4639600000000709676179007e6383a99b1fb000000007084f883e007e636a489f20600000000707377418007e635636ee561000000007029a0095007e63b4b3967e3000000002cf88583b00328e38e26a1ea000000002d0e1d9e000328e269dae462000000002d11f717300328e04b2bd752000000002cfd1a8f700328e311a494bd000000002d13f2d0a00328e2d6f0db4f000000002cda391f000328e4a52a88c0000000002d066466000328e2f3ecd772000000002cd1f57a900328e4a4b46c77000000002cde5cd1e00328e4045e49ab000000002cfdee7be00328e31fdf0d470000000070768b8d3007e63866d44ab3000000007072e6eb0007e637c31ac52c0000000070715003c007e63614fe90f600000000705dc36a5007e6394ede5070000000004b095245e0054423b342e13e000000004adf96c1a00544293748f418000000004b00c49cc005442508b7afab000000004af50a1c800544247ddc77ca000000004affd67670054424e20e0673000000004ad9f7af100544243a9dee07
def cp110 : ℕ := 0x38a77e937003fcd67858ab6e0000000038692a838003fcd32a42aa60000000003884e2f25003fcd23576b4ed00000000388aadaca003fcd303620dbf00000000389d7a2ef003fcd4cb287a06000000003851a3e71003fcd4394f35cd000000003857f7580003fcd36e843bbc00000000385b684c1003fcd723fcb13f000000004b20ff91000551185fb14ea2000000004b388fa05005511ca0a94b84000000004b1d06c93005511d32fbd72c000000004b6af99d6005511b5851cb8c000000004b74b2c450055119ddfa8934000000004b6c7513c005511b08c9ef3600000000259acdd4e002a88d72770dd60000000025c3588d4002a88e118a6363000000002580348b6002a88d60cf2e9300000000259112ae4002a88df416df5e0000000025952685b002a88de98dbd0e0000000025b70e9ff002a88d9ac52cd1000000002597735a6002a88d27e857bd0000000025bc02628002a88bc92a49ba0000000025dcdd59b002a88f73e7556c0000000025ac69563002a88e8ac161a500000000259487953002a88c7f285df0000000002595d0aca002a88ca64e95c700000000711908501007f9a9d1e99b8000000000710781091007f9a6c9ccf13d0000000070f5fe3a5007f9a54dcc0e560000000070ac2fdc8007f9ac88ea1a35000000002d2cbc17700330aa025d9b2b000000002d425ae9900330a9de9bc6cf000000002d462cd5300330a69f286a8b000000002d3159eba00330aad4cf4eba000000002d4824dfe00330a89eb41a57000000002d0e7265400330ab8115788a000000002d3a9d81100330a9c759c4ef000000002d06334de00330ac2fe819e6000000002d128f75600330a9e28e5686000000002d322224b00330a923e1d1cd0000000070f9227a8007f9aab1a7e13b0000000070f57186f007f9a839acb5c20000000070f3d8302007f9a62da4b81f0000000070e04b3e6007f9a95973662c000000004b6063d80005511ae6afd1ff000000004b369b6a0005511e7ead9e53000000004b57c7cae005511a1805c997000000004b4c1587e005511ac7328091000000004b56dae78005511a21000e40000000004b30fff3b005511a0cd6ec8e
def cp111 : ℕ := 0x38e830b310040690415c04f00000000038a9de13f004068d28911e8c0000000038c598da9004068c8ef6ac5a0000000038cb62687004068d316507a90000000038de2bd39004068e81f3b6c500000000389251898004068d519d1a1c000000003898b27e2004068e90871fdf00000000389c12b62004068fc5187722000000004b774721a0055e10cb4d6c8b000000004b8ecf6e50055e13e2f3aaa5000000004b73391c60055e126b931456000000004bc13d7450055e1334e841c4000000004bcafe0f70055e12d89ebcf5000000004bc2c16b40055e142c1e15220000000025c5f71c2002af0a7b55f6780000000025ee78cc2002af09c179ed1f0000000025ab50eb6002af087a9948250000000025bc3b62c002af0ae68220b70000000025c047705002af09b143997e0000000025e23757c002af0a8e9cec5a0000000025c290f5b002af086e8c6b6a0000000025e72516d002af07d7019ea1000000002607f138a002af09459392d10000000025d793f2d002af0bc789d5980000000025bfa7b65002af082699cf1a0000000025c0eeaea002af07fc682b8800000000719a6426c0080d1c1e9ac4c0000000007188e26150080d19e8d15ed50000000071777a4d70080d1c73a4141200000000712d8bc5d0080d1ed86907ba000000002d6082e7e00338729b519a7a000000002d761ca810033871b609398c000000002d79f5f2f003386f8da19681000000002d65204cb00338735ce60585000000002d7be5e3300338705737a3d2000000002d423322900338732fc26565000000002d6e5d97700338715b5dae35000000002d39ec54c0033872b54f3fd9000000002d46514d70033871bb5e1253000000002d65e28c60033870c491c5bd00000000717a823c90080d1d92f91f0c000000007176de51b0080d1d127ad6a4000000007175407c60080d1a59f62635000000007161ab90b0080d1c540f237c000000004bb6a6f0c0055e12a5d1937e000000004b8cd9b930055e15877b59ae000000004bae0f8ae0055e128c09f3d4000000004ba255b2f0055e121613ba1c000000004bad27f890055e1360635180000000004b873ebb00055e1123ab52c5
def cp112 : ℕ := 0x39284d7b2004104a786337470000000038e9faaba00410475894b139000000003905b6d360041046f7287c2d00000000390b81fb20041047d5dfedd100000000391e5481a004104a88014a420000000038d2764730041048bebb267c0000000038d8ceee80041048baeea8d30000000038dc334cb004104a8f66b184000000004bcccb5970056b0a5f601437000000004be4492eb0056b0be2efa2b7000000004bc8b8b630056b0b503a9cea000000004c16c3eb20056b0d1d0ad5a0000000004c207860c0056b0aed98b001000000004c18446f10056b0d91e4441a0000000025f0b2525002b58638a9eb4400000000261939971002b58658492fac0000000025d618ac2002b586219dfa0a0000000025e6fa9ff002b587426530610000000025eb07566002b5862506c0de00000000260cf3411002b58668027d0b0000000025ed5525e002b5858c0f36a7000000002611e687b002b5848882471c000000002632ac1f2002b584f63fc38500000000260251115002b587cf33c1f30000000025ea6d1f3002b5857266ef810000000025ebae2f3002b58460a6a79300000000721aa0ce9008209106c37d2d0000000072092802900820902b75b8570000000071f7b46990082090f996cceb0000000071add0be9008209503421b24000000002d93cdcb8003403ae2d6b43d000000002da968ca2003403a2d481d83000000002dad3f1fa00340378efd703b000000002d9868ebe003403b4d71fbad000000002daf380560034039b75f4c14000000002d757c7e6003403b3af274f0000000002da1a863600340399eba69fa000000002d6d37b27003403b0acd32e0000000002d79a2f89003403b094e5d2c000000002d9937c60003403a9d5c24e10000000071fac3c250082093371e5dc30000000071f723702008209342eff3150000000071f57ca6c008208f2e749f0a0000000071e1ea2010082091868f2db1000000004c0c25f460056b0b714197ca000000004be2575470056b0e194f3fa1000000004c039190b0056b0bcbdd8609000000004bf7dd5630056b0c3239d5d7000000004c029db310056b0ac33b2c45000000004bdcc41680056b0ae32ebe03
def cp113 : ℕ := 0x3967e3bbc0041a071cc1b08400000000392991e160041a042160693f000000003945443350041a0240dd580f00000000394b134620041a03b728aa1600000000395ddf8cc0041a0573a75c0700000000391203f550041a04139c385d000000003918676e40041a05b7bed04d00000000391bc2b4a0041a062645e418000000004c21885a5005780428bbcf2f000000004c390c9f60057806aa551aca000000004c1d7bad40057806040b8352000000004c6b8709a0057807d4f24efe000000004c753abd90057805869ea3f7000000004c6d084d6005780868c3047100000000261b18d1a002bc045658ae0a00000000264398fe8002bc0361718ad90000000026007ddc1002bc040cc1cefd0000000026115f804002bc051f8345330000000026156c8a4002bc041198e60900000000263754228002bc03a948d6ac000000002617b3f6a002bc027d5f37e000000000263c42b66002bc0111f0950600000000265d069a5002bc013dbf0ad500000000262cb20b7002bc05134c677d000000002614ce7d3002bc02c76327d90000000026160d126002bc0154c0f3d8000000007299c8c9400834099d3f7b37000000007288431710083406c7404e72000000007276d9da300834092f4707bf00000000722cf5010008340d07a99349000000002dc6aa2340034804a6148faf000000002ddc3b191003480268fbffce000000002de01ca290034801836a93fa000000002dcb477e2003480569199862000000002de214bec00348038a0dcb69000000002da858f8c00348050536a501000000002dd48229f0034802fe4ca102000000002da014bbf0034804ea225c33000000002dac77ae80034803a1a22648000000002dcc1512a0034804868614f1000000007279e7b11008340b305de8e100000000727646fb0008340b2b662c54000000007274a52780083407d889135500000000726106e7f008340867233c27000000004c60e9f1e00578064c566ccd000000004c3719ba60057808b3bbc4c5000000004c58558bc0057806a858bcba000000004c4c9b8d000578062b41dbd0000000004c576325d0057805d7d7596f000000004c3182d0b0057804efec4126
def cp114 : ℕ := 0x39a6e137400423c35d93b1e20000000039688b6bb00423bfc7b218fc0000000039843f14700423be1b2bc35a00000000398a0d04a00423bf648a2e2a00000000399cd727700423c0cb63aa1e0000000039510af7000423c1cf86ca1700000000395767b3200423c26a553e9900000000395ac30c200423c2da3644c7000000004c75895e800584ffd8d63644000000004c8d0f22f005850296d52fa6000000004c7176eef0058500cf4efdff000000004cbf85ef300585032f6a6b7a000000004cc934068005850003433d9a000000004cc0fc33a005850212c9a6fa0000000026450f943002c280ac50ff5a00000000266d98da1002c281203c8e1a00000000262a79720002c281203cb41700000000263b61adf002c2833afb2ebf00000000263f6a828002c28185f265ae00000000266159e26002c282512b3810000000002641adeba002c27f51aea25e00000000266643ddd002c27f033e26f00000000026870712d002c27f14706b21000000002656aa34a002c2819ff6489a00000000263ed1cc5002c2810e613c9b00000000264008c97002c27e6dd9ec4b000000007317c4258008478231280f1c00000000730639c46008477ea1b9ba070000000072f4d0ddf00847811676d2e30000000072aaf6d1e00847869b1917f1000000002df9071820034fcd4f7b0bcc000000002e0ea14850034fcc7f6ec8ad000000002e1287b4b0034fcc5a38823d000000002dfdaa46a0034fcef8c65cb2000000002e1475de80034fccd7bb4ac4000000002ddab89f90034fce17ed3786000000002e06f0aa20034fce5d4efce8000000002dd2792f30034fceb8f04700000000002dded7d350034fccc808ee0b000000002dfe7b1340034fce94984c520000000072f7ec2e400847852d1a7bf90000000072f43eda9008478335b8e8b70000000072f298705008477f2c3c47260000000072df022090084780f5620821000000004cb4e570600585012169c1cb000000004c8b113cd0058502eb864dcf000000004cac4bac10058500a9768771000000004ca09c6e10058501d5c984d7000000004cab63e7000585017cbe98c3000000004c8582eb600585007b82ff52
def cp115 : ℕ := 0x39e556e1f0042d80c5e7975b0000000039a7027db0042d7d66c01e3b0000000039c2b03b50042d7acfa3109c0000000039c8867a30042d7d631ec6830000000039db489620042d7d89b8bb8700000000398f7b9180042d7e6d91b2f2000000003995dbcf70042d7f936d4d910000000039993489c0042d7f99e90025000000004cc8d2a8d00591fca840ead5000000004ce0530c600591fe90bbec9d000000004cc4c099a00591fdab585d00000000004d12cc23900591ff84a71851000000004d1c7738100591fbdfaf84ab000000004d143aeb800591fd3b5e777600000000266eb44b3002c8ff183ffd6300000000269735eda002c8fe5b61939f00000000265420040002c8ffd26508b30000000026650050e002c900b274dc2a00000000266913263002c9008c65a42f00000000268af8c69002c8ffd3eeeb0b00000000266b53d60002c8fdebf37d0300000000268fe8b7a002c8fd7361b9080000000026b0a8b6e002c8fd0352923500000000268052c17002c900a227a71c0000000026686c487002c8fde2f4f0f1000000002669a9cd2002c8fc4375e37e000000007394aa47b0085afc31dfcda20000000073831ec450085af8740ffdf4000000007371bf1f30085afc5a36ee69000000007327dc6ac0085b0083e38ee5000000002e2afd8430035797d62be9fb000000002e40972c90035796efa04018000000002e447def70035796d717f3f3000000002e2fa1029003579987e2fd57000000002e466bf7600357974ef8d330000000002e0caf5c60035798a871596f000000002e38e1cc400357980d17acf6000000002e04713ba00357997edc2b56000000002e10ce55000357975190d240000000002e307442900357998a54565c000000007374d27370085aff33794a4d000000007371246590085afd1d26091800000000736f88f7e0085afac9dee4be00000000735be4c510085afa698c10c1000000004d08246b300591fc569e45c1000000004cde5782800591ff438d6609000000004cff9bd4500591fe8c36edf5000000004cf3e011700591fdc4786ff3000000004cfea927600591fda9418855000000004cd8c39b200591fbefedb6dd
def cp116 : ℕ := 0x3a233eb31004373eeb9759c20000000039e4e3619004373a74c53170000000003a0096fa30043738c8467fab000000003a067627b004373cc668009d000000003a192c337004373b06c2536e0000000039cd6312b004373c853540a00000000039d3c67e9004373e2dbe08780000000039d722cf1004373ec21e1478000000004d1b59ffc0059ef9b1c97a90000000004d32deffb0059efc5699c9c6000000004d17496280059efaefef3aba000000004d655505f0059efcca962748000000004d6f039060059ef9b50d28df000000004d66ccd200059efbf2e8ed41000000002697f8a75002cf7db870ad3f0000000026c07da16002cf7d85465c2c00000000267d5f07a002cf7d9cfbb1b400000000268e3eed1002cf7e6f074476000000002692565fb002cf7eff97004b0000000026b441343002cf7f18821141000000002694984e7002cf7c91bbf3530000000026b92f187002cf7c650fada00000000026d9f3cd0002cf7cb41c491c0000000026a9999e2002cf7fa61f7fa0000000002691b288e002cf7cd06ffcd3000000002692f49e2002cf7be79444d50000000074107ecce0086e7941efb9800000000073feeb5b80086e744529c5d40000000073ed9386a0086e79661429020000000073a3aa1b40086e7c7db11422000000002e5c7e9d80035f625816f311000000002e721af370035f61ddbb39d7000000002e7602b500035f61ec98fe82000000002e6129d670035f65405a40da000000002e77f0c890035f62646b7db5000000002e3e380ed0035f645b506118000000002e6a698fb0035f639b67bc19000000002e35fd2780035f65b4668971000000002e425fabe0035f6460ef9040000000002e61f27370035f63979f9b9d0000000073f0a1c5c0086e7b70cc9a620000000073ecf2b200086e7934805be60000000073eb598940086e773b2d320d0000000073d7b9c940086e778a649423000000004d5ab0fe40059efa32eb5310000000004d30e3b340059efd11d30ac9000000004d522395d0059efba974a752000000004d466ebcc0059efbf52b6f77000000004d513dbf70059efccba3e820000000004d2b4306c0059ef7bbdc5fb6
def cp117 : ℕ := 0x3a60930d700440fc57e79a5d000000003a223ff3700440f92fb42124000000003a3dfeb4700440f949412a1c000000003a43d016f00440fb17e7585c000000003a56901a900440faee8c16fc000000003a0ac188b00440fb8d6f7a32000000003a112903300440fddbd7d832000000003a1480c2b00440fdb6acb94d000000004d6d36b2a005abf9e82659a4000000004d84b2340005abfb0a6b084b000000004d690ef5d005abf778685a5a000000004db7281e6005abfb774a7d31000000004dc0de75d005abf9a0ec0697000000004db89ec4c005abfa741420950000000026c0e613d002d5fdae659bdd0000000026e968bd6002d5fd1a30f6b00000000026a64c028002d5fd80acf9b50000000026b72967a002d5fded7903cb0000000026bb447de002d5ff1035f68d0000000026dd2cb64002d5febfbe9e870000000026bd803fb002d5fba82652bd0000000026e215034002d5fb288383b2000000002702dcbde002d5fbf1de84760000000026d27ba03002d5fdc94b68860000000026ba9a8d1002d5fbe9a4b8070000000026bbdf97e002d5fb7b1ac01300000000748b3fc2d00881f7f845ad8b000000007479aa8c600881f2b53e1e2d0000000074684b19300881f69ca2477c00000000741e67cd000881faad1e4d72000000002e8d97b4b003672e7d46d589000000002ea332842003672dc3b53e42000000002ea720261003672ec18304b0000000002e923e6660036730ad7370bd000000002ea91002d003672f827f4636000000002e6f4cb35003672fc9d33729000000002e9b8010b003672f57360204000000002e670f4d80036730bdb28a9f000000002e737d9ba00367314af9c45a000000002e930ac03003672f9b1d091200000000746b5496200881f7e557148f000000007467b91dc00881f8ca63ef2e000000007466100a600881f4479b79800000000074527f77200881f6ffede369000000004dac899c4005abf9c1f2f944000000004d82b8cba005abfc11838bc3000000004da3f3d52005abf9e4519374000000004d983a8ff005abf97d8acd5a000000004da30d6aa005abfaeea3684f000000004d7d1efdd005abf7d34e1282
def cp118 : ℕ := 0x3a9d745420044abd17b9e771000000003a5f1ce9e0044ab93fbc7eba000000003a7ad4e420044ab84175e674000000003a80b44650044abc50aece69000000003a936dc770044abb1c27a949000000003a47a13880044abc0e08c299000000003a4dfa52a0044abc0f34744d000000003a51606220044abe346c7863000000004dbe57edb005b8f91ee568b2000000004dd5db282005b8fb7ef365c7000000004dba388cf005b8f8091b40b0000000004e084c891005b8fb30ca153d000000004e120010f005b8f8e9feeef8000000004e09cbe06005b8fb95af603c0000000026e975bcd002dc7d2485cd1c000000002711f7a02002dc7c6ff173310000000026ced9a96002dc7ca3d4ea8e0000000026dfb9e32002dc7d855da1790000000026e3d8078002dc7f253e458c000000002705bc438002dc7e2ecf0b9e0000000026e61a9df002dc7cd22ddfc600000000270ab16a5002dc7ca85d35d800000000272b6a695002dc7b13952adc0000000026fb0b2d4002dc7d39c6de3d0000000026e337a01002dc7d870521bf0000000026e475a9d002dc7bf6c915a6000000007504fbba700895786b5dc3280000000074f36a0140089573b92c32290000000074e1fc16c00895754db54d73000000007498224ab008957ae52d30d6000000002ebe49a280036efb867a0f31000000002ed3e34720036efa9e8001b5000000002ed7dcb660036efd7e97ea80000000002ec2f59290036efe8c5f1d8d000000002ed9bc05d0036efb98623366000000002e9fff2910036efce9857888000000002ecc300bf0036efc1037779d000000002e97bd37b0036efd20ec0696000000002ea4270100036efcf7734d61000000002ec3b57710036efb7cfce3250000000074e5158ca008957925c2aa0a0000000074e1681a100895772b5c1d960000000074dfd13030089575906b4d230000000074cc35464008957675e25ed7000000004dfdb016f005b8f9d2b33bf9000000004dd3dcdd4005b8fbbe63da94000000004df517985005b8f985f007e7000000004de969ca5005b8faf4e1d44a000000004df43021f005b8fa606fccbb000000004dce45a46005b8f7eb13b421
def cp119 : ℕ := 0x3ad9d06ff004547e4850ca5a000000003a9b79efc004547a94ebb767000000003ab735001004547a16aa9a2e000000003abd0df34004547d1c04c93a000000003acfc8435004547c094a13a8000000003a83f9ecf004547cb1f38975000000003a8a5717a004547d59113e45000000003a8dba58e004547f0af4796f000000004e0ecc3a8005c5f9a60192b0000000004e265bdf2005c5fe0618103e000000004e0ab1fa9005c5f96601405d000000004e58c64b9005c5fc9a6186f9000000004e62798fd005c5fa48505a3b000000004e5a47043005c5fd3a62757b000000002711b15ff002e2fda760ede800000000273a33735002e2fcf8663c2e0000000026f71b3bf002e2fe1b7d2316000000002707fa1f4002e2fec4b7f39700000000270c1123a002e2ff3e9dd49b00000000272dfa432002e2ff1143d47400000000270e5ffd8002e2fee76c41a1000000002732e83e4002e2fc63742ea7000000002753a83db002e2fbef0b56b10000000027234498b002e2fd5ce9ac4100000000270b752f6002e2fe58ae5b9300000000270cb11d1002e2fc6fcd815b00000000757dab325008a8f96036c1ad00000000756c1ca5d008a8f530d59d2900000000755abf489008a8f973daaa5a000000007510d9d31008a8fd2a4830ca000000002eee9776500376c9f094c689000000002f04343a300376c98a1707f5000000002f0822b0700376caa52a23e4000000002ef3378b900376cb0cf8d4b6000000002f0a081d200376c9bc251461000000002ed0436d900376c9c6f0aebf000000002efc7611a00376c939a2d265000000002ec807a9500376cb0133c10c000000002ed46df9800376ca46d97e46000000002ef403c8200376c9fd9a9e0b00000000755dca5ce008a8fafa4453cf00000000755a1f5af008a8f9625b51ed00000000755887e30008a8f7b0f080a1000000007544ef58f008a8f9219f139d000000004e4e2bba5005c5fb89a308fe000000004e24554b4005c5fcefaf0e70000000004e458fa57005c5faa92bb543000000004e39e4305005c5fc793b67a1000000004e44af1b2005c5fca142adc6000000004e1ebcfd5005c5f8f23357e2
def cp120 : ℕ := 0x3b15aa6450045e401a303924000000003ad754fbb0045e3c93ce0b8b000000003af30fda50045e3c0bb7a627000000003af8e8f170045e3f198f83d3000000003b0b9a6ed0045e3c93462707000000003abfcfa890045e3dd11abe0a000000003ac62f9d20045e3eecf8c4f0000000003ac98eb0f0045e3ff1cddd85000000004e5e923d7005d2fae2aceecf000000004e762f161005d3016be43b0e000000004e5a84f03005d2fcbc4f6354000000004ea88b5d3005d2fdb1252a16000000004eb242b32005d2fc0682ee8a000000004eaa0c3d3005d2fe53e4505e0000000027399bf67002e97f80369a830000000027621bd5a002e97e75d6c19d00000000271efbbb8002e97e4f92290100000000272fe248d002e9803b24008e000000002733f646c002e98034f081a4000000002755dbac1002e97f6e282c2a00000000273640efd002e97f30b41f0d00000000275ace3f4002e97d7fc0a7ad00000000277b8a60c002e97c680e936800000000274b2dc0f002e97efd8df0e10000000027335fdb3002e980345b39f500000000273491a21002e97ca8243dba0000000075f55e13f008bc7cd6ec6d640000000075e3d05ab008bc78c94f75ec0000000075d274b94008bc7d5583baaa0000000075887d695008bc7e20ad5835000000002f1e760c70037e97b43a5e50000000002f340e9b40037e96a0aef9d4000000002f37fff060037e98308f08b5000000002f2314bee0037e9896ec3044000000002f39f024f0037e990b50d350000000002f002a2460037e98dc5ed088000000002f2c586b00037e9799868c3c000000002ef7e5ec50037e98b83bc87b000000002f044a1f80037e97a535b02c000000002f23e47a20037e981b60bc570000000075d57a0ce008bc7deb4af72e0000000075d1ca0bf008bc7b803eebf70000000075d03ded2008bc7bad5d8f5e0000000075bc9e8b4008bc7bfd8583ac000000004e9df7f94005d2fdcaadef07000000004e741bcb0005d2fe417c666d000000004e9561ba1005d2fddf1f3a19000000004e89ac291005d2fe0628b6ef000000004e947919e005d2fe82a2feee000000004e6e85cff005d2faa257b0c5
def cp121 : ℕ := 0x3b50fc6a900468014a4b067b000000003b12b245f00467ff9fc639b2000000003b2e676fb00467fe285a63e6000000003b344bb6c00468030dd48908000000003b46f07d600467fe6db50815000000003afb304070046801688006a2000000003b018834d004680132737013000000003b04eee2f0046803784c8d64000000004eadb80eb005dffebf0fde88000000004ec550a15005e004929e48ce000000004ea9a81b8005e00029710152000000004ef7b0576005e0016771f743000000004f0169ccf005e00018577f10000000004ef92ebcb005e001a64c9a4e00000000276131a9d002f001e4aa903b000000002789af2ef002f0007384664500000000274694cd8002f00140c7b415000000002757721b9002f001a7cb196500000000275b89a67002f00239ac9e4200000000277d6ad67002f000bea5432b00000000275dccd24002effff5cd02df00000000278260678002efff4ef28e880000000027a31be29002effe1b1b2f9b000000002772c132c002f00103af1ff600000000275af0b45002f001c9cdb0ec00000000275c226a7002effe3aca01fe00000000766c0c53c008d000ea346c4200000000765a81750008cffd544f32150000000076492b721008d002c8b8f73a0000000075ff4071b008d00599f8a3b8000000002f4df34380038666d5b2d909000000002f638e50d00386662bbbc6c1000000002f677aa370038666eb3ba270000000002f52914a800386679f0cf5cf000000002f69647260038666b64c5a44000000002f2fa47de00386678799ae7d000000002f5bd9fc8003866774d67924000000002f2762e3e0038667cfda7f21000000002f33c420f00386663f8ad9b9000000002f536238b0038667535c268100000000764c2cab0008d002b2cb0d1d00000000764878b23008cfffa0287828000000007646fdfcb008d002ad9ac2ba0000000076335652a008d001a0a6f14a000000004eed10ee2005dfff8a628bb4000000004ec342567005e00239f6e6f9000000004ee47ff32005e0007a7bbcef000000004ed8d550d005e0026f5632ea000000004ee3a6e49005e003ae0f1ad9000000004ebdaa3f7005dffe44fabbea
def cp122 : ℕ := 0x3b8bd672500471c4779fbc3c000000003b4d9168700471c3a76b7960000000003b694c6fb00471c327d63923000000003b6f26da100471c66b09d0ae000000003b81d9a6500471c41eaa5e37000000003b36079e400471c423b1763b000000003b3c5e91900471c3c36e18c6000000003b3fc6f6500471c653e1de23000000004efc33ea8005ed039d77edd7000000004f13cd29f005ed098ffaa41d000000004ef81d424005ed03ecc2b15a000000004f462ddf5005ed068c2be01d000000004f4fe296a005ed0475240a20000000004f47b3245005ed07f011dd3d0000000027886fbd2002f6845a339d5d0000000027b0f2ef1002f683d9e634f400000000276dd1a8e002f6838398b35e00000000277eaae11002f6833c006c3e000000002782c7773002f684a3f1069a0000000027a4a46b1002f682749da23a0000000027850cd20002f682bb92ec4d0000000027a9a02bc002f6820ae9ec1c0000000027ca5537c002f67fca0c5b4100000000279a01a5f002f683dd2ed64e0000000027822fbdc002f6846b0294f0000000002783633f6002f681269ad11f0000000076e1c5933008e3881f2450230000000076d03af2b008e38495e1a4380000000076bee2ba7008e389aec98eb0000000007674feb0a008e38da7c787bd000000002f7d0a1b70038e3684830d9c000000002f929e9ec0038e34c3a1f91b000000002f969a4780038e380f3a7d39000000002f81a88c10038e375d4e71bf000000002f987ef000038e36fe932bbe000000002f5ebad160038e371e63dd59000000002f8af337d0038e378794397f000000002f56750480038e36b5387e8c000000002f62d81ff0038e35753a348d000000002f827c4590038e3787eb1f6a0000000076c1de109008e3889b5132770000000076be3837e008e387e21876fd0000000076bcb8428008e38a12754a0e0000000076a913660008e3897bb81746000000004f3b8d88b005ed0487bf694b000000004f11bff4b005ed0762f5e28a000000004f32fb078005ed053712243f000000004f2750a58005ed073728722c000000004f321fbd7005ed080f1c5149000000004f0c29092005ed03a38ad73f
def cp123 : ℕ := 0x3bc640f940047b895457920e000000003b87fd5b60047b88bddc04ef000000003ba3b92030047b8862f46caf000000003ba98e4500047b8ac1ddee73000000003bbc3fba90047b883a5dc437000000003b707230d0047b89006cfba5000000003b76c01f10047b8720ed6731000000003b7a3490a0047b8bb2327d2c000000004f4a14709005fa099e93e3c2000000004f61aa8f7005fa0f09c50496000000004f4601503005fa0a84866ac0000000004f9412690005fa0d390db256000000004f9dc8e2e005fa0b6cb4c966000000004f9590b8d005fa0d724ec7840000000027af602ec002fd07610db81a0000000027d7dcb6f002fd05c42cbac0000000002794c09f1002fd064b02f5410000000027a59baad002fd0650f372b30000000027a9b50d4002fd073303152f0000000027cb9b6b5002fd0696a74c750000000027abfa7a8002fd054c18f0e50000000027d08896f002fd03bb6e59ef0000000027f14d178002fd0410bab9ee0000000027c0f7d19002fd07da91c3080000000027a920c4c002fd078cab3fd00000000027aa59ed8002fd053a96524c00000000775697aed008f7115b19d8940000000077450cc38008f70dc1034a09000000007733b0ceb008f7123efd7bcd0000000076e9d713e008f717e9d5f7ee000000002fabc4bb2003960709a7393c000000002fc1562410039604c2f71bc7000000002fc5506e20039607d636ab4c000000002fb06788b00396089c6cf650000000002fc73252700396064dccb69c000000002f8d757e20039607a662ea45000000002fb9b0ee000396089136da9b000000002f85336230039607db002391000000002f9197c0d0039606d08f345e000000002fb1359d50039607d4b8cc4e000000007736b32a1008f71254c48db3000000007732ffd9a008f70f5b4b2b680000000077318ba06008f7137fb9f36200000000771dedb0d008f7141526e9db000000004f896d4df005fa0a68580f75000000004f5fa01cc005fa0d51b003a2000000004f80dad3d005fa0b1bf16564000000004f753212e005fa0d5cd81b00000000004f80005bc005fa0e15cddf88000000004f5a11a7c005fa0afc512355
def cp124 : ℕ := 0x3c002b30f004854ecbd7a0a9000000003bc1e5285004854dcd1fef77000000003bdd9890a004854c06958072000000003be374651004854f87c1fe43000000003bf6278fe004854d499294b6000000003baa5c83f004854e7abdf763000000003bb0a7422004854c12904c49000000003bb422ad00048551cfffc0ea000000004f974e8db006071136274db7000000004faee136000607160beef531000000004f932fe9c00607102a96ffa6000000004fe1478720060713f7792c4a000000004feafb71b0060711bbd1310d000000004fe2c8aba0060714ae38083c0000000027d5fb642003038add31c6380000000027fe6f7cf0030387d4aed4f90000000027bb58123003038925134eac0000000027cc332c500303892dd12bb20000000027d05186b003038ae61c6b860000000027f23b49e003038ad978d4ec0000000027d293f5d00303887c2422260000000027f72612e00303879a3886d0000000002817e8d780030387a4d729060000000027e795c2d003038bcbb539690000000027cfbaf57003038adbb2187e0000000027d0f4c950030388a73a2e3d0000000077ca62f610090a9abb45213c0000000077b8e3c9e0090a991dff82970000000077a77c72b0090a9bb17a4a6b00000000775da81f40090aa24370b9e3000000002fda194990039dd8245890a5000000002fefad7740039dd653fa0ece000000002ff3a87810039dd986456c42000000002fdeb8bb10039dd925eeeaff000000002ff582a7f0039dd6b13d0e2e000000002fbbc36b20039dd7a185af8b000000002fe80630b0039dd9c8010131000000002fb38172f0039dd7da571c9f000000002fbfe702b0039dd70580509c000000002fdf8ea490039dd9af0d85480000000077aa87b4e0090a9d4695980c0000000077a6ced200090a995c22e0ff0000000077a5598d60090a9d54e1edba000000007791bb3da0090a9dd695415c000000004fd69f8640060710a95a0a2d000000004facdcb05006071552e830b7000000004fce0d97e00607117663b26b000000004fc266bbd00607140901b67d000000004fcd324aa00607144d01af0f000000004fa7487d0006071205865546
def cp125 : ℕ := 0x3c399b79f0048f13de7065ef000000003bfb5b80d0048f13e8d1ea00000000003c170ad020048f117215ac3b000000003c1ceabf90048f15a206c06c000000003c2f9cb130048f132fb57a22000000003be3d3ef10048f14c4fb3714000000003bea272340048f13cccade86000000003bed9b8ad0048f18584357e1000000004fe3ed82700614198a0b41d5000000004ffb7e833006141e1da548e1000000004fdfd06500061418c5094b3400000000502ddee6b006141b044604aa0000000050379a8c5006141a1838d83800000000502f69fb2006141d6be4f1670000000027fc4ba820030a0f2bd116b3000000002824c55230030a0d146058d80000000027e1a64140030a0d16a18dfe0000000027f285b5e0030a0ddc41213f0000000027f6a00020030a0ee5cc22ca0000000028188826c0030a0e941f3b9e0000000027f8db0eb0030a0b3a609f2c00000000281d7b46d0030a0cc09474b000000000283e36bd00030a0b8c8bbd9700000000280de1ac00030a0f5d6a64b30000000027f60a2620030a0ef8ee6a9e0000000027f741dbd0030a0c6a44863f00000000783d5124c0091e273390de2100000000782bcfe040091e253aa19e6a00000000781a670820091e278bc6d2fb0000000077d097cba0091e2efb2454ad0000000030080f2b6003a5a96c15708a00000000301da0b19003a5a726a37b3f000000003021a308c003a5ab9a6b27e300000000300cb1dc0003a5aafaa435d700000000302380fbf003a5a968f22d30000000002fe9bda9e003a5a9a7984ab8000000003015fce40003a5ab32ef11f3000000002fe17cb6c003a5aa0aac20b7000000002feddd470003a5a85cb76dfe00000000300d858f8003a5ab2278422000000000781d6f6900091e28a36b9d03000000007819c3d470091e26fc8058a8000000007818464060091e298ad8aa6c000000007804a65af0091e29ca59041c000000005023417da006141981ce595e000000004ff9787f7006141d1f77e61500000000501aa75c70061418eb8afa9a00000000500f05a37006141c5cf1c260000000005019cf52d006141c51fe5d24000000004ff3e9890006141ab95c4aa2
def cp126 : ℕ := 0x3c7298cbd00498da9f465d2a000000003c345483500498d9e9cd0db2000000003c500c0fb00498d8dd88ce41000000003c55eb48300498dcee6de4ca000000003c68992f200498d9ca6f9f41000000003c1ccf87c00498db383cb8d0000000003c2321b8c00498da1176a6a7000000003c2697fe200498def02f427500000000502fe7a370062122215dabfb00000000504773c400062125e15b36d300000000502bc9fb6006212148989763000000005079dcef000621244796cb320000000050839b6ba0062123d7b370e300000000507b695750062126eec0a8ce000000002822440970031092ad16ec9800000000284ac0edc0031091213f5d84000000002807a8d03003109254287b9b00000000281883a9000310925021033500000000281c9e9c4003109375d9c69a00000000283e7f6cc0031091e409499700000000281edac26003108ffa61d00e000000002843769480031090bf6260be0000000028643b13d003109117a3d7b2000000002833e5cb80031094e00638cf00000000281c07c1500310935bd21da100000000281d3da3e00310907f9927090000000078af4797200931b3f999672300000000789dbff5100931b0ead9966000000000788c6a45500931b6831a4fb90000000078429543400931bcf1cf11d8000000003035a7588003ad7bbcb492f600000000304b30105003ad77f6336ec900000000304f390c9003ad7d8decef9100000000303a4b91c003ad7d906238c400000000305115654003ad7b148c7be700000000301751564003ad7b342828a7000000003043954f4003ad7d90420f4100000000300f1b23a003ad7d6fbc244000000000301b75e21003ad7abfa469fe00000000303b1dfd3003ad7d7fcdf2f300000000788f6853900931b5d78315fa00000000788bbae7e00931b3dbe645e800000000788a3fcb800931b6d83af27c000000007876a40dd00931b7cdb810b600000000506f3b12d00621220280536a0000000050456cbc60062124b33c7e30000000005066a95f80062122e0a3b8ee00000000505b02ab7006212576003b0f000000005065cd6a20062125998faa8400000000503fe5d080062123b36beef9
def cp127 : ℕ := 0x3cab2717a004a2a286990523000000003c6cdb993004a2a0924124ad000000003c889a9fc004a2a0d18611ea000000003c8e7c50f004a2a54d9a3ae4000000003ca122868004a2a0d7098fc6000000003c5562cc3004a2a3fba01288000000003c5bab07c004a2a11e0eb13e000000003c5f21a66004a2a6097ba12700000000507b4c2db0062e2bffe39ec9000000005092d9f0d0062e3007d369730000000050772e92b0062e2b2b6323ea0000000050c5467e60062e2f05041c310000000050cefc5af0062e2d183eb5730000000050c6d417d0062e31e1d16d87000000002847f91c0003171819f30f3c00000000287079d5c0031717376937a200000000282d5e0480031717c6aae15a00000000283e3573500317172a4161b90000000028424d0700031717ba66f9fc00000000286429ef300317157c68088f0000000028449021d003171573ebb07d0000000028692afee00317160d311cf7000000002889ef1c7003171655f093580000000028599439a00317192488530c000000002841c262b0031719be1d8912000000002842ed6920031714ff63a1eb00000000792066a0700945443634a21900000000790ed3718009453f25f22f930000000078fd826fa00945458d9361160000000078b3af20c009454c4874388f000000003062e323e003b54e5ee36f8f0000000030786e7b7003b54b0d74221f00000000307c75592003b5504537d40200000000306784957003b54fb658cc2600000000307e52485003b54de815045d0000000030448b24e003b54d7eca3d8e000000003070d3324003b5508e205ef600000000303c5e01f003b55148476dcf000000003048b4c85003b54dec134a5f0000000030685caac003b550a0ebe06c00000000790089e3d0094546823917ab0000000078fccd8e40094541f51841040000000078fb57ea20094545dfdb5f910000000078e7bc4620094546db01b3110000000050baa94a50062e2d8f5a24ad000000005090d456a0062e2f192ff8e60000000050b21231a0062e2d7da16d0f0000000050a66773e0062e2f5fd98df20000000050b12d9420062e2eb6cc717300000000508b46c7c0062e2cf55ce14a
def cp128 : ℕ := 0x3ce33cf19004ac6a3e82f396000000003ca4f84b7004ac697c6afea6000000003cc0b4ffd004ac6951d0fc33000000003cc6966fb004ac6dc407f922000000003cd93ded4004ac6987586360000000003c8d765d5004ac6b4dea6b18000000003c93c1dab004ac69048b946d000000003c9738e66004ac6e00e4c9890000000050c6178e80063b36ec49144b0000000050dd9eb620063b39cbd013d40000000050c204dda0063b37fd4166c80000000051101b2760063b3b8c23c8e2000000005119c60c50063b37b9d41a02000000005111936230063b3ab027a23400000000286d607980031d9dd81e35e7000000002895d4ae60031d9acc5d0657000000002852bf99d0031d9c83f82fd90000000028639d0670031d9cf241185d000000002867b58670031d9dacc9ce9a000000002889982830031d9c711a2522000000002869f866c0031d9b5dd2e2e500000000288e8ec390031d9b2a6eaf470000000028af58e580031d9c80cccb0600000000287ef86dc0031d9e58647c3300000000286727ff20031d9f317dfb470000000028684fc4b0031d99dff0c7230000000079909b76f00958d53f57698e00000000797f0312900958cf44b9f54f00000000796daec4d00958d5199013ca000000007923e269d00958dd0dd8a15800000000308fc5c9e003bd22197a7c9c0000000030a54d8b7003bd1e29f6d4a90000000030a95bb0a003bd24a7cd413d0000000030945f895003bd2219ede7e20000000030ab2fc68003bd20bf73163f0000000030716d0aa003bd211bba433600000000309dafd4d003bd233f6670fd0000000030693baeb003bd2426b5bdfc000000003075952e6003bd21454cfe2800000000309543a5e003bd251fb71305000000007970b34ee00958d58c6d5eae00000000796cffc7f00958d28be3f7cd00000000796b8ebb200958d74072f7c8000000007957ede6300958d752b5c5bc000000005105727ca0063b3818ed90fd0000000050dba51070063b3af14065880000000050fcdfe610063b38cf9dfc220000000050f135c2b0063b3acf7d88930000000050fbf7d910063b39705bf0390000000050d60aa940063b3691d4a88c
def cp129 : ℕ := 0x3d1aee37a004b6345711b774000000003cdcab4b1004b633e12771e4000000003cf85e21d004b631f9d529ff000000003cfe3c6a7004b635e04828f0000000003d10e57ef004b631e8bae3e5000000003cc526538004b6352b2827f7000000003ccb6d061004b632085053fd000000003ccee3b4a004b636f51fceda0000000051105680f0064843e52058c2000000005127d8b040064845e58fa3eb00000000510c3b381006484374a8253b00000000515a561110064847cd742a3e000000005163fdc2e00648436b10c39b00000000515bd25ee0064847abcc9b390000000028927dfab0032423fd017ac20000000028baf544900324217d0b4909000000002877d7f190032421c14a2005000000002888b815d0032422a79465bc00000000288ccfe0f00324234315d9f40000000028aeb5c5e00324229a45986a00000000288f1582000324216d862a7d0000000028b3b49900032422c406e31a0000000028d476b140032422b0fba9ba0000000028a41798c0032424c6a8a88300000000288c3dd9d0032423fc70819900000000288d716fd0032420bdc10da30000000079ffed23d0096c6675ff2aa10000000079ee66d6a0096c63a9ee59ad0000000079dd08a620096c67c38033bf00000000799333fb80096c6e403bf2ed0000000030bc51443003c4f68e0ca22e0000000030d1d99e5003c4f2bc2b5ffe0000000030d5dc424003c4f7327795750000000030c0ee3f2003c4f7214d66b40000000030d7ba14e003c4f50127715500000000309dfe420003c4f6929ee09c0000000030ca360e9003c4f6caff1f95000000003095c522c003c4f840e10f5a0000000030a222ce6003c4f61b3a8f480000000030c1c4e1a003c4f7cacb9c7d0000000079e0148b20096c698239df6b0000000079dc528500096c63f10b37e20000000079dae7b580096c69c16f9ad40000000079c741d670096c68eef4f8d900000000514fa7b7e00648435aafd87f000000005125df3a600648471376fec900000000514719e800064844ec3ab02100000000513b7313800648477d793ebf000000005146342a10064845f294d5c0000000005120488440064843593a0f12
def cp130 : ℕ := 0x3d52278d8004bffdb39cc670000000003d13ed185004bffebaf5488f000000003d2f98050004bffb6b7e5cba000000003d357c94a004c0007386a469000000003d482c55c004bffda8c5b9c4000000003cfc61a17004bffedf43867e000000003d02aec47004bffcdf540a93000000003d062b522004c002d882acb700000000515a02db200655523becf88a0000000051717fd49006555353666407000000005155e3fc000655512a75e8a10000000051a3ffa360065555a96966cd0000000051ada787f00655514e19571c0000000051a5837630065556dc2b04930000000028b75587b0032aab6806c97e0000000028dfce2ff0032aa9262e2f4500000000289ca9e020032aa82e0e1f370000000028ad8ee760032aa9f215c7cb0000000028b1a88960032aaae0dd8a080000000028d3878830032aa8fbba999c0000000028b3ead970032aa8743fe52e0000000028d8899f40032aa9bb286a570000000028f94e5480032aaa203524200000000028c8eddde0032aabf91eaad40000000028b10f2890032aaa4a13543e0000000028b244e8e0032aa76fb6918e000000007a6e6bfe30097ffb546c4321000000007a5cea98e0097ff96340cbde000000007a4b7eed60097ffb1d898f05000000007a01bbc8c0098004b84069aa0000000030e880919003cccb18b658350000000030fe0f9e4003ccc87517adae00000000310213b48003cccd2dcc6a550000000030ed2820b003cccd8c3dcf7e000000003103ec975003ccca1d4726c80000000030ca3292f003cccbff50bdc40000000030f66086c003ccca77f449f30000000030c1fd5c5003ccce5e1f44190000000030ce543e8003cccb05f6a3e90000000030edf3fc6003cccc4cfcb177000000007a4e892ef0097ffc92e04cee000000007a4adb1a30097ffa8819c457000000007a4969acf0097fff2e7becf8000000007a35c35720097ffe440109710000000051994c2c200655504d9c855200000000516f90d3900655565a661a0a000000005190bf75b006555212033e14000000005185208af00655560898223f00000000518fdf49c006555412560ec0000000005169f50320065551b882f93f
def cp131 : ℕ := 0x3d88f827d004c9c8136c7286000000003d4ac1741004c9c9c45142ec000000003d666865f004c9c5bff633b5000000003d6c5083e004c9cb6bebec24000000003d7efdd2f004c9c832fc0600000000003d333b08f004c9cad32f0eba000000003d39845c1004c9c824075331000000003d3cfff0b004c9cdf002ad4a0000000051a320fc800662617ef4ce340000000051baa030a0066262fd8c7d4d00000000519eff9e0006625ff99611d20000000051ed15b2d00662637a35cda80000000051f6c1ccf006625fe1f8a0ee0000000051ee9763700662644b8f1e970000000028dbde7650033131f11669880000000029045dad30033130dc357e870000000028c1391db003312fd751e1800000000028d21c29b00331313f81acde0000000028d6341e60033131e366648b0000000028f8162480033130875426750000000028d877b6d003312fb0bedeb10000000028fd14b1c0033130a7231c0f00000000291dd5c3b003313066e2fa7e0000000028ed78aff0033132d6ecb5d50000000028d5a4af60033133139621be0000000028d6d4750003312f25b31c42000000007adc0b927009938fca8bec45000000007aca98a0d00993906ea79a68000000007ab929db4009939198c9f94b000000007a6f619fd009939a4bd76a88000000003114603ff003d4a13427b207000000003129eee7d003d49e7cc8787600000000312de5371003d4a0bde4b73d000000003119034c1003d4a2d973abda00000000312fc85e0003d49f83dca8d80000000030f615406003d4a2a0ee6cea0000000031223d7b6003d4a0143c381d0000000030edd890a003d4a3acbb4e420000000030fa33a2c003d4a111dd74b0000000003119d0b65003d4a1ddec4c1b000000007abc3330c0099392e69b8140000000007ab8822f0009939057035931000000007ab711f7f0099395303d2f10000000007aa36856a0099393aff8e0ff0000000051e265a78006625ebcb243b80000000051b8ad33600662654fb2ebe10000000051d9dcded0066261332171d70000000051ce366140066263ce312e2f0000000051d8f2e760066261738230010000000051b316ac000662619c9aeae0
def cp132 : ℕ := 0x3dbf63939004d3946ad54bc7000000003d8128b92004d3955cea720d000000003d9cd6373004d3928709f95a000000003da2ba26c004d39772c798c4000000003db56ab07004d394ccd0c367000000003d69a056a004d39611581940000000003d6fed744004d394116cc9c6000000003d736457f004d3990527e1380000000051ebb2cbf0066f726c22de1e0000000052032e0680066f733186e5c60000000051e792c310066f71220627260000000052359984c0066f71e2da5c5400000000523f4bdf30066f6f6b034b69000000005237208470066f73a8c144d00000000029002251b00337b97fe351e2000000002928a475100337b8efd728c80000000028e57c14300337b73d1c76f00000000028f66672100337b9f5a790370000000028fa73c2d00337b8af25a36800000000291c5e8d200337b8e5e223f00000000028fcbe10100337b7b09f612d0000000029215ae8f00337b89fea14890000000029421d5ed00337b8a0b2e93e000000002911c10b600337bb340ba8220000000028f9e6c3d00337ba506a11be0000000028fb1fb9f00337b80916759a000000007b48e3143009a728970d666f000000007b3767809009a727adfab37b000000007b25fe519009a729df06413c000000007adc30979009a73192407c7100000000313fe4552003dc76f79318410000000031557943f003dc756082b96600000000315968cd9003dc7667cba8db0000000031448883a003dc78d28b474000000000315b573ac003dc773a36b3120000000031219b719003dc78c746365300000000314dc7920003dc76eca66352000000003119582db003dc78a33877cd000000003125bb511003dc777c1522280000000031455cd69003dc7916712f29000000007b2903ea3009a72a7c2d6507000000007b255824b009a728de3d8d2d000000007b23e2dfe009a72ccfb20ad1000000007b103a8f2009a72b8c31da9200000000522af55220066f6f457a850000000000520136d260066f74c09e02710000000052226ef330066f722cfd2607000000005216c55170066f74367cca9e0000000052217d2070066f71039bfca40000000051fb9bf450066f70492062dd
def cp133 : ℕ := 0x3df56a2fa004dd61dea61611000000003db72cf1d004dd6261182aca000000003dd2e0b1c004dd60ae781a4e000000003dd8ba396004dd63b541e08a000000003deb6b4b1004dd6128b12151000000003d9f9d695004dd61c7d2c915000000003da5e9fbb004dd5fae74edf3000000003da969b74004dd663efd23c1000000005233b274b0067c82b25d0e4f00000000524b2c2520067c832e3301e900000000522f97b750067c825cd92d3900000000527d9ed820067c832ea0c980000000005287529cd0067c80f944f33500000000527f26add0067c851c1f3da7000000002924204150033e414930618c00000000294ca3c710033e40fa3439b8000000002909850980033e410914bbbc00000000291a69fff0033e42c31f3c6f00000000291e772040033e417590b9c20000000029405eabd0033e4117d59b30000000002920bbbf40033e3f6eaeac9b0000000029455d9df0033e4148a1ed8600000000296620cfe0033e416b5c4c16000000002935c0df30033e435504881f00000000291de9f8c0033e43112ddd8600000000291f209100033e405b900390000000007bb4e9022009bac229fa2cfb000000007ba36cbc9009bac12064d9cd000000007b9206145009bac3c6dad1e1000000007b4832a0e009baca70345f2400000000316b21c0c003e44f6c7765c0000000003180abff2003e44be3bb3ba8000000003184a2685003e44e2a8e22bf00000000316fb8ffe003e44eed2a42e800000000318690721003e44eec0341fe00000000314cd223b003e450052af868000000003178fe7b9003e44e31909b3500000000314486c24003e44e635ca3aa000000003150eb320003e44d7d47ccc700000000317092464003e450161feab2000000007b950798f009bac3a678df26000000007b915546c009bac0d7260f44000000007b8fe72b3009bac6165a0b54000000007b7c4a690009bac6ed753e0f000000005272f66b20067c7fce25004e00000000524938e8f0067c8575203b8100000000526a719fc0067c82ff4134a600000000525ec97f60067c854c7c188b000000005269870b90067c83236ec9e80000000052439cf520067c80cefce4e5
def cp134 : ℕ := 0x3e2aff0a4004e72eb13f5d0d000000003decbc4b9004e72e2e0a90c9000000003e0872a17004e72cf67888eb000000003e0e566fc004e731dcb12ba7000000003e210556a004e72eed1c54d4000000003dd536e69004e72f71625b27000000003ddb83559004e72d4f8d967f000000003ddefcfee004e732c8166c8000000000527b23d940068993d41c4386000000005292a3f5000689958177636d000000005277099980068993952f26cd0000000052c50e2870068993f03e58fb0000000052cec46a000689922a8fde2f0000000052c69cfe7006899723055078000000002947ddeba00344cac2b9aa600000000029705992b00344c9040643f300000000292d3b11b00344c91cd1590c00000000293e23e6800344cb8bddef0e000000002942355ec00344cb088a35150000000029641c7d500344ca986a1a7e00000000294478caa00344c8ca8879530000000029691a73a00344ca9bf62f30000000002989d6ca000344c97da574180000000029597c01400344cc56506859000000002941998c100344c9f915edc4000000002942d910800344c8e4a85caa000000007c20167e8009ce5c7a4c14a3000000007c0e96c02009ce5ad0e9fa1a000000007bfd34f28009ce5e59aa937b000000007bb35ec78009ce6483b5b32a00000000319601be5003ec26ec7f6e1b0000000031ab8bceb003ec235e1a395d0000000031af83001003ec25c84253f800000000319a9969c003ec268261ecd10000000031b16a7b1003ec2559ab54e0000000003177aebfb003ec26ec7612bc0000000031a3db9a0003ec252e122ada00000000316f605f3003ec24bbc33b9800000000317bcb04b003ec24f7a87f9c00000000319b76c93003ec286bb91f77000000007c0035f0d009ce5e22a1b834000000007bfc88ac3009ce5c3ca9eb53000000007bfb12bb5009ce600abbbc70000000007be76fa05009ce5fbe8ef56b0000000052ba654d900689907a8a48a2000000005290ab3d80068996c2b220e10000000052b1e64320068994b6e18d740000000052a63da4d0068996eeec29130000000052b0ffe050068995a28ad20800000000528b0ca550068991a3016350
def cp135 : ℕ := 0x3e6039924004f0fd91b440a6000000003e21f94d3004f0fd81223cfa000000003e3da8fcc004f0fb12563ef7000000003e43891c9004f0ff4bf1a4da000000003e563405d004f0fb9ec18862000000003e0a703ab004f0fe167d5710000000003e10c536c004f0fd893b956a000000003e1433a9e004f100f38238b80000000052c21598e00696a65f7d17e10000000052d99a51900696a8eb02920a0000000052be02c0600696a77e0c2ae900000000530c04dac00696a76516768e000000005315b78fd00696a4fb4f68b900000000530d9304800696aa7a295aea00000000296b5e2b70034b5563c0e71b000000002993d79ac0034b533dc59562000000002950b6bed0034b52e8387ed6000000002961a035e0034b5573853b07000000002965b0cd40034b54c5cee4c100000000298794e050034b53c6c901b8000000002967edb1d0034b5157a4be5300000000298c920e80034b53a6f4d0a90000000029ad4e5a70034b528738ec9000000000297cfa74f0034b56a3dc85b100000000296516a7a0034b5406f9cc7f000000002966507a20034b51e8962476000000007c8a89fe0009e1f9f1bd6bbc000000007c7909c3b009e1f8304bb2ad000000007c67a6e45009e1fb877a4e25000000007c1dc773e009e1fff997a2770000000031c090287003f3fe5f8e3e160000000031d62596c003f3fce675c2040000000031da14f9a003f3fde236f45c0000000031c522e29003f3fd0a8f0fc80000000031dbfe4f8003f3fdcb512faf0000000031a24427c003f3ffa92428930000000031ce6ebcc003f3fd7dc2015f00000000319a00be1003f3ff7cc7dd840000000031a65cd47003f3fd0a8f5dc50000000031c605b80003f3fff6c275dd000000007c6aa9ccf009e1fba83197b6000000007c66f93c9009e1f927fd1dcc000000007c658269c009e1fccd13e1d4000000007c51dca6a009e1fc05d877af00000000530163cda00696a5636bf7700000000052d7a1a8c00696aa2c3c347a0000000052f8dddac00696a8590cfd6f0000000052ed33c6100696aa48de61d00000000052f7ef39f00696a7bcbec5020000000052d1fbc8c00696a3b4c8beda
def cp136 : ℕ := 0x3e950806b004facc2c569a77000000003e56ca6ba004facc9dfe36f9000000003e727ee94004facb15e14e17000000003e78536ce004facd24b5a801000000003e8b05157004facab7596978000000003e3f37cd0004facb6d14124e000000003e458afbf004faca8c554cfc000000003e49079b3004fad098304f40000000005308830f6006a3bac52a419400000000531ffb59c006a3baffc143280000000053046689b006a3ba138e1e730000000053526c356006a3baa734192b00000000535c2655c006a3b99f3e8c71000000005353fcc41006a3be2ef296bf00000000298e916f800351def0feb39d0000000029b70ff9c00351ddbd074213000000002973e39b900351db4536345b000000002984d442600351df27024508000000002988e1cd200351dde4afd1b90000000029aacc63700351de1b8cbf7a00000000298b21eb000351db1399b25d0000000029afc5e9e00351dd4f20660f0000000029d08200b00351dc28502ff60000000029a03286700351e117cff8de0000000029884fc4100351deac76e1ee00000000298980aa300351dae412bc16000000007cf425e29009f596fc991e1c000000007ce2abac5009f5965bd8bd0f000000007cd13f763009f597f6a9bf6f000000007c87633cf009f59cfec344f00000000031ead28e2003fbd78a7632d90000000032005fc55003fbd48c39f8c0000000003204502c4003fbd5b813db4b0000000031ef62a5d003fbd5b77d0e4e00000000320640dcb003fbd6fd4ef4c40000000031cc85eda003fbd8b65886620000000031f8aa7fb003fbd56baddcee0000000031c439a65003fbd6e5aad36b0000000031d09dc1a003fbd5f196ed8f0000000031f0466a9003fbd8d106b14a000000007cd43fd3b009f597996aacc5000000007cd090116009f59543aeb674000000007ccf1dd88009f599c2b3defa000000007cbb86847009f59bae119d57000000005347c61f6006a3b7b4fb5fdc00000000531e08e32006a3bd68c0e71200000000533f41529006a3bae1d617af0000000053339a3fe006a3bd6092baec00000000533e5de6d006a3bc5c7166000000000053186bc64006a3b891486001
def cp137 : ℕ := 0x3ec977c39005049bb842d213000000003e8b3d1dc005049cb4a965c9000000003ea6eed20005049aaa5af1f6000000003eacc49eb005049cf33316a6000000003ebf7aeb8005049b629d0921000000003e73a9230005049b412abd00000000003e79f99ef0050499e2810044000000003e7d73729005049f667163ca00000000534e69088006b0ceac4f7406000000005365effb6006b0d1a68a6d2200000000534a4e7bc006b0ce56bc16380000000053985ae5a006b0d0316da60c0000000053a20f4f1006b0ce16ce48b4000000005399e7bdb006b0d3056284870000000029b18a643003586a03fa46fe0000000029da006ad00358673574f930000000002996d66f4003586531b8e68e0000000029a7cbe2f0035869f8d23c730000000029abd618a0035868168afadd0000000029cdc43120035868f5eab89a0000000029ae140850035864dcb13c5f0000000029d2bd4610035868143c17d70000000029f37e72f0035867e0ed7d620000000029c320ebb003586a2e9036770000000029ab4657a00358694e2f58410000000029ac7b02700358663829f3b1000000007d5d0a17800a0936f422d981000000007d4b8cb2700a0935b63662dd000000007d3a1abbb00a0936442f0172000000007cf047ec600a093d08ac2cd7000000003214c403f00403b07b4ec42800000000322a4a92e00403ac3e91e10800000000322e475e500403afbcf2fe750000000032195a15200403afc7bd8f720000000032303490400403b059be31b70000000031f67b77900403b26a9f6091000000003222a31c500403afb31e618d0000000031ee282b600403af4a64ed560000000031fa93e4300403afc226011600000000321a3a34100403b2349c554f000000007d3d20e6900a0936f96d8f13000000007d39748a700a0935451e0965000000007d3801bc700a0939a7dc7c6f000000007d246244900a093a10cc55c000000000538db7cdc006b0cdd103f20a000000005363ee473006b0d132262e3e0000000053852aef3006b0cf78970b9a00000000537988ab8006b0d2db313cc200000000538442164006b0cfeeb6dd4f00000000535e5dac2006b0ceb18b24b4
def cp138 : ℕ := 0x3efd83c140050e6be1cbcb6b000000003ebf4d87b0050e6db40dff24000000003edaf6e970050e6a162a3823000000003ee0d253d0050e6d705a5e41000000003ef3886a20050e6bd46bd51a000000003ea7b8cc20050e6c1bc26eb1000000003eae0bbbb0050e6b32a88621000000003eb17a8600050e6ea21b5f1c000000005393d3fb9006bde5469b7f930000000053ab57869006bde79dfd014500000000538fb8f07006bde4dbca92c70000000053ddbc9c2006bde50f0c0a460000000053e7790d5006bde47b5021720000000053df47e22006bde796914aa40000000029d439c8b0035ef42b43fd030000000029fcb11820035ef19c8696d50000000029b98ccbd0035ef0ace5ea510000000029ca8177f0035ef54c5a23190000000029ce878770035ef2a0f7acc60000000029f0701d70035ef27621a1ab0000000029d0cb1f00035ef075954f840000000029f56f2750035ef2b556e637000000002a163413b0035ef335d615e00000000029e5d48e10035ef524a3e0510000000029cdfbdff0035ef49edf32c10000000029cf326cb0035ef1e4e73b9b000000007dc51e43400a1cd68dbec0ea000000007db3a5bb300a1cd63c5b8dde000000007da23a76f00a1cd80d3a2706000000007d586388c00a1cde09fc142d00000000323e691590040b8a8ffd738b000000003253f448a0040b8732e94e9d000000003257e98370040b89456f3e4e000000003243006290040b8a194531b1000000003259d5f700040b89bd5ca9b40000000032201c64d0040b8bb79cb66800000000324c4aa100040b8a401f3a86000000003217c77450040b88480bdcf200000000322434c530040b890c487623000000003243e183a0040b8cb6486a1d000000007da53c8d600a1cd7fd8e3a1c000000007da19425d00a1cd707145b3b000000007da01fdb800a1cdb24685d65000000007d8c716f700a1cd8b845973f0000000053d32157d006bde42759cac40000000053a953414006bde6ab873f060000000053ca8a74f006bde3f046c1180000000053befbb29006bdeafc4e2fd90000000053c9aced7006bde683585c140000000053a3ba502006bde29e82332c
def cp139 : ℕ := 0x3f3130b54005183c3a671efe000000003ef2f8589005183da54430ea000000003f0ea3dbe005183a719a7740000000003f1483be6005183ea1b9e8ae000000003f2739b97005183d001c9a4d000000003edb69027005183d1306d11a000000003ee1c0bf4005183d1682aa14000000003ee533ff200518415d3fa0460000000053d8c3146006cafcb0b754f90000000053f03f5b1006cafda75ae8dc0000000053d4a4eaa006cafbacdf9ddd000000005422ad132006cafcba3e795900000000542c60f91006cafa88e0ddc300000000542432bc1006cafe31d432c90000000029f6b268000365801348a153000000002a1f28214003657d380b885b0000000029dc026ca003657c047700580000000029ecf6b290036580917989480000000029f0ff677003657e66fd9ad6000000002a12e396c003657d6649d4bb0000000029f341a3d003657bfa72ba66000000002a17e24ec003657d930a2b56000000002a38a719e003657e0dda3d53000000002a084a795003658088f47bbf0000000029f07294b00365802ad608590000000029f1a9614003657d7c379b91000000007e2c8206100a3079209a7159000000007e1b025b000a307772c1bc89000000007e099708b00a307943a3b7a7000000007dbfccb8900a3081a2e5800e000000003267c4b3600413654aa2c72b00000000327d4edce0041361b9203efa000000003281412b900413633f6bdf5500000000326c5e11500413653886f8580000000032832dda40041363c2b1d0c80000000032497205d00413654e731740000000003275a694000413650a59f29600000000324125d47004136387dd6d5000000000324d8d93500413633aa29cf000000000326d3b79600413672030a2e7000000007e0c99b7b00a30794d6df018000000007e08fa78b00a307a169f4461000000007e077c16f00a307c46fe1998000000007df3d7db000a307bceda17860000000054180c2b5006cafac2a7d5f80000000053ee46dac006cafeee53f3b500000000540f7bcb5006cafbc7699be1000000005403e26ab006cb00ccf982fb00000000540e91182006cafbda2cb7270000000053e8a5ce2006caf95a59c5e7
def cp140 : ℕ := 0x3f647e9e2005220d6a89a61e000000003f26508cb0052210cc606209000000003f41f7d9c005220cce21712c000000003f47d2443005220ff1039b45000000003f5a89570005220e86abf627000000003f0ec40830052210c677d442000000003f151430f005220f598a6b3b000000003f188045000522123e0104b100000000541d334a6006d815350f987d000000005434adee4006d815dae8d9be00000000541915af1006d8144d91c69400000000546715e7b006d813d544ae9c000000005470d246f006d813447479be0000000054689c079006d815637aedc4000000002a18edbc80036c0cf20ba936000000002a415af9e0036c08790039d10000000029fe3bca30036c0885a9e880000000002a0f2e7210036c0cc1edcf97000000002a1334b7f0036c0a21d4f4af000000002a351dc5f0036c0a0dcb1a6f000000002a15752f00036c075c0a9c36000000002a3a1cb6f0036c0a47436cb7000000002a5adaaf70036c09723d6624000000002a2a83e9b0036c0d0d09eb7e000000002a12a7f460036c0be715e305000000002a13dd39f0036c08eecf671d000000007e93242d600a441cbb7065ee000000007e81ac7fa00a441c91c7f62f000000007e7038bfa00a441cc7c8b7dc000000007e2671b1400a4425c5bd3af4000000003290d67050041b411cdfd96a0000000032a65b1230041b3c79e4b71b0000000032aa4b4300041b3d98ba44e30000000032956bbdd0041b4042f719c60000000032ac379b50041b3e0dcd18560000000032728331f0041b41045a1a8500000000329eb8b400041b40ef0519a800000000326a335760041b3e8b394b2c00000000327699cbd0041b3e011054ec00000000329651f620041b43dad27324000000007e7342a6500a441e31017a60000000007e6f9d87f00a441de0366162000000007e6e22d0e00a4420bd63fd4e000000007e5a781ec00a441f0c2275dd00000000545c74f5a006d811dda9b22d000000005432acf48006d8158425e81a000000005453ebcfd006d81441df570a000000005448536e3006d8197791a0a0000000005452fc279006d81363b0149300000000542d1dce3006d8135bcda869
def cp141 : ℕ := 0x3f97751110052be091def133000000003f59456e20052be3a5bc907d000000003f74f02230052be04ec5f75c000000003f7ac39910052be21c0b66be000000003f8d838220052be264d5104b000000003f41b6e480052be33c9f1464000000003f4807d0d0052be1f4881233000000003f4b794db0052be5e65cd5b10000000054612ba51006e52fba2d15da000000005478a208e006e52f8b6eae3a00000000545d0659a006e52d53f7baba0000000054ab03e60006e52c5c199bdb0000000054b4c4d07006e52cab5278d10000000054ac8d019006e52e7dc658e3000000002a3ae539f00372994d9064f4000000002a635a47e003729654a7a6c9000000002a2032b9c0037294c641e76a000000002a31290b40037299b7fdbbe1000000002a352c14f003729676412f8b000000002a5714cd000372965139af08000000002a37729910037294db9426c7000000002a5c148db0037296b3cdebcb000000002a7ccf5a2003729541679bab000000002a4c80396003729a53d38f6a000000002a34a528d00372995cb89260000000002a35d1b3c0037294b57d8ebb000000007ef911bc600a57c3294bc564000000007ee7941fe00a57c1de7d8594000000007ed61ee0c00a57c1c7ec9c1c000000007e8c6502900a57cd4f1005490000000032b998c13004231cb2dc45b40000000032cf1df420042318268bd7260000000032d3139d6004231a5587738c0000000032be346a1004231d0df062750000000032d4f7a5f00423192f8d851000000000329b45bcb004231ca2d387710000000032c776da8004231bb49cc518000000003292fbdd7004231b51f3e07500000000329f67113004231baecdb6150000000032bf13d71004231f5a26915f000000007ed92bf5900a57c3ce7e0597000000007ed58b52f00a57c4595d227e000000007ed40907300a57c5c1c7f73b000000007ec0696fe00a57c63522cd0d0000000054a062081006e52a32de8ce5000000005476a0f88006e52f34a9df39000000005497d92fa006e52ca987bac600000000548c4bb7b006e533f5a675eb000000005496f5657006e52e14d219d50000000054710c724006e52c033d35b9
def cp142 : ℕ := 0x3fca0bbcb00535b46a768eb2000000003f8bd71df00535b6879f12c6000000003fa78851c00535b47115c8d3000000003fad587a100535b59cc03fe6000000003fc012e4c00535b4d3dc53d7000000003f744cf2300535b6f8d9c829000000003f7a98f9000535b4bce3bf7e000000003f7e0aaec00535b8b73e2b630000000054a496351006f24871b2ec280000000054bc10d1d006f2491797f0440000000054a07c696006f248484ff0c30000000054ee76c57006f246ad53fe8e0000000054f82d1a0006f244f2d363d00000000054efffd57006f248cf018185000000002a5c9bb5d0037925e58c5e4a000000002a850fa880037922b55eb971000000002a41eba4f0037921d8340a55000000002a52e429a00379273719def7000000002a56e475500379236bdcf7bb000000002a78cd63100379234f4e46c8000000002a592665d0037920ece5ab48000000002a7dc94bd0037922f54f40f6000000002a9e8bcce0037923032cff1c000000002a6e396de00379277289dc7d000000002a565cea30037926331b55de000000002a57884950037921505853d3000000007f5e37b8300a6b696e1673c7000000007f4cbd64700a6b68c7bedd72000000007f3b4dc9500a6b69c719e322000000007ef1843f300a6b7243d47cb70000000032e2074860042af76de9448b0000000032f7914720042af3d1320c5d0000000032fb8ebef0042af784ae610e0000000032e6ade1d0042af9e96aa2320000000032fd72ecc0042af66466cc7b0000000032c3bfa720042af994ff5e090000000032efee8370042af836c1d1150000000032bb70ae50042af747c54e3d0000000032c7dac150042af76a734dce0000000032e7856df0042afab12ec546000000007f3e58aee00a6b6b635056db000000007f3aabddc00a6b6990c01355000000007f392f98000a6b6c245f52ac000000007f259300800a6b6d2853f4360000000054e3d5b90006f244b01767f00000000054ba147cb006f249aaccea040000000054db48f9d006f246630a7efb0000000054cfb1608006f24bb7d8e86b0000000054da66ceb006f248220e6ffe0000000054b47bc67006f245a8ed87ba
def cp143 : ℕ := 0x3ffc4f7140053f8a19e1fa18000000003fbe18f560053f8bdc49044f000000003fd9c3bb30053f888257658c000000003fdf90b4d0053f8910986971000000003ff2499d00053f87f9b5671c000000003fa687d300053f8aedc4e0f2000000003facd12d50053f882c7decac000000003fb03e97e0053f8b4dd2f9230000000054e78faa4006ff631ad060240000000054ff137d6006ff6591ea62c10000000054e370d6d006ff61f65cccde00000000553171111006ff6185451f6a00000000553b263a6006ff5f8c595987000000005532f2c1f006ff62362ff28d000000002a7e1d8150037fb4368f5cf9000000002aa68c6480037fb00b629904000000002a63631fa0037fae293330be000000002a745f5420037fb4407b1a9f000000002a786085e0037fb0a135d670000000002a9a4a42d0037fb0ac611cc7000000002a7aa81240037faf383ef913000000002a9f48de20037fb0d92251ea000000002ac0053530037fafb4a73614000000002a8fb6e970037fb4eece7e81000000002a77d6f630037fb300e52480000000002a7902e460037fae3bf2a29e000000007fc2b0b3500a7f11fdd9aae9000000007fb133bb800a7f10cf5cd13b000000007f9fc45b400a7f11db760ad8000000007f55f541c00a7f194239744500000000330a367e400432d436a8924d00000000331fbec9600432d04362f66a000000003323bf2b100432d48be1906b00000000330edecb900432d70a1d1630000000003325a09ae00432d2e08dfb770000000032ebefc4b00432d68c8af7020000000033181bdb300432d4a357754c0000000032e3a677700432d55b026c4b0000000032f0086eb00432d3eae1e92500000000330fafacb00432d684870eba000000007fa2d744400a7f1507a6db0a000000007f9f1aca500a7f10263353c8000000007f9da9aa300a7f14ece16dc0000000007f8a0253100a7f13d02a5eaf000000005526d6175006ff60b4ac80770000000054fd08786006ff6343a201b800000000551e45d0d006ff61b939873a000000005512abd91006ff6696ddd0c600000000551d59267006ff616b69ae100000000054f774abd006ff6037167302
def cp144 : ℕ := 0x402e2b767005495d8f01dcb6000000003feff7952005495fd2752ab600000000400ba06e7005495c180b7bf600000000401174606005495e04ba54ca00000000402429d24005495c40c614ad000000003fd86ea9d005496083a5c4c2000000003fdeb7a17005495dae87deef000000003fe221a0600549602594990b00000000552a18c440070c7fdfd27a2500000000554192d600070c806ed94516000000005525f03ca0070c7cd3572592000000005573ecb040070c7ba58b8b4600000000557da90a60070c7b14fa11e00000000055757806c0070c7e3a3ca7a2000000002a9f5ade3003864130b28108000000002ac7d2c99003863ecb8bd9df000000002a84a5dd0003863c30ed1801000000002a95a00c30038641e204880c000000002a99a192b003863e56a43c02000000002abb884b0003863dc72600c8000000002a9be5691003863c2e22cb90000000002ac0862c5003863dcd96a2b7000000002ae146236003863d62fae46a000000002ab0f7d1100386429a44352c000000002a99180c90038640b4e1e3de000000002a9a4a934003863d3bf0861c000000008026719c600a92baa2a88c06000000008014fa03e00a92ba85f280f9000000008003864a500a92bab7a7005f000000007fb9b7adb00a92c236831c37000000003332253180043ab2d65cc34f000000003347a38150043aace9fda8ee00000000334ba9cc10043ab25f3e2829000000003336bceff0043ab26787317500000000334d8fdcf0043ab19dfe29b8000000003313da8840043ab46595bec5000000003340022d60043ab19c3df59900000000330b88aa20043ab184bd7f05000000003317ea5110043ab00394158b0000000033379a9bb0043ab46781f1140000000080069a20400a92be12a7a178000000008002e173b00a92b9ef4df39c0000000080016bf5800a92bdd72f7f80000000007fedc20ed00a92bc3da01501000000005569579f20070c7bfaa052ce00000000553f888d40070c7e4406527b000000005560c137b0070c7bccc2385f0000000055552e1e10070c820318c98600000000555fdf0fe0070c7d92ed0138000000005539fb0640070c7c7556812f
def cp145 : ℕ := 0x405fb6cd3005533349b63e640000000040217e71e0055334ab79d47700000000403d296d900553315b7ee4d700000000404300d750055333f9a6007a000000004055b5b43005533217d5a6ed000000004009fe65a00553371fef210b0000000040104664f00553341938fc9a000000004013ad9cd0055336025ab19700000000556c27acd007199cce5a9edb0000000055839d4e4007199c7a4ac84a00000000556805348007199af8aaa4c70000000055b5fca970071998cccbb12a0000000055bfb4bed0071997631601c80000000055b78c07b007199c2c7baf77000000002ac05fa9d0038ccf22924286000000002ae8dba890038ccd8ca6288b000000002aa5af06f0038ccafec044a7000000002ab6a5c3c0038cd002b18059000000002abaa73340038ccc73116a2b000000002adc90b0a0038ccc6bd47320000000002abcec3480038cca83527f1b000000002ae195cc30038ccde343345d000000002b02535820038cccfff94a83000000002ad1fa2410038cd00aee5c1a000000002aba1d46f0038ccebd711b53000000002abb52dac0038ccbdf2eeb9100000000808986c4100aa665cb6777400000000080781526500aa666e40dacc1000000008066a0b2f00aa666ecaca90f00000000801ccb02300aa66d018ba145000000003359cc4a00044291e7d625ed00000000336f44d48004428ad712242600000000337350003004429146211e7300000000335e5e18000442904943ac290000000033752eab6004428f071e804d00000000333b7ab8100442921719a118000000003367a314a004428f740b285b00000000333329cd5004428f67de739d00000000333f91488004428f09afb73f00000000335f40daf00442934b8ee50a000000008069b532d00aa66a69a55f6f000000008065fc19200aa666310ea3870000000080647f49300aa668a51fd4f1000000008050d70a600aa6675dd9966e0000000055ab65d350071998c8874fad00000000558195d20007199ae02d90de0000000055a2cbabd0071997d83362cc00000000559737c7f007199deb1110620000000055a1f5f7e007199c17596dd600000000557c128e9007199b1a5aacc6
def cp146 : ℕ := 0x4090edc3c0055d09e3291946000000004052b3da90055d0af400a71300000000406e61e260055d08446ff6c100000000407439d220055d0afab291ad000000004086ee50d0055d0905078f2e00000000403b2c5c10055d0bebfbf197000000004041792d50055d09df2122f7000000004044dd47a0055d0b266bab950000000055adc4aad00726ba9fd606b30000000055c53b26400726ba738889f90000000055a99ad9100726b74f0c2a660000000055f79ec0e00726b79f37e83f0000000056014ceeb00726b43d8634030000000055f9281af00726b9cdb3c0c4000000002ae129031003935d01d0912f000000002b09a3e2c003935b332184cd000000002ac67f951003935a4f1c560b000000002ad7751b0003935f160a8fa9000000002adb74eba003935b3133a890000000002afd614c0003935bbf09ef02000000002addb543400393585460818b000000002b02611ac003935c28c17600000000002b232260d003935c051cf8c6000000002af2c88cb003935eef6a99e8000000002adaeec2e003935e3e1267ce000000002adc2698c003935bd2ca12cf0000000080ebee8b600aba11c480b4b30000000080da7bca400aba12a026be950000000080c9141a300aba153cec0ff800000000807f3004d00aba186b4914d800000000338126bf80044a6fd6cdffa6000000003396a18440044a693a6d5b1e00000000339aa7e170044a6eb27648d0000000003385bb7340044a6ed029d2f900000000339c8f8c90044a6e424d390d000000003362d7c240044a708b84c36a00000000338f0114f0044a6e18b83b3a00000000335a8766c0044a6df737f8ae000000003366f4a3d0044a6ec05153e30000000033869e6de0044a71daed9d490000000080cc1a1fd00aba15cf250add0000000080c8677e200aba12e428b2250000000080c6edacb00aba15eeb338c00000000080b33f2a000aba136adba2560000000055ed005db00726b61a3e3e620000000055c32eae200726b7d86a0f0b0000000055e46d11200726b68b5db7440000000055d8cbc7000726b9edbdf9460000000055e39536c00726ba5bd0cf050000000055bdb159f00726b94547cb1c
def cp147 : ℕ := 0x40c1cc45d00566e0e2c14016000000004083948ac00566e262587e9100000000409f4721d00566e09d1f1fcd0000000040a51798300566e1d27f0a920000000040b7c966300566df530d520400000000406c0a5e500566e2d0941e0b0000000040725527b00566e05aa35efa000000004075b930000566e19f17561d0000000055eeecb7900733d9266d81dc00000000560660ef600733d88718db000000000055eac751100733d6b8e4ee7a000000005638cd1a600733d76b096cdb0000000056427584300733d2e1f1a53700000000563a4a10300733d71eadb0c4000000002b01bf22200399ecb1b799fd000000002b2a39e3600399eadbfa483b000000002ae71354600399e98657c2be000000002af808d2000399ee479a2c5e000000002afc0c2bf00399eb1cbe941a000000002b1dfaf7200399ec26347fc0000000002afe490ce00399e78b974509000000002b22f4cc400399eb5d1ca3c1000000002b43b6e8500399eb641c6f56000000002b135a1bd00399edb3a9cdeb000000002afb815c600399ed383c16eb000000002afcb51e300399e9fac6ec0800000000814db0a2b00acdc0c4b2226a00000000813c2d7f000acdbe579f9d4f00000000812acf84d00acdc2e850a7050000000080e0f400400acdc7cd71a76e0000000033a837188004524d68b5321c0000000033bdba23f00452487656e00c0000000033c1c33fb004524e7dd45ba40000000033acd0a4d004524d5c07d5170000000033c3a3950004524c928a3303000000003389f3bb0004525074b396e20000000033b617217004524cd0a187cc000000003381a72fb004524ea733d6eb00000000338e0de56004524e1cf1185d0000000033adb8ff500452517d278a5000000000812dd6a4200acdc3b3555e2100000000812a1e8de00acdbfadb0b0fe000000008128ac22f00acdc434d789230000000081150051d00acdc23c3675ea00000000562e2e30600733d5c9a375d100000000560455d8e00733d632fd6f300000000056259395600733d4c544d89d000000005619f5b4700733d8d7b24bad000000005624be61c00733d91e1a7b010000000055fed5f1f00733d71a6189e0
def cp148 : ℕ := 0x40f25956600570b8fa128d690000000040b41a19400570b8f5dae1a90000000040cfc8b3900570b6613713180000000040d5a513000570ba00850ed10000000040e8567f600570b76d34769d00000000409c9711700570bad567660a0000000040a2e38e900570b8b78937b40000000040a64cab200570bb02c8813000000000562fa71f600740f8efcfda050000000056471c06900740f8728e4b3100000000562b8695400740f77db0d35c0000000056797f70900740f5915b3db30000000056832f46e00740f28657630d00000000567b068e100740f756d58d34000000002b2222f91003a07ded6dc5b5000000002b4a9aa22003a07b77313813000000002b0771dcb003a079afec14c7000000002b18623e9003a07d68f6d4b9000000002b1c6a89f003a07b3dcfb923000000002b3e54667003a07b4907d835000000002b1ea7952003a077b526643b000000002b434f32b003a07ab02e4498000000002b641367c003a07b21bfc985000000002b33b558c003a07d3156083e000000002b1bd90b0003a07bfeb15be6000000002b1d15c69003a07a9321d76a0000000081aec7fd800ae17066aa2c2d00000000819d4aeb300ae16f3384447500000000818be2ae000ae171acadbad9000000008142096a000ae17707bafb0b0000000033cf12e530045a2e66910a160000000033e4930c70045a28df06704c0000000033e8958570045a2d903801ea0000000033d3a68060045a2d2881d95f0000000033ea79af80045a2c6bc767030000000033b0c5d670045a2f7bb3a3c90000000033dcedaec0045a2cbdc464e70000000033a88213c0045a2f763092a90000000033b4e365e0045a2dd594d7570000000033d48a5af0045a305f40f72800000000818ef067d00ae173cf79f37300000000818b3a0df00ae17024bdae51000000008189bf2c400ae172f65ff07a000000008176155eb00ae17163ff944800000000566ee9ae300740f5cd3dbc3700000000564515e2a00740f71f95faba00000000566651fef00740f55b2d979600000000565aae08800740f83686757c0000000056656efe600740f6eaec933900000000563f906a100740f6e522cf4a
def cp149 : ℕ := 0x412293a5b0057a91320296fb0000000040e453a650057a9108dd6e91000000004100075720057a8f7c889ddc000000004105e3f780057a932736a3770000000041189427a0057a90527f930b0000000040cccf4df0057a929ffa23b20000000040d31fffd0057a915cec83d20000000040d6846480057a92b52f3de000000000566ff3e0c0074e190749d8bb0000000056876c0e70074e19331d9f3f00000000566bcf9280074e16ce3c7cd10000000056b9d479d0074e175ba11e4b0000000056c37f83a0074e13523ab3e70000000056bb56f560074e182cb4f851000000002b424df48003a70ee94a90c2000000002b6abc70e003a70a92cebd91000000002b279961a003a709f75463ef000000002b388a101003a70dbfffa0a4000000002b3c98023003a70cbc66ecf6000000002b5e7d567003a70bd8ea528e000000002b3eca4e5003a707027dc3ac000000002b63739f6003a70a5595cc41000000002b84396d9003a70b1b02a383000000002b53e4565003a70efe19e2cf000000002b3bff64c003a70c08fffd16000000002b3d3c2e8003a70aa046198f00000000820f4a5ee00af523a42781e40000000081fdbc7d600af51f02d723f20000000081ec5495400af5218e86da3c0000000081a27f03000af527adaf3f3c0000000033f5a72fd004620e6bd5068200000000340b2991a00462095765c8d900000000340f2ca9b004620e2aaf44dd0000000033fa3d1c2004620da9695a520000000034111343b004620d84b44a570000000033d75c628004620ff6ebc7f500000000340383fc3004620d2c2ea0750000000033cf182b4004620fd936ecd80000000033db7834b004620df5da1bbd0000000033fb1beaf004620fd501956e0000000081ef62f3a00af523d1fcbaad0000000081ebb427700af521af6c16dd0000000081ea379dd00af524301412080000000081d68bbba00af52231b7dbbc0000000056af3718f0074e1606d2cfbb0000000056855e8800074e1661eff3f50000000056a6a5e670074e16e581f46400000000569afc84e0074e18a7802e9e0000000056a5c1f4c0074e184659980100000000567fe07380074e17a716409b
def cp150 : ℕ := 0x415277f30005846a47b5b9e300000000411438582005846a327ca00500000000412febc1a005846896814c09000000004135ca402005846ca6207a670000000041487703500584691a05cb660000000040fcae79e005846aa62f0c200000000041030060e0058469a318750c00000000410665f4c005846b3b51a3660000000056afcad6a0075b39a3eac1700000000056c749e490075b3b35e059330000000056aba917a0075b37eabf310b0000000056f9ac2440075b381a5a9b100000000057035ae4b0075b34d3a0be5a0000000056fb2d43f0075b38a2ed6b38000000002b6236b92003ad9ea75ba2bf000000002b8aac0bb003ad9bb9dc8634000000002b4787199003ad9ab809bcbf000000002b58723de003ad9d5eb8fe7f000000002b5c83b10003ad9d13f8df51000000002b7e6bd83003ad9cc43d61f1000000002b5eb7ff7003ad97c3327d6c000000002b8360e84003ad9b0269625c000000002ba4282e0003ad9c11bdfeeb000000002b73ce5f0003ad9efeeece9b000000002b5bf0bc4003ad9d8b074300000000002b5d26495003ad9aa3f1fa8f00000000826f0f92000b08d51c83ef5f00000000825d87fbe00b08d1c36e736b00000000824c1ec3a00b08d40aec06000000000082023bce300b08d76a94a78600000000341bf9b6c00469efc0cb056e0000000034317905000469ea0ea51d830000000034357a06100469ee6ec2763200000000342092ea600469efabcf56740000000034375f49200469ed81b8e99e0000000033fdb029800469f18eb360e0000000003429d268700469edaa82da0d0000000033f56131600469ef3b55248d000000003401c520600469ee260ecc6b0000000034216a46b00469f04f1e0b3600000000824f266ce00b08d4ede4c60300000000824b7764300b08d2bd1e407200000000824a0298400b08d6d89d1a6c00000000823651b6600b08d3d1d2ef6f0000000056ef124120075b377ce7155c0000000056c5379e10075b376a8ed2f70000000056e67becf0075b374d85bd1e0000000056dad3eb00075b39596616760000000056e5a02790075b3a5d0322e50000000056bfb84100075b386a0e3184
def cp151 : ℕ := 0x4182079ba0058e436e90d1ea000000004143cb4980058e4406d1984800000000415f7b6920058e41bec673e000000000416559f9d0058e45d423f1bc00000000417807eff0058e4283bad0a400000000412c4486c0058e451f72d1f50000000041328efab0058e42928774ea000000004135ff40a0058e46609636bf0000000056ef32c78007685ab5a26419000000005706b83d0007685d9b6abe470000000056eb13abf00768598668bf140000000057391c7e5007685aea8a0cd5000000005742ca92b00768577ece18f800000000573a9d38a007685b5dca16cf000000002b81ed347003b42fb5e96e4b000000002baa61c47003b42ca09284b8000000002b673c756003b42b8966c787000000002b78272a1003b42e1abda5dd000000002b7c3ae52003b42e47725ef4000000002b9e1fd09003b42d4d18ef04000000002b7e7383c003b429db8cb223000000002ba316edd003b42bf75bade3000000002bc3df673003b42d49845c0e000000002b938a47b003b4312b36aeb9000000002b7ba430b003b42df77615ce000000002b7cdd5af003b42bd052ef160000000082ce2f11400b1c877710ed7d0000000082bcb384000b1c86998a5e180000000082ab3ce8000b1c861cf1bef3000000008261637cd00b1c8b710b138800000000344208af400471d12d376fc500000000345788ddf00471cbacd5680000000000345b8b10d00471d04b7cbfd40000000034469f54200471d092919b9b00000000345d6de8b00471cedba97ff2000000003423bb38600471d22e6881bf00000000344fe2f5800471cf6da7d89100000000341b7009700471d09f3a21e7000000003427d0f7400471ceed95399000000000344779f0b00471d1e1f3b5230000000082ae4c22600b1c888e03a3df0000000082aa96eaa00b1c851642458e0000000082a92543500b1c89daf58a040000000082957aa9c00b1c881f5caa9f00000000572e769fc0076857d183b833000000005704ae243007685b7ee7b3d4000000005725e95380076859814d3a0700000000571a4132c007685b833137890000000057250c060007685c4131ba360000000056ff27a9e007685b087c8643
def cp152 : ℕ := 0x41b14e901005981e698a2bad00000000417308a32005981d01d4777800000000418ec988a005981e36dd565f0000000041949fbf6005982091f3c60b0000000041a748ef9005981c402681fc00000000415b859cd005981ee17e34ff000000004161cd18d005981bb273063a000000004165409a200598202f78311400000000572e3cbc6007757ed1804db7000000005745bf68e007758124d2966100000000572a113f7007757b0e6d04da0000000057781e5ef007757d577f3b53000000005781cff8f007757aa7776fbf000000005779a0fdf007757e340919d4000000002ba16cf5f003bac0af44eb9e000000002bc9e3b7d003babe0d1d8ecf000000002b86bda7a003babcccaeba33000000002b97aef4e003bac0beae83c6000000002b9bc01ae003bac06179ec64000000002bbda5ea5003babf9779774d000000002b9dfa265003babc425ed75f000000002bc2985ab003babd4772ffe9000000002be35b819003babd7e975207000000002bb30f06c003bac32e806ba3000000002b9b21900003babe70c3deac000000002b9c5ad1c003babc4f5f1e2300000000832cbca3e00b303d5a7ffc0b00000000831b2f8a700b3038d52b7b6d000000008309c84d000b303b8a4e52460000000082bfe83f300b303f7dc5e41a000000003467d8d8d00479b31ab137fc00000000347d5eed300479aed496ccd00000000034815d80600479b2b067bf3300000000346c6e8d500479b24cd439d60000000034833d7a900479b0a705d2bf0000000034498892e00479b3868be02b000000003475af95500479b09df6b26d0000000034413bd5200479b1a2083fe900000000344da0cd800479b0c891105800000000346d46a1700479b31519fa6b00000000830cd42ce00b303d4b0860ac0000000083091608600b3037f2998836000000008307a862800b303d93c83d830000000082f40a22c00b303e6655877300000000576d8226c007757c3fdfbf48000000005743ae282007757d89c6c1d5000000005764ebe84007757c14a71c3000000000575945303007757e61ea03e400000000576416e1e0077580904772d900000000573e24715007757c674099ce
def cp153 : ℕ := 0x41e045ce4005a1f9c15dea320000000041a1fc350005a1f78fa2bf610000000041bdc27d1005a1f9e849799e0000000041c391b97005a1faceb224d90000000041d63b27d005a1f6884362e000000000418a75f15005a1f8c48efaf2000000004190c6a24005a1f7849b62d000000000419437ed5005a1fb8a1f722100000000576cda99800782a309e837be0000000057845e69600782a59613512f000000005768b407900782a04c93be2a0000000057b6b7b8200782a09b35b6690000000057c067cb0007829d9a1c5d790000000057b83954e00782a141a81fd4000000002bc0be3a3003c1534a10fc91000000002be93233e003c1500fb0fad9000000002ba60c461003c14ed7cb8d61000000002bb6f5776003c151151385d0000000002bbb09be8003c1515fb8308a000000002bdcf36c3003c151656b92cc000000002bbd4314a003c14d1a3b8188000000002be1f0f1a003c151697c3f15000000002c02b2830003c1514b429096000000002bd2583d4003c154176a8e47000000002bba70ce4003c1509c97c9f1000000002bbba6f78003c14dd4c8037100000000838aaa1b500b43f3d13a82e50000000083791c44f00b43ef1fc0a887000000008367b68bb00b43f22bba689400000000831dc8f6800b43f346d3e6cd00000000348d69f4900481957441f8c90000000034a2f438e0048192149f21190000000034a6ece0b0048194aef3a3e7000000003491fbedc0048193ddcf5c950000000034a8c7b56004819192f91a1200000000346f1977f0048195d622f97a00000000349b453190048193e9618bf7000000003466cf88700481948870644b00000000347331428004819302d9dd9a000000003492d7bcc0048195701d7f0700000000836abbbf900b43f285ece52400000000836701ca100b43ee0cdec5b00000000083658dee700b43f25e54e43a000000008351fa6a600b43f57268ebbf0000000057ac1b63b007829f7f550621000000005782419cf007829f91a6d2830000000057a38bdf300782a0bd6ed950000000005797e50ad00782a300bcc7c00000000057a2b964200782a5c0310c0800000000577cbe93b007829fd430f511
def cp154 : ℕ := 0x420ee7d18005abd3ea9a0eec0000000041d0a74ee005abd3a53d94950000000041ec6d0dd005abd5e00de71a0000000041f243d70005abd85ec35edc000000004204e6e27005abd2be95c6940000000041b9208ea005abd4bdae153f0000000041bf6c1ce005abd269a98f640000000041c2dc780005abd63ecfca430000000057ab1201f0078fc80c0bf0f30000000057c2940420078fca36180e630000000057a6e99d40078fc4ec9c92320000000057f4eb02a0078fc4bf68ef5b0000000057fea65c50078fc41c7fb1a70000000057f66f08e0078fc5e8bcec67000000002bdfdcdff003c7e66bf87c46000000002c084dd5f003c7e28dee32e0000000002bc524944003c7e09fe2262a000000002bd613b40003c7e41ec1dea4000000002bda25ef7003c7e3f9027cab000000002bfc119f8003c7e46f1da299000000002bdc6231b003c7e052e95fa9000000002c0103795003c7e1f9f2d763000000002c21cc4d1003c7e365e5c9f1000000002bf17079c003c7e5dcaa6007000000002bd98e5c1003c7e3814a2ec8000000002bdac4b03003c7e0c204bbed0000000083e7fc45e00b57ab214fba380000000083d67219500b57a7387038680000000083c5088d500b57a971c52a0e00000000837b191ea00b57aa27e102430000000034b2bea0400489788014f4c50000000034c84575d00489746a5544120000000034cc462d40048978b8136f2f0000000034b74f41b0048976a2845fd60000000034ce190b00048973eb83741f0000000034947312d0048979eeeea4d50000000034c098bc50048976b978a4dd00000000348c25b440048977e9a3d8730000000034988406c0048975a6cd16f00000000034b827f1000489778a0869e10000000083c80860200b57a8a848242b0000000083c452ff500b57a5283f55f80000000083c2eb25e00b57ac0400f3710000000083af4985d00b57ac1eddb15d0000000057ea524fe0078fc4667a704f0000000057c07b0900078fc5016f58600000000057e1bf6440078fc4eb9356170000000057d61ac440078fc7a94746290000000057e0f31f10078fcb41071de00000000057baf56ab0078fc4b59a9c22
def cp155 : ℕ := 0x423d47f59005b5b157e6e1da0000000041ff0901f005b5b16c42fe8700000000421abdc5f005b5b006fb303300000000422096bac005b5b2fd3e014b00000000423343523005b5af6499ab0b0000000041e77cf7d005b5b163b485610000000041edc8ab0005b5af183e2fca0000000041f13e0da005b5b3fd45245d0000000057e8e28eb0079cee3b6b76d100000000580060da60079cef9e3484200000000057e4b61070079cea3c83d683000000005832bacc40079ceacca4eb4700000000583c765830079cea2e06a74600000000583441dce0079cec95653271000000002bfec4506003ce7956d1912e000000002c2736d23003ce75ce38d960000000002be408459003ce72bf31002a000000002bf4fa9cf003ce76ea496731000000002bf9114ce003ce77b962cdc6000000002c1afbbff003ce77ee005ae3000000002bfb46454003ce7286253391000000002c1fec35a003ce75291b04ab000000002c40b19d4003ce75e04c626a000000002c105e9e8003ce7a35597063000000002bf8741cf003ce76110ec9da000000002bf9aa956003ce735a57c6fd000000008444b2c3e00b6b63ed3b91270000000084332cd0f00b6b60e9939224000000008421b25d600b6b5f8722b1fb0000000083d7da88a00b6b654842c12c0000000034d7d994b004915d1cb0cdd00000000034ed5b63b0049157f5a610fa0000000034f15609a004915af933bec60000000034dc618e2004915967f60c860000000034f33354c0049158649275a50000000034b988690004915d59850cac0000000034e5aadbf004915977d632b90000000034b141f51004915ccd73ad610000000034bd98af20049158ec6493e10000000034dd3eacd004915b42edf610000000008424c4ed600b6b62bb9b673b0000000084210bfd300b6b5e7cd7dad500000000841f9fbcb00b6b646980ffd200000000840bfbd3900b6b64044054900000000058281be240079ce91e1b02dd0000000057fe4c9610079ceb69c0fe9100000000581f874a40079ce9426b6dcc000000005813ebdba0079cedfae4617f00000000581ec1f4c0079cf113d7d2790000000057f8cee7e0079ceccd30f340
def cp156 : ℕ := 0x426b58015005bf8eadecf7c600000000422d1172c005bf8d1b676502000000004248ce080005bf8d66f3677500000000424ea8574005bf90a465df9b00000000426153984005bf8cc49612960000000042158a018005bf8e11b9665c00000000421be09ef005bf8e1dab54c300000000421f49641005bf90503011cf0000000058264a1b6007aa14a740aefc00000000583dcb261007aa16a0f825ac00000000582226451007aa12827b9116000000005870228ea007aa114556291f000000005879e058f007aa111fb71455000000005871a9020007aa12e916e02a000000002c1d764cc003d50c29135c06000000002c45ed459003d5099563cf68000000002c02bbcdb003d505e572ba3a000000002c13b36ff003d50b35d8f43e000000002c17c7385003d50b64131528000000002c39b01ae003d50b433e24b5000000002c19fce8f003d5065a2418bd000000002c3e9d266003d507c3d5daea000000002c5f623c3003d50869f0c26f000000002c2f14090003d50dc66412df000000002c172c547003d50a3bdd8d2d000000002c1860a40003d5070d9819770000000084a0d7c3c00b7f1fa219bea600000000848f41a6500b7f19276c17d400000000847dd73bc00b7f1b34d7d4f3000000008433f6ca400b7f1f1a7ad7ef0000000034fcb0e220049940e0cf73dc00000000351238b53004993d02ab404c0000000035162d5dc004993eba7438ed000000003501392ab004993d38db1cfb0000000035180a20a004993c0da57afe0000000034de6754f0049942becc2cfc00000000350a8970e004993eca95c5ec0000000034d612c79004993f2f0ada870000000034e26f862004993c93fde0de0000000035021a1c3004993fe7fe5001000000008480e202d00b7f1cbfa65e2200000000847d3437300b7f1ae241675900000000847bb9ca000b7f1dbfcd449d000000008468176c100b7f1db72379440000000058658b7c2007aa114357593a00000000583bb9472007aa12ee16bf4900000000585cf6833007aa1153b7e6a200000000585149af2007aa124dfcf32200000000585c2d003007aa183fe253bd000000005836357a5007aa1305d33d58
def cp157 : ℕ := 0x42991be3d005c96bfc732eda00000000425adb5d4005c96bb5c907eb00000000427695fd5005c96b967c7cc600000000427c6ec07005c96e7d09546e00000000428f13a75005c9693ee19a6d0000000042434fde1005c96bcf5a86dc000000004249a598b005c96ba69d5d0500000000424d11675005c96e812a946200000000586353981007b73ca7f93a2600000000587ad4d51007b73eabab71c400000000585f2f64d007b73a6f4f591d0000000058ad2aa64007b738f92bb1e70000000058b6e6531007b7385ec301860000000058aeadb8f007b739e0e36235000000002c3bf80d2003db9f8444dcf1000000002c646c886003db9c64f41771000000002c213e1a6003db995d14f6e7000000002c3236a60003db9ee232fa78000000002c364c8eb003db9f86a28fa3000000002c5835e31003db9f7dfc4a07000000002c387eb59003db99b994cd65000000002c5d24033003db9c38f987d4000000002c7de5c0f003db9c25f2d21b000000002c4d9b608003dba25699fb5d000000002c35b298c003db9e8ed0d7e4000000002c36e449a003db9ad0ba60a90000000084fc60b7800b92da80ab2ca70000000084eaccce900b92d47f083a750000000084d96582c00b92d735eb306c00000000848f837b600b92dac62783210000000035214fd2d004a1259b8a30fe000000003536d783d004a121b371b07900000000353ad2a4e004a124d216d1e9000000003525d7e0e004a121e99d095000000000353ca99ec004a120e7af7c43000000003503034cb004a126d44ec35900000000352f27811004a123520c00150000000034faaeedb004a1234e875e0100000000350708c13004a120111f9aa5000000003526b88c7004a124836525a20000000084dc6bc1e00b92d7cbcdb5b60000000084d8b940000b92d4e57ef7720000000084d74a1db00b92da32d25c590000000084c3a764a00b92da17a711280000000058a293d52007b739056bb7f7000000005878c18d4007b73aad57194800000000589a041f6007b73a3853320600000000588e4e71a007b73948a059a50000000058992e45c007b73e78d77316000000005873404b1007b73b4f384aa9
def cp158 : ℕ := 0x42c69b637005d34aeeff2abc0000000042885348f005d34902a788360000000042a41169e005d349a68d129d0000000042a9ecc33005d34d1b8598230000000042bc994b3005d349847fc0cd000000004270cd801005d34a59ea179c00000000427721e45005d349e885a6db00000000427a8d42c005d34ca97d970e00000000589ffe952007c4661f9669ec0000000058b775041007c465cb91060100000000589bd4046007c4628891c7bb0000000058e9cf7bf007c4611dc7fe0d0000000058f38e66a007c4613849a9860000000058eb5d4ba007c4645a5b94c9000000002c5a4eaa8003e2347d582f91000000002c82c49ba003e231b21caf31000000002c3f8ecf0003e22d11557862000000002c5082fac003e231a2df48d9000000002c549f63e003e233afb76e96000000002c768b680003e23439cd7fa5000000002c56d1be0003e22def8256c3000000002c7b785c0003e230b79435f8000000002c9c3b614003e230e8dc16d6000000002c6bee903003e23693a4225b000000002c54019f8003e231e5137b33000000002c553d451003e2304e4da4ad00000000855755cd700ba6963fe8fe86000000008545c9dde00ba691f678254800000000853465a7600ba69559ae7dd10000000084ea7d79100ba6979416d265000000003545ae68c004a9098e1b8aec00000000355b403be004a907d8c0d0bf00000000355f34b50004a909866fb1c300000000354a3ef8a004a907b69716030000000035610eaf1004a90642afac3000000000352764bb5004a90b666bddb9000000003553887bc004a907c7a66f4d00000000351f193c4004a909cab2f86a00000000352b70146004a905e979528a00000000354b1b42c004a9095b550c6900000000853768e3800ba69548e94258000000008533bb2f800ba6936d0567a8000000008532400c200ba6961e2d205900000000851e9eaca00ba696500aa9ab0000000058df3722e007c460d316c25a0000000058b567892007c463120bf5030000000058d6ab92e007c462efa5c2000000000058cafab28007c463078a3aad0000000058d5d8bf1007c467d6daf7fd0000000058afe51b5007c46370f8c7fd
def cp159 : ℕ := 0x42f3cc3af005dd2a70250d330000000042b5846fb005dd28920901ec0000000042d13c89e005dd27e5aa49a50000000042d71631b005dd2afb22bff00000000042e9cc081005dd296c4554ae00000000429e026e5005dd2abda40f540000000042a451b87005dd292f46d6170000000042a7bd448005dd2bfa2f29950000000058dc3f6df007d19011f268a80000000058f3b7bfa007d190230f3b630000000058d80f8dc007d18b4f9ec2bf00000000592615ed5007d18c428a219200000000592fcc417007d18a810f43ae00000000592797ef7007d18cee20b058000000002c786cc2c003e8c8f204ce20000000002ca0e7a5c003e8c739c850f9000000002c5daeb22003e8c1eb202624000000002c6ea5abd003e8c718011ea1000000002c72bd5eb003e8c81ea3344f000000002c94a7013003e8c822cd298e000000002c74eec86003e8c229b7280e000000002c9992f6e003e8c468fdc669000000002cba5eef4003e8c6914fcf0f000000002c8a11730003e8cc17089641000000002c7220fd7003e8c6a266990a000000002c7360944003e8c5e887cdd60000000085b1ab74600bba529ec5d4800000000085a02dd7000bba5177a6039c00000000858ec53a900bba53e173185f000000008544e253900bba573e7b8be7000000003569d4050004b0ef3b7f99a600000000357f6aadf004b0ee94e6a25600000000358359655004b0eeff19c52300000000356e61954004b0ecba7ad12000000000358534db9004b0ec0f76769d00000000354b83509004b0ef8bf7f632000000003577b8bb6004b0efc8b5b29800000000354340efb004b0efecfb25c200000000354f91675004b0eaa77af23600000000356f43ed8004b0efb3c572c4000000008591cea9400bba552dc91c8700000000858e1dc0800bba529b8c2ac500000000858c9aa1600bba538d2bc1dc000000008578f9ce600bba53dfd9733a00000000591b76202007d18a591c36620000000058f1ab70a007d18dab154d91000000005912ec048007d18ccb38418e0000000059073dbd3007d18d719630050000000059120e8a5007d18f5be474ef0000000058ec26fcc007d18d997611ed
def cp160 : ℕ := 0x4320b6381005e70a4894b59f0000000042e26b21d005e707afb7e8560000000042fe2fb1a005e709c37fda690000000043040108f005e70b02984ebc000000004316bac5b005e70a521973d30000000042cae8dcb005e709cff396350000000042d1393ab005e7087bf8e14b0000000042d4a74eb005e70bd6dc38160000000059181faae007deb9fff45eda00000000592f9c917007debb148553c2000000005913f2688007deb5d0638d9b000000005961f693c007deb6475db0e900000000596bb67d4007deb6a65c1f4c0000000059637a8a6007deb760afda17000000002c966796f003ef60455e0d34000000002cbed9240003ef5c7dbed1f4000000002c7ba1351003ef57681f5eb3000000002c8c986e1003ef5ca33b8f31000000002c90ac90a003ef5cdf6d1f1a000000002cb299552003ef5d973dd22e000000002c92df91c003ef57473019f7000000002cb786ddd003ef5a35d17fcf000000002cd84ede7003ef5b813b15a1000000002ca801010003ef60ed3f6706000000002c9010273003ef5b64ac8e93000000002c914f863003ef5a9dfb872f00000000860b8300900bce131444b15a0000000085fa0332f00bce117b31bb680000000085e89d2cc00bce1476610eb500000000859eb2dff00bce162d6f6f0c00000000358dc4bfe004b8d607a631fe0000000035a35878b004b8d4ba47be6a0000000035a749a39004b8d5ad43ab7a0000000035924f96d004b8d2ee2283ab0000000035a9232b7004b8d252c8bf8f00000000356f75a13004b8d6af124ffd00000000359ba3e47004b8d559d9d14b0000000035672bf44004b8d57596b6c60000000035738503c004b8d2162197cd00000000359332243004b8d5ee859b8c0000000085eb9f14c00bce1418884bd40000000085e7f400600bce12ce12551e0000000085e66c2ac00bce12b25037120000000085d2d700500bce159a5c127f00000000595755caa007deb427be1ca700000000592d8c62c007deb7bf8f241300000000594ed0838007deb7a8b411cb0000000059431ef0d007deb7989ca03700000000594df9df3007debbba33919d0000000059280abf5007deb85075662a
def cp161 : ℕ := 0x434d55bf1005f0e9aca5371e00000000430f0f452005f0e81a25d83700000000432ad23f9005f0e9d41a2d64000000004330a7417005f0ebe1e292c30000000043435bc20005f0ea0a4f0e3f0000000042f7913af005f0eb287322210000000042fde35b3005f0ea3846ca050000000043014a117005f0ebf2db605c000000005953a3ca1007ebe4e8ae467f00000000596b1eb55007ebe58e052bc800000000594f7a287007ebe18661e68300000000599d7406f007ebdfb6360a020000000059a73d6ef007ebe22d54b0e300000000599f0ad11007ebe4fa0c168e000000002cb42693c003f5f50bc5df4d000000002cdc9c9ef003f5f241f1d540000000002c995ed8f003f5ebe45eb5cb000000002caa581dd003f5f18eaefed5000000002cae70d57003f5f2d1405a37000000002cd05edee003f5f3d055b141000000002cb0a8ba9003f5ee4d9a6adb000000002cd54c243003f5f05f41e791000000002cf60f6c4003f5f0a00bf69b000000002cc5c2cb5003f5f6535f40be000000002cadd5754003f5f18f823b87000000002caf12857003f5f04886f04c000000008664c9d9e00be1d394f6aa520000000086534939200be1d1cfb155f3000000008641e8c1600be1d605f216f80000000085f7fd1a600be1d7701213000000000035b17ca1d004c0bd107758fd0000000035c70e1fd004c0bb45a12cd50000000035cb02c00004c0bcfa7e136a0000000035b607061004c0b9deb124b90000000035ccd29ed004c0b77c8408a10000000035932cd7a004c0bd92d0ef010000000035bf57dc9004c0bb843d12d200000000358ae253b004c0bc28dbbce000000000359740e2d004c0ba0030f8ac0000000035b6e9dd9004c0bceec5ac48000000008644e6fa000be1d4d518593f0000000086413f1d300be1d44295d84400000000863fb686900be1d3fc086afa00000000862c1c51000be1d5c6f58dc0000000005992de844007ebe013f1e6af000000005969143ed007ebe37e2d95c800000000598a58188007ebe35623320c00000000597ea13f5007ebe21935a4380000000059897bfe8007ebe630d3a88f00000000596390d56007ebe3a8602ef3
def cp162 : ℕ := 0x4379b4142005facb0780700e00000000433b6b254005fac8eaa5e7af00000000435728a0a005fac96db15b0100000000435d060af005facd5934a6ae00000000436fbafcf005facb9faaf792000000004323ec502005facbd10199e400000000432a405e2005facb4a6cc03f00000000432da35e4005facc2f0977ae00000000598ec9663007f910bf3d6c220000000059a64b57e007f912f99b66ac00000000598a9c1c8007f90c925fd9370000000059d89b8f7007f90c01ae02c70000000059e2637ac007f90e233df9870000000059da2909a007f90f330a7a7c000000002cd1ba20b003fc8b24b315fa000000002cfa2b834003fc8751929b43000000002cb6f33ed003fc822f305801000000002cc7ea082003fc87496b0790000000002ccc0453a003fc88e74cf891000000002cedf4833003fc8a5e332225000000002cce36630003fc8315edf2ec000000002cf2e3c1e003fc875dc86391000000002d13a74aa003fc87ae446f5d000000002ce350c30003fc8b2e481d7d000000002ccb69166003fc87ab495c10000000002ccca1e3d003fc857341b7e40000000086bd84b5000bf595e83d20020000000086ac060cd00bf594951251d800000000869a9e68d00bf597309611fa000000008650afc3c00bf597f5499efb0000000035d4f8b6e004c8a3fc9d90310000000035ea8995b004c8a20b3e41690000000035ee7bbf6004c8a335c8fc600000000035d986b6c004c8a1982f74e80000000035f05148f004c89efb7d696a0000000035b6aa7ca004c8a4d482ae2d0000000035e2d6cf2004c8a31461ab2f0000000035ae64a68004c8a4797d63590000000035bab716e004c89f9a4eb2e70000000035da65d9a004c8a3d52d06e700000000869da064400bf596d88209f2000000008699fb5b100bf596ea17b7d10000000086987130300bf59643da8e5d000000008684cbfee00bf5959cbad2af0000000059cdff680007f90ae13875070000000059a43bc89007f90fc569300e0000000059c57e5c3007f90f58e17ca20000000059b9c4371007f90d5cdb34e80000000059c4a559a007f912deb9405300000000599eb5d0f007f90f68178bdd
def cp163 : ℕ := 0x43a5c931600604ac318687670000000043678475d00604ab0735922100000000438342e5800604abc06feeee00000000438920ac500604afc5b1b00100000000439bccd3800604ac11b30595000000004350058f500604ade94893470000000043565916f00604ad44c0ea17000000004359bea2300604aebad7dd8a0000000059c98f673008063ccb8f54240000000059e115c7d008064003e0c9240000000059c569060008063a286600d2000000005a136ca68008063a8ba0f159000000005a1d2eaca008063b56decb5c000000005a14f1ccd008063bdf1c3e25000000002cef1f7980040321b0f18cb0000000002d1795800004031ee728bc70000000002cd4590500040318d5233525000000002ce552ce6004031e9bf99008000000002ce9664d6004031eb1893c5d000000002d0b56dc100403203f48f572000000002ceb98d2e0040318fcad3163000000002d104a18b004031e231a5ae2000000002d310bac9004031e02e4609b000000002d00b90520040322644c162c000000002ce8ccae9004031dd23d132a000000002cea0912d004031c6633c2a2000000008715bbd1b00c095b238bae820000000087043532000c0958067265730000000086f2ca08700c0959d8dd61eb0000000086a8e048d00c095bb696a3140000000035f840e6d004d08c3f687db700000000360dd5a56004d08b2b217aee000000003611c0376004d08aa129ddfd0000000035fccbac0004d0891ea3b07200000000361398318004d086f5845e0b0000000035d9f0089004d08c7eaea49000000000360619ac6004d08a2306d2240000000035d1a8d79004d08bd528cb0b0000000035ddfcd56004d0874fdc82f80000000035fdb1520004d08cd2db6f1e0000000086f5cec0b00c095a1acf1aae0000000086f225ea700c09595673efac0000000086f0a522200c095acce742220000000086dd0187b00c095a7b47cc78000000005a08cc4e800806387a1be26e0000000059df09f24008063da432f70d000000005a005002e008063dff60baa20000000059f48ae7100806398facf07e0000000059ff6988c008063e82ec735d0000000059d980a18008063c892920fc
def cp164 : ℕ := 0x43d19879f0060e8d86533ccb000000004393573d10060e8d26ab46cc0000000043af196890060e8eb7591b6d0000000043b4f2a580060e91b773b4b30000000043c7a37dd0060e8f0fb8c2f100000000437bddaa50060e913a1504610000000043822b6b00060e8f4635ee5100000000438593abd0060e915d8bc148000000005a04005a7008136ae0277f68000000005a1b85115008136db49451d80000000059ffd809d0081367cc454b0f000000005a4ddf4740081368ffd5115f000000005a579df8f00813690d496542000000005a4f614e400813699b3b37b2000000002d0c56bb500409b873e38a62000000002d34d1ce800409b6cbc2e783000000002cf19401d00409b070fe7361000000002d028ca3000409b5f4c80781000000002d069d17300409b557efe273000000002d288a6d200409b62c276119000000002d08ca72000409ae7a3faa8d000000002d2d84fbd00409b5b7cf7139000000002d4e485e600409b60412bd5a000000002d1dedadd00409b89177ea1a000000002d060275300409b43e1fb3d7000000002d074361e00409b3da1d233e00000000876d61c3600c1d1f77c8422c00000000875be2db700c1d1e17ef528200000000874a6e2fa00c1d1dc38db9100000000087008935900c1d20b6157ce400000000361b4cad2004d8739be4abb4000000003630e4583004d87332e1edfd000000003634d15ab004d873334fea1800000000361fde4f8004d872066bf269000000003636ac08d004d8702058a5230000000035fcfa527004d873870440f30000000036292ba74004d872e5abb9290000000035f4be832004d8756dd9618a0000000036010d411004d86fb89f76d6000000003620bd8dd004d8744d56dcd100000000874d7624400c1d1ec068412c000000008749cee8d00c1d1e55eeb14200000000874849e2900c1d1ede1efb7f000000008734ad14600c1d2014e4dcb5000000005a433f75900813670c423341000000005a19783f7008136b1eb0cc5a000000005a3ab70800081369d65bef83000000005a2f006160081368a51ca806000000005a39d9757008136c58b7d878000000005a13f3703008136b0a375b06
def cp165 : ℕ := 0x43fd2badb00618706f4419320000000043beeb506006187040279ebb0000000043daadeaa0061871ea8e8b5d0000000043e089b1500618758084f3610000000043f33a3db0061872c4d442cf0000000043a77623a006187553104eb00000000043adbe29e0061872112f2b880000000043b123012006187364f78151000000005a3e1ab070082099913492a0000000005a559aa0a008209b5504c70a000000005a39f38280082096c342965c000000005a880131100820996b5f2401000000005a91beccf00820993ce819da000000005a897754c008209756c74722000000002d295f62e004104ec73957fa000000002d51e18c3004104eba2b87d1000000002d0ea31c000410483d281b63000000002d1f9a678004104d6f8eb8cb000000002d23a9ea5004104c9df1abef000000002d459a8e6004104e32cffb0e000000002d25dfc040041047ac9df713000000002d4a8eefe004104c555a223b000000002d6b54a4a004104d2aa61021000000002d3afc03e00410502ff2e7fa000000002d2311202004104bf36bd69a000000002d244cc25004104a59b0320a0000000087c48ba6b00c30e6118c02620000000087b3071fe00c30e3696979080000000087a195ccd00c30e3d9fac116000000008757b792f00c30e8539a388300000000363e2ac06004e05cc3e5055f000000003653c5fb0004e05d29da744d000000003657af220004e05c4d0df3bb000000003642b839e004e05a3bbf52d70000000036598aa63004e0596649d50d00000000361fdaa0f004e05d2f72e62200000000364c04fb6004e05afd0eca7b0000000036179b40c004e05e45e26f25000000003623ea6e1004e058b0177573000000003643981dc004e05ca9384a830000000087a4a1d1500c30e5c25467e20000000087a0f867900c30e4d6036e5700000000879f7501b00c30e5c0ac921c00000000878bd0ebc00c30e54f860cae000000005a7d5a0190082095cb91cd8f000000005a5390b6f00820996342f18d000000005a74d5f91008209996a34852000000005a69226b9008209919384e07000000005a73f178e008209a8951ad97000000005a4e0b9050082099408871f7
def cp166 : ℕ := 0x4428836120062254a86234cf0000000043ea4233c00622544a22ffb2000000004405fd5f60062254429696c600000000440bdd4470062258c9c217ec00000000441e8bd4800622559a6e64480000000043d2cb2c50062258f095d05c0000000043d9117be00622554ab6678d0000000043dc76e890062256c0c390fb000000005a77e3e250082dc99f7d9b36000000005a8f625840082dcb0c38b136000000005a73b6d220082dc5797dbae0000000005ac1c31030082dc7cd538bbb000000005acb832120082dc83081c2f5000000005ac33c5ff0082dc67252ba63000000002d464728a00416e7868af539000000002d6ebddfb00416e4e19ca755000000002d2b80c1400416deaed3c18b000000002d3c7aea800416e4856fb209000000002d4089dbe00416e3974310f9000000002d627ae6500416e5418e766b000000002d42c51a300416dfdfff99e3000000002d6770b8300416e3b5714a3d000000002d88383b200416e4f5ce4aaf000000002d57e13dd00416e85ac66ec3000000002d3ff7f1900416e47c750de7000000002d4132ead00416e2bda4cd6000000000881b3042700c44ac0fa0bdb1000000008809ad68c00c44a9c5aca1ad0000000087f83f3e600c44aaefd08d5d0000000087ae62b4600c44afd03e23a4000000003660d18fe004e8453b67e6f10000000036766e7c5004e84603dad38300000000367a5ab89004e845daf0f52b000000003665662b8004e844558d1dd200000000367c364a8004e842f878aa1a00000000364282681004e845e00d072200000000366eb10b4004e844a78594ab00000000363a42242004e846c1aa380200000000364692e7e004e84188a987250000000036663fe3e004e8455b3c3de00000000087fb4e8d700c44ad98f8052b0000000087f79d50600c44aae524cbd50000000087f61f78300c44ad13e5179e0000000087e27447f00c44ab035a27c1000000005ab721a160082dc57ba032f2000000005a8d5845e0082dc91070240f000000005aae9883e0082dc8209c8955000000005aa2e66da0082dc7fbb26909000000005aadb55b90082dc963348ec7000000005a87d169a0082dc889c83839
def cp167 : ℕ := 0x4453932ee0062c39562f2aa3000000004415515420062c38d2cd62c300000000443107f490062c37c19ee80b000000004436e7bd10062c3c3ecbec1500000000444998fcd0062c39adffb4840000000043fddb8690062c3dc21514c4000000004404207480062c39cacbb7450000000044078407e0062c3ad2ee1500000000005ab14f97f0083afad63e1422000000005ac8c88500083afafbec204f000000005aad200620083af6217121fa000000005afb287810083af790bf9b31000000005b04ebe280083af8ba7aaa4f000000005afca0b6c0083af5f8605b28000000002d62f66680041d7e9eeb90e4000000002d8b6faf80041d7c8febaa2f000000002d48336430041d768c433e8b000000002d593153c0041d7d3d608a0b000000002d5d411680041d7c86e5b2b2000000002d7f2d7550041d7d1eff899c000000002d5f7f7a00041d7984fc56b9000000002d842422a0041d7bbf289957000000002da4e9adf0041d7c901c62db000000002d74942cb0041d804ac99817000000002d5caf38a0041d7d6aa418aa000000002d5de32ac0041d7a0f26b3700000000088714a40400c5874270c25f000000000885fce2bc00c58736739034200000000884e5914c00c5872fa5990180000000088047bb3a00c5877ae973dc900000000368344e59004f02f71798b3c000000003698db338004f02eb9c566b900000000369ccd8e9004f02ff30ac526000000003687d68e3004f02ddec8e6f500000000369ea600e004f02c5c9baa9a000000003664f3faa004f02faf49b59b00000000369121445004f02e29a871a900000000365cb6ebd004f0314ed1981e00000000366907db1004f02c1b83a473000000003688aef7e004f02e9a404a940000000088516eb5700c587718443f6700000000884db971500c587378cb6bc900000000884c3911300c587511994ed80000000088388bfc700c5872948cfd0b000000005af0870f80083af5436274ed000000005ac6bb7b40083af851e7740a000000005ae8003720083af86a446a57000000005adc4f88b0083af89c84d1e3000000005ae71c0e60083af973bed6c4000000005ac13edb70083afa2763fb1e
def cp168 : ℕ := 0x447e5de98006361ded080f630000000044401cab8006361d8ecfe3c000000000445bd1dc9006361c27ee405b000000004461b3f400063621328899a1000000004474600b7006361d6d2c792c000000004428a5f2e00636224ab7297300000000442eee204006361f12d649000000000044325308f006362069889bdd000000005aea58936008482a64392cee000000005b01daeeb008482cbb44c596000000005ae62ffb400848275363f5a2000000005b3438c5b0084828d26242b7000000005b3df829b00848290f00e5a3000000005b35b32060084827b64c441b000000002d7f77ca30042415b07f2eed000000002da7fbe0100424161e93bedb000000002d64babfb004240efea4c8d4000000002d75b828600424159059da94000000002d79c94e7004241529dff481000000002d9bbbd16004241731156545000000002d7c028710042410f7b3cfdf000000002da0aafdc004241412270867000000002dc1705d20042414da7c3f6d000000002d911baa60042418c72f7a92000000002d79380dd0042416342dece5000000002d7a6a40d004241271d5ea7b0000000088c6dae9e00c6c3c3cd20abc0000000088b5633db00c6c3c83e059050000000088a3f6f0700c6c3e1d8327a300000000885a1275100c6c412c5bc9370000000036a57efe0004f8192014210e0000000036bb17046004f818d2144aa90000000036bf06a40004f819671b47080000000036aa144ba004f81867ef93670000000036c0e0913004f8162aab69fc00000000368732def004f81a7a2298db0000000036b35fbab004f818daca33e100000000367ef175f004f81b1892f14900000000368b45b13004f816a8eaeb9d0000000036aaec492004f8190847fad70000000088a703dc600c6c4037bf38d60000000088a34e2bb00c6c3c8002c22c0000000088a1d09f800c6c3ec1587d6100000000888e24e5800c6c3c9176dc38000000005b2993dd60084825b8c6b838000000005affcca010084829c58ea90b000000005b21105dc0084829a351b3d7000000005b155cebe0084829314f3af2000000005b202d9f3008482afe3cc650000000005afa4c26d008482ab95e3e3f
def cp169 : ℕ := 0x44a8e50b60064003923b708100000000446aa16380064002a526a17d000000004486588f00064001b36f0cd200000000448c39e1d0064006932f7dce00000000449eeacc10064003ecfe91d1000000004453292910064007042ae7e4000000004459760360064004e5c1ecba00000000445cd7f08006400589d85343000000005b230b41a008555c3e390661000000005b3a8fe28008555f1a162e78000000005b1ee16ff0085558e3149e3d000000005b6ce698e008555988e1ee1a000000005b76aaee3008555af1936583000000005b6e6cad9008555b28eb2f9d000000002d9bd13310042aaea1c09361000000002dc457bf60042aafa1987711000000002d81118ec0042aa752ba1b69000000002d92128250042aaeb9569d8e000000002d96228dd0042aae0e4da8c7000000002db8155b20042ab02aeda505000000002d985fbfe0042aaacc2c9507000000002dbd064b00042aad745063e6000000002dddcab320042aae0211d116000000002dad6f4f10042ab062f8ddfc000000002d958fcde0042aaec1721885000000002d96c60150042aabef25849700000000891be998500c8007a263c4fa00000000890a6b48100c80065da89e0c0000000088f903e7400c80091c3822e10000000088af2201100c800cc27fd0690000000036c7887c70050004ee66f3090000000036dd19d4f00500031045fe430000000036e10e8080050004d44f0d2a0000000036cc1b8300050003abaad51b0000000036e2e53490050000d6eebfc80000000036a935c030050004bb412ca00000000036d567a7d005000449606fb80000000036a0f68f20050005de96049e0000000036ad48bb50050000f575e3a80000000036ccec8cd0050002b0813e590000000088fc0e34700c800a966658650000000088f860cf700c8008d2c07e8b0000000088f6db45500c800938561f4b0000000088e3307f800c80073d476015000000005b624b2b60085558a5175223000000005b387cfe5008555b1215e328000000005b59c51fa008555bf9a146d9000000005b4e106c9008555b3eb79d87000000005b58dd349008555c1fe34edf000000005b32ffde4008555ccf5aedc6
def cp170 : ℕ := 0x44d32ca3500649e930fe7237000000004494eb88500649e8de4811c70000000044b0a0e9c00649e77fe8d4120000000044b683a4600649ecb119e7cf0000000044c934f3b00649ea232e60f500000000447d787e700649ee71f41aa1000000004483c205800649eb8ce73b84000000004487210ce00649eb7fbbfc96000000005b5b6e860008628f4814964f000000005b72f0c0d0086291967090cf000000005b5743de0008628bbadfad67000000005ba54e0af008628d928a3b4c000000005baf100e7008628e6dc5f3df000000005ba6cc001008628d4859efdf000000002db803386004314840624c15000000002de089c3000431493bf56278000000002d9d427a70043140a9e7a14a000000002dae45f8e0043148adc03658000000002db25286b0043147309da1f7000000002dd44a749004314a81f33de8000000002db48bf5e00431430f8b8e5b000000002dd9375850043146d6eb60f8000000002df9fea8d004314814779775000000002dc99fed70043149aa6a7469000000002db1c2bd700431489665afa7000000002db2f632700431451fbfe2a90000000089708031d00c93d49af0f9d300000000895f018e700c93d340b47acf00000000894d9305200c93d453f76fc9000000008903b878e00c93d9b2720f240000000036e95ba5500507efe65d47cb0000000036feeafe200507ed8a722f65000000003702e07f700507ef863e0e230000000036edf120500507ef3569f085000000003704c1d4400507ee036f69b80000000036cb103be00507f16724eac00000000036f739adc00507eefb4f2d7d0000000036c2c74f200507f043568c8b0000000036cf1da5e00507ec5457c37b0000000036eec448300507eeb805abbc000000008950a521c00c93d7a2f28cd800000000894cf6f9300c93d5b0159c7900000000894b6f2cb00c93d58f61f996000000008937c1f6a00c93d2ffa4d0a8000000005b9ab178d008628c65e124bc000000005b70dd80f008628d7903eadc000000005b9223b5a008628defa3f106000000005b8677c08008628f3e5b51d1000000005b913e088008628e996353da000000005b6b64c5e00862903bc74d46
def cp171 : ℕ := 0x44fd33a2800653cfbe0f5fd30000000044beeef6100653ce937c7c420000000044daa978400653ce6879eb940000000044e08bd6200653d382c5ad1f0000000044f3408f300653d1c59541470000000044a7806b700653d536cd23660000000044adc50a200653d12b3aed4c0000000044b125ed100653d18c223fde000000005b937872e0086fc2cf3e9a7a000000005baafdbe60086fc5da4aa25f000000005b8f4e0aa0086fbf54a1367f000000005bdd555df0086fc07f4f80de000000005be713abd0086fc078aaf602000000005bded69320086fc0fa661c67000000002dd40c03100437e2ecfc5065000000002dfc8ca6f00437e28609c656000000002db94650400437da2a4941d8000000002dca49f3300437e236bb6808000000002dce5960b00437e167fcb4a4000000002df04f3b200437e438aa3661000000002dd08df5a00437dc206d6ed2000000002df53c22300437e091e584ec000000002e160162f00437e151a9e31a000000002de5a4f6100437e373b5b422000000002dcdc4c4400437e1aa23253d000000002dcefd1a700437df5a03aac80000000089c48da8400ca7a18fdd32d40000000089b3123cd00ca7a0faf245780000000089a1a052c00ca7a144acb2fe000000008957c3a0f00ca7a6210edb5500000000370af71960050fdaa88bf2620000000037208cc990050fd9c8de37aa0000000037247ce030050fda7eb92b9900000000370f8ec290050fda7c83d314000000003726662660050fdad96c65ee0000000036ecab97e0050fdc239b7bdf000000003718d80480050fda6d5451e80000000036e4675590050fdc180699210000000036f0bf5fe0050fd89166c2be00000000371063dae0050fda701a4e520000000089a4b40df00ca7a4f4dc83390000000089a10599500ca7a2f0d02e9300000000899f7acc300ca7a21642296100000000898bcf65500ca79ff49c2b72000000005bd2b991c0086fbf805ed558000000005ba8e78be0086fc10b9acd7c000000005bca28af60086fc04d71e5f2000000005bbe7e9db0086fc20e8837a7000000005bc94bb9e0086fc306b92a88000000005ba36fb430086fc401de1baa
def cp172 : ℕ := 0x4526fb95d0065db6c343ca2c0000000044e8b731c0065db5acba387b000000004504744850065db61d92086600000000450a53ea00065dba908b122500000000451d14dc40065dbbbc60e9700000000044d1455ce0065dbb84fda3230000000044d78a1200065db781fd0d620000000044daeafba0065db7e2de377e000000005bcb320700087cf7ddca0656000000005be2ac3b80087cf848c4f938000000005bc706a400087cf42718b77d000000005c150c4080087cf4ec46d071000000005c1ec9be80087cf4b391beef000000005c168f5b20087cf5d6d4a83a000000002defe5ec00043e7cc68760b5000000002e1864afd0043e7bebc3cc78000000002dd525ad90043e754e222b2d000000002de62613a0043e7c93d0094a000000002dea3391d0043e7b52a30925000000002e0c2ce920043e7ef58cfe24000000002dec6838a0043e7610d66d03000000002e1118ec70043e7b1b4ae917000000002e31db7580043e7b33c5c511000000002e01817850043e7de91a4517000000002de9a0e160043e7c08a96e78000000002dead47470043e78963cb6fe000000008a182117600cbb7076727636000000008a06a277500cbb6f17f6b62a0000000089f52cc2c00cbb6e7ceb7be30000000089ab59ef300cbb75b900466200000000372c61d2700517c6340c014b000000003741fb20900517c62f204db2000000003745ed30100517c75d119921000000003730fc54000517c6b0b5216b000000003747d38cf00517c707eb740100000000370e1b6cb00517c8dfa3e72f00000000373a4636000517c6c99790d0000000003705d36a200517c7f3986a4c0000000037122dfb600517c5076663d6000000003731cd34700517c5a73c2afa0000000089f840f2b00cbb7248416d4f0000000089f49eee400cbb733e5df6d20000000089f30b1bc00cbb703d454aa00000000089df5f43f00cbb6e00703fe4000000005c0a6d58e0087cf32db748fe000000005be0a09600087cf5f7d02bd5000000005c01e2c9a0087cf57e4676bd000000005bf6379890087cf6f9525483000000005c00fdb7a0087cf64760325e000000005bdb2437f0087cf7dfd47c34
def cp173 : ℕ := 0x455087b67006679e35a0699c00000000451247abf006679e2641768400000000452e01504006679dc64cf0bf000000004533e0a8e00667a22536f8ad0000000045469a98d00667a1a6d7c7c80000000044fad644100667a41b199ab7000000004501199fd006679fc6996c0f00000000450475bb8006679f00d80aa1000000005c02966c10088a2c321cd3c1000000005c1a105c60088a2c8ec92d7c000000005bfe6833b0088a27ce52b3d0000000005c4c76a070088a2aabd82f3d000000005c562e7a60088a291a7265fa000000005c4dfd7cc0088a2c7b455877000000002e0b9d4d700445182eef7d53000000002e34195190044516a9fc2403000000002df0d7fb2004450f801f151d000000002e01d4a460044515de1b36a6000000002e05e70b20044515cab71468000000002e27dc13c00445186513e752000000002e081e09d004451117f0a3c5000000002e2cc7c8f0044514783200eb000000002e4d94ab2004451708ddefbc000000002e1d307d9004451750064584000000002e0558b9e00445178c3bcadc000000002e06878100044512f495151c000000008a6b3aead00ccf3fb990fb3a000000008a59c016b00ccf3f41578061000000008a484864900ccf3e2e2cc3dd0000000089fe6e2da00ccf43a7b3634300000000374d9c28b0051fb1f3570f2f0000000037633bd770051fb37098eea30000000037672c93f0051fb44e6c78470000000037523dd9e0051fb425a5adba0000000037690bfa10051fb251f9a0ce00000000372f5dc550051fb6853a322c00000000375b856330051fb3af89c4960000000037270f5f80051fb41706847b0000000037336a1270051fb131feab5b000000003753069140051fb12903b782000000008a4b5dfa800ccf4250ba0453000000008a47b438a00ccf416d7133d7000000008a462854d00ccf404b786f31000000008a32770bc00ccf3cc724fb60000000005c41ce5270088a26b2a1f4c1000000005c18097d60088a2b60267cd1000000005c394c1c90088a2afd844a3d000000005c2d9fbd10088a2c2f9a8ec1000000005c3868e060088a2c37978019000000005c128509e0088a2b5949d812
def cp174 : ℕ := 0x4579db3000067187a62c3bdf00000000453b9281200671858569cd0c0000000045574e7350067185b03fda6800000000455d32d00006718b42c0a9dc00000000456fec723006718ab614943700000000452421949006718b985921f900000000452a633410067186d5ac6fa100000000452dc4bc300671875eb07365000000005c39a6ad100897611f36649f000000005c51280440089763444092b8000000005c35808f1008975ea7849df5000000005c8385839008975f4485c19f000000005c8d41cb0008975ec17c08b0000000005c850e5c800897619063c6ca000000002e27245a50044bb26183c6e5000000002e4f9fc2c0044bb0b8cd4af2000000002e0c65b180044bab48fba992000000002e1d5dce70044bb09170c753000000002e216d1ba0044bafc419ffc5000000002e436a5190044bb454901b1a000000002e23a9adc0044bac6740e184000000002e48505990044baf0931ed21000000002e691bfc00044bb14e0d7124000000002e38b9bbd0044bb20beab014000000002e20e0ed10044bb207ce22c8000000002e22153510044baec1c07625000000008abdd462b00ce30f59f7cdca000000008aac596aa00ce30ee0570c92000000008a9aeb44b00ce31014e161fa000000008a510bd9700ce3145230ea0f00000000376eaaa2c005279fa566be3a00000000378444d77005279fd280742b0000000037883928400527a18ca4168d0000000037734719a00527a092f9835000000000378a19a83005279fcf1d5d5a00000000375067a6b00527a319305e0f00000000377c9130700527a0b76a5a22000000003748197f000527a0bd9ca696000000003754782af005279ecbcc2b5d00000000377411062005279de0bb72a5000000008a9dfcc4900ce3133e855dd8000000008a9a4fa6400ce3118bc103d8000000008a98c551200ce310c82a76e8000000008a85132f800ce30d0ef04dcd000000005c78e1fde008975c6db26344000000005c4f19c7f0089760501606c0000000005c706391c0089761a4ae4050000000005c64aee5e0089760dc485e6f000000005c6f7a17c00897615c788c30000000005c499c964008976206299172
def cp175 : ℕ := 0x45a2f0ad90067b7091a4ce8c000000004564ac2140067b6f6ca311f50000000045806a2fc0067b701c9868eb000000004586457860067b737e241def000000004599032800067b73ea7634f700000000454d384eb0067b74ce312ddd000000004553740890067b6ea0045f24000000004556d79c90067b6fa861eb3f000000005c706e014008a497ab116251000000005c87e920a008a49852111763000000005c6c4cb96008a4965d01d8ce000000005cba4f11c008a4965cab717c000000005cc40a8d4008a495aa64df4c000000005cbbd6188008a49838dd7148000000002e42881a3004524daf4debb5000000002e6b03383004524bf1233df7000000002e27cdcec0045247a3cd6fdd000000002e38c54c2004524cc4391a9e000000002e3ccca80004524a0d7485b7000000002e5eceea4004524fd5e767de000000002e3f0e63b0045247ee4d065a000000002e63b6113004524acf3794a7000000002e84818dd004524d089f604e000000002e5420afa004524e1c5b126c000000002e3c3ee39004524befdc1d59000000002e3d73fd60045248dbe347c2000000008b0ffe9a500cf6e100295c0f000000008afe8320500cf6e06703cd80000000008aed15c3f00cf6e1cc3c587b000000008aa33c14300cf6e766a8928800000000378f86eb00052f8cc5c610a40000000037a521fba0052f8d2664db2e0000000037a9111ad0052f8d9ffcc610000000003794268790052f8e748757870000000037aaf6a320052f8d178e59ac000000003771439f50052f9022b04aef00000000379d723f60052f8efbba65a3000000003768f73c00052f8e36b9836f0000000037755c8970052f8ddcba0bee000000003794f2c280052f8c4ff6718e000000008af028fc400cf6e55fd5fc69000000008aec7730900cf6e28a7a941b000000008aeaf199a00cf6e2eac72fe4000000008ad741cc500cf6dfc4fa542a000000005cafa6a11008a49255015865000000005c85ddc7b008a4960f4cd316000000005ca72594c008a496ea52e685000000005c9b7c6ad008a498e9180f04000000005ca648287008a4998d1175a0000000005c8065020008a498d5477dee
def cp176 : ℕ := 0x45cbc11db0068558e5a99f6800000000458d7fa35006855881e89aad0000000045a9418fb006855a1f7751460000000045af196dc006855cb00b6b3e0000000045c1da621006855de4c2ede60000000045760c0f8006855df4aa96b900000000457c4d73800685592523688d00000000457faf9a90068559d35682f8000000005ca6e4dc4008b1d042d1a90f000000005cbe55252008b1ce479f4866000000005ca2b863d008b1cc3e8cdc75000000005cf0c2b5c008b1ce2c050880000000005cfa819a4008b1ce5351fd08000000005cf24888e008b1cfc0a7934b000000002e5dc27e800458e9babd2b72000000002e863eb2200458e83d0517cf000000002e43036d200458e286fdb956000000002e5400b9f00458e911862e93000000002e58078c700458e63cb31b2c000000002e7a0422d00458ea9f58d876000000002e5a4a90000458e46ad27378000000002e7ef22da00458e741bc1a9c000000002e9fbb30900458e8e7b164cd000000002e6f56cfc00458e92074ce73000000002e5777cf700458e7a1236fb9000000002e58a7a9c00458e346d216e4000000008b61ae14c00d0ab53523a592000000008b502e1d500d0ab3865e14ea000000008b3ebb79e00d0ab3a52c1ee7000000008af4e792200d0abaa84e8d5a0000000037b02e05b0053779ee27dd680000000037c5d283f005377c982b200d0000000037c9b961f005377b12c5bea80000000037b4d0d5f005377c63d3c0230000000037cba054a005377adeced300000000003791ed44a005377de88669ca0000000037be1d00b005377d04d5805f000000003789a1899005377c232fc2f70000000037960b2a7005377cd6497c930000000037b59d2ea005377a466bedca000000008b41cd2d300d0ab6da543621000000008b3e27d5900d0ab709e65673000000008b3c9911100d0ab531f405eb000000008b28f12a400d0ab3f2cdd43e000000005ce61dfd9008b1cb0da55cba000000005cbc520ae008b1ce03db8f9c000000005cdd908a7008b1cc9c994aec000000005cd1e92c0008b1cf0ded4d37000000005cdcbb06a008b1d130111cd3000000005cb6da789008b1d11ce3c571
def cp177 : ℕ := 0x45f45f3290068f43812a0e1b0000000045b619fdc0068f4236e983ff0000000045d1dbdcd0068f43cd4e205d0000000045d7b24ba0068f460514de920000000045ea736910068f474829920000000000459ea1f6e0068f4691073c460000000045a4e9ced0068f435818c8590000000045a84c49e0068f44177b7f8b000000005cdd04bc4008bf0710a21264000000005cf47e5a4008bf075d936f63000000005cd8d96c7008bf03555c425a000000005d26e3f06008bf054e45cdcf000000005d30a78ca008bf069b22e5ce000000005d286ad17008bf0726412f75000000002e78d5f4e0045f85fcacfa8b000000002ea1524ee0045f848a6bfee2000000002e5e13ad10045f7e01f27ab6000000002e6f1493b0045f856bd1251c000000002e731b5220045f82914245be000000002e95158870045f86606dccba000000002e7558fb90045f7f74aae0a9000000002e9a003560045f8231cd5637000000002ebacaf550045f8444951f0b000000002e8a691e60045f851ad8af82000000002e72890c60045f835b1fdb3e000000002e73bb2150045f7f8ba91ad1000000008bb2e27ec00d1e8889a318c0000000008ba15c7bd00d1e855f76b7a8000000008b8ff4ab100d1e882202bca3000000008b461f2bc00d1e8ec81f1a280000000037d0ab3920053f6883a797410000000037e6498200053f69ac8523640000000037ea399900053f6a63c928090000000037d547ff10053f697de2c16f0000000037ec19c090053f68880f30ac0000000037b26e1a20053f6d5ec970660000000037de984240053f6b1dc3969a0000000037aa1fa760053f6aef104cc20000000037b682b120053f6a05d780300000000037d61a08c0053f68c7defe78000000008b930129700d1e8a12314a61000000008b8f5d37e00d1e8aa0425a59000000008b8dcc49600d1e883bfe6291000000008b7a2826b00d1e87e4c99fe8000000005d1c4326d008bf0324c17d08000000005cf277836008bf0633539d71000000005d13b9da3008bf05b848cde6000000005d080a542008bf062d567133000000005d12da28d008bf07ce9b8a75000000005cecf9d01008bf07c6ebc32c
def cp178 : ℕ := 0x461cccb570069930020a5f680000000045de834f7006992dabf611a30000000045fa3f866006992de0aaa4a30000000046001574d006992ff60d009b000000004612da0aa0069932171c4cdc0000000045c704f3d0069930796be8320000000045cd4cd9d006992d44c2d3020000000045d0b472d006992f44eff7fb000000005d12e1a34008cc3fd55ae3dd000000005d2a5dd3e008cc40c135acab000000005d0ebb879008cc3d608f3d6f000000005d5cc717a008cc3f9706359c000000005d667f8fd008cc3e290da967000000005d5e43a50008cc3ee7bf695a000000002e93c382e0046622244b39e7000000002ebc40e390046620f2828a94000000002e790296a004661a7f813357000000002e89fbdcf0046620099c2a26000000002e8e07d49004661e7706ca8e000000002eb00b56e0046624914efa3e000000002e90448c5004661b1faf6904000000002eb4f022f004661eefc94611000000002ed5ba4d30046620dbea1946000000002ea55b4b400466226aec3eb3000000002e8d7a7af004662077a9bdc8000000002e8eaa831004661c28b96aba000000008c03ad10d00d325d7bae2bf4000000008bf22a9f400d325b2f781f61000000008be0c179a00d325da1d6abb4000000008b96ec21700d326451f61f4b0000000037f1009db00547585d87c9b40000000038069ad8f0054758860d3d9600000000380a8555a0054757db9458170000000037f5983fc0054758170329b500000000380c6c8cf0054757beafe90b0000000037d2c0a5a005475c8442b5be0000000037fee9eb7005475a0b5fdd780000000037ca72983005475a312a8b830000000037d6d4be900547590ea51cea0000000037f66dca600547583aa46890000000008be3d1a9400d32607b76479a000000008be026e4700d325f5bdf1fde000000008bde98c4400d325da203123e000000008bcaf3f9300d325d259a9c9e000000005d5222cea008cc3c9553c50a000000005d2858f2e008cc40138e6caa000000005d4992665008cc3d688f9323000000005d3de7651008cc3efaa26063000000005d48b9558008cc411fa17f7b000000005d22d668c008cc40733d719f
def cp179 : ℕ := 0x463ff0b28006a1dd30a1e393000000004601a422a006a1da11fec3ab00000000461d5fc3b006a1da22e6e5d10000000046233f9d6006a1dea8cbfd09000000004636022eb006a1e04bd748010000000045ea29ae3006a1ddd8b75e950000000045f0719fc006a1daa12ad23b0000000045f3dd16f006a1dd97bc5248000000005d41bc3bb008d7d1656d438b000000005d59385ed008d7d24b93a443000000005d3d96151008d7ceedcbe830000000005d8ba67ff008d7d256d15801000000005d955bd58008d7d021b95ae2000000005d8d21c4c008d7d15471d250000000002eab340b40046bebb8721a3a000000002ed3afbd30046bea1cabc590000000002e9074a730046be473a6517d000000002ea16ac910046be93815333a000000002ea572a0b0046be6a0ccbeff000000002ec77504f0046bec737622a2000000002ea7b3ce60046be46238bfa2000000002ecc5f7770046be838099b8e000000002eed275b60046be994ef7105000000002ebcc687f0046beaad05eb45000000002ea4ea25e0046be9d5629866000000002ea6189c70046be52512bf2f000000008c49f652300d43b829103822000000008c38778f000d43b6c6524d5e000000008c270b61200d43b8746f6086000000008bdd3587700d43bf07f76f2b00000000380d20cae0054e4a230408fc000000003822ba7570054e4a2c087b26000000003826a846f0054e4a541ea3e8000000003811b6b590054e497111835300000000382887ad60054e484634812a0000000037eedb1e70054e4ce233d56100000000381b067320054e4aebafd0fc0000000037e68ce0f0054e4a8514b8100000000037f2f15bc0054e49f616d40c0000000038128d1150054e49c848f631000000008c2a1a60b00d43bb09594228000000008c2673ce700d43baed021a3c000000008c24e3c0000d43b8bacac0b4000000008c113cdaa00d43b7baa33819000000005d80fb894008d7cdae8af25c000000005d5734664008d7d1d8aabe9c000000005d786f370008d7cf8225ebea000000005d6cc2399008d7d09910ebbb000000005d7796f31008d7d36cceba62000000005d51b676a008d7d35c8e1232

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl0 : blockLoop ctr 8 0 0 (fun P => Nat.beq P cp1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl1 : blockLoop ctr 8 8 cp1 (fun P => Nat.beq P cp2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl2 : blockLoop ctr 8 16 cp2 (fun P => Nat.beq P cp3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl3 : blockLoop ctr 8 24 cp3 (fun P => Nat.beq P cp4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl4 : blockLoop ctr 8 32 cp4 (fun P => Nat.beq P cp5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl5 : blockLoop ctr 8 40 cp5 (fun P => Nat.beq P cp6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl6 : blockLoop ctr 8 48 cp6 (fun P => Nat.beq P cp7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl7 : blockLoop ctr 8 56 cp7 (fun P => Nat.beq P cp8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl8 : blockLoop ctr 8 64 cp8 (fun P => Nat.beq P cp9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl9 : blockLoop ctr 8 72 cp9 (fun P => Nat.beq P cp10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl10 : blockLoop ctr 8 80 cp10 (fun P => Nat.beq P cp11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl11 : blockLoop ctr 8 88 cp11 (fun P => Nat.beq P cp12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl12 : blockLoop ctr 8 96 cp12 (fun P => Nat.beq P cp13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl13 : blockLoop ctr 8 104 cp13 (fun P => Nat.beq P cp14) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl14 : blockLoop ctr 8 112 cp14 (fun P => Nat.beq P cp15) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl15 : blockLoop ctr 8 120 cp15 (fun P => Nat.beq P cp16) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl16 : blockLoop ctr 8 128 cp16 (fun P => Nat.beq P cp17) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl17 : blockLoop ctr 8 136 cp17 (fun P => Nat.beq P cp18) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl18 : blockLoop ctr 8 144 cp18 (fun P => Nat.beq P cp19) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl19 : blockLoop ctr 8 152 cp19 (fun P => Nat.beq P cp20) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl20 : blockLoop ctr 8 160 cp20 (fun P => Nat.beq P cp21) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl21 : blockLoop ctr 8 168 cp21 (fun P => Nat.beq P cp22) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl22 : blockLoop ctr 8 176 cp22 (fun P => Nat.beq P cp23) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl23 : blockLoop ctr 8 184 cp23 (fun P => Nat.beq P cp24) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl24 : blockLoop ctr 8 192 cp24 (fun P => Nat.beq P cp25) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl25 : blockLoop ctr 8 200 cp25 (fun P => Nat.beq P cp26) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl26 : blockLoop ctr 8 208 cp26 (fun P => Nat.beq P cp27) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl27 : blockLoop ctr 8 216 cp27 (fun P => Nat.beq P cp28) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl28 : blockLoop ctr 8 224 cp28 (fun P => Nat.beq P cp29) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl29 : blockLoop ctr 8 232 cp29 (fun P => Nat.beq P cp30) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl30 : blockLoop ctr 8 240 cp30 (fun P => Nat.beq P cp31) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl31 : blockLoop ctr 8 248 cp31 (fun P => Nat.beq P cp32) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl32 : blockLoop ctr 8 256 cp32 (fun P => Nat.beq P cp33) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl33 : blockLoop ctr 8 264 cp33 (fun P => Nat.beq P cp34) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl34 : blockLoop ctr 8 272 cp34 (fun P => Nat.beq P cp35) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl35 : blockLoop ctr 8 280 cp35 (fun P => Nat.beq P cp36) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl36 : blockLoop ctr 8 288 cp36 (fun P => Nat.beq P cp37) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl37 : blockLoop ctr 8 296 cp37 (fun P => Nat.beq P cp38) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl38 : blockLoop ctr 8 304 cp38 (fun P => Nat.beq P cp39) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl39 : blockLoop ctr 8 312 cp39 (fun P => Nat.beq P cp40) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl40 : blockLoop ctr 8 320 cp40 (fun P => Nat.beq P cp41) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl41 : blockLoop ctr 8 328 cp41 (fun P => Nat.beq P cp42) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl42 : blockLoop ctr 8 336 cp42 (fun P => Nat.beq P cp43) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl43 : blockLoop ctr 8 344 cp43 (fun P => Nat.beq P cp44) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl44 : blockLoop ctr 8 352 cp44 (fun P => Nat.beq P cp45) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl45 : blockLoop ctr 8 360 cp45 (fun P => Nat.beq P cp46) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl46 : blockLoop ctr 8 368 cp46 (fun P => Nat.beq P cp47) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl47 : blockLoop ctr 8 376 cp47 (fun P => Nat.beq P cp48) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl48 : blockLoop ctr 8 384 cp48 (fun P => Nat.beq P cp49) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl49 : blockLoop ctr 8 392 cp49 (fun P => Nat.beq P cp50) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl50 : blockLoop ctr 8 400 cp50 (fun P => Nat.beq P cp51) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl51 : blockLoop ctr 8 408 cp51 (fun P => Nat.beq P cp52) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl52 : blockLoop ctr 8 416 cp52 (fun P => Nat.beq P cp53) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl53 : blockLoop ctr 8 424 cp53 (fun P => Nat.beq P cp54) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl54 : blockLoop ctr 8 432 cp54 (fun P => Nat.beq P cp55) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl55 : blockLoop ctr 8 440 cp55 (fun P => Nat.beq P cp56) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl56 : blockLoop ctr 8 448 cp56 (fun P => Nat.beq P cp57) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl57 : blockLoop ctr 8 456 cp57 (fun P => Nat.beq P cp58) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl58 : blockLoop ctr 8 464 cp58 (fun P => Nat.beq P cp59) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl59 : blockLoop ctr 8 472 cp59 (fun P => Nat.beq P cp60) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl60 : blockLoop ctr 8 480 cp60 (fun P => Nat.beq P cp61) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl61 : blockLoop ctr 8 488 cp61 (fun P => Nat.beq P cp62) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl62 : blockLoop ctr 8 496 cp62 (fun P => Nat.beq P cp63) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl63 : blockLoop ctr 8 504 cp63 (fun P => Nat.beq P cp64) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl64 : blockLoop ctr 8 512 cp64 (fun P => Nat.beq P cp65) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl65 : blockLoop ctr 8 520 cp65 (fun P => Nat.beq P cp66) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl66 : blockLoop ctr 8 528 cp66 (fun P => Nat.beq P cp67) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl67 : blockLoop ctr 8 536 cp67 (fun P => Nat.beq P cp68) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl68 : blockLoop ctr 8 544 cp68 (fun P => Nat.beq P cp69) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl69 : blockLoop ctr 8 552 cp69 (fun P => Nat.beq P cp70) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl70 : blockLoop ctr 8 560 cp70 (fun P => Nat.beq P cp71) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl71 : blockLoop ctr 8 568 cp71 (fun P => Nat.beq P cp72) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl72 : blockLoop ctr 8 576 cp72 (fun P => Nat.beq P cp73) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl73 : blockLoop ctr 8 584 cp73 (fun P => Nat.beq P cp74) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl74 : blockLoop ctr 8 592 cp74 (fun P => Nat.beq P cp75) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl75 : blockLoop ctr 8 600 cp75 (fun P => Nat.beq P cp76) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl76 : blockLoop ctr 8 608 cp76 (fun P => Nat.beq P cp77) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl77 : blockLoop ctr 8 616 cp77 (fun P => Nat.beq P cp78) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl78 : blockLoop ctr 8 624 cp78 (fun P => Nat.beq P cp79) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl79 : blockLoop ctr 8 632 cp79 (fun P => Nat.beq P cp80) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl80 : blockLoop ctr 8 640 cp80 (fun P => Nat.beq P cp81) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl81 : blockLoop ctr 8 648 cp81 (fun P => Nat.beq P cp82) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl82 : blockLoop ctr 8 656 cp82 (fun P => Nat.beq P cp83) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl83 : blockLoop ctr 8 664 cp83 (fun P => Nat.beq P cp84) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl84 : blockLoop ctr 8 672 cp84 (fun P => Nat.beq P cp85) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl85 : blockLoop ctr 8 680 cp85 (fun P => Nat.beq P cp86) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl86 : blockLoop ctr 8 688 cp86 (fun P => Nat.beq P cp87) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl87 : blockLoop ctr 8 696 cp87 (fun P => Nat.beq P cp88) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl88 : blockLoop ctr 8 704 cp88 (fun P => Nat.beq P cp89) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl89 : blockLoop ctr 8 712 cp89 (fun P => Nat.beq P cp90) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl90 : blockLoop ctr 8 720 cp90 (fun P => Nat.beq P cp91) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl91 : blockLoop ctr 8 728 cp91 (fun P => Nat.beq P cp92) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl92 : blockLoop ctr 8 736 cp92 (fun P => Nat.beq P cp93) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl93 : blockLoop ctr 8 744 cp93 (fun P => Nat.beq P cp94) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl94 : blockLoop ctr 8 752 cp94 (fun P => Nat.beq P cp95) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl95 : blockLoop ctr 8 760 cp95 (fun P => Nat.beq P cp96) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl96 : blockLoop ctr 8 768 cp96 (fun P => Nat.beq P cp97) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl97 : blockLoop ctr 8 776 cp97 (fun P => Nat.beq P cp98) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl98 : blockLoop ctr 8 784 cp98 (fun P => Nat.beq P cp99) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl99 : blockLoop ctr 8 792 cp99 (fun P => Nat.beq P cp100) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl100 : blockLoop ctr 8 800 cp100 (fun P => Nat.beq P cp101) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl101 : blockLoop ctr 8 808 cp101 (fun P => Nat.beq P cp102) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl102 : blockLoop ctr 8 816 cp102 (fun P => Nat.beq P cp103) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl103 : blockLoop ctr 8 824 cp103 (fun P => Nat.beq P cp104) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl104 : blockLoop ctr 8 832 cp104 (fun P => Nat.beq P cp105) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl105 : blockLoop ctr 8 840 cp105 (fun P => Nat.beq P cp106) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl106 : blockLoop ctr 8 848 cp106 (fun P => Nat.beq P cp107) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl107 : blockLoop ctr 8 856 cp107 (fun P => Nat.beq P cp108) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl108 : blockLoop ctr 8 864 cp108 (fun P => Nat.beq P cp109) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl109 : blockLoop ctr 8 872 cp109 (fun P => Nat.beq P cp110) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl110 : blockLoop ctr 8 880 cp110 (fun P => Nat.beq P cp111) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl111 : blockLoop ctr 8 888 cp111 (fun P => Nat.beq P cp112) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl112 : blockLoop ctr 8 896 cp112 (fun P => Nat.beq P cp113) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl113 : blockLoop ctr 8 904 cp113 (fun P => Nat.beq P cp114) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl114 : blockLoop ctr 8 912 cp114 (fun P => Nat.beq P cp115) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl115 : blockLoop ctr 8 920 cp115 (fun P => Nat.beq P cp116) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl116 : blockLoop ctr 8 928 cp116 (fun P => Nat.beq P cp117) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl117 : blockLoop ctr 8 936 cp117 (fun P => Nat.beq P cp118) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl118 : blockLoop ctr 8 944 cp118 (fun P => Nat.beq P cp119) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl119 : blockLoop ctr 8 952 cp119 (fun P => Nat.beq P cp120) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl120 : blockLoop ctr 8 960 cp120 (fun P => Nat.beq P cp121) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl121 : blockLoop ctr 8 968 cp121 (fun P => Nat.beq P cp122) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl122 : blockLoop ctr 8 976 cp122 (fun P => Nat.beq P cp123) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl123 : blockLoop ctr 8 984 cp123 (fun P => Nat.beq P cp124) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl124 : blockLoop ctr 8 992 cp124 (fun P => Nat.beq P cp125) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl125 : blockLoop ctr 8 1000 cp125 (fun P => Nat.beq P cp126) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl126 : blockLoop ctr 8 1008 cp126 (fun P => Nat.beq P cp127) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl127 : blockLoop ctr 8 1016 cp127 (fun P => Nat.beq P cp128) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl128 : blockLoop ctr 8 1024 cp128 (fun P => Nat.beq P cp129) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl129 : blockLoop ctr 8 1032 cp129 (fun P => Nat.beq P cp130) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl130 : blockLoop ctr 8 1040 cp130 (fun P => Nat.beq P cp131) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl131 : blockLoop ctr 8 1048 cp131 (fun P => Nat.beq P cp132) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl132 : blockLoop ctr 8 1056 cp132 (fun P => Nat.beq P cp133) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl133 : blockLoop ctr 8 1064 cp133 (fun P => Nat.beq P cp134) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl134 : blockLoop ctr 8 1072 cp134 (fun P => Nat.beq P cp135) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl135 : blockLoop ctr 8 1080 cp135 (fun P => Nat.beq P cp136) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl136 : blockLoop ctr 8 1088 cp136 (fun P => Nat.beq P cp137) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl137 : blockLoop ctr 8 1096 cp137 (fun P => Nat.beq P cp138) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl138 : blockLoop ctr 8 1104 cp138 (fun P => Nat.beq P cp139) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl139 : blockLoop ctr 8 1112 cp139 (fun P => Nat.beq P cp140) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl140 : blockLoop ctr 8 1120 cp140 (fun P => Nat.beq P cp141) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl141 : blockLoop ctr 8 1128 cp141 (fun P => Nat.beq P cp142) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl142 : blockLoop ctr 8 1136 cp142 (fun P => Nat.beq P cp143) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl143 : blockLoop ctr 8 1144 cp143 (fun P => Nat.beq P cp144) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl144 : blockLoop ctr 8 1152 cp144 (fun P => Nat.beq P cp145) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl145 : blockLoop ctr 8 1160 cp145 (fun P => Nat.beq P cp146) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl146 : blockLoop ctr 8 1168 cp146 (fun P => Nat.beq P cp147) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl147 : blockLoop ctr 8 1176 cp147 (fun P => Nat.beq P cp148) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl148 : blockLoop ctr 8 1184 cp148 (fun P => Nat.beq P cp149) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl149 : blockLoop ctr 8 1192 cp149 (fun P => Nat.beq P cp150) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl150 : blockLoop ctr 8 1200 cp150 (fun P => Nat.beq P cp151) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl151 : blockLoop ctr 8 1208 cp151 (fun P => Nat.beq P cp152) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl152 : blockLoop ctr 8 1216 cp152 (fun P => Nat.beq P cp153) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl153 : blockLoop ctr 8 1224 cp153 (fun P => Nat.beq P cp154) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl154 : blockLoop ctr 8 1232 cp154 (fun P => Nat.beq P cp155) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl155 : blockLoop ctr 8 1240 cp155 (fun P => Nat.beq P cp156) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl156 : blockLoop ctr 8 1248 cp156 (fun P => Nat.beq P cp157) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl157 : blockLoop ctr 8 1256 cp157 (fun P => Nat.beq P cp158) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl158 : blockLoop ctr 8 1264 cp158 (fun P => Nat.beq P cp159) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl159 : blockLoop ctr 8 1272 cp159 (fun P => Nat.beq P cp160) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl160 : blockLoop ctr 8 1280 cp160 (fun P => Nat.beq P cp161) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl161 : blockLoop ctr 8 1288 cp161 (fun P => Nat.beq P cp162) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl162 : blockLoop ctr 8 1296 cp162 (fun P => Nat.beq P cp163) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl163 : blockLoop ctr 8 1304 cp163 (fun P => Nat.beq P cp164) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl164 : blockLoop ctr 8 1312 cp164 (fun P => Nat.beq P cp165) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl165 : blockLoop ctr 8 1320 cp165 (fun P => Nat.beq P cp166) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl166 : blockLoop ctr 8 1328 cp166 (fun P => Nat.beq P cp167) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl167 : blockLoop ctr 8 1336 cp167 (fun P => Nat.beq P cp168) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl168 : blockLoop ctr 8 1344 cp168 (fun P => Nat.beq P cp169) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl169 : blockLoop ctr 8 1352 cp169 (fun P => Nat.beq P cp170) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl170 : blockLoop ctr 8 1360 cp170 (fun P => Nat.beq P cp171) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl171 : blockLoop ctr 8 1368 cp171 (fun P => Nat.beq P cp172) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl172 : blockLoop ctr 8 1376 cp172 (fun P => Nat.beq P cp173) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl173 : blockLoop ctr 8 1384 cp173 (fun P => Nat.beq P cp174) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl174 : blockLoop ctr 8 1392 cp174 (fun P => Nat.beq P cp175) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl175 : blockLoop ctr 8 1400 cp175 (fun P => Nat.beq P cp176) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl176 : blockLoop ctr 8 1408 cp176 (fun P => Nat.beq P cp177) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl177 : blockLoop ctr 8 1416 cp177 (fun P => Nat.beq P cp178) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def bl178 : blockLoop ctr 7 1424 cp178 (fun P => Nat.beq P cp179) = true := by decide +kernel

theorem st0 : StepOK 0 8 cp1 := loop_step (n := 8) (t := 0) (t' := 8) rfl (by decide) state_zero bl0
theorem st1 : StepOK 8 16 cp2 := loop_step (n := 8) (t := 8) (t' := 16) rfl (by decide) st0.1 bl1
theorem st2 : StepOK 16 24 cp3 := loop_step (n := 8) (t := 16) (t' := 24) rfl (by decide) st1.1 bl2
theorem st3 : StepOK 24 32 cp4 := loop_step (n := 8) (t := 24) (t' := 32) rfl (by decide) st2.1 bl3
theorem st4 : StepOK 32 40 cp5 := loop_step (n := 8) (t := 32) (t' := 40) rfl (by decide) st3.1 bl4
theorem st5 : StepOK 40 48 cp6 := loop_step (n := 8) (t := 40) (t' := 48) rfl (by decide) st4.1 bl5
theorem st6 : StepOK 48 56 cp7 := loop_step (n := 8) (t := 48) (t' := 56) rfl (by decide) st5.1 bl6
theorem st7 : StepOK 56 64 cp8 := loop_step (n := 8) (t := 56) (t' := 64) rfl (by decide) st6.1 bl7
theorem st8 : StepOK 64 72 cp9 := loop_step (n := 8) (t := 64) (t' := 72) rfl (by decide) st7.1 bl8
theorem st9 : StepOK 72 80 cp10 := loop_step (n := 8) (t := 72) (t' := 80) rfl (by decide) st8.1 bl9
theorem st10 : StepOK 80 88 cp11 := loop_step (n := 8) (t := 80) (t' := 88) rfl (by decide) st9.1 bl10
theorem st11 : StepOK 88 96 cp12 := loop_step (n := 8) (t := 88) (t' := 96) rfl (by decide) st10.1 bl11
theorem st12 : StepOK 96 104 cp13 := loop_step (n := 8) (t := 96) (t' := 104) rfl (by decide) st11.1 bl12
theorem st13 : StepOK 104 112 cp14 := loop_step (n := 8) (t := 104) (t' := 112) rfl (by decide) st12.1 bl13
theorem st14 : StepOK 112 120 cp15 := loop_step (n := 8) (t := 112) (t' := 120) rfl (by decide) st13.1 bl14
theorem st15 : StepOK 120 128 cp16 := loop_step (n := 8) (t := 120) (t' := 128) rfl (by decide) st14.1 bl15
theorem st16 : StepOK 128 136 cp17 := loop_step (n := 8) (t := 128) (t' := 136) rfl (by decide) st15.1 bl16
theorem st17 : StepOK 136 144 cp18 := loop_step (n := 8) (t := 136) (t' := 144) rfl (by decide) st16.1 bl17
theorem st18 : StepOK 144 152 cp19 := loop_step (n := 8) (t := 144) (t' := 152) rfl (by decide) st17.1 bl18
theorem st19 : StepOK 152 160 cp20 := loop_step (n := 8) (t := 152) (t' := 160) rfl (by decide) st18.1 bl19
theorem st20 : StepOK 160 168 cp21 := loop_step (n := 8) (t := 160) (t' := 168) rfl (by decide) st19.1 bl20
theorem st21 : StepOK 168 176 cp22 := loop_step (n := 8) (t := 168) (t' := 176) rfl (by decide) st20.1 bl21
theorem st22 : StepOK 176 184 cp23 := loop_step (n := 8) (t := 176) (t' := 184) rfl (by decide) st21.1 bl22
theorem st23 : StepOK 184 192 cp24 := loop_step (n := 8) (t := 184) (t' := 192) rfl (by decide) st22.1 bl23
theorem st24 : StepOK 192 200 cp25 := loop_step (n := 8) (t := 192) (t' := 200) rfl (by decide) st23.1 bl24
theorem st25 : StepOK 200 208 cp26 := loop_step (n := 8) (t := 200) (t' := 208) rfl (by decide) st24.1 bl25
theorem st26 : StepOK 208 216 cp27 := loop_step (n := 8) (t := 208) (t' := 216) rfl (by decide) st25.1 bl26
theorem st27 : StepOK 216 224 cp28 := loop_step (n := 8) (t := 216) (t' := 224) rfl (by decide) st26.1 bl27
theorem st28 : StepOK 224 232 cp29 := loop_step (n := 8) (t := 224) (t' := 232) rfl (by decide) st27.1 bl28
theorem st29 : StepOK 232 240 cp30 := loop_step (n := 8) (t := 232) (t' := 240) rfl (by decide) st28.1 bl29
theorem st30 : StepOK 240 248 cp31 := loop_step (n := 8) (t := 240) (t' := 248) rfl (by decide) st29.1 bl30
theorem st31 : StepOK 248 256 cp32 := loop_step (n := 8) (t := 248) (t' := 256) rfl (by decide) st30.1 bl31
theorem st32 : StepOK 256 264 cp33 := loop_step (n := 8) (t := 256) (t' := 264) rfl (by decide) st31.1 bl32
theorem st33 : StepOK 264 272 cp34 := loop_step (n := 8) (t := 264) (t' := 272) rfl (by decide) st32.1 bl33
theorem st34 : StepOK 272 280 cp35 := loop_step (n := 8) (t := 272) (t' := 280) rfl (by decide) st33.1 bl34
theorem st35 : StepOK 280 288 cp36 := loop_step (n := 8) (t := 280) (t' := 288) rfl (by decide) st34.1 bl35
theorem st36 : StepOK 288 296 cp37 := loop_step (n := 8) (t := 288) (t' := 296) rfl (by decide) st35.1 bl36
theorem st37 : StepOK 296 304 cp38 := loop_step (n := 8) (t := 296) (t' := 304) rfl (by decide) st36.1 bl37
theorem st38 : StepOK 304 312 cp39 := loop_step (n := 8) (t := 304) (t' := 312) rfl (by decide) st37.1 bl38
theorem st39 : StepOK 312 320 cp40 := loop_step (n := 8) (t := 312) (t' := 320) rfl (by decide) st38.1 bl39
theorem st40 : StepOK 320 328 cp41 := loop_step (n := 8) (t := 320) (t' := 328) rfl (by decide) st39.1 bl40
theorem st41 : StepOK 328 336 cp42 := loop_step (n := 8) (t := 328) (t' := 336) rfl (by decide) st40.1 bl41
theorem st42 : StepOK 336 344 cp43 := loop_step (n := 8) (t := 336) (t' := 344) rfl (by decide) st41.1 bl42
theorem st43 : StepOK 344 352 cp44 := loop_step (n := 8) (t := 344) (t' := 352) rfl (by decide) st42.1 bl43
theorem st44 : StepOK 352 360 cp45 := loop_step (n := 8) (t := 352) (t' := 360) rfl (by decide) st43.1 bl44
theorem st45 : StepOK 360 368 cp46 := loop_step (n := 8) (t := 360) (t' := 368) rfl (by decide) st44.1 bl45
theorem st46 : StepOK 368 376 cp47 := loop_step (n := 8) (t := 368) (t' := 376) rfl (by decide) st45.1 bl46
theorem st47 : StepOK 376 384 cp48 := loop_step (n := 8) (t := 376) (t' := 384) rfl (by decide) st46.1 bl47
theorem st48 : StepOK 384 392 cp49 := loop_step (n := 8) (t := 384) (t' := 392) rfl (by decide) st47.1 bl48
theorem st49 : StepOK 392 400 cp50 := loop_step (n := 8) (t := 392) (t' := 400) rfl (by decide) st48.1 bl49
theorem st50 : StepOK 400 408 cp51 := loop_step (n := 8) (t := 400) (t' := 408) rfl (by decide) st49.1 bl50
theorem st51 : StepOK 408 416 cp52 := loop_step (n := 8) (t := 408) (t' := 416) rfl (by decide) st50.1 bl51
theorem st52 : StepOK 416 424 cp53 := loop_step (n := 8) (t := 416) (t' := 424) rfl (by decide) st51.1 bl52
theorem st53 : StepOK 424 432 cp54 := loop_step (n := 8) (t := 424) (t' := 432) rfl (by decide) st52.1 bl53
theorem st54 : StepOK 432 440 cp55 := loop_step (n := 8) (t := 432) (t' := 440) rfl (by decide) st53.1 bl54
theorem st55 : StepOK 440 448 cp56 := loop_step (n := 8) (t := 440) (t' := 448) rfl (by decide) st54.1 bl55
theorem st56 : StepOK 448 456 cp57 := loop_step (n := 8) (t := 448) (t' := 456) rfl (by decide) st55.1 bl56
theorem st57 : StepOK 456 464 cp58 := loop_step (n := 8) (t := 456) (t' := 464) rfl (by decide) st56.1 bl57
theorem st58 : StepOK 464 472 cp59 := loop_step (n := 8) (t := 464) (t' := 472) rfl (by decide) st57.1 bl58
theorem st59 : StepOK 472 480 cp60 := loop_step (n := 8) (t := 472) (t' := 480) rfl (by decide) st58.1 bl59
theorem st60 : StepOK 480 488 cp61 := loop_step (n := 8) (t := 480) (t' := 488) rfl (by decide) st59.1 bl60
theorem st61 : StepOK 488 496 cp62 := loop_step (n := 8) (t := 488) (t' := 496) rfl (by decide) st60.1 bl61
theorem st62 : StepOK 496 504 cp63 := loop_step (n := 8) (t := 496) (t' := 504) rfl (by decide) st61.1 bl62
theorem st63 : StepOK 504 512 cp64 := loop_step (n := 8) (t := 504) (t' := 512) rfl (by decide) st62.1 bl63
theorem st64 : StepOK 512 520 cp65 := loop_step (n := 8) (t := 512) (t' := 520) rfl (by decide) st63.1 bl64
theorem st65 : StepOK 520 528 cp66 := loop_step (n := 8) (t := 520) (t' := 528) rfl (by decide) st64.1 bl65
theorem st66 : StepOK 528 536 cp67 := loop_step (n := 8) (t := 528) (t' := 536) rfl (by decide) st65.1 bl66
theorem st67 : StepOK 536 544 cp68 := loop_step (n := 8) (t := 536) (t' := 544) rfl (by decide) st66.1 bl67
theorem st68 : StepOK 544 552 cp69 := loop_step (n := 8) (t := 544) (t' := 552) rfl (by decide) st67.1 bl68
theorem st69 : StepOK 552 560 cp70 := loop_step (n := 8) (t := 552) (t' := 560) rfl (by decide) st68.1 bl69
theorem st70 : StepOK 560 568 cp71 := loop_step (n := 8) (t := 560) (t' := 568) rfl (by decide) st69.1 bl70
theorem st71 : StepOK 568 576 cp72 := loop_step (n := 8) (t := 568) (t' := 576) rfl (by decide) st70.1 bl71
theorem st72 : StepOK 576 584 cp73 := loop_step (n := 8) (t := 576) (t' := 584) rfl (by decide) st71.1 bl72
theorem st73 : StepOK 584 592 cp74 := loop_step (n := 8) (t := 584) (t' := 592) rfl (by decide) st72.1 bl73
theorem st74 : StepOK 592 600 cp75 := loop_step (n := 8) (t := 592) (t' := 600) rfl (by decide) st73.1 bl74
theorem st75 : StepOK 600 608 cp76 := loop_step (n := 8) (t := 600) (t' := 608) rfl (by decide) st74.1 bl75
theorem st76 : StepOK 608 616 cp77 := loop_step (n := 8) (t := 608) (t' := 616) rfl (by decide) st75.1 bl76
theorem st77 : StepOK 616 624 cp78 := loop_step (n := 8) (t := 616) (t' := 624) rfl (by decide) st76.1 bl77
theorem st78 : StepOK 624 632 cp79 := loop_step (n := 8) (t := 624) (t' := 632) rfl (by decide) st77.1 bl78
theorem st79 : StepOK 632 640 cp80 := loop_step (n := 8) (t := 632) (t' := 640) rfl (by decide) st78.1 bl79
theorem st80 : StepOK 640 648 cp81 := loop_step (n := 8) (t := 640) (t' := 648) rfl (by decide) st79.1 bl80
theorem st81 : StepOK 648 656 cp82 := loop_step (n := 8) (t := 648) (t' := 656) rfl (by decide) st80.1 bl81
theorem st82 : StepOK 656 664 cp83 := loop_step (n := 8) (t := 656) (t' := 664) rfl (by decide) st81.1 bl82
theorem st83 : StepOK 664 672 cp84 := loop_step (n := 8) (t := 664) (t' := 672) rfl (by decide) st82.1 bl83
theorem st84 : StepOK 672 680 cp85 := loop_step (n := 8) (t := 672) (t' := 680) rfl (by decide) st83.1 bl84
theorem st85 : StepOK 680 688 cp86 := loop_step (n := 8) (t := 680) (t' := 688) rfl (by decide) st84.1 bl85
theorem st86 : StepOK 688 696 cp87 := loop_step (n := 8) (t := 688) (t' := 696) rfl (by decide) st85.1 bl86
theorem st87 : StepOK 696 704 cp88 := loop_step (n := 8) (t := 696) (t' := 704) rfl (by decide) st86.1 bl87
theorem st88 : StepOK 704 712 cp89 := loop_step (n := 8) (t := 704) (t' := 712) rfl (by decide) st87.1 bl88
theorem st89 : StepOK 712 720 cp90 := loop_step (n := 8) (t := 712) (t' := 720) rfl (by decide) st88.1 bl89
theorem st90 : StepOK 720 728 cp91 := loop_step (n := 8) (t := 720) (t' := 728) rfl (by decide) st89.1 bl90
theorem st91 : StepOK 728 736 cp92 := loop_step (n := 8) (t := 728) (t' := 736) rfl (by decide) st90.1 bl91
theorem st92 : StepOK 736 744 cp93 := loop_step (n := 8) (t := 736) (t' := 744) rfl (by decide) st91.1 bl92
theorem st93 : StepOK 744 752 cp94 := loop_step (n := 8) (t := 744) (t' := 752) rfl (by decide) st92.1 bl93
theorem st94 : StepOK 752 760 cp95 := loop_step (n := 8) (t := 752) (t' := 760) rfl (by decide) st93.1 bl94
theorem st95 : StepOK 760 768 cp96 := loop_step (n := 8) (t := 760) (t' := 768) rfl (by decide) st94.1 bl95
theorem st96 : StepOK 768 776 cp97 := loop_step (n := 8) (t := 768) (t' := 776) rfl (by decide) st95.1 bl96
theorem st97 : StepOK 776 784 cp98 := loop_step (n := 8) (t := 776) (t' := 784) rfl (by decide) st96.1 bl97
theorem st98 : StepOK 784 792 cp99 := loop_step (n := 8) (t := 784) (t' := 792) rfl (by decide) st97.1 bl98
theorem st99 : StepOK 792 800 cp100 := loop_step (n := 8) (t := 792) (t' := 800) rfl (by decide) st98.1 bl99
theorem st100 : StepOK 800 808 cp101 := loop_step (n := 8) (t := 800) (t' := 808) rfl (by decide) st99.1 bl100
theorem st101 : StepOK 808 816 cp102 := loop_step (n := 8) (t := 808) (t' := 816) rfl (by decide) st100.1 bl101
theorem st102 : StepOK 816 824 cp103 := loop_step (n := 8) (t := 816) (t' := 824) rfl (by decide) st101.1 bl102
theorem st103 : StepOK 824 832 cp104 := loop_step (n := 8) (t := 824) (t' := 832) rfl (by decide) st102.1 bl103
theorem st104 : StepOK 832 840 cp105 := loop_step (n := 8) (t := 832) (t' := 840) rfl (by decide) st103.1 bl104
theorem st105 : StepOK 840 848 cp106 := loop_step (n := 8) (t := 840) (t' := 848) rfl (by decide) st104.1 bl105
theorem st106 : StepOK 848 856 cp107 := loop_step (n := 8) (t := 848) (t' := 856) rfl (by decide) st105.1 bl106
theorem st107 : StepOK 856 864 cp108 := loop_step (n := 8) (t := 856) (t' := 864) rfl (by decide) st106.1 bl107
theorem st108 : StepOK 864 872 cp109 := loop_step (n := 8) (t := 864) (t' := 872) rfl (by decide) st107.1 bl108
theorem st109 : StepOK 872 880 cp110 := loop_step (n := 8) (t := 872) (t' := 880) rfl (by decide) st108.1 bl109
theorem st110 : StepOK 880 888 cp111 := loop_step (n := 8) (t := 880) (t' := 888) rfl (by decide) st109.1 bl110
theorem st111 : StepOK 888 896 cp112 := loop_step (n := 8) (t := 888) (t' := 896) rfl (by decide) st110.1 bl111
theorem st112 : StepOK 896 904 cp113 := loop_step (n := 8) (t := 896) (t' := 904) rfl (by decide) st111.1 bl112
theorem st113 : StepOK 904 912 cp114 := loop_step (n := 8) (t := 904) (t' := 912) rfl (by decide) st112.1 bl113
theorem st114 : StepOK 912 920 cp115 := loop_step (n := 8) (t := 912) (t' := 920) rfl (by decide) st113.1 bl114
theorem st115 : StepOK 920 928 cp116 := loop_step (n := 8) (t := 920) (t' := 928) rfl (by decide) st114.1 bl115
theorem st116 : StepOK 928 936 cp117 := loop_step (n := 8) (t := 928) (t' := 936) rfl (by decide) st115.1 bl116
theorem st117 : StepOK 936 944 cp118 := loop_step (n := 8) (t := 936) (t' := 944) rfl (by decide) st116.1 bl117
theorem st118 : StepOK 944 952 cp119 := loop_step (n := 8) (t := 944) (t' := 952) rfl (by decide) st117.1 bl118
theorem st119 : StepOK 952 960 cp120 := loop_step (n := 8) (t := 952) (t' := 960) rfl (by decide) st118.1 bl119
theorem st120 : StepOK 960 968 cp121 := loop_step (n := 8) (t := 960) (t' := 968) rfl (by decide) st119.1 bl120
theorem st121 : StepOK 968 976 cp122 := loop_step (n := 8) (t := 968) (t' := 976) rfl (by decide) st120.1 bl121
theorem st122 : StepOK 976 984 cp123 := loop_step (n := 8) (t := 976) (t' := 984) rfl (by decide) st121.1 bl122
theorem st123 : StepOK 984 992 cp124 := loop_step (n := 8) (t := 984) (t' := 992) rfl (by decide) st122.1 bl123
theorem st124 : StepOK 992 1000 cp125 := loop_step (n := 8) (t := 992) (t' := 1000) rfl (by decide) st123.1 bl124
theorem st125 : StepOK 1000 1008 cp126 := loop_step (n := 8) (t := 1000) (t' := 1008) rfl (by decide) st124.1 bl125
theorem st126 : StepOK 1008 1016 cp127 := loop_step (n := 8) (t := 1008) (t' := 1016) rfl (by decide) st125.1 bl126
theorem st127 : StepOK 1016 1024 cp128 := loop_step (n := 8) (t := 1016) (t' := 1024) rfl (by decide) st126.1 bl127
theorem st128 : StepOK 1024 1032 cp129 := loop_step (n := 8) (t := 1024) (t' := 1032) rfl (by decide) st127.1 bl128
theorem st129 : StepOK 1032 1040 cp130 := loop_step (n := 8) (t := 1032) (t' := 1040) rfl (by decide) st128.1 bl129
theorem st130 : StepOK 1040 1048 cp131 := loop_step (n := 8) (t := 1040) (t' := 1048) rfl (by decide) st129.1 bl130
theorem st131 : StepOK 1048 1056 cp132 := loop_step (n := 8) (t := 1048) (t' := 1056) rfl (by decide) st130.1 bl131
theorem st132 : StepOK 1056 1064 cp133 := loop_step (n := 8) (t := 1056) (t' := 1064) rfl (by decide) st131.1 bl132
theorem st133 : StepOK 1064 1072 cp134 := loop_step (n := 8) (t := 1064) (t' := 1072) rfl (by decide) st132.1 bl133
theorem st134 : StepOK 1072 1080 cp135 := loop_step (n := 8) (t := 1072) (t' := 1080) rfl (by decide) st133.1 bl134
theorem st135 : StepOK 1080 1088 cp136 := loop_step (n := 8) (t := 1080) (t' := 1088) rfl (by decide) st134.1 bl135
theorem st136 : StepOK 1088 1096 cp137 := loop_step (n := 8) (t := 1088) (t' := 1096) rfl (by decide) st135.1 bl136
theorem st137 : StepOK 1096 1104 cp138 := loop_step (n := 8) (t := 1096) (t' := 1104) rfl (by decide) st136.1 bl137
theorem st138 : StepOK 1104 1112 cp139 := loop_step (n := 8) (t := 1104) (t' := 1112) rfl (by decide) st137.1 bl138
theorem st139 : StepOK 1112 1120 cp140 := loop_step (n := 8) (t := 1112) (t' := 1120) rfl (by decide) st138.1 bl139
theorem st140 : StepOK 1120 1128 cp141 := loop_step (n := 8) (t := 1120) (t' := 1128) rfl (by decide) st139.1 bl140
theorem st141 : StepOK 1128 1136 cp142 := loop_step (n := 8) (t := 1128) (t' := 1136) rfl (by decide) st140.1 bl141
theorem st142 : StepOK 1136 1144 cp143 := loop_step (n := 8) (t := 1136) (t' := 1144) rfl (by decide) st141.1 bl142
theorem st143 : StepOK 1144 1152 cp144 := loop_step (n := 8) (t := 1144) (t' := 1152) rfl (by decide) st142.1 bl143
theorem st144 : StepOK 1152 1160 cp145 := loop_step (n := 8) (t := 1152) (t' := 1160) rfl (by decide) st143.1 bl144
theorem st145 : StepOK 1160 1168 cp146 := loop_step (n := 8) (t := 1160) (t' := 1168) rfl (by decide) st144.1 bl145
theorem st146 : StepOK 1168 1176 cp147 := loop_step (n := 8) (t := 1168) (t' := 1176) rfl (by decide) st145.1 bl146
theorem st147 : StepOK 1176 1184 cp148 := loop_step (n := 8) (t := 1176) (t' := 1184) rfl (by decide) st146.1 bl147
theorem st148 : StepOK 1184 1192 cp149 := loop_step (n := 8) (t := 1184) (t' := 1192) rfl (by decide) st147.1 bl148
theorem st149 : StepOK 1192 1200 cp150 := loop_step (n := 8) (t := 1192) (t' := 1200) rfl (by decide) st148.1 bl149
theorem st150 : StepOK 1200 1208 cp151 := loop_step (n := 8) (t := 1200) (t' := 1208) rfl (by decide) st149.1 bl150
theorem st151 : StepOK 1208 1216 cp152 := loop_step (n := 8) (t := 1208) (t' := 1216) rfl (by decide) st150.1 bl151
theorem st152 : StepOK 1216 1224 cp153 := loop_step (n := 8) (t := 1216) (t' := 1224) rfl (by decide) st151.1 bl152
theorem st153 : StepOK 1224 1232 cp154 := loop_step (n := 8) (t := 1224) (t' := 1232) rfl (by decide) st152.1 bl153
theorem st154 : StepOK 1232 1240 cp155 := loop_step (n := 8) (t := 1232) (t' := 1240) rfl (by decide) st153.1 bl154
theorem st155 : StepOK 1240 1248 cp156 := loop_step (n := 8) (t := 1240) (t' := 1248) rfl (by decide) st154.1 bl155
theorem st156 : StepOK 1248 1256 cp157 := loop_step (n := 8) (t := 1248) (t' := 1256) rfl (by decide) st155.1 bl156
theorem st157 : StepOK 1256 1264 cp158 := loop_step (n := 8) (t := 1256) (t' := 1264) rfl (by decide) st156.1 bl157
theorem st158 : StepOK 1264 1272 cp159 := loop_step (n := 8) (t := 1264) (t' := 1272) rfl (by decide) st157.1 bl158
theorem st159 : StepOK 1272 1280 cp160 := loop_step (n := 8) (t := 1272) (t' := 1280) rfl (by decide) st158.1 bl159
theorem st160 : StepOK 1280 1288 cp161 := loop_step (n := 8) (t := 1280) (t' := 1288) rfl (by decide) st159.1 bl160
theorem st161 : StepOK 1288 1296 cp162 := loop_step (n := 8) (t := 1288) (t' := 1296) rfl (by decide) st160.1 bl161
theorem st162 : StepOK 1296 1304 cp163 := loop_step (n := 8) (t := 1296) (t' := 1304) rfl (by decide) st161.1 bl162
theorem st163 : StepOK 1304 1312 cp164 := loop_step (n := 8) (t := 1304) (t' := 1312) rfl (by decide) st162.1 bl163
theorem st164 : StepOK 1312 1320 cp165 := loop_step (n := 8) (t := 1312) (t' := 1320) rfl (by decide) st163.1 bl164
theorem st165 : StepOK 1320 1328 cp166 := loop_step (n := 8) (t := 1320) (t' := 1328) rfl (by decide) st164.1 bl165
theorem st166 : StepOK 1328 1336 cp167 := loop_step (n := 8) (t := 1328) (t' := 1336) rfl (by decide) st165.1 bl166
theorem st167 : StepOK 1336 1344 cp168 := loop_step (n := 8) (t := 1336) (t' := 1344) rfl (by decide) st166.1 bl167
theorem st168 : StepOK 1344 1352 cp169 := loop_step (n := 8) (t := 1344) (t' := 1352) rfl (by decide) st167.1 bl168
theorem st169 : StepOK 1352 1360 cp170 := loop_step (n := 8) (t := 1352) (t' := 1360) rfl (by decide) st168.1 bl169
theorem st170 : StepOK 1360 1368 cp171 := loop_step (n := 8) (t := 1360) (t' := 1368) rfl (by decide) st169.1 bl170
theorem st171 : StepOK 1368 1376 cp172 := loop_step (n := 8) (t := 1368) (t' := 1376) rfl (by decide) st170.1 bl171
theorem st172 : StepOK 1376 1384 cp173 := loop_step (n := 8) (t := 1376) (t' := 1384) rfl (by decide) st171.1 bl172
theorem st173 : StepOK 1384 1392 cp174 := loop_step (n := 8) (t := 1384) (t' := 1392) rfl (by decide) st172.1 bl173
theorem st174 : StepOK 1392 1400 cp175 := loop_step (n := 8) (t := 1392) (t' := 1400) rfl (by decide) st173.1 bl174
theorem st175 : StepOK 1400 1408 cp176 := loop_step (n := 8) (t := 1400) (t' := 1408) rfl (by decide) st174.1 bl175
theorem st176 : StepOK 1408 1416 cp177 := loop_step (n := 8) (t := 1408) (t' := 1416) rfl (by decide) st175.1 bl176
theorem st177 : StepOK 1416 1424 cp178 := loop_step (n := 8) (t := 1416) (t' := 1424) rfl (by decide) st176.1 bl177
theorem st178 : StepOK 1424 1431 cp179 := loop_step (n := 7) (t := 1424) (t' := 1431) rfl (by decide) st177.1 bl178

theorem rough_all : ∀ c < 50, ∀ i, firstKnot ≤ i → i ≤ lastKnot → RoughAt ctr c i := by
  intro c hc i h1 h2
  have g1 : 10172 ≤ i := h1
  have g2 : i ≤ 11445 := h2
  by_cases e158 : i ≤ 10176
  · exact st158.2 c hc i (by omega) (by omega) h1 h2
  by_cases e159 : i ≤ 10240
  · exact st159.2 c hc i (by omega) (by omega) h1 h2
  by_cases e160 : i ≤ 10304
  · exact st160.2 c hc i (by omega) (by omega) h1 h2
  by_cases e161 : i ≤ 10368
  · exact st161.2 c hc i (by omega) (by omega) h1 h2
  by_cases e162 : i ≤ 10432
  · exact st162.2 c hc i (by omega) (by omega) h1 h2
  by_cases e163 : i ≤ 10496
  · exact st163.2 c hc i (by omega) (by omega) h1 h2
  by_cases e164 : i ≤ 10560
  · exact st164.2 c hc i (by omega) (by omega) h1 h2
  by_cases e165 : i ≤ 10624
  · exact st165.2 c hc i (by omega) (by omega) h1 h2
  by_cases e166 : i ≤ 10688
  · exact st166.2 c hc i (by omega) (by omega) h1 h2
  by_cases e167 : i ≤ 10752
  · exact st167.2 c hc i (by omega) (by omega) h1 h2
  by_cases e168 : i ≤ 10816
  · exact st168.2 c hc i (by omega) (by omega) h1 h2
  by_cases e169 : i ≤ 10880
  · exact st169.2 c hc i (by omega) (by omega) h1 h2
  by_cases e170 : i ≤ 10944
  · exact st170.2 c hc i (by omega) (by omega) h1 h2
  by_cases e171 : i ≤ 11008
  · exact st171.2 c hc i (by omega) (by omega) h1 h2
  by_cases e172 : i ≤ 11072
  · exact st172.2 c hc i (by omega) (by omega) h1 h2
  by_cases e173 : i ≤ 11136
  · exact st173.2 c hc i (by omega) (by omega) h1 h2
  by_cases e174 : i ≤ 11200
  · exact st174.2 c hc i (by omega) (by omega) h1 h2
  by_cases e175 : i ≤ 11264
  · exact st175.2 c hc i (by omega) (by omega) h1 h2
  by_cases e176 : i ≤ 11328
  · exact st176.2 c hc i (by omega) (by omega) h1 h2
  by_cases e177 : i ≤ 11392
  · exact st177.2 c hc i (by omega) (by omega) h1 h2
  exact st178.2 c hc i (by omega) (by omega) h1 h2

/-! The pair sums at the knots. -/

theorem and_left {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> simp_all
theorem and_right {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> simp_all

theorem inv_ok1 : ∀ c < 50, ∀ c1 < 50, (c < 6 ∨ (24 ≤ c ∧ c < 36)) ∧ clsQ c1 = clsQ c → inv1 c1 < 18 ∧ ch1 (inv1 c1) = c1 := by
  decide +kernel
theorem inv_ok2 : ∀ c < 50, ∀ c1 < 50, ((10 ≤ c ∧ c < 20) ∨ 42 ≤ c) ∧ clsQ c1 = clsQ c → inv2 c1 < 18 ∧ ch2 (inv2 c1) = c1 := by
  decide +kernel
theorem inv_ok3 : ∀ c < 50, ∀ c1 < 50, ((6 ≤ c ∧ c < 10) ∨ (20 ≤ c ∧ c < 24) ∨ (36 ≤ c ∧ c < 42)) ∧ clsQ c1 = clsQ c →
    inv3 c1 < 14 ∧ ch3 (inv3 c1) = c1 := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pc1 : groupCheck ctr ch1 inv1 3 18 234 (fun E => polyChecks ctr E 24 12 && polyChecks ctr E 0 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pc2 : groupCheck ctr ch2 inv2 3 18 220 (fun E => polyChecks ctr E 10 10 && polyChecks ctr E 42 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pc3 : groupCheck ctr ch3 inv3 4 14 140 (fun E => polyChecks ctr E 36 6 &&
    (polyChecks ctr E 6 4 && polyChecks ctr E 20 4)) = true := by
  decide +kernel

theorem pairs_all : ∀ c < 50, ∀ i, firstKnot ≤ i → i ≤ lastKnot →
    ∃ low high, MomentsAt c i low high ∧ knotFit ctr c i low high = true := by
  obtain ⟨E1, k1, h1⟩ := groupCheck_sound tableOK group1 pc1
  obtain ⟨E2, k2, h2⟩ := groupCheck_sound tableOK group2 pc2
  obtain ⟨E3, k3, h3⟩ := groupCheck_sound tableOK group3 pc3
  have u1 : ∀ c < 50, (c < 6 ∨ (24 ≤ c ∧ c < 36)) → ∀ c1 < 50, clsQ c1 = clsQ c → E1 c1 = histogramAt (clsQ c1) (clsA c1) :=
    fun c hc hr c1 hc1 hq => by
      obtain ⟨a, b⟩ := inv_ok1 c hc c1 hc1 ⟨hr, hq⟩
      exact h1 c1 a b
  have u2 : ∀ c < 50, ((10 ≤ c ∧ c < 20) ∨ 42 ≤ c) → ∀ c1 < 50, clsQ c1 = clsQ c → E2 c1 = histogramAt (clsQ c1) (clsA c1) :=
    fun c hc hr c1 hc1 hq => by
      obtain ⟨a, b⟩ := inv_ok2 c hc c1 hc1 ⟨hr, hq⟩
      exact h2 c1 a b
  have u3 : ∀ c < 50, ((6 ≤ c ∧ c < 10) ∨ (20 ≤ c ∧ c < 24) ∨ (36 ≤ c ∧ c < 42)) → ∀ c1 < 50, clsQ c1 = clsQ c →
      E3 c1 = histogramAt (clsQ c1) (clsA c1) :=
    fun c hc hr c1 hc1 hq => by
      obtain ⟨a, b⟩ := inv_ok3 c hc c1 hc1 ⟨hr, hq⟩
      exact h3 c1 a b
  intro c hc
  by_cases c1 : c < 6
  · exact polyChecks_sound tableOK 6 (by norm_num) (fun c h1 h2 => u1 c (by omega) (by omega)) (and_right k1) c (by omega) (by omega)
  by_cases c2 : c < 10
  · exact polyChecks_sound tableOK 4 (by norm_num) (fun c h1 h2 => u3 c (by omega) (by omega)) (and_left (and_right k3)) c (by omega) (by omega)
  by_cases c3 : c < 20
  · exact polyChecks_sound tableOK 10 (by norm_num) (fun c h1 h2 => u2 c (by omega) (by omega)) (and_left k2) c (by omega) (by omega)
  by_cases c4 : c < 24
  · exact polyChecks_sound tableOK 4 (by norm_num) (fun c h1 h2 => u3 c (by omega) (by omega)) (and_right (and_right k3)) c (by omega) (by omega)
  by_cases c5 : c < 36
  · exact polyChecks_sound tableOK 12 (by norm_num) (fun c h1 h2 => u1 c (by omega) (by omega)) (and_left k1) c (by omega) (by omega)
  by_cases c6 : c < 42
  · exact polyChecks_sound tableOK 6 (by norm_num) (fun c h1 h2 => u3 c (by omega) (by omega)) (and_left k3) c (by omega) (by omega)
  · exact polyChecks_sound tableOK 8 (by norm_num) (fun c h1 h2 => u2 c (by omega) (by omega)) (and_right k2) c (by omega) (by omega)


end GoldbachModFifteen

theorem Conjectures.Cuts.Taskc8bc4010ed8511c7009cd24c : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (15 : ℕ) → (8 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (9000000000 : ℕ) → |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) :=
  GoldbachModFifteen.final_from GoldbachModFifteen.rough_all GoldbachModFifteen.pairs_all
