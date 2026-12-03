import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-
The arithmetic and entropy estimates are by vinnor, including the O(log(n)^4)
divisor representation theorem. Source pinned to 92de2ab5d5025fc5bb20edaa04705f958e517d11.
https://github.com/vinnor/erdos-18/tree/92de2ab5d5025fc5bb20edaa04705f958e517d11/erdos18_lean
See also https://hexagonmath.org/2611.01177v1.
This file combines the source modules and adds the bridge to the three frozen
Goldbach research desk statements. The bridge follows the asymptotic reasoning
in D C Y Y S O F T's proposal at https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7511,
using the fourth-power bound from the cited source.

MIT License

Copyright (c) 2026 vinnor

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

section

-- vinnor: Chebyshev.lean
/-!
# Erdos18/Chebyshev.lean (Layer 3 — Erdős 1932 Elementary Prime Inputs 1–4)

Formalizes all four elementary prime-number inputs required by the `h(n!) = O((log n)^5)` proof:
1. `oddPrimorial_lt_two_pow`: `Q_m = ∏_{3 ≤ p ≤ m/2} p < 2^m` for all `m ≥ 1`.
2. `prime_counting_lower` & `prefix_entropy_rate_lower`: Chebyshev lower bound on `π(x)` and `π_odd(m/2)`.
3. `bertrand_quantitative`: Erdős (1932) quantitative Bertrand lower bound `π_odd(2x) - π_odd(x) ≥ cB * x / log x`.
4. `uTop_dvd_choose`: `∏_{b < p ≤ a} p ∣ Nat.choose a b` whenever `b ≤ a < 2 * b`.
-/

namespace Erdos18

open Finset Nat Real

/-- Product of all odd primes `≤ m`. -/
def oddPrimorial (m : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (m + 1)).filter (fun p => p.Prime ∧ 3 ≤ p), p

/-- Number of odd primes `≤ m` (`π_odd(m)`). -/
def oddPrimeCounting (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun p => p.Prime ∧ 3 ≤ p)).card

lemma oddPrimorial_pos (m : ℕ) : 0 < oddPrimorial m := by
  unfold oddPrimorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos

lemma oddPrimorial_dvd_primorial (m : ℕ) : oddPrimorial m ∣ primorial m := by
  unfold oddPrimorial primorial
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

lemma two_mul_oddPrimorial_eq_primorial {m : ℕ} (hm : 2 ≤ m) :
    2 * oddPrimorial m = primorial m := by
  unfold oddPrimorial primorial
  have h2 : 2 ∈ (Finset.range (m + 1)).filter Nat.Prime := by
    simp [Nat.prime_two, Nat.lt_succ_of_le hm]
  rw [← Finset.mul_prod_erase _ _ h2]
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
  constructor
  · rintro ⟨hp_lt, hp_prime, hp3⟩
    exact ⟨by omega, hp_lt, hp_prime⟩
  · rintro ⟨hp_ne2, hp_lt, hp_prime⟩
    have := hp_prime.two_le
    exact ⟨hp_lt, hp_prime, by omega⟩

/-- Input 1: `Q_m = oddPrimorial (m / 2) < 2^m` for all `m ≥ 1`. -/
theorem oddPrimorial_lt_two_pow {m : ℕ} (hm : 1 ≤ m) :
    oddPrimorial (m / 2) < 2 ^ m := by
  by_cases h4 : m < 4
  · have h1 : oddPrimorial (m / 2) = 1 := by
      unfold oddPrimorial
      apply Finset.prod_eq_one
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      omega
    rw [h1]
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  · push Not at h4
    have hm2 : 2 ≤ m / 2 := by omega
    have h2 : 2 * oddPrimorial (m / 2) = primorial (m / 2) :=
      two_mul_oddPrimorial_eq_primorial hm2
    have hpos : 0 < oddPrimorial (m / 2) := oddPrimorial_pos (m / 2)
    have hle : primorial (m / 2) ≤ 4 ^ (m / 2) := primorial_le_four_pow (m / 2)
    have hpow : 4 ^ (m / 2) ≤ 2 ^ m := by
      calc 4 ^ (m / 2) = (2 ^ 2) ^ (m / 2) := by norm_num
        _ = 2 ^ (2 * (m / 2)) := by rw [← pow_mul]
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    omega

lemma oddPrimeCounting_eq_primeCounting_sub_one {m : ℕ} (hm : 2 ≤ m) :
    oddPrimeCounting m + 1 = Nat.primeCounting m := by
  unfold oddPrimeCounting Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range]
  have h2 : 2 ∈ (Finset.range (m + 1)).filter Nat.Prime := by
    simp [Nat.prime_two, Nat.lt_succ_of_le hm]
  rw [← Finset.card_erase_add_one h2]
  congr 1
  apply Finset.card_bij (fun p _ => p)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.1, hp.2.1⟩
  · intro _ _ _ _ h; exact h
  · intro p hp
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hp
    have h2le := hp.2.2.two_le
    refine ⟨p, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hp.2.1, hp.2.2, by omega⟩

/-- Input 2: Chebyshev prime-counting lower bound `π(x) ≥ c0 * x / log x` for all `x ≥ 2`. -/
theorem prime_counting_lower :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ x : ℕ, 2 ≤ x → c0 * (x : ℝ) / Real.log (x : ℝ) ≤ (Nat.primeCounting x : ℝ) := by
  refine ⟨Real.log 2 / 4, by positivity, ?_⟩
  intro x hx
  by_cases hx4 : 4 ≤ x
  · have hpi := Chebyshev.pi_ge_of_four_le hx4
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have hmul : Real.log 2 / 4 * (x : ℝ) ≤ (x : ℝ) * Real.log 2 := by
      have : 0 ≤ (x : ℝ) := Nat.cast_nonneg x
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    exact le_trans (div_le_div_of_nonneg_right hmul hlog_pos.le) hpi
  · interval_cases x
    · have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hpi2 : Nat.primeCounting 2 = 1 := by decide
      rw [hpi2]; push_cast; field_simp [hlog2]; norm_num
    · have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hlog3 : Real.log (2 : ℝ) ≤ Real.log (3 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
      have hpi3 : Nat.primeCounting 3 = 2 := by decide
      rw [hpi3]; push_cast
      rw [div_le_iff₀ (lt_of_lt_of_le hlog2 hlog3)]
      nlinarith

/-- Prefix entropy rate lower bound for `Z_m`: `1 + (1/2) * π_odd(m / 2) ≥ c1 * m / log (m + 2)` for all `m ≥ 1`. -/
theorem prefix_entropy_rate_lower :
    ∃ c1 : ℝ, 0 < c1 ∧ ∀ m : ℕ, 1 ≤ m →
      c1 * (m : ℝ) / Real.log ((m : ℝ) + 2) ≤ 1 + (oddPrimeCounting (m / 2) : ℝ) / 2 := by
  rcases prime_counting_lower with ⟨c0, hc0, hpi⟩
  refine ⟨min (c0 / 8) (Real.log 3 / 10), by positivity, ?_⟩
  intro m hm
  have hlog_pos : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm])
  by_cases hm8 : m < 8
  · have hlog3 : Real.log 3 ≤ Real.log ((m : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm])
    have hc1 : min (c0 / 8) (Real.log 3 / 10) ≤ Real.log 3 / 10 := min_le_right _ _
    have hm_le : (m : ℝ) ≤ 7 := by exact_mod_cast (by omega : m ≤ 7)
    have hnonneg : (0 : ℝ) ≤ (oddPrimeCounting (m / 2) : ℝ) / 2 := by positivity
    have hrhs : (1 : ℝ) ≤ 1 + (oddPrimeCounting (m / 2) : ℝ) / 2 := by linarith
    refine le_trans ?_ hrhs
    rw [div_le_iff₀ hlog_pos]
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    nlinarith
  · push Not at hm8
    have hm2 : 2 ≤ m / 2 := by omega
    have hodd := oddPrimeCounting_eq_primeCounting_sub_one hm2
    have hpi_m := hpi (m / 2) hm2
    have hm_div : (m : ℝ) / 4 ≤ ((m / 2 : ℕ) : ℝ) := by
      have : m ≤ 2 * (m / 2) + 1 := by omega
      have h8 : (8 : ℝ) ≤ m := by exact_mod_cast hm8
      have hcast : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hlog_le : Real.log ((m / 2 : ℕ) : ℝ) ≤ Real.log ((m : ℝ) + 2) := by
      apply Real.log_le_log
      · exact_mod_cast (by omega : 0 < m / 2)
      · have : m / 2 ≤ m + 2 := by omega
        exact_mod_cast this
    have hlog_m2_pos : 0 < Real.log ((m / 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m / 2))
    have hc1 : min (c0 / 8) (Real.log 3 / 10) ≤ c0 / 8 := min_le_left _ _
    have hstep1 : min (c0 / 8) (Real.log 3 / 10) * (m : ℝ) / Real.log ((m : ℝ) + 2) ≤
        (c0 * ((m / 2 : ℕ) : ℝ) / Real.log ((m / 2 : ℕ) : ℝ)) / 2 := by
      rw [div_div, div_le_div_iff₀ hlog_pos (by positivity)]
      have h1 : min (c0 / 8) (Real.log 3 / 10) * (m : ℝ) * 2 ≤ c0 * ((m / 2 : ℕ) : ℝ) := by
        have : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      have h2 := mul_le_mul h1 hlog_le hlog_m2_pos.le (by positivity)
      linarith
    have hstep2 : (c0 * ((m / 2 : ℕ) : ℝ) / Real.log ((m / 2 : ℕ) : ℝ)) / 2 ≤
        (Nat.primeCounting (m / 2) : ℝ) / 2 := by linarith
    have hstep3 : (Nat.primeCounting (m / 2) : ℝ) / 2 ≤ 1 + (oddPrimeCounting (m / 2) : ℝ) / 2 := by
      have hcast : (oddPrimeCounting (m / 2) : ℝ) + 1 = (Nat.primeCounting (m / 2) : ℝ) := by exact_mod_cast hodd
      linarith
    linarith

/-- Helper: for `n ≥ 3`, `centralBinom n ≤ (2n)^sqrt(2n) * 4^(2n/3) * (2n)^(π(2n) - π(n))`. -/
lemma centralBinom_le_mul_prod_bertrand (n : ℕ) (hn : 3 ≤ n) :
    Nat.centralBinom n ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        (2 * n) ^ (Nat.primeCounting (2 * n) - Nat.primeCounting n) := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  let S_lo := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  let S_hi := (Finset.Ioc n (2 * n)).filter Nat.Prime
  have hprod_split : Nat.centralBinom n =
      (∏ p ∈ S_lo, p ^ (Nat.centralBinom n).factorization p) *
      (∏ p ∈ S_hi, p ^ (Nat.centralBinom n).factorization p) := by
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S_lo, S_hi, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
      omega
    rw [← Finset.prod_union hdisj]
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply Finset.prod_subset
    · intro p hp
      simp only [Finset.mem_union, S_lo, S_hi, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp ⊢
      rcases hp with ⟨h1, _⟩ | ⟨⟨_, h1⟩, _⟩ <;> omega
    · intro p hp hp_not
      rw [Finset.mem_range, Nat.lt_succ_iff] at hp
      by_cases hp_prime : p.Prime
      · simp only [Finset.mem_union, S_lo, S_hi, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp_not
        have hgt : 2 * n / 3 < p := by
          by_contra hle; exact hp_not (Or.inl ⟨by omega, hp_prime⟩)
        have hle : p ≤ n := by
          by_contra hgt_n; exact hp_not (Or.inr ⟨⟨by omega, hp⟩, hp_prime⟩)
        have h3 : 2 * n < 3 * p := by omega
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hle h3, pow_zero]
      · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hp_prime, pow_zero]
  rw [hprod_split]
  apply Nat.mul_le_mul
  · rw [← Finset.prod_filter_mul_prod_filter_not S_lo (· ≤ Nat.sqrt (2 * n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod fun p _ =>
        Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)).trans ?_
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right n2_pos ?_
      have hsub : S_lo.filter (· ≤ Nat.sqrt (2 * n)) ⊆ Finset.Icc 1 (Nat.sqrt (2 * n)) := by
        intro p hp
        simp only [Finset.mem_filter, S_lo, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1.2.one_lt.le, hp.2⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod (g := id) fun p hp => ?_).trans ?_
      · simp only [Finset.mem_filter, S_lo] at hp
        have hle1 : (Nat.centralBinom n).factorization p ≤ 1 :=
          Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 hp.2)
        exact (Nat.pow_le_pow_right hp.1.2.one_lt.le hle1).trans (by simp)
      · unfold primorial
        apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
        intro p hp _
        exact (Finset.mem_filter.mp hp).2.one_lt.le
  · have hcard : S_hi.card = Nat.primeCounting (2 * n) - Nat.primeCounting n := by
      unfold Nat.primeCounting Nat.primeCounting'
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆ (Finset.range (2 * n + 1)).filter Nat.Prime := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨by omega, hp.2⟩
      rw [← Finset.card_sdiff_of_subset hsub]
      congr 1
      ext p
      simp only [S_hi, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨⟨by omega, hp⟩, fun h => by omega⟩
      · rintro ⟨⟨h1, hp⟩, h2⟩
        have hgt : n < p := by by_contra hle; exact h2 ⟨by omega, hp⟩
        exact ⟨⟨hgt, by omega⟩, hp⟩
    calc ∏ p ∈ S_hi, p ^ (Nat.centralBinom n).factorization p
        ≤ ∏ _p ∈ S_hi, (2 * n) := by
          apply Finset.prod_le_prod
          intro p hp
          simp only [S_hi, Finset.mem_filter, Finset.mem_Ioc] at hp
          have hle1 : (Nat.centralBinom n).factorization p ≤ 1 := by
            apply Nat.factorization_choose_le_one
            nlinarith
          exact (Nat.pow_le_pow_right hp.2.one_lt.le hle1).trans (by simpa using hp.1.2)
      _ = (2 * n) ^ S_hi.card := by rw [Finset.prod_const]
      _ = (2 * n) ^ (Nat.primeCounting (2 * n) - Nat.primeCounting n) := by rw [hcard]

/-- Input 3: Erdős (1932) quantitative Bertrand lower bound:
    `∃ cB > 0, ∃ x0, ∀ x ≥ x0, cB * x / log x ≤ π_odd(2x) - π_odd(x)`. -/
theorem bertrand_quantitative :
    ∃ cB : ℝ, 0 < cB ∧ ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      cB * (x : ℝ) / Real.log (x : ℝ) ≤ (oddPrimeCounting (2 * x) - oddPrimeCounting x : ℝ) := by
  refine ⟨Real.log 2 / 6, by positivity, 20000000, ?_⟩
  intro n hn
  have hodd_eq : (oddPrimeCounting (2 * n) - oddPrimeCounting n : ℝ) =
      ((Nat.primeCounting (2 * n) - Nat.primeCounting n : ℕ) : ℝ) := by
    have h1 := oddPrimeCounting_eq_primeCounting_sub_one (by omega : 2 ≤ 2 * n)
    have h2 := oddPrimeCounting_eq_primeCounting_sub_one (by omega : 2 ≤ n)
    have hmono : Nat.primeCounting n ≤ Nat.primeCounting (2 * n) :=
      Nat.monotone_primeCounting (by omega)
    rw [Nat.cast_sub hmono]
    have h1r : (oddPrimeCounting (2 * n) : ℝ) + 1 = (Nat.primeCounting (2 * n) : ℝ) := by exact_mod_cast h1
    have h2r : (oddPrimeCounting n : ℝ) + 1 = (Nat.primeCounting n : ℝ) := by exact_mod_cast h2
    linarith
  rw [hodd_eq]
  set D : ℕ := Nat.primeCounting (2 * n) - Nat.primeCounting n
  have h4_lt : 4 ^ n < n * Nat.centralBinom n :=
    Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hcb_le := centralBinom_le_mul_prod_bertrand n (by omega)
  have hcomb : 4 ^ n < n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ D) :=
    lt_of_lt_of_le h4_lt (Nat.mul_le_mul_left n hcb_le)
  have hcomb_r : (4 : ℝ) ^ n < (n : ℝ) * ((2 * (n : ℝ)) ^ Nat.sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3) * (2 * (n : ℝ)) ^ D) := by
    exact_mod_cast hcomb
  have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hlog_ineq : Real.log ((4 : ℝ) ^ n) <
      Real.log ((n : ℝ) * ((2 * (n : ℝ)) ^ Nat.sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3) * (2 * (n : ℝ)) ^ D)) :=
    Real.log_lt_log h4n_pos hcomb_r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  rw [Real.log_pow, Real.log_mul hn_pos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog_ineq
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have h2n3_le : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    have : 3 * (2 * n / 3) ≤ 2 * n := Nat.mul_div_le (2 * n) 3
    have hcast : (3 : ℝ) * ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast this
    linarith
  have hsqrt_le : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    have : Nat.sqrt (2 * n) * Nat.sqrt (2 * n) ≤ 2 * n := Nat.sqrt_le (2 * n)
    have hcast : (Nat.sqrt (2 * n) : ℝ) * (Nat.sqrt (2 * n) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast this
    nlinarith
  set r : ℝ := Real.sqrt (Real.sqrt (2 * (n : ℝ)))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h2n_pos)
  have hr2 : r ^ 2 = Real.sqrt (2 * (n : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r ^ 4 = 2 * (n : ℝ) := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (2 * (n : ℝ))) ^ 2 := by rw [hr2]
      _ = 2 * (n : ℝ) := Real.sq_sqrt h2n_pos.le
  have hr_ge72 : (72 : ℝ) ≤ r := by
    by_contra hlt
    push Not at hlt
    have h1 : r ^ 2 < 72 ^ 2 := by nlinarith
    have h2 : r ^ 4 < 72 ^ 4 := by nlinarith
    have h3 : (40000000 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 40000000 ≤ 2 * n)
    linarith
  have hlog2n_le : Real.log (2 * (n : ℝ)) ≤ 4 * r := by
    have h1 : Real.log (2 * (n : ℝ)) = 4 * Real.log r := by
      rw [← hr4, Real.log_pow]; ring
    have h2 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
    linarith
  have hlogn_le : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log hn_pos (by linarith)
  have hlog2n_nonneg : 0 ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast (by omega : 1 ≤ n)])
  have herr_bound : Real.log (n : ℝ) + (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) ≤ 8 * r ^ 3 := by
    have h1 : (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) ≤ r ^ 2 * (4 * r) := by
      rw [hr2]
      exact mul_le_mul hsqrt_le hlog2n_le hlog2n_nonneg (Real.sqrt_nonneg _)
    have h2 : 4 * r ≤ 4 * r ^ 3 := by nlinarith
    nlinarith
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have herr_small : 8 * r ^ 3 ≤ (n : ℝ) * Real.log 2 / 3 := by
    have : 0 < r ^ 3 := by positivity
    nlinarith
  have hD_mul : (n : ℝ) * Real.log 2 / 3 ≤ (D : ℝ) * Real.log (2 * (n : ℝ)) := by
    have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    have h2n3_mul : ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 ≤ (2 * (n : ℝ) / 3) * Real.log 4 :=
      mul_le_mul_of_nonneg_right h2n3_le hlog4_pos.le
    rw [hlog4] at hlog_ineq h2n3_mul
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2_le_logn : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  have hlog2n_le_2logn : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) hn_pos.ne']
    linarith
  rw [div_le_iff₀ hlogn_pos]
  have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  nlinarith

/-- Input 4: Elementary binomial divisibility for Stage 2:
    `∏_{b < p ≤ a} p ∣ Nat.choose a b` whenever `b ≤ a < 2 * b`. -/
theorem uTop_dvd_choose {a b : ℕ} (hba : b ≤ a) (h2b : a < 2 * b) :
    (∏ p ∈ (Finset.Ioc b a).filter Nat.Prime, p) ∣ Nat.choose a b := by
  apply Finset.prod_primes_dvd
  · intro p hp; exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨hb_lt, ha_le⟩, hp_prime⟩
    have hfact : Nat.choose a b * b.factorial * (a - b).factorial = a.factorial :=
      Nat.choose_mul_factorial_mul_factorial hba
    have hp_dvd_a : p ∣ a.factorial := hp_prime.dvd_factorial.mpr ha_le
    have hp_ndvd_b : ¬ (p ∣ b.factorial) := by
      rw [hp_prime.dvd_factorial]; omega
    have hp_ndvd_ab : ¬ (p ∣ (a - b).factorial) := by
      rw [hp_prime.dvd_factorial]; omega
    rw [← hfact] at hp_dvd_a
    rcases hp_prime.dvd_mul.mp hp_dvd_a with h1 | h2
    · rcases hp_prime.dvd_mul.mp h1 with h3 | h4
      · exact h3
      · exact absurd h4 hp_ndvd_b
    · exact absurd h2 hp_ndvd_ab

end Erdos18

end

section

-- vinnor: Entropy.lean
/-!
# Erdos18/Entropy.lean (Layer 2 — Lemmas 1, 2, 3)

Formalizes:
- Lemma 1 (`binEntropy_sq_le`, `binEntropy_xor_gain`): elementary binary entropy & XOR bias inequalities.
- Lemma 2 (`Hnat_conv_sub_ge_bitwise`): bitwise chain-rule entropy gain on `Fin (2^k)`.
- Lemma 3 (`mod_two_pow_covering`): parametric mod-`2^k` covering with `O((log k)^4)` strictly distinct divisors.
-/

namespace Erdos18

open Finset Real

/-! ## Lemma 1: Elementary Binary Entropy & XOR Gain (in nats) -/

/-- Helper: `Real.log x ≤ (x - 1) / Real.sqrt x` for all `x ≥ 1`. -/
lemma log_le_sub_one_div_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x - 1) / Real.sqrt x := by
  set t : ℝ := Real.sqrt x
  have ht1 : 1 ≤ t := Real.one_le_sqrt.mpr hx
  have ht_pos : 0 < t := by linarith
  have htsq : t ^ 2 = x := Real.sq_sqrt (by linarith)
  let f : ℝ → ℝ := fun u => u - u⁻¹ - 2 * Real.log u
  have hderiv : ∀ u ∈ Set.Ici (1 : ℝ), HasDerivAt f (1 + u⁻¹ ^ 2 - 2 * u⁻¹) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have h1 : HasDerivAt (fun u : ℝ => u) 1 u := hasDerivAt_id u
    have h2 : HasDerivAt (fun u : ℝ => u⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu_pos.ne'
    have h3 : HasDerivAt (fun u : ℝ => 2 * Real.log u) (2 * u⁻¹) u :=
      (Real.hasDerivAt_log hu_pos.ne').const_mul 2
    have h123 : HasDerivAt f (1 - -(u ^ 2)⁻¹ - 2 * u⁻¹) u := (h1.sub h2).sub h3
    convert h123 using 1
    field_simp [hu_pos.ne']; ring
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hderiv u (interior_subset hu)).deriv]
      have : 1 + u⁻¹ ^ 2 - 2 * u⁻¹ = (1 - u⁻¹) ^ 2 := by ring
      rw [this]
      exact sq_nonneg _
  have hf0 : f 1 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) ht1 ht1
  have hf1 : f 1 = 0 := by simp [f]
  have hlogx : Real.log x = 2 * Real.log t := by
    rw [← htsq, Real.log_pow]; ring
  rw [hf1] at hf0
  dsimp [f] at hf0
  rw [hlogx, ← htsq]
  have : (t ^ 2 - 1) / t = t - t⁻¹ := by field_simp [ht_pos.ne']
  linarith

/-- Lemma 1a: `2 * (binEntropy q)^2 ≤ 4 * q * (1 - q)` for all `q ∈ [0, 1]`. -/
theorem binEntropy_sq_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    2 * (Real.binEntropy q) ^ 2 ≤ 4 * q * (1 - q) := by
  by_cases h0 : q = 0
  · subst h0; simp [Real.binEntropy]
  by_cases h1 : q = 1
  · subst h1; simp [Real.binEntropy]
  have hqp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm h0)
  have h1qp : 0 < 1 - q := by linarith [lt_of_le_of_ne hq1 h1]
  have hinv_q : 1 ≤ q⁻¹ := one_le_inv₀ hqp |>.mpr hq1
  have hinv_1q : 1 ≤ (1 - q)⁻¹ := one_le_inv₀ h1qp |>.mpr (by linarith)
  have hlog_q : Real.log q⁻¹ ≤ (q⁻¹ - 1) / Real.sqrt q⁻¹ := log_le_sub_one_div_sqrt hinv_q
  have hlog_1q : Real.log (1 - q)⁻¹ ≤ ((1 - q)⁻¹ - 1) / Real.sqrt (1 - q)⁻¹ := log_le_sub_one_div_sqrt hinv_1q
  have hterm1 : q * Real.log q⁻¹ ≤ (1 - q) * Real.sqrt q := by
    have hmul := mul_le_mul_of_nonneg_left hlog_q hqp.le
    refine hmul.trans_eq ?_
    rw [Real.sqrt_inv]
    have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hqp).ne'
    have hsq2 : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0
    field_simp [hqp.ne', hsq]
  have hterm2 : (1 - q) * Real.log (1 - q)⁻¹ ≤ q * Real.sqrt (1 - q) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_1q h1qp.le
    refine hmul.trans_eq ?_
    rw [Real.sqrt_inv]
    have hsq : Real.sqrt (1 - q) ≠ 0 := (Real.sqrt_pos.mpr h1qp).ne'
    have hsq2 : Real.sqrt (1 - q) * Real.sqrt (1 - q) = 1 - q := Real.mul_self_sqrt h1qp.le
    field_simp [h1qp.ne', hsq]; ring
  have hbin_eq : Real.binEntropy q = q * Real.log q⁻¹ + (1 - q) * Real.log (1 - q)⁻¹ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
        Real.log_inv, Real.log_inv]
    ring
  have hbin_le : Real.binEntropy q ≤ Real.sqrt (q * (1 - q)) * (Real.sqrt (1 - q) + Real.sqrt q) := by
    rw [hbin_eq, Real.sqrt_mul hq0]
    have hsq_q : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0
    have hsq_1q : Real.sqrt (1 - q) * Real.sqrt (1 - q) = 1 - q := Real.mul_self_sqrt h1qp.le
    have hid : Real.sqrt q * Real.sqrt (1 - q) * (Real.sqrt (1 - q) + Real.sqrt q) =
        (1 - q) * Real.sqrt q + q * Real.sqrt (1 - q) := by
      calc Real.sqrt q * Real.sqrt (1 - q) * (Real.sqrt (1 - q) + Real.sqrt q)
          = Real.sqrt q * (Real.sqrt (1 - q) * Real.sqrt (1 - q)) +
            (Real.sqrt q * Real.sqrt q) * Real.sqrt (1 - q) := by ring
        _ = (1 - q) * Real.sqrt q + q * Real.sqrt (1 - q) := by rw [hsq_1q, hsq_q]; ring
    linarith
  have hsum_sq : (Real.sqrt (1 - q) + Real.sqrt q) ^ 2 ≤ 2 := by
    have h1s : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt h1qp.le
    have h2s : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
    have hdiff : 0 ≤ (Real.sqrt (1 - q) - Real.sqrt q) ^ 2 := sq_nonneg _
    nlinarith
  have hbin_nonneg : 0 ≤ Real.binEntropy q := Real.binEntropy_nonneg hq0 hq1
  have hsq_le : (Real.binEntropy q) ^ 2 ≤ (Real.sqrt (q * (1 - q)) * (Real.sqrt (1 - q) + Real.sqrt q)) ^ 2 :=
    sq_le_sq' (by linarith [show 0 ≤ Real.sqrt (q * (1 - q)) * (Real.sqrt (1 - q) + Real.sqrt q) by positivity]) hbin_le
  have hsq_rhs : (Real.sqrt (q * (1 - q)) * (Real.sqrt (1 - q) + Real.sqrt q)) ^ 2 =
      q * (1 - q) * (Real.sqrt (1 - q) + Real.sqrt q) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hsq_rhs] at hsq_le
  have hq1q : 0 ≤ q * (1 - q) := by positivity
  nlinarith

/-- Helper: `g(u) = log 2 - binEntropy ((1 - u) / 2)` satisfies `g(α * β) ≤ β^2 * g(α)` for `α, β ∈ [0, 1]`. -/
lemma binEntropy_deficit_mul_le {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Real.log 2 - Real.binEntropy ((1 - α * β) / 2) ≤
      β ^ 2 * (Real.log 2 - Real.binEntropy ((1 - α) / 2)) := by
  let g : ℝ → ℝ := fun u => Real.log 2 - Real.binEntropy ((1 - u) / 2)
  change g (α * β) ≤ β ^ 2 * g α
  have hg0 : g 0 = 0 := by
    simp only [g, sub_zero]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, one_div, Real.log_inv]; ring
  by_cases hαz : α = 0
  · subst hαz; simp [hg0]
  by_cases hβz : β = 0
  · subst hβz; simp [hg0]
  have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
  have hβp : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβz)
  -- Helper derivatives for 1 + u and 1 - u
  have hd_add1 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => 1 + v) 1 u := fun u =>
    (hasDerivAt_id u).const_add 1
  have hd_sub1 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => 1 - v) (-1) u := fun u => by
    simpa using (hasDerivAt_id u).const_sub 1
  -- Step 1: ψ(u) = u / (1 - u^2) - (1/2) * (log(1 + u) - log(1 - u)) ≥ 0 on [0, 1)
  let ψ : ℝ → ℝ := fun u => u / (1 - u ^ 2) - (1 / 2) * (Real.log (1 + u) - Real.log (1 - u))
  have hψ_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt ψ (2 * u ^ 2 / (1 - u ^ 2) ^ 2) u := by
    intro u hu
    have hu1 : 1 - u ≠ 0 := by linarith [hu.2]
    have hu2 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu12 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hden : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-2 * u) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)
      convert h using 1; ring
    have hA : HasDerivAt (fun v : ℝ => v / (1 - v ^ 2))
        ((1 * (1 - u ^ 2) - u * (-2 * u)) / (1 - u ^ 2) ^ 2) u :=
      (hasDerivAt_id u).div hden hu12
    have hB : HasDerivAt (fun v : ℝ => Real.log (1 + v)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log hu2).comp u (hd_add1 u)
    have hC : HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((1 - u)⁻¹ * (-1)) u :=
      (Real.hasDerivAt_log hu1).comp u (hd_sub1 u)
    have hBC : HasDerivAt (fun v : ℝ => (1 / 2) * (Real.log (1 + v) - Real.log (1 - v)))
        ((1 / 2) * ((1 + u)⁻¹ * 1 - (1 - u)⁻¹ * (-1))) u := (hB.sub hC).const_mul (1 / 2 : ℝ)
    convert hA.sub hBC using 1
    field_simp [hu1, hu2, hu12]; ring
  have hψ_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ ψ u := by
    have hmono : MonotoneOn ψ (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · exact fun u hu => (hψ_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hψ_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [(hψ_deriv u (interior_subset hu)).deriv]
        positivity
    intro u hu
    have h0 : ψ 0 = 0 := by simp [ψ]
    rw [← h0]
    exact hmono (by simp) hu hu.1
  -- Step 2: g'(u) = (1/2) * (log(1 + u) - log(1 - u)) on [0, 1)
  have hg_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g ((1 / 2) * (Real.log (1 + u) - Real.log (1 - u))) u := by
    intro u hu
    have h1 : 0 < (1 - u) / 2 := by linarith [hu.2]
    have h2 : 0 < (1 + u) / 2 := by linarith [hu.1]
    have hg_eq : g = fun v => Real.log 2 - (Real.negMulLog ((1 - v) / 2) + Real.negMulLog ((1 + v) / 2)) := by
      ext v
      simp only [g, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      have : 1 - (1 - v) / 2 = (1 + v) / 2 := by ring
      rw [this]
    rw [hg_eq]
    have hlin1 : HasDerivAt (fun v : ℝ => (1 - v) / 2) (-1 / 2) u := by
      simpa using (hd_sub1 u).div_const 2
    have hlin2 : HasDerivAt (fun v : ℝ => (1 + v) / 2) (1 / 2) u := by
      simpa using (hd_add1 u).div_const 2
    have hd1 := (Real.hasDerivAt_negMulLog h1.ne').comp u hlin1
    have hd2 := (Real.hasDerivAt_negMulLog h2.ne').comp u hlin2
    have hsub := (hasDerivAt_const u (Real.log 2)).sub (hd1.add hd2)
    have hsub' : HasDerivAt (fun v : ℝ => Real.log 2 - (Real.negMulLog ((1 - v) / 2) + Real.negMulLog ((1 + v) / 2)))
        (0 - ((-Real.log ((1 - u) / 2) - 1) * (-1 / 2) + (-Real.log ((1 + u) / 2) - 1) * (1 / 2))) u := hsub
    convert hsub' using 1
    rw [Real.log_div (by linarith [hu.2]) (by norm_num), Real.log_div (by linarith [hu.1]) (by norm_num)]
    ring
  -- Step 3: φ(u) = u * (1/2) * (log(1 + u) - log(1 - u)) - 2 * g(u) ≥ 0 on [0, 1)
  let φ : ℝ → ℝ := fun u => u * ((1 / 2) * (Real.log (1 + u) - Real.log (1 - u))) - 2 * g u
  have hφ_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt φ (ψ u) u := by
    intro u hu
    have hu1 : 1 - u ≠ 0 := by linarith [hu.2]
    have hu2 : 1 + u ≠ 0 := by linarith [hu.1]
    have hu12 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hB : HasDerivAt (fun v : ℝ => Real.log (1 + v)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log hu2).comp u (hd_add1 u)
    have hC : HasDerivAt (fun v : ℝ => Real.log (1 - v)) ((1 - u)⁻¹ * (-1)) u :=
      (Real.hasDerivAt_log hu1).comp u (hd_sub1 u)
    have h1 : HasDerivAt (fun v : ℝ => v * ((1 / 2) * (Real.log (1 + v) - Real.log (1 - v))))
        (1 * ((1 / 2) * (Real.log (1 + u) - Real.log (1 - u))) +
          u * ((1 / 2) * ((1 + u)⁻¹ * 1 - (1 - u)⁻¹ * (-1)))) u :=
      (hasDerivAt_id u).mul ((hB.sub hC).const_mul (1 / 2 : ℝ))
    have h2 : HasDerivAt (fun v : ℝ => 2 * g v) (2 * ((1 / 2) * (Real.log (1 + u) - Real.log (1 - u)))) u :=
      (hg_deriv u hu).const_mul 2
    have h12 : HasDerivAt φ
        (1 * ((1 / 2) * (Real.log (1 + u) - Real.log (1 - u))) +
          u * ((1 / 2) * ((1 + u)⁻¹ * 1 - (1 - u)⁻¹ * (-1))) -
          2 * ((1 / 2) * (Real.log (1 + u) - Real.log (1 - u)))) u := h1.sub h2
    convert h12 using 1
    dsimp [ψ]
    field_simp [hu1, hu2, hu12]; ring
  have hφ_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ φ u := by
    have hmono : MonotoneOn φ (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · exact fun u hu => (hφ_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hφ_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [(hφ_deriv u (interior_subset hu)).deriv]
        exact hψ_nonneg u (interior_subset hu)
    intro u hu
    have h0 : φ 0 = 0 := by simp [φ, hg0]
    rw [← h0]
    exact hmono (by simp) hu hu.1
  -- Step 4: h(u) = g(u) / u^2 is monotone on (0, 1]
  let h : ℝ → ℝ := fun u => g u / u ^ 2
  have hh_mono : MonotoneOn h (Set.Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    · apply ContinuousOn.div
      · have hg_cont : Continuous g := by
          have hg_eq : g = fun v => Real.log 2 - (Real.negMulLog ((1 - v) / 2) + Real.negMulLog ((1 + v) / 2)) := by
            ext v
            simp only [g, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
            have : 1 - (1 - v) / 2 = (1 + v) / 2 := by ring
            rw [this]
          rw [hg_eq]
          fun_prop
        exact hg_cont.continuousOn
      · exact (continuous_pow 2).continuousOn
      · intro u hu; exact pow_ne_zero 2 hu.1.ne'
    · intro u hu
      rw [interior_Ioc] at hu
      have hd : HasDerivAt h
          (((1 / 2) * (Real.log (1 + u) - Real.log (1 - u)) * u ^ 2 - g u * (2 * u ^ (2 - 1))) / (u ^ 2) ^ 2) u :=
        (hg_deriv u ⟨hu.1.le, hu.2⟩).div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu.1.ne')
      exact hd.differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ioc] at hu
      have hd : HasDerivAt h
          (((1 / 2) * (Real.log (1 + u) - Real.log (1 - u)) * u ^ 2 - g u * (2 * u ^ (2 - 1))) / (u ^ 2) ^ 2) u :=
        (hg_deriv u ⟨hu.1.le, hu.2⟩).div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu.1.ne')
      rw [hd.deriv]
      have hnum : (1 / 2) * (Real.log (1 + u) - Real.log (1 - u)) * u ^ 2 - g u * (2 * u ^ (2 - 1)) = u * φ u := by
        dsimp [φ]; ring
      rw [hnum]
      exact div_nonneg (mul_nonneg hu.1.le (hφ_nonneg u ⟨hu.1.le, hu.2⟩)) (sq_nonneg _)
  have hle : h (α * β) ≤ h α := hh_mono ⟨mul_pos hαp hβp, by nlinarith⟩ ⟨hαp, hα1⟩ (by nlinarith)
  dsimp [h] at hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle
  have hα2 : 0 < α ^ 2 := by positivity
  nlinarith

/-- Lemma 1b: XOR entropy gain inequality for independent biased bits. -/
theorem binEntropy_xor_gain {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let α := |1 - 2 * p|
    let β := |1 - 2 * q|
    Real.binEntropy ((1 - α * β) / 2) - Real.binEntropy p ≥
      2 * (Real.binEntropy q) ^ 2 * (Real.log 2 - Real.binEntropy p) := by
  intro α β
  have hα0 : 0 ≤ α := abs_nonneg _
  have hα1 : α ≤ 1 := by dsimp [α]; rw [abs_le]; constructor <;> linarith
  have hβ0 : 0 ≤ β := abs_nonneg _
  have hβ1 : β ≤ 1 := by dsimp [β]; rw [abs_le]; constructor <;> linarith
  have hp_symm : Real.binEntropy ((1 - α) / 2) = Real.binEntropy p := by
    dsimp [α]
    by_cases h : 0 ≤ 1 - 2 * p
    · rw [abs_of_nonneg h]; congr 1; ring
    · rw [abs_of_neg (lt_of_not_ge h)]
      have : (1 - -(1 - 2 * p)) / 2 = 1 - p := by ring
      rw [this, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp [sub_sub_cancel, add_comm]
  have hdef := binEntropy_deficit_mul_le hα0 hα1 hβ0 hβ1
  rw [hp_symm] at hdef
  have h1b2 : 1 - β ^ 2 = 4 * q * (1 - q) := by
    dsimp [β]; rw [sq_abs]; ring
  have hq_sq := binEntropy_sq_le hq0 hq1
  have hdef_nonneg : 0 ≤ Real.log 2 - Real.binEntropy p := by
    have := Real.binEntropy_le_log_two (p := p)
    linarith
  nlinarith

end Erdos18


/-! ## Lemma 2: Finite Shannon Entropy & Bitwise Chain-Rule Gain on `Fin (2^k)` -/

namespace Erdos18

open Finset Real

/-- A probability mass function on `Fin N`. -/
structure PMF_Fin (N : ℕ) where
  p : Fin N → ℝ
  nonneg : ∀ x, 0 ≤ p x
  sum_one : ∑ x : Fin N, p x = 1


theorem pmfFin_eq_of_pointwise {N : ℕ} (μ ν : PMF_Fin N)
    (h : ∀ x, μ.p x = ν.p x) : μ = ν := by
  have hp : μ.p = ν.p := funext h
  cases μ
  cases ν
  cases hp
  rfl


lemma PMF_Fin.le_one {N : ℕ} (μ : PMF_Fin N) (x : Fin N) : μ.p x ≤ 1 := by
  rw [← μ.sum_one]
  exact Finset.single_le_sum (fun y _ => μ.nonneg y) (Finset.mem_univ x)

/-- Shannon entropy in nats: `Hnat μ = ∑ x, -μ(x) * log(μ(x))`. -/
noncomputable def Hnat {N : ℕ} (μ : PMF_Fin N) : ℝ :=
  ∑ x : Fin N, Real.negMulLog (μ.p x)

/-- Support of a `PMF_Fin N`. -/
noncomputable def suppFin {N : ℕ} (μ : PMF_Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun x => 0 < μ.p x)

/-- `Hnat μ ≤ log |supp μ|` (4-line elementary proof via `log t ≤ t - 1`). -/
theorem Hnat_le_log_supp {N : ℕ} (μ : PMF_Fin N) :
    Hnat μ ≤ Real.log ((suppFin μ).card : ℝ) := by
  have hne : (suppFin μ).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∀ x : Fin N, μ.p x = 0 := by
      intro x
      have hx : x ∉ suppFin μ := by rw [h]; simp
      simp only [suppFin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      exact le_antisymm hx (μ.nonneg x)
    have : ∑ x : Fin N, μ.p x = 0 := Finset.sum_eq_zero fun x _ => hzero x
    linarith [μ.sum_one]
  have hcard_pos : (0 : ℝ) < ((suppFin μ).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hsum_supp : ∑ x ∈ suppFin μ, μ.p x = 1 := by
    rw [← μ.sum_one]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp only [suppFin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
    exact le_antisymm hx (μ.nonneg x)
  have hH_supp : Hnat μ = ∑ x ∈ suppFin μ, Real.negMulLog (μ.p x) := by
    unfold Hnat
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp only [suppFin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
    rw [le_antisymm hx (μ.nonneg x), Real.negMulLog_zero]
  rw [hH_supp]
  have hdiff : ∑ x ∈ suppFin μ, (Real.negMulLog (μ.p x) - μ.p x * Real.log ((suppFin μ).card : ℝ)) ≤ 0 := by
    calc ∑ x ∈ suppFin μ, (Real.negMulLog (μ.p x) - μ.p x * Real.log ((suppFin μ).card : ℝ))
        = ∑ x ∈ suppFin μ, μ.p x * Real.log (1 / (μ.p x * ((suppFin μ).card : ℝ))) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hpx : 0 < μ.p x := (Finset.mem_filter.mp hx).2
          rw [Real.negMulLog, one_div, Real.log_inv, Real.log_mul hpx.ne' hcard_pos.ne']
          ring
      _ ≤ ∑ x ∈ suppFin μ, μ.p x * (1 / (μ.p x * ((suppFin μ).card : ℝ)) - 1) := by
          apply Finset.sum_le_sum
          intro x hx
          have hpx : 0 < μ.p x := (Finset.mem_filter.mp hx).2
          exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hpx.le
      _ = ∑ x ∈ suppFin μ, (1 / ((suppFin μ).card : ℝ) - μ.p x) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hpx : 0 < μ.p x := (Finset.mem_filter.mp hx).2
          field_simp [hpx.ne', hcard_pos.ne']
      _ = 1 - 1 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_supp]
          field_simp [hcard_pos.ne']
      _ = 0 := sub_self 1
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_supp, one_mul] at hdiff
  linarith

/-- Pushforward of a `PMF_Fin N` along a bijection `e : Fin N ≃ Fin N`. -/
noncomputable def pushforwardEquiv {N : ℕ} (e : Fin N ≃ Fin N) (μ : PMF_Fin N) : PMF_Fin N where
  p x := μ.p (e.symm x)
  nonneg x := μ.nonneg (e.symm x)
  sum_one := by
    rw [Equiv.sum_comp e.symm μ.p]
    exact μ.sum_one

theorem Hnat_pushforwardEquiv {N : ℕ} (e : Fin N ≃ Fin N) (μ : PMF_Fin N) :
    Hnat (pushforwardEquiv e μ) = Hnat μ := by
  unfold Hnat pushforwardEquiv
  exact Equiv.sum_comp e.symm (fun x => Real.negMulLog (μ.p x))

/-- Finite convex mixture of `PMF_Fin N` distributions. -/
noncomputable def mixPMF {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1)
    (μ : ι → PMF_Fin N) : PMF_Fin N where
  p x := ∑ i : ι, w i * (μ i).p x
  nonneg x := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) ((μ i).nonneg x)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (μ _).sum_one, mul_one]
    exact hw1

/-- Concavity of Shannon entropy under convex mixtures. -/
theorem Hnat_mixPMF_ge {N : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1)
    (μ : ι → PMF_Fin N) :
    ∑ i : ι, w i * Hnat (μ i) ≤ Hnat (mixPMF w hw0 hw1 μ) := by
  unfold Hnat mixPMF
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  have hconc := Real.strictConcaveOn_negMulLog.concaveOn.le_map_sum
    (t := Finset.univ) (w := w) (p := fun i => (μ i).p x)
    (fun i _ => hw0 i) hw1 (fun i _ => Set.mem_Ici.mpr ((μ i).nonneg x))
  simpa [smul_eq_mul] using hconc

/-- Subtraction modulo `N` on `Fin N` (for `N > 0`). -/
def subModFin {N : ℕ} (hN : 0 < N) (u a : Fin N) : Fin N :=
  ⟨(u.val + (N - a.val)) % N, Nat.mod_lt _ hN⟩

lemma subModFin_involutive {N : ℕ} (hN : 0 < N) (u a : Fin N) :
    subModFin hN u (subModFin hN u a) = a := by
  apply Fin.ext
  dsimp [subModFin]
  have hu := u.isLt; have ha := a.isLt
  by_cases h : a.val ≤ u.val
  · have h1 : (u.val + (N - a.val)) % N = u.val - a.val := by
      have : u.val + (N - a.val) = (u.val - a.val) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : u.val + (N - (u.val - a.val)) = a.val + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have h1 : (u.val + (N - a.val)) % N = u.val + N - a.val := by
      have : u.val + (N - a.val) = u.val + N - a.val := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : u.val + (N - (u.val + N - a.val)) = a.val := by omega
    rw [this, Nat.mod_eq_of_lt ha]

lemma add_subModFin_mod {N : ℕ} (hN : 0 < N) (u a : Fin N) :
    (a.val + (subModFin hN u a).val) % N = u.val := by
  dsimp [subModFin]
  have hu := u.isLt; have ha := a.isLt
  by_cases h : a.val ≤ u.val
  · have h1 : (u.val + (N - a.val)) % N = u.val - a.val := by
      have : u.val + (N - a.val) = (u.val - a.val) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : a.val + (u.val - a.val) = u.val := by omega
    rw [this, Nat.mod_eq_of_lt hu]
  · have h1 : (u.val + (N - a.val)) % N = u.val + N - a.val := by
      have : u.val + (N - a.val) = u.val + N - a.val := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : a.val + (u.val + N - a.val) = u.val + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

/-- Convolution of two `PMF_Fin N` distributions modulo `N`. -/
noncomputable def convPMF {N : ℕ} (hN : 0 < N) (μ ν : PMF_Fin N) : PMF_Fin N where
  p u := ∑ a : Fin N, μ.p a * ν.p (subModFin hN u a)
  nonneg u := Finset.sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) (ν.nonneg _)
  sum_one := by
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fin N, ∑ u : Fin N, μ.p a * ν.p (subModFin hN u a) = μ.p a := by
      intro a
      rw [← Finset.mul_sum]
      -- u ↦ subModFin hN u a is a bijection on Fin N with inverse b ↦ (a + b) % N
      let e : Fin N ≃ Fin N :=
        { toFun := fun u => subModFin hN u a
          invFun := fun b => ⟨(a.val + b.val) % N, Nat.mod_lt _ hN⟩
          left_inv := fun u => by
            apply Fin.ext; exact add_subModFin_mod hN u a
          right_inv := fun b => by
            apply Fin.ext
            dsimp [subModFin]
            have ha := a.isLt; have hb := b.isLt
            by_cases h : a.val + b.val < N
            · rw [Nat.mod_eq_of_lt h]
              have : a.val + b.val + (N - a.val) = b.val + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
            · have : (a.val + b.val) % N = a.val + b.val - N := by
                calc (a.val + b.val) % N = ((a.val + b.val - N) + N) % N := by congr 1; omega
                  _ = (a.val + b.val - N) % N := Nat.add_mod_right _ N
                  _ = a.val + b.val - N := Nat.mod_eq_of_lt (by omega)
              rw [this]
              have : a.val + b.val - N + (N - a.val) = b.val := by omega
              rw [this, Nat.mod_eq_of_lt hb] }
      change μ.p a * ∑ u : Fin N, ν.p (e u) = μ.p a
      rw [Equiv.sum_comp e ν.p, ν.sum_one, mul_one]
    simp_rw [hinner]
    exact μ.sum_one

lemma convPMF_mixPMF_right {N : ℕ} (hN : 0 < N) {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1)
    (X : PMF_Fin N) (Y : ι → PMF_Fin N) :
    convPMF hN X (mixPMF w hw0 hw1 Y) = mixPMF w hw0 hw1 (fun i => convPMF hN X (Y i)) := by
  cases X
  apply pmfFin_eq_of_pointwise
  intro u
  dsimp [convPMF, mixPMF]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Prefix projection `Fin (2^k) → Fin (2^j)` (bottom `j` bits). -/
def prefMod (k j : ℕ) (x : Fin (2 ^ k)) : Fin (2 ^ j) :=
  ⟨x.val % 2 ^ j, Nat.mod_lt _ (Nat.two_pow_pos j)⟩

/-- Bit `j` of `x : Fin (2^k)`. -/
def bitAt (k j : ℕ) (x : Fin (2 ^ k)) : Bool :=
  decide ((x.val / 2 ^ j) % 2 = 1)

/-- Marginal probability of p r e f i x `a : Fin (2^j)`. -/
noncomputable def W_pref {k : ℕ} (μ : PMF_Fin (2 ^ k)) (j : ℕ) (a : Fin (2 ^ j)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a), μ.p x

/-- Joint probability of p r e f i x `a : Fin (2^j)` and bit `j` equal to `1`. -/
noncomputable def W_bit1 {k : ℕ} (μ : PMF_Fin (2 ^ k)) (j : ℕ) (a : Fin (2 ^ j)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a ∧ bitAt k j x = true), μ.p x

/-- Conditional probability `P(bit j = 1 | pref j = a)`. -/
noncomputable def q_bit {k : ℕ} (μ : PMF_Fin (2 ^ k)) (j : ℕ) (a : Fin (2 ^ j)) : ℝ :=
  if W_pref μ j a = 0 then 0 else W_bit1 μ j a / W_pref μ j a

/-- Conditional entropy of bit `j` given the bottom `j` bits (in nats). -/
noncomputable def condBitEnt {k : ℕ} (μ : PMF_Fin (2 ^ k)) (j : ℕ) : ℝ :=
  ∑ a : Fin (2 ^ j), W_pref μ j a * Real.binEntropy (q_bit μ j a)

lemma W_pref_nonneg {k : ℕ} (μ : PMF_Fin (2 ^ k)) (j : ℕ) (a : Fin (2 ^ j)) :
    0 ≤ W_pref μ j a :=
  Finset.sum_nonneg fun x _ => μ.nonneg x

lemma W_pref_sum_one {k : ℕ} (μ : PMF_Fin (2 ^ k)) (j : ℕ) :
    ∑ a : Fin (2 ^ j), W_pref μ j a = 1 := by
  unfold W_pref
  rw [Finset.sum_fiberwise_of_maps_to (g := prefMod k j) (fun _ _ => Finset.mem_univ _)]
  exact μ.sum_one

lemma W_bit1_le_W_pref {k : ℕ} (μ : PMF_Fin (2 ^ k)) (j : ℕ) (a : Fin (2 ^ j)) :
    W_bit1 μ j a ≤ W_pref μ j a := by
  unfold W_bit1 W_pref
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
  · intro x _ _; exact μ.nonneg x

lemma q_bit_bounds {k : ℕ} (μ : PMF_Fin (2 ^ k)) (j : ℕ) (a : Fin (2 ^ j)) :
    0 ≤ q_bit μ j a ∧ q_bit μ j a ≤ 1 := by
  unfold q_bit
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < W_pref μ j a := lt_of_le_of_ne (W_pref_nonneg μ j a) (Ne.symm h)
    have h0 : 0 ≤ W_bit1 μ j a := Finset.sum_nonneg fun x _ => μ.nonneg x
    exact ⟨div_nonneg h0 hpos.le, (div_le_one hpos).mpr (W_bit1_le_W_pref μ j a)⟩

/-- Marginal distribution on the bottom `j` bits (`Fin (2^j)`). -/
noncomputable def projPMF {k : ℕ} (μ : PMF_Fin (2 ^ k)) (j : ℕ) : PMF_Fin (2 ^ j) where
  p := W_pref μ j
  nonneg := W_pref_nonneg μ j
  sum_one := W_pref_sum_one μ j

/-- One-step chain rule: `Hnat μ = Hnat (projPMF μ k) + condBitEnt μ k` for `μ : PMF_Fin (2^(k+1))`. -/
lemma Hnat_succ_eq_proj_add_condBitEnt {k : ℕ} (μ : PMF_Fin (2 ^ (k + 1))) :
    Hnat μ = Hnat (projPMF μ k) + condBitEnt μ k := by
  unfold Hnat projPMF condBitEnt
  rw [← Finset.sum_add_distrib]
  -- Partition Fin (2^(k+1)) by prefMod (k+1) k x : Fin (2^k)
  rw [← Finset.sum_fiberwise_of_maps_to (g := prefMod (k + 1) k) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro a _
  -- Fiber over a consists of exactly two elements: x0 = ⟨a.val, ...⟩ and x1 = ⟨a.val + 2^k, ...⟩
  have ha := a.isLt
  have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
  let x0 : Fin (2 ^ (k + 1)) := ⟨a.val, by omega⟩
  let x1 : Fin (2 ^ (k + 1)) := ⟨a.val + 2 ^ k, by omega⟩
  have hxne : x0 ≠ x1 := by
    intro h; have := congrArg Fin.val h; dsimp [x0, x1] at this; have := Nat.two_pow_pos k; omega
  have hfib : Finset.univ.filter (fun x : Fin (2 ^ (k + 1)) => prefMod (k + 1) k x = a) = {x0, x1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
               Fin.ext_iff, prefMod, x0, x1]
    constructor
    · intro hmod
      have hx := x.isLt
      by_cases hlt : x.val < 2 ^ k
      · left; rw [Nat.mod_eq_of_lt hlt] at hmod; exact hmod
      · right
        have hsub : x.val % 2 ^ k = x.val - 2 ^ k := by
          calc x.val % 2 ^ k = ((x.val - 2 ^ k) + 2 ^ k) % 2 ^ k := by congr 1; omega
            _ = (x.val - 2 ^ k) % 2 ^ k := Nat.add_mod_right _ _
            _ = x.val - 2 ^ k := Nat.mod_eq_of_lt (by omega)
        omega
    · rintro (h | h)
      · rw [h, Nat.mod_eq_of_lt ha]
      · rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have hfib1 : Finset.univ.filter (fun x : Fin (2 ^ (k + 1)) => prefMod (k + 1) k x = a ∧ bitAt (k + 1) k x = true) = {x1} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hpref, hbit⟩
      have hxmem : x ∈ ({x0, x1} : Finset (Fin (2 ^ (k + 1)))) := by
        rw [← hfib, Finset.mem_filter]; exact ⟨Finset.mem_univ x, hpref⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
      rcases hxmem with rfl | rfl
      · exfalso
        have hdiv : x0.val / 2 ^ k = 0 := Nat.div_eq_of_lt ha
        simp [bitAt, hdiv] at hbit
      · rfl
    · rintro rfl
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · apply Fin.ext; dsimp [prefMod, x1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      · dsimp [bitAt, x1]
        have hdiv : (a.val + 2 ^ k) / 2 ^ k = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha]
        simp [hdiv]
  have hW : W_pref μ k a = μ.p x0 + μ.p x1 := by
    unfold W_pref; rw [hfib, Finset.sum_pair hxne]
  have hW1 : W_bit1 μ k a = μ.p x1 := by
    unfold W_bit1; rw [hfib1, Finset.sum_singleton]
  rw [hfib, Finset.sum_pair hxne]
  by_cases hW0 : W_pref μ k a = 0
  · have hp0 : μ.p x0 = 0 := by linarith [μ.nonneg x0, μ.nonneg x1]
    have hp1 : μ.p x1 = 0 := by linarith [μ.nonneg x0, μ.nonneg x1]
    simp [hW0, hp0, hp1]
  · have hq : q_bit μ k a = μ.p x1 / W_pref μ k a := by simp [q_bit, hW0, hW1]
    have h1q : 1 - q_bit μ k a = μ.p x0 / W_pref μ k a := by
      rw [hq]; field_simp [hW0]; linarith
    have hx1_eq : μ.p x1 = W_pref μ k a * q_bit μ k a := by rw [hq]; field_simp [hW0]
    have hx0_eq : μ.p x0 = W_pref μ k a * (1 - q_bit μ k a) := by rw [h1q]; field_simp [hW0]
    rw [hx0_eq, hx1_eq, Real.negMulLog_mul, Real.negMulLog_mul,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring

/-- Compatibility of `condBitEnt` under p r e f i x projection for `j < m ≤ k`. -/
lemma condBitEnt_projPMF {k m j : ℕ} (hjm : j < m) (hmk : m ≤ k) (μ : PMF_Fin (2 ^ k)) :
    condBitEnt (projPMF μ m) j = condBitEnt μ j := by
  have hW : ∀ a : Fin (2 ^ j), W_pref (projPMF μ m) j a = W_pref μ j a := by
    intro a
    unfold W_pref projPMF
    dsimp only
    simp_rw [W_pref]
    rw [← Finset.sum_biUnion]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, prefMod]
      constructor
      · rintro ⟨b, hb, hxb⟩
        rw [← hb, ← hxb]
        have hdvd : 2 ^ j ∣ 2 ^ m := Nat.pow_dvd_pow 2 hjm.le
        exact (Nat.mod_mod_of_dvd x.val hdvd).symm
      · intro hx
        refine ⟨prefMod k m x, ?_, rfl⟩
        dsimp [prefMod]
        have hdvd : 2 ^ j ∣ 2 ^ m := Nat.pow_dvd_pow 2 hjm.le
        rw [Nat.mod_mod_of_dvd x.val hdvd, hx]
    · intro b1 _ b2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      exact hne (hx1.2.symm.trans hx2.2)
  have hW1 : ∀ a : Fin (2 ^ j), W_bit1 (projPMF μ m) j a = W_bit1 μ j a := by
    intro a
    unfold W_bit1 projPMF
    dsimp only
    simp_rw [W_pref]
    rw [← Finset.sum_biUnion]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, prefMod, bitAt]
      have hdvd_j : 2 ^ j ∣ 2 ^ m := Nat.pow_dvd_pow 2 hjm.le
      have hdvd_j1 : 2 ^ (j + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 hjm
      have hbit_mod : (x.val % 2 ^ m / 2 ^ j) % 2 = (x.val / 2 ^ j) % 2 := by
        have h1 : x.val % 2 ^ m % 2 ^ (j + 1) = x.val % 2 ^ (j + 1) :=
          Nat.mod_mod_of_dvd x.val hdvd_j1
        have h2 : ∀ z : ℕ, (z / 2 ^ j) % 2 = (z % 2 ^ (j + 1)) / 2 ^ j := by
          intro z
          rw [pow_succ, Nat.mod_mul_right_div_self]
        rw [h2, h2, h1]
      constructor
      · rintro ⟨b, ⟨hb1, hb2⟩, hxb⟩
        refine ⟨?_, ?_⟩
        · rw [← hb1, ← hxb, Nat.mod_mod_of_dvd x.val hdvd_j]
        · rw [← hxb] at hb2; simpa [hbit_mod] using hb2
      · rintro ⟨hx1, hx2⟩
        refine ⟨prefMod k m x, ⟨?_, ?_⟩, rfl⟩
        · dsimp [prefMod]; rw [Nat.mod_mod_of_dvd x.val hdvd_j, hx1]
        · dsimp [prefMod]; simpa [hbit_mod] using hx2
    · intro b1 _ b2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      exact hne (hx1.2.symm.trans hx2.2)
  unfold condBitEnt q_bit
  apply Finset.sum_congr rfl
  intro a _
  rw [hW a, hW1 a]

/-- Full bitwise chain rule on `Fin (2^k)`: `Hnat μ = ∑ j : Fin k, condBitEnt μ j`. -/
theorem Hnat_eq_sum_condBitEnt {k : ℕ} (μ : PMF_Fin (2 ^ k)) :
    Hnat μ = ∑ j : Fin k, condBitEnt μ j.val := by
  induction k with
  | zero =>
    unfold Hnat
    have hsum : ∑ x : Fin (2 ^ 0), Real.negMulLog (μ.p x) = Real.negMulLog (μ.p ⟨0, by omega⟩) := by
      rw [Fintype.sum_eq_single ⟨0, by omega⟩]
      intro x hx; exfalso; apply hx; apply Fin.ext; omega
    have h0 : μ.p ⟨0, by omega⟩ = 1 := by
      have hs := μ.sum_one
      rw [Fintype.sum_eq_single ⟨0, by omega⟩] at hs
      · exact hs
      · intro x hx; exfalso; apply hx; apply Fin.ext; omega
    rw [hsum, h0, Real.negMulLog_one, Fin.sum_univ_zero]
  | succ k ih =>
    rw [Hnat_succ_eq_proj_add_condBitEnt, ih (projPMF μ k), Fin.sum_univ_castSucc]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact condBitEnt_projPMF j.isLt (Nat.le_succ k) μ

end Erdos18

namespace Erdos18

open Finset Real

/-- Carry bit from adding two `j`-bit prefixes `a, b : Fin (2^j)`. -/
def carryBit (j : ℕ) (a b : Fin (2 ^ j)) : Bool :=
  decide (2 ^ j ≤ a.val + b.val)

/-- Probability that `x ⊕ z ⊕ c = 1` for independent Bernoulli(`p`), Bernoulli(`q`). -/
def xorProb (p q : ℝ) (c : Bool) : ℝ :=
  if c then p * q + (1 - p) * (1 - q) else p * (1 - q) + (1 - p) * q

lemma xorProb_bounds {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (c : Bool) :
    0 ≤ xorProb p q c ∧ xorProb p q c ≤ 1 := by
  unfold xorProb
  cases c <;> simp <;> constructor <;> nlinarith

lemma binEntropy_xorProb_eq {p q : ℝ} (c : Bool) :
    Real.binEntropy (xorProb p q c) = Real.binEntropy ((1 - |1 - 2 * p| * |1 - 2 * q|) / 2) := by
  have hsymm : ∀ r : ℝ, Real.binEntropy (1 - r) = Real.binEntropy r := fun r => by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [sub_sub_cancel, add_comm]
  have h1 : xorProb p q false = (1 - (1 - 2 * p) * (1 - 2 * q)) / 2 := by
    simp [xorProb]; ring
  have h2 : xorProb p q true = 1 - xorProb p q false := by
    simp [xorProb]; ring
  have hfalse : Real.binEntropy (xorProb p q false) = Real.binEntropy ((1 - |1 - 2 * p| * |1 - 2 * q|) / 2) := by
    rw [h1]
    rcases le_or_gt 0 ((1 - 2 * p) * (1 - 2 * q)) with hpos | hneg
    · rw [← abs_mul, abs_of_nonneg hpos]
    · rw [← abs_mul, abs_of_neg hneg]
      have : (1 - -((1 - 2 * p) * (1 - 2 * q))) / 2 = 1 - (1 - (1 - 2 * p) * (1 - 2 * q)) / 2 := by ring
      rw [this, hsymm]
  cases c
  · exact hfalse
  · rw [h2, hsymm, hfalse]

/-- Helper: bit `j` of `(x + y) % 2^k` (for `j < k`) is determined by `bitAt k j x`, `bitAt k j y`, and `carryBit j (prefMod k j x) (prefMod k j y)`. -/
lemma bitAt_add_mod {k j : ℕ} (hj : j < k) (x y : Fin (2 ^ k)) :
    let u : Fin (2 ^ k) := ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    bitAt k j u = xor (xor (bitAt k j x) (bitAt k j y)) (carryBit j (prefMod k j x) (prefMod k j y)) := by
  intro u
  have hdvd : 2 ^ (j + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hj
  have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hmod : u.val % 2 ^ (j + 1) = (x.val + y.val) % 2 ^ (j + 1) :=
    Nat.mod_mod_of_dvd (x.val + y.val) hdvd
  have hdiv_mod : ∀ z : ℕ, (z / 2 ^ j) % 2 = (z % 2 ^ (j + 1)) / 2 ^ j := fun z => by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  have hu_bit : (u.val / 2 ^ j) % 2 = ((x.val + y.val) / 2 ^ j) % 2 := by
    rw [hdiv_mod u.val, hmod, ← hdiv_mod]
  -- Write x = qx * 2^j + rx, y = qy * 2^j + ry
  have hxy_div : (x.val + y.val) / 2 ^ j = x.val / 2 ^ j + y.val / 2 ^ j + (x.val % 2 ^ j + y.val % 2 ^ j) / 2 ^ j := by
    have hx := (Nat.div_add_mod x.val (2 ^ j)).symm
    have hy := (Nat.div_add_mod y.val (2 ^ j)).symm
    calc (x.val + y.val) / 2 ^ j
        = (2 ^ j * (x.val / 2 ^ j + y.val / 2 ^ j) + (x.val % 2 ^ j + y.val % 2 ^ j)) / 2 ^ j := by
          congr 1; linarith
      _ = (x.val / 2 ^ j + y.val / 2 ^ j) + (x.val % 2 ^ j + y.val % 2 ^ j) / 2 ^ j :=
          Nat.mul_add_div h2j_pos _ _
  have hcarry : (x.val % 2 ^ j + y.val % 2 ^ j) / 2 ^ j = if 2 ^ j ≤ x.val % 2 ^ j + y.val % 2 ^ j then 1 else 0 := by
    have hrx : x.val % 2 ^ j < 2 ^ j := Nat.mod_lt _ h2j_pos
    have hry : y.val % 2 ^ j < 2 ^ j := Nat.mod_lt _ h2j_pos
    split_ifs with h
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  simp only [bitAt, carryBit, prefMod, hu_bit, hxy_div, hcarry]
  split_ifs with hc
  · rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ j) with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one (y.val / 2 ^ j) with hy | hy <;>
    simp [hc, hx, hy, Nat.add_mod]
  · rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ j) with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one (y.val / 2 ^ j) with hy | hy <;>
    simp [hc, hx, hy, Nat.add_mod]

/-- Helper: p r e f i x projection of `(x + y) % 2^k` (for `j ≤ k`) equals `(pref x + pref y) % 2^j`. -/
lemma prefMod_add_mod {k j : ℕ} (hj : j ≤ k) (x y : Fin (2 ^ k)) :
    let u : Fin (2 ^ k) := ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    prefMod k j u = ⟨((prefMod k j x).val + (prefMod k j y).val) % 2 ^ j, Nat.mod_lt _ (Nat.two_pow_pos j)⟩ := by
  intro u
  apply Fin.ext
  dsimp [prefMod, u]
  have hdvd : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 hj
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]

/-- Convolution formula for `W_pref` and `W_bit1` on `Fin (2^k)` for `j < k`. -/
lemma W_pref_conv_eq {k j : ℕ} (hj : j ≤ k) (X Z : PMF_Fin (2 ^ k)) (u : Fin (2 ^ j)) :
    W_pref (convPMF (Nat.two_pow_pos k) X Z) j u =
      ∑ a : Fin (2 ^ j), W_pref X j a * W_pref Z j (subModFin (Nat.two_pow_pos j) u a) := by
  let hN := Nat.two_pow_pos k
  let hNj := Nat.two_pow_pos j
  -- Rewrite LHS as double sum over (x, y) : Fin (2^k) × Fin (2^k) with prefMod (x + y) = u
  have hlhs : W_pref (convPMF hN X Z) j u =
      ∑ x : Fin (2 ^ k), ∑ y : Fin (2 ^ k),
        if prefMod k j ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ hN⟩ = u then X.p x * Z.p y else 0 := by
    unfold W_pref convPMF
    dsimp only
    rw [Finset.sum_filter]
    have hite : ∀ w : Fin (2 ^ k),
        (if prefMod k j w = u then ∑ x : Fin (2 ^ k), X.p x * Z.p (subModFin hN w x) else 0) =
        ∑ x : Fin (2 ^ k), if prefMod k j w = u then X.p x * Z.p (subModFin hN w x) else 0 := fun w => by
      split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    -- Reindex w : Fin (2^k) via y = subModFin hN w x (inverse w = (x + y) % 2^k)
    let e : Fin (2 ^ k) ≃ Fin (2 ^ k) :=
      { toFun := fun y => ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ hN⟩
        invFun := fun w => subModFin hN w x
        left_inv := fun y => by
          apply Fin.ext; dsimp [subModFin]
          have hx := x.isLt; have hy := y.isLt
          by_cases h : x.val + y.val < 2 ^ k
          · rw [Nat.mod_eq_of_lt h]
            have : x.val + y.val + (2 ^ k - x.val) = y.val + 2 ^ k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
          · have h1 : (x.val + y.val) % 2 ^ k = x.val + y.val - 2 ^ k := by
              calc (x.val + y.val) % 2 ^ k = ((x.val + y.val - 2 ^ k) + 2 ^ k) % 2 ^ k := by congr 1; omega
                _ = (x.val + y.val - 2 ^ k) % 2 ^ k := Nat.add_mod_right _ _
                _ = x.val + y.val - 2 ^ k := Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have : x.val + y.val - 2 ^ k + (2 ^ k - x.val) = y.val := by omega
            rw [this, Nat.mod_eq_of_lt hy]
        right_inv := fun w => by apply Fin.ext; exact add_subModFin_mod hN w x }
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro y _
    have hsub : subModFin hN (e y) x = y := e.left_inv y
    rw [hsub]; rfl
  rw [hlhs]
  -- Group x by prefMod k j x = a and y by prefMod k j y = b
  rw [← Finset.sum_fiberwise_of_maps_to (g := prefMod k j) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro a _
  have hinner : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a),
      (∑ y : Fin (2 ^ k),
        if prefMod k j ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ hN⟩ = u then X.p x * Z.p y else 0) =
      X.p x * W_pref Z j (subModFin hNj u a) := by
    intro x hx
    have hxa : prefMod k j x = a := (Finset.mem_filter.mp hx).2
    rw [← Finset.sum_fiberwise_of_maps_to (g := prefMod k j) (fun _ _ => Finset.mem_univ _)]
    rw [Fintype.sum_eq_single (subModFin hNj u a)]
    · unfold W_pref
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      have hyb : prefMod k j y = subModFin hNj u a := (Finset.mem_filter.mp hy).2
      have hcond : prefMod k j ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ hN⟩ = u := by
        rw [prefMod_add_mod hj, hxa, hyb]
        apply Fin.ext; exact add_subModFin_mod hNj u a
      simp [hcond]
    · intro b hb
      apply Finset.sum_eq_zero
      intro y hy
      have hyb : prefMod k j y = b := (Finset.mem_filter.mp hy).2
      have hne : prefMod k j ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ hN⟩ ≠ u := by
        rw [prefMod_add_mod hj, hxa, hyb]
        intro heq
        apply hb
        have hval := congrArg Fin.val heq
        dsimp only at hval
        apply Fin.ext
        dsimp [subModFin]
        have ha := a.isLt; have hb_lt := b.isLt
        by_cases h : a.val + b.val < 2 ^ j
        · rw [Nat.mod_eq_of_lt h] at hval
          have : u.val + (2 ^ j - a.val) = b.val + 2 ^ j := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]
        · have h1 : (a.val + b.val) % 2 ^ j = a.val + b.val - 2 ^ j := by
            calc (a.val + b.val) % 2 ^ j = ((a.val + b.val - 2 ^ j) + 2 ^ j) % 2 ^ j := by congr 1; omega
              _ = (a.val + b.val - 2 ^ j) % 2 ^ j := Nat.add_mod_right _ _
              _ = a.val + b.val - 2 ^ j := Nat.mod_eq_of_lt (by omega)
          rw [h1] at hval
          have : u.val + (2 ^ j - a.val) = b.val := by omega
          rw [this, Nat.mod_eq_of_lt hb_lt]
      simp [hne]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  rfl

lemma W_bit1_conv_eq {k j : ℕ} (hj : j < k) (X Z : PMF_Fin (2 ^ k)) (u : Fin (2 ^ j)) :
    W_bit1 (convPMF (Nat.two_pow_pos k) X Z) j u =
      ∑ a : Fin (2 ^ j),
        W_pref X j a * W_pref Z j (subModFin (Nat.two_pow_pos j) u a) *
          xorProb (q_bit X j a) (q_bit Z j (subModFin (Nat.two_pow_pos j) u a))
            (carryBit j a (subModFin (Nat.two_pow_pos j) u a)) := by
  let hN := Nat.two_pow_pos k
  let hNj := Nat.two_pow_pos j
  -- Rewrite LHS as double sum over (x, y)
  have hlhs : W_bit1 (convPMF hN X Z) j u =
      ∑ x : Fin (2 ^ k), ∑ y : Fin (2 ^ k),
        if prefMod k j ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ hN⟩ = u ∧
           bitAt k j ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ hN⟩ = true
        then X.p x * Z.p y else 0 := by
    unfold W_bit1 convPMF
    dsimp only
    rw [Finset.sum_filter]
    have hite : ∀ w : Fin (2 ^ k),
        (if prefMod k j w = u ∧ bitAt k j w = true then ∑ x : Fin (2 ^ k), X.p x * Z.p (subModFin hN w x) else 0) =
        ∑ x : Fin (2 ^ k), if prefMod k j w = u ∧ bitAt k j w = true then X.p x * Z.p (subModFin hN w x) else 0 := fun w => by
      split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    let e : Fin (2 ^ k) ≃ Fin (2 ^ k) :=
      { toFun := fun y => ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ hN⟩
        invFun := fun w => subModFin hN w x
        left_inv := fun y => by
          apply Fin.ext; dsimp [subModFin]
          have hx := x.isLt; have hy := y.isLt
          by_cases h : x.val + y.val < 2 ^ k
          · rw [Nat.mod_eq_of_lt h]
            have : x.val + y.val + (2 ^ k - x.val) = y.val + 2 ^ k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
          · have h1 : (x.val + y.val) % 2 ^ k = x.val + y.val - 2 ^ k := by
              calc (x.val + y.val) % 2 ^ k = ((x.val + y.val - 2 ^ k) + 2 ^ k) % 2 ^ k := by congr 1; omega
                _ = (x.val + y.val - 2 ^ k) % 2 ^ k := Nat.add_mod_right _ _
                _ = x.val + y.val - 2 ^ k := Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have : x.val + y.val - 2 ^ k + (2 ^ k - x.val) = y.val := by omega
            rw [this, Nat.mod_eq_of_lt hy]
        right_inv := fun w => by apply Fin.ext; exact add_subModFin_mod hN w x }
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro y _
    have hsub : subModFin hN (e y) x = y := e.left_inv y
    rw [hsub]; rfl
  rw [hlhs]
  rw [← Finset.sum_fiberwise_of_maps_to (g := prefMod k j) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro a _
  set b := subModFin hNj u a
  -- For fixed x with prefMod x = a, only y with prefMod y = b can match prefMod (x+y) = u
  have hinner : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a),
      (∑ y : Fin (2 ^ k),
        if prefMod k j ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ hN⟩ = u ∧
           bitAt k j ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ hN⟩ = true
        then X.p x * Z.p y else 0) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ k) => prefMod k j y = b),
        if xor (xor (bitAt k j x) (bitAt k j y)) (carryBit j a b) = true then X.p x * Z.p y else 0 := by
    intro x hx
    have hxa : prefMod k j x = a := (Finset.mem_filter.mp hx).2
    rw [← Finset.sum_fiberwise_of_maps_to (g := prefMod k j) (fun _ _ => Finset.mem_univ _)]
    rw [Fintype.sum_eq_single b]
    · apply Finset.sum_congr rfl
      intro y hy
      have hyb : prefMod k j y = b := (Finset.mem_filter.mp hy).2
      have hpref : prefMod k j ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ hN⟩ = u := by
        rw [prefMod_add_mod hj.le, hxa, hyb]; apply Fin.ext; exact add_subModFin_mod hNj u a
      have hbit := bitAt_add_mod hj x y
      dsimp only at hbit
      rw [hxa, hyb] at hbit
      simp [hpref, hbit]
    · intro b' hb'
      apply Finset.sum_eq_zero
      intro y hy
      have hyb' : prefMod k j y = b' := (Finset.mem_filter.mp hy).2
      have hne : prefMod k j ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ hN⟩ ≠ u := by
        rw [prefMod_add_mod hj.le, hxa, hyb']
        intro heq; apply hb'
        have hval := congrArg Fin.val heq; dsimp only at hval
        apply Fin.ext; dsimp [b, subModFin]
        have ha := a.isLt; have hb_lt := b'.isLt
        by_cases h : a.val + b'.val < 2 ^ j
        · rw [Nat.mod_eq_of_lt h] at hval
          have : u.val + (2 ^ j - a.val) = b'.val + 2 ^ j := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]
        · have h1 : (a.val + b'.val) % 2 ^ j = a.val + b'.val - 2 ^ j := by
            calc (a.val + b'.val) % 2 ^ j = ((a.val + b'.val - 2 ^ j) + 2 ^ j) % 2 ^ j := by congr 1; omega
              _ = (a.val + b'.val - 2 ^ j) % 2 ^ j := Nat.add_mod_right _ _
              _ = a.val + b'.val - 2 ^ j := Nat.mod_eq_of_lt (by omega)
          rw [h1] at hval
          have : u.val + (2 ^ j - a.val) = b'.val := by omega
          rw [this, Nat.mod_eq_of_lt hb_lt]
      simp [hne]
  rw [Finset.sum_congr rfl hinner]
  -- Split by bitAt x ∈ {true, false} and bitAt y ∈ {true, false}
  have hW0_eq : ∀ (μ : PMF_Fin (2 ^ k)) (c : Fin (2 ^ j)),
      (∑ z ∈ Finset.univ.filter (fun z : Fin (2 ^ k) => prefMod k j z = c ∧ bitAt k j z = false), μ.p z) =
      W_pref μ j c - W_bit1 μ j c := by
    intro μ c
    have hsplit : W_pref μ j c =
        W_bit1 μ j c + ∑ z ∈ Finset.univ.filter (fun z : Fin (2 ^ k) => prefMod k j z = c ∧ bitAt k j z = false), μ.p z := by
      unfold W_pref W_bit1
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun z => bitAt k j z = true)]
      congr 1 <;> apply Finset.sum_congr _ (fun _ _ => rfl) <;> ext z <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
    linarith
  have hW1_mul : ∀ (μ : PMF_Fin (2 ^ k)) (c : Fin (2 ^ j)),
      W_bit1 μ j c = W_pref μ j c * q_bit μ j c := by
    intro μ c
    unfold q_bit
    split_ifs with h
    · have hle := W_bit1_le_W_pref μ j c
      have hge : 0 ≤ W_bit1 μ j c := Finset.sum_nonneg fun z _ => μ.nonneg z
      linarith
    · field_simp [h]
  have hW0_mul : ∀ (μ : PMF_Fin (2 ^ k)) (c : Fin (2 ^ j)),
      W_pref μ j c - W_bit1 μ j c = W_pref μ j c * (1 - q_bit μ j c) := by
    intro μ c; rw [hW1_mul μ c]; ring
  -- Evaluate the double sum by case-splitting on carryBit j a b
  have hsplit_x : ∀ (f : Fin (2 ^ k) → ℝ),
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a), f x) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a ∧ bitAt k j x = true), f x) +
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a ∧ bitAt k j x = false), f x) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => bitAt k j x = true)]
    congr 1 <;> apply Finset.sum_congr _ (fun _ _ => rfl) <;> ext x <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
  rw [hsplit_x]
  cases hc : carryBit j a b
  · -- carry = false: (bit x = true ∧ bit y = false) ∨ (bit x = false ∧ bit y = true)
    have ht : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a ∧ bitAt k j x = true),
        (∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ k) => prefMod k j y = b),
          if xor (xor (bitAt k j x) (bitAt k j y)) false = true then X.p x * Z.p y else 0) =
        X.p x * (W_pref Z j b - W_bit1 Z j b) := by
      intro x hx
      have hbx : bitAt k j x = true := (Finset.mem_filter.mp hx).2.2
      rw [← hW0_eq Z b, Finset.mul_sum, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbx]
      cases bitAt k j y <;> simp
    have hf : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a ∧ bitAt k j x = false),
        (∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ k) => prefMod k j y = b),
          if xor (xor (bitAt k j x) (bitAt k j y)) false = true then X.p x * Z.p y else 0) =
        X.p x * W_bit1 Z j b := by
      intro x hx
      have hbx : bitAt k j x = false := (Finset.mem_filter.mp hx).2.2
      unfold W_bit1
      rw [Finset.mul_sum, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbx]
      cases bitAt k j y <;> simp
    rw [Finset.sum_congr rfl ht, Finset.sum_congr rfl hf, ← Finset.sum_mul, ← Finset.sum_mul,
        hW0_eq X a, show (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a ∧ bitAt k j x = true), X.p x) = W_bit1 X j a from rfl,
        hW1_mul X a, hW1_mul Z b]
    simp only [xorProb, Bool.false_eq_true, ↓reduceIte]; ring
  · -- carry = true: (bit x = true ∧ bit y = true) ∨ (bit x = false ∧ bit y = false)
    have ht : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a ∧ bitAt k j x = true),
        (∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ k) => prefMod k j y = b),
          if xor (xor (bitAt k j x) (bitAt k j y)) true = true then X.p x * Z.p y else 0) =
        X.p x * W_bit1 Z j b := by
      intro x hx
      have hbx : bitAt k j x = true := (Finset.mem_filter.mp hx).2.2
      unfold W_bit1
      rw [Finset.mul_sum, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbx]
      cases bitAt k j y <;> simp
    have hf : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a ∧ bitAt k j x = false),
        (∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ k) => prefMod k j y = b),
          if xor (xor (bitAt k j x) (bitAt k j y)) true = true then X.p x * Z.p y else 0) =
        X.p x * (W_pref Z j b - W_bit1 Z j b) := by
      intro x hx
      have hbx : bitAt k j x = false := (Finset.mem_filter.mp hx).2.2
      rw [← hW0_eq Z b, Finset.mul_sum, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbx]
      cases bitAt k j y <;> simp
    rw [Finset.sum_congr rfl ht, Finset.sum_congr rfl hf, ← Finset.sum_mul, ← Finset.sum_mul,
        hW0_eq X a, show (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a ∧ bitAt k j x = true), X.p x) = W_bit1 X j a from rfl,
        hW1_mul X a, hW1_mul Z b]
    simp only [xorProb, ↓reduceIte]; ring

/-- Single-bit conditional entropy gain under convolution (for `j < k`). -/
lemma condBitEnt_conv_sub_ge {k j : ℕ} (hj : j < k) (X Z : PMF_Fin (2 ^ k)) :
    condBitEnt (convPMF (Nat.two_pow_pos k) X Z) j - condBitEnt X j ≥
      2 * (condBitEnt Z j) ^ 2 * (Real.log 2 - condBitEnt X j) := by
  let U := convPMF (Nat.two_pow_pos k) X Z
  let hNj := Nat.two_pow_pos j
  -- Step 1: Concavity of binEntropy at each p r e f i x u : Fin (2^j)
  have hconc_u : ∀ u : Fin (2 ^ j),
      W_pref U j u * Real.binEntropy (q_bit U j u) ≥
      ∑ a : Fin (2 ^ j),
        W_pref X j a * W_pref Z j (subModFin hNj u a) *
          Real.binEntropy ((1 - |1 - 2 * q_bit X j a| * |1 - 2 * q_bit Z j (subModFin hNj u a)|) / 2) := by
    intro u
    by_cases hU0 : W_pref U j u = 0
    · rw [hU0, zero_mul]
      have hsum0 := W_pref_conv_eq hj.le X Z u
      rw [hU0] at hsum0
      have hall0 : ∀ a : Fin (2 ^ j), W_pref X j a * W_pref Z j (subModFin hNj u a) = 0 := fun a =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => mul_nonneg (W_pref_nonneg X j a') (W_pref_nonneg Z j _))).mp
          hsum0.symm a (Finset.mem_univ a)
      simp [hall0]
    · have hUpos : 0 < W_pref U j u := lt_of_le_of_ne (W_pref_nonneg U j u) (Ne.symm hU0)
      let w : Fin (2 ^ j) → ℝ := fun a => W_pref X j a * W_pref Z j (subModFin hNj u a) / W_pref U j u
      let r : Fin (2 ^ j) → ℝ := fun a =>
        xorProb (q_bit X j a) (q_bit Z j (subModFin hNj u a)) (carryBit j a (subModFin hNj u a))
      have hw0 : ∀ a ∈ (Finset.univ : Finset (Fin (2 ^ j))), 0 ≤ w a := fun a _ =>
        div_nonneg (mul_nonneg (W_pref_nonneg X j a) (W_pref_nonneg Z j _)) hUpos.le
      have hw1 : ∑ a : Fin (2 ^ j), w a = 1 := by
        dsimp [w]; rw [← Finset.sum_div, ← W_pref_conv_eq hj.le X Z u, div_self hU0]
      have hr_mem : ∀ a ∈ (Finset.univ : Finset (Fin (2 ^ j))), r a ∈ Set.Icc (0 : ℝ) 1 := fun a _ =>
        xorProb_bounds (q_bit_bounds X j a).1 (q_bit_bounds X j a).2
          (q_bit_bounds Z j _).1 (q_bit_bounds Z j _).2 _
      have hqU_eq : q_bit U j u = ∑ a : Fin (2 ^ j), w a * r a := by
        unfold q_bit; rw [if_neg hU0, W_bit1_conv_eq hj X Z u, Finset.sum_div]
        apply Finset.sum_congr rfl; intro a _; dsimp [w, r]; ring
      have hconc_bin : ConcaveOn ℝ (Set.Icc 0 1) Real.binEntropy := by
        have h1 : ConcaveOn ℝ (Set.Icc 0 1) Real.negMulLog :=
          Real.strictConcaveOn_negMulLog.concaveOn.subset (fun x hx => hx.1) (convex_Icc 0 1)
        have h2 : ConcaveOn ℝ (Set.Icc 0 1) (fun p => Real.negMulLog (1 - p)) := by
          refine ⟨convex_Icc 0 1, ?_⟩
          intro x hx y hy a b ha hb hab
          have hx' : 1 - x ∈ Set.Ici (0 : ℝ) := by simp [Set.mem_Ici]; linarith [hx.2]
          have hy' : 1 - y ∈ Set.Ici (0 : ℝ) := by simp [Set.mem_Ici]; linarith [hy.2]
          have hlin : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
            calc 1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
              _ = a * (1 - x) + b * (1 - y) := by ring
          simpa [smul_eq_mul, hlin] using Real.strictConcaveOn_negMulLog.concaveOn.2 hx' hy' ha hb hab
        have hbe : Real.binEntropy = Real.negMulLog + fun p => Real.negMulLog (1 - p) := by
          ext p; exact Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub p
        rw [hbe]; exact h1.add h2
      have hjens := hconc_bin.le_map_sum hw0 hw1 hr_mem
      simp only [smul_eq_mul] at hjens
      rw [← hqU_eq] at hjens
      have hmul := mul_le_mul_of_nonneg_left hjens hUpos.le
      refine le_trans ?_ hmul
      rw [Finset.mul_sum]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro a _
      dsimp [w, r]
      rw [binEntropy_xorProb_eq]
      field_simp [hU0]
  -- Step 2: Sum over u and reindex (u, a) ↔ (a, b) with b = subModFin hNj u a
  have hsum_u : condBitEnt U j ≥
      ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
        W_pref X j a * W_pref Z j b *
          Real.binEntropy ((1 - |1 - 2 * q_bit X j a| * |1 - 2 * q_bit Z j b|) / 2) := by
    have h1 : condBitEnt U j ≥
        ∑ u : Fin (2 ^ j), ∑ a : Fin (2 ^ j),
          W_pref X j a * W_pref Z j (subModFin hNj u a) *
            Real.binEntropy ((1 - |1 - 2 * q_bit X j a| * |1 - 2 * q_bit Z j (subModFin hNj u a)|) / 2) :=
      Finset.sum_le_sum fun u _ => hconc_u u
    refine le_trans ?_ h1
    conv_rhs => rw [Finset.sum_comm]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro a _
    let e : Fin (2 ^ j) ≃ Fin (2 ^ j) :=
      { toFun := fun u => subModFin hNj u a
        invFun := fun b => ⟨(a.val + b.val) % 2 ^ j, Nat.mod_lt _ hNj⟩
        left_inv := fun u => by apply Fin.ext; exact add_subModFin_mod hNj u a
        right_inv := fun b => by
          apply Fin.ext; dsimp [subModFin]
          have ha := a.isLt; have hb := b.isLt
          by_cases h : a.val + b.val < 2 ^ j
          · rw [Nat.mod_eq_of_lt h]
            have : a.val + b.val + (2 ^ j - a.val) = b.val + 2 ^ j := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
          · have h1 : (a.val + b.val) % 2 ^ j = a.val + b.val - 2 ^ j := by
              calc (a.val + b.val) % 2 ^ j = ((a.val + b.val - 2 ^ j) + 2 ^ j) % 2 ^ j := by congr 1; omega
                _ = (a.val + b.val - 2 ^ j) % 2 ^ j := Nat.add_mod_right _ _
                _ = a.val + b.val - 2 ^ j := Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have : a.val + b.val - 2 ^ j + (2 ^ j - a.val) = b.val := by omega
            rw [this, Nat.mod_eq_of_lt hb] }
    exact (Equiv.sum_comp e _).symm
  -- Step 3: Subtract condBitEnt X j and apply Lemma 1b pointwise
  have hX_double : condBitEnt X j =
      ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
        W_pref X j a * W_pref Z j b * Real.binEntropy (q_bit X j a) := by
    unfold condBitEnt
    apply Finset.sum_congr rfl
    intro a _
    have hfactor : ∑ b : Fin (2 ^ j), W_pref X j a * W_pref Z j b * Real.binEntropy (q_bit X j a) =
        (∑ b : Fin (2 ^ j), W_pref Z j b) * (W_pref X j a * Real.binEntropy (q_bit X j a)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _; ring
    rw [hfactor, W_pref_sum_one Z j, one_mul]
  have hdiff_ge : condBitEnt U j - condBitEnt X j ≥
      2 * (∑ b : Fin (2 ^ j), W_pref Z j b * (Real.binEntropy (q_bit Z j b)) ^ 2) *
          (Real.log 2 - condBitEnt X j) := by
    have h1 : condBitEnt U j - condBitEnt X j ≥
        ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
          W_pref X j a * W_pref Z j b *
            (2 * (Real.binEntropy (q_bit Z j b)) ^ 2 * (Real.log 2 - Real.binEntropy (q_bit X j a))) := by
      have hsub : (∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
          W_pref X j a * W_pref Z j b *
            Real.binEntropy ((1 - |1 - 2 * q_bit X j a| * |1 - 2 * q_bit Z j b|) / 2)) - condBitEnt X j =
          ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
            W_pref X j a * W_pref Z j b *
              (Real.binEntropy ((1 - |1 - 2 * q_bit X j a| * |1 - 2 * q_bit Z j b|) / 2) - Real.binEntropy (q_bit X j a)) := by
        rw [hX_double, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro a _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro b _; ring
      have hpt : ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
          W_pref X j a * W_pref Z j b *
            (2 * (Real.binEntropy (q_bit Z j b)) ^ 2 * (Real.log 2 - Real.binEntropy (q_bit X j a))) ≤
          ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
            W_pref X j a * W_pref Z j b *
              (Real.binEntropy ((1 - |1 - 2 * q_bit X j a| * |1 - 2 * q_bit Z j b|) / 2) - Real.binEntropy (q_bit X j a)) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b _
        apply mul_le_mul_of_nonneg_left
        · exact binEntropy_xor_gain (q_bit_bounds X j a).1 (q_bit_bounds X j a).2
            (q_bit_bounds Z j b).1 (q_bit_bounds Z j b).2
        · exact mul_nonneg (W_pref_nonneg X j a) (W_pref_nonneg Z j b)
      linarith
    have hfac : (∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
        W_pref X j a * W_pref Z j b *
          (2 * (Real.binEntropy (q_bit Z j b)) ^ 2 * (Real.log 2 - Real.binEntropy (q_bit X j a)))) =
        2 * (∑ b : Fin (2 ^ j), W_pref Z j b * (Real.binEntropy (q_bit Z j b)) ^ 2) *
          (Real.log 2 - condBitEnt X j) := by
      have hX_def : Real.log 2 - condBitEnt X j =
          ∑ a : Fin (2 ^ j), W_pref X j a * (Real.log 2 - Real.binEntropy (q_bit X j a)) := by
        unfold condBitEnt
        rw [Finset.sum_congr rfl (fun a _ => mul_sub _ _ _), Finset.sum_sub_distrib,
            ← Finset.sum_mul, W_pref_sum_one X j, one_mul]
      rw [hX_def, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _; ring
    linarith
  -- Step 4: Cauchy-Schwarz / Jensen for t ↦ t^2 on Z
  have hcs : (condBitEnt Z j) ^ 2 ≤ ∑ b : Fin (2 ^ j), W_pref Z j b * (Real.binEntropy (q_bit Z j b)) ^ 2 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun b : Fin (2 ^ j) => Real.sqrt (W_pref Z j b))
      (g := fun b : Fin (2 ^ j) => Real.sqrt (W_pref Z j b) * Real.binEntropy (q_bit Z j b))
    have h1 : (∑ b : Fin (2 ^ j), Real.sqrt (W_pref Z j b) * (Real.sqrt (W_pref Z j b) * Real.binEntropy (q_bit Z j b))) =
        condBitEnt Z j := by
      unfold condBitEnt
      apply Finset.sum_congr rfl; intro b _
      rw [← mul_assoc, Real.mul_self_sqrt (W_pref_nonneg Z j b)]
    have h2 : (∑ b : Fin (2 ^ j), Real.sqrt (W_pref Z j b) ^ 2) = 1 := by
      simp_rw [Real.sq_sqrt (W_pref_nonneg Z j _)]
      exact W_pref_sum_one Z j
    have h3 : (∑ b : Fin (2 ^ j), (Real.sqrt (W_pref Z j b) * Real.binEntropy (q_bit Z j b)) ^ 2) =
        ∑ b : Fin (2 ^ j), W_pref Z j b * (Real.binEntropy (q_bit Z j b)) ^ 2 := by
      apply Finset.sum_congr rfl; intro b _
      rw [mul_pow, Real.sq_sqrt (W_pref_nonneg Z j b)]
    rw [h1, h2, one_mul, h3] at hsq
    exact hsq
  have hdef_nonneg : 0 ≤ Real.log 2 - condBitEnt X j := by
    have hle : condBitEnt X j ≤ ∑ a : Fin (2 ^ j), W_pref X j a * Real.log 2 := by
      unfold condBitEnt
      apply Finset.sum_le_sum; intro a _
      exact mul_le_mul_of_nonneg_left (Real.binEntropy_le_log_two (p := q_bit X j a)) (W_pref_nonneg X j a)
    rw [← Finset.sum_mul, W_pref_sum_one X j, one_mul] at hle
    linarith
  nlinarith

/-- Lemma 2 (Bitwise Chain-Rule Entropy Gain on `Fin (2^k)`):
    `Hnat (conv X Z) - Hnat X ≥ 2 * ∑ j : Fin k, (condBitEnt Z j)^2 * (log 2 - condBitEnt X j)`. -/
theorem Hnat_conv_sub_ge_bitwise {k : ℕ} (X Z : PMF_Fin (2 ^ k)) :
    Hnat (convPMF (Nat.two_pow_pos k) X Z) - Hnat X ≥
      2 * ∑ j : Fin k, (condBitEnt Z j.val) ^ 2 * (Real.log 2 - condBitEnt X j.val) := by
  rw [Hnat_eq_sum_condBitEnt, Hnat_eq_sum_condBitEnt, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := condBitEnt_conv_sub_ge j.isLt X Z
  linarith

end Erdos18

end

section

-- vinnor: Covering.lean
/-!
# Erdos18/Covering.lean (Layer 2b — Lemma 3: Parametric Mod-2^k Covering)

Formalizes Lemma 3:
- `Z_pmf`: `1/2 * δ_0 + 1/2 * Unif(Div(oddPrimorial (m/2)))` on `Fin (2^m)` with exact entropy
  `Hnat (Z_pmf m hm) = (1 + oddPrimeCounting (m/2) / 2) * log 2`.
- `shiftPMF` & `Y_pmf`: 2-sided dyadic shift mixture `Y = 2^s Z_{2^t}` with `Y < 2^k` strictly.
- `Hnat_conv_Y_sub_ge` & `Hnat_conv_mulMod_sub_ge`: untagged and prime-tagged entropy contraction.
- `mod_two_pow_covering`: parametric mod-`2^k` covering with `≤ 2 * R(k) = O((log k)^4)`
  strictly distinct positive divisors of `2^k * oddPrimorial Q_max`, each with `¬(2^k ∣ d)`
  and `< Q_max * 2^k`.
-/

namespace Erdos18

open Finset Nat Real

/-! ## Part 1: Divisor Distribution `Z_pmf` and Its Exact Entropy -/

lemma oddPrimorial_odd (m : ℕ) : Odd (oddPrimorial m) := by
  unfold oddPrimorial
  refine Finset.prod_induction (p := Odd) _ (fun _ _ ha hb => ha.mul hb) odd_one ?_
  intro p hp
  simp only [Finset.mem_filter] at hp
  exact hp.2.1.odd_of_ne_two (by omega)

lemma card_divisors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).divisors.card = 2 ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, pow_succ]
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime := hs_prime q hq
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
    rw [Nat.Coprime.card_divisors_mul hcop, ih hs_prime]
    have hdiv_p : p.divisors.card = 2 := by
      rw [Nat.Prime.divisors hp_prime, Finset.card_pair hp_prime.ne_one.symm]
    rw [hdiv_p]; ring

lemma card_divisors_oddPrimorial (m : ℕ) :
    (oddPrimorial m).divisors.card = 2 ^ oddPrimeCounting m := by
  unfold oddPrimorial oddPrimeCounting
  exact card_divisors_prod_primes _ fun p hp => (Finset.mem_filter.mp hp).2.1

/-- `Z_pmf m hm`: `1/2 * δ_0 + 1/2 * Unif(Div(oddPrimorial (m/2)))` on `Fin (2^m)` for `m ≥ 1`. -/
noncomputable def Z_pmf (m : ℕ) (hm : 1 ≤ m) : PMF_Fin (2 ^ m) where
  p x :=
    if x.val = 0 then (1 : ℝ) / 2
    else if x.val ∈ (oddPrimorial (m / 2)).divisors then 1 / (2 * ((oddPrimorial (m / 2)).divisors.card : ℝ))
    else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    have hQ_pos : 0 < oddPrimorial (m / 2) := oddPrimorial_pos (m / 2)
    have hQ_lt : oddPrimorial (m / 2) < 2 ^ m := oddPrimorial_lt_two_pow hm
    have hcard_pos : (0 : ℝ) < ((oddPrimorial (m / 2)).divisors.card : ℝ) := by
      rw [card_divisors_oddPrimorial]; positivity
    have h0_mem : (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hp0 : (if (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)).val = 0 then (1 : ℝ) / 2
        else if (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)).val ∈ (oddPrimorial (m / 2)).divisors
          then 1 / (2 * ((oddPrimorial (m / 2)).divisors.card : ℝ)) else 0) = 1 / 2 := by simp
    rw [hp0]
    have hrest : ∑ x ∈ Finset.univ.erase (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)),
        (if x.val = 0 then (1 : ℝ) / 2
         else if x.val ∈ (oddPrimorial (m / 2)).divisors
           then 1 / (2 * ((oddPrimorial (m / 2)).divisors.card : ℝ)) else 0) = 1 / 2 := by
      have hfilt : ((Finset.univ.erase (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))).filter
          (fun x => x.val ∈ (oddPrimorial (m / 2)).divisors)).card =
          (oddPrimorial (m / 2)).divisors.card := by
        apply Finset.card_bij (fun x _ => x.val)
        · intro x hx; exact (Finset.mem_filter.mp hx).2
        · intro x _ y _ h; exact Fin.ext h
        · intro d hd
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have hd_le : d ≤ oddPrimorial (m / 2) := Nat.le_of_dvd hQ_pos (Nat.dvd_of_mem_divisors hd)
          refine ⟨⟨d, lt_of_le_of_lt hd_le hQ_lt⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨Fin.ne_of_val_ne (by dsimp; omega), hd⟩
      have hsimp : ∑ x ∈ Finset.univ.erase (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)),
          (if x.val = 0 then (1 : ℝ) / 2
           else if x.val ∈ (oddPrimorial (m / 2)).divisors
             then 1 / (2 * ((oddPrimorial (m / 2)).divisors.card : ℝ)) else 0) =
          ∑ x ∈ (Finset.univ.erase (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))).filter
            (fun x => x.val ∈ (oddPrimorial (m / 2)).divisors),
            1 / (2 * ((oddPrimorial (m / 2)).divisors.card : ℝ)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x hx
        have hx0 : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
        simp [hx0]
      rw [hsimp, Finset.sum_const, nsmul_eq_mul, hfilt]
      field_simp [hcard_pos.ne']
    linarith

/-- Exact Shannon entropy of `Z_pmf m hm` (valid for ALL `m ≥ 1`, including `m = 1, 2, 4`!). -/
theorem Hnat_Z_pmf (m : ℕ) (hm : 1 ≤ m) :
    Hnat (Z_pmf m hm) = (1 + (oddPrimeCounting (m / 2) : ℝ) / 2) * Real.log 2 := by
  have hQ_pos : 0 < oddPrimorial (m / 2) := oddPrimorial_pos (m / 2)
  have hQ_lt : oddPrimorial (m / 2) < 2 ^ m := oddPrimorial_lt_two_pow hm
  have hcard_eq : (oddPrimorial (m / 2)).divisors.card = 2 ^ oddPrimeCounting (m / 2) :=
    card_divisors_oddPrimorial (m / 2)
  have hcard_pos : (0 : ℝ) < ((oddPrimorial (m / 2)).divisors.card : ℝ) := by
    rw [hcard_eq]; positivity
  unfold Hnat Z_pmf
  dsimp only
  have h0_mem : (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have ht0 : Real.negMulLog (if (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)).val = 0 then (1 : ℝ) / 2
      else if (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)).val ∈ (oddPrimorial (m / 2)).divisors
        then 1 / (2 * ((oddPrimorial (m / 2)).divisors.card : ℝ)) else 0) = (1 / 2) * Real.log 2 := by
    simp [Real.negMulLog, one_div, Real.log_inv]
  rw [ht0]
  have hfilt : ((Finset.univ.erase (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))).filter
      (fun x => x.val ∈ (oddPrimorial (m / 2)).divisors)).card =
      (oddPrimorial (m / 2)).divisors.card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ h; exact Fin.ext h
    · intro d hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_le : d ≤ oddPrimorial (m / 2) := Nat.le_of_dvd hQ_pos (Nat.dvd_of_mem_divisors hd)
      refine ⟨⟨d, lt_of_le_of_lt hd_le hQ_lt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨Fin.ne_of_val_ne (by dsimp; omega), hd⟩
  have hrest : ∑ x ∈ Finset.univ.erase (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)),
      Real.negMulLog (if x.val = 0 then (1 : ℝ) / 2
       else if x.val ∈ (oddPrimorial (m / 2)).divisors
         then 1 / (2 * ((oddPrimorial (m / 2)).divisors.card : ℝ)) else 0) =
      (1 / 2) * (Real.log 2 + (oddPrimeCounting (m / 2) : ℝ) * Real.log 2) := by
    have hsimp : ∑ x ∈ Finset.univ.erase (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)),
        Real.negMulLog (if x.val = 0 then (1 : ℝ) / 2
         else if x.val ∈ (oddPrimorial (m / 2)).divisors
           then 1 / (2 * ((oddPrimorial (m / 2)).divisors.card : ℝ)) else 0) =
        ∑ x ∈ (Finset.univ.erase (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))).filter
          (fun x => x.val ∈ (oddPrimorial (m / 2)).divisors),
          Real.negMulLog (1 / (2 * ((oddPrimorial (m / 2)).divisors.card : ℝ))) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      have hx0 : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
      by_cases hmem : x.val ∈ (oddPrimorial (m / 2)).divisors
      · simp [hx0, hmem]
      · simp [hx0, hmem]
    rw [hsimp, Finset.sum_const, nsmul_eq_mul, hfilt, Real.negMulLog, one_div, Real.log_inv,
        Real.log_mul (by norm_num) hcard_pos.ne', hcard_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hpow_ne : ((2 : ℝ) ^ oddPrimeCounting (m / 2)) ≠ 0 := by positivity
    field_simp [hpow_ne]
  rw [hrest]; ring

/-! ## Part 2: Dyadic Shift Pushforward `shiftPMF` & Conditional Bit-Shift Identity -/

/-- Pushforward of `Z_pmf (2^t)` to `Fin (2^k)` via `z ↦ 2^s * z` (for `s + 2^t ≤ k`). -/
noncomputable def shiftPMF (k t s : ℕ) (hst : s + 2 ^ t ≤ k) : PMF_Fin (2 ^ k) where
  p x :=
    if h : 2 ^ s ∣ x.val ∧ x.val / 2 ^ s < 2 ^ (2 ^ t) then
      (Z_pmf (2 ^ t) (Nat.one_le_two_pow)).p ⟨x.val / 2 ^ s, h.2⟩
    else 0
  nonneg x := by
    split_ifs with h
    · exact (Z_pmf (2 ^ t) Nat.one_le_two_pow).nonneg _
    · exact le_rfl
  sum_one := by
    rw [← (Z_pmf (2 ^ t) Nat.one_le_two_pow).sum_one]
    have hfilt : (∑ x : Fin (2 ^ k),
        if h : 2 ^ s ∣ x.val ∧ x.val / 2 ^ s < 2 ^ (2 ^ t) then
          (Z_pmf (2 ^ t) Nat.one_le_two_pow).p ⟨x.val / 2 ^ s, h.2⟩
        else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => 2 ^ s ∣ x.val ∧ x.val / 2 ^ s < 2 ^ (2 ^ t)),
          if h : 2 ^ s ∣ x.val ∧ x.val / 2 ^ s < 2 ^ (2 ^ t) then
            (Z_pmf (2 ^ t) Nat.one_le_two_pow).p ⟨x.val / 2 ^ s, h.2⟩
          else 0 := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> rfl
    rw [hfilt]
    apply Finset.sum_bij (fun x hx => ⟨x.val / 2 ^ s, (Finset.mem_filter.mp hx).2.2⟩)
    · intro _ _; exact Finset.mem_univ _
    · intro x hx y hy heq
      have hx_d := (Finset.mem_filter.mp hx).2.1
      have hy_d := (Finset.mem_filter.mp hy).2.1
      have hdiv : x.val / 2 ^ s = y.val / 2 ^ s := congrArg Fin.val heq
      apply Fin.ext
      rw [← Nat.mul_div_cancel' hx_d, ← Nat.mul_div_cancel' hy_d, hdiv]
    · intro z _
      have hlt : 2 ^ s * z.val < 2 ^ k := by
        calc 2 ^ s * z.val < 2 ^ s * 2 ^ (2 ^ t) := Nat.mul_lt_mul_of_pos_left z.isLt (Nat.two_pow_pos s)
          _ = 2 ^ (s + 2 ^ t) := (pow_add 2 s (2 ^ t)).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hst
      refine ⟨⟨2 ^ s * z.val, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Nat.dvd_mul_right _ _, ?_⟩
        rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)]
        exact z.isLt
      · apply Fin.ext; dsimp only; exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      simp [h]

/-- Key bit-shift identity: for `s ≤ j` and `j - s < 2^t`,
    `condBitEnt (shiftPMF k t s hst) j = condBitEnt (Z_pmf (2^t)) (j - s)`. -/
lemma condBitEnt_shiftPMF (k t s j : ℕ) (hst : s + 2 ^ t ≤ k) (hsj : s ≤ j) (hjs : j - s < 2 ^ t) :
    condBitEnt (shiftPMF k t s hst) j = condBitEnt (Z_pmf (2 ^ t) Nat.one_le_two_pow) (j - s) := by
  let Z := Z_pmf (2 ^ t) Nat.one_le_two_pow
  let S := shiftPMF k t s hst
  -- For any a : Fin (2^j), if ¬(2^s ∣ a.val) then W_pref S j a = 0
  have hW_zero : ∀ a : Fin (2 ^ j), ¬ (2 ^ s ∣ a.val) → W_pref S j a = 0 := by
    intro a hnd
    unfold W_pref
    apply Finset.sum_eq_zero
    intro x hx
    have hpref : x.val % 2 ^ j = a.val := congrArg Fin.val (Finset.mem_filter.mp hx).2
    dsimp [S, shiftPMF]
    split_ifs with h
    · exfalso; apply hnd
      have hdvd : 2 ^ s ∣ 2 ^ j := Nat.pow_dvd_pow 2 hsj
      rw [← hpref]
      exact (Nat.dvd_mod_iff hdvd).mpr h.1
    · rfl
  -- For any a' : Fin (2^(j - s)), let a = ⟨2^s * a'.val, ...⟩ : Fin (2^j)
  have hpow_j : 2 ^ s * 2 ^ (j - s) = 2 ^ j := by rw [← pow_add, Nat.add_sub_of_le hsj]
  have hW_eq : ∀ a' : Fin (2 ^ (j - s)),
      W_pref S j ⟨2 ^ s * a'.val, by rw [← hpow_j]; exact Nat.mul_lt_mul_of_pos_left a'.isLt (Nat.two_pow_pos s)⟩ =
      W_pref Z (j - s) a' := by
    intro a'
    let a : Fin (2 ^ j) := ⟨2 ^ s * a'.val, by rw [← hpow_j]; exact Nat.mul_lt_mul_of_pos_left a'.isLt (Nat.two_pow_pos s)⟩
    unfold W_pref
    -- Restrict LHS to x with 2^s ∣ x.val ∧ x.val / 2^s < 2^(2^t)
    have hfilt : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a), S.p x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a ∧ 2 ^ s ∣ x.val ∧ x.val / 2 ^ s < 2 ^ (2 ^ t)), S.p x := by
      symm
      apply Finset.sum_subset
      · intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
      · intro x hx hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hnot
        dsimp [S, shiftPMF]
        split_ifs with h
        · exfalso; exact hnot ⟨hx, h⟩
        · rfl
    rw [hfilt]
    apply Finset.sum_bij (fun x hx => ⟨x.val / 2 ^ s, (Finset.mem_filter.mp hx).2.2.2⟩)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, prefMod]
      have hpref : x.val % 2 ^ j = 2 ^ s * a'.val := congrArg Fin.val h.1
      rw [← hpow_j, ← Nat.mul_div_cancel' h.2.1, Nat.mul_mod_mul_left] at hpref
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) hpref
    · intro x hx y hy heq
      have hxd := (Finset.mem_filter.mp hx).2.2.1
      have hyd := (Finset.mem_filter.mp hy).2.2.1
      have hdiv : x.val / 2 ^ s = y.val / 2 ^ s := congrArg Fin.val heq
      apply Fin.ext; rw [← Nat.mul_div_cancel' hxd, ← Nat.mul_div_cancel' hyd, hdiv]
    · intro z hz
      have hlt : 2 ^ s * z.val < 2 ^ k := by
        calc 2 ^ s * z.val < 2 ^ s * 2 ^ (2 ^ t) := Nat.mul_lt_mul_of_pos_left z.isLt (Nat.two_pow_pos s)
          _ = 2 ^ (s + 2 ^ t) := (pow_add 2 s (2 ^ t)).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hst
      have hz_pref : z.val % 2 ^ (j - s) = a'.val := congrArg Fin.val (Finset.mem_filter.mp hz).2
      refine ⟨⟨2 ^ s * z.val, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, Nat.dvd_mul_right _ _, by rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)]; exact z.isLt⟩
        apply Fin.ext; dsimp [prefMod, a]; rw [← hpow_j, Nat.mul_mod_mul_left, hz_pref]
      · apply Fin.ext; dsimp only; exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2.2
      dsimp [S, shiftPMF, Z]; simp [h]
  have hW1_eq : ∀ a' : Fin (2 ^ (j - s)),
      W_bit1 S j ⟨2 ^ s * a'.val, by rw [← hpow_j]; exact Nat.mul_lt_mul_of_pos_left a'.isLt (Nat.two_pow_pos s)⟩ =
      W_bit1 Z (j - s) a' := by
    intro a'
    let a : Fin (2 ^ j) := ⟨2 ^ s * a'.val, by rw [← hpow_j]; exact Nat.mul_lt_mul_of_pos_left a'.isLt (Nat.two_pow_pos s)⟩
    unfold W_bit1
    have hfilt : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a ∧ bitAt k j x = true), S.p x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => (prefMod k j x = a ∧ bitAt k j x = true) ∧ 2 ^ s ∣ x.val ∧ x.val / 2 ^ s < 2 ^ (2 ^ t)), S.p x := by
      symm
      apply Finset.sum_subset
      · intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
      · intro x hx hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hnot
        dsimp [S, shiftPMF]
        split_ifs with h
        · exfalso; exact hnot ⟨hx, h⟩
        · rfl
    rw [hfilt]
    apply Finset.sum_bij (fun x hx => ⟨x.val / 2 ^ s, (Finset.mem_filter.mp hx).2.2.2⟩)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · apply Fin.ext; dsimp [prefMod]
        have hpref : x.val % 2 ^ j = 2 ^ s * a'.val := congrArg Fin.val h.1.1
        rw [← hpow_j, ← Nat.mul_div_cancel' h.2.1, Nat.mul_mod_mul_left] at hpref
        exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) hpref
      · have hbit := h.1.2
        simp only [bitAt] at hbit ⊢
        rw [← hpow_j] at hbit
        rw [Nat.div_div_eq_div_mul]
        exact hbit
    · intro x hx y hy heq
      have hxd := (Finset.mem_filter.mp hx).2.2.1
      have hyd := (Finset.mem_filter.mp hy).2.2.1
      have hdiv : x.val / 2 ^ s = y.val / 2 ^ s := congrArg Fin.val heq
      apply Fin.ext; rw [← Nat.mul_div_cancel' hxd, ← Nat.mul_div_cancel' hyd, hdiv]
    · intro z hz
      have hlt : 2 ^ s * z.val < 2 ^ k := by
        calc 2 ^ s * z.val < 2 ^ s * 2 ^ (2 ^ t) := Nat.mul_lt_mul_of_pos_left z.isLt (Nat.two_pow_pos s)
          _ = 2 ^ (s + 2 ^ t) := (pow_add 2 s (2 ^ t)).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hst
      have hz_mem := (Finset.mem_filter.mp hz).2
      have hz_pref : z.val % 2 ^ (j - s) = a'.val := congrArg Fin.val hz_mem.1
      refine ⟨⟨2 ^ s * z.val, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, Nat.dvd_mul_right _ _, by rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)]; exact z.isLt⟩
        · apply Fin.ext; dsimp [prefMod, a]; rw [← hpow_j, Nat.mul_mod_mul_left, hz_pref]
        · have hbit := hz_mem.2
          simp only [bitAt] at hbit ⊢
          rw [← hpow_j, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos s)]
          exact hbit
      · apply Fin.ext; dsimp only; exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2.2
      dsimp [S, shiftPMF, Z]; simp [h]
  -- Now sum over a : Fin (2^j), restricting to 2^s ∣ a.val
  unfold condBitEnt
  have hfilt_a : (∑ a : Fin (2 ^ j), W_pref S j a * Real.binEntropy (q_bit S j a)) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (2 ^ j) => 2 ^ s ∣ a.val),
        W_pref S j a * Real.binEntropy (q_bit S j a) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    rw [hW_zero a hnot, zero_mul]
  rw [hfilt_a]
  apply Finset.sum_bij (fun a ha => ⟨a.val / 2 ^ s, by
      have ha_lt : a.val < 2 ^ s * 2 ^ (j - s) := by rw [hpow_j]; exact a.isLt
      exact Nat.div_lt_of_lt_mul ha_lt⟩)
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb heq
    have had := (Finset.mem_filter.mp ha).2
    have hbd := (Finset.mem_filter.mp hb).2
    have hdiv : a.val / 2 ^ s = b.val / 2 ^ s := congrArg Fin.val heq
    apply Fin.ext; rw [← Nat.mul_div_cancel' had, ← Nat.mul_div_cancel' hbd, hdiv]
  · intro a' _
    refine ⟨⟨2 ^ s * a'.val, by rw [← hpow_j]; exact Nat.mul_lt_mul_of_pos_left a'.isLt (Nat.two_pow_pos s)⟩, ?_, ?_⟩
    · simp [Nat.dvd_mul_right]
    · apply Fin.ext; dsimp only; exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)
  · intro a ha
    have had := (Finset.mem_filter.mp ha).2
    let a' : Fin (2 ^ (j - s)) := ⟨a.val / 2 ^ s, by
      have ha_lt : a.val < 2 ^ s * 2 ^ (j - s) := by rw [hpow_j]; exact a.isLt
      exact Nat.div_lt_of_lt_mul ha_lt⟩
    have ha_eq : a = ⟨2 ^ s * a'.val, by rw [← hpow_j]; exact Nat.mul_lt_mul_of_pos_left a'.isLt (Nat.two_pow_pos s)⟩ := by
      apply Fin.ext; dsimp [a']; exact (Nat.mul_div_cancel' had).symm
    rw [ha_eq]
    dsimp [q_bit]
    rw [hW_eq a', hW1_eq a']
    have hdiv : (⟨2 ^ s * a'.val / 2 ^ s, by
        have ha_lt : 2 ^ s * a'.val < 2 ^ s * 2 ^ (j - s) := Nat.mul_lt_mul_of_pos_left a'.isLt (Nat.two_pow_pos s)
        exact Nat.div_lt_of_lt_mul ha_lt⟩ : Fin (2 ^ (j - s))) = a' :=
      Fin.ext (Nat.mul_div_cancel_left _ (Nat.two_pow_pos s))
    rw [hdiv]

end Erdos18


/-! ## Part 3: 2-Sided Dyadic Shift Mixture `Y_pmf`, Automorphism Invariance & Lemma 3 -/

namespace Erdos18

open Finset Nat Real

/-- Membership in the 2-sided dyadic shift set `S_t` for modulus `2^k`. -/
def inStCov (k t s : ℕ) : Prop :=
  s ≤ k - 2 ^ t ∧ (s < 2 ^ (t + 1) ∨ k < s + 3 * 2 ^ t)

instance (k t s : ℕ) : Decidable (inStCov k t s) :=
  inferInstanceAs (Decidable (s ≤ k - 2 ^ t ∧ (s < 2 ^ (t + 1) ∨ k < s + 3 * 2 ^ t)))

/-- The finite shift set `S_t` as a `Finset ℕ`. -/
def shiftSet (k t : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter (fun s => inStCov k t s)

lemma mem_shiftSet (k t s : ℕ) : s ∈ shiftSet k t ↔ s ≤ k ∧ inStCov k t s := by
  unfold shiftSet
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

lemma shiftSet_nonempty {k t : ℕ} (ht : 2 ^ t ≤ k) : (shiftSet k t).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_shiftSet]
  exact ⟨by omega, by omega, Or.inl (Nat.two_pow_pos (t + 1))⟩

lemma shiftSet_card_le (k t : ℕ) : (shiftSet k t).card ≤ 4 * 2 ^ t := by
  have hsub : shiftSet k t ⊆ Finset.range (2 ^ (t + 1)) ∪ Finset.Icc (k - 3 * 2 ^ t + 1) (k - 2 ^ t) := by
    intro s hs
    rw [mem_shiftSet] at hs
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    rcases hs with ⟨_, hle, hlt | hgt⟩
    · exact Or.inl hlt
    · by_cases hs0 : s = 0
      · subst hs0; exact Or.inl (Nat.two_pow_pos (t + 1))
      · exact Or.inr ⟨by omega, hle⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (Finset.range (2 ^ (t + 1))) (Finset.Icc (k - 3 * 2 ^ t + 1) (k - 2 ^ t))
  rw [Finset.card_range, Nat.card_Icc] at h2
  have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ, mul_comm]
  omega

lemma shiftSet_coverage (k j : ℕ) (hk : 2 ≤ k) (hj : j < k) :
    let m_j := min (j + 1) (k - j)
    let t_star := Nat.log2 m_j
    2 ^ t_star ≤ k ∧
    t_star ≤ Nat.log2 ((k + 1) / 2) ∧
    ∀ s : ℕ, j + 1 - 2 ^ t_star ≤ s → s ≤ j → s ∈ shiftSet k t_star := by
  intro m_j t_star
  have hm_pos : 0 < m_j := by dsimp [m_j]; omega
  have hm_le_half : m_j ≤ (k + 1) / 2 := by dsimp [m_j]; omega
  have hpow_le : 2 ^ t_star ≤ m_j := (Nat.le_log2 (Nat.ne_of_gt hm_pos)).mp (le_refl _)
  have hlt_pow : m_j < 2 ^ (t_star + 1) := (Nat.log2_lt (Nat.ne_of_gt hm_pos)).mp (Nat.lt_succ_self _)
  have hpow_le_k : 2 ^ t_star ≤ k := by
    have : m_j ≤ k := by dsimp [m_j]; omega
    omega
  have ht_le_L : t_star ≤ Nat.log2 ((k + 1) / 2) := by
    rw [Nat.le_log2 (by omega)]
    exact le_trans hpow_le hm_le_half
  refine ⟨hpow_le_k, ht_le_L, ?_⟩
  intro s hs_lo hs_hi
  rw [mem_shiftSet]
  have hkj : m_j ≤ k - j := min_le_right _ _
  refine ⟨by omega, by omega, ?_⟩
  by_cases hcase : j + 1 ≤ k - j
  · left; have hmj_eq : m_j = j + 1 := min_eq_left hcase; omega
  · right
    have hmj_eq : m_j = k - j := min_eq_right (by omega)
    have hpow2 : 2 ^ (t_star + 1) = 2 * 2 ^ t_star := by rw [pow_succ, mul_comm]
    omega

/-- Number of dyadic scales `L(k) = Nat.log2 ((k + 1) / 2) + 1`. -/
def numScales (k : ℕ) : ℕ := Nat.log2 ((k + 1) / 2) + 1

lemma two_pow_le_k_of_lt_numScales {k t : ℕ} (hk : 2 ≤ k) (ht : t < numScales k) :
    2 ^ t ≤ k := by
  have hle : t ≤ Nat.log2 ((k + 1) / 2) := by unfold numScales at ht; omega
  have hpow : 2 ^ t ≤ (k + 1) / 2 := (Nat.le_log2 (by omega)).mp hle
  omega

/-- Index type for the 2-sided dyadic shift mixture: pairs `(t, s)` with `t < L(k)` and `s ∈ S_t`. -/
abbrev ShiftIdx (k : ℕ) := Σ t : Fin (numScales k), { s : ℕ // s ∈ shiftSet k t.val }

/-- Weight of `(t, s)` in the 2-sided dyadic shift mixture: `1 / (L(k) * |S_t|)`. -/
noncomputable def shiftWeight (k : ℕ) (idx : ShiftIdx k) : ℝ :=
  1 / ((numScales k : ℝ) * ((shiftSet k idx.1.val).card : ℝ))

lemma shiftWeight_nonneg (k : ℕ) (idx : ShiftIdx k) : 0 ≤ shiftWeight k idx := by
  unfold shiftWeight; positivity

lemma shiftWeight_sum_one {k : ℕ} (hk : 2 ≤ k) :
    ∑ idx : ShiftIdx k, shiftWeight k idx = 1 := by
  rw [Fintype.sum_sigma]
  have hinner : ∀ t : Fin (numScales k),
      (∑ s : { s : ℕ // s ∈ shiftSet k t.val }, shiftWeight k ⟨t, s⟩) = 1 / (numScales k : ℝ) := by
    intro t
    have hne : (shiftSet k t.val).Nonempty := shiftSet_nonempty (two_pow_le_k_of_lt_numScales hk t.isLt)
    have hcard_pos : (0 : ℝ) < ((shiftSet k t.val).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hconst : ∀ s : { s : ℕ // s ∈ shiftSet k t.val },
        shiftWeight k ⟨t, s⟩ = 1 / ((numScales k : ℝ) * ((shiftSet k t.val).card : ℝ)) := fun _ => rfl
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL_pos : (0 : ℝ) < (numScales k : ℝ) := by unfold numScales; positivity
  field_simp [hL_pos.ne']

/-- Component PMF at index `idx = ⟨t, s⟩`. -/
noncomputable def shiftPMF_at {k : ℕ} (hk : 2 ≤ k) (idx : ShiftIdx k) : PMF_Fin (2 ^ k) :=
  shiftPMF k idx.1.val idx.2.val (by
    have hmem := (mem_shiftSet k idx.1.val idx.2.val).mp idx.2.property
    have hpow := two_pow_le_k_of_lt_numScales hk idx.1.isLt
    have hle := hmem.2.1
    omega)

/-- The 2-sided dyadic shift distribution `Y_pmf k hk` on `Fin (2^k)`. -/
noncomputable def Y_pmf (k : ℕ) (hk : 2 ≤ k) : PMF_Fin (2 ^ k) :=
  mixPMF (shiftWeight k) (shiftWeight_nonneg k) (shiftWeight_sum_one hk) (shiftPMF_at hk)

/-- Untagged entropy contraction for `Y_pmf k hk` (Step 3 of Lemma 3). -/
theorem Hnat_conv_Y_sub_ge (k : ℕ) (hk : 2 ≤ k) (c1 : ℝ) (hc1 : 0 < c1)
    (hpref : ∀ m : ℕ, 1 ≤ m → c1 * (m : ℝ) / Real.log ((m : ℝ) + 2) ≤ 1 + (oddPrimeCounting (m / 2) : ℝ) / 2)
    (X : PMF_Fin (2 ^ k)) :
    let g := (c1 * Real.log 2) / Real.log ((k : ℝ) + 2)
    Hnat (convPMF (Nat.two_pow_pos k) X (Y_pmf k hk)) - Hnat X ≥
      (2 * g ^ 2 / (4 * (numScales k : ℝ))) * ((k : ℝ) * Real.log 2 - Hnat X) := by
  intro g
  have hN := Nat.two_pow_pos k
  have hmix : ∑ idx : ShiftIdx k, shiftWeight k idx * Hnat (convPMF hN X (shiftPMF_at hk idx)) ≤
      Hnat (convPMF hN X (Y_pmf k hk)) := by
    unfold Y_pmf
    rw [convPMF_mixPMF_right]
    exact Hnat_mixPMF_ge _ _ _ _
  have hsub_mix : Hnat (convPMF hN X (Y_pmf k hk)) - Hnat X ≥
      ∑ idx : ShiftIdx k, shiftWeight k idx * (Hnat (convPMF hN X (shiftPMF_at hk idx)) - Hnat X) := by
    have h1 : ∑ idx : ShiftIdx k, shiftWeight k idx * (Hnat (convPMF hN X (shiftPMF_at hk idx)) - Hnat X) =
        (∑ idx : ShiftIdx k, shiftWeight k idx * Hnat (convPMF hN X (shiftPMF_at hk idx))) - Hnat X := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, shiftWeight_sum_one hk, one_mul]
    linarith
  have hstep2 : ∑ idx : ShiftIdx k, shiftWeight k idx * (Hnat (convPMF hN X (shiftPMF_at hk idx)) - Hnat X) ≥
      2 * ∑ j : Fin k, (Real.log 2 - condBitEnt X j.val) *
        (∑ idx : ShiftIdx k, shiftWeight k idx * (condBitEnt (shiftPMF_at hk idx) j.val) ^ 2) := by
    have h1 : ∑ idx : ShiftIdx k, shiftWeight k idx * (Hnat (convPMF hN X (shiftPMF_at hk idx)) - Hnat X) ≥
        ∑ idx : ShiftIdx k, shiftWeight k idx *
          (2 * ∑ j : Fin k, (condBitEnt (shiftPMF_at hk idx) j.val) ^ 2 * (Real.log 2 - condBitEnt X j.val)) := by
      apply Finset.sum_le_sum
      intro idx _
      exact mul_le_mul_of_nonneg_left (Hnat_conv_sub_ge_bitwise X (shiftPMF_at hk idx)) (shiftWeight_nonneg k idx)
    refine le_trans ?_ h1
    apply le_of_eq
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro idx _; ring
  have hinner_lb : ∀ j : Fin k,
      g ^ 2 / (4 * (numScales k : ℝ)) ≤
        ∑ idx : ShiftIdx k, shiftWeight k idx * (condBitEnt (shiftPMF_at hk idx) j.val) ^ 2 := by
    intro j
    rcases shiftSet_coverage k j.val hk j.isLt with ⟨hpow_k, ht_le, hcov⟩
    set m_j := min (j.val + 1) (k - j.val)
    set t_star := Nat.log2 m_j
    have ht_lt : t_star < numScales k := by unfold numScales; omega
    let t_fin : Fin (numScales k) := ⟨t_star, ht_lt⟩
    rw [Fintype.sum_sigma]
    have hdrop_t : (∑ s : { s : ℕ // s ∈ shiftSet k t_fin.val },
        shiftWeight k ⟨t_fin, s⟩ * (condBitEnt (shiftPMF_at hk ⟨t_fin, s⟩) j.val) ^ 2) ≤
      ∑ t : Fin (numScales k), ∑ s : { s : ℕ // s ∈ shiftSet k t.val },
        shiftWeight k ⟨t, s⟩ * (condBitEnt (shiftPMF_at hk ⟨t, s⟩) j.val) ^ 2 := by
      exact Finset.single_le_sum (f := fun t : Fin (numScales k) =>
        ∑ s : { s : ℕ // s ∈ shiftSet k t.val },
          shiftWeight k ⟨t, s⟩ * (condBitEnt (shiftPMF_at hk ⟨t, s⟩) j.val) ^ 2)
        (fun t _ => Finset.sum_nonneg fun s _ =>
          mul_nonneg (shiftWeight_nonneg k ⟨t, s⟩) (sq_nonneg _)) (Finset.mem_univ t_fin)
    have hL_pos : (0 : ℝ) < (numScales k : ℝ) := by unfold numScales; positivity
    have hcard_le : ((shiftSet k t_star).card : ℝ) ≤ 4 * ((2 ^ t_star : ℕ) : ℝ) := by
      exact_mod_cast shiftSet_card_le k t_star
    have hcard_pos : (0 : ℝ) < ((shiftSet k t_star).card : ℝ) :=
      Nat.cast_pos.mpr (shiftSet_nonempty hpow_k).card_pos
    have hw_lb : ∀ s : { s : ℕ // s ∈ shiftSet k t_star },
        1 / (4 * (numScales k : ℝ) * ((2 ^ t_star : ℕ) : ℝ)) ≤ shiftWeight k ⟨t_fin, s⟩ := fun s => by
      unfold shiftWeight
      dsimp [t_fin]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2t_le_j1 : 2 ^ t_star ≤ j.val + 1 := by
      have hm_pos : 0 < m_j := by dsimp [m_j]; omega
      have hle : 2 ^ t_star ≤ m_j := (Nat.le_log2 (Nat.ne_of_gt hm_pos)).mp (le_refl _)
      have : m_j ≤ j.val + 1 := min_le_left _ _
      omega
    have hsum_i : ∑ i : Fin (2 ^ t_star),
        (1 / (4 * (numScales k : ℝ) * ((2 ^ t_star : ℕ) : ℝ))) *
          (condBitEnt (Z_pmf (2 ^ t_star) Nat.one_le_two_pow) i.val) ^ 2 ≤ ∑ s : { s : ℕ // s ∈ shiftSet k t_fin.val }, shiftWeight k ⟨t_fin, s⟩ * (condBitEnt (shiftPMF_at hk ⟨t_fin, s⟩) j.val) ^ 2 := by
      let f : Fin (2 ^ t_star) → { s : ℕ // s ∈ shiftSet k t_star } :=
        fun i => ⟨j.val - i.val, hcov (j.val - i.val) (by omega) (by omega)⟩
      have hf_inj : Function.Injective f := by
        intro i1 i2 heq
        have hval : j.val - i1.val = j.val - i2.val := congrArg Subtype.val heq
        apply Fin.ext; omega
      have h1 : ∑ i : Fin (2 ^ t_star),
          (1 / (4 * (numScales k : ℝ) * ((2 ^ t_star : ℕ) : ℝ))) *
            (condBitEnt (Z_pmf (2 ^ t_star) Nat.one_le_two_pow) i.val) ^ 2 ≤
          ∑ i : Fin (2 ^ t_star),
            shiftWeight k ⟨t_fin, f i⟩ * (condBitEnt (shiftPMF_at hk ⟨t_fin, f i⟩) j.val) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hbit_eq : condBitEnt (shiftPMF_at hk ⟨t_fin, f i⟩) j.val =
            condBitEnt (Z_pmf (2 ^ t_star) Nat.one_le_two_pow) i.val := by
          unfold shiftPMF_at
          have hsub_eq : j.val - (f i).val = i.val := by dsimp [f]; omega
          rw [condBitEnt_shiftPMF k t_star (f i).val j.val _ (by dsimp [f]; omega) (by omega), hsub_eq]
        rw [hbit_eq]
        exact mul_le_mul_of_nonneg_right (hw_lb (f i)) (sq_nonneg _)
      refine le_trans h1 ?_
      let G : { s : ℕ // s ∈ shiftSet k t_fin.val } → ℝ := fun s =>
        shiftWeight k ⟨t_fin, s⟩ * (condBitEnt (shiftPMF_at hk ⟨t_fin, s⟩) j.val) ^ 2
      change ∑ i : Fin (2 ^ t_star), G (f i) ≤ ∑ s : { s : ℕ // s ∈ shiftSet k t_fin.val }, G s
      rw [← Finset.sum_image (f := G) (g := f) (fun _ _ _ _ h => hf_inj h)]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro s _ _; exact mul_nonneg (shiftWeight_nonneg k ⟨t_fin, s⟩) (sq_nonneg _)
    have hcs : g ^ 2 * ((2 ^ t_star : ℕ) : ℝ) ≤
        ∑ i : Fin (2 ^ t_star), (condBitEnt (Z_pmf (2 ^ t_star) Nat.one_le_two_pow) i.val) ^ 2 := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin (2 ^ t_star))))
        (f := fun _ => (1 : ℝ))
        (g := fun i => condBitEnt (Z_pmf (2 ^ t_star) Nat.one_le_two_pow) i.val)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsq
      rw [← Hnat_eq_sum_condBitEnt (Z_pmf (2 ^ t_star) Nat.one_le_two_pow)] at hsq
      have hH_lb : g * ((2 ^ t_star : ℕ) : ℝ) ≤ Hnat (Z_pmf (2 ^ t_star) Nat.one_le_two_pow) := by
        rw [Hnat_Z_pmf]
        have hpr := hpref (2 ^ t_star) Nat.one_le_two_pow
        have hlog_le : Real.log (((2 ^ t_star : ℕ) : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 ^ t_star + 2 ≤ k + 2))
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlog_t_pos : 0 < Real.log (((2 ^ t_star : ℕ) : ℝ) + 2) :=
          Real.log_pos (by linarith [show (1 : ℝ) ≤ ((2 ^ t_star : ℕ) : ℝ) by exact_mod_cast Nat.one_le_two_pow])
        have hg_le : c1 * ((2 ^ t_star : ℕ) : ℝ) / Real.log ((k : ℝ) + 2) ≤
            c1 * ((2 ^ t_star : ℕ) : ℝ) / Real.log (((2 ^ t_star : ℕ) : ℝ) + 2) :=
          div_le_div_of_nonneg_left (by positivity) hlog_t_pos hlog_le
        have hmul := mul_le_mul_of_nonneg_right (le_trans hg_le hpr) hlog2_pos.le
        refine le_trans ?_ hmul
        dsimp [g]; ring_nf; exact le_rfl
      have hg_nonneg : 0 ≤ g * ((2 ^ t_star : ℕ) : ℝ) := by
        have : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        dsimp [g]; positivity
      have hsq2 : (g * ((2 ^ t_star : ℕ) : ℝ)) ^ 2 ≤ (Hnat (Z_pmf (2 ^ t_star) Nat.one_le_two_pow)) ^ 2 :=
        sq_le_sq' (by linarith) hH_lb
      have h2t_pos : (0 : ℝ) < ((2 ^ t_star : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos t_star)
      have hcomb : g ^ 2 * ((2 ^ t_star : ℕ) : ℝ) ^ 2 ≤
          ((2 ^ t_star : ℕ) : ℝ) * ∑ i : Fin (2 ^ t_star), (condBitEnt (Z_pmf (2 ^ t_star) Nat.one_le_two_pow) i.val) ^ 2 := by
        nlinarith
      nlinarith
    have hfinal_i : g ^ 2 / (4 * (numScales k : ℝ)) ≤
        ∑ i : Fin (2 ^ t_star),
          (1 / (4 * (numScales k : ℝ) * ((2 ^ t_star : ℕ) : ℝ))) *
            (condBitEnt (Z_pmf (2 ^ t_star) Nat.one_le_two_pow) i.val) ^ 2 := by
      rw [← Finset.mul_sum]
      have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 1 / (4 * (numScales k : ℝ) * ((2 ^ t_star : ℕ) : ℝ)))
      refine le_trans ?_ hmul
      have h2t_ne : ((2 ^ t_star : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.two_pow_pos t_star)).ne'
      field_simp [hL_pos.ne', h2t_ne]
      exact le_rfl
    exact le_trans hfinal_i (le_trans hsum_i hdrop_t)
  have hdef_sum : (k : ℝ) * Real.log 2 - Hnat X = ∑ j : Fin k, (Real.log 2 - condBitEnt X j.val) := by
    rw [Hnat_eq_sum_condBitEnt X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hstep3 : 2 * ∑ j : Fin k, (Real.log 2 - condBitEnt X j.val) * (g ^ 2 / (4 * (numScales k : ℝ))) ≤
      2 * ∑ j : Fin k, (Real.log 2 - condBitEnt X j.val) *
        (∑ idx : ShiftIdx k, shiftWeight k idx * (condBitEnt (shiftPMF_at hk idx) j.val) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum; intro j _
    have hdef_nn : 0 ≤ Real.log 2 - condBitEnt X j.val := by
      have hle : condBitEnt X j.val ≤ ∑ a : Fin (2 ^ j.val), W_pref X j.val a * Real.log 2 := by
        unfold condBitEnt
        apply Finset.sum_le_sum; intro a _
        exact mul_le_mul_of_nonneg_left (Real.binEntropy_le_log_two (p := q_bit X j.val a)) (W_pref_nonneg X j.val a)
      rw [← Finset.sum_mul, W_pref_sum_one X j.val, one_mul] at hle
      linarith
    exact mul_le_mul_of_nonneg_left (hinner_lb j) hdef_nn
  have hsimp : 2 * ∑ j : Fin k, (Real.log 2 - condBitEnt X j.val) * (g ^ 2 / (4 * (numScales k : ℝ))) =
      (2 * g ^ 2 / (4 * (numScales k : ℝ))) * ((k : ℝ) * Real.log 2 - Hnat X) := by
    rw [hdef_sum, ← Finset.sum_mul]; ring
  linarith

/-- Modular inverse of odd `q` modulo `2^k`. -/
noncomputable def oddInvMod (k q : ℕ) (hq : Odd q) : ℕ :=
  letI : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  let hcop : Nat.Coprime q (2 ^ k) := Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hq)
  ((ZMod.unitOfCoprime q hcop)⁻¹ : (ZMod (2 ^ k))ˣ).val.val

lemma mul_oddInvMod_mod (k q : ℕ) (hq : Odd q) :
    (q * oddInvMod k q hq) % 2 ^ k = 1 % 2 ^ k := by
  have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  have hcop : Nat.Coprime q (2 ^ k) := Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hq)
  let u : (ZMod (2 ^ k))ˣ := ZMod.unitOfCoprime q hcop
  have hu : (u : ZMod (2 ^ k)) * ((u⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) = 1 := by
    exact_mod_cast u.mul_inv
  have hcast : ((q * oddInvMod k q hq : ℕ) : ZMod (2 ^ k)) = 1 := by
    rw [Nat.cast_mul]
    have hq_eq : (q : ZMod (2 ^ k)) = (u : ZMod (2 ^ k)) := (ZMod.coe_unitOfCoprime q hcop).symm
    have hinv_eq : (oddInvMod k q hq : ZMod (2 ^ k)) = ((u⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) :=
      ZMod.natCast_zmod_val _
    rw [hq_eq, hinv_eq, hu]
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, show (1 : ZMod (2 ^ k)) = ((1 : ℕ) : ZMod (2 ^ k)) from Nat.cast_one.symm, ZMod.val_natCast] at hval
  exact hval

/-- Group automorphism `x ↦ (q * x) % 2^k` on `Fin (2^k)` for odd `q`. -/
noncomputable def mulModEquiv (k q : ℕ) (hq : Odd q) : Fin (2 ^ k) ≃ Fin (2 ^ k) where
  toFun x := ⟨(q * x.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  invFun y := ⟨(oddInvMod k q hq * y.val) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  left_inv x := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_mod_mod, ← mul_assoc, mul_comm (oddInvMod k q hq) q, Nat.mul_mod, mul_oddInvMod_mod,
        ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt x.isLt]
  right_inv y := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_mod_mod, ← mul_assoc, Nat.mul_mod, mul_oddInvMod_mod,
        ← Nat.mul_mod, one_mul, Nat.mod_eq_of_lt y.isLt]

lemma mulModEquiv_apply (k q : ℕ) (hq : Odd q) (x : Fin (2 ^ k)) :
    (mulModEquiv k q hq x).val = (q * x.val) % 2 ^ k := rfl

lemma convPMF_pushforward_mulMod (k q : ℕ) (hq : Odd q) (X Y : PMF_Fin (2 ^ k)) :
    convPMF (Nat.two_pow_pos k) (pushforwardEquiv (mulModEquiv k q hq) X)
      (pushforwardEquiv (mulModEquiv k q hq) Y) =
    pushforwardEquiv (mulModEquiv k q hq) (convPMF (Nat.two_pow_pos k) X Y) := by
  let e := mulModEquiv k q hq
  let hN := Nat.two_pow_pos k
  have hsub : ∀ u a : Fin (2 ^ k), e.symm (subModFin hN u a) = subModFin hN (e.symm u) (e.symm a) := by
    intro u a
    apply e.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    have hadd_e : ∀ x y : Fin (2 ^ k),
        ((e x).val + (e y).val) % 2 ^ k = (e ⟨(x.val + y.val) % 2 ^ k, Nat.mod_lt _ hN⟩).val := by
      intro x y
      rw [mulModEquiv_apply, mulModEquiv_apply, mulModEquiv_apply]
      dsimp only
      rw [← Nat.add_mod, ← Nat.mul_add, Nat.mul_mod_mod]
    have h1 := hadd_e (e.symm a) (subModFin hN (e.symm u) (e.symm a))
    rw [Equiv.apply_symm_apply] at h1
    have hsum_eq : (⟨((e.symm a).val + (subModFin hN (e.symm u) (e.symm a)).val) % 2 ^ k, Nat.mod_lt _ hN⟩ : Fin (2 ^ k)) = e.symm u := by
      apply Fin.ext; exact add_subModFin_mod hN (e.symm u) (e.symm a)
    rw [hsum_eq, Equiv.apply_symm_apply] at h1
    have h2 := add_subModFin_mod hN u a
    have ha := a.isLt; have hu := u.isLt
    have hlt1 := (e (subModFin hN (e.symm u) (e.symm a))).isLt
    have hlt2 := (subModFin hN u a).isLt
    by_cases hc1 : a.val + (e (subModFin hN (e.symm u) (e.symm a))).val < 2 ^ k <;>
    by_cases hc2 : a.val + (subModFin hN u a).val < 2 ^ k
    · rw [Nat.mod_eq_of_lt hc1] at h1; rw [Nat.mod_eq_of_lt hc2] at h2; omega
    · rw [Nat.mod_eq_of_lt hc1] at h1
      have : (a.val + (subModFin hN u a).val) % 2 ^ k = a.val + (subModFin hN u a).val - 2 ^ k := by
        calc (a.val + (subModFin hN u a).val) % 2 ^ k = ((a.val + (subModFin hN u a).val - 2 ^ k) + 2 ^ k) % 2 ^ k := by congr 1; omega
          _ = (a.val + (subModFin hN u a).val - 2 ^ k) % 2 ^ k := Nat.add_mod_right _ _
          _ = a.val + (subModFin hN u a).val - 2 ^ k := Nat.mod_eq_of_lt (by omega)
      omega
    · rw [Nat.mod_eq_of_lt hc2] at h2
      have : (a.val + (e (subModFin hN (e.symm u) (e.symm a))).val) % 2 ^ k =
          a.val + (e (subModFin hN (e.symm u) (e.symm a))).val - 2 ^ k := by
        calc (a.val + (e (subModFin hN (e.symm u) (e.symm a))).val) % 2 ^ k =
              ((a.val + (e (subModFin hN (e.symm u) (e.symm a))).val - 2 ^ k) + 2 ^ k) % 2 ^ k := by congr 1; omega
          _ = (a.val + (e (subModFin hN (e.symm u) (e.symm a))).val - 2 ^ k) % 2 ^ k := Nat.add_mod_right _ _
          _ = a.val + (e (subModFin hN (e.symm u) (e.symm a))).val - 2 ^ k := Nat.mod_eq_of_lt (by omega)
      omega
    · have h3 : (a.val + (e (subModFin hN (e.symm u) (e.symm a))).val) % 2 ^ k =
          a.val + (e (subModFin hN (e.symm u) (e.symm a))).val - 2 ^ k := by
        calc (a.val + (e (subModFin hN (e.symm u) (e.symm a))).val) % 2 ^ k =
              ((a.val + (e (subModFin hN (e.symm u) (e.symm a))).val - 2 ^ k) + 2 ^ k) % 2 ^ k := by congr 1; omega
          _ = (a.val + (e (subModFin hN (e.symm u) (e.symm a))).val - 2 ^ k) % 2 ^ k := Nat.add_mod_right _ _
          _ = a.val + (e (subModFin hN (e.symm u) (e.symm a))).val - 2 ^ k := Nat.mod_eq_of_lt (by omega)
      have h4 : (a.val + (subModFin hN u a).val) % 2 ^ k = a.val + (subModFin hN u a).val - 2 ^ k := by
        calc (a.val + (subModFin hN u a).val) % 2 ^ k = ((a.val + (subModFin hN u a).val - 2 ^ k) + 2 ^ k) % 2 ^ k := by congr 1; omega
          _ = (a.val + (subModFin hN u a).val - 2 ^ k) % 2 ^ k := Nat.add_mod_right _ _
          _ = a.val + (subModFin hN u a).val - 2 ^ k := Nat.mod_eq_of_lt (by omega)
      omega
  apply pmfFin_eq_of_pointwise
  intro u
  dsimp [convPMF, pushforwardEquiv]
  rw [← Equiv.sum_comp e.symm (fun b => X.p b * Y.p (subModFin hN (e.symm u) b))]
  apply Finset.sum_congr rfl
  intro a _
  rw [hsub u a]

/-- Prime-tagged entropy contraction via group automorphism (Step 4 of Lemma 3). -/
theorem Hnat_conv_mulMod_sub_ge (k q : ℕ) (hk : 2 ≤ k) (hq : Odd q) (c1 : ℝ) (hc1 : 0 < c1)
    (hpref : ∀ m : ℕ, 1 ≤ m → c1 * (m : ℝ) / Real.log ((m : ℝ) + 2) ≤ 1 + (oddPrimeCounting (m / 2) : ℝ) / 2)
    (X : PMF_Fin (2 ^ k)) :
    let g := (c1 * Real.log 2) / Real.log ((k : ℝ) + 2)
    Hnat (convPMF (Nat.two_pow_pos k) X (pushforwardEquiv (mulModEquiv k q hq) (Y_pmf k hk))) - Hnat X ≥
      (2 * g ^ 2 / (4 * (numScales k : ℝ))) * ((k : ℝ) * Real.log 2 - Hnat X) := by
  let e := mulModEquiv k q hq
  let X' := pushforwardEquiv e.symm X
  have hX_eq : pushforwardEquiv e X' = X := by
    apply pmfFin_eq_of_pointwise
    intro u; dsimp [pushforwardEquiv, X']; simp
  have hconv : convPMF (Nat.two_pow_pos k) X (pushforwardEquiv e (Y_pmf k hk)) =
      pushforwardEquiv e (convPMF (Nat.two_pow_pos k) X' (Y_pmf k hk)) := by
    conv_lhs => rw [← hX_eq]
    exact convPMF_pushforward_mulMod k q hq X' (Y_pmf k hk)
  rw [hconv, Hnat_pushforwardEquiv, ← Hnat_pushforwardEquiv e.symm X]
  exact Hnat_conv_Y_sub_ge k hk c1 hc1 hpref X'

end Erdos18


/-! ## Part 4: Iterated Contraction, Support Extraction & Parametric Mod-2^k Covering (Lemma 3) -/

namespace Erdos18

open Finset Nat Real

/-- Point mass `δ_0` on `Fin (2^k)`. -/
noncomputable def deltaZeroPMF (k : ℕ) : PMF_Fin (2 ^ k) where
  p x := if x.val = 0 then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by
    rw [Fintype.sum_eq_single (⟨0, Nat.two_pow_pos k⟩ : Fin (2 ^ k))]
    · simp
    · intro x hx
      have hx0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
      simp [hx0]

lemma Hnat_deltaZero (k : ℕ) : Hnat (deltaZeroPMF k) = 0 := by
  unfold Hnat deltaZeroPMF
  dsimp only
  rw [Fintype.sum_eq_single (⟨0, Nat.two_pow_pos k⟩ : Fin (2 ^ k))]
  · simp
  · intro x hx
    have hx0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
    simp [hx0]

/-- Support of `convPMF`: every element in `suppFin (convPMF X Y)` is a sum mod `N` of elements in `suppFin X` and `suppFin Y`. -/
lemma mem_supp_convPMF {N : ℕ} (hN : 0 < N) (X Y : PMF_Fin N) {u : Fin N}
    (hu : u ∈ suppFin (convPMF hN X Y)) :
    ∃ a b : Fin N, a ∈ suppFin X ∧ b ∈ suppFin Y ∧ (a.val + b.val) % N = u.val := by
  unfold suppFin at hu; rw [Finset.mem_filter] at hu; have hu' : 0 < (convPMF hN X Y).p u := hu.2; dsimp only [convPMF] at hu'
  by_contra hnone
  push Not at hnone
  have hzero : ∀ a : Fin N, X.p a * Y.p (subModFin hN u a) = 0 := by
    intro a
    by_cases hXa : 0 < X.p a
    · have hYb : ¬ (0 < Y.p (subModFin hN u a)) := by
        intro hpos
        exact hnone a (subModFin hN u a) (by simp [suppFin, hXa]) (by simp [suppFin, hpos])
          (add_subModFin_mod hN u a)
      have hYb0 : Y.p (subModFin hN u a) = 0 := le_antisymm (not_lt.mp hYb) (Y.nonneg _)
      rw [hYb0, mul_zero]
    · have hXa0 : X.p a = 0 := le_antisymm (not_lt.mp hXa) (X.nonneg _)
      rw [hXa0, zero_mul]
  have hsum0 : ∑ a : Fin N, X.p a * Y.p (subModFin hN u a) = 0 :=
    Finset.sum_eq_zero fun a _ => hzero a
  linarith

/-- Every `y ∈ suppFin (Y_pmf k hk)` is either `0` or a positive divisor `d = 2^s * z` with
    `s < k`, `z ∣ oddPrimorial ((k+1)/4)`, `Odd z`, and `d < 2^k`. -/
lemma mem_supp_Y_pmf {k : ℕ} (hk : 2 ≤ k) {y : Fin (2 ^ k)} (hy : y ∈ suppFin (Y_pmf k hk)) :
    y.val = 0 ∨
    (0 < y.val ∧ y.val < 2 ^ k ∧ ¬ (2 ^ k ∣ y.val) ∧
      ∃ s z : ℕ, s < k ∧ z ∣ oddPrimorial ((k + 1) / 4) ∧ Odd z ∧ y.val = 2 ^ s * z) := by
  by_cases hy0 : y.val = 0
  · exact Or.inl hy0
  · right
    unfold suppFin at hy; rw [Finset.mem_filter] at hy; have hy' : 0 < (Y_pmf k hk).p y := hy.2; dsimp only [Y_pmf, mixPMF] at hy'
    -- Some component idx = ⟨t, s⟩ has positive probability at y
    have hex : ∃ idx : ShiftIdx k, 0 < (shiftPMF_at hk idx).p y := by
      by_contra hno
      push Not at hno
      have hzero : ∑ idx : ShiftIdx k, shiftWeight k idx * (shiftPMF_at hk idx).p y = 0 := by
        apply Finset.sum_eq_zero; intro idx _
        have h0 : (shiftPMF_at hk idx).p y = 0 := le_antisymm (hno idx) ((shiftPMF_at hk idx).nonneg y)
        rw [h0, mul_zero]
      linarith
    rcases hex with ⟨⟨t, ⟨s, hs⟩⟩, hpos⟩
    dsimp [shiftPMF_at, shiftPMF] at hpos
    split_ifs at hpos with hdiv
    · rcases hdiv with ⟨h2s_dvd, hlt_z⟩
      set z := y.val / 2 ^ s
      have hy_eq : y.val = 2 ^ s * z := (Nat.mul_div_cancel' h2s_dvd).symm
      have hz_ne0 : z ≠ 0 := by intro hz0; rw [hz0, mul_zero] at hy_eq; exact hy0 hy_eq
      dsimp [Z_pmf] at hpos
      rw [if_neg hz_ne0] at hpos
      split_ifs at hpos with hmem_div
      · have hz_dvd_t : z ∣ oddPrimorial (2 ^ t.val / 2) := Nat.dvd_of_mem_divisors hmem_div
        have h2t_le : 2 ^ t.val ≤ (k + 1) / 2 := by
          have hle : t.val ≤ Nat.log2 ((k + 1) / 2) := by
            have := t.isLt; unfold numScales at this; omega
          exact (Nat.le_log2 (by omega)).mp hle
        have hhalf : 2 ^ t.val / 2 ≤ (k + 1) / 4 := by omega
        have hz_dvd : z ∣ oddPrimorial ((k + 1) / 4) := by
          refine dvd_trans hz_dvd_t ?_
          unfold oddPrimorial
          apply Finset.prod_dvd_prod_of_subset
          intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact ⟨by omega, hp.2⟩
        have hz_odd : Odd z := (oddPrimorial_odd ((k + 1) / 4)).of_dvd_nat hz_dvd
        have hs_lt : s < k := by
          have hmem := (mem_shiftSet k t.val s).mp hs
          have hpow := Nat.one_le_two_pow (n := t.val)
          have hle := hmem.2.1
          omega
        have hndvd_2k : ¬ (2 ^ k ∣ y.val) := by
          intro h2k
          have hle := Nat.le_of_dvd (by omega) h2k
          omega
        exact ⟨by omega, y.isLt, hndvd_2k, s, z, hs_lt, hz_dvd, hz_odd, hy_eq⟩
      · linarith
    · linarith

/-- Iterated convolution of `r` prime-tagged copies of `Y_pmf k hk` starting from `δ_0`. -/
noncomputable def iterConv {k : ℕ} (hk : 2 ≤ k) (tags : List ℕ) (htags : ∀ q ∈ tags, Odd q) :
    PMF_Fin (2 ^ k) :=
  match tags with
  | [] => deltaZeroPMF k
  | q :: qs =>
    convPMF (Nat.two_pow_pos k)
      (iterConv hk qs (fun q' hq' => htags q' (List.mem_cons_of_mem q hq')))
      (pushforwardEquiv (mulModEquiv k q (htags q (List.mem_cons_self ..))) (Y_pmf k hk))

/-- Entropy deficit contraction across `iterConv`. -/
lemma iterConv_deficit_le {k : ℕ} (hk : 2 ≤ k) (c1 : ℝ) (hc1 : 0 < c1)
    (hpref : ∀ m : ℕ, 1 ≤ m → c1 * (m : ℝ) / Real.log ((m : ℝ) + 2) ≤ 1 + (oddPrimeCounting (m / 2) : ℝ) / 2)
    (tags : List ℕ) (htags : ∀ q ∈ tags, Odd q) :
    let g := (c1 * Real.log 2) / Real.log ((k : ℝ) + 2)
    let α := 2 * g ^ 2 / (4 * (numScales k : ℝ))
    (k : ℝ) * Real.log 2 - Hnat (iterConv hk tags htags) ≤
      Real.exp (-α * (tags.length : ℝ)) * ((k : ℝ) * Real.log 2) := by
  intro g α
  induction tags with
  | nil =>
    simp [iterConv, Hnat_deltaZero]
  | cons q qs ih =>
    have hq_odd : Odd q := htags q (List.mem_cons_self ..)
    have hqs_odd : ∀ q' ∈ qs, Odd q' := fun q' hq' => htags q' (List.mem_cons_of_mem q hq')
    let X := iterConv hk qs hqs_odd
    have hgain := Hnat_conv_mulMod_sub_ge k q hk hq_odd c1 hc1 hpref X
    have hstep : (k : ℝ) * Real.log 2 - Hnat (iterConv hk (q :: qs) htags) ≤
        (1 - α) * ((k : ℝ) * Real.log 2 - Hnat X) := by
      dsimp only [iterConv]
      dsimp only [α, g] at hgain ⊢
      linarith
    have hdef_nn : 0 ≤ (k : ℝ) * Real.log 2 - Hnat X := by
      have hH_le : Hnat X ≤ (k : ℝ) * Real.log 2 := by
        calc Hnat X ≤ Real.log ((suppFin X).card : ℝ) := Hnat_le_log_supp X
          _ ≤ Real.log ((2 ^ k : ℕ) : ℝ) := by
            apply Real.log_le_log
            · have hne : (suppFin X).Nonempty := by
                by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
                have h0 : ∀ x, X.p x = 0 := fun x => by
                  have hx : x ∉ suppFin X := by rw [h]; simp
                  simp only [suppFin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
                  exact le_antisymm hx (X.nonneg x)
                have : ∑ x : Fin (2 ^ k), X.p x = 0 := Finset.sum_eq_zero fun x _ => h0 x
                linarith [X.sum_one]
              exact Nat.cast_pos.mpr hne.card_pos
            · exact_mod_cast (Finset.card_le_univ (suppFin X)).trans (by simp)
          _ = (k : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      linarith
    have h1_sub_le : 1 - α ≤ Real.exp (-α) := by
      have := Real.add_one_le_exp (-α)
      linarith
    have hih := ih hqs_odd
    have hexp_pos : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
    calc (k : ℝ) * Real.log 2 - Hnat (iterConv hk (q :: qs) htags)
        ≤ (1 - α) * ((k : ℝ) * Real.log 2 - Hnat X) := hstep
      _ ≤ Real.exp (-α) * ((k : ℝ) * Real.log 2 - Hnat X) :=
          mul_le_mul_of_nonneg_right h1_sub_le hdef_nn
      _ ≤ Real.exp (-α) * (Real.exp (-α * (qs.length : ℝ)) * ((k : ℝ) * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hih hexp_pos
      _ = Real.exp (-α * (((q :: qs).length : ℕ) : ℝ)) * ((k : ℝ) * Real.log 2) := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

/-- Support extraction for `iterConv`: every `u ∈ suppFin (iterConv hk tags htags)` is congruent mod `2^k`
    to the sum of a `Finset ℕ` of at most `tags.length` strictly distinct positive divisors of
    `2^k * oddPrimorial Q_max`, each tagged by a distinct prime from `tags`. -/
lemma iterConv_supp_representable {k Q_max : ℕ} (hk : 2 ≤ k)
    (tags : List ℕ) (hnodup : tags.Nodup)
    (hprimes : ∀ q ∈ tags, q.Prime ∧ (k + 1) / 4 < q ∧ q ≤ Q_max)
    (htags : ∀ q ∈ tags, Odd q) :
    ∀ u ∈ suppFin (iterConv hk tags htags),
      ∃ S : Finset ℕ,
        S.card ≤ tags.length ∧
        (∀ d ∈ S, 0 < d ∧ d ∣ 2 ^ k * oddPrimorial Q_max ∧ ¬ (2 ^ k ∣ d) ∧ d < Q_max * 2 ^ k ∧
          ∃ q ∈ tags, q ∣ d ∧ ∀ q' : ℕ, q'.Prime → 3 ≤ q' → (k + 1) / 4 < q' → q' ∣ d → q' = q) ∧
        S.sum id % 2 ^ k = u.val := by
  induction tags with
  | nil =>
    intro u hu
    unfold suppFin at hu; rw [Finset.mem_filter] at hu
    have hu' : 0 < (deltaZeroPMF k).p u := hu.2
    dsimp only [deltaZeroPMF] at hu'
    have hu0 : u.val = 0 := by by_contra h; rw [if_neg h] at hu'; linarith
    refine ⟨∅, by simp, by simp, ?_⟩
    simp [hu0]
  | cons q qs ih =>
    intro u hu
    rw [List.nodup_cons] at hnodup
    have hq_info := hprimes q (List.mem_cons_self ..)
    have hqs_primes : ∀ q' ∈ qs, q'.Prime ∧ (k + 1) / 4 < q' ∧ q' ≤ Q_max :=
      fun q' hq' => hprimes q' (List.mem_cons_of_mem q hq')
    have hqs_odd : ∀ q' ∈ qs, Odd q' := fun q' hq' => htags q' (List.mem_cons_of_mem q hq')
    rcases mem_supp_convPMF (Nat.two_pow_pos k) _ _ hu with ⟨a, b, ha, hb, hab⟩
    rcases ih hnodup.2 hqs_primes hqs_odd a ha with ⟨S_a, hSa_card, hSa_prop, hSa_sum⟩
    -- Analyze b ∈ suppFin (pushforwardEquiv (mulModEquiv k q _) (Y_pmf k hk))
    let e := mulModEquiv k q (htags q (List.mem_cons_self ..))
    have hb' : e.symm b ∈ suppFin (Y_pmf k hk) := by
      unfold suppFin at hb ⊢; rw [Finset.mem_filter] at hb ⊢
      exact ⟨Finset.mem_univ _, hb.2⟩
    rcases mem_supp_Y_pmf hk hb' with hby0 | ⟨hby_pos, hby_lt, _, s, z, hs_lt, hz_dvd, hz_odd, hby_eq⟩
    · -- b = 0, so S_a already works!
      have hb0 : b.val = 0 := by
        have hbe : b = e (e.symm b) := (Equiv.apply_symm_apply e b).symm
        rw [hbe, mulModEquiv_apply, hby0, mul_zero, Nat.zero_mod]
      refine ⟨S_a, le_trans hSa_card (by simp), ?_, ?_⟩
      · intro d hd
        rcases hSa_prop d hd with ⟨h1, h2, h3, h4, q', hq'm, hq'd, hq'u⟩
        exact ⟨h1, h2, h3, h4, q', List.mem_cons_of_mem q hq'm, hq'd, hq'u⟩
      · rw [← hab, hb0, add_zero, Nat.mod_eq_of_lt a.isLt] at *
        exact hSa_sum
    · -- Nonzero divisor d_new = q * (e.symm b).val = q * 2^s * z
      let d_new := q * (e.symm b).val
      have hd_pos : 0 < d_new := Nat.mul_pos hq_info.1.pos hby_pos
      have hd_lt : d_new < Q_max * 2 ^ k := by
        calc d_new = q * (e.symm b).val := rfl
          _ ≤ Q_max * (e.symm b).val := Nat.mul_le_mul_right _ hq_info.2.2
          _ < Q_max * 2 ^ k := Nat.mul_lt_mul_of_pos_left hby_lt (by omega)
      have hd_dvd : d_new ∣ 2 ^ k * oddPrimorial Q_max := by
        -- d_new = 2^s * (q * z), with 2^s ∣ 2^k, q ∣ oddPrimorial Q_max, z ∣ oddPrimorial ((k+1)/4), coprime(q, z)
        have hq_ge3 : 3 ≤ q := by
          have := hq_info.1.two_le
          have hq_odd := htags q (List.mem_cons_self ..)
          have hne2 : q ≠ 2 := by intro h; subst h; exact (Nat.not_odd_iff_even.mpr even_two) hq_odd
          omega
        have hq_dvd_Q : q ∣ oddPrimorial Q_max := by
          unfold oddPrimorial
          exact Finset.dvd_prod_of_mem _ (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hq_info.1, hq_ge3⟩)
        have hz_dvd_Q : z ∣ oddPrimorial Q_max := by
          refine dvd_trans hz_dvd ?_
          unfold oddPrimorial
          apply Finset.prod_dvd_prod_of_subset
          intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact ⟨by omega, hp.2⟩
        have hq_ndvd_z : ¬ (q ∣ z) := by
          intro hqz
          have hq_dvd_P : q ∣ primorial ((k + 1) / 4) :=
            dvd_trans (dvd_trans hqz hz_dvd) (oddPrimorial_dvd_primorial _)
          have hq_le : q ≤ (k + 1) / 4 := (hq_info.1.dvd_primorial_iff).mp hq_dvd_P
          omega
        have hcop_qz : Nat.Coprime q z := (hq_info.1.coprime_iff_not_dvd).mpr hq_ndvd_z
        have hqz_dvd : q * z ∣ oddPrimorial Q_max := hcop_qz.mul_dvd_of_dvd_of_dvd hq_dvd_Q hz_dvd_Q
        have h2s_dvd : 2 ^ s ∣ 2 ^ k := Nat.pow_dvd_pow 2 hs_lt.le
        have hrew : d_new = 2 ^ s * (q * z) := by dsimp [d_new]; rw [hby_eq]; ring
        rw [hrew]
        exact Nat.mul_dvd_mul h2s_dvd hqz_dvd
      have hd_ndvd_2k : ¬ (2 ^ k ∣ d_new) := by
        intro h2k
        have hrew : d_new = 2 ^ s * (q * z) := by dsimp [d_new]; rw [hby_eq]; ring
        rw [hrew] at h2k
        have h2k_eq : 2 ^ k = 2 ^ s * 2 ^ (k - s) := by rw [← pow_add, Nat.add_sub_of_le hs_lt.le]
        rw [h2k_eq] at h2k
        have h2ks_dvd : 2 ^ (k - s) ∣ q * z := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos s)).mp h2k
        have h2_dvd : 2 ∣ q * z := dvd_trans (dvd_pow_self 2 (by omega)) h2ks_dvd
        have hqz_odd : Odd (q * z) := (htags q (List.mem_cons_self ..)).mul hz_odd
        exact (Nat.not_even_iff_odd.mpr hqz_odd) (even_iff_two_dvd.mpr h2_dvd)
      have hd_uniq : ∀ q' : ℕ, q'.Prime → 3 ≤ q' → (k + 1) / 4 < q' → q' ∣ d_new → q' = q := by
        intro q' hq'_p hq'_ge3 hq'_gt hq'_dvd
        have hrew : d_new = q * (2 ^ s * z) := by dsimp [d_new]; rw [hby_eq]
        rw [hrew] at hq'_dvd
        rcases hq'_p.dvd_mul.mp hq'_dvd with h1 | h2
        · exact (Nat.prime_dvd_prime_iff_eq hq'_p hq_info.1).mp h1
        · rcases hq'_p.dvd_mul.mp h2 with h2a | h2b
          · have hq'_eq2 : q' = 2 := (Nat.prime_dvd_prime_iff_eq hq'_p Nat.prime_two).mp (hq'_p.dvd_of_dvd_pow h2a)
            omega
          · have hq'_P : q' ∣ primorial ((k + 1) / 4) :=
              dvd_trans (dvd_trans h2b hz_dvd) (oddPrimorial_dvd_primorial _)
            have hq'_le : q' ≤ (k + 1) / 4 := (hq'_p.dvd_primorial_iff).mp hq'_P
            omega
      have hd_notMem : d_new ∉ S_a := by
        intro hmem
        rcases hSa_prop d_new hmem with ⟨_, _, _, _, q', hq'm, _, hq'u⟩
        have hq_ge3 : 3 ≤ q := by
          have := hq_info.1.two_le
          have hq_odd := htags q (List.mem_cons_self ..)
          have hne2 : q ≠ 2 := by intro h; subst h; exact (Nat.not_odd_iff_even.mpr even_two) hq_odd
          omega
        have hqq' : q = q' := hq'u q hq_info.1 hq_ge3 hq_info.2.1 (Nat.dvd_mul_right q _)
        subst hqq'
        exact hnodup.1 hq'm
      refine ⟨insert d_new S_a, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hd_notMem]; simp only [List.length_cons]; omega
      · intro d hd
        rw [Finset.mem_insert] at hd
        rcases hd with rfl | hd_old
        · exact ⟨hd_pos, hd_dvd, hd_ndvd_2k, hd_lt, q, List.mem_cons_self .., Nat.dvd_mul_right q _, hd_uniq⟩
        · rcases hSa_prop d hd_old with ⟨h1, h2, h3, h4, q', hq'm, hq'd, hq'u⟩
          exact ⟨h1, h2, h3, h4, q', List.mem_cons_of_mem q hq'm, hq'd, hq'u⟩
      · rw [Finset.sum_insert hd_notMem, id_eq]
        have hb_val : b.val = d_new % 2 ^ k := by
          have hbe : b = e (e.symm b) := (Equiv.apply_symm_apply e b).symm
          rw [hbe, mulModEquiv_apply]
        rw [Nat.add_mod, ← hb_val, hSa_sum, add_comm, hab]


/-- Pigeonhole sumset covering on `Fin N`: if `N < A.card + B.card`, then `A + B = Fin N`. -/
lemma pigeonhole_finset_cover {N : ℕ} (hN : 0 < N) (A B : Finset (Fin N))
    (hgt : N < A.card + B.card) (x : Fin N) :
    ∃ a ∈ A, ∃ b ∈ B, (a.val + b.val) % N = x.val := by
  let f : Fin N → Fin N := fun b => subModFin hN x b
  have hf_inj : Function.Injective f := by
    intro b1 b2 heq
    have := congrArg f heq
    simpa [f, subModFin_involutive] using this
  let B' := B.image f
  have hB'_card : B'.card = B.card := Finset.card_image_of_injective B hf_inj
  have hnot_disj : ¬ Disjoint A B' := by
    intro hdisj
    have hcard : (A ∪ B').card = A.card + B'.card := Finset.card_union_of_disjoint hdisj
    have hle : (A ∪ B').card ≤ N := by
      simpa using Finset.card_le_univ (A ∪ B')
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨a, haA, haB'⟩
  rw [Finset.mem_image] at haB'
  rcases haB' with ⟨b, hbB, hfb⟩
  refine ⟨a, haA, b, hbB, ?_⟩
  rw [← hfb, add_comm]
  exact add_subModFin_mod hN x b

/-- Lemma 3 (Parametric Mod-2^k Covering with `O((log k)^4)` Strictly Distinct Divisors). -/
theorem mod_two_pow_covering :
    ∃ C_cov : ℝ, 0 < C_cov ∧
      ∀ (k Q_max : ℕ), 2 ≤ k → 3 ≤ Q_max →
        let R := Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4)
        2 * R ≤ oddPrimeCounting Q_max - oddPrimeCounting ((k + 1) / 4) →
        ∀ a : ℕ, ∃ S : Finset ℕ,
          S.card ≤ 2 * R ∧
          (∀ d ∈ S, 0 < d ∧ d ∣ 2 ^ k * oddPrimorial Q_max ∧ ¬ (2 ^ k ∣ d) ∧ d < Q_max * 2 ^ k) ∧
          S.sum id % 2 ^ k = a % 2 ^ k := by
  rcases prefix_entropy_rate_lower with ⟨c1, hc1, hpref⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Choose C_cov = 24 / (c1 * log 2)^2 so that α * R ≥ log (2 * k) for all k ≥ 2
  refine ⟨24 / (c1 * Real.log 2) ^ 2, by positivity, ?_⟩
  intro k Q_max hk hQmax R hprimes_cnt a
  have hlogk_pos : 0 < Real.log ((k : ℝ) + 2) :=
    Real.log_pos (by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk])
  have hlogk_ge1 : (1 : ℝ) ≤ Real.log ((k : ℝ) + 2) := by
    have h4 : (4 : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ k + 2)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hgt := Real.log_two_gt_d9
    linarith [Real.log_le_log (by norm_num) h4]
  -- Extract 2 * R distinct odd primes in ((k+1)/4, Q_max]
  let P_pool : Finset ℕ :=
    (Finset.range (Q_max + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ (k + 1) / 4 < p)
  have hpool_card : 2 * R ≤ P_pool.card := by
    have hsub : (Finset.range ((k + 1) / 4 + 1)).filter (fun p => p.Prime ∧ 3 ≤ p) ⊆
        (Finset.range (Q_max + 1)).filter (fun p => p.Prime ∧ 3 ≤ p) := by
      by_cases hle : (k + 1) / 4 ≤ Q_max
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩
      · -- If (k+1)/4 > Q_max then oddPrimeCounting Q_max ≤ oddPrimeCounting ((k+1)/4), so 2*R = 0, impossible!
        exfalso
        have hmono : oddPrimeCounting Q_max ≤ oddPrimeCounting ((k + 1) / 4) := by
          unfold oddPrimeCounting
          apply Finset.card_le_card
          intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩
        have hR_pos : 0 < R := by
          dsimp [R]; exact Nat.ceil_pos.mpr (by positivity)
        omega
    have hsdiff : P_pool =
        ((Finset.range (Q_max + 1)).filter (fun p => p.Prime ∧ 3 ≤ p)) \
        ((Finset.range ((k + 1) / 4 + 1)).filter (fun p => p.Prime ∧ 3 ≤ p)) := by
      ext p
      simp only [P_pool, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, fun h => by omega⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        have hgt : (k + 1) / 4 < p := by by_contra hle; exact h4 ⟨by omega, h2, h3⟩
        exact ⟨h1, h2, h3, hgt⟩
    rw [hsdiff, Finset.card_sdiff_of_subset hsub]
    exact hprimes_cnt
  -- Convert P_pool to a list of length ≥ 2 * R with Nodup, take first R and next R
  let L_all : List ℕ := P_pool.toList
  have hL_nodup : L_all.Nodup := Finset.nodup_toList P_pool
  have hL_len : 2 * R ≤ L_all.length := by simpa [L_all] using hpool_card
  let tags1 : List ℕ := L_all.take R
  let tags2 : List ℕ := (L_all.drop R).take R
  have hlen1 : tags1.length = R := by simp [tags1, Nat.min_eq_left (by omega : R ≤ L_all.length)]
  have hlen2 : tags2.length = R := by
    simp [tags2, List.length_take, List.length_drop]; omega
  have hnodup1 : tags1.Nodup := hL_nodup.take
  have hnodup2 : tags2.Nodup := hL_nodup.drop.take
  have hdisj_tags : ∀ q ∈ tags1, q ∉ tags2 := by
    intro q hq1 hq2
    have hsplit : L_all = tags1 ++ L_all.drop R := (List.take_append_drop R L_all).symm
    have hnd := hL_nodup
    rw [hsplit, List.nodup_append] at hnd
    exact hnd.2.2 q hq1 q (List.mem_of_mem_take hq2) rfl
  have hmem_pool : ∀ q ∈ L_all, q.Prime ∧ 3 ≤ q ∧ (k + 1) / 4 < q ∧ q ≤ Q_max := by
    intro q hq
    have hm : q ∈ P_pool := Finset.mem_toList.mp hq
    simp only [P_pool, Finset.mem_filter, Finset.mem_range] at hm
    exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2, by omega⟩
  have hprimes1 : ∀ q ∈ tags1, q.Prime ∧ (k + 1) / 4 < q ∧ q ≤ Q_max := fun q hq => by
    rcases hmem_pool q (List.mem_of_mem_take hq) with ⟨h1, _, h3, h4⟩; exact ⟨h1, h3, h4⟩
  have hprimes2 : ∀ q ∈ tags2, q.Prime ∧ (k + 1) / 4 < q ∧ q ≤ Q_max := fun q hq => by
    rcases hmem_pool q (List.mem_of_mem_drop (List.mem_of_mem_take hq)) with ⟨h1, _, h3, h4⟩; exact ⟨h1, h3, h4⟩
  have hodd1 : ∀ q ∈ tags1, Odd q := fun q hq => by
    rcases hmem_pool q (List.mem_of_mem_take hq) with ⟨h1, h2, _, _⟩
    exact h1.odd_of_ne_two (by omega)
  have hodd2 : ∀ q ∈ tags2, Odd q := fun q hq => by
    rcases hmem_pool q (List.mem_of_mem_drop (List.mem_of_mem_take hq)) with ⟨h1, h2, _, _⟩
    exact h1.odd_of_ne_two (by omega)
  -- Show α * R ≥ log (2 * k), so both suppFin (iterConv tags1) and suppFin (iterConv tags2) have card > 2^(k-1)
  set g : ℝ := (c1 * Real.log 2) / Real.log ((k : ℝ) + 2)
  set α : ℝ := 2 * g ^ 2 / (4 * (numScales k : ℝ))
  have hL_bound : (numScales k : ℝ) ≤ 3 * Real.log ((k : ℝ) + 2) := by
    unfold numScales
    have hpow_le : (2 : ℝ) ^ Nat.log2 ((k + 1) / 2) ≤ (k : ℝ) + 2 := by
      have h1 : 2 ^ Nat.log2 ((k + 1) / 2) ≤ (k + 1) / 2 := (Nat.le_log2 (by omega)).mp (le_refl _)
      have h2 : (k + 1) / 2 ≤ k + 2 := by omega
      exact_mod_cast le_trans h1 h2
    have hlog_nat : (Nat.log2 ((k + 1) / 2) : ℝ) * Real.log 2 ≤ Real.log ((k : ℝ) + 2) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow_le
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnat_le : (Nat.log2 ((k + 1) / 2) : ℝ) ≤ 2 * Real.log ((k : ℝ) + 2) := by nlinarith
    push_cast
    linarith
  have hlog2k_le : Real.log (2 * (k : ℝ)) ≤ 2 * Real.log ((k : ℝ) + 2) := by
    have h1 : 2 * (k : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
    calc Real.log (2 * (k : ℝ)) ≤ Real.log (((k : ℝ) + 2) ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log ((k : ℝ) + 2) := by rw [Real.log_pow]; ring
  have hαR_ge : Real.log (2 * (k : ℝ)) ≤ α * (R : ℝ) := by
    have hR_ge : 24 / (c1 * Real.log 2) ^ 2 * (Real.log ((k : ℝ) + 2)) ^ 4 ≤ (R : ℝ) :=
      Nat.le_ceil _
    have hL_pos : (0 : ℝ) < (numScales k : ℝ) := by unfold numScales; positivity
    have hα_lb : (c1 * Real.log 2) ^ 2 / (6 * (Real.log ((k : ℝ) + 2)) ^ 3) ≤ α := by
      dsimp [α, g]
      rw [div_pow, mul_div_assoc', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hfac_pos : 0 < (c1 * Real.log 2) ^ 2 * (Real.log ((k : ℝ) + 2)) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left (show 4 * (numScales k : ℝ) ≤ 12 * Real.log ((k : ℝ) + 2) by linarith) hfac_pos.le
      linarith
    have hprod_lb : 4 * Real.log ((k : ℝ) + 2) ≤ α * (R : ℝ) := by
      have h1 := mul_le_mul hα_lb hR_ge (by positivity) (by positivity)
      refine le_trans ?_ h1
      have hc12_ne : (c1 * Real.log 2) ^ 2 ≠ 0 := by positivity
      field_simp [hc12_ne, hlogk_pos.ne']
      linarith
    linarith
  -- Deduce card > 2^(k-1) for any tags of length R
  have hcard_gt : ∀ (tags : List ℕ) (htags : ∀ q ∈ tags, Odd q), tags.length = R →
      2 ^ (k - 1) < (suppFin (iterConv hk tags htags)).card := by
    intro tags htags hlen
    have hdef := iterConv_deficit_le hk c1 hc1 hpref tags htags
    rw [hlen] at hdef
    have hexp_le : Real.exp (-α * (R : ℝ)) ≤ 1 / (2 * (k : ℝ)) := by
      have h1 : -α * (R : ℝ) ≤ -Real.log (2 * (k : ℝ)) := by linarith
      calc Real.exp (-α * (R : ℝ)) ≤ Real.exp (-Real.log (2 * (k : ℝ))) := Real.exp_le_exp.mpr h1
        _ = (Real.exp (Real.log (2 * (k : ℝ))))⁻¹ := Real.exp_neg _
        _ = 1 / (2 * (k : ℝ)) := by rw [Real.exp_log (by positivity), one_div]
    have hdef_lt : (k : ℝ) * Real.log 2 - Hnat (iterConv hk tags htags) < Real.log 2 := by
      have h1 : Real.exp (-α * (R : ℝ)) * ((k : ℝ) * Real.log 2) ≤ (1 / (2 * (k : ℝ))) * ((k : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_right hexp_le (by positivity)
      have h2 : (1 / (2 * (k : ℝ))) * ((k : ℝ) * Real.log 2) = Real.log 2 / 2 := by
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        field_simp [hk_ne]
      linarith
    have hH_gt : Real.log ((2 ^ (k - 1) : ℕ) : ℝ) < Hnat (iterConv hk tags htags) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      linarith
    have hlog_lt : Real.log ((2 ^ (k - 1) : ℕ) : ℝ) < Real.log ((suppFin (iterConv hk tags htags)).card : ℝ) :=
      lt_of_lt_of_le hH_gt (Hnat_le_log_supp _)
    have hcard_pos : (0 : ℝ) < ((suppFin (iterConv hk tags htags)).card : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : (suppFin (iterConv hk tags htags)).card = 0 := by
        have : ((suppFin (iterConv hk tags htags)).card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
        exact_mod_cast this
      rw [h0, Nat.cast_zero, Real.log_zero] at hlog_lt
      have : 0 ≤ Real.log ((2 ^ (k - 1) : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
      linarith
    have hreal_lt : ((2 ^ (k - 1) : ℕ) : ℝ) < ((suppFin (iterConv hk tags htags)).card : ℝ) := by
      by_contra hle; push Not at hle
      exact (not_lt_of_ge (Real.log_le_log hcard_pos hle)) hlog_lt
    exact_mod_cast hreal_lt
  have hcard1 := hcard_gt tags1 hodd1 hlen1
  have hcard2 := hcard_gt tags2 hodd2 hlen2
  have hsum_gt : 2 ^ k < (suppFin (iterConv hk tags1 hodd1)).card + (suppFin (iterConv hk tags2 hodd2)).card := by
    have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_two]
    omega
  -- Pigeonhole covering for target a % 2^k
  let target : Fin (2 ^ k) := ⟨a % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  rcases pigeonhole_finset_cover (Nat.two_pow_pos k) _ _ hsum_gt target with ⟨x, hx, y, hy, hxy⟩
  rcases iterConv_supp_representable hk tags1 hnodup1 hprimes1 hodd1 x hx with ⟨S1, hS1_card, hS1_prop, hS1_sum⟩
  rcases iterConv_supp_representable hk tags2 hnodup2 hprimes2 hodd2 y hy with ⟨S2, hS2_card, hS2_prop, hS2_sum⟩
  have hdisj_S : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rcases hS1_prop d hd1 with ⟨_, _, _, _, q1, hq1m, hq1d, hq1u⟩
    rcases hS2_prop d hd2 with ⟨_, _, _, _, q2, hq2m, hq2d, _⟩
    rcases hmem_pool q2 (List.mem_of_mem_drop (List.mem_of_mem_take hq2m)) with ⟨hq2p, hq2_3, hq2_gt, _⟩
    have heq : q2 = q1 := hq1u q2 hq2p hq2_3 hq2_gt hq2d
    subst heq
    exact hdisj_tags q2 hq1m hq2m
  refine ⟨S1 ∪ S2, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj_S]; omega
  · intro d hd
    rw [Finset.mem_union] at hd
    rcases hd with hd1 | hd2
    · rcases hS1_prop d hd1 with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩
    · rcases hS2_prop d hd2 with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩
  · rw [Finset.sum_union hdisj_S, Nat.add_mod, hS1_sum, hS2_sum, hxy]

end Erdos18

end

section

-- vinnor: MainTheorem.lean
/-!
# Erdos18/MainTheorem.lean (Layer 4 — Lemma 4, Stages 1–2, and `erdos18_alpha5`)

Proves the unconditional upper bound `h(n!) = O((log n)^5)`:
```lean
theorem erdos18_alpha5 :
  ∃ C : ℝ, ∀ n : ℕ, n ≥ 2 → ∀ t : ℕ, 1 ≤ t → t ≤ n.factorial →
    ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ n.factorial ∧ 0 < d) ∧
      S.sum id = t ∧ (S.card : ℝ) ≤ C * (Real.log n) ^ 5
```
-/

namespace Erdos18

open Finset Nat Real

/-! ## Part 1: Elementary Binary Representation & Practical-Number Base Cases -/

/-- Binary expansion of `r < 2^B` as a `Finset ℕ` of at most `B` distinct powers of `2`. -/
lemma binary_rep {B r : ℕ} (hr : r < 2 ^ B) :
    ∃ S : Finset ℕ, S.card ≤ B ∧ (∀ d ∈ S, 0 < d ∧ d ∣ 2 ^ B ∧ d < 2 ^ B) ∧ S.sum id = r := by
  induction B generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ B ih =>
    have hq_lt : r / 2 < 2 ^ B := by
      have : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ, mul_comm]
      omega
    rcases ih hq_lt with ⟨S', hcard', hprop', hsum'⟩
    let S2 := S'.image (2 * ·)
    have hcard2 : S2.card = S'.card :=
      Finset.card_image_of_injective S' (fun a b h => by omega)
    have hsum2 : S2.sum id = 2 * (r / 2) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      simp only [id_eq]
      rw [← Finset.mul_sum]
      exact congrArg (2 * ·) hsum'
    have h1_notMem : 1 ∉ S2 := by
      intro hmem
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨a, ha, ha1⟩
      omega
    have hprop2 : ∀ d ∈ S2, 0 < d ∧ d ∣ 2 ^ (B + 1) ∧ d < 2 ^ (B + 1) := by
      intro d hd
      rw [Finset.mem_image] at hd
      rcases hd with ⟨a, ha, rfl⟩
      rcases hprop' a ha with ⟨h1, h2, h3⟩
      refine ⟨by omega, ?_, ?_⟩
      · rw [pow_succ, mul_comm (2 ^ B) 2]; exact Nat.mul_dvd_mul_left 2 h2
      · rw [pow_succ, mul_comm]; omega
    by_cases hodd : r % 2 = 0
    · refine ⟨S2, by omega, hprop2, by omega⟩
    · refine ⟨insert 1 S2, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem h1_notMem]; omega
      · intro d hd
        rw [Finset.mem_insert] at hd
        rcases hd with rfl | hd2
        · refine ⟨by omega, one_dvd _, ?_⟩
          have : 1 ≤ 2 ^ B := Nat.one_le_two_pow
          rw [pow_succ]; omega
        · exact hprop2 d hd2
      · rw [Finset.sum_insert h1_notMem, id_eq, hsum2]; omega

/-- Stewart-Sierpiński practical-number step: if `M` can represent every `x < M`, and `p ≤ M`,
    then `M * p` can represent every `x < M * p`. -/
lemma practical_mul_step {M p : ℕ} (hp : 1 ≤ p) (hpM : p ≤ M)
    (hM : ∀ x < M, ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ∣ M) ∧ S.sum id = x) :
    ∀ x < M * p, ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ∣ M * p) ∧ S.sum id = x := by
  intro x hx
  have hr_lt : x % p < M := lt_of_lt_of_le (Nat.mod_lt x (by omega)) hpM
  have hq_lt : x / p < M := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  rcases hM (x % p) hr_lt with ⟨Sr, hSr_prop, hSr_sum⟩
  rcases hM (x / p) hq_lt with ⟨Sq, hSq_prop, hSq_sum⟩
  let Sq' := Sq.image (p * ·)
  have hdisj : Disjoint Sr Sq' := by
    rw [Finset.disjoint_left]
    intro d hdr hdq
    rw [Finset.mem_image] at hdq
    rcases hdq with ⟨a, ha, rfl⟩
    have ha_pos : 0 < a := (hSq_prop a ha).1
    have hd_le : p * a ≤ x % p := by
      rw [← hSr_sum]
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hdr
    have hmod_lt : x % p < p := Nat.mod_lt x (by omega)
    have hp_le : p ≤ p * a := Nat.le_mul_of_pos_right p ha_pos
    omega
  refine ⟨Sr ∪ Sq', ?_, ?_⟩
  · intro d hd
    rw [Finset.mem_union] at hd
    rcases hd with hdr | hdq
    · rcases hSr_prop d hdr with ⟨h1, h2⟩
      exact ⟨h1, dvd_mul_of_dvd_left h2 p⟩
    · rw [Finset.mem_image] at hdq
      rcases hdq with ⟨a, ha, rfl⟩
      rcases hSq_prop a ha with ⟨h1, h2⟩
      exact ⟨Nat.mul_pos (by omega) h1, by rw [mul_comm p a]; exact Nat.mul_dvd_mul_right h2 p⟩
  · rw [Finset.sum_union hdisj, hSr_sum,
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
    simp only [id_eq]
    rw [← Finset.mul_sum]
    have hsum_q : Sq.sum (fun a => a) = x / p := hSq_sum
    rw [hsum_q]
    have hdiv := Nat.div_add_mod x p
    omega

/-- Every `M(E) = 2^E * oddPrimorial (E / 4)` is practical for `E ≥ 1`. -/
lemma practical_M_tail (E : ℕ) (hE : 1 ≤ E) :
    ∀ x < 2 ^ E * oddPrimorial (E / 4),
      ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ∣ 2 ^ E * oddPrimorial (E / 4)) ∧ S.sum id = x := by
  have hbase : ∀ x < 2 ^ E, ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ∣ 2 ^ E) ∧ S.sum id = x := fun x hx => by
    rcases binary_rep hx with ⟨S, _, hprop, hsum⟩
    exact ⟨S, fun d hd => ⟨(hprop d hd).1, (hprop d hd).2.1⟩, hsum⟩
  have hind : ∀ (P : Finset ℕ), (∀ p ∈ P, 1 ≤ p ∧ p ≤ 2 ^ E) →
      ∀ x < 2 ^ E * ∏ p ∈ P, p,
        ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ∣ 2 ^ E * ∏ p ∈ P, p) ∧ S.sum id = x := by
    intro P
    induction P using Finset.induction_on with
    | empty => intro _; simpa using hbase
    | @insert p s hp ih =>
      intro hP
      have hp_b := hP p (Finset.mem_insert_self p s)
      have hs_b : ∀ q ∈ s, 1 ≤ q ∧ q ≤ 2 ^ E := fun q hq => hP q (Finset.mem_insert_of_mem hq)
      have hprod_pos : 1 ≤ ∏ q ∈ s, q := Finset.one_le_prod fun q hq => (hs_b q hq).1
      have hp_le_M : p ≤ 2 ^ E * ∏ q ∈ s, q := le_trans hp_b.2 (Nat.le_mul_of_pos_right _ hprod_pos)
      have hrew : 2 ^ E * ∏ q ∈ insert p s, q = (2 ^ E * ∏ q ∈ s, q) * p := by
        rw [Finset.prod_insert hp]; ring
      rw [hrew]
      exact practical_mul_step hp_b.1 hp_le_M (ih hs_b)
  unfold oddPrimorial
  apply hind
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  have hE_lt : E < 2 ^ E := Nat.lt_two_pow_self
  omega

/-- Every factorial `n!` is practical for `n ≥ 1`. -/
lemma practical_factorial (n : ℕ) (hn : 1 ≤ n) :
    ∀ x < n.factorial, ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ∣ n.factorial) ∧ S.sum id = x := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro x hx
      have hx0 : x = 0 := by simp at hx; omega
      subst hx0; exact ⟨∅, by simp, by simp⟩
    | succ k =>
      cases k with
      | zero =>
        intro x hx
        have hx_lt : x < 2 := by simpa using hx
        interval_cases x
        · exact ⟨∅, by simp, by simp⟩
        · exact ⟨{1}, by simp, by simp⟩
      | succ k' =>
        cases k' with
        | zero =>
          intro x hx
          have hx_lt : x < 6 := by simpa [Nat.factorial] using hx
          interval_cases x
          · exact ⟨∅, by simp, by simp⟩
          · exact ⟨{1}, by simp, by simp⟩
          · exact ⟨{2}, by decide, by decide⟩
          · exact ⟨{3}, by decide, by decide⟩
          · exact ⟨{1, 3}, by decide, by decide⟩
          · exact ⟨{2, 3}, by decide, by decide⟩
        | succ k'' =>
          have hle' : k'' + 4 ≤ (k'' + 3).factorial := by
            have hfac2 : 2 ≤ (k'' + 2).factorial :=
              le_trans (by norm_num : 2 ≤ Nat.factorial 2) (Nat.factorial_le (by omega))
            have hmul : (k'' + 3) * 2 ≤ (k'' + 3) * (k'' + 2).factorial := Nat.mul_le_mul_left _ hfac2
            have hrew : (k'' + 3) * (k'' + 2).factorial = (k'' + 3).factorial := rfl
            omega
          intro x hx
          have hrew_fac : (k'' + 4).factorial = (k'' + 3).factorial * (k'' + 4) := by
            rw [Nat.factorial_succ, mul_comm]
          rw [hrew_fac] at hx ⊢
          exact practical_mul_step (by omega) hle' (ih (by omega)) x hx

/-! ## Part 2: Elementary Asymptotic Threshold Helpers (Zero Limits, Pure Algebra) -/

/-- Helper: `m^7 ≤ 2^m` for all `m ≥ 128` (elementary induction). -/
lemma pow_seven_le_two_pow {m : ℕ} (hm : 128 ≤ m) : m ^ 7 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (m + 1) ^ 7 ≤ 2 * m ^ 7 := by
      have h1 : (m + 1) ^ 7 = m ^ 7 + 7 * m ^ 6 + 21 * m ^ 5 + 35 * m ^ 4 + 35 * m ^ 3 + 21 * m ^ 2 + 7 * m + 1 := by ring
      rw [h1]
      have hm1 : 1 ≤ m := by omega
      have hm2 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
      have hm3 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm1 (by omega)
      have hm4 : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by omega)
      have hm5 : m ^ 4 ≤ m ^ 5 := Nat.pow_le_pow_right hm1 (by omega)
      have hm6 : m ^ 5 ≤ m ^ 6 := Nat.pow_le_pow_right hm1 (by omega)
      have h7 : 127 * m ^ 6 ≤ m ^ 7 := by
        calc 127 * m ^ 6 ≤ m * m ^ 6 := Nat.mul_le_mul_right (m ^ 6) (by omega)
          _ = m ^ 7 := by ring
      omega
    calc (m + 1) ^ 7 ≤ 2 * m ^ 7 := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]

/-- Helper: for `x ≥ 1`, `Real.log x ≤ 8 * √(√(√x))`. -/
lemma log_le_eight_eighth_root {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 8 * Real.sqrt (Real.sqrt (Real.sqrt x)) := by
  set u := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
  have hu8 : u ^ 8 = x := by
    have h1 : u ^ 2 = Real.sqrt (Real.sqrt x) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h3 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (by linarith)
    calc u ^ 8 = ((u ^ 2) ^ 2) ^ 2 := by ring
      _ = x := by rw [h1, h2, h3]
  have hlog : Real.log x = 8 * Real.log u := by rw [← hu8, Real.log_pow]; ring
  have hle : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  linarith

/-- Threshold 1: For any `C_cov > 0`, there exists `k0 ≥ 16` such that for all `k ≥ k0`,
    `2 * Nat.ceil (C_cov * (log (k + 2))^4) ≤ oddPrimeCounting (k / 2) - oddPrimeCounting ((k + 1) / 4)`. -/
lemma exists_bertrand_exceeds_R (C_cov : ℝ) (hC : 0 < C_cov) :
    ∃ k0 : ℕ, 16 ≤ k0 ∧ ∀ k : ℕ, k0 ≤ k →
      2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) ≤
        oddPrimeCounting (k / 2) - oddPrimeCounting ((k + 1) / 4) := by
  rcases bertrand_quantitative with ⟨cB, hcB, x0, hbert⟩
  set M : ℕ := Nat.ceil ((24 * C_cov + 32) * (8 : ℝ) ^ 5 / cB) + 10
  refine ⟨max (4 * x0 + 16) (M ^ 8), by omega, ?_⟩
  intro k hk
  have hx_ge : x0 ≤ k / 4 := by omega
  have hk_ge : M ^ 8 ≤ k := le_trans (le_max_right _ _) hk
  have hb := hbert (k / 4) hx_ge
  have hmono_hi : oddPrimeCounting (2 * (k / 4)) ≤ oddPrimeCounting (k / 2) := by
    unfold oddPrimeCounting
    apply Finset.card_le_card
    intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩
  have hstep_lo : oddPrimeCounting ((k + 1) / 4) ≤ oddPrimeCounting (k / 4) + 1 := by
    unfold oddPrimeCounting
    have hsub : (Finset.range ((k + 1) / 4 + 1)).filter (fun p => p.Prime ∧ 3 ≤ p) ⊆
        insert ((k + 1) / 4) ((Finset.range (k / 4 + 1)).filter (fun p => p.Prime ∧ 3 ≤ p)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert] at hp ⊢
      by_cases h : p = (k + 1) / 4
      · exact Or.inl h
      · exact Or.inr ⟨by omega, hp.2⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hreal_bound : (2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℝ) + 1 ≤
      cB * ((k / 4 : ℕ) : ℝ) / Real.log ((k / 4 : ℕ) : ℝ) := by
    set u := Real.sqrt (Real.sqrt (Real.sqrt ((k : ℝ) + 2)))
    have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [show (16 : ℝ) ≤ k by exact_mod_cast (by omega : 16 ≤ k)]
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
    have hu8 : u ^ 8 = (k : ℝ) + 2 := by
      have h1 : u ^ 2 = Real.sqrt (Real.sqrt ((k : ℝ) + 2)) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have h2 : (Real.sqrt (Real.sqrt ((k : ℝ) + 2))) ^ 2 = Real.sqrt ((k : ℝ) + 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have h3 : (Real.sqrt ((k : ℝ) + 2)) ^ 2 = (k : ℝ) + 2 := Real.sq_sqrt (by linarith)
      calc u ^ 8 = ((u ^ 2) ^ 2) ^ 2 := by ring
        _ = (k : ℝ) + 2 := by rw [h1, h2, h3]
    have hu_geM : (M : ℝ) ≤ u := by
      by_contra hlt; push Not at hlt
      have h3 : u ^ 8 < (M : ℝ) ^ 8 := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num)
      have h4 : ((M : ℝ) ^ 8) ≤ (k : ℝ) := by exact_mod_cast hk_ge
      linarith
    have hlog_le : Real.log ((k : ℝ) + 2) ≤ 8 * u := log_le_eight_eighth_root hk2_ge1
    have hlog_pos : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
    have hlog_k4_pos : 0 < Real.log ((k / 4 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k / 4))
    have hlog_k4_le : Real.log ((k / 4 : ℕ) : ℝ) ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k / 4)) (by exact_mod_cast (by omega : k / 4 ≤ k + 2))
    have hceil_le : (Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℝ) ≤
        C_cov * (Real.log ((k : ℝ) + 2)) ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((k : ℝ) + 2) := by
      have h4 : (4 : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ k + 2)
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      linarith [Real.log_le_log (by norm_num) h4, Real.log_two_gt_d9]
    have hlhs_le : ((2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℝ) + 1) * Real.log ((k / 4 : ℕ) : ℝ) ≤
        (2 * C_cov + 3) * (8 * u) ^ 5 := by
      have h1 : (2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℝ) + 1 ≤
          (2 * C_cov + 3) * (Real.log ((k : ℝ) + 2)) ^ 4 := by
        have hpow1 : (1 : ℝ) ≤ (Real.log ((k : ℝ) + 2)) ^ 4 := one_le_pow₀ hlog_ge1
        linarith [show 3 * (1 : ℝ) ≤ 3 * (Real.log ((k : ℝ) + 2)) ^ 4 by linarith]
      have h2 : ((2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℝ) + 1) * Real.log ((k / 4 : ℕ) : ℝ) ≤
          (2 * C_cov + 3) * (Real.log ((k : ℝ) + 2)) ^ 5 := by
        have hm := mul_le_mul h1 hlog_k4_le hlog_k4_pos.le (by positivity)
        linarith
      have h3 : (Real.log ((k : ℝ) + 2)) ^ 5 ≤ (8 * u) ^ 5 :=
        pow_le_pow_left₀ hlog_pos.le hlog_le 5
      exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hk4_ge : ((k : ℝ) + 2) / 8 ≤ ((k / 4 : ℕ) : ℝ) := by
      have : k ≤ 4 * (k / 4) + 3 := by omega
      have h16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 16 ≤ k)
      have hcast : (k : ℝ) ≤ 4 * ((k / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast this
      linarith
    have hM_ge : (24 * C_cov + 32) * (8 : ℝ) ^ 5 / cB ≤ (M : ℝ) := by
      have hle : (Nat.ceil ((24 * C_cov + 32) * (8 : ℝ) ^ 5 / cB) : ℝ) ≤ (M : ℝ) := by
        simp only [M]; push_cast; linarith
      exact le_trans (Nat.le_ceil _) hle
    have hu_ge1 : (1 : ℝ) ≤ u := le_trans (by exact_mod_cast (by omega : 1 ≤ M)) hu_geM
    have hu3_ge : (24 * C_cov + 32) * (8 : ℝ) ^ 5 / cB ≤ u ^ 3 := by
      have h1 : u ≤ u ^ 3 := by
        have : u ^ 1 ≤ u ^ 3 := pow_le_pow_right₀ hu_ge1 (by omega)
        simpa using this
      linarith
    have hmul_cB : (24 * C_cov + 32) * (8 : ℝ) ^ 5 ≤ cB * u ^ 3 := by
      have h := (div_le_iff₀ hcB).mp hu3_ge
      linarith
    have hu5_pos : 0 < u ^ 5 := by positivity
    have hfinal : (2 * C_cov + 3) * (8 * u) ^ 5 ≤ cB * ((k / 4 : ℕ) : ℝ) := by
      have h8u : (8 * u) ^ 5 = (8 : ℝ) ^ 5 * u ^ 5 := by ring
      rw [h8u]
      have h1 : (2 * C_cov + 3) * (8 : ℝ) ^ 5 * u ^ 5 * 8 ≤ cB * u ^ 8 := by
        have hcoef : (2 * C_cov + 3) * 8 ≤ 24 * C_cov + 32 := by linarith
        have hstep1 : (2 * C_cov + 3) * 8 * ((8 : ℝ) ^ 5 * u ^ 5) ≤ (24 * C_cov + 32) * ((8 : ℝ) ^ 5 * u ^ 5) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
        have hstep2 : (24 * C_cov + 32) * (8 : ℝ) ^ 5 * u ^ 5 ≤ cB * u ^ 3 * u ^ 5 :=
          mul_le_mul_of_nonneg_right hmul_cB hu5_pos.le
        have hpow8 : cB * u ^ 3 * u ^ 5 = cB * u ^ 8 := by ring
        linarith
      have h2 : cB * (u ^ 8 / 8) ≤ cB * ((k / 4 : ℕ) : ℝ) := by
        rw [hu8]
        exact mul_le_mul_of_nonneg_left hk4_ge hcB.le
      linarith
    rw [le_div_iff₀ hlog_k4_pos]
    exact le_trans hlhs_le hfinal
  have hreal_nat : (2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℝ) + 1 ≤
      (oddPrimeCounting (2 * (k / 4)) : ℝ) - (oddPrimeCounting (k / 4) : ℝ) :=
    le_trans hreal_bound hb
  have hnat : 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) + 1 ≤
      oddPrimeCounting (2 * (k / 4)) - oddPrimeCounting (k / 4) := by
    have hle : oddPrimeCounting (k / 4) ≤ oddPrimeCounting (2 * (k / 4)) := by
      unfold oddPrimeCounting; apply Finset.card_le_card
      intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩
    have hcast : ((2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) + 1 : ℕ) : ℝ) ≤
        ((oddPrimeCounting (2 * (k / 4)) - oddPrimeCounting (k / 4) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]; push_cast; linarith
    exact_mod_cast hcast
  omega

/-- Helper: `oddPrimorial a ∣ oddPrimorial b` whenever `a ≤ b`. -/
lemma oddPrimorial_dvd_oddPrimorial {a b : ℕ} (hab : a ≤ b) :
    oddPrimorial a ∣ oddPrimorial b := by
  unfold oddPrimorial
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

/-- Helper: `oddPrimeCounting` is monotone. -/
lemma oddPrimeCounting_mono {a b : ℕ} (hab : a ≤ b) :
    oddPrimeCounting a ≤ oddPrimeCounting b := by
  unfold oddPrimeCounting
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

/-! ## Part 3: Lemma 4 — Carry Recursion for `r < 2^B` with `2 * B ≤ E` -/

/-- Threshold 2 for Lemma 4 carry recursion. -/
lemma exists_B0_carry (C_cov : ℝ) (hC : 0 < C_cov) (k0 : ℕ) (hk0 : 16 ≤ k0) :
    ∃ B0 : ℕ, 256 ≤ B0 ∧ ∀ B : ℕ, B0 < B →
      let b := Nat.sqrt B + 1
      let k := B - b
      k0 ≤ k ∧
      b < B ∧
      (b + 2) ^ 4 ≤ (B + 2) ^ 3 ∧
      2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) * (k / 2) ≤ 2 ^ (b - 1) := by
  set M0 : ℕ := max 256 (Nat.ceil (2 * C_cov + 2) + 2)
  set B0 : ℕ := max (2 * k0 + 256) (M0 ^ 2 * 4)
  refine ⟨B0, by omega, ?_⟩
  intro B hB
  dsimp only
  set b := Nat.sqrt B + 1
  set k := B - b
  have hB_ge : B0 < B := hB
  have hsqrt_ge : 2 * M0 ≤ Nat.sqrt B := by
    have h1 : (2 * M0) ^ 2 ≤ B := by
      have : (2 * M0) ^ 2 = M0 ^ 2 * 4 := by ring
      have : M0 ^ 2 * 4 ≤ B0 := le_max_right _ _
      omega
    exact Nat.le_sqrt.mpr (by simpa [sq] using h1)
  have hb_lt_B : 2 * b ≤ B := by
    have hsq : Nat.sqrt B * Nat.sqrt B ≤ B := Nat.sqrt_le B
    have h4 : 4 ≤ Nat.sqrt B := by omega
    have hb_eq : b = Nat.sqrt B + 1 := rfl
    nlinarith
  have hk_ge_k0 : k0 ≤ k := by
    have : 2 * k0 + 256 ≤ B0 := le_max_left _ _
    omega
  have hpow43 : (b + 2) ^ 4 ≤ (B + 2) ^ 3 := by
    have hsq : Nat.sqrt B * Nat.sqrt B ≤ B := Nat.sqrt_le B
    have hs16 : 16 ≤ Nat.sqrt B := by omega
    have hb2_le : b + 2 ≤ 2 * Nat.sqrt B := by omega
    have h1 : (b + 2) ^ 4 ≤ (2 * Nat.sqrt B) ^ 4 := Nat.pow_le_pow_left hb2_le 4
    have h2 : (2 * Nat.sqrt B) ^ 4 = 16 * (Nat.sqrt B) ^ 4 := by ring
    have h3 : 16 * (Nat.sqrt B) ^ 4 ≤ (Nat.sqrt B) ^ 6 := by
      have : 16 ≤ (Nat.sqrt B) ^ 2 := by nlinarith
      calc 16 * (Nat.sqrt B) ^ 4 ≤ (Nat.sqrt B) ^ 2 * (Nat.sqrt B) ^ 4 := Nat.mul_le_mul_right _ this
        _ = (Nat.sqrt B) ^ 6 := by ring
    have h4 : (Nat.sqrt B) ^ 6 ≤ B ^ 3 := by
      have : (Nat.sqrt B) ^ 6 = (Nat.sqrt B * Nat.sqrt B) ^ 3 := by ring
      rw [this]
      exact Nat.pow_le_pow_left hsq 3
    have h5 : B ^ 3 ≤ (B + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hcarry : 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) * (k / 2) ≤ 2 ^ (b - 1) := by
    set m := Nat.sqrt B
    have hbm : b - 1 = m := by omega
    rw [hbm]
    have hlog_le : Real.log ((k : ℝ) + 2) ≤ (k : ℝ) + 2 := by
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hlog_nonneg : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((k : ℝ) + 2) := by
      have h4 : (4 : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ k + 2)
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      linarith [Real.log_le_log (by norm_num) h4, Real.log_two_gt_d9]
    have hceil_le : (Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℝ) ≤
        C_cov * (Real.log ((k : ℝ) + 2)) ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2R_le : (2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℝ) ≤
        (2 * C_cov + 2) * ((B : ℝ) + 2) ^ 4 := by
      have hpow1 : (1 : ℝ) ≤ (Real.log ((k : ℝ) + 2)) ^ 4 := one_le_pow₀ hlog_ge1
      have hpow2 : (Real.log ((k : ℝ) + 2)) ^ 4 ≤ ((B : ℝ) + 2) ^ 4 := by
        apply pow_le_pow_left₀ hlog_nonneg
        have hkB : (k : ℝ) + 2 ≤ (B : ℝ) + 2 := by exact_mod_cast (by omega : k + 2 ≤ B + 2)
        linarith
      nlinarith
    have h2R_nat : 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) ≤ M0 * (B + 2) ^ 4 := by
      have hM0_ge : 2 * C_cov + 2 ≤ (M0 : ℝ) := by
        have h1 : (Nat.ceil (2 * C_cov + 2) : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast (by omega : _ ≤ M0)
        exact le_trans (Nat.le_ceil _) h1
      have hcast : ((2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℕ) : ℝ) ≤
          ((M0 * (B + 2) ^ 4 : ℕ) : ℝ) := by
        push_cast
        have hpos : (0 : ℝ) ≤ ((B : ℝ) + 2) ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hM0_ge hpos]
      exact_mod_cast hcast
    have hB_lt : B < (m + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt B
      simpa [sq] using this
    have hm_ge : 256 ≤ m := by omega
    have hB2_le : B + 2 ≤ 2 * m ^ 2 := by nlinarith
    have hprod_le : 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) * (k / 2) ≤
        M0 * (2 * m ^ 2) ^ 5 := by
      have hk2_le : k / 2 ≤ B + 2 := by omega
      calc 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) * (k / 2)
          ≤ (M0 * (B + 2) ^ 4) * (B + 2) := Nat.mul_le_mul h2R_nat hk2_le
        _ = M0 * (B + 2) ^ 5 := by ring
        _ ≤ M0 * (2 * m ^ 2) ^ 5 := Nat.mul_le_mul_left M0 (Nat.pow_le_pow_left hB2_le 5)
    have hm2_ge : 128 ≤ m / 2 := by omega
    have hpow14 : (m / 2) ^ 14 ≤ 2 ^ m := by
      have h7 := pow_seven_le_two_pow hm2_ge
      have h14 : (m / 2) ^ 14 ≤ (2 ^ (m / 2)) ^ 2 := by
        calc (m / 2) ^ 14 = ((m / 2) ^ 7) ^ 2 := by ring
          _ ≤ (2 ^ (m / 2)) ^ 2 := Nat.pow_le_pow_left h7 2
      have h2m : (2 ^ (m / 2)) ^ 2 ≤ 2 ^ m := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans h14 h2m
    have hM0_le : M0 * (2 * m ^ 2) ^ 5 ≤ (m / 2) ^ 14 := by
      have hm_le : m ≤ 3 * (m / 2) := by omega
      have hM0_le_m2 : M0 ≤ m / 2 := by omega
      have h32 : 32 * 3 ^ 10 ≤ (m / 2) ^ 3 := by
        have : (128 : ℕ) ^ 3 ≤ (m / 2) ^ 3 := Nat.pow_le_pow_left hm2_ge 3
        have : 32 * 3 ^ 10 ≤ 128 ^ 3 := by norm_num
        omega
      calc M0 * (2 * m ^ 2) ^ 5
          = M0 * (32 * m ^ 10) := by ring
        _ ≤ (m / 2) * (32 * (3 * (m / 2)) ^ 10) :=
            Nat.mul_le_mul hM0_le_m2 (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hm_le 10))
        _ = (32 * 3 ^ 10) * (m / 2) ^ 11 := by ring
        _ ≤ (m / 2) ^ 3 * (m / 2) ^ 11 := Nat.mul_le_mul_right _ h32
        _ = (m / 2) ^ 14 := by ring
    exact le_trans hprod_le (le_trans hM0_le hpow14)
  exact ⟨hk_ge_k0, by omega, hpow43, hcarry⟩

/-- **Lemma 4 (Carry Recursion)**:
    There exists a universal constant `C4 > 0` such that for all `B, E, r : ℕ` with `2 * B ≤ E`
    and `r < 2 ^ B`, `r` is a sum of at most `C4 * (log (B + 2))^4` distinct positive divisors of
    `2 ^ E * oddPrimorial (E / 4)`. -/
theorem lemma4_carry_recursion :
    ∃ C4 : ℝ, 0 < C4 ∧ ∀ (B E r : ℕ), 2 * B ≤ E → r < 2 ^ B →
      ∃ S : Finset ℕ,
        (∀ d ∈ S, 0 < d ∧ d ∣ 2 ^ E * oddPrimorial (E / 4)) ∧
        S.sum id = r ∧
        (S.card : ℝ) ≤ C4 * (Real.log ((B : ℝ) + 2)) ^ 4 := by
  rcases mod_two_pow_covering with ⟨C_cov, hC_cov, hcov⟩
  rcases exists_bertrand_exceeds_R C_cov hC_cov with ⟨k0, hk0, hbert⟩
  rcases exists_B0_carry C_cov hC_cov k0 hk0 with ⟨B0, hB0, hcarry⟩
  set C4 : ℝ := max (5 * (B0 : ℝ)) (4 * C_cov + 4)
  have hC4_pos : 0 < C4 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C4, hC4_pos, ?_⟩
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    intro E r h2BE hr
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨∅, by simp, by simp, ?_⟩
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    by_cases hB_small : B ≤ B0
    · rcases binary_rep hr with ⟨S, hcard, hprop, hsum⟩
      refine ⟨S, ?_, hsum, ?_⟩
      · intro d hd
        rcases hprop d hd with ⟨hpos, hdvd, _⟩
        refine ⟨hpos, dvd_trans hdvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _)⟩
      · have hlog2_ge : (0.69 : ℝ) ≤ Real.log ((B : ℝ) + 2) := by
          have h2 : (2 : ℝ) ≤ (B : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ B by positivity]
          linarith [Real.log_le_log (by norm_num) h2, Real.log_two_gt_d9]
        have hpow_ge : (0.2 : ℝ) ≤ (Real.log ((B : ℝ) + 2)) ^ 4 := by
          have : (0.69 : ℝ) ^ 4 ≤ (Real.log ((B : ℝ) + 2)) ^ 4 := pow_le_pow_left₀ (by norm_num) hlog2_ge 4
          linarith [show (0.2 : ℝ) ≤ (0.69 : ℝ) ^ 4 by norm_num]
        have hcard_le : (S.card : ℝ) ≤ (B0 : ℝ) := by exact_mod_cast le_trans hcard hB_small
        have hC4_ge : 5 * (B0 : ℝ) ≤ C4 := le_max_left _ _
        nlinarith
    push Not at hB_small
    by_cases hr_small : r < 2 ^ (B - 1)
    · have hB_lt : B - 1 < B := by omega
      rcases ih (B - 1) hB_lt E r (by omega) hr_small with ⟨S, hprop, hsum, hcard⟩
      refine ⟨S, hprop, hsum, le_trans hcard ?_⟩
      apply mul_le_mul_of_nonneg_left _ hC4_pos.le
      apply pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B - 1 + 2)))
      exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : B - 1 + 2 ≤ B + 2))
    push Not at hr_small
    rcases hcarry B hB_small with ⟨hk_ge_k0, hb_lt_B, hpow43, hcarry_bound⟩
    set b := Nat.sqrt B + 1
    set k := B - b
    have hk_ge2 : 2 ≤ k := by omega
    have hQ_ge3 : 3 ≤ k / 2 := by omega
    have hbert_k := hbert k hk_ge_k0
    rcases hcov k (k / 2) hk_ge2 hQ_ge3 hbert_k r with ⟨S1, hS1_card, hS1_prop, hS1_mod⟩
    have hS1_sum_le : S1.sum id ≤ 2 ^ (B - 1) := by
      have h1 : S1.sum id ≤ S1.card * ((k / 2) * 2 ^ k) := by
        calc S1.sum id ≤ ∑ _ ∈ S1, ((k / 2) * 2 ^ k) :=
              Finset.sum_le_sum fun d hd => le_of_lt (hS1_prop d hd).2.2.2
          _ = S1.card * ((k / 2) * 2 ^ k) := by simp
      have h2 : S1.card * ((k / 2) * 2 ^ k) ≤ 2 ^ (b - 1) * 2 ^ k := by
        calc S1.card * ((k / 2) * 2 ^ k)
            = (S1.card * (k / 2)) * 2 ^ k := by ring
          _ ≤ (2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) * (k / 2)) * 2 ^ k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS1_card)
          _ ≤ 2 ^ (b - 1) * 2 ^ k := Nat.mul_le_mul_right _ hcarry_bound
      have h3 : 2 ^ (b - 1) * 2 ^ k = 2 ^ (B - 1) := by
        rw [← pow_add]
        congr 1; omega
      omega
    have hS1_le_r : S1.sum id ≤ r := le_trans hS1_sum_le hr_small
    have hdvd_diff : 2 ^ k ∣ (r - S1.sum id) := by
      have h1 := Nat.div_add_mod r (2 ^ k)
      have h2 := Nat.div_add_mod (S1.sum id) (2 ^ k)
      refine ⟨r / 2 ^ k - S1.sum id / 2 ^ k, ?_⟩
      rw [Nat.mul_sub]; omega
    set r' := (r - S1.sum id) / 2 ^ k
    have hr'_eq : S1.sum id + 2 ^ k * r' = r := by
      have hmul : 2 ^ k * r' = r - S1.sum id := Nat.mul_div_cancel' hdvd_diff
      omega
    have hr'_lt : r' < 2 ^ b := by
      have h2B : 2 ^ B = 2 ^ k * 2 ^ b := by rw [← pow_add]; congr 1; omega
      have hmul_lt : 2 ^ k * r' < 2 ^ k * 2 ^ b := by omega
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    have h2b_le : 2 * b ≤ E - k := by omega
    rcases ih b hb_lt_B (E - k) r' h2b_le hr'_lt with ⟨S2, hS2_prop, hS2_sum, hS2_card⟩
    let S2' := S2.image (2 ^ k * ·)
    have hdisj : Disjoint S1 S2' := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_image] at hd2
      rcases hd2 with ⟨a, _, rfl⟩
      exact (hS1_prop (2 ^ k * a) hd1).2.2.1 (dvd_mul_right (2 ^ k) a)
    refine ⟨S1 ∪ S2', ?_, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_union] at hd
      rcases hd with hd1 | hd2
      · rcases hS1_prop d hd1 with ⟨hpos, hdvd, _, _⟩
        refine ⟨hpos, dvd_trans hdvd ?_⟩
        exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (oddPrimorial_dvd_oddPrimorial (by omega))
      · rw [Finset.mem_image] at hd2
        rcases hd2 with ⟨a, ha, rfl⟩
        rcases hS2_prop a ha with ⟨hpos, hdvd⟩
        refine ⟨Nat.mul_pos (by positivity) hpos, ?_⟩
        have hmul_dvd : 2 ^ k * a ∣ 2 ^ k * (2 ^ (E - k) * oddPrimorial ((E - k) / 4)) :=
          Nat.mul_dvd_mul_left (2 ^ k) hdvd
        have hrew : 2 ^ k * (2 ^ (E - k) * oddPrimorial ((E - k) / 4)) =
            2 ^ E * oddPrimorial ((E - k) / 4) := by
          rw [← mul_assoc, ← pow_add, show k + (E - k) = E by omega]
        rw [hrew] at hmul_dvd
        exact dvd_trans hmul_dvd (Nat.mul_dvd_mul_left (2 ^ E) (oddPrimorial_dvd_oddPrimorial (by omega)))
    · rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
      simp only [id_eq]
      rw [← Finset.mul_sum]
      have hsum2 : S2.sum (fun a => a) = r' := hS2_sum
      rw [hsum2]
      exact hr'_eq
    · have hcard_eq : (S1 ∪ S2').card = S1.card + S2.card := by
        rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective S2 (fun a c h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
      rw [hcard_eq, Nat.cast_add]
      have hlogb_le : Real.log ((b : ℝ) + 2) ≤ (3 / 4 : ℝ) * Real.log ((B : ℝ) + 2) := by
        have hcast : (((b : ℝ) + 2) ^ 4) ≤ (((B : ℝ) + 2) ^ 3) := by exact_mod_cast hpow43
        have hlog_ineq : Real.log (((b : ℝ) + 2) ^ 4) ≤ Real.log (((B : ℝ) + 2) ^ 3) :=
          Real.log_le_log (by positivity) hcast
        rw [Real.log_pow, Real.log_pow] at hlog_ineq
        push_cast at hlog_ineq
        linarith
      have hlogb_nonneg : 0 ≤ Real.log ((b : ℝ) + 2) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b + 2))
      have hlogb4 : (Real.log ((b : ℝ) + 2)) ^ 4 ≤ (1 / 2 : ℝ) * (Real.log ((B : ℝ) + 2)) ^ 4 := by
        have h1 : (Real.log ((b : ℝ) + 2)) ^ 4 ≤ ((3 / 4 : ℝ) * Real.log ((B : ℝ) + 2)) ^ 4 :=
          pow_le_pow_left₀ hlogb_nonneg hlogb_le 4
        have h2 : ((3 / 4 : ℝ) * Real.log ((B : ℝ) + 2)) ^ 4 = (81 / 256 : ℝ) * (Real.log ((B : ℝ) + 2)) ^ 4 := by ring
        have hpow_nonneg : 0 ≤ (Real.log ((B : ℝ) + 2)) ^ 4 := by positivity
        nlinarith
      have hlogB_ge1 : (1 : ℝ) ≤ Real.log ((B : ℝ) + 2) := by
        have h4 : (4 : ℝ) ≤ (B : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ B + 2)
        have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        linarith [Real.log_le_log (by norm_num) h4, Real.log_two_gt_d9]
      have hS1_le : (S1.card : ℝ) ≤ (1 / 2 : ℝ) * C4 * (Real.log ((B : ℝ) + 2)) ^ 4 := by
        have hc1 : (S1.card : ℝ) ≤ 2 * (Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℝ) := by
          exact_mod_cast hS1_card
        have hceil : (Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℝ) ≤
            C_cov * (Real.log ((k : ℝ) + 2)) ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have hlogk_le : Real.log ((k : ℝ) + 2) ≤ Real.log ((B : ℝ) + 2) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k + 2 ≤ B + 2))
        have hlogk4 : (Real.log ((k : ℝ) + 2)) ^ 4 ≤ (Real.log ((B : ℝ) + 2)) ^ 4 :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))) hlogk_le 4
        have hpow1 : (1 : ℝ) ≤ (Real.log ((B : ℝ) + 2)) ^ 4 := one_le_pow₀ hlogB_ge1
        have hC4_ge : 4 * C_cov + 4 ≤ C4 := le_max_right _ _
        nlinarith
      nlinarith

/-! ## Part 4: Stage 2 — Tail Recursion on `M(E) = 2^E * oddPrimorial (E / 4)` -/

/-- Factoring `oddPrimorial a` into `oddPrimorial b * ∏_{b < p ≤ a} p` when `2 ≤ b ≤ a`. -/
lemma oddPrimorial_eq_mul_uTop {a b : ℕ} (hb2 : 2 ≤ b) (hba : b ≤ a) :
    oddPrimorial a = oddPrimorial b * ∏ p ∈ (Finset.Ioc b a).filter Nat.Prime, p := by
  unfold oddPrimorial
  have hdisj : Disjoint ((Finset.range (b + 1)).filter (fun p => p.Prime ∧ 3 ≤ p))
      ((Finset.Ioc b a).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
    omega
  rw [← Finset.prod_union hdisj]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
  constructor
  · intro ⟨hpa, hp, hp3⟩
    by_cases hpb : p ≤ b
    · exact Or.inl ⟨by omega, hp, hp3⟩
    · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
  · rintro (⟨hpb, hp, hp3⟩ | ⟨⟨hbp, hpa⟩, hp⟩)
    · exact ⟨by omega, hp, hp3⟩
    · exact ⟨by omega, hp, by omega⟩

/-- Threshold 3 for Stage 2 tail recursion. -/
lemma exists_E0_stage2 (C_cov : ℝ) (hC : 0 < C_cov) (k0 : ℕ) (hk0 : 16 ≤ k0) :
    ∃ E0 : ℕ, 256 ≤ E0 ∧ ∀ E : ℕ, E0 < E →
      let k := 45 * E / 100
      let E_next := E - k
      k0 ≤ k ∧
      2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) * (E / 4) * 2 ^ k ≤ 2 ^ (E / 2) ∧
      Real.log ((E_next : ℝ) + 2) ≤ Real.log ((E : ℝ) + 2) - 1 / 2 := by
  set M1 : ℕ := max 128 (Nat.ceil (2 * C_cov + 2) + 2)
  set E0 : ℕ := max (3 * k0 + 256) (25 * max M1 (M1 * 26 ^ 5))
  refine ⟨E0, by omega, ?_⟩
  intro E hE
  dsimp only
  set k := 45 * E / 100
  set E_next := E - k
  have hk_ge_k0 : k0 ≤ k := by
    have : 3 * k0 + 256 ≤ E0 := le_max_left _ _
    omega
  have hcarry2 : 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) * (E / 4) * 2 ^ k ≤ 2 ^ (E / 2) := by
    set m := E / 25
    have hm_ge_M1 : M1 ≤ m := by
      have : 25 * max M1 (M1 * 26 ^ 5) ≤ E0 := le_max_right _ _
      have : M1 ≤ max M1 (M1 * 26 ^ 5) := le_max_left _ _
      omega
    have hm_ge_big : M1 * 26 ^ 5 ≤ m := by
      have : 25 * max M1 (M1 * 26 ^ 5) ≤ E0 := le_max_right _ _
      have : M1 * 26 ^ 5 ≤ max M1 (M1 * 26 ^ 5) := le_max_right _ _
      omega
    have hm_ge128 : 128 ≤ m := le_trans (le_max_left _ _) hm_ge_M1
    have hlog_le : Real.log ((k : ℝ) + 2) ≤ (k : ℝ) + 2 := by
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hlog_nonneg : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((k : ℝ) + 2) := by
      have h4 : (4 : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ k + 2)
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      linarith [Real.log_le_log (by norm_num) h4, Real.log_two_gt_d9]
    have hceil_le : (Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℝ) ≤
        C_cov * (Real.log ((k : ℝ) + 2)) ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2R_le : (2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℝ) ≤
        (2 * C_cov + 2) * ((E : ℝ) + 2) ^ 4 := by
      have hpow1 : (1 : ℝ) ≤ (Real.log ((k : ℝ) + 2)) ^ 4 := one_le_pow₀ hlog_ge1
      have hpow2 : (Real.log ((k : ℝ) + 2)) ^ 4 ≤ ((E : ℝ) + 2) ^ 4 := by
        apply pow_le_pow_left₀ hlog_nonneg
        have hkE : (k : ℝ) + 2 ≤ (E : ℝ) + 2 := by exact_mod_cast (by omega : k + 2 ≤ E + 2)
        linarith
      nlinarith
    have h2R_nat : 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) ≤ M1 * (E + 2) ^ 4 := by
      have hM1_ge : 2 * C_cov + 2 ≤ (M1 : ℝ) := by
        have h1 : (Nat.ceil (2 * C_cov + 2) : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast (by omega : _ ≤ M1)
        exact le_trans (Nat.le_ceil _) h1
      have hcast : ((2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℕ) : ℝ) ≤
          ((M1 * (E + 2) ^ 4 : ℕ) : ℝ) := by
        push_cast
        have hpos : (0 : ℝ) ≤ ((E : ℝ) + 2) ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hM1_ge hpos]
      exact_mod_cast hcast
    have hE2_le : E + 2 ≤ 26 * m := by omega
    have hprod_le : 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) * (E / 4) ≤ 2 ^ m := by
      have h1 : 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) * (E / 4) ≤ M1 * (26 * m) ^ 5 := by
        calc 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) * (E / 4)
            ≤ (M1 * (E + 2) ^ 4) * (E + 2) := Nat.mul_le_mul h2R_nat (by omega)
          _ = M1 * (E + 2) ^ 5 := by ring
          _ ≤ M1 * (26 * m) ^ 5 := Nat.mul_le_mul_left M1 (Nat.pow_le_pow_left hE2_le 5)
      have h2 : M1 * (26 * m) ^ 5 ≤ m ^ 7 := by
        have hm1 : 1 ≤ m := by omega
        calc M1 * (26 * m) ^ 5 = (M1 * 26 ^ 5) * m ^ 5 := by ring
          _ ≤ m * m ^ 5 := Nat.mul_le_mul_right _ hm_ge_big
          _ = m ^ 6 := by ring
          _ ≤ m ^ 7 := Nat.pow_le_pow_right hm1 (by omega)
      exact le_trans h1 (le_trans h2 (pow_seven_le_two_pow hm_ge128))
    have hmk_le : m + k ≤ E / 2 := by omega
    calc 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) * (E / 4) * 2 ^ k
        ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul_right _ hprod_le
      _ = 2 ^ (m + k) := (pow_add 2 m k).symm
      _ ≤ 2 ^ (E / 2) := Nat.pow_le_pow_right (by omega) hmk_le
  have hlog_drop : Real.log ((E_next : ℝ) + 2) ≤ Real.log ((E : ℝ) + 2) - 1 / 2 := by
    have hratio : (E_next : ℝ) + 2 ≤ (56 / 100 : ℝ) * ((E : ℝ) + 2) := by
      have hnat : 100 * (E_next + 2) ≤ 56 * (E + 2) := by omega
      have hcast : (100 : ℝ) * ((E_next : ℝ) + 2) ≤ 56 * ((E : ℝ) + 2) := by exact_mod_cast hnat
      linarith
    have hlog_56 : Real.log (56 / 100 : ℝ) ≤ -(1 / 2 : ℝ) := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hexp1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have hsq : ((56 / 100 : ℝ) * Real.exp (1 / 2)) ^ 2 ≤ 1 := by
        have hmul : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        calc ((56 / 100 : ℝ) * Real.exp (1 / 2)) ^ 2
            = (56 / 100 : ℝ) ^ 2 * (Real.exp (1 / 2)) ^ 2 := by ring
          _ = (56 / 100 : ℝ) ^ 2 * Real.exp 1 := by rw [hmul]
          _ ≤ (56 / 100 : ℝ) ^ 2 * 2.72 := by nlinarith
          _ ≤ 1 := by norm_num
      have hprod_le1 : (56 / 100 : ℝ) * Real.exp (1 / 2) ≤ 1 := by
        by_contra hlt; push Not at hlt
        nlinarith [Real.exp_pos (1 / 2)]
      have hexp_neg : Real.exp (-(1 / 2 : ℝ)) = (Real.exp (1 / 2))⁻¹ := Real.exp_neg (1 / 2)
      rw [hexp_neg]
      exact (le_inv_comm₀ (by norm_num) (Real.exp_pos (1 / 2))).mpr (by
        rw [inv_eq_one_div, le_div_iff₀ (by norm_num)]
        linarith)
    have h1 : Real.log ((E_next : ℝ) + 2) ≤ Real.log ((56 / 100 : ℝ) * ((E : ℝ) + 2)) :=
      Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    linarith
  exact ⟨hk_ge_k0, hcarry2, hlog_drop⟩

/-- **Stage 2 (Tail Recursion)**:
    There exists a universal constant `C5 > 0` such that for all `E ≥ 1` and
    `x < 2 ^ E * oddPrimorial (E / 4)`, `x` is a sum of at most `C5 * (log (E + 2))^5`
    distinct positive divisors of `2 ^ E * oddPrimorial (E / 4)`. -/
theorem stage2_tail_recursion :
    ∃ C5 : ℝ, 0 < C5 ∧ ∀ (E x : ℕ), 1 ≤ E → x < 2 ^ E * oddPrimorial (E / 4) →
      ∃ S : Finset ℕ,
        (∀ d ∈ S, 0 < d ∧ d ∣ 2 ^ E * oddPrimorial (E / 4)) ∧
        S.sum id = x ∧
        (S.card : ℝ) ≤ C5 * (Real.log ((E : ℝ) + 2)) ^ 5 := by
  rcases mod_two_pow_covering with ⟨C_cov, hC_cov, hcov⟩
  rcases exists_bertrand_exceeds_R C_cov hC_cov with ⟨k0, hk0, hbert⟩
  rcases lemma4_carry_recursion with ⟨C4, hC4, hlem4⟩
  rcases exists_E0_stage2 C_cov hC_cov k0 hk0 with ⟨E0, hE0, hstage2⟩
  set M_base : ℕ := 2 ^ E0 * oddPrimorial (E0 / 4) + 1
  set C5 : ℝ := max (10 * (M_base : ℝ)) (2 * (2 * C_cov + 2 + C4))
  have hC5_pos : 0 < C5 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C5, hC5_pos, ?_⟩
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro x hE1 hx
    by_cases hE_small : E ≤ E0
    · rcases practical_M_tail E hE1 x hx with ⟨S, hprop, hsum⟩
      refine ⟨S, hprop, hsum, ?_⟩
      have hsub : S ⊆ Finset.range M_base := by
        intro d hd
        rw [Finset.mem_range]
        have hd_le : d ≤ 2 ^ E * oddPrimorial (E / 4) :=
          Nat.le_of_dvd (Nat.mul_pos (by positivity) (oddPrimorial_pos _)) (hprop d hd).2
        have hM_le : 2 ^ E * oddPrimorial (E / 4) ≤ 2 ^ E0 * oddPrimorial (E0 / 4) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hE_small)
            (Nat.le_of_dvd (oddPrimorial_pos _) (oddPrimorial_dvd_oddPrimorial (by omega)))
        omega
      have hcard_le : (S.card : ℝ) ≤ (M_base : ℝ) := by
        have h1 : S.card ≤ M_base := le_trans (Finset.card_le_card hsub) (by simp)
        exact_mod_cast h1
      have hlog_ge : (0.69 : ℝ) ≤ Real.log ((E : ℝ) + 2) := by
        have h2 : (2 : ℝ) ≤ (E : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ E by positivity]
        linarith [Real.log_le_log (by norm_num) h2, Real.log_two_gt_d9]
      have hpow5_ge : (0.1 : ℝ) ≤ (Real.log ((E : ℝ) + 2)) ^ 5 := by
        have : (0.69 : ℝ) ^ 5 ≤ (Real.log ((E : ℝ) + 2)) ^ 5 := pow_le_pow_left₀ (by norm_num) hlog_ge 5
        linarith [show (0.1 : ℝ) ≤ (0.69 : ℝ) ^ 5 by norm_num]
      have hC5_ge : 10 * (M_base : ℝ) ≤ C5 := le_max_left _ _
      nlinarith
    push Not at hE_small
    by_cases hx_small : x < 2 ^ (E / 2)
    · rcases hlem4 (E / 2) E x (by omega) hx_small with ⟨S, hprop, hsum, hcard⟩
      refine ⟨S, hprop, hsum, ?_⟩
      have hlog_le : Real.log ((E / 2 : ℕ) + 2 : ℝ) ≤ Real.log ((E : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E / 2 + 2 ≤ E + 2))
      have hlog4 : (Real.log ((E / 2 : ℕ) + 2 : ℝ)) ^ 4 ≤ (Real.log ((E : ℝ) + 2)) ^ 4 :=
        pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ E / 2 + 2))) hlog_le 4
      have hlog_ge1 : (1 : ℝ) ≤ Real.log ((E : ℝ) + 2) := by
        have h4 : (4 : ℝ) ≤ (E : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ E + 2)
        have hlog4' : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        linarith [Real.log_le_log (by norm_num) h4, Real.log_two_gt_d9]
      have hpow45 : (Real.log ((E : ℝ) + 2)) ^ 4 ≤ (Real.log ((E : ℝ) + 2)) ^ 5 := by
        have : (Real.log ((E : ℝ) + 2)) ^ 4 * 1 ≤ (Real.log ((E : ℝ) + 2)) ^ 4 * Real.log ((E : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
        linarith
      have hC4_le : C4 ≤ C5 := le_trans (by linarith) (le_max_right _ _)
      calc (S.card : ℝ)
          ≤ C4 * (Real.log ((E / 2 : ℕ) + 2 : ℝ)) ^ 4 := hcard
        _ ≤ C4 * (Real.log ((E : ℝ) + 2)) ^ 4 := mul_le_mul_of_nonneg_left hlog4 hC4.le
        _ ≤ C4 * (Real.log ((E : ℝ) + 2)) ^ 5 := mul_le_mul_of_nonneg_left hpow45 hC4.le
        _ ≤ C5 * (Real.log ((E : ℝ) + 2)) ^ 5 := mul_le_mul_of_nonneg_right hC4_le (by positivity)
    push Not at hx_small
    rcases hstage2 E hE_small with ⟨hk_ge_k0, hcarry2, hlog_drop⟩
    set k := 45 * E / 100
    set E_next := E - k
    set U_top := ∏ p ∈ (Finset.Ioc (E_next / 4) (E / 4)).filter Nat.Prime, p
    have hU_pos : 0 < U_top := Finset.prod_pos fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp; omega
    have hodd_split : oddPrimorial (E / 4) = oddPrimorial (E_next / 4) * U_top :=
      oddPrimorial_eq_mul_uTop (by omega) (by omega)
    have hU_lt : U_top < 2 ^ (E_next / 2) := by
      have hdvd : U_top ∣ Nat.choose (E / 4) (E_next / 4) := uTop_dvd_choose (by omega) (by omega)
      have hch_pos : 0 < Nat.choose (E / 4) (E_next / 4) := Nat.choose_pos (by omega)
      have hU_le_ch : U_top ≤ Nat.choose (E / 4) (E_next / 4) := Nat.le_of_dvd hch_pos hdvd
      have hch_le : Nat.choose (E / 4) (E_next / 4) ≤ 2 ^ (E / 4) := by
        have hsum := Nat.sum_range_choose (E / 4)
        rw [← hsum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hpow_lt : 2 ^ (E / 4) < 2 ^ (E_next / 2) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hbert_stage2 : 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) ≤
        oddPrimeCounting (E / 4) - oddPrimeCounting ((k + 1) / 4) := by
      have hb := hbert k hk_ge_k0
      have hmono := oddPrimeCounting_mono (show k / 2 ≤ E / 4 by omega)
      omega
    rcases hcov k (E / 4) (by omega) (by omega) hbert_stage2 x with ⟨S1, hS1_card, hS1_prop, hS1_mod⟩
    have hS1_sum_le : S1.sum id ≤ 2 ^ (E / 2) := by
      have h1 : S1.sum id ≤ S1.card * ((E / 4) * 2 ^ k) := by
        calc S1.sum id ≤ ∑ _ ∈ S1, ((E / 4) * 2 ^ k) :=
              Finset.sum_le_sum fun d hd => le_of_lt (hS1_prop d hd).2.2.2
          _ = S1.card * ((E / 4) * 2 ^ k) := by simp
      have h2 : S1.card * ((E / 4) * 2 ^ k) ≤ 2 ^ (E / 2) := by
        calc S1.card * ((E / 4) * 2 ^ k)
            = S1.card * (E / 4) * 2 ^ k := by ring
          _ ≤ 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) * (E / 4) * 2 ^ k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS1_card)
          _ ≤ 2 ^ (E / 2) := hcarry2
      omega
    have hS1_le_x : S1.sum id ≤ x := le_trans hS1_sum_le hx_small
    have hdvd_diff : 2 ^ k ∣ (x - S1.sum id) := by
      have h1 := Nat.div_add_mod x (2 ^ k)
      have h2 := Nat.div_add_mod (S1.sum id) (2 ^ k)
      refine ⟨x / 2 ^ k - S1.sum id / 2 ^ k, ?_⟩
      rw [Nat.mul_sub]; omega
    set y := (x - S1.sum id) / 2 ^ k
    have hy_eq : S1.sum id + 2 ^ k * y = x := by
      have hmul : 2 ^ k * y = x - S1.sum id := Nat.mul_div_cancel' hdvd_diff
      omega
    have hy_lt : y < (2 ^ E_next * oddPrimorial (E_next / 4)) * U_top := by
      have hM_eq : 2 ^ E * oddPrimorial (E / 4) = 2 ^ k * ((2 ^ E_next * oddPrimorial (E_next / 4)) * U_top) := by
        rw [hodd_split]
        have h2E : 2 ^ E = 2 ^ k * 2 ^ E_next := by rw [← pow_add]; congr 1; omega
        rw [h2E]; ring
      have hmul_lt : 2 ^ k * y < 2 ^ k * ((2 ^ E_next * oddPrimorial (E_next / 4)) * U_top) := by omega
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    set r1 := y % U_top
    set q1 := y / U_top
    have hr1_lt : r1 < 2 ^ (E_next / 2) := lt_trans (Nat.mod_lt y hU_pos) hU_lt
    have hq1_lt : q1 < 2 ^ E_next * oddPrimorial (E_next / 4) := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    rcases hlem4 (E_next / 2) E_next r1 (by omega) hr1_lt with ⟨S2_raw, hS2_prop, hS2_sum, hS2_card⟩
    rcases ih E_next (by omega) q1 (by omega) hq1_lt with ⟨S3_raw, hS3_prop, hS3_sum, hS3_card⟩
    let S2 := S2_raw.image (2 ^ k * ·)
    let S3 := S3_raw.image (2 ^ k * U_top * ·)
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_image] at hd2
      rcases hd2 with ⟨a, _, rfl⟩
      exact (hS1_prop (2 ^ k * a) hd1).2.2.1 (dvd_mul_right (2 ^ k) a)
    have hdisj13 : Disjoint S1 S3 := by
      rw [Finset.disjoint_left]
      intro d hd1 hd3
      rw [Finset.mem_image] at hd3
      rcases hd3 with ⟨b, _, rfl⟩
      exact (hS1_prop (2 ^ k * U_top * b) hd1).2.2.1 (by rw [mul_assoc]; exact dvd_mul_right (2 ^ k) (U_top * b))
    have hdisj23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]
      intro d hd2 hd3
      rw [Finset.mem_image] at hd2 hd3
      rcases hd2 with ⟨a, ha, rfl⟩
      rcases hd3 with ⟨b, hb, hab⟩
      have hb_pos : 0 < b := (hS3_prop b hb).1
      have ha_eq : a = U_top * b := by
        have h1 : 2 ^ k * (U_top * b) = 2 ^ k * a := by linarith
        exact (Nat.eq_of_mul_eq_mul_left (by positivity) h1).symm
      have ha_le : a ≤ r1 := by
        rw [← hS2_sum]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha
      have hU_le : U_top ≤ U_top * b := Nat.le_mul_of_pos_right U_top hb_pos
      have hr1_lt_U : r1 < U_top := Nat.mod_lt y hU_pos
      omega
    have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
    refine ⟨(S1 ∪ S2) ∪ S3, ?_, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_union, Finset.mem_union] at hd
      rcases hd with (hd1 | hd2) | hd3
      · rcases hS1_prop d hd1 with ⟨hpos, hdvd, _, _⟩
        exact ⟨hpos, dvd_trans hdvd (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) _)⟩
      · rw [Finset.mem_image] at hd2
        rcases hd2 with ⟨a, ha, rfl⟩
        rcases hS2_prop a ha with ⟨hpos, hdvd⟩
        refine ⟨Nat.mul_pos (by positivity) hpos, ?_⟩
        have hmul := Nat.mul_dvd_mul_left (2 ^ k) hdvd
        have hrew : 2 ^ k * (2 ^ E_next * oddPrimorial (E_next / 4)) =
            2 ^ E * oddPrimorial (E_next / 4) := by
          rw [← mul_assoc, ← pow_add, show k + E_next = E by omega]
        rw [hrew] at hmul
        exact dvd_trans hmul (Nat.mul_dvd_mul_left (2 ^ E) (oddPrimorial_dvd_oddPrimorial (by omega)))
      · rw [Finset.mem_image] at hd3
        rcases hd3 with ⟨b, hb, rfl⟩
        rcases hS3_prop b hb with ⟨hpos, hdvd⟩
        refine ⟨Nat.mul_pos (Nat.mul_pos (by positivity) hU_pos) hpos, ?_⟩
        have hmul := Nat.mul_dvd_mul_left (2 ^ k * U_top) hdvd
        have hrew : 2 ^ k * U_top * (2 ^ E_next * oddPrimorial (E_next / 4)) =
            2 ^ E * oddPrimorial (E / 4) := by
          rw [hodd_split]
          have h2E : 2 ^ E = 2 ^ k * 2 ^ E_next := by rw [← pow_add]; congr 1; omega
          rw [h2E]; ring
        rwa [hrew] at hmul
    · rw [Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
      have hS2_sum' : S2.sum id = 2 ^ k * r1 := by
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
        simp only [id_eq]; rw [← Finset.mul_sum]; exact congrArg (2 ^ k * ·) hS2_sum
      have hS3_sum' : S3.sum id = 2 ^ k * U_top * q1 := by
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) hU_pos) h)]
        simp only [id_eq]; rw [← Finset.mul_sum]; exact congrArg (2 ^ k * U_top * ·) hS3_sum
      rw [hS2_sum', hS3_sum']
      have hy_div : U_top * q1 + r1 = y := Nat.div_add_mod y U_top
      have hmul_y : 2 ^ k * r1 + 2 ^ k * U_top * q1 = 2 ^ k * y := by
        calc 2 ^ k * r1 + 2 ^ k * U_top * q1 = 2 ^ k * (U_top * q1 + r1) := by ring
          _ = 2 ^ k * y := by rw [hy_div]
      linarith [hy_eq, hmul_y]
    · have hcard_eq : ((S1 ∪ S2) ∪ S3).card = S1.card + S2_raw.card + S3_raw.card := by
        rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12,
            Finset.card_image_of_injective S2_raw (fun a c h => Nat.eq_of_mul_eq_mul_left (by positivity) h),
            Finset.card_image_of_injective S3_raw (fun a c h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) hU_pos) h)]
      rw [hcard_eq, Nat.cast_add, Nat.cast_add]
      set L := Real.log ((E : ℝ) + 2)
      set Ln := Real.log ((E_next : ℝ) + 2)
      have hL_ge1 : (1 : ℝ) ≤ L := by
        have h4 : (4 : ℝ) ≤ (E : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ E + 2)
        have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        linarith [Real.log_le_log (by norm_num) h4, Real.log_two_gt_d9]
      have hLn_nonneg : 0 ≤ Ln := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ E_next + 2))
      have hLn_le_L : Ln ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E_next + 2 ≤ E + 2))
      have hLn5 : Ln ^ 5 ≤ L ^ 5 - (1 / 2 : ℝ) * L ^ 4 := by
        have hLn4 : Ln ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hLn_nonneg hLn_le_L 4
        have h1 : Ln ^ 5 = Ln * Ln ^ 4 := by ring
        have h2 : Ln * Ln ^ 4 ≤ (L - 1 / 2) * L ^ 4 :=
          mul_le_mul hlog_drop hLn4 (by positivity) (by linarith)
        linarith
      have hS1_le : (S1.card : ℝ) ≤ (2 * C_cov + 2) * L ^ 4 := by
        have hc1 : (S1.card : ℝ) ≤ 2 * (Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℝ) := by
          exact_mod_cast hS1_card
        have hceil : (Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) : ℝ) ≤
            C_cov * (Real.log ((k : ℝ) + 2)) ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have hlogk_le : Real.log ((k : ℝ) + 2) ≤ L :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k + 2 ≤ E + 2))
        have hlogk4 : (Real.log ((k : ℝ) + 2)) ^ 4 ≤ L ^ 4 :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))) hlogk_le 4
        have hpow1 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ hL_ge1
        nlinarith
      have hS2_le : (S2_raw.card : ℝ) ≤ C4 * L ^ 4 := by
        have hlog_le : Real.log ((E_next / 2 : ℕ) + 2 : ℝ) ≤ L :=
          Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E_next / 2 + 2 ≤ E + 2))
        have hlog4 : (Real.log ((E_next / 2 : ℕ) + 2 : ℝ)) ^ 4 ≤ L ^ 4 :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ E_next / 2 + 2))) hlog_le 4
        exact le_trans hS2_card (mul_le_mul_of_nonneg_left hlog4 hC4.le)
      have hC5_ge : 2 * (2 * C_cov + 2 + C4) ≤ C5 := le_max_right _ _
      have hS3_le : (S3_raw.card : ℝ) ≤ C5 * (L ^ 5 - (1 / 2 : ℝ) * L ^ 4) :=
        le_trans hS3_card (mul_le_mul_of_nonneg_left hLn5 hC5_pos.le)
      have hcoef_le : (2 * C_cov + 2 + C4) * L ^ 4 ≤ (1 / 2 : ℝ) * C5 * L ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith

/-! ## Part 5: Stage 1 Mixed-Radix Factorization & Main Theorem `erdos18_alpha5` -/

/-- Elementary identity: `(2 * m)! = 2 ^ m * m! * ∏_{i < m} (2 * i + 1)`. -/
lemma double_factorial_split (m : ℕ) :
    (2 * m).factorial = 2 ^ m * m.factorial * ∏ i ∈ Finset.range m, (2 * i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    rw [h1, ih, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
    ring

/-- Product of odd numbers is odd. -/
lemma not_two_dvd_odd_prod (m : ℕ) : ¬(2 ∣ ∏ i ∈ Finset.range m, (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    intro hdvd
    rcases Nat.prime_two.dvd_mul.mp hdvd with h1 | h2
    · exact ih h1
    · omega

/-- Elementary 2-adic valuation bounds for `n!`: `n / 2 ≤ n.factorial.factorization 2 ≤ n`. -/
lemma factorial_two_val_bounds (n : ℕ) :
    n / 2 ≤ n.factorial.factorization 2 ∧ n.factorial.factorization 2 ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp
    have hval_even : ∀ m, (2 * m).factorial.factorization 2 = m + m.factorial.factorization 2 := by
      intro m
      rw [double_factorial_split m]
      have hne1 : 2 ^ m * m.factorial ≠ 0 := Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero m)
      have hne2 : (∏ i ∈ Finset.range m, (2 * i + 1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => by omega
      rw [Nat.factorization_mul hne1 hne2, Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero m)]
      simp only [Finsupp.coe_add, Pi.add_apply]
      have hv_odd : (∏ i ∈ Finset.range m, (2 * i + 1)).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (not_two_dvd_odd_prod m)
      rw [hv_odd, Nat.Prime.factorization_pow Nat.prime_two]
      simp
    by_cases heven : n % 2 = 0
    · set m := n / 2
      have hnm : n = 2 * m := by omega
      rw [hnm, hval_even m]
      rcases ih m (by omega) with ⟨hlo, hhi⟩
      omega
    · set m := n / 2
      have hnm : n = 2 * m + 1 := by omega
      rw [hnm, Nat.factorial_succ]
      rw [Nat.factorization_mul (by omega) (Nat.factorial_ne_zero (2 * m))]
      simp only [Finsupp.coe_add, Pi.add_apply]
      have hv_odd : (2 * m + 1).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [hv_odd, zero_add, hval_even m]
      rcases ih m (by omega) with ⟨hlo, hhi⟩
      omega

/-- Divisibility: `2 ^ E * oddPrimorial (E / 4) ∣ n!` where `E = n.factorial.factorization 2`. -/
lemma M_tail_dvd_factorial (n : ℕ) :
    2 ^ (n.factorial.factorization 2) * oddPrimorial (n.factorial.factorization 2 / 4) ∣ n.factorial := by
  set E := n.factorial.factorization 2
  have hE_le : E ≤ n := (factorial_two_val_bounds n).2
  have h2_dvd : 2 ^ E ∣ n.factorial := Nat.ordProj_dvd n.factorial 2
  have hodd_dvd : oddPrimorial (E / 4) ∣ n.factorial := by
    have hind : ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≤ n) → (∏ p ∈ P, p) ∣ n.factorial := by
      intro P
      induction P using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hp ih =>
        intro hP
        rw [Finset.prod_insert hp]
        have hp_b := hP p (Finset.mem_insert_self p s)
        have hs_b : ∀ q ∈ s, q.Prime ∧ q ≤ n := fun q hq => hP q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
          apply Nat.Coprime.prod_right
          intro q hq
          exact (Nat.coprime_primes hp_b.1 (hs_b q hq).1).mpr (fun h => hp (h ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_factorial hp_b.1.pos hp_b.2) (ih hs_b)
    unfold oddPrimorial
    apply hind
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨hp.2.1, by omega⟩
  have hcop2 : Nat.Coprime (2 ^ E) (oddPrimorial (E / 4)) := by
    apply Nat.Coprime.pow_left
    unfold oddPrimorial
    apply Nat.Coprime.prod_right
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact (Nat.coprime_primes Nat.prime_two hp.2.1).mpr (by omega)
  exact hcop2.mul_dvd_of_dvd_of_dvd h2_dvd hodd_dvd

/-- Greedy factorization of `U ≥ 1` (all prime factors `≤ n`) into factors `D_i ∈ [1, K]`
    such that `(K / n) ^ (Ds.length - 1) ≤ U`. -/
lemma greedy_factorize (n K : ℕ) (hn : 1 ≤ n) (hK : n ≤ K) :
    ∀ U : ℕ, 1 ≤ U → (∀ p : ℕ, p.Prime → p ∣ U → p ≤ n) →
      ∃ Ds : List ℕ, Ds.prod = U ∧ (∀ D ∈ Ds, 1 ≤ D ∧ D ≤ K) ∧
        (K / n) ^ (Ds.length - 1) ≤ U := by
  intro U
  induction U using Nat.strong_induction_on with
  | ind U ih =>
    intro hU1 hprimes
    by_cases hUK : U ≤ K
    · exact ⟨[U], by simp, by simp [hU1, hUK], by simp [hU1]⟩
    push Not at hUK
    have hex : ∃ D ∈ U.divisors, D ≤ K := ⟨1, Nat.mem_divisors.mpr ⟨one_dvd U, by omega⟩, by omega⟩
    let S := U.divisors.filter (· ≤ K)
    have hS_ne : S.Nonempty := by
      rcases hex with ⟨D, hD, hDK⟩
      exact ⟨D, Finset.mem_filter.mpr ⟨hD, hDK⟩⟩
    let D := S.max' hS_ne
    have hD_mem : D ∈ S := Finset.max'_mem S hS_ne
    have hD_dvd : D ∣ U := (Nat.mem_divisors.mp (Finset.mem_filter.mp hD_mem).1).1
    have hD_le_K : D ≤ K := (Finset.mem_filter.mp hD_mem).2
    have hD_pos : 1 ≤ D := Nat.pos_of_dvd_of_pos hD_dvd (by omega)
    set U' := U / D
    have hDU' : D * U' = U := Nat.mul_div_cancel' hD_dvd
    have hU'_gt1 : 1 < U' := by
      by_contra hle; push Not at hle
      have : U' ≤ 1 := hle
      have : D * U' ≤ D * 1 := Nat.mul_le_mul_left D this
      omega
    let p := U'.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_U' : p ∣ U' := Nat.minFac_dvd U'
    have hp_dvd_U : p ∣ U := dvd_trans hp_dvd_U' (by rw [← hDU']; exact dvd_mul_left U' D)
    have hp_le_n : p ≤ n := hprimes p hp_prime hp_dvd_U
    have hDp_dvd : D * p ∣ U := by
      rw [← hDU']
      exact Nat.mul_dvd_mul_left D hp_dvd_U'
    have hDp_gt_K : K < D * p := by
      by_contra hle; push Not at hle
      have hDp_mem : D * p ∈ S :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hDp_dvd, by omega⟩, hle⟩
      have hle_max : D * p ≤ D := Finset.le_max' S (D * p) hDp_mem
      have hp_ge2 : 2 ≤ p := hp_prime.two_le
      nlinarith
    have hD_ge_Kn : K / n ≤ D := by
      have h1 : K < D * n := lt_of_lt_of_le hDp_gt_K (Nat.mul_le_mul_left D hp_le_n)
      exact Nat.div_le_of_le_mul (by rw [mul_comm]; omega)
    have hD_gt1 : 1 < D := by
      by_contra hle; push Not at hle
      have hD1 : D = 1 := by omega
      rw [hD1, one_mul] at hDp_gt_K
      omega
    have hU'_lt : U' < U := by
      have h1 : 2 * U' ≤ D * U' := Nat.mul_le_mul_right U' hD_gt1
      omega
    have hprimes' : ∀ q : ℕ, q.Prime → q ∣ U' → q ≤ n := fun q hq hqd =>
      hprimes q hq (dvd_trans hqd (by rw [← hDU']; exact dvd_mul_left U' D))
    rcases ih U' hU'_lt (by omega) hprimes' with ⟨Ds', hprod', hmem', hlen'⟩
    refine ⟨D :: Ds', ?_, ?_, ?_⟩
    · simp only [List.prod_cons, hprod', hDU']
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨hD_pos, hD_le_K⟩
      · exact hmem' x hx'
    · simp only [List.length_cons]
      have hDs'_pos : 1 ≤ Ds'.length := by
        cases Ds' with
        | nil => simp at hprod'; omega
        | cons _ _ => simp
      have hsub : Ds'.length + 1 - 1 = (Ds'.length - 1) + 1 := by omega
      rw [hsub, pow_succ, mul_comm, ← hDU']
      exact Nat.mul_le_mul hD_ge_Kn hlen'

/-- Stage 1 mixed-radix induction over `Ds : List ℕ`. -/
lemma mixed_radix_stage1 (M K : ℕ) (C_digit C_tail : ℝ)
    (hdigit : ∀ r < K, ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ∣ M) ∧ S.sum id = r ∧ (S.card : ℝ) ≤ C_digit)
    (htail : ∀ x < M, ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ∣ M) ∧ S.sum id = x ∧ (S.card : ℝ) ≤ C_tail) :
    ∀ (Ds : List ℕ), (∀ D ∈ Ds, 1 ≤ D ∧ D ≤ K) →
      ∀ x < M * Ds.prod,
        ∃ S : Finset ℕ,
          (∀ d ∈ S, 0 < d ∧ d ∣ M * Ds.prod) ∧
          S.sum id = x ∧
          (S.card : ℝ) ≤ (Ds.length : ℝ) * C_digit + C_tail := by
  intro Ds
  induction Ds with
  | nil =>
    intro _ x hx
    simp only [List.prod_nil, mul_one, List.length_nil, Nat.cast_zero, zero_mul, zero_add] at hx ⊢
    exact htail x hx
  | cons D Ds' ih =>
    intro hDs x hx
    have hD_b := hDs D (List.mem_cons_self ..)
    have hDs'_b : ∀ D' ∈ Ds', 1 ≤ D' ∧ D' ≤ K := fun D' h => hDs D' (List.mem_cons_of_mem D h)
    have hr_lt : x % D < K := lt_of_lt_of_le (Nat.mod_lt x (by omega)) hD_b.2
    have hq_lt : x / D < M * Ds'.prod := by
      simp only [List.prod_cons] at hx
      exact Nat.div_lt_of_lt_mul (by linarith)
    rcases hdigit (x % D) hr_lt with ⟨Sr, hSr_prop, hSr_sum, hSr_card⟩
    rcases ih hDs'_b (x / D) hq_lt with ⟨Sq, hSq_prop, hSq_sum, hSq_card⟩
    let Sq' := Sq.image (D * ·)
    have hdisj : Disjoint Sr Sq' := by
      rw [Finset.disjoint_left]
      intro d hdr hdq
      rw [Finset.mem_image] at hdq
      rcases hdq with ⟨a, ha, rfl⟩
      have ha_pos : 0 < a := (hSq_prop a ha).1
      have hd_le : D * a ≤ x % D := by
        rw [← hSr_sum]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hdr
      have hD_le : D ≤ D * a := Nat.le_mul_of_pos_right D ha_pos
      have hmod_lt : x % D < D := Nat.mod_lt x (by omega)
      omega
    refine ⟨Sr ∪ Sq', ?_, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_union] at hd
      rcases hd with hdr | hdq
      · rcases hSr_prop d hdr with ⟨h1, h2⟩
        exact ⟨h1, dvd_mul_of_dvd_left h2 _⟩
      · rw [Finset.mem_image] at hdq
        rcases hdq with ⟨a, ha, rfl⟩
        rcases hSq_prop a ha with ⟨h1, h2⟩
        refine ⟨Nat.mul_pos (by omega) h1, ?_⟩
        simp only [List.prod_cons]
        have hrew : M * (D * Ds'.prod) = D * (M * Ds'.prod) := by ring
        rw [hrew]
        exact Nat.mul_dvd_mul_left D h2
    · rw [Finset.sum_union hdisj, hSr_sum,
          Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
      simp only [id_eq]; rw [← Finset.mul_sum]
      have hsum_q : Sq.sum (fun a => a) = x / D := hSq_sum
      rw [hsum_q]
      have hdiv := Nat.div_add_mod x D
      omega
    · have hcard_eq : (Sr ∪ Sq').card = Sr.card + Sq.card := by
        rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective Sq (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
      rw [hcard_eq, Nat.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- Helper: `n ≤ 2 ^ (n / 8)` for all `n ≥ 64`. -/
lemma nat_le_two_pow_div_eight {n : ℕ} (hn : 64 ≤ n) : n ≤ 2 ^ (n / 8) := by
  have hm : 8 ≤ n / 8 := by omega
  have hpow : ∀ m, 8 ≤ m → 8 * m + 7 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ, mul_comm]
      omega
  have h1 := hpow (n / 8) hm
  omega

/-- **Main Theorem (Erdős Problem #18, Target A — `h(n!) = O((log n)^5)`)**:
    There exists an absolute constant `C : ℝ` such that for every `n ≥ 2` and every integer
    `1 ≤ t ≤ n!`, `t` can be written as a sum of at most `C * (Real.log n)^5` distinct
    positive divisors of `n!`. -/
theorem erdos18_alpha5 :
    ∃ C : ℝ, ∀ n : ℕ, n ≥ 2 → ∀ t : ℕ, 1 ≤ t → t ≤ n.factorial →
      ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ n.factorial ∧ 0 < d) ∧
        S.sum id = t ∧ (S.card : ℝ) ≤ C * (Real.log n) ^ 5 := by
  rcases lemma4_carry_recursion with ⟨C4, hC4, hlem4⟩
  rcases stage2_tail_recursion with ⟨C5, hC5, hstage2⟩
  set C_small : ℝ := 10 * ((Nat.factorial 64 : ℕ) : ℝ)
  set C_big : ℝ := 25 * C4 * 81 + C5 * 243 + 10
  set C : ℝ := max C_small C_big
  refine ⟨C, ?_⟩
  intro n hn t ht1 htfac
  -- Case 1: t = n! (single divisor {n!})
  by_cases hteq : t = n.factorial
  · subst hteq
    refine ⟨{n.factorial}, ?_, by simp, ?_⟩
    · intro d hd
      rw [Finset.mem_singleton] at hd
      subst hd
      exact ⟨dvd_refl _, Nat.factorial_pos n⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      have hlog_ge : (0.69 : ℝ) ≤ Real.log (n : ℝ) := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Real.log_le_log (by norm_num) h2, Real.log_two_gt_d9]
      have hpow5_ge : (0.1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 5 := by
        have : (0.69 : ℝ) ^ 5 ≤ (Real.log (n : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) hlog_ge 5
        linarith [show (0.1 : ℝ) ≤ (0.69 : ℝ) ^ 5 by norm_num]
      have hC_ge : 10 ≤ C := le_trans (by linarith) (le_max_right _ _)
      nlinarith
  have ht_lt : t < n.factorial := lt_of_le_of_ne htfac hteq
  -- Case 2: n < 64 (practical_factorial)
  by_cases hn_small : n < 64
  · rcases practical_factorial n (by omega) t ht_lt with ⟨S, hprop, hsum⟩
    refine ⟨S, fun d hd => ⟨(hprop d hd).2, (hprop d hd).1⟩, hsum, ?_⟩
    have hsub' : S ⊆ Finset.Icc 1 (Nat.factorial 64) := by
      intro d hd
      rw [Finset.mem_Icc]
      have hd_le : d ≤ n.factorial := Nat.le_of_dvd (Nat.factorial_pos n) (hprop d hd).2
      have hfac_le : n.factorial ≤ Nat.factorial 64 := Nat.factorial_le (by omega)
      exact ⟨(hprop d hd).1, le_trans hd_le hfac_le⟩
    have hcard_le' : (S.card : ℝ) ≤ (Nat.factorial 64 : ℝ) := by
      have : S.card ≤ Nat.factorial 64 := le_trans (Finset.card_le_card hsub') (by simp)
      exact_mod_cast this
    have hlog_ge : (0.69 : ℝ) ≤ Real.log (n : ℝ) := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.log_le_log (by norm_num) h2, Real.log_two_gt_d9]
    have hpow5_ge : (0.1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 5 := by
      have : (0.69 : ℝ) ^ 5 ≤ (Real.log (n : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) hlog_ge 5
      linarith [show (0.1 : ℝ) ≤ (0.69 : ℝ) ^ 5 by norm_num]
    have hC_ge : 10 * (Nat.factorial 64 : ℝ) ≤ C := le_max_left _ _
    nlinarith
  -- Case 3: n ≥ 64 (Stage 1 mixed-radix + Stage 2 tail recursion)
  push Not at hn_small
  set E := n.factorial.factorization 2
  have hE_bounds := factorial_two_val_bounds n
  have hE_lo : n / 2 ≤ E := hE_bounds.1
  have hE_hi : E ≤ n := hE_bounds.2
  set M := 2 ^ E * oddPrimorial (E / 4)
  have hM_dvd : M ∣ n.factorial := M_tail_dvd_factorial n
  have hM_pos : 0 < M := Nat.mul_pos (by positivity) (oddPrimorial_pos _)
  set U := n.factorial / M
  have hMU : M * U = n.factorial := Nat.mul_div_cancel' hM_dvd
  have hU_pos : 1 ≤ U := by
    by_contra h0; push Not at h0
    have hU0 : U = 0 := Nat.lt_one_iff.mp h0
    rw [hU0, mul_zero] at hMU
    exact Nat.factorial_ne_zero n hMU.symm
  set K := 2 ^ (E / 2)
  have hn_le_2E4 : n ≤ 2 ^ (E / 4) :=
    le_trans (nat_le_two_pow_div_eight hn_small) (Nat.pow_le_pow_right (by omega) (by omega))
  have hn_le_K : n ≤ K := le_trans hn_le_2E4 (Nat.pow_le_pow_right (by omega) (by omega))
  have hU_primes : ∀ p : ℕ, p.Prime → p ∣ U → p ≤ n := by
    intro p hp hpd
    have hpd_fac : p ∣ n.factorial := dvd_trans hpd (by rw [← hMU]; exact dvd_mul_left U M)
    exact (Nat.Prime.dvd_factorial hp).mp hpd_fac
  rcases greedy_factorize n K (by omega) hn_le_K U hU_pos hU_primes with ⟨Ds, hDs_prod, hDs_mem, hDs_len⟩
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith [Real.log_le_log (by norm_num) h4, Real.log_two_gt_d9]
  have hDs_len_le : (Ds.length : ℝ) ≤ 25 * Real.log (n : ℝ) := by
    have hKn_ge : 2 ^ (n / 8) ≤ K / n := by
      have h1 : 2 ^ (n / 8) * n ≤ 2 ^ (E / 4) * 2 ^ (E / 4) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) hn_le_2E4
      have h2 : 2 ^ (E / 4) * 2 ^ (E / 4) ≤ K := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans h1 h2)
    have hpow_le_fac : (2 ^ (n / 8)) ^ (Ds.length - 1) ≤ n ^ n := by
      have h1 : (2 ^ (n / 8)) ^ (Ds.length - 1) ≤ (K / n) ^ (Ds.length - 1) :=
        Nat.pow_le_pow_left hKn_ge _
      have h2 : U ≤ n.factorial := by rw [← hMU]; exact Nat.le_mul_of_pos_left U hM_pos
      have h3 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      exact le_trans h1 (le_trans hDs_len (le_trans h2 h3))
    have hreal : (((2 : ℝ) ^ (n / 8)) ^ (Ds.length - 1)) ≤ (n : ℝ) ^ n := by exact_mod_cast hpow_le_fac
    have hlog_ineq : Real.log (((2 : ℝ) ^ (n / 8)) ^ (Ds.length - 1)) ≤ Real.log ((n : ℝ) ^ n) :=
      Real.log_le_log (by positivity) hreal
    rw [Real.log_pow, Real.log_pow, Real.log_pow] at hlog_ineq
    have hn8_ge : (n : ℝ) / 16 ≤ ((n / 8 : ℕ) : ℝ) := by
      have : n ≤ 8 * (n / 8) + 7 := by omega
      have hcast : (n : ℝ) ≤ 8 * ((n / 8 : ℕ) : ℝ) + 7 := by exact_mod_cast this
      have hn64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_small
      linarith
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hstep : ((Ds.length - 1 : ℕ) : ℝ) * ((n : ℝ) / 16 * 0.69) ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have h1 : (n : ℝ) / 16 * 0.69 ≤ ((n / 8 : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul hn8_ge hlog2 (by norm_num) (by positivity)
      have h2 : ((Ds.length - 1 : ℕ) : ℝ) * ((n : ℝ) / 16 * 0.69) ≤
          ((Ds.length - 1 : ℕ) : ℝ) * (((n / 8 : ℕ) : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlm1 : ((Ds.length - 1 : ℕ) : ℝ) ≤ 24 * Real.log (n : ℝ) := by
      nlinarith
    have hlen_cast : (Ds.length : ℝ) ≤ ((Ds.length - 1 : ℕ) : ℝ) + 1 := by
      have : Ds.length ≤ (Ds.length - 1) + 1 := by omega
      exact_mod_cast this
    linarith
  have hlogE_le : Real.log ((E : ℝ) + 2) ≤ 3 * Real.log (n : ℝ) := by
    have hE2_le : (E : ℝ) + 2 ≤ (n : ℝ) ^ 3 := by
      have h1 : E + 2 ≤ n ^ 3 := by
        have h2 : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
        have h3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 * n ≤ n ^ 2 := by nlinarith
        omega
      exact_mod_cast h1
    have h1 := Real.log_le_log (by positivity) hE2_le
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hlogE_nonneg : 0 ≤ Real.log ((E : ℝ) + 2) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ E + 2))
  have hdigit : ∀ r < K, ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ∣ M) ∧ S.sum id = r ∧
      (S.card : ℝ) ≤ C4 * (3 * Real.log (n : ℝ)) ^ 4 := by
    intro r hr
    rcases hlem4 (E / 2) E r (by omega) hr with ⟨S, hprop, hsum, hcard⟩
    refine ⟨S, hprop, hsum, le_trans hcard ?_⟩
    apply mul_le_mul_of_nonneg_left _ hC4.le
    apply pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ E / 2 + 2)))
    exact le_trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E / 2 + 2 ≤ E + 2))) hlogE_le
  have htail : ∀ x < M, ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ∣ M) ∧ S.sum id = x ∧
      (S.card : ℝ) ≤ C5 * (3 * Real.log (n : ℝ)) ^ 5 := by
    intro x hx
    rcases hstage2 E x (by omega) hx with ⟨S, hprop, hsum, hcard⟩
    refine ⟨S, hprop, hsum, le_trans hcard ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogE_nonneg hlogE_le 5) hC5.le
  have ht_lt_prod : t < M * Ds.prod := by rw [hDs_prod, hMU]; exact ht_lt
  rcases mixed_radix_stage1 M K (C4 * (3 * Real.log (n : ℝ)) ^ 4) (C5 * (3 * Real.log (n : ℝ)) ^ 5)
      hdigit htail Ds hDs_mem t ht_lt_prod with ⟨S, hprop, hsum, hcard⟩
  refine ⟨S, ?_, hsum, ?_⟩
  · intro d hd
    rcases hprop d hd with ⟨hpos, hdvd⟩
    rw [hDs_prod, hMU] at hdvd
    exact ⟨hdvd, hpos⟩
  · have hstep1 : (Ds.length : ℝ) * (C4 * (3 * Real.log (n : ℝ)) ^ 4) ≤
        25 * Real.log (n : ℝ) * (C4 * (3 * Real.log (n : ℝ)) ^ 4) :=
      mul_le_mul_of_nonneg_right hDs_len_le (by positivity)
    have hpow_eq : 25 * Real.log (n : ℝ) * (C4 * (3 * Real.log (n : ℝ)) ^ 4) +
        C5 * (3 * Real.log (n : ℝ)) ^ 5 = (25 * C4 * 81 + C5 * 243) * (Real.log (n : ℝ)) ^ 5 := by ring
    have hC_ge : 25 * C4 * 81 + C5 * 243 ≤ C := le_trans (by linarith) (le_max_right _ _)
    have hlog5_nonneg : 0 ≤ (Real.log (n : ℝ)) ^ 5 := by positivity
    have hstep2 : (25 * C4 * 81 + C5 * 243) * (Real.log (n : ℝ)) ^ 5 ≤ C * (Real.log (n : ℝ)) ^ 5 :=
      mul_le_mul_of_nonneg_right hC_ge hlog5_nonneg
    linarith


end Erdos18

end

section

-- vinnor: Alpha3Entropy.lean
/-!
# Erdos18/Alpha3Entropy.lean — Sharp Convex Bitwise Entropy Gain (`f4nat`)

Formalizes the sharp convex entropy-variance and bitwise gain lemmas in natural-log units (nats),
matching `Erdos18.Entropy`:
- `f4nat u = if u ≤ 0 then 0 else u / Real.log (4 / u)` on `[0, 1]`.
- `psiNat u = Real.log (4 / u) / u = (f4nat u)⁻¹` on `(0, 1]`.
- `convexOn_f4nat : ConvexOn ℝ (Set.Icc 0 1) f4nat`.
- `binEntropy_f4nat_le : f4nat (Real.binEntropy q) ≤ 4 * q * (1 - q)` for `q ∈ [0, 1]`.
- `Hnat_conv_sub_ge_bitwise_f4nat`:
    `Hnat (conv X Z) - Hnat X ≥ ∑ j : Fin k, f4nat (condBitEnt Z j) * (Real.log 2 - condBitEnt X j)`.
-/

namespace Erdos18

open Finset Real

/-- Sharp convex gain function in nats: `f4nat(u) = u / log(4 / u)` for `u > 0`, `0` for `u ≤ 0`. -/
noncomputable def f4nat (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else u / Real.log (4 / u)

/-- Reciprocal weight function `psiNat(u) = log(4 / u) / u = 1 / f4nat(u)` for `u ∈ (0, 1]`. -/
noncomputable def psiNat (u : ℝ) : ℝ :=
  Real.log (4 / u) / u

lemma f4nat_zero : f4nat 0 = 0 := by
  unfold f4nat; simp

lemma f4nat_of_pos {u : ℝ} (hu : 0 < u) : f4nat u = u / Real.log (4 / u) := by
  unfold f4nat; exact ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hu))

lemma log_four_div_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : 0 < Real.log (4 / u) := by
  apply Real.log_pos
  rw [one_lt_div hu0]
  linarith

lemma log_four_div_ge_log_four {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.log 4 ≤ Real.log (4 / u) := by
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ hu0]
  linarith

lemma f4nat_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : 0 < f4nat u := by
  rw [f4nat_of_pos hu0]
  exact div_pos hu0 (log_four_div_pos hu0 hu1)

lemma f4nat_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ f4nat u := by
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · rw [f4nat_zero]
  · exact (f4nat_pos hpos hu1).le

lemma psiNat_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : 0 < psiNat u := by
  unfold psiNat
  exact div_pos (log_four_div_pos hu0 hu1) hu0

lemma psiNat_mul_f4nat {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    psiNat u * f4nat u = 1 := by
  unfold psiNat
  rw [f4nat_of_pos hu0]
  have hlog : Real.log (4 / u) ≠ 0 := (log_four_div_pos hu0 hu1).ne'
  field_simp [hu0.ne', hlog]

lemma f4nat_mono {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    f4nat u ≤ f4nat v := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · rw [f4nat_zero]; exact f4nat_nonneg (le_trans hu0 huv) hv1
  · have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    rw [f4nat_of_pos hu_pos, f4nat_of_pos hv_pos]
    have hlog_v : 0 < Real.log (4 / v) := log_four_div_pos hv_pos hv1
    have hlog_le : Real.log (4 / v) ≤ Real.log (4 / u) := by
      apply Real.log_le_log (by positivity)
      exact div_le_div_of_nonneg_left (by norm_num) hu_pos huv
    exact div_le_div₀ (by linarith) huv hlog_v hlog_le

lemma psiNat_anti {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    psiNat v ≤ psiNat u := by
  have hv_pos : 0 < v := lt_of_lt_of_le hu0 huv
  have hf_u := f4nat_pos hu0 (le_trans huv hv1)
  have hfm : f4nat u ≤ f4nat v := f4nat_mono hu0.le huv hv1
  have h1 : psiNat u = (f4nat u)⁻¹ :=
    eq_inv_of_mul_eq_one_left (psiNat_mul_f4nat hu0 (le_trans huv hv1))
  have h2 : psiNat v = (f4nat v)⁻¹ :=
    eq_inv_of_mul_eq_one_left (psiNat_mul_f4nat hv_pos hv1)
  rw [h1, h2]
  exact inv_anti₀ hf_u hfm

/-- Auxiliary smooth version of `f4nat` on `(0, 2)` for second-derivative convexity. -/
private noncomputable def f4smooth (u : ℝ) : ℝ := u / Real.log (4 / u)

private lemma hasDerivAt_log_four_div {u : ℝ} (hu0 : 0 < u) :
    HasDerivAt (fun t => Real.log (4 / t)) (-1 / u) u := by
  have h1 : HasDerivAt (fun t : ℝ => (4 : ℝ) / t) (-4 / u ^ 2) u := by
    have hinv := (hasDerivAt_inv hu0.ne').const_mul (4 : ℝ)
    convert hinv using 1
    · ext t; simp [div_eq_mul_inv]
    · ring
  have hdiv_ne : (4 : ℝ) / u ≠ 0 := by positivity
  have h2 := h1.log hdiv_ne
  convert h2 using 1
  field_simp [hu0.ne']

private lemma hasDerivAt_f4smooth {u : ℝ} (hu0 : 0 < u) (hu2 : u < 2) :
    HasDerivAt f4smooth ((Real.log (4 / u) + 1) / (Real.log (4 / u)) ^ 2) u := by
  have hL_pos : 0 < Real.log (4 / u) := by
    apply Real.log_pos; rw [one_lt_div hu0]; linarith
  have h1 : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have h2 : HasDerivAt (fun t => Real.log (4 / t)) (-1 / u) u := hasDerivAt_log_four_div hu0
  have hq := h1.div h2 hL_pos.ne'
  convert hq using 1
  · ext t; rfl
  · field_simp [hu0.ne', hL_pos.ne']
    ring

private lemma hasDerivAt_f4smooth_deriv {u : ℝ} (hu0 : 0 < u) (hu2 : u < 2) :
    HasDerivAt (fun t => (Real.log (4 / t) + 1) / (Real.log (4 / t)) ^ 2)
      ((Real.log (4 / u) + 2) / (u * (Real.log (4 / u)) ^ 3)) u := by
  have hL_pos : 0 < Real.log (4 / u) := by
    apply Real.log_pos; rw [one_lt_div hu0]; linarith
  have hL := hasDerivAt_log_four_div hu0
  have hnum : HasDerivAt (fun t => Real.log (4 / t) + 1) (-1 / u) u := by
    simpa using hL.add_const (1 : ℝ)
  have hden : HasDerivAt (fun t => (Real.log (4 / t)) ^ 2) (2 * Real.log (4 / u) * (-1 / u)) u := by
    have hp := hL.pow 2
    convert hp using 1
    · ring
  have hden_ne : (Real.log (4 / u)) ^ 2 ≠ 0 := pow_ne_zero 2 hL_pos.ne'
  have hq := hnum.div hden hden_ne
  convert hq using 1
  field_simp [hu0.ne', hL_pos.ne']
  ring

private lemma convexOn_f4smooth_Ioo : ConvexOn ℝ (Set.Ioo (0 : ℝ) 2) f4smooth := by
  apply convexOn_of_deriv2_nonneg (convex_Ioo 0 2)
  · intro u hu
    exact (hasDerivAt_f4smooth hu.1 hu.2).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    exact (hasDerivAt_f4smooth hu.1 hu.2).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    have hderiv_eq : ∀ᶠ t in nhds u,
        deriv f4smooth t = (Real.log (4 / t) + 1) / (Real.log (4 / t)) ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
      exact (hasDerivAt_f4smooth ht.1 ht.2).deriv
    have h2 : HasDerivAt (deriv f4smooth)
        ((Real.log (4 / u) + 2) / (u * (Real.log (4 / u)) ^ 3)) u :=
      (hasDerivAt_f4smooth_deriv hu.1 hu.2).congr_of_eventuallyEq hderiv_eq
    exact h2.differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    have hderiv_eq : ∀ᶠ t in nhds u,
        deriv f4smooth t = (Real.log (4 / t) + 1) / (Real.log (4 / t)) ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
      exact (hasDerivAt_f4smooth ht.1 ht.2).deriv
    have h2 : deriv (deriv f4smooth) u =
        (Real.log (4 / u) + 2) / (u * (Real.log (4 / u)) ^ 3) :=
      ((hasDerivAt_f4smooth_deriv hu.1 hu.2).congr_of_eventuallyEq hderiv_eq).deriv
    change 0 ≤ deriv (deriv f4smooth) u
    rw [h2]
    have hL_pos : 0 < Real.log (4 / u) := by
      apply Real.log_pos; rw [one_lt_div hu.1]; linarith [hu.2]
    have hu_pos : 0 < u := hu.1
    positivity

/-- `f4nat` is convex on `[0, 1]`. -/
theorem convexOn_f4nat : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f4nat := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp only [f4nat_zero, mul_zero, zero_add]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [zero_mul, f4nat_zero, le_refl]
    · rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simp only [mul_zero, f4nat_zero, le_refl]
      · have hby_pos : 0 < b * y := mul_pos hb_pos hy_pos
        have hb1 : b ≤ 1 := by linarith
        have hby_le : b * y ≤ y := mul_le_of_le_one_left hy_pos.le hb1
        rw [f4nat_of_pos hby_pos, f4nat_of_pos hy_pos]
        have hLy : 0 < Real.log (4 / y) := log_four_div_pos hy_pos hy.2
        have hL_le : Real.log (4 / y) ≤ Real.log (4 / (b * y)) := by
          apply Real.log_le_log (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num) hby_pos hby_le
        calc b * y / Real.log (4 / (b * y))
            ≤ b * y / Real.log (4 / y) := div_le_div_of_nonneg_left hby_pos.le hLy hL_le
          _ = b * (y / Real.log (4 / y)) := by ring
  · rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · simp only [f4nat_zero, mul_zero, add_zero]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, f4nat_zero, le_refl]
      · have hax_pos : 0 < a * x := mul_pos ha_pos hx_pos
        have ha1 : a ≤ 1 := by linarith
        have hax_le : a * x ≤ x := mul_le_of_le_one_left hx_pos.le ha1
        rw [f4nat_of_pos hax_pos, f4nat_of_pos hx_pos]
        have hLx : 0 < Real.log (4 / x) := log_four_div_pos hx_pos hx.2
        have hL_le : Real.log (4 / x) ≤ Real.log (4 / (a * x)) := by
          apply Real.log_le_log (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num) hax_pos hax_le
        calc a * x / Real.log (4 / (a * x))
            ≤ a * x / Real.log (4 / x) := div_le_div_of_nonneg_left hax_pos.le hLx hL_le
          _ = a * (x / Real.log (4 / x)) := by ring
    · have hx_mem : x ∈ Set.Ioo (0 : ℝ) 2 := ⟨hx_pos, by linarith [hx.2]⟩
      have hy_mem : y ∈ Set.Ioo (0 : ℝ) 2 := ⟨hy_pos, by linarith [hy.2]⟩
      have hconv_pos : 0 < a * x + b * y := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · nlinarith
      rw [f4nat_of_pos hconv_pos, f4nat_of_pos hx_pos, f4nat_of_pos hy_pos]
      simpa [f4smooth, smul_eq_mul] using convexOn_f4smooth_Ioo.2 hx_mem hy_mem ha hb hab

/-- Lemma 1'(2) in nats: `f4nat (Real.binEntropy q) ≤ 4 * q * (1 - q)` for all `q ∈ [0, 1]`. -/
theorem binEntropy_f4nat_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    f4nat (Real.binEntropy q) ≤ 4 * q * (1 - q) := by
  suffices hhalf : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 → f4nat (Real.binEntropy r) ≤ 4 * r * (1 - r) by
    by_cases h : q ≤ 1 / 2
    · exact hhalf q hq0 h
    · have h1q0 : 0 ≤ 1 - q := by linarith
      have h1q_half : 1 - q ≤ 1 / 2 := by linarith
      have hsymm : Real.binEntropy (1 - q) = Real.binEntropy q := by
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
            Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp [sub_sub_cancel, add_comm]
      have hres := hhalf (1 - q) h1q0 h1q_half
      rw [hsymm] at hres
      linarith
  intro r hr0 hr_half
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [f4nat_zero]
  have hr_lt1 : r < 1 := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  set u := Real.binEntropy r
  have hu_pos : 0 < u := by
    dsimp [u]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold Real.negMulLog
    have h1 : 0 < -r * Real.log r := by
      have : Real.log r < 0 := Real.log_neg hr_pos hr_lt1
      nlinarith
    have h2 : 0 < -(1 - r) * Real.log (1 - r) := by
      have : Real.log (1 - r) < 0 := Real.log_neg h1mr_pos (by linarith)
      nlinarith
    linarith
  have hu_sq : u ^ 2 ≤ 2 * r := by
    have hsq := binEntropy_sq_le hr0 (by linarith : r ≤ 1)
    nlinarith
  have hu_le_sqrt : u ≤ Real.sqrt (2 * r) := by
    rw [Real.le_sqrt hu_pos.le (by positivity)]
    linarith
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt1
  have h1mlogr_pos : 0 < 1 - Real.log r := by linarith
  have hexp_lt8 : Real.exp 1 < 8 := by
    have := Real.exp_one_lt_d9
    linarith
  have h4u_ge : Real.sqrt (Real.exp 1 / r) ≤ 4 / u := by
    have h1 : Real.sqrt (Real.exp 1 / r) ≤ Real.sqrt (8 / r) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hexp_lt8.le hr_pos.le)
    have h2 : Real.sqrt (8 / r) = 4 / Real.sqrt (2 * r) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_div (by positivity)]
      congr 1
      field_simp [hr_pos.ne']
      ring
    have h3 : 4 / Real.sqrt (2 * r) ≤ 4 / u :=
      div_le_div_of_nonneg_left (by norm_num) hu_pos hu_le_sqrt
    linarith
  have hlog4u_ge : (1 - Real.log r) / 2 ≤ Real.log (4 / u) := by
    have h1 : Real.log (Real.sqrt (Real.exp 1 / r)) ≤ Real.log (4 / u) :=
      Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) h4u_ge
    rw [Real.log_sqrt (by positivity), Real.log_div (Real.exp_pos 1).ne' hr_pos.ne',
        Real.log_exp] at h1
    exact h1
  have hu_le : u ≤ r * (1 - Real.log r) := by
    dsimp [u]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold Real.negMulLog
    have hlog1mr : -Real.log (1 - r) ≤ r / (1 - r) := by
      have hinv : Real.log (1 / (1 - r)) ≤ 1 / (1 - r) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [one_div, Real.log_inv] at hinv
      have hsub : (1 - r)⁻¹ - 1 = r / (1 - r) := by
        field_simp [h1mr_pos.ne']
        ring
      linarith
    have hmul : -(1 - r) * Real.log (1 - r) ≤ r := by
      have h1 := mul_le_mul_of_nonneg_left hlog1mr h1mr_pos.le
      have h2 : (1 - r) * (r / (1 - r)) = r := by field_simp [h1mr_pos.ne']
      linarith
    linarith
  rw [f4nat_of_pos hu_pos]
  have hlog4u_pos : 0 < Real.log (4 / u) := by linarith
  have hdiv : u / Real.log (4 / u) ≤ 2 * r := by
    rw [div_le_iff₀ hlog4u_pos]
    calc u ≤ r * (1 - Real.log r) := hu_le
      _ = 2 * r * ((1 - Real.log r) / 2) := by ring
      _ ≤ 2 * r * Real.log (4 / u) := mul_le_mul_of_nonneg_left hlog4u_ge (by positivity)
  nlinarith

/-- Sharp XOR entropy gain inequality using `f4nat` (Lemma 1' + Lemma 1b). -/
theorem binEntropy_xor_gain_f4nat {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let α := |1 - 2 * p|
    let β := |1 - 2 * q|
    Real.binEntropy ((1 - α * β) / 2) - Real.binEntropy p ≥
      f4nat (Real.binEntropy q) * (Real.log 2 - Real.binEntropy p) := by
  intro α β
  have hα0 : 0 ≤ α := abs_nonneg _
  have hα1 : α ≤ 1 := by dsimp [α]; rw [abs_le]; constructor <;> linarith
  have hβ0 : 0 ≤ β := abs_nonneg _
  have hβ1 : β ≤ 1 := by dsimp [β]; rw [abs_le]; constructor <;> linarith
  have hp_symm : Real.binEntropy ((1 - α) / 2) = Real.binEntropy p := by
    dsimp [α]
    by_cases h : 0 ≤ 1 - 2 * p
    · rw [abs_of_nonneg h]; congr 1; ring
    · rw [abs_of_neg (lt_of_not_ge h)]
      have : (1 - -(1 - 2 * p)) / 2 = 1 - p := by ring
      rw [this, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp [sub_sub_cancel, add_comm]
  have hdef := binEntropy_deficit_mul_le hα0 hα1 hβ0 hβ1
  rw [hp_symm] at hdef
  have h1b2 : 1 - β ^ 2 = 4 * q * (1 - q) := by
    dsimp [β]; rw [sq_abs]; ring
  have hq_f4 := binEntropy_f4nat_le hq0 hq1
  have hdef_nonneg : 0 ≤ Real.log 2 - Real.binEntropy p := by
    have := Real.binEntropy_le_log_two (p := p)
    linarith
  nlinarith

/-- Helper: `Real.binEntropy q ∈ [0, 1]` for all `q ∈ [0, 1]`. -/
lemma binEntropy_mem_Icc {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.binEntropy q ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h1 : 0 ≤ Real.negMulLog q := Real.negMulLog_nonneg hq0 hq1
    have h2 : 0 ≤ Real.negMulLog (1 - q) := Real.negMulLog_nonneg (by linarith) (by linarith)
    linarith
  · have h1 := Real.binEntropy_le_log_two (p := q)
    have h2 := Real.log_two_lt_d9
    linarith

/-- Helper: `condBitEnt Z j ∈ [0, Real.log 2]`. -/
lemma condBitEnt_bounds {k : ℕ} (Z : PMF_Fin (2 ^ k)) (j : ℕ) :
    0 ≤ condBitEnt Z j ∧ condBitEnt Z j ≤ Real.log 2 := by
  constructor
  · unfold condBitEnt
    apply Finset.sum_nonneg
    intro b _
    have hqb := q_bit_bounds Z j b
    exact mul_nonneg (W_pref_nonneg Z j b) (binEntropy_mem_Icc hqb.1 hqb.2).1
  · have hle : condBitEnt Z j ≤ ∑ b : Fin (2 ^ j), W_pref Z j b * Real.log 2 := by
      unfold condBitEnt
      apply Finset.sum_le_sum; intro b _
      exact mul_le_mul_of_nonneg_left (Real.binEntropy_le_log_two (p := q_bit Z j b)) (W_pref_nonneg Z j b)
    rw [← Finset.sum_mul, W_pref_sum_one Z j, one_mul] at hle
    exact hle

/-- Single-bit conditional entropy gain under convolution using `f4nat` (for `j < k`). -/
lemma condBitEnt_conv_sub_ge_f4nat {k j : ℕ} (hj : j < k) (X Z : PMF_Fin (2 ^ k)) :
    condBitEnt (convPMF (Nat.two_pow_pos k) X Z) j - condBitEnt X j ≥
      f4nat (condBitEnt Z j) * (Real.log 2 - condBitEnt X j) := by
  let U := convPMF (Nat.two_pow_pos k) X Z
  let hNj := Nat.two_pow_pos j
  have hconc_u : ∀ u : Fin (2 ^ j),
      W_pref U j u * Real.binEntropy (q_bit U j u) ≥
      ∑ a : Fin (2 ^ j),
        W_pref X j a * W_pref Z j (subModFin hNj u a) *
          Real.binEntropy ((1 - |1 - 2 * q_bit X j a| * |1 - 2 * q_bit Z j (subModFin hNj u a)|) / 2) := by
    intro u
    by_cases hU0 : W_pref U j u = 0
    · rw [hU0, zero_mul]
      have hsum0 := W_pref_conv_eq hj.le X Z u
      rw [hU0] at hsum0
      have hall0 : ∀ a : Fin (2 ^ j), W_pref X j a * W_pref Z j (subModFin hNj u a) = 0 := fun a =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => mul_nonneg (W_pref_nonneg X j a') (W_pref_nonneg Z j _))).mp
          hsum0.symm a (Finset.mem_univ a)
      simp [hall0]
    · have hUpos : 0 < W_pref U j u := lt_of_le_of_ne (W_pref_nonneg U j u) (Ne.symm hU0)
      let w : Fin (2 ^ j) → ℝ := fun a => W_pref X j a * W_pref Z j (subModFin hNj u a) / W_pref U j u
      let r : Fin (2 ^ j) → ℝ := fun a =>
        xorProb (q_bit X j a) (q_bit Z j (subModFin hNj u a)) (carryBit j a (subModFin hNj u a))
      have hw0 : ∀ a ∈ (Finset.univ : Finset (Fin (2 ^ j))), 0 ≤ w a := fun a _ =>
        div_nonneg (mul_nonneg (W_pref_nonneg X j a) (W_pref_nonneg Z j _)) hUpos.le
      have hw1 : ∑ a : Fin (2 ^ j), w a = 1 := by
        dsimp [w]; rw [← Finset.sum_div, ← W_pref_conv_eq hj.le X Z u, div_self hU0]
      have hr_mem : ∀ a ∈ (Finset.univ : Finset (Fin (2 ^ j))), r a ∈ Set.Icc (0 : ℝ) 1 := fun a _ =>
        xorProb_bounds (q_bit_bounds X j a).1 (q_bit_bounds X j a).2
          (q_bit_bounds Z j _).1 (q_bit_bounds Z j _).2 _
      have hqU_eq : q_bit U j u = ∑ a : Fin (2 ^ j), w a * r a := by
        unfold q_bit; rw [ite_eq_right_iff.mpr (fun h => absurd h hU0), W_bit1_conv_eq hj X Z u, Finset.sum_div]
        apply Finset.sum_congr rfl; intro a _; dsimp [w, r]; ring
      have hconc_bin : ConcaveOn ℝ (Set.Icc 0 1) Real.binEntropy := by
        have h1 : ConcaveOn ℝ (Set.Icc 0 1) Real.negMulLog :=
          Real.strictConcaveOn_negMulLog.concaveOn.subset (fun x hx => hx.1) (convex_Icc 0 1)
        have h2 : ConcaveOn ℝ (Set.Icc 0 1) (fun p => Real.negMulLog (1 - p)) := by
          refine ⟨convex_Icc 0 1, ?_⟩
          intro x hx y hy a b ha hb hab
          have hx' : 1 - x ∈ Set.Ici (0 : ℝ) := by simp [Set.mem_Ici]; linarith [hx.2]
          have hy' : 1 - y ∈ Set.Ici (0 : ℝ) := by simp [Set.mem_Ici]; linarith [hy.2]
          have hlin : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
            calc 1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
              _ = a * (1 - x) + b * (1 - y) := by ring
          simpa [smul_eq_mul, hlin] using Real.strictConcaveOn_negMulLog.concaveOn.2 hx' hy' ha hb hab
        have hbe : Real.binEntropy = Real.negMulLog + fun p => Real.negMulLog (1 - p) := by
          ext p; exact Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub p
        rw [hbe]; exact h1.add h2
      have hjens := hconc_bin.le_map_sum hw0 hw1 hr_mem
      simp only [smul_eq_mul] at hjens
      rw [← hqU_eq] at hjens
      have hmul := mul_le_mul_of_nonneg_left hjens hUpos.le
      refine le_trans ?_ hmul
      rw [Finset.mul_sum]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro a _
      dsimp [w, r]
      rw [binEntropy_xorProb_eq]
      field_simp [hU0]
  have hsum_u : condBitEnt U j ≥
      ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
        W_pref X j a * W_pref Z j b *
          Real.binEntropy ((1 - |1 - 2 * q_bit X j a| * |1 - 2 * q_bit Z j b|) / 2) := by
    have h1 : condBitEnt U j ≥
        ∑ u : Fin (2 ^ j), ∑ a : Fin (2 ^ j),
          W_pref X j a * W_pref Z j (subModFin hNj u a) *
            Real.binEntropy ((1 - |1 - 2 * q_bit X j a| * |1 - 2 * q_bit Z j (subModFin hNj u a)|) / 2) :=
      Finset.sum_le_sum fun u _ => hconc_u u
    refine le_trans ?_ h1
    conv_rhs => rw [Finset.sum_comm]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro a _
    let e : Fin (2 ^ j) ≃ Fin (2 ^ j) :=
      { toFun := fun u => subModFin hNj u a
        invFun := fun b => ⟨(a.val + b.val) % 2 ^ j, Nat.mod_lt _ hNj⟩
        left_inv := fun u => by apply Fin.ext; exact add_subModFin_mod hNj u a
        right_inv := fun b => by
          apply Fin.ext; dsimp [subModFin]
          have ha := a.isLt; have hb := b.isLt
          by_cases h : a.val + b.val < 2 ^ j
          · rw [Nat.mod_eq_of_lt h]
            have : a.val + b.val + (2 ^ j - a.val) = b.val + 2 ^ j := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
          · have h1 : (a.val + b.val) % 2 ^ j = a.val + b.val - 2 ^ j := by
              calc (a.val + b.val) % 2 ^ j = ((a.val + b.val - 2 ^ j) + 2 ^ j) % 2 ^ j := by congr 1; omega
                _ = (a.val + b.val - 2 ^ j) % 2 ^ j := Nat.add_mod_right _ _
                _ = a.val + b.val - 2 ^ j := Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have : a.val + b.val - 2 ^ j + (2 ^ j - a.val) = b.val := by omega
            rw [this, Nat.mod_eq_of_lt hb] }
    exact (Equiv.sum_comp e _).symm
  have hX_double : condBitEnt X j =
      ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
        W_pref X j a * W_pref Z j b * Real.binEntropy (q_bit X j a) := by
    unfold condBitEnt
    apply Finset.sum_congr rfl
    intro a _
    have hfactor : ∑ b : Fin (2 ^ j), W_pref X j a * W_pref Z j b * Real.binEntropy (q_bit X j a) =
        (∑ b : Fin (2 ^ j), W_pref Z j b) * (W_pref X j a * Real.binEntropy (q_bit X j a)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _; ring
    rw [hfactor, W_pref_sum_one Z j, one_mul]
  have hdiff_ge : condBitEnt U j - condBitEnt X j ≥
      (∑ b : Fin (2 ^ j), W_pref Z j b * f4nat (Real.binEntropy (q_bit Z j b))) *
        (Real.log 2 - condBitEnt X j) := by
    have h1 : condBitEnt U j - condBitEnt X j ≥
        ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
          W_pref X j a * W_pref Z j b *
            (f4nat (Real.binEntropy (q_bit Z j b)) * (Real.log 2 - Real.binEntropy (q_bit X j a))) := by
      have hsub : (∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
          W_pref X j a * W_pref Z j b *
            Real.binEntropy ((1 - |1 - 2 * q_bit X j a| * |1 - 2 * q_bit Z j b|) / 2)) - condBitEnt X j =
          ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
            W_pref X j a * W_pref Z j b *
              (Real.binEntropy ((1 - |1 - 2 * q_bit X j a| * |1 - 2 * q_bit Z j b|) / 2) - Real.binEntropy (q_bit X j a)) := by
        rw [hX_double, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro a _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro b _; ring
      have hpt : ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
          W_pref X j a * W_pref Z j b *
            (f4nat (Real.binEntropy (q_bit Z j b)) * (Real.log 2 - Real.binEntropy (q_bit X j a))) ≤
          ∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
            W_pref X j a * W_pref Z j b *
              (Real.binEntropy ((1 - |1 - 2 * q_bit X j a| * |1 - 2 * q_bit Z j b|) / 2) - Real.binEntropy (q_bit X j a)) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b _
        apply mul_le_mul_of_nonneg_left
        · exact binEntropy_xor_gain_f4nat (q_bit_bounds X j a).1 (q_bit_bounds X j a).2
            (q_bit_bounds Z j b).1 (q_bit_bounds Z j b).2
        · exact mul_nonneg (W_pref_nonneg X j a) (W_pref_nonneg Z j b)
      linarith
    have hfac : (∑ a : Fin (2 ^ j), ∑ b : Fin (2 ^ j),
        W_pref X j a * W_pref Z j b *
          (f4nat (Real.binEntropy (q_bit Z j b)) * (Real.log 2 - Real.binEntropy (q_bit X j a)))) =
        (∑ b : Fin (2 ^ j), W_pref Z j b * f4nat (Real.binEntropy (q_bit Z j b))) *
          (Real.log 2 - condBitEnt X j) := by
      have hX_def : Real.log 2 - condBitEnt X j =
          ∑ a : Fin (2 ^ j), W_pref X j a * (Real.log 2 - Real.binEntropy (q_bit X j a)) := by
        unfold condBitEnt
        rw [Finset.sum_congr rfl (fun a _ => mul_sub _ _ _), Finset.sum_sub_distrib,
            ← Finset.sum_mul, W_pref_sum_one X j, one_mul]
      rw [hX_def, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _; ring
    linarith
  have hjens : f4nat (condBitEnt Z j) ≤
      ∑ b : Fin (2 ^ j), W_pref Z j b * f4nat (Real.binEntropy (q_bit Z j b)) := by
    have h := convexOn_f4nat.map_sum_le
      (t := Finset.univ)
      (w := fun b : Fin (2 ^ j) => W_pref Z j b)
      (p := fun b : Fin (2 ^ j) => Real.binEntropy (q_bit Z j b))
      (fun b _ => W_pref_nonneg Z j b)
      (W_pref_sum_one Z j)
      (fun b _ => binEntropy_mem_Icc (q_bit_bounds Z j b).1 (q_bit_bounds Z j b).2)
    simpa [condBitEnt, smul_eq_mul] using h
  have hdef_nonneg : 0 ≤ Real.log 2 - condBitEnt X j := by
    linarith [(condBitEnt_bounds X j).2]
  nlinarith

/-- Lemma 2' (Sharp Bitwise Chain-Rule Entropy Gain on `Fin (2^k)`):
    `Hnat (conv X Z) - Hnat X ≥ ∑ j : Fin k, f4nat (condBitEnt Z j) * (log 2 - condBitEnt X j)`. -/
theorem Hnat_conv_sub_ge_bitwise_f4nat {k : ℕ} (X Z : PMF_Fin (2 ^ k)) :
    Hnat (convPMF (Nat.two_pow_pos k) X Z) - Hnat X ≥
      ∑ j : Fin k, f4nat (condBitEnt Z j.val) * (Real.log 2 - condBitEnt X j.val) := by
  rw [Hnat_eq_sum_condBitEnt, Hnat_eq_sum_condBitEnt, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  exact condBitEnt_conv_sub_ge_f4nat j.isLt X Z

end Erdos18

end

section

-- vinnor: Alpha3Covering.lean
/-!
# Erdos18/Alpha3Covering.lean — Composed Parametric Mod-2^k Covering (`O((log k)^2 (log log k)^2)`)

Formalizes the parametric mod-$2^k$ covering lemmas (`O((log k)^2 (log log k)^2)`):
- Full-pool candidate divisor sets `cand0, candA, candB, candC` and max-cardinality `D_kt k t`.
- `divPMF`: `1/2 δ_0 + 1/2 Unif(D_kt k t)` with exact entropy `log 2 + (1/2) log |D_kt k t|`.
- `SigmaStar k = ∑ t < numScales k, psiNat (g_kt k t) ≤ C_sig * log (k + 2) * (log (log (k + 16)))^2`.
- Non-uniform scale weights `w_t = psiNat (g_kt k t) / SigmaStar k` + 2-sided dyadic shift mixture `Y_star`.
- `mod_two_pow_covering_alpha3`: every residue mod `2^k` is a sum of at most
  `2 * R` strictly distinct positive divisors of `2^k * oddPrimorial Q_max`, where
  `R = ⌈C_cov * (log (k + 2))^2 * (log (log (k + 16)))^2⌉`.
-/

namespace Erdos18

open Finset Nat Real

/-! ## Part 1: Candidate Divisor Sets `D_kt` and Divisibility/Cardinality Bounds -/

/-- The finset of odd primes `≤ y`. -/
def oddPrimesLe (y : ℕ) : Finset ℕ :=
  (Finset.range (y + 1)).filter (fun p => p.Prime ∧ 3 ≤ p)

lemma oddPrimesLe_card (y : ℕ) : (oddPrimesLe y).card = oddPrimeCounting y := rfl

/-- Candidate 0: `{1}`. -/
def cand0 : Finset ℕ := {1}

/-- Candidate A: odd primes in `[3, min (2^m - 1) x]`. -/
def candA (x m : ℕ) : Finset ℕ :=
  oddPrimesLe (min (2 ^ m - 1) x)

/-- Candidate B: products of `s = Nat.log x (2^m - 1)` distinct odd primes `≤ x`. -/
def candB (x m : ℕ) : Finset ℕ :=
  let s := Nat.log x (2 ^ m - 1)
  if 3 ≤ x ∧ 1 ≤ s ∧ s ≤ oddPrimeCounting x then
    ((oddPrimesLe x).powersetCard s).image (fun A => ∏ p ∈ A, p)
  else ∅

/-- Candidate C: all divisors of `oddPrimorial (m / 2)`. -/
def candC (m : ℕ) : Finset ℕ :=
  (oddPrimorial (m / 2)).divisors

/-- Helper: pick the larger of two finsets by cardinality. -/
def maxCardFinset (A B : Finset ℕ) : Finset ℕ :=
  if A.card ≤ B.card then B else A

lemma card_le_maxCardFinset_left (A B : Finset ℕ) : A.card ≤ (maxCardFinset A B).card := by
  unfold maxCardFinset; split_ifs with h <;> omega

lemma card_le_maxCardFinset_right (A B : Finset ℕ) : B.card ≤ (maxCardFinset A B).card := by
  unfold maxCardFinset; split_ifs with h <;> omega

lemma mem_maxCardFinset {A B : Finset ℕ} {d : ℕ} (hd : d ∈ maxCardFinset A B) :
    d ∈ A ∨ d ∈ B := by
  unfold maxCardFinset at hd
  split_ifs at hd with h
  · exact Or.inr hd
  · exact Or.inl hd

/-- Chosen max-cardinality divisor set `D_kt k t` for scale `m = 2^t` and pool `x = (k+1)/4`. -/
def D_kt (k t : ℕ) : Finset ℕ :=
  let x := (k + 1) / 4
  let m := 2 ^ t
  maxCardFinset (maxCardFinset cand0 (candA x m)) (maxCardFinset (candB x m) (candC m))

lemma card_cand0_le_D_kt (k t : ℕ) : 1 ≤ (D_kt k t).card := by
  have h0 : cand0.card = 1 := by simp [cand0]
  have h1 := card_le_maxCardFinset_left cand0 (candA ((k + 1) / 4) (2 ^ t))
  have h2 := card_le_maxCardFinset_left (maxCardFinset cand0 (candA ((k + 1) / 4) (2 ^ t)))
    (maxCardFinset (candB ((k + 1) / 4) (2 ^ t)) (candC (2 ^ t)))
  exact h0 ▸ le_trans h1 h2

lemma D_kt_nonempty (k t : ℕ) : (D_kt k t).Nonempty :=
  Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (card_cand0_le_D_kt k t))

lemma card_candA_le_D_kt (k t : ℕ) : (candA ((k + 1) / 4) (2 ^ t)).card ≤ (D_kt k t).card :=
  le_trans (card_le_maxCardFinset_right _ _) (card_le_maxCardFinset_left _ _)

lemma card_candB_le_D_kt (k t : ℕ) : (candB ((k + 1) / 4) (2 ^ t)).card ≤ (D_kt k t).card :=
  le_trans (card_le_maxCardFinset_left _ _) (card_le_maxCardFinset_right _ _)

lemma card_candC_le_D_kt (k t : ℕ) : (candC (2 ^ t)).card ≤ (D_kt k t).card :=
  le_trans (card_le_maxCardFinset_right _ _) (card_le_maxCardFinset_right _ _)

/-- If a prime divides a finite product of natural numbers, it divides one of the factors. -/
lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {S : Finset ℕ} (h : p ∣ ∏ q ∈ S, q) :
    ∃ q ∈ S, p ∣ q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd (Nat.le_of_dvd Nat.one_pos h) (not_le.mpr hp.one_lt)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨q, hqs, hqp⟩
      exact ⟨q, Finset.mem_insert_of_mem hqs, hqp⟩

/-- Injectivity of `A ↦ ∏ p ∈ A, p` on finsets of primes. -/
lemma prod_primes_inj {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (heq : ∏ p ∈ A, p = ∏ p ∈ B, p) : A = B := by
  ext p
  constructor
  · intro hp
    have hp_prime := hA p hp
    have hdvd : p ∣ ∏ q ∈ B, q := heq ▸ Finset.dvd_prod_of_mem id hp
    rcases prime_dvd_finset_prod hp_prime hdvd with ⟨q, hqB, hpq⟩
    have hq_prime := hB q hqB
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
    exact this ▸ hqB
  · intro hp
    have hp_prime := hB p hp
    have hdvd : p ∣ ∏ q ∈ A, q := heq.symm ▸ Finset.dvd_prod_of_mem id hp
    rcases prime_dvd_finset_prod hp_prime hdvd with ⟨q, hqA, hpq⟩
    have hq_prime := hA q hqA
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
    exact this ▸ hqA

lemma card_candB {x m : ℕ} (hx : 3 ≤ x)
    (hs1 : 1 ≤ Nat.log x (2 ^ m - 1))
    (hs2 : Nat.log x (2 ^ m - 1) ≤ oddPrimeCounting x) :
    (candB x m).card = Nat.choose (oddPrimeCounting x) (Nat.log x (2 ^ m - 1)) := by
  unfold candB
  rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hx, hs1, hs2⟩ h)]
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, oddPrimesLe_card]
  · intro A hA B hB heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
    exact prod_primes_inj
      (fun p hp => (Finset.mem_filter.mp (hA.1 hp)).2.1)
      (fun p hp => (Finset.mem_filter.mp (hB.1 hp)).2.1)
      heq

/-- Elementary binomial lower bound: `N^s ≤ s^s * Nat.choose N s` for `s ≤ N` via `Nat.descFactorial`. -/
lemma pow_le_pow_mul_choose' {N s : ℕ} (hs : s ≤ N) :
    N ^ s ≤ s ^ s * Nat.choose N s := by
  have hfact_pos : 0 < s.factorial := Nat.factorial_pos s
  suffices h : N ^ s * s.factorial ≤ s ^ s * Nat.descFactorial N s by
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    have h1 : N ^ s * s.factorial ≤ (s ^ s * Nat.choose N s) * s.factorial := by
      calc N ^ s * s.factorial ≤ s ^ s * (s.factorial * Nat.choose N s) := h
        _ = (s ^ s * Nat.choose N s) * s.factorial := by ring
    exact Nat.le_of_mul_le_mul_right h1 hfact_pos
  have hdesc_N : Nat.descFactorial N s = ∏ i ∈ Finset.range s, (N - i) :=
    Nat.descFactorial_eq_prod_range N s
  have hdesc_s : s.factorial = ∏ i ∈ Finset.range s, (s - i) := by
    rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
  rw [hdesc_N, hdesc_s]
  have h1 : N ^ s * ∏ i ∈ Finset.range s, (s - i) = ∏ i ∈ Finset.range s, (N * (s - i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have h2 : s ^ s * ∏ i ∈ Finset.range s, (N - i) = ∏ i ∈ Finset.range s, (s * (N - i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [h1, h2]
  apply Finset.prod_le_prod
  intro i hi
  rw [Finset.mem_range] at hi
  zify [le_of_lt hi, le_trans (le_of_lt hi) hs]
  nlinarith

lemma half_two_pow_le_quarter {k t : ℕ} (hk : 2 ≤ k) (ht : t < numScales k) :
    2 ^ t / 2 ≤ (k + 1) / 4 := by
  have hle : t ≤ Nat.log2 ((k + 1) / 2) := by unfold numScales at ht; omega
  have hpow : 2 ^ t ≤ (k + 1) / 2 := (Nat.le_log2 (by omega)).mp hle
  omega

/-- Every `d ∈ D_kt k t` (for `k ≥ 2`, `t < numScales k`) is positive, odd, divides `oddPrimorial ((k+1)/4)`,
    and is strictly less than `2 ^ (2 ^ t)`. -/
lemma D_kt_props {k t : ℕ} (hk : 2 ≤ k) (ht : t < numScales k) {d : ℕ} (hd : d ∈ D_kt k t) :
    0 < d ∧ Odd d ∧ d ∣ oddPrimorial ((k + 1) / 4) ∧ d < 2 ^ (2 ^ t) := by
  set x := (k + 1) / 4
  set m := 2 ^ t
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  rcases mem_maxCardFinset hd with h0A | hBC
  · rcases mem_maxCardFinset h0A with h0 | hA
    · rw [cand0, Finset.mem_singleton] at h0; subst h0
      refine ⟨Nat.one_pos, odd_one, one_dvd _, ?_⟩
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm1
      omega
    · unfold candA oddPrimesLe at hA
      rw [Finset.mem_filter, Finset.mem_range] at hA
      rcases hA with ⟨hlt, hp, hp3⟩
      refine ⟨hp.pos, hp.odd_of_ne_two (by omega), ?_, ?_⟩
      · unfold oddPrimorial
        apply Finset.dvd_prod_of_mem id
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hp, hp3⟩
      · dsimp [m]; omega
  · rcases mem_maxCardFinset hBC with hB | hC
    · unfold candB at hB
      dsimp only at hB
      split_ifs at hB with hcond
      · rw [Finset.mem_image] at hB
        rcases hB with ⟨A, hA, rfl⟩
        rw [Finset.mem_powersetCard] at hA
        have hpos : 0 < ∏ p ∈ A, p :=
          Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hA.1 hp)).2.1.pos
        have hodd : Odd (∏ p ∈ A, p) := by
          have hnot2 : ¬ (2 ∣ ∏ p ∈ A, p) := by
            intro h2
            rcases prime_dvd_finset_prod Nat.prime_two h2 with ⟨p, hpA, h2p⟩
            have hp := Finset.mem_filter.mp (hA.1 hpA)
            have : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2.1).mp h2p
            omega
          exact Nat.odd_iff.mpr (by omega)
        have hdvd : (∏ p ∈ A, p) ∣ oddPrimorial x := by
          unfold oddPrimorial
          exact Finset.prod_dvd_prod_of_subset _ _ id hA.1
        have hlt : ∏ p ∈ A, p < 2 ^ m := by
          have hle1 : ∏ p ∈ A, p ≤ ∏ _p ∈ A, x := by
            apply Finset.prod_le_prod
            intro p hp
            have hpm := Finset.mem_filter.mp (hA.1 hp)
            rw [Finset.mem_range] at hpm
            omega
          rw [Finset.prod_const, hA.2] at hle1
          have h2m_ne : 2 ^ m - 1 ≠ 0 := by
            have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm1
            omega
          have hlog_le : x ^ Nat.log x (2 ^ m - 1) ≤ 2 ^ m - 1 :=
            Nat.pow_log_le_self x h2m_ne
          have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
          change ∏ p ∈ A, p ≤ x ^ Nat.log x (2 ^ m - 1) at hle1
          omega
        exact ⟨hpos, hodd, hdvd, hlt⟩
      · simp at hB
    · unfold candC at hC
      rw [Nat.mem_divisors] at hC
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hC.1 (oddPrimorial_pos _)
      have hodd : Odd d := by
        have hnot2 : ¬ (2 ∣ d) := fun h2 => by
          have h2P : 2 ∣ oddPrimorial (m / 2) := dvd_trans h2 hC.1
          have hP_odd := oddPrimorial_odd (m / 2)
          rw [Nat.odd_iff] at hP_odd
          omega
        exact Nat.odd_iff.mpr (by omega)
      have hhalf : m / 2 ≤ x := half_two_pow_le_quarter hk ht
      have hdvd : d ∣ oddPrimorial x := by
        refine dvd_trans hC.1 ?_
        unfold oddPrimorial
        apply Finset.prod_dvd_prod_of_subset
        intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨by omega, hp.2⟩
      have hlt : d < 2 ^ m :=
        lt_of_le_of_lt (Nat.le_of_dvd (oddPrimorial_pos _) hC.1) (oddPrimorial_lt_two_pow hm1)
      exact ⟨hpos, hodd, hdvd, hlt⟩

/-- Cardinality upper bound: `|(D_kt k t)| ≤ 2 ^ (2 ^ t - 1)` (all elements are odd in `[1, 2^m - 1]`). -/
lemma card_D_kt_le {k t : ℕ} (hk : 2 ≤ k) (ht : t < numScales k) :
    (D_kt k t).card ≤ 2 ^ (2 ^ t - 1) := by
  set m := 2 ^ t
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  have hsub : D_kt k t ⊆ (Finset.range (2 ^ (m - 1))).image (fun j => 2 * j + 1) := by
    intro d hd
    rcases D_kt_props hk ht hd with ⟨_, hodd, _, hlt⟩
    rcases hodd with ⟨j, rfl⟩
    rw [Finset.mem_image]
    refine ⟨j, ?_, rfl⟩
    rw [Finset.mem_range]
    have hpow : 2 * 2 ^ (m - 1) = 2 ^ m := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm1]
    change j < 2 ^ (m - 1)
    change 2 * j + 1 < 2 ^ m at hlt
    omega
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))

/-! ## Part 2: Generic Divisor-Set PMF `divPMF` and Bitwise Shift `shiftPMF_gen` -/

/-- `1/2 δ_0 + 1/2 Unif(D)` on `Fin (2^m)` for a nonempty `D ⊆ [1, 2^m - 1]`. -/
noncomputable def divPMF (m : ℕ) (D : Finset ℕ) (hne : D.Nonempty)
    (hD : ∀ d ∈ D, 0 < d ∧ d < 2 ^ m) : PMF_Fin (2 ^ m) where
  p x :=
    if x.val = 0 then (1 : ℝ) / 2
    else if x.val ∈ D then 1 / (2 * (D.card : ℝ))
    else 0
  nonneg x := by
    split_ifs <;> positivity
  sum_one := by
    have h0_lt : 0 < 2 ^ m := Nat.two_pow_pos m
    let zeroFin : Fin (2 ^ m) := ⟨0, h0_lt⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroFin)]
    have hz : (if zeroFin.val = 0 then (1 : ℝ) / 2
        else if zeroFin.val ∈ D then 1 / (2 * (D.card : ℝ)) else 0) = 1 / 2 := by
      simp [zeroFin]
    rw [hz]
    have hrest : (∑ x ∈ Finset.univ.erase zeroFin,
        if x.val = 0 then (1 : ℝ) / 2
        else if x.val ∈ D then 1 / (2 * (D.card : ℝ)) else 0) = 1 / 2 := by
      have hsimp : ∀ x ∈ Finset.univ.erase zeroFin,
          (if x.val = 0 then (1 : ℝ) / 2
           else if x.val ∈ D then 1 / (2 * (D.card : ℝ)) else 0) =
          (if x.val ∈ D then 1 / (2 * (D.card : ℝ)) else 0) := by
        intro x hx
        have hxne : x.val ≠ 0 := by
          intro h0; exact (Finset.mem_erase.mp hx).1 (Fin.ext h0)
        simp [hxne]
      rw [Finset.sum_congr rfl hsimp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : ((Finset.univ.erase zeroFin).filter (fun x : Fin (2 ^ m) => x.val ∈ D)).card = D.card := by
        apply Finset.card_bij (fun x _ => x.val)
        · intro x hx; exact (Finset.mem_filter.mp hx).2
        · intro x _ y _ h; exact Fin.ext h
        · intro d hd
          rcases hD d hd with ⟨hdpos, hdlt⟩
          refine ⟨⟨d, hdlt⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, zeroFin]
          exact ⟨by omega, hd⟩
      rw [hfilt]
      have hcard_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      field_simp [hcard_pos.ne']
    linarith

/-- Exact Shannon entropy of `divPMF`: `Hnat = log 2 + (1/2) log |D|`. -/
theorem Hnat_divPMF (m : ℕ) (D : Finset ℕ) (hne : D.Nonempty)
    (hD : ∀ d ∈ D, 0 < d ∧ d < 2 ^ m) :
    Hnat (divPMF m D hne hD) = Real.log 2 + Real.log (D.card : ℝ) / 2 := by
  have h0_lt : 0 < 2 ^ m := Nat.two_pow_pos m
  let zeroFin : Fin (2 ^ m) := ⟨0, h0_lt⟩
  unfold Hnat
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroFin)]
  have hz : Real.negMulLog ((divPMF m D hne hD).p zeroFin) = Real.log 2 / 2 := by
    simp only [divPMF, zeroFin, ↓reduceIte, Real.negMulLog, one_div, Real.log_inv]
    ring
  rw [hz]
  have hrest : (∑ x ∈ Finset.univ.erase zeroFin, Real.negMulLog ((divPMF m D hne hD).p x)) =
      (Real.log 2 + Real.log (D.card : ℝ)) / 2 := by
    have hsimp : ∑ x ∈ Finset.univ.erase zeroFin, Real.negMulLog ((divPMF m D hne hD).p x) =
        ∑ x ∈ (Finset.univ.erase zeroFin).filter (fun x : Fin (2 ^ m) => x.val ∈ D),
          Real.negMulLog (1 / (2 * (D.card : ℝ))) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      have hxne : x.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hx).1 (Fin.ext h0)
      dsimp only [divPMF]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hxne)]
      split_ifs <;> simp [Real.negMulLog]
    have hfilt : ((Finset.univ.erase zeroFin).filter (fun x : Fin (2 ^ m) => x.val ∈ D)).card = D.card := by
      apply Finset.card_bij (fun x _ => x.val)
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x _ y _ h; exact Fin.ext h
      · intro d hd
        rcases hD d hd with ⟨hdpos, hdlt⟩
        refine ⟨⟨d, hdlt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, zeroFin]
        exact ⟨by omega, hd⟩
    have hcard_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    rw [hsimp, Finset.sum_const, nsmul_eq_mul, hfilt, Real.negMulLog, one_div, Real.log_inv,
        Real.log_mul (by norm_num) hcard_pos.ne']
    field_simp [hcard_pos.ne']
  rw [hrest]; ring

/-- Generic shift pushforward of any `Z : PMF_Fin (2 ^ (2 ^ t))` to `Fin (2^k)` via `z ↦ 2^s * z`. -/
noncomputable def shiftPMF_gen (k t s : ℕ) (hst : s + 2 ^ t ≤ k)
    (Z : PMF_Fin (2 ^ (2 ^ t))) : PMF_Fin (2 ^ k) where
  p x :=
    if h : 2 ^ s ∣ x.val ∧ x.val / 2 ^ s < 2 ^ (2 ^ t) then
      Z.p ⟨x.val / 2 ^ s, h.2⟩
    else 0
  nonneg x := by
    split_ifs with h
    · exact Z.nonneg _
    · exact le_rfl
  sum_one := by
    rw [← Z.sum_one]
    have hfilt : (∑ x : Fin (2 ^ k),
        if h : 2 ^ s ∣ x.val ∧ x.val / 2 ^ s < 2 ^ (2 ^ t) then
          Z.p ⟨x.val / 2 ^ s, h.2⟩
        else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => 2 ^ s ∣ x.val ∧ x.val / 2 ^ s < 2 ^ (2 ^ t)),
          if h : 2 ^ s ∣ x.val ∧ x.val / 2 ^ s < 2 ^ (2 ^ t) then
            Z.p ⟨x.val / 2 ^ s, h.2⟩
          else 0 := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> rfl
    rw [hfilt]
    apply Finset.sum_bij (fun x hx => ⟨x.val / 2 ^ s, (Finset.mem_filter.mp hx).2.2⟩)
    · intro _ _; exact Finset.mem_univ _
    · intro x hx y hy heq
      have hx_d := (Finset.mem_filter.mp hx).2.1
      have hy_d := (Finset.mem_filter.mp hy).2.1
      have hdiv : x.val / 2 ^ s = y.val / 2 ^ s := congrArg Fin.val heq
      apply Fin.ext
      rw [← Nat.mul_div_cancel' hx_d, ← Nat.mul_div_cancel' hy_d, hdiv]
    · intro z _
      have hlt : 2 ^ s * z.val < 2 ^ k := by
        calc 2 ^ s * z.val < 2 ^ s * 2 ^ (2 ^ t) := Nat.mul_lt_mul_of_pos_left z.isLt (Nat.two_pow_pos s)
          _ = 2 ^ (s + 2 ^ t) := (pow_add 2 s (2 ^ t)).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hst
      refine ⟨⟨2 ^ s * z.val, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Nat.dvd_mul_right _ _, ?_⟩
        rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)]
        exact z.isLt
      · apply Fin.ext; dsimp only; exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      simp [h]

/-- Generic bit-shift identity: for `s ≤ j`, `condBitEnt (shiftPMF_gen k t s hst Z) j = condBitEnt Z (j - s)`. -/
lemma condBitEnt_shiftPMF_gen (k t s j : ℕ) (hst : s + 2 ^ t ≤ k) (hsj : s ≤ j)
    (Z : PMF_Fin (2 ^ (2 ^ t))) :
    condBitEnt (shiftPMF_gen k t s hst Z) j = condBitEnt Z (j - s) := by
  let S := shiftPMF_gen k t s hst Z
  have hW_zero : ∀ a : Fin (2 ^ j), ¬ (2 ^ s ∣ a.val) → W_pref S j a = 0 := by
    intro a hnd
    unfold W_pref
    apply Finset.sum_eq_zero
    intro x hx
    have hpref : x.val % 2 ^ j = a.val := congrArg Fin.val (Finset.mem_filter.mp hx).2
    dsimp [S, shiftPMF_gen]
    split_ifs with h
    · exfalso; apply hnd
      have hdvd : 2 ^ s ∣ 2 ^ j := Nat.pow_dvd_pow 2 hsj
      rw [← hpref]
      exact (Nat.dvd_mod_iff hdvd).mpr h.1
    · rfl
  have hpow_j : 2 ^ s * 2 ^ (j - s) = 2 ^ j := by rw [← pow_add, Nat.add_sub_of_le hsj]
  have hW_eq : ∀ a' : Fin (2 ^ (j - s)),
      W_pref S j ⟨2 ^ s * a'.val, by rw [← hpow_j]; exact Nat.mul_lt_mul_of_pos_left a'.isLt (Nat.two_pow_pos s)⟩ =
      W_pref Z (j - s) a' := by
    intro a'
    let a : Fin (2 ^ j) := ⟨2 ^ s * a'.val, by rw [← hpow_j]; exact Nat.mul_lt_mul_of_pos_left a'.isLt (Nat.two_pow_pos s)⟩
    unfold W_pref
    have hfilt : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a), S.p x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a ∧ 2 ^ s ∣ x.val ∧ x.val / 2 ^ s < 2 ^ (2 ^ t)), S.p x := by
      symm
      apply Finset.sum_subset
      · intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
      · intro x hx hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hnot
        dsimp [S, shiftPMF_gen]
        split_ifs with h
        · exfalso; exact hnot ⟨hx, h⟩
        · rfl
    rw [hfilt]
    apply Finset.sum_bij (fun x hx => ⟨x.val / 2 ^ s, (Finset.mem_filter.mp hx).2.2.2⟩)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, prefMod]
      have hpref : x.val % 2 ^ j = 2 ^ s * a'.val := congrArg Fin.val h.1
      rw [← hpow_j, ← Nat.mul_div_cancel' h.2.1, Nat.mul_mod_mul_left] at hpref
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) hpref
    · intro x hx y hy heq
      have hxd := (Finset.mem_filter.mp hx).2.2.1
      have hyd := (Finset.mem_filter.mp hy).2.2.1
      have hdiv : x.val / 2 ^ s = y.val / 2 ^ s := congrArg Fin.val heq
      apply Fin.ext; rw [← Nat.mul_div_cancel' hxd, ← Nat.mul_div_cancel' hyd, hdiv]
    · intro z hz
      have hlt : 2 ^ s * z.val < 2 ^ k := by
        calc 2 ^ s * z.val < 2 ^ s * 2 ^ (2 ^ t) := Nat.mul_lt_mul_of_pos_left z.isLt (Nat.two_pow_pos s)
          _ = 2 ^ (s + 2 ^ t) := (pow_add 2 s (2 ^ t)).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hst
      have hz_pref : z.val % 2 ^ (j - s) = a'.val := congrArg Fin.val (Finset.mem_filter.mp hz).2
      refine ⟨⟨2 ^ s * z.val, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, Nat.dvd_mul_right _ _, by rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)]; exact z.isLt⟩
        apply Fin.ext; dsimp [prefMod, a]; rw [← hpow_j, Nat.mul_mod_mul_left, hz_pref]
      · apply Fin.ext; dsimp only; exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2.2
      dsimp [S, shiftPMF_gen]; simp [h]
  have hW1_eq : ∀ a' : Fin (2 ^ (j - s)),
      W_bit1 S j ⟨2 ^ s * a'.val, by rw [← hpow_j]; exact Nat.mul_lt_mul_of_pos_left a'.isLt (Nat.two_pow_pos s)⟩ =
      W_bit1 Z (j - s) a' := by
    intro a'
    let a : Fin (2 ^ j) := ⟨2 ^ s * a'.val, by rw [← hpow_j]; exact Nat.mul_lt_mul_of_pos_left a'.isLt (Nat.two_pow_pos s)⟩
    unfold W_bit1
    have hfilt : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => prefMod k j x = a ∧ bitAt k j x = true), S.p x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ k) => (prefMod k j x = a ∧ bitAt k j x = true) ∧ 2 ^ s ∣ x.val ∧ x.val / 2 ^ s < 2 ^ (2 ^ t)), S.p x := by
      symm
      apply Finset.sum_subset
      · intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
      · intro x hx hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hnot
        dsimp [S, shiftPMF_gen]
        split_ifs with h
        · exfalso; exact hnot ⟨hx, h⟩
        · rfl
    rw [hfilt]
    apply Finset.sum_bij (fun x hx => ⟨x.val / 2 ^ s, (Finset.mem_filter.mp hx).2.2.2⟩)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · apply Fin.ext; dsimp [prefMod]
        have hpref : x.val % 2 ^ j = 2 ^ s * a'.val := congrArg Fin.val h.1.1
        rw [← hpow_j, ← Nat.mul_div_cancel' h.2.1, Nat.mul_mod_mul_left] at hpref
        exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) hpref
      · have hbit := h.1.2
        simp only [bitAt] at hbit ⊢
        rw [← hpow_j] at hbit
        rw [Nat.div_div_eq_div_mul]
        exact hbit
    · intro x hx y hy heq
      have hxd := (Finset.mem_filter.mp hx).2.2.1
      have hyd := (Finset.mem_filter.mp hy).2.2.1
      have hdiv : x.val / 2 ^ s = y.val / 2 ^ s := congrArg Fin.val heq
      apply Fin.ext; rw [← Nat.mul_div_cancel' hxd, ← Nat.mul_div_cancel' hyd, hdiv]
    · intro z hz
      have hlt : 2 ^ s * z.val < 2 ^ k := by
        calc 2 ^ s * z.val < 2 ^ s * 2 ^ (2 ^ t) := Nat.mul_lt_mul_of_pos_left z.isLt (Nat.two_pow_pos s)
          _ = 2 ^ (s + 2 ^ t) := (pow_add 2 s (2 ^ t)).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hst
      have hz_mem := (Finset.mem_filter.mp hz).2
      have hz_pref : z.val % 2 ^ (j - s) = a'.val := congrArg Fin.val hz_mem.1
      refine ⟨⟨2 ^ s * z.val, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, Nat.dvd_mul_right _ _, by rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)]; exact z.isLt⟩
        · apply Fin.ext; dsimp [prefMod, a]; rw [← hpow_j, Nat.mul_mod_mul_left, hz_pref]
        · have hbit := hz_mem.2
          simp only [bitAt] at hbit ⊢
          rw [← hpow_j, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos s)]
          exact hbit
      · apply Fin.ext; dsimp only; exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2.2
      dsimp [S, shiftPMF_gen]; simp [h]
  unfold condBitEnt
  have hfilt_a : (∑ a : Fin (2 ^ j), W_pref S j a * Real.binEntropy (q_bit S j a)) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (2 ^ j) => 2 ^ s ∣ a.val),
        W_pref S j a * Real.binEntropy (q_bit S j a) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    rw [hW_zero a hnot, zero_mul]
  rw [hfilt_a]
  apply Finset.sum_bij (fun a _ => ⟨a.val / 2 ^ s, by
      have ha_lt : a.val < 2 ^ s * 2 ^ (j - s) := by rw [hpow_j]; exact a.isLt
      exact Nat.div_lt_of_lt_mul ha_lt⟩)
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb heq
    have had := (Finset.mem_filter.mp ha).2
    have hbd := (Finset.mem_filter.mp hb).2
    have hdiv : a.val / 2 ^ s = b.val / 2 ^ s := congrArg Fin.val heq
    apply Fin.ext; rw [← Nat.mul_div_cancel' had, ← Nat.mul_div_cancel' hbd, hdiv]
  · intro a' _
    refine ⟨⟨2 ^ s * a'.val, by rw [← hpow_j]; exact Nat.mul_lt_mul_of_pos_left a'.isLt (Nat.two_pow_pos s)⟩, ?_, ?_⟩
    · simp
    · apply Fin.ext; dsimp only; exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)
  · intro a ha
    have had := (Finset.mem_filter.mp ha).2
    let a' : Fin (2 ^ (j - s)) := ⟨a.val / 2 ^ s, by
      have ha_lt : a.val < 2 ^ s * 2 ^ (j - s) := by rw [hpow_j]; exact a.isLt
      exact Nat.div_lt_of_lt_mul ha_lt⟩
    have ha_eq : a = ⟨2 ^ s * a'.val, by rw [← hpow_j]; exact Nat.mul_lt_mul_of_pos_left a'.isLt (Nat.two_pow_pos s)⟩ := by
      apply Fin.ext; dsimp [a']; exact (Nat.mul_div_cancel' had).symm
    rw [ha_eq]
    dsimp [q_bit]
    rw [hW_eq a', hW1_eq a']
    have hdiv : (⟨2 ^ s * a'.val / 2 ^ s, by
        have ha_lt : 2 ^ s * a'.val < 2 ^ s * 2 ^ (j - s) := Nat.mul_lt_mul_of_pos_left a'.isLt (Nat.two_pow_pos s)
        exact Nat.div_lt_of_lt_mul ha_lt⟩ : Fin (2 ^ (j - s))) = a' :=
      Fin.ext (Nat.mul_div_cancel_left _ (Nat.two_pow_pos s))
    rw [hdiv]

/-! ## Part 3: Scale Entropy Density `g_kt`, `SigmaStar`, and 4-Regime Upper Bound (Lemma 3A*) -/

/-- Entropy density per bit (in nats) of `Z_{k,t}`: `(log 2 + (1/2) log |D_kt k t|) / 2^t`. -/
noncomputable def g_kt (k t : ℕ) : ℝ :=
  (Real.log 2 + Real.log ((D_kt k t).card : ℝ) / 2) / ((2 ^ t : ℕ) : ℝ)

lemma g_kt_lower_trivial (k t : ℕ) :
    Real.log 2 / ((2 ^ t : ℕ) : ℝ) ≤ g_kt k t := by
  unfold g_kt
  have h1 : (1 : ℝ) ≤ ((D_kt k t).card : ℝ) := by exact_mod_cast card_cand0_le_D_kt k t
  have hlog_nn : 0 ≤ Real.log ((D_kt k t).card : ℝ) := Real.log_nonneg h1
  have hpow_pos : (0 : ℝ) < ((2 ^ t : ℕ) : ℝ) := by positivity
  exact div_le_div_of_nonneg_right (by linarith) hpow_pos.le

lemma g_kt_pos (k t : ℕ) : 0 < g_kt k t := by
  have h1 : 0 < Real.log 2 / ((2 ^ t : ℕ) : ℝ) := div_pos (Real.log_pos (by norm_num)) (by positivity)
  exact lt_of_lt_of_le h1 (g_kt_lower_trivial k t)

lemma g_kt_le_log_two {k t : ℕ} (hk : 2 ≤ k) (ht : t < numScales k) :
    g_kt k t ≤ Real.log 2 := by
  unfold g_kt
  set m := 2 ^ t
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hcard_le : ((D_kt k t).card : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
    exact_mod_cast card_D_kt_le hk ht
  have hcard_pos : (0 : ℝ) < ((D_kt k t).card : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (card_cand0_le_D_kt k t))
  have hlog_le : Real.log ((D_kt k t).card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log ((D_kt k t).card : ℝ) ≤ Real.log ((2 : ℝ) ^ (m - 1)) :=
          Real.log_le_log hcard_pos hcard_le
      _ = ((m - 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (m - 1)
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    have : m - 1 + 1 = m := Nat.sub_add_cancel hm1
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast this
    linarith
  rw [hm_sub] at hlog_le
  rw [div_le_iff₀ hm_pos]
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

lemma g_kt_le_one {k t : ℕ} (hk : 2 ≤ k) (ht : t < numScales k) :
    g_kt k t ≤ 1 := by
  have h1 := g_kt_le_log_two hk ht
  have h2 := Real.log_two_lt_d9
  linarith

/-- The log-harmonic scale sum `SigmaStar k = ∑ t < numScales k, psiNat (g_kt k t)`. -/
noncomputable def SigmaStar (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (numScales k), psiNat (g_kt k t)

lemma SigmaStar_ge_two {k : ℕ} (hk : 2 ≤ k) : (2 : ℝ) ≤ SigmaStar k := by
  have h0_mem : 0 ∈ Finset.range (numScales k) := by
    rw [Finset.mem_range]; unfold numScales; omega
  have hterm : psiNat (g_kt k 0) ≤ SigmaStar k := by
    unfold SigmaStar
    apply Finset.single_le_sum (f := fun t => psiNat (g_kt k t)) (fun t ht => ?_) h0_mem
    rw [Finset.mem_range] at ht
    exact (psiNat_pos (g_kt_pos k t) (g_kt_le_one hk ht)).le
  have hge : psiNat (Real.log 2) ≤ psiNat (g_kt k 0) :=
    psiNat_anti (g_kt_pos k 0) (g_kt_le_log_two hk (by unfold numScales; omega))
      (by linarith [Real.log_two_lt_d9])
  have hpsi_ge2 : (2 : ℝ) ≤ psiNat (Real.log 2) := by
    unfold psiNat
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog2_pos]
    -- Need 2 * log 2 ≤ log (4 / log 2) ↔ log 4 ≤ log (4 / log 2) ↔ 4 ≤ 4 / log 2 ↔ log 2 ≤ 1
    have hlog4 : 2 * Real.log 2 = Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [hlog4]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hlog2_pos]
    linarith [Real.log_two_lt_d9]
  linarith

lemma SigmaStar_pos {k : ℕ} (hk : 2 ≤ k) : 0 < SigmaStar k :=
  lt_of_lt_of_le (by norm_num) (SigmaStar_ge_two hk)

/-- Elementary harmonic sum bound: `∑ u ∈ Finset.Icc 1 U, 1 / (u : ℝ) ≤ 1 + Real.log U` for `U ≥ 1`. -/
lemma harmonic_sum_le_one_add_log {U : ℕ} (hU : 1 ≤ U) :
    ∑ u ∈ Finset.Icc 1 U, (1 : ℝ) / (u : ℝ) ≤ 1 + Real.log (U : ℝ) := by
  induction U, hU using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h1 : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        rw [hcast]; field_simp [show (m : ℝ) + 1 ≠ 0 by linarith]; ring
      linarith
    linarith

/-- Helper: `1 < Real.log (Real.log (k + 16))` for all `k ≥ 2`. -/
lemma one_lt_log_log_add16 {k : ℕ} (hk : 2 ≤ k) :
    1 < Real.log (Real.log ((k : ℝ) + 16)) := by
  have h16 : (16 : ℝ) < (k : ℝ) + 16 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
  have hexp_lt : Real.exp 1 < Real.log ((k : ℝ) + 16) := by
    have h1 := Real.exp_one_lt_d9
    have h2 := Real.log_two_gt_d9
    have h3 : Real.log (16 : ℝ) < Real.log ((k : ℝ) + 16) := Real.log_lt_log (by norm_num) h16
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp_lt

/-- Helper: `oddPrimeCounting y ≥ c0 * y / log y` for all `y ≥ 3`, with `0 < c0 ≤ 1/4`. -/
lemma oddPrimeCounting_lower :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 1 / 4 ∧
      ∀ y : ℕ, 3 ≤ y → c0 * (y : ℝ) / Real.log (y : ℝ) ≤ (oddPrimeCounting y : ℝ) := by
  rcases prime_counting_lower with ⟨c0_raw, hc0_raw, hpi⟩
  refine ⟨min (c0_raw / 2) (1 / 4), by positivity, min_le_right _ _, ?_⟩
  intro y hy
  have hpi_y := hpi y (by omega)
  have hpi3 : 2 ≤ Nat.primeCounting y := by
    have h1 : Nat.primeCounting 3 = 2 := by decide
    exact h1 ▸ Nat.monotone_primeCounting hy
  have hodd := oddPrimeCounting_eq_primeCounting_sub_one (by omega : 2 ≤ y)
  have hhalf : (Nat.primeCounting y : ℝ) / 2 ≤ (oddPrimeCounting y : ℝ) := by
    have hcast : (oddPrimeCounting y : ℝ) + 1 = (Nat.primeCounting y : ℝ) := by exact_mod_cast hodd
    have h2 : (2 : ℝ) ≤ (Nat.primeCounting y : ℝ) := by exact_mod_cast hpi3
    linarith
  have hlog_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hc0_le : min (c0_raw / 2) (1 / 4) ≤ c0_raw / 2 := min_le_left _ _
  have h1 : min (c0_raw / 2) (1 / 4) * (y : ℝ) / Real.log (y : ℝ) ≤
      (c0_raw * (y : ℝ) / Real.log (y : ℝ)) / 2 := by
    rw [div_div, div_le_div_iff₀ hlog_pos (by positivity)]
    have hy_nn : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    have hyl_nn : 0 ≤ (y : ℝ) * Real.log (y : ℝ) := mul_nonneg hy_nn hlog_pos.le
    nlinarith
  linarith

/-- Helper: `m ≤ 2 ^ (m / 8)` for `m ≥ 64` (copied locally to avoid circular dependency with `MainTheorem`). -/
private lemma nat_le_two_pow_div_eight_aux {m : ℕ} (hm : 64 ≤ m) : m ≤ 2 ^ (m / 8) := by
  have hm8 : 8 ≤ m / 8 := by omega
  have hpow : ∀ r, 8 ≤ r → 8 * r + 7 ≤ 2 ^ r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => norm_num
    | succ r hr ih => rw [pow_succ, mul_comm]; omega
  have h1 := hpow (m / 8) hm8
  omega

private lemma sum_union_le_of_nonneg {A B : Finset ℕ} {f : ℕ → ℝ}
    (hA : ∀ x ∈ A, 0 ≤ f x) (_hB : ∀ x ∈ B, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x :=
    Finset.sum_nonneg fun x hx => hA x (Finset.mem_inter.mp hx).1
  linarith

set_option maxHeartbeats 2000000 in
/-- **Lemma 3A* Part 2**: `SigmaStar k ≤ C_sig * log (k + 2) * (log (log (k + 16)))^2` for all `k ≥ 2`. -/
theorem SigmaStar_le :
    ∃ C_sig : ℝ, 0 < C_sig ∧ ∀ k : ℕ, 2 ≤ k →
      SigmaStar k ≤ C_sig * Real.log ((k : ℝ) + 2) * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 := by
  rcases oddPrimeCounting_lower with ⟨c0, hc0_pos, hc0_le, hodd_pi⟩
  rcases prefix_entropy_rate_lower with ⟨c1_raw, hc1_raw, hpref⟩
  set c1 : ℝ := min c1_raw (1 / 2)
  have hc1_pos : 0 < c1 := by positivity
  have hc1_le : c1 ≤ 1 / 2 := min_le_right _ _
  set M0 : ℕ := max 64 (8 * (Nat.ceil (Real.log (1 / c0) / Real.log 2) + 1))
  have hM0_64 : 64 ≤ M0 := le_max_left _ _
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast (by omega : 0 < M0)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  -- Explicit regime constants
  set K0 : ℝ := ((M0 : ℝ) + 1) * psiNat (Real.log 2 / (M0 : ℝ))
  set K1 : ℝ := 6 * psiNat (Real.log 2 / 8)
  set K2 : ℝ := 200
  set N3 : ℕ := Nat.ceil (Real.log (4 / c0) / Real.log 2) + 2
  set K3 : ℝ := (N3 : ℝ) * (1 / (c1 * Real.log 2)) * (Real.log (4 / (c1 * Real.log 2)) + 2)
  have hK0_nn : 0 ≤ K0 := by
    have h1 : 0 < Real.log 2 / (M0 : ℝ) := div_pos hlog2_pos hM0_pos
    have h2 : Real.log 2 / (M0 : ℝ) ≤ 1 := by
      rw [div_le_one hM0_pos]; have : (1 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast (by omega : 1 ≤ M0)
      linarith
    exact mul_nonneg (by positivity) (psiNat_pos h1 h2).le
  have hK1_nn : 0 ≤ K1 := by
    have h1 : 0 < Real.log 2 / 8 := by positivity
    have h2 : Real.log 2 / 8 ≤ 1 := by linarith
    exact mul_nonneg (by norm_num) (psiNat_pos h1 h2).le
  have hK3_nn : 0 ≤ K3 := by
    have h4c1 : 1 ≤ 4 / (c1 * Real.log 2) := by
      rw [one_le_div (by positivity)]; nlinarith
    have hlog_nn : 0 ≤ Real.log (4 / (c1 * Real.log 2)) := Real.log_nonneg h4c1
    positivity
  refine ⟨K0 + K1 + K2 + K3 + 1, by positivity, ?_⟩
  intro k hk
  set x : ℕ := (k + 1) / 4
  set Φ : ℝ := Real.log ((k : ℝ) + 2) * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2
  have hlogk_ge1 : 1 < Real.log ((k : ℝ) + 2) := by
    have h4 : (4 : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ k + 2)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have := Real.log_two_gt_d9
    linarith [Real.log_le_log (by norm_num) h4]
  have hll_gt1 : 1 < Real.log (Real.log ((k : ℝ) + 16)) := one_lt_log_log_add16 hk
  have hΦ_gt1 : 1 < Φ := by dsimp [Φ]; nlinarith
  -- Partition Finset.range (numScales k) into 4 regimes (cover suffices since psiNat > 0)
  let S := Finset.range (numScales k)
  let R0 := S.filter (fun t => 2 ^ t < M0)
  let R1 := S.filter (fun t => M0 ≤ 2 ^ t ∧ ((2 ^ t : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log (x : ℝ))
  let R2 := S.filter (fun t => M0 ≤ 2 ^ t ∧ 2 * Real.log (x : ℝ) < ((2 ^ t : ℕ) : ℝ) * Real.log 2 ∧
      ((2 ^ t : ℕ) : ℝ) ≤ (c0 / 2) * (x : ℝ))
  let R3 := S.filter (fun t => M0 ≤ 2 ^ t ∧ (c0 / 2) * (x : ℝ) < ((2 ^ t : ℕ) : ℝ))
  have hcover : S ⊆ R0 ∪ (R1 ∪ (R2 ∪ R3)) := by
    intro t ht
    simp only [Finset.mem_union, R0, R1, R2, R3, Finset.mem_filter]
    by_cases h0 : 2 ^ t < M0
    · exact Or.inl ⟨ht, h0⟩
    · push Not at h0
      by_cases h1 : ((2 ^ t : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log (x : ℝ)
      · exact Or.inr (Or.inl ⟨ht, h0, h1⟩)
      · push Not at h1
        by_cases h2 : ((2 ^ t : ℕ) : ℝ) ≤ (c0 / 2) * (x : ℝ)
        · exact Or.inr (Or.inr (Or.inl ⟨ht, h0, h1, h2⟩))
        · push Not at h2
          exact Or.inr (Or.inr (Or.inr ⟨ht, h0, h2⟩))
  have hpsi_nn : ∀ t ∈ S, 0 ≤ psiNat (g_kt k t) := fun t ht =>
    (psiNat_pos (g_kt_pos k t) (g_kt_le_one hk (Finset.mem_range.mp ht))).le
  have hsplit : SigmaStar k ≤
      (∑ t ∈ R0, psiNat (g_kt k t)) + (∑ t ∈ R1, psiNat (g_kt k t)) +
      (∑ t ∈ R2, psiNat (g_kt k t)) + (∑ t ∈ R3, psiNat (g_kt k t)) := by
    unfold SigmaStar
    have hsub_sum : ∑ t ∈ S, psiNat (g_kt k t) ≤ ∑ t ∈ R0 ∪ (R1 ∪ (R2 ∪ R3)), psiNat (g_kt k t) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hcover
      intro t ht _
      have htS : t ∈ S := by
        simp only [Finset.mem_union, R0, R1, R2, R3, Finset.mem_filter] at ht
        rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      exact hpsi_nn t htS
    have hnn_all : ∀ t ∈ R0 ∪ (R1 ∪ (R2 ∪ R3)), 0 ≤ psiNat (g_kt k t) := by
      intro t ht
      have htS : t ∈ S := by
        simp only [Finset.mem_union, R0, R1, R2, R3, Finset.mem_filter] at ht
        rcases ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      exact hpsi_nn t htS
    have hu1 : ∑ t ∈ R0 ∪ (R1 ∪ (R2 ∪ R3)), psiNat (g_kt k t) ≤
        (∑ t ∈ R0, psiNat (g_kt k t)) + ∑ t ∈ R1 ∪ (R2 ∪ R3), psiNat (g_kt k t) :=
      sum_union_le_of_nonneg (fun t ht => hnn_all t (Finset.mem_union_left _ ht))
        (fun t ht => hnn_all t (Finset.mem_union_right _ ht))
    have hu2 : ∑ t ∈ R1 ∪ (R2 ∪ R3), psiNat (g_kt k t) ≤
        (∑ t ∈ R1, psiNat (g_kt k t)) + ∑ t ∈ R2 ∪ R3, psiNat (g_kt k t) :=
      sum_union_le_of_nonneg (fun t ht => hnn_all t (Finset.mem_union_right _ (Finset.mem_union_left _ ht)))
        (fun t ht => hnn_all t (Finset.mem_union_right _ (Finset.mem_union_right _ ht)))
    have hu3 : ∑ t ∈ R2 ∪ R3, psiNat (g_kt k t) ≤
        (∑ t ∈ R2, psiNat (g_kt k t)) + ∑ t ∈ R3, psiNat (g_kt k t) :=
      sum_union_le_of_nonneg
        (fun t ht => hnn_all t (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ht))))
        (fun t ht => hnn_all t (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ht))))
    linarith
  -- Helper for Regimes 1-3: if t ∈ S and M0 ≤ 2^t then 32 ≤ x and x ≤ k
  have hx_ge32 : ∀ t ∈ S, M0 ≤ 2 ^ t → 32 ≤ x := by
    intro t ht hm
    have ht_lt : t < numScales k := Finset.mem_range.mp ht
    have hhalf := half_two_pow_le_quarter hk ht_lt
    omega
  -- Regime 0 bound: ≤ K0 * Φ
  have hR0 : ∑ t ∈ R0, psiNat (g_kt k t) ≤ K0 * Φ := by
    have hterm : ∀ t ∈ R0, psiNat (g_kt k t) ≤ psiNat (Real.log 2 / (M0 : ℝ)) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      have ht_lt : t < numScales k := Finset.mem_range.mp ht.1
      have hm_le : ((2 ^ t : ℕ) : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast ht.2.le
      have hge : Real.log 2 / (M0 : ℝ) ≤ g_kt k t :=
        le_trans (div_le_div_of_nonneg_left hlog2_pos.le (by positivity) hm_le) (g_kt_lower_trivial k t)
      exact psiNat_anti (div_pos hlog2_pos hM0_pos) hge (g_kt_le_one hk ht_lt)
    have hcard : R0.card ≤ M0 + 1 := by
      have hsub : R0 ⊆ Finset.range (M0 + 1) := by
        intro t ht
        rw [Finset.mem_filter] at ht
        rw [Finset.mem_range]
        have : t < 2 ^ t := Nat.lt_two_pow_self
        omega
      exact le_trans (Finset.card_le_card hsub) (by simp)
    calc ∑ t ∈ R0, psiNat (g_kt k t)
        ≤ ∑ _t ∈ R0, psiNat (Real.log 2 / (M0 : ℝ)) := Finset.sum_le_sum hterm
      _ = (R0.card : ℝ) * psiNat (Real.log 2 / (M0 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M0 : ℝ) + 1) * psiNat (Real.log 2 / (M0 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast hcard
          · exact (psiNat_pos (div_pos hlog2_pos hM0_pos) (by
              rw [div_le_one hM0_pos]; have : (1 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast (by omega : 1 ≤ M0)
              linarith)).le
      _ = K0 := rfl
      _ ≤ K0 * Φ := by nlinarith
  -- Regime 1 bound: ≤ K1 * Φ
  have hR1 : ∑ t ∈ R1, psiNat (g_kt k t) ≤ K1 * Φ := by
    have hterm : ∀ t ∈ R1, psiNat (g_kt k t) ≤ psiNat (Real.log 2 / 8) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      have ht_lt : t < numScales k := Finset.mem_range.mp ht.1
      set m := 2 ^ t
      have hm_ge_M0 : M0 ≤ m := ht.2.1
      have hm_64 : 64 ≤ m := le_trans hM0_64 hm_ge_M0
      have hx32 : 32 ≤ x := hx_ge32 t ht.1 hm_ge_M0
      set y := min (2 ^ m - 1) x
      have h2m_half_le_x : 2 ^ (m / 2) ≤ x := by
        have hlog_le : Real.log ((2 ^ (m / 2) : ℕ) : ℝ) ≤ Real.log (x : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          have hdiv : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
            have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
            have hcast : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
            linarith
          nlinarith [ht.2.2]
        have hpos1 : (0 : ℝ) < ((2 ^ (m / 2) : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
        have hle_r : ((2 ^ (m / 2) : ℕ) : ℝ) ≤ (x : ℝ) := (Real.log_le_log_iff hpos1 hpos2).mp hlog_le
        exact_mod_cast hle_r
      have h2m_half_lt : 2 ^ (m / 2) ≤ 2 ^ m - 1 := by
        have h1 : 2 ^ (m / 2) * 2 ≤ 2 ^ m := by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 1 ≤ 2 ^ (m / 2) := Nat.one_le_two_pow
        omega
      have hy_ge : 2 ^ (m / 2) ≤ y := le_min h2m_half_lt h2m_half_le_x
      have hy_ge3 : 3 ≤ y := by
        have : 2 ^ 2 ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hy_lt : y < 2 ^ m := by
        have : y ≤ 2 ^ m - 1 := min_le_left _ _
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
      have hcard_ge : c0 * (y : ℝ) / Real.log (y : ℝ) ≤ ((D_kt k t).card : ℝ) := by
        have h1 : (candA x m).card ≤ (D_kt k t).card := card_candA_le_D_kt k t
        have h2 : (candA x m).card = oddPrimeCounting y := by rfl
        have h3 : c0 * (y : ℝ) / Real.log (y : ℝ) ≤ (oddPrimeCounting y : ℝ) := hodd_pi y hy_ge3
        have h4 : (oddPrimeCounting y : ℝ) ≤ ((D_kt k t).card : ℝ) := by exact_mod_cast (h2 ▸ h1)
        linarith
      have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
      have hlogy_lt_m : Real.log (y : ℝ) ≤ (m : ℝ) := by
        have h1 : Real.log (y : ℝ) ≤ Real.log ((2 ^ m : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) (by exact_mod_cast hy_lt.le)
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      have hcard_ge2 : c0 * ((2 ^ (m / 2) : ℕ) : ℝ) / (m : ℝ) ≤ ((D_kt k t).card : ℝ) := by
        have h1 : c0 * ((2 ^ (m / 2) : ℕ) : ℝ) / (m : ℝ) ≤ c0 * (y : ℝ) / Real.log (y : ℝ) := by
          apply div_le_div₀ (by positivity)
          · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hy_ge) hc0_pos.le
          · exact hlogy_pos
          · exact hlogy_lt_m
        linarith
      have hm_even : m / 2 * 2 = m := by
        have ht1 : 1 ≤ t := by
          by_contra ht0; push Not at ht0
          have : t = 0 := by omega
          subst this; simp [m] at hm_64
        have h2 : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
        exact Nat.div_mul_cancel h2
      have hlog_card : (m : ℝ) * Real.log 2 / 4 ≤ Real.log ((D_kt k t).card : ℝ) := by
        have h1 : Real.log (c0 * ((2 ^ (m / 2) : ℕ) : ℝ) / (m : ℝ)) ≤ Real.log ((D_kt k t).card : ℝ) :=
          Real.log_le_log (by positivity) hcard_ge2
        rw [Real.log_div (by positivity) (by positivity),
            Real.log_mul hc0_pos.ne' (by positivity),
            Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
        have hm2_eq : ((m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := by
          have hcast : ((m / 2 : ℕ) : ℝ) * 2 = (m : ℝ) := by exact_mod_cast hm_even
          linarith
        rw [hm2_eq] at h1
        -- Bound Real.log m ≤ (m / 8) * Real.log 2
        have hlogm_le : Real.log (m : ℝ) ≤ (m : ℝ) / 8 * Real.log 2 := by
          have hpow := nat_le_two_pow_div_eight_aux hm_64
          have hle : Real.log (m : ℝ) ≤ Real.log ((2 ^ (m / 8) : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hpow)
          have hpow_log : Real.log ((2 ^ (m / 8) : ℕ) : ℝ) = ((m / 8 : ℕ) : ℝ) * Real.log 2 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          rw [hpow_log] at hle
          have hdiv8 : ((m / 8 : ℕ) : ℝ) ≤ (m : ℝ) / 8 := by
            have : 8 * (m / 8) ≤ m := Nat.mul_div_le m 8
            have hcast : (8 : ℝ) * ((m / 8 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
            linarith
          nlinarith
        -- Bound -Real.log c0 = Real.log (1 / c0) ≤ (m / 8) * Real.log 2
        have hlogc0_le : -Real.log c0 ≤ (m : ℝ) / 8 * Real.log 2 := by
          have hM0_c0 : 8 * (Nat.ceil (Real.log (1 / c0) / Real.log 2) + 1) ≤ m :=
            le_trans (le_max_right _ _) hm_ge_M0
          have hceil : Real.log (1 / c0) / Real.log 2 ≤ (Nat.ceil (Real.log (1 / c0) / Real.log 2) : ℝ) :=
            Nat.le_ceil _
          have hcast : (8 : ℝ) * ((Nat.ceil (Real.log (1 / c0) / Real.log 2) : ℝ) + 1) ≤ (m : ℝ) := by
            exact_mod_cast hM0_c0
          have hinv : Real.log (1 / c0) = -Real.log c0 := by rw [one_div, Real.log_inv]
          rw [div_le_iff₀ hlog2_pos] at hceil
          nlinarith
        linarith
      have hg_ge : Real.log 2 / 8 ≤ g_kt k t := by
        unfold g_kt
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        rw [div_le_div_iff₀ (by norm_num) hm_pos]
        nlinarith
      exact psiNat_anti (by positivity) hg_ge (g_kt_le_one hk ht_lt)
    have hcard_R1 : (R1.card : ℝ) ≤ 6 * Φ := by
      by_cases hne : R1.Nonempty
      · have hle_all : ∀ t ∈ R1, (t : ℝ) < 5 * Real.log (Real.log ((k : ℝ) + 16)) := by
          intro t ht
          rw [Finset.mem_filter] at ht
          have hx32 : 32 ≤ x := hx_ge32 t ht.1 ht.2.1
          have hx_le : (x : ℝ) ≤ (k : ℝ) + 16 := by exact_mod_cast (by omega : x ≤ k + 16)
          have hlogx_le : Real.log (x : ℝ) ≤ Real.log ((k : ℝ) + 16) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) hx_le
          have h2t_le : ((2 ^ t : ℕ) : ℝ) ≤ 4 * Real.log ((k : ℝ) + 16) := by
            have := Real.log_two_gt_d9
            nlinarith [ht.2.2]
          have hlog_2t : (t : ℝ) * Real.log 2 ≤ Real.log (4 * Real.log ((k : ℝ) + 16)) := by
            have h1 := Real.log_le_log (by positivity) h2t_le
            rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
          have hlog4 : Real.log (4 * Real.log ((k : ℝ) + 16)) =
              2 * Real.log 2 + Real.log (Real.log ((k : ℝ) + 16)) := by
            have hlogk16_pos : 0 < Real.log ((k : ℝ) + 16) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < k + 16))
            rw [Real.log_mul (by norm_num) hlogk16_pos.ne',
                show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
            ring
          have := Real.log_two_gt_d9
          nlinarith
        let N1 : ℕ := Nat.ceil (5 * Real.log (Real.log ((k : ℝ) + 16)))
        have hsub : R1 ⊆ Finset.range N1 := by
          intro t ht
          rw [Finset.mem_range]
          have hlt := hle_all t ht
          have hceil : 5 * Real.log (Real.log ((k : ℝ) + 16)) ≤ (N1 : ℝ) := Nat.le_ceil _
          exact_mod_cast lt_of_lt_of_le hlt hceil
        have hcard_le : (R1.card : ℝ) ≤ (N1 : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
        have hN1_lt : (N1 : ℝ) < 5 * Real.log (Real.log ((k : ℝ) + 16)) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have : (R1.card : ℝ) ≤ 6 * Real.log (Real.log ((k : ℝ) + 16)) := by linarith
        have : Real.log (Real.log ((k : ℝ) + 16)) ≤ Φ := by dsimp [Φ]; nlinarith
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp only [Finset.card_empty, Nat.cast_zero]; positivity
    calc ∑ t ∈ R1, psiNat (g_kt k t)
        ≤ ∑ _t ∈ R1, psiNat (Real.log 2 / 8) := Finset.sum_le_sum hterm
      _ = (R1.card : ℝ) * psiNat (Real.log 2 / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (6 * Φ) * psiNat (Real.log 2 / 8) := by
          apply mul_le_mul_of_nonneg_right hcard_R1
          exact (psiNat_pos (by positivity) (by linarith)).le
      _ = K1 * Φ := by dsimp [K1]; ring
  -- Regime 2 bound: ≤ K2 * Φ
  have hR2 : ∑ t ∈ R2, psiNat (g_kt k t) ≤ K2 * Φ := by
    by_cases hne : R2.Nonempty
    · rcases hne with ⟨t_ex, ht_ex⟩
      rw [Finset.mem_filter] at ht_ex
      have hx32 : 32 ≤ x := hx_ge32 t_ex ht_ex.1 ht_ex.2.1
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hlogx_ge3 : (3 : ℝ) < Real.log (x : ℝ) := by
        have h32 : (32 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx32
        have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
          rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; ring
        have := Real.log_two_gt_d9
        linarith [Real.log_le_log (by norm_num) h32]
      have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
      -- Define t2 = Nat.log2 (Nat.floor ((c0 / 2) * x))
      set M_hi : ℕ := Nat.floor ((c0 / 2) * (x : ℝ))
      have hM_hi_ge64 : 64 ≤ M_hi := by
        have h1 : (64 : ℝ) ≤ ((2 ^ t_ex : ℕ) : ℝ) := by exact_mod_cast le_trans hM0_64 ht_ex.2.1
        have h2 : (64 : ℝ) ≤ (c0 / 2) * (x : ℝ) := le_trans h1 ht_ex.2.2.2
        exact Nat.le_floor h2
      set t2 : ℕ := Nat.log2 M_hi
      have h2t2_le : ((2 ^ t2 : ℕ) : ℝ) ≤ (c0 / 2) * (x : ℝ) := by
        have h1 : 2 ^ t2 ≤ M_hi := (Nat.le_log2 (by omega)).mp le_rfl
        exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
      have ht_le_t2 : ∀ t ∈ R2, t ≤ t2 := by
        intro t ht
        rw [Finset.mem_filter] at ht
        have hle_M : 2 ^ t ≤ M_hi := Nat.le_floor ht.2.2.2
        exact (Nat.le_log2 (by omega)).mpr hle_M
      have ht2_lt_2logx : (t2 : ℝ) ≤ 2 * Real.log (x : ℝ) := by
        have h2t2_lt_x : ((2 ^ t2 : ℕ) : ℝ) ≤ (x : ℝ) := by nlinarith
        have hlog := Real.log_le_log (by positivity) h2t2_lt_x
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
        have := Real.log_two_gt_d9
        nlinarith
      -- Pointwise bound on psiNat (g_kt k t) for t ∈ R2 in terms of u = t2 - t + 1
      have hpt : ∀ t ∈ R2,
          psiNat (g_kt k t) ≤
            (10 * Real.log (x : ℝ) * Real.log (40 * Real.log (x : ℝ))) * (1 / ((t2 - t + 1 : ℕ) : ℝ)) := by
        intro t ht
        rw [Finset.mem_filter] at ht
        have ht_lt : t < numScales k := Finset.mem_range.mp ht.1
        set m := 2 ^ t
        have hm_64 : 64 ≤ m := le_trans hM0_64 ht.2.1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        set s := Nat.log x (2 ^ m - 1)
        have h2m_ne : 2 ^ m - 1 ≠ 0 := by
          have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.one_le_two_pow)
          omega
        -- Bound s from below and above
        have hs_upper : (s : ℝ) < (m : ℝ) * Real.log 2 / Real.log (x : ℝ) := by
          have hpow : x ^ s < 2 ^ m := by
            have h1 : x ^ s ≤ 2 ^ m - 1 := Nat.pow_log_le_self x h2m_ne
            have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            omega
          have hlog : Real.log ((x ^ s : ℕ) : ℝ) < Real.log ((2 ^ m : ℕ) : ℝ) :=
            Real.log_lt_log (by positivity) (by exact_mod_cast hpow)
          rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at hlog
          rwa [lt_div_iff₀ hlogx_pos]
        have hs_lower1 : (m : ℝ) * Real.log 2 / Real.log (x : ℝ) ≤ (s : ℝ) + 1 := by
          have hpow : 2 ^ m ≤ x ^ (s + 1) := by
            have h1 : 2 ^ m - 1 < x ^ (s + 1) := Nat.lt_pow_succ_log_self (by omega) (2 ^ m - 1)
            omega
          have hlog : Real.log ((2 ^ m : ℕ) : ℝ) ≤ Real.log ((x ^ (s + 1) : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hpow)
          rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at hlog
          push_cast at hlog
          rwa [div_le_iff₀ hlogx_pos]
        have hs_ge2 : 2 ≤ s := by
          have h2 : (2 : ℝ) < (m : ℝ) * Real.log 2 / Real.log (x : ℝ) := by
            rw [lt_div_iff₀ hlogx_pos]; linarith [ht.2.2.1]
          have : (1 : ℝ) < (s : ℝ) := by linarith
          exact_mod_cast (by linarith : (1 : ℝ) < (s : ℝ))
        have hs_ge_half : (m : ℝ) * Real.log 2 / (2 * Real.log (x : ℝ)) ≤ (s : ℝ) := by
          have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
          have : ((s : ℝ) + 1) / 2 ≤ (s : ℝ) := by linarith
          linarith [show (m : ℝ) * Real.log 2 / (2 * Real.log (x : ℝ)) =
            ((m : ℝ) * Real.log 2 / Real.log (x : ℝ)) / 2 by ring]
        -- Check Candidate B validity: s ≤ oddPrimeCounting x
        have hN_ge : c0 * (x : ℝ) / Real.log (x : ℝ) ≤ (oddPrimeCounting x : ℝ) := hodd_pi x (by omega)
        have hN_div_s : c0 * (x : ℝ) / (m : ℝ) ≤ (oddPrimeCounting x : ℝ) / (s : ℝ) := by
          have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
          rw [div_le_div_iff₀ hm_pos hs_pos]
          have hs_lt_m : (s : ℝ) * Real.log (x : ℝ) ≤ (m : ℝ) := by
            have h1 : (s : ℝ) * Real.log (x : ℝ) < (m : ℝ) * Real.log 2 := (lt_div_iff₀ hlogx_pos).mp hs_upper
            nlinarith
          have h2 : c0 * (x : ℝ) ≤ (oddPrimeCounting x : ℝ) * Real.log (x : ℝ) := (div_le_iff₀ hlogx_pos).mp hN_ge
          nlinarith
        have h2_le_cxm : (2 : ℝ) ≤ c0 * (x : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]; linarith [ht.2.2.2]
        have hs_le_N : s ≤ oddPrimeCounting x := by
          have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
          have h1 : (2 : ℝ) ≤ (oddPrimeCounting x : ℝ) / (s : ℝ) := le_trans h2_le_cxm hN_div_s
          rw [le_div_iff₀ hs_pos] at h1
          exact_mod_cast (by linarith : (s : ℝ) ≤ (oddPrimeCounting x : ℝ))
        -- Apply Candidate B cardinality & pow_le_pow_mul_choose'
        have hcard_B : ((oddPrimeCounting x : ℝ) / (s : ℝ)) ^ s ≤ ((D_kt k t).card : ℝ) := by
          have h1 := card_candB (x := x) (m := m) (by omega) (by omega) hs_le_N
          have h2 := card_candB_le_D_kt k t
          have h3 : (oddPrimeCounting x) ^ s ≤ s ^ s * Nat.choose (oddPrimeCounting x) s :=
            pow_le_pow_mul_choose' hs_le_N
          have h3r : ((oddPrimeCounting x : ℝ)) ^ s ≤ ((s : ℝ)) ^ s * ((Nat.choose (oddPrimeCounting x) s : ℕ) : ℝ) := by
            exact_mod_cast h3
          have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
          have hdiv : ((oddPrimeCounting x : ℝ) / (s : ℝ)) ^ s ≤ ((Nat.choose (oddPrimeCounting x) s : ℕ) : ℝ) := by
            rw [div_pow, div_le_iff₀ (pow_pos hs_pos s)]
            linarith
          have h4 : ((Nat.choose (oddPrimeCounting x) s : ℕ) : ℝ) ≤ ((D_kt k t).card : ℝ) := by
            exact_mod_cast (h1 ▸ h2)
          linarith
        have hcard_ge_pow : (c0 * (x : ℝ) / (m : ℝ)) ^ s ≤ ((D_kt k t).card : ℝ) :=
          le_trans (pow_le_pow_left₀ (by positivity) hN_div_s s) hcard_B
        -- Bound c0 * x / m ≥ 2^(t2 - t + 1)
        set u := t2 - t + 1
        have ht_le : t ≤ t2 := ht_le_t2 t (Finset.mem_filter.mpr ht)
        have hcxm_ge_2u : ((2 ^ u : ℕ) : ℝ) ≤ c0 * (x : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]
          have hpow : 2 ^ u * m = 2 * 2 ^ t2 := by
            dsimp [u, m]; rw [← pow_add, show t2 - t + 1 + t = t2 + 1 by omega, pow_succ, mul_comm]
          have hcast : ((2 ^ u : ℕ) : ℝ) * (m : ℝ) = 2 * ((2 ^ t2 : ℕ) : ℝ) := by exact_mod_cast hpow
          linarith
        have hlog_card_ge : (s : ℝ) * ((u : ℝ) * Real.log 2) ≤ Real.log ((D_kt k t).card : ℝ) := by
          have h1 : Real.log ((c0 * (x : ℝ) / (m : ℝ)) ^ s) ≤ Real.log ((D_kt k t).card : ℝ) :=
            Real.log_le_log (by positivity) hcard_ge_pow
          rw [Real.log_pow] at h1
          have h2 : (u : ℝ) * Real.log 2 ≤ Real.log (c0 * (x : ℝ) / (m : ℝ)) := by
            have h3 := Real.log_le_log (by positivity) hcxm_ge_2u
            rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h3
          have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          nlinarith
        have hg_ge : (u : ℝ) / (10 * Real.log (x : ℝ)) ≤ g_kt k t := by
          unfold g_kt
          have hlog_div : (u : ℝ) / (10 * Real.log (x : ℝ)) ≤ Real.log ((D_kt k t).card : ℝ) / (2 * (m : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hlog2_sq : (4 / 10 : ℝ) ≤ (Real.log 2) ^ 2 := by
              have := Real.log_two_gt_d9; nlinarith
            have hstep1 : (m : ℝ) * (Real.log 2) ^ 2 * (u : ℝ) / (2 * Real.log (x : ℝ)) ≤
                Real.log ((D_kt k t).card : ℝ) := by
              have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
              have hmul := mul_le_mul_of_nonneg_right hs_ge_half (mul_nonneg hu_nn hlog2_pos.le)
              calc (m : ℝ) * (Real.log 2) ^ 2 * (u : ℝ) / (2 * Real.log (x : ℝ))
                  = (m : ℝ) * Real.log 2 / (2 * Real.log (x : ℝ)) * ((u : ℝ) * Real.log 2) := by ring
                _ ≤ (s : ℝ) * ((u : ℝ) * Real.log 2) := hmul
                _ ≤ Real.log ((D_kt k t).card : ℝ) := hlog_card_ge
            have hstep2 : (m : ℝ) * (Real.log 2) ^ 2 * (u : ℝ) ≤
                2 * Real.log (x : ℝ) * Real.log ((D_kt k t).card : ℝ) := by
              have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log (x : ℝ))).mp hstep1
              linarith
            have hmu_nn : (0 : ℝ) ≤ (m : ℝ) * (u : ℝ) := mul_nonneg hm_pos.le (Nat.cast_nonneg u)
            nlinarith
          have hlog_le_g : Real.log ((D_kt k t).card : ℝ) / (2 * (m : ℝ)) ≤
              (Real.log 2 + Real.log ((D_kt k t).card : ℝ) / 2) / (m : ℝ) := by
            have hrew : Real.log ((D_kt k t).card : ℝ) / (2 * (m : ℝ)) =
                (Real.log ((D_kt k t).card : ℝ) / 2) / (m : ℝ) := by ring
            rw [hrew]
            exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
          linarith
        have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
        have hv_pos : 0 < (u : ℝ) / (10 * Real.log (x : ℝ)) := div_pos hu_pos (by positivity)
        have hpsi_le := psiNat_anti hv_pos hg_ge (g_kt_le_one hk ht_lt)
        -- Simplify psiNat (u / (10 * log x))
        have hpsi_simp : psiNat ((u : ℝ) / (10 * Real.log (x : ℝ))) ≤
            (10 * Real.log (x : ℝ) * Real.log (40 * Real.log (x : ℝ))) * (1 / (u : ℝ)) := by
          unfold psiNat
          have hdiv_eq : 4 / ((u : ℝ) / (10 * Real.log (x : ℝ))) = 40 * Real.log (x : ℝ) / (u : ℝ) := by
            field_simp [hu_pos.ne', hlogx_pos.ne']; ring
          rw [hdiv_eq]
          have hlog_le : Real.log (40 * Real.log (x : ℝ) / (u : ℝ)) ≤ Real.log (40 * Real.log (x : ℝ)) := by
            apply Real.log_le_log (by positivity)
            exact div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ u))
          have hmul_eq : Real.log (40 * Real.log (x : ℝ) / (u : ℝ)) / ((u : ℝ) / (10 * Real.log (x : ℝ))) =
              (10 * Real.log (x : ℝ) * Real.log (40 * Real.log (x : ℝ) / (u : ℝ))) * (1 / (u : ℝ)) := by
            field_simp [hu_pos.ne', hlogx_pos.ne']
          rw [hmul_eq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (by positivity)
        exact le_trans hpsi_le hpsi_simp
      -- Sum over R2 by injecting t ↦ t2 - t + 1 into Icc 1 (t2 + 1)
      have hsum_R2 : ∑ t ∈ R2, psiNat (g_kt k t) ≤
          (10 * Real.log (x : ℝ) * Real.log (40 * Real.log (x : ℝ))) *
            (∑ u ∈ Finset.Icc 1 (t2 + 1), (1 : ℝ) / (u : ℝ)) := by
        calc ∑ t ∈ R2, psiNat (g_kt k t)
            ≤ ∑ t ∈ R2, (10 * Real.log (x : ℝ) * Real.log (40 * Real.log (x : ℝ))) *
                (1 / ((t2 - t + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hpt
          _ = (10 * Real.log (x : ℝ) * Real.log (40 * Real.log (x : ℝ))) *
                (∑ t ∈ R2, (1 : ℝ) / ((t2 - t + 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
          _ ≤ (10 * Real.log (x : ℝ) * Real.log (40 * Real.log (x : ℝ))) *
                (∑ u ∈ Finset.Icc 1 (t2 + 1), (1 : ℝ) / (u : ℝ)) := by
              have hcoef_nn : 0 ≤ 10 * Real.log (x : ℝ) * Real.log (40 * Real.log (x : ℝ)) := by
                have : 1 ≤ 40 * Real.log (x : ℝ) := by linarith
                exact mul_nonneg (by positivity) (Real.log_nonneg this)
              apply mul_le_mul_of_nonneg_left _ hcoef_nn
              have hinj : ∑ t ∈ R2, (1 : ℝ) / ((t2 - t + 1 : ℕ) : ℝ) =
                  ∑ u ∈ R2.image (fun t => t2 - t + 1), (1 : ℝ) / (u : ℝ) := by
                symm
                apply Finset.sum_image
                intro a ha b hb hab
                have ha_le := ht_le_t2 a ha
                have hb_le := ht_le_t2 b hb
                dsimp only at hab
                omega
              rw [hinj]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro u hu
                rw [Finset.mem_image] at hu
                rcases hu with ⟨t, ht, rfl⟩
                rw [Finset.mem_Icc]; omega
              · intro u _ _; positivity
      -- Bound each factor by log (k+2) and log (log (k+16))
      have hharm : ∑ u ∈ Finset.Icc 1 (t2 + 1), (1 : ℝ) / (u : ℝ) ≤ 1 + Real.log ((t2 + 1 : ℕ) : ℝ) :=
        harmonic_sum_le_one_add_log (by omega)
      have hlogx_le_k : Real.log (x : ℝ) ≤ Real.log ((k : ℝ) + 2) :=
        Real.log_le_log hx_pos (by exact_mod_cast (by omega : x ≤ k + 2))
      have hlogx_le_16 : Real.log (x : ℝ) ≤ Real.log ((k : ℝ) + 16) :=
        Real.log_le_log hx_pos (by exact_mod_cast (by omega : x ≤ k + 16))
      have hll_x : Real.log (Real.log (x : ℝ)) ≤ Real.log (Real.log ((k : ℝ) + 16)) :=
        Real.log_le_log hlogx_pos hlogx_le_16
      have hlog40 : Real.log (40 * Real.log (x : ℝ)) ≤ 5 * Real.log (Real.log ((k : ℝ) + 16)) := by
        rw [Real.log_mul (by norm_num) hlogx_pos.ne']
        have h40_lt : Real.log (40 : ℝ) < 4 := by
          have h64 : (40 : ℝ) < 2 ^ 6 := by norm_num
          have h1 : Real.log (40 : ℝ) < Real.log ((2 : ℝ) ^ 6) := Real.log_lt_log (by norm_num) h64
          rw [Real.log_pow] at h1
          -- 6 * log 2 ≈ 4.158, better: 40 < e^4 since e > 2.718 ⇒ e^4 > 54!
          have he := Real.exp_one_gt_d9
          have h40_e4 : (40 : ℝ) < Real.exp 4 := by
            have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
            rw [hpow]
            have hlt : (2.718 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
              pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
            linarith [show (40 : ℝ) < (2.718 : ℝ) ^ 4 by norm_num]
          have h2 := Real.log_lt_log (by norm_num) h40_e4
          rwa [Real.log_exp] at h2
        linarith
      have hharm_le : 1 + Real.log ((t2 + 1 : ℕ) : ℝ) ≤ 4 * Real.log (Real.log ((k : ℝ) + 16)) := by
        have ht2_1 : ((t2 + 1 : ℕ) : ℝ) ≤ 3 * Real.log ((k : ℝ) + 16) := by
          push_cast; linarith
        have hlog_t2 : Real.log ((t2 + 1 : ℕ) : ℝ) ≤ Real.log 3 + Real.log (Real.log ((k : ℝ) + 16)) := by
          have h1 := Real.log_le_log (by positivity) ht2_1
          have hlog16_pos : 0 < Real.log ((k : ℝ) + 16) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < k + 16))
          rwa [Real.log_mul (by norm_num) hlog16_pos.ne'] at h1
        have hlog3 : Real.log (3 : ℝ) < 2 := by
          have he := Real.exp_one_gt_d9
          have h3_e2 : (3 : ℝ) < Real.exp 2 := by
            have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            rw [this]; nlinarith
          have h2 := Real.log_lt_log (by norm_num) h3_e2
          rwa [Real.log_exp] at h2
        linarith
      have hcoef1_nn : 0 ≤ 10 * Real.log (x : ℝ) * Real.log (40 * Real.log (x : ℝ)) := by
        have : 1 ≤ 40 * Real.log (x : ℝ) := by linarith
        exact mul_nonneg (by positivity) (Real.log_nonneg this)
      calc ∑ t ∈ R2, psiNat (g_kt k t)
          ≤ (10 * Real.log (x : ℝ) * Real.log (40 * Real.log (x : ℝ))) *
              (1 + Real.log ((t2 + 1 : ℕ) : ℝ)) :=
            le_trans hsum_R2 (mul_le_mul_of_nonneg_left hharm hcoef1_nn)
        _ ≤ (10 * Real.log ((k : ℝ) + 2) * (5 * Real.log (Real.log ((k : ℝ) + 16)))) *
              (4 * Real.log (Real.log ((k : ℝ) + 16))) := by
            have h1 : 10 * Real.log (x : ℝ) * Real.log (40 * Real.log (x : ℝ)) ≤
                10 * Real.log ((k : ℝ) + 2) * (5 * Real.log (Real.log ((k : ℝ) + 16))) := by
              have hlog40_nn : 0 ≤ Real.log (40 * Real.log (x : ℝ)) := Real.log_nonneg (by linarith)
              exact mul_le_mul (by linarith) hlog40 hlog40_nn (by positivity)
            exact mul_le_mul h1 hharm_le (by positivity) (by positivity)
        _ = K2 * Φ := by dsimp [K2, Φ]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.sum_empty]; positivity
  -- Regime 3 bound: ≤ K3 * Φ
  have hR3 : ∑ t ∈ R3, psiNat (g_kt k t) ≤ K3 * Φ := by
    by_cases hne : R3.Nonempty
    · -- Bound R3.card ≤ N3
      let t_min := R3.min' hne
      have ht_min_mem : t_min ∈ R3 := Finset.min'_mem R3 hne
      have ht_min_prop := (Finset.mem_filter.mp ht_min_mem).2
      have hx32 : 32 ≤ x := hx_ge32 t_min (Finset.mem_filter.mp ht_min_mem).1 ht_min_prop.1
      have hcard_R3 : R3.card ≤ N3 := by
        have hsub : R3 ⊆ Finset.Ico t_min (t_min + N3) := by
          intro t ht
          rw [Finset.mem_Ico]
          have hge_min : t_min ≤ t := Finset.min'_le R3 t ht
          have ht_prop := Finset.mem_filter.mp ht
          have ht_lt : t < numScales k := Finset.mem_range.mp ht_prop.1
          have h2t_le_2x : 2 ^ t ≤ 2 * x := by
            have hhalf := half_two_pow_le_quarter hk ht_lt
            have hm_64 : 64 ≤ 2 ^ t := le_trans hM0_64 ht_prop.2.1
            have ht1 : 1 ≤ t := by
              by_contra h0; push Not at h0
              have : t = 0 := by omega
              subst this; simp at hm_64
            have h2dvd : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
            have : 2 ^ t / 2 * 2 = 2 ^ t := Nat.div_mul_cancel h2dvd
            omega
          have hpow_lt : ((2 ^ (t - t_min) : ℕ) : ℝ) < 4 / c0 := by
            have hmul : ((2 ^ (t - t_min) : ℕ) : ℝ) * ((2 ^ t_min : ℕ) : ℝ) = ((2 ^ t : ℕ) : ℝ) := by
              have : 2 ^ (t - t_min) * 2 ^ t_min = 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel hge_min]
              exact_mod_cast this
            have h1 : (c0 / 2) * (x : ℝ) < ((2 ^ t_min : ℕ) : ℝ) := ht_min_prop.2
            have h2 : ((2 ^ t : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast h2t_le_2x
            have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
            have hpow_pos : (0 : ℝ) < ((2 ^ (t - t_min) : ℕ) : ℝ) := by positivity
            rw [lt_div_iff₀ hc0_pos]
            nlinarith
          have hlog_diff : ((t - t_min : ℕ) : ℝ) * Real.log 2 < Real.log (4 / c0) := by
            have h1 := Real.log_lt_log (by positivity) hpow_lt
            rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
          have hdiff_lt : ((t - t_min : ℕ) : ℝ) < (N3 : ℝ) := by
            have h1 : ((t - t_min : ℕ) : ℝ) < Real.log (4 / c0) / Real.log 2 :=
              (lt_div_iff₀ hlog2_pos).mpr hlog_diff
            have h2 : Real.log (4 / c0) / Real.log 2 ≤ (Nat.ceil (Real.log (4 / c0) / Real.log 2) : ℝ) :=
              Nat.le_ceil _
            dsimp [N3]; push_cast; linarith
          have hdiff_nat : t - t_min < N3 := by exact_mod_cast hdiff_lt
          omega
        exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Ico]; omega)
      -- Pointwise bound via Candidate C
      have hterm : ∀ t ∈ R3, psiNat (g_kt k t) ≤
          (1 / (c1 * Real.log 2)) * (Real.log (4 / (c1 * Real.log 2)) + 2) * Φ := by
        intro t ht
        rw [Finset.mem_filter] at ht
        have ht_lt : t < numScales k := Finset.mem_range.mp ht.1
        set m := 2 ^ t
        have hm1 : 1 ≤ m := Nat.one_le_two_pow
        have hm_le_k : m ≤ k := two_pow_le_k_of_lt_numScales hk ht_lt
        have hg_ge : c1 * Real.log 2 / Real.log ((k : ℝ) + 2) ≤ g_kt k t := by
          have hC_card : (candC m).card = 2 ^ oddPrimeCounting (m / 2) :=
            card_divisors_oddPrimorial (m / 2)
          have hD_ge : ((2 ^ oddPrimeCounting (m / 2) : ℕ) : ℝ) ≤ ((D_kt k t).card : ℝ) := by
            exact_mod_cast (hC_card ▸ card_candC_le_D_kt k t)
          have hlog_ge : (oddPrimeCounting (m / 2) : ℝ) * Real.log 2 ≤ Real.log ((D_kt k t).card : ℝ) := by
            have h1 := Real.log_le_log (by positivity) hD_ge
            rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
          have hpr := hpref m hm1
          have hc1_le_raw : c1 ≤ c1_raw := min_le_left _ _
          have hlogm_le : Real.log ((m : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) :=
            Real.log_le_log (by positivity) (by exact_mod_cast (by omega : m + 2 ≤ k + 2))
          have hlogm_pos : 0 < Real.log ((m : ℝ) + 2) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < m + 2))
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hstep1 : c1 * (m : ℝ) / Real.log ((k : ℝ) + 2) ≤ 1 + (oddPrimeCounting (m / 2) : ℝ) / 2 := by
            calc c1 * (m : ℝ) / Real.log ((k : ℝ) + 2)
                ≤ c1_raw * (m : ℝ) / Real.log ((m : ℝ) + 2) :=
                  div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc1_le_raw hm_pos.le)
                    hlogm_pos hlogm_le
              _ ≤ 1 + (oddPrimeCounting (m / 2) : ℝ) / 2 := hpr
          unfold g_kt
          rw [div_le_div_iff₀ (by linarith) hm_pos]
          have hmul := mul_le_mul_of_nonneg_right hstep1 hlog2_pos.le
          have hmul2 : c1 * (m : ℝ) * Real.log 2 ≤ (1 + (oddPrimeCounting (m / 2) : ℝ) / 2) * Real.log 2 * Real.log ((k : ℝ) + 2) := by
            have := (div_le_iff₀ (by linarith : 0 < Real.log ((k : ℝ) + 2))).mp hstep1
            nlinarith
          nlinarith
        have hv_pos : 0 < c1 * Real.log 2 / Real.log ((k : ℝ) + 2) := div_pos (by positivity) (by linarith)
        have hpsi_le := psiNat_anti hv_pos hg_ge (g_kt_le_one hk ht_lt)
        have hpsi_simp : psiNat (c1 * Real.log 2 / Real.log ((k : ℝ) + 2)) ≤
            (1 / (c1 * Real.log 2)) * (Real.log (4 / (c1 * Real.log 2)) + 2) * Φ := by
          unfold psiNat
          have hlogk_pos : 0 < Real.log ((k : ℝ) + 2) := by linarith
          have hdiv_eq : 4 / (c1 * Real.log 2 / Real.log ((k : ℝ) + 2)) =
              (4 / (c1 * Real.log 2)) * Real.log ((k : ℝ) + 2) := by
            field_simp [hc1_pos.ne', hlog2_pos.ne', hlogk_pos.ne']
          rw [hdiv_eq, Real.log_mul (by positivity) hlogk_pos.ne']
          have hll_le : Real.log (Real.log ((k : ℝ) + 2)) ≤ Real.log (Real.log ((k : ℝ) + 16)) :=
            Real.log_le_log hlogk_pos (Real.log_le_log (by positivity) (by linarith))
          have hlog_bound : Real.log (4 / (c1 * Real.log 2)) + Real.log (Real.log ((k : ℝ) + 2)) ≤
              (Real.log (4 / (c1 * Real.log 2)) + 2) * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 := by
            have h4c1 : 1 ≤ 4 / (c1 * Real.log 2) := by rw [one_le_div (by positivity)]; nlinarith
            have hlog_nn : 0 ≤ Real.log (4 / (c1 * Real.log 2)) := Real.log_nonneg h4c1
            have hll_sq : 1 ≤ (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 := by nlinarith
            have hll_le_sq : Real.log (Real.log ((k : ℝ) + 16)) ≤ (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 := by nlinarith
            nlinarith
          have hrew : (Real.log (4 / (c1 * Real.log 2)) + Real.log (Real.log ((k : ℝ) + 2))) /
              (c1 * Real.log 2 / Real.log ((k : ℝ) + 2)) =
              (1 / (c1 * Real.log 2)) * Real.log ((k : ℝ) + 2) *
                (Real.log (4 / (c1 * Real.log 2)) + Real.log (Real.log ((k : ℝ) + 2))) := by
            field_simp [hc1_pos.ne', hlog2_pos.ne', hlogk_pos.ne']
          rw [hrew]
          dsimp [Φ]
          have h1 : 0 ≤ (1 / (c1 * Real.log 2)) * Real.log ((k : ℝ) + 2) := by positivity
          nlinarith
        exact le_trans hpsi_le hpsi_simp
      calc ∑ t ∈ R3, psiNat (g_kt k t)
          ≤ ∑ _t ∈ R3, (1 / (c1 * Real.log 2)) * (Real.log (4 / (c1 * Real.log 2)) + 2) * Φ :=
            Finset.sum_le_sum hterm
        _ = (R3.card : ℝ) * ((1 / (c1 * Real.log 2)) * (Real.log (4 / (c1 * Real.log 2)) + 2) * Φ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N3 : ℝ) * ((1 / (c1 * Real.log 2)) * (Real.log (4 / (c1 * Real.log 2)) + 2) * Φ) := by
            have h4c1 : 1 ≤ 4 / (c1 * Real.log 2) := by rw [one_le_div (by positivity)]; nlinarith
            have hlog_nn : 0 ≤ Real.log (4 / (c1 * Real.log 2)) := Real.log_nonneg h4c1
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_R3) (by positivity)
        _ = K3 * Φ := by dsimp [K3]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.sum_empty]; positivity
  -- Combine all 4 regimes
  have hcomb : SigmaStar k ≤ (K0 + K1 + K2 + K3) * Φ := by linarith
  have hΦ_pos : 0 < Φ := by linarith
  have hmul : (K0 + K1 + K2 + K3) * Φ ≤ (K0 + K1 + K2 + K3 + 1) * Φ := by nlinarith
  calc SigmaStar k ≤ (K0 + K1 + K2 + K3 + 1) * Φ := le_trans hcomb hmul
    _ = (K0 + K1 + K2 + K3 + 1) * Real.log ((k : ℝ) + 2) * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 := by
        dsimp [Φ]; ring

/-! ## Part 4: Non-Uniform Dyadic Shift Mixture `Y_star` & Covering Theorem (Lemma 3B*) -/

/-- The scale-`t` base distribution `Z_star k t` on `Fin (2 ^ (2 ^ t))`. -/
noncomputable def Z_star (k t : ℕ) (hk : 2 ≤ k) (ht : t < numScales k) : PMF_Fin (2 ^ (2 ^ t)) :=
  divPMF (2 ^ t) (D_kt k t) (D_kt_nonempty k t)
    (fun _d hd => let h := D_kt_props hk ht hd; ⟨h.1, h.2.2.2⟩)

/-- Non-uniform weight for `(t, s) : ShiftIdx k`: `psiNat (g_kt k t) / (SigmaStar k * |shiftSet k t|)`. -/
noncomputable def shiftWeightStar (k : ℕ) (idx : ShiftIdx k) : ℝ :=
  psiNat (g_kt k idx.1.val) / (SigmaStar k * ((shiftSet k idx.1.val).card : ℝ))

lemma shiftWeightStar_nonneg {k : ℕ} (hk : 2 ≤ k) (idx : ShiftIdx k) :
    0 ≤ shiftWeightStar k idx := by
  unfold shiftWeightStar
  have h1 := (psiNat_pos (g_kt_pos k idx.1.val) (g_kt_le_one hk idx.1.isLt)).le
  have h2 := (SigmaStar_pos hk).le
  positivity

lemma shiftWeightStar_sum_one {k : ℕ} (hk : 2 ≤ k) :
    ∑ idx : ShiftIdx k, shiftWeightStar k idx = 1 := by
  rw [Fintype.sum_sigma]
  have hinner : ∀ t : Fin (numScales k),
      (∑ s : { s : ℕ // s ∈ shiftSet k t.val }, shiftWeightStar k ⟨t, s⟩) =
        psiNat (g_kt k t.val) / SigmaStar k := by
    intro t
    have hne : (shiftSet k t.val).Nonempty := shiftSet_nonempty (two_pow_le_k_of_lt_numScales hk t.isLt)
    have hcard_pos : (0 : ℝ) < ((shiftSet k t.val).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hconst : ∀ s : { s : ℕ // s ∈ shiftSet k t.val },
        shiftWeightStar k ⟨t, s⟩ = psiNat (g_kt k t.val) / (SigmaStar k * ((shiftSet k t.val).card : ℝ)) :=
      fun _ => rfl
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp [hcard_pos.ne', (SigmaStar_pos hk).ne']
  simp_rw [hinner]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun t => psiNat (g_kt k t))]
  exact div_self (SigmaStar_pos hk).ne'

/-- Component PMF at `idx = ⟨t, s⟩` using `Z_star k t`. -/
noncomputable def shiftPMFStar_at {k : ℕ} (hk : 2 ≤ k) (idx : ShiftIdx k) : PMF_Fin (2 ^ k) :=
  shiftPMF_gen k idx.1.val idx.2.val
    (by
      have hmem := (mem_shiftSet k idx.1.val idx.2.val).mp idx.2.property
      have hpow := two_pow_le_k_of_lt_numScales hk idx.1.isLt
      have hle := hmem.2.1
      omega)
    (Z_star k idx.1.val hk idx.1.isLt)

/-- Non-uniform 2-sided dyadic shift mixture `Y_star k hk` on `Fin (2^k)`. -/
noncomputable def Y_star (k : ℕ) (hk : 2 ≤ k) : PMF_Fin (2 ^ k) :=
  mixPMF (shiftWeightStar k) (shiftWeightStar_nonneg hk) (shiftWeightStar_sum_one hk) (shiftPMFStar_at hk)

set_option maxHeartbeats 600000 in
/-- Untagged entropy contraction for `Y_star` with exact rate `1 / (4 * SigmaStar k)`. -/
theorem Hnat_conv_Y_star_sub_ge (k : ℕ) (hk : 2 ≤ k) (X : PMF_Fin (2 ^ k)) :
    Hnat (convPMF (Nat.two_pow_pos k) X (Y_star k hk)) - Hnat X ≥
      (1 / (4 * SigmaStar k)) * ((k : ℝ) * Real.log 2 - Hnat X) := by
  have hN := Nat.two_pow_pos k
  have hmix : ∑ idx : ShiftIdx k, shiftWeightStar k idx * Hnat (convPMF hN X (shiftPMFStar_at hk idx)) ≤
      Hnat (convPMF hN X (Y_star k hk)) := by
    unfold Y_star
    rw [convPMF_mixPMF_right]
    exact Hnat_mixPMF_ge _ _ _ _
  have hsub_mix : Hnat (convPMF hN X (Y_star k hk)) - Hnat X ≥
      ∑ idx : ShiftIdx k, shiftWeightStar k idx * (Hnat (convPMF hN X (shiftPMFStar_at hk idx)) - Hnat X) := by
    have h1 : ∑ idx : ShiftIdx k, shiftWeightStar k idx * (Hnat (convPMF hN X (shiftPMFStar_at hk idx)) - Hnat X) =
        (∑ idx : ShiftIdx k, shiftWeightStar k idx * Hnat (convPMF hN X (shiftPMFStar_at hk idx))) - Hnat X := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, shiftWeightStar_sum_one hk, one_mul]
    linarith
  have hstep2 : ∑ idx : ShiftIdx k, shiftWeightStar k idx * (Hnat (convPMF hN X (shiftPMFStar_at hk idx)) - Hnat X) ≥
      ∑ j : Fin k, (Real.log 2 - condBitEnt X j.val) *
        (∑ idx : ShiftIdx k, shiftWeightStar k idx * f4nat (condBitEnt (shiftPMFStar_at hk idx) j.val)) := by
    have h1 : ∑ idx : ShiftIdx k, shiftWeightStar k idx * (Hnat (convPMF hN X (shiftPMFStar_at hk idx)) - Hnat X) ≥
        ∑ idx : ShiftIdx k, shiftWeightStar k idx *
          (∑ j : Fin k, f4nat (condBitEnt (shiftPMFStar_at hk idx) j.val) * (Real.log 2 - condBitEnt X j.val)) := by
      apply Finset.sum_le_sum; intro idx _
      exact mul_le_mul_of_nonneg_left (Hnat_conv_sub_ge_bitwise_f4nat X (shiftPMFStar_at hk idx))
        (shiftWeightStar_nonneg hk idx)
    refine le_trans ?_ h1
    apply le_of_eq
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro idx _; ring
  -- Lower bound the inner sum for each bit j : Fin k by 1 / (4 * SigmaStar k)
  have hinner_ge : ∀ j : Fin k,
      1 / (4 * SigmaStar k) ≤
        ∑ idx : ShiftIdx k, shiftWeightStar k idx * f4nat (condBitEnt (shiftPMFStar_at hk idx) j.val) := by
    intro j
    have hcov := shiftSet_coverage k j.val hk j.isLt
    dsimp only at hcov
    set m_j := min (j.val + 1) (k - j.val)
    set t_star := Nat.log2 m_j
    have ht_lt : t_star < numScales k := by unfold numScales; omega
    let tFin : Fin (numScales k) := ⟨t_star, ht_lt⟩
    -- Drop all t ≠ tFin
    have hdrop_t : ∑ s : { s : ℕ // s ∈ shiftSet k tFin.val },
        shiftWeightStar k ⟨tFin, s⟩ * f4nat (condBitEnt (shiftPMFStar_at hk ⟨tFin, s⟩) j.val) ≤
        ∑ idx : ShiftIdx k, shiftWeightStar k idx * f4nat (condBitEnt (shiftPMFStar_at hk idx) j.val) := by
      rw [Fintype.sum_sigma]
      exact Finset.single_le_sum (f := fun t : Fin (numScales k) =>
        ∑ s : { s : ℕ // s ∈ shiftSet k t.val },
          shiftWeightStar k ⟨t, s⟩ * f4nat (condBitEnt (shiftPMFStar_at hk ⟨t, s⟩) j.val))
        (fun t _ => Finset.sum_nonneg fun s _ => by
          have hcb := condBitEnt_bounds (shiftPMFStar_at hk ⟨t, s⟩) j.val
          exact mul_nonneg (shiftWeightStar_nonneg hk ⟨t, s⟩)
            (f4nat_nonneg hcb.1 (le_trans hcb.2 (by linarith [Real.log_two_lt_d9]))))
        (Finset.mem_univ tFin)
    -- Restrict s to the 2^t_star shifts covering j: s = j - i for i ∈ Fin (2^t_star)
    have hpow_le_j1 : 2 ^ t_star ≤ j.val + 1 := by
      have hm_pos : 0 < m_j := by dsimp [m_j]; omega
      have h1 : 2 ^ t_star ≤ m_j := (Nat.le_log2 (Nat.ne_of_gt hm_pos)).mp le_rfl
      exact le_trans h1 (min_le_left _ _)
    have hshift_sum : (∑ i : Fin (2 ^ t_star),
        psiNat (g_kt k t_star) / (SigmaStar k * ((shiftSet k t_star).card : ℝ)) *
          f4nat (condBitEnt (Z_star k t_star hk ht_lt) i.val)) ≤
        ∑ s : { s : ℕ // s ∈ shiftSet k t_star },
          shiftWeightStar k ⟨tFin, s⟩ * f4nat (condBitEnt (shiftPMFStar_at hk ⟨tFin, s⟩) j.val) := by
      let emb : Fin (2 ^ t_star) ↪ { s : ℕ // s ∈ shiftSet k t_star } :=
        { toFun := fun i => ⟨j.val - i.val, hcov.2.2 (j.val - i.val) (by omega) (by omega)⟩
          inj' := fun i₁ i₂ h => by
            have hv : j.val - i₁.val = j.val - i₂.val := congrArg Subtype.val h
            apply Fin.ext; omega }
      calc ∑ i : Fin (2 ^ t_star),
              psiNat (g_kt k t_star) / (SigmaStar k * ((shiftSet k t_star).card : ℝ)) *
                f4nat (condBitEnt (Z_star k t_star hk ht_lt) i.val)
          = ∑ i : Fin (2 ^ t_star),
              shiftWeightStar k ⟨tFin, emb i⟩ * f4nat (condBitEnt (shiftPMFStar_at hk ⟨tFin, emb i⟩) j.val) := by
            apply Finset.sum_congr rfl; intro i _
            have hcb_eq : condBitEnt (shiftPMFStar_at hk ⟨tFin, emb i⟩) j.val =
                condBitEnt (Z_star k t_star hk ht_lt) i.val := by
              change condBitEnt (shiftPMF_gen k t_star (j.val - i.val) _ (Z_star k t_star hk ht_lt)) j.val =
                condBitEnt (Z_star k t_star hk ht_lt) i.val
              rw [condBitEnt_shiftPMF_gen k t_star (j.val - i.val) j.val _ (by omega)]
              have : j.val - (j.val - i.val) = i.val := by omega
              rw [this]
            rw [hcb_eq]; rfl
        _ = ∑ s ∈ Finset.univ.map emb,
              shiftWeightStar k ⟨tFin, s⟩ * f4nat (condBitEnt (shiftPMFStar_at hk ⟨tFin, s⟩) j.val) := by
            rw [Finset.sum_map]
        _ ≤ ∑ s : { s : ℕ // s ∈ shiftSet k t_star },
              shiftWeightStar k ⟨tFin, s⟩ * f4nat (condBitEnt (shiftPMFStar_at hk ⟨tFin, s⟩) j.val) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            intro s _ _
            have hcb := condBitEnt_bounds (shiftPMFStar_at hk ⟨tFin, s⟩) j.val
            exact mul_nonneg (shiftWeightStar_nonneg hk ⟨tFin, s⟩)
              (f4nat_nonneg hcb.1 (le_trans hcb.2 (by linarith [Real.log_two_lt_d9])))
    -- Apply Jensen on convex f4nat to average of condBitEnt (Z_star k t_star) over Fin (2^t_star)
    have hcard_St_pos : (0 : ℝ) < ((shiftSet k t_star).card : ℝ) :=
      Nat.cast_pos.mpr (shiftSet_nonempty hcov.1).card_pos
    have hcard_St_le : ((shiftSet k t_star).card : ℝ) ≤ 4 * ((2 ^ t_star : ℕ) : ℝ) := by
      exact_mod_cast shiftSet_card_le k t_star
    have h2t_pos : (0 : ℝ) < ((2 ^ t_star : ℕ) : ℝ) := by positivity
    have hjens : f4nat (g_kt k t_star) ≤
        ∑ i : Fin (2 ^ t_star), (1 / ((2 ^ t_star : ℕ) : ℝ)) * f4nat (condBitEnt (Z_star k t_star hk ht_lt) i.val) := by
      have h := convexOn_f4nat.map_sum_le
        (t := (Finset.univ : Finset (Fin (2 ^ t_star))))
        (w := fun _ => (1 : ℝ) / ((2 ^ t_star : ℕ) : ℝ))
        (p := fun i => condBitEnt (Z_star k t_star hk ht_lt) i.val)
        (fun _ _ => by positivity)
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [h2t_pos.ne'])
        (fun i _ => let hc := condBitEnt_bounds (Z_star k t_star hk ht_lt) i.val
          ⟨hc.1, le_trans hc.2 (by linarith [Real.log_two_lt_d9])⟩)
      simp only [smul_eq_mul] at h
      have havg : ∑ i : Fin (2 ^ t_star), (1 / ((2 ^ t_star : ℕ) : ℝ)) * condBitEnt (Z_star k t_star hk ht_lt) i.val =
          g_kt k t_star := by
        rw [← Finset.mul_sum, ← Hnat_eq_sum_condBitEnt, Z_star, Hnat_divPMF]
        unfold g_kt; ring
      rwa [havg] at h
    have hcancel : psiNat (g_kt k t_star) * f4nat (g_kt k t_star) = 1 :=
      psiNat_mul_f4nat (g_kt_pos k t_star) (g_kt_le_one hk ht_lt)
    have hpsi_pos : 0 < psiNat (g_kt k t_star) := psiNat_pos (g_kt_pos k t_star) (g_kt_le_one hk ht_lt)
    have hsig_pos : 0 < SigmaStar k := SigmaStar_pos hk
    have hfinal : 1 / (4 * SigmaStar k) ≤
        ∑ i : Fin (2 ^ t_star),
          psiNat (g_kt k t_star) / (SigmaStar k * ((shiftSet k t_star).card : ℝ)) *
            f4nat (condBitEnt (Z_star k t_star hk ht_lt) i.val) := by
      have hrew : (∑ i : Fin (2 ^ t_star),
            psiNat (g_kt k t_star) / (SigmaStar k * ((shiftSet k t_star).card : ℝ)) *
              f4nat (condBitEnt (Z_star k t_star hk ht_lt) i.val)) =
          (psiNat (g_kt k t_star) * ((2 ^ t_star : ℕ) : ℝ) / (SigmaStar k * ((shiftSet k t_star).card : ℝ))) *
            (∑ i : Fin (2 ^ t_star), (1 / ((2 ^ t_star : ℕ) : ℝ)) *
              f4nat (condBitEnt (Z_star k t_star hk ht_lt) i.val)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        field_simp [h2t_pos.ne', hsig_pos.ne', hcard_St_pos.ne']
      rw [hrew]
      calc 1 / (4 * SigmaStar k)
          = (psiNat (g_kt k t_star) / (4 * SigmaStar k)) * f4nat (g_kt k t_star) := by
            rw [div_mul_eq_mul_div, hcancel]
        _ ≤ (psiNat (g_kt k t_star) * ((2 ^ t_star : ℕ) : ℝ) / (SigmaStar k * ((shiftSet k t_star).card : ℝ))) *
              f4nat (g_kt k t_star) := by
            apply mul_le_mul_of_nonneg_right _ (f4nat_nonneg (g_kt_pos k t_star).le (g_kt_le_one hk ht_lt))
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hps_nn : 0 ≤ psiNat (g_kt k t_star) * SigmaStar k := mul_nonneg hpsi_pos.le hsig_pos.le
            nlinarith
        _ ≤ (psiNat (g_kt k t_star) * ((2 ^ t_star : ℕ) : ℝ) / (SigmaStar k * ((shiftSet k t_star).card : ℝ))) *
              (∑ i : Fin (2 ^ t_star), (1 / ((2 ^ t_star : ℕ) : ℝ)) *
                f4nat (condBitEnt (Z_star k t_star hk ht_lt) i.val)) :=
            mul_le_mul_of_nonneg_left hjens (by positivity)
    exact le_trans hfinal (le_trans hshift_sum hdrop_t)
  -- Sum over j : Fin k
  have hsum_j : (1 / (4 * SigmaStar k)) * ((k : ℝ) * Real.log 2 - Hnat X) ≤
      ∑ j : Fin k, (Real.log 2 - condBitEnt X j.val) *
        (∑ idx : ShiftIdx k, shiftWeightStar k idx * f4nat (condBitEnt (shiftPMFStar_at hk idx) j.val)) := by
    have hdef_sum : (k : ℝ) * Real.log 2 - Hnat X = ∑ j : Fin k, (Real.log 2 - condBitEnt X j.val) := by
      rw [Hnat_eq_sum_condBitEnt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    rw [hdef_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    have hdef_nn : 0 ≤ Real.log 2 - condBitEnt X j.val := by linarith [(condBitEnt_bounds X j.val).2]
    have h1 := mul_le_mul_of_nonneg_left (hinner_ge j) hdef_nn
    linarith
  linarith

/-- Tagged entropy contraction for `q * Y_star` (odd `q`). -/
theorem Hnat_conv_mulMod_star_sub_ge (k q : ℕ) (hk : 2 ≤ k) (hq : Odd q) (X : PMF_Fin (2 ^ k)) :
    Hnat (convPMF (Nat.two_pow_pos k) X (pushforwardEquiv (mulModEquiv k q hq) (Y_star k hk))) - Hnat X ≥
      (1 / (4 * SigmaStar k)) * ((k : ℝ) * Real.log 2 - Hnat X) := by
  let e := mulModEquiv k q hq
  let X' := pushforwardEquiv e.symm X
  have hX'_eq : pushforwardEquiv e X' = X := by
    apply pmfFin_eq_of_pointwise
    intro x; dsimp [X', pushforwardEquiv]; simp
  have hconv_eq : convPMF (Nat.two_pow_pos k) X (pushforwardEquiv e (Y_star k hk)) =
      pushforwardEquiv e (convPMF (Nat.two_pow_pos k) X' (Y_star k hk)) := by
    rw [← convPMF_pushforward_mulMod k q hq X' (Y_star k hk), hX'_eq]
  rw [hconv_eq, Hnat_pushforwardEquiv e]
  have hHX : Hnat X' = Hnat X := Hnat_pushforwardEquiv e.symm X
  rw [← hHX]
  exact Hnat_conv_Y_star_sub_ge k hk X'

/-- Support characterization of `Y_star k hk`: every nonzero `y` has `y = 2^s * z` with `s < k`,
    `z ∣ oddPrimorial ((k+1)/4)`, `Odd z`. -/
lemma mem_supp_Y_star {k : ℕ} (hk : 2 ≤ k) {y : Fin (2 ^ k)} (hy : y ∈ suppFin (Y_star k hk)) :
    y.val = 0 ∨ (0 < y.val ∧ y.val < 2 ^ k ∧ ¬ (2 ^ k ∣ y.val) ∧
      ∃ s z : ℕ, s < k ∧ z ∣ oddPrimorial ((k + 1) / 4) ∧ Odd z ∧ y.val = 2 ^ s * z) := by
  by_cases hy0 : y.val = 0
  · exact Or.inl hy0
  · right
    unfold suppFin at hy; rw [Finset.mem_filter] at hy
    have hpos : 0 < (Y_star k hk).p y := hy.2
    unfold Y_star mixPMF at hpos
    have hex : ∃ idx : ShiftIdx k, 0 < shiftWeightStar k idx * (shiftPMFStar_at hk idx).p y := by
      by_contra hall; push Not at hall
      have hle : ∑ idx : ShiftIdx k, shiftWeightStar k idx * (shiftPMFStar_at hk idx).p y ≤ 0 :=
        Finset.sum_nonpos fun idx _ => hall idx
      linarith
    rcases hex with ⟨⟨t, ⟨s, hs⟩⟩, hterm⟩
    have hsp_pos : 0 < (shiftPMFStar_at hk ⟨t, ⟨s, hs⟩⟩).p y := by
      by_contra hle; push Not at hle
      have h0 : (shiftPMFStar_at hk ⟨t, ⟨s, hs⟩⟩).p y = 0 :=
        le_antisymm hle ((shiftPMFStar_at hk ⟨t, ⟨s, hs⟩⟩).nonneg y)
      rw [h0, mul_zero] at hterm; linarith
    dsimp only [shiftPMFStar_at, shiftPMF_gen] at hsp_pos
    split_ifs at hsp_pos with hdiv
    · rcases hdiv with ⟨hdvd_s, hlt_2t⟩
      set z := y.val / 2 ^ s
      have hy_eq : y.val = 2 ^ s * z := (Nat.mul_div_cancel' hdvd_s).symm
      have hz_ne0 : z ≠ 0 := by intro hz0; apply hy0; rw [hy_eq, hz0, mul_zero]
      dsimp only [Z_star, divPMF] at hsp_pos
      rw [ite_eq_right_iff.mpr (fun h => absurd h hz_ne0)] at hsp_pos
      split_ifs at hsp_pos with hz_mem
      · rcases D_kt_props hk t.isLt hz_mem with ⟨_, hz_odd, hz_dvd, _⟩
        have hs_lt : s < k := by
          have hmem := (mem_shiftSet k t.val s).mp hs
          have hpow := Nat.one_le_two_pow (n := t.val)
          have h2t_le := two_pow_le_k_of_lt_numScales hk t.isLt
          have := hmem.2.1
          omega
        have hndvd_2k : ¬ (2 ^ k ∣ y.val) := by
          intro h2k; have hle := Nat.le_of_dvd (by omega) h2k; omega
        exact ⟨by omega, y.isLt, hndvd_2k, s, z, hs_lt, hz_dvd, hz_odd, hy_eq⟩
      · linarith
    · linarith

/-- Iterated convolution of `tags.length` prime-tagged copies of `Y_star k hk`. -/
noncomputable def iterConvStar {k : ℕ} (hk : 2 ≤ k) (tags : List ℕ) (htags : ∀ q ∈ tags, Odd q) :
    PMF_Fin (2 ^ k) :=
  match tags with
  | [] => deltaZeroPMF k
  | q :: qs =>
    convPMF (Nat.two_pow_pos k)
      (iterConvStar hk qs (fun q' hq' => htags q' (List.mem_cons_of_mem q hq')))
      (pushforwardEquiv (mulModEquiv k q (htags q (List.mem_cons_self ..))) (Y_star k hk))

/-- Entropy deficit contraction across `iterConvStar`. -/
lemma iterConvStar_deficit_le {k : ℕ} (hk : 2 ≤ k)
    (tags : List ℕ) (htags : ∀ q ∈ tags, Odd q) :
    let α := 1 / (4 * SigmaStar k)
    (k : ℝ) * Real.log 2 - Hnat (iterConvStar hk tags htags) ≤
      Real.exp (-α * (tags.length : ℝ)) * ((k : ℝ) * Real.log 2) := by
  intro α
  induction tags with
  | nil => simp [iterConvStar, Hnat_deltaZero]
  | cons q qs ih =>
    have hq_odd : Odd q := htags q (List.mem_cons_self ..)
    have hqs_odd : ∀ q' ∈ qs, Odd q' := fun q' hq' => htags q' (List.mem_cons_of_mem q hq')
    let X := iterConvStar hk qs hqs_odd
    have hgain := Hnat_conv_mulMod_star_sub_ge k q hk hq_odd X
    have hstep : (k : ℝ) * Real.log 2 - Hnat (iterConvStar hk (q :: qs) htags) ≤
        (1 - α) * ((k : ℝ) * Real.log 2 - Hnat X) := by
      dsimp only [iterConvStar]; dsimp only [α] at hgain ⊢; linarith
    have hdef_nn : 0 ≤ (k : ℝ) * Real.log 2 - Hnat X := by
      have hH_le : Hnat X ≤ (k : ℝ) * Real.log 2 := by
        calc Hnat X ≤ Real.log ((suppFin X).card : ℝ) := Hnat_le_log_supp X
          _ ≤ Real.log ((2 ^ k : ℕ) : ℝ) := by
            apply Real.log_le_log
            · have hne : (suppFin X).Nonempty := by
                by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
                have h0 : ∀ x, X.p x = 0 := fun x => by
                  have hx : x ∉ suppFin X := by rw [h]; simp
                  simp only [suppFin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
                  exact le_antisymm hx (X.nonneg x)
                have : ∑ x : Fin (2 ^ k), X.p x = 0 := Finset.sum_eq_zero fun x _ => h0 x
                linarith [X.sum_one]
              exact Nat.cast_pos.mpr hne.card_pos
            · exact_mod_cast (Finset.card_le_univ (suppFin X)).trans (by simp)
          _ = (k : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      linarith
    have h1_sub_le : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
    have hih := ih hqs_odd
    calc (k : ℝ) * Real.log 2 - Hnat (iterConvStar hk (q :: qs) htags)
        ≤ (1 - α) * ((k : ℝ) * Real.log 2 - Hnat X) := hstep
      _ ≤ Real.exp (-α) * ((k : ℝ) * Real.log 2 - Hnat X) :=
          mul_le_mul_of_nonneg_right h1_sub_le hdef_nn
      _ ≤ Real.exp (-α) * (Real.exp (-α * (qs.length : ℝ)) * ((k : ℝ) * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
      _ = Real.exp (-α * (((q :: qs).length : ℕ) : ℝ)) * ((k : ℝ) * Real.log 2) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- Support extraction for `iterConvStar`. -/
lemma iterConvStar_supp_representable {k Q_max : ℕ} (hk : 2 ≤ k)
    (tags : List ℕ) (hnodup : tags.Nodup)
    (hprimes : ∀ q ∈ tags, q.Prime ∧ (k + 1) / 4 < q ∧ q ≤ Q_max)
    (htags : ∀ q ∈ tags, Odd q) :
    ∀ u ∈ suppFin (iterConvStar hk tags htags),
      ∃ S : Finset ℕ,
        S.card ≤ tags.length ∧
        (∀ d ∈ S, 0 < d ∧ d ∣ 2 ^ k * oddPrimorial Q_max ∧ ¬ (2 ^ k ∣ d) ∧ d < Q_max * 2 ^ k ∧
          ∃ q ∈ tags, q ∣ d ∧ ∀ q' : ℕ, q'.Prime → 3 ≤ q' → (k + 1) / 4 < q' → q' ∣ d → q' = q) ∧
        S.sum id % 2 ^ k = u.val := by
  induction tags with
  | nil =>
    intro u hu
    unfold suppFin at hu; rw [Finset.mem_filter] at hu
    have hu' : 0 < (deltaZeroPMF k).p u := hu.2
    dsimp only [deltaZeroPMF] at hu'
    have hu0 : u.val = 0 := by
      by_contra h; rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 h)] at hu'; linarith
    refine ⟨∅, by simp, by simp, ?_⟩
    simp [hu0]
  | cons q qs ih =>
    intro u hu
    rw [List.nodup_cons] at hnodup
    have hq_info := hprimes q (List.mem_cons_self ..)
    have hqs_primes : ∀ q' ∈ qs, q'.Prime ∧ (k + 1) / 4 < q' ∧ q' ≤ Q_max :=
      fun q' hq' => hprimes q' (List.mem_cons_of_mem q hq')
    have hqs_odd : ∀ q' ∈ qs, Odd q' := fun q' hq' => htags q' (List.mem_cons_of_mem q hq')
    rcases mem_supp_convPMF (Nat.two_pow_pos k) _ _ hu with ⟨a, b, ha, hb, hab⟩
    rcases ih hnodup.2 hqs_primes hqs_odd a ha with ⟨S_a, hSa_card, hSa_prop, hSa_sum⟩
    let e := mulModEquiv k q (htags q (List.mem_cons_self ..))
    have hb' : e.symm b ∈ suppFin (Y_star k hk) := by
      unfold suppFin at hb ⊢; rw [Finset.mem_filter] at hb ⊢
      exact ⟨Finset.mem_univ _, hb.2⟩
    rcases mem_supp_Y_star hk hb' with hby0 | ⟨hby_pos, hby_lt, _, s, z, hs_lt, hz_dvd, hz_odd, hby_eq⟩
    · have hb0 : b.val = 0 := by
        have hbe : b = e (e.symm b) := (Equiv.apply_symm_apply e b).symm
        rw [hbe, mulModEquiv_apply, hby0, mul_zero, Nat.zero_mod]
      refine ⟨S_a, le_trans hSa_card (by simp), ?_, ?_⟩
      · intro d hd
        rcases hSa_prop d hd with ⟨h1, h2, h3, h4, q', hq'm, hq'd, hq'u⟩
        exact ⟨h1, h2, h3, h4, q', List.mem_cons_of_mem q hq'm, hq'd, hq'u⟩
      · rw [← hab, hb0, add_zero, Nat.mod_eq_of_lt a.isLt] at *
        exact hSa_sum
    · let d_new := q * (e.symm b).val
      have hd_pos : 0 < d_new := Nat.mul_pos hq_info.1.pos hby_pos
      have hd_lt : d_new < Q_max * 2 ^ k := by
        calc d_new = q * (e.symm b).val := rfl
          _ ≤ Q_max * (e.symm b).val := Nat.mul_le_mul_right _ hq_info.2.2
          _ < Q_max * 2 ^ k := Nat.mul_lt_mul_of_pos_left hby_lt (by omega)
      have hd_dvd : d_new ∣ 2 ^ k * oddPrimorial Q_max := by
        have hq_ge3 : 3 ≤ q := by
          have := hq_info.1.two_le; have hq_odd := htags q (List.mem_cons_self ..)
          rw [Nat.odd_iff] at hq_odd; omega
        have hq_mem_Q : q ∈ (Finset.range (Q_max + 1)).filter (fun p => p.Prime ∧ 3 ≤ p) := by
          simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hq_info.1, hq_ge3⟩
        have hsub_erase : (Finset.range ((k + 1) / 4 + 1)).filter (fun p => p.Prime ∧ 3 ≤ p) ⊆
            ((Finset.range (Q_max + 1)).filter (fun p => p.Prime ∧ 3 ≤ p)).erase q := by
          intro p hp; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hp ⊢
          exact ⟨by omega, by omega, hp.2.1, hp.2.2⟩
        have hqz_dvd : q * z ∣ oddPrimorial Q_max := by
          unfold oddPrimorial
          rw [← Finset.mul_prod_erase _ _ hq_mem_Q]
          exact Nat.mul_dvd_mul_left q (dvd_trans hz_dvd (Finset.prod_dvd_prod_of_subset _ _ id hsub_erase))
        have hd_eq : d_new = 2 ^ s * (q * z) := by dsimp [d_new]; rw [hby_eq]; ring
        rw [hd_eq]
        exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hs_lt.le) hqz_dvd
      have hd_ndvd_2k : ¬ (2 ^ k ∣ d_new) := by
        intro h2k
        have hcop : Nat.Coprime (2 ^ k) (q * z) := by
          apply Nat.Coprime.pow_left
          have hq_odd := htags q (List.mem_cons_self ..)
          have hqz_odd : Odd (q * z) := hq_odd.mul hz_odd
          rw [Nat.coprime_two_left]; exact hqz_odd
        have hd_eq : d_new = 2 ^ s * (q * z) := by dsimp [d_new]; rw [hby_eq]; ring
        rw [hd_eq] at h2k
        have h2k_s : 2 ^ k ∣ 2 ^ s := hcop.dvd_of_dvd_mul_right h2k
        have hle := Nat.le_of_dvd (Nat.two_pow_pos s) h2k_s
        have hlt := Nat.pow_lt_pow_right (by omega : 1 < 2) hs_lt
        omega
      have hd_uniq : ∀ q' : ℕ, q'.Prime → 3 ≤ q' → (k + 1) / 4 < q' → q' ∣ d_new → q' = q := by
        intro q' hq'p hq'3 hq'gt hq'd
        have hd_eq : d_new = q * (2 ^ s * z) := by dsimp [d_new]; rw [hby_eq]
        rw [hd_eq] at hq'd
        rcases hq'p.dvd_mul.mp hq'd with h1 | h2
        · exact (Nat.prime_dvd_prime_iff_eq hq'p hq_info.1).mp h1
        · rcases hq'p.dvd_mul.mp h2 with h2a | h2b
          · have h2p := hq'p.dvd_of_dvd_pow h2a
            have : q' = 2 := (Nat.prime_dvd_prime_iff_eq hq'p Nat.prime_two).mp h2p
            omega
          · have hq'P : q' ∣ oddPrimorial ((k + 1) / 4) := dvd_trans h2b hz_dvd
            unfold oddPrimorial at hq'P
            rcases prime_dvd_finset_prod hq'p hq'P with ⟨p, hp_mem, hq'p_dvd⟩
            simp only [Finset.mem_filter, Finset.mem_range] at hp_mem
            have : q' = p := (Nat.prime_dvd_prime_iff_eq hq'p hp_mem.2.1).mp hq'p_dvd
            omega
      have hd_not_mem : d_new ∉ S_a := by
        intro hmem
        rcases hSa_prop d_new hmem with ⟨_, _, _, _, q', hq'm, hq'd, _⟩
        have hq'i := hqs_primes q' hq'm
        have hq'3 : 3 ≤ q' := by
          have := hq'i.1.two_le; have ho := hqs_odd q' hq'm; rw [Nat.odd_iff] at ho; omega
        have heq := hd_uniq q' hq'i.1 hq'3 hq'i.2.1 hq'd
        exact hnodup.1 (heq ▸ hq'm)
      refine ⟨insert d_new S_a, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hd_not_mem, List.length_cons]; omega
      · intro d hd
        rw [Finset.mem_insert] at hd
        rcases hd with rfl | hd_old
        · exact ⟨hd_pos, hd_dvd, hd_ndvd_2k, hd_lt, q, List.mem_cons_self .., dvd_mul_right q _, hd_uniq⟩
        · rcases hSa_prop d hd_old with ⟨h1, h2, h3, h4, q', hq'm, hq'd, hq'u⟩
          exact ⟨h1, h2, h3, h4, q', List.mem_cons_of_mem q hq'm, hq'd, hq'u⟩
      · rw [Finset.sum_insert hd_not_mem, id_eq]
        have hb_val : d_new % 2 ^ k = b.val := by
          have hbe : b = e (e.symm b) := (Equiv.apply_symm_apply e b).symm
          rw [hbe, mulModEquiv_apply]
        calc (d_new + S_a.sum id) % 2 ^ k
            = (d_new % 2 ^ k + S_a.sum id % 2 ^ k) % 2 ^ k := Nat.add_mod _ _ _
          _ = (b.val + a.val) % 2 ^ k := by rw [hb_val, hSa_sum]
          _ = (a.val + b.val) % 2 ^ k := by rw [add_comm]
          _ = u.val := hab

/-- **Lemma 3B* (Composed Parametric Mod-2^k Covering)**:
    Every residue mod `2^k` is a sum of at most `2 * R` strictly distinct positive divisors of
    `2^k * oddPrimorial Q_max`, where `R = ⌈C_cov * (log (k + 2))^2 * (log (log (k + 16)))^2⌉`. -/
theorem mod_two_pow_covering_alpha3 :
    ∃ C_cov : ℝ, 0 < C_cov ∧
      ∀ (k Q_max : ℕ), 2 ≤ k → 3 ≤ Q_max →
        let R := Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2)
        2 * R ≤ oddPrimeCounting Q_max - oddPrimeCounting ((k + 1) / 4) →
        ∀ a : ℕ, ∃ S : Finset ℕ,
          S.card ≤ 2 * R ∧
          (∀ d ∈ S, 0 < d ∧ d ∣ 2 ^ k * oddPrimorial Q_max ∧ ¬ (2 ^ k ∣ d) ∧ d < Q_max * 2 ^ k) ∧
          S.sum id % 2 ^ k = a % 2 ^ k := by
  rcases SigmaStar_le with ⟨C_sig, hC_sig, hSigma⟩
  refine ⟨8 * C_sig, by positivity, ?_⟩
  intro k Q_max hk hQmax R hprimes_cnt a
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk_pos : 0 < Real.log ((k : ℝ) + 2) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k + 2))
  have hlogk_ge1 : (1 : ℝ) ≤ Real.log ((k : ℝ) + 2) := by
    have h4 : (4 : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ k + 2)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith [Real.log_le_log (by norm_num) h4, Real.log_two_gt_d9]
  have hll_gt1 : 1 < Real.log (Real.log ((k : ℝ) + 16)) := one_lt_log_log_add16 hk
  -- Extract 2 * R distinct odd primes in ((k+1)/4, Q_max]
  let P_pool : Finset ℕ :=
    (Finset.range (Q_max + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ (k + 1) / 4 < p)
  have hpool_card : 2 * R ≤ P_pool.card := by
    have hsub : (Finset.range ((k + 1) / 4 + 1)).filter (fun p => p.Prime ∧ 3 ≤ p) ⊆
        (Finset.range (Q_max + 1)).filter (fun p => p.Prime ∧ 3 ≤ p) := by
      by_cases hle : (k + 1) / 4 ≤ Q_max
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩
      · exfalso
        have hmono : oddPrimeCounting Q_max ≤ oddPrimeCounting ((k + 1) / 4) := by
          unfold oddPrimeCounting; apply Finset.card_le_card
          intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩
        have hR_pos : 0 < R := Nat.ceil_pos.mpr (by positivity)
        omega
    have hsdiff : P_pool =
        ((Finset.range (Q_max + 1)).filter (fun p => p.Prime ∧ 3 ≤ p)) \
        ((Finset.range ((k + 1) / 4 + 1)).filter (fun p => p.Prime ∧ 3 ≤ p)) := by
      ext p; simp only [P_pool, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]; constructor
      · rintro ⟨h1, hp, h3, hgt⟩; exact ⟨⟨h1, hp, h3⟩, fun h => by omega⟩
      · rintro ⟨⟨h1, hp, h3⟩, hnot⟩; refine ⟨h1, hp, h3, ?_⟩; by_contra hle; exact hnot ⟨by omega, hp, h3⟩
    rw [hsdiff, Finset.card_sdiff_of_subset hsub]
    exact hprimes_cnt
  let L_all := P_pool.toList
  have hL_nodup : L_all.Nodup := Finset.nodup_toList P_pool
  have hL_len : 2 * R ≤ L_all.length := by rw [Finset.length_toList]; exact hpool_card
  let tags1 := L_all.take R
  let tags2 := (L_all.drop R).take R
  have htags1_len : tags1.length = R := by simp [tags1, Nat.min_eq_left (by omega : R ≤ L_all.length)]
  have htags2_len : tags2.length = R := by simp [tags2, Nat.min_eq_left (by omega : R ≤ L_all.length - R)]
  have htags1_nodup : tags1.Nodup := hL_nodup.take
  have htags2_nodup : tags2.Nodup := hL_nodup.drop.take
  have htags_disj : ∀ q ∈ tags1, q ∉ tags2 := by
    intro q hq1 hq2
    have hsplit_eq : L_all = L_all.take R ++ L_all.drop R := (List.take_append_drop R L_all).symm
    have hnd := hL_nodup
    rw [hsplit_eq, List.nodup_append] at hnd
    exact hnd.2.2 q hq1 q (List.mem_of_mem_take hq2) rfl
  have hmem_pool : ∀ q ∈ L_all, q.Prime ∧ 3 ≤ q ∧ (k + 1) / 4 < q ∧ q ≤ Q_max := by
    intro q hq
    rw [Finset.mem_toList] at hq
    simp only [P_pool, Finset.mem_filter, Finset.mem_range] at hq
    exact ⟨hq.2.1, hq.2.2.1, hq.2.2.2, by omega⟩
  have htags1_primes : ∀ q ∈ tags1, q.Prime ∧ (k + 1) / 4 < q ∧ q ≤ Q_max := fun q hq =>
    let h := hmem_pool q (List.mem_of_mem_take hq); ⟨h.1, h.2.2.1, h.2.2.2⟩
  have htags2_primes : ∀ q ∈ tags2, q.Prime ∧ (k + 1) / 4 < q ∧ q ≤ Q_max := fun q hq =>
    let h := hmem_pool q (List.mem_of_mem_drop (List.mem_of_mem_take hq)); ⟨h.1, h.2.2.1, h.2.2.2⟩
  have htags1_odd : ∀ q ∈ tags1, Odd q := fun q hq =>
    let h := hmem_pool q (List.mem_of_mem_take hq); h.1.odd_of_ne_two (by omega)
  have htags2_odd : ∀ q ∈ tags2, Odd q := fun q hq =>
    let h := hmem_pool q (List.mem_of_mem_drop (List.mem_of_mem_take hq)); h.1.odd_of_ne_two (by omega)
  -- Show α * R ≥ log (2 * k)
  set α := 1 / (4 * SigmaStar k)
  have hαR_ge : Real.log (2 * (k : ℝ)) ≤ α * (R : ℝ) := by
    have hlog2k_le : Real.log (2 * (k : ℝ)) ≤ 2 * Real.log ((k : ℝ) + 2) := by
      have h1 : 2 * (k : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at h2
    have hR_ge : 8 * C_sig * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 ≤ (R : ℝ) :=
      Nat.le_ceil _
    have hSig_le := hSigma k hk
    have hSig_pos := SigmaStar_pos hk
    dsimp [α]
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    calc Real.log (2 * (k : ℝ)) * (4 * SigmaStar k)
        ≤ (2 * Real.log ((k : ℝ) + 2)) *
            (4 * (C_sig * Real.log ((k : ℝ) + 2) * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2)) :=
          mul_le_mul hlog2k_le (by linarith) (by positivity) (by positivity)
      _ = 8 * C_sig * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 := by ring
      _ ≤ (R : ℝ) := hR_ge
  -- Both iterConvStar distributions have support > 2^(k-1)
  have hsupp_gt : ∀ (tags : List ℕ) (htags : ∀ q ∈ tags, Odd q), tags.length = R →
      2 ^ (k - 1) < (suppFin (iterConvStar hk tags htags)).card := by
    intro tags htags hlen
    have hdef := iterConvStar_deficit_le hk tags htags
    rw [hlen] at hdef
    have hexp_le : Real.exp (-α * (R : ℝ)) ≤ 1 / (2 * (k : ℝ)) := by
      have h1 : -α * (R : ℝ) ≤ -Real.log (2 * (k : ℝ)) := by linarith
      calc Real.exp (-α * (R : ℝ)) ≤ Real.exp (-Real.log (2 * (k : ℝ))) := Real.exp_le_exp.mpr h1
        _ = (Real.exp (Real.log (2 * (k : ℝ))))⁻¹ := Real.exp_neg _
        _ = 1 / (2 * (k : ℝ)) := by rw [Real.exp_log (by positivity), one_div]
    have hdef_lt : (k : ℝ) * Real.log 2 - Hnat (iterConvStar hk tags htags) < Real.log 2 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have h1 : Real.exp (-α * (R : ℝ)) * ((k : ℝ) * Real.log 2) ≤ Real.log 2 / 2 := by
        calc Real.exp (-α * (R : ℝ)) * ((k : ℝ) * Real.log 2)
            ≤ (1 / (2 * (k : ℝ))) * ((k : ℝ) * Real.log 2) :=
              mul_le_mul_of_nonneg_right hexp_le (by positivity)
          _ = Real.log 2 / 2 := by field_simp [hk_pos.ne']
      linarith
    have hH_le_log := Hnat_le_log_supp (iterConvStar hk tags htags)
    have hlog_gt : ((k - 1 : ℕ) : ℝ) * Real.log 2 < Real.log ((suppFin (iterConvStar hk tags htags)).card : ℝ) := by
      have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have : k - 1 + 1 = k := by omega
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
        linarith
      rw [hk_cast]; linarith
    have hpow_lt : ((2 ^ (k - 1) : ℕ) : ℝ) < ((suppFin (iterConvStar hk tags htags)).card : ℝ) := by
      by_contra hle; push Not at hle
      have hcard_pos : (0 : ℝ) < ((suppFin (iterConvStar hk tags htags)).card : ℝ) := by
        by_contra h0; push Not at h0
        have hcard0 : (suppFin (iterConvStar hk tags htags)).card = 0 := by
          have : (suppFin (iterConvStar hk tags htags)).card ≤ 0 := by exact_mod_cast h0
          omega
        rw [Finset.card_eq_zero] at hcard0
        have hsum0 : ∑ x : Fin (2 ^ k), (iterConvStar hk tags htags).p x = 0 := by
          apply Finset.sum_eq_zero; intro x _
          have hx : x ∉ suppFin (iterConvStar hk tags htags) := by rw [hcard0]; simp
          simp only [suppFin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
          exact le_antisymm hx ((iterConvStar hk tags htags).nonneg x)
        linarith [(iterConvStar hk tags htags).sum_one]
      have hlog_le : Real.log ((suppFin (iterConvStar hk tags htags)).card : ℝ) ≤ Real.log ((2 ^ (k - 1) : ℕ) : ℝ) :=
        Real.log_le_log hcard_pos hle
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_le
      linarith
    exact_mod_cast hpow_lt
  have hA_gt := hsupp_gt tags1 htags1_odd htags1_len
  have hB_gt := hsupp_gt tags2 htags2_odd htags2_len
  have hsum_gt : 2 ^ k < (suppFin (iterConvStar hk tags1 htags1_odd)).card +
      (suppFin (iterConvStar hk tags2 htags2_odd)).card := by
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    omega
  let target : Fin (2 ^ k) := ⟨a % 2 ^ k, Nat.mod_lt a (Nat.two_pow_pos k)⟩
  rcases pigeonhole_finset_cover (Nat.two_pow_pos k)
    (suppFin (iterConvStar hk tags1 htags1_odd)) (suppFin (iterConvStar hk tags2 htags2_odd))
    hsum_gt target with ⟨u, hu, v, hv, huv⟩
  rcases iterConvStar_supp_representable hk tags1 htags1_nodup htags1_primes htags1_odd u hu with
    ⟨S1, hS1_card, hS1_prop, hS1_sum⟩
  rcases iterConvStar_supp_representable hk tags2 htags2_nodup htags2_primes htags2_odd v hv with
    ⟨S2, hS2_card, hS2_prop, hS2_sum⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rcases hS1_prop d hd1 with ⟨_, _, _, _, q1, hq1m, hq1d, hq1u⟩
    rcases hS2_prop d hd2 with ⟨_, _, _, _, q2, hq2m, hq2d, _⟩
    have hq2i := htags2_primes q2 hq2m
    have hq2_3 : 3 ≤ q2 := by
      have := hq2i.1.two_le; have ho := htags2_odd q2 hq2m; rw [Nat.odd_iff] at ho; omega
    have heq := hq1u q2 hq2i.1 hq2_3 hq2i.2.1 hq2d
    exact htags_disj q1 hq1m (heq ▸ hq2m)
  refine ⟨S1 ∪ S2, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj]
    rw [htags1_len] at hS1_card; rw [htags2_len] at hS2_card; omega
  · intro d hd
    rw [Finset.mem_union] at hd
    rcases hd with hd1 | hd2
    · rcases hS1_prop d hd1 with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩
    · rcases hS2_prop d hd2 with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩
  · rw [Finset.sum_union hdisj]
    calc (S1.sum id + S2.sum id) % 2 ^ k
        = (S1.sum id % 2 ^ k + S2.sum id % 2 ^ k) % 2 ^ k := Nat.add_mod _ _ _
      _ = (u.val + v.val) % 2 ^ k := by rw [hS1_sum, hS2_sum]
      _ = target.val := huv
      _ = a % 2 ^ k := rfl

end Erdos18

end

section

-- vinnor: Alpha3Main.lean
/-!
# Erdos18/Alpha3Main.lean — Unconditional `h(n!) = O((log n)^3 (log log n)^2)` and `O((log n)^4)`

Formalizes the telescoping carry recursion, Stage 2 tail reduction, and Milestone 2–3 theorems:
1. `Erdos18.erdos18_alpha3_loglog2`:
     `∃ C : ℝ, ∀ n ≥ 2, ∀ t, 1 ≤ t → t ≤ n! → ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ n! ∧ 0 < d) ∧ S.sum id = t ∧ (S.card : ℝ) ≤ C * (Real.log n)^3 * (Real.log (Real.log (n + 16)))^2`.
2. `Erdos18.erdos18_alpha4`:
     Immediate corollary `h(n!) = O((log n)^4)`.
-/

namespace Erdos18

open Finset Nat Real

/-! ## Part 1: Elementary Log-Log Comparison Helpers -/

/-- For all `B : ℕ`, `1 < Real.log (Real.log (B + 16))`. -/
lemma one_lt_log_log_add16_all (B : ℕ) :
    1 < Real.log (Real.log ((B : ℝ) + 16)) := by
  have h16 : (16 : ℝ) ≤ (B : ℝ) + 16 := by linarith [show (0 : ℝ) ≤ (B : ℝ) by positivity]
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
  have hexp_lt : Real.exp 1 < Real.log ((B : ℝ) + 16) := by
    have h1 := Real.exp_one_lt_d9
    have h2 := Real.log_two_gt_d9
    have h3 : Real.log (16 : ℝ) ≤ Real.log ((B : ℝ) + 16) := Real.log_le_log (by norm_num) h16
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp_lt

/-- For all `k ≥ 2`, `Real.log (Real.log (k + 16)) ≤ Real.log (k + 2)`. -/
lemma log_log_add16_le_log_add2 {k : ℕ} (hk : 2 ≤ k) :
    Real.log (Real.log ((k : ℝ) + 16)) ≤ Real.log ((k : ℝ) + 2) := by
  have hlog_pos : 0 < Real.log ((k : ℝ) + 16) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k + 16))
  apply Real.log_le_log hlog_pos
  by_cases hk4 : 4 ≤ k
  · have hdiv_pos : (0 : ℝ) < ((k : ℝ) + 16) / 4 := by positivity
    have hmul : (k : ℝ) + 16 = 4 * (((k : ℝ) + 16) / 4) := by ring
    rw [hmul, Real.log_mul (by norm_num) hdiv_pos.ne']
    have h1 : Real.log (((k : ℝ) + 16) / 4) ≤ ((k : ℝ) + 16) / 4 - 1 :=
      Real.log_le_sub_one_of_pos hdiv_pos
    have hlog4 : Real.log (4 : ℝ) < 1.4 := by
      have h2 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      linarith [Real.log_two_lt_d9]
    have hk4r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    linarith
  · have h19 : (k : ℝ) + 16 ≤ 19 := by exact_mod_cast (by omega : k + 16 ≤ 19)
    have h4 : (4 : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ k + 2)
    have he3 : (19 : ℝ) < Real.exp 3 := by
      have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      have hlt : (2.71 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
      linarith [show (19 : ℝ) < (2.71 : ℝ) ^ 3 by norm_num]
    have hlog19 : Real.log ((k : ℝ) + 16) < 3 := by
      calc Real.log ((k : ℝ) + 16) ≤ Real.log (19 : ℝ) := Real.log_le_log (by positivity) h19
        _ < Real.log (Real.exp 3) := Real.log_lt_log (by norm_num) he3
        _ = 3 := Real.log_exp 3
    linarith

/-- The α = 3 covering count `R_alpha3` is always bounded above by the α = 5 covering count `R_alpha5`. -/
lemma ceil_alpha3_le_ceil_alpha5 {C_cov : ℝ} (hC : 0 < C_cov) {k : ℕ} (hk : 2 ≤ k) :
    Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2) ≤
      Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) := by
  apply Nat.ceil_mono
  have hll_nn : 0 ≤ Real.log (Real.log ((k : ℝ) + 16)) := (one_lt_log_log_add16_all k).le.trans' (by norm_num)
  have hsq : (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 ≤ (Real.log ((k : ℝ) + 2)) ^ 2 :=
    pow_le_pow_left₀ hll_nn (log_log_add16_le_log_add2 hk) 2
  have hcoef_nn : 0 ≤ C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 := by positivity
  calc C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2
      ≤ C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log ((k : ℝ) + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hcoef_nn
    _ = C_cov * (Real.log ((k : ℝ) + 2)) ^ 4 := by ring

/-! ## Part 2: Lemma 4* (Zero-Loss 2-adic Carry Recursion) -/

/-- **Lemma 4* (Carry Recursion for α = 3)**:
    Every `r < 2^B` (with `2 * B ≤ E`) is a sum of at most
    `C4 * (log (B + 2))^2 * (log (log (B + 16)))^2` distinct positive divisors of
    `2^E * oddPrimorial (E / 4)`. -/
theorem lemma4_carry_recursion_alpha3 :
    ∃ C4 : ℝ, 0 < C4 ∧ ∀ (B E r : ℕ), 2 * B ≤ E → r < 2 ^ B →
      ∃ S : Finset ℕ,
        (∀ d ∈ S, 0 < d ∧ d ∣ 2 ^ E * oddPrimorial (E / 4)) ∧
        S.sum id = r ∧
        (S.card : ℝ) ≤ C4 * (Real.log ((B : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((B : ℝ) + 16))) ^ 2 := by
  rcases mod_two_pow_covering_alpha3 with ⟨C_cov, hC_cov, hcov⟩
  rcases exists_bertrand_exceeds_R C_cov hC_cov with ⟨k0, hk0, hbert⟩
  rcases exists_B0_carry C_cov hC_cov k0 hk0 with ⟨B0, hB0, hcarry⟩
  set C4 : ℝ := max (5 * (B0 : ℝ)) (4 * (2 * C_cov + 2))
  have hC4_pos : 0 < C4 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C4, hC4_pos, ?_⟩
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    intro E r h2BE hr
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨∅, by simp, by simp, ?_⟩
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    by_cases hB_small : B ≤ B0
    · rcases binary_rep hr with ⟨S, hcard, hprop, hsum⟩
      refine ⟨S, ?_, hsum, ?_⟩
      · intro d hd
        rcases hprop d hd with ⟨hpos, hdvd, _⟩
        refine ⟨hpos, dvd_trans hdvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _)⟩
      · have hlog2_ge : (0.69 : ℝ) ≤ Real.log ((B : ℝ) + 2) := by
          have h2 : (2 : ℝ) ≤ (B : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ B by positivity]
          linarith [Real.log_le_log (by norm_num) h2, Real.log_two_gt_d9]
        have hpow_ge : (0.4 : ℝ) ≤ (Real.log ((B : ℝ) + 2)) ^ 2 := by
          have : (0.69 : ℝ) ^ 2 ≤ (Real.log ((B : ℝ) + 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) hlog2_ge 2
          linarith [show (0.4 : ℝ) ≤ (0.69 : ℝ) ^ 2 by norm_num]
        have hll_sq : (1 : ℝ) ≤ (Real.log (Real.log ((B : ℝ) + 16))) ^ 2 := by
          have h1 := one_lt_log_log_add16_all B
          nlinarith
        have hcard_le : (S.card : ℝ) ≤ (B0 : ℝ) := by exact_mod_cast le_trans hcard hB_small
        have hC4_ge : 5 * (B0 : ℝ) ≤ C4 := le_max_left _ _
        have hF_ge : (0.4 : ℝ) ≤ (Real.log ((B : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((B : ℝ) + 16))) ^ 2 := by
          nlinarith
        nlinarith
    push Not at hB_small
    by_cases hr_small : r < 2 ^ (B - 1)
    · have hB_lt : B - 1 < B := by omega
      rcases ih (B - 1) hB_lt E r (by omega) hr_small with ⟨S, hprop, hsum, hcard⟩
      refine ⟨S, hprop, hsum, le_trans hcard ?_⟩
      have hlog_le : Real.log (((B - 1 : ℕ) : ℝ) + 2) ≤ Real.log ((B : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : B - 1 + 2 ≤ B + 2))
      have hlog_sq : (Real.log (((B - 1 : ℕ) : ℝ) + 2)) ^ 2 ≤ (Real.log ((B : ℝ) + 2)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B - 1 + 2))) hlog_le 2
      have hll_le : Real.log (Real.log (((B - 1 : ℕ) : ℝ) + 16)) ≤ Real.log (Real.log ((B : ℝ) + 16)) :=
        Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < B - 1 + 16)))
          (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : B - 1 + 16 ≤ B + 16)))
      have hll_sq : (Real.log (Real.log (((B - 1 : ℕ) : ℝ) + 16))) ^ 2 ≤
          (Real.log (Real.log ((B : ℝ) + 16))) ^ 2 :=
        pow_le_pow_left₀ (by linarith [one_lt_log_log_add16_all (B - 1)]) hll_le 2
      have hmul := mul_le_mul hlog_sq hll_sq (by positivity) (by positivity)
      calc C4 * (Real.log (((B - 1 : ℕ) : ℝ) + 2)) ^ 2 * (Real.log (Real.log (((B - 1 : ℕ) : ℝ) + 16))) ^ 2
          = C4 * ((Real.log (((B - 1 : ℕ) : ℝ) + 2)) ^ 2 * (Real.log (Real.log (((B - 1 : ℕ) : ℝ) + 16))) ^ 2) := by ring
        _ ≤ C4 * ((Real.log ((B : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((B : ℝ) + 16))) ^ 2) :=
            mul_le_mul_of_nonneg_left hmul hC4_pos.le
        _ = C4 * (Real.log ((B : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((B : ℝ) + 16))) ^ 2 := by ring
    push Not at hr_small
    rcases hcarry B hB_small with ⟨hk_ge_k0, hb_lt_B, hpow43, hcarry_bound⟩
    set b := Nat.sqrt B + 1
    set k := B - b
    have hk_ge2 : 2 ≤ k := by omega
    have hQ_ge3 : 3 ≤ k / 2 := by omega
    have hR_le : Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2) ≤
        Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) := ceil_alpha3_le_ceil_alpha5 hC_cov hk_ge2
    have hbert_k : 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2) ≤
        oddPrimeCounting (k / 2) - oddPrimeCounting ((k + 1) / 4) :=
      le_trans (Nat.mul_le_mul_left 2 hR_le) (hbert k hk_ge_k0)
    rcases hcov k (k / 2) hk_ge2 hQ_ge3 hbert_k r with ⟨S1, hS1_card, hS1_prop, hS1_mod⟩
    have hS1_sum_le : S1.sum id ≤ 2 ^ (B - 1) := by
      have h1 : S1.sum id ≤ S1.card * ((k / 2) * 2 ^ k) := by
        calc S1.sum id ≤ ∑ _ ∈ S1, ((k / 2) * 2 ^ k) :=
              Finset.sum_le_sum fun d hd => le_of_lt (hS1_prop d hd).2.2.2
          _ = S1.card * ((k / 2) * 2 ^ k) := by simp
      have h2 : S1.card * ((k / 2) * 2 ^ k) ≤ 2 ^ (b - 1) * 2 ^ k := by
        calc S1.card * ((k / 2) * 2 ^ k)
            = (S1.card * (k / 2)) * 2 ^ k := by ring
          _ ≤ (2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) * (k / 2)) * 2 ^ k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_trans hS1_card (Nat.mul_le_mul_left 2 hR_le)))
          _ ≤ 2 ^ (b - 1) * 2 ^ k := Nat.mul_le_mul_right _ hcarry_bound
      have h3 : 2 ^ (b - 1) * 2 ^ k = 2 ^ (B - 1) := by rw [← pow_add]; congr 1; omega
      omega
    have hS1_le_r : S1.sum id ≤ r := le_trans hS1_sum_le hr_small
    have hdvd_diff : 2 ^ k ∣ (r - S1.sum id) := by
      have h1 := Nat.div_add_mod r (2 ^ k)
      have h2 := Nat.div_add_mod (S1.sum id) (2 ^ k)
      refine ⟨r / 2 ^ k - S1.sum id / 2 ^ k, ?_⟩
      rw [Nat.mul_sub]; omega
    set r' := (r - S1.sum id) / 2 ^ k
    have hr'_eq : S1.sum id + 2 ^ k * r' = r := by
      have hmul : 2 ^ k * r' = r - S1.sum id := Nat.mul_div_cancel' hdvd_diff
      omega
    have hr'_lt : r' < 2 ^ b := by
      have h2B : 2 ^ B = 2 ^ k * 2 ^ b := by rw [← pow_add]; congr 1; omega
      have hmul_lt : 2 ^ k * r' < 2 ^ k * 2 ^ b := by omega
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    have h2b_le : 2 * b ≤ E - k := by omega
    rcases ih b hb_lt_B (E - k) r' h2b_le hr'_lt with ⟨S2, hS2_prop, hS2_sum, hS2_card⟩
    let S2' := S2.image (2 ^ k * ·)
    have hdisj : Disjoint S1 S2' := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_image] at hd2
      rcases hd2 with ⟨a, _, rfl⟩
      exact (hS1_prop (2 ^ k * a) hd1).2.2.1 (dvd_mul_right (2 ^ k) a)
    refine ⟨S1 ∪ S2', ?_, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_union] at hd
      rcases hd with hd1 | hd2
      · rcases hS1_prop d hd1 with ⟨hpos, hdvd, _, _⟩
        refine ⟨hpos, dvd_trans hdvd ?_⟩
        exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (oddPrimorial_dvd_oddPrimorial (by omega))
      · rw [Finset.mem_image] at hd2
        rcases hd2 with ⟨a, ha, rfl⟩
        rcases hS2_prop a ha with ⟨hpos, hdvd⟩
        refine ⟨Nat.mul_pos (by positivity) hpos, ?_⟩
        have hmul_dvd : 2 ^ k * a ∣ 2 ^ k * (2 ^ (E - k) * oddPrimorial ((E - k) / 4)) :=
          Nat.mul_dvd_mul_left (2 ^ k) hdvd
        have hrew : 2 ^ k * (2 ^ (E - k) * oddPrimorial ((E - k) / 4)) =
            2 ^ E * oddPrimorial ((E - k) / 4) := by
          rw [← mul_assoc, ← pow_add, show k + (E - k) = E by omega]
        rw [hrew] at hmul_dvd
        exact dvd_trans hmul_dvd (Nat.mul_dvd_mul_left (2 ^ E) (oddPrimorial_dvd_oddPrimorial (by omega)))
    · rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
      simp only [id_eq]; rw [← Finset.mul_sum]
      have hsum2 : S2.sum (fun a => a) = r' := hS2_sum
      rw [hsum2]; exact hr'_eq
    · have hcard_eq : (S1 ∪ S2').card = S1.card + S2.card := by
        rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective S2 (fun a c h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
      rw [hcard_eq, Nat.cast_add]
      set FB : ℝ := (Real.log ((B : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((B : ℝ) + 16))) ^ 2
      have hlogb_le : Real.log ((b : ℝ) + 2) ≤ (3 / 4 : ℝ) * Real.log ((B : ℝ) + 2) := by
        have hcast : (((b : ℝ) + 2) ^ 4) ≤ (((B : ℝ) + 2) ^ 3) := by exact_mod_cast hpow43
        have hlog_ineq : Real.log (((b : ℝ) + 2) ^ 4) ≤ Real.log (((B : ℝ) + 2) ^ 3) :=
          Real.log_le_log (by positivity) hcast
        rw [Real.log_pow, Real.log_pow] at hlog_ineq
        push_cast at hlog_ineq
        linarith
      have hlogb_sq : (Real.log ((b : ℝ) + 2)) ^ 2 ≤ (9 / 16 : ℝ) * (Real.log ((B : ℝ) + 2)) ^ 2 := by
        have h1 : (Real.log ((b : ℝ) + 2)) ^ 2 ≤ ((3 / 4 : ℝ) * Real.log ((B : ℝ) + 2)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b + 2))) hlogb_le 2
        linarith [show ((3 / 4 : ℝ) * Real.log ((B : ℝ) + 2)) ^ 2 = (9 / 16 : ℝ) * (Real.log ((B : ℝ) + 2)) ^ 2 by ring]
      have hllb_sq : (Real.log (Real.log ((b : ℝ) + 16))) ^ 2 ≤ (Real.log (Real.log ((B : ℝ) + 16))) ^ 2 := by
        have h1 : Real.log (Real.log ((b : ℝ) + 16)) ≤ Real.log (Real.log ((B : ℝ) + 16)) :=
          Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < b + 16)))
            (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : b + 16 ≤ B + 16)))
        exact pow_le_pow_left₀ (by linarith [one_lt_log_log_add16_all b]) h1 2
      have hS2_le : (S2.card : ℝ) ≤ (9 / 16 : ℝ) * C4 * FB := by
        have hmul := mul_le_mul hlogb_sq hllb_sq (by positivity) (by positivity)
        have h1 : (Real.log ((b : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((b : ℝ) + 16))) ^ 2 ≤ (9 / 16 : ℝ) * FB := by
          dsimp [FB]; linarith
        calc (S2.card : ℝ)
            ≤ C4 * (Real.log ((b : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((b : ℝ) + 16))) ^ 2 := hS2_card
          _ = C4 * ((Real.log ((b : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((b : ℝ) + 16))) ^ 2) := by ring
          _ ≤ C4 * ((9 / 16 : ℝ) * FB) := mul_le_mul_of_nonneg_left h1 hC4_pos.le
          _ = (9 / 16 : ℝ) * C4 * FB := by ring
      have hFB_ge1 : (1 : ℝ) ≤ FB := by
        have hlogB_ge1 : (1 : ℝ) ≤ Real.log ((B : ℝ) + 2) := by
          have h4 : (4 : ℝ) ≤ (B : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ B + 2)
          have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
          linarith [Real.log_le_log (by norm_num) h4, Real.log_two_gt_d9]
        have hll_gt1 := one_lt_log_log_add16_all B
        have h1 : (1 : ℝ) ≤ (Real.log ((B : ℝ) + 2)) ^ 2 := one_le_pow₀ hlogB_ge1
        have h2 : (1 : ℝ) ≤ (Real.log (Real.log ((B : ℝ) + 16))) ^ 2 := one_le_pow₀ hll_gt1.le
        dsimp [FB]; nlinarith
      have hS1_le : (S1.card : ℝ) ≤ (2 * C_cov + 2) * FB := by
        have hc1 : (S1.card : ℝ) ≤
            2 * (Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2) : ℝ) := by
          exact_mod_cast hS1_card
        have hceil : (Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2) : ℝ) ≤
            C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hlogk_sq : (Real.log ((k : ℝ) + 2)) ^ 2 ≤ (Real.log ((B : ℝ) + 2)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2)))
            (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k + 2 ≤ B + 2))) 2
        have hllk_sq : (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 ≤ (Real.log (Real.log ((B : ℝ) + 16))) ^ 2 :=
          pow_le_pow_left₀ (by linarith [one_lt_log_log_add16_all k])
            (Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 16)))
              (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k + 16 ≤ B + 16)))) 2
        have hFk_le : (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 ≤ FB :=
          mul_le_mul hlogk_sq hllk_sq (by positivity) (by positivity)
        have hC_Fk : C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 ≤ C_cov * FB := by
          calc C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2
              = C_cov * ((Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2) := by ring
            _ ≤ C_cov * FB := mul_le_mul_of_nonneg_left hFk_le hC_cov.le
        linarith
      have hC4_ge : 4 * (2 * C_cov + 2) ≤ C4 := le_max_right _ _
      have hFB_nn : 0 ≤ FB := by positivity
      have hcomb : (2 * C_cov + 2) * FB + (9 / 16 : ℝ) * C4 * FB ≤ C4 * FB := by nlinarith
      calc (S1.card : ℝ) + (S2.card : ℝ)
          ≤ (2 * C_cov + 2) * FB + (9 / 16 : ℝ) * C4 * FB := by linarith
        _ ≤ C4 * FB := hcomb
        _ = C4 * (Real.log ((B : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((B : ℝ) + 16))) ^ 2 := by dsimp [FB]; ring

/-! ## Part 3: Stage 2* (Self-Similar Tail Recursion) -/

set_option maxHeartbeats 600000 in
/-- **Stage 2* (Tail Recursion for α = 3)**:
    Every `x < 2^E * oddPrimorial (E / 4)` (for `E ≥ 1`) is a sum of at most
    `C5 * (log (E + 2))^3 * (log (log (E + 16)))^2` distinct positive divisors of
    `2^E * oddPrimorial (E / 4)`. -/
theorem stage2_tail_recursion_alpha3 :
    ∃ C5 : ℝ, 0 < C5 ∧ ∀ (E x : ℕ), 1 ≤ E → x < 2 ^ E * oddPrimorial (E / 4) →
      ∃ S : Finset ℕ,
        (∀ d ∈ S, 0 < d ∧ d ∣ 2 ^ E * oddPrimorial (E / 4)) ∧
        S.sum id = x ∧
        (S.card : ℝ) ≤ C5 * (Real.log ((E : ℝ) + 2)) ^ 3 * (Real.log (Real.log ((E : ℝ) + 16))) ^ 2 := by
  rcases mod_two_pow_covering_alpha3 with ⟨C_cov, hC_cov, hcov⟩
  rcases exists_bertrand_exceeds_R C_cov hC_cov with ⟨k0, hk0, hbert⟩
  rcases lemma4_carry_recursion_alpha3 with ⟨C4, hC4, hlem4⟩
  rcases exists_E0_stage2 C_cov hC_cov k0 hk0 with ⟨E0, hE0, hstage2⟩
  set M_base : ℕ := 2 ^ E0 * oddPrimorial (E0 / 4) + 1
  set C5 : ℝ := max (10 * (M_base : ℝ)) (2 * (2 * C_cov + 2 + C4))
  have hC5_pos : 0 < C5 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C5, hC5_pos, ?_⟩
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro x hE1 hx
    by_cases hE_small : E ≤ E0
    · rcases practical_M_tail E hE1 x hx with ⟨S, hprop, hsum⟩
      refine ⟨S, hprop, hsum, ?_⟩
      have hsub : S ⊆ Finset.range M_base := by
        intro d hd
        rw [Finset.mem_range]
        have hd_le : d ≤ 2 ^ E * oddPrimorial (E / 4) :=
          Nat.le_of_dvd (Nat.mul_pos (by positivity) (oddPrimorial_pos _)) (hprop d hd).2
        have hM_le : 2 ^ E * oddPrimorial (E / 4) ≤ 2 ^ E0 * oddPrimorial (E0 / 4) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hE_small)
            (Nat.le_of_dvd (oddPrimorial_pos _) (oddPrimorial_dvd_oddPrimorial (by omega)))
        omega
      have hcard_le : (S.card : ℝ) ≤ (M_base : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
      have hlog_ge : (0.69 : ℝ) ≤ Real.log ((E : ℝ) + 2) := by
        have h2 : (2 : ℝ) ≤ (E : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ E by positivity]
        linarith [Real.log_le_log (by norm_num) h2, Real.log_two_gt_d9]
      have hpow3_ge : (0.3 : ℝ) ≤ (Real.log ((E : ℝ) + 2)) ^ 3 := by
        have : (0.69 : ℝ) ^ 3 ≤ (Real.log ((E : ℝ) + 2)) ^ 3 := pow_le_pow_left₀ (by norm_num) hlog_ge 3
        linarith [show (0.3 : ℝ) ≤ (0.69 : ℝ) ^ 3 by norm_num]
      have hll_sq : (1 : ℝ) ≤ (Real.log (Real.log ((E : ℝ) + 16))) ^ 2 := by
        have := one_lt_log_log_add16_all E; nlinarith
      have hC5_ge : 10 * (M_base : ℝ) ≤ C5 := le_max_left _ _
      have hprod_ge : (0.3 : ℝ) ≤ (Real.log ((E : ℝ) + 2)) ^ 3 * (Real.log (Real.log ((E : ℝ) + 16))) ^ 2 := by
        nlinarith
      nlinarith
    push Not at hE_small
    by_cases hx_small : x < 2 ^ (E / 2)
    · rcases hlem4 (E / 2) E x (by omega) hx_small with ⟨S, hprop, hsum, hcard⟩
      refine ⟨S, hprop, hsum, ?_⟩
      have hlog_le : Real.log ((E / 2 : ℕ) + 2 : ℝ) ≤ Real.log ((E : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E / 2 + 2 ≤ E + 2))
      have hlog2 : (Real.log ((E / 2 : ℕ) + 2 : ℝ)) ^ 2 ≤ (Real.log ((E : ℝ) + 2)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ E / 2 + 2))) hlog_le 2
      have hll_sq : (Real.log (Real.log (((E / 2 : ℕ) : ℝ) + 16))) ^ 2 ≤
          (Real.log (Real.log ((E : ℝ) + 16))) ^ 2 :=
        pow_le_pow_left₀ (by linarith [one_lt_log_log_add16_all (E / 2)])
          (Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < E / 2 + 16)))
            (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E / 2 + 16 ≤ E + 16)))) 2
      have hlog_ge1 : (1 : ℝ) ≤ Real.log ((E : ℝ) + 2) := by
        have h4 : (4 : ℝ) ≤ (E : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ E + 2)
        have hlog4' : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        linarith [Real.log_le_log (by norm_num) h4, Real.log_two_gt_d9]
      have hpow23 : (Real.log ((E : ℝ) + 2)) ^ 2 ≤ (Real.log ((E : ℝ) + 2)) ^ 3 := by
        have : (Real.log ((E : ℝ) + 2)) ^ 2 * 1 ≤ (Real.log ((E : ℝ) + 2)) ^ 2 * Real.log ((E : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
        linarith
      have hC4_le : C4 ≤ C5 := le_trans (by linarith) (le_max_right _ _)
      have hmul := mul_le_mul (le_trans hlog2 hpow23) hll_sq (by positivity) (by positivity)
      calc (S.card : ℝ)
          ≤ C4 * (Real.log ((E / 2 : ℕ) + 2 : ℝ)) ^ 2 * (Real.log (Real.log (((E / 2 : ℕ) : ℝ) + 16))) ^ 2 := hcard
        _ = C4 * ((Real.log ((E / 2 : ℕ) + 2 : ℝ)) ^ 2 * (Real.log (Real.log (((E / 2 : ℕ) : ℝ) + 16))) ^ 2) := by ring
        _ ≤ C4 * ((Real.log ((E : ℝ) + 2)) ^ 3 * (Real.log (Real.log ((E : ℝ) + 16))) ^ 2) :=
            mul_le_mul_of_nonneg_left hmul hC4.le
        _ ≤ C5 * ((Real.log ((E : ℝ) + 2)) ^ 3 * (Real.log (Real.log ((E : ℝ) + 16))) ^ 2) :=
            mul_le_mul_of_nonneg_right hC4_le (by positivity)
        _ = C5 * (Real.log ((E : ℝ) + 2)) ^ 3 * (Real.log (Real.log ((E : ℝ) + 16))) ^ 2 := by ring
    push Not at hx_small
    rcases hstage2 E hE_small with ⟨hk_ge_k0, hcarry2, hlog_drop⟩
    set k := 45 * E / 100
    set E_next := E - k
    set U_top := ∏ p ∈ (Finset.Ioc (E_next / 4) (E / 4)).filter Nat.Prime, p
    have hU_pos : 0 < U_top := Finset.prod_pos fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp; omega
    have hodd_split : oddPrimorial (E / 4) = oddPrimorial (E_next / 4) * U_top :=
      oddPrimorial_eq_mul_uTop (by omega) (by omega)
    have hU_lt : U_top < 2 ^ (E_next / 2) := by
      have hdvd : U_top ∣ Nat.choose (E / 4) (E_next / 4) := uTop_dvd_choose (by omega) (by omega)
      have hch_pos : 0 < Nat.choose (E / 4) (E_next / 4) := Nat.choose_pos (by omega)
      have hU_le_ch : U_top ≤ Nat.choose (E / 4) (E_next / 4) := Nat.le_of_dvd hch_pos hdvd
      have hch_le : Nat.choose (E / 4) (E_next / 4) ≤ 2 ^ (E / 4) := by
        have hsum := Nat.sum_range_choose (E / 4)
        rw [← hsum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have hpow_lt : 2 ^ (E / 4) < 2 ^ (E_next / 2) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hR_le : Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2) ≤
        Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) := ceil_alpha3_le_ceil_alpha5 hC_cov (by omega)
    have hbert_stage2 : 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2) ≤
        oddPrimeCounting (E / 4) - oddPrimeCounting ((k + 1) / 4) := by
      have hb := hbert k hk_ge_k0
      have hmono := oddPrimeCounting_mono (show k / 2 ≤ E / 4 by omega)
      have hmul := Nat.mul_le_mul_left 2 hR_le
      omega
    rcases hcov k (E / 4) (by omega) (by omega) hbert_stage2 x with ⟨S1, hS1_card, hS1_prop, hS1_mod⟩
    have hS1_sum_le : S1.sum id ≤ 2 ^ (E / 2) := by
      have h1 : S1.sum id ≤ S1.card * ((E / 4) * 2 ^ k) := by
        calc S1.sum id ≤ ∑ _ ∈ S1, ((E / 4) * 2 ^ k) :=
              Finset.sum_le_sum fun d hd => le_of_lt (hS1_prop d hd).2.2.2
          _ = S1.card * ((E / 4) * 2 ^ k) := by simp
      have h2 : S1.card * ((E / 4) * 2 ^ k) ≤ 2 ^ (E / 2) := by
        calc S1.card * ((E / 4) * 2 ^ k)
            = S1.card * (E / 4) * 2 ^ k := by ring
          _ ≤ 2 * Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 4) * (E / 4) * 2 ^ k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_trans hS1_card (Nat.mul_le_mul_left 2 hR_le)))
          _ ≤ 2 ^ (E / 2) := hcarry2
      omega
    have hS1_le_x : S1.sum id ≤ x := le_trans hS1_sum_le hx_small
    have hdvd_diff : 2 ^ k ∣ (x - S1.sum id) := by
      have h1 := Nat.div_add_mod x (2 ^ k)
      have h2 := Nat.div_add_mod (S1.sum id) (2 ^ k)
      refine ⟨x / 2 ^ k - S1.sum id / 2 ^ k, ?_⟩
      rw [Nat.mul_sub]; omega
    set y := (x - S1.sum id) / 2 ^ k
    have hy_eq : S1.sum id + 2 ^ k * y = x := by
      have hmul : 2 ^ k * y = x - S1.sum id := Nat.mul_div_cancel' hdvd_diff
      omega
    have hy_lt : y < (2 ^ E_next * oddPrimorial (E_next / 4)) * U_top := by
      have hM_eq : 2 ^ E * oddPrimorial (E / 4) = 2 ^ k * ((2 ^ E_next * oddPrimorial (E_next / 4)) * U_top) := by
        rw [hodd_split]
        have h2E : 2 ^ E = 2 ^ k * 2 ^ E_next := by rw [← pow_add]; congr 1; omega
        rw [h2E]; ring
      have hmul_lt : 2 ^ k * y < 2 ^ k * ((2 ^ E_next * oddPrimorial (E_next / 4)) * U_top) := by omega
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    set r1 := y % U_top
    set q1 := y / U_top
    have hr1_lt : r1 < 2 ^ (E_next / 2) := lt_trans (Nat.mod_lt y hU_pos) hU_lt
    have hq1_lt : q1 < 2 ^ E_next * oddPrimorial (E_next / 4) := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    rcases hlem4 (E_next / 2) E_next r1 (by omega) hr1_lt with ⟨S2_raw, hS2_prop, hS2_sum, hS2_card⟩
    rcases ih E_next (by omega) q1 (by omega) hq1_lt with ⟨S3_raw, hS3_prop, hS3_sum, hS3_card⟩
    let S2 := S2_raw.image (2 ^ k * ·)
    let S3 := S3_raw.image (2 ^ k * U_top * ·)
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2; rw [Finset.mem_image] at hd2; rcases hd2 with ⟨a, _, rfl⟩
      exact (hS1_prop (2 ^ k * a) hd1).2.2.1 (dvd_mul_right (2 ^ k) a)
    have hdisj13 : Disjoint S1 S3 := by
      rw [Finset.disjoint_left]
      intro d hd1 hd3; rw [Finset.mem_image] at hd3; rcases hd3 with ⟨b, _, rfl⟩
      exact (hS1_prop (2 ^ k * U_top * b) hd1).2.2.1 (by rw [mul_assoc]; exact dvd_mul_right (2 ^ k) (U_top * b))
    have hdisj23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]
      intro d hd2 hd3; rw [Finset.mem_image] at hd2 hd3
      rcases hd2 with ⟨a, ha, rfl⟩; rcases hd3 with ⟨b, hb, hab⟩
      have hb_pos : 0 < b := (hS3_prop b hb).1
      have ha_eq : a = U_top * b := by
        have h1 : 2 ^ k * (U_top * b) = 2 ^ k * a := by linarith
        exact (Nat.eq_of_mul_eq_mul_left (by positivity) h1).symm
      have ha_le : a ≤ r1 := by rw [← hS2_sum]; exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha
      have hU_le : U_top ≤ U_top * b := Nat.le_mul_of_pos_right U_top hb_pos
      have hr1_lt_U : r1 < U_top := Nat.mod_lt y hU_pos
      omega
    have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
    refine ⟨(S1 ∪ S2) ∪ S3, ?_, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_union, Finset.mem_union] at hd
      rcases hd with (hd1 | hd2) | hd3
      · rcases hS1_prop d hd1 with ⟨hpos, hdvd, _, _⟩
        exact ⟨hpos, dvd_trans hdvd (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) _)⟩
      · rw [Finset.mem_image] at hd2; rcases hd2 with ⟨a, ha, rfl⟩
        rcases hS2_prop a ha with ⟨hpos, hdvd⟩
        refine ⟨Nat.mul_pos (by positivity) hpos, ?_⟩
        have hmul := Nat.mul_dvd_mul_left (2 ^ k) hdvd
        have hrew : 2 ^ k * (2 ^ E_next * oddPrimorial (E_next / 4)) = 2 ^ E * oddPrimorial (E_next / 4) := by
          rw [← mul_assoc, ← pow_add, show k + E_next = E by omega]
        rw [hrew] at hmul
        exact dvd_trans hmul (Nat.mul_dvd_mul_left (2 ^ E) (oddPrimorial_dvd_oddPrimorial (by omega)))
      · rw [Finset.mem_image] at hd3; rcases hd3 with ⟨b, hb, rfl⟩
        rcases hS3_prop b hb with ⟨hpos, hdvd⟩
        refine ⟨Nat.mul_pos (Nat.mul_pos (by positivity) hU_pos) hpos, ?_⟩
        have hmul := Nat.mul_dvd_mul_left (2 ^ k * U_top) hdvd
        have hrew : 2 ^ k * U_top * (2 ^ E_next * oddPrimorial (E_next / 4)) = 2 ^ E * oddPrimorial (E / 4) := by
          rw [hodd_split]
          have h2E : 2 ^ E = 2 ^ k * 2 ^ E_next := by rw [← pow_add]; congr 1; omega
          rw [h2E]; ring
        rwa [hrew] at hmul
    · rw [Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
      have hS2_sum' : S2.sum id = 2 ^ k * r1 := by
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
        simp only [id_eq]; rw [← Finset.mul_sum]; exact congrArg (2 ^ k * ·) hS2_sum
      have hS3_sum' : S3.sum id = 2 ^ k * U_top * q1 := by
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) hU_pos) h)]
        simp only [id_eq]; rw [← Finset.mul_sum]; exact congrArg (2 ^ k * U_top * ·) hS3_sum
      rw [hS2_sum', hS3_sum']
      have hy_div : U_top * q1 + r1 = y := Nat.div_add_mod y U_top
      have hmul_y : 2 ^ k * r1 + 2 ^ k * U_top * q1 = 2 ^ k * y := by
        calc 2 ^ k * r1 + 2 ^ k * U_top * q1 = 2 ^ k * (U_top * q1 + r1) := by ring
          _ = 2 ^ k * y := by rw [hy_div]
      linarith [hy_eq, hmul_y]
    · have hcard_eq : ((S1 ∪ S2) ∪ S3).card = S1.card + S2_raw.card + S3_raw.card := by
        rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12,
            Finset.card_image_of_injective S2_raw (fun a c h => Nat.eq_of_mul_eq_mul_left (by positivity) h),
            Finset.card_image_of_injective S3_raw (fun a c h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) hU_pos) h)]
      rw [hcard_eq, Nat.cast_add, Nat.cast_add]
      set L := Real.log ((E : ℝ) + 2)
      set Ln := Real.log ((E_next : ℝ) + 2)
      set LL := Real.log (Real.log ((E : ℝ) + 16))
      set LLn := Real.log (Real.log ((E_next : ℝ) + 16))
      have hL_ge1 : (1 : ℝ) ≤ L := by
        have h4 : (4 : ℝ) ≤ (E : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ E + 2)
        have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        linarith [Real.log_le_log (by norm_num) h4, Real.log_two_gt_d9]
      have hLL_gt1 : 1 < LL := one_lt_log_log_add16_all E
      have hLn_nn : 0 ≤ Ln := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ E_next + 2))
      have hLn_le_L : Ln ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E_next + 2 ≤ E + 2))
      have hLn3 : Ln ^ 3 ≤ L ^ 3 - (1 / 2 : ℝ) * L ^ 2 := by
        have hLn2 : Ln ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hLn_nn hLn_le_L 2
        have h1 : Ln ^ 3 = Ln * Ln ^ 2 := by ring
        have h2 : Ln * Ln ^ 2 ≤ (L - 1 / 2) * L ^ 2 :=
          mul_le_mul hlog_drop hLn2 (by positivity) (by linarith)
        linarith
      have hLLn_sq : LLn ^ 2 ≤ LL ^ 2 :=
        pow_le_pow_left₀ (by linarith [one_lt_log_log_add16_all E_next])
          (Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < E_next + 16)))
            (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E_next + 16 ≤ E + 16)))) 2
      have hS1_le : (S1.card : ℝ) ≤ (2 * C_cov + 2) * L ^ 2 * LL ^ 2 := by
        have hc1 : (S1.card : ℝ) ≤
            2 * (Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2) : ℝ) := by
          exact_mod_cast hS1_card
        have hceil : (Nat.ceil (C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2) : ℝ) ≤
            C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hlogk2 : (Real.log ((k : ℝ) + 2)) ^ 2 ≤ L ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2)))
            (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k + 2 ≤ E + 2))) 2
        have hllk2 : (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 ≤ LL ^ 2 :=
          pow_le_pow_left₀ (by linarith [one_lt_log_log_add16_all k])
            (Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 16)))
              (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k + 16 ≤ E + 16)))) 2
        have hprod_le : (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 ≤ L ^ 2 * LL ^ 2 :=
          mul_le_mul hlogk2 hllk2 (by positivity) (by positivity)
        have h1_le : (1 : ℝ) ≤ L ^ 2 * LL ^ 2 := by
          have h1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL_ge1
          have h2 : (1 : ℝ) ≤ LL ^ 2 := one_le_pow₀ hLL_gt1.le
          nlinarith
        have hC_prod : C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2 ≤
            C_cov * (L ^ 2 * LL ^ 2) := by
          calc C_cov * (Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2
              = C_cov * ((Real.log ((k : ℝ) + 2)) ^ 2 * (Real.log (Real.log ((k : ℝ) + 16))) ^ 2) := by ring
            _ ≤ C_cov * (L ^ 2 * LL ^ 2) := mul_le_mul_of_nonneg_left hprod_le hC_cov.le
        nlinarith
      have hS2_le : (S2_raw.card : ℝ) ≤ C4 * L ^ 2 * LL ^ 2 := by
        have hlog2 : (Real.log ((E_next / 2 : ℕ) + 2 : ℝ)) ^ 2 ≤ L ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ E_next / 2 + 2)))
            (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E_next / 2 + 2 ≤ E + 2))) 2
        have hll2 : (Real.log (Real.log (((E_next / 2 : ℕ) : ℝ) + 16))) ^ 2 ≤ LL ^ 2 :=
          pow_le_pow_left₀ (by linarith [one_lt_log_log_add16_all (E_next / 2)])
            (Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < E_next / 2 + 16)))
              (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E_next / 2 + 16 ≤ E + 16)))) 2
        have hmul := mul_le_mul hlog2 hll2 (by positivity) (by positivity)
        calc (S2_raw.card : ℝ)
            ≤ C4 * (Real.log ((E_next / 2 : ℕ) + 2 : ℝ)) ^ 2 *
                (Real.log (Real.log (((E_next / 2 : ℕ) : ℝ) + 16))) ^ 2 := hS2_card
          _ = C4 * ((Real.log ((E_next / 2 : ℕ) + 2 : ℝ)) ^ 2 *
                (Real.log (Real.log (((E_next / 2 : ℕ) : ℝ) + 16))) ^ 2) := by ring
          _ ≤ C4 * (L ^ 2 * LL ^ 2) := mul_le_mul_of_nonneg_left hmul hC4.le
          _ = C4 * L ^ 2 * LL ^ 2 := by ring
      have hS3_le : (S3_raw.card : ℝ) ≤ C5 * (L ^ 3 - (1 / 2 : ℝ) * L ^ 2) * LL ^ 2 := by
        have h1 : Ln ^ 3 * LLn ^ 2 ≤ (L ^ 3 - (1 / 2 : ℝ) * L ^ 2) * LL ^ 2 :=
          mul_le_mul hLn3 hLLn_sq (by positivity) (by nlinarith)
        calc (S3_raw.card : ℝ)
            ≤ C5 * Ln ^ 3 * LLn ^ 2 := hS3_card
          _ = C5 * (Ln ^ 3 * LLn ^ 2) := by ring
          _ ≤ C5 * ((L ^ 3 - (1 / 2 : ℝ) * L ^ 2) * LL ^ 2) := mul_le_mul_of_nonneg_left h1 hC5_pos.le
          _ = C5 * (L ^ 3 - (1 / 2 : ℝ) * L ^ 2) * LL ^ 2 := by ring
      have hC5_ge : 2 * (2 * C_cov + 2 + C4) ≤ C5 := le_max_right _ _
      have hL2LL2_nn : 0 ≤ L ^ 2 * LL ^ 2 := by positivity
      have hcoef_le : (2 * C_cov + 2 + C4) * (L ^ 2 * LL ^ 2) ≤ (1 / 2 : ℝ) * C5 * (L ^ 2 * LL ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hL2LL2_nn
      linarith

/-! ## Part 4: Main Theorems `erdos18_alpha3_loglog2` and `erdos18_alpha4` -/

/-- **Main Theorem (Erdős Problem #18 — `h(n!) = O((log n)^3 (log log n)^2)`)**:
    There exists an absolute constant `C : ℝ` such that for every `n ≥ 2` and every integer
    `1 ≤ t ≤ n!`, `t` can be written as a sum of at most
    `C * (Real.log n)^3 * (Real.log (Real.log (n + 16)))^2` distinct positive divisors of `n!`. -/
theorem erdos18_alpha3_loglog2 :
    ∃ C : ℝ, ∀ n : ℕ, n ≥ 2 → ∀ t : ℕ, 1 ≤ t → t ≤ n.factorial →
      ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ n.factorial ∧ 0 < d) ∧
        S.sum id = t ∧
        (S.card : ℝ) ≤ C * (Real.log n) ^ 3 * (Real.log (Real.log ((n : ℝ) + 16))) ^ 2 := by
  rcases lemma4_carry_recursion_alpha3 with ⟨C4, hC4, hlem4⟩
  rcases stage2_tail_recursion_alpha3 with ⟨C5, hC5, hstage2⟩
  set C_small : ℝ := 10 * ((Nat.factorial 64 : ℕ) : ℝ)
  set C_big : ℝ := 25 * C4 * 9 + C5 * 27 + 10
  set C : ℝ := max C_small C_big
  refine ⟨C, ?_⟩
  intro n hn t ht1 htfac
  have hll_n_gt1 : 1 < Real.log (Real.log ((n : ℝ) + 16)) := one_lt_log_log_add16_all n
  have hll_n_sq : (1 : ℝ) ≤ (Real.log (Real.log ((n : ℝ) + 16))) ^ 2 := by nlinarith
  -- Case 1: t = n!
  by_cases hteq : t = n.factorial
  · subst hteq
    refine ⟨{n.factorial}, ?_, by simp, ?_⟩
    · intro d hd; rw [Finset.mem_singleton] at hd; subst hd
      exact ⟨dvd_refl _, Nat.factorial_pos n⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      have hlog_ge : (0.69 : ℝ) ≤ Real.log (n : ℝ) := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Real.log_le_log (by norm_num) h2, Real.log_two_gt_d9]
      have hpow3_ge : (0.3 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
        have : (0.69 : ℝ) ^ 3 ≤ (Real.log (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hlog_ge 3
        linarith [show (0.3 : ℝ) ≤ (0.69 : ℝ) ^ 3 by norm_num]
      have hC_ge : 10 ≤ C := le_trans (by linarith) (le_max_right _ _)
      have hprod_ge : (0.3 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 * (Real.log (Real.log ((n : ℝ) + 16))) ^ 2 := by
        nlinarith
      nlinarith
  have ht_lt : t < n.factorial := lt_of_le_of_ne htfac hteq
  -- Case 2: n < 64
  by_cases hn_small : n < 64
  · rcases practical_factorial n (by omega) t ht_lt with ⟨S, hprop, hsum⟩
    refine ⟨S, fun d hd => ⟨(hprop d hd).2, (hprop d hd).1⟩, hsum, ?_⟩
    have hsub' : S ⊆ Finset.Icc 1 (Nat.factorial 64) := by
      intro d hd; rw [Finset.mem_Icc]
      have hd_le : d ≤ n.factorial := Nat.le_of_dvd (Nat.factorial_pos n) (hprop d hd).2
      have hfac_le : n.factorial ≤ Nat.factorial 64 := Nat.factorial_le (by omega)
      exact ⟨(hprop d hd).1, le_trans hd_le hfac_le⟩
    have hcard_le' : (S.card : ℝ) ≤ (Nat.factorial 64 : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub') (by simp)
    have hlog_ge : (0.69 : ℝ) ≤ Real.log (n : ℝ) := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.log_le_log (by norm_num) h2, Real.log_two_gt_d9]
    have hpow3_ge : (0.3 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
      have : (0.69 : ℝ) ^ 3 ≤ (Real.log (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hlog_ge 3
      linarith [show (0.3 : ℝ) ≤ (0.69 : ℝ) ^ 3 by norm_num]
    have hC_ge : 10 * (Nat.factorial 64 : ℝ) ≤ C := le_max_left _ _
    have hprod_ge : (0.3 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 * (Real.log (Real.log ((n : ℝ) + 16))) ^ 2 := by
      nlinarith
    nlinarith
  -- Case 3: n ≥ 64
  push Not at hn_small
  set E := n.factorial.factorization 2
  have hE_bounds := factorial_two_val_bounds n
  have hE_lo : n / 2 ≤ E := hE_bounds.1
  have hE_hi : E ≤ n := hE_bounds.2
  set M := 2 ^ E * oddPrimorial (E / 4)
  have hM_dvd : M ∣ n.factorial := M_tail_dvd_factorial n
  have hM_pos : 0 < M := Nat.mul_pos (by positivity) (oddPrimorial_pos _)
  set U := n.factorial / M
  have hMU : M * U = n.factorial := Nat.mul_div_cancel' hM_dvd
  have hU_pos : 1 ≤ U := by
    by_contra h0; push Not at h0
    have hU0 : U = 0 := Nat.lt_one_iff.mp h0
    rw [hU0, mul_zero] at hMU
    exact Nat.factorial_ne_zero n hMU.symm
  set K := 2 ^ (E / 2)
  have hn_le_2E4 : n ≤ 2 ^ (E / 4) :=
    le_trans (nat_le_two_pow_div_eight hn_small) (Nat.pow_le_pow_right (by omega) (by omega))
  have hn_le_K : n ≤ K := le_trans hn_le_2E4 (Nat.pow_le_pow_right (by omega) (by omega))
  have hU_primes : ∀ p : ℕ, p.Prime → p ∣ U → p ≤ n := by
    intro p hp hpd
    have hpd_fac : p ∣ n.factorial := dvd_trans hpd (by rw [← hMU]; exact dvd_mul_left U M)
    exact (Nat.Prime.dvd_factorial hp).mp hpd_fac
  rcases greedy_factorize n K (by omega) hn_le_K U hU_pos hU_primes with ⟨Ds, hDs_prod, hDs_mem, hDs_len⟩
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith [Real.log_le_log (by norm_num) h4, Real.log_two_gt_d9]
  have hDs_len_le : (Ds.length : ℝ) ≤ 25 * Real.log (n : ℝ) := by
    have hKn_ge : 2 ^ (n / 8) ≤ K / n := by
      have h1 : 2 ^ (n / 8) * n ≤ 2 ^ (E / 4) * 2 ^ (E / 4) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) hn_le_2E4
      have h2 : 2 ^ (E / 4) * 2 ^ (E / 4) ≤ K := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans h1 h2)
    have hpow_le_fac : (2 ^ (n / 8)) ^ (Ds.length - 1) ≤ n ^ n := by
      have h1 : (2 ^ (n / 8)) ^ (Ds.length - 1) ≤ (K / n) ^ (Ds.length - 1) := Nat.pow_le_pow_left hKn_ge _
      have h2 : U ≤ n.factorial := by rw [← hMU]; exact Nat.le_mul_of_pos_left U hM_pos
      have h3 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      exact le_trans h1 (le_trans hDs_len (le_trans h2 h3))
    have hreal : (((2 : ℝ) ^ (n / 8)) ^ (Ds.length - 1)) ≤ (n : ℝ) ^ n := by exact_mod_cast hpow_le_fac
    have hlog_ineq : Real.log (((2 : ℝ) ^ (n / 8)) ^ (Ds.length - 1)) ≤ Real.log ((n : ℝ) ^ n) :=
      Real.log_le_log (by positivity) hreal
    rw [Real.log_pow, Real.log_pow, Real.log_pow] at hlog_ineq
    have hn8_ge : (n : ℝ) / 16 ≤ ((n / 8 : ℕ) : ℝ) := by
      have : n ≤ 8 * (n / 8) + 7 := by omega
      have hcast : (n : ℝ) ≤ 8 * ((n / 8 : ℕ) : ℝ) + 7 := by exact_mod_cast this
      have hn64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_small
      linarith
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hstep : ((Ds.length - 1 : ℕ) : ℝ) * ((n : ℝ) / 16 * 0.69) ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have h1 : (n : ℝ) / 16 * 0.69 ≤ ((n / 8 : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul hn8_ge hlog2 (by norm_num) (by positivity)
      have h2 : ((Ds.length - 1 : ℕ) : ℝ) * ((n : ℝ) / 16 * 0.69) ≤
          ((Ds.length - 1 : ℕ) : ℝ) * (((n / 8 : ℕ) : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlm1 : ((Ds.length - 1 : ℕ) : ℝ) ≤ 24 * Real.log (n : ℝ) := by nlinarith
    have hlen_cast : (Ds.length : ℝ) ≤ ((Ds.length - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : Ds.length ≤ (Ds.length - 1) + 1)
    linarith
  have hlogE_le : Real.log ((E : ℝ) + 2) ≤ 3 * Real.log (n : ℝ) := by
    have hE2_le : (E : ℝ) + 2 ≤ (n : ℝ) ^ 3 := by
      have h1 : E + 2 ≤ n ^ 3 := by
        have h2 : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
        have h3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 * n ≤ n ^ 2 := by nlinarith
        omega
      exact_mod_cast h1
    have h1 := Real.log_le_log (by positivity) hE2_le
    rw [Real.log_pow] at h1; push_cast at h1; exact h1
  have hlogE_nn : 0 ≤ Real.log ((E : ℝ) + 2) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ E + 2))
  have hllE_sq : (Real.log (Real.log ((E : ℝ) + 16))) ^ 2 ≤ (Real.log (Real.log ((n : ℝ) + 16))) ^ 2 :=
    pow_le_pow_left₀ (by linarith [one_lt_log_log_add16_all E])
      (Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < E + 16)))
        (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E + 16 ≤ n + 16)))) 2
  have hllE2_sq : (Real.log (Real.log (((E / 2 : ℕ) : ℝ) + 16))) ^ 2 ≤ (Real.log (Real.log ((n : ℝ) + 16))) ^ 2 :=
    pow_le_pow_left₀ (by linarith [one_lt_log_log_add16_all (E / 2)])
      (Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < E / 2 + 16)))
        (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E / 2 + 16 ≤ n + 16)))) 2
  set LLn := Real.log (Real.log ((n : ℝ) + 16))
  have hdigit : ∀ r < K, ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ∣ M) ∧ S.sum id = r ∧
      (S.card : ℝ) ≤ C4 * (3 * Real.log (n : ℝ)) ^ 2 * LLn ^ 2 := by
    intro r hr
    rcases hlem4 (E / 2) E r (by omega) hr with ⟨S, hprop, hsum, hcard⟩
    refine ⟨S, hprop, hsum, le_trans hcard ?_⟩
    have hlog2 : (Real.log (((E / 2 : ℕ) : ℝ) + 2)) ^ 2 ≤ (3 * Real.log (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ E / 2 + 2)))
        (le_trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : E / 2 + 2 ≤ E + 2))) hlogE_le) 2
    have hmul := mul_le_mul hlog2 hllE2_sq (by positivity) (by positivity)
    calc C4 * (Real.log (((E / 2 : ℕ) : ℝ) + 2)) ^ 2 * (Real.log (Real.log (((E / 2 : ℕ) : ℝ) + 16))) ^ 2
        = C4 * ((Real.log (((E / 2 : ℕ) : ℝ) + 2)) ^ 2 * (Real.log (Real.log (((E / 2 : ℕ) : ℝ) + 16))) ^ 2) := by ring
      _ ≤ C4 * ((3 * Real.log (n : ℝ)) ^ 2 * LLn ^ 2) := mul_le_mul_of_nonneg_left hmul hC4.le
      _ = C4 * (3 * Real.log (n : ℝ)) ^ 2 * LLn ^ 2 := by ring
  have htail : ∀ x < M, ∃ S : Finset ℕ, (∀ d ∈ S, 0 < d ∧ d ∣ M) ∧ S.sum id = x ∧
      (S.card : ℝ) ≤ C5 * (3 * Real.log (n : ℝ)) ^ 3 * LLn ^ 2 := by
    intro x hx
    rcases hstage2 E x (by omega) hx with ⟨S, hprop, hsum, hcard⟩
    refine ⟨S, hprop, hsum, le_trans hcard ?_⟩
    have hlog3 : (Real.log ((E : ℝ) + 2)) ^ 3 ≤ (3 * Real.log (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hlogE_nn hlogE_le 3
    have hmul := mul_le_mul hlog3 hllE_sq (by positivity) (by positivity)
    calc C5 * (Real.log ((E : ℝ) + 2)) ^ 3 * (Real.log (Real.log ((E : ℝ) + 16))) ^ 2
        = C5 * ((Real.log ((E : ℝ) + 2)) ^ 3 * (Real.log (Real.log ((E : ℝ) + 16))) ^ 2) := by ring
      _ ≤ C5 * ((3 * Real.log (n : ℝ)) ^ 3 * LLn ^ 2) := mul_le_mul_of_nonneg_left hmul hC5.le
      _ = C5 * (3 * Real.log (n : ℝ)) ^ 3 * LLn ^ 2 := by ring
  have ht_lt_prod : t < M * Ds.prod := by rw [hDs_prod, hMU]; exact ht_lt
  rcases mixed_radix_stage1 M K
      (C4 * (3 * Real.log (n : ℝ)) ^ 2 * LLn ^ 2)
      (C5 * (3 * Real.log (n : ℝ)) ^ 3 * LLn ^ 2)
      hdigit htail Ds hDs_mem t ht_lt_prod with ⟨S, hprop, hsum, hcard⟩
  refine ⟨S, ?_, hsum, ?_⟩
  · intro d hd
    rcases hprop d hd with ⟨hpos, hdvd⟩
    rw [hDs_prod, hMU] at hdvd
    exact ⟨hdvd, hpos⟩
  · have hstep1 : (Ds.length : ℝ) * (C4 * (3 * Real.log (n : ℝ)) ^ 2 * LLn ^ 2) ≤
        25 * Real.log (n : ℝ) * (C4 * (3 * Real.log (n : ℝ)) ^ 2 * LLn ^ 2) :=
      mul_le_mul_of_nonneg_right hDs_len_le (by positivity)
    have hpow_eq : 25 * Real.log (n : ℝ) * (C4 * (3 * Real.log (n : ℝ)) ^ 2 * LLn ^ 2) +
        C5 * (3 * Real.log (n : ℝ)) ^ 3 * LLn ^ 2 =
        (25 * C4 * 9 + C5 * 27) * (Real.log (n : ℝ)) ^ 3 * LLn ^ 2 := by ring
    have hC_ge : 25 * C4 * 9 + C5 * 27 ≤ C := le_trans (by linarith) (le_max_right _ _)
    have hstep2 : (25 * C4 * 9 + C5 * 27) * ((Real.log (n : ℝ)) ^ 3 * LLn ^ 2) ≤
        C * ((Real.log (n : ℝ)) ^ 3 * LLn ^ 2) :=
      mul_le_mul_of_nonneg_right hC_ge (by positivity)
    linarith

/-- **Corollary (Erdős Problem #18 — `h(n!) = O((log n)^4)`)**:
    Immediate corollary of `erdos18_alpha3_loglog2` since `(log (log (n + 16)))^2 ≤ 20 * log n` for `n ≥ 2`. -/
theorem erdos18_alpha4 :
    ∃ C : ℝ, ∀ n : ℕ, n ≥ 2 → ∀ t : ℕ, 1 ≤ t → t ≤ n.factorial →
      ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ n.factorial ∧ 0 < d) ∧
        S.sum id = t ∧ (S.card : ℝ) ≤ C * (Real.log n) ^ 4 := by
  rcases erdos18_alpha3_loglog2 with ⟨C, hC⟩
  have hC_nonneg : 0 ≤ C := by
    rcases hC 2 (le_refl 2) 1 (le_refl 1) (by decide) with ⟨S, _, _, hcard⟩
    have hpos : 0 < (Real.log (2 : ℝ)) ^ 3 * (Real.log (Real.log ((2 : ℝ) + 16))) ^ 2 := by
      have h1 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have h2 : 1 < Real.log (Real.log ((2 : ℝ) + 16)) := one_lt_log_log_add16_all 2
      positivity
    by_contra hneg; push Not at hneg
    have : C * (Real.log (2 : ℝ)) ^ 3 * (Real.log (Real.log ((2 : ℝ) + 16))) ^ 2 < 0 := by nlinarith
    have hnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    push_cast at hcard
    linarith
  refine ⟨20 * C, ?_⟩
  intro n hn t ht1 htfac
  rcases hC n hn t ht1 htfac with ⟨S, hprop, hsum, hcard⟩
  refine ⟨S, hprop, hsum, le_trans hcard ?_⟩
  -- Prove (log (log (n + 16)))^2 ≤ 20 * log n for n ≥ 2
  set x : ℝ := Real.log ((n : ℝ) + 16)
  have hx_pos : 0 < x := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 16))
  have hlogx_le : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)
    rw [Real.log_sqrt hx_pos.le] at h1
    linarith
  have hll_sq_le : (Real.log x) ^ 2 ≤ 4 * x := by
    have hnn : 0 ≤ Real.log x := by linarith [one_lt_log_log_add16_all n]
    have h1 : (Real.log x) ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := pow_le_pow_left₀ hnn hlogx_le 2
    have h2 : (2 * Real.sqrt x) ^ 2 = 4 * x := by
      rw [mul_pow, Real.sq_sqrt hx_pos.le]; norm_num
    linarith
  have hx_le : x ≤ 5 * Real.log (n : ℝ) := by
    have hpow : (n : ℝ) + 16 ≤ (n : ℝ) ^ 5 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (n : ℝ) ^ 4 ≥ 16 := by
        have : (2 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn2 4
        linarith [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num]
      nlinarith
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h1
  have hll_20 : (Real.log x) ^ 2 ≤ 20 * Real.log (n : ℝ) := by linarith
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  calc C * (Real.log (n : ℝ)) ^ 3 * (Real.log x) ^ 2
      ≤ C * (Real.log (n : ℝ)) ^ 3 * (20 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hll_20 (by positivity)
    _ = 20 * C * (Real.log (n : ℝ)) ^ 4 := by ring

end Erdos18

end

namespace GoldbachErdos18

open Filter
open Asymptotics
open scoped Topology

def Covers (m h : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t < m → ∃ S ⊆ m.divisors, S.sum id = t ∧ S.card ≤ h

private theorem two_pow_le_factorial_succ (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      2 ^ n.succ = 2 * 2 ^ n := by rw [pow_succ, Nat.mul_comm (2 ^ n) 2]
      _ ≤ (n + 1 + 1) * (n + 1).factorial := Nat.mul_le_mul (by omega) ih
      _ = (n.succ + 1).factorial := (Nat.factorial_succ (n + 1)).symm

private theorem log_tendsto : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem eventually_loglog_factorial_ge :
    ∀ᶠ n : ℕ in atTop, Real.log n / 2 ≤ Real.log (Real.log n.factorial) := by
  let c : ℝ := Real.log 2 / 2
  have hlogTwo := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hc : 0 < c := by dsimp [c]; linarith
  filter_upwards [eventually_ge_atTop 2, log_tendsto.eventually_ge_atTop (-2 * Real.log c)]
    with n hn hlarge
  cases n with
  | zero => omega
  | succ k =>
    have hk : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show 1 ≤ k by omega)
    have hkn : (k.succ : ℝ) ≤ 2 * (k : ℝ) := by
      push_cast
      linarith
    have hnpos : (0 : ℝ) < k.succ := by positivity
    have hfac : (2 : ℝ) ^ k ≤ (k.succ.factorial : ℝ) := by
      exact_mod_cast two_pow_le_factorial_succ k
    have hlogs : (k : ℝ) * Real.log 2 ≤ Real.log (k.succ.factorial : ℝ) := by
      have hp := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ k) hfac
      rwa [Real.log_pow] at hp
    have harg : c * (k.succ : ℝ) ≤ Real.log (k.succ.factorial : ℝ) := by
      have hscale := mul_le_mul_of_nonneg_left hkn hc.le
      dsimp [c] at hscale ⊢
      nlinarith only [hscale, hlogs]
    calc
      Real.log (k.succ : ℝ) / 2 ≤ Real.log c + Real.log (k.succ : ℝ) := by
        linarith only [hlarge]
      _ = Real.log (c * (k.succ : ℝ)) := (Real.log_mul hc.ne' hnpos.ne').symm
      _ ≤ Real.log (Real.log (k.succ.factorial : ℝ)) :=
        Real.log_le_log (mul_pos hc hnpos) harg

private theorem eventually_log_pow_lt_rpow (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * (Real.log n) ^ 4 < (n : ℝ) ^ ε := by
  have hlim : Tendsto (fun n : ℕ => (Real.log n) ^ 4 / (n : ℝ) ^ ε) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (4 : ℕ) hε).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_natCast] using
      h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hscaled : Tendsto (fun n : ℕ => A * ((Real.log n) ^ 4 / (n : ℝ) ^ ε)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul A
  filter_upwards [eventually_ge_atTop 1, hscaled.eventually_lt_const zero_lt_one] with n hn h
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hnpos _
  rw [← mul_div_assoc] at h
  simpa only [one_mul] using (div_lt_iff₀ hpow).mp h

theorem all_parts :
    (∃ C : ℝ, 0 < C ∧ {m : ℕ | ∃ h, Covers m h ∧ (h : ℝ) < (Real.log (Real.log m)) ^ C}.Infinite) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ h, Covers n.factorial h ∧ (h : ℝ) < (n : ℝ) ^ ε) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ h, Covers n.factorial h ∧ (h : ℝ) < (Real.log n) ^ C) := by
  obtain ⟨C, hC⟩ := Erdos18.erdos18_alpha4
  let A := max C 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let h (n : ℕ) : ℕ := ⌊A * (Real.log n) ^ 4⌋₊
  have hlog_nonneg (n : ℕ) (hn : 2 ≤ n) : 0 ≤ Real.log n :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hcover (n : ℕ) (hn : 2 ≤ n) : Covers n.factorial (h n) := by
    intro t ht htfac
    obtain ⟨S, hdiv, hsum, hcard⟩ := hC n hn t ht htfac.le
    refine ⟨S, ?_, hsum, ?_⟩
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨(hdiv d hd).1, Nat.factorial_ne_zero n⟩
    · exact Nat.le_floor (hcard.trans (mul_le_mul_of_nonneg_right
        (le_max_left C 1) (pow_nonneg (hlog_nonneg n hn) 4)))
  have hbound (n : ℕ) (hn : 2 ≤ n) : (h n : ℝ) ≤ A * (Real.log n) ^ 4 :=
    Nat.floor_le (mul_nonneg hA.le (pow_nonneg (hlog_nonneg n hn) 4))
  refine ⟨⟨5, by norm_num, ?_⟩, ?_, ⟨5, by norm_num, ?_⟩⟩
  · let T : Set ℕ := {m : ℕ | ∃ j, Covers m j ∧ (j : ℝ) < (Real.log (Real.log m)) ^ (5 : ℝ)}
    change T.Infinite
    have hevent : ∀ᶠ n : ℕ in atTop, n.factorial ∈ T := by
      filter_upwards [eventually_ge_atTop 2, eventually_loglog_factorial_ge,
        log_tendsto.eventually_ge_atTop (2 * (16 * A + 1))] with n hn hhalf hlarge
      let L := Real.log (Real.log n.factorial)
      change Real.log n / 2 ≤ L at hhalf
      have hL : 16 * A < L := by linarith only [hlarge, hhalf]
      have hLpos : 0 < L := lt_trans (mul_pos (by norm_num : (0 : ℝ) < 16) hA) hL
      have hp : Real.log n ≤ 2 * L := by linarith only [hhalf]
      refine ⟨h n, hcover n hn, ?_⟩
      change (h n : ℝ) < L ^ (5 : ℝ)
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc
        (h n : ℝ) ≤ A * (Real.log n) ^ 4 := hbound n hn
        _ ≤ A * (2 * L) ^ 4 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hlog_nonneg n hn) hp 4) hA.le
        _ = (16 * A) * L ^ 4 := by ring
        _ < L ^ 5 := by
          rw [show L ^ 5 = L * L ^ 4 by ring]
          exact mul_lt_mul_of_pos_right hL (pow_pos hLpos 4)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
    intro hfinite
    obtain ⟨b, hb⟩ := hfinite.bddAbove
    let n := max N (b + 1)
    have hnb : b + 1 ≤ n := le_max_right N (b + 1)
    have hmem : n.factorial ∈ T := hN n (le_max_left N (b + 1))
    have hupper : n.factorial ≤ b := hb hmem
    have hlower : n ≤ n.factorial := Nat.le_of_dvd (Nat.factorial_pos n)
      (Nat.dvd_factorial (by omega) le_rfl)
    omega
  · intro ε hε
    filter_upwards [eventually_ge_atTop 2, eventually_log_pow_lt_rpow A ε hε] with n hn hlt
    exact ⟨h n, hcover n hn, (hbound n hn).trans_lt hlt⟩
  · filter_upwards [eventually_ge_atTop 2, log_tendsto.eventually_ge_atTop (A + 1)]
      with n hn hlarge
    refine ⟨h n, hcover n hn, ?_⟩
    have hlt : A < Real.log n := by linarith only [hlarge]
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      (h n : ℝ) ≤ A * (Real.log n) ^ 4 := hbound n hn
      _ < (Real.log n) ^ 5 := by
        rw [show Real.log n ^ 5 = Real.log n * Real.log n ^ 4 by ring]
        exact mul_lt_mul_of_pos_right hlt (pow_pos (hA.trans hlt) 4)

end GoldbachErdos18

theorem Conjectures.Erdos.P18 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let cover (m h : ℕ) := ∀ t : ℕ, 1 ≤ t → t < m → ∃ S ⊆ m.divisors, S.sum id = t ∧ S.card ≤ h;
(∃ C : ℝ, 0 < C ∧ {m : ℕ | ∃ h, cover m h ∧ (h : ℝ) < (Real.log (Real.log m))^C}.Infinite) ∧
(∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ h, cover n.factorial h ∧ (h : ℝ) < (n : ℝ)^ε) ∧
(∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ h, cover n.factorial h ∧ (h : ℝ) < (Real.log n)^C)
)) := by
  exact GoldbachErdos18.all_parts
