import Mathlib
import Conjectures.Goldbach.ArcMajorFloor
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio

/-
Refutation of the major-arc asymptotic with the full singular series, on primorials.

For n the product of the primes up to y = z ^ 9, the arithmetic model of the major arcs with
denominators up to (Nat.log 2 (n + 2)) ^ 2, which is at most 4 y ^ 2, sees only the divisors
d of n with d at most 4 y ^ 2. The divisors d = p1 p2 p3 with z ^ 6 < p1, z ^ 7 < p2, z ^ 8 < p3
carry a fixed positive amount of the sum of 1 / totient d (second theorem of Mertens), while the
full singular series is at least (1 - 1 / (y - 1)) times the whole divisor sum.

Verified modules used: Conjectures.Goldbach.ArcMajorFloor (author DFQDZZ; namespace
GoldbachMajorArc: the reduction of the major arcs to the arithmetic model with an o(n) error) and
Conjectures.Goldbach.FareyCubeSqrtDensityRatio (author caesar_wei; namespace
ErdosStraus.PrimeEstimates.Mertens: the second theorem of Mertens).
-/

namespace MajRefute

open Finset GoldbachMajorArc

noncomputable section

/-- The twin prime constant of the frozen statement. -/
def C0 : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- The singular series of the frozen statement. -/
def SSdef (n : ℕ) : ℝ :=
  2 * C0 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Sum of 1 / totient d over all divisors d of n. -/
def Ainf (n : ℕ) : ℝ := ∑ d ∈ n.divisors, 1 / (d.totient : ℝ)

/-- The part of the divisor sum with d at most Q. -/
def Alow (n Q : ℕ) : ℝ := ∑ d ∈ n.divisors.filter (fun d => d ≤ Q), 1 / (d.totient : ℝ)

/-- The part of the divisor sum with d above B. -/
def Ahigh (n B : ℕ) : ℝ := ∑ d ∈ n.divisors.filter (fun d => B < d), 1 / (d.totient : ℝ)

/-- The product of p / (p - 1) over the primes p up to y. -/
def Eul (y : ℕ) : ℝ := ∏ p ∈ (range (y + 1)).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)

/-- The sum of 1 / p over the primes p with a < p and p at most b. -/
def Rec (a b : ℕ) : ℝ := ∑ p ∈ (Ioc a b).filter Nat.Prime, 1 / (p : ℝ)

/- copied from Conjectures.Goldbach.ArcMajorFloor (DFQDZZ), where it is the private lemma
coefficient_not_squarefree -/
theorem coef_not_squarefree {q : ℕ} (n : ℕ) (hq : 0 < q)
    (hs : ¬ Squarefree q) : coefficient q n = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact coefficient_higher_power hp j n
  | coprime a b ha hb hab ia ib =>
    rw [coefficient_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h,h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

/- copied from Conjectures.Goldbach.ArcMajorFloor (DFQDZZ), where it is the private lemma
coefficient_prime_product -/
theorem coef_prime_product (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    coefficient (∏ p ∈ s, p) n = ((∏ p ∈ s, localCoefficient p n : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [prod_insert hp, prod_insert hp, coefficient_mul hprime.pos (prod_pos fun r hr => (hs' r hr).pos) hcop,
      coefficient_prime hprime, ih hs', Complex.ofReal_mul]

end

end MajRefute

namespace MajRefute
open Finset GoldbachMajorArc
open scoped ComplexConjugate
noncomputable section

/-- The phase is a continuous function. -/
theorem km_phase_cont : Continuous phase := by
  unfold phase
  fun_prop

/-- The phase of a sum is the product of the phases. Copied from
Conjectures.Goldbach.ArcMajorFloor (DFQDZZ), where it is the private lemma phase_add. -/
theorem km_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- The conjugate of a phase is the phase of the opposite argument. Copied from
Conjectures.Goldbach.ArcMajorFloor (DFQDZZ), where it is the private lemma conj_phase. -/
theorem km_phase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- Orthogonality on the symmetric unit interval: the integral of the phase of an integer
frequency m is 1 for m = 0 and 0 otherwise. -/
theorem km_mode (m : ℤ) :
    (∫ t in (-(1 / 2) : ℝ)..(1 / 2), phase ((m : ℝ) * t)) = if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    rw [ite_eq_left (rfl : (0 : ℤ) = 0)]
    have h0 : ∀ t : ℝ, phase (((0 : ℤ) : ℝ) * t) = 1 := by
      intro t
      unfold phase
      simp
    simp_rw [h0]
    rw [intervalIntegral.integral_const]
    have h1 : ((1 / 2 : ℝ) - -(1 / 2)) = 1 := by norm_num
    rw [h1, one_smul]
  · have hc : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hm)
        (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero)
    have he : ∀ t : ℝ, phase ((m : ℝ) * t) =
        Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)) := by
      intro t
      unfold phase
      congr 1
      push_cast
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc, ite_eq_right hm]
    have hper : Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ)) =
        Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * ((-(1 / 2) : ℝ) : ℂ)) := by
      have h2 : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * ((-(1 / 2) : ℝ) : ℂ) +
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

/-- The same for the difference of two natural frequencies. -/
theorem km_mode_nat (k j : ℕ) :
    (∫ t in (-(1 / 2) : ℝ)..(1 / 2), phase (((j : ℝ) - (k : ℝ)) * t)) =
      if j = k then (1 : ℂ) else 0 := by
  have hcast : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  rw [hcast, km_mode]
  by_cases h : j = k
  · rw [ite_eq_left h, ite_eq_left (by rw [h, sub_self])]
  · have h3 : ¬ ((j : ℤ) - (k : ℤ) = 0) := by
      intro h2
      exact h (by exact_mod_cast sub_eq_zero.mp h2)
    rw [ite_eq_right h, ite_eq_right h3]

/-- The square of the norm of the kernel as a double sum of phases. -/
theorem km_expand (n : ℕ) (t : ℝ) :
    ((‖kernel n t‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1), phase (((j : ℝ) - (k : ℝ)) * t) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  unfold kernel
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [km_phase_conj, ← km_phase_add]
  congr 1
  ring

/-- The integral of the double sum over the symmetric unit interval: only the diagonal
terms remain. -/
theorem km_cross (n : ℕ) :
    (∫ t in (-(1 / 2) : ℝ)..(1 / 2),
      ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1), phase (((j : ℝ) - (k : ℝ)) * t)) =
      (((n : ℝ) + 1 : ℝ) : ℂ) := by
  have hc : ∀ k j : ℕ, Continuous fun t : ℝ => phase (((j : ℝ) - (k : ℝ)) * t) := by
    intro k j
    exact km_phase_cont.comp (by fun_prop)
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => (continuous_finsetSum _ fun j _ => hc k j).intervalIntegrable _ _)]
  have hk : ∀ k ∈ range (n + 1),
      (∫ t in (-(1 / 2) : ℝ)..(1 / 2),
        ∑ j ∈ range (n + 1), phase (((j : ℝ) - (k : ℝ)) * t)) = (1 : ℂ) := by
    intro k hk
    rw [intervalIntegral.integral_finsetSum fun j _ => (hc k j).intervalIntegrable _ _]
    simp_rw [km_mode_nat]
    rw [Finset.sum_eq_single_of_mem k hk (fun j _ hne => ite_eq_right hne), ite_eq_left rfl]
  rw [Finset.sum_congr rfl hk]
  simp

/-- The exact mass of the kernel on the symmetric unit interval. -/
theorem km_half (n : ℕ) : kernelMass n (1 / 2) = (n : ℝ) + 1 := by
  unfold kernelMass
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [km_expand]
  exact km_cross n

theorem km_nonneg (n : ℕ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ kernelMass n b := by
  unfold kernelMass
  exact intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _

theorem km_le (n : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) :
    kernelMass n b ≤ (n : ℝ) + 1 := by
  have h := kernelMass_mono hb0 hb n
  rw [km_half] at h
  exact h

end
end MajRefute

namespace MajRefute
open Finset GoldbachMajorArc
noncomputable section

/-- The reciprocal of a real number that is at least 1 is at most 1. -/
theorem cf_real_inv_le_one {x : ℝ} (hx : 1 ≤ x) : 1 / x ≤ 1 := by
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The reciprocal of a square decreases on the positive reals. -/
theorem cf_real_inv_sq_le {x c : ℝ} (hc : 0 < c) (hx : c ≤ x) : 1 / x ^ 2 ≤ 1 / c ^ 2 :=
  one_div_le_one_div_of_le (pow_pos hc 2) (pow_le_pow_left₀ hc.le hx 2)

/-- The reciprocal of the square of a real number that is at least 1 is at most 1. -/
theorem cf_real_inv_sq_le_one {x : ℝ} (hx : 1 ≤ x) : 1 / x ^ 2 ≤ 1 :=
  (div_le_one (pow_pos (by linarith) 2)).mpr (one_le_pow₀ hx)

/-- Two factors bounded by 1 / c ^ 2 and a third one bounded by 1, all nonnegative. -/
theorem cf_real_three {a b r c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hr0 : 0 ≤ r)
    (ha : a ≤ 1 / c ^ 2) (hb : b ≤ 1 / c ^ 2) (hr : r ≤ 1) :
    a * (b * r) ≤ 1 / c ^ 4 := by
  have hbr : b * r ≤ 1 / c ^ 2 := by
    calc b * r ≤ b * 1 := mul_le_mul_of_nonneg_left hr hb0
      _ = b := mul_one b
      _ ≤ 1 / c ^ 2 := hb
  have hc0 : 0 ≤ 1 / c ^ 2 := le_trans ha0 ha
  calc a * (b * r) ≤ 1 / c ^ 2 * (1 / c ^ 2) := mul_le_mul ha hbr (mul_nonneg hb0 hr0) hc0
    _ = 1 / c ^ 4 := by ring

/-- The local factor at a prime that divides n. -/
theorem cf_local_dvd {p n : ℕ} (h : p ∣ n) : localCoefficient p n = 1 / ((p : ℝ) - 1) := by
  rw [localCoefficient, ite_eq_left h]

/-- The local factor at a prime that does not divide n. -/
theorem cf_local_ndvd {p n : ℕ} (h : ¬ p ∣ n) :
    localCoefficient p n = -(1 / ((p : ℝ) - 1) ^ 2) := by
  rw [localCoefficient, ite_eq_right h]

/-- For a prime p the real number p - 1 is at least 1. -/
theorem cf_prime_sub_one {p : ℕ} (hp : p.Prime) : (1 : ℝ) ≤ (p : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  linarith

/-- The local factor at a prime that divides n is nonnegative. -/
theorem cf_local_nonneg {p n : ℕ} (hp : p.Prime) (h : p ∣ n) : 0 ≤ localCoefficient p n := by
  have h1 := cf_prime_sub_one hp
  rw [cf_local_dvd h]
  exact div_nonneg zero_le_one (by linarith)

/-- The local factor at a number that does not divide n is at most 0. -/
theorem cf_local_nonpos {p n : ℕ} (h : ¬ p ∣ n) : localCoefficient p n ≤ 0 := by
  rw [cf_local_ndvd h]
  exact neg_nonpos.mpr (div_nonneg zero_le_one (sq_nonneg _))

/-- Every local factor at a prime has absolute value at most 1. -/
theorem cf_local_abs_le_one {p : ℕ} (n : ℕ) (hp : p.Prime) : |localCoefficient p n| ≤ 1 := by
  have h1 := cf_prime_sub_one hp
  have h0 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  by_cases h : p ∣ n
  · rw [cf_local_dvd h, abs_of_pos (one_div_pos.mpr h0)]
    exact cf_real_inv_le_one h1
  · rw [cf_local_ndvd h, abs_neg, abs_of_pos (one_div_pos.mpr (pow_pos h0 2))]
    exact cf_real_inv_sq_le_one h1

/-- The local factor at a number p above y that does not divide n has absolute value at most
1 / y ^ 2. -/
theorem cf_local_abs_le {p n y : ℕ} (hy : 1 ≤ y) (hp : y < p) (h : ¬ p ∣ n) :
    |localCoefficient p n| ≤ 1 / (y : ℝ) ^ 2 := by
  have hy0 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hp1 : y + 1 ≤ p := hp
  have hp2 : (y : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp1
  have hyp : (y : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have h0 : (0 : ℝ) < (p : ℝ) - 1 := lt_of_lt_of_le hy0 hyp
  rw [cf_local_ndvd h, abs_neg, abs_of_pos (one_div_pos.mpr (pow_pos h0 2))]
  exact cf_real_inv_sq_le hy0 hyp

/-- The totient of a product of distinct primes. The induction is adapted from the lemma
coefficient_prime_product of Conjectures.Goldbach.ArcMajorFloor (DFQDZZ). -/
theorem cf_totient_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ((∏ p ∈ s, p).totient : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [prod_insert hp, prod_insert hp, Nat.totient_mul hcop, Nat.cast_mul, ih hs',
      Nat.totient_prime hprime, Nat.cast_sub hprime.one_le, Nat.cast_one]

/-- The product of the local factors over distinct primes that all divide n. -/
theorem cf_prod_dvd (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ∣ n) :
    ∏ p ∈ s, localCoefficient p n = 1 / ((∏ p ∈ s, p).totient : ℝ) := by
  rw [cf_totient_prod s hs, one_div, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [cf_local_dvd (hd p hp), one_div]

/-- Exactly one prime of s does not divide n: the product of the local factors is at most 0. -/
theorem cf_prod_one_bad (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {p₁ : ℕ} (h₁ : p₁ ∈ s)
    (hb₁ : ¬ p₁ ∣ n) (hrest : ∀ p ∈ s, p ≠ p₁ → p ∣ n) :
    ∏ p ∈ s, localCoefficient p n ≤ 0 := by
  rw [← Finset.mul_prod_erase s (fun p => localCoefficient p n) h₁]
  apply mul_nonpos_of_nonpos_of_nonneg (cf_local_nonpos hb₁)
  apply Finset.prod_nonneg
  intro p hp
  have hp' := Finset.mem_erase.mp hp
  exact cf_local_nonneg (hs p hp'.2) (hrest p hp'.2 hp'.1)

/-- Two different primes of s do not divide n: the product of the local factors is at most
1 / y ^ 4 when every prime that does not divide n is above y. -/
theorem cf_prod_two_bad {n y : ℕ} (hy : 1 ≤ y) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hbad : ∀ p : ℕ, p.Prime → ¬ p ∣ n → y < p)
    {p₁ p₂ : ℕ} (h₁ : p₁ ∈ s) (h₂ : p₂ ∈ s) (hne : p₂ ≠ p₁)
    (hb₁ : ¬ p₁ ∣ n) (hb₂ : ¬ p₂ ∣ n) :
    ∏ p ∈ s, localCoefficient p n ≤ 1 / (y : ℝ) ^ 4 := by
  have h₂' : p₂ ∈ s.erase p₁ := Finset.mem_erase.mpr ⟨hne, h₂⟩
  have habs : |∏ p ∈ s, localCoefficient p n| =
      |localCoefficient p₁ n| * (|localCoefficient p₂ n| *
        ∏ p ∈ (s.erase p₁).erase p₂, |localCoefficient p n|) := by
    rw [Finset.abs_prod, ← Finset.mul_prod_erase s (fun p => |localCoefficient p n|) h₁,
      ← Finset.mul_prod_erase (s.erase p₁) (fun p => |localCoefficient p n|) h₂']
  have hr : ∏ p ∈ (s.erase p₁).erase p₂, |localCoefficient p n| ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro p _
      exact abs_nonneg _
    · intro p hp
      exact cf_local_abs_le_one n (hs p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
  have hr0 : 0 ≤ ∏ p ∈ (s.erase p₁).erase p₂, |localCoefficient p n| :=
    Finset.prod_nonneg (fun p _ => abs_nonneg _)
  have ha₁ := cf_local_abs_le hy (hbad p₁ (hs p₁ h₁) hb₁) hb₁
  have ha₂ := cf_local_abs_le hy (hbad p₂ (hs p₂ h₂) hb₂) hb₂
  refine (le_abs_self _).trans ?_
  rw [habs]
  exact cf_real_three (abs_nonneg _) (abs_nonneg _) hr0 ha₁ ha₂ hr

theorem cf_dvd {q n : ℕ} (hn : Squarefree n) (hq : q ∣ n) :
    coefficient q n = (((1 : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) := by
  have hsq : Squarefree q := Squarefree.squarefree_of_dvd hq hn
  have hprime : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hprod : ∏ p ∈ q.primeFactors, p = q := Nat.prod_primeFactors_of_squarefree hsq
  have hc := coef_prime_product n q.primeFactors hprime
  have hd := cf_prod_dvd n q.primeFactors hprime
    (fun p hp => (Nat.dvd_of_mem_primeFactors hp).trans hq)
  rw [hprod] at hc hd
  rw [hc, hd]

theorem cf_ndvd {q n y : ℕ} (hq : 0 < q) (hy : 1 ≤ y)
    (hbad : ∀ p : ℕ, p.Prime → ¬ p ∣ n → y < p) (hqn : ¬ q ∣ n) :
    (coefficient q n).re ≤ 1 / (y : ℝ) ^ 4 := by
  have hpos : (0 : ℝ) ≤ 1 / (y : ℝ) ^ 4 := by positivity
  by_cases hsq : Squarefree q
  · have hprime : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hprod : ∏ p ∈ q.primeFactors, p = q := Nat.prod_primeFactors_of_squarefree hsq
    have hc := coef_prime_product n q.primeFactors hprime
    rw [hprod] at hc
    rw [hc, Complex.ofReal_re]
    have hex : ∃ p₁ ∈ q.primeFactors, ¬ p₁ ∣ n := by
      by_contra hcon
      have hall : ∀ p ∈ q.primeFactors, p ∣ n := by
        intro p hp
        by_contra hb
        exact hcon ⟨p, hp, hb⟩
      have hdvd := Finset.prod_primes_dvd n (fun p hp => (hprime p hp).prime) hall
      rw [hprod] at hdvd
      exact hqn hdvd
    obtain ⟨p₁, h₁, hb₁⟩ := hex
    by_cases hsecond : ∃ p₂ ∈ q.primeFactors, p₂ ≠ p₁ ∧ ¬ p₂ ∣ n
    · obtain ⟨p₂, h₂, hne, hb₂⟩ := hsecond
      exact cf_prod_two_bad hy q.primeFactors hprime hbad h₁ h₂ hne hb₁ hb₂
    · have hrest : ∀ p ∈ q.primeFactors, p ≠ p₁ → p ∣ n := by
        intro p hp hne
        by_contra hb
        exact hsecond ⟨p, hp, hne, hb⟩
      exact (cf_prod_one_bad n q.primeFactors hprime h₁ hb₁ hrest).trans hpos
  · rw [coef_not_squarefree n hq hsq, Complex.zero_re]
    exact hpos

end
end MajRefute

namespace MajRefute
open Finset GoldbachMajorArc
noncomputable section

/-- Every arc of the model has half width at most 1 / 2. -/
theorem mu_width_le {n q : ℕ} (hsep : 2 * (cutoff n) ^ 2 < n) (hq : 1 ≤ q) :
    width n q ≤ 1 / 2 := by
  rcases Nat.lt_or_ge q 2 with h | h
  · have hq1 : q = 1 := by omega
    subst hq1
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hc := cutoff_positive n
    have h2 : 2 * cutoff n ≤ n := by nlinarith
    have h3 : (2 : ℝ) * (cutoff n : ℝ) ≤ n := by exact_mod_cast h2
    unfold width
    rw [Nat.cast_one, one_mul, div_le_iff₀ hn']
    linarith
  · have h1 := width_le_unit hsep (by omega : 0 < q)
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast h
    have h3 : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
    linarith

/-- One denominator of the model: the divisors of n give 1 / totient q times the kernel mass, the
other denominators at most 1 / y ^ 4 times the kernel mass. -/
theorem mu_term {n y q : ℕ} (hsep : 2 * (cutoff n) ^ 2 < n) (hsq : Squarefree n) (hy : 1 ≤ y)
    (hbad : ∀ p : ℕ, p.Prime → ¬ p ∣ n → y < p) (hq : 1 ≤ q) :
    (coefficient q n * (kernelMass n (width n q) : ℂ)).re ≤
      ((n : ℝ) + 1) * ((if q ∣ n then 1 / (q.totient : ℝ) else 0) + 1 / (y : ℝ) ^ 4) := by
  have hK0 : 0 ≤ kernelMass n (width n q) := km_nonneg n (width_nonneg n q)
  have hK1 : kernelMass n (width n q) ≤ (n : ℝ) + 1 :=
    km_le n (width_nonneg n q) (mu_width_le hsep hq)
  have hy4 : (0 : ℝ) ≤ 1 / (y : ℝ) ^ 4 := by positivity
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hre : (coefficient q n * (kernelMass n (width n q) : ℂ)).re =
      (coefficient q n).re * kernelMass n (width n q) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre]
  by_cases hd : q ∣ n
  · rw [ite_eq_left hd, cf_dvd hsq hd, Complex.ofReal_re]
    have hphi : (0 : ℝ) ≤ 1 / (q.totient : ℝ) := by positivity
    calc 1 / (q.totient : ℝ) * kernelMass n (width n q)
        ≤ 1 / (q.totient : ℝ) * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hK1 hphi
      _ = ((n : ℝ) + 1) * (1 / (q.totient : ℝ)) := by ring
      _ ≤ ((n : ℝ) + 1) * (1 / (q.totient : ℝ) + 1 / (y : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hn1
  · rw [ite_eq_right hd, zero_add]
    have hc := cf_ndvd (by omega : 0 < q) hy hbad hd
    calc (coefficient q n).re * kernelMass n (width n q)
        ≤ 1 / (y : ℝ) ^ 4 * kernelMass n (width n q) := mul_le_mul_of_nonneg_right hc hK0
      _ ≤ 1 / (y : ℝ) ^ 4 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hK1 hy4
      _ = ((n : ℝ) + 1) * (1 / (y : ℝ) ^ 4) := by ring

/-- The divisors of n up to Q are the denominators up to Q that divide n. -/
theorem mu_sum_dvd {n : ℕ} (hn0 : n ≠ 0) (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, (if q ∣ n then 1 / (q.totient : ℝ) else 0)) = Alow n Q := by
  unfold Alow
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩
    exact ⟨⟨h3, hn0⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    refine ⟨⟨?_, h2⟩, h1⟩
    exact Nat.pos_of_ne_zero (fun h0 => hn0 (by rw [h0] at h1; exact Nat.eq_zero_of_zero_dvd h1))

theorem mu_upper {n y : ℕ} (hsep : 2 * (cutoff n) ^ 2 < n) (hsq : Squarefree n) (hy : 1 ≤ y)
    (hbad : ∀ p : ℕ, p.Prime → ¬ p ∣ n → y < p) :
    (modeledContribution n).re ≤
      ((n : ℝ) + 1) * (Alow n (cutoff n) + (cutoff n : ℝ) / (y : ℝ) ^ 4) := by
  have hn0 : n ≠ 0 := by omega
  unfold modeledContribution
  rw [Complex.re_sum]
  calc ∑ q ∈ Icc 1 (cutoff n), (coefficient q n * (kernelMass n (width n q) : ℂ)).re
      ≤ ∑ q ∈ Icc 1 (cutoff n), ((n : ℝ) + 1) *
          ((if q ∣ n then 1 / (q.totient : ℝ) else 0) + 1 / (y : ℝ) ^ 4) :=
        Finset.sum_le_sum fun q hq => mu_term hsep hsq hy hbad (Finset.mem_Icc.mp hq).1
    _ = ((n : ℝ) + 1) * (Alow n (cutoff n) + (cutoff n : ℝ) / (y : ℝ) ^ 4) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, mu_sum_dvd hn0, Finset.sum_const,
          Nat.card_Icc]
        simp only [nsmul_eq_mul, Nat.add_sub_cancel]
        ring

end
end MajRefute

namespace MajRefute
open Finset GoldbachMajorArc
noncomputable section

/-- The primorial of y is at most 4 ^ y, so its logarithmic cutoff is at most (2 y) ^ 2. -/
theorem cp_cutoff_le {y : ℕ} (hy : 1 ≤ y) : cutoff (primorial y) ≤ 4 * y ^ 2 := by
  have h1 : primorial y ≤ 4 ^ y := primorial_le_four_pow y
  have h2 : (4 : ℕ) ^ y = 2 ^ (2 * y) := by
    rw [pow_mul]
    norm_num
  have h3 : 2 < 2 ^ (2 * y) :=
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : primorial y + 2 < 2 ^ (2 * y + 1) := by
    rw [pow_succ]
    omega
  have h5 : Nat.log 2 (primorial y + 2) < 2 * y + 1 := Nat.log_lt_of_lt_pow (by omega) h4
  have h6 : Nat.log 2 (primorial y + 2) ≤ 2 * y := by omega
  unfold cutoff
  calc (Nat.log 2 (primorial y + 2)) ^ 2 ≤ (2 * y) ^ 2 := Nat.pow_le_pow_left h6 2
    _ = 4 * y ^ 2 := by ring

end
end MajRefute

namespace MajRefute
open Finset GoldbachMajorArc
noncomputable section

/-- The function d ↦ 1 / totient d as an arithmetic function (its value at 0 is 1 / 0 = 0). -/
def ap_fn : ArithmeticFunction ℝ := ⟨fun d => 1 / (d.totient : ℝ), by simp⟩

theorem ap_fn_apply (d : ℕ) : ap_fn d = 1 / (d.totient : ℝ) := rfl

/-- The totient is multiplicative on coprime numbers, so its reciprocal is. -/
theorem ap_fn_mult : ArithmeticFunction.IsMultiplicative ap_fn := by
  refine ⟨by simp [ap_fn_apply], ?_⟩
  intro m n h
  rw [ap_fn_apply, ap_fn_apply, ap_fn_apply, Nat.totient_mul h, Nat.cast_mul, one_div_mul_one_div]

/-- The factor of one prime: 1 + 1 / (p - 1) = p / (p - 1). -/
theorem ap_factor {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p.totient : ℝ) = (p : ℝ) / ((p : ℝ) - 1) := by
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The sum of 1 / totient d over the divisors of the primorial of y is the product of
p / (p - 1) over the primes up to y: the primorial is squarefree and d ↦ 1 / totient d is
multiplicative. -/
theorem ap_prod (y : ℕ) : Ainf (primorial y) = Eul y := by
  unfold Ainf Eul
  have h := ap_fn_mult.prodPrimeFactors_one_add_of_squarefree (squarefree_primorial y)
  rw [primeFactors_primorial, Nat.primesLE_eq_filter_range] at h
  simp only [ap_fn_apply] at h
  rw [← h]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  exact ap_factor (Finset.mem_filter.mp hp).2

end
end MajRefute

namespace MajRefute
open Finset GoldbachMajorArc
noncomputable section

/-- For k > 2: (k / (k - 1)) ^ 2 (k - 2) ≤ k, which is k (k - 2) ≤ (k - 1) ^ 2. -/
theorem al_real {k : ℝ} (hk : 2 < k) : (k / (k - 1)) ^ 2 * (k - 2) ≤ k := by
  have h1 : (0 : ℝ) < k - 1 := by linarith
  have h2 : k * (k - 1) ^ 2 - k ^ 2 * (k - 2) = k := by ring
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos h1 2)]
  linarith

/-- One step of the comparison: a new factor k / (k - 1) moves the bound from 4 (k - 2)
to 4 k. -/
theorem al_real_step {E k : ℝ} (hk : 2 < k) (hE : E ^ 2 ≤ 4 * (k - 2)) :
    (k / (k - 1) * E) ^ 2 ≤ 4 * k := by
  have h1 := al_real hk
  calc (k / (k - 1) * E) ^ 2 = (k / (k - 1)) ^ 2 * E ^ 2 := by rw [mul_pow]
    _ ≤ (k / (k - 1)) ^ 2 * (4 * (k - 2)) := mul_le_mul_of_nonneg_left hE (sq_nonneg _)
    _ = 4 * ((k / (k - 1)) ^ 2 * (k - 2)) := by ring
    _ ≤ 4 * k := by linarith

/-- The product gains the factor k / (k - 1) when k is prime. -/
theorem al_succ_prime {y k : ℕ} (hk : k = y + 1) (h : k.Prime) :
    Eul k = (k : ℝ) / ((k : ℝ) - 1) * Eul y := by
  subst hk
  unfold Eul
  rw [Finset.range_add_one (n := y + 1), Finset.filter_insert, ite_eq_left h, Finset.prod_insert]
  intro hmem
  exact Finset.notMem_range_self (Finset.mem_filter.mp hmem).1

/-- The product does not change when k is not prime. -/
theorem al_succ_not_prime {y k : ℕ} (hk : k = y + 1) (h : ¬ k.Prime) : Eul k = Eul y := by
  subst hk
  unfold Eul
  rw [Finset.range_add_one (n := y + 1), Finset.filter_insert, ite_eq_right h]

theorem al_zero : Eul 0 = 1 := by
  unfold Eul
  apply Finset.prod_eq_one
  intro p hp
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
  have h3 : p < 0 + 1 := Finset.mem_range.mp h1
  have h4 : p = 0 := by omega
  rw [h4] at h2
  exact (Nat.not_prime_zero h2).elim

theorem al_one : Eul 1 = 1 := by
  rw [al_succ_not_prime (y := 0) (k := 1) rfl Nat.not_prime_one, al_zero]

theorem al_two : Eul 2 = 2 := by
  rw [al_succ_prime (y := 1) (k := 2) rfl Nat.prime_two, al_one]
  norm_num

theorem al_three : Eul 3 = 3 := by
  rw [al_succ_prime (y := 2) (k := 3) rfl Nat.prime_three, al_two]
  norm_num

/-- An even number from 4 on is not prime. -/
theorem al_even_not_prime (m : ℕ) : ¬ (2 * m + 3 + 1).Prime := by
  intro hp
  have h := hp.eq_one_or_self_of_dvd 2 ⟨m + 2, by ring⟩
  omega

/-- From an odd j ≥ 3 to j + 2: the even number j + 1 gives no factor, and the factor of
j + 2, when there is one, is paid by the step from 4 j to 4 (j + 2). -/
theorem al_step {j : ℕ} (hj : 3 ≤ j) (hnp : ¬ (j + 1).Prime) (h : Eul j ^ 2 ≤ 4 * (j : ℝ)) :
    Eul (j + 2) ^ 2 ≤ 4 * ((j + 2 : ℕ) : ℝ) := by
  have he : Eul (j + 1) = Eul j := al_succ_not_prime (y := j) (k := j + 1) rfl hnp
  have hc : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
  have hj' : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  by_cases hp : (j + 2).Prime
  · have h2 : Eul (j + 2) = ((j + 2 : ℕ) : ℝ) / (((j + 2 : ℕ) : ℝ) - 1) * Eul (j + 1) :=
      al_succ_prime (y := j + 1) (k := j + 2) rfl hp
    rw [h2, he]
    apply al_real_step
    · rw [hc]; linarith
    · rw [hc]; linarith
  · have h2 : Eul (j + 2) = Eul (j + 1) := al_succ_not_prime (y := j + 1) (k := j + 2) rfl hp
    rw [h2, he, hc]
    linarith

/-- The bound at the odd numbers from 3 on. -/
theorem al_odd (m : ℕ) : Eul (2 * m + 3) ^ 2 ≤ 4 * ((2 * m + 3 : ℕ) : ℝ) := by
  induction m with
  | zero =>
    show Eul 3 ^ 2 ≤ 4 * ((3 : ℕ) : ℝ)
    rw [al_three]
    norm_num
  | succ m ih =>
    have h := al_step (j := 2 * m + 3) (by omega) (al_even_not_prime m) ih
    have e : 2 * (m + 1) + 3 = 2 * m + 3 + 2 := by ring
    rw [e]
    exact h

/-- The square of the product of p / (p - 1) over the primes up to y is at most 4 y: the factor
of 2 is 2, and over the odd numbers k the factor (k / (k - 1)) ^ 2 is at most k / (k - 2),
a telescoping product. -/
theorem al_sq_le {y : ℕ} (hy : 1 ≤ y) : Eul y ^ 2 ≤ 4 * (y : ℝ) := by
  have hcases : y = 1 ∨ y = 2 ∨ (∃ m, y = 2 * m + 3) ∨ (∃ m, y = 2 * m + 3 + 1) := by
    rcases Nat.even_or_odd' y with ⟨m, hm | hm⟩
    · rcases Nat.lt_or_ge m 2 with h | h
      · right; left; omega
      · right; right; right; exact ⟨m - 2, by omega⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · left; omega
      · right; right; left; exact ⟨m - 1, by omega⟩
  rcases hcases with rfl | rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [al_one]; norm_num
  · rw [al_two]; norm_num
  · exact al_odd m
  · have he : Eul (2 * m + 3 + 1) = Eul (2 * m + 3) :=
      al_succ_not_prime (y := 2 * m + 3) (k := 2 * m + 3 + 1) rfl (al_even_not_prime m)
    have h := al_odd m
    have hc : ((2 * m + 3 + 1 : ℕ) : ℝ) = ((2 * m + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [he, hc]
    linarith

end
end MajRefute

namespace MajRefute
open Finset GoldbachMajorArc
noncomputable section

/-- The factor of the constant C0 at the index p. -/
def ss_f (p : ℕ) : ℝ := if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- The constant C0 is the infinite product of the factors. -/
theorem ss_C0_eq : C0 = ∏' p : ℕ, ss_f p := rfl

/-- Every factor is at most 1. -/
theorem ss_f_le_one (k : ℕ) : ss_f k ≤ 1 := by
  unfold ss_f
  split_ifs with h
  · have h0 : (0 : ℝ) ≤ 1 / ((k : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_refl 1

/-- The defect of a factor is at most 1 / (k - 1) ^ 2. -/
theorem ss_one_sub_le (k : ℕ) : 1 - ss_f k ≤ 1 / ((k : ℝ) - 1) ^ 2 := by
  unfold ss_f
  split_ifs with h
  · linarith
  · have h0 : (0 : ℝ) ≤ 1 / ((k : ℝ) - 1) ^ 2 := by positivity
    linarith

/-- Every factor is nonnegative. -/
theorem ss_f_nonneg (k : ℕ) : 0 ≤ ss_f k := by
  unfold ss_f
  split_ifs with h
  · have h2 : 2 < k := h.2
    have h3n : 3 ≤ k := by omega
    have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h3n
    have h1 : (1 : ℝ) ≤ ((k : ℝ) - 1) ^ 2 := by nlinarith
    have h4 : 1 / ((k : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact h1
    linarith
  · norm_num

/-- The comparison series: the sum of 1 / (k - 1) ^ 2 over the natural numbers converges. -/
theorem ss_summable_shift : Summable (fun k : ℕ => 1 / ((k : ℝ) - 1) ^ 2) := by
  have h : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine (summable_nat_add_iff 1).mp (h.congr (fun k => ?_))
  push_cast
  ring

/-- The defects ss_f k - 1 form a summable family. -/
theorem ss_summable : Summable (fun k : ℕ => ss_f k - 1) := by
  have h1 : Summable (fun k : ℕ => 1 - ss_f k) :=
    Summable.of_nonneg_of_le (fun k => sub_nonneg.mpr (ss_f_le_one k)) ss_one_sub_le
      ss_summable_shift
  refine h1.neg.congr (fun k => ?_)
  ring

/-- The factor function is multipliable, so the infinite product C0 is a true limit. -/
theorem ss_multipliable : Multipliable ss_f := by
  have h := Real.multipliable_one_add_of_summable ss_summable
  refine h.congr (fun k => ?_)
  ring

/-- The finite products over range N tend to C0. -/
theorem ss_tendsto :
    Filter.Tendsto (fun N : ℕ => ∏ k ∈ range N, ss_f k) Filter.atTop (nhds C0) := by
  rw [ss_C0_eq]
  exact ss_multipliable.hasProd.tendsto_prod_nat

/-- A finite product of numbers 1 - a i with a i in [0, 1] is at least 1 minus the sum. -/
theorem ss_prod_ge (s : Finset ℕ) (a : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hj0 : 0 ≤ a j := h0 j (mem_insert_self _ _)
    have ih' : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) :=
      ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hP : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => sub_nonneg.mpr (h1 i (mem_insert_of_mem hi)))
        (fun i hi => by linarith [h0 i (mem_insert_of_mem hi)])
    have hm : 0 ≤ a j * (1 - ∏ i ∈ s, (1 - a i)) := mul_nonneg hj0 (sub_nonneg.mpr hP)
    nlinarith

/-- One step of the telescoping bound. -/
theorem ss_tele_step (x : ℝ) (hx : 1 < x) : 1 / x ^ 2 ≤ 1 / (x - 1) - 1 / x := by
  have h1 : 0 < x - 1 := by linarith
  have h0 : 0 < x := by linarith
  rw [div_sub_div _ _ h1.ne' h0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The telescoping bound for the sum of 1 / (k - 1) ^ 2 over y < k < N. -/
theorem ss_tele (y : ℕ) (hy : 3 ≤ y) (N : ℕ) (hN : y + 1 ≤ N) :
    ∑ k ∈ Ico (y + 1) N, 1 / ((k : ℝ) - 1) ^ 2 ≤ 1 / ((y : ℝ) - 1) - 1 / ((N : ℝ) - 2) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have e : ((y + 1 : ℕ) : ℝ) - 2 = (y : ℝ) - 1 := by
      push_cast
      ring
    rw [Finset.Ico_self, Finset.sum_empty, e]
    linarith
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN]
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
    have hstep := ss_tele_step ((N : ℝ) - 1) (by linarith)
    have e : ((N + 1 : ℕ) : ℝ) - 2 = (N : ℝ) - 1 := by
      push_cast
      ring
    have e2 : (N : ℝ) - 1 - 1 = (N : ℝ) - 2 := by ring
    rw [e]
    rw [e2] at hstep
    linarith

/-- The product of the factors over y < k < N is at least 1 - 1 / (y - 1). -/
theorem ss_tail (y : ℕ) (hy : 3 ≤ y) (N : ℕ) (hN : y + 1 ≤ N) :
    1 - 1 / ((y : ℝ) - 1) ≤ ∏ k ∈ Ico (y + 1) N, ss_f k := by
  have h1 : 1 - ∑ k ∈ Ico (y + 1) N, (1 - ss_f k) ≤
      ∏ k ∈ Ico (y + 1) N, (1 - (1 - ss_f k)) :=
    ss_prod_ge (Ico (y + 1) N) (fun k => 1 - ss_f k)
      (fun k _ => sub_nonneg.mpr (ss_f_le_one k))
      (fun k _ => by linarith [ss_f_nonneg k])
  have h2 : ∏ k ∈ Ico (y + 1) N, (1 - (1 - ss_f k)) = ∏ k ∈ Ico (y + 1) N, ss_f k :=
    Finset.prod_congr rfl (fun k _ => by ring)
  have h3 : ∑ k ∈ Ico (y + 1) N, (1 - ss_f k) ≤
      ∑ k ∈ Ico (y + 1) N, 1 / ((k : ℝ) - 1) ^ 2 :=
    Finset.sum_le_sum (fun k _ => ss_one_sub_le k)
  have h4 := ss_tele y hy N hN
  have h5 : (0 : ℝ) ≤ 1 / ((N : ℝ) - 2) := by
    have h6 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
    exact div_nonneg (by norm_num) (by linarith)
  rw [h2] at h1
  linarith

/-- The product of the factors up to y is nonnegative. -/
theorem ss_head_nonneg (y : ℕ) : 0 ≤ ∏ k ∈ range (y + 1), ss_f k :=
  Finset.prod_nonneg (fun k _ => ss_f_nonneg k)

/-- The constant C0 is at least the product up to y times 1 - 1 / (y - 1). -/
theorem ss_C0_ge (y : ℕ) (hy : 3 ≤ y) :
    (∏ k ∈ range (y + 1), ss_f k) * (1 - 1 / ((y : ℝ) - 1)) ≤ C0 := by
  refine ge_of_tendsto ss_tendsto ?_
  filter_upwards [Filter.eventually_ge_atTop (y + 1)] with N hN
  rw [← Finset.prod_range_mul_prod_Ico ss_f hN]
  exact mul_le_mul_of_nonneg_left (ss_tail y hy N hN) (ss_head_nonneg y)

/-- The local identity (1 - 1 / (x - 1) ^ 2) (x - 1) / (x - 2) = x / (x - 1). -/
theorem ss_factor_real (x : ℝ) (hx : 3 ≤ x) :
    (1 - 1 / (x - 1) ^ 2) * ((x - 1) / (x - 2)) = x / (x - 1) := by
  have h1 : x - 1 ≠ 0 := (by linarith : (0 : ℝ) < x - 1).ne'
  have h2 : x - 2 ≠ 0 := (by linarith : (0 : ℝ) < x - 2).ne'
  field_simp
  ring

/-- The primes up to y are 2 and the primes p with 2 < p up to y. -/
theorem ss_primes_split (y : ℕ) (hy : 2 ≤ y) :
    (range (y + 1)).filter Nat.Prime =
      insert 2 ((range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p)) := by
  ext p
  simp only [mem_filter, mem_range, mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_ge 2 p with h | h
    · exact Or.inr ⟨h1, h2, h⟩
    · exact Or.inl (le_antisymm h h2.two_le)
  · rintro (h | ⟨h1, h2, _⟩)
    · subst h
      exact ⟨by omega, Nat.prime_two⟩
    · exact ⟨h1, h2⟩

/-- The finite identity: 2 times the factors up to y times the local factors of the singular
series is the product of p / (p - 1) over the primes up to y. -/
theorem ss_finite (y : ℕ) (hy : 2 ≤ y) :
    2 * (∏ k ∈ range (y + 1), ss_f k) *
      ∏ p ∈ (primorial y).primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) = Eul y := by
  have hT : (primorial y).primeFactors.filter (fun p => 2 < p) =
      (range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p) := by
    rw [primeFactors_primorial, Nat.primesLE_eq_filter_range, Finset.filter_filter]
  have hF : ∏ k ∈ range (y + 1), ss_f k =
      ∏ k ∈ (range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
        (1 - 1 / ((k : ℝ) - 1) ^ 2) := by
    rw [Finset.prod_filter]
    rfl
  have hE : Eul y = 2 * ∏ p ∈ (range (y + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
      (p : ℝ) / ((p : ℝ) - 1) := by
    unfold Eul
    rw [ss_primes_split y hy, Finset.prod_insert (by simp)]
    norm_num
  rw [hT, hF, hE, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have h2 : 2 < p := (Finset.mem_filter.mp hp).2.2
  have h3n : 3 ≤ p := by omega
  exact ss_factor_real (p : ℝ) (by exact_mod_cast h3n)

/-- The singular series of the primorial of y is at least the product of p / (p - 1) over the
primes up to y, times 1 - 1 / (y - 1). The constant C0 enters only through ss_C0_ge, which rests
on the multipliability of the factor function (ss_multipliable). -/
theorem ss_lower {y : ℕ} (hy : 3 ≤ y) :
    Eul y * (1 - 1 / ((y : ℝ) - 1)) ≤ SSdef (primorial y) := by
  have hG : 0 ≤ ∏ p ∈ (primorial y).primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have h2 : 2 < p := (Finset.mem_filter.mp hp).2
    have h3n : 3 ≤ p := by omega
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3n
    exact div_nonneg (by linarith) (by linarith)
  have hC := ss_C0_ge y hy
  have hfin := ss_finite y (by omega)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 2)) hG
  unfold SSdef
  rw [← hfin]
  calc 2 * (∏ k ∈ range (y + 1), ss_f k) *
        (∏ p ∈ (primorial y).primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (1 - 1 / ((y : ℝ) - 1))
      = 2 * ((∏ k ∈ range (y + 1), ss_f k) * (1 - 1 / ((y : ℝ) - 1))) *
        ∏ p ∈ (primorial y).primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2) := by ring
    _ ≤ 2 * C0 * ∏ p ∈ (primorial y).primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2) := h

end
end MajRefute

namespace MajRefute
open Finset GoldbachMajorArc
open ErdosStraus.PrimeEstimates.Mertens (primesUpTo mem_primesUpTo primeReciprocalSum
  mertensSecondConstant mertensSecond)
noncomputable section

/-- The sum of 1 / p over the primes in (a, b] is a difference of two sums over the primes up
to b and up to a. Same argument as the lemma strip_mass of
Conjectures.Goldbach.FareyCubeSqrtDensityRatio (caesar_wei). -/
theorem rr_rec_eq {a b : ℕ} (hab : a ≤ b) :
    Rec a b = primeReciprocalSum b - primeReciprocalSum a := by
  have hsub : primesUpTo a ⊆ primesUpTo b := fun p hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp hp).1, (mem_primesUpTo.mp hp).2.trans hab⟩
  have hset : (Ioc a b).filter Nat.Prime = primesUpTo b \ primesUpTo a := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, mem_primesUpTo]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      refine ⟨⟨hp, h2⟩, fun h => ?_⟩
      have h3 := h.2
      omega
    · rintro ⟨⟨hp, h2⟩, h3⟩
      refine ⟨⟨?_, h2⟩, hp⟩
      by_contra hle
      exact h3 ⟨hp, by omega⟩
  unfold Rec primeReciprocalSum
  rw [hset]
  apply eq_sub_of_add_eq
  exact Finset.sum_sdiff hsub

/-- The gap of the logarithm between two consecutive exponents from 6 to 8. -/
theorem rr_gap_real {κ : ℝ} (h6 : 6 ≤ κ) (h8 : κ ≤ 8) :
    (1 : ℝ) / 9 ≤ Real.log (κ + 1) - Real.log κ := by
  have hκ : (0 : ℝ) < κ := by linarith
  have hκ1 : (0 : ℝ) < κ + 1 := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hκ1 hκ)
  rw [Real.log_div hκ1.ne' hκ.ne', inv_div] at h
  have h2 : κ / (κ + 1) ≤ 8 / 9 := by
    rw [div_le_iff₀ hκ1]
    linarith
  linarith

/-- The error term of the theorem of Mertens at exponent κ, once the logarithm of the base is
at least 6 C. -/
theorem rr_err_real {C L κ m : ℝ} (hC : 0 < C) (hL : 6 * C ≤ L) (hm : 0 < m) (hκ : m ≤ κ) :
    C / (κ * L) ≤ 1 / (6 * m) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hκ0 : (0 : ℝ) < κ := by linarith
  rw [div_le_div_iff₀ (mul_pos hκ0 hL0) (by linarith)]
  have h1 : m * (6 * C) ≤ κ * L := mul_le_mul hκ hL (by linarith) hκ0.le
  linarith

/-- The theorem of Mertens at a power of a natural number. -/
theorem rr_at_pow {C : ℝ}
    (hM : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤
        C / Real.log x)
    {z : ℕ} (hz : 2 ≤ z) {k : ℕ} (hk : 1 ≤ k) :
    |primeReciprocalSum (z ^ k) -
        (Real.log (k : ℝ) + Real.log (Real.log (z : ℝ)) + mertensSecondConstant)| ≤
      C / ((k : ℝ) * Real.log (z : ℝ)) := by
  have hz' : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hx : (2 : ℝ) ≤ ((z ^ k : ℕ) : ℝ) := by
    have h2 : 2 ≤ z ^ k := hz.trans (Nat.le_self_pow (by omega) z)
    exact_mod_cast h2
  have h := hM ((z ^ k : ℕ) : ℝ) hx
  rw [Nat.floor_natCast] at h
  have hlog : Real.log ((z ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (z : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hL : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith)
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [hlog, Real.log_mul hk'.ne' hL.ne'] at h
  exact h

/-- The real inequality behind one range: two estimates of Mertens, the gap of the logarithm
and the two error terms. -/
theorem rr_fin_real {P1 P2 l1 l2 ll M e1 e2 : ℝ}
    (h1 : |P1 - (l1 + ll + M)| ≤ e1) (h2 : |P2 - (l2 + ll + M)| ≤ e2)
    (hgap : (1 : ℝ) / 9 ≤ l2 - l1) (he1 : e1 ≤ 1 / (6 * 6)) (he2 : e2 ≤ 1 / (6 * 7)) :
    (1 : ℝ) / 20 ≤ P2 - P1 := by
  have h3 := (abs_le.mp h1).2
  have h4 := (abs_le.mp h2).1
  norm_num at he1 he2
  linarith

/-- One range of primes, for a base whose logarithm is at least 6 C. -/
theorem rr_range {C : ℝ} (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤
        C / Real.log x)
    {z : ℕ} (hz : 2 ≤ z) (hL : 6 * C ≤ Real.log (z : ℝ)) {k : ℕ} (hk6 : 6 ≤ k) (hk8 : k ≤ 8) :
    (1 : ℝ) / 20 ≤ Rec (z ^ k) (z ^ (k + 1)) := by
  have hle : z ^ k ≤ z ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [rr_rec_eq hle]
  have h1 := rr_at_pow hM hz (k := k) (by omega)
  have h2 := rr_at_pow hM hz (k := k + 1) (by omega)
  have hc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hc] at h2
  have hk6' : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
  have hk8' : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
  exact rr_fin_real h1 h2 (rr_gap_real hk6' hk8')
    (rr_err_real hC hL (by norm_num) hk6') (rr_err_real hC hL (by norm_num) (by linarith))

/-- The general statement, with natural variables only: every range from z ^ k to z ^ (k + 1)
with k from 6 to 8 carries at least 1 / 20, for every large z. -/
theorem rr_general : ∃ z₀ : ℕ, 2 ≤ z₀ ∧ ∀ z : ℕ, z₀ ≤ z → ∀ k : ℕ, 6 ≤ k → k ≤ 8 →
    (1 : ℝ) / 20 ≤ Rec (z ^ k) (z ^ (k + 1)) := by
  obtain ⟨C, hC, hM⟩ := mertensSecond
  refine ⟨max 2 ⌈Real.exp (6 * C)⌉₊, le_max_left _ _, ?_⟩
  intro z hz k hk6 hk8
  have hz2 : 2 ≤ z := (le_max_left _ _).trans hz
  have hzc : ⌈Real.exp (6 * C)⌉₊ ≤ z := (le_max_right _ _).trans hz
  have hzc' : ((⌈Real.exp (6 * C)⌉₊ : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzc
  have hexp : Real.exp (6 * C) ≤ (z : ℝ) := (Nat.le_ceil _).trans hzc'
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hL : 6 * C ≤ Real.log (z : ℝ) := (Real.le_log_iff_exp_le hzpos).mpr hexp
  exact rr_range hC hM hz2 hL hk6 hk8

theorem rr_lower : ∃ z₀ : ℕ, 2 ≤ z₀ ∧ ∀ z : ℕ, z₀ ≤ z →
    (1 : ℝ) / 20 ≤ Rec (z ^ 6) (z ^ 7) ∧ (1 : ℝ) / 20 ≤ Rec (z ^ 7) (z ^ 8) ∧
      (1 : ℝ) / 20 ≤ Rec (z ^ 8) (z ^ 9) := by
  obtain ⟨z₀, hz₀, h⟩ := rr_general
  refine ⟨z₀, hz₀, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · exact h z hz 6 (by norm_num) (by norm_num)
  · exact h z hz 7 (by norm_num) (by norm_num)
  · exact h z hz 8 (by norm_num) (by norm_num)

end
end MajRefute

namespace MajRefute
open Finset GoldbachMajorArc
noncomputable section

/-- A member of a filtered range is a prime inside the range. -/
theorem tl_mem {a b p : ℕ} (hp : p ∈ (Ioc a b).filter Nat.Prime) :
    p.Prime ∧ a < p ∧ p ≤ b := by
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  exact ⟨hp.2, hp.1.1, hp.1.2⟩

/-- The product of the three lower ends is at least the threshold of the tail. -/
theorem tl_base {z : ℕ} (hz : 2 ≤ z) : 4 * (z ^ 9) ^ 2 ≤ z ^ 6 * z ^ 7 * z ^ 8 := by
  have h1 : z ^ 6 * z ^ 7 * z ^ 8 = z ^ 3 * (z ^ 9) ^ 2 := by ring
  have h2 : 4 ≤ z ^ 3 := by
    calc 4 ≤ 2 ^ 3 := by norm_num
      _ ≤ z ^ 3 := Nat.pow_le_pow_left hz 3
  rw [h1]
  exact Nat.mul_le_mul_right _ h2

/-- A product of three numbers above the three lower ends is above the threshold. -/
theorem tl_gt {z p1 p2 p3 : ℕ} (hz : 2 ≤ z) (h1 : z ^ 6 < p1) (h2 : z ^ 7 < p2)
    (h3 : z ^ 8 < p3) : 4 * (z ^ 9) ^ 2 < p1 * p2 * p3 := by
  have h12 : z ^ 6 * z ^ 7 < p1 * p2 := Nat.mul_lt_mul'' h1 h2
  have h123 : z ^ 6 * z ^ 7 * z ^ 8 < p1 * p2 * p3 := Nat.mul_lt_mul'' h12 h3
  exact lt_of_le_of_lt (tl_base hz) h123

/-- The product of three different primes up to N divides the primorial of N. -/
theorem tl_dvd {N p1 p2 p3 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h3 : p3 ≤ N) : p1 * p2 * p3 ∣ primorial N := by
  have d1 : p1 ∣ primorial N := hp1.dvd_primorial_iff.mpr (by omega)
  have d2 : p2 ∣ primorial N := hp2.dvd_primorial_iff.mpr (by omega)
  have d3 : p3 ∣ primorial N := hp3.dvd_primorial_iff.mpr h3
  have c12 : Nat.Coprime p1 p2 := (Nat.coprime_primes hp1 hp2).mpr (by omega)
  have c13 : Nat.Coprime p1 p3 := (Nat.coprime_primes hp1 hp3).mpr (by omega)
  have c23 : Nat.Coprime p2 p3 := (Nat.coprime_primes hp2 hp3).mpr (by omega)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left c13 c23)
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd c12 d1 d2) d3

/-- A prime that divides a product of three primes is one of them. -/
theorem tl_prime_cases {p q1 q2 q3 : ℕ} (hp : p.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (hq3 : q3.Prime) (h : p ∣ q1 * q2 * q3) : p = q1 ∨ p = q2 ∨ p = q3 := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h12 | h3
  · rcases (Nat.Prime.dvd_mul hp).mp h12 with h1 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq1).mp h1)
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq2).mp h2))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hq3).mp h3))

/-- Two triples with the same product are equal, when p1 is a prime at most a, p3 is a prime
above b, and q1, q2, q3 are primes with q2 in (a, b] and q3 above b. Then p1 can only be q1
(q2 and q3 are too large) and p3 can only be q3 (q1 = p1 and q2 are too small). -/
theorem tl_inj {a b p1 p2 p3 q1 q2 q3 : ℕ}
    (hp1 : p1.Prime) (hp3 : p3.Prime)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hp1a : p1 ≤ a) (hp3b : b < p3)
    (hq2a : a < q2) (hq2b : q2 ≤ b) (hq3b : b < q3)
    (h : p1 * p2 * p3 = q1 * q2 * q3) : p1 = q1 ∧ p2 = q2 ∧ p3 = q3 := by
  have e1 : p1 = q1 := by
    have hd : p1 ∣ q1 * q2 * q3 := by
      rw [← h]
      exact Dvd.dvd.mul_right (Nat.dvd_mul_right p1 p2) p3
    rcases tl_prime_cases hp1 hq1 hq2 hq3 hd with h1 | h1 | h1
    · exact h1
    · omega
    · omega
  have e3 : p3 = q3 := by
    have hd : p3 ∣ q1 * q2 * q3 := by
      rw [← h]
      exact Nat.dvd_mul_left p3 (p1 * p2)
    rcases tl_prime_cases hp3 hq1 hq2 hq3 hd with h1 | h1 | h1
    · omega
    · omega
    · exact h1
  have e2 : p2 = q2 := by
    rw [← e1, ← e3] at h
    exact Nat.eq_of_mul_eq_mul_left hp1.pos (Nat.eq_of_mul_eq_mul_right hp3.pos h)
  exact ⟨e1, e2, e3⟩

/-- The term of a triple is at most the term of its product in the divisor sum. -/
theorem tl_term {p1 p2 p3 : ℕ} (h1 : 0 < p1) (h2 : 0 < p2) (h3 : 0 < p3) :
    1 / (p1 : ℝ) * (1 / (p2 : ℝ)) * (1 / (p3 : ℝ)) ≤
      1 / ((p1 * p2 * p3).totient : ℝ) := by
  have hpos : 0 < p1 * p2 * p3 := Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have htot : (0 : ℝ) < ((p1 * p2 * p3).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hpos
  have hle : ((p1 * p2 * p3).totient : ℝ) ≤ (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) := by
    exact_mod_cast Nat.totient_le (p1 * p2 * p3)
  rw [one_div_mul_one_div, one_div_mul_one_div]
  exact one_div_le_one_div_of_le htot hle

/-- A product of three sums is a sum over triples. -/
theorem tl_sum3 (S1 S2 S3 : Finset ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ S1, f p) * (∑ p ∈ S2, f p) * (∑ p ∈ S3, f p) =
      ∑ x ∈ (S1 ×ˢ S2) ×ˢ S3, f x.1.1 * f x.1.2 * f x.2 := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul_sum, ← Finset.sum_product']

/-- The triples of primes in the three ranges. -/
def tl_set (z : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  (((Ioc (z ^ 6) (z ^ 7)).filter Nat.Prime) ×ˢ ((Ioc (z ^ 7) (z ^ 8)).filter Nat.Prime)) ×ˢ
    ((Ioc (z ^ 8) (z ^ 9)).filter Nat.Prime)

/-- The membership facts of a triple. -/
theorem tl_mem3 {z : ℕ} {x : (ℕ × ℕ) × ℕ} (hx : x ∈ tl_set z) :
    (x.1.1.Prime ∧ z ^ 6 < x.1.1 ∧ x.1.1 ≤ z ^ 7) ∧
      (x.1.2.Prime ∧ z ^ 7 < x.1.2 ∧ x.1.2 ≤ z ^ 8) ∧
      (x.2.Prime ∧ z ^ 8 < x.2 ∧ x.2 ≤ z ^ 9) := by
  unfold tl_set at hx
  rw [Finset.mem_product, Finset.mem_product] at hx
  exact ⟨tl_mem hx.1.1, tl_mem hx.1.2, tl_mem hx.2⟩

/-- The product of the three sums of reciprocals is the sum over the triples. -/
theorem tl_prod_eq (z : ℕ) :
    Rec (z ^ 6) (z ^ 7) * Rec (z ^ 7) (z ^ 8) * Rec (z ^ 8) (z ^ 9) =
      ∑ x ∈ tl_set z, 1 / (x.1.1 : ℝ) * (1 / (x.1.2 : ℝ)) * (1 / (x.2 : ℝ)) := by
  unfold Rec tl_set
  exact tl_sum3 _ _ _ (fun p : ℕ => 1 / (p : ℝ))

/-- Termwise comparison over the set of triples. -/
theorem tl_step1 (z : ℕ) :
    ∑ x ∈ tl_set z, 1 / (x.1.1 : ℝ) * (1 / (x.1.2 : ℝ)) * (1 / (x.2 : ℝ)) ≤
      ∑ x ∈ tl_set z, 1 / ((x.1.1 * x.1.2 * x.2).totient : ℝ) := by
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨⟨x1p, _, _⟩, ⟨x2p, _, _⟩, ⟨x3p, _, _⟩⟩ := tl_mem3 hx
  exact tl_term x1p.pos x2p.pos x3p.pos

/-- The product map is injective on the set of triples. -/
theorem tl_injOn (z : ℕ) :
    Set.InjOn (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2)
      (tl_set z : Set ((ℕ × ℕ) × ℕ)) := by
  intro x hx y hy hxy
  obtain ⟨⟨x1p, _, x1b⟩, _, ⟨x3p, x3a, _⟩⟩ := tl_mem3 (Finset.mem_coe.mp hx)
  obtain ⟨⟨y1p, _, _⟩, ⟨y2p, y2a, y2b⟩, ⟨y3p, y3a, _⟩⟩ := tl_mem3 (Finset.mem_coe.mp hy)
  have h : x.1.1 = y.1.1 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2 :=
    tl_inj x1p x3p y1p y2p y3p x1b x3a y2a y2b y3a hxy
  exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2

/-- The sum over the triples is a sum over the image of the product map. -/
theorem tl_step2 (z : ℕ) :
    ∑ x ∈ tl_set z, 1 / ((x.1.1 * x.1.2 * x.2).totient : ℝ) =
      ∑ d ∈ (tl_set z).image (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2),
        1 / (d.totient : ℝ) := by
  rw [Finset.sum_image (tl_injOn z)]

/-- Every product of a triple is a divisor of the primorial above the threshold. -/
theorem tl_subset {z : ℕ} (hz : 2 ≤ z) :
    (tl_set z).image (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2) ⊆
      (primorial (z ^ 9)).divisors.filter (fun d => 4 * (z ^ 9) ^ 2 < d) := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨⟨x1p, x1a, x1b⟩, ⟨x2p, x2a, x2b⟩, ⟨x3p, x3a, x3b⟩⟩ := tl_mem3 hx
  rw [Finset.mem_filter, Nat.mem_divisors]
  exact ⟨⟨tl_dvd x1p x2p x3p (lt_of_le_of_lt x1b x2a) (lt_of_le_of_lt x2b x3a) x3b,
    (primorial_pos (z ^ 9)).ne'⟩, tl_gt hz x1a x2a x3a⟩

theorem tl_lower {z : ℕ} (hz : 2 ≤ z) :
    Rec (z ^ 6) (z ^ 7) * Rec (z ^ 7) (z ^ 8) * Rec (z ^ 8) (z ^ 9) ≤
      Ahigh (primorial (z ^ 9)) (4 * (z ^ 9) ^ 2) := by
  rw [tl_prod_eq]
  unfold Ahigh
  refine le_trans (tl_step1 z) ?_
  rw [tl_step2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (tl_subset hz) (fun d _ _ => by positivity)

end
end MajRefute

namespace MajRefute
open Finset GoldbachMajorArc
noncomputable section

/-- The divisors up to Q and the divisors above B, with Q at most B, are disjoint parts of the
set of all divisors, and every term is nonnegative. -/
theorem split_le (n : ℕ) {Q B : ℕ} (hQB : Q ≤ B) : Alow n Q + Ahigh n B ≤ Ainf n := by
  unfold Alow Ahigh Ainf
  rw [← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      rcases Finset.mem_union.mp hd with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro d _ _
      positivity
  · rw [Finset.disjoint_left]
    intro d h1 h2
    have h3 := (Finset.mem_filter.mp h1).2
    have h4 := (Finset.mem_filter.mp h2).2
    omega

/-- The sequence of targets tends to infinity. -/
theorem gr_tendsto :
    Filter.Tendsto (fun z : ℕ => primorial (z ^ 9)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun z => ?_) Filter.tendsto_id
  exact (Nat.le_self_pow (by norm_num) z).trans le_primorial_self

/-- The final inequality, with real variables only: n the target, y the height of the primorial,
a the full divisor sum, M the real part of the major arcs, S the singular series, t the total
arc error, Q the cutoff, AQ the truncated divisor sum, T the tail. -/
theorem fin_arith {n a y M S t Q AQ T : ℝ}
    (hy : 1000000000000 ≤ y) (hny : y ≤ n) (ha : a ^ 2 ≤ 4 * y)
    (hQ : Q ≤ 4 * y ^ 2)
    (hM : M ≤ (n + 1) * (AQ + Q / y ^ 4) + t)
    (hAQ : AQ + T ≤ a) (hT : 1 / 8000 ≤ T)
    (hS : a * (1 - 1 / (y - 1)) ≤ S)
    (ht : t ≤ n / 100000)
    (habs : |M - S * n| ≤ 1 / 100000 * n) : False := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hy1 : (0 : ℝ) < y - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hv : Q / y ^ 4 ≤ 1 / 100000 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : (400000 : ℝ) ≤ y ^ 2 := by nlinarith
    have h4 : 400000 * y ^ 2 ≤ y ^ 4 := by nlinarith [sq_nonneg y]
    linarith
  have haw : a ≤ (y - 1) / 100000 := by
    by_contra hcon
    have hcon' : (y - 1) / 100000 < a := not_le.mp hcon
    have h5 : ((y - 1) / 100000) ^ 2 < a ^ 2 := by
      apply pow_lt_pow_left₀ hcon' (by positivity) (by norm_num)
    have h6 : 4 * y ≤ ((y - 1) / 100000) ^ 2 := by nlinarith
    linarith
  have hS' : a - 1 / 100000 ≤ S := by
    have h7 : a * (1 / (y - 1)) ≤ 1 / 100000 := by
      rw [mul_one_div, div_le_iff₀ hy1]
      linarith
    have h8 : a * (1 - 1 / (y - 1)) = a - a * (1 / (y - 1)) := by ring
    linarith
  have h1 : M ≤ (n + 1) * (a - 1 / 8000 + 1 / 100000) + n / 100000 := by
    have h9 : AQ + Q / y ^ 4 ≤ a - 1 / 8000 + 1 / 100000 := by linarith
    have h10 := mul_le_mul_of_nonneg_left h9 (by linarith : (0 : ℝ) ≤ n + 1)
    linarith
  have h2 : (a - 1 / 100000) * n ≤ S * n := mul_le_mul_of_nonneg_right hS' hn0.le
  have h3 := (abs_le.mp habs).1
  have h11 : (n + 1) * (a - 1 / 8000 + 1 / 100000) =
      a * n + a + n * (-(1 / 8000) + 1 / 100000) + (-(1 / 8000) + 1 / 100000) := by ring
  have h12 : (a - 1 / 100000) * n = a * n - n / 100000 := by ring
  have h13 : a ≤ n / 100000 := by linarith
  linarith

/-- The contradiction for one large z. -/
theorem core {z : ℕ} (hz : 1000000000000 ≤ z)
    (hrr : (1 : ℝ) / 20 ≤ Rec (z ^ 6) (z ^ 7) ∧ (1 : ℝ) / 20 ≤ Rec (z ^ 7) (z ^ 8) ∧
      (1 : ℝ) / 20 ≤ Rec (z ^ 8) (z ^ 9))
    {y n : ℕ} (hy : y = z ^ 9) (hn : n = primorial y)
    (hsep : 2 * (cutoff n) ^ 2 < n)
    (herr : totalArcError n / (n : ℝ) < 1 / 100000)
    (habs : |(majorContribution n).re - SSdef n * (n : ℝ)| ≤ 1 / 100000 * (n : ℝ)) : False := by
  have hy12 : 1000000000000 ≤ y := by
    rw [hy]
    exact hz.trans (Nat.le_self_pow (by norm_num) z)
  have hz2 : 2 ≤ z := by omega
  have hnpos : 0 < n := by rw [hn]; exact primorial_pos y
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hyn : y ≤ n := by rw [hn]; exact le_primorial_self
  have hsq : Squarefree n := by rw [hn]; exact squarefree_primorial y
  have hbad : ∀ p : ℕ, p.Prime → ¬ p ∣ n → y < p := by
    intro p hp hpn
    by_contra hle
    exact hpn (by rw [hn]; exact hp.dvd_primorial_iff.mpr (not_lt.mp hle))
  have hQ : cutoff n ≤ 4 * y ^ 2 := by rw [hn]; exact cp_cutoff_le (by omega)
  have hmu := mu_upper hsep hsq (by omega : 1 ≤ y) hbad
  have hss : Eul y * (1 - 1 / ((y : ℝ) - 1)) ≤ SSdef n := by rw [hn]; exact ss_lower (by omega)
  have hap : Ainf n = Eul y := by rw [hn]; exact ap_prod y
  have hal := al_sq_le (by omega : 1 ≤ y)
  have hsplit : Alow n (cutoff n) + Ahigh n (4 * y ^ 2) ≤ Ainf n := split_le n hQ
  have htl : (1 : ℝ) / 8000 ≤ Ahigh n (4 * y ^ 2) := by
    have h := tl_lower hz2
    rw [← hy, ← hn] at h
    obtain ⟨h6, h7, h8⟩ := hrr
    rw [← hy] at h8
    have h67 : (1 : ℝ) / 20 * (1 / 20) ≤ Rec (z ^ 6) (z ^ 7) * Rec (z ^ 7) (z ^ 8) :=
      mul_le_mul h6 h7 (by norm_num) (by linarith)
    have h678 : (1 : ℝ) / 20 * (1 / 20) * (1 / 20) ≤
        Rec (z ^ 6) (z ^ 7) * Rec (z ^ 7) (z ^ 8) * Rec (z ^ 8) y :=
      mul_le_mul h67 h8 (by norm_num) (by nlinarith)
    have h9 : (1 : ℝ) / 20 * (1 / 20) * (1 / 20) = 1 / 8000 := by norm_num
    linarith
  have hmaj : (majorContribution n).re ≤ (modeledContribution n).re + totalArcError n := by
    have h1 := major_error hsep
    have h2 := Complex.re_le_norm (majorContribution n - modeledContribution n)
    rw [Complex.sub_re] at h2
    linarith
  have herr' : totalArcError n ≤ (n : ℝ) / 100000 := by
    have h := (div_lt_iff₀ hn').mp herr
    linarith
  have hQr : (cutoff n : ℝ) ≤ 4 * (y : ℝ) ^ 2 := by exact_mod_cast hQ
  refine fin_arith (n := (n : ℝ)) (a := Ainf n) (y := (y : ℝ))
    (M := (majorContribution n).re) (S := SSdef n) (t := totalArcError n)
    (Q := (cutoff n : ℝ)) (AQ := Alow n (cutoff n)) (T := Ahigh n (4 * y ^ 2))
    (by exact_mod_cast hy12) (by exact_mod_cast hyn) (by rw [hap]; exact hal)
    hQr (by linarith) hsplit htl (by rw [hap]; exact hss) herr' habs

/-- The asymptotic with the full singular series fails along the primorials. -/
theorem main : ¬ (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n →
    |(majorContribution n).re - SSdef n * (n : ℝ)| ≤ ε * (n : ℝ)) := by
  intro H
  obtain ⟨N₀, hN⟩ := H (1 / 100000) (by norm_num)
  obtain ⟨z₀, _, hz₀⟩ := rr_lower
  have hsmall := totalArcError_sublinear.eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 100000)
  have hev := gr_tendsto.eventually
    (cutoff_separated.and (hsmall.and (Filter.eventually_ge_atTop N₀)))
  obtain ⟨z, ⟨hsep, herr, hge⟩, hz⟩ :=
    (hev.and (Filter.eventually_ge_atTop (max z₀ 1000000000000))).exists
  have hz1 : z₀ ≤ z := (le_max_left _ _).trans hz
  have hz2 : 1000000000000 ≤ z := (le_max_right _ _).trans hz
  have heven : Even (primorial (z ^ 9)) := by
    apply even_iff_two_dvd.mpr
    apply Nat.prime_two.dvd_primorial_iff.mpr
    exact (by omega : 2 ≤ z).trans (Nat.le_self_pow (by norm_num) z)
  exact core hz2 (hz₀ z hz1) rfl rfl hsep herr (hN _ hge heven)

end
end MajRefute

theorem Conjectures.Cuts.Refuteb8d13d7aa0b5c32fdcdce25a : ¬ (by
  classical
  exact let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
    let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t))
    let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
    let arcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (Q n:ℝ)/((q:ℝ)*(n:ℝ))}
    let f := fun (n : ℕ) (t : ℝ) => (S n w t)^2*E (-(n:ℝ)*t)
    let major := fun n : ℕ => intervalIntegral (fun t => (arcs n).indicator (f n) t) (0:ℝ) 1 MeasureTheory.volume
    let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let SS := fun n : ℕ => 2 * C₀ * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → |(major n).re - SS n * (n : ℝ)| ≤ ε * (n : ℝ)) := by
  exact MajRefute.main
