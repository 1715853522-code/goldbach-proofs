import Mathlib

/-
Adapted from AItoBit/erdos-684-elementary-bounds (Apache-2.0), revision
a59cf65171b19dc7785b767d3b88ad8ef754f3eb.
-/

-- Module: Finite
section
/-!
# Finite arithmetic for Erdős problem 684

The small-prime part includes the full multiplicity of each prime at most the
lower binomial index. The finite obstruction is the no-carry construction in
Alexeev, Putterman, Sawhney, Sellke and Valiant, Theorem 2.1:
https://arxiv.org/html/2603.29961v2#S2.
-/


namespace Erdos684

/-- The factor of `n.choose k` supported on primes at most `k`. -/
def smallPrimePart (n k : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE k, p ^ ((n.choose k).factorization p)

theorem smallPrimePart_pos (n k : ℕ) : 0 < smallPrimePart n k := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primesLE hp).pos _

/-- The logarithm is the weighted sum of small-prime valuations. -/
theorem log_smallPrimePart (n k : ℕ) :
    Real.log (smallPrimePart n k : ℝ) =
      ∑ p ∈ Nat.primesLE k, ((n.choose k).factorization p : ℝ) * Real.log p := by
  rw [smallPrimePart, Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact_mod_cast pow_ne_zero ((n.choose k).factorization p) (Nat.prime_of_mem_primesLE hp).ne_zero

/-- A first-level carry forces a positive prime exponent in the binomial coefficient. -/
theorem factorization_choose_pos_of_mod_lt {n k p : ℕ} (hp : p.Prime)
    (hkn : k ≤ n) (hmod : n % p < k % p) :
    0 < (n.choose k).factorization p := by
  have hsum := Nat.add_mod k (n - k) p
  rw [Nat.add_sub_of_le hkn] at hsum
  have hkmod := Nat.mod_lt k hp.pos
  have hnmod := Nat.mod_lt (n - k) hp.pos
  have hcarry : p ≤ k % p + (n - k) % p := by
    by_contra h
    have hlt : k % p + (n - k) % p < p := by omega
    rw [Nat.mod_eq_of_lt hlt] at hsum
    omega
  rw [Nat.factorization_choose hp hkn (b := Nat.log p n + 2) (by omega)]
  apply Finset.card_pos.mpr
  refine ⟨1, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Ico, pow_one]
  exact ⟨⟨by omega, by omega⟩, hcarry⟩

theorem one_le_factorization_choose_of_mod_lt {n k p : ℕ} (hp : p.Prime)
    (hkn : k ≤ n) (hmod : n % p < k % p) :
    1 ≤ (n.choose k).factorization p :=
  factorization_choose_pos_of_mod_lt hp hkn hmod

theorem dvd_choose_of_mod_lt {n k p : ℕ} (hp : p.Prime)
    (hkn : k ≤ n) (hmod : n % p < k % p) : p ∣ n.choose k :=
  Nat.dvd_of_factorization_pos (Nat.ne_of_gt (factorization_choose_pos_of_mod_lt hp hkn hmod))

/-- Multiplying primes with a first-level carry gives a lower bound on the small-prime part. -/
theorem carry_prime_product_le (n k : ℕ) (hkn : k ≤ n) :
    (∏ p ∈ (Nat.primesLE k).filter (fun p => n % p < k % p), p) ≤
      smallPrimePart n k := by
  let s := (Nat.primesLE k).filter (fun p => n % p < k % p)
  calc
    (∏ p ∈ s, p) ≤ ∏ p ∈ s, p ^ ((n.choose k).factorization p) := by
      apply Finset.prod_le_prod
      intro p hp
      obtain ⟨hpk, hmod⟩ := Finset.mem_filter.mp hp
      exact Nat.le_self_pow (Nat.ne_of_gt
        (factorization_choose_pos_of_mod_lt (Nat.prime_of_mem_primesLE hpk) hkn hmod)) p
    _ ≤ smallPrimePart n k := by
      apply Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      intro p hp _
      exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero)

/-- The predecessor of a positive multiple has the largest possible residue. -/
theorem pred_mod_of_dvd {M q : ℕ} (hM : 0 < M) (_hq : 0 < q) (hdiv : q ∣ M) :
    (M - 1) % q = q - 1 := by
  obtain ⟨t, rfl⟩ := hdiv
  simpa using Nat.mul_sub_mod (n := q) (p := t) (x := 0) hM

/-- A sufficiently large prime power divisor prevents all carries for a small lower index. -/
theorem pred_mod_prime_pow_ge {M K p e : ℕ} (hM : 0 < M) (hp : p.Prime)
    (hlarge : K < p ^ e) (hdiv : p ^ e ∣ M) {k : ℕ} (hk : k ≤ K) (i : ℕ) :
    k % p ^ i ≤ (M - 1) % p ^ i := by
  have hpow : 0 < p ^ i := pow_pos hp.pos _
  by_cases hi : i ≤ e
  · have hd : p ^ i ∣ M := (Nat.pow_dvd_pow p hi).trans hdiv
    rw [pred_mod_of_dvd hM hpow hd]
    have hmod := Nat.mod_lt k hpow
    omega
  · have hd : p ^ e ∣ p ^ i := Nat.pow_dvd_pow p (by omega)
    have hmod := Nat.mod_mod_of_dvd (M - 1) hd
    have hle := Nat.mod_le ((M - 1) % p ^ i) (p ^ e)
    rw [hmod, pred_mod_of_dvd hM (pow_pos hp.pos _) hdiv] at hle
    have hkmod := Nat.mod_le k (p ^ i)
    omega

/-- A residue inequality excludes a carry when a natural number is split into two summands. -/
theorem no_carry_of_mod_le {n k q : ℕ} (hkn : k ≤ n) (hq : 0 < q)
    (hmod : k % q ≤ n % q) : k % q + (n - k) % q < q := by
  have ha := Nat.mod_lt k hq
  have hb := Nat.mod_lt (n - k) hq
  have hsum := Nat.add_mod k (n - k) q
  rw [Nat.add_sub_of_le hkn] at hsum
  by_contra h
  have hle : q ≤ k % q + (n - k) % q := by omega
  have hlt : k % q + (n - k) % q - q < q := by omega
  rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt] at hsum
  omega

/-- A prime power divisor exceeding the lower index forces zero binomial valuation. -/
theorem factorization_choose_pred_eq_zero {M K p e : ℕ} (hM : 0 < M) (hp : p.Prime)
    (hlarge : K < p ^ e) (hdiv : p ^ e ∣ M) {k : ℕ} (hk : k ≤ K) :
    ((M - 1).choose k).factorization p = 0 := by
  by_cases hkn : k ≤ M - 1
  · rw [Nat.factorization_choose hp hkn (b := Nat.log p (M - 1) + 1) (by omega)]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro i _
    exact not_le.mpr (no_carry_of_mod_le hkn (pow_pos hp.pos _)
      (pred_mod_prime_pow_ge hM hp hlarge hdiv hk i))
  · rw [Nat.choose_eq_zero_of_lt (by omega : M - 1 < k)]
    simp

/-- If each small prime has a divisor power exceeding `K`, every small-prime part up to `K` is one. -/
theorem smallPrimePart_pred_eq_one {M K : ℕ} (hM : 0 < M)
    (hpowers : ∀ p, p.Prime → p ≤ K → ∃ e, K < p ^ e ∧ p ^ e ∣ M)
    {k : ℕ} (hk : k ≤ K) : smallPrimePart (M - 1) k = 1 := by
  apply Finset.prod_eq_one
  intro p hp
  obtain ⟨hpk, hprime⟩ := Nat.mem_primesLE.mp hp
  obtain ⟨e, hlarge, hdiv⟩ := hpowers p hprime (by omega)
  rw [factorization_choose_pred_eq_zero hM hprime hlarge hdiv hk, pow_zero]

end Erdos684
end

-- Module: BadPrimes
section
/-!
# A finite bound on adverse prime residues

The primes for which `p - n % p` is small divide a short product after `n`.
This is the finite counting observation in Section 2 of Alexeev, Putterman,
Sawhney, Sellke and Valiant, *Short proofs in combinatorics and number theory*:
https://arxiv.org/html/2603.29961v2#S2.
-/


namespace Erdos684

/-- Primes up to `X` whose residue gap after `n` is at most `A`. -/
def badPrimes (n X A : ℕ) : Finset ℕ :=
  (Nat.primesLE X).filter fun p => p - n % p ≤ A

/-- A positive modulus divides the integer reached at its next residue gap. -/
theorem dvd_add_residue_gap (n p : ℕ) (hp : 0 < p) :
    p ∣ n + (p - n % p) := by
  have hr := Nat.mod_lt n hp
  have hdecomp := Nat.mod_add_div n p
  refine ⟨n / p + 1, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Each adverse prime divides the product of the next `A` positive terms. -/
theorem badPrime_dvd_intervalProduct {n X A p : ℕ}
    (hp : p ∈ badPrimes n X A) :
    p ∣ ∏ j ∈ Finset.Icc 1 A, (n + j) := by
  obtain ⟨hpX, hgap⟩ := Finset.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primesLE hpX
  have hpos : 1 ≤ p - n % p := by
    have hr := Nat.mod_lt n hprime.pos
    omega
  exact (dvd_add_residue_gap n p hprime.pos).trans
    (Finset.dvd_prod_of_mem (fun j => n + j) (Finset.mem_Icc.mpr ⟨hpos, hgap⟩))

/-- The logarithmic weight of adverse primes is bounded by a short product.
The assertion includes `A = 0`, when the prime set is empty. -/
theorem badPrimeWeight_le (n X A : ℕ) (hn : 0 < n) :
    ∑ p ∈ badPrimes n X A, Real.log (p : ℝ) ≤
      (A : ℝ) * Real.log (n + A : ℕ) := by
  let B := badPrimes n X A
  let P : ℕ := ∏ p ∈ B, p
  let Q : ℕ := ∏ j ∈ Finset.Icc 1 A, (n + j)
  have hQpos : 0 < Q := by
    exact Finset.prod_pos fun j _ => Nat.add_pos_left hn j
  have hPpos : 0 < P := by
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).pos
  have hsubset : B ⊆ Q.primeFactors := by
    intro p hp
    have hprime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    exact hprime.mem_primeFactors (badPrime_dvd_intervalProduct hp) hQpos.ne'
  have hdiv : P ∣ Q :=
    (Finset.prod_dvd_prod_of_subset B Q.primeFactors (fun p => p) hsubset).trans
      (Nat.prod_primeFactors_dvd Q)
  have hPQ : P ≤ Q := Nat.le_of_dvd hQpos hdiv
  have hlogP : Real.log (P : ℝ) = ∑ p ∈ B, Real.log (p : ℝ) := by
    dsimp [P]
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).ne_zero
  have hlogQ : Real.log (Q : ℝ) =
      ∑ j ∈ Finset.Icc 1 A, Real.log (n + j : ℕ) := by
    dsimp [Q]
    rw [Nat.cast_prod, Real.log_prod]
    intro j _
    exact_mod_cast (Nat.add_pos_left hn j).ne'
  calc
    ∑ p ∈ badPrimes n X A, Real.log (p : ℝ) = Real.log (P : ℝ) := hlogP.symm
    _ ≤ Real.log (Q : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hPpos) (Nat.cast_le.mpr hPQ)
    _ = ∑ j ∈ Finset.Icc 1 A, Real.log (n + j : ℕ) := hlogQ
    _ ≤ ∑ _j ∈ Finset.Icc 1 A, Real.log (n + A : ℕ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply Real.log_le_log (Nat.cast_pos.mpr (Nat.add_pos_left hn j))
      exact Nat.cast_le.mpr (Nat.add_le_add_left (Finset.mem_Icc.mp hj).2 n)
    _ = (A : ℝ) * Real.log (n + A : ℕ) := by simp

end Erdos684
end

-- Module: Lower
section
/-!
# A coarse logarithmic lower bound for Erdős problem 684

The prime-power obstruction follows Alexeev, Putterman, Sawhney, Sellke and
Valiant, Theorem 2.1, https://arxiv.org/html/2603.29961v2#S2.
Chebyshev's elementary upper bounds give the weaker coefficient $1/8$ here.
This file does not claim the source's sharper coefficient $1/2$.
-/


open Filter Real
open scoped Topology

namespace Erdos684

/-- The modulus contains a prime power larger than `K` for every prime at most `K`. -/
def obstructionModulus (K : ℕ) : ℕ := Nat.lcmUpto K * primorial K

lemma obstructionModulus_pos (K : ℕ) : 0 < obstructionModulus K :=
  Nat.mul_pos (Nat.lcmUpto_pos K) (primorial_pos K)

lemma prime_power_dvd_obstructionModulus {K p : ℕ} (hp : p.Prime) (hpk : p ≤ K) :
    p ^ (Nat.log p K + 1) ∣ obstructionModulus K := by
  have hd : p ^ Nat.log p K ∣ Nat.lcmUpto K :=
    (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero K)).mpr (by
      rw [Nat.factorization_lcmUpto K hp])
  have hpdiv : p ∣ primorial K := hp.dvd_primorial_iff.mpr hpk
  simpa only [obstructionModulus, pow_succ] using mul_dvd_mul hd hpdiv

lemma smallPrimePart_obstruction_eq_one (K : ℕ) {k : ℕ} (hk : k ≤ K) :
    smallPrimePart (obstructionModulus K - 1) k = 1 := by
  apply smallPrimePart_pred_eq_one (obstructionModulus_pos K) _ hk
  intro p hp hpk
  refine ⟨Nat.log p K + 1, ?_, prime_power_dvd_obstructionModulus hp hpk⟩
  exact Nat.lt_pow_succ_log_self hp.one_lt K

lemma lt_obstructionModulus {K : ℕ} (hK : 2 < K) : K < obstructionModulus K := by
  apply (lt_primorial_self hK).trans_le
  exact Nat.le_mul_of_pos_left (primorial K) (Nat.lcmUpto_pos K)

/-- Chebyshev's explicit estimates suffice to bound the logarithm of the obstruction modulus. -/
lemma log_obstructionModulus_le (K : ℕ) : log (obstructionModulus K : ℝ) ≤ 8 * K := by
  have hpsi := Chebyshev.psi_le_const_mul_self (x := (K : ℝ)) (Nat.cast_nonneg K)
  have htheta := Chebyshev.theta_le_log4_mul_x (x := (K : ℝ)) (Nat.cast_nonneg K)
  have hthetaeq : Chebyshev.theta (K : ℝ) = log (primorial K : ℝ) := by
    simpa using Chebyshev.theta_eq_log_primorial (K : ℝ)
  have hpsieq := Chebyshev.psi_eq_log_lcmUpto K
  have hlog4 : log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hlog2 ⊢
    linarith
  rw [obstructionModulus, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero K))
      (Nat.cast_ne_zero.mpr (primorial_ne_zero K))]
  rw [← hthetaeq, ← hpsieq]
  nlinarith [Nat.cast_nonneg (α := ℝ) K]

/-- Infinitely many inputs have small-prime part one throughout a logarithmic window. -/
theorem frequently_smallPrimePart_eq_one :
    ∃ᶠ n : ℕ in atTop, 1 < n ∧
      ∀ k : ℕ, (k : ℝ) ≤ log (n : ℝ) / 8 → smallPrimePart n k = 1 := by
  apply frequently_atTop'.mpr
  intro N
  let K := max (N + 1) 3
  have hK : 2 < K := by dsimp [K]; omega
  have hNK : N < K := by dsimp [K]; omega
  have hmod := lt_obstructionModulus hK
  let n := obstructionModulus K - 1
  have hKn : K ≤ n := by dsimp [n]; omega
  have hn : 1 < n := by omega
  refine ⟨n, hNK.trans_le hKn, hn, ?_⟩
  intro k hk
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog : log (n : ℝ) ≤ log (obstructionModulus K : ℝ) := by
    apply Real.log_le_log hnpos
    exact_mod_cast (show n ≤ obstructionModulus K by dsimp [n]; omega)
  have hbound := log_obstructionModulus_le K
  have hkK : k ≤ K := by
    have : (k : ℝ) ≤ K := by linarith
    exact_mod_cast this
  exact smallPrimePart_obstruction_eq_one K hkK

end Erdos684
end

-- Module: Averaging
section
/-!
# Finite averaging for the binomial small-prime threshold

This implements the prime-residue averaging strategy of APSSV26, Section 2,
using one full residue block and an adverse-residue cutoff.
-/


open Finset Real

namespace Erdos684

/-- Primes with more than `A` residues between the residue of `n` and the next multiple. -/
def goodPrimes (n X A : ℕ) : Finset ℕ :=
  (Nat.primesLE X).filter fun p => A < p - n % p

/-- Contribution of a prime to the logarithm of the small-prime part. -/
noncomputable def primeWeight (n k p : ℕ) : ℝ :=
  if p ≤ k then ((n.choose k).factorization p : ℝ) * log p else 0

lemma primeWeight_nonneg (n k p : ℕ) (hp : p.Prime) : 0 ≤ primeWeight n k p := by
  unfold primeWeight
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
  · exact le_rfl

lemma goodPrimeWeight_ge (n X A : ℕ) (hn : 0 < n) :
    Chebyshev.theta X - A * log (n + A : ℕ) ≤
      ∑ p ∈ goodPrimes n X A, log p := by
  classical
  have hsplit : (∑ p ∈ goodPrimes n X A, log (p : ℝ)) +
      (∑ p ∈ badPrimes n X A, log (p : ℝ)) = Chebyshev.theta X := by
    rw [goodPrimes, badPrimes, Chebyshev.theta_eq_sum_primesLE_log,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : A < p - n % p
    · simp [h, not_le.mpr h]
    · simp [h, Nat.le_of_not_gt h]
  have hb := badPrimeWeight_le n X A hn
  linarith

lemma goodPrime_window_weight {n X A p : ℕ} (hX : 2 * X ≤ n)
    (hp : p ∈ goodPrimes n X A) :
    (A : ℝ) * log p ≤ ∑ k ∈ Finset.Icc 1 (2 * X), primeWeight n k p := by
  classical
  obtain ⟨hpX, hgap⟩ := Finset.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primesLE hpX
  have hp_le := Nat.le_of_mem_primesLE hpX
  have hr := Nat.mod_lt n hprime.pos
  let g : ℕ → ℕ := fun i => p + n % p + i
  let T := (Finset.Icc 1 A).image g
  have hinj : Function.Injective g := by
    intro i j hij
    dsimp [g] at hij
    omega
  have hT : T ⊆ Finset.Icc 1 (2 * X) := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hi1, hiA⟩ := Finset.mem_Icc.mp hi
    dsimp [g]
    apply Finset.mem_Icc.mpr
    omega
  have hbound : ∀ k ∈ T, log (p : ℝ) ≤ primeWeight n k p := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hi1, hiA⟩ := Finset.mem_Icc.mp hi
    have hrem : n % p + i < p := by omega
    have hmod : n % p < g i % p := by
      dsimp [g]
      rw [Nat.add_assoc, Nat.add_mod_left, Nat.mod_eq_of_lt hrem]
      omega
    have hkn : g i ≤ n := (Finset.mem_Icc.mp (hT (Finset.mem_image.mpr ⟨i, by simp [hi1, hiA], rfl⟩))).2.trans hX
    have hfac := one_le_factorization_choose_of_mod_lt hprime hkn hmod
    have hpk : p ≤ g i := by dsimp [g]; omega
    rw [primeWeight, ite_eq_left hpk]
    have hfacr : (1 : ℝ) ≤ (n.choose (g i)).factorization p := by exact_mod_cast hfac
    have hlp : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    nlinarith [hlp]
  calc
    (A : ℝ) * log p = ∑ k ∈ T, log (p : ℝ) := by
      simp [T, Finset.card_image_of_injective _ hinj]
    _ ≤ ∑ k ∈ T, primeWeight n k p := Finset.sum_le_sum hbound
    _ ≤ ∑ k ∈ Finset.Icc 1 (2 * X), primeWeight n k p :=
      Finset.sum_le_sum_of_subset_of_nonneg hT fun k _ _ => primeWeight_nonneg n k p hprime

lemma goodPrime_sum_le_log (n X A k : ℕ) :
    ∑ p ∈ goodPrimes n X A, primeWeight n k p ≤ log (smallPrimePart n k : ℝ) := by
  classical
  rw [log_smallPrimePart]
  have heq : ∑ p ∈ goodPrimes n X A, primeWeight n k p =
      ∑ p ∈ (goodPrimes n X A).filter (fun p => p ≤ k),
        ((n.choose k).factorization p : ℝ) * log p := by
    simp [primeWeight, Finset.sum_filter]
  rw [heq]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpg, hpk⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpk, Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hpg).1⟩
  · intro p hp _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le))

/-- A finite lower bound on the average small-prime logarithm. -/
theorem averaged_smallPrimePart_lower (n X A : ℕ) (hn : 0 < n) (hX : 2 * X ≤ n) :
    (A : ℝ) * (Chebyshev.theta X - A * log (n + A : ℕ)) ≤
      ∑ k ∈ Finset.Icc 1 (2 * X), log (smallPrimePart n k : ℝ) := by
  calc
    (A : ℝ) * (Chebyshev.theta X - A * log (n + A : ℕ)) ≤
        A * ∑ p ∈ goodPrimes n X A, log (p : ℝ) :=
      mul_le_mul_of_nonneg_left (goodPrimeWeight_ge n X A hn) (Nat.cast_nonneg A)
    _ = ∑ p ∈ goodPrimes n X A, (A : ℝ) * log p := by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ goodPrimes n X A, ∑ k ∈ Finset.Icc 1 (2 * X), primeWeight n k p :=
      Finset.sum_le_sum fun p hp => goodPrime_window_weight hX hp
    _ = ∑ k ∈ Finset.Icc 1 (2 * X), ∑ p ∈ goodPrimes n X A, primeWeight n k p := Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.Icc 1 (2 * X), log (smallPrimePart n k : ℝ) :=
      Finset.sum_le_sum fun k _ => goodPrime_sum_le_log n X A k

end Erdos684
end

-- Module: Analytic
section
/-!
# Elementary analytic bounds for an upper bound in Erdős problem 684

The estimates use Chebyshev's elementary lower bound for the prime-weighted sum.
No prime number theorem hypothesis is used. The averaging strategy follows
Alexeev, Putterman, Sawhney, Sellke and Valiant, Theorem 2.1:
https://arxiv.org/html/2603.29961v2#S2.
-/

open Filter Real
open scoped Topology


namespace Erdos684

noncomputable def primeCutoff (n : ℕ) : ℕ := Nat.ceil (256 * (log (n : ℝ)) ^ 2)

noncomputable def windowLength (n : ℕ) : ℕ := Nat.ceil (32 * log (n : ℝ))

lemma log_add_div_tendsto_zero (b : ℝ) :
    Tendsto (fun x : ℝ => log (x + b) / x) atTop (𝓝 0) := by
  have h := (Real.tendsto_log_comp_add_sub_log b).div_atTop tendsto_id
  have h' := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  convert h.add h' using 1 <;> simp only [id_eq, add_zero]
  ext x
  ring

lemma sqrt_mul_log_div_tendsto_zero :
    Tendsto (fun x : ℝ => 2 * sqrt x * log x / x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => log x / sqrt x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
  have he : (fun x : ℝ => 2 * sqrt x * log x / x) =ᶠ[atTop]
      (fun x => 2 * (log x / sqrt x)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hs : sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have heq := congrArg (fun z : ℝ => z * log x) (Real.mul_self_sqrt hx.le)
    field_simp [hx.ne', hs]
    nlinarith
  simpa using (h.const_mul 2).congr' he.symm

/-- A weak eventual lower bound for the prime-weighted sum follows from Chebyshev. -/
lemma eventually_theta_ge_half :
    ∀ᶠ x : ℝ in atTop, x / 2 ≤ Chebyshev.theta x := by
  have hconst : Tendsto (fun x : ℝ => log 2 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have herr : Tendsto (fun x : ℝ => log 2 / x + log (x + 2) / x +
      2 * sqrt x * log x / x) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (hconst.add (log_add_div_tendsto_zero 2)).add sqrt_mul_log_div_tendsto_zero
  have hlogtwo : (1 / 2 : ℝ) < log 2 := by
    have h := Real.lt_log_one_add_of_pos (x := 1) (by norm_num)
    norm_num at h
    linarith
  have hsmall := herr.eventually_lt_const (by linarith : (0 : ℝ) < log 2 - 1 / 2)
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hratio : (log 2 + log (x + 2) + 2 * sqrt x * log x) / x < log 2 - 1 / 2 := by
    simpa only [add_div] using hx
  have hb := (div_lt_iff₀ hx0).mp hratio
  have ht := Chebyshev.theta_ge' hx1
  nlinarith

lemma primeCutoff_tendsto :
    Tendsto (fun n : ℕ => (primeCutoff n : ℝ)) atTop atTop := by
  have hL : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun n : ℕ => 256 * (log (n : ℝ)) ^ 2) atTop atTop := by
    simpa only [pow_two] using
      (hL.atTop_mul_atTop₀ hL).const_mul_atTop (by norm_num : (0 : ℝ) < 256)
  exact tendsto_atTop_mono (fun n => Nat.le_ceil _) hbase

/-- Bounds for the two rounded parameters used by the finite averaging argument. -/
lemma eventually_upper_parameters :
    ∀ᶠ n : ℕ in atTop,
      1 ≤ log (n : ℝ) ∧
      0 < n ∧
      2 * primeCutoff n ≤ n ∧
      windowLength n ≤ n ∧
      32 * log (n : ℝ) ≤ (windowLength n : ℝ) ∧
      (windowLength n : ℝ) ≤ 33 * log (n : ℝ) ∧
      256 * (log (n : ℝ)) ^ 2 ≤ (primeCutoff n : ℝ) ∧
      (primeCutoff n : ℝ) ≤ 257 * (log (n : ℝ)) ^ 2 ∧
      log ((n + windowLength n : ℕ) : ℝ) ≤ 2 * log (n : ℝ) ∧
      (primeCutoff n : ℝ) / 2 ≤ Chebyshev.theta (primeCutoff n) ∧
      (2 * primeCutoff n : ℝ) ≤ 514 * (log (n : ℝ)) ^ 2 := by
  have hL : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ => (log (n : ℝ)) ^ 2 / n) atTop (𝓝 0) :=
    Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hone : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hxr : Tendsto (fun n : ℕ => 2 * (256 * (log (n : ℝ)) ^ 2 + 1) / n)
      atTop (𝓝 0) := by
    convert ((hratio.const_mul 512).add (hone.const_mul 2)) using 1
    · ext n; ring
    · norm_num
  have hlr : Tendsto (fun n : ℕ => log (n : ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have har : Tendsto (fun n : ℕ => 33 * log (n : ℝ) / n) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using hlr.const_mul 33
  have hxsmall := hxr.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  have hasmall := har.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  have htheta := primeCutoff_tendsto.eventually eventually_theta_ge_half
  filter_upwards [hL.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℕ),
    hxsmall, hasmall, htheta] with n hL1 hn0 hxs has ht
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hL0 : 0 ≤ log (n : ℝ) := by linarith
  have hLsq : 1 ≤ (log (n : ℝ)) ^ 2 := by nlinarith
  have hAlower : 32 * log (n : ℝ) ≤ (windowLength n : ℝ) := Nat.le_ceil _
  have hAceil : (windowLength n : ℝ) < 32 * log (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hAupper : (windowLength n : ℝ) ≤ 33 * log (n : ℝ) := by linarith
  have hXlower : 256 * (log (n : ℝ)) ^ 2 ≤ (primeCutoff n : ℝ) := Nat.le_ceil _
  have hXceil : (primeCutoff n : ℝ) < 256 * (log (n : ℝ)) ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hXupper : (primeCutoff n : ℝ) ≤ 257 * (log (n : ℝ)) ^ 2 := by linarith
  have hxlarge := (div_lt_iff₀ hnpos).mp hxs
  have halarge := (div_lt_iff₀ hnpos).mp has
  have h2X : 2 * primeCutoff n ≤ n := by
    have h : (2 : ℝ) * primeCutoff n ≤ n := by linarith
    exact_mod_cast h
  have hAn : windowLength n ≤ n := by
    have h : (windowLength n : ℝ) ≤ n := by linarith
    exact_mod_cast h
  have hsumpos : (0 : ℝ) < ((n + windowLength n : ℕ) : ℝ) := by positivity
  have hsum : ((n + windowLength n : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + windowLength n ≤ 2 * n)
  have hlogsum := Real.log_le_log hsumpos hsum
  rw [Real.log_mul (by norm_num) hnpos.ne'] at hlogsum
  have hlogtwo := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
  have hlogbound : log ((n + windowLength n : ℕ) : ℝ) ≤ 2 * log (n : ℝ) := by linarith
  refine ⟨hL1, hn0, h2X, hAn, hAlower, hAupper, hXlower, hXupper, hlogbound, ht, ?_⟩
  nlinarith

/-- The explicit constants leave a positive margin in the finite averaging inequality. -/
lemma eventually_averaging_gap :
    ∀ᶠ n : ℕ in atTop,
      4 * (primeCutoff n : ℝ) * log n <
        (windowLength n : ℝ) * (Chebyshev.theta (primeCutoff n) -
          (windowLength n : ℝ) * log ((n + windowLength n : ℕ) : ℝ)) := by
  filter_upwards [eventually_upper_parameters] with n hn
  obtain ⟨hL, _, _, _, ha, hau, hx, hxu, hb, ht, _⟩ := hn
  have hL0 : 0 ≤ log (n : ℝ) := by linarith
  have ha0 : (0 : ℝ) ≤ windowLength n := Nat.cast_nonneg _
  have hab := mul_le_mul_of_nonneg_left hb ha0
  have hab' := mul_le_mul_of_nonneg_right hau (show 0 ≤ 2 * log (n : ℝ) by positivity)
  have hbudget : 62 * (log (n : ℝ)) ^ 2 ≤
      Chebyshev.theta (primeCutoff n) -
        (windowLength n : ℝ) * log ((n + windowLength n : ℕ) : ℝ) := by
    nlinarith
  have hprod := mul_le_mul ha hbudget (by positivity) ha0
  have hXprod := mul_le_mul_of_nonneg_right hxu (show 0 ≤ 4 * log (n : ℝ) by positivity)
  have hcube : 0 < (log (n : ℝ)) ^ 3 := pow_pos (by linarith) _
  nlinarith

end Erdos684
end

-- Module: Solution
section
/-!
# A verified quadratic-logarithmic upper bound for Erdős problem 684

The mathematical argument is adapted from APSSV26, Section 2. The explicit
constant here is weaker, allowing a Mathlib-only proof with Chebyshev estimates.
-/


open Filter Real Finset
open scoped Topology

namespace Erdos684

/-- The known quadratic-logarithmic bound, with the explicit nonoptimal constant `514`. -/
theorem upper_bound :
    ∀ᶠ n : ℕ in atTop, ∃ k ≤ n,
      (k : ℝ) ≤ 514 * (log (n : ℝ)) ^ 2 ∧ n ^ 2 < smallPrimePart n k := by
  filter_upwards [eventually_upper_parameters, eventually_averaging_gap] with n hn hgap
  obtain ⟨_, hn0, hXn, _, _, _, _, _, _, _, hXlog⟩ := hn
  have hfinite := averaged_smallPrimePart_lower n (primeCutoff n) (windowLength n) hn0 hXn
  have hex : ∃ k ∈ Finset.Icc 1 (2 * primeCutoff n), n ^ 2 < smallPrimePart n k := by
    by_contra h
    push Not at h
    have hterm : ∀ k ∈ Finset.Icc 1 (2 * primeCutoff n),
        log (smallPrimePart n k : ℝ) ≤ 2 * log (n : ℝ) := by
      intro k hk
      have hu : smallPrimePart n k ≤ n ^ 2 := by
        have ht := h k hk
        omega
      have hr : (smallPrimePart n k : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hu
      have hl := Real.log_le_log (Nat.cast_pos.mpr (smallPrimePart_pos n k)) hr
      simpa only [Real.log_pow, Nat.cast_ofNat] using hl
    have hs := Finset.sum_le_sum hterm
    have hc : (∑ k ∈ Finset.Icc 1 (2 * primeCutoff n), 2 * log (n : ℝ)) =
        4 * (primeCutoff n : ℝ) * log n := by
      simp
      ring
    rw [hc] at hs
    linarith
  obtain ⟨k, hk, hku⟩ := hex
  have hkX := (Finset.mem_Icc.mp hk).2
  refine ⟨k, hkX.trans hXn, ?_, hku⟩
  have hkr : (k : ℝ) ≤ 2 * (primeCutoff n : ℝ) := by exact_mod_cast hkX
  exact hkr.trans hXlog

/-- There is an absolute quadratic-logarithmic bound on an index with large small-prime part. -/
theorem exists_upper_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ k ≤ n,
      (k : ℝ) ≤ C * (log (n : ℝ)) ^ 2 ∧ n ^ 2 < smallPrimePart n k := by
  exact ⟨514, by norm_num, upper_bound⟩

end Erdos684
end

theorem Conjectures.Erdos.P684 : (
open Filter Real in
let smallPrimePart (n k : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE k, p ^ ((n.choose k).factorization p);
(∀ᶠ n : ℕ in atTop, ∃ k ≤ n,
  (k : ℝ) ≤ 514 * (log (n : ℝ)) ^ 2 ∧ n ^ 2 < smallPrimePart n k) ∧
(∃ᶠ n : ℕ in atTop, 1 < n ∧
  ∀ k : ℕ, (k : ℝ) ≤ log (n : ℝ) / 8 → smallPrimePart n k = 1)
) := by
  exact ⟨Erdos684.upper_bound, Erdos684.frequently_smallPrimePart_eq_one⟩
