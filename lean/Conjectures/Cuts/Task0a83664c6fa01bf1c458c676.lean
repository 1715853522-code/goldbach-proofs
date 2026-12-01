import Mathlib
import Main
import Conjectures.Goldbach.WindowOneEighteenth
import Conjectures.Cuts.Taskdd261e94b6e5103ded88278b

namespace Task0a83664c

open Finset Real Complex MeasureTheory Set Filter AddCircle
open ArithmeticFunction
open GoldbachDensity GoldbachDensityProgression GoldbachDensityCircle WindowL2
open ErdosStraus.PrimeEstimates.Mertens ErdosStraus.RoughEstimates ErdosStraus.BrunHooley

noncomputable section

open scoped BigOperators Classical Topology Interval ENNReal ComplexConjugate

/-! ### Section 1: Elementary arithmetic, divisor, totient, and Mertens helpers -/

private lemma iter5_sqrt_pow_le (X : ℕ) :
    X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 32 ≤ X := by
  have h1 : X.sqrt ^ 2 ≤ X := by simpa [pow_two] using Nat.sqrt_le X
  have h2 : X.sqrt.sqrt ^ 2 ≤ X.sqrt := by simpa [pow_two] using Nat.sqrt_le X.sqrt
  have h3 : X.sqrt.sqrt.sqrt ^ 2 ≤ X.sqrt.sqrt := by
    simpa [pow_two] using Nat.sqrt_le X.sqrt.sqrt
  have h4 : X.sqrt.sqrt.sqrt.sqrt ^ 2 ≤ X.sqrt.sqrt.sqrt := by
    simpa [pow_two] using Nat.sqrt_le X.sqrt.sqrt.sqrt
  have h5 : X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 2 ≤ X.sqrt.sqrt.sqrt.sqrt := by
    simpa [pow_two] using Nat.sqrt_le X.sqrt.sqrt.sqrt.sqrt
  have p4 : X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 4 ≤ X.sqrt.sqrt.sqrt := by
    calc X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 4 = (X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 2) ^ 2 := by ring
      _ ≤ X.sqrt.sqrt.sqrt.sqrt ^ 2 := Nat.pow_le_pow_left h5 2
      _ ≤ X.sqrt.sqrt.sqrt := h4
  have p8 : X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 8 ≤ X.sqrt.sqrt := by
    calc X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 8 = (X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 4) ^ 2 := by ring
      _ ≤ X.sqrt.sqrt.sqrt ^ 2 := Nat.pow_le_pow_left p4 2
      _ ≤ X.sqrt.sqrt := h3
  have p16 : X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 16 ≤ X.sqrt := by
    calc X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 16 = (X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 8) ^ 2 := by ring
      _ ≤ X.sqrt.sqrt ^ 2 := Nat.pow_le_pow_left p8 2
      _ ≤ X.sqrt := h2
  calc X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 32 = (X.sqrt.sqrt.sqrt.sqrt.sqrt ^ 16) ^ 2 := by ring
    _ ≤ X.sqrt ^ 2 := Nat.pow_le_pow_left p16 2
    _ ≤ X := h1

private lemma le_iter5_sqrt_of_pow_le {a X : ℕ} (h : a ^ 32 ≤ X) :
    a ≤ X.sqrt.sqrt.sqrt.sqrt.sqrt := by
  have h1 : a ^ 16 ≤ X.sqrt := Nat.le_sqrt.mpr (by
    calc a ^ 16 * a ^ 16 = a ^ 32 := by ring
      _ ≤ X := h)
  have h2 : a ^ 8 ≤ X.sqrt.sqrt := Nat.le_sqrt.mpr (by
    calc a ^ 8 * a ^ 8 = a ^ 16 := by ring
      _ ≤ X.sqrt := h1)
  have h3 : a ^ 4 ≤ X.sqrt.sqrt.sqrt := Nat.le_sqrt.mpr (by
    calc a ^ 4 * a ^ 4 = a ^ 8 := by ring
      _ ≤ X.sqrt.sqrt := h2)
  have h4 : a ^ 2 ≤ X.sqrt.sqrt.sqrt.sqrt := Nat.le_sqrt.mpr (by
    calc a ^ 2 * a ^ 2 = a ^ 4 := by ring
      _ ≤ X.sqrt.sqrt.sqrt := h3)
  exact Nat.le_sqrt.mpr (by
    calc a * a = a ^ 2 := by ring
      _ ≤ X.sqrt.sqrt.sqrt.sqrt := h4)

private lemma lt_iter5_sqrt_succ_pow (X : ℕ) :
    X < (X.sqrt.sqrt.sqrt.sqrt.sqrt + 1) ^ 32 := by
  have h1 : X < (X.sqrt + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt X
  have h2 : X.sqrt < (X.sqrt.sqrt + 1) ^ 2 := by simpa [pow_two] using Nat.lt_succ_sqrt X.sqrt
  have h3 : X.sqrt.sqrt < (X.sqrt.sqrt.sqrt + 1) ^ 2 := by
    simpa [pow_two] using Nat.lt_succ_sqrt X.sqrt.sqrt
  have h4 : X.sqrt.sqrt.sqrt < (X.sqrt.sqrt.sqrt.sqrt + 1) ^ 2 := by
    simpa [pow_two] using Nat.lt_succ_sqrt X.sqrt.sqrt.sqrt
  have h5 : X.sqrt.sqrt.sqrt.sqrt < (X.sqrt.sqrt.sqrt.sqrt.sqrt + 1) ^ 2 := by
    simpa [pow_two] using Nat.lt_succ_sqrt X.sqrt.sqrt.sqrt.sqrt
  have p4 : X.sqrt.sqrt.sqrt + 1 ≤ (X.sqrt.sqrt.sqrt.sqrt.sqrt + 1) ^ 4 := by
    have : X.sqrt.sqrt.sqrt.sqrt + 1 ≤ (X.sqrt.sqrt.sqrt.sqrt.sqrt + 1) ^ 2 := h5
    calc X.sqrt.sqrt.sqrt + 1 ≤ (X.sqrt.sqrt.sqrt.sqrt + 1) ^ 2 := h4
      _ ≤ ((X.sqrt.sqrt.sqrt.sqrt.sqrt + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left this 2
      _ = (X.sqrt.sqrt.sqrt.sqrt.sqrt + 1) ^ 4 := by ring
  have p8 : X.sqrt.sqrt + 1 ≤ (X.sqrt.sqrt.sqrt.sqrt.sqrt + 1) ^ 8 := by
    calc X.sqrt.sqrt + 1 ≤ (X.sqrt.sqrt.sqrt + 1) ^ 2 := h3
      _ ≤ ((X.sqrt.sqrt.sqrt.sqrt.sqrt + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left p4 2
      _ = (X.sqrt.sqrt.sqrt.sqrt.sqrt + 1) ^ 8 := by ring
  have p16 : X.sqrt + 1 ≤ (X.sqrt.sqrt.sqrt.sqrt.sqrt + 1) ^ 16 := by
    calc X.sqrt + 1 ≤ (X.sqrt.sqrt + 1) ^ 2 := h2
      _ ≤ ((X.sqrt.sqrt.sqrt.sqrt.sqrt + 1) ^ 8) ^ 2 := Nat.pow_le_pow_left p8 2
      _ = (X.sqrt.sqrt.sqrt.sqrt.sqrt + 1) ^ 16 := by ring
  calc X < (X.sqrt + 1) ^ 2 := h1
    _ ≤ ((X.sqrt.sqrt.sqrt.sqrt.sqrt + 1) ^ 16) ^ 2 := Nat.pow_le_pow_left p16 2
    _ = (X.sqrt.sqrt.sqrt.sqrt.sqrt + 1) ^ 32 := by ring

private lemma iter5_sqrt_log_bounds {X : ℕ} (hX : 2 ^ 32 ≤ X) :
    let z := X.sqrt.sqrt.sqrt.sqrt.sqrt
    Real.log (X : ℝ) / 64 ≤ Real.log (z : ℝ) ∧ Real.log (z : ℝ) ≤ Real.log (X : ℝ) / 32 := by
  intro z
  have hz2 : 2 ≤ z := le_iter5_sqrt_of_pow_le hX
  have hz32 : z ^ 32 ≤ X := iter5_sqrt_pow_le X
  have hzlt : X < (z + 1) ^ 32 := lt_iter5_sqrt_succ_pow X
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hz2R : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  constructor
  · have hle : (X : ℝ) ≤ (z : ℝ) ^ 64 := by
      have h1 : (z + 1 : ℕ) ≤ z ^ 2 := by nlinarith only [hz2]
      have h2 : X ≤ (z ^ 2) ^ 32 := (le_of_lt hzlt).trans (Nat.pow_le_pow_left h1 32)
      have h3 : X ≤ z ^ 64 := by simpa only [← pow_mul] using h2
      exact_mod_cast h3
    have hlog := Real.log_le_log hXpos hle
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog]
  · have hle : (z : ℝ) ^ 32 ≤ (X : ℝ) := by exact_mod_cast hz32
    have hlog := Real.log_le_log (pow_pos hzpos 32) hle
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog]

private lemma totient_lcm_mul_gcd (d q : ℕ) :
    (Nat.lcm d q).totient * (Nat.gcd d q).totient = d.totient * q.totient := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hlcm0 : Nat.lcm d q ≠ 0 := Nat.lcm_ne_zero hd hq
  have hgcd0 : Nat.gcd d q ≠ 0 := Nat.gcd_ne_zero_left hd
  have hmul : Nat.lcm d q * Nat.gcd d q = d * q := Nat.lcm_mul_gcd d q
  have hpf_lcm : (Nat.lcm d q).primeFactors = d.primeFactors ∪ q.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq, hlcm0, hd, hq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdiv⟩
      have hmuld : p ∣ d * q := hdiv.trans (Nat.lcm_dvd (dvd_mul_right d q) (dvd_mul_left q d))
      rcases hp.dvd_mul.mp hmuld with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
      · exact ⟨hp, h.trans (Nat.dvd_lcm_left d q)⟩
      · exact ⟨hp, h.trans (Nat.dvd_lcm_right d q)⟩
  have hpf_gcd : (Nat.gcd d q).primeFactors = d.primeFactors ∩ q.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_inter, ne_eq, hgcd0, hd, hq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdiv⟩
      exact ⟨⟨hp, hdiv.trans (Nat.gcd_dvd_left d q)⟩, ⟨hp, hdiv.trans (Nat.gcd_dvd_right d q)⟩⟩
    · rintro ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hp, Nat.dvd_gcd h1 h2⟩
  have hform : ∀ n : ℕ, n ≠ 0 →
      (n.totient : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
    intro n hn
    have h := congrArg (fun k : ℕ => (k : ℚ)) (Nat.totient_mul_prod_primeFactors n)
    push_cast at h
    have hprod_ne : (∏ p ∈ n.primeFactors, (p : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp =>
        by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hsub : ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℚ) =
        (∏ p ∈ n.primeFactors, (p : ℚ)) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      rw [Nat.cast_sub hp1, Nat.cast_one]
      field_simp
    apply mul_right_cancel₀ hprod_ne
    calc (n.totient : ℚ) * ∏ p ∈ n.primeFactors, (p : ℚ)
        = (n : ℚ) * ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℚ) := h
      _ = (n : ℚ) * ((∏ p ∈ n.primeFactors, (p : ℚ)) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹)) := by
          rw [hsub]
      _ = ((n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹)) * ∏ p ∈ n.primeFactors, (p : ℚ) := by
          ring
  have hqeq : ((Nat.lcm d q).totient * (Nat.gcd d q).totient : ℚ) =
      (d.totient * q.totient : ℚ) := by
    rw [hform (Nat.lcm d q) hlcm0, hform (Nat.gcd d q) hgcd0, hform d hd, hform q hq,
      hpf_lcm, hpf_gcd]
    have hprod := Finset.prod_union_inter (s₁ := d.primeFactors) (s₂ := q.primeFactors)
      (f := fun p : ℕ => (1 : ℚ) - (p : ℚ)⁻¹)
    have hmulQ : ((Nat.lcm d q : ℚ) * (Nat.gcd d q : ℚ)) = (d : ℚ) * (q : ℚ) := by
      exact_mod_cast hmul
    calc ((Nat.lcm d q : ℚ) * ∏ p ∈ d.primeFactors ∪ q.primeFactors, (1 - (p : ℚ)⁻¹)) *
            ((Nat.gcd d q : ℚ) * ∏ p ∈ d.primeFactors ∩ q.primeFactors, (1 - (p : ℚ)⁻¹))
        = ((Nat.lcm d q : ℚ) * (Nat.gcd d q : ℚ)) *
            ((∏ p ∈ d.primeFactors ∪ q.primeFactors, (1 - (p : ℚ)⁻¹)) *
             (∏ p ∈ d.primeFactors ∩ q.primeFactors, (1 - (p : ℚ)⁻¹))) := by ring
      _ = ((d : ℚ) * (q : ℚ)) *
            ((∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹)) *
             (∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹))) := by rw [hmulQ, hprod]
      _ = ((d : ℚ) * ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹)) *
            ((q : ℚ) * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹)) := by ring
  exact_mod_cast hqeq

private lemma totient_lcm_div_le (d q : ℕ) (hd : 0 < d) :
    ((Nat.lcm d q).totient : ℝ) / (d.totient : ℝ) ≤ (q : ℝ) := by
  have hdφ : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  have hgφ : (1 : ℝ) ≤ ((Nat.gcd d q).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left q hd)
  have hmul : ((Nat.lcm d q).totient : ℝ) * ((Nat.gcd d q).totient : ℝ) =
      (d.totient : ℝ) * (q.totient : ℝ) := by exact_mod_cast totient_lcm_mul_gcd d q
  have hqle : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  rw [div_le_iff₀ hdφ]
  have h1 : ((Nat.lcm d q).totient : ℝ) ≤ ((Nat.lcm d q).totient : ℝ) * ((Nat.gcd d q).totient : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hgφ
  have h2 : (d.totient : ℝ) * (q.totient : ℝ) ≤ (q : ℝ) * (d.totient : ℝ) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hqle hdφ.le
  linarith only [h1, hmul, h2]

private lemma divisor_card_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ η := by
  let P0 : ℕ := ⌈Real.exp (1 / η)⌉₊ + 2
  have hP0_pos : 0 < P0 := by omega
  let S0 : Finset ℕ := primesUpTo P0
  let B : ℝ := ∏ p ∈ S0, (2 / (η * Real.log 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBpos : 0 < B := Finset.prod_pos fun _ _ => by positivity
  refine ⟨max B 1, by positivity, fun m hm => ?_⟩
  have hm_ne : m ≠ 0 := hm.ne'
  have hcard : m.divisors.card = ∏ p ∈ m.primeFactors, (m.factorization p + 1) :=
    Nat.card_divisors hm_ne
  have hm_eq : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
    have h := (Nat.prod_factorization_pow_eq_self hm_ne).symm
    change m = ∏ p ∈ m.factorization.support, p ^ (m.factorization p) at h
    rwa [Nat.support_factorization] at h
  have hprod_rpow : ∀ (t : Finset ℕ) (f : ℕ → ℝ), (∀ p ∈ t, 0 ≤ f p) →
      (∏ p ∈ t, f p) ^ η = ∏ p ∈ t, (f p) ^ η := by
    intro t f hf
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a t))
          (Finset.prod_nonneg fun p hp => hf p (Finset.mem_insert_of_mem hp)),
        ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))]
  have hm_rpow : (m : ℝ) ^ η = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) ^ η := by
    conv_lhs => rw [hm_eq]
    rw [Nat.cast_prod, hprod_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow]
  have hfactor : ∀ p ∈ m.primeFactors,
      ((m.factorization p + 1 : ℕ) : ℝ) ≤
        (if p ∈ S0 then 2 / (η * Real.log 2) else 1) * ((p : ℝ) ^ (m.factorization p)) ^ η := by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith only [hp2]
    set k := m.factorization p
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hrpow : ((p : ℝ) ^ k) ^ η = Real.exp (η * (k : ℝ) * Real.log (p : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, Real.rpow_def_of_pos hp0]
      congr 1; ring
    rw [hrpow]
    split_ifs with hpS
    · have hexp : η * (k : ℝ) * Real.log (p : ℝ) ≤ Real.exp (η * (k : ℝ) * Real.log (p : ℝ)) := by
        linarith only [Real.add_one_le_exp (η * (k : ℝ) * Real.log (p : ℝ))]
      have hlp : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
      have hlow : (η * Real.log 2) * (k : ℝ) ≤ Real.exp (η * (k : ℝ) * Real.log (p : ℝ)) := by
        calc (η * Real.log 2) * (k : ℝ) ≤ (η * Real.log (p : ℝ)) * (k : ℝ) := by gcongr
          _ = η * (k : ℝ) * Real.log (p : ℝ) := by ring
          _ ≤ Real.exp (η * (k : ℝ) * Real.log (p : ℝ)) := hexp
      have hdiv : (k : ℝ) ≤ (1 / (η * Real.log 2)) * Real.exp (η * (k : ℝ) * Real.log (p : ℝ)) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith only [hlow]
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith only [hkR]
      calc ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := h1
        _ ≤ 2 * ((1 / (η * Real.log 2)) * Real.exp (η * (k : ℝ) * Real.log (p : ℝ))) := by linarith only [hdiv]
        _ = (2 / (η * Real.log 2)) * Real.exp (η * (k : ℝ) * Real.log (p : ℝ)) := by ring
    · rw [one_mul]
      have hpgt : P0 < p := by
        by_contra hle
        exact hpS (mem_primesUpTo.mpr ⟨hpP, by omega⟩)
      have hexp_le : Real.exp (1 / η) ≤ (p : ℝ) := by
        have h1 : Real.exp (1 / η) ≤ (⌈Real.exp (1 / η)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈Real.exp (1 / η)⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp (1 / η)⌉₊ ≤ p)
        exact h1.trans h2
      have hlogp : 1 / η ≤ Real.log (p : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos _) hexp_le
        rwa [Real.log_exp] at h
      have hmul : (k : ℝ) ≤ η * (k : ℝ) * Real.log (p : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hlogp (by positivity : 0 ≤ η * (k : ℝ))
        have heq : η * (k : ℝ) * (1 / η) = (k : ℝ) := by field_simp [hη.ne']
        linarith only [h, heq]
      have hadd := Real.add_one_le_exp (η * (k : ℝ) * Real.log (p : ℝ))
      push_cast
      linarith only [hmul, hadd]
  have hprod_le : (m.divisors.card : ℝ) ≤
      (∏ p ∈ m.primeFactors, if p ∈ S0 then 2 / (η * Real.log 2) else 1) * (m : ℝ) ^ η := by
    rw [hcard, Nat.cast_prod, hm_rpow, ← Finset.prod_mul_distrib]
    exact fareyProdLe (fun _ _ => by positivity) hfactor
  have hS_bound : (∏ p ∈ m.primeFactors, if p ∈ S0 then 2 / (η * Real.log 2) else 1) ≤ max B 1 := by
    have hsplit : (∏ p ∈ m.primeFactors, if p ∈ S0 then 2 / (η * Real.log 2) else 1) =
        ∏ p ∈ m.primeFactors ∩ S0, (2 / (η * Real.log 2)) := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext p; simp [Finset.mem_inter, Finset.mem_filter]
    rw [hsplit]
    by_cases hge : 1 ≤ 2 / (η * Real.log 2)
    · have hle : ∏ p ∈ m.primeFactors ∩ S0, (2 / (η * Real.log 2)) ≤ B :=
        Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
          (fun _ _ => by positivity) (fun _ _ _ => hge)
      exact hle.trans (le_max_left B 1)
    · push Not at hge
      have hle : ∏ p ∈ m.primeFactors ∩ S0, (2 / (η * Real.log 2)) ≤ 1 :=
        fareyProdOne (fun _ _ => by positivity) (fun _ _ => hge.le)
      exact hle.trans (le_max_right B 1)
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hS_bound (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma sum_inv_totient_le {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (X : ℝ), 1 ≤ X → (D : ℝ) ≤ X →
      (∑ m ∈ Finset.Icc 1 D, (m.totient : ℝ)⁻¹) ≤ C * X ^ η := by
  let e := η / 2
  have he : 0 < e := half_pos hη
  obtain ⟨C, hC, htot⟩ := totient_ratio_bound he
  let w := fun q : ℕ => (q : ℝ) ^ (-1 - e)
  have hw : Summable w := Real.summable_nat_rpow.mpr (by linarith only [he])
  have hw0 (q : ℕ) : 0 ≤ w q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have htsum : 0 ≤ ∑' q, w q := tsum_nonneg hw0
  refine ⟨C * ((∑' q, w q) + 1), by positivity, fun D X hX hDX => ?_⟩
  have hX0 : 0 < X := by linarith only [hX]
  have hb : ∀ q ∈ Finset.Icc 1 D, (q.totient : ℝ)⁻¹ ≤ (C * X ^ η) * w q := by
    intro q hq
    have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
    have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
    have hqX : (q : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans hDX
    have hφ := htot q hq0
    have hd : (q.totient : ℝ)⁻¹ ≤ C * (q : ℝ) ^ e / q := by
      rw [le_div_iff₀ hqr]
      simpa only [div_eq_mul_inv, mul_comm (q : ℝ)] using hφ
    have hi : C * (q : ℝ) ^ e / q = C * (q : ℝ) ^ η * w q := by
      dsimp [w]
      rw [mul_assoc, ← Real.rpow_add hqr, mul_div_assoc, ← Real.rpow_sub_one hqr.ne']
      congr 2; dsimp [e]; ring
    rw [hi] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hqr.le hqX hη.le) hC.le) (hw0 q))
  calc ∑ m ∈ Finset.Icc 1 D, (m.totient : ℝ)⁻¹
      ≤ ∑ m ∈ Finset.Icc 1 D, (C * X ^ η) * w m := Finset.sum_le_sum hb
    _ = (C * X ^ η) * ∑ m ∈ Finset.Icc 1 D, w m := (Finset.mul_sum ..).symm
    _ ≤ (C * X ^ η) * ((∑' m, w m) + 1) :=
        mul_le_mul_of_nonneg_left ((hw.sum_le_tsum _ (fun i _ => hw0 i)).trans (by linarith)) (by positivity)
    _ = C * ((∑' m, w m) + 1) * X ^ η := by ring

private lemma mertens_interval_recip_le {C : ℝ} (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ C / Real.log x)
    {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    (∑ p ∈ (primesUpTo ⌊v⌋₊).filter (fun p => ⌊u⌋₊ < p), 1 / (p : ℝ)) ≤
      Real.log (Real.log v / Real.log u) + 2 * C / Real.log u := by
  have hu0 : 0 < u := by linarith only [hu]
  have hv2 : 2 ≤ v := hu.trans huv
  have hlu : 0 < Real.log u := Real.log_pos (by linarith only [hu])
  have hlv : 0 < Real.log v := Real.log_pos (by linarith only [hv2])
  have hlcmp : Real.log u ≤ Real.log v := Real.log_le_log hu0 huv
  have hsub : (primesUpTo ⌊v⌋₊).filter (fun p => ⌊u⌋₊ < p) =
      primesUpTo ⌊v⌋₊ \ primesUpTo ⌊u⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_primesUpTo]
    constructor
    · rintro ⟨⟨hp, hpv⟩, hpu⟩; exact ⟨⟨hp, hpv⟩, fun h => by omega⟩
    · rintro ⟨⟨hp, hpv⟩, hnot⟩
      refine ⟨⟨hp, hpv⟩, ?_⟩
      by_contra hle; exact hnot ⟨hp, by omega⟩
  have hincl : primesUpTo ⌊u⌋₊ ⊆ primesUpTo ⌊v⌋₊ := by
    intro p hp
    rw [mem_primesUpTo] at hp ⊢
    exact ⟨hp.1, hp.2.trans (Nat.floor_mono huv)⟩
  rw [hsub]
  have hdiff : (∑ p ∈ primesUpTo ⌊v⌋₊ \ primesUpTo ⌊u⌋₊, 1 / (p : ℝ)) =
      primeReciprocalSum ⌊v⌋₊ - primeReciprocalSum ⌊u⌋₊ := by
    unfold primeReciprocalSum
    exact Finset.sum_sdiff_eq_sub hincl
  rw [hdiff]
  have hm1 := abs_le.mp (hM u hu)
  have hm2 := abs_le.mp (hM v hv2)
  have hCdiv : C / Real.log v ≤ C / Real.log u := div_le_div_of_nonneg_left hC.le hlu hlcmp
  rw [Real.log_div hlv.ne' hlu.ne']
  have h2C : 2 * C / Real.log u = C / Real.log u + C / Real.log u := by ring
  linarith only [hm1.1, hm2.2, hCdiv, h2C]

private lemma mertens_prod_inv_sub_two_le {C : ℝ} (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ C / Real.log x)
    {u v : ℝ} (hu : 10 ≤ u) (huv : u ≤ v) :
    ∏ p ∈ (primesUpTo ⌊v⌋₊).filter (fun p => ⌊u⌋₊ < p), (1 - 1 / ((p : ℝ) - 2))⁻¹ ≤
      (Real.log v / Real.log u) * Real.exp (2 * C / Real.log u + 10 / u) := by
  let S := (primesUpTo ⌊v⌋₊).filter (fun p => ⌊u⌋₊ < p)
  have hu2 : 2 ≤ u := by linarith only [hu]
  have hlu : 0 < Real.log u := Real.log_pos (by linarith only [hu])
  have hlv : 0 < Real.log v := Real.log_pos (by linarith only [hu, huv])
  have hp_ge : ∀ p ∈ S, u < (p : ℝ) ∧ (10 : ℝ) < (p : ℝ) := by
    intro p hp
    have hgt : ⌊u⌋₊ < p := (Finset.mem_filter.mp hp).2
    have h1 : u < (⌊u⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one u
    have h2 : (⌊u⌋₊ + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt
    exact ⟨by linarith only [h1, h2], by linarith only [hu, h1, h2]⟩
  have hterm_pos : ∀ p ∈ S, 0 < (1 - 1 / ((p : ℝ) - 2))⁻¹ := by
    intro p hp
    have hp10 := (hp_ge p hp).2
    have hsub : 0 < 1 - 1 / ((p : ℝ) - 2) := by
      rw [sub_pos, div_lt_one (by linarith only [hp10])]; linarith only [hp10]
    exact inv_pos.mpr hsub
  have hterm_le : ∀ p ∈ S, (1 - 1 / ((p : ℝ) - 2))⁻¹ ≤
      Real.exp (1 / (p : ℝ) + 5 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hp10 := (hp_ge p hp).2
    have hp0 : (0 : ℝ) < p := by linarith only [hp10]
    have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith only [hp10]
    have hp3 : (0 : ℝ) < (p : ℝ) - 3 := by linarith only [hp10]
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp10]
    have hid : (1 - 1 / ((p : ℝ) - 2))⁻¹ = 1 + 1 / ((p : ℝ) - 3) := by
      have hsub : 1 - 1 / ((p : ℝ) - 2) = ((p : ℝ) - 3) / ((p : ℝ) - 2) := by
        field_simp [hp2.ne']; ring
      rw [hsub, inv_div]
      field_simp [hp3.ne']; ring
    rw [hid]
    have hdiff : 1 / ((p : ℝ) - 3) ≤ 1 / (p : ℝ) + 5 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [div_add_div _ _ hp0.ne' (mul_ne_zero hp0.ne' hp1.ne'), div_le_div_iff₀ hp3 (by positivity)]
      nlinarith only [hp10]
    calc 1 + 1 / ((p : ℝ) - 3)
        ≤ 1 + (1 / (p : ℝ) + 5 / ((p : ℝ) * ((p : ℝ) - 1))) := by linarith only [hdiff]
      _ ≤ Real.exp (1 / (p : ℝ) + 5 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          linarith only [Real.add_one_le_exp (1 / (p : ℝ) + 5 / ((p : ℝ) * ((p : ℝ) - 1)))]
  have htelesc : (∑ p ∈ S, 5 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 10 / u := by
    have hsub_Icc : S ⊆ Finset.Icc (⌊u⌋₊ + 1) (⌊v⌋₊) := by
      intro p hp
      have hp1 := (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).2
      have hp2 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_Icc.mpr ⟨by omega, hp1⟩
    have htele : ∀ a b : ℕ, 2 ≤ a →
        (∑ k ∈ Finset.Icc a b, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤ 1 / ((a : ℝ) - 1) := by
      intro a b ha
      have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by linarith only [haR]
      by_cases hab : a ≤ b
      · have hsum_exact : ∀ n : ℕ, a ≤ n →
            (∑ k ∈ Finset.Icc a n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) =
              1 / ((a : ℝ) - 1) - 1 / (n : ℝ) := by
          intro n han
          induction n with
          | zero => omega
          | succ m ihm =>
            rw [Finset.sum_Icc_succ_top han]
            by_cases ham : a ≤ m
            · rw [ihm ham]
              have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
              have hm1 : (m : ℝ) + 1 ≠ 0 := by
                have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                linarith only [this]
              push_cast
              field_simp [hm0, hm1]
              ring
            · have heq : a = m + 1 := by omega
              subst heq
              have hempty : Finset.Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
              rw [hempty, Finset.sum_empty, zero_add]
              have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
              have hm1 : (m : ℝ) + 1 ≠ 0 := by
                have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                linarith only [this]
              push_cast
              field_simp [hm0, hm1]
              ring
        rw [hsum_exact b hab]
        have hb0 : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
        linarith only [hb0]
      · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hempty, Finset.sum_empty]
        exact div_nonneg (by norm_num) ha1.le
    have hfl : 2 ≤ ⌊u⌋₊ + 1 := by
      have : 10 ≤ ⌊u⌋₊ := Nat.le_floor hu
      omega
    have hsum1 : (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 / (⌊u⌋₊ : ℝ) := by
      have h1 : (∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
          ∑ k ∈ Finset.Icc (⌊u⌋₊ + 1) ⌊v⌋₊, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun k hk _ => by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
            have := (Finset.mem_Icc.mp hk).1
            exact_mod_cast (by omega : 2 ≤ k)
          have hden : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith only [hk2]
          exact div_nonneg (by norm_num) hden.le)
      have h2 := htele (⌊u⌋₊ + 1) ⌊v⌋₊ hfl
      have hcast : (((⌊u⌋₊ + 1 : ℕ) : ℝ) - 1) = (⌊u⌋₊ : ℝ) := by push_cast; ring
      rw [hcast] at h2
      exact h1.trans h2
    have hfl_ge : u / 2 ≤ (⌊u⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one u
      linarith only [this, hu]
    have hfl_pos : (0 : ℝ) < (⌊u⌋₊ : ℝ) := by linarith only [hu, hfl_ge]
    calc ∑ p ∈ S, 5 / ((p : ℝ) * ((p : ℝ) - 1))
        = 5 * ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 5 * (1 / (⌊u⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left hsum1 (by norm_num)
      _ ≤ 5 * (1 / (u / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact one_div_le_one_div_of_le (by linarith only [hu]) hfl_ge
      _ = 10 / u := by field_simp; ring
  calc ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 2))⁻¹
      ≤ ∏ p ∈ S, Real.exp (1 / (p : ℝ) + 5 / ((p : ℝ) * ((p : ℝ) - 1))) :=
        fareyProdLe (fun p hp => (hterm_pos p hp).le) hterm_le
    _ = Real.exp (∑ p ∈ S, (1 / (p : ℝ) + 5 / ((p : ℝ) * ((p : ℝ) - 1)))) :=
        (Real.exp_sum ..).symm
    _ = Real.exp ((∑ p ∈ S, 1 / (p : ℝ)) + ∑ p ∈ S, 5 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [Finset.sum_add_distrib]
    _ ≤ Real.exp ((Real.log (Real.log v / Real.log u) + 2 * C / Real.log u) + 10 / u) := by
        apply Real.exp_le_exp.mpr
        exact add_le_add (mertens_interval_recip_le hC hM hu2 huv) htelesc
    _ = Real.exp (Real.log (Real.log v / Real.log u)) * Real.exp (2 * C / Real.log u + 10 / u) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = (Real.log v / Real.log u) * Real.exp (2 * C / Real.log u + 10 / u) := by
        rw [Real.exp_log (div_pos hlv hlu)]

/-! ### Section 2: Part 1 — 4-dimensional upper bound on M(n) -/

private def badRes4 (n p : ℕ) : Finset (ZMod p) :=
  if hp : p = 0 then ∅
  else
    letI : NeZero p := ⟨hp⟩
    ({0, -2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p))

private noncomputable def nu4 (n p : ℕ) : ℝ :=
  ((badRes4 n p).card : ℝ) / (p : ℝ)

private lemma card_badRes4_le_four (n p : ℕ) : (badRes4 n p).card ≤ 4 := by
  unfold badRes4
  split_ifs with hp
  · simp
  · have : NeZero p := ⟨hp⟩
    calc ({0, -2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)).card
        ≤ ({-2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ({(n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({(n : ZMod p) + 2} : Finset (ZMod p)).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp

private lemma hit4_iff_mem_badRes4 (n p m : ℕ) (hp0 : p ≠ 0) (hm : m ≤ n) :
    (p ∣ m ∨ p ∣ m + 2 ∨ p ∣ n - m ∨ p ∣ n - m + 2) ↔ (m : ZMod p) ∈ badRes4 n p := by
  have : NeZero p := ⟨hp0⟩
  have h1 : p ∣ m ↔ (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).symm
  have h2 : p ∣ m + 2 ↔ (m : ZMod p) = -2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_ofNat]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  have h3 : p ∣ n - m ↔ (m : ZMod p) = (n : ZMod p) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hm, sub_eq_zero, eq_comm]
  have h4 : p ∣ n - m + 2 ↔ (m : ZMod p) = (n : ZMod p) + 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hm, Nat.cast_ofNat]
    constructor
    · intro h; linear_combination -h
    · intro h; linear_combination -h
  simp only [badRes4, hp0, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
  exact or_congr h1 (or_congr h2 (or_congr h3 h4))

private lemma card_range_zmod_eq (d : ℕ) [NeZero d] (N : ℕ) (r : ZMod d) :
    ((Finset.range N).filter (fun k : ℕ => (k : ZMod d) = r)).card =
      N / d + if r.val < Nat.mod N d then 1 else 0 := by
  have hd : 0 < d := NeZero.pos d
  let qmax := N / d + if r.val < Nat.mod N d then 1 else 0
  let f : ℕ → ℕ := fun q => q * d + r.val
  have hfinj : Function.Injective f := by
    intro q1 q2 h
    dsimp [f] at h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_right_cancel h)
  have himg : (Finset.range qmax).image f = (Finset.range N).filter (fun k : ℕ => (k : ZMod d) = r) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hdivmod : d * (N / d) + Nat.mod N d = N := Nat.div_add_mod N d
      have hrlt : r.val < d := ZMod.val_lt r
      have hklt : q * d + r.val < N := by
        dsimp [qmax] at hq
        split_ifs at hq with hr
        · have hqle : q ≤ N / d := by omega
          rcases lt_or_eq_of_le hqle with hlt | rfl
          · nlinarith only [hlt, hrlt, hdivmod]
          · nlinarith only [hr, hdivmod]
        · have hqle : q + 1 ≤ N / d := by omega
          nlinarith only [hqle, hrlt, hdivmod]
      refine ⟨hklt, ?_⟩
      dsimp [f]; push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
    · rintro ⟨hkN, hkr⟩
      have hmod_eq : Nat.mod k d = r.val := by
        have hval := congrArg ZMod.val hkr
        rwa [ZMod.val_natCast] at hval
      refine ⟨k / d, ?_, ?_⟩
      · have hdivmodN : d * (N / d) + Nat.mod N d = N := Nat.div_add_mod N d
        have hdivmodk : d * (k / d) + Nat.mod k d = k := Nat.div_add_mod k d
        rw [hmod_eq] at hdivmodk
        dsimp [qmax]
        split_ifs with hr
        · by_contra hge
          have hle : N / d + 1 ≤ k / d := by omega
          have hmodNlt : Nat.mod N d < d := Nat.mod_lt N hd
          nlinarith only [hle, hdivmodN, hdivmodk, hmodNlt, hkN]
        · by_contra hge
          have hle : N / d ≤ k / d := by omega
          have hrge : Nat.mod N d ≤ r.val := by omega
          nlinarith only [hle, hrge, hdivmodN, hdivmodk, hkN]
      · dsimp [f]
        have hdivmodk : d * (k / d) + Nat.mod k d = k := Nat.div_add_mod k d
        rw [hmod_eq] at hdivmodk
        linarith only [hdivmodk]
  rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_range]

private lemma abs_card_range_zmod_mem_sub (d : ℕ) [NeZero d] (N : ℕ) (S : Finset (ZMod d)) :
    |(((Finset.range N).filter (fun k : ℕ => (k : ZMod d) ∈ S)).card : ℝ) -
      (N : ℝ) * (S.card : ℝ) / (d : ℝ)| ≤ (S.card : ℝ) := by
  have hd : 0 < d := NeZero.pos d
  have hpart : (Finset.range N).filter (fun k : ℕ => (k : ZMod d) ∈ S) =
      S.biUnion (fun r => (Finset.range N).filter (fun k : ℕ => (k : ZMod d) = r)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hk, hmem⟩; exact ⟨(k : ZMod d), hmem, hk, rfl⟩
    · rintro ⟨r, hr, hk, rfl⟩; exact ⟨hk, hr⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (ZMod d))
      (fun r => (Finset.range N).filter (fun k : ℕ => (k : ZMod d) = r)) := by
    intro r1 _ r2 _ hne
    refine Finset.disjoint_left.mpr fun k hk1 hk2 =>
      hne ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  rw [hpart, Finset.card_biUnion hdisj]
  push_cast
  have hsum_target : (N : ℝ) * (S.card : ℝ) / (d : ℝ) = ∑ _r ∈ S, (N : ℝ) / (d : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum_target, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ S, ((((Finset.range N).filter (fun k : ℕ => (k : ZMod d) = r)).card : ℝ) -
          (N : ℝ) / (d : ℝ))|
      ≤ ∑ r ∈ S, |(((Finset.range N).filter (fun k : ℕ => (k : ZMod d) = r)).card : ℝ) -
          (N : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ S, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [card_range_zmod_eq d N r]
        have hdiv := FareyBrun.natDiv_le_div_le N d hd
        split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith only [hdiv.1, hdiv.2])
    _ = (S.card : ℝ) := by simp

private def crtSetLocal (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (R : ∀ p : ℕ, Finset (ZMod p)) : Finset (ZMod (∏ p ∈ s, p)) :=
  letI : NeZero (∏ p ∈ s, p) := ⟨(Finset.prod_pos fun p hp => (hs p hp).pos).ne'⟩
  (Finset.univ : Finset (ZMod (∏ p ∈ s, p))).filter fun x =>
    ∀ p : ℕ, (hp : p ∈ s) → ZMod.castHom (Finset.dvd_prod_of_mem id hp) (ZMod p) x ∈ R p

private lemma card_crtSetLocal (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (R : ∀ p : ℕ, Finset (ZMod p)) :
    (crtSetLocal s hs R).card = ∏ p ∈ s, (R p).card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [crtSetLocal, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      Finset.filter_true, Finset.prod_empty]
    exact ZMod.card 1
  | @insert p t hpNot ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    let D := ∏ q ∈ t, q
    have hcop : Nat.Coprime p D :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (ht q hq)).mpr (fun heq => hpNot (heq ▸ hq))
    have hprod_eq : ∏ q ∈ insert p t, q = p * D := Finset.prod_insert hpNot
    let e : ZMod (∏ q ∈ insert p t, q) ≃+* ZMod p × ZMod D :=
      (ZMod.ringEquivCongr hprod_eq).trans (ZMod.chineseRemainder hcop)
    have he1 : ∀ x : ZMod (∏ q ∈ insert p t, q),
        (e x).1 = ZMod.castHom (Finset.dvd_prod_of_mem id (Finset.mem_insert_self p t)) (ZMod p) x := by
      intro x
      have hhom : (RingHom.fst (ZMod p) (ZMod D)).comp e.toRingHom =
          ZMod.castHom (Finset.dvd_prod_of_mem id (Finset.mem_insert_self p t)) (ZMod p) :=
        Subsingleton.elim _ _
      exact DFunLike.congr_fun hhom x
    have he2 : ∀ (q : ℕ) (hq : q ∈ t) (x : ZMod (∏ q ∈ insert p t, q)),
        ZMod.castHom (Finset.dvd_prod_of_mem id hq) (ZMod q) (e x).2 =
          ZMod.castHom (Finset.dvd_prod_of_mem id (Finset.mem_insert_of_mem hq)) (ZMod q) x := by
      intro q hq x
      have hhom : (ZMod.castHom (Finset.dvd_prod_of_mem id hq) (ZMod q)).comp
          ((RingHom.snd (ZMod p) (ZMod D)).comp e.toRingHom) =
          ZMod.castHom (Finset.dvd_prod_of_mem id (Finset.mem_insert_of_mem hq)) (ZMod q) :=
        Subsingleton.elim _ _
      exact DFunLike.congr_fun hhom x
    have himg : (crtSetLocal (insert p t) hs R).image e = (R p) ×ˢ (crtSetLocal t ht R) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Finset.mem_product, crtSetLocal, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, hxe⟩
        have h1 : a = (e x).1 := (congrArg Prod.fst hxe).symm
        have h2 : b = (e x).2 := (congrArg Prod.snd hxe).symm
        refine ⟨by rw [h1, he1 x]; exact hx p (Finset.mem_insert_self p t),
          fun q hq => by rw [h2, he2 q hq x]; exact hx q (Finset.mem_insert_of_mem hq)⟩
      · rintro ⟨ha, hb⟩
        refine ⟨e.symm (a, b), fun q hq => ?_, e.apply_symm_apply (a, b)⟩
        rcases Finset.mem_insert.mp hq with rfl | hqt
        · rw [← he1, e.apply_symm_apply]; exact ha
        · rw [← he2 q hqt, e.apply_symm_apply]; exact hb q hqt
    calc (crtSetLocal (insert p t) hs R).card
        = ((crtSetLocal (insert p t) hs R).image e).card :=
          (Finset.card_image_of_injective _ e.injective).symm
      _ = ((R p) ×ˢ (crtSetLocal t ht R)).card := by rw [himg]
      _ = (R p).card * (crtSetLocal t ht R).card := Finset.card_product _ _
      _ = (R p).card * ∏ q ∈ t, (R q).card := by rw [ih ht]
      _ = ∏ q ∈ insert p t, (R q).card := (Finset.prod_insert (f := fun q => (R q).card) hpNot).symm

private lemma exp_2785_bound : Real.exp (2785 / 1000 : ℝ) ≤ 164 / 10 := by
  have he1 : Real.exp 1 ≤ 27183 / 10000 := by linarith only [Real.exp_one_lt_d9]
  have hstep : Real.exp (157 / 6400 : ℝ) ≤ 6400 / 6243 := by
    have h1 : 1 - (157 / 6400 : ℝ) ≤ Real.exp (-(157 / 6400 : ℝ)) := by
      linarith only [Real.add_one_le_exp (-(157 / 6400 : ℝ))]
    rw [Real.exp_neg] at h1
    have h2 : Real.exp (157 / 6400 : ℝ) ≤ (1 - 157 / 6400 : ℝ)⁻¹ := by
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 157 / 6400) h1
    linarith only [h2, (show (1 - 157 / 6400 : ℝ)⁻¹ = 6400 / 6243 by norm_num)]
  have hdec : Real.exp (2785 / 1000 : ℝ) = Real.exp 1 ^ 2 * Real.exp (157 / 6400 : ℝ) ^ 32 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  rw [hdec]
  have hmul : Real.exp 1 ^ 2 * Real.exp (157 / 6400 : ℝ) ^ 32 ≤
      (27183 / 10000 : ℝ) ^ 2 * (6400 / 6243 : ℝ) ^ 32 :=
    mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le he1 2)
      (pow_le_pow_left₀ (Real.exp_pos _).le hstep 32) (by positivity) (by positivity)
  exact hmul.trans (by norm_num)

private lemma tail_term_4dim (j : ℕ) :
    (139 / 50 : ℝ) ^ (9 + 2 * j) / ((9 + 2 * j).factorial : ℝ) ≤
      ((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * (1 / 14 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hnext : 9 + 2 * (j + 1) = (9 + 2 * j) + 2 := by omega
    rw [hnext, pow_add, pow_succ (1 / 14 : ℝ) j]
    have hfac : ((9 + 2 * j + 2).factorial : ℝ) =
        ((9 + 2 * j + 2 : ℕ) : ℝ) * ((9 + 2 * j + 1 : ℕ) : ℝ) * ((9 + 2 * j).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    have hden : (110 : ℝ) ≤ ((9 + 2 * j + 2 : ℕ) : ℝ) * ((9 + 2 * j + 1 : ℕ) : ℝ) := by
      have h1 : (11 : ℝ) ≤ ((9 + 2 * j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 11 ≤ 9 + 2 * j + 2)
      have h2 : (10 : ℝ) ≤ ((9 + 2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ≤ 9 + 2 * j + 1)
      nlinarith only [h1, h2]
    have hratio : (139 / 50 : ℝ) ^ 2 / (((9 + 2 * j + 2 : ℕ) : ℝ) * ((9 + 2 * j + 1 : ℕ) : ℝ)) ≤
        1 / 14 :=
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden).trans (by norm_num)
    calc (139 / 50 : ℝ) ^ (9 + 2 * j) * (139 / 50 : ℝ) ^ 2 /
            (((9 + 2 * j + 2 : ℕ) : ℝ) * ((9 + 2 * j + 1 : ℕ) : ℝ) * ((9 + 2 * j).factorial : ℝ))
        = ((139 / 50 : ℝ) ^ (9 + 2 * j) / ((9 + 2 * j).factorial : ℝ)) *
            ((139 / 50 : ℝ) ^ 2 / (((9 + 2 * j + 2 : ℕ) : ℝ) * ((9 + 2 * j + 1 : ℕ) : ℝ))) := by ring
      _ ≤ (((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * (1 / 14 : ℝ) ^ j) * (1 / 14 : ℝ) :=
          mul_le_mul ih hratio (by positivity) (by positivity)
      _ = ((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * ((1 / 14 : ℝ) ^ j * (1 / 14 : ℝ)) := by ring

private lemma geom_14_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 14 : ℝ) ^ j ≤ 14 / 13 := by
  have heq : ∑ j ∈ Finset.range m, (1 / 14 : ℝ) ^ j = (14 / 13 : ℝ) * (1 - (1 / 14 : ℝ) ^ m) := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq]
  have hpos : (0 : ℝ) ≤ (1 / 14 : ℝ) ^ m := by positivity
  nlinarith only [hpos]

private lemma geom_2_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 : ℝ) / 2 ^ j ≤ 2 := by
  have heq : ∑ j ∈ Finset.range m, (1 : ℝ) / 2 ^ j = 2 - 2 / 2 ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring
  rw [heq]; exact sub_le_self 2 (by positivity)

private lemma rank_22_budget {m : ℕ} (P : Fin m → Finset ℕ)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) {z : ℝ} (hz : 1 ≤ z)
    (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ FareyBrun.edge z j.val)
    (k : Fin m → ℕ) (hk : ∀ j, k j ≤ 2 * (4 + j.val))
    {f : Fin m → Finset ℕ} (hf : f ∈ choices P k) :
    (selectedProduct f : ℝ) ≤ z ^ 22 := by
  have hlog : 0 ≤ Real.log z := Real.log_nonneg hz
  have hone (j : Fin m) : 1 ≤ FareyBrun.edge z j.val := Real.one_le_exp (by positivity)
  apply (selectedProduct_le_block_budget P hdisj k (fun j => FareyBrun.edge z j.val) hone hbound hf).trans
  have hsum : ∑ j : Fin m, (k j : ℝ) / 2 ^ j.val ≤ 22 := by
    have hdeg (j : Fin m) : (k j : ℝ) ≤ 6 + 2 * (j.val + 1 : ℝ) := by
      have hkj : k j ≤ 8 + 2 * j.val := by have := hk j; omega
      have hkjR : (k j : ℝ) ≤ ((8 + 2 * j.val : ℕ) : ℝ) := by exact_mod_cast hkj
      push_cast at hkjR; linarith only [hkjR]
    calc ∑ j : Fin m, (k j : ℝ) / 2 ^ j.val
        ≤ ∑ j : Fin m, (6 + 2 * (j.val + 1 : ℝ)) / 2 ^ j.val :=
          Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hdeg j) (by positivity)
      _ = 6 * (∑ j ∈ Finset.range m, (1 : ℝ) / 2 ^ j) +
            ∑ j ∈ Finset.range m, 2 * (j + 1 : ℝ) / 2 ^ j := by
          rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 : ℝ) / 2 ^ j) m,
              ← Fin.sum_univ_eq_sum_range (fun j : ℕ => 2 * (j + 1 : ℝ) / 2 ^ j) m,
              Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 6 * 2 + 8 := by linarith only [geom_2_le m, weighted_geometric_budget m]
      _ ≤ 22 := by norm_num
  have hp (j : Fin m) : FareyBrun.edge z j.val ^ k j =
      Real.exp (Real.log z * ((k j : ℝ) / 2 ^ j.val)) := by
    rw [FareyBrun.edge, ← Real.exp_nat_mul]; congr 1; ring
  simp_rw [hp]
  rw [← Real.exp_sum, ← Finset.mul_sum]
  have hz' : 0 < z := zero_lt_one.trans_le hz
  rw [← Real.exp_log hz', ← Real.exp_nat_mul, Real.log_exp]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hsum hlog]

private lemma four_prod_lower (B0 : ℕ) (hB0 : 4096 ≤ B0) :
    ∃ cE > (0 : ℝ), ∀ z : ℕ, 3 ≤ z →
      cE / (Real.log (z : ℝ)) ^ 4 ≤
        ∏ p ∈ (primesUpTo z).filter (fun p => B0 < p), (1 - 4 / (p : ℝ)) := by
  obtain ⟨C, hC, hM⟩ := mertensSecond
  let K : ℝ := ∑' p : ℕ, 1 / (p : ℝ) ^ 2
  let A : ℝ := -4 * (mertensSecondConstant + C / Real.log 3) - 32 * K
  refine ⟨Real.exp A, Real.exp_pos A, fun z hz => ?_⟩
  let s := (primesUpTo z).filter (fun p => B0 < p)
  have hzR : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_cmp : Real.log 3 ≤ Real.log (z : ℝ) := Real.log_le_log (by norm_num) hzR
  have hlog : 0 < Real.log (z : ℝ) := hlog3.trans_le hlog_cmp
  have hrecip : (∑ p ∈ s, 1 / (p : ℝ)) ≤
      Real.log (Real.log (z : ℝ)) + mertensSecondConstant + C / Real.log 3 := by
    have hsub : s ⊆ primesUpTo z := Finset.filter_subset _ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun (p : ℕ) _ _ => show 0 ≤ 1 / (p : ℝ) by positivity)
    have h := hM (z : ℝ) (by linarith only [hzR])
    rw [Nat.floor_natCast] at h
    have hCdiv := div_le_div_of_nonneg_left hC.le hlog3 hlog_cmp
    unfold primeReciprocalSum at h
    linarith only [hsum, le_trans (le_abs_self _) h, hCdiv]
  have hsum_sq : (∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤ K :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).sum_le_tsum _ (fun _ _ => by positivity)
  have hpos : ∀ p ∈ s, 0 < 1 - 4 / (p : ℝ) := by
    intro p hp
    have hpR : (4096 : ℝ) ≤ p := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 4096 ≤ p)
    exact sub_pos.mpr ((div_lt_one (by linarith only [hpR])).mpr (by linarith only [hpR]))
  have hprod : 0 < ∏ p ∈ s, (1 - 4 / (p : ℝ)) := Finset.prod_pos hpos
  have hbound : A - 4 * Real.log (Real.log (z : ℝ)) ≤ Real.log (∏ p ∈ s, (1 - 4 / (p : ℝ))) := by
    rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
    calc A - 4 * Real.log (Real.log (z : ℝ))
        ≤ -4 * (∑ p ∈ s, 1 / (p : ℝ)) - 32 * (∑ p ∈ s, 1 / (p : ℝ) ^ 2) := by
          dsimp [A]; linarith only [hrecip, hsum_sq]
      _ = ∑ p ∈ s, (-(4 / (p : ℝ)) - 32 / (p : ℝ) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ s, Real.log (1 - 4 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpR : (4096 : ℝ) ≤ p := by
            exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 4096 ≤ p)
          let t : ℝ := 4 / p
          have htmax : t ≤ 1 / 2 := by
            dsimp [t]; rw [div_le_div_iff₀ (by linarith only [hpR]) (by norm_num)]; linarith only [hpR]
          have htpos : 0 < 1 - t := by linarith only [htmax]
          have hinv : (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 := by
            rw [inv_le_iff_one_le_mul₀ htpos]
            nlinarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t by linarith only [htmax])]
          have hlow := Real.one_sub_inv_le_log_of_pos htpos
          calc -(4 / (p : ℝ)) - 32 / (p : ℝ) ^ 2 = -t - 2 * t ^ 2 := by dsimp [t]; ring
            _ ≤ Real.log (1 - t) := by linarith only [hinv, hlow]
  have hexp := Real.exp_le_exp.mpr hbound
  rw [Real.exp_log hprod, Real.exp_sub] at hexp
  have h4 : Real.exp (4 * Real.log (Real.log (z : ℝ))) = (Real.log (z : ℝ)) ^ 4 := by
    have : (4 : ℝ) * Real.log (Real.log (z : ℝ)) = ((4 : ℕ) : ℝ) * Real.log (Real.log (z : ℝ)) := by norm_num
    rw [this, Real.exp_nat_mul, Real.exp_log hlog]
  rwa [h4] at hexp

private def rough4Blocks (B1 z : ℕ) : Fin (FareyBrun.blockCount z) → Finset ℕ := fun j =>
  ((primesUpTo z).filter (fun p => B1 < p)).filter fun p =>
    FareyBrun.edge (z : ℝ) (j.val + 1) < (p : ℝ) ∧ (p : ℝ) ≤ FareyBrun.edge (z : ℝ) j.val

private lemma rough4Blocks_prime (B1 z : ℕ) (j : Fin (FareyBrun.blockCount z)) (p : ℕ)
    (hp : p ∈ rough4Blocks B1 z j) : p.Prime :=
  (mem_primesUpTo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1

private lemma rough4Blocks_gt (B1 z : ℕ) (j : Fin (FareyBrun.blockCount z)) (p : ℕ)
    (hp : p ∈ rough4Blocks B1 z j) : B1 < p :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2

private lemma rough4Blocks_le (B1 z : ℕ) (j : Fin (FareyBrun.blockCount z)) (p : ℕ)
    (hp : p ∈ rough4Blocks B1 z j) : p ≤ z :=
  (mem_primesUpTo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2

private lemma rough4Blocks_disj (B1 z : ℕ) (hz1 : 1 ≤ z) :
    Pairwise (fun i j : Fin (FareyBrun.blockCount z) => Disjoint (rough4Blocks B1 z i) (rough4Blocks B1 z j)) := by
  intro i j hne
  refine Finset.disjoint_left.mpr fun p hi hj => ?_
  have hi2 := (Finset.mem_filter.mp hi).2
  have hj2 := (Finset.mem_filter.mp hj).2
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with hlt | hlt
  · exact (not_lt_of_ge (hj2.2.trans (FareyBrun.edge_antitone hz1 (by omega : i.val + 1 ≤ j.val)))) hi2.1
  · exact (not_lt_of_ge (hi2.2.trans (FareyBrun.edge_antitone hz1 (by omega : j.val + 1 ≤ i.val)))) hj2.1

private lemma rough4Blocks_cover (B1 z : ℕ) (hz2 : 2 ≤ z) :
    Finset.univ.biUnion (rough4Blocks B1 z) = (primesUpTo z).filter (fun p => B1 < p) := by
  ext p
  constructor
  · intro hp; obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_filter.mp hj).1
  · intro hp
    have hpP := (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1
    have hpLe := (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).2
    have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.two_le
    let mBlk := FareyBrun.blockCount z
    have hmpos : 0 < mBlk := by dsimp [mBlk, FareyBrun.blockCount]; omega
    let Q : ℕ → Prop := fun j => FareyBrun.edge (z : ℝ) (j + 1) < (p : ℝ)
    have hex : ∃ j, Q j := ⟨mBlk - 1, by
      dsimp [Q]; rw [Nat.sub_add_cancel hmpos]; exact (FareyBrun.last_edge hz2).trans_le h2p⟩
    let j := Nat.find hex
    have hlow : Q j := Nat.find_spec hex
    have hjle : j ≤ mBlk - 1 := Nat.find_min' hex (by
      dsimp [Q]; rw [Nat.sub_add_cancel hmpos]; exact (FareyBrun.last_edge hz2).trans_le h2p)
    have hupp : (p : ℝ) ≤ FareyBrun.edge (z : ℝ) j := by
      by_cases hj0 : j = 0
      · rw [hj0, FareyBrun.edge]
        simp only [pow_zero, div_one, Real.exp_log (show (0 : ℝ) < z by exact_mod_cast (by omega : 0 < z))]
        exact_mod_cast hpLe
      · have hmin := Nat.find_min hex (show j - 1 < j by omega)
        change ¬ FareyBrun.edge (z : ℝ) (j - 1 + 1) < (p : ℝ) at hmin
        rw [Nat.sub_add_cancel (by omega)] at hmin
        exact le_of_not_gt hmin
    exact Finset.mem_biUnion.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, hlow, hupp⟩⟩

private lemma rough4_box_upper {C : ℝ} (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ C / Real.log x)
    (B1 z n : ℕ) (hB1 : 4096 ≤ B1) (hB1log : 2000 * C ≤ Real.log (B1 : ℝ)) (hz2 : 2 ≤ z) :
    FareyBrun.box (rough4Blocks B1 z) (nu4 n) (fun j => 2 * (4 + j.val)) ≤
      (∏ p ∈ (primesUpTo z).filter (fun p => B1 < p), (1 - nu4 n p)) * Real.exp (49 / 100 : ℝ) := by
  let P := rough4Blocks B1 z
  let w : ℕ → ℝ := nu4 n
  let r : Fin (FareyBrun.blockCount z) → ℕ := fun j => 4 + j.val
  have hw_le4 : ∀ p, 0 < p → w p ≤ 4 / (p : ℝ) := fun p _ =>
    div_le_div_of_nonneg_right (by exact_mod_cast card_badRes4_le_four n p) (Nat.cast_nonneg _)
  have hw_bounds : ∀ j p, p ∈ P j → 0 ≤ w p ∧ w p < 1 := by
    intro j p hp
    have hgt := rough4Blocks_gt B1 z j p hp
    have hpR : (4096 : ℝ) ≤ p := by exact_mod_cast (by omega : 4096 ≤ p)
    refine ⟨by dsimp [w, nu4]; positivity, (hw_le4 p (by omega)).trans_lt ?_⟩
    exact (div_lt_one (by linarith only [hpR])).mpr (by linarith only [hpR])
  have hblock_sum : ∀ j, ∑ p ∈ P j, w p ≤ 139 / 50 := by
    intro j
    let u : ℝ := max (B1 : ℝ) (FareyBrun.edge (z : ℝ) (j.val + 1))
    have hB2 : (2 : ℝ) ≤ (B1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ B1)
    have hu2 : (2 : ℝ) ≤ u := hB2.trans (le_max_left _ _)
    have hu_pos : (0 : ℝ) < u := by linarith only [hu2]
    have hsub : P j ⊆ (primesUpTo ⌊u ^ 2⌋₊).filter (fun p => ⌊u⌋₊ < p) := by
      intro p hp
      have hp1 := (Finset.mem_filter.mp hp).1
      have hp2 := (Finset.mem_filter.mp hp).2
      have hpr := (mem_primesUpTo.mp (Finset.mem_filter.mp hp1).1).1
      have hup : u < (p : ℝ) := max_lt (by exact_mod_cast (Finset.mem_filter.mp hp1).2) hp2.1
      have hedge_sq : FareyBrun.edge (z : ℝ) j.val = FareyBrun.edge (z : ℝ) (j.val + 1) ^ 2 := by
        unfold FareyBrun.edge; rw [← Real.exp_nat_mul]; congr 1; rw [pow_succ]; ring
      have hpu2 : (p : ℝ) ≤ u ^ 2 := hp2.2.trans (hedge_sq ▸ pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) 2)
      refine Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hpr, Nat.le_floor hpu2⟩, ?_⟩
      by_contra hle
      have hfl : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_pos.le
      have hpR : (p : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast (by omega : p ≤ ⌊u⌋₊)
      linarith only [hup, hfl, hpR]
    have hrecip := mertens_interval_recip_le hC hM hu2 (by nlinarith only [hu2] : u ≤ u ^ 2)
    have hlogB : 0 < Real.log (B1 : ℝ) := Real.log_pos (by linarith only [hB2])
    have hlogu_ge : Real.log (B1 : ℝ) ≤ Real.log u := Real.log_le_log (by linarith only [hB2]) (le_max_left _ _)
    have hlogu : 0 < Real.log u := hlogB.trans_le hlogu_ge
    have hlogu2 : Real.log (u ^ 2) / Real.log u = 2 := by
      rw [Real.log_pow]; push_cast; field_simp [hlogu.ne']
    rw [hlogu2] at hrecip
    have hC1 : 2 * C / Real.log u ≤ 1 / 1000 := by
      have h1 := div_le_div_of_nonneg_left (show 0 ≤ 2 * C by positivity) hlogB hlogu_ge
      have h2 : 2 * C / Real.log (B1 : ℝ) ≤ 1 / 1000 := by rw [div_le_iff₀ hlogB]; linarith only [hB1log]
      exact h1.trans h2
    have hlog2 : Real.log 2 < 6932 / 10000 := by linarith only [Real.log_two_lt_d9]
    calc ∑ p ∈ P j, w p
        ≤ ∑ p ∈ P j, 4 / (p : ℝ) := Finset.sum_le_sum fun p hp => hw_le4 p (rough4Blocks_prime B1 z j p hp).pos
      _ = 4 * ∑ p ∈ P j, 1 / (p : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 4 * ∑ p ∈ (primesUpTo ⌊u ^ 2⌋₊).filter (fun p => ⌊u⌋₊ < p), 1 / (p : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 4 * (Real.log 2 + 1 / 1000) := by linarith only [hrecip, hC1]
      _ ≤ 139 / 50 := by linarith only [hlog2]
  have hblock_prod : ∀ j, Real.exp (-(2785 / 1000 : ℝ)) ≤ ∏ p ∈ P j, (1 - w p) := by
    intro j
    have hpos : ∀ p ∈ P j, 0 < 1 - w p := fun p hp => sub_pos.mpr (hw_bounds j p hp).2
    rw [← Real.exp_log (Finset.prod_pos hpos)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
    have hterm : ∀ p ∈ P j, -(1024 / 1023 : ℝ) * w p ≤ Real.log (1 - w p) := by
      intro p hp
      have hpR : (4096 : ℝ) ≤ p := by exact_mod_cast (by have := rough4Blocks_gt B1 z j p hp; omega : 4096 ≤ p)
      have hw_sm : w p ≤ 1 / 1024 :=
        (hw_le4 p (rough4Blocks_prime B1 z j p hp).pos).trans
          ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR).trans (by norm_num))
      have h1pos : 0 < 1 - w p := by linarith only [hw_sm]
      have hinv : (1 - w p)⁻¹ ≤ 1024 / 1023 := by rw [inv_le_iff_one_le_mul₀ h1pos]; linarith only [hw_sm]
      have hlog := Real.one_sub_inv_le_log_of_pos h1pos
      have hid : 1 - (1 - w p)⁻¹ = -(w p * (1 - w p)⁻¹) := by field_simp [h1pos.ne']; ring
      have hm := mul_le_mul_of_nonneg_left hinv (hw_bounds j p hp).1
      linarith only [hlog, hid, hm]
    calc -(2785 / 1000 : ℝ) ≤ -(1024 / 1023 : ℝ) * (139 / 50 : ℝ) := by norm_num
      _ ≤ -(1024 / 1023 : ℝ) * ∑ p ∈ P j, w p := by linarith only [hblock_sum j]
      _ = ∑ p ∈ P j, -(1024 / 1023 : ℝ) * w p := by rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ P j, Real.log (1 - w p) := Finset.sum_le_sum hterm
  have htail : (∑ j : Fin (FareyBrun.blockCount z),
      ((∑ p ∈ P j, w p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ)) /
        (∏ p ∈ P j, (1 - w p))) ≤ 49 / 100 := by
    have hterm : ∀ j : Fin (FareyBrun.blockCount z),
        ((∑ p ∈ P j, w p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ)) /
          (∏ p ∈ P j, (1 - w p)) ≤
          ((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * (164 / 10 : ℝ) * (1 / 14 : ℝ) ^ j.val := by
      intro j
      have hdeg : 2 * r j + 1 = 9 + 2 * j.val := by dsimp [r]; omega
      rw [hdeg]
      have hnum : (∑ p ∈ P j, w p) ^ (9 + 2 * j.val) / ((9 + 2 * j.val).factorial : ℝ) ≤
          (139 / 50 : ℝ) ^ (9 + 2 * j.val) / ((9 + 2 * j.val).factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun p hp => (hw_bounds j p hp).1) (hblock_sum j) _) (by positivity)
      have hdiv := div_le_div₀ (by positivity) hnum (Real.exp_pos _) (hblock_prod j)
      rw [Real.exp_neg, div_inv_eq_mul] at hdiv
      calc _ ≤ ((139 / 50 : ℝ) ^ (9 + 2 * j.val) / ((9 + 2 * j.val).factorial : ℝ)) * Real.exp (2785 / 1000 : ℝ) := hdiv
        _ ≤ (((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * (1 / 14 : ℝ) ^ j.val) * (164 / 10 : ℝ) :=
            mul_le_mul (tail_term_4dim j.val) exp_2785_bound (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    calc _ ≤ ∑ j : Fin (FareyBrun.blockCount z), ((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) *
              (164 / 10 : ℝ) * (1 / 14 : ℝ) ^ j.val := Finset.sum_le_sum fun j _ => hterm j
      _ = ((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * (164 / 10 : ℝ) *
            ∑ j ∈ Finset.range (FareyBrun.blockCount z), (1 / 14 : ℝ) ^ j := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 / 14 : ℝ) ^ j)]
      _ ≤ ((139 / 50 : ℝ) ^ 9 / ((9 : ℕ).factorial : ℝ)) * (164 / 10 : ℝ) * (14 / 13 : ℝ) :=
          mul_le_mul_of_nonneg_left (geom_14_le _) (by positivity)
      _ ≤ 49 / 100 := by
          have h9 : ((9 : ℕ).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
          rw [h9]; norm_num
  have h1 := product_truncation_upper P w hw_bounds r
  have hprod_all : (∏ j : Fin (FareyBrun.blockCount z), ∏ p ∈ P j, (1 - w p)) =
      ∏ p ∈ (primesUpTo z).filter (fun p => B1 < p), (1 - w p) := by
    rw [← rough4Blocks_cover B1 z hz2, Finset.prod_biUnion]
    intro i _ j _ hij; exact rough4Blocks_disj B1 z (by omega) hij
  rw [hprod_all] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htail)
    (Finset.prod_nonneg fun p hp => sub_nonneg.mpr (by
      have hpR : (4096 : ℝ) ≤ p := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 4096 ≤ p)
      exact (hw_le4 p (by have := (Finset.mem_filter.mp hp).2; omega)).trans
        ((div_le_one (by linarith only [hpR])).mpr (by linarith only [hpR])))))

private lemma rough4_pointwise_le (B1 z n : ℕ) :
    let P := rough4Blocks B1 z
    let hit : ℕ → ℕ → Prop := fun p m => p ∣ m ∨ p ∣ m + 2 ∨ p ∣ n - m ∨ p ∣ n - m + 2
    (({m ∈ Finset.range (n + 1) | z < m.minFac ∧ z < (m + 2).minFac ∧
        z < (n - m).minFac ∧ z < (n - m + 2).minFac}).card : ℝ) ≤
      ∑ m ∈ Finset.range (n + 1),
        FareyBrun.box P (fun p => if hit p m then 1 else 0) (fun j => 2 * (4 + j.val)) := by
  intro P hit
  let A := Finset.range (n + 1)
  let r : Fin (FareyBrun.blockCount z) → ℕ := fun j => 4 + j.val
  have hcard_le : (({m ∈ A | z < m.minFac ∧ z < (m + 2).minFac ∧
      z < (n - m).minFac ∧ z < (n - m + 2).minFac}).card : ℝ) ≤
      ((A.filter (fun m => ∀ j p, p ∈ P j → ¬ hit p m)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun m hm => by
      obtain ⟨hmA, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hm
      refine Finset.mem_filter.mpr ⟨hmA, fun j p hp hhit => ?_⟩
      have hpr := rough4Blocks_prime B1 z j p hp
      have hpz := rough4Blocks_le B1 z j p hp
      have hnd : ∀ a : ℕ, z < a.minFac → ¬ p ∣ a := fun a ha hd => by
        have hle := Nat.minFac_le_of_dvd hpr.two_le hd; omega
      rcases hhit with hd | hd | hd | hd
      · exact hnd m h1 hd
      · exact hnd (m + 2) h2 hd
      · exact hnd (n - m) h3 hd
      · exact hnd (n - m + 2) h4 hd
  apply hcard_le.trans
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  let ind : ℕ → ℝ := fun p => if hit p m then 1 else 0
  have hind (p : ℕ) : 0 ≤ ind p ∧ ind p ≤ 1 := by dsimp [ind]; split_ifs <;> norm_num
  have hTge (j : Fin (FareyBrun.blockCount z)) :
      (∏ p ∈ P j, (1 - ind p)) ≤ truncation (P j) ind (2 * r j) := by
    have hb := (bonferroni (P j) ind (fun p _ => hind p) (2 * r j)).1
    simp only [pow_mul, neg_one_sq, one_pow, one_mul, sub_nonneg] at hb
    exact hb
  have hprod_ind : (∏ j : Fin (FareyBrun.blockCount z), ∏ p ∈ P j, (1 - ind p)) =
      if ∀ j p, p ∈ P j → ¬ hit p m then (1 : ℝ) else 0 := by
    have hcongr : (∏ j : Fin (FareyBrun.blockCount z), ∏ p ∈ P j, (1 - ind p)) =
        ∏ j : Fin (FareyBrun.blockCount z), ∏ p ∈ P j,
          @ite ℝ (¬ hit p m) (Classical.propDecidable _) 1 0 := by
      refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun p _ => ?_
      dsimp [ind]; split_ifs <;> norm_num
    rw [hcongr]
    exact (product_hit_indicator P (fun p => ¬ hit p m)).trans (by split_ifs <;> rfl)
  have hcast : ((if ∀ j p, p ∈ P j → ¬ hit p m then (1 : ℕ) else 0 : ℕ) : ℝ) =
      if ∀ j p, p ∈ P j → ¬ hit p m then (1 : ℝ) else 0 := by split_ifs <;> simp
  rw [hcast, ← hprod_ind]
  exact fareyProdLe (fun j _ => Finset.prod_nonneg fun p _ => by linarith [(hind p).2])
    (fun j _ => hTge j)

private lemma rough4_round_bound (B1 z n : ℕ) (hB1 : 4096 ≤ B1) (hz1 : 1 ≤ z) :
    let P := rough4Blocks B1 z
    let hit : ℕ → ℕ → Prop := fun p m => p ∣ m ∨ p ∣ m + 2 ∨ p ∣ n - m ∨ p ∣ n - m + 2
    let k2 : Fin (FareyBrun.blockCount z) → ℕ := fun j => 2 * (4 + j.val)
    ∀ f ∈ choices P k2,
      |intersectionCount (Finset.range (n + 1)) hit (selected f) -
        ((n + 1 : ℕ) : ℝ) * ∏ j, ∏ p ∈ f j, nu4 n p| ≤ (z : ℝ) ^ 6 := by
  intro P hit k2 f hf
  let s := selected f
  let d := ∏ p ∈ s, p
  have hP_prime : ∀ j p, p ∈ P j → p.Prime := rough4Blocks_prime B1 z
  have hP_disj := rough4Blocks_disj B1 z hz1
  have hs_prime : ∀ p ∈ s, p.Prime := selected_primes hP_prime hf
  have hs_gt : ∀ p ∈ s, B1 < p := fun p hp => by
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
    exact rough4Blocks_gt B1 z j p ((mem_choices.mp hf j).1 hpj)
  have hd_pos : 0 < d := selectedProduct_pos hP_prime hf
  have : NeZero d := ⟨hd_pos.ne'⟩
  let S := crtSetLocal s hs_prime (badRes4 n)
  have hcnt : intersectionCount (Finset.range (n + 1)) hit s =
      (((Finset.range (n + 1)).filter (fun m : ℕ => (m : ZMod d) ∈ S)).card : ℝ) := by
    unfold intersectionCount
    congr 1; refine congrArg Finset.card ?_
    ext m; simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hm => ?_
    dsimp only [S, crtSetLocal]
    rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
    constructor
    · intro hhit p hp
      have hmem := (hit4_iff_mem_badRes4 n p m (hs_prime p hp).ne_zero (by omega)).mp (hhit p hp)
      simpa only [map_natCast] using hmem
    · intro hcrt p hp
      have hmem : (m : ZMod p) ∈ badRes4 n p := by simpa only [map_natCast] using hcrt p hp
      exact (hit4_iff_mem_badRes4 n p m (hs_prime p hp).ne_zero (by omega)).mpr hmem
  have hScard : S.card = ∏ p ∈ s, (badRes4 n p).card := card_crtSetLocal s hs_prime (badRes4 n)
  have hprod_w : (∏ j, ∏ p ∈ f j, nu4 n p) = (S.card : ℝ) / (d : ℝ) := by
    have hs_prod : (∏ j, ∏ p ∈ f j, nu4 n p) = ∏ p ∈ s, nu4 n p := by
      dsimp [s, selected]
      rw [Finset.prod_biUnion]
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun p hpi hpj =>
        Finset.disjoint_left.mp (hP_disj hij) ((mem_choices.mp hf i).1 hpi) ((mem_choices.mp hf j).1 hpj)
    rw [hs_prod, hScard]; dsimp [nu4, d]; rw [Finset.prod_div_distrib]; push_cast; rfl
  have hdisc : |intersectionCount (Finset.range (n + 1)) hit s -
      ((n + 1 : ℕ) : ℝ) * ∏ j, ∏ p ∈ f j, nu4 n p| ≤ (S.card : ℝ) := by
    rw [hcnt, hprod_w]
    have hmul : ((n + 1 : ℕ) : ℝ) * ((S.card : ℝ) / (d : ℝ)) = ((n + 1 : ℕ) : ℝ) * (S.card : ℝ) / (d : ℝ) := by ring
    rw [hmul]; exact abs_card_range_zmod_mem_sub d (n + 1) S
  have hS6 : (S.card : ℝ) ≤ (z : ℝ) ^ 6 := by
    have hS4 : S.card ^ 4 ≤ d := by
      rw [hScard]; dsimp [d]; rw [← Finset.prod_pow]
      refine Finset.prod_le_prod fun p hp => ?_
      have h256 : 256 ≤ p := by have := hs_gt p hp; omega
      exact (Nat.pow_le_pow_left (card_badRes4_le_four n p) 4).trans (by omega)
    have hd22 : d ≤ z ^ 22 := by
      change selectedProduct f ≤ z ^ 22
      exact_mod_cast rank_22_budget P hP_disj (by exact_mod_cast hz1)
        (fun j p hp => (Finset.mem_filter.mp hp).2.2) k2 (fun j => le_rfl) hf
    have hS4_le : S.card ^ 4 ≤ (z ^ 6) ^ 4 :=
      (hS4.trans hd22).trans ((Nat.pow_le_pow_right (by omega : 0 < z) (by norm_num : 22 ≤ 24)).trans_eq (by ring))
    have hSnat : S.card ≤ z ^ 6 := by
      by_contra hgt
      have := Nat.pow_lt_pow_left (show z ^ 6 < S.card by omega) (show 4 ≠ 0 by norm_num)
      omega
    exact_mod_cast hSnat
  exact hdisc.trans hS6

private theorem rough4_upper_bound (B0 : ℕ) (hB0 : 4096 ≤ B0)
    (hB0log : ∀ C : ℝ, (∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ C / Real.log x) →
      ∃ B1 : ℕ, B0 ≤ B1 ∧ 2000 * C ≤ Real.log (B1 : ℝ)) :
    ∃ B1 : ℕ, B0 ≤ B1 ∧ ∃ X1 : ℕ, ∀ X : ℕ, X1 ≤ X →
      let z := X.sqrt.sqrt.sqrt.sqrt.sqrt
      ∀ n : ℕ, X ≤ n → n ≤ 2 * X →
        (({m ∈ Finset.range (n + 1) |
          z < m.minFac ∧ z < (m + 2).minFac ∧
          z < (n - m).minFac ∧ z < (n - m + 2).minFac}).card : ℝ) ≤
          5 * (n : ℝ) * ∏ p ∈ (primesUpTo z).filter (fun p => B1 < p), (1 - nu4 n p) := by
  obtain ⟨C, hC, hM⟩ := mertensSecond
  obtain ⟨B1, hB01, hB1log⟩ := hB0log C hM
  have hB1 : 4096 ≤ B1 := hB0.trans hB01
  obtain ⟨cE, hcE, hProdLow⟩ := four_prod_lower B1 hB1
  have hpow_ev : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 4 ≤ cE * x ^ (1 / 8 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < 1 / 8 by norm_num)).bound hcE
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have h1 : 0 ≤ Real.log x ^ (4 : ℝ) := Real.rpow_nonneg (Real.log_nonneg hx1) _
    have h2 : 0 ≤ x ^ (1 / 8 : ℝ) := Real.rpow_nonneg (by linarith only [hx1]) _
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2] at hx
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hx
  obtain ⟨XlogR, hXlogR⟩ := eventually_atTop.mp hpow_ev
  refine ⟨B1, hB01, max (max ⌈XlogR⌉₊ 16) ((B1 + 2) ^ 32), fun X hX => ?_⟩
  intro z n hXn _hn2X
  have hz_ge : B1 + 2 ≤ z := le_iter5_sqrt_of_pow_le ((le_max_right _ _).trans hX)
  have hz32 : z ^ 32 ≤ X := iter5_sqrt_pow_le X
  have hz3 : 3 ≤ z := by omega
  have hz2 : 2 ≤ z := by omega
  have hz1 : 1 ≤ z := by omega
  have hz_le_X : z ≤ X := (Nat.le_self_pow (by norm_num) z).trans hz32
  have hX16 : 16 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXlog : XlogR ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hX))
  let bigPrimes : Finset ℕ := (primesUpTo z).filter (fun p => B1 < p)
  let P := rough4Blocks B1 z
  let hit : ℕ → ℕ → Prop := fun p m => p ∣ m ∨ p ∣ m + 2 ∨ p ∣ n - m ∨ p ∣ n - m + 2
  let k2 : Fin (FareyBrun.blockCount z) → ℕ := fun j => 2 * (4 + j.val)
  have hpoint := rough4_pointwise_le B1 z n
  have hmean := FareyBrun.box_mean (Finset.range (n + 1)) P hit k2 (nu4 n) ((n + 1 : ℕ) : ℝ) ((z : ℝ) ^ 6)
    (rough4_round_bound B1 z n hB1 hz1)
  have hcard_ch : ((choices P k2).card : ℝ) ≤ (z : ℝ) ^ 22 := by
    exact_mod_cast choices_card_le_of_product_le P (rough4Blocks_prime B1 z) (rough4Blocks_disj B1 z hz1) k2 (z ^ 22)
      fun f hf => by
        exact_mod_cast rank_22_budget P (rough4Blocks_disj B1 z hz1) (by exact_mod_cast hz1)
          (fun j p hp => (Finset.mem_filter.mp hp).2.2) k2 (fun j => le_rfl) hf
  have hbox_up := rough4_box_upper hC hM B1 z n hB1 hB1log hz2
  have hexp049 : Real.exp (49 / 100 : ℝ) ≤ 165 / 100 := by
    have hstep : Real.exp (49 / 1600 : ℝ) ≤ 1600 / 1551 := by
      have h1 : 1 - (49 / 1600 : ℝ) ≤ Real.exp (-(49 / 1600 : ℝ)) := by
        linarith only [Real.add_one_le_exp (-(49 / 1600 : ℝ))]
      rw [Real.exp_neg] at h1
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 49 / 1600) h1
      simpa using h2.trans_eq (by norm_num)
    have hdec : Real.exp (49 / 100 : ℝ) = Real.exp (49 / 1600 : ℝ) ^ 16 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hdec]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hstep 16).trans (by norm_num)
  have hw_le4 : ∀ p, 0 < p → nu4 n p ≤ 4 / (p : ℝ) := fun p _ =>
    div_le_div_of_nonneg_right (by exact_mod_cast card_badRes4_le_four n p) (Nat.cast_nonneg _)
  have hprod_ge : cE / (Real.log (X : ℝ)) ^ 4 ≤ ∏ p ∈ bigPrimes, (1 - nu4 n p) := by
    have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hlogX : Real.log (z : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) (by exact_mod_cast hz_le_X)
    calc cE / (Real.log (X : ℝ)) ^ 4
        ≤ cE / (Real.log (z : ℝ)) ^ 4 :=
          div_le_div_of_nonneg_left hcE.le (pow_pos hlogz 4) (pow_le_pow_left₀ hlogz.le hlogX 4)
      _ ≤ ∏ p ∈ bigPrimes, (1 - 4 / (p : ℝ)) := hProdLow z hz3
      _ ≤ ∏ p ∈ bigPrimes, (1 - nu4 n p) := fareyProdLe
          (fun p hp => by
            have hpR : (4096 : ℝ) ≤ p := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 4096 ≤ p)
            exact sub_nonneg.mpr ((div_le_one (by linarith only [hpR])).mpr (by linarith only [hpR])))
          (fun p hp => by linarith only [hw_le4 p (by have := (Finset.mem_filter.mp hp).2; omega)])
  have hprod_nn : 0 ≤ ∏ p ∈ bigPrimes, (1 - nu4 n p) := by
    have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    exact (by positivity : (0 : ℝ) ≤ cE / (Real.log (X : ℝ)) ^ 4).trans hprod_ge
  have hz28_le : (z : ℝ) ^ 28 ≤ (n : ℝ) * ∏ p ∈ bigPrimes, (1 - nu4 n p) := by
    have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hz28 : (z : ℝ) ^ 28 ≤ (X : ℝ) ^ (7 / 8 : ℝ) := by
      have hz32R : (z : ℝ) ^ 32 ≤ (X : ℝ) := by exact_mod_cast hz32
      have h1 := Real.rpow_le_rpow (by positivity) hz32R (by norm_num : (0 : ℝ) ≤ 7 / 8)
      rw [← Real.rpow_natCast (z : ℝ) 32, ← Real.rpow_mul (Nat.cast_nonneg z)] at h1
      simpa only [show ((32 : ℕ) : ℝ) * (7 / 8 : ℝ) = ((28 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h1
    have hlog_bd := hXlogR (X : ℝ) hXlog
    have hXsplit : (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have hz28_cE : (z : ℝ) ^ 28 ≤ (X : ℝ) * (cE / (Real.log (X : ℝ)) ^ 4) := by
      rw [← mul_div_assoc, le_div_iff₀ (pow_pos hlogX 4)]
      calc (z : ℝ) ^ 28 * (Real.log (X : ℝ)) ^ 4
          ≤ (X : ℝ) ^ (7 / 8 : ℝ) * (cE * (X : ℝ) ^ (1 / 8 : ℝ)) :=
            mul_le_mul hz28 hlog_bd (by positivity) (by positivity)
        _ = (X : ℝ) * cE := by linear_combination cE * hXsplit
    have hXnR : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hXn
    calc (z : ℝ) ^ 28 ≤ (X : ℝ) * (cE / (Real.log (X : ℝ)) ^ 4) := hz28_cE
      _ ≤ (n : ℝ) * ∏ p ∈ bigPrimes, (1 - nu4 n p) :=
          mul_le_mul hXnR hprod_ge (by positivity) (Nat.cast_nonneg n)
  have hnp1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    push_cast; linarith only [hn1]
  have hmean_up : (∑ m ∈ Finset.range (n + 1), FareyBrun.box P (fun p => if hit p m then 1 else 0) k2) ≤
      ((n + 1 : ℕ) : ℝ) * FareyBrun.box P (nu4 n) k2 + ((choices P k2).card : ℝ) * (z : ℝ) ^ 6 := by
    have h := (abs_le.mp hmean).2
    have heq : (∑ u ∈ Finset.range (n + 1),
          FareyBrun.box P (fun p => @ite ℝ (hit p u) (Classical.propDecidable _) 1 0) k2) =
        ∑ m ∈ Finset.range (n + 1), FareyBrun.box P (fun p => if hit p m then 1 else 0) k2 :=
      Finset.sum_congr rfl fun m _ => congrArg (fun f => FareyBrun.box P f k2) (funext fun p => by split_ifs <;> rfl)
    linarith only [h, heq]
  have hrem : ((choices P k2).card : ℝ) * (z : ℝ) ^ 6 ≤ (z : ℝ) ^ 28 := by
    calc ((choices P k2).card : ℝ) * (z : ℝ) ^ 6
        ≤ (z : ℝ) ^ 22 * (z : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hcard_ch (by positivity)
      _ = (z : ℝ) ^ 28 := by ring
  calc (({m ∈ Finset.range (n + 1) | z < m.minFac ∧ z < (m + 2).minFac ∧
          z < (n - m).minFac ∧ z < (n - m + 2).minFac}).card : ℝ)
      ≤ ∑ m ∈ Finset.range (n + 1), FareyBrun.box P (fun p => if hit p m then 1 else 0) k2 := hpoint
    _ ≤ ((n + 1 : ℕ) : ℝ) * FareyBrun.box P (nu4 n) k2 + ((choices P k2).card : ℝ) * (z : ℝ) ^ 6 := hmean_up
    _ ≤ (2 * (n : ℝ)) * ((∏ p ∈ bigPrimes, (1 - nu4 n p)) * (165 / 100 : ℝ)) + (z : ℝ) ^ 28 := by
        apply add_le_add _ hrem
        have hbox0 : 0 ≤ FareyBrun.box P (nu4 n) k2 :=
          Finset.prod_nonneg fun j _ => even_truncation_nonneg _ _ (fun p hp => by
            have hgt := rough4Blocks_gt B1 z j p hp
            have hpR : (4096 : ℝ) ≤ p := by exact_mod_cast (by omega : 4096 ≤ p)
            exact ⟨by dsimp [nu4]; positivity,
              (hw_le4 p (by omega)).trans ((div_le_one (by linarith only [hpR])).mpr (by linarith only [hpR]))⟩) _
        exact mul_le_mul hnp1 (hbox_up.trans (mul_le_mul_of_nonneg_left hexp049 hprod_nn)) hbox0 (by positivity)
    _ ≤ (33 / 10 : ℝ) * (n : ℝ) * (∏ p ∈ bigPrimes, (1 - nu4 n p)) + (n : ℝ) * (∏ p ∈ bigPrimes, (1 - nu4 n p)) := by
        linarith only [hz28_le]
    _ ≤ 5 * (n : ℝ) * (∏ p ∈ bigPrimes, (1 - nu4 n p)) := by
        have : 0 ≤ (n : ℝ) * ∏ p ∈ bigPrimes, (1 - nu4 n p) := mul_nonneg (Nat.cast_nonneg _) hprod_nn
        nlinarith only [this]

/-! ### Section 3: Closed-form 1D barrier and prime-by-prime block Buchstab sieve -/

private lemma exp_poly6_bounds {r : ℝ} (hr : |r| ≤ 1) :
    let p := 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120
    let err := |r| ^ 6 * (7 / 4320 : ℝ)
    p - err ≤ Real.exp r ∧ Real.exp r ≤ p + err := by
  intro p err
  have hb := Real.exp_bound hr (show (0 : ℕ) < 6 by norm_num)
  have hsum : (∑ m ∈ Finset.range 6, r ^ m / (m.factorial : ℝ)) = p := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, p]
    norm_num
  have herr : |r| ^ 6 * (((6 : ℕ).succ : ℝ) / ((6 : ℕ).factorial * (6 : ℕ))) = err := by
    dsimp [err]; norm_num [Nat.factorial]
  rw [hsum, herr, abs_le] at hb
  exact ⟨by linarith only [hb.1], by linarith only [hb.2]⟩

private lemma exp_upper_nat {x e_hi : ℝ} (m : ℕ) (hr : |x - (m : ℝ)| ≤ 1)
    (hsum : (27182818286 / 10000000000 : ℝ) ^ m *
      (1 + (x - m) + (x - m) ^ 2 / 2 + (x - m) ^ 3 / 6 + (x - m) ^ 4 / 24 +
        (x - m) ^ 5 / 120 + |x - m| ^ 6 * (7 / 4320 : ℝ)) ≤ e_hi) :
    Real.exp x ≤ e_hi := by
  have hx : x = (m : ℝ) + (x - m) := by ring
  rw [hx, Real.exp_add]
  have hm : Real.exp (m : ℝ) ≤ (27182818286 / 10000000000 : ℝ) ^ m := by
    rw [show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) m
  have hr_up := (exp_poly6_bounds hr).2
  exact (mul_le_mul hm hr_up (Real.exp_pos _).le (by positivity)).trans hsum

private lemma exp_upper_neg_nat {x e_hi : ℝ} (m : ℕ) (hr : |x + (m : ℝ)| ≤ 1)
    (hsum : ((27182818283 / 10000000000 : ℝ) ^ m)⁻¹ *
      (1 + (x + m) + (x + m) ^ 2 / 2 + (x + m) ^ 3 / 6 + (x + m) ^ 4 / 24 +
        (x + m) ^ 5 / 120 + |x + m| ^ 6 * (7 / 4320 : ℝ)) ≤ e_hi) :
    Real.exp x ≤ e_hi := by
  have hx : x = -(m : ℝ) + (x + m) := by ring
  rw [hx, Real.exp_add, Real.exp_neg]
  have hm : (Real.exp (m : ℝ))⁻¹ ≤ ((27182818283 / 10000000000 : ℝ) ^ m)⁻¹ := by
    rw [show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) m)
  have hr_up := (exp_poly6_bounds hr).2
  exact (mul_le_mul hm hr_up (Real.exp_pos _).le (by positivity)).trans hsum

private lemma exp_lower_neg_nat {x e_lo : ℝ} (m : ℕ) (hr : |x + (m : ℝ)| ≤ 1)
    (hsum : e_lo ≤ ((27182818286 / 10000000000 : ℝ) ^ m)⁻¹ *
      (1 + (x + m) + (x + m) ^ 2 / 2 + (x + m) ^ 3 / 6 + (x + m) ^ 4 / 24 +
        (x + m) ^ 5 / 120 - |x + m| ^ 6 * (7 / 4320 : ℝ))) :
    e_lo ≤ Real.exp x := by
  have hx : x = -(m : ℝ) + (x + m) := by ring
  rw [hx, Real.exp_add, Real.exp_neg]
  have hm : ((27182818286 / 10000000000 : ℝ) ^ m)⁻¹ ≤ (Real.exp (m : ℝ))⁻¹ := by
    rw [show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) m)
  have hr_lo := (exp_poly6_bounds hr).1
  have h1 : ((27182818286 / 10000000000 : ℝ) ^ m)⁻¹ *
      (1 + (x + m) + (x + m) ^ 2 / 2 + (x + m) ^ 3 / 6 + (x + m) ^ 4 / 24 +
        (x + m) ^ 5 / 120 - |x + m| ^ 6 * (7 / 4320 : ℝ)) ≤
      ((27182818286 / 10000000000 : ℝ) ^ m)⁻¹ * Real.exp (x + m) :=
    mul_le_mul_of_nonneg_left hr_lo (by positivity)
  have h2 : ((27182818286 / 10000000000 : ℝ) ^ m)⁻¹ * Real.exp (x + m) ≤
      (Real.exp (m : ℝ))⁻¹ * Real.exp (x + m) :=
    mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
  exact hsum.trans (h1.trans h2)

private lemma rpow33_32_le {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (h : x ^ 33 ≤ q ^ 32) :
    x ^ (33 / 32 : ℝ) ≤ q := by
  have h1 := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 1 / 32 by norm_num)
  rw [← Real.rpow_natCast x 33, ← Real.rpow_natCast q 32, ← Real.rpow_mul hx, ← Real.rpow_mul hq] at h1
  simpa only [show ((33 : ℕ) : ℝ) * (1 / 32 : ℝ) = (33 / 32 : ℝ) by norm_num,
    show ((32 : ℕ) : ℝ) * (1 / 32 : ℝ) = (1 : ℝ) by norm_num, Real.rpow_one] using h1

private lemma le_rpow33_32 {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (h : p ^ 32 ≤ x ^ 33) :
    p ≤ x ^ (33 / 32 : ℝ) := by
  have h1 := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ 1 / 32 by norm_num)
  rw [← Real.rpow_natCast x 33, ← Real.rpow_natCast p 32, ← Real.rpow_mul hx, ← Real.rpow_mul hp] at h1
  simpa only [show ((33 : ℕ) : ℝ) * (1 / 32 : ℝ) = (33 / 32 : ℝ) by norm_num,
    show ((32 : ℕ) : ℝ) * (1 / 32 : ℝ) = (1 : ℝ) by norm_num, Real.rpow_one] using h1

private def sieveRho : ℝ := 24 / 25
private def sieveR : ℝ := 10001 / 9600

private noncomputable def F_bar (s : ℝ) : ℝ :=
  if (21 / 5 : ℝ) ≤ s then 1 + 45 * Real.exp (-(7 / 5 : ℝ) * s)
  else (99 / 20 : ℝ) / s ^ (33 / 32 : ℝ)

private noncomputable def f_bar (s : ℝ) : ℝ :=
  max 0 (1 - 45 * Real.exp (-(7 / 5 : ℝ) * s))

private lemma f_bar_nonneg (s : ℝ) : 0 ≤ f_bar s := le_max_left _ _

private lemma f_bar_le_one (s : ℝ) : f_bar s ≤ 1 := by
  unfold f_bar
  exact max_le (by norm_num) (by linarith only [Real.exp_pos (-(7 / 5 : ℝ) * s)])

private lemma f_bar_mono : Monotone f_bar := by
  intro a b hab
  unfold f_bar
  refine max_le_max_left 0 ?_
  have : Real.exp (-(7 / 5 : ℝ) * b) ≤ Real.exp (-(7 / 5 : ℝ) * a) :=
    Real.exp_le_exp.mpr (by linarith only [hab])
  linarith only [this]

private lemma f_bar_eq_zero_of_le {s : ℝ} (hs : s ≤ 271 / 100) : f_bar s = 0 := by
  unfold f_bar
  apply max_eq_left
  have h1 : (4501 / 200000 : ℝ) ≤ Real.exp (-(7 / 5 : ℝ) * (271 / 100 : ℝ)) :=
    exp_lower_neg_nat 4 (by norm_num) (by norm_num)
  have h2 : Real.exp (-(7 / 5 : ℝ) * (271 / 100 : ℝ)) ≤ Real.exp (-(7 / 5 : ℝ) * s) :=
    Real.exp_le_exp.mpr (by linarith only [hs])
  linarith only [h1, h2]

private lemma F_bar_seam :
    1 + 45 * Real.exp (-(7 / 5 : ℝ) * (21 / 5 : ℝ)) ≤ (99 / 20 : ℝ) / (21 / 5 : ℝ) ^ (33 / 32 : ℝ) := by
  have he : Real.exp (-(7 / 5 : ℝ) * (21 / 5 : ℝ)) ≤ 559 / 200000 :=
    exp_upper_neg_nat 6 (by norm_num) (by norm_num)
  have hq : (21 / 5 : ℝ) ^ (33 / 32 : ℝ) ≤ 43927 / 10000 :=
    rpow33_32_le (by norm_num) (by norm_num) (by norm_num)
  have hd : (99 / 20 : ℝ) / (43927 / 10000 : ℝ) ≤ (99 / 20 : ℝ) / (21 / 5 : ℝ) ^ (33 / 32 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hq
  linarith only [he, hd]

private lemma F_bar_ge_one {s : ℝ} (hs : 0 < s) : 1 ≤ F_bar s := by
  unfold F_bar
  split_ifs with h
  · linarith only [Real.exp_pos (-(7 / 5 : ℝ) * s)]
  · push Not at h
    have hrp : s ^ (33 / 32 : ℝ) ≤ (21 / 5 : ℝ) ^ (33 / 32 : ℝ) :=
      Real.rpow_le_rpow hs.le h.le (by norm_num)
    have h1 : (99 / 20 : ℝ) / (21 / 5 : ℝ) ^ (33 / 32 : ℝ) ≤ (99 / 20 : ℝ) / s ^ (33 / 32 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hs _) hrp
    linarith only [F_bar_seam, h1, Real.exp_pos (-(7 / 5 : ℝ) * (21 / 5 : ℝ))]

private lemma F_bar_anti {s1 s2 : ℝ} (hs1 : 0 < s1) (hle : s1 ≤ s2) : F_bar s2 ≤ F_bar s1 := by
  unfold F_bar
  split_ifs with h2 h1 h1
  · have : Real.exp (-(7 / 5 : ℝ) * s2) ≤ Real.exp (-(7 / 5 : ℝ) * s1) :=
      Real.exp_le_exp.mpr (by linarith only [hle])
    linarith only [this]
  · push Not at h1
    have hex : Real.exp (-(7 / 5 : ℝ) * s2) ≤ Real.exp (-(7 / 5 : ℝ) * (21 / 5 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [h2])
    have hrp : s1 ^ (33 / 32 : ℝ) ≤ (21 / 5 : ℝ) ^ (33 / 32 : ℝ) :=
      Real.rpow_le_rpow hs1.le h1.le (by norm_num)
    have hd : (99 / 20 : ℝ) / (21 / 5 : ℝ) ^ (33 / 32 : ℝ) ≤ (99 / 20 : ℝ) / s1 ^ (33 / 32 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hs1 _) hrp
    linarith only [hex, F_bar_seam, hd]
  · exfalso; linarith only [hle, h1, h2]
  · exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hs1 _)
      (Real.rpow_le_rpow hs1.le hle (by norm_num))

private lemma barrier_u34_const :
    Real.exp (-(49 / 200 : ℝ)) * sieveR + Real.exp (7 / 5 : ℝ) * (sieveR - 1) ≤ 1 := by
  have h1 : Real.exp (-(49 / 200 : ℝ)) ≤ 156541 / 200000 :=
    exp_upper_neg_nat 0 (by norm_num) (by norm_num)
  have h2 : Real.exp (7 / 5 : ℝ) ≤ 2027601 / 500000 :=
    exp_upper_nat 1 (by norm_num) (by norm_num)
  dsimp [sieveR]; linarith only [h1, h2]

private lemma barrier_u2_cell {s u v e1 e2 qv : ℝ}
    (hu : 504 / 125 ≤ u) (hv : v < 21 / 5 ∨ v = 21 / 5)
    (hsu : u ≤ s) (hsv : s ≤ v) (hs_lt : s < 21 / 5)
    (he1 : Real.exp (-(7 / 5 : ℝ) * (u / sieveRho)) ≤ e1)
    (he2 : Real.exp (-(7 / 5 : ℝ) * (u - 1)) ≤ e2)
    (_hqv : 0 < qv) (hrp : v ^ (33 / 32 : ℝ) ≤ qv)
    (hnum : (1 + 45 * e1) * sieveR - max 0 (1 - 45 * e2) * (sieveR - 1) ≤ (99 / 20 : ℝ) / qv) :
    F_bar (s / sieveRho) * sieveR - f_bar (s - 1) * (sieveR - 1) ≤ F_bar s := by
  have _ := hv
  have hs0 : 0 < s := by linarith only [hu, hsu]
  have hsr : (21 / 5 : ℝ) ≤ s / sieveRho := by dsimp [sieveRho]; linarith only [hu, hsu]
  have hFsr : F_bar (s / sieveRho) ≤ 1 + 45 * e1 := by
    rw [F_bar, ite_eq_left hsr]
    have h1 : Real.exp (-(7 / 5 : ℝ) * (s / sieveRho)) ≤ Real.exp (-(7 / 5 : ℝ) * (u / sieveRho)) :=
      Real.exp_le_exp.mpr (by dsimp [sieveRho]; linarith only [hsu])
    linarith only [h1, he1]
  have hf : max 0 (1 - 45 * e2) ≤ f_bar (s - 1) := by
    unfold f_bar
    apply max_le_max_left 0
    have h1 : Real.exp (-(7 / 5 : ℝ) * (s - 1)) ≤ Real.exp (-(7 / 5 : ℝ) * (u - 1)) :=
      Real.exp_le_exp.mpr (by linarith only [hsu])
    linarith only [h1, he2]
  have hFs : (99 / 20 : ℝ) / qv ≤ F_bar s := by
    rw [F_bar, ite_eq_right (not_le_of_gt hs_lt)]
    have h1 : s ^ (33 / 32 : ℝ) ≤ qv := (Real.rpow_le_rpow hs0.le hsv (by norm_num)).trans hrp
    exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hs0 _) h1
  have hR0 : 0 ≤ sieveR := by dsimp [sieveR]; norm_num
  have hRm1 : 0 ≤ sieveR - 1 := by dsimp [sieveR]; norm_num
  nlinarith only [hFsr, hf, hFs, hnum, hR0, hRm1]

private lemma barrier_u2 {s : ℝ} (hlo : 504 / 125 ≤ s) (hhi : s < 21 / 5) :
    F_bar (s / sieveRho) * sieveR - f_bar (s - 1) * (sieveR - 1) ≤ F_bar s := by
  by_cases h1 : s ≤ 2039 / 500
  · exact barrier_u2_cell (u := 504 / 125) (v := 2039 / 500) (e1 := 559 / 200000)
      (e2 := 14339 / 1000000) (qv := 10653 / 2500)
      (by norm_num) (Or.inl (by norm_num)) hlo h1 hhi
      (exp_upper_neg_nat 6 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
      (exp_upper_neg_nat 4 (by norm_num) (by norm_num))
      (by norm_num) (rpow33_32_le (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
  · by_cases h2 : s ≤ 1029 / 250
    · exact barrier_u2_cell (u := 2039 / 500) (v := 1029 / 250) (e1 := 1307 / 500000)
        (e2 := 2689 / 200000) (qv := 43021 / 10000)
        (by norm_num) (Or.inl (by norm_num)) (by linarith only [h1]) h2 hhi
        (exp_upper_neg_nat 6 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
        (exp_upper_neg_nat 4 (by norm_num) (by norm_num))
        (by norm_num) (rpow33_32_le (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
    · by_cases h3 : s ≤ 2073 / 500
      · exact barrier_u2_cell (u := 1029 / 250) (v := 2073 / 500) (e1 := 2473 / 1000000)
          (e2 := 3187 / 250000) (qv := 8669 / 2000)
          (by norm_num) (Or.inl (by norm_num)) (by linarith only [h2]) h3 hhi
          (exp_upper_neg_nat 6 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
          (exp_upper_neg_nat 4 (by norm_num) (by norm_num))
          (by norm_num) (rpow33_32_le (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
      · by_cases h4 : s ≤ 521 / 125
        · exact barrier_u2_cell (u := 2073 / 500) (v := 521 / 125) (e1 := 2367 / 1000000)
            (e2 := 191 / 15625) (qv := 21791 / 5000)
            (by norm_num) (Or.inl (by norm_num)) (by linarith only [h3]) h4 hhi
            (exp_upper_neg_nat 6 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
            (exp_upper_neg_nat 4 (by norm_num) (by norm_num))
            (by norm_num) (rpow33_32_le (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
        · by_cases h5 : s ≤ 523 / 125
          · exact barrier_u2_cell (u := 521 / 125) (v := 523 / 125) (e1 := 573 / 250000)
              (e2 := 11853 / 1000000) (qv := 21877 / 5000)
              (by norm_num) (Or.inl (by norm_num)) (by linarith only [h4]) h5 hhi
              (exp_upper_neg_nat 6 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
              (exp_upper_neg_nat 4 (by norm_num) (by norm_num))
              (by norm_num) (rpow33_32_le (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
          · by_cases h6 : s ≤ 1049 / 250
            · exact barrier_u2_cell (u := 523 / 125) (v := 1049 / 250) (e1 := 7 / 3125)
                (e2 := 11591 / 1000000) (qv := 10971 / 2500)
                (by norm_num) (Or.inl (by norm_num)) (by linarith only [h5]) h6 hhi
                (exp_upper_neg_nat 6 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
                (exp_upper_neg_nat 4 (by norm_num) (by norm_num))
                (by norm_num) (rpow33_32_le (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
            · exact barrier_u2_cell (u := 1049 / 250) (v := 21 / 5) (e1 := 2201 / 1000000)
                (e2 := 5699 / 500000) (qv := 43927 / 10000)
                (by norm_num) (Or.inr rfl) (by linarith only [h6]) hhi.le hhi
                (exp_upper_neg_nat 6 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
                (exp_upper_neg_nat 4 (by norm_num) (by norm_num))
                (by norm_num) (rpow33_32_le (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)

private lemma F_bar_step_R {s : ℝ} (hs : 1 ≤ s) :
    F_bar (s / sieveRho) * sieveR - f_bar (s - 1) * (sieveR - 1) ≤ F_bar s := by
  have hs0 : 0 < s := by linarith only [hs]
  by_cases h1 : s < 504 / 125
  · have hsr : s / sieveRho < 21 / 5 := by dsimp [sieveRho]; linarith only [h1]
    have hlt : s < 21 / 5 := by linarith only [h1]
    rw [F_bar, ite_eq_right (not_le_of_gt hsr), F_bar, ite_eq_right (not_le_of_gt hlt)]
    have hrho0 : 0 < sieveRho := by dsimp [sieveRho]; norm_num
    have hdiv : (s / sieveRho) ^ (33 / 32 : ℝ) = s ^ (33 / 32 : ℝ) / sieveRho ^ (33 / 32 : ℝ) :=
      Real.div_rpow hs0.le hrho0.le _
    have hfac : sieveRho ^ (33 / 32 : ℝ) * sieveR ≤ 1 := by
      have hrp : sieveRho ^ (33 / 32 : ℝ) ≤ (sieveR)⁻¹ :=
        rpow33_32_le (by dsimp [sieveRho]; norm_num) (by dsimp [sieveR]; norm_num) (by dsimp [sieveRho, sieveR]; norm_num)
      have hRpos : 0 < sieveR := by dsimp [sieveR]; norm_num
      have hm := mul_le_mul_of_nonneg_right hrp hRpos.le
      rwa [inv_mul_cancel₀ hRpos.ne'] at hm
    have hterm : (99 / 20 : ℝ) / (s / sieveRho) ^ (33 / 32 : ℝ) * sieveR ≤ (99 / 20 : ℝ) / s ^ (33 / 32 : ℝ) := by
      rw [hdiv, div_div_eq_mul_div]
      have hnn : 0 ≤ (99 / 20 : ℝ) / s ^ (33 / 32 : ℝ) := by positivity
      calc ((99 / 20 : ℝ) * sieveRho ^ (33 / 32 : ℝ)) / s ^ (33 / 32 : ℝ) * sieveR
          = ((99 / 20 : ℝ) / s ^ (33 / 32 : ℝ)) * (sieveRho ^ (33 / 32 : ℝ) * sieveR) := by ring
        _ ≤ ((99 / 20 : ℝ) / s ^ (33 / 32 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hfac hnn
        _ = _ := by ring
    have hf0 : 0 ≤ f_bar (s - 1) * (sieveR - 1) := mul_nonneg (f_bar_nonneg _) (by dsimp [sieveR]; norm_num)
    linarith only [hterm, hf0]
  · push Not at h1
    by_cases h2 : s < 21 / 5
    · exact barrier_u2 h1 h2
    · push Not at h2
      have hsr : (21 / 5 : ℝ) ≤ s / sieveRho := by dsimp [sieveRho]; linarith only [h2]
      rw [F_bar, ite_eq_left hsr, F_bar, ite_eq_left h2]
      have hf : 1 - 45 * Real.exp (-(7 / 5 : ℝ) * (s - 1)) ≤ f_bar (s - 1) := le_max_right _ _
      have hRm1 : 0 ≤ sieveR - 1 := by dsimp [sieveR]; norm_num
      have he_pos : 0 < Real.exp (-(7 / 5 : ℝ) * s) := Real.exp_pos _
      have he1 : Real.exp (-(7 / 5 : ℝ) * (s / sieveRho)) =
          Real.exp (-(7 / 5 : ℝ) * s) * Real.exp (-(7 / 5 : ℝ) * s * (1 / sieveRho - 1)) := by
        rw [← Real.exp_add]; congr 1; dsimp [sieveRho]; ring
      have he2 : Real.exp (-(7 / 5 : ℝ) * (s - 1)) = Real.exp (-(7 / 5 : ℝ) * s) * Real.exp (7 / 5 : ℝ) := by
        rw [← Real.exp_add]; congr 1; ring
      have hdec : Real.exp (-(7 / 5 : ℝ) * s * (1 / sieveRho - 1)) ≤ Real.exp (-(49 / 200 : ℝ)) := by
        apply Real.exp_le_exp.mpr; dsimp [sieveRho]; linarith only [h2]
      have hcomb : Real.exp (-(7 / 5 : ℝ) * s * (1 / sieveRho - 1)) * sieveR +
          Real.exp (7 / 5 : ℝ) * (sieveR - 1) ≤ 1 := by
        have hR0 : 0 ≤ sieveR := by dsimp [sieveR]; norm_num
        nlinarith only [hdec, barrier_u34_const, hR0]
      have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 45 * Real.exp (-(7 / 5 : ℝ) * s) by positivity)
      nlinarith only [hf, hRm1, he1, he2, hmul]

private lemma barrier_l1_nonneg {s : ℝ} (hs : 271 / 100 ≤ s) :
    0 ≤ f_bar (s / sieveRho) * sieveR - F_bar (s - 1) * (sieveR - 1) := by
  have h1 : 1 - 45 * (3843 / 200000 : ℝ) ≤ f_bar (s / sieveRho) := by
    unfold f_bar
    refine le_trans ?_ (le_max_right _ _)
    have he : Real.exp (-(7 / 5 : ℝ) * ((271 / 100 : ℝ) / sieveRho)) ≤ 3843 / 200000 :=
      exp_upper_neg_nat 4 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num)
    have hdec : Real.exp (-(7 / 5 : ℝ) * (s / sieveRho)) ≤
        Real.exp (-(7 / 5 : ℝ) * ((271 / 100 : ℝ) / sieveRho)) :=
      Real.exp_le_exp.mpr (by dsimp [sieveRho]; linarith only [hs])
    linarith only [he, hdec]
  have h2 : F_bar (s - 1) ≤ (99 / 20 : ℝ) / (17389 / 10000 : ℝ) := by
    have ha := F_bar_anti (show (0 : ℝ) < 171 / 100 by norm_num) (by linarith only [hs] : (171 / 100 : ℝ) ≤ s - 1)
    have hF171 : F_bar (171 / 100 : ℝ) = (99 / 20 : ℝ) / (171 / 100 : ℝ) ^ (33 / 32 : ℝ) := by
      rw [F_bar, ite_eq_right (by norm_num)]
    have hp : (17389 / 10000 : ℝ) ≤ (171 / 100 : ℝ) ^ (33 / 32 : ℝ) :=
      le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)
    exact ha.trans (hF171.le.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp))
  have hR0 : 0 ≤ sieveR := by dsimp [sieveR]; norm_num
  have hRm1 : 0 ≤ sieveR - 1 := by dsimp [sieveR]; norm_num
  have hnum : 0 ≤ (1 - 45 * (3843 / 200000 : ℝ)) * sieveR - ((99 / 20 : ℝ) / (17389 / 10000 : ℝ)) * (sieveR - 1) := by
    dsimp [sieveR]; norm_num
  nlinarith only [h1, h2, hR0, hRm1, hnum]

private lemma barrier_l1_cell {s u v eav ediff pu : ℝ}
    (hu : 271 / 100 ≤ u) (hu_lt : u - 1 < 21 / 5)
    (hsu : u ≤ s) (hsv : s ≤ v)
    (heav : Real.exp ((7 / 5 : ℝ) * v) ≤ eav)
    (hediff : Real.exp (-(7 / 5 : ℝ) * u * (1 / sieveRho - 1)) ≤ ediff)
    (hpu0 : 0 < pu) (hpu : pu ≤ (u - 1) ^ (33 / 32 : ℝ))
    (hnum : ((99 / 20 : ℝ) / pu - 1) * (sieveR - 1) * eav + 45 * sieveR * ediff ≤ 45) :
    1 - 45 * Real.exp (-(7 / 5 : ℝ) * s) ≤ f_bar (s / sieveRho) * sieveR - F_bar (s - 1) * (sieveR - 1) := by
  have hu1 : 0 < u - 1 := by linarith only [hu]
  have hF : F_bar (s - 1) ≤ (99 / 20 : ℝ) / pu := by
    have ha := F_bar_anti hu1 (by linarith only [hsu] : u - 1 ≤ s - 1)
    have hFu : F_bar (u - 1) = (99 / 20 : ℝ) / (u - 1) ^ (33 / 32 : ℝ) := by
      rw [F_bar, ite_eq_right (not_le_of_gt hu_lt)]
    exact ha.trans (hFu.le.trans (div_le_div_of_nonneg_left (by norm_num) hpu0 hpu))
  have hf : 1 - 45 * Real.exp (-(7 / 5 : ℝ) * (s / sieveRho)) ≤ f_bar (s / sieveRho) := le_max_right _ _
  have he_pos : 0 < Real.exp (-(7 / 5 : ℝ) * s) := Real.exp_pos _
  have he_inv : Real.exp (-(7 / 5 : ℝ) * s) * Real.exp ((7 / 5 : ℝ) * s) = 1 := by
    rw [← Real.exp_add]; simp
  have he_split : Real.exp (-(7 / 5 : ℝ) * (s / sieveRho)) =
      Real.exp (-(7 / 5 : ℝ) * s) * Real.exp (-(7 / 5 : ℝ) * s * (1 / sieveRho - 1)) := by
    rw [← Real.exp_add]; congr 1; dsimp [sieveRho]; ring
  have h1 : Real.exp ((7 / 5 : ℝ) * s) ≤ eav :=
    (Real.exp_le_exp.mpr (by linarith only [hsv])).trans heav
  have h2 : Real.exp (-(7 / 5 : ℝ) * s * (1 / sieveRho - 1)) ≤ ediff :=
    (Real.exp_le_exp.mpr (by dsimp [sieveRho]; linarith only [hsu])).trans hediff
  have hFge1 : 1 ≤ F_bar (s - 1) := F_bar_ge_one (by linarith only [hu, hsu])
  have hRm1 : 0 ≤ sieveR - 1 := by dsimp [sieveR]; norm_num
  have hR0 : 0 ≤ sieveR := by dsimp [sieveR]; norm_num
  have hterm1 : (F_bar (s - 1) - 1) * (sieveR - 1) * Real.exp ((7 / 5 : ℝ) * s) ≤
      ((99 / 20 : ℝ) / pu - 1) * (sieveR - 1) * eav := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hF]) hRm1) h1
      (Real.exp_pos _).le (mul_nonneg (by linarith only [hFge1, hF]) hRm1)
  have hcomb : (F_bar (s - 1) - 1) * (sieveR - 1) * Real.exp ((7 / 5 : ℝ) * s) +
      45 * sieveR * Real.exp (-(7 / 5 : ℝ) * s * (1 / sieveRho - 1)) ≤ 45 := by
    nlinarith only [hterm1, h2, hnum, hR0]
  have hmul := mul_le_mul_of_nonneg_left hcomb he_pos.le
  have hrew : Real.exp (-(7 / 5 : ℝ) * s) *
      ((F_bar (s - 1) - 1) * (sieveR - 1) * Real.exp ((7 / 5 : ℝ) * s) +
        45 * sieveR * Real.exp (-(7 / 5 : ℝ) * s * (1 / sieveRho - 1))) =
      (F_bar (s - 1) - 1) * (sieveR - 1) + 45 * sieveR * Real.exp (-(7 / 5 : ℝ) * (s / sieveRho)) := by
    rw [he_split]; linear_combination ((F_bar (s - 1) - 1) * (sieveR - 1)) * he_inv
  rw [hrew] at hmul
  nlinarith only [hf, hR0, hmul]

private lemma barrier_l1_lo {s : ℝ} (hlo : 271 / 100 ≤ s) (hhi : s ≤ 21 / 5) :
    1 - 45 * Real.exp (-(7 / 5 : ℝ) * s) ≤ f_bar (s / sieveRho) * sieveR - F_bar (s - 1) * (sieveR - 1) := by
  by_cases h1 : s ≤ 293 / 100
  · exact barrier_l1_cell (u := 271 / 100) (v := 293 / 100) (eav := 60461089 / 1000000)
      (ediff := 853779 / 1000000) (pu := 17389 / 10000) (by norm_num) (by norm_num) hlo h1
      (exp_upper_nat 4 (by norm_num) (by norm_num))
      (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
      (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
  · by_cases h2 : s ≤ 157 / 50
    · exact barrier_l1_cell (u := 293 / 100) (v := 157 / 50) (eav := 20281437 / 250000)
        (ediff := 210723 / 250000) (pu := 197 / 100) (by norm_num) (by norm_num) (by linarith only [h1]) h2
        (exp_upper_nat 4 (by norm_num) (by norm_num))
        (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
        (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
    · by_cases h3 : s ≤ 167 / 50
      · exact barrier_l1_cell (u := 157 / 50) (v := 167 / 50) (eav := 1677186 / 15625)
          (ediff := 83263 / 100000) (pu := 10957 / 5000) (by norm_num) (by norm_num) (by linarith only [h2]) h3
          (exp_upper_nat 5 (by norm_num) (by norm_num))
          (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
          (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
      · by_cases h4 : s ≤ 88 / 25
        · exact barrier_l1_cell (u := 167 / 50) (v := 88 / 25) (eav := 13810303 / 100000)
            (ediff := 205743 / 250000) (pu := 2403 / 1000) (by norm_num) (by norm_num) (by linarith only [h3]) h4
            (exp_upper_nat 5 (by norm_num) (by norm_num))
            (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
            (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
        · by_cases h5 : s ≤ 92 / 25
          · exact barrier_l1_cell (u := 88 / 25) (v := 92 / 25) (eav := 172776699 / 1000000)
              (ediff := 101797 / 125000) (pu := 12969 / 5000) (by norm_num) (by norm_num) (by linarith only [h4]) h5
              (exp_upper_nat 5 (by norm_num) (by norm_num))
              (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
              (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
          · by_cases h6 : s ≤ 381 / 100
            · exact barrier_l1_cell (u := 92 / 25) (v := 381 / 100) (eav := 103632707 / 500000)
                (ediff := 806811 / 1000000) (pu := 13819 / 5000) (by norm_num) (by norm_num) (by linarith only [h5]) h6
                (exp_upper_nat 5 (by norm_num) (by norm_num))
                (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
                (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
            · by_cases h7 : s ≤ 393 / 100
              · exact barrier_l1_cell (u := 381 / 100) (v := 393 / 100) (eav := 245183803 / 1000000)
                  (ediff := 200179 / 250000) (pu := 14511 / 5000) (by norm_num) (by norm_num) (by linarith only [h6]) h7
                  (exp_upper_nat 6 (by norm_num) (by norm_num))
                  (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
                  (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
              · by_cases h8 : s ≤ 403 / 100
                · exact barrier_l1_cell (u := 393 / 100) (v := 403 / 100) (eav := 141013231 / 500000)
                    (ediff := 79513 / 100000) (pu := 30301 / 10000) (by norm_num) (by norm_num) (by linarith only [h7]) h8
                    (exp_upper_nat 6 (by norm_num) (by norm_num))
                    (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
                    (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
                · by_cases h9 : s ≤ 103 / 25
                  · exact barrier_l1_cell (u := 403 / 100) (v := 103 / 25) (eav := 79974329 / 250000)
                      (ediff := 395253 / 500000) (pu := 3921 / 1250) (by norm_num) (by norm_num) (by linarith only [h8]) h9
                      (exp_upper_nat 6 (by norm_num) (by norm_num))
                      (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
                      (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
                  · exact barrier_l1_cell (u := 103 / 25) (v := 21 / 5) (eav := 357809243 / 1000000)
                      (ediff := 393183 / 500000) (pu := 32329 / 10000) (by norm_num) (by norm_num) (by linarith only [h9]) hhi
                      (exp_upper_nat 6 (by norm_num) (by norm_num))
                      (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
                      (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)

private lemma barrier_l1_mid {s : ℝ} (hlo : 21 / 5 ≤ s) (hhi : s ≤ 116 / 25) :
    1 - 45 * Real.exp (-(7 / 5 : ℝ) * s) ≤ f_bar (s / sieveRho) * sieveR - F_bar (s - 1) * (sieveR - 1) := by
  by_cases h1 : s ≤ 427 / 100
  · exact barrier_l1_cell (u := 21 / 5) (v := 427 / 100) (eav := 197325139 / 500000)
      (ediff := 156541 / 200000) (pu := 2074 / 625) (by norm_num) (by norm_num) hlo h1
      (exp_upper_nat 6 (by norm_num) (by norm_num))
      (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
      (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
  · by_cases h2 : s ≤ 433 / 100
    · exact barrier_l1_cell (u := 427 / 100) (v := 433 / 100) (eav := 214616523 / 500000)
        (ediff := 194879 / 250000) (pu := 33933 / 10000) (by norm_num) (by norm_num) (by linarith only [h1]) h2
        (exp_upper_nat 6 (by norm_num) (by norm_num))
        (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
        (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
    · by_cases h3 : s ≤ 439 / 100
      · exact barrier_l1_cell (u := 433 / 100) (v := 439 / 100) (eav := 466846263 / 1000000)
          (ediff := 97099 / 125000) (pu := 1383 / 400) (by norm_num) (by norm_num) (by linarith only [h2]) h3
          (exp_upper_nat 6 (by norm_num) (by norm_num))
          (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
          (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
      · by_cases h4 : s ≤ 111 / 25
        · exact barrier_l1_cell (u := 439 / 100) (v := 111 / 25) (eav := 125174111 / 250000)
            (ediff := 387039 / 500000) (pu := 17609 / 5000) (by norm_num) (by norm_num) (by linarith only [h3]) h4
            (exp_upper_nat 6 (by norm_num) (by norm_num))
            (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
            (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
        · by_cases h5 : s ≤ 449 / 100
          · exact barrier_l1_cell (u := 111 / 25) (v := 449 / 100) (eav := 268500531 / 500000)
              (ediff := 48239 / 62500) (pu := 17877 / 5000) (by norm_num) (by norm_num) (by linarith only [h4]) h5
              (exp_upper_nat 6 (by norm_num) (by norm_num))
              (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
              (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
          · by_cases h6 : s ≤ 227 / 50
            · exact barrier_l1_cell (u := 449 / 100) (v := 227 / 50) (eav := 575938121 / 1000000)
                (ediff := 96197 / 125000) (pu := 3629 / 1000) (by norm_num) (by norm_num) (by linarith only [h5]) h6
                (exp_upper_nat 6 (by norm_num) (by norm_num))
                (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
                (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
            · by_cases h7 : s ≤ 459 / 100
              · exact barrier_l1_cell (u := 227 / 50) (v := 459 / 100) (eav := 617698551 / 1000000)
                  (ediff := 383667 / 500000) (pu := 18413 / 5000) (by norm_num) (by norm_num) (by linarith only [h6]) h7
                  (exp_upper_nat 6 (by norm_num) (by norm_num))
                  (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
                  (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
              · exact barrier_l1_cell (u := 459 / 100) (v := 116 / 25) (eav := 331243571 / 500000)
                  (ediff := 7651 / 10000) (pu := 18681 / 5000) (by norm_num) (by norm_num) (by linarith only [h7]) hhi
                  (exp_upper_nat 6 (by norm_num) (by norm_num))
                  (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
                  (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)

private lemma barrier_l1_hi {s : ℝ} (hlo : 116 / 25 ≤ s) (hhi : s ≤ 26 / 5) :
    1 - 45 * Real.exp (-(7 / 5 : ℝ) * s) ≤ f_bar (s / sieveRho) * sieveR - F_bar (s - 1) * (sieveR - 1) := by
  by_cases h1 : s ≤ 469 / 100
  · exact barrier_l1_cell (u := 116 / 25) (v := 469 / 100) (eav := 710524359 / 1000000)
      (ediff := 762871 / 1000000) (pu := 37899 / 10000) (by norm_num) (by norm_num) hlo h1
      (exp_upper_nat 7 (by norm_num) (by norm_num))
      (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
      (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
  · by_cases h2 : s ≤ 237 / 50
    · exact barrier_l1_cell (u := 469 / 100) (v := 237 / 50) (eav := 762041493 / 1000000)
        (ediff := 15213 / 20000) (pu := 9609 / 2500) (by norm_num) (by norm_num) (by linarith only [h1]) h2
        (exp_upper_nat 7 (by norm_num) (by norm_num))
        (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
        (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
    · by_cases h3 : s ≤ 479 / 100
      · exact barrier_l1_cell (u := 237 / 50) (v := 479 / 100) (eav := 817295117 / 1000000)
          (ediff := 379217 / 500000) (pu := 38973 / 10000) (by norm_num) (by norm_num) (by linarith only [h2]) h3
          (exp_upper_nat 7 (by norm_num) (by norm_num))
          (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
          (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
      · by_cases h4 : s ≤ 97 / 20
        · exact barrier_l1_cell (u := 479 / 100) (v := 97 / 20) (eav := 222228397 / 250000)
            (ediff := 30249 / 40000) (pu := 39511 / 10000) (by norm_num) (by norm_num) (by linarith only [h3]) h4
            (exp_upper_nat 7 (by norm_num) (by norm_num))
            (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
            (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
        · by_cases h5 : s ≤ 491 / 100
          · exact barrier_l1_cell (u := 97 / 20) (v := 491 / 100) (eav := 241702019 / 250000)
              (ediff := 753583 / 1000000) (pu := 10039 / 2500) (by norm_num) (by norm_num) (by linarith only [h4]) h5
              (exp_upper_nat 7 (by norm_num) (by norm_num))
              (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
              (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
          · by_cases h6 : s ≤ 249 / 50
            · exact barrier_l1_cell (u := 491 / 100) (v := 249 / 50) (eav := 1066353327 / 1000000)
                (ediff := 15019 / 20000) (pu := 20401 / 5000) (by norm_num) (by norm_num) (by linarith only [h5]) h6
                (exp_upper_nat 7 (by norm_num) (by norm_num))
                (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
                (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
            · by_cases h7 : s ≤ 507 / 100
              · exact barrier_l1_cell (u := 249 / 50) (v := 507 / 100) (eav := 302386391 / 250000)
                  (ediff := 74789 / 100000) (pu := 8311 / 2000) (by norm_num) (by norm_num) (by linarith only [h6]) h7
                  (exp_upper_nat 7 (by norm_num) (by norm_num))
                  (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
                  (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
              · by_cases h8 : s ≤ 519 / 100
                · exact barrier_l1_cell (u := 507 / 100) (v := 519 / 100) (eav := 715407899 / 500000)
                    (ediff := 371987 / 500000) (pu := 10631 / 2500) (by norm_num) (by norm_num) (by linarith only [h7]) h8
                    (exp_upper_nat 7 (by norm_num) (by norm_num))
                    (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
                    (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)
                · exact barrier_l1_cell (u := 519 / 100) (v := 26 / 5) (eav := 725494059 / 500000)
                    (ediff := 23087 / 31250) (pu := 21909 / 5000) (by norm_num) (by norm_num) (by linarith only [h8]) hhi
                    (exp_upper_nat 7 (by norm_num) (by norm_num))
                    (exp_upper_neg_nat 0 (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num))
                    (by norm_num) (le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)) (by dsimp [sieveR]; norm_num)

private lemma f_bar_step_R {s : ℝ} (hs : 271 / 100 ≤ s) :
    f_bar s ≤ f_bar (s / sieveRho) * sieveR - F_bar (s - 1) * (sieveR - 1) := by
  unfold f_bar
  apply max_le (barrier_l1_nonneg hs)
  by_cases h1 : s ≤ 21 / 5
  · exact barrier_l1_lo hs h1
  · by_cases h2 : s ≤ 116 / 25
    · exact barrier_l1_mid (by linarith only [h1]) h2
    · by_cases h3 : s ≤ 26 / 5
      · exact barrier_l1_hi (by linarith only [h2]) h3
      · push Not at h3
        have hsm1 : (21 / 5 : ℝ) ≤ s - 1 := by linarith only [h3]
        have hF : F_bar (s - 1) = 1 + 45 * Real.exp (-(7 / 5 : ℝ) * (s - 1)) := by
          rw [F_bar, ite_eq_left hsm1]
        have hf : 1 - 45 * Real.exp (-(7 / 5 : ℝ) * (s / sieveRho)) ≤ f_bar (s / sieveRho) := le_max_right _ _
        have hR0 : 0 ≤ sieveR := by dsimp [sieveR]; norm_num
        have he_pos : 0 < Real.exp (-(7 / 5 : ℝ) * s) := Real.exp_pos _
        have he1 : Real.exp (-(7 / 5 : ℝ) * (s / sieveRho)) =
            Real.exp (-(7 / 5 : ℝ) * s) * Real.exp (-(7 / 5 : ℝ) * s * (1 / sieveRho - 1)) := by
          rw [← Real.exp_add]; congr 1; dsimp [sieveRho]; ring
        have he2 : Real.exp (-(7 / 5 : ℝ) * (s - 1)) = Real.exp (-(7 / 5 : ℝ) * s) * Real.exp (7 / 5 : ℝ) := by
          rw [← Real.exp_add]; congr 1; ring
        have hdec : Real.exp (-(7 / 5 : ℝ) * s * (1 / sieveRho - 1)) ≤ Real.exp (-(49 / 200 : ℝ)) := by
          apply Real.exp_le_exp.mpr; dsimp [sieveRho]; linarith only [h3]
        have hcomb : Real.exp (-(7 / 5 : ℝ) * s * (1 / sieveRho - 1)) * sieveR +
            Real.exp (7 / 5 : ℝ) * (sieveR - 1) ≤ 1 := by
          nlinarith only [hdec, barrier_u34_const, hR0]
        have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 45 * Real.exp (-(7 / 5 : ℝ) * s) by positivity)
        rw [hF]; nlinarith only [hf, hR0, he1, he2, hmul]

private lemma F_bar_step {s u : ℝ} (hs : 1 ≤ s) (hu1 : 1 ≤ u) (huR : u ≤ sieveR) :
    F_bar (s / sieveRho) * u - f_bar (s - 1) * (u - 1) ≤ F_bar s := by
  have hs0 : 0 < s := by linarith only [hs]
  have h1 : F_bar (s / sieveRho) ≤ F_bar s :=
    F_bar_anti hs0 (by dsimp [sieveRho]; linarith only [hs])
  have hR := F_bar_step_R hs
  have hRm1 : 0 < sieveR - 1 := by dsimp [sieveR]; norm_num
  have ht0 : 0 ≤ (u - 1) / (sieveR - 1) := div_nonneg (by linarith only [hu1]) hRm1.le
  have ht1 : 0 ≤ (sieveR - u) / (sieveR - 1) := div_nonneg (by linarith only [huR]) hRm1.le
  have hcomb : F_bar (s / sieveRho) * u - f_bar (s - 1) * (u - 1) =
      ((sieveR - u) / (sieveR - 1)) * F_bar (s / sieveRho) +
      ((u - 1) / (sieveR - 1)) * (F_bar (s / sieveRho) * sieveR - f_bar (s - 1) * (sieveR - 1)) := by
    field_simp [hRm1.ne']; ring
  have hsum : ((sieveR - u) / (sieveR - 1)) * F_bar s + ((u - 1) / (sieveR - 1)) * F_bar s = F_bar s := by
    field_simp [hRm1.ne']; ring
  rw [hcomb, ← hsum]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ht1) (mul_le_mul_of_nonneg_left hR ht0)

private lemma f_bar_step {s u : ℝ} (hs : 271 / 100 ≤ s) (hu1 : 1 ≤ u) (huR : u ≤ sieveR) :
    f_bar s ≤ f_bar (s / sieveRho) * u - F_bar (s - 1) * (u - 1) := by
  have h1 : f_bar s ≤ f_bar (s / sieveRho) :=
    f_bar_mono (by dsimp [sieveRho]; linarith only [hs])
  have hR := f_bar_step_R hs
  have hRm1 : 0 < sieveR - 1 := by dsimp [sieveR]; norm_num
  have ht0 : 0 ≤ (u - 1) / (sieveR - 1) := div_nonneg (by linarith only [hu1]) hRm1.le
  have ht1 : 0 ≤ (sieveR - u) / (sieveR - 1) := div_nonneg (by linarith only [huR]) hRm1.le
  have hcomb : f_bar (s / sieveRho) * u - F_bar (s - 1) * (u - 1) =
      ((sieveR - u) / (sieveR - 1)) * f_bar (s / sieveRho) +
      ((u - 1) / (sieveR - 1)) * (f_bar (s / sieveRho) * sieveR - F_bar (s - 1) * (sieveR - 1)) := by
    field_simp [hRm1.ne']; ring
  have hsum : ((sieveR - u) / (sieveR - 1)) * f_bar s + ((u - 1) / (sieveR - 1)) * f_bar s = f_bar s := by
    field_simp [hRm1.ne']; ring
  rw [hcomb, ← hsum]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ht1) (mul_le_mul_of_nonneg_left hR ht0)

private lemma barrier_at_15_4 :
    (1 / 4 : ℝ) ≤ 2 * f_bar (15 / 4) - F_bar (15 / 4) := by
  have he : Real.exp (-(7 / 5 : ℝ) * (15 / 4 : ℝ)) ≤ 82 / 15625 :=
    exp_upper_neg_nat 5 (by norm_num) (by norm_num)
  have hp : (39081 / 10000 : ℝ) ≤ (15 / 4 : ℝ) ^ (33 / 32 : ℝ) :=
    le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)
  have hf : 1 - 45 * (82 / 15625 : ℝ) ≤ f_bar (15 / 4) :=
    (show 1 - 45 * (82 / 15625 : ℝ) ≤ 1 - 45 * Real.exp (-(7 / 5 : ℝ) * (15 / 4 : ℝ)) by
      linarith only [he]).trans (le_max_right _ _)
  have hF : F_bar (15 / 4) ≤ (99 / 20 : ℝ) / (39081 / 10000 : ℝ) := by
    rw [F_bar, ite_eq_right (by norm_num)]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
  linarith only [hf, hF]

private def evalSieve (D : Finset (Finset ℕ)) (w : ℕ → ℝ) : ℝ :=
  ∑ s ∈ D, ((-1 : ℝ) ^ s.card) * ∏ p ∈ s, w p

mutual
private noncomputable def sieveU (tier : ℕ → ℕ) : List ℕ → ℝ → Finset (Finset ℕ)
  | [], _ => {∅}
  | p :: rest, b =>
    if sieveRho ^ tier p ≤ b then
      sieveU tier rest b ∪ (sieveL tier rest (b - sieveRho ^ tier p)).image (insert p)
    else
      sieveU tier rest b

private noncomputable def sieveL (tier : ℕ → ℕ) : List ℕ → ℝ → Finset (Finset ℕ)
  | [], _ => {∅}
  | p :: rest, b =>
    if (271 / 100 : ℝ) * sieveRho ^ tier p ≤ b then
      sieveL tier rest b ∪ (sieveU tier rest (b - sieveRho ^ tier p)).image (insert p)
    else
      ∅
end

private lemma sieve_subset_mem (tier : ℕ → ℕ) :
    ∀ (ps : List ℕ) (b : ℝ),
      (∀ s ∈ sieveU tier ps b, ∀ q ∈ s, q ∈ ps) ∧
      (∀ s ∈ sieveL tier ps b, ∀ q ∈ s, q ∈ ps)
  | [], _ => by
    simp only [sieveU, sieveL, Finset.mem_singleton]
    exact ⟨fun s hs q hq => by subst hs; simp at hq, fun s hs q hq => by subst hs; simp at hq⟩
  | p :: rest, b => by
    have ih1 := sieve_subset_mem tier rest b
    have ih2 := sieve_subset_mem tier rest (b - sieveRho ^ tier p)
    constructor
    · intro s hs q hq
      rw [sieveU] at hs
      split_ifs at hs with hc
      · rcases Finset.mem_union.mp hs with h1 | h2
        · exact List.mem_cons_of_mem p (ih1.1 s h1 q hq)
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
          rcases Finset.mem_insert.mp hq with rfl | hqt
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem p (ih2.2 t ht q hqt)
      · exact List.mem_cons_of_mem p (ih1.1 s hs q hq)
    · intro s hs q hq
      rw [sieveL] at hs
      split_ifs at hs with hc
      · rcases Finset.mem_union.mp hs with h1 | h2
        · exact List.mem_cons_of_mem p (ih1.2 s h1 q hq)
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
          rcases Finset.mem_insert.mp hq with rfl | hqt
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem p (ih2.1 t ht q hqt)
      · simp at hs

private lemma evalSieve_union_insert {D1 D2 : Finset (Finset ℕ)} {p : ℕ} {w : ℕ → ℝ}
    (h1 : ∀ s ∈ D1, p ∉ s) (h2 : ∀ s ∈ D2, p ∉ s) :
    evalSieve (D1 ∪ D2.image (insert p)) w = evalSieve D1 w - w p * evalSieve D2 w := by
  have hdisj : Disjoint D1 (D2.image (insert p)) := by
    refine Finset.disjoint_left.mpr fun s hs1 hs2 => ?_
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs2
    exact h1 _ hs1 (Finset.mem_insert_self p t)
  have hinj : Set.InjOn (insert p) (D2 : Set (Finset ℕ)) := by
    intro s hs t ht heq
    have hs' : p ∉ s := h2 s hs
    have ht' : p ∉ t := h2 t ht
    ext q
    by_cases hqp : q = p
    · subst hqp; simp [hs', ht']
    · have hmem := Finset.ext_iff.mp heq q
      simp [Finset.mem_insert, hqp] at hmem
      exact hmem
  unfold evalSieve
  rw [Finset.sum_union hdisj, Finset.sum_image hinj, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  have hpns : p ∉ s := h2 s hs
  rw [Finset.card_insert_of_notMem hpns, Finset.prod_insert hpns, pow_succ]
  ring

private lemma evalSieve_sieveU_cons (tier : ℕ → ℕ) {p : ℕ} {rest : List ℕ} (hp : p ∉ rest)
    (b : ℝ) (w : ℕ → ℝ) :
    evalSieve (sieveU tier (p :: rest) b) w =
      if sieveRho ^ tier p ≤ b then
        evalSieve (sieveU tier rest b) w - w p * evalSieve (sieveL tier rest (b - sieveRho ^ tier p)) w
      else
        evalSieve (sieveU tier rest b) w := by
  rw [sieveU]
  split_ifs with hc
  · exact evalSieve_union_insert
      (fun s hs hps => hp ((sieve_subset_mem tier rest b).1 s hs p hps))
      (fun s hs hps => hp ((sieve_subset_mem tier rest (b - sieveRho ^ tier p)).2 s hs p hps))
  · rfl

private lemma evalSieve_sieveL_cons (tier : ℕ → ℕ) {p : ℕ} {rest : List ℕ} (hp : p ∉ rest)
    (b : ℝ) (w : ℕ → ℝ) :
    evalSieve (sieveL tier (p :: rest) b) w =
      if (271 / 100 : ℝ) * sieveRho ^ tier p ≤ b then
        evalSieve (sieveL tier rest b) w - w p * evalSieve (sieveU tier rest (b - sieveRho ^ tier p)) w
      else
        0 := by
  rw [sieveL]
  split_ifs with hc
  · exact evalSieve_union_insert
      (fun s hs hps => hp ((sieve_subset_mem tier rest b).2 s hs p hps))
      (fun s hs hps => hp ((sieve_subset_mem tier rest (b - sieveRho ^ tier p)).1 s hs p hps))
  · simp [evalSieve]

private lemma sieve_support (tier : ℕ → ℕ) {z : ℝ} (hz : 1 ≤ z) :
    ∀ (ps : List ℕ), (∀ p ∈ ps, (p : ℝ) ≤ z ^ (sieveRho ^ tier p)) →
      ∀ (b : ℝ), 0 ≤ b →
        (∀ s ∈ sieveU tier ps b, (∏ q ∈ s, (q : ℝ)) ≤ z ^ b) ∧
        (∀ s ∈ sieveL tier ps b, (∏ q ∈ s, (q : ℝ)) ≤ z ^ b)
  | [], _, b, hb => by
    have h1 : (1 : ℝ) ≤ z ^ b := Real.one_le_rpow hz hb
    simp only [sieveU, sieveL, Finset.mem_singleton]
    exact ⟨fun s hs => by subst hs; simpa using h1, fun s hs => by subst hs; simpa using h1⟩
  | p :: rest, hle, b, hb => by
    have hrest : ∀ q ∈ rest, (q : ℝ) ≤ z ^ (sieveRho ^ tier q) := fun q hq => hle q (List.mem_cons_of_mem p hq)
    have hp_le : (p : ℝ) ≤ z ^ (sieveRho ^ tier p) := hle p List.mem_cons_self
    have ih1 := sieve_support tier hz rest hrest b hb
    have hstep0 : 0 ≤ sieveRho ^ tier p := by dsimp [sieveRho]; positivity
    have hz0 : 0 < z := by linarith only [hz]
    constructor
    · intro s hs
      rw [sieveU] at hs
      split_ifs at hs with hc
      · rcases Finset.mem_union.mp hs with h1 | h2
        · exact ih1.1 s h1
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
          have ht_le := (sieve_support tier hz rest hrest (b - sieveRho ^ tier p) (by linarith only [hc])).2 t ht
          by_cases hpt : p ∈ t
          · rw [Finset.insert_eq_of_mem hpt]
            exact ht_le.trans (Real.rpow_le_rpow_of_exponent_le hz (by linarith only [hstep0]))
          · rw [Finset.prod_insert hpt]
            calc (p : ℝ) * ∏ q ∈ t, (q : ℝ)
                ≤ z ^ (sieveRho ^ tier p) * z ^ (b - sieveRho ^ tier p) :=
                  mul_le_mul hp_le ht_le (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
              _ = z ^ b := by rw [← Real.rpow_add hz0]; congr 1; ring
      · exact ih1.1 s hs
    · intro s hs
      rw [sieveL] at hs
      split_ifs at hs with hc
      · rcases Finset.mem_union.mp hs with h1 | h2
        · exact ih1.2 s h1
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h2
          have hbc : 0 ≤ b - sieveRho ^ tier p := by linarith only [hc, hstep0]
          have ht_le := (sieve_support tier hz rest hrest (b - sieveRho ^ tier p) hbc).1 t ht
          by_cases hpt : p ∈ t
          · rw [Finset.insert_eq_of_mem hpt]
            exact ht_le.trans (Real.rpow_le_rpow_of_exponent_le hz (by linarith only [hstep0]))
          · rw [Finset.prod_insert hpt]
            calc (p : ℝ) * ∏ q ∈ t, (q : ℝ)
                ≤ z ^ (sieveRho ^ tier p) * z ^ (b - sieveRho ^ tier p) :=
                  mul_le_mul hp_le ht_le (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
              _ = z ^ b := by rw [← Real.rpow_add hz0]; congr 1; ring
      · simp at hs

private lemma sieve_pointwise (tier : ℕ → ℕ) :
    ∀ (ps : List ℕ), ps.Nodup →
      ∀ (x : ℕ → ℝ), (∀ p ∈ ps, x p = 0 ∨ x p = 1) →
      ∀ (b : ℝ),
        evalSieve (sieveL tier ps b) x ≤ ∏ p ∈ ps.toFinset, (1 - x p) ∧
        ∏ p ∈ ps.toFinset, (1 - x p) ≤ evalSieve (sieveU tier ps b) x
  | [], _, _, _, _ => by simp [evalSieve, sieveU, sieveL]
  | p :: rest, hnd, x, hx, b => by
    rw [List.nodup_cons] at hnd
    have hrest_x : ∀ q ∈ rest, x q = 0 ∨ x q = 1 := fun q hq => hx q (List.mem_cons_of_mem p hq)
    have hpx := hx p List.mem_cons_self
    have ih1 := sieve_pointwise tier rest hnd.2 x hrest_x b
    have ih2 := sieve_pointwise tier rest hnd.2 x hrest_x (b - sieveRho ^ tier p)
    have hprod : ∏ q ∈ (p :: rest).toFinset, (1 - x q) = (1 - x p) * ∏ q ∈ rest.toFinset, (1 - x q) := by
      rw [List.toFinset_cons, Finset.prod_insert (by simpa [List.mem_toFinset] using hnd.1)]
    have hprod_nn : 0 ≤ ∏ q ∈ rest.toFinset, (1 - x q) :=
      Finset.prod_nonneg fun q hq => by
        rcases hrest_x q (List.mem_toFinset.mp hq) with h0 | h1 <;> linarith
    rw [hprod, evalSieve_sieveL_cons tier hnd.1, evalSieve_sieveU_cons tier hnd.1]
    constructor
    · split_ifs
      · rcases hpx with h0 | h1
        · rw [h0]; linarith only [ih1.1]
        · rw [h1]; linarith only [ih1.1, ih2.2]
      · rcases hpx with h0 | h1
        · rw [h0]; linarith only [hprod_nn]
        · rw [h1]; norm_num
    · split_ifs
      · rcases hpx with h0 | h1
        · rw [h0]; linarith only [ih1.2]
        · rw [h1]; linarith only [ih1.2, ih2.1]
      · rcases hpx with h0 | h1
        · rw [h0]; linarith only [ih1.2]
        · rw [h1]; linarith only [ih1.2, hprod_nn]

private lemma list_split_pred (P : ℕ → Bool) :
    ∀ l : List ℕ, ∃ J tail : List ℕ,
      J ++ tail = l ∧ (∀ q ∈ J, P q = true) ∧ (∀ t0 ts, tail = t0 :: ts → P t0 = false)
  | [] => ⟨[], [], rfl, fun _ h => by simp at h, fun _ _ h => by cases h⟩
  | a :: rest => by
    cases ha : P a with
    | false => exact ⟨[], a :: rest, rfl, fun _ h => by simp at h, fun t0 ts h => by cases h; exact ha⟩
    | true =>
      obtain ⟨J, tail, hsp, hJ, hT⟩ := list_split_pred P rest
      refine ⟨a :: J, tail, by simp [hsp], fun q hq => ?_, hT⟩
      rcases List.mem_cons.mp hq with rfl | hqr
      · exact ha
      · exact hJ q hqr

private lemma sieveU_block_unroll (tier : ℕ → ℕ) (k0 : ℕ) (b : ℝ) (hb : sieveRho ^ k0 ≤ b)
    (w : ℕ → ℝ) (c : ℝ) :
    ∀ (J tail : List ℕ), (J ++ tail).Nodup →
      (∀ p ∈ J, tier p = k0) →
      (∀ p ∈ J, 0 ≤ w p) →
      (∀ J' : List ℕ, J'.IsSuffix J → J' ≠ J →
        c * (∏ q ∈ (J' ++ tail).toFinset, (1 - w q)) ≤
          evalSieve (sieveL tier (J' ++ tail) (b - sieveRho ^ k0)) w) →
      evalSieve (sieveU tier (J ++ tail) b) w ≤
        evalSieve (sieveU tier tail b) w -
          c * ((∏ q ∈ tail.toFinset, (1 - w q)) - ∏ q ∈ (J ++ tail).toFinset, (1 - w q))
  | [], tail, _, _, _, _ => by simp
  | p :: J', tail, hnd, htier, hw, hL => by
    rw [List.cons_append, List.nodup_cons] at hnd
    have htp : tier p = k0 := htier p List.mem_cons_self
    have hstep := evalSieve_sieveU_cons tier hnd.1 b w
    rw [htp, ite_eq_left hb] at hstep
    have ih := sieveU_block_unroll tier k0 b hb w c J' tail hnd.2
      (fun q hq => htier q (List.mem_cons_of_mem p hq))
      (fun q hq => hw q (List.mem_cons_of_mem p hq))
      (fun J'' hsuf _ => hL J'' (hsuf.trans (List.suffix_cons p J'))
        (fun heq => by have h1 := congrArg List.length heq; have h2 := hsuf.length_le; simp at h1; omega))
    have hLp := hL J' (List.suffix_cons p J') (fun heq => by have h1 := congrArg List.length heq; simp at h1)
    have hwp : 0 ≤ w p := hw p List.mem_cons_self
    have hV : (∏ q ∈ (p :: (J' ++ tail)).toFinset, (1 - w q)) =
        (1 - w p) * ∏ q ∈ (J' ++ tail).toFinset, (1 - w q) := by
      rw [List.toFinset_cons, Finset.prod_insert (by simpa [List.mem_toFinset] using hnd.1)]
    rw [List.cons_append, hstep, hV]
    nlinarith only [ih, mul_le_mul_of_nonneg_left hLp hwp]

private lemma sieveL_block_unroll (tier : ℕ → ℕ) (k0 : ℕ) (b : ℝ) (hb : (271 / 100 : ℝ) * sieveRho ^ k0 ≤ b)
    (w : ℕ → ℝ) (c : ℝ) :
    ∀ (J tail : List ℕ), (J ++ tail).Nodup →
      (∀ p ∈ J, tier p = k0) →
      (∀ p ∈ J, 0 ≤ w p) →
      (∀ J' : List ℕ, J'.IsSuffix J → J' ≠ J →
        evalSieve (sieveU tier (J' ++ tail) (b - sieveRho ^ k0)) w ≤
          c * (∏ q ∈ (J' ++ tail).toFinset, (1 - w q))) →
      evalSieve (sieveL tier tail b) w -
          c * ((∏ q ∈ tail.toFinset, (1 - w q)) - ∏ q ∈ (J ++ tail).toFinset, (1 - w q)) ≤
        evalSieve (sieveL tier (J ++ tail) b) w
  | [], tail, _, _, _, _ => by simp
  | p :: J', tail, hnd, htier, hw, hU => by
    rw [List.cons_append, List.nodup_cons] at hnd
    have htp : tier p = k0 := htier p List.mem_cons_self
    have hstep := evalSieve_sieveL_cons tier hnd.1 b w
    rw [htp, ite_eq_left hb] at hstep
    have ih := sieveL_block_unroll tier k0 b hb w c J' tail hnd.2
      (fun q hq => htier q (List.mem_cons_of_mem p hq))
      (fun q hq => hw q (List.mem_cons_of_mem p hq))
      (fun J'' hsuf _ => hU J'' (hsuf.trans (List.suffix_cons p J'))
        (fun heq => by have h1 := congrArg List.length heq; have h2 := hsuf.length_le; simp at h1; omega))
    have hUp := hU J' (List.suffix_cons p J') (fun heq => by have h1 := congrArg List.length heq; simp at h1)
    have hwp : 0 ≤ w p := hw p List.mem_cons_self
    have hV : (∏ q ∈ (p :: (J' ++ tail)).toFinset, (1 - w q)) =
        (1 - w p) * ∏ q ∈ (J' ++ tail).toFinset, (1 - w q) := by
      rw [List.toFinset_cons, Finset.prod_insert (by simpa [List.mem_toFinset] using hnd.1)]
    rw [List.cons_append, hstep, hV]
    nlinarith only [ih, mul_le_mul_of_nonneg_left hUp hwp]

private lemma sieve_expectation (tier : ℕ → ℕ) (w : ℕ → ℝ) :
    ∀ (N : ℕ) (ps : List ℕ), ps.length ≤ N →
      ps.Nodup →
      List.Pairwise (fun p q => tier p ≤ tier q) ps →
      (∀ p ∈ ps, 0 ≤ w p ∧ w p < 1) →
      (∀ k : ℕ, (∏ p ∈ ps.toFinset.filter (fun p => tier p = k), (1 - w p))⁻¹ ≤ sieveR) →
      ∀ (k : ℕ), (∀ p ∈ ps, k ≤ tier p) →
        (∀ b : ℝ, sieveRho ^ k ≤ b →
          evalSieve (sieveU tier ps b) w ≤ F_bar (b / sieveRho ^ k) * ∏ p ∈ ps.toFinset, (1 - w p)) ∧
        (∀ b : ℝ, 0 ≤ b →
          f_bar (b / sieveRho ^ k) * ∏ p ∈ ps.toFinset, (1 - w p) ≤ evalSieve (sieveL tier ps b) w) := by
  intro N
  induction N with
  | zero =>
    intro ps hlen _ _ _ _ k _
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    have hrho_pos : 0 < sieveRho ^ k := by dsimp [sieveRho]; positivity
    simp only [evalSieve, sieveU, sieveL, List.toFinset_nil, Finset.prod_empty, mul_one,
      Finset.sum_singleton, Finset.card_empty, pow_zero]
    exact ⟨fun b hb => F_bar_ge_one (div_pos (hrho_pos.trans_le hb) hrho_pos),
      fun b _ => f_bar_le_one _⟩
  | succ N ih =>
    intro ps hlen hnd hsort hw hblk k hk
    cases ps with
    | nil =>
      have hrho_pos : 0 < sieveRho ^ k := by dsimp [sieveRho]; positivity
      simp only [evalSieve, sieveU, sieveL, List.toFinset_nil, Finset.prod_empty, mul_one,
        Finset.sum_singleton, Finset.card_empty, pow_zero]
      exact ⟨fun b hb => F_bar_ge_one (div_pos (hrho_pos.trans_le hb) hrho_pos),
        fun b _ => f_bar_le_one _⟩
    | cons p0 rest0 =>
      let k0 := tier p0
      have hkk0 : k ≤ k0 := hk p0 List.mem_cons_self
      have hrho_pos : ∀ m : ℕ, 0 < sieveRho ^ m := fun m => by dsimp [sieveRho]; positivity
      have hrho_anti : sieveRho ^ k0 ≤ sieveRho ^ k :=
        pow_le_pow_of_le_one (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num) hkk0
      obtain ⟨J, tail, hsplit, hJ_pred, htail_pred⟩ :=
        list_split_pred (fun q => decide (tier q = k0)) (p0 :: rest0)
      have hJ_ne : J ≠ [] := by
        intro hnil
        rw [hnil, List.nil_append] at hsplit
        have hfalse := htail_pred p0 rest0 hsplit
        simp [k0] at hfalse
      have hJ_tier : ∀ q ∈ J, tier q = k0 := fun q hq => by simpa using hJ_pred q hq
      have hnd_split : (J ++ tail).Nodup := by rwa [hsplit]
      have hsort_split : List.Pairwise (fun a b => tier a ≤ tier b) (J ++ tail) := by rwa [hsplit]
      have htail_tier : ∀ q ∈ tail, k0 + 1 ≤ tier q := by
        intro q hq
        have hqps : q ∈ p0 :: rest0 := by rw [← hsplit]; exact List.mem_append_right J hq
        have hge : k0 ≤ tier q := by
          rcases List.mem_cons.mp hqps with rfl | hqr
          · exact le_rfl
          · exact (List.pairwise_cons.mp hsort).1 q hqr
        have hne : tier q ≠ k0 := by
          cases htw : tail with
          | nil => rw [htw] at hq; simp at hq
          | cons t0 ts =>
            have ht0_ne : tier t0 ≠ k0 := by simpa using htail_pred t0 ts htw
            have htail_sort : List.Pairwise (fun a b => tier a ≤ tier b) (t0 :: ts) := by
              rw [← htw]; exact (List.pairwise_append.mp hsort_split).2.1
            have ht0_ge : k0 ≤ tier t0 := by
              have ht0ps : t0 ∈ p0 :: rest0 := by rw [← hsplit]; exact List.mem_append_right J (htw ▸ List.mem_cons_self)
              rcases List.mem_cons.mp ht0ps with rfl | htr
              · exact le_rfl
              · exact (List.pairwise_cons.mp hsort).1 t0 htr
            rw [htw] at hq
            rcases List.mem_cons.mp hq with rfl | hqts
            · exact ht0_ne
            · have := (List.pairwise_cons.mp htail_sort).1 q hqts; omega
        omega
      have hsub_ih : ∀ (l : List ℕ), l.IsSuffix (p0 :: rest0) → l ≠ p0 :: rest0 →
          ∀ (m : ℕ), (∀ q ∈ l, m ≤ tier q) →
          (∀ b : ℝ, sieveRho ^ m ≤ b →
            evalSieve (sieveU tier l b) w ≤ F_bar (b / sieveRho ^ m) * ∏ q ∈ l.toFinset, (1 - w q)) ∧
          (∀ b : ℝ, 0 ≤ b →
            f_bar (b / sieveRho ^ m) * ∏ q ∈ l.toFinset, (1 - w q) ≤ evalSieve (sieveL tier l b) w) := by
        intro l hsuf hne m hm
        have hlt : l.length < (p0 :: rest0).length := lt_of_le_of_ne hsuf.length_le fun heq =>
          hne (hsuf.eq_of_length heq)
        have hl_len : l.length ≤ N := by simp at hlt hlen; omega
        have hl_nd : l.Nodup := hnd.sublist hsuf.sublist
        have hl_sort : List.Pairwise (fun a b => tier a ≤ tier b) l := hsort.sublist hsuf.sublist
        have hl_w : ∀ q ∈ l, 0 ≤ w q ∧ w q < 1 := fun q hq => hw q (hsuf.subset hq)
        have hl_blk : ∀ j : ℕ, (∏ q ∈ l.toFinset.filter (fun q => tier q = j), (1 - w q))⁻¹ ≤ sieveR := by
          intro j
          have hsub_f : l.toFinset.filter (fun q => tier q = j) ⊆ (p0 :: rest0).toFinset.filter (fun q => tier q = j) := by
            intro q hq
            obtain ⟨hql, hqj⟩ := Finset.mem_filter.mp hq
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hsuf.subset (List.mem_toFinset.mp hql)), hqj⟩
          have hprod_le : ∏ q ∈ (p0 :: rest0).toFinset.filter (fun q => tier q = j), (1 - w q) ≤
              ∏ q ∈ l.toFinset.filter (fun q => tier q = j), (1 - w q) := by
            rw [← Finset.prod_sdiff hsub_f]
            refine mul_le_of_le_one_left
              (Finset.prod_nonneg fun q hq => sub_nonneg.mpr (hl_w q (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1)).2.le)
              ((fareyProdLe
                (fun q hq => sub_nonneg.mpr (hw q (List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1)).2.le)
                (fun q hq => sub_le_self 1 (hw q (List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1)).1)).trans_eq
                Finset.prod_const_one)
          exact (inv_anti₀ (Finset.prod_pos fun q hq => sub_pos.mpr (hw q (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1)).2) hprod_le).trans (hblk j)
        exact ih l hl_len hl_nd hl_sort hl_w hl_blk m hm
      have htail_suf : tail.IsSuffix (p0 :: rest0) := by rw [← hsplit]; exact List.suffix_append J tail
      have htail_ne : tail ≠ p0 :: rest0 := fun heq => hJ_ne (by
        have hlen_eq : J.length + tail.length = (p0 :: rest0).length := by rw [← List.length_append, hsplit]
        rw [heq] at hlen_eq; exact List.eq_nil_of_length_eq_zero (by omega))
      have hJ_mem : ∀ q ∈ J, q ∈ p0 :: rest0 := fun q hq => by rw [← hsplit]; exact List.mem_append_left tail hq
      have hT_mem : ∀ q ∈ tail, q ∈ p0 :: rest0 := fun q hq => by rw [← hsplit]; exact List.mem_append_right J hq
      have hVps_pos : 0 < ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q) :=
        Finset.prod_pos fun q hq => sub_pos.mpr (hw q (List.mem_toFinset.mp hq)).2
      have hJ_disj : Disjoint J.toFinset tail.toFinset := by
        rw [Finset.disjoint_left]
        intro q hqJ hqT
        exact (List.nodup_append.mp hnd_split).2.2 q (List.mem_toFinset.mp hqJ) q (List.mem_toFinset.mp hqT) rfl
      have hV_split : (∏ q ∈ (p0 :: rest0).toFinset, (1 - w q)) =
          (∏ q ∈ J.toFinset, (1 - w q)) * ∏ q ∈ tail.toFinset, (1 - w q) := by
        rw [← hsplit, List.toFinset_append, Finset.prod_union hJ_disj]
      have hJ_prod_pos : 0 < ∏ q ∈ J.toFinset, (1 - w q) :=
        Finset.prod_pos fun q hq => sub_pos.mpr (hw q (hJ_mem q (List.mem_toFinset.mp hq))).2
      have hJ_prod_le1 : (∏ q ∈ J.toFinset, (1 - w q)) ≤ 1 :=
        (fareyProdLe
          (fun q hq => sub_nonneg.mpr (hw q (hJ_mem q (List.mem_toFinset.mp hq))).2.le)
          (fun q hq => sub_le_self 1 (hw q (hJ_mem q (List.mem_toFinset.mp hq))).1)).trans_eq Finset.prod_const_one
      let u := (∏ q ∈ tail.toFinset, (1 - w q)) / ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q)
      have hu_eq : u = (∏ q ∈ J.toFinset, (1 - w q))⁻¹ := by
        dsimp [u]; rw [hV_split, mul_comm]
        have hTpos : 0 < ∏ q ∈ tail.toFinset, (1 - w q) :=
          Finset.prod_pos fun q hq => sub_pos.mpr (hw q (hT_mem q (List.mem_toFinset.mp hq))).2
        field_simp [hJ_prod_pos.ne', hTpos.ne']
      have hu1 : 1 ≤ u := by rw [hu_eq]; exact (one_le_inv₀ hJ_prod_pos).mpr hJ_prod_le1
      have huR : u ≤ sieveR := by
        rw [hu_eq]
        have hJ_eq : J.toFinset = (p0 :: rest0).toFinset.filter (fun q => tier q = k0) := by
          ext q; simp only [Finset.mem_filter, List.mem_toFinset]
          constructor
          · intro hq; exact ⟨hJ_mem q hq, hJ_tier q hq⟩
          · intro ⟨hqps, hqt⟩
            have hq2 : q ∈ J ++ tail := by rwa [hsplit]
            rcases List.mem_append.mp hq2 with hqJ | hqT
            · exact hqJ
            · have := htail_tier q hqT; omega
        rw [hJ_eq]; exact hblk k0
      have hVtail : ∏ q ∈ tail.toFinset, (1 - w q) = u * ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q) := by
        dsimp [u]; field_simp [hVps_pos.ne']
      have hJw : ∀ q ∈ J, 0 ≤ w q := fun q hq => (hw q (hJ_mem q hq)).1
      constructor
      · intro b hb
        have hb0 : sieveRho ^ k0 ≤ b := hrho_anti.trans hb
        have hs0 : 1 ≤ b / sieveRho ^ k0 := (one_le_div (hrho_pos k0)).mpr hb0
        have htail_U := (hsub_ih tail htail_suf htail_ne (k0 + 1) htail_tier).1 b
          ((pow_le_pow_of_le_one (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num) (Nat.le_succ k0)).trans hb0)
        have hL_rem : ∀ J' : List ℕ, J'.IsSuffix J → J' ≠ J →
            f_bar (b / sieveRho ^ k0 - 1) * (∏ q ∈ (J' ++ tail).toFinset, (1 - w q)) ≤
              evalSieve (sieveL tier (J' ++ tail) (b - sieveRho ^ k0)) w := by
          intro J' hsuf hne
          have hps_suf : (J' ++ tail).IsSuffix (p0 :: rest0) := by
            obtain ⟨t, ht⟩ := hsuf
            exact ⟨t, by rw [← List.append_assoc, ht, hsplit]⟩
          have hps_ne : J' ++ tail ≠ p0 :: rest0 := fun heq => hne (by
            have h1 := congrArg List.length heq
            rw [← hsplit, List.length_append, List.length_append] at h1
            exact hsuf.eq_of_length (by omega))
          have hm : ∀ q ∈ J' ++ tail, k0 ≤ tier q := fun q hq => by
            rcases List.mem_append.mp hq with hq1 | hq2
            · exact (hJ_tier q (hsuf.subset hq1)).ge
            · have := htail_tier q hq2; omega
          have hL1 := (hsub_ih (J' ++ tail) hps_suf hps_ne k0 hm).2 (b - sieveRho ^ k0) (by linarith only [hb0])
          rwa [show (b - sieveRho ^ k0) / sieveRho ^ k0 = b / sieveRho ^ k0 - 1 from
            (by field_simp [(hrho_pos k0).ne'])] at hL1
        have hunroll := sieveU_block_unroll tier k0 b hb0 w (f_bar (b / sieveRho ^ k0 - 1)) J tail
          hnd_split hJ_tier hJw hL_rem
        rw [hsplit] at hunroll
        have hsr_eq : b / sieveRho ^ (k0 + 1) = (b / sieveRho ^ k0) / sieveRho := by
          rw [pow_succ]; field_simp [(hrho_pos k0).ne', (show sieveRho ≠ 0 by dsimp [sieveRho]; norm_num)]
        rw [hsr_eq] at htail_U
        have hstep := F_bar_step hs0 hu1 huR
        have hFmono : F_bar (b / sieveRho ^ k0) ≤ F_bar (b / sieveRho ^ k) :=
          F_bar_anti (div_pos ((hrho_pos k).trans_le hb) (hrho_pos k))
            (div_le_div_of_nonneg_left (by linarith only [hb, hrho_pos k]) (hrho_pos k0) hrho_anti)
        calc evalSieve (sieveU tier (p0 :: rest0) b) w
            ≤ F_bar ((b / sieveRho ^ k0) / sieveRho) * (u * ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q)) -
                f_bar (b / sieveRho ^ k0 - 1) * (u * ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q) - ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q)) := by
              rw [← hVtail]; linarith only [hunroll, htail_U]
          _ = (F_bar ((b / sieveRho ^ k0) / sieveRho) * u - f_bar (b / sieveRho ^ k0 - 1) * (u - 1)) *
                ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q) := by ring
          _ ≤ F_bar (b / sieveRho ^ k0) * ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q) :=
              mul_le_mul_of_nonneg_right hstep hVps_pos.le
          _ ≤ F_bar (b / sieveRho ^ k) * ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q) :=
              mul_le_mul_of_nonneg_right hFmono hVps_pos.le
      · intro b hb
        by_cases hcut : (271 / 100 : ℝ) * sieveRho ^ k0 ≤ b
        · have hs0 : (271 / 100 : ℝ) ≤ b / sieveRho ^ k0 := (le_div_iff₀ (hrho_pos k0)).mpr hcut
          have htail_L := (hsub_ih tail htail_suf htail_ne (k0 + 1) htail_tier).2 b hb
          have hU_rem : ∀ J' : List ℕ, J'.IsSuffix J → J' ≠ J →
              evalSieve (sieveU tier (J' ++ tail) (b - sieveRho ^ k0)) w ≤
                F_bar (b / sieveRho ^ k0 - 1) * (∏ q ∈ (J' ++ tail).toFinset, (1 - w q)) := by
            intro J' hsuf hne
            have hps_suf : (J' ++ tail).IsSuffix (p0 :: rest0) := by
              obtain ⟨t, ht⟩ := hsuf
              exact ⟨t, by rw [← List.append_assoc, ht, hsplit]⟩
            have hps_ne : J' ++ tail ≠ p0 :: rest0 := fun heq => hne (by
              have h1 := congrArg List.length heq
              rw [← hsplit, List.length_append, List.length_append] at h1
              exact hsuf.eq_of_length (by omega))
            have hm : ∀ q ∈ J' ++ tail, k0 ≤ tier q := fun q hq => by
              rcases List.mem_append.mp hq with hq1 | hq2
              · exact (hJ_tier q (hsuf.subset hq1)).ge
              · have := htail_tier q hq2; omega
            have hbm : sieveRho ^ k0 ≤ b - sieveRho ^ k0 := by linarith only [hcut, hrho_pos k0]
            have hU1 := (hsub_ih (J' ++ tail) hps_suf hps_ne k0 hm).1 (b - sieveRho ^ k0) hbm
            rwa [show (b - sieveRho ^ k0) / sieveRho ^ k0 = b / sieveRho ^ k0 - 1 from
              (by field_simp [(hrho_pos k0).ne'])] at hU1
          have hunroll := sieveL_block_unroll tier k0 b hcut w (F_bar (b / sieveRho ^ k0 - 1)) J tail
            hnd_split hJ_tier hJw hU_rem
          rw [hsplit] at hunroll
          have hsr_eq : b / sieveRho ^ (k0 + 1) = (b / sieveRho ^ k0) / sieveRho := by
            rw [pow_succ]; field_simp [(hrho_pos k0).ne', (show sieveRho ≠ 0 by dsimp [sieveRho]; norm_num)]
          rw [hsr_eq] at htail_L
          have hstep := f_bar_step hs0 hu1 huR
          have hfmono : f_bar (b / sieveRho ^ k) ≤ f_bar (b / sieveRho ^ k0) :=
            f_bar_mono (div_le_div_of_nonneg_left hb (hrho_pos k0) hrho_anti)
          calc f_bar (b / sieveRho ^ k) * ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q)
              ≤ f_bar (b / sieveRho ^ k0) * ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q) :=
                mul_le_mul_of_nonneg_right hfmono hVps_pos.le
            _ ≤ (f_bar ((b / sieveRho ^ k0) / sieveRho) * u - F_bar (b / sieveRho ^ k0 - 1) * (u - 1)) *
                  ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q) :=
                mul_le_mul_of_nonneg_right hstep hVps_pos.le
            _ = f_bar ((b / sieveRho ^ k0) / sieveRho) * (u * ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q)) -
                  F_bar (b / sieveRho ^ k0 - 1) * (u * ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q) - ∏ q ∈ (p0 :: rest0).toFinset, (1 - w q)) := by ring
            _ ≤ evalSieve (sieveL tier (p0 :: rest0) b) w := by rw [← hVtail]; linarith only [hunroll, htail_L]
        · push Not at hcut
          have hL0 : evalSieve (sieveL tier (p0 :: rest0) b) w = 0 := by
            rw [evalSieve_sieveL_cons tier (List.nodup_cons.mp hnd).1 b w, ite_eq_right (not_le_of_gt hcut)]
          have hf0 : f_bar (b / sieveRho ^ k) = 0 := by
            apply f_bar_eq_zero_of_le
            have h1 : b / sieveRho ^ k ≤ b / sieveRho ^ k0 :=
              div_le_div_of_nonneg_left hb (hrho_pos k0) hrho_anti
            have h2 : b / sieveRho ^ k0 ≤ 271 / 100 := (div_le_iff₀ (hrho_pos k0)).mpr hcut.le
            exact h1.trans h2
          rw [hL0, hf0, zero_mul]

/-! ### Section 4: Joint singular-series expectation and three-range 1D hybrid sieve -/

private noncomputable def w1 (n p : ℕ) : ℝ :=
  if p ∣ n + 2 then 0
  else if p ∣ n then 1 / ((p : ℝ) - 1)
  else 1 / ((p : ℝ) - 2)

private noncomputable def w12 (n p : ℕ) : ℝ :=
  if p ∣ n + 4 then w1 n p else 0

private noncomputable def wUnion (n p : ℕ) : ℝ :=
  2 * w1 n p - w12 n p

private lemma w1_nonneg (n p : ℕ) (hp : 5 ≤ p) : 0 ≤ w1 n p := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  unfold w1; split_ifs
  · exact le_rfl
  · exact div_nonneg (by norm_num) (by linarith only [hpR])
  · exact div_nonneg (by norm_num) (by linarith only [hpR])

private lemma w1_le_inv_sub_two (n p : ℕ) (hp : 5 ≤ p) : w1 n p ≤ 1 / ((p : ℝ) - 2) := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  unfold w1; split_ifs
  · exact div_nonneg (by norm_num) (by linarith only [hpR])
  · exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [hpR]) (by linarith only [hpR])
  · exact le_rfl

private lemma w12_nonneg (n p : ℕ) (hp : 5 ≤ p) : 0 ≤ w12 n p := by
  unfold w12; split_ifs; exact w1_nonneg n p hp; exact le_rfl

private lemma w12_le_w1 (n p : ℕ) (hp : 5 ≤ p) : w12 n p ≤ w1 n p := by
  unfold w12; split_ifs; exact le_rfl; exact w1_nonneg n p hp

private lemma wUnion_nonneg (n p : ℕ) (hp : 5 ≤ p) : 0 ≤ wUnion n p := by
  unfold wUnion; linarith only [w1_nonneg n p hp, w12_le_w1 n p hp]

private lemma wUnion_le_two_w1 (n p : ℕ) (hp : 5 ≤ p) : wUnion n p ≤ 2 * w1 n p := by
  unfold wUnion; linarith only [w12_nonneg n p hp]

private lemma wUnion_lt_one (n p : ℕ) (hp : 5 ≤ p) : wUnion n p < 1 := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 := wUnion_le_two_w1 n p hp
  have h2 := w1_le_inv_sub_two n p hp
  have h3 : 2 * (1 / ((p : ℝ) - 2)) ≤ 2 / 3 := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hpR])
  linarith only [h1, h2, h3]

private noncomputable def probP (n p : ℕ) : Bool → Bool → ℝ
  | true, true => w12 n p
  | true, false => w1 n p - w12 n p
  | false, true => w1 n p - w12 n p
  | false, false => 1 - wUnion n p

private lemma probP_nonneg (n p : ℕ) (hp : 5 ≤ p) (a b : Bool) : 0 ≤ probP n p a b := by
  cases a <;> cases b <;> dsimp [probP]
  · linarith only [wUnion_lt_one n p hp]
  · linarith only [w12_le_w1 n p hp]
  · linarith only [w12_le_w1 n p hp]
  · exact w12_nonneg n p hp

private lemma probP_symm (n p : ℕ) (a b : Bool) : probP n p a b = probP n p b a := by
  cases a <;> cases b <;> rfl

private lemma probP_sum_one (n p : ℕ) :
    (∑ x : Bool × Bool, probP n p x.1 x.2) = 1 := by
  simp [Fintype.sum_prod_type, probP, wUnion]; ring

private lemma probP_sum_a (n p : ℕ) :
    (∑ x : Bool × Bool, probP n p x.1 x.2 * (if x.1 then 1 else 0)) = w1 n p := by
  simp [Fintype.sum_prod_type, probP]

private lemma probP_sum_b (n p : ℕ) :
    (∑ x : Bool × Bool, probP n p x.1 x.2 * (if x.2 then 1 else 0)) = w1 n p := by
  simp [Fintype.sum_prod_type, probP]

private lemma probP_sum_ab (n p : ℕ) :
    (∑ x : Bool × Bool, probP n p x.1 x.2 * ((if x.1 then 1 else 0) * (if x.2 then 1 else 0))) = w12 n p := by
  simp [Fintype.sum_prod_type, probP]

private lemma probP_sum_not_ab (n p : ℕ) :
    (∑ x : Bool × Bool, probP n p x.1 x.2 *
      ((1 - if x.1 then (1 : ℝ) else 0) * (1 - if x.2 then (1 : ℝ) else 0))) = 1 - wUnion n p := by
  simp [Fintype.sum_prod_type, probP]

private noncomputable def hJointSet (n : ℕ) (s t : Finset ℕ) : ℝ :=
  (∏ p ∈ s \ t, w1 n p) * (∏ p ∈ t \ s, w1 n p) * (∏ p ∈ s ∩ t, w12 n p)

private lemma hJointSet_symm (n : ℕ) (s t : Finset ℕ) : hJointSet n s t = hJointSet n t s := by
  unfold hJointSet; rw [Finset.inter_comm]; ring

private lemma hJointSet_union_disjoint (n : ℕ) {S T s1 t1 s2 t2 : Finset ℕ}
    (hdisj : Disjoint S T) (hs1 : s1 ⊆ S) (ht1 : t1 ⊆ S) (hs2 : s2 ⊆ T) (ht2 : t2 ⊆ T) :
    hJointSet n (s1 ∪ s2) (t1 ∪ t2) = hJointSet n s1 t1 * hJointSet n s2 t2 := by
  have hd_st : ∀ {a b : Finset ℕ}, a ⊆ S → b ⊆ T → Disjoint a b :=
    fun ha hb => hdisj.mono ha hb
  have h1 : (s1 ∪ s2) \ (t1 ∪ t2) = (s1 \ t1) ∪ (s2 \ t2) := by
    ext p; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hp1 | hp2, hnt⟩
      · exact Or.inl ⟨hp1, fun h => hnt (Or.inl h)⟩
      · exact Or.inr ⟨hp2, fun h => hnt (Or.inr h)⟩
    · rintro (⟨hp1, hnt1⟩ | ⟨hp2, hnt2⟩)
      · exact ⟨Or.inl hp1, fun h => by
          rcases h with h1 | h2
          · exact hnt1 h1
          · exact Finset.disjoint_left.mp hdisj (hs1 hp1) (ht2 h2)⟩
      · exact ⟨Or.inr hp2, fun h => by
          rcases h with h1 | h2
          · exact Finset.disjoint_left.mp hdisj (ht1 h1) (hs2 hp2)
          · exact hnt2 h2⟩
  have h2 : (t1 ∪ t2) \ (s1 ∪ s2) = (t1 \ s1) ∪ (t2 \ s2) := by
    ext p; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hp1 | hp2, hns⟩
      · exact Or.inl ⟨hp1, fun h => hns (Or.inl h)⟩
      · exact Or.inr ⟨hp2, fun h => hns (Or.inr h)⟩
    · rintro (⟨hp1, hns1⟩ | ⟨hp2, hns2⟩)
      · exact ⟨Or.inl hp1, fun h => by
          rcases h with h1 | h2
          · exact hns1 h1
          · exact Finset.disjoint_left.mp hdisj (ht1 hp1) (hs2 h2)⟩
      · exact ⟨Or.inr hp2, fun h => by
          rcases h with h1 | h2
          · exact Finset.disjoint_left.mp hdisj (hs1 h1) (ht2 hp2)
          · exact hns2 h2⟩
  have h3 : (s1 ∪ s2) ∩ (t1 ∪ t2) = (s1 ∩ t1) ∪ (s2 ∩ t2) := by
    ext p; simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hp1 | hp2, hq1 | hq2⟩
      · exact Or.inl ⟨hp1, hq1⟩
      · exact absurd (ht2 hq2) (Finset.disjoint_left.mp hdisj (hs1 hp1))
      · exact absurd (hs2 hp2) (Finset.disjoint_left.mp hdisj (ht1 hq1))
      · exact Or.inr ⟨hp2, hq2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl h1, Or.inl h2⟩
      · exact ⟨Or.inr h1, Or.inr h2⟩
  unfold hJointSet
  rw [h1, h2, h3,
    Finset.prod_union (hd_st (Finset.sdiff_subset.trans hs1) (Finset.sdiff_subset.trans hs2)),
    Finset.prod_union (hd_st (Finset.sdiff_subset.trans ht1) (Finset.sdiff_subset.trans ht2)),
    Finset.prod_union (hd_st (Finset.inter_subset_left.trans hs1) (Finset.inter_subset_left.trans hs2))]
  ring

private noncomputable def expectJoint (n : ℕ) (S : Finset ℕ) (f : (ℕ → ℝ) → (ℕ → ℝ) → ℝ) : ℝ :=
  ∑ ω : (p : S) → Bool × Bool,
    (∏ p : S, probP n p.1 (ω p).1 (ω p).2) *
      f (fun q => if h : q ∈ S then if (ω ⟨q, h⟩).1 then 1 else 0 else 0)
        (fun q => if h : q ∈ S then if (ω ⟨q, h⟩).2 then 1 else 0 else 0)

private lemma expectJoint_mono (n : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, 5 ≤ p)
    {f g : (ℕ → ℝ) → (ℕ → ℝ) → ℝ}
    (hfg : ∀ x y : ℕ → ℝ, (∀ p, x p = 0 ∨ x p = 1) → (∀ p, y p = 0 ∨ y p = 1) → f x y ≤ g x y) :
    expectJoint n S f ≤ expectJoint n S g := by
  unfold expectJoint
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg _ _
    (fun q => by split_ifs <;> simp) (fun q => by split_ifs <;> simp))
    (Finset.prod_nonneg fun p _ => probP_nonneg n p.1 (hS p.1 p.2) _ _)

private lemma expectJoint_add (n : ℕ) (S : Finset ℕ) (f g : (ℕ → ℝ) → (ℕ → ℝ) → ℝ) :
    expectJoint n S (fun x y => f x y + g x y) = expectJoint n S f + expectJoint n S g := by
  unfold expectJoint
  simp_rw [mul_add]; exact Finset.sum_add_distrib

private lemma expectJoint_sub (n : ℕ) (S : Finset ℕ) (f g : (ℕ → ℝ) → (ℕ → ℝ) → ℝ) :
    expectJoint n S (fun x y => f x y - g x y) = expectJoint n S f - expectJoint n S g := by
  unfold expectJoint
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]

private lemma expectJoint_const_mul (n : ℕ) (S : Finset ℕ) (c : ℝ) (f : (ℕ → ℝ) → (ℕ → ℝ) → ℝ) :
    expectJoint n S (fun x y => c * f x y) = c * expectJoint n S f := by
  unfold expectJoint
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

private lemma expectJoint_symm (n : ℕ) (S : Finset ℕ) (f : (ℕ → ℝ) → (ℕ → ℝ) → ℝ) :
    expectJoint n S (fun x y => f y x) = expectJoint n S f := by
  unfold expectJoint
  let sw : ((p : S) → Bool × Bool) ≃ ((p : S) → Bool × Bool) :=
    Equiv.piCongrRight fun _ => Equiv.prodComm Bool Bool
  refine Fintype.sum_equiv sw _ _ fun ω => ?_
  have hprod : (∏ p : S, probP n p.1 (ω p).1 (ω p).2) = ∏ p : S, probP n p.1 (sw ω p).1 (sw ω p).2 :=
    Finset.prod_congr rfl fun p _ => probP_symm n p.1 (ω p).1 (ω p).2
  rw [hprod]; rfl

private lemma expectJoint_monomial (n : ℕ) {S s t : Finset ℕ} (hs : s ⊆ S) (ht : t ⊆ S) :
    expectJoint n S (fun x y => (∏ p ∈ s, x p) * (∏ p ∈ t, y p)) = hJointSet n s t := by
  unfold expectJoint
  let factor : (p : S) → Bool × Bool → ℝ := fun p ab =>
    probP n p.1 ab.1 ab.2 *
      ((if p.1 ∈ s then (if ab.1 then 1 else 0) else 1) *
       (if p.1 ∈ t then (if ab.2 then 1 else 0) else 1))
  have hterm : ∀ ω : (p : S) → Bool × Bool,
      (∏ p : S, probP n p.1 (ω p).1 (ω p).2) *
        ((∏ p ∈ s, if h : p ∈ S then if (ω ⟨p, h⟩).1 then (1 : ℝ) else 0 else 0) *
         (∏ p ∈ t, if h : p ∈ S then if (ω ⟨p, h⟩).2 then (1 : ℝ) else 0 else 0)) =
      ∏ p : S, factor p (ω p) := by
    intro ω
    let fa : ℕ → ℝ := fun q => if h : q ∈ S then if (ω ⟨q, h⟩).1 then 1 else 0 else 0
    let fb : ℕ → ℝ := fun q => if h : q ∈ S then if (ω ⟨q, h⟩).2 then 1 else 0 else 0
    have hps : (∏ p ∈ s, fa p) = ∏ p : S, if p.1 ∈ s then (if (ω p).1 then (1 : ℝ) else 0) else 1 := by
      have h1 : (∏ p : S, if p.1 ∈ s then (if (ω p).1 then (1 : ℝ) else 0) else 1) =
          ∏ p : S, if p.1 ∈ s then fa p.1 else 1 :=
        Finset.prod_congr rfl fun p _ => by dsimp [fa]; simp [p.2]
      rw [h1, Finset.prod_coe_sort S (fun p => if p ∈ s then fa p else 1), ← Finset.prod_filter]
      exact (Finset.prod_congr (by ext p; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hs h, h⟩, fun h => h.2⟩) fun _ _ => rfl)
    have hpt : (∏ p ∈ t, fb p) = ∏ p : S, if p.1 ∈ t then (if (ω p).2 then (1 : ℝ) else 0) else 1 := by
      have h1 : (∏ p : S, if p.1 ∈ t then (if (ω p).2 then (1 : ℝ) else 0) else 1) =
          ∏ p : S, if p.1 ∈ t then fb p.1 else 1 :=
        Finset.prod_congr rfl fun p _ => by dsimp [fb]; simp [p.2]
      rw [h1, Finset.prod_coe_sort S (fun p => if p ∈ t then fb p else 1), ← Finset.prod_filter]
      exact (Finset.prod_congr (by ext p; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨ht h, h⟩, fun h => h.2⟩) fun _ _ => rfl)
    change (∏ p : S, probP n p.1 (ω p).1 (ω p).2) * ((∏ p ∈ s, fa p) * (∏ p ∈ t, fb p)) = _
    rw [hps, hpt, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum factor]
  have heval : ∀ p : S, (∑ ab : Bool × Bool, factor p ab) =
      if p.1 ∈ s ∩ t then w12 n p.1 else if p.1 ∈ s \ t then w1 n p.1 else if p.1 ∈ t \ s then w1 n p.1 else 1 := by
    intro p
    dsimp only [factor]
    by_cases h1 : p.1 ∈ s <;> by_cases h2 : p.1 ∈ t
    · simp only [h1, h2, Finset.mem_inter, Finset.mem_sdiff, and_self, ite_true, not_true_eq_false, and_false, ite_false]
      exact probP_sum_ab n p.1
    · simp only [h1, h2, Finset.mem_inter, Finset.mem_sdiff, and_false, ite_false, not_false_eq_true, and_true, ite_true, mul_one]
      exact probP_sum_a n p.1
    · simp only [h1, h2, Finset.mem_inter, Finset.mem_sdiff, false_and, ite_false, not_false_eq_true, and_true, ite_true, one_mul]
      exact probP_sum_b n p.1
    · simp only [h1, h2, Finset.mem_inter, Finset.mem_sdiff, and_false, false_and, ite_false, mul_one]
      exact probP_sum_one n p.1
  simp_rw [heval]
  rw [Finset.prod_coe_sort S (fun p => if p ∈ s ∩ t then w12 n p else if p ∈ s \ t then w1 n p else if p ∈ t \ s then w1 n p else 1)]
  have hsub_u : (s ∩ t) ∪ (s \ t) ∪ (t \ s) ⊆ S := by
    intro p hp; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hp
    rcases hp with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩
    · exact hs h1
    · exact hs h1
    · exact ht h1
  rw [← Finset.prod_sdiff hsub_u]
  have hout : ∏ p ∈ S \ ((s ∩ t) ∪ (s \ t) ∪ (t \ s)),
      (if p ∈ s ∩ t then w12 n p else if p ∈ s \ t then w1 n p else if p ∈ t \ s then w1 n p else 1) = 1 :=
    Finset.prod_eq_one fun p hp => by
      have hnot := (Finset.mem_sdiff.mp hp).2
      simp only [Finset.mem_union, not_or] at hnot
      simp [hnot.1.1, hnot.1.2, hnot.2]
  rw [hout, one_mul]
  have hd1 : Disjoint (s ∩ t) (s \ t) := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hd2 : Disjoint ((s ∩ t) ∪ (s \ t)) (t \ s) := Finset.disjoint_left.mpr fun p h1 h2 => by
    rcases Finset.mem_union.mp h1 with h | h
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h).1
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h).1
  rw [Finset.prod_union hd2, Finset.prod_union hd1]
  have hp1 : ∏ p ∈ s ∩ t, (if p ∈ s ∩ t then w12 n p else if p ∈ s \ t then w1 n p else if p ∈ t \ s then w1 n p else 1) =
      ∏ p ∈ s ∩ t, w12 n p := Finset.prod_congr rfl fun p hp => by simp [hp]
  have hp2 : ∏ p ∈ s \ t, (if p ∈ s ∩ t then w12 n p else if p ∈ s \ t then w1 n p else if p ∈ t \ s then w1 n p else 1) =
      ∏ p ∈ s \ t, w1 n p := Finset.prod_congr rfl fun p hp => by
    have hni : p ∉ s ∩ t := Finset.disjoint_right.mp hd1 hp
    simp [hni, hp]
  have hp3 : ∏ p ∈ t \ s, (if p ∈ s ∩ t then w12 n p else if p ∈ s \ t then w1 n p else if p ∈ t \ s then w1 n p else 1) =
      ∏ p ∈ t \ s, w1 n p := Finset.prod_congr rfl fun p hp => by
    have hni : p ∉ s ∩ t := fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp h).1
    have hns : p ∉ s \ t := fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp h).1
    simp [hni, hns, hp]
  rw [hp1, hp2, hp3]; unfold hJointSet; ring

private lemma expectJoint_monomial_left (n : ℕ) {S s : Finset ℕ} (hs : s ⊆ S) :
    expectJoint n S (fun x _ => ∏ p ∈ s, x p) = ∏ p ∈ s, w1 n p := by
  have h := expectJoint_monomial n hs (Finset.empty_subset S)
  simpa only [Finset.prod_empty, mul_one, hJointSet, Finset.sdiff_empty, Finset.empty_sdiff,
    Finset.inter_empty] using h

private lemma expectJoint_ind_prod (n : ℕ) (S : Finset ℕ) :
    expectJoint n S (fun x y => (∏ p ∈ S, (1 - x p)) * (∏ p ∈ S, (1 - y p))) =
      ∏ p ∈ S, (1 - wUnion n p) := by
  unfold expectJoint
  let factor : (p : S) → Bool × Bool → ℝ := fun p ab =>
    probP n p.1 ab.1 ab.2 * ((1 - if ab.1 then (1 : ℝ) else 0) * (1 - if ab.2 then (1 : ℝ) else 0))
  have hterm : ∀ ω : (p : S) → Bool × Bool,
      (∏ p : S, probP n p.1 (ω p).1 (ω p).2) *
        ((∏ p ∈ S, (1 - if h : p ∈ S then if (ω ⟨p, h⟩).1 then (1 : ℝ) else 0 else 0)) *
         (∏ p ∈ S, (1 - if h : p ∈ S then if (ω ⟨p, h⟩).2 then (1 : ℝ) else 0 else 0))) =
      ∏ p : S, factor p (ω p) := by
    intro ω
    have h1 : (∏ p ∈ S, (1 - if h : p ∈ S then if (ω ⟨p, h⟩).1 then (1 : ℝ) else 0 else 0)) =
        ∏ p : S, (1 - if (ω p).1 then (1 : ℝ) else 0) := by
      rw [← Finset.prod_coe_sort S]
      exact Finset.prod_congr rfl fun p _ => by simp [p.2]
    have h2 : (∏ p ∈ S, (1 - if h : p ∈ S then if (ω ⟨p, h⟩).2 then (1 : ℝ) else 0 else 0)) =
        ∏ p : S, (1 - if (ω p).2 then (1 : ℝ) else 0) := by
      rw [← Finset.prod_coe_sort S]
      exact Finset.prod_congr rfl fun p _ => by simp [p.2]
    rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum factor]
  simp_rw [show ∀ p : S, (∑ ab : Bool × Bool, factor p ab) = 1 - wUnion n p.1 from fun p => probP_sum_not_ab n p.1]
  exact Finset.prod_coe_sort S (fun p => 1 - wUnion n p)

private lemma expectJoint_evalSieve_mul (n : ℕ) {S : Finset ℕ} {D1 D2 : Finset (Finset ℕ)}
    (hD1 : ∀ s ∈ D1, s ⊆ S) (hD2 : ∀ t ∈ D2, t ⊆ S) :
    expectJoint n S (fun x y => evalSieve D1 x * evalSieve D2 y) =
      ∑ s ∈ D1, ∑ t ∈ D2, ((-1 : ℝ) ^ s.card * (-1 : ℝ) ^ t.card) * hJointSet n s t := by
  have hexp : ∀ x y : ℕ → ℝ, evalSieve D1 x * evalSieve D2 y =
      ∑ s ∈ D1, ∑ t ∈ D2, ((-1 : ℝ) ^ s.card * (-1 : ℝ) ^ t.card) * ((∏ p ∈ s, x p) * (∏ p ∈ t, y p)) := by
    intro x y; unfold evalSieve
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  simp_rw [hexp]
  unfold expectJoint
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h1 := expectJoint_monomial n (hD1 s hs) (hD2 t ht)
  unfold expectJoint at h1
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma expectJoint_evalSieve_left (n : ℕ) {S : Finset ℕ} {D : Finset (Finset ℕ)}
    (hD : ∀ s ∈ D, s ⊆ S) :
    expectJoint n S (fun x _ => evalSieve D x) = evalSieve D (w1 n) := by
  unfold evalSieve expectJoint
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 := expectJoint_monomial_left n (hD s hs)
  unfold expectJoint at h1
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma expectJoint_elementary_left (n : ℕ) (B : Finset ℕ) (m : ℕ) :
    expectJoint n B (fun x _ => elementary B x m) = elementary B (w1 n) m := by
  unfold elementary expectJoint
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 := expectJoint_monomial_left n (Finset.mem_powersetCard.mp hs).1
  unfold expectJoint at h1
  exact h1

private lemma hJointSet_le_union (n : ℕ) {B s t : Finset ℕ} (hB : ∀ p ∈ B, 5 ≤ p)
    (hs : s ⊆ B) (ht : t ⊆ B) :
    hJointSet n s t ≤ ∏ p ∈ s ∪ t, w1 n p := by
  have hsplit : s ∪ t = (s \ t) ∪ (t \ s) ∪ (s ∩ t) := by
    ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    by_cases h1 : p ∈ s <;> by_cases h2 : p ∈ t <;> simp [h1, h2]
  have hd1 : Disjoint (s \ t) (t \ s) := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hd2 : Disjoint ((s \ t) ∪ (t \ s)) (s ∩ t) := Finset.disjoint_left.mpr fun p h1 h2 => by
    rcases Finset.mem_union.mp h1 with h | h
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h2).2
    · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h2).1
  rw [hsplit, Finset.prod_union hd2, Finset.prod_union hd1]
  unfold hJointSet
  refine mul_le_mul_of_nonneg_left
    (fareyProdLe (fun p hp => w12_nonneg n p (hB p (hs (Finset.mem_inter.mp hp).1)))
      (fun p hp => w12_le_w1 n p (hB p (hs (Finset.mem_inter.mp hp).1))))
    (mul_nonneg (Finset.prod_nonneg fun p hp => w1_nonneg n p (hB p (hs (Finset.mem_sdiff.mp hp).1)))
      (Finset.prod_nonneg fun p hp => w1_nonneg n p (hB p (ht (Finset.mem_sdiff.mp hp).1))))

private lemma sum_pairs_union_le (n : ℕ) (B : Finset ℕ) (hB : ∀ p ∈ B, 5 ≤ p) (m : ℕ) :
    ∑ p ∈ B.powersetCard m ×ˢ B.powersetCard m, ∏ q ∈ p.1 ∪ p.2, w1 n q ≤
      ∑ u ∈ (Finset.Icc m (2 * m)).biUnion (fun r => B.powersetCard r),
        (4 : ℝ) ^ u.card * ∏ q ∈ u, w1 n q := by
  let pairs := B.powersetCard m ×ˢ B.powersetCard m
  let U := (Finset.Icc m (2 * m)).biUnion (fun r => B.powersetCard r)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2) (t := U)]
  · refine Finset.sum_le_sum fun u hu => ?_
    have hconst : ∀ p ∈ pairs.filter (fun p => p.1 ∪ p.2 = u), (∏ q ∈ p.1 ∪ p.2, w1 n q) = ∏ q ∈ u, w1 n q :=
      fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((pairs.filter (fun p => p.1 ∪ p.2 = u)).card : ℝ) ≤ (4 : ℝ) ^ u.card := by
      have hsub : pairs.filter (fun p => p.1 ∪ p.2 = u) ⊆ u.powerset ×ˢ u.powerset := by
        intro p hp
        have hu2 := (Finset.mem_filter.mp hp).2
        exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (hu2 ▸ Finset.subset_union_left),
          Finset.mem_powerset.mpr (hu2 ▸ Finset.subset_union_right)⟩
      have h1 : (pairs.filter (fun p => p.1 ∪ p.2 = u)).card ≤ 4 ^ u.card := by
        calc _ ≤ (u.powerset ×ˢ u.powerset).card := Finset.card_le_card hsub
          _ = 2 ^ u.card * 2 ^ u.card := by rw [Finset.card_product, Finset.card_powerset]
          _ = 4 ^ u.card := by rw [← mul_pow]; norm_num
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right hcard (Finset.prod_nonneg fun q hq => by
      obtain ⟨r, _, hru⟩ := Finset.mem_biUnion.mp hu
      exact w1_nonneg n q (hB q ((Finset.mem_powersetCard.mp hru).1 hq)))
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have h1' := Finset.mem_powersetCard.mp h1
    have h2' := Finset.mem_powersetCard.mp h2
    have hc1 : m ≤ (p.1 ∪ p.2).card := h1'.2 ▸ Finset.card_le_card Finset.subset_union_left
    have hc2 : (p.1 ∪ p.2).card ≤ 2 * m := (Finset.card_union_le p.1 p.2).trans (by omega)
    exact Finset.mem_biUnion.mpr ⟨(p.1 ∪ p.2).card, Finset.mem_Icc.mpr ⟨hc1, hc2⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.union_subset h1'.1 h2'.1, rfl⟩⟩

private lemma expectJoint_elementary_eq_sum (n : ℕ) (B : Finset ℕ) (m : ℕ) :
    expectJoint n B (fun x y => elementary B x m * elementary B y m) =
      ∑ s ∈ B.powersetCard m, ∑ t ∈ B.powersetCard m, hJointSet n s t := by
  have hmul : ∀ x y : ℕ → ℝ, elementary B x m * elementary B y m =
      ∑ s ∈ B.powersetCard m, ∑ t ∈ B.powersetCard m, (∏ p ∈ s, x p) * (∏ p ∈ t, y p) := by
    intro x y; unfold elementary; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  simp_rw [hmul]
  unfold expectJoint
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  exact expectJoint_monomial n (Finset.mem_powersetCard.mp hs).1 (Finset.mem_powersetCard.mp ht).1

private lemma expectJoint_elementary_mul (n : ℕ) (B : Finset ℕ) (hB : ∀ p ∈ B, 5 ≤ p) (m : ℕ) :
    expectJoint n B (fun x y => elementary B x m * elementary B y m) ≤
      ∑ r ∈ Finset.Icc m (2 * m), (4 * ∑ p ∈ B, w1 n p) ^ r / (r.factorial : ℝ) := by
  rw [expectJoint_elementary_eq_sum]
  have hsum_U : ∑ u ∈ (Finset.Icc m (2 * m)).biUnion (fun r => B.powersetCard r),
        (4 : ℝ) ^ u.card * ∏ q ∈ u, w1 n q =
      ∑ r ∈ Finset.Icc m (2 * m), (4 : ℝ) ^ r * elementary B (w1 n) r := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      unfold elementary; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_powersetCard.mp hu).2]
    · intro r1 _ r2 _ hne
      exact Finset.disjoint_left.mpr fun u hu1 hu2 =>
        hne ((Finset.mem_powersetCard.mp hu1).2.symm.trans (Finset.mem_powersetCard.mp hu2).2)
  have hstep1 : ∑ s ∈ B.powersetCard m, ∑ t ∈ B.powersetCard m, hJointSet n s t ≤
      ∑ p ∈ B.powersetCard m ×ˢ B.powersetCard m, ∏ q ∈ p.1 ∪ p.2, w1 n q := by
    rw [Finset.sum_product]
    exact Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht =>
      hJointSet_le_union n hB (Finset.mem_powersetCard.mp hs).1 (Finset.mem_powersetCard.mp ht).1
  have hstep2 : ∑ p ∈ B.powersetCard m ×ˢ B.powersetCard m, ∏ q ∈ p.1 ∪ p.2, w1 n q ≤
      ∑ r ∈ Finset.Icc m (2 * m), (4 : ℝ) ^ r * elementary B (w1 n) r :=
    (sum_pairs_union_le n B hB m).trans_eq hsum_U
  have hstep3 : ∑ r ∈ Finset.Icc m (2 * m), (4 : ℝ) ^ r * elementary B (w1 n) r ≤
      ∑ r ∈ Finset.Icc m (2 * m), (4 * ∑ p ∈ B, w1 n p) ^ r / (r.factorial : ℝ) := by
    refine Finset.sum_le_sum fun r _ => ?_
    have he := elementary_le_sum_pow_div_factorial B (w1 n) (fun p hp => w1_nonneg n p (hB p hp)) r
    have h1 := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ r)
    rwa [mul_div_assoc', ← mul_pow] at h1
  exact (hstep1.trans hstep2).trans hstep3

private lemma small_tail_inner (m : ℕ) (hm : 13 ≤ m) :
    (∑ r ∈ Finset.Icc m (2 * m), (28 / 10 : ℝ) ^ r / (r.factorial : ℝ)) ≤
      (5 / 4 : ℝ) * ((28 / 10 : ℝ) ^ m / (m.factorial : ℝ)) := by
  have hterm : ∀ k : ℕ, (28 / 10 : ℝ) ^ (m + k) / ((m + k).factorial : ℝ) ≤
      ((28 / 10 : ℝ) ^ m / (m.factorial : ℝ)) * (1 / 5 : ℝ) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hfac : (((m + k + 1).factorial : ℝ)) = ((m + k + 1 : ℕ) : ℝ) * ((m + k).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; rfl
      have hge : (14 : ℝ) ≤ ((m + k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 14 ≤ m + k + 1 by omega)
      have hstep : (28 / 10 : ℝ) / ((m + k + 1 : ℕ) : ℝ) ≤ 1 / 5 := by
        rw [div_le_iff₀ (by linarith only [hge])]; linarith only [hge]
      have hrew : (28 / 10 : ℝ) ^ (m + (k + 1)) / ((m + (k + 1)).factorial : ℝ) =
          ((28 / 10 : ℝ) ^ (m + k) / ((m + k).factorial : ℝ)) * ((28 / 10 : ℝ) / ((m + k + 1 : ℕ) : ℝ)) := by
        rw [show m + (k + 1) = (m + k) + 1 by omega, pow_succ, hfac]; ring
      rw [hrew, pow_succ]
      calc ((28 / 10 : ℝ) ^ (m + k) / ((m + k).factorial : ℝ)) * ((28 / 10 : ℝ) / ((m + k + 1 : ℕ) : ℝ))
          ≤ (((28 / 10 : ℝ) ^ m / (m.factorial : ℝ)) * (1 / 5 : ℝ) ^ k) * (1 / 5 : ℝ) :=
            mul_le_mul ih hstep (by positivity) (by positivity)
        _ = _ := by ring
  have hbij : (∑ r ∈ Finset.Icc m (2 * m), (28 / 10 : ℝ) ^ r / (r.factorial : ℝ)) =
      ∑ k ∈ Finset.range (m + 1), (28 / 10 : ℝ) ^ (m + k) / ((m + k).factorial : ℝ) := by
    refine Finset.sum_nbij (fun r => r - m) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
    · intro r1 hr1 r2 hr2 h
      have h1 := Finset.mem_Icc.mp (Finset.mem_coe.mp hr1)
      have h2 := Finset.mem_Icc.mp (Finset.mem_coe.mp hr2)
      dsimp only at h; omega
    · intro k hk
      have hk' := Finset.mem_range.mp (Finset.mem_coe.mp hk)
      exact ⟨m + k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [Nat.add_sub_cancel' hr.1]
  have hgeom5 : ∑ k ∈ Finset.range (m + 1), (1 / 5 : ℝ) ^ k ≤ 5 / 4 := by
    have hsc := geom_sum_mul (1 / 5 : ℝ) (m + 1)
    have hnn : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (m + 1) := by positivity
    linarith only [hsc, hnn]
  rw [hbij]
  calc _ ≤ ∑ k ∈ Finset.range (m + 1), ((28 / 10 : ℝ) ^ m / (m.factorial : ℝ)) * (1 / 5 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ((28 / 10 : ℝ) ^ m / (m.factorial : ℝ)) * ∑ k ∈ Finset.range (m + 1), (1 / 5 : ℝ) ^ k :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((28 / 10 : ℝ) ^ m / (m.factorial : ℝ)) * (5 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hgeom5 (by positivity)
    _ = _ := by ring

private lemma small_tail_step (j : ℕ) :
    (28 / 10 : ℝ) ^ (13 + 2 * j) / ((13 + 2 * j).factorial : ℝ) ≤
      ((28 / 10 : ℝ) ^ 13 / ((13 : ℕ).factorial : ℝ)) * (1 / 20 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 13 + 2 * (j + 1) = (13 + 2 * j) + 2 := by omega
    have hfac : (((13 + 2 * j + 2).factorial : ℝ)) =
        ((13 + 2 * j + 2 : ℕ) : ℝ) * ((13 + 2 * j + 1 : ℕ) : ℝ) * ((13 + 2 * j).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hden : (210 : ℝ) ≤ ((13 + 2 * j + 2 : ℕ) : ℝ) * ((13 + 2 * j + 1 : ℕ) : ℝ) := by
      have h14 : (14 : ℝ) ≤ ((13 + 2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 14 ≤ 13 + 2 * j + 1 by omega)
      have h15 : (15 : ℝ) ≤ ((13 + 2 * j + 2 : ℕ) : ℝ) := by exact_mod_cast (show 15 ≤ 13 + 2 * j + 2 by omega)
      nlinarith only [h14, h15]
    have hrat : (28 / 10 : ℝ) ^ 2 / (((13 + 2 * j + 2 : ℕ) : ℝ) * ((13 + 2 * j + 1 : ℕ) : ℝ)) ≤ 1 / 20 := by
      rw [div_le_iff₀ (by linarith only [hden])]; linarith only [hden]
    have hrew : (28 / 10 : ℝ) ^ (13 + 2 * (j + 1)) / ((13 + 2 * (j + 1)).factorial : ℝ) =
        ((28 / 10 : ℝ) ^ (13 + 2 * j) / ((13 + 2 * j).factorial : ℝ)) *
        ((28 / 10 : ℝ) ^ 2 / (((13 + 2 * j + 2 : ℕ) : ℝ) * ((13 + 2 * j + 1 : ℕ) : ℝ))) := by
      rw [h1, pow_add, hfac]; ring
    rw [hrew, pow_succ]
    calc _ ≤ (((28 / 10 : ℝ) ^ 13 / ((13 : ℕ).factorial : ℝ)) * (1 / 20 : ℝ) ^ j) * (1 / 20 : ℝ) :=
          mul_le_mul ih hrat (by positivity) (by positivity)
      _ = _ := by ring

private lemma small_tail_geom (j : ℕ) :
    (∑ r ∈ Finset.Icc (13 + 2 * j) (2 * (13 + 2 * j)), (28 / 10 : ℝ) ^ r / (r.factorial : ℝ)) ≤
      (5 / 4 : ℝ) * ((28 / 10 : ℝ) ^ 13 / ((13 : ℕ).factorial : ℝ)) * (1 / 20 : ℝ) ^ j := by
  calc _ ≤ (5 / 4 : ℝ) * ((28 / 10 : ℝ) ^ (13 + 2 * j) / ((13 + 2 * j).factorial : ℝ)) :=
        small_tail_inner (13 + 2 * j) (by omega)
    _ ≤ (5 / 4 : ℝ) * (((28 / 10 : ℝ) ^ 13 / ((13 : ℕ).factorial : ℝ)) * (1 / 20 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left (small_tail_step j) (by positivity)
    _ = _ := by ring

private lemma small_block_joint_bounds (n j : ℕ) (B : Finset ℕ) (hB : ∀ p ∈ B, 4096 < p)
    (hsum : ∑ p ∈ B, w1 n p ≤ 7 / 10) :
    let V := ∏ p ∈ B, (1 - wUnion n p)
    let r := 6 + j
    let eps : ℝ := (1 / 600 : ℝ) * (1 / 20 : ℝ) ^ j
    V ≤ expectJoint n B (fun x y => truncation B x (2 * r) * truncation B y (2 * r)) ∧
    expectJoint n B (fun x y => truncation B x (2 * r) * truncation B y (2 * r)) ≤ V * (1 + eps) ∧
    expectJoint n B (fun x y => elementary B x (2 * r + 1) * truncation B y (2 * r)) ≤ V * eps := by
  intro V r eps
  have hB5 : ∀ p ∈ B, 5 ≤ p := fun p hp => by have := hB p hp; omega
  have hV_low : (24 / 100 : ℝ) ≤ V := by
    have hpos : ∀ p ∈ B, 0 < 1 - wUnion n p := fun p hp => sub_pos.mpr (wUnion_lt_one n p (hB5 p hp))
    have hexp_low : (24 / 100 : ℝ) ≤ Real.exp (-(141 / 100 : ℝ)) :=
      exp_lower_neg_nat 1 (by norm_num) (by norm_num)
    apply hexp_low.trans
    dsimp only [V]
    rw [← Real.exp_log (Finset.prod_pos hpos)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_prod fun p hp => (hpos p hp).ne']
    have hterm : ∀ p ∈ B, -(2048 / 1023 : ℝ) * w1 n p ≤ Real.log (1 - wUnion n p) := by
      intro p hp
      have hpR : (4096 : ℝ) ≤ p := by exact_mod_cast (by have := hB p hp; omega : 4096 ≤ p)
      have hw : wUnion n p ≤ 1 / 2046 := by
        have h1 := wUnion_le_two_w1 n p (hB5 p hp)
        have h2 := w1_le_inv_sub_two n p (hB5 p hp)
        have h3 : 2 * (1 / ((p : ℝ) - 2)) ≤ 1 / 2046 := by
          rw [mul_one_div, div_le_div_iff₀ (by linarith only [hpR]) (by norm_num)]
          linarith only [hpR]
        linarith only [h1, h2, h3]
      have h1pos : 0 < 1 - wUnion n p := by linarith only [hw]
      have hinv : (1 - wUnion n p)⁻¹ ≤ 2046 / 2045 := by rw [inv_le_iff_one_le_mul₀ h1pos]; linarith only [hw]
      have hlog := Real.one_sub_inv_le_log_of_pos h1pos
      have hid : 1 - (1 - wUnion n p)⁻¹ = -(wUnion n p * (1 - wUnion n p)⁻¹) := by field_simp [h1pos.ne']; ring
      have hprod1 : wUnion n p * (1 - wUnion n p)⁻¹ ≤ (2 * w1 n p) * (2046 / 2045 : ℝ) :=
        mul_le_mul (wUnion_le_two_w1 n p (hB5 p hp)) hinv (inv_nonneg.mpr h1pos.le) (by linarith only [w1_nonneg n p (hB5 p hp)])
      have hw1_nn := w1_nonneg n p (hB5 p hp)
      nlinarith only [hlog, hid, hprod1, hw1_nn]
    calc -(141 / 100 : ℝ) ≤ -(2048 / 1023 : ℝ) * (7 / 10 : ℝ) := by norm_num
      _ ≤ -(2048 / 1023 : ℝ) * ∑ p ∈ B, w1 n p := by linarith only [hsum]
      _ = ∑ p ∈ B, -(2048 / 1023 : ℝ) * w1 n p := by rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ B, Real.log (1 - wUnion n p) := Finset.sum_le_sum hterm
  have h1_bd : expectJoint n B (fun x _ => elementary B x (2 * r + 1)) ≤
      ((28 / 10 : ℝ) ^ 13 / ((13 : ℕ).factorial : ℝ)) * (1 / 20 : ℝ) ^ j := by
    rw [expectJoint_elementary_left]
    have hdeg : 2 * r + 1 = 13 + 2 * j := by dsimp [r]; omega
    rw [hdeg]
    have he := elementary_le_sum_pow_div_factorial B (w1 n) (fun p hp => w1_nonneg n p (hB5 p hp)) (13 + 2 * j)
    have hstep2 : (∑ p ∈ B, w1 n p) ^ (13 + 2 * j) / ((13 + 2 * j).factorial : ℝ) ≤
        (28 / 10 : ℝ) ^ (13 + 2 * j) / ((13 + 2 * j).factorial : ℝ) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Finset.sum_nonneg fun p hp => w1_nonneg n p (hB5 p hp)) (by linarith only [hsum]) _) (by positivity)
    exact (he.trans hstep2).trans (small_tail_step j)
  have h2_bd : expectJoint n B (fun x y => elementary B x (2 * r + 1) * elementary B y (2 * r + 1)) ≤
      (5 / 4 : ℝ) * ((28 / 10 : ℝ) ^ 13 / ((13 : ℕ).factorial : ℝ)) * (1 / 20 : ℝ) ^ j := by
    have hdeg : 2 * r + 1 = 13 + 2 * j := by dsimp [r]; omega
    rw [hdeg]
    refine (expectJoint_elementary_mul n B hB5 (13 + 2 * j)).trans ?_
    calc ∑ t ∈ Finset.Icc (13 + 2 * j) (2 * (13 + 2 * j)), (4 * ∑ p ∈ B, w1 n p) ^ t / (t.factorial : ℝ)
        ≤ ∑ t ∈ Finset.Icc (13 + 2 * j) (2 * (13 + 2 * j)), (28 / 10 : ℝ) ^ t / (t.factorial : ℝ) :=
          Finset.sum_le_sum fun t _ => div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun p hp => w1_nonneg n p (hB5 p hp)))
              (by linarith only [hsum]) t) (by positivity)
      _ ≤ _ := small_tail_geom j
  have hnum : (13 / 4 : ℝ) * ((28 / 10 : ℝ) ^ 13 / ((13 : ℕ).factorial : ℝ)) ≤ (24 / 100 : ℝ) * (1 / 600 : ℝ) := by
    have h13 : ((13 : ℕ).factorial : ℝ) = 6227020800 := by norm_num [Nat.factorial]
    rw [h13]; norm_num
  have heps_bd : (13 / 4 : ℝ) * ((28 / 10 : ℝ) ^ 13 / ((13 : ℕ).factorial : ℝ)) * (1 / 20 : ℝ) ^ j ≤ V * eps := by
    dsimp only [eps]
    have h1 := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (1 / 20 : ℝ) ^ j)
    have h2 := mul_le_mul_of_nonneg_right hV_low (by positivity : (0 : ℝ) ≤ (1 / 600 : ℝ) * (1 / 20 : ℝ) ^ j)
    linarith only [h1, h2]
  have hbonf : ∀ x : ℕ → ℝ, (∀ p, x p = 0 ∨ x p = 1) →
      (∏ p ∈ B, (1 - x p)) ≤ truncation B x (2 * r) ∧
      truncation B x (2 * r) ≤ (∏ p ∈ B, (1 - x p)) + elementary B x (2 * r + 1) ∧
      0 ≤ ∏ p ∈ B, (1 - x p) ∧ (∏ p ∈ B, (1 - x p)) ≤ 1 ∧ 0 ≤ elementary B x (2 * r + 1) := by
    intro x hx
    have hx01 : ∀ p ∈ B, 0 ≤ x p ∧ x p ≤ 1 := fun p _ => by rcases hx p with h | h <;> rw [h] <;> norm_num
    have hb := bonferroni B x hx01 (2 * r)
    simp only [pow_mul, neg_one_sq, one_pow, one_mul] at hb
    refine ⟨by linarith only [hb.1], by linarith only [hb.2],
      Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hx01 p hp).2,
      (fareyProdLe (fun p hp => sub_nonneg.mpr (hx01 p hp).2) (fun p hp => sub_le_self 1 (hx01 p hp).1)).trans_eq Finset.prod_const_one,
      elementary_nonneg B x (fun p hp => (hx01 p hp).1) (2 * r + 1)⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [V]; rw [← expectJoint_ind_prod n B]
    exact expectJoint_mono n B hB5 fun x y hx hy =>
      mul_le_mul (hbonf x hx).1 (hbonf y hy).1 (hbonf y hy).2.2.1 ((hbonf x hx).2.2.1.trans (hbonf x hx).1)
  · have hpt : expectJoint n B (fun x y => truncation B x (2 * r) * truncation B y (2 * r)) ≤
        expectJoint n B (fun x y => (∏ p ∈ B, (1 - x p)) * (∏ p ∈ B, (1 - y p)) +
          elementary B x (2 * r + 1) + elementary B y (2 * r + 1) +
          elementary B x (2 * r + 1) * elementary B y (2 * r + 1)) := by
      refine expectJoint_mono n B hB5 fun x y hx hy => ?_
      have bx := hbonf x hx; have byy := hbonf y hy
      have h1 : truncation B x (2 * r) * truncation B y (2 * r) ≤
          ((∏ p ∈ B, (1 - x p)) + elementary B x (2 * r + 1)) *
          ((∏ p ∈ B, (1 - y p)) + elementary B y (2 * r + 1)) :=
        mul_le_mul bx.2.1 byy.2.1 (byy.2.2.1.trans byy.1) (by linarith only [bx.2.2.1, bx.2.2.2.2])
      nlinarith only [h1, bx.2.2.1, bx.2.2.2.1, bx.2.2.2.2, byy.2.2.1, byy.2.2.2.1, byy.2.2.2.2]
    rw [expectJoint_add, expectJoint_add, expectJoint_add, expectJoint_ind_prod,
      expectJoint_symm n B (fun x _ => elementary B x (2 * r + 1))] at hpt
    linarith only [hpt, h1_bd, h2_bd, heps_bd]
  · have hpt : expectJoint n B (fun x y => elementary B x (2 * r + 1) * truncation B y (2 * r)) ≤
        expectJoint n B (fun x y => elementary B x (2 * r + 1) +
          elementary B x (2 * r + 1) * elementary B y (2 * r + 1)) := by
      refine expectJoint_mono n B hB5 fun x y hx hy => ?_
      have bx := hbonf x hx; have byy := hbonf y hy
      nlinarith only [byy.2.1, byy.2.2.2.1, bx.2.2.2.2]
    rw [expectJoint_add] at hpt
    have hnn : 0 ≤ ((28 / 10 : ℝ) ^ 13 / ((13 : ℕ).factorial : ℝ)) * (1 / 20 : ℝ) ^ j := by positivity
    linarith only [hpt, h1_bd, h2_bd, heps_bd, hnn]

private def smallUpperSet {m : ℕ} (P : Fin m → Finset ℕ) : Finset (Finset ℕ) :=
  (Finset.univ.biUnion P).powerset.filter fun s => ∀ j : Fin m, (s ∩ P j).card ≤ 2 * (6 + j.val)

private def smallSliceSet {m : ℕ} (P : Fin m → Finset ℕ) (j : Fin m) : Finset (Finset ℕ) :=
  (Finset.univ.biUnion P).powerset.filter fun s =>
    (s ∩ P j).card = 2 * (6 + j.val) + 1 ∧ ∀ i : Fin m, i ≠ j → (s ∩ P i).card ≤ 2 * (6 + i.val)

private def smallLowerSet {m : ℕ} (P : Fin m → Finset ℕ) : Finset (Finset ℕ) :=
  smallUpperSet P ∪ Finset.univ.biUnion (smallSliceSet P)

private lemma prod_sum_piFinset {m : ℕ} {α : Type*} [DecidableEq α]
    (D : Fin m → Finset α) (f : Fin m → α → ℝ) :
    (∏ j : Fin m, ∑ x ∈ D j, f j x) = ∑ a ∈ Fintype.piFinset D, ∏ j : Fin m, f j (a j) := by
  rw [Finset.prod_sum]
  refine Finset.sum_nbij (fun p j => p j (Finset.mem_univ j)) ?_ ?_ ?_ ?_
  · intro p hp
    exact Fintype.mem_piFinset.mpr fun j => (Finset.mem_pi.mp hp) j (Finset.mem_univ j)
  · intro p1 _ p2 _ h
    funext j hj
    exact congrFun h j
  · intro a ha
    refine ⟨fun j _ => a j, Finset.mem_pi.mpr fun j _ => Fintype.mem_piFinset.mp ha j, rfl⟩
  · intro p _
    exact (Finset.prod_attach Finset.univ (fun j => f j (p j (Finset.mem_univ j)))).trans rfl

private lemma evalSieve_filter_box {m : ℕ} (P : Fin m → Finset ℕ)
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j))) (w : ℕ → ℝ) (D : Fin m → Finset (Finset ℕ))
    (hD : ∀ j, ∀ t ∈ D j, t ⊆ P j) :
    evalSieve ((Finset.univ.biUnion P).powerset.filter fun s => ∀ j : Fin m, s ∩ P j ∈ D j) w =
      ∏ j : Fin m, evalSieve (D j) w := by
  let S := (Finset.univ.biUnion P).powerset.filter fun s => ∀ j : Fin m, s ∩ P j ∈ D j
  let F := Fintype.piFinset D
  have hbij : ∑ s ∈ S, ((-1 : ℝ) ^ s.card) * ∏ p ∈ s, w p =
      ∑ f ∈ F, ∏ j : Fin m, ((-1 : ℝ) ^ (f j).card) * ∏ p ∈ f j, w p := by
    refine Finset.sum_nbij (fun s j => s ∩ P j) ?_ ?_ ?_ ?_
    · intro s hs; exact Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hs).2
    · intro s1 hs1 s2 hs2 heq
      have h1 : s1 ⊆ Finset.univ.biUnion P := Finset.mem_powerset.mp (Finset.mem_filter.mp hs1).1
      have h2 : s2 ⊆ Finset.univ.biUnion P := Finset.mem_powerset.mp (Finset.mem_filter.mp hs2).1
      ext p
      constructor
      · intro hp1
        obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp (h1 hp1)
        have hmem : p ∈ s1 ∩ P j := Finset.mem_inter.mpr ⟨hp1, hpj⟩
        have hjeq : s1 ∩ P j = s2 ∩ P j := congrFun heq j
        rw [hjeq] at hmem
        exact (Finset.mem_inter.mp hmem).1
      · intro hp2
        obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp (h2 hp2)
        have hmem : p ∈ s2 ∩ P j := Finset.mem_inter.mpr ⟨hp2, hpj⟩
        have hjeq : s1 ∩ P j = s2 ∩ P j := congrFun heq j
        rw [← hjeq] at hmem
        exact (Finset.mem_inter.mp hmem).1
    · intro f hf
      have hfD := Fintype.mem_piFinset.mp hf
      let s := Finset.univ.biUnion f
      have hs_inter : ∀ j : Fin m, s ∩ P j = f j := fun j => by
        ext p; simp only [s, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨i, hpi⟩, hpj⟩
          by_cases hij : i = j
          · rwa [← hij]
          · exact absurd hpj (Finset.disjoint_left.mp (hdisj hij) (hD i (f i) (hfD i) hpi))
        · intro hpj; exact ⟨⟨j, hpj⟩, hD j (f j) (hfD j) hpj⟩
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, fun j => by rw [hs_inter j]; exact hfD j⟩,
        funext hs_inter⟩
      intro p hp
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hD j (f j) (hfD j) hpj⟩
    · intro s hs
      have hsP : s ⊆ Finset.univ.biUnion P := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
      have hs_eq : s = Finset.univ.biUnion (fun j => s ∩ P j) := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨fun hp => by obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp (hsP hp); exact ⟨j, hp, hpj⟩,
          fun ⟨_, hp, _⟩ => hp⟩
      have hd_s : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) (fun j => s ∩ P j) :=
        fun i _ j _ hij => (hdisj hij).mono Finset.inter_subset_right Finset.inter_subset_right
      have hcard : s.card = ∑ j : Fin m, (s ∩ P j).card := by
        conv_lhs => rw [hs_eq]
        exact Finset.card_biUnion hd_s
      have hprod : ∏ p ∈ s, w p = ∏ j : Fin m, ∏ p ∈ s ∩ P j, w p := by
        conv_lhs => rw [hs_eq]
        exact Finset.prod_biUnion hd_s
      rw [hcard, hprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  unfold evalSieve
  rw [hbij, prod_sum_piFinset]

private lemma evalSieve_truncation (B : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :
    evalSieve (B.powerset.filter fun t => t.card ≤ k) w = truncation B w k := by
  unfold evalSieve truncation
  have hpart : B.powerset.filter (fun t => t.card ≤ k) =
      (Finset.range (k + 1)).biUnion (fun r => B.powersetCard r) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨h1, h2⟩ => ⟨t.card, by omega, h1, rfl⟩, fun ⟨r, hr, h1, h2⟩ => ⟨h1, by omega⟩⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    unfold elementary; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_powersetCard.mp ht).2]
  · intro r1 _ r2 _ hne
    exact Finset.disjoint_left.mpr fun t h1 h2 =>
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

private lemma evalSieve_smallUpperSet {m : ℕ} (P : Fin m → Finset ℕ)
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j))) (w : ℕ → ℝ) :
    evalSieve (smallUpperSet P) w = FareyBrun.box P w (fun j => 2 * (6 + j.val)) := by
  let D : Fin m → Finset (Finset ℕ) := fun j => (P j).powerset.filter fun t => t.card ≤ 2 * (6 + j.val)
  have heq : smallUpperSet P = (Finset.univ.biUnion P).powerset.filter fun s => ∀ j : Fin m, s ∩ P j ∈ D j := by
    ext s; simp only [smallUpperSet, D, Finset.mem_filter, Finset.mem_powerset]
    exact and_congr_right fun _ => forall_congr' fun j => ⟨fun h => ⟨Finset.inter_subset_right, h⟩, fun h => h.2⟩
  rw [heq, evalSieve_filter_box P hdisj w D (fun j t ht => Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1)]
  unfold FareyBrun.box
  exact Finset.prod_congr rfl fun j _ => evalSieve_truncation (P j) w (2 * (6 + j.val))

private lemma evalSieve_smallSliceSet {m : ℕ} (P : Fin m → Finset ℕ)
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j))) (w : ℕ → ℝ) (j : Fin m) :
    evalSieve (smallSliceSet P j) w =
      -(elementary (P j) w (2 * (6 + j.val) + 1) *
        ∏ i ∈ Finset.univ.erase j, truncation (P i) w (2 * (6 + i.val))) := by
  let D : Fin m → Finset (Finset ℕ) := fun i =>
    if i = j then (P i).powersetCard (2 * (6 + i.val) + 1)
    else (P i).powerset.filter fun t => t.card ≤ 2 * (6 + i.val)
  have heq : smallSliceSet P j = (Finset.univ.biUnion P).powerset.filter fun s => ∀ i : Fin m, s ∩ P i ∈ D i := by
    ext s; simp only [smallSliceSet, D, Finset.mem_filter, Finset.mem_powerset]
    refine and_congr_right fun _ => ⟨fun ⟨hj, hne⟩ i => ?_, fun h => ?_⟩
    · split_ifs with hij
      · subst hij; exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hj⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hne i hij⟩
    · refine ⟨?_, fun i hij => ?_⟩
      · have h1 := h j; simp only [ite_true, Finset.mem_powersetCard] at h1; exact h1.2
      · have h1 := h i; simp only [hij, ite_false, Finset.mem_filter] at h1; exact h1.2
  have hD : ∀ i, ∀ t ∈ D i, t ⊆ P i := fun i t ht => by
    dsimp [D] at ht; split_ifs at ht
    · exact (Finset.mem_powersetCard.mp ht).1
    · exact Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  rw [heq, evalSieve_filter_box P hdisj w D hD, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hj_eval : evalSieve (D j) w = -elementary (P j) w (2 * (6 + j.val) + 1) := by
    dsimp [D]; simp only [ite_true]; unfold evalSieve elementary
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [(Finset.mem_powersetCard.mp ht).2, pow_succ, pow_mul, neg_one_sq, one_pow]; ring
  have hi_eval : ∀ i ∈ Finset.univ.erase j, evalSieve (D i) w = truncation (P i) w (2 * (6 + i.val)) := by
    intro i hi
    have hne : i ≠ j := Finset.ne_of_mem_erase hi
    dsimp [D]; simp only [hne, ite_false]; exact evalSieve_truncation (P i) w (2 * (6 + i.val))
  rw [hj_eval, Finset.prod_congr rfl hi_eval]; ring

private lemma evalSieve_smallLowerSet {m : ℕ} (P : Fin m → Finset ℕ)
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j))) (w : ℕ → ℝ) :
    evalSieve (smallLowerSet P) w = FareyBrun.lower P w (fun j => 6 + j.val) := by
  have hd_up : Disjoint (smallUpperSet P) (Finset.univ.biUnion (smallSliceSet P)) := by
    refine Finset.disjoint_left.mpr fun s hs1 hs2 => ?_
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hs2
    have h1 := (Finset.mem_filter.mp hs1).2 j
    have h2 := (Finset.mem_filter.mp hj).2.1
    omega
  have hd_sl : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) (smallSliceSet P) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun s hsi hsj => ?_
    have h1 := (Finset.mem_filter.mp hsi).2.1
    have h2 := (Finset.mem_filter.mp hsj).2.2 i hij
    omega
  unfold smallLowerSet evalSieve
  rw [Finset.sum_union hd_up, Finset.sum_biUnion hd_sl]
  change evalSieve (smallUpperSet P) w + ∑ j : Fin m, evalSieve (smallSliceSet P j) w = _
  rw [evalSieve_smallUpperSet P hdisj w]
  simp_rw [evalSieve_smallSliceSet P hdisj w, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  exact (FareyBrun.lower_as_error P w (fun j => 6 + j.val)).symm

private lemma small_sieve_support {m : ℕ} (P : Fin m → Finset ℕ)
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j))) {y : ℝ} (hy : 1 ≤ y)
    (hP_le : ∀ j : Fin m, ∀ p ∈ P j, (p : ℝ) ≤ FareyBrun.edge y j.val)
    {s : Finset ℕ} (hs : s ∈ smallLowerSet P) :
    (∏ p ∈ s, (p : ℝ)) ≤ y ^ (30 : ℕ) := by
  have hs_sub : s ⊆ Finset.univ.biUnion P := by
    rcases Finset.mem_union.mp hs with h1 | h2
    · exact Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp hj).1
  have hs_card : ∀ j : Fin m, (s ∩ P j).card ≤ 13 + 2 * j.val := by
    intro j
    rcases Finset.mem_union.mp hs with h1 | h2
    · have := (Finset.mem_filter.mp h1).2 j; omega
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h2
      by_cases hji : j = i
      · subst hji; have := (Finset.mem_filter.mp hi).2.1; omega
      · have := (Finset.mem_filter.mp hi).2.2 j hji; omega
  have hs_eq : s = Finset.univ.biUnion (fun j => s ∩ P j) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    exact ⟨fun hp => by obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp (hs_sub hp); exact ⟨j, hp, hpj⟩,
      fun ⟨_, hp, _⟩ => hp⟩
  have hd_s : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) (fun j => s ∩ P j) :=
    fun i _ j _ hij => (hdisj hij).mono Finset.inter_subset_right Finset.inter_subset_right
  have hy0 : 0 < y := by linarith only [hy]
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
  have hedge_ge1 : ∀ j : Fin m, 1 ≤ FareyBrun.edge y j.val := fun j => by
    unfold FareyBrun.edge; exact Real.one_le_exp (div_nonneg hlog_nn (by positivity))
  have hblk : ∀ j : Fin m, (∏ p ∈ s ∩ P j, (p : ℝ)) ≤
      Real.exp (((13 + 2 * j.val : ℕ) : ℝ) / (2 : ℝ) ^ j.val * Real.log y) := by
    intro j
    have h1 : (∏ p ∈ s ∩ P j, (p : ℝ)) ≤ (FareyBrun.edge y j.val) ^ (s ∩ P j).card := by
      calc _ ≤ ∏ _p ∈ s ∩ P j, FareyBrun.edge y j.val :=
            fareyProdLe (fun _ _ => Nat.cast_nonneg _) (fun p hp => hP_le j p (Finset.mem_inter.mp hp).2)
        _ = _ := Finset.prod_const _
    have h2 : (FareyBrun.edge y j.val) ^ (s ∩ P j).card ≤ (FareyBrun.edge y j.val) ^ (13 + 2 * j.val) :=
      pow_le_pow_right₀ (hedge_ge1 j) (hs_card j)
    refine (h1.trans h2).trans_eq ?_
    unfold FareyBrun.edge; rw [← Real.exp_nat_mul]; congr 1; ring
  have hsum_wt : (∑ j : Fin m, ((13 + 2 * j.val : ℕ) : ℝ) / (2 : ℝ) ^ j.val) ≤ 30 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((13 + 2 * j : ℕ) : ℝ) / (2 : ℝ) ^ j) m]
    have hsplit : (∑ j ∈ Finset.range m, ((13 + 2 * j : ℕ) : ℝ) / (2 : ℝ) ^ j) =
        11 * (∑ j ∈ Finset.range m, (1 : ℝ) / (2 : ℝ) ^ j) +
        ∑ j ∈ Finset.range m, 2 * ((j : ℝ) + 1) / (2 : ℝ) ^ j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
    rw [hsplit]
    linarith only [geom_2_le m, weighted_geometric_budget m]
  calc (∏ p ∈ s, (p : ℝ))
      = ∏ j : Fin m, ∏ p ∈ s ∩ P j, (p : ℝ) := by conv_lhs => rw [hs_eq]; exact Finset.prod_biUnion hd_s
    _ ≤ ∏ j : Fin m, Real.exp (((13 + 2 * j.val : ℕ) : ℝ) / (2 : ℝ) ^ j.val * Real.log y) :=
        fareyProdLe (fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (fun j _ => hblk j)
    _ = Real.exp ((∑ j : Fin m, ((13 + 2 * j.val : ℕ) : ℝ) / (2 : ℝ) ^ j.val) * Real.log y) := by
        rw [← Real.exp_sum, Finset.sum_mul]
    _ ≤ Real.exp ((30 : ℝ) * Real.log y) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum_wt hlog_nn)
    _ = y ^ (30 : ℕ) := by
        rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hy0]

private lemma expectJoint_block_prod {m : ℕ} (n : ℕ) (P : Fin m → Finset ℕ)
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (D1 D2 : Fin m → Finset (Finset ℕ))
    (hD1 : ∀ j, ∀ t ∈ D1 j, t ⊆ P j) (hD2 : ∀ j, ∀ t ∈ D2 j, t ⊆ P j) :
    let U1 := (Finset.univ.biUnion P).powerset.filter fun s => ∀ j : Fin m, s ∩ P j ∈ D1 j
    let U2 := (Finset.univ.biUnion P).powerset.filter fun s => ∀ j : Fin m, s ∩ P j ∈ D2 j
    expectJoint n (Finset.univ.biUnion P) (fun x y => evalSieve U1 x * evalSieve U2 y) =
      ∏ j : Fin m, expectJoint n (P j) (fun x y => evalSieve (D1 j) x * evalSieve (D2 j) y) := by
  intro U1 U2
  have hU1 : ∀ s ∈ U1, s ⊆ Finset.univ.biUnion P := fun s hs => Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
  have hU2 : ∀ t ∈ U2, t ⊆ Finset.univ.biUnion P := fun t ht => Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  rw [expectJoint_evalSieve_mul n hU1 hU2]
  simp_rw [expectJoint_evalSieve_mul n (hD1 _) (hD2 _)]
  have hsum_split : ∀ (f : Finset ℕ → Finset ℕ → ℝ),
      (∑ s ∈ U1, ∑ t ∈ U2, f s t) =
      ∑ a ∈ Fintype.piFinset D1, ∑ b ∈ Fintype.piFinset D2,
        f (Finset.univ.biUnion a) (Finset.univ.biUnion b) := by
    intro f
    have hbij : ∀ (D : Fin m → Finset (Finset ℕ)) (hD : ∀ j, ∀ t ∈ D j, t ⊆ P j) (g : Finset ℕ → ℝ),
        (∑ s ∈ (Finset.univ.biUnion P).powerset.filter (fun s => ∀ j, s ∩ P j ∈ D j), g s) =
        ∑ a ∈ Fintype.piFinset D, g (Finset.univ.biUnion a) := by
      intro D hD g
      refine Finset.sum_nbij (fun s j => s ∩ P j) ?_ ?_ ?_ ?_
      · intro s hs; exact Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hs).2
      · intro s1 hs1 s2 hs2 heq
        have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hs1).1
        have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hs2).1
        ext p; constructor
        · intro hp1; obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp (h1 hp1)
          have hm : p ∈ s1 ∩ P j := Finset.mem_inter.mpr ⟨hp1, hpj⟩
          have hjeq : s1 ∩ P j = s2 ∩ P j := congrFun heq j
          rw [hjeq] at hm; exact (Finset.mem_inter.mp hm).1
        · intro hp2; obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp (h2 hp2)
          have hm : p ∈ s2 ∩ P j := Finset.mem_inter.mpr ⟨hp2, hpj⟩
          have hjeq : s1 ∩ P j = s2 ∩ P j := congrFun heq j
          rw [← hjeq] at hm; exact (Finset.mem_inter.mp hm).1
      · intro a ha
        have haD := Fintype.mem_piFinset.mp ha
        have hi : ∀ j, (Finset.univ.biUnion a) ∩ P j = a j := fun j => by
          ext p; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun ⟨⟨i, hpi⟩, hpj⟩ => by
            by_cases hij : i = j; rwa [← hij]
            exact absurd hpj (Finset.disjoint_left.mp (hdisj hij) (hD i (a i) (haD i) hpi)),
            fun hpj => ⟨⟨j, hpj⟩, hD j (a j) (haD j) hpj⟩⟩
        refine ⟨Finset.univ.biUnion a, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
          fun j => by rw [hi j]; exact haD j⟩, funext hi⟩
        intro p hp; obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hD j (a j) (haD j) hpj⟩
      · intro s hs
        have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
        congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨fun hp => by obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp (h1 hp); exact ⟨j, hp, hpj⟩,
          fun ⟨_, hp, _⟩ => hp⟩
    rw [hbij D1 hD1]
    exact Finset.sum_congr rfl fun a _ => hbij D2 hD2 _
  rw [hsum_split]
  have hprod_hJ : ∀ (a : Fin m → Finset ℕ) (b : Fin m → Finset ℕ),
      (∀ j, a j ⊆ P j) → (∀ j, b j ⊆ P j) →
      ((-1 : ℝ) ^ (Finset.univ.biUnion a).card * (-1 : ℝ) ^ (Finset.univ.biUnion b).card) *
        hJointSet n (Finset.univ.biUnion a) (Finset.univ.biUnion b) =
      ∏ j : Fin m, ((-1 : ℝ) ^ (a j).card * (-1 : ℝ) ^ (b j).card) * hJointSet n (a j) (b j) := by
    intro a b ha hb
    have hda : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) a :=
      fun i _ j _ hij => (hdisj hij).mono (ha i) (ha j)
    have hdb : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) b :=
      fun i _ j _ hij => (hdisj hij).mono (hb i) (hb j)
    have hca : (Finset.univ.biUnion a).card = ∑ j : Fin m, (a j).card := Finset.card_biUnion hda
    have hcb : (Finset.univ.biUnion b).card = ∑ j : Fin m, (b j).card := Finset.card_biUnion hdb
    have hJ : ∀ (I : Finset (Fin m)),
        hJointSet n (I.biUnion a) (I.biUnion b) = ∏ j ∈ I, hJointSet n (a j) (b j) := by
      intro I; induction I using Finset.induction_on with
      | empty =>
        rw [Finset.biUnion_empty, Finset.biUnion_empty, Finset.prod_empty]
        unfold hJointSet
        rw [Finset.sdiff_empty, Finset.inter_empty, Finset.prod_empty, Finset.prod_empty]
        norm_num
      | insert j I hj ih =>
        rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.prod_insert hj, ← ih]
        have hd : Disjoint (P j) (I.biUnion P) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
          obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp2
          exact Finset.disjoint_left.mp (hdisj (fun heq : j = i => hj (heq ▸ hi))) hp1 hpi
        exact hJointSet_union_disjoint n hd (ha j) (hb j)
          (Finset.biUnion_subset.mpr fun i hi => (ha i).trans (Finset.subset_biUnion_of_mem P hi))
          (Finset.biUnion_subset.mpr fun i hi => (hb i).trans (Finset.subset_biUnion_of_mem P hi))
    rw [hca, hcb, hJ Finset.univ, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  have hrhs : (∏ j : Fin m, ∑ s ∈ D1 j, ∑ t ∈ D2 j, ((-1 : ℝ) ^ s.card * (-1 : ℝ) ^ t.card) * hJointSet n s t) =
      ∑ a ∈ Fintype.piFinset D1, ∑ b ∈ Fintype.piFinset D2,
        ∏ j : Fin m, ((-1 : ℝ) ^ (a j).card * (-1 : ℝ) ^ (b j).card) * hJointSet n (a j) (b j) := by
    rw [prod_sum_piFinset]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact prod_sum_piFinset D2 (fun j t => ((-1 : ℝ) ^ (a j).card * (-1 : ℝ) ^ t.card) * hJointSet n (a j) t)
  rw [hrhs]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  exact hprod_hJ a b (fun j => hD1 j (a j) (Fintype.mem_piFinset.mp ha j))
    (fun j => hD2 j (b j) (Fintype.mem_piFinset.mp hb j))

private lemma small_sieve_joint_expect {m : ℕ} (n : ℕ) (P : Fin m → Finset ℕ)
    (hdisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hgt : ∀ j : Fin m, ∀ p ∈ P j, 4096 < p)
    (hsum : ∀ j : Fin m, ∑ p ∈ P j, w1 n p ≤ 7 / 10) :
    let S := Finset.univ.biUnion P
    let V := ∏ p ∈ S, (1 - wUnion n p)
    V ≤ expectJoint n S (fun x y => evalSieve (smallUpperSet P) x * evalSieve (smallUpperSet P) y) ∧
    expectJoint n S (fun x y => evalSieve (smallUpperSet P) x * evalSieve (smallUpperSet P) y) ≤ (101 / 100 : ℝ) * V ∧
    expectJoint n S (fun x y => (evalSieve (smallUpperSet P) x - evalSieve (smallLowerSet P) x) *
      evalSieve (smallUpperSet P) y) ≤ (1 / 500 : ℝ) * V := by
  intro S V
  let D_up : Fin m → Finset (Finset ℕ) := fun j => (P j).powerset.filter fun t => t.card ≤ 2 * (6 + j.val)
  have hD_up : ∀ j, ∀ t ∈ D_up j, t ⊆ P j := fun j t ht => Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  have hU_eq : smallUpperSet P = S.powerset.filter fun s => ∀ j : Fin m, s ∩ P j ∈ D_up j := by
    ext s; simp only [smallUpperSet, S, D_up, Finset.mem_filter, Finset.mem_powerset]
    exact and_congr_right fun _ => forall_congr' fun j => ⟨fun h => ⟨Finset.inter_subset_right, h⟩, fun h => h.2⟩
  have hV_prod : V = ∏ j : Fin m, ∏ p ∈ P j, (1 - wUnion n p) := by
    dsimp [V, S]; exact Finset.prod_biUnion fun i _ j _ hij => hdisj hij
  have hV_pos : ∀ j : Fin m, 0 < ∏ p ∈ P j, (1 - wUnion n p) := fun j =>
    Finset.prod_pos fun p hp => sub_pos.mpr (wUnion_lt_one n p (by have := hgt j p hp; omega))
  have hUU : expectJoint n S (fun x y => evalSieve (smallUpperSet P) x * evalSieve (smallUpperSet P) y) =
      ∏ j : Fin m, expectJoint n (P j) (fun x y => truncation (P j) x (2 * (6 + j.val)) *
        truncation (P j) y (2 * (6 + j.val))) := by
    rw [hU_eq, expectJoint_block_prod n P hdisj D_up D_up hD_up hD_up]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [D_up]; simp_rw [evalSieve_truncation]
  have hgeom20 : (∑ j : Fin m, (1 / 600 : ℝ) * (1 / 20 : ℝ) ^ j.val) ≤ 1 / 570 := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 / 20 : ℝ) ^ j) m]
    have hg : ∑ j ∈ Finset.range m, (1 / 20 : ℝ) ^ j ≤ 20 / 19 := by
      have hsc := geom_sum_mul (1 / 20 : ℝ) m
      have hnn : (0 : ℝ) ≤ (1 / 20 : ℝ) ^ m := by positivity
      linarith only [hsc, hnn]
    linarith only [hg]
  have hblk_bd := fun j : Fin m => small_block_joint_bounds n j.val (P j) (hgt j) (hsum j)
  have hUU_lo : V ≤ expectJoint n S (fun x y => evalSieve (smallUpperSet P) x * evalSieve (smallUpperSet P) y) := by
    rw [hV_prod, hUU]
    exact fareyProdLe (fun j _ => (hV_pos j).le) (fun j _ => (hblk_bd j).1)
  have hUU_hi : expectJoint n S (fun x y => evalSieve (smallUpperSet P) x * evalSieve (smallUpperSet P) y) ≤
      (101 / 100 : ℝ) * V := by
    rw [hUU]
    have hprod_le : (∏ j : Fin m, expectJoint n (P j) (fun x y => truncation (P j) x (2 * (6 + j.val)) *
          truncation (P j) y (2 * (6 + j.val)))) ≤
        ∏ j : Fin m, (∏ p ∈ P j, (1 - wUnion n p)) * Real.exp ((1 / 600 : ℝ) * (1 / 20 : ℝ) ^ j.val) := by
      refine fareyProdLe (fun j _ => (hV_pos j).le.trans (hblk_bd j).1) fun j _ => ?_
      refine (hblk_bd j).2.1.trans (mul_le_mul_of_nonneg_left ?_ (hV_pos j).le)
      linarith only [Real.add_one_le_exp ((1 / 600 : ℝ) * (1 / 20 : ℝ) ^ j.val)]
    have hexp_le : Real.exp (1 / 570 : ℝ) ≤ 101 / 100 :=
      exp_upper_nat 0 (by norm_num) (by norm_num)
    calc _ ≤ (∏ j : Fin m, ∏ p ∈ P j, (1 - wUnion n p)) *
            Real.exp (∑ j : Fin m, (1 / 600 : ℝ) * (1 / 20 : ℝ) ^ j.val) := by
          rwa [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod_le
      _ ≤ V * Real.exp (1 / 570 : ℝ) := by
          rw [hV_prod]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgeom20)
            (Finset.prod_nonneg fun j _ => (hV_pos j).le)
      _ ≤ (101 / 100 : ℝ) * V := by
          have hVn : 0 ≤ V := by rw [hV_prod]; exact Finset.prod_nonneg fun j _ => (hV_pos j).le
          nlinarith only [hexp_le, hVn]
  refine ⟨hUU_lo, hUU_hi, ?_⟩
  have hdiff_eq : ∀ x y : ℕ → ℝ,
      (evalSieve (smallUpperSet P) x - evalSieve (smallLowerSet P) x) * evalSieve (smallUpperSet P) y =
      ∑ j : Fin m, (-evalSieve (smallSliceSet P j) x) * evalSieve (smallUpperSet P) y := by
    intro x y
    have hlow := evalSieve_smallLowerSet P hdisj x
    have hup := evalSieve_smallUpperSet P hdisj x
    rw [FareyBrun.lower_as_error] at hlow
    have hsum_sl : ∑ j : Fin m, (-evalSieve (smallSliceSet P j) x) =
        evalSieve (smallUpperSet P) x - evalSieve (smallLowerSet P) x := by
      simp_rw [evalSieve_smallSliceSet P hdisj x, neg_neg]
      linarith only [hlow, hup]
    rw [← hsum_sl, Finset.sum_mul]
  have hsum_exp : expectJoint n S (fun x y => (evalSieve (smallUpperSet P) x - evalSieve (smallLowerSet P) x) *
        evalSieve (smallUpperSet P) y) =
      ∑ j : Fin m, expectJoint n S (fun x y => (-evalSieve (smallSliceSet P j) x) * evalSieve (smallUpperSet P) y) := by
    simp_rw [hdiff_eq]
    unfold expectJoint; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hsum_exp]
  have hslice_bd : ∀ j : Fin m,
      expectJoint n S (fun x y => (-evalSieve (smallSliceSet P j) x) * evalSieve (smallUpperSet P) y) ≤
        ((1 / 600 : ℝ) * (1 / 20 : ℝ) ^ j.val) *
        expectJoint n S (fun x y => evalSieve (smallUpperSet P) x * evalSieve (smallUpperSet P) y) := by
    intro j
    let Dj : Fin m → Finset (Finset ℕ) := fun i =>
      if i = j then (P i).powersetCard (2 * (6 + i.val) + 1) else D_up i
    have hDj : ∀ i, ∀ t ∈ Dj i, t ⊆ P i := fun i t ht => by
      dsimp [Dj] at ht; split_ifs at ht
      · exact (Finset.mem_powersetCard.mp ht).1
      · exact hD_up i t ht
    have hSj_eq : smallSliceSet P j = S.powerset.filter fun s => ∀ i : Fin m, s ∩ P i ∈ Dj i := by
      ext s; simp only [smallSliceSet, S, Dj, D_up, Finset.mem_filter, Finset.mem_powerset]
      refine and_congr_right fun _ => ⟨fun ⟨hj, hne⟩ i => ?_, fun h => ?_⟩
      · split_ifs with hij
        · subst hij; exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hj⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hne i hij⟩
      · refine ⟨?_, fun i hij => ?_⟩
        · have h1 := h j; simp only [ite_true, Finset.mem_powersetCard] at h1; exact h1.2
        · have h1 := h i; simp only [hij, ite_false, Finset.mem_filter] at h1; exact h1.2
    have hneg : expectJoint n S (fun x y => (-evalSieve (smallSliceSet P j) x) * evalSieve (smallUpperSet P) y) =
        -(expectJoint n S (fun x y => evalSieve (smallSliceSet P j) x * evalSieve (smallUpperSet P) y)) := by
      have h1 := expectJoint_const_mul n S (-1) (fun x y => evalSieve (smallSliceSet P j) x * evalSieve (smallUpperSet P) y)
      convert h1 using 1
      · unfold expectJoint; exact Finset.sum_congr rfl fun _ _ => by ring
      · ring
    rw [hneg]
    conv_lhs => rw [hSj_eq, hU_eq, expectJoint_block_prod n P hdisj Dj D_up hDj hD_up,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hj_term : -(expectJoint n (P j) (fun x y => evalSieve (Dj j) x * evalSieve (D_up j) y)) =
        expectJoint n (P j) (fun x y => elementary (P j) x (2 * (6 + j.val) + 1) *
          truncation (P j) y (2 * (6 + j.val))) := by
      have hev : ∀ x : ℕ → ℝ, evalSieve (Dj j) x = -elementary (P j) x (2 * (6 + j.val) + 1) := fun x => by
        dsimp [Dj]; simp only [ite_true]; unfold evalSieve elementary
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [(Finset.mem_powersetCard.mp ht).2, pow_succ, pow_mul, neg_one_sq, one_pow]; ring
      have htr : ∀ y : ℕ → ℝ, evalSieve (D_up j) y = truncation (P j) y (2 * (6 + j.val)) := fun y =>
        evalSieve_truncation (P j) y (2 * (6 + j.val))
      simp_rw [hev, htr]
      unfold expectJoint
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hi_term : ∀ i ∈ Finset.univ.erase j,
        expectJoint n (P i) (fun x y => evalSieve (Dj i) x * evalSieve (D_up i) y) =
        expectJoint n (P i) (fun x y => truncation (P i) x (2 * (6 + i.val)) *
          truncation (P i) y (2 * (6 + i.val))) := by
      intro i hi
      have hne := Finset.ne_of_mem_erase hi
      dsimp only [Dj]; simp only [hne, ite_false]; dsimp only [D_up]; simp_rw [evalSieve_truncation]
    rw [← neg_mul, hj_term, Finset.prod_congr rfl hi_term, hUU,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest_nn : 0 ≤ ∏ i ∈ Finset.univ.erase j,
        expectJoint n (P i) (fun x y => truncation (P i) x (2 * (6 + i.val)) *
          truncation (P i) y (2 * (6 + i.val))) :=
      Finset.prod_nonneg fun i _ => (hV_pos i).le.trans (hblk_bd i).1
    have hj_le : expectJoint n (P j) (fun x y => elementary (P j) x (2 * (6 + j.val) + 1) *
          truncation (P j) y (2 * (6 + j.val))) ≤
        ((1 / 600 : ℝ) * (1 / 20 : ℝ) ^ j.val) *
        expectJoint n (P j) (fun x y => truncation (P j) x (2 * (6 + j.val)) *
          truncation (P j) y (2 * (6 + j.val))) := by
      have h1 := (hblk_bd j).2.2
      have h2 := mul_le_mul_of_nonneg_right (hblk_bd j).1 (by positivity : (0 : ℝ) ≤ (1 / 600 : ℝ) * (1 / 20 : ℝ) ^ j.val)
      linarith only [h1, h2]
    calc _ ≤ (((1 / 600 : ℝ) * (1 / 20 : ℝ) ^ j.val) *
            expectJoint n (P j) (fun x y => truncation (P j) x (2 * (6 + j.val)) *
              truncation (P j) y (2 * (6 + j.val)))) *
            ∏ i ∈ Finset.univ.erase j,
              expectJoint n (P i) (fun x y => truncation (P i) x (2 * (6 + i.val)) *
                truncation (P i) y (2 * (6 + i.val))) :=
          mul_le_mul_of_nonneg_right hj_le hrest_nn
      _ = _ := by ring
  calc ∑ j : Fin m, expectJoint n S (fun x y => (-evalSieve (smallSliceSet P j) x) * evalSieve (smallUpperSet P) y)
      ≤ ∑ j : Fin m, ((1 / 600 : ℝ) * (1 / 20 : ℝ) ^ j.val) *
          expectJoint n S (fun x y => evalSieve (smallUpperSet P) x * evalSieve (smallUpperSet P) y) :=
        Finset.sum_le_sum fun j _ => hslice_bd j
    _ = (∑ j : Fin m, (1 / 600 : ℝ) * (1 / 20 : ℝ) ^ j.val) *
          expectJoint n S (fun x y => evalSieve (smallUpperSet P) x * evalSieve (smallUpperSet P) y) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (1 / 570 : ℝ) * ((101 / 100 : ℝ) * V) := by
        have hVn : 0 ≤ V := by rw [hV_prod]; exact Finset.prod_nonneg fun j _ => (hV_pos j).le
        exact mul_le_mul hgeom20 hUU_hi (hVn.trans hUU_lo) (by norm_num)
    _ ≤ (1 / 500 : ℝ) * V := by
        have hVn : 0 ≤ V := by rw [hV_prod]; exact Finset.prod_nonneg fun j _ => (hV_pos j).le
        nlinarith only [hVn]

private lemma prod_one_add_eq_sum_powerset (S : Finset ℕ) (w : ℕ → ℝ) :
    (∏ p ∈ S, (1 + w p)) = ∑ s ∈ S.powerset, ∏ p ∈ s, w p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset ℕ)) := fun s hs t ht heq => by
        have hsa : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
        have hta : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
        ext q; by_cases hqa : q = a
        · subst hqa; simp [hsa, hta]
        · have hm := Finset.ext_iff.mp heq q; simp [Finset.mem_insert, hqa] at hm; exact hm
      rw [Finset.sum_image hinj, add_mul, one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun s hs => ?_
      have hsa : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
      rw [Finset.prod_insert hsa]
    · refine Finset.disjoint_left.mpr fun s hs1 hs2 => ?_
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs2
      exact ha (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self a t))

private lemma big_sieve_correlation (n : ℕ) (P_B : Finset ℕ) (hB : ∀ p ∈ P_B, 5 ≤ p)
    (D1 D2 : Finset (Finset ℕ)) (hD1 : ∀ s ∈ D1, s ⊆ P_B) (hD2 : ∀ t ∈ D2, t ⊆ P_B) :
    let B_div := P_B.filter (fun p => p ∣ n + 4)
    |expectJoint n P_B (fun x y => evalSieve D1 x * evalSieve D2 y) -
      evalSieve D1 (w1 n) * evalSieve D2 (w1 n)| ≤
      ((∏ p ∈ B_div, (1 + w1 n p)) - 1 + ∑ p ∈ P_B, (w1 n p) ^ 2) *
        (∏ p ∈ P_B, (1 + w1 n p)) ^ 2 := by
  intro B_div
  have hw1 : ∀ p ∈ P_B, 0 ≤ w1 n p := fun p hp => w1_nonneg n p (hB p hp)
  have hexp_ind : evalSieve D1 (w1 n) * evalSieve D2 (w1 n) =
      ∑ s ∈ D1, ∑ t ∈ D2, ((-1 : ℝ) ^ s.card * (-1 : ℝ) ^ t.card) *
        ((∏ p ∈ s, w1 n p) * (∏ p ∈ t, w1 n p)) := by
    unfold evalSieve; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  rw [expectJoint_evalSieve_mul n hD1 hD2, hexp_ind, ← Finset.sum_sub_distrib]
  have hterm_abs : |∑ s ∈ D1, (∑ t ∈ D2, ((-1 : ℝ) ^ s.card * (-1 : ℝ) ^ t.card) * hJointSet n s t -
        ∑ t ∈ D2, ((-1 : ℝ) ^ s.card * (-1 : ℝ) ^ t.card) * ((∏ p ∈ s, w1 n p) * (∏ p ∈ t, w1 n p)))| ≤
      ∑ s ∈ P_B.powerset, ∑ t ∈ P_B.powerset,
        |hJointSet n s t - (∏ p ∈ s, w1 n p) * (∏ p ∈ t, w1 n p)| := by
    have h1 : |∑ s ∈ D1, (∑ t ∈ D2, ((-1 : ℝ) ^ s.card * (-1 : ℝ) ^ t.card) * hJointSet n s t -
          ∑ t ∈ D2, ((-1 : ℝ) ^ s.card * (-1 : ℝ) ^ t.card) * ((∏ p ∈ s, w1 n p) * (∏ p ∈ t, w1 n p)))| ≤
        ∑ s ∈ D1, ∑ t ∈ D2, |hJointSet n s t - (∏ p ∈ s, w1 n p) * (∏ p ∈ t, w1 n p)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      rw [← mul_sub]
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, le_rfl]
    refine h1.trans ?_
    have hD1p : D1 ⊆ P_B.powerset := fun s hs => Finset.mem_powerset.mpr (hD1 s hs)
    have hD2p : D2 ⊆ P_B.powerset := fun t ht => Finset.mem_powerset.mpr (hD2 t ht)
    exact (Finset.sum_le_sum fun s _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hD2p fun _ _ _ => abs_nonneg _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hD1p fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  apply hterm_abs.trans
  have hpair_bd : ∀ s ∈ P_B.powerset, ∀ t ∈ P_B.powerset,
      |hJointSet n s t - (∏ p ∈ s, w1 n p) * (∏ p ∈ t, w1 n p)| ≤
        (if (s ∩ t).Nonempty ∧ s ∩ t ⊆ B_div then hJointSet n s t else 0) +
        ∑ p ∈ P_B, if p ∈ s ∧ p ∈ t then (∏ q ∈ s, w1 n q) * (∏ q ∈ t, w1 n q) else 0 := by
    intro s hs t ht
    have hsB := Finset.mem_powerset.mp hs
    have htB := Finset.mem_powerset.mp ht
    have hprod_nn : 0 ≤ (∏ p ∈ s, w1 n p) * (∏ p ∈ t, w1 n p) :=
      mul_nonneg (Finset.prod_nonneg fun p hp => hw1 p (hsB hp))
        (Finset.prod_nonneg fun p hp => hw1 p (htB hp))
    have hsum_nn : 0 ≤ ∑ p ∈ P_B, if p ∈ s ∧ p ∈ t then (∏ q ∈ s, w1 n q) * (∏ q ∈ t, w1 n q) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs; exact hprod_nn; exact le_rfl
    by_cases hne : (s ∩ t).Nonempty
    · by_cases hsub : s ∩ t ⊆ B_div
      · have hle : (∏ p ∈ s, w1 n p) * (∏ p ∈ t, w1 n p) ≤ hJointSet n s t := by
          have hs_eq : (∏ p ∈ s, w1 n p) = (∏ p ∈ s \ t, w1 n p) * (∏ p ∈ s ∩ t, w1 n p) := by
            rw [← Finset.prod_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
          have ht_eq : (∏ p ∈ t, w1 n p) = (∏ p ∈ t \ s, w1 n p) * (∏ p ∈ s ∩ t, w1 n p) := by
            rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter t s), Finset.sdiff_union_inter]
          have h12 : (∏ p ∈ s ∩ t, w12 n p) = ∏ p ∈ s ∩ t, w1 n p :=
            Finset.prod_congr rfl fun p hp => by unfold w12; rw [ite_eq_left (Finset.mem_filter.mp (hsub hp)).2]
          have hle1 : (∏ p ∈ s ∩ t, w1 n p) ≤ 1 :=
            (fareyProdLe (fun p hp => hw1 p (hsB (Finset.mem_inter.mp hp).1))
              (fun p hp => (w1_le_inv_sub_two n p (hB p (hsB (Finset.mem_inter.mp hp).1))).trans
                (by have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hB p (hsB (Finset.mem_inter.mp hp).1)
                    exact (div_le_one (by linarith only [hpR])).mpr (by linarith only [hpR])))).trans_eq Finset.prod_const_one
          rw [hs_eq, ht_eq]; unfold hJointSet; rw [h12]
          have hnn1 : 0 ≤ (∏ p ∈ s \ t, w1 n p) * (∏ p ∈ t \ s, w1 n p) * (∏ p ∈ s ∩ t, w1 n p) :=
            mul_nonneg (mul_nonneg (Finset.prod_nonneg fun p hp => hw1 p (hsB (Finset.mem_sdiff.mp hp).1))
              (Finset.prod_nonneg fun p hp => hw1 p (htB (Finset.mem_sdiff.mp hp).1)))
              (Finset.prod_nonneg fun p hp => hw1 p (hsB (Finset.mem_inter.mp hp).1))
          nlinarith only [mul_le_mul_of_nonneg_left hle1 hnn1]
        rw [ite_eq_left ⟨hne, hsub⟩, abs_of_nonneg (by linarith only [hle])]
        linarith only [hprod_nn, hsum_nn]
      · obtain ⟨p0, hp0_in, hp0_nd⟩ : ∃ p0 ∈ s ∩ t, ¬ p0 ∣ n + 4 := by
          by_contra hall; push Not at hall
          exact hsub fun p hp => Finset.mem_filter.mpr ⟨hsB (Finset.mem_inter.mp hp).1, hall p hp⟩
        have hJ0 : hJointSet n s t = 0 := by
          unfold hJointSet
          have hw0 : w12 n p0 = 0 := by unfold w12; exact ite_eq_right hp0_nd
          rw [Finset.prod_eq_zero hp0_in hw0, mul_zero]
        rw [hJ0, zero_sub, abs_neg, abs_of_nonneg hprod_nn, ite_eq_right (fun h => hsub h.2), zero_add]
        have hp0_PB : p0 ∈ P_B := hsB (Finset.mem_inter.mp hp0_in).1
        have hp0_st : p0 ∈ s ∧ p0 ∈ t := Finset.mem_inter.mp hp0_in
        have hsingle := Finset.single_le_sum (f := fun p => if p ∈ s ∧ p ∈ t then (∏ q ∈ s, w1 n q) * (∏ q ∈ t, w1 n q) else 0)
          (fun _ _ => by split_ifs; exact hprod_nn; exact le_rfl) hp0_PB
        simpa only [hp0_st, and_self, ite_true] using hsingle
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hdisj : Disjoint s t := Finset.disjoint_iff_inter_eq_empty.mpr hne
      have heq : hJointSet n s t = (∏ p ∈ s, w1 n p) * (∏ p ∈ t, w1 n p) := by
        unfold hJointSet; rw [hne, Finset.prod_empty, mul_one, hdisj.sdiff_eq_left, hdisj.symm.sdiff_eq_left]
      rw [heq, sub_self, abs_zero]
      exact add_nonneg (by split_ifs; exact hprod_nn; exact le_rfl) hsum_nn
  have hsum_le := Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => hpair_bd s hs t ht
  simp_rw [Finset.sum_add_distrib] at hsum_le
  apply hsum_le.trans
  -- Term 1: s ∩ t nonempty and subset of B_div
  have hT1 : (∑ s ∈ P_B.powerset, ∑ t ∈ P_B.powerset,
        if (s ∩ t).Nonempty ∧ s ∩ t ⊆ B_div then hJointSet n s t else 0) ≤
      ((∏ p ∈ B_div, (1 + w1 n p)) - 1) * (∏ p ∈ P_B, (1 + w1 n p)) ^ 2 := by
    have hsplit : (∑ s ∈ P_B.powerset, ∑ t ∈ P_B.powerset,
          if (s ∩ t).Nonempty ∧ s ∩ t ⊆ B_div then hJointSet n s t else 0) =
        ∑ u ∈ B_div.powerset.erase ∅, (∏ p ∈ u, w1 n p) *
          ∑ s ∈ P_B.powerset, ∑ t ∈ P_B.powerset,
            if s ∩ t = u then (∏ p ∈ s \ u, w1 n p) * (∏ p ∈ t \ u, w1 n p) else 0 := by
      have hinner : ∀ s ∈ P_B.powerset, ∀ t ∈ P_B.powerset,
          (if (s ∩ t).Nonempty ∧ s ∩ t ⊆ B_div then hJointSet n s t else 0) =
          ∑ u ∈ B_div.powerset.erase ∅,
            (∏ p ∈ u, w1 n p) * (if s ∩ t = u then (∏ p ∈ s \ u, w1 n p) * (∏ p ∈ t \ u, w1 n p) else 0) := by
        intro s _ t _
        by_cases hcond : (s ∩ t).Nonempty ∧ s ∩ t ⊆ B_div
        · have hmem : s ∩ t ∈ B_div.powerset.erase ∅ :=
            Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hcond.1, Finset.mem_powerset.mpr hcond.2⟩
          rw [ite_eq_left hcond, Finset.sum_eq_single (s ∩ t)]
          · rw [ite_eq_left rfl]; unfold hJointSet
            have h12 : (∏ p ∈ s ∩ t, w12 n p) = ∏ p ∈ s ∩ t, w1 n p :=
              Finset.prod_congr rfl fun p hp => by unfold w12; rw [ite_eq_left (Finset.mem_filter.mp (hcond.2 hp)).2]
            rw [h12, show s \ (s ∩ t) = s \ t from Finset.sdiff_inter_self_left s t,
              show t \ (s ∩ t) = t \ s from Finset.sdiff_inter_self_right t s]; ring
          · intro u _ hne; rw [ite_eq_right (Ne.symm hne), mul_zero]
          · intro hnm; exact absurd hmem hnm
        · rw [ite_eq_right hcond]
          symm; refine Finset.sum_eq_zero fun u hu => ?_
          have hne : s ∩ t ≠ u := fun heq => hcond (by
            rw [heq]; exact ⟨Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hu).1,
              Finset.mem_powerset.mp (Finset.mem_erase.mp hu).2⟩)
          rw [ite_eq_right hne, mul_zero]
      calc _ = ∑ s ∈ P_B.powerset, ∑ t ∈ P_B.powerset, ∑ u ∈ B_div.powerset.erase ∅,
              (∏ p ∈ u, w1 n p) * (if s ∩ t = u then (∏ p ∈ s \ u, w1 n p) * (∏ p ∈ t \ u, w1 n p) else 0) :=
            Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => hinner s hs t ht
        _ = ∑ s ∈ P_B.powerset, ∑ u ∈ B_div.powerset.erase ∅, ∑ t ∈ P_B.powerset,
              (∏ p ∈ u, w1 n p) * (if s ∩ t = u then (∏ p ∈ s \ u, w1 n p) * (∏ p ∈ t \ u, w1 n p) else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u ∈ B_div.powerset.erase ∅, ∑ s ∈ P_B.powerset, ∑ t ∈ P_B.powerset,
              (∏ p ∈ u, w1 n p) * (if s ∩ t = u then (∏ p ∈ s \ u, w1 n p) * (∏ p ∈ t \ u, w1 n p) else 0) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hsplit]
    have hinner_le : ∀ u ∈ B_div.powerset.erase ∅,
        (∑ s ∈ P_B.powerset, ∑ t ∈ P_B.powerset,
          if s ∩ t = u then (∏ p ∈ s \ u, w1 n p) * (∏ p ∈ t \ u, w1 n p) else 0) ≤
        (∏ p ∈ P_B, (1 + w1 n p)) ^ 2 := by
      intro u hu
      have huP : u ⊆ P_B := (Finset.mem_powerset.mp (Finset.mem_erase.mp hu).2).trans (Finset.filter_subset _ _)
      have hsub1 : (∑ s ∈ P_B.powerset, ∑ t ∈ P_B.powerset,
            if s ∩ t = u then (∏ p ∈ s \ u, w1 n p) * (∏ p ∈ t \ u, w1 n p) else 0) ≤
          (∑ s ∈ P_B.powerset.filter (fun s => u ⊆ s), ∏ p ∈ s \ u, w1 n p) *
          (∑ t ∈ P_B.powerset.filter (fun t => u ⊆ t), ∏ p ∈ t \ u, w1 n p) := by
        rw [Finset.sum_mul]
        have h1 : ∀ s ∈ P_B.powerset,
            (∑ t ∈ P_B.powerset, if s ∩ t = u then (∏ p ∈ s \ u, w1 n p) * (∏ p ∈ t \ u, w1 n p) else 0) ≤
            if u ⊆ s then (∏ p ∈ s \ u, w1 n p) * ∑ t ∈ P_B.powerset.filter (fun t => u ⊆ t), ∏ p ∈ t \ u, w1 n p else 0 := by
          intro s hs
          by_cases hus : u ⊆ s
          · rw [ite_eq_left hus, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_le_sum fun t ht => ?_
            by_cases hst : s ∩ t = u
            · have hut : u ⊆ t := hst ▸ Finset.inter_subset_right
              rw [ite_eq_left hst, ite_eq_left hut]
            · rw [ite_eq_right hst]
              split_ifs
              · exact mul_nonneg (Finset.prod_nonneg fun p hp => hw1 p (Finset.mem_powerset.mp hs (Finset.mem_sdiff.mp hp).1))
                  (Finset.prod_nonneg fun p hp => hw1 p (Finset.mem_powerset.mp ht (Finset.mem_sdiff.mp hp).1))
              · exact le_rfl
          · rw [ite_eq_right hus]
            refine le_of_eq (Finset.sum_eq_zero fun t _ => ?_)
            exact ite_eq_right fun (hst : s ∩ t = u) => hus (hst ▸ Finset.inter_subset_left)
        refine (Finset.sum_le_sum h1).trans ?_
        rw [← Finset.sum_filter]
      have hfactor : (∑ s ∈ P_B.powerset.filter (fun s => u ⊆ s), ∏ p ∈ s \ u, w1 n p) ≤
          ∏ p ∈ P_B, (1 + w1 n p) := by
        rw [prod_one_add_eq_sum_powerset]
        have hinj : Set.InjOn (fun s => s \ u) (P_B.powerset.filter (fun s => u ⊆ s) : Set (Finset ℕ)) := by
          intro s1 hs1 s2 hs2 heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs1)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs2)).2
          have heq' : s1 \ u = s2 \ u := heq
          rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq']
        rw [← Finset.sum_image (f := fun r => ∏ p ∈ r, w1 n p) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (by
          intro r hr; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)))
          (fun r hr _ => Finset.prod_nonneg fun p hp => hw1 p (Finset.mem_powerset.mp hr hp))
      have hnn : 0 ≤ ∑ s ∈ P_B.powerset.filter (fun s => u ⊆ s), ∏ p ∈ s \ u, w1 n p :=
        Finset.sum_nonneg fun s hs => Finset.prod_nonneg fun p hp =>
          hw1 p (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 (Finset.mem_sdiff.mp hp).1)
      have hP_nn : 0 ≤ ∏ p ∈ P_B, (1 + w1 n p) := Finset.prod_nonneg fun p hp => by linarith only [hw1 p hp]
      exact hsub1.trans ((mul_le_mul hfactor hfactor hnn hP_nn).trans_eq (sq _).symm)
    have hsum_u : (∑ u ∈ B_div.powerset.erase ∅, ∏ p ∈ u, w1 n p) = (∏ p ∈ B_div, (1 + w1 n p)) - 1 := by
      rw [prod_one_add_eq_sum_powerset, Finset.sum_erase_eq_sub (Finset.empty_mem_powerset B_div), Finset.prod_empty]
    calc _ ≤ ∑ u ∈ B_div.powerset.erase ∅, (∏ p ∈ u, w1 n p) * (∏ p ∈ P_B, (1 + w1 n p)) ^ 2 :=
          Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hinner_le u hu)
            (Finset.prod_nonneg fun p hp => hw1 p (Finset.filter_subset _ _ (Finset.mem_powerset.mp (Finset.mem_erase.mp hu).2 hp)))
      _ = (∑ u ∈ B_div.powerset.erase ∅, ∏ p ∈ u, w1 n p) * (∏ p ∈ P_B, (1 + w1 n p)) ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = _ := by rw [hsum_u]
  -- Term 2: sum over p in P_B
  have hT2 : (∑ s ∈ P_B.powerset, ∑ t ∈ P_B.powerset, ∑ p ∈ P_B,
        if p ∈ s ∧ p ∈ t then (∏ q ∈ s, w1 n q) * (∏ q ∈ t, w1 n q) else 0) ≤
      (∑ p ∈ P_B, (w1 n p) ^ 2) * (∏ p ∈ P_B, (1 + w1 n p)) ^ 2 := by
    have hswap : (∑ s ∈ P_B.powerset, ∑ t ∈ P_B.powerset, ∑ p ∈ P_B,
          if p ∈ s ∧ p ∈ t then (∏ q ∈ s, w1 n q) * (∏ q ∈ t, w1 n q) else 0) =
        ∑ p ∈ P_B, (∑ s ∈ P_B.powerset.filter (fun s => p ∈ s), ∏ q ∈ s, w1 n q) *
          (∑ t ∈ P_B.powerset.filter (fun t => p ∈ t), ∏ q ∈ t, w1 n q) := by
      calc _ = ∑ s ∈ P_B.powerset, ∑ p ∈ P_B, ∑ t ∈ P_B.powerset,
              if p ∈ s ∧ p ∈ t then (∏ q ∈ s, w1 n q) * (∏ q ∈ t, w1 n q) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p ∈ P_B, ∑ s ∈ P_B.powerset, ∑ t ∈ P_B.powerset,
              if p ∈ s ∧ p ∈ t then (∏ q ∈ s, w1 n q) * (∏ q ∈ t, w1 n q) else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun p _ => by
            rw [Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hps : p ∈ s
            · rw [ite_eq_left hps, Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl fun t _ => by by_cases hpt : p ∈ t <;> simp [hps, hpt]
            · rw [ite_eq_right hps]
              exact Finset.sum_eq_zero fun t _ => ite_eq_right (fun h => hps h.1)
    rw [hswap, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    have hfac : (∑ s ∈ P_B.powerset.filter (fun s => p ∈ s), ∏ q ∈ s, w1 n q) ≤
        w1 n p * ∏ q ∈ P_B, (1 + w1 n q) := by
      rw [prod_one_add_eq_sum_powerset, Finset.mul_sum]
      have hinj : Set.InjOn (fun s => s.erase p) (P_B.powerset.filter (fun s => p ∈ s) : Set (Finset ℕ)) := by
        intro s1 hs1 s2 hs2 heq
        have h1 : s1.erase p = s2.erase p := heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_coe.mp hs1)).2,
          ← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_coe.mp hs2)).2, h1]
      have hrew : (∑ s ∈ P_B.powerset.filter (fun s => p ∈ s), ∏ q ∈ s, w1 n q) =
          ∑ r ∈ (P_B.powerset.filter (fun s => p ∈ s)).image (fun s => s.erase p), w1 n p * ∏ q ∈ r, w1 n q := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun s hs => (Finset.mul_prod_erase s (w1 n) (Finset.mem_filter.mp hs).2).symm
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by
        intro r hr; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_powerset.mpr ((Finset.erase_subset p s).trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)))
        (fun r hr _ => mul_nonneg (hw1 p hp) (Finset.prod_nonneg fun q hq => hw1 q (Finset.mem_powerset.mp hr hq)))
    have hnn : 0 ≤ ∑ s ∈ P_B.powerset.filter (fun s => p ∈ s), ∏ q ∈ s, w1 n q :=
      Finset.sum_nonneg fun s hs => Finset.prod_nonneg fun q hq =>
        hw1 q (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hq)
    have hP_nn : 0 ≤ w1 n p * ∏ q ∈ P_B, (1 + w1 n q) :=
      mul_nonneg (hw1 p hp) (Finset.prod_nonneg fun q hq => by linarith only [hw1 q hq])
    exact (mul_le_mul hfac hfac hnn hP_nn).trans_eq (by ring)
  linarith only [hT1, hT2]

private lemma sum_inv_sub_two_sq_le (S : Finset ℕ) {y : ℝ} (hy : 10 ≤ y)
    (hS : ∀ p ∈ S, y < (p : ℝ)) :
    (∑ p ∈ S, 1 / ((p : ℝ) - 2) ^ 2) ≤ 2 / y := by
  by_cases hne : S.Nonempty
  · let M := S.max' hne
    let a := ⌊y⌋₊
    have ha10 : 10 ≤ a := Nat.le_floor hy
    have hsub : S ⊆ Finset.Icc (a + 1) M := fun p hp => Finset.mem_Icc.mpr ⟨by
      have hpy : y < (p : ℝ) := hS p hp
      have ha : (a : ℝ) ≤ y := Nat.floor_le (by linarith only [hy])
      have hp_gt : a < p := by
        by_contra hle; push Not at hle
        have hlt : (p : ℝ) < (a + 1 : ℕ) := by exact_mod_cast (show p < a + 1 by omega)
        have hlt2 := Nat.lt_floor_add_one y
        have hpa : (p : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle
        linarith only [hpy, ha, hpa]
      omega, Finset.le_max' S p hp⟩
    have hterm : ∀ k ∈ Finset.Icc (a + 1) M,
        (1 : ℝ) / ((k : ℝ) - 2) ^ 2 ≤ 1 / ((k : ℝ) - 3) - 1 / ((k : ℝ) - 2) := by
      intro k hk
      have hk11 : (11 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 11 ≤ k by have := (Finset.mem_Icc.mp hk).1; omega)
      have h1 : (0 : ℝ) < (k : ℝ) - 3 := by linarith only [hk11]
      have h2 : (0 : ℝ) < (k : ℝ) - 2 := by linarith only [hk11]
      have hsub1 : (1 : ℝ) / ((k : ℝ) - 3) - 1 / ((k : ℝ) - 2) = 1 / (((k : ℝ) - 3) * ((k : ℝ) - 2)) := by
        field_simp [h1.ne', h2.ne']; ring
      rw [hsub1, sq]
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos h1 h2) (by nlinarith only [hk11])
    have htele : ∀ K : ℕ, (∑ k ∈ Finset.Icc (a + 1) (a + 1 + K), (1 / ((k : ℝ) - 3) - 1 / ((k : ℝ) - 2))) ≤
        1 / ((a : ℝ) - 2) := by
      intro K
      have hid : (∑ k ∈ Finset.Icc (a + 1) (a + 1 + K), (1 / ((k : ℝ) - 3) - 1 / ((k : ℝ) - 2))) =
          1 / ((a : ℝ) - 2) - 1 / ((a + 1 + K : ℕ) - 2 : ℝ) := by
        induction K with
        | zero => simp; ring
        | succ K ih =>
          rw [show a + 1 + (K + 1) = (a + 1 + K) + 1 by omega,
            Finset.sum_Icc_succ_top (by omega : a + 1 ≤ a + 1 + K + 1), ih]
          push_cast; ring
      rw [hid]
      have haR : (10 : ℝ) ≤ a := by exact_mod_cast ha10
      have hpos : (0 : ℝ) ≤ 1 / ((a + 1 + K : ℕ) - 2 : ℝ) := by
        have : (10 : ℝ) ≤ ((a + 1 + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ≤ a + 1 + K)
        exact div_nonneg (by norm_num) (by linarith only [this])
      linarith only [hpos]
    have hMge : a + 1 ≤ M := by
      obtain ⟨p0, hp0⟩ := hne
      exact (Finset.mem_Icc.mp (hsub hp0)).1.trans (Finset.le_max' S p0 hp0)
    have hsum_le : (∑ p ∈ S, 1 / ((p : ℝ) - 2) ^ 2) ≤ 1 / ((a : ℝ) - 2) := by
      calc _ ≤ ∑ k ∈ Finset.Icc (a + 1) M, 1 / ((k : ℝ) - 2) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ k ∈ Finset.Icc (a + 1) M, (1 / ((k : ℝ) - 3) - 1 / ((k : ℝ) - 2)) := Finset.sum_le_sum hterm
        _ ≤ 1 / ((a : ℝ) - 2) := by rw [← Nat.add_sub_cancel' hMge]; exact htele (M - (a + 1))
    have ha_y : y - 1 < (a : ℝ) := by linarith only [Nat.lt_floor_add_one y]
    have ha2 : (1 / 2 : ℝ) * y ≤ (a : ℝ) - 2 := by linarith only [ha_y, hy]
    calc _ ≤ 1 / ((a : ℝ) - 2) := hsum_le
      _ ≤ 1 / ((1 / 2 : ℝ) * y) := div_le_div_of_nonneg_left (by norm_num) (by linarith only [hy]) ha2
      _ = 2 / y := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact div_nonneg (by norm_num) (by linarith only [hy])

private noncomputable def bigTier (z : ℝ) (p : ℕ) : ℕ :=
  ((Finset.range 140).filter (fun k => (p : ℝ) ≤ z ^ (sieveRho ^ k))).card - 1

private lemma bigTier_spec {z : ℝ} (hz : 1 < z) {p : ℕ}
    (hlo : z ^ (sieveRho ^ 140) < (p : ℝ)) (hhi : (p : ℝ) ≤ z) :
    bigTier z p < 140 ∧
    z ^ (sieveRho ^ (bigTier z p + 1)) < (p : ℝ) ∧
    (p : ℝ) ≤ z ^ (sieveRho ^ (bigTier z p)) := by
  let S := (Finset.range 140).filter (fun k => (p : ℝ) ≤ z ^ (sieveRho ^ k))
  have hanti : ∀ k1 k2 : ℕ, k1 ≤ k2 → z ^ (sieveRho ^ k2) ≤ z ^ (sieveRho ^ k1) := fun k1 k2 hk =>
    Real.rpow_le_rpow_of_exponent_le hz.le
      (pow_le_pow_of_le_one (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num) hk)
  have h0mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by simpa using hhi⟩
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0mem⟩
  have hcard_le : S.card ≤ 140 := (Finset.card_filter_le _ _).trans (by simp)
  have hprefix : S = Finset.range S.card := by
    have hdown : ∀ a b : ℕ, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb => by
      obtain ⟨hbr, hbp⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hbr; omega),
        hbp.trans (hanti a b hab)⟩
    have hmax : ∀ k ∈ S, k < S.card := by
      intro k hk
      have hsub : Finset.range (k + 1) ⊆ S := fun a ha => hdown a k (by rw [Finset.mem_range] at ha; omega) hk
      have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
    exact Finset.eq_of_subset_of_card_le (fun k hk => Finset.mem_range.mpr (hmax k hk)) (by simp)
  have ht_eq : bigTier z p = S.card - 1 := rfl
  have ht_lt : bigTier z p < 140 := by rw [ht_eq]; omega
  have ht_mem : bigTier z p ∈ S := by
    rw [hprefix, Finset.mem_range, ht_eq]; omega
  refine ⟨ht_lt, ?_, (Finset.mem_filter.mp ht_mem).2⟩
  by_cases htop : bigTier z p + 1 = 140
  · rwa [htop]
  · have hnm : bigTier z p + 1 ∉ S := by
      rw [hprefix, Finset.mem_range, ht_eq]; omega
    have hlt : bigTier z p + 1 < 140 := by omega
    by_contra hle; push Not at hle
    exact hnm (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle⟩)

private lemma bigTier_anti {z : ℝ} {p q : ℕ} (hpq : p ≤ q) : bigTier z q ≤ bigTier z p := by
  unfold bigTier
  refine Nat.sub_le_sub_right (Finset.card_le_card fun k hk => ?_) 1
  obtain ⟨hkr, hkq⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hkr, (by exact_mod_cast hpq : (p : ℝ) ≤ q).trans hkq⟩

private lemma sieveRho_140_bounds :
    (1 / 304 : ℝ) ≤ sieveRho ^ 140 ∧ sieveRho ^ 140 ≤ 1 / 300 := by
  dsimp [sieveRho]; norm_num

private lemma log_25_24_le : Real.log (25 / 24 : ℝ) ≤ 4083 / 100000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  exact exp_lower_neg_nat 0 (by norm_num) (by norm_num)

private lemma big_block_ratio_le {C : ℝ} (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ C / Real.log x)
    {z : ℝ} (hz : 2 ≤ z) {y : ℝ} (hy_eq : y = z ^ (sieveRho ^ 140))
    (hy_big : 1000000 ≤ y) (hClog : 2 * C / Real.log y ≤ 1 / 25000) (n : ℕ) :
    let P_B := (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => y < (p : ℝ))
    ∀ k : ℕ, (∏ p ∈ P_B.filter (fun p => bigTier z p = k), (1 - w1 n p))⁻¹ ≤ sieveR := by
  intro P_B k
  let Ik := P_B.filter (fun p => bigTier z p = k)
  by_cases hne : Ik.Nonempty
  · have hpos_f : ∀ p ∈ Ik, 0 < 1 - w1 n p := fun p hp => by
      have hp5 : 5 ≤ p := by
        have hpy : y < (p : ℝ) := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have : (5 : ℝ) < p := by linarith only [hy_big, hpy]
        exact_mod_cast this.le
      have hw := w1_le_inv_sub_two n p hp5
      have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      linarith only [hw, (div_lt_one (by linarith only [hpR])).mpr (by linarith only [hpR] : (1 : ℝ) < p - 2)]
    obtain ⟨p0, hp0⟩ := hne
    have hp0_lt : (p0 : ℝ) ≤ z := (Nat.le_floor_iff (by linarith only [hz])).mp
      (mem_primesUpTo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp0).1).1).2
    have hp0_gt : z ^ (sieveRho ^ 140) < (p0 : ℝ) := hy_eq ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hp0).1).2
    have hk_lt : k < 140 := (Finset.mem_filter.mp hp0).2 ▸ (bigTier_spec (by linarith only [hz]) hp0_gt hp0_lt).1
    let u := z ^ (sieveRho ^ (k + 1))
    let v := z ^ (sieveRho ^ k)
    have hu_ge_y : y ≤ u := by
      rw [hy_eq]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hz])
        (pow_le_pow_of_le_one (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num) (by omega))
    have hu2 : 2 ≤ u := by linarith only [hy_big, hu_ge_y]
    have huv : u ≤ v := Real.rpow_le_rpow_of_exponent_le (by linarith only [hz])
      (pow_le_pow_of_le_one (by dsimp [sieveRho]; norm_num) (by dsimp [sieveRho]; norm_num) (Nat.le_succ k))
    have hsub : Ik ⊆ (primesUpTo ⌊v⌋₊).filter (fun p => ⌊u⌋₊ < p) := by
      intro p hp
      have hp1 := (Finset.mem_filter.mp hp).1
      have hp_t := (Finset.mem_filter.mp hp).2
      have hpr := (mem_primesUpTo.mp (Finset.mem_filter.mp hp1).1).1
      have hpz : (p : ℝ) ≤ z := (Nat.le_floor_iff (by linarith only [hz])).mp (mem_primesUpTo.mp (Finset.mem_filter.mp hp1).1).2
      have hpy : z ^ (sieveRho ^ 140) < (p : ℝ) := hy_eq ▸ (Finset.mem_filter.mp hp1).2
      have hsp := bigTier_spec (by linarith only [hz]) hpy hpz
      rw [hp_t] at hsp
      refine Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hpr, Nat.le_floor hsp.2.2⟩, ?_⟩
      by_contra hle; push Not at hle
      have h1 : (p : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hle
      have h2 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith only [hu2])
      linarith only [hsp.2.1, h1, h2]
    have hrecip := mertens_interval_recip_le hC hM hu2 huv
    have hz0 : 0 < z := by linarith only [hz]
    have hlogz : 0 < Real.log z := Real.log_pos (by linarith only [hz])
    have hlogu : Real.log u = sieveRho ^ (k + 1) * Real.log z := by
      dsimp [u]; rw [Real.log_rpow hz0]
    have hlogv : Real.log v = sieveRho ^ k * Real.log z := by
      dsimp [v]; rw [Real.log_rpow hz0]
    have hrat : Real.log v / Real.log u = 25 / 24 := by
      rw [hlogu, hlogv, pow_succ]
      have hr : sieveRho ^ k ≠ 0 := by dsimp [sieveRho]; positivity
      dsimp [sieveRho]; field_simp [hr, hlogz.ne']
    rw [hrat] at hrecip
    have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith only [hy_big])
    have hlogy_le : Real.log y ≤ Real.log u := Real.log_le_log (by linarith only [hy_big]) hu_ge_y
    have hC_u : 2 * C / Real.log u ≤ 1 / 25000 :=
      (div_le_div_of_nonneg_left (by positivity) hlogy_pos hlogy_le).trans hClog
    have hsum_1p : (∑ p ∈ Ik, 1 / (p : ℝ)) ≤ 4083 / 100000 + 1 / 25000 := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1 / (p : ℝ)) hsub fun _ _ _ => by positivity
      linarith only [h1, hrecip, log_25_24_le, hC_u]
    have hlog_bd : ∑ p ∈ Ik, -Real.log (1 - w1 n p) ≤
        (100001 / 100000 : ℝ) * (100002 / 100000 : ℝ) * (4083 / 100000 + 1 / 25000 : ℝ) := by
      have hterm : ∀ p ∈ Ik, -Real.log (1 - w1 n p) ≤ (100001 / 100000 : ℝ) * (100002 / 100000 : ℝ) * (1 / (p : ℝ)) := by
        intro p hp
        have hpy : y < (p : ℝ) := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hpR : (1000000 : ℝ) < (p : ℝ) := by linarith only [hy_big, hpy]
        have hp5 : 5 ≤ p := by exact_mod_cast (by linarith only [hpR] : (5 : ℝ) ≤ p)
        have hw1_le : w1 n p ≤ (100002 / 100000 : ℝ) * (1 / (p : ℝ)) := by
          refine (w1_le_inv_sub_two n p hp5).trans ?_
          rw [mul_one_div, div_le_div_iff₀ (by linarith only [hpR]) (by linarith only [hpR])]
          linarith only [hpR]
        have hw1_sm : w1 n p ≤ 1 / 500000 :=
          (w1_le_inv_sub_two n p hp5).trans
            (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 500000) (by linarith only [hpR]))
        have h1pos : 0 < 1 - w1 n p := by linarith only [hw1_sm]
        have hinv : (1 - w1 n p)⁻¹ ≤ 100001 / 100000 := by rw [inv_le_iff_one_le_mul₀ h1pos]; linarith only [hw1_sm]
        have hlog := Real.one_sub_inv_le_log_of_pos h1pos
        have hid : 1 - (1 - w1 n p)⁻¹ = -(w1 n p * (1 - w1 n p)⁻¹) := by field_simp [h1pos.ne']; ring
        have hm := mul_le_mul hw1_le hinv (inv_nonneg.mpr h1pos.le) (by positivity)
        nlinarith only [hlog, hid, hm]
      calc ∑ p ∈ Ik, -Real.log (1 - w1 n p)
          ≤ ∑ p ∈ Ik, (100001 / 100000 : ℝ) * (100002 / 100000 : ℝ) * (1 / (p : ℝ)) := Finset.sum_le_sum hterm
        _ = (100001 / 100000 : ℝ) * (100002 / 100000 : ℝ) * ∑ p ∈ Ik, 1 / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_1p (by positivity)
    have hexp_R : Real.exp ((100001 / 100000 : ℝ) * (100002 / 100000 : ℝ) * (4083 / 100000 + 1 / 25000 : ℝ)) ≤ sieveR :=
      exp_upper_nat 0 (by norm_num) (by dsimp [sieveR]; norm_num)
    rw [← Real.exp_log (inv_pos.mpr (Finset.prod_pos hpos_f)), Real.log_inv,
      Real.log_prod fun p hp => (hpos_f p hp).ne', ← Finset.sum_neg_distrib]
    exact (Real.exp_le_exp.mpr hlog_bd).trans hexp_R
  · change (∏ p ∈ Ik, (1 - w1 n p))⁻¹ ≤ sieveR
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty, inv_one]
    dsimp [sieveR]; norm_num

private lemma prod_primes_dvd_of_dvd (S : Finset ℕ) (m : ℕ)
    (hP : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, p ∣ m) : (∏ p ∈ S, p) ∣ m := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP : a.Prime := hP a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes haP (hP p (Finset.mem_insert_of_mem hp))).mpr fun heq => ha (heq ▸ hp)
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
      (ih (fun p hp => hP p (Finset.mem_insert_of_mem hp)) (fun p hp => hd p (Finset.mem_insert_of_mem hp)))

private lemma big_sieve_V1_vs_VB (n : ℕ) (P_B : Finset ℕ) {y : ℝ} (hy_big : (10 ^ 26 : ℝ) ≤ y)
    (hP_B_gt : ∀ p ∈ P_B, y < (p : ℝ))
    (hBdiv_sum : ∑ p ∈ P_B.filter (fun p => p ∣ n + 4), w1 n p ≤ 21000 / y) :
    let V1 := ∏ p ∈ P_B, (1 - w1 n p)
    let V_B := ∏ p ∈ P_B, (1 - wUnion n p)
    (9 / 10 : ℝ) * V_B ≤ V1 ^ 2 ∧ V1 ^ 2 ≤ (11 / 10 : ℝ) * V_B := by
  intro V1 V_B
  let B_div := P_B.filter (fun p => p ∣ n + 4)
  have hP5 : ∀ p ∈ P_B, 5 ≤ p := fun p hp => by
    have : (5 : ℝ) ≤ p := by linarith only [hy_big, hP_B_gt p hp]
    exact_mod_cast this
  have hV_pos : 0 < V_B := Finset.prod_pos fun p hp => sub_pos.mpr (wUnion_lt_one n p (hP5 p hp))
  have hV1_pos : 0 < V1 := Finset.prod_pos fun p hp => by
    have hpR : (1000000 : ℝ) < p := by linarith only [hy_big, hP_B_gt p hp]
    have hw := w1_le_inv_sub_two n p (hP5 p hp)
    linarith only [hw, (div_lt_one (by linarith only [hpR])).mpr (by linarith only [hpR] : (1 : ℝ) < p - 2)]
  -- Lower bound: (1 - w1)^2 >= (1 - wUnion) * (1 - if p | n+4 then w1 else 0)
  have hlow_pt : ∀ p ∈ P_B, (1 - wUnion n p) * (if p ∣ n + 4 then 1 - w1 n p else 1) ≤ (1 - w1 n p) ^ 2 := by
    intro p hp
    unfold wUnion w12
    split_ifs with hd
    · ring_nf; exact le_rfl
    · nlinarith only [sq_nonneg (w1 n p)]
  have hprod_low : V_B * (∏ p ∈ B_div, (1 - w1 n p)) ≤ V1 ^ 2 := by
    have h1 := fareyProdLe
      (fun p hp => mul_nonneg (sub_nonneg.mpr (wUnion_lt_one n p (hP5 p hp)).le) (by
        split_ifs
        · have hpR : (1000000 : ℝ) < p := by linarith only [hy_big, hP_B_gt p hp]
          have hw := w1_le_inv_sub_two n p (hP5 p hp)
          linarith only [hw, (div_lt_one (by linarith only [hpR])).mpr (by linarith only [hpR] : (1 : ℝ) < p - 2)]
        · norm_num))
      hlow_pt
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← Finset.prod_filter] at h1
    exact h1
  have hBdiv_prod_ge : (9 / 10 : ℝ) ≤ ∏ p ∈ B_div, (1 - w1 n p) := by
    have hpos : ∀ p ∈ B_div, 0 < 1 - w1 n p := fun p hp => by
      have hpR : (1000000 : ℝ) < p := by linarith only [hy_big, hP_B_gt p (Finset.mem_filter.mp hp).1]
      have hw := w1_le_inv_sub_two n p (hP5 p (Finset.mem_filter.mp hp).1)
      linarith only [hw, (div_lt_one (by linarith only [hpR])).mpr (by linarith only [hpR] : (1 : ℝ) < p - 2)]
    have h1 : Real.exp (-(42000 / y)) ≤ ∏ p ∈ B_div, (1 - w1 n p) := by
      rw [← Real.exp_log (Finset.prod_pos hpos)]
      apply Real.exp_le_exp.mpr; rw [Real.log_prod fun p hp => (hpos p hp).ne']
      have hterm : ∀ p ∈ B_div, -(2 : ℝ) * w1 n p ≤ Real.log (1 - w1 n p) := fun p hp => by
        have hpR : (1000000 : ℝ) < p := by linarith only [hy_big, hP_B_gt p (Finset.mem_filter.mp hp).1]
        have hw : w1 n p ≤ 1 / 2 := (w1_le_inv_sub_two n p (hP5 p (Finset.mem_filter.mp hp).1)).trans
          (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2) (by linarith only [hpR]))
        have h1pos : 0 < 1 - w1 n p := by linarith only [hw]
        have hinv : (1 - w1 n p)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ h1pos]; linarith only [hw]
        have hlog := Real.one_sub_inv_le_log_of_pos h1pos
        have hid : 1 - (1 - w1 n p)⁻¹ = -(w1 n p * (1 - w1 n p)⁻¹) := by field_simp [h1pos.ne']; ring
        have hm := mul_le_mul_of_nonneg_left hinv (w1_nonneg n p (hP5 p (Finset.mem_filter.mp hp).1))
        linarith only [hlog, hid, hm]
      calc -(42000 / y) = -2 * (21000 / y) := by ring
        _ ≤ -2 * ∑ p ∈ B_div, w1 n p := by linarith only [hBdiv_sum]
        _ = ∑ p ∈ B_div, -(2 : ℝ) * w1 n p := by rw [Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum hterm
    have hsmall : -(1 / 10 : ℝ) ≤ -(42000 / y) := by
      have : 42000 / y ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith only [hy_big])]; linarith only [hy_big]
      linarith only [this]
    have h9 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
      linarith only [Real.add_one_le_exp (-(1 / 10 : ℝ))]
    exact h9.trans ((Real.exp_le_exp.mpr hsmall).trans h1)
  -- Upper bound: (1 - w1)^2 <= (1 - wUnion) * (1 + 2 * w1^2)
  have hup_pt : ∀ p ∈ P_B, (1 - w1 n p) ^ 2 ≤ (1 - wUnion n p) * (1 + 2 * (w1 n p) ^ 2) := by
    intro p hp
    have hpR : (1000000 : ℝ) < p := by linarith only [hy_big, hP_B_gt p hp]
    have hw0 := w1_nonneg n p (hP5 p hp)
    have hw_sm : w1 n p ≤ 1 / 4 := (w1_le_inv_sub_two n p (hP5 p hp)).trans
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 4) (by linarith only [hpR]))
    unfold wUnion w12
    split_ifs with hd
    · nlinarith only [hw0, hw_sm, sq_nonneg (w1 n p)]
    · nlinarith only [hw0, hw_sm, sq_nonneg (w1 n p)]
  have hprod_up : V1 ^ 2 ≤ V_B * ∏ p ∈ P_B, (1 + 2 * (w1 n p) ^ 2) := by
    have h1 := fareyProdLe (fun _ _ => sq_nonneg _) hup_pt
    rwa [Finset.prod_mul_distrib, Finset.prod_pow] at h1
  have hsum_sq : (∑ p ∈ P_B, (w1 n p) ^ 2) ≤ 2 / y := by
    calc ∑ p ∈ P_B, (w1 n p) ^ 2
        ≤ ∑ p ∈ P_B, 1 / ((p : ℝ) - 2) ^ 2 := Finset.sum_le_sum fun p hp => by
          have h1 := pow_le_pow_left₀ (w1_nonneg n p (hP5 p hp)) (w1_le_inv_sub_two n p (hP5 p hp)) 2
          rwa [one_div_pow] at h1
      _ ≤ 2 / y := sum_inv_sub_two_sq_le P_B (by linarith only [hy_big]) hP_B_gt
  have hprod_sq_le : (∏ p ∈ P_B, (1 + 2 * (w1 n p) ^ 2)) ≤ 11 / 10 := by
    have h1 : (∏ p ∈ P_B, (1 + 2 * (w1 n p) ^ 2)) ≤ Real.exp (∑ p ∈ P_B, 2 * (w1 n p) ^ 2) := by
      rw [Real.exp_sum]
      exact fareyProdLe (fun p _ => by positivity) fun p _ => by linarith only [Real.add_one_le_exp (2 * (w1 n p) ^ 2)]
    have h2 : ∑ p ∈ P_B, 2 * (w1 n p) ^ 2 ≤ 1 / 100 := by
      rw [← Finset.mul_sum]
      have h3 : 4 / y ≤ 1 / 100 := by rw [div_le_iff₀ (by linarith only [hy_big])]; linarith only [hy_big]
      calc 2 * ∑ p ∈ P_B, (w1 n p) ^ 2 ≤ 2 * (2 / y) := by linarith only [hsum_sq]
        _ = 4 / y := by ring
        _ ≤ 1 / 100 := h3
    have h3 : Real.exp (1 / 100 : ℝ) ≤ 11 / 10 := exp_upper_nat 0 (by norm_num) (by norm_num)
    exact (h1.trans (Real.exp_le_exp.mpr h2)).trans h3
  have hlo : (9 / 10 : ℝ) * V_B ≤ V1 ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hBdiv_prod_ge hV_pos.le
    linarith only [hmul, hprod_low]
  exact ⟨hlo, hprod_up.trans (by nlinarith only [hprod_sq_le, hV_pos])⟩

private lemma big_sieve_V1_and_corr {C : ℝ} (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ C / Real.log x)
    {z : ℕ} (hz4096 : 4096 ≤ z) {y : ℝ} (hy_eq : y = (z : ℝ) ^ (sieveRho ^ 140))
    (hy_big : (10 ^ 26 : ℝ) ≤ y) (hClog : 2 * C / Real.log y ≤ 1 / 25000)
    (n : ℕ) (hn : ((n + 4 : ℕ) : ℝ) ≤ (z : ℝ) ^ (33 : ℕ)) :
    let P_B := (primesUpTo z).filter (fun p : ℕ => y < (p : ℝ))
    let B_div := P_B.filter (fun p => p ∣ n + 4)
    let V1 := ∏ p ∈ P_B, (1 - w1 n p)
    (1 / 1000000 : ℝ) ≤ V1 ∧
    (∑ p ∈ B_div, w1 n p) ≤ 21000 / y ∧
    ((∏ p ∈ B_div, (1 + w1 n p)) - 1 + ∑ p ∈ P_B, (w1 n p) ^ 2) *
      (∏ p ∈ P_B, (1 + w1 n p)) ^ 2 ≤ (1 / 100 : ℝ) * V1 ^ 2 := by
  intro P_B B_div V1
  have hzR : (4096 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz4096
  have hP_B_gt : ∀ p ∈ P_B, y < (p : ℝ) := fun p hp => (Finset.mem_filter.mp hp).2
  have hP_B_5 : ∀ p ∈ P_B, 5 ≤ p := fun p hp => by
    have h1 : (5 : ℝ) ≤ p := by linarith only [hy_big, hP_B_gt p hp]
    exact_mod_cast h1
  have hsum_PB : ∑ p ∈ P_B, w1 n p ≤ 6 := by
    have hsub_PB : P_B ⊆ (primesUpTo ⌊(z : ℝ)⌋₊).filter (fun p => ⌊y⌋₊ < p) := by
      intro p hp
      have hpr := (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1
      have hpz := (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).2
      refine Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hpr, by rwa [Nat.floor_natCast]⟩, ?_⟩
      by_contra hle; push Not at hle
      have h1 : (p : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hle
      have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith only [hy_big])
      linarith only [hP_B_gt p hp, h1, h2]
    have hy_le_z : y ≤ (z : ℝ) := by
      rw [hy_eq]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hzR])
        (show sieveRho ^ 140 ≤ 1 by linarith only [sieveRho_140_bounds.2])).trans_eq (Real.rpow_one _)
    have hrec := mertens_interval_recip_le hC hM (by linarith only [hy_big]) hy_le_z
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith only [hzR])
    have hlogy_eq : Real.log y = sieveRho ^ 140 * Real.log (z : ℝ) := by
      rw [hy_eq]; exact Real.log_rpow (by linarith only [hzR]) _
    have hrat_le : Real.log (z : ℝ) / Real.log y ≤ 304 := by
      rw [hlogy_eq, div_le_iff₀ (mul_pos (by dsimp [sieveRho]; positivity) hlogz_pos)]
      have h1 := sieveRho_140_bounds.1; nlinarith only [h1, hlogz_pos]
    have hlog304 : Real.log 304 ≤ 58 / 10 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h5 : (27182818283 / 10000000000 : ℝ) ^ 5 ≤ Real.exp (5 : ℝ) := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 5
      have h08 : (53 / 25 : ℝ) ≤ Real.exp (4 / 5 : ℝ) := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
        norm_num at hs; linarith only [hs]
      have hprod : (27182818283 / 10000000000 : ℝ) ^ 5 * (53 / 25) ≤ Real.exp (58 / 10 : ℝ) := by
        rw [show (58 / 10 : ℝ) = 5 + 4 / 5 by norm_num, Real.exp_add]
        exact mul_le_mul h5 h08 (by norm_num) (by positivity)
      linarith only [hprod, show (304 : ℝ) ≤ (27182818283 / 10000000000 : ℝ) ^ 5 * (53 / 25) by norm_num]
    have hrec_le : Real.log (Real.log (z : ℝ) / Real.log y) ≤ 58 / 10 :=
      (Real.log_le_log (div_pos hlogz_pos (Real.log_pos (by linarith only [hy_big]))) hrat_le).trans hlog304
    have hsum_1p : (∑ p ∈ P_B, 1 / (p : ℝ)) ≤ 581 / 100 := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1 / (p : ℝ)) hsub_PB fun _ _ _ => by positivity
      linarith only [h1, hrec, hrec_le, hClog]
    calc ∑ p ∈ P_B, w1 n p
        ≤ ∑ p ∈ P_B, (100002 / 100000 : ℝ) * (1 / (p : ℝ)) := Finset.sum_le_sum fun p hp => by
          have hpR : (1000000 : ℝ) < (p : ℝ) := by linarith only [hy_big, hP_B_gt p hp]
          refine (w1_le_inv_sub_two n p (hP_B_5 p hp)).trans ?_
          rw [mul_one_div, div_le_div_iff₀ (by linarith only [hpR]) (by linarith only [hpR])]; linarith only [hpR]
      _ = (100002 / 100000 : ℝ) * ∑ p ∈ P_B, 1 / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 6 := by linarith only [hsum_1p]
  have hprod_add : (∏ p ∈ P_B, (1 + w1 n p)) ≤ 1000 := by
    have h1 : (∏ p ∈ P_B, (1 + w1 n p)) ≤ Real.exp (∑ p ∈ P_B, w1 n p) := by
      rw [Real.exp_sum]
      exact fareyProdLe (fun p hp => by linarith only [w1_nonneg n p (hP_B_5 p hp)])
        (fun p _ => by linarith only [Real.add_one_le_exp (w1 n p)])
    exact (h1.trans (Real.exp_le_exp.mpr hsum_PB)).trans (exp_upper_nat 6 (by norm_num) (by norm_num))
  have hV1_lo : (1 / 1000000 : ℝ) ≤ V1 := by
    have hpos : ∀ p ∈ P_B, 0 < 1 - w1 n p := fun p hp => by
      have hpR : (1000000 : ℝ) < (p : ℝ) := by linarith only [hy_big, hP_B_gt p hp]
      have hw := w1_le_inv_sub_two n p (hP_B_5 p hp)
      linarith only [hw, (div_lt_one (by linarith only [hpR])).mpr (by linarith only [hpR] : (1 : ℝ) < p - 2)]
    apply (exp_lower_neg_nat 13 (by norm_num) (by norm_num) : (1 / 1000000 : ℝ) ≤ Real.exp (-13 : ℝ)).trans
    dsimp only [V1]; rw [← Real.exp_log (Finset.prod_pos hpos)]
    apply Real.exp_le_exp.mpr; rw [Real.log_prod fun p hp => (hpos p hp).ne']
    have hterm : ∀ p ∈ P_B, -(2 : ℝ) * w1 n p ≤ Real.log (1 - w1 n p) := fun p hp => by
      have hpR : (1000000 : ℝ) < (p : ℝ) := by linarith only [hy_big, hP_B_gt p hp]
      have hw : w1 n p ≤ 1 / 2 := (w1_le_inv_sub_two n p (hP_B_5 p hp)).trans
        (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2) (by linarith only [hpR]))
      have h1pos : 0 < 1 - w1 n p := by linarith only [hw]
      have hinv : (1 - w1 n p)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ h1pos]; linarith only [hw]
      have hlog := Real.one_sub_inv_le_log_of_pos h1pos
      have hid : 1 - (1 - w1 n p)⁻¹ = -(w1 n p * (1 - w1 n p)⁻¹) := by field_simp [h1pos.ne']; ring
      have hm := mul_le_mul_of_nonneg_left hinv (w1_nonneg n p (hP_B_5 p hp))
      linarith only [hlog, hid, hm]
    calc (-13 : ℝ) ≤ -2 * 6 := by norm_num
      _ ≤ -2 * ∑ p ∈ P_B, w1 n p := by linarith only [hsum_PB]
      _ = ∑ p ∈ P_B, (-2 : ℝ) * w1 n p := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum hterm
  have hBdiv_card : B_div.card ≤ 10032 := by
    have hdvd := prod_primes_dvd_of_dvd B_div (n + 4)
      (fun p hp => (mem_primesUpTo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
    have hle_n_nat : (∏ p ∈ B_div, p) ≤ n + 4 := Nat.le_of_dvd (by omega) hdvd
    have hle_n : (∏ p ∈ B_div, (p : ℝ)) ≤ (z : ℝ) ^ (33 : ℕ) :=
      (by rw [← Nat.cast_prod]; exact_mod_cast hle_n_nat : (∏ p ∈ B_div, (p : ℝ)) ≤ ((n + 4 : ℕ) : ℝ)).trans hn
    have hy_pow : y ^ B_div.card ≤ (∏ p ∈ B_div, (p : ℝ)) := by
      rw [← Finset.prod_const]
      exact fareyProdLe (fun _ _ => by linarith only [hy_big]) fun p hp => (hP_B_gt p (Finset.mem_filter.mp hp).1).le
    have hy0 : 0 < y := by linarith only [hy_big]
    have hlogy_pos : 0 < Real.log y := Real.log_pos ((by norm_num : (1 : ℝ) < 10 ^ 26).trans_le hy_big)
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith only [hzR])
    have hlogy_eq : Real.log y = sieveRho ^ 140 * Real.log (z : ℝ) := by
      rw [hy_eq]; exact Real.log_rpow (by linarith only [hzR]) _
    have hlog_le := Real.log_le_log (pow_pos hy0 B_div.card) (hy_pow.trans hle_n)
    rw [Real.log_pow, Real.log_pow] at hlog_le
    have h33 : (33 : ℝ) * Real.log (z : ℝ) ≤ 10032 * Real.log y := by
      rw [hlogy_eq]; have h1 := sieveRho_140_bounds.1; nlinarith only [h1, hlogz_pos]
    have hcR : (B_div.card : ℝ) ≤ 10032 := by
      push_cast at hlog_le
      nlinarith only [hlog_le, h33, hlogy_pos]
    exact_mod_cast hcR
  have hBdiv_sum : (∑ p ∈ B_div, w1 n p) ≤ 21000 / y := by
    have h1 : (∑ p ∈ B_div, w1 n p) ≤ ∑ _p ∈ B_div, 2 / y := Finset.sum_le_sum fun p hp => by
      have hpy := hP_B_gt p (Finset.mem_filter.mp hp).1
      refine (w1_le_inv_sub_two n p (hP_B_5 p (Finset.mem_filter.mp hp).1)).trans ?_
      rw [div_le_div_iff₀ (by linarith only [hy_big, hpy]) (by linarith only [hy_big])]; linarith only [hy_big, hpy]
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcR : (B_div.card : ℝ) ≤ 10032 := by exact_mod_cast hBdiv_card
    have hy0 : 0 < y := by linarith only [hy_big]
    calc _ ≤ 10032 * (2 / y) := h1.trans (mul_le_mul_of_nonneg_right hcR (by positivity))
      _ = 20064 / y := by ring
      _ ≤ 21000 / y := div_le_div_of_nonneg_right (by norm_num) hy0.le
  refine ⟨hV1_lo, hBdiv_sum, ?_⟩
  have hB_prod : (∏ p ∈ B_div, (1 + w1 n p)) - 1 ≤ 42000 / y := by
    have h1 : (∏ p ∈ B_div, (1 + w1 n p)) ≤ Real.exp (21000 / y) := by
      calc _ ≤ Real.exp (∑ p ∈ B_div, w1 n p) := by
            rw [Real.exp_sum]
            exact fareyProdLe (fun p hp => by linarith only [w1_nonneg n p (hP_B_5 p (Finset.mem_filter.mp hp).1)])
              (fun p _ => by linarith only [Real.add_one_le_exp (w1 n p)])
        _ ≤ Real.exp (21000 / y) := Real.exp_le_exp.mpr hBdiv_sum
    have ht : 21000 / y ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith only [hy_big])]; linarith only [hy_big]
    have h2 : Real.exp (21000 / y) ≤ 1 + 42000 / y := by
      have hneg : 1 - 21000 / y ≤ Real.exp (-(21000 / y)) := by linarith only [Real.add_one_le_exp (-(21000 / y))]
      rw [Real.exp_neg] at hneg
      have hinv := inv_anti₀ (by linarith only [ht] : 0 < 1 - 21000 / y) hneg
      rw [inv_inv] at hinv
      have hrat : (1 - 21000 / y)⁻¹ ≤ 1 + 42000 / y := by
        rw [inv_le_iff_one_le_mul₀ (by linarith only [ht])]
        have hnn : 0 ≤ 21000 / y := by positivity
        have h2t : 42000 / y = 2 * (21000 / y) := by ring
        nlinarith only [ht, hnn, h2t]
      exact hinv.trans hrat
    linarith only [h1, h2]
  have hsum_sq : (∑ p ∈ P_B, (w1 n p) ^ 2) ≤ 2 / y := by
    calc ∑ p ∈ P_B, (w1 n p) ^ 2
        ≤ ∑ p ∈ P_B, 1 / ((p : ℝ) - 2) ^ 2 := Finset.sum_le_sum fun p hp => by
          have h1 := pow_le_pow_left₀ (w1_nonneg n p (hP_B_5 p hp)) (w1_le_inv_sub_two n p (hP_B_5 p hp)) 2
          rwa [one_div_pow] at h1
      _ ≤ 2 / y := sum_inv_sub_two_sq_le P_B (by linarith only [hy_big]) hP_B_gt
  have hprod_nn : 0 ≤ ∏ p ∈ P_B, (1 + w1 n p) :=
    Finset.prod_nonneg fun p hp => by linarith only [w1_nonneg n p (hP_B_5 p hp)]
  have hsq_le : (∏ p ∈ P_B, (1 + w1 n p)) ^ 2 ≤ 1000000 :=
    (pow_le_pow_left₀ hprod_nn hprod_add 2).trans (by norm_num)
  have hy_tiny : (42002 / y) * 1000000 ≤ (1 / 100 : ℝ) * (1 / 1000000 : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hy_big])]; linarith only [hy_big]
  have hV1_sq : (1 / 1000000 : ℝ) ^ 2 ≤ V1 ^ 2 := pow_le_pow_left₀ (by norm_num) hV1_lo 2
  have hsum_y : 42000 / y + 2 / y = 42002 / y := by ring
  calc _ ≤ (42002 / y) * 1000000 := mul_le_mul (by linarith only [hB_prod, hsum_sq, hsum_y]) hsq_le (sq_nonneg _) (by positivity)
    _ ≤ (1 / 100 : ℝ) * (1 / 1000000 : ℝ) ^ 2 := hy_tiny
    _ ≤ (1 / 100 : ℝ) * V1 ^ 2 := by linarith only [hV1_sq]

private lemma big_sieve_expect_bounds {C : ℝ} (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ C / Real.log x) :
    ∃ Z0 : ℕ, 4096 ≤ Z0 ∧ ∀ z : ℕ, Z0 ≤ z →
      let y : ℝ := (z : ℝ) ^ (sieveRho ^ 140)
      let P_B := (primesUpTo z).filter (fun p : ℕ => y < (p : ℝ))
      let ps_B := P_B.sort (· ≥ ·)
      let D_UB := sieveU (bigTier (z : ℝ)) ps_B (15 / 4 : ℝ)
      let D_LB := sieveL (bigTier (z : ℝ)) ps_B (15 / 4 : ℝ)
      (∀ s ∈ D_UB, (∏ p ∈ s, (p : ℝ)) ≤ (z : ℝ) ^ (15 / 4 : ℝ)) ∧
      (∀ s ∈ D_LB, (∏ p ∈ s, (p : ℝ)) ≤ (z : ℝ) ^ (15 / 4 : ℝ)) ∧
      ∀ n : ℕ, ((n + 4 : ℕ) : ℝ) ≤ (z : ℝ) ^ (33 : ℕ) →
        let V_B := ∏ p ∈ P_B, (1 - wUnion n p)
        expectJoint n P_B (fun x y => evalSieve D_UB x * evalSieve D_UB y) ≤ (18 / 10 : ℝ) * V_B ∧
        (18 / 100 : ℝ) * V_B ≤
          2 * expectJoint n P_B (fun x y => evalSieve D_LB x * evalSieve D_UB y) -
          expectJoint n P_B (fun x y => evalSieve D_UB x * evalSieve D_UB y) := by
  let Y0 : ℝ := max (Real.exp (50000 * C)) (10 ^ 26 : ℝ)
  have hY0 : (10 ^ 26 : ℝ) ≤ Y0 := le_max_right _ _
  refine ⟨max 4096 ⌈Y0 ^ (304 : ℕ)⌉₊, le_max_left _ _, fun z hz => ?_⟩
  intro y P_B ps_B D_UB D_LB
  have hz4096 : 4096 ≤ z := (le_max_left _ _).trans hz
  have hzR : (4096 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz4096
  have hz_Y : Y0 ^ (304 : ℕ) ≤ (z : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hz)
  have hy_ge_Y0 : Y0 ≤ y := by
    have h1 := Real.rpow_le_rpow (by positivity) hz_Y (show (0 : ℝ) ≤ 1 / 304 by norm_num)
    rw [← Real.rpow_natCast Y0 304, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ Y0)] at h1
    simp only [show ((304 : ℕ) : ℝ) * (1 / 304 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hzR]) sieveRho_140_bounds.1)
  have hy_big : (10 ^ 26 : ℝ) ≤ y := hY0.trans hy_ge_Y0
  have hClog : 2 * C / Real.log y ≤ 1 / 25000 := by
    have hlogY : 50000 * C ≤ Real.log y :=
      (Real.le_log_iff_exp_le (by linarith only [hy_big])).mpr ((le_max_left _ _).trans hy_ge_Y0)
    have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith only [hy_big])
    rw [div_le_iff₀ hlogy_pos]; linarith only [hlogY]
  have hP_B_gt : ∀ p ∈ P_B, y < (p : ℝ) := fun p hp => (Finset.mem_filter.mp hp).2
  have hP_B_5 : ∀ p ∈ P_B, 5 ≤ p := fun p hp => by
    have h1 : (5 : ℝ) ≤ p := by linarith only [hy_big, hP_B_gt p hp]
    exact_mod_cast h1
  have hps_toFinset : ps_B.toFinset = P_B := by ext p; simp [ps_B]
  have hps_nd : ps_B.Nodup := Finset.sort_nodup _ _
  have hps_le : ∀ p ∈ ps_B, (p : ℝ) ≤ (z : ℝ) ^ (sieveRho ^ bigTier (z : ℝ) p) := fun p hp => by
    have hpB : p ∈ P_B := by rwa [← hps_toFinset, List.mem_toFinset]
    have hpz : (p : ℝ) ≤ z := by exact_mod_cast (mem_primesUpTo.mp (Finset.mem_filter.mp hpB).1).2
    exact (bigTier_spec (by linarith only [hzR]) (hP_B_gt p hpB) hpz).2.2
  have hsup := sieve_support (bigTier (z : ℝ)) (by linarith only [hzR]) ps_B hps_le (15 / 4 : ℝ) (by norm_num)
  refine ⟨hsup.1, hsup.2, fun n hn => ?_⟩
  intro V_B
  have hps_sort : List.Pairwise (fun p q => bigTier (z : ℝ) p ≤ bigTier (z : ℝ) q) ps_B :=
    (Finset.pairwise_sort P_B (· ≥ ·)).imp fun {a b} hab => bigTier_anti hab
  have hps_w : ∀ p ∈ ps_B, 0 ≤ w1 n p ∧ w1 n p < 1 := fun p hp => by
    have hpB : p ∈ P_B := by rwa [← hps_toFinset, List.mem_toFinset]
    have hp5 := hP_B_5 p hpB
    have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    exact ⟨w1_nonneg n p hp5, (w1_le_inv_sub_two n p hp5).trans_lt
      ((div_lt_one (by linarith only [hpR])).mpr (by linarith only [hpR]))⟩
  have hblk_ratio : ∀ k : ℕ,
      (∏ p ∈ ps_B.toFinset.filter (fun p => bigTier (z : ℝ) p = k), (1 - w1 n p))⁻¹ ≤ sieveR := by
    rw [hps_toFinset]
    have hfl : ⌊(z : ℝ)⌋₊ = z := Nat.floor_natCast z
    have hbr := big_block_ratio_le hC hM (by linarith only [hzR] : (2 : ℝ) ≤ z) rfl
      (by linarith only [hy_big]) hClog n
    simpa only [hfl] using hbr
  have hexp_1d := sieve_expectation (bigTier (z : ℝ)) (w1 n) ps_B.length ps_B le_rfl hps_nd hps_sort hps_w hblk_ratio 0 (fun _ _ => Nat.zero_le _)
  simp only [pow_zero, div_one, hps_toFinset] at hexp_1d
  let V1 := ∏ p ∈ P_B, (1 - w1 n p)
  have hUB_up : evalSieve D_UB (w1 n) ≤ F_bar (15 / 4) * V1 := hexp_1d.1 (15 / 4) (by norm_num)
  have hLB_lo : f_bar (15 / 4) * V1 ≤ evalSieve D_LB (w1 n) := hexp_1d.2 (15 / 4) (by norm_num)
  have hD_UB_sub : ∀ s ∈ D_UB, s ⊆ P_B := fun s hs q hq => by
    rw [← hps_toFinset, List.mem_toFinset]; exact (sieve_subset_mem _ _ _).1 s hs q hq
  have hD_LB_sub : ∀ s ∈ D_LB, s ⊆ P_B := fun s hs q hq => by
    rw [← hps_toFinset, List.mem_toFinset]; exact (sieve_subset_mem _ _ _).2 s hs q hq
  have hUB_lo : V1 ≤ evalSieve D_UB (w1 n) := by
    have hpt := expectJoint_mono n P_B hP_B_5 fun x _ hx _ =>
      (sieve_pointwise (bigTier (z : ℝ)) ps_B hps_nd x (fun p _ => hx p) (15 / 4)).2
    have h1 : expectJoint n P_B (fun x _ => ∏ p ∈ P_B, (1 - x p)) = V1 := by
      have hid : ∀ x : ℕ → ℝ, (∏ p ∈ P_B, (1 - x p)) = evalSieve P_B.powerset x := fun x => by
        have h := prod_one_add_eq_sum_powerset P_B (fun p => -x p)
        unfold evalSieve
        calc (∏ p ∈ P_B, (1 - x p)) = ∏ p ∈ P_B, (1 + -x p) := by simp [sub_eq_add_neg]
          _ = ∑ s ∈ P_B.powerset, ∏ p ∈ s, (-x p) := h
          _ = _ := Finset.sum_congr rfl fun s _ => by rw [Finset.prod_neg]
      have h2 := expectJoint_evalSieve_left n (S := P_B) (D := P_B.powerset) fun s hs => Finset.mem_powerset.mp hs
      simp_rw [hid]; rw [h2, ← hid]
    rw [hps_toFinset] at hpt
    rwa [h1, expectJoint_evalSieve_left n hD_UB_sub] at hpt
  obtain ⟨hV1_lo, hBdiv_sum, hcorr_bound⟩ := big_sieve_V1_and_corr hC hM hz4096 rfl hy_big hClog n hn
  have hcorr_UU := (big_sieve_correlation n P_B hP_B_5 D_UB D_UB hD_UB_sub hD_UB_sub).trans hcorr_bound
  have hcorr_LU := (big_sieve_correlation n P_B hP_B_5 D_LB D_UB hD_LB_sub hD_UB_sub).trans hcorr_bound
  have hV_cmp := big_sieve_V1_vs_VB n P_B hy_big hP_B_gt hBdiv_sum
  have hF15 : F_bar (15 / 4) ≤ 127 / 100 := by
    rw [F_bar, ite_eq_right (by norm_num)]
    have hp : (39081 / 10000 : ℝ) ≤ (15 / 4 : ℝ) ^ (33 / 32 : ℝ) :=
      le_rpow33_32 (by norm_num) (by norm_num) (by norm_num)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp).trans (by norm_num)
  have hV1_pos : 0 < V1 := by linarith only [hV1_lo]
  have hVB_nn : 0 ≤ V_B := Finset.prod_nonneg fun p hp => sub_nonneg.mpr (wUnion_lt_one n p (hP_B_5 p hp)).le
  constructor
  · have hUU_ind : evalSieve D_UB (w1 n) * evalSieve D_UB (w1 n) ≤ (127 / 100 : ℝ) ^ 2 * V1 ^ 2 := by
      have h1 : evalSieve D_UB (w1 n) ≤ (127 / 100 : ℝ) * V1 := hUB_up.trans (mul_le_mul_of_nonneg_right hF15 hV1_pos.le)
      have h0 : 0 ≤ evalSieve D_UB (w1 n) := hV1_pos.le.trans hUB_lo
      exact (mul_le_mul h1 h1 h0 (by positivity)).trans_eq (by ring)
    have hUU_le := (abs_le.mp hcorr_UU).2
    nlinarith only [hUU_le, hUU_ind, hV_cmp.2, hVB_nn]
  · have hbar := barrier_at_15_4
    have hlin : (1 / 4 : ℝ) * V1 ≤ 2 * evalSieve D_LB (w1 n) - evalSieve D_UB (w1 n) := by
      have h1 := mul_le_mul_of_nonneg_right hbar hV1_pos.le
      linarith only [h1, hLB_lo, hUB_up]
    have hprod_ind : (1 / 4 : ℝ) * V1 ^ 2 ≤ evalSieve D_UB (w1 n) * (2 * evalSieve D_LB (w1 n) - evalSieve D_UB (w1 n)) := by
      have h1 := mul_le_mul hUB_lo hlin (by positivity) (hV1_pos.le.trans hUB_lo)
      linarith only [h1]
    have hLU_lo := (abs_le.mp hcorr_LU).1
    have hUU_hi := (abs_le.mp hcorr_UU).2
    nlinarith only [hprod_ind, hLU_lo, hUU_hi, hV_cmp.1, hVB_nn]

private noncomputable def evalDivisor (D : ℕ) (lam : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 D, if d ∣ m then lam d else 0

private noncomputable def hJoint (n d1 d2 : ℕ) : ℝ :=
  hJointSet n d1.primeFactors d2.primeFactors

private lemma primeFactors_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha : a.Prime := hs a (Finset.mem_insert_self a t)
    have ht : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have ht_pos : 0 < ∏ p ∈ t, p := Finset.prod_pos fun p hp => (ht p hp).pos
    rw [Finset.prod_insert hat, Nat.primeFactors_mul ha.ne_zero ht_pos.ne',
      ha.primeFactors, ih ht, Finset.singleton_union]

private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha : a.Prime := hs a (Finset.mem_insert_self a t)
    have ht : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
      (ha.coprime_iff_not_dvd).mpr fun hdvd =>
        hat (((Nat.prime_dvd_prime_iff_eq ha (ht p hp)).mp hdvd) ▸ hp)
    rw [Finset.prod_insert hat]
    exact Nat.squarefree_mul_iff.mpr ⟨hcop, ha.squarefree, ih ht⟩

private lemma hybrid_sum_lam_eq (P5z : Finset ℕ) (D_tot : ℕ)
    (hP5z_prime : ∀ p ∈ P5z, p.Prime)
    (c : Finset ℕ → ℝ) (f : Finset ℕ → ℝ)
    (hsup_c : ∀ s ∈ P5z.powerset, c s ≠ 0 → ∏ p ∈ s, p ≤ D_tot) :
    (∑ d ∈ Finset.Icc 1 D_tot, (if Squarefree d ∧ d ≠ 0 ∧ d.primeFactors ⊆ P5z then c d.primeFactors else 0) * f d.primeFactors) =
    ∑ s ∈ P5z.powerset, c s * f s := by
  have hrew0 : (∑ d ∈ Finset.Icc 1 D_tot,
        (if Squarefree d ∧ d ≠ 0 ∧ d.primeFactors ⊆ P5z then c d.primeFactors else 0) * f d.primeFactors) =
      ∑ d ∈ (Finset.Icc 1 D_tot).filter (fun d => Squarefree d ∧ d ≠ 0 ∧ d.primeFactors ⊆ P5z),
        c d.primeFactors * f d.primeFactors := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
  rw [hrew0]
  have hbij : (∑ d ∈ (Finset.Icc 1 D_tot).filter (fun d => Squarefree d ∧ d ≠ 0 ∧ d.primeFactors ⊆ P5z),
        c d.primeFactors * f d.primeFactors) =
      ∑ s ∈ P5z.powerset.filter (fun s => ∏ p ∈ s, p ≤ D_tot), c s * f s := by
    refine Finset.sum_nbij Nat.primeFactors ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hdI, hsq, _, hsub⟩ := Finset.mem_filter.mp hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, ?_⟩
      rw [Nat.prod_primeFactors_of_squarefree hsq]; exact (Finset.mem_Icc.mp hdI).2
    · intro d1 hd1 d2 hd2 heq
      have hsq1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hd1)).2.1
      have hsq2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hd2)).2.1
      have h1 : d1.primeFactors = d2.primeFactors := heq
      rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, h1]
    · intro s hs
      obtain ⟨hsp, hle⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
      have hsub := Finset.mem_powerset.mp hsp
      let d := ∏ p ∈ s, p
      have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hP5z_prime p (hsub hp)).pos
      have hd_pf : d.primeFactors = s := primeFactors_prod_primes s fun p hp => hP5z_prime p (hsub hp)
      have hd_sq : Squarefree d := squarefree_prod_primes s fun p hp => hP5z_prime p (hsub hp)
      exact ⟨d, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hle⟩, hd_sq, hd_pos.ne', hd_pf ▸ hsub⟩), hd_pf⟩
    · intro _ _; rfl
  rw [hbij]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnm => ?_
  have hnot : ¬ (∏ p ∈ s, p ≤ D_tot) := fun h => hnm (Finset.mem_filter.mpr ⟨hs, h⟩)
  have hc0 : c s = 0 := by by_contra hne; exact hnot (hsup_c s hs hne)
  rw [hc0, zero_mul]

private lemma hybrid_eval_prod_split {P5z P0 P_S P_B : Finset ℕ}
    (hdisj_0S : Disjoint P0 P_S) (hdisj_0B : Disjoint P0 P_B) (hdisj_SB : Disjoint P_S P_B)
    (hunion : P0 ∪ P_S ∪ P_B = P5z)
    (D_S D_B : Finset (Finset ℕ)) (hDS : ∀ s ∈ D_S, s ⊆ P_S) (hDB : ∀ s ∈ D_B, s ⊆ P_B)
    (x : ℕ → ℝ) :
    (∑ s ∈ P5z.powerset, (if s ∩ P_S ∈ D_S ∧ s ∩ P_B ∈ D_B then (-1 : ℝ) ^ s.card else 0) * ∏ p ∈ s, x p) =
    evalSieve P0.powerset x * evalSieve D_S x * evalSieve D_B x := by
  have hP0_sub : P0 ⊆ P5z := by rw [← hunion]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hPS_sub : P_S ⊆ P5z := by rw [← hunion]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hPB_sub : P_B ⊆ P5z := by rw [← hunion]; exact Finset.subset_union_right
  have hrec : ∀ s, s ⊆ P5z → s = (s ∩ P0) ∪ (s ∩ P_S) ∪ (s ∩ P_B) := fun s hs => by
    ext p; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hp; have hp5 := hs hp; rw [← hunion, Finset.mem_union, Finset.mem_union] at hp5
      rcases hp5 with (h | h) | h; exact Or.inl (Or.inl ⟨hp, h⟩); exact Or.inl (Or.inr ⟨hp, h⟩); exact Or.inr ⟨hp, h⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  let T := P5z.powerset.filter fun s => s ∩ P_S ∈ D_S ∧ s ∩ P_B ∈ D_B
  have hrew : (∑ s ∈ P5z.powerset, (if s ∩ P_S ∈ D_S ∧ s ∩ P_B ∈ D_B then (-1 : ℝ) ^ s.card else 0) * ∏ p ∈ s, x p) =
      ∑ s ∈ T, (-1 : ℝ) ^ s.card * ∏ p ∈ s, x p := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  rw [hrew]
  have hbij : (∑ s ∈ T, (-1 : ℝ) ^ s.card * ∏ p ∈ s, x p) =
      ∑ abc ∈ (P0.powerset ×ˢ D_S) ×ˢ D_B,
        ((-1 : ℝ) ^ abc.1.1.card * ∏ p ∈ abc.1.1, x p) *
        ((-1 : ℝ) ^ abc.1.2.card * ∏ p ∈ abc.1.2, x p) *
        ((-1 : ℝ) ^ abc.2.card * ∏ p ∈ abc.2, x p) := by
    refine Finset.sum_nbij (fun s => ((s ∩ P0, s ∩ P_S), s ∩ P_B)) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨_, hS, hB⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hS⟩, hB⟩
    · intro s1 hs1 s2 hs2 heq
      have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs1)).1
      have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs2)).1
      have he0 : s1 ∩ P0 = s2 ∩ P0 := congrArg (fun w => w.1.1) heq
      have heS : s1 ∩ P_S = s2 ∩ P_S := congrArg (fun w => w.1.2) heq
      have heB : s1 ∩ P_B = s2 ∩ P_B := congrArg (fun w => w.2) heq
      rw [hrec s1 h1, hrec s2 h2, he0, heS, heB]
    · intro abc habc
      obtain ⟨hab, hB⟩ := Finset.mem_product.mp (Finset.mem_coe.mp habc)
      obtain ⟨h0, hS⟩ := Finset.mem_product.mp hab
      have h0' := Finset.mem_powerset.mp h0
      have hS' := hDS _ hS
      have hB' := hDB _ hB
      let s := abc.1.1 ∪ abc.1.2 ∪ abc.2
      have hs0 : s ∩ P0 = abc.1.1 := by
        ext p; simp only [s, Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hp0⟩ => by rcases h with (h | h) | h; exact h; exact absurd hp0 (Finset.disjoint_right.mp hdisj_0S (hS' h)); exact absurd hp0 (Finset.disjoint_right.mp hdisj_0B (hB' h)),
          fun h => ⟨Or.inl (Or.inl h), h0' h⟩⟩
      have hsS : s ∩ P_S = abc.1.2 := by
        ext p; simp only [s, Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hpS⟩ => by rcases h with (h | h) | h; exact absurd hpS (Finset.disjoint_left.mp hdisj_0S (h0' h)); exact h; exact absurd hpS (Finset.disjoint_right.mp hdisj_SB (hB' h)),
          fun h => ⟨Or.inl (Or.inr h), hS' h⟩⟩
      have hsB : s ∩ P_B = abc.2 := by
        ext p; simp only [s, Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hpB⟩ => by rcases h with (h | h) | h; exact absurd hpB (Finset.disjoint_left.mp hdisj_0B (h0' h)); exact absurd hpB (Finset.disjoint_left.mp hdisj_SB (hS' h)); exact h,
          fun h => ⟨Or.inr h, hB' h⟩⟩
      have hsP5 : s ⊆ P5z := Finset.union_subset (Finset.union_subset (h0'.trans hP0_sub) (hS'.trans hPS_sub)) (hB'.trans hPB_sub)
      refine ⟨s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsP5, hsS ▸ hS, hsB ▸ hB⟩), ?_⟩
      exact Prod.ext (Prod.ext hs0 hsS) hsB
    · intro s hs
      have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
      have hd1 : Disjoint (s ∩ P0) (s ∩ P_S) := hdisj_0S.mono Finset.inter_subset_right Finset.inter_subset_right
      have hd2 : Disjoint ((s ∩ P0) ∪ (s ∩ P_S)) (s ∩ P_B) :=
        Finset.disjoint_union_left.mpr ⟨hdisj_0B.mono Finset.inter_subset_right Finset.inter_subset_right,
          hdisj_SB.mono Finset.inter_subset_right Finset.inter_subset_right⟩
      conv_lhs => rw [hrec s h1]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.prod_union hd2, Finset.prod_union hd1, pow_add, pow_add]; ring
  rw [hbij, Finset.sum_product, Finset.sum_product]
  unfold evalSieve
  symm
  calc (∑ a ∈ P0.powerset, (-1 : ℝ) ^ a.card * ∏ p ∈ a, x p) *
        (∑ b ∈ D_S, (-1 : ℝ) ^ b.card * ∏ p ∈ b, x p) *
        (∑ c ∈ D_B, (-1 : ℝ) ^ c.card * ∏ p ∈ c, x p)
      = (∑ a ∈ P0.powerset, ∑ b ∈ D_S, ((-1 : ℝ) ^ a.card * ∏ p ∈ a, x p) * ((-1 : ℝ) ^ b.card * ∏ p ∈ b, x p)) *
          (∑ c ∈ D_B, (-1 : ℝ) ^ c.card * ∏ p ∈ c, x p) := by
        congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    _ = ∑ a ∈ P0.powerset, ∑ b ∈ D_S, ∑ c ∈ D_B,
          ((-1 : ℝ) ^ a.card * ∏ p ∈ a, x p) * ((-1 : ℝ) ^ b.card * ∏ p ∈ b, x p) * ((-1 : ℝ) ^ c.card * ∏ p ∈ c, x p) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _

private lemma hybrid_expect_factor3 (n : ℕ) {P5z P0 P_S P_B : Finset ℕ}
    (hdisj_0S : Disjoint P0 P_S) (hdisj_0B : Disjoint P0 P_B) (hdisj_SB : Disjoint P_S P_B)
    (hunion : P0 ∪ P_S ∪ P_B = P5z)
    (DS1 DS2 DB1 DB2 : Finset (Finset ℕ))
    (hS1 : ∀ s ∈ DS1, s ⊆ P_S) (hS2 : ∀ s ∈ DS2, s ⊆ P_S)
    (hB1' : ∀ s ∈ DB1, s ⊆ P_B) (hB2' : ∀ s ∈ DB2, s ⊆ P_B) :
    expectJoint n P5z (fun x y =>
      (evalSieve P0.powerset x * evalSieve DS1 x * evalSieve DB1 x) *
      (evalSieve P0.powerset y * evalSieve DS2 y * evalSieve DB2 y)) =
    (∏ p ∈ P0, (1 - wUnion n p)) *
    expectJoint n P_S (fun x y => evalSieve DS1 x * evalSieve DS2 y) *
    expectJoint n P_B (fun x y => evalSieve DB1 x * evalSieve DB2 y) := by
  let Q3 : Fin 3 → Finset ℕ := fun i => match i with | ⟨0, _⟩ => P0 | ⟨1, _⟩ => P_S | ⟨2, _⟩ => P_B
  let F1 : Fin 3 → Finset (Finset ℕ) := fun i => match i with | ⟨0, _⟩ => P0.powerset | ⟨1, _⟩ => DS1 | ⟨2, _⟩ => DB1
  let F2 : Fin 3 → Finset (Finset ℕ) := fun i => match i with | ⟨0, _⟩ => P0.powerset | ⟨1, _⟩ => DS2 | ⟨2, _⟩ => DB2
  have hQ3_disj : Pairwise (fun i j : Fin 3 => Disjoint (Q3 i) (Q3 j)) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj_0S
    · exact hdisj_0B
    · exact hdisj_0S.symm
    · exact absurd rfl hij
    · exact hdisj_SB
    · exact hdisj_0B.symm
    · exact hdisj_SB.symm
    · exact absurd rfl hij
  have hQ3_union : Finset.univ.biUnion Q3 = P5z := by
    rw [← hunion]; ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩; fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((h | h) | h)
      · exact ⟨⟨0, by decide⟩, h⟩
      · exact ⟨⟨1, by decide⟩, h⟩
      · exact ⟨⟨2, by decide⟩, h⟩
  have hF1 : ∀ j, ∀ t ∈ F1 j, t ⊆ Q3 j := fun j t ht => by
    fin_cases j
    · exact Finset.mem_powerset.mp ht
    · exact hS1 t ht
    · exact hB1' t ht
  have hF2 : ∀ j, ∀ t ∈ F2 j, t ⊆ Q3 j := fun j t ht => by
    fin_cases j
    · exact Finset.mem_powerset.mp ht
    · exact hS2 t ht
    · exact hB2' t ht
  have hev1 : ∀ x : ℕ → ℝ, evalSieve ((Finset.univ.biUnion Q3).powerset.filter fun s => ∀ j : Fin 3, s ∩ Q3 j ∈ F1 j) x =
      evalSieve P0.powerset x * evalSieve DS1 x * evalSieve DB1 x := fun x => by
    rw [evalSieve_filter_box Q3 hQ3_disj x F1 hF1, Fin.prod_univ_three]
  have hev2 : ∀ y : ℕ → ℝ, evalSieve ((Finset.univ.biUnion Q3).powerset.filter fun s => ∀ j : Fin 3, s ∩ Q3 j ∈ F2 j) y =
      evalSieve P0.powerset y * evalSieve DS2 y * evalSieve DB2 y := fun y => by
    rw [evalSieve_filter_box Q3 hQ3_disj y F2 hF2, Fin.prod_univ_three]
  have hbp := expectJoint_block_prod n Q3 hQ3_disj F1 F2 hF1 hF2
  simp_rw [hev1, hev2, hQ3_union] at hbp
  rw [hbp, Fin.prod_univ_three]
  change expectJoint n P0 (fun x y => evalSieve P0.powerset x * evalSieve P0.powerset y) *
    expectJoint n P_S (fun x y => evalSieve DS1 x * evalSieve DS2 y) *
    expectJoint n P_B (fun x y => evalSieve DB1 x * evalSieve DB2 y) = _
  have hI0_eq : expectJoint n P0 (fun x y => evalSieve P0.powerset x * evalSieve P0.powerset y) =
      ∏ p ∈ P0, (1 - wUnion n p) := by
    have hid : ∀ x : ℕ → ℝ, evalSieve P0.powerset x = ∏ p ∈ P0, (1 - x p) := fun x => by
      have h := prod_one_add_eq_sum_powerset P0 (fun p => -x p)
      unfold evalSieve; symm
      calc ∏ p ∈ P0, (1 - x p) = ∏ p ∈ P0, (1 + -x p) := by simp [sub_eq_add_neg]
        _ = ∑ s ∈ P0.powerset, ∏ p ∈ s, (-x p) := h
        _ = _ := Finset.sum_congr rfl fun s _ => by rw [Finset.prod_neg]
    simp_rw [hid]; exact expectJoint_ind_prod n P0
  rw [hI0_eq]

private lemma hybrid_evalDiv_eq (P5z : Finset ℕ) (D_tot : ℕ)
    (hP5z_prime : ∀ p ∈ P5z, p.Prime)
    (c : Finset ℕ → ℝ) (hsup : ∀ s ∈ P5z.powerset, c s ≠ 0 → ∏ p ∈ s, p ≤ D_tot) (m : ℕ) :
    evalDivisor D_tot (fun d => if Squarefree d ∧ d ≠ 0 ∧ d.primeFactors ⊆ P5z then c d.primeFactors else 0) m =
    ∑ s ∈ P5z.powerset, c s * ∏ p ∈ s, if p ∣ m then (1 : ℝ) else 0 := by
  unfold evalDivisor
  have hrew : (∑ d ∈ Finset.Icc 1 D_tot, if d ∣ m then (if Squarefree d ∧ d ≠ 0 ∧ d.primeFactors ⊆ P5z then c d.primeFactors else 0) else 0) =
      ∑ d ∈ Finset.Icc 1 D_tot, (if Squarefree d ∧ d ≠ 0 ∧ d.primeFactors ⊆ P5z then c d.primeFactors else 0) *
        (∏ p ∈ d.primeFactors, if p ∣ m then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hcond : Squarefree d ∧ d ≠ 0 ∧ d.primeFactors ⊆ P5z
    · rw [ite_eq_left hcond]
      have hprod_d : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hcond.1
      have hdvd_iff : d ∣ m ↔ ∀ p ∈ d.primeFactors, p ∣ m :=
        ⟨fun h p hp => (hprod_d ▸ Finset.dvd_prod_of_mem id hp).trans h,
         fun h => hprod_d ▸ prod_primes_dvd_of_dvd d.primeFactors m (fun p hp => (Nat.mem_primeFactors.mp hp).1) h⟩
      have hprod_ind : (∏ p ∈ d.primeFactors, if p ∣ m then (1 : ℝ) else 0) = if d ∣ m then 1 else 0 := by
        by_cases hd : d ∣ m
        · rw [ite_eq_left hd]; exact Finset.prod_eq_one fun p hp => ite_eq_left (hdvd_iff.mp hd p hp)
        · rw [ite_eq_right hd]
          have hnot : ¬ ∀ p ∈ d.primeFactors, p ∣ m := mt hdvd_iff.mpr hd
          push Not at hnot; obtain ⟨p, hp, hnd⟩ := hnot
          exact Finset.prod_eq_zero hp (ite_eq_right hnd)
      rw [hprod_ind]; split_ifs <;> ring
    · rw [ite_eq_right hcond, zero_mul]; split_ifs <;> rfl
  rw [hrew]; exact hybrid_sum_lam_eq P5z D_tot hP5z_prime c (fun s => ∏ p ∈ s, if p ∣ m then 1 else 0) hsup

private lemma hybrid_bilin_eq (n : ℕ) (P5z : Finset ℕ) (D_tot : ℕ)
    (hP5z_prime : ∀ p ∈ P5z, p.Prime)
    (c1 c2 : Finset ℕ → ℝ)
    (hs1 : ∀ s ∈ P5z.powerset, c1 s ≠ 0 → ∏ p ∈ s, p ≤ D_tot)
    (hs2 : ∀ s ∈ P5z.powerset, c2 s ≠ 0 → ∏ p ∈ s, p ≤ D_tot) :
    (∑ d1 ∈ Finset.Icc 1 D_tot, ∑ d2 ∈ Finset.Icc 1 D_tot,
      (if Squarefree d1 ∧ d1 ≠ 0 ∧ d1.primeFactors ⊆ P5z then c1 d1.primeFactors else 0) *
      (if Squarefree d2 ∧ d2 ≠ 0 ∧ d2.primeFactors ⊆ P5z then c2 d2.primeFactors else 0) * hJoint n d1 d2) =
    expectJoint n P5z (fun x y => (∑ s ∈ P5z.powerset, c1 s * ∏ p ∈ s, x p) * (∑ t ∈ P5z.powerset, c2 t * ∏ p ∈ t, y p)) := by
  have h1 : (∑ d1 ∈ Finset.Icc 1 D_tot, ∑ d2 ∈ Finset.Icc 1 D_tot,
        (if Squarefree d1 ∧ d1 ≠ 0 ∧ d1.primeFactors ⊆ P5z then c1 d1.primeFactors else 0) *
        (if Squarefree d2 ∧ d2 ≠ 0 ∧ d2.primeFactors ⊆ P5z then c2 d2.primeFactors else 0) * hJoint n d1 d2) =
      ∑ s ∈ P5z.powerset, ∑ t ∈ P5z.powerset, c1 s * c2 t * hJointSet n s t := by
    have hinner : ∀ d1, (∑ d2 ∈ Finset.Icc 1 D_tot,
          (if Squarefree d1 ∧ d1 ≠ 0 ∧ d1.primeFactors ⊆ P5z then c1 d1.primeFactors else 0) *
          (if Squarefree d2 ∧ d2 ≠ 0 ∧ d2.primeFactors ⊆ P5z then c2 d2.primeFactors else 0) * hJoint n d1 d2) =
        (if Squarefree d1 ∧ d1 ≠ 0 ∧ d1.primeFactors ⊆ P5z then c1 d1.primeFactors else 0) *
          ∑ t ∈ P5z.powerset, c2 t * hJointSet n d1.primeFactors t := by
      intro d1
      rw [← hybrid_sum_lam_eq P5z D_tot hP5z_prime c2 (fun t => hJointSet n d1.primeFactors t) hs2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by unfold hJoint; ring
    simp_rw [hinner]
    rw [hybrid_sum_lam_eq P5z D_tot hP5z_prime c1 (fun s => ∑ t ∈ P5z.powerset, c2 t * hJointSet n s t) hs1]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  rw [h1]
  have h2 : ∀ x y : ℕ → ℝ,
      (∑ s ∈ P5z.powerset, c1 s * ∏ p ∈ s, x p) * (∑ t ∈ P5z.powerset, c2 t * ∏ p ∈ t, y p) =
      ∑ s ∈ P5z.powerset, ∑ t ∈ P5z.powerset, c1 s * c2 t * ((∏ p ∈ s, x p) * (∏ p ∈ t, y p)) := by
    intro x y; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  simp_rw [h2]; unfold expectJoint; simp_rw [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hm := expectJoint_monomial n (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp ht)
  unfold expectJoint at hm
  rw [← hm, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma hybrid_small_block_w1_sum {C : ℝ} (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ C / Real.log x)
    (B1 yNat n : ℕ) (hB1 : 4096 ≤ B1) (hB1log : 2000 * C ≤ Real.log (B1 : ℝ))
    (j : Fin (FareyBrun.blockCount yNat)) :
    ∑ p ∈ rough4Blocks B1 yNat j, w1 n p ≤ 7 / 10 := by
  let Pblk := rough4Blocks B1 yNat
  let u : ℝ := max (B1 : ℝ) (FareyBrun.edge (yNat : ℝ) (j.val + 1))
  have hB2 : (2 : ℝ) ≤ (B1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ B1)
  have hu2 : (2 : ℝ) ≤ u := hB2.trans (le_max_left _ _)
  have hsub : Pblk j ⊆ (primesUpTo ⌊u ^ 2⌋₊).filter (fun p => ⌊u⌋₊ < p) := by
    intro p hp
    have hp1 := (Finset.mem_filter.mp hp).1
    have hp2 := (Finset.mem_filter.mp hp).2
    have hpr := (mem_primesUpTo.mp (Finset.mem_filter.mp hp1).1).1
    have hup : u < (p : ℝ) := max_lt (by exact_mod_cast (Finset.mem_filter.mp hp1).2) hp2.1
    have hedge_sq : FareyBrun.edge (yNat : ℝ) j.val = FareyBrun.edge (yNat : ℝ) (j.val + 1) ^ 2 := by
      unfold FareyBrun.edge; rw [← Real.exp_nat_mul]; congr 1; rw [pow_succ]; ring
    have hpu2 : (p : ℝ) ≤ u ^ 2 := hp2.2.trans (hedge_sq ▸ pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) 2)
    refine Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hpr, Nat.le_floor hpu2⟩, ?_⟩
    by_contra hle; push Not at hle
    have hfl : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith only [hu2])
    have hpR : (p : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hle
    linarith only [hup, hfl, hpR]
  have hrec := mertens_interval_recip_le hC hM hu2 (by nlinarith only [hu2] : u ≤ u ^ 2)
  have hlogB : 0 < Real.log (B1 : ℝ) := Real.log_pos (by linarith only [hB2])
  have hlogu_ge : Real.log (B1 : ℝ) ≤ Real.log u := Real.log_le_log (by linarith only [hB2]) (le_max_left _ _)
  have hlogu : 0 < Real.log u := hlogB.trans_le hlogu_ge
  have hlogu2 : Real.log (u ^ 2) / Real.log u = 2 := by rw [Real.log_pow]; push_cast; field_simp [hlogu.ne']
  rw [hlogu2] at hrec
  have hC1 : 2 * C / Real.log u ≤ 1 / 1000 :=
    (div_le_div_of_nonneg_left (by positivity) hlogB hlogu_ge).trans ((div_le_iff₀ hlogB).mpr (by linarith only [hB1log]))
  have hsum_1p : (∑ p ∈ Pblk j, 1 / (p : ℝ)) ≤ 6942 / 10000 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1 / (p : ℝ)) hsub fun _ _ _ => by positivity
    linarith only [h1, hrec, hC1, Real.log_two_lt_d9]
  calc ∑ p ∈ Pblk j, w1 n p
      ≤ ∑ p ∈ Pblk j, (4097 / 4095 : ℝ) * (1 / (p : ℝ)) := Finset.sum_le_sum fun p hp => by
        have hgt := rough4Blocks_gt B1 yNat j p hp
        have hpR : (4097 : ℝ) ≤ p := by exact_mod_cast (by omega : 4097 ≤ p)
        refine (w1_le_inv_sub_two n p (by omega)).trans ?_
        rw [mul_one_div, div_le_div_iff₀ (by linarith only [hpR]) (by linarith only [hpR])]; linarith only [hpR]
    _ = (4097 / 4095 : ℝ) * ∑ p ∈ Pblk j, 1 / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 7 / 10 := by linarith only [hsum_1p]

private theorem hybrid_sieve_1d {C : ℝ} (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ C / Real.log x)
    (B1 : ℕ) (hB1 : 4096 ≤ B1) (hB1log : 2000 * C ≤ Real.log (B1 : ℝ)) :
    ∃ X_sieve : ℕ, ∀ X : ℕ, X_sieve ≤ X →
      let z := X.sqrt.sqrt.sqrt.sqrt.sqrt
      let D_tot := ⌊(z : ℝ) ^ (39 / 10 : ℝ)⌋₊
      let P5z := (primesUpTo z).filter (fun p => 5 ≤ p)
      ∃ lamU lamL : ℕ → ℝ,
        (∀ d, lamU d ≠ 0 → 1 ≤ d ∧ d ≤ D_tot ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, 5 ≤ p ∧ p ≤ z) ∧
        (∀ d, lamL d ≠ 0 → 1 ≤ d ∧ d ≤ D_tot ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, 5 ≤ p ∧ p ≤ z) ∧
        (∀ d, |lamU d| ≤ 1) ∧
        (∀ d, |lamL d| ≤ 3) ∧
        (∀ a b : ℕ,
          evalDivisor D_tot lamL (a + 2) * evalDivisor D_tot lamU (b + 2) +
          evalDivisor D_tot lamU (a + 2) * evalDivisor D_tot lamL (b + 2) -
          evalDivisor D_tot lamU (a + 2) * evalDivisor D_tot lamU (b + 2) ≤
            if (∀ p ∈ P5z, ¬ p ∣ a + 2 ∧ ¬ p ∣ b + 2) then 1 else 0) ∧
        (∀ n : ℕ, X ≤ n → n ≤ 2 * X →
          (1 / 10 : ℝ) * (∏ p ∈ P5z, (1 - wUnion n p)) ≤
            ∑ d1 ∈ Finset.Icc 1 D_tot, ∑ d2 ∈ Finset.Icc 1 D_tot,
              (lamL d1 * lamU d2 + lamU d1 * lamL d2 - lamU d1 * lamU d2) * hJoint n d1 d2) := by
  obtain ⟨Z0, hZ0_4096, hBig⟩ := big_sieve_expect_bounds hC hM
  let P0 := (primesUpTo B1).filter (fun p => 5 ≤ p)
  let M0 : ℕ := ∏ p ∈ P0, p
  have hM0_pos : 0 < M0 := Finset.prod_pos fun p hp => (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1.pos
  let Z1 : ℕ := max (max Z0 (3 * 2 ^ 32 + 1)) (max ((B1 + 4) ^ 304) (M0 ^ 20 + 2))
  refine ⟨Z1 ^ 32, fun X hX => ?_⟩
  intro z D_tot P5z
  have hz_ge : Z1 ≤ z := le_iter5_sqrt_of_pow_le hX
  have hzZ0 : Z0 ≤ z := ((le_max_left _ _).trans (le_max_left _ _)).trans hz_ge
  have hz4096 : 4096 ≤ z := hZ0_4096.trans hzZ0
  have hz_big32 : 3 * 2 ^ 32 + 1 ≤ z := ((le_max_right _ _).trans (le_max_left _ _)).trans hz_ge
  have hz_B1 : (B1 + 4) ^ 304 ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans hz_ge
  have hz_M0 : M0 ^ 20 + 2 ≤ z := ((le_max_right _ _).trans (le_max_right _ _)).trans hz_ge
  have hzR : (4096 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz4096
  let y : ℝ := (z : ℝ) ^ (sieveRho ^ 140)
  have hy_ge_B1 : (B1 + 4 : ℝ) ≤ y := by
    have hzB : ((B1 + 4 : ℝ)) ^ (304 : ℕ) ≤ (z : ℝ) := by exact_mod_cast hz_B1
    have h1 := Real.rpow_le_rpow (by positivity) hzB (show (0 : ℝ) ≤ 1 / 304 by norm_num)
    rw [← Real.rpow_natCast _ 304, ← Real.rpow_mul (by positivity)] at h1
    simp only [show ((304 : ℕ) : ℝ) * (1 / 304 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hzR]) sieveRho_140_bounds.1)
  have hy_le_z : y ≤ (z : ℝ) := by
    dsimp [y]; exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hzR])
      (show sieveRho ^ 140 ≤ 1 by linarith only [sieveRho_140_bounds.2])).trans_eq (Real.rpow_one _)
  let yNat : ℕ := ⌊y⌋₊
  have hyNat_ge : B1 + 4 ≤ yNat := Nat.le_floor (by push_cast; exact hy_ge_B1)
  have hyNat_le_z : yNat ≤ z := by
    have h1 : (yNat : ℝ) ≤ y := Nat.floor_le (by linarith only [hy_ge_B1])
    exact_mod_cast h1.trans hy_le_z
  have hM0_z : (M0 : ℝ) ≤ (z : ℝ) ^ (1 / 20 : ℝ) := by
    have h1 : (M0 : ℝ) ^ (20 : ℕ) ≤ (z : ℝ) := by exact_mod_cast (show M0 ^ 20 ≤ z by omega)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 20 by norm_num)
    rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (Nat.cast_nonneg M0)] at h2
    simpa only [show ((20 : ℕ) : ℝ) * (1 / 20 : ℝ) = 1 by norm_num, Real.rpow_one] using h2
  let P_S := (primesUpTo yNat).filter (fun p => B1 < p)
  let P_B := (primesUpTo z).filter (fun p : ℕ => y < (p : ℝ))
  have hP0_sub : P0 ⊆ P5z := fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hle⟩ := mem_primesUpTo.mp h1
    exact Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hpr, hle.trans (by omega)⟩, h2⟩
  have hPS_sub : P_S ⊆ P5z := fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hle⟩ := mem_primesUpTo.mp h1
    exact Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hpr, hle.trans hyNat_le_z⟩, by omega⟩
  have hPB_sub : P_B ⊆ P5z := fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    have hB1R : (4096 : ℝ) ≤ (B1 : ℝ) := by exact_mod_cast hB1
    have h5 : (5 : ℝ) ≤ (p : ℝ) := by linarith only [hB1R, hy_ge_B1, h2]
    exact Finset.mem_filter.mpr ⟨h1, by exact_mod_cast h5⟩
  have hdisj_0S : Disjoint P0 P_S := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a := (mem_primesUpTo.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_filter.mp h2).2; omega
  have hdisj_0B : Disjoint P0 P_B := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a : (p : ℝ) ≤ (B1 : ℝ) := by exact_mod_cast (mem_primesUpTo.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_filter.mp h2).2; linarith only [a, b, hy_ge_B1]
  have hdisj_SB : Disjoint P_S P_B := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a : (p : ℝ) ≤ y := (by exact_mod_cast (mem_primesUpTo.mp (Finset.mem_filter.mp h1).1).2 : (p : ℝ) ≤ yNat).trans
      (Nat.floor_le (by linarith only [hy_ge_B1]))
    have b := (Finset.mem_filter.mp h2).2; linarith only [a, b]
  have hunion : P0 ∪ P_S ∪ P_B = P5z := by
    ext p; simp only [Finset.mem_union]
    constructor
    · rintro ((h | h) | h); exact hP0_sub h; exact hPS_sub h; exact hPB_sub h
    · intro hp
      obtain ⟨hpr, hpz⟩ := mem_primesUpTo.mp (Finset.mem_filter.mp hp).1
      have hp5 := (Finset.mem_filter.mp hp).2
      by_cases h1 : p ≤ B1
      · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hpr, h1⟩, hp5⟩))
      · by_cases h2 : y < (p : ℝ)
        · exact Or.inr (Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hpr, hpz⟩, h2⟩)
        · push Not at h2
          exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hpr, Nat.le_floor h2⟩, by omega⟩))
  let Pblk := rough4Blocks B1 yNat
  have hPblk_disj := rough4Blocks_disj B1 yNat (by omega)
  have hPblk_cover : Finset.univ.biUnion Pblk = P_S := rough4Blocks_cover B1 yNat (by omega)
  let D_US := smallUpperSet Pblk
  let D_LS := smallLowerSet Pblk
  have hD_US_sub : ∀ s ∈ D_US, s ⊆ P_S := fun s hs => by
    rw [← hPblk_cover]; exact Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
  have hD_LS_sub : ∀ s ∈ D_LS, s ⊆ P_S := fun s hs => by
    rw [← hPblk_cover]
    rcases Finset.mem_union.mp hs with h1 | h2
    · exact Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h2
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp hj).1
  let ps_B := P_B.sort (· ≥ ·)
  let D_UB := sieveU (bigTier (z : ℝ)) ps_B (15 / 4 : ℝ)
  let D_LB := sieveL (bigTier (z : ℝ)) ps_B (15 / 4 : ℝ)
  have hps_toF : ps_B.toFinset = P_B := by ext p; simp [ps_B]
  have hD_UB_sub : ∀ s ∈ D_UB, s ⊆ P_B := fun s hs q hq => by
    rw [← hps_toF, List.mem_toFinset]; exact (sieve_subset_mem _ _ _).1 s hs q hq
  have hD_LB_sub : ∀ s ∈ D_LB, s ⊆ P_B := fun s hs q hq => by
    rw [← hps_toF, List.mem_toFinset]; exact (sieve_subset_mem _ _ _).2 s hs q hq
  have hBigSpec := hBig z hzZ0
  let cU : Finset ℕ → ℝ := fun s =>
    if s ⊆ P5z ∧ s ∩ P_S ∈ D_US ∧ s ∩ P_B ∈ D_UB then (-1 : ℝ) ^ s.card else 0
  let cL : Finset ℕ → ℝ := fun s =>
    if s ⊆ P5z then
      (-1 : ℝ) ^ s.card *
        ((if s ∩ P_S ∈ D_LS ∧ s ∩ P_B ∈ D_UB then (1 : ℝ) else 0) +
         (if s ∩ P_S ∈ D_US ∧ s ∩ P_B ∈ D_LB then (1 : ℝ) else 0) -
         (if s ∩ P_S ∈ D_US ∧ s ∩ P_B ∈ D_UB then (1 : ℝ) else 0))
    else 0
  have hprod_le_D : ∀ s : Finset ℕ, s ⊆ P5z →
      (s ∩ P_S ∈ D_US ∨ s ∩ P_S ∈ D_LS) → (s ∩ P_B ∈ D_UB ∨ s ∩ P_B ∈ D_LB) →
      ∏ p ∈ s, p ≤ D_tot := by
    intro s hs hS_in hB_in
    have hs_part : s = (s ∩ P0) ∪ (s ∩ P_S) ∪ (s ∩ P_B) := by
      ext p; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hp; have hp5 := hs hp; rw [← hunion, Finset.mem_union, Finset.mem_union] at hp5
        rcases hp5 with (h | h) | h; exact Or.inl (Or.inl ⟨hp, h⟩); exact Or.inl (Or.inr ⟨hp, h⟩); exact Or.inr ⟨hp, h⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    have hd1 : Disjoint (s ∩ P0) (s ∩ P_S) := hdisj_0S.mono Finset.inter_subset_right Finset.inter_subset_right
    have hd2 : Disjoint ((s ∩ P0) ∪ (s ∩ P_S)) (s ∩ P_B) :=
      Finset.disjoint_union_left.mpr ⟨hdisj_0B.mono Finset.inter_subset_right Finset.inter_subset_right,
        hdisj_SB.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have hprod_split : (∏ p ∈ s, (p : ℝ)) =
        (∏ p ∈ s ∩ P0, (p : ℝ)) * (∏ p ∈ s ∩ P_S, (p : ℝ)) * (∏ p ∈ s ∩ P_B, (p : ℝ)) := by
      conv_lhs => rw [hs_part]
      rw [Finset.prod_union hd2, Finset.prod_union hd1]
    have h0_le : (∏ p ∈ s ∩ P0, (p : ℝ)) ≤ (M0 : ℝ) := by
      have h0_nat : (∏ p ∈ s ∩ P0, p) ≤ M0 :=
        Nat.le_of_dvd hM0_pos (Finset.prod_dvd_prod_of_subset _ _ id Finset.inter_subset_right)
      rw [← Nat.cast_prod]; exact_mod_cast h0_nat
    have hS_in_L : s ∩ P_S ∈ D_LS := by rcases hS_in with h | h; exact Finset.mem_union_left _ h; exact h
    have hS_le : (∏ p ∈ s ∩ P_S, (p : ℝ)) ≤ (z : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 := small_sieve_support Pblk hPblk_disj (by exact_mod_cast (by omega : 1 ≤ yNat))
        (fun j p hp => (Finset.mem_filter.mp hp).2.2) hS_in_L
      have h2 : (yNat : ℝ) ^ (30 : ℕ) ≤ y ^ (30 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith only [hy_ge_B1])) 30
      have h3 : y ^ (30 : ℕ) ≤ (z : ℝ) ^ (1 / 10 : ℝ) := by
        dsimp [y]
        rw [← Real.rpow_natCast ((z : ℝ) ^ (sieveRho ^ 140)) 30, ← Real.rpow_mul (by linarith only [hzR])]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hzR])
        have hr := sieveRho_140_bounds.2; push_cast; nlinarith only [hr]
      exact (h1.trans h2).trans h3
    have hB_le : (∏ p ∈ s ∩ P_B, (p : ℝ)) ≤ (z : ℝ) ^ (15 / 4 : ℝ) := by
      rcases hB_in with h | h; exact hBigSpec.1 _ h; exact hBigSpec.2.1 _ h
    have htotR : (∏ p ∈ s, (p : ℝ)) ≤ (z : ℝ) ^ (39 / 10 : ℝ) := by
      rw [hprod_split]
      have hz0 : (0 : ℝ) < (z : ℝ) := by linarith only [hzR]
      calc (∏ p ∈ s ∩ P0, (p : ℝ)) * (∏ p ∈ s ∩ P_S, (p : ℝ)) * (∏ p ∈ s ∩ P_B, (p : ℝ))
          ≤ (z : ℝ) ^ (1 / 20 : ℝ) * (z : ℝ) ^ (1 / 10 : ℝ) * (z : ℝ) ^ (15 / 4 : ℝ) :=
            mul_le_mul (mul_le_mul (h0_le.trans hM0_z) hS_le (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
              hB_le (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
        _ = (z : ℝ) ^ ((1 / 20 : ℝ) + 1 / 10 + 15 / 4) := by rw [← Real.rpow_add hz0, ← Real.rpow_add hz0]
        _ = (z : ℝ) ^ (39 / 10 : ℝ) := by norm_num
    exact Nat.le_floor (by simpa [Nat.cast_prod] using htotR)
  let lamU : ℕ → ℝ := fun d => if Squarefree d ∧ d ≠ 0 ∧ d.primeFactors ⊆ P5z then cU d.primeFactors else 0
  let lamL : ℕ → ℝ := fun d => if Squarefree d ∧ d ≠ 0 ∧ d.primeFactors ⊆ P5z then cL d.primeFactors else 0
  have hP5z_prime : ∀ p ∈ P5z, p.Prime := fun p hp => (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1
  have hcU_sup : ∀ s ∈ P5z.powerset, cU s ≠ 0 → ∏ p ∈ s, p ≤ D_tot := fun s _ hne => by
    dsimp [cU] at hne; split_ifs at hne with h
    · exact hprod_le_D s h.1 (Or.inl h.2.1) (Or.inl h.2.2)
    · exact absurd rfl hne
  have hcL_sup : ∀ s ∈ P5z.powerset, cL s ≠ 0 → ∏ p ∈ s, p ≤ D_tot := fun s _ hne => by
    dsimp [cL] at hne
    by_cases h : s ⊆ P5z
    · rw [ite_eq_left h] at hne
      by_contra hbad
      have h1 : ¬ (s ∩ P_S ∈ D_LS ∧ s ∩ P_B ∈ D_UB) := fun hc => hbad (hprod_le_D s h (Or.inr hc.1) (Or.inl hc.2))
      have h2 : ¬ (s ∩ P_S ∈ D_US ∧ s ∩ P_B ∈ D_LB) := fun hc => hbad (hprod_le_D s h (Or.inl hc.1) (Or.inr hc.2))
      have h3 : ¬ (s ∩ P_S ∈ D_US ∧ s ∩ P_B ∈ D_UB) := fun hc => hbad (hprod_le_D s h (Or.inl hc.1) (Or.inl hc.2))
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hne
      simp at hne
    · rw [ite_eq_right h] at hne; exact absurd rfl hne
  let evalC : (Finset ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun c x => ∑ s ∈ P5z.powerset, c s * ∏ p ∈ s, x p
  have heval_cU : ∀ x : ℕ → ℝ, evalC cU x = evalSieve P0.powerset x * evalSieve D_US x * evalSieve D_UB x := fun x => by
    dsimp [evalC, cU]
    have hcongr : (∑ s ∈ P5z.powerset, (if s ⊆ P5z ∧ s ∩ P_S ∈ D_US ∧ s ∩ P_B ∈ D_UB then (-1 : ℝ) ^ s.card else 0) * ∏ p ∈ s, x p) =
        ∑ s ∈ P5z.powerset, (if s ∩ P_S ∈ D_US ∧ s ∩ P_B ∈ D_UB then (-1 : ℝ) ^ s.card else 0) * ∏ p ∈ s, x p :=
      Finset.sum_congr rfl fun s hs => by simp [Finset.mem_powerset.mp hs]
    rw [hcongr]; exact hybrid_eval_prod_split hdisj_0S hdisj_0B hdisj_SB hunion D_US D_UB hD_US_sub hD_UB_sub x
  have heval_cL : ∀ x : ℕ → ℝ, evalC cL x =
      evalSieve P0.powerset x * (evalSieve D_LS x * evalSieve D_UB x +
        evalSieve D_US x * evalSieve D_LB x - evalSieve D_US x * evalSieve D_UB x) := fun x => by
    dsimp [evalC, cL]
    have hsplit : (∑ s ∈ P5z.powerset, (if s ⊆ P5z then (-1 : ℝ) ^ s.card *
          ((if s ∩ P_S ∈ D_LS ∧ s ∩ P_B ∈ D_UB then (1 : ℝ) else 0) +
           (if s ∩ P_S ∈ D_US ∧ s ∩ P_B ∈ D_LB then (1 : ℝ) else 0) -
           (if s ∩ P_S ∈ D_US ∧ s ∩ P_B ∈ D_UB then (1 : ℝ) else 0)) else 0) * ∏ p ∈ s, x p) =
        (∑ s ∈ P5z.powerset, (if s ∩ P_S ∈ D_LS ∧ s ∩ P_B ∈ D_UB then (-1 : ℝ) ^ s.card else 0) * ∏ p ∈ s, x p) +
        (∑ s ∈ P5z.powerset, (if s ∩ P_S ∈ D_US ∧ s ∩ P_B ∈ D_LB then (-1 : ℝ) ^ s.card else 0) * ∏ p ∈ s, x p) -
        (∑ s ∈ P5z.powerset, (if s ∩ P_S ∈ D_US ∧ s ∩ P_B ∈ D_UB then (-1 : ℝ) ^ s.card else 0) * ∏ p ∈ s, x p) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s hs => by rw [ite_eq_left (Finset.mem_powerset.mp hs)]; split_ifs <;> ring
    rw [hsplit,
      hybrid_eval_prod_split hdisj_0S hdisj_0B hdisj_SB hunion D_LS D_UB hD_LS_sub hD_UB_sub x,
      hybrid_eval_prod_split hdisj_0S hdisj_0B hdisj_SB hunion D_US D_LB hD_US_sub hD_LB_sub x,
      hybrid_eval_prod_split hdisj_0S hdisj_0B hdisj_SB hunion D_US D_UB hD_US_sub hD_UB_sub x]; ring
  refine ⟨lamU, lamL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hne; dsimp [lamU] at hne; split_ifs at hne with h
    · refine ⟨Nat.pos_of_ne_zero h.2.1, ?_, h.1, fun p hp => ?_⟩
      · rw [← Nat.prod_primeFactors_of_squarefree h.1]; exact hcU_sup _ (Finset.mem_powerset.mpr h.2.2) hne
      · have hp5 := h.2.2 hp; exact ⟨(Finset.mem_filter.mp hp5).2, (mem_primesUpTo.mp (Finset.mem_filter.mp hp5).1).2⟩
    · exact absurd rfl hne
  · intro d hne; dsimp [lamL] at hne; split_ifs at hne with h
    · refine ⟨Nat.pos_of_ne_zero h.2.1, ?_, h.1, fun p hp => ?_⟩
      · rw [← Nat.prod_primeFactors_of_squarefree h.1]; exact hcL_sup _ (Finset.mem_powerset.mpr h.2.2) hne
      · have hp5 := h.2.2 hp; exact ⟨(Finset.mem_filter.mp hp5).2, (mem_primesUpTo.mp (Finset.mem_filter.mp hp5).1).2⟩
    · exact absurd rfl hne
  · intro d; dsimp [lamU, cU]; split_ifs <;> simp
  · intro d; dsimp [lamL, cL]; split_ifs <;> (simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_zero]; norm_num)
  · intro a b
    let xa : ℕ → ℝ := fun p => if p ∣ a + 2 then 1 else 0
    let xb : ℕ → ℝ := fun p => if p ∣ b + 2 then 1 else 0
    have hpt1 : ∀ (m : ℕ),
        let x : ℕ → ℝ := fun p => if p ∣ m + 2 then 1 else 0
        evalC cL x ≤ ∏ p ∈ P5z, (1 - x p) ∧ ∏ p ∈ P5z, (1 - x p) ≤ evalC cU x := by
      intro m x
      have hx01 : ∀ p, x p = 0 ∨ x p = 1 := fun p => by dsimp [x]; split_ifs <;> simp
      have hI0 : evalSieve P0.powerset x = ∏ p ∈ P0, (1 - x p) := by
        have h := prod_one_add_eq_sum_powerset P0 (fun p => -x p)
        unfold evalSieve; symm
        calc ∏ p ∈ P0, (1 - x p) = ∏ p ∈ P0, (1 + -x p) := by simp [sub_eq_add_neg]
          _ = ∑ s ∈ P0.powerset, ∏ p ∈ s, (-x p) := h
          _ = _ := Finset.sum_congr rfl fun s _ => by rw [Finset.prod_neg]
      have hI0_nn : 0 ≤ ∏ p ∈ P0, (1 - x p) :=
        Finset.prod_nonneg fun p _ => by rcases hx01 p with h | h <;> linarith
      have hPS_ind : (∏ p ∈ P_S, (1 - x p)) = if ∀ j p, p ∈ Pblk j → ¬ p ∣ m + 2 then (1 : ℝ) else 0 := by
        rw [← hPblk_cover, Finset.prod_biUnion fun i _ j _ hij => hPblk_disj hij]
        have hcongr : (∏ j, ∏ p ∈ Pblk j, (1 - x p)) =
            ∏ j, ∏ p ∈ Pblk j, @ite ℝ (¬ p ∣ m + 2) (Classical.propDecidable _) 1 0 :=
          Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun p _ => by dsimp [x]; split_ifs <;> norm_num
        rw [hcongr]; exact (product_hit_indicator Pblk (fun p => ¬ p ∣ m + 2)).trans (by split_ifs <;> rfl)
      have hS_lo : evalSieve D_LS x ≤ ∏ p ∈ P_S, (1 - x p) := by
        rw [evalSieve_smallLowerSet Pblk hPblk_disj x, hPS_ind]
        convert FareyBrun.lower_indicator Pblk (fun p => p ∣ m + 2) (fun j => 6 + j.val)
      have hS_hi : ∏ p ∈ P_S, (1 - x p) ≤ evalSieve D_US x := by
        rw [evalSieve_smallUpperSet Pblk hPblk_disj x, ← hPblk_cover,
          Finset.prod_biUnion fun i _ j _ hij => hPblk_disj hij]
        unfold FareyBrun.box
        refine fareyProdLe (fun j _ => Finset.prod_nonneg fun p _ => by rcases hx01 p with h | h <;> linarith) fun j _ => ?_
        have hb := (bonferroni (Pblk j) x (fun p _ => by rcases hx01 p with h | h <;> rw [h] <;> norm_num) (2 * (6 + j.val))).1
        simp only [pow_mul, neg_one_sq, one_pow, one_mul] at hb; linarith only [hb]
      have hB_pt := sieve_pointwise (bigTier (z : ℝ)) ps_B (Finset.sort_nodup _ _) x (fun p _ => hx01 p) (15 / 4)
      rw [hps_toF] at hB_pt
      have hS_nn : 0 ≤ ∏ p ∈ P_S, (1 - x p) := Finset.prod_nonneg fun p _ => by rcases hx01 p with h | h <;> linarith
      have hB_nn : 0 ≤ ∏ p ∈ P_B, (1 - x p) := Finset.prod_nonneg fun p _ => by rcases hx01 p with h | h <;> linarith
      have hprod_all : ∏ p ∈ P5z, (1 - x p) =
          (∏ p ∈ P0, (1 - x p)) * (∏ p ∈ P_S, (1 - x p)) * (∏ p ∈ P_B, (1 - x p)) := by
        rw [← hunion, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_0B, hdisj_SB⟩), Finset.prod_union hdisj_0S]
      rw [heval_cL, heval_cU, hI0, hprod_all]
      constructor
      · have hdiff : evalSieve D_LS x * evalSieve D_UB x + evalSieve D_US x * evalSieve D_LB x -
            evalSieve D_US x * evalSieve D_UB x ≤ (∏ p ∈ P_S, (1 - x p)) * (∏ p ∈ P_B, (1 - x p)) := by
          nlinarith only [hS_lo, hS_hi, hB_pt.1, hB_pt.2, hS_nn, hB_nn]
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdiff hI0_nn
      · have hprod_u := mul_le_mul hS_hi hB_pt.2 hB_nn (hS_nn.trans hS_hi)
        rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_u hI0_nn
    rw [hybrid_evalDiv_eq P5z D_tot hP5z_prime cU hcU_sup (a + 2),
      hybrid_evalDiv_eq P5z D_tot hP5z_prime cL hcL_sup (a + 2),
      hybrid_evalDiv_eq P5z D_tot hP5z_prime cU hcU_sup (b + 2),
      hybrid_evalDiv_eq P5z D_tot hP5z_prime cL hcL_sup (b + 2)]
    have ha := hpt1 a; have hb := hpt1 b
    have hA_nn : 0 ≤ ∏ p ∈ P5z, (1 - xa p) := Finset.prod_nonneg fun p _ => by dsimp [xa]; split_ifs <;> norm_num
    have hB_nn : 0 ≤ ∏ p ∈ P5z, (1 - xb p) := Finset.prod_nonneg fun p _ => by dsimp [xb]; split_ifs <;> norm_num
    have hAB_eq : (∏ p ∈ P5z, (1 - xa p)) * (∏ p ∈ P5z, (1 - xb p)) =
        if (∀ p ∈ P5z, ¬ p ∣ a + 2 ∧ ¬ p ∣ b + 2) then 1 else 0 := by
      by_cases hall : ∀ p ∈ P5z, ¬ p ∣ a + 2 ∧ ¬ p ∣ b + 2
      · rw [ite_eq_left hall, Finset.prod_eq_one (fun p hp => by dsimp [xa]; simp [(hall p hp).1]),
          Finset.prod_eq_one (fun p hp => by dsimp [xb]; simp [(hall p hp).2]), mul_one]
      · rw [ite_eq_right hall]; push Not at hall; obtain ⟨p, hp, hhit⟩ := hall
        by_cases h1 : p ∣ a + 2
        · have hza : (∏ p ∈ P5z, (1 - xa p)) = 0 := Finset.prod_eq_zero hp (by dsimp [xa]; simp [h1])
          rw [hza, zero_mul]
        · have h2 : p ∣ b + 2 := hhit h1
          have hzb : (∏ p ∈ P5z, (1 - xb p)) = 0 := Finset.prod_eq_zero hp (by dsimp [xb]; simp [h2])
          rw [hzb, mul_zero]
    rw [← hAB_eq]; exact by nlinarith only [ha.1, ha.2, hb.1, hb.2, hA_nn, hB_nn]
  · intro n hXn hn2X
    have hrhs_eq : (∑ d1 ∈ Finset.Icc 1 D_tot, ∑ d2 ∈ Finset.Icc 1 D_tot,
          (lamL d1 * lamU d2 + lamU d1 * lamL d2 - lamU d1 * lamU d2) * hJoint n d1 d2) =
        expectJoint n P5z (fun x y => evalC cL x * evalC cU y + evalC cU x * evalC cL y - evalC cU x * evalC cU y) := by
      have hsplit : (∑ d1 ∈ Finset.Icc 1 D_tot, ∑ d2 ∈ Finset.Icc 1 D_tot,
            (lamL d1 * lamU d2 + lamU d1 * lamL d2 - lamU d1 * lamU d2) * hJoint n d1 d2) =
          (∑ d1 ∈ Finset.Icc 1 D_tot, ∑ d2 ∈ Finset.Icc 1 D_tot, lamL d1 * lamU d2 * hJoint n d1 d2) +
          (∑ d1 ∈ Finset.Icc 1 D_tot, ∑ d2 ∈ Finset.Icc 1 D_tot, lamU d1 * lamL d2 * hJoint n d1 d2) -
          (∑ d1 ∈ Finset.Icc 1 D_tot, ∑ d2 ∈ Finset.Icc 1 D_tot, lamU d1 * lamU d2 * hJoint n d1 d2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d2 _ => by ring
      rw [hsplit,
        hybrid_bilin_eq n P5z D_tot hP5z_prime cL cU hcL_sup hcU_sup,
        hybrid_bilin_eq n P5z D_tot hP5z_prime cU cL hcU_sup hcL_sup,
        hybrid_bilin_eq n P5z D_tot hP5z_prime cU cU hcU_sup hcU_sup,
        ← expectJoint_add, ← expectJoint_sub]
    rw [hrhs_eq]
    have hsym := expectJoint_symm n P5z (fun x y => evalC cL x * evalC cU y)
    have hW_exp : expectJoint n P5z (fun x y => evalC cL x * evalC cU y + evalC cU x * evalC cL y - evalC cU x * evalC cU y) =
        (∏ p ∈ P0, (1 - wUnion n p)) *
          (expectJoint n P_S (fun x y => evalSieve D_US x * evalSieve D_US y) *
            (2 * expectJoint n P_B (fun x y => evalSieve D_LB x * evalSieve D_UB y) -
              expectJoint n P_B (fun x y => evalSieve D_UB x * evalSieve D_UB y)) -
          2 * expectJoint n P_S (fun x y => (evalSieve D_US x - evalSieve D_LS x) * evalSieve D_US y) *
            expectJoint n P_B (fun x y => evalSieve D_UB x * evalSieve D_UB y)) := by
      rw [expectJoint_sub, expectJoint_add, show expectJoint n P5z (fun x y => evalC cU x * evalC cL y) =
        expectJoint n P5z (fun x y => evalC cL x * evalC cU y) by
          rw [← hsym]; unfold expectJoint; exact Finset.sum_congr rfl fun _ _ => by ring]
      have hLU_eq : expectJoint n P5z (fun x y => evalC cL x * evalC cU y) =
          (∏ p ∈ P0, (1 - wUnion n p)) *
            (expectJoint n P_S (fun x y => evalSieve D_LS x * evalSieve D_US y) *
              expectJoint n P_B (fun x y => evalSieve D_UB x * evalSieve D_UB y) +
            expectJoint n P_S (fun x y => evalSieve D_US x * evalSieve D_US y) *
              expectJoint n P_B (fun x y => evalSieve D_LB x * evalSieve D_UB y) -
            expectJoint n P_S (fun x y => evalSieve D_US x * evalSieve D_US y) *
              expectJoint n P_B (fun x y => evalSieve D_UB x * evalSieve D_UB y)) := by
        have hrew : ∀ x y : ℕ → ℝ, evalC cL x * evalC cU y =
            (evalSieve P0.powerset x * evalSieve D_LS x * evalSieve D_UB x) *
              (evalSieve P0.powerset y * evalSieve D_US y * evalSieve D_UB y) +
            (evalSieve P0.powerset x * evalSieve D_US x * evalSieve D_LB x) *
              (evalSieve P0.powerset y * evalSieve D_US y * evalSieve D_UB y) -
            (evalSieve P0.powerset x * evalSieve D_US x * evalSieve D_UB x) *
              (evalSieve P0.powerset y * evalSieve D_US y * evalSieve D_UB y) := fun x y => by
          rw [heval_cL, heval_cU]; ring
        simp_rw [hrew]
        rw [expectJoint_sub, expectJoint_add,
          hybrid_expect_factor3 n hdisj_0S hdisj_0B hdisj_SB hunion D_LS D_US D_UB D_UB hD_LS_sub hD_US_sub hD_UB_sub hD_UB_sub,
          hybrid_expect_factor3 n hdisj_0S hdisj_0B hdisj_SB hunion D_US D_US D_LB D_UB hD_US_sub hD_US_sub hD_LB_sub hD_UB_sub,
          hybrid_expect_factor3 n hdisj_0S hdisj_0B hdisj_SB hunion D_US D_US D_UB D_UB hD_US_sub hD_US_sub hD_UB_sub hD_UB_sub]
        ring
      have hUU_eq : expectJoint n P5z (fun x y => evalC cU x * evalC cU y) =
          (∏ p ∈ P0, (1 - wUnion n p)) *
            expectJoint n P_S (fun x y => evalSieve D_US x * evalSieve D_US y) *
            expectJoint n P_B (fun x y => evalSieve D_UB x * evalSieve D_UB y) := by
        simp_rw [heval_cU]
        exact hybrid_expect_factor3 n hdisj_0S hdisj_0B hdisj_SB hunion D_US D_US D_UB D_UB hD_US_sub hD_US_sub hD_UB_sub hD_UB_sub
      have hSdiff : expectJoint n P_S (fun x y => (evalSieve D_US x - evalSieve D_LS x) * evalSieve D_US y) =
          expectJoint n P_S (fun x y => evalSieve D_US x * evalSieve D_US y) -
          expectJoint n P_S (fun x y => evalSieve D_LS x * evalSieve D_US y) := by
        rw [← expectJoint_sub]; unfold expectJoint; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hLU_eq, hUU_eq, hSdiff]; ring
    have hSmall := small_sieve_joint_expect n Pblk hPblk_disj
      (fun j p hp => by have := rough4Blocks_gt B1 yNat j p hp; omega)
      (fun j => hybrid_small_block_w1_sum hC hM B1 yNat n hB1 hB1log j)
    rw [hPblk_cover] at hSmall
    have hn_z33 : ((n + 4 : ℕ) : ℝ) ≤ (z : ℝ) ^ (33 : ℕ) := by
      have hXlt : X < (z + 1) ^ 32 := lt_iter5_sqrt_succ_pow X
      have hz2 : (z + 1) ^ 32 ≤ (2 * z) ^ 32 := Nat.pow_le_pow_left (by omega) 32
      have hnat : n + 4 ≤ z ^ 33 := by
        have hX_ge_4 : 4 ≤ X := (le_trans (by norm_num) (Nat.pow_le_pow_left hz4096 32)).trans (iter5_sqrt_pow_le X)
        have h3X : n + 4 ≤ 3 * X := by omega
        have hpow : 3 * (2 * z) ^ 32 = (3 * 2 ^ 32) * z ^ 32 := by rw [mul_pow]; ring
        have hle1 : n + 4 ≤ (3 * 2 ^ 32) * z ^ 32 := by
          calc n + 4 ≤ 3 * X := h3X
            _ ≤ 3 * (2 * z) ^ 32 := Nat.mul_le_mul_left 3 (hXlt.le.trans hz2)
            _ = (3 * 2 ^ 32) * z ^ 32 := hpow
        exact hle1.trans ((Nat.mul_le_mul_right (z ^ 32) (by omega : 3 * 2 ^ 32 ≤ z)).trans_eq (by ring))
      exact_mod_cast hnat
    have hBig_n := hBigSpec.2.2 n hn_z33
    have hV0_nn : 0 ≤ ∏ p ∈ P0, (1 - wUnion n p) :=
      Finset.prod_nonneg fun p hp => sub_nonneg.mpr (wUnion_lt_one n p (Finset.mem_filter.mp hp).2).le
    have hVS_nn : 0 ≤ ∏ p ∈ P_S, (1 - wUnion n p) :=
      Finset.prod_nonneg fun p hp => sub_nonneg.mpr (wUnion_lt_one n p (by have := (Finset.mem_filter.mp hp).2; omega)).le
    have hVB_nn : 0 ≤ ∏ p ∈ P_B, (1 - wUnion n p) :=
      Finset.prod_nonneg fun p hp => sub_nonneg.mpr (wUnion_lt_one n p (by
        have hB1R : (4096 : ℝ) ≤ (B1 : ℝ) := by exact_mod_cast hB1
        have : (5 : ℝ) ≤ p := by linarith only [hB1R, hy_ge_B1, (Finset.mem_filter.mp hp).2]
        exact_mod_cast this)).le
    have hUB_nn : 0 ≤ expectJoint n P_B (fun x y => evalSieve D_UB x * evalSieve D_UB y) := by
      have h0 : expectJoint n P_B (fun _ _ => (0 : ℝ)) = 0 := by unfold expectJoint; simp
      rw [← h0]
      exact expectJoint_mono n P_B (fun p hp => by
        have hB1R : (4096 : ℝ) ≤ (B1 : ℝ) := by exact_mod_cast hB1
        have : (5 : ℝ) ≤ p := by linarith only [hB1R, hy_ge_B1, (Finset.mem_filter.mp hp).2]
        exact_mod_cast this) fun x y hx hy => by
          have h1 := (sieve_pointwise (bigTier (z : ℝ)) ps_B (Finset.sort_nodup _ _) x (fun p _ => hx p) (15 / 4)).2
          have h2 := (sieve_pointwise (bigTier (z : ℝ)) ps_B (Finset.sort_nodup _ _) y (fun p _ => hy p) (15 / 4)).2
          have hx0 : 0 ≤ ∏ p ∈ ps_B.toFinset, (1 - x p) := Finset.prod_nonneg fun p _ => by rcases hx p with h | h <;> linarith
          have hy0 : 0 ≤ ∏ p ∈ ps_B.toFinset, (1 - y p) := Finset.prod_nonneg fun p _ => by rcases hy p with h | h <;> linarith
          exact mul_nonneg (hx0.trans h1) (hy0.trans h2)
    have hV_prod_all : (∏ p ∈ P5z, (1 - wUnion n p)) =
        (∏ p ∈ P0, (1 - wUnion n p)) * (∏ p ∈ P_S, (1 - wUnion n p)) * (∏ p ∈ P_B, (1 - wUnion n p)) := by
      rw [← hunion, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_0B, hdisj_SB⟩), Finset.prod_union hdisj_0S]
    rw [hW_exp, hV_prod_all,
      show (1 / 10 : ℝ) * ((∏ p ∈ P0, (1 - wUnion n p)) * (∏ p ∈ P_S, (1 - wUnion n p)) * (∏ p ∈ P_B, (1 - wUnion n p))) =
        (∏ p ∈ P0, (1 - wUnion n p)) * ((1 / 10 : ℝ) * (∏ p ∈ P_S, (1 - wUnion n p)) * (∏ p ∈ P_B, (1 - wUnion n p))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hV0_nn
    have hpos_term : (18 / 100 : ℝ) * (∏ p ∈ P_S, (1 - wUnion n p)) * (∏ p ∈ P_B, (1 - wUnion n p)) ≤
        expectJoint n P_S (fun x y => evalSieve D_US x * evalSieve D_US y) *
          (2 * expectJoint n P_B (fun x y => evalSieve D_LB x * evalSieve D_UB y) -
            expectJoint n P_B (fun x y => evalSieve D_UB x * evalSieve D_UB y)) := by
      have h1 := mul_le_mul hSmall.1 hBig_n.2 (mul_nonneg (by norm_num) hVB_nn) (hVS_nn.trans hSmall.1)
      linarith only [h1]
    have hneg_term : 2 * expectJoint n P_S (fun x y => (evalSieve D_US x - evalSieve D_LS x) * evalSieve D_US y) *
          expectJoint n P_B (fun x y => evalSieve D_UB x * evalSieve D_UB y) ≤
        (36 / 5000 : ℝ) * (∏ p ∈ P_S, (1 - wUnion n p)) * (∏ p ∈ P_B, (1 - wUnion n p)) := by
      have h1 := mul_le_mul hSmall.2.2 hBig_n.1 hUB_nn (mul_nonneg (by norm_num) hVS_nn)
      nlinarith only [h1, hVS_nn, hVB_nn]
    nlinarith only [hpos_term, hneg_term, hVS_nn, hVB_nn]

/-! ### Section 5: AP Circle Model, CRT Amplitude Factorization, and Singular Series -/

private instance circleFact1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private noncomputable def arcTerm2 (X P : ℝ) (W : ℕ × ℕ → ℝ → ℂ) (i : ℕ × ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  if |arcCoordinate i x| ≤ arcWidth X P i.1 then W i (arcCoordinate i x) else 0

private noncomputable def arcModel2 (X P : ℝ) (Q : ℕ) (W : ℕ × ℕ → ℝ → ℂ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ i ∈ majorArcIndices Q, arcTerm2 X P W i x

private lemma arcModel2_mul (X P : ℝ) (Q : ℕ) (W1 W2 : ℕ × ℕ → ℝ → ℂ)
    (hX : 0 < X) (hP : 0 ≤ P) (hsmall : 2 * P * Q < X) (x : AddCircle (1 : ℝ)) :
    arcModel2 X P Q W1 x * arcModel2 X P Q W2 x =
      ∑ i ∈ majorArcIndices Q, arcTerm2 X P W1 i x * arcTerm2 X P W2 i x := by
  unfold arcModel2
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i _ (by simp [hi])]
  intro j hj hne
  by_cases h : |arcCoordinate i x| ≤ arcWidth X P i.1
  · have h' : ¬ |arcCoordinate j x| ≤ arcWidth X P j.1 := fun hs =>
      hne (unique_arc_of_equal_lifts hX hP hsmall hj hi hs h
        ((lift_arcCoordinate j x).trans (lift_arcCoordinate i x).symm))
    simp [arcTerm2, h']
  · simp [arcTerm2, h]

private lemma arcTerm2_measurable (X P : ℝ) (W : ℕ × ℕ → ℝ → ℂ) (i : ℕ × ℕ) (hW : Continuous (W i)) :
    Measurable (arcTerm2 X P W i) := by
  have hc := measurable_arcCoordinate i
  exact Measurable.ite (measurableSet_le hc.abs measurable_const) (hW.measurable.comp hc) measurable_const

private lemma arcModel2_measurable (X P : ℝ) (Q : ℕ) (W : ℕ × ℕ → ℝ → ℂ) (hW : ∀ i, Continuous (W i)) :
    Measurable (arcModel2 X P Q W) := by
  have : arcModel2 X P Q W = fun x => ∑ i ∈ majorArcIndices Q, arcTerm2 X P W i x := rfl
  rw [this]
  exact Finset.measurable_fun_sum _ fun i _ => arcTerm2_measurable X P W i (hW i)

private lemma arcTerm2_memLp (X P : ℝ) (W : ℕ × ℕ → ℝ → ℂ) (i : ℕ × ℕ) (hW : Continuous (W i))
    (p : ENNReal) : MemLp (arcTerm2 X P W i) p haarAddCircle := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-(arcWidth X P i.1)) (arcWidth X P i.1)) hW.continuousOn
  apply MemLp.of_bound (C := max C 0)
  · exact (arcTerm2_measurable X P W i hW).aestronglyMeasurable
  · filter_upwards with x
    by_cases h : |arcCoordinate i x| ≤ arcWidth X P i.1
    · simpa [arcTerm2, h] using (hC _ (abs_le.mp h)).trans (le_max_left _ 0)
    · simp [arcTerm2, h]

private lemma arcModel2_memLp (X P : ℝ) (Q : ℕ) (W : ℕ × ℕ → ℝ → ℂ) (hW : ∀ i, Continuous (W i))
    (p : ENNReal) : MemLp (arcModel2 X P Q W) p haarAddCircle :=
  memLp_finsetSum (majorArcIndices Q) (f := arcTerm2 X P W) (fun i _ => arcTerm2_memLp X P W i (hW i) p)

private lemma arcModel2_eq_of_mem {X P : ℝ} {Q : ℕ} (W : ℕ × ℕ → ℝ → ℂ) (hX : 0 < X) (hP : 0 ≤ P)
    (hsmall : 2 * P * Q < X) (x : AddCircle (1 : ℝ)) {i : ℕ × ℕ} (hi : i ∈ majorArcIndices Q)
    (h : |arcCoordinate i x| ≤ arcWidth X P i.1) :
    arcModel2 X P Q W x = W i (arcCoordinate i x) := by
  unfold arcModel2
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [arcTerm2, h]
  · intro j hj hne
    have hnot : ¬ |arcCoordinate j x| ≤ arcWidth X P j.1 := fun h' =>
      hne (unique_arc_of_equal_lifts hX hP hsmall hj hi h' h
        ((lift_arcCoordinate j x).trans (lift_arcCoordinate i x).symm))
    simp [arcTerm2, hnot]

private lemma arcModel2_eq_zero_of_not_mem {X P : ℝ} {Q : ℕ} (W : ℕ × ℕ → ℝ → ℂ)
    (x : AddCircle (1 : ℝ)) (h : ∀ i ∈ majorArcIndices Q, arcWidth X P i.1 < |arcCoordinate i x|) :
    arcModel2 X P Q W x = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (not_le.mpr (h i hi))

private lemma arcTerm2_mul_coeff (X P : ℝ) (W1 W2 : ℕ × ℕ → ℝ → ℂ) (i : ℕ × ℕ)
    (hh : 0 ≤ arcWidth X P i.1) (hsmall : arcWidth X P i.1 < 1 / 2) (k : ℤ) :
    fourierCoeff (fun x => arcTerm2 X P W1 i x * arcTerm2 X P W2 i x) k =
      fourier (-k) (arcCenter i : AddCircle (1 : ℝ)) *
        ∫ t : ℝ in -(arcWidth X P i.1)..arcWidth X P i.1,
          fourier (-k) (t : AddCircle (1 : ℝ)) * (W1 i t * W2 i t) := by
  let w := arcWidth X P i.1
  let C := fun t : ℝ => (Icc (-w) w).indicator (fun b => W1 i b * W2 i b) t
  let g := AddCircle.liftIoc 1 (-1 / 2 : ℝ) C
  have he : (fun x => arcTerm2 X P W1 i x * arcTerm2 X P W2 i x) =
      fun x => g (x - (arcCenter i : AddCircle (1 : ℝ))) := by
    funext x
    let t := arcCoordinate i x
    change (if |t| ≤ w then W1 i t else 0) * (if |t| ≤ w then W2 i t else 0) = C t
    by_cases h : |t| ≤ w
    · simp [C, h, abs_le.mp h]
    · simp [C, h, show t ∉ Icc (-w) w from fun ht => h (abs_le.mpr ht)]
  rw [he, fourierCoeff_translate]
  congr 1
  rw [fourierCoeff_eq_intervalIntegral _ _ (-1 / 2 : ℝ)]
  simp only [div_one, one_smul]
  let f := fun t : ℝ => fourier (-k) (t : AddCircle (1 : ℝ)) * (W1 i t * W2 i t)
  have eqI : (∫ t : ℝ in (-1 / 2 : ℝ)..(-1 / 2 + 1 : ℝ), fourier (-k) (t : AddCircle (1 : ℝ)) • g t) =
      ∫ t : ℝ in (-1 / 2 : ℝ)..(-1 / 2 + 1 : ℝ), (Icc (-w) w).indicator f t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    rw [uIoc_of_le (by norm_num)] at ht
    change _ • AddCircle.liftIoc 1 (-1 / 2 : ℝ) C t = _
    rw [AddCircle.liftIoc_coe_apply ht, smul_eq_mul]
    by_cases h : t ∈ Icc (-w) w <;> simp [C, f, h]
  rw [eqI, intervalIntegral.integral_of_le (by norm_num),
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    intervalIntegral.integral_of_le (by dsimp [w] at *; linarith)]
  have hsub : Icc (-w) w ⊆ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [inter_eq_left.mpr hsub]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

private lemma arcModel2_mul_coeff (X P : ℝ) (Q : ℕ) (W1 W2 : ℕ × ℕ → ℝ → ℂ)
    (hW1 : ∀ i, Continuous (W1 i)) (hW2 : ∀ i, Continuous (W2 i))
    (hX : 0 < X) (hP : 0 ≤ P) (hsmall : 2 * P * Q < X) (n : ℤ) :
    fourierCoeff (fun x => arcModel2 X P Q W1 x * arcModel2 X P Q W2 x) n =
      ∑ i ∈ majorArcIndices Q, fourier (-n) (arcCenter i : AddCircle (1 : ℝ)) *
        ∫ t : ℝ in -(arcWidth X P i.1)..arcWidth X P i.1,
          fourier (-n) (t : AddCircle (1 : ℝ)) * (W1 i t * W2 i t) := by
  let f := fun (i : ℕ × ℕ) (x : AddCircle (1 : ℝ)) => arcTerm2 X P W1 i x * arcTerm2 X P W2 i x
  have he : (fun x => arcModel2 X P Q W1 x * arcModel2 X P Q W2 x) = ∑ i ∈ majorArcIndices Q, f i := by
    funext x
    simpa only [f, Finset.sum_apply] using arcModel2_mul X P Q W1 W2 hX hP hsmall x
  have hint (i : ℕ × ℕ) : Integrable (f i) haarAddCircle := by
    have h1 : MemLp (arcTerm2 X P W1 i) 2 haarAddCircle := arcTerm2_memLp X P W1 i (hW1 i) 2
    have h2 : MemLp (arcTerm2 X P W2 i) 2 haarAddCircle := arcTerm2_memLp X P W2 i (hW2 i) 2
    exact memLp_one_iff_integrable.mp (h1.fun_mul h2)
  rw [he, fourierCoeff.sum _ _ (fun i _ => hint i), Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hq, hQ, _, _⟩ := mem_majorArcIndices.mp hi
  have hq' : 1 ≤ (i.1 : ℝ) := by exact_mod_cast hq
  have hQ' : 1 ≤ (Q : ℝ) := by exact_mod_cast hq.trans_le hQ
  apply arcTerm2_mul_coeff X P W1 W2 i (div_nonneg hP (by positivity))
  apply (div_lt_iff₀ (mul_pos (by linarith) hX)).2
  nlinarith [mul_le_mul_of_nonneg_left hQ' hP, mul_le_mul_of_nonneg_right hq' hX.le]

private lemma arcModel2_energy (X P : ℝ) (Q : ℕ) (W : ℕ × ℕ → ℝ → ℂ) (hW : ∀ i, Continuous (W i))
    (hX : 0 < X) (hP : 0 ≤ P) (hsmall : 2 * P * Q < X) :
    (∫ x, ‖arcModel2 X P Q W x‖ ^ 2 ∂haarAddCircle) =
      ∑ i ∈ majorArcIndices Q, ∫ t : ℝ in -(arcWidth X P i.1)..arcWidth X P i.1, ‖W i t‖ ^ 2 := by
  let U (i : ℕ × ℕ) (t : ℝ) : ℂ := ‖W i t‖
  have he (x : AddCircle (1 : ℝ)) : arcModel2 X P Q U x = (‖arcModel2 X P Q W x‖ : ℂ) := by
    by_cases h : ∃ i ∈ majorArcIndices Q, |arcCoordinate i x| ≤ arcWidth X P i.1
    · obtain ⟨i, hi, hw⟩ := h
      rw [arcModel2_eq_of_mem W hX hP hsmall x hi hw, arcModel2_eq_of_mem U hX hP hsmall x hi hw]
    · push Not at h
      rw [arcModel2_eq_zero_of_not_mem W x h, arcModel2_eq_zero_of_not_mem U x h]
      simp
  have hUc : ∀ i, Continuous (U i) := fun i => Complex.continuous_ofReal.comp (hW i).norm
  have H := arcModel2_mul_coeff X P Q U U hUc hUc hX hP hsmall 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul, one_mul, he, U, ← pow_two,
    ← Complex.ofReal_pow, integral_complex_ofReal, intervalIntegral.integral_ofReal,
    ← Complex.ofReal_sum] at H
  exact Complex.ofReal_injective H

private lemma mul_series_coefficient {w1 w2 : ℕ → ℂ}
    (hw1 : Summable (fun n => ‖w1 n‖)) (hw2 : Summable (fun n => ‖w2 n‖)) (k : ℕ) :
    fourierCoeff (fun t => positiveFrequencySeries w1 t * positiveFrequencySeries w2 t) (k : ℤ) =
      ∑ j ∈ Finset.range (k + 1), w1 j * w2 (k - j) := by
  let b := fun n => ∑ j ∈ Finset.range (n + 1), w1 j * w2 (n - j)
  have hb : Summable (fun n => ‖b n‖) := summable_norm_sum_mul_range_of_summable_norm hw1 hw2
  have hfun : (fun t => positiveFrequencySeries w1 t * positiveFrequencySeries w2 t) = positiveFrequencySeries b := by
    funext t
    let a1 := fun n : ℕ => w1 n * fourier (n : ℤ) t
    let a2 := fun n : ℕ => w2 n * fourier (n : ℤ) t
    have ha1 : Summable (fun n => ‖a1 n‖) := by simpa [a1] using hw1
    have ha2 : Summable (fun n => ‖a2 n‖) := by simpa [a2] using hw2
    change (∑' n : ℕ, a1 n) * (∑' n : ℕ, a2 n) = _
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha1 ha2]
    refine tsum_congr fun n => ?_
    dsimp only [b, positiveFrequencySeries]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have H : (j : ℤ) + ((n - j : ℕ) : ℤ) = n := by have := Finset.mem_range.mp hj; omega
    rw [← H, fourier_add]
    dsimp only [a1, a2]; ring
  rw [hfun, series_coefficient_nat hb]

private noncomputable def mangoldtAPWeight (d : ℕ) (X : ℝ) (k : ℕ) : ℂ :=
  if d ∣ k + 2 then mangoldtWeight X k else 0

private lemma norm_mangoldtAPWeight_le (d : ℕ) (X : ℝ) (k : ℕ) :
    ‖mangoldtAPWeight d X k‖ ≤ ‖mangoldtWeight X k‖ := by
  unfold mangoldtAPWeight; split_ifs; exact le_rfl; rw [norm_zero]; exact norm_nonneg _

private lemma mangoldtAPWeight_summable (d : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    Summable (fun k => ‖mangoldtAPWeight d X k‖) :=
  (mangoldtWeight_summable hX).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_mangoldtAPWeight_le d X)

private noncomputable def F_ap (d : ℕ) (X : ℝ) : AddCircle (1 : ℝ) → ℂ :=
  positiveFrequencySeries (mangoldtAPWeight d X)

private noncomputable def g_ap (d q a : ℕ) [NeZero (Nat.lcm d q)] [NeZero q]
    (u : ZMod (Nat.lcm d q)) : ℂ :=
  if ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d) u = (-2 : ZMod d) then
    rationalAdditivePhase q a (ZMod.castHom (Nat.dvd_lcm_right d q) (ZMod q) u)
  else 0

private lemma norm_g_ap_le (d q a : ℕ) [NeZero (Nat.lcm d q)] [NeZero q]
    (u : ZMod (Nat.lcm d q)) : ‖g_ap d q a u‖ ≤ 1 := by
  unfold g_ap; split_ifs
  · rw [norm_rationalAdditivePhase]
  · simp

private lemma g_ap_nat (d q a k : ℕ) [NeZero (Nat.lcm d q)] [NeZero q] :
    g_ap d q a (k : ZMod (Nat.lcm d q)) =
      if d ∣ k + 2 then rationalAdditivePhase q a (k : ZMod q) else 0 := by
  unfold g_ap
  rw [map_natCast, map_natCast]
  have hiff : ((k : ZMod d) = (-2 : ZMod d)) ↔ d ∣ k + 2 := by
    rw [eq_neg_iff_add_eq_zero, show (k : ZMod d) + (2 : ZMod d) = ((k + 2 : ℕ) : ZMod d) by push_cast; rfl,
      ZMod.natCast_eq_zero_iff]
  by_cases h : d ∣ k + 2
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

private lemma local_mangoldtAP_sum (X b : ℝ) (d q a : ℕ) [NeZero (Nat.lcm d q)] [NeZero q] :
    F_ap d X ((b + arcCenter (q, a) : ℝ) : AddCircle (1 : ℝ)) =
      ∑' n : ℕ, g_ap d q a (n : ZMod (Nat.lcm d q)) * arcDampedWeight (zpt X b) n := by
  unfold F_ap positiveFrequencySeries
  refine tsum_congr fun n => ?_
  rw [g_ap_nat, mangoldtAPWeight]
  by_cases hd : d ∣ n + 2
  · rw [ite_eq_left hd, ite_eq_left hd, rationalAdditivePhase_nat, arcDampedWeight,
      mangoldtWeight, arcCenter, fourier_coe_apply, zpt]
    push_cast
    rw [mul_assoc (vonMangoldt n : ℂ), mul_left_comm (Complex.exp _) (vonMangoldt n : ℂ),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2; simp [div_eq_mul_inv]; ring
  · rw [ite_eq_right hd, ite_eq_right hd, zero_mul, zero_mul]

private noncomputable def arcAmp (d q a : ℕ) : ℂ :=
  if h : 0 < d ∧ 0 < q then
    letI : NeZero q := ⟨h.2.ne'⟩
    letI : NeZero (Nat.lcm d q) := ⟨(Nat.lcm_pos h.1 h.2).ne'⟩
    charCoefficient (fun u : (ZMod (Nat.lcm d q))ˣ => g_ap d q a (u : ZMod (Nat.lcm d q))) 1
  else 0

private lemma arcAmp_eq_charCoeff {d q : ℕ} (a : ℕ) [NeZero q] [NeZero (Nat.lcm d q)] (hd : 0 < d) :
    arcAmp d q a =
      charCoefficient (fun u : (ZMod (Nat.lcm d q))ˣ => g_ap d q a (u : ZMod (Nat.lcm d q))) 1 := by
  have hq : 0 < q := NeZero.pos q
  unfold arcAmp
  rw [dite_eq_left ⟨hd, hq⟩]

private lemma exists_prime_sq_dvd_of_not_squarefree {q : ℕ} (hq : 0 < q) (hnsq : ¬ Squarefree q) :
    ∃ p : ℕ, p.Prime ∧ p * p ∣ q := by
  unfold Squarefree at hnsq
  push Not at hnsq
  obtain ⟨x, hx_dvd, hx_nu⟩ := hnsq
  have hx_ne0 : x ≠ 0 := fun h0 => by rw [h0, zero_mul, zero_dvd_iff] at hx_dvd; omega
  have hx_ne1 : x ≠ 1 := fun h1 => hx_nu (h1 ▸ isUnit_one)
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime hx_ne1
  have hpx : p ∣ x := Nat.minFac_dvd x
  exact ⟨p, hp, (mul_dvd_mul hpx hpx).trans hx_dvd⟩

private lemma arcAmp_eq_zero_of_not_squarefree {d q a : ℕ} (hd : 0 < d) (hdsq : Squarefree d)
    (hq : 0 < q) (hnsq : ¬ Squarefree q) (hcop : a.Coprime q) :
    arcAmp d q a = 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  let L := Nat.lcm d q
  have hLpos : 0 < L := Nat.lcm_pos hd hq
  have : NeZero L := ⟨hLpos.ne'⟩
  rw [arcAmp_eq_charCoeff a hd]
  unfold charCoefficient
  suffices hsum : (∑ u : (ZMod L)ˣ, g_ap d q a (u : ZMod L) * conj ((1 : DirichletCharacter ℂ L) (u : ZMod L))) = 0 by
    rw [hsum, zero_div]
  have hsimp : (∑ u : (ZMod L)ˣ, g_ap d q a (u : ZMod L) * conj ((1 : DirichletCharacter ℂ L) (u : ZMod L))) =
      ∑ u : (ZMod L)ˣ, g_ap d q a (u : ZMod L) :=
    Finset.sum_congr rfl fun u _ => by rw [MulChar.one_apply u.isUnit, map_one, mul_one]
  rw [hsimp]
  obtain ⟨p, hp, hp2q⟩ := exists_prime_sq_dvd_of_not_squarefree hq hnsq
  have hp2L : p * p ∣ L := hp2q.trans (Nat.dvd_lcm_right d q)
  let K := L / p
  have hL_eq : L = p * K := (Nat.mul_div_cancel' ((dvd_mul_left p p).trans hp2L)).symm
  have hpK : p ∣ K := by
    obtain ⟨m, hm⟩ := hp2L
    have : K = p * m := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← hL_eq, hm, mul_assoc]
    exact ⟨m, this⟩
  have hdK : d ∣ K := by
    have hdL : d ∣ p * K := hL_eq ▸ Nat.dvd_lcm_left d q
    by_cases hpd : p ∣ d
    · obtain ⟨d1, rfl⟩ := hpd
      have hnd1 : ¬ p ∣ d1 := fun h =>
        hp.ne_one (Nat.isUnit_iff.mp (hdsq p (mul_dvd_mul_left p h)))
      have hd1K : d1 ∣ K := (mul_dvd_mul_iff_left hp.ne_zero).mp hdL
      exact (hp.coprime_iff_not_dvd.mpr hnd1).mul_dvd_of_dvd_of_dvd hpK hd1K
    · exact (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdL
  have hprime_K : ∀ r : ℕ, r.Prime → r ∣ L → r ∣ K := fun r hr hrL => by
    rw [hL_eq] at hrL
    rcases hr.dvd_mul.mp hrL with h1 | h2
    · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp h1) ▸ hpK
    · exact h2
  have hshift_unit : ∀ (u : ZMod L), IsUnit u → IsUnit (u + (K : ZMod L)) := by
    intro u hu
    have hcop_u : u.val.Coprime L := (ZMod.isUnit_iff_coprime u.val L).mp (by rwa [ZMod.natCast_zmod_val])
    have hcop_add : (u.val + K).Coprime L := by
      refine Nat.coprime_of_dvd fun r hr hr1 hrL => ?_
      have hrK : r ∣ K := hprime_K r hr hrL
      have hru : r ∣ u.val := (Nat.dvd_add_left hrK).mp hr1
      exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hcop_u hru hrL)
    have hcast : ((u.val + K : ℕ) : ZMod L) = u + (K : ZMod L) := by push_cast; rw [ZMod.natCast_zmod_val]
    rw [← hcast]
    exact (ZMod.isUnit_iff_coprime (u.val + K) L).mpr hcop_add
  have hshift_sub_unit : ∀ (u : ZMod L), IsUnit u → IsUnit (u - (K : ZMod L)) := by
    intro u hu
    have heq : u - (K : ZMod L) = u + ((L - K : ℕ) : ZMod L) := by
      have hKL : K ≤ L := Nat.le_of_dvd hLpos (hL_eq ▸ dvd_mul_left K p)
      rw [Nat.cast_sub hKL, ZMod.natCast_self, zero_sub, sub_eq_add_neg]
    have hcop_u : u.val.Coprime L := (ZMod.isUnit_iff_coprime u.val L).mp (by rwa [ZMod.natCast_zmod_val])
    have hcop_sub : (u.val + (L - K)).Coprime L := by
      refine Nat.coprime_of_dvd fun r hr hr1 hrL => ?_
      have hrK : r ∣ K := hprime_K r hr hrL
      have hrLK : r ∣ L - K := Nat.dvd_sub hrL hrK
      have hru : r ∣ u.val := (Nat.dvd_add_left hrLK).mp hr1
      exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hcop_u hru hrL)
    have hcast : ((u.val + (L - K) : ℕ) : ZMod L) = u - (K : ZMod L) := by
      rw [heq]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [← hcast]
    exact (ZMod.isUnit_iff_coprime _ L).mpr hcop_sub
  let f : (ZMod L)ˣ → (ZMod L)ˣ := fun u => (hshift_unit (u : ZMod L) u.isUnit).unit
  let g_inv : (ZMod L)ˣ → (ZMod L)ˣ := fun u => (hshift_sub_unit (u : ZMod L) u.isUnit).unit
  have hf_val : ∀ u : (ZMod L)ˣ, ((f u : (ZMod L)ˣ) : ZMod L) = (u : ZMod L) + (K : ZMod L) :=
    fun u => IsUnit.unit_spec _
  have hbij : Function.Bijective f := by
    refine ⟨fun u1 u2 h => Units.ext (by
      have h1 := congrArg Units.val h
      rw [hf_val, hf_val] at h1
      exact add_right_cancel h1), fun v => ⟨g_inv v, Units.ext (by
      rw [hf_val, IsUnit.unit_spec, sub_add_cancel])⟩⟩
  let ω : ℂ := rationalAdditivePhase q a (K : ZMod q)
  have hω_ne : ω ≠ 1 := by
    have hK_phase : ω = Complex.exp (2 * Real.pi * I * (a : ℂ) * (K : ℂ) / (q : ℂ)) :=
      rationalAdditivePhase_nat q a K
    let r := d / Nat.gcd d q
    have hLr : L = q * r := by
      have hgpos : 0 < Nat.gcd d q := Nat.gcd_pos_of_pos_left q hd
      apply Nat.eq_of_mul_eq_mul_right hgpos
      calc L * Nat.gcd d q = d * q := Nat.lcm_mul_gcd d q
        _ = q * d := mul_comm d q
        _ = q * (r * Nat.gcd d q) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d q)]
        _ = q * r * Nat.gcd d q := by ring
    have hpK_qr : p * K = q * r := hL_eq.symm.trans hLr
    have hnd_r : ¬ p ∣ r := fun hpr => by
      have hpq : p ∣ q := (dvd_mul_left p p).trans hp2q
      have hrd : r ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d q)
      have hpd : p ∣ d := hpr.trans hrd
      have hpg : p ∣ Nat.gcd d q := Nat.dvd_gcd hpd hpq
      have hpp : p * p ∣ d := by
        rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left d q)]
        exact mul_dvd_mul hpr hpg
      exact hp.ne_one (Nat.isUnit_iff.mp (hdsq p hpp))
    have hnd_a : ¬ p ∣ a := fun hpa =>
      hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hpa ((dvd_mul_left p p).trans hp2q))
    have hnd_ar : ¬ p ∣ a * r := fun h => (hp.dvd_mul.mp h).elim hnd_a hnd_r
    have hexp_eq : 2 * (Real.pi : ℂ) * I * (a : ℂ) * (K : ℂ) / (q : ℂ) =
        2 * (Real.pi : ℂ) * I * ((a * r : ℕ) : ℂ) / (p : ℂ) := by
      have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hcast : (p : ℂ) * (K : ℂ) = (q : ℂ) * (r : ℂ) := by exact_mod_cast hpK_qr
      rw [div_eq_div_iff hq0 hp0]
      calc 2 * (Real.pi : ℂ) * I * (a : ℂ) * (K : ℂ) * (p : ℂ)
          = 2 * (Real.pi : ℂ) * I * (a : ℂ) * ((p : ℂ) * (K : ℂ)) := by ring
        _ = 2 * (Real.pi : ℂ) * I * (a : ℂ) * ((q : ℂ) * (r : ℂ)) := by rw [hcast]
        _ = 2 * (Real.pi : ℂ) * I * ((a * r : ℕ) : ℂ) * (q : ℂ) := by push_cast; ring
    rw [hK_phase, hexp_eq]
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have h2pi : (2 : ℂ) * Real.pi * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hdiv : ((a * r : ℕ) : ℂ) / (p : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2pi
      calc 2 * (Real.pi : ℂ) * I * (((a * r : ℕ) : ℂ) / (p : ℂ))
          = 2 * (Real.pi : ℂ) * I * ((a * r : ℕ) : ℂ) / (p : ℂ) := by ring
        _ = (m : ℂ) * (2 * Real.pi * I) := hm
        _ = 2 * (Real.pi : ℂ) * I * (m : ℂ) := by ring
    have hmul : ((a * r : ℕ) : ℂ) = (m : ℂ) * (p : ℂ) := (div_eq_iff hp0).mp hdiv
    have hint : ((a * r : ℕ) : ℤ) = m * (p : ℤ) := by exact_mod_cast hmul
    have hdvdz : (p : ℤ) ∣ ((a * r : ℕ) : ℤ) := ⟨m, by linarith⟩
    exact hnd_ar (Int.natCast_dvd_natCast.mp hdvdz)
  have hstep : ∀ u : (ZMod L)ˣ, g_ap d q a ((f u : (ZMod L)ˣ) : ZMod L) = ω * g_ap d q a (u : ZMod L) := by
    intro u
    rw [hf_val]
    unfold g_ap
    have hcast_d : ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d) ((u : ZMod L) + (K : ZMod L)) =
        ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d) (u : ZMod L) := by
      rw [map_add, map_natCast, (ZMod.natCast_eq_zero_iff K d).mpr hdK, add_zero]
    rw [hcast_d]
    split_ifs with h
    · rw [map_add, map_natCast]
      dsimp only [ω, rationalAdditivePhase]
      rw [mul_add, AddChar.map_add_eq_mul, mul_comm]
    · rw [mul_zero]
  have hinv : (∑ u : (ZMod L)ˣ, g_ap d q a (u : ZMod L)) =
      ω * ∑ u : (ZMod L)ˣ, g_ap d q a (u : ZMod L) := by
    calc (∑ u : (ZMod L)ˣ, g_ap d q a (u : ZMod L))
        = ∑ u : (ZMod L)ˣ, g_ap d q a ((f u : (ZMod L)ˣ) : ZMod L) :=
          (Fintype.sum_bijective f hbij _ _ fun _ => rfl).symm
      _ = ∑ u : (ZMod L)ˣ, ω * g_ap d q a (u : ZMod L) := Finset.sum_congr rfl fun u _ => hstep u
      _ = ω * ∑ u : (ZMod L)ˣ, g_ap d q a (u : ZMod L) := (Finset.mul_sum _ _ _).symm
  have hzero : (ω - 1) * (∑ u : (ZMod L)ˣ, g_ap d q a (u : ZMod L)) = 0 := by linear_combination -hinv
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hω_ne)

private lemma coprime_gcd_div_of_squarefree {d q : ℕ} (hq : 0 < q) (hsq : Squarefree q) :
    (Nat.gcd d q).Coprime (q / Nat.gcd d q) ∧ d.Coprime (q / Nat.gcd d q) ∧
      Nat.lcm d q = d * (q / Nat.gcd d q) := by
  let g := Nat.gcd d q
  let q' := q / g
  have hq_eq : g * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right d q)
  have hcop_gq' : g.Coprime q' := by
    refine Nat.coprime_of_dvd fun p hp hpg hpq' => ?_
    exact hp.ne_one (Nat.isUnit_iff.mp (hsq p (hq_eq ▸ mul_dvd_mul hpg hpq')))
  have hcop_dq' : d.Coprime q' := by
    refine Nat.coprime_of_dvd fun p hp hpd hpq' => ?_
    have hpq : p ∣ q := hpq'.trans (hq_eq ▸ dvd_mul_left q' g)
    have hpg : p ∣ g := Nat.dvd_gcd hpd hpq
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop_gq' hpg hpq')
  have hlcm : Nat.lcm d q = d * q' := by
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right d hq
    apply Nat.eq_of_mul_eq_mul_right hgpos
    calc Nat.lcm d q * g = d * q := Nat.lcm_mul_gcd d q
      _ = d * (g * q') := by rw [hq_eq]
      _ = d * q' * g := by ring
  exact ⟨hcop_gq', hcop_dq', hlcm⟩

private lemma arcAmp_inner_sum_eq_moebius {q g q' a : ℕ} (hg : 0 < g) (hq' : 0 < q')
    (hq_eq : g * q' = q) (hcop : a.Coprime q) [NeZero q] [NeZero q']
    (e_q' : ZMod q)
    (heq1 : ZMod.castHom (hq_eq ▸ dvd_mul_right g q') (ZMod g) e_q' = 0)
    (heq2 : ZMod.castHom (hq_eq ▸ dvd_mul_left q' g) (ZMod q') e_q' = 1) :
    (∑ v : (ZMod q')ˣ, ZMod.stdAddChar ((a : ZMod q) * (((v : ZMod q').val : ZMod q) * e_q'))) =
      ((moebius q' : ℤ) : ℂ) := by
  have hgq : g ∣ q := hq_eq ▸ dvd_mul_right g q'
  have hq'q : q' ∣ q := hq_eq ▸ dvd_mul_left q' g
  have hg_dvd_eq' : g ∣ e_q'.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h2 : ZMod.castHom hgq (ZMod g) ((e_q'.val : ℕ) : ZMod q) = 0 := by
      rw [ZMod.natCast_zmod_val]; exact heq1
    rwa [map_natCast] at h2
  let c : ℕ := e_q'.val / g
  have heq'_val : e_q'.val = g * c := (Nat.mul_div_cancel' hg_dvd_eq').symm
  have hc_cop : c.Coprime q' := by
    have h2 : ((e_q'.val : ℕ) : ZMod q') = 1 := by
      have h3 : ZMod.castHom hq'q (ZMod q') ((e_q'.val : ℕ) : ZMod q) = 1 := by
        rw [ZMod.natCast_zmod_val]; exact heq2
      rwa [map_natCast] at h3
    rw [heq'_val, Nat.cast_mul] at h2
    have huc : IsUnit (c : ZMod q') := isUnit_iff_exists_inv.mpr ⟨(g : ZMod q'), by rwa [mul_comm]⟩
    exact (ZMod.isUnit_iff_coprime c q').mp huc
  have ha_cop_q' : a.Coprime q' := hcop.coprime_dvd_right hq'q
  have hac_cop : (a * c).Coprime q' := ha_cop_q'.mul_left hc_cop
  have hR := congrArg (starRingEnd ℂ) (coprime_ramanujan_eq_moebius hq' hac_cop)
  simp only [map_sum, map_intCast] at hR
  apply Eq.trans _ hR
  refine Finset.sum_bij (fun (v : (ZMod q')ˣ) _ => (v : ZMod q').val) ?_ ?_ ?_ ?_
  · intro v _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
      (ZMod.isUnit_iff_coprime _ _).mp (by simp)⟩
  · intro v1 _ v2 _ h
    apply Units.ext
    simpa using congrArg (fun k : ℕ => (k : ZMod q')) h
  · intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
    exact ⟨ZMod.unitOfCoprime k hk2, Finset.mem_univ _, by simp [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk1)]⟩
  · intro v _
    have hmul_z : (a : ZMod q) * (((v : ZMod q').val : ZMod q) * e_q') =
        (((a * (v : ZMod q').val * e_q'.val : ℕ) : ℤ) : ZMod q) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hmul_z, ZMod.stdAddChar_coe, rationalPhase, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_neg, map_ofNat, map_natCast, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
    have hq'0 : (q' : ℂ) ≠ 0 := by exact_mod_cast hq'.ne'
    rw [heq'_val, ← hq_eq]
    push_cast
    field_simp [hg0, hq'0]

private lemma arcAmp_crt_bijection {d q g q' a : ℕ} (hd2 : d.Coprime 2)
    (hq_eq : g * q' = q) (hcop_gq' : g.Coprime q') (hcop_dq' : d.Coprime q')
    (hL_eq : Nat.lcm d q = d * q') (hg_eq : g = Nat.gcd d q) [NeZero q] [NeZero (Nat.lcm d q)] [NeZero q'] :
    let eQ : ZMod q ≃+* ZMod g × ZMod q' :=
      (ZMod.ringEquivCongr hq_eq.symm).trans (ZMod.chineseRemainder hcop_gq')
    (∑ u : (ZMod (Nat.lcm d q))ˣ, g_ap d q a (u : ZMod (Nat.lcm d q))) =
      ∑ v : (ZMod q')ˣ, rationalAdditivePhase q a (eQ.symm ((-2 : ZMod g), (v : ZMod q'))) := by
  intro eQ
  let L := Nat.lcm d q
  have hgd : g ∣ d := hg_eq ▸ Nat.gcd_dvd_left d q
  have hgq : g ∣ q := hg_eq ▸ Nat.gcd_dvd_right d q
  have hq'q : q' ∣ q := hq_eq ▸ dvd_mul_left q' g
  have hq'L : q' ∣ L := by dsimp only [L]; rw [hL_eq]; exact dvd_mul_left q' d
  let eL : ZMod L ≃+* ZMod d × ZMod q' :=
    (ZMod.ringEquivCongr hL_eq).trans (ZMod.chineseRemainder hcop_dq')
  have heL1 : ∀ u : ZMod L, (eL u).1 = ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d) u := fun u =>
    DFunLike.congr_fun (Subsingleton.elim ((RingHom.fst (ZMod d) (ZMod q')).comp eL.toRingHom)
      (ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d))) u
  have heL2 : ∀ u : ZMod L, (eL u).2 = ZMod.castHom hq'L (ZMod q') u := fun u =>
    DFunLike.congr_fun (Subsingleton.elim ((RingHom.snd (ZMod d) (ZMod q')).comp eL.toRingHom)
      (ZMod.castHom hq'L (ZMod q'))) u
  have heQ1 : ∀ x : ZMod q, (eQ x).1 = ZMod.castHom hgq (ZMod g) x := fun x =>
    DFunLike.congr_fun (Subsingleton.elim ((RingHom.fst (ZMod g) (ZMod q')).comp eQ.toRingHom)
      (ZMod.castHom hgq (ZMod g))) x
  have heQ2 : ∀ x : ZMod q, (eQ x).2 = ZMod.castHom hq'q (ZMod q') x := fun x =>
    DFunLike.congr_fun (Subsingleton.elim ((RingHom.snd (ZMod g) (ZMod q')).comp eQ.toRingHom)
      (ZMod.castHom hq'q (ZMod q'))) x
  have hm2_unit : IsUnit (-2 : ZMod d) :=
    IsUnit.neg ((ZMod.isUnit_iff_coprime 2 d).mpr hd2.symm)
  let embed : (ZMod q')ˣ → (ZMod L)ˣ := fun v =>
    (Units.map eL.symm.toMonoidHom) (MulEquiv.prodUnits.symm (hm2_unit.unit, v))
  have hembed_val : ∀ v : (ZMod q')ˣ, ((embed v : (ZMod L)ˣ) : ZMod L) = eL.symm ((-2 : ZMod d), (v : ZMod q')) :=
    fun _ => rfl
  have hcast_q_embed : ∀ v : (ZMod q')ˣ,
      ZMod.castHom (Nat.dvd_lcm_right d q) (ZMod q) ((embed v : (ZMod L)ˣ) : ZMod L) =
        eQ.symm ((-2 : ZMod g), (v : ZMod q')) := by
    intro v
    apply eQ.injective
    rw [eQ.apply_symm_apply]
    ext
    · rw [heQ1]
      have h1 : (ZMod.castHom hgq (ZMod g)).comp (ZMod.castHom (Nat.dvd_lcm_right d q) (ZMod q)) =
          (ZMod.castHom hgd (ZMod g)).comp (ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d)) :=
        Subsingleton.elim _ _
      have h2 := DFunLike.congr_fun h1 ((embed v : (ZMod L)ˣ) : ZMod L)
      dsimp only [RingHom.comp_apply] at h2
      rw [h2, ← heL1, hembed_val, eL.apply_symm_apply, map_neg, map_ofNat]
    · rw [heQ2]
      have h1 : (ZMod.castHom hq'q (ZMod q')).comp (ZMod.castHom (Nat.dvd_lcm_right d q) (ZMod q)) =
          ZMod.castHom hq'L (ZMod q') := Subsingleton.elim _ _
      have h2 := DFunLike.congr_fun h1 ((embed v : (ZMod L)ˣ) : ZMod L)
      dsimp only [RingHom.comp_apply] at h2
      rw [h2, ← heL2, hembed_val, eL.apply_symm_apply]
  have hsum_filt : (∑ u : (ZMod L)ˣ, g_ap d q a (u : ZMod L)) =
      ∑ u ∈ Finset.univ.filter (fun u : (ZMod L)ˣ => ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d) (u : ZMod L) = (-2 : ZMod d)),
        rationalAdditivePhase q a (ZMod.castHom (Nat.dvd_lcm_right d q) (ZMod q) (u : ZMod L)) := by
    rw [Finset.sum_filter]; rfl
  rw [hsum_filt]
  symm
  refine Finset.sum_nbij embed ?_ ?_ ?_ ?_
  · intro v _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← heL1, hembed_val, eL.apply_symm_apply]
  · intro v1 _ v2 _ h
    have hv := congrArg (fun x : (ZMod L)ˣ => (eL (x : ZMod L)).2) h
    rw [hembed_val, hembed_val, eL.apply_symm_apply, eL.apply_symm_apply] at hv
    exact Units.ext hv
  · intro u hu
    have hcd := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hpair_u : IsUnit (eL (u : ZMod L)) := u.isUnit.map eL.toRingHom
    have hv_u : IsUnit (eL (u : ZMod L)).2 := (Prod.isUnit_iff.mp hpair_u).2
    refine ⟨hv_u.unit, Finset.mem_coe.mpr (Finset.mem_univ _), Units.ext ?_⟩
    apply eL.injective
    rw [hembed_val, eL.apply_symm_apply]
    ext
    · rw [heL1, hcd]
    · exact IsUnit.unit_spec hv_u
  · intro v _; rw [hcast_q_embed]

private lemma arcAmp_eval_from_shift {d q g q' a : ℕ} (hd : 0 < d) (hd2 : d.Coprime 2)
    (hg : 0 < g) (hq' : 0 < q') (hq_eq : g * q' = q)
    (hcop_gq' : g.Coprime q') (hcop_dq' : d.Coprime q')
    (hL_eq : Nat.lcm d q = d * q') (hg_eq : g = Nat.gcd d q) (hcop : a.Coprime q)
    [NeZero q] [NeZero (Nat.lcm d q)] [NeZero q'] :
    let eQ : ZMod q ≃+* ZMod g × ZMod q' :=
      (ZMod.ringEquivCongr hq_eq.symm).trans (ZMod.chineseRemainder hcop_gq')
    let t : ℕ := (eQ.symm (1, 0)).val
    arcAmp d q a =
      ((moebius q' : ℤ) : ℂ) / ((Nat.lcm d q).totient : ℂ) * rationalPhase (2 * t) q a := by
  intro eQ t
  let e_g : ZMod q := eQ.symm (1, 0)
  let e_q' : ZMod q := eQ.symm (0, 1)
  let L := Nat.lcm d q
  have hgq : g ∣ q := hq_eq ▸ dvd_mul_right g q'
  have hq'q : q' ∣ q := hq_eq ▸ dvd_mul_left q' g
  have heQ1 : ∀ x : ZMod q, (eQ x).1 = ZMod.castHom hgq (ZMod g) x := fun x =>
    DFunLike.congr_fun (Subsingleton.elim ((RingHom.fst (ZMod g) (ZMod q')).comp eQ.toRingHom)
      (ZMod.castHom hgq (ZMod g))) x
  have heQ2 : ∀ x : ZMod q, (eQ x).2 = ZMod.castHom hq'q (ZMod q') x := fun x =>
    DFunLike.congr_fun (Subsingleton.elim ((RingHom.snd (ZMod g) (ZMod q')).comp eQ.toRingHom)
      (ZMod.castHom hq'q (ZMod q'))) x
  rw [arcAmp_eq_charCoeff a hd]
  unfold charCoefficient
  have hsimp : (∑ u : (ZMod L)ˣ, g_ap d q a (u : ZMod L) * conj ((1 : DirichletCharacter ℂ L) (u : ZMod L))) =
      ∑ u : (ZMod L)ˣ, g_ap d q a (u : ZMod L) :=
    Finset.sum_congr rfl fun u _ => by rw [MulChar.one_apply u.isUnit, map_one, mul_one]
  rw [hsimp, div_mul_eq_mul_div]
  refine congrArg (· / ((L.totient : ℕ) : ℂ)) ?_
  rw [arcAmp_crt_bijection hd2 hq_eq hcop_gq' hcop_dq' hL_eq hg_eq]
  have hsplit : ∀ v : (ZMod q')ˣ,
      eQ.symm ((-2 : ZMod g), (v : ZMod q')) = (-2 * e_g) + ((v : ZMod q').val : ZMod q) * e_q' := by
    intro v
    apply eQ.injective
    rw [eQ.apply_symm_apply, map_add, map_mul, map_mul, map_neg, map_ofNat, map_natCast,
      eQ.apply_symm_apply, eQ.apply_symm_apply]
    ext <;> simp
  have hfact : (∑ v : (ZMod q')ˣ, rationalAdditivePhase q a (eQ.symm ((-2 : ZMod g), (v : ZMod q')))) =
      ZMod.stdAddChar ((a : ZMod q) * (-2 * e_g)) *
        ∑ v : (ZMod q')ˣ, ZMod.stdAddChar ((a : ZMod q) * (((v : ZMod q').val : ZMod q) * e_q')) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hsplit v, rationalAdditivePhase, mul_add, AddChar.map_add_eq_mul]
  rw [hfact, mul_comm]
  have hphase_eq : ZMod.stdAddChar ((a : ZMod q) * (-2 * e_g)) = rationalPhase (2 * t) q a := by
    let z0 : ℤ := -((2 * t * a : ℕ) : ℤ)
    have hcast_z : (a : ZMod q) * (-2 * e_g) = (z0 : ZMod q) := by
      dsimp only [z0]; push_cast; rw [show ((t : ℕ) : ZMod q) = e_g from ZMod.natCast_zmod_val e_g]; ring
    rw [hcast_z, ZMod.stdAddChar_coe, rationalPhase]
    congr 1; dsimp only [z0]; push_cast; ring
  have heq'1 : ZMod.castHom hgq (ZMod g) e_q' = 0 := by
    have h1 := heQ1 e_q'; rw [eQ.apply_symm_apply] at h1; exact h1.symm
  have heq'2 : ZMod.castHom hq'q (ZMod q') e_q' = 1 := by
    have h1 := heQ2 e_q'; rw [eQ.apply_symm_apply] at h1; exact h1.symm
  rw [hphase_eq, arcAmp_inner_sum_eq_moebius hg hq' hq_eq hcop e_q' heq'1 heq'2]

private lemma arcAmp_exists_shift {d q : ℕ} (hd : 0 < d) (hd2 : d.Coprime 2)
    (hq : 0 < q) (hsq : Squarefree q) :
    ∃ t : ℕ, (∀ p : ℕ, p.Prime → p ∣ q → (p ∣ d → (t : ZMod p) = 1) ∧ (¬ p ∣ d → (t : ZMod p) = 0)) ∧
      ∀ a : ℕ, a.Coprime q →
        arcAmp d q a =
          ((moebius (q / Nat.gcd d q) : ℤ) : ℂ) / ((Nat.lcm d q).totient : ℂ) *
            rationalPhase (2 * t) q a := by
  obtain ⟨hcop_gq', hcop_dq', hL_eq⟩ := coprime_gcd_div_of_squarefree (d := d) hq hsq
  let g := Nat.gcd d q
  let q' := q / g
  have hq_eq : g * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right d q)
  have hq'_pos : 0 < q' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq_eq; omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d hq
  let L := Nat.lcm d q
  have hLpos : 0 < L := Nat.lcm_pos hd hq
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero L := ⟨hLpos.ne'⟩
  have : NeZero q' := ⟨hq'_pos.ne'⟩
  let eQ : ZMod q ≃+* ZMod g × ZMod q' :=
    (ZMod.ringEquivCongr hq_eq.symm).trans (ZMod.chineseRemainder hcop_gq')
  let e_g : ZMod q := eQ.symm (1, 0)
  let t : ℕ := e_g.val
  have heQ1 : ∀ x : ZMod q, (eQ x).1 = ZMod.castHom (Nat.gcd_dvd_right d q) (ZMod g) x := fun x =>
    DFunLike.congr_fun (Subsingleton.elim ((RingHom.fst (ZMod g) (ZMod q')).comp eQ.toRingHom)
      (ZMod.castHom (Nat.gcd_dvd_right d q) (ZMod g))) x
  have hq'q : q' ∣ q := by rw [← hq_eq]; exact dvd_mul_left q' g
  have heQ2 : ∀ x : ZMod q, (eQ x).2 = ZMod.castHom hq'q (ZMod q') x := fun x =>
    DFunLike.congr_fun (Subsingleton.elim ((RingHom.snd (ZMod g) (ZMod q')).comp eQ.toRingHom)
      (ZMod.castHom hq'q (ZMod q'))) x
  refine ⟨t, ?_, fun a hcop => arcAmp_eval_from_shift hd hd2 hg_pos hq'_pos hq_eq hcop_gq' hcop_dq' hL_eq rfl hcop⟩
  intro p hp hpq
  constructor
  · intro hpd
    have hpg : p ∣ g := Nat.dvd_gcd hpd hpq
    have h1 : (t : ZMod g) = 1 := by
      have h2 := heQ1 e_g
      rw [eQ.apply_symm_apply] at h2
      have h3 : ZMod.castHom (Nat.gcd_dvd_right d q) (ZMod g) ((t : ℕ) : ZMod q) = 1 := by
        rw [show ((t : ℕ) : ZMod q) = e_g from ZMod.natCast_zmod_val e_g]; exact h2.symm
      rwa [map_natCast] at h3
    have h4 := congrArg (ZMod.castHom hpg (ZMod p)) h1
    simpa only [map_natCast, map_one] using h4
  · intro hnpd
    have hpg : ¬ p ∣ g := fun h => hnpd (h.trans (Nat.gcd_dvd_left d q))
    have hpq' : p ∣ q' := (hp.dvd_mul.mp (hq_eq.symm ▸ hpq)).resolve_left hpg
    have h1 : (t : ZMod q') = 0 := by
      have h2 := heQ2 e_g
      rw [eQ.apply_symm_apply] at h2
      have h3 : ZMod.castHom hq'q (ZMod q') ((t : ℕ) : ZMod q) = 0 := by
        rw [show ((t : ℕ) : ZMod q) = e_g from ZMod.natCast_zmod_val e_g]; exact h2.symm
      rwa [map_natCast] at h3
    have h4 := congrArg (ZMod.castHom hpq' (ZMod p)) h1
    simpa only [map_natCast, RingHom.map_zero] using h4

private lemma norm_rationalPhase (n q a : ℕ) : ‖rationalPhase n q a‖ = 1 := by
  unfold rationalPhase
  have hre : (-2 * (Real.pi : ℂ) * I * (n : ℂ) * (a : ℂ) / (q : ℂ)).re = 0 := by
    have heq : -2 * (Real.pi : ℂ) * I * (n : ℂ) * (a : ℂ) / (q : ℂ) =
        (((-2 * Real.pi * (n : ℝ) * (a : ℝ) / (q : ℝ)) : ℝ) : ℂ) * I := by push_cast; ring
    rw [heq]; simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma norm_arcAmp_le {d q a : ℕ} (hd : 0 < d) (hdsq : Squarefree d) (hd2 : d.Coprime 2)
    (hq : 0 < q) (hcop : a.Coprime q) :
    ‖arcAmp d q a‖ ≤ 1 / ((Nat.lcm d q).totient : ℝ) := by
  by_cases hsq : Squarefree q
  · obtain ⟨t, _, ht⟩ := arcAmp_exists_shift hd hd2 hq hsq
    rw [ht a hcop, norm_mul, norm_div, Complex.norm_natCast, norm_rationalPhase, mul_one]
    exact div_le_div_of_nonneg_right (norm_moebius_le _) (Nat.cast_nonneg _)
  · rw [arcAmp_eq_zero_of_not_squarefree hd hdsq hq hsq hcop, norm_zero]
    positivity

private lemma norm_arcAmp_le_inv_totient_q {d q a : ℕ} (hd : 0 < d) (hdsq : Squarefree d)
    (hd2 : d.Coprime 2) (hq : 0 < q) (hcop : a.Coprime q) :
    ‖arcAmp d q a‖ ≤ 1 / (q.totient : ℝ) := by
  refine (norm_arcAmp_le hd hdsq hd2 hq hcop).trans ?_
  have hqφ : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hle : (q.totient : ℝ) ≤ ((Nat.lcm d q).totient : ℝ) := by
    exact_mod_cast Nat.totient_dvd_of_dvd (Nat.dvd_lcm_right d q) |>
      Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.lcm_pos hd hq))
  exact div_le_div_of_nonneg_left (by norm_num) hqφ hle

private noncomputable def majorProfile_ap (X : ℝ) (d : ℕ) (i : ℕ × ℕ) (b : ℝ) : ℂ :=
  arcAmp d i.1 i.2 / (((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I)

private lemma majorProfile_ap_continuous {X : ℝ} (hX : 0 < X) (d : ℕ) (i : ℕ × ℕ) :
    Continuous (majorProfile_ap X d i) := by
  unfold majorProfile_ap
  have hd : Continuous (fun b : ℝ => ((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I) := by fun_prop
  have hn : Continuous (fun _ : ℝ => arcAmp d i.1 i.2) := continuous_const
  exact hn.div hd (phase_den_ne hX)

private noncomputable def V_ap (X : ℝ) (P : ℕ) (d : ℕ) : AddCircle (1 : ℝ) → ℂ :=
  arcModel2 X P P (majorProfile_ap X d)

private noncomputable def S_pair (d1 d2 n q : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    arcAmp d1 q a * arcAmp d2 q a * rationalPhase n q a

private lemma fourier_rationalPhase_ap (q a n : ℕ) :
    fourier (-(n : ℤ)) (arcCenter (q, a) : AddCircle (1 : ℝ)) = rationalPhase n q a := by
  rw [fourier_coe_apply, rationalPhase, arcCenter]
  push_cast
  congr 1
  ring

private lemma V_ap_mul_coeff {X : ℝ} (P d1 d2 n : ℕ) (hX : 0 < X) (hsmall : 2 * (P : ℝ) * P < X) :
    fourierCoeff (fun x => V_ap X P d1 x * V_ap X P d2 x) (n : ℤ) =
      ∑ q ∈ Finset.Icc 1 P, S_pair d1 d2 n q * dampedArcIntegral X P q n := by
  unfold V_ap
  rw [arcModel2_mul_coeff X P P (majorProfile_ap X d1) (majorProfile_ap X d2)
    (majorProfile_ap_continuous hX d1) (majorProfile_ap_continuous hX d2)
    hX (Nat.cast_nonneg P) hsmall (n : ℤ), sum_arcIndices]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold S_pair
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fourier_rationalPhase_ap]
  have hint : (∫ t : ℝ in -(arcWidth X P q)..arcWidth X P q,
        fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ)) *
          (majorProfile_ap X d1 (q, a) t * majorProfile_ap X d2 (q, a) t)) =
      (arcAmp d1 q a * arcAmp d2 q a) * dampedArcIntegral X P q n := by
    unfold dampedArcIntegral
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hphase : fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ)) =
        Complex.exp (((-2 * Real.pi * t * n : ℝ) : ℂ) * I) := by
      rw [fourier_coe_apply]; congr 1; push_cast; ring
    rw [hphase, majorProfile_ap, majorProfile_ap]
    set den : ℂ := ((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * I
    field_simp [phase_den_ne hX t]
  rw [hint]
  ring

private lemma S_pair_eq_zero_of_not_squarefree {d1 d2 n q : ℕ} (hd1 : 0 < d1) (hdsq1 : Squarefree d1)
    (hq : 0 < q) (hnsq : ¬ Squarefree q) : S_pair d1 d2 n q = 0 := by
  unfold S_pair
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [arcAmp_eq_zero_of_not_squarefree hd1 hdsq1 hq hnsq (Finset.mem_filter.mp ha).2, zero_mul, zero_mul]

private noncomputable def pairLocalTerm (d1 d2 n p : ℕ) : ℝ :=
  if p ∣ d1 ∧ p ∣ d2 then (if p ∣ n + 4 then (p : ℝ) - 1 else -1)
  else if p ∣ d1 ∨ p ∣ d2 then (if p ∣ n + 2 then -1 else 1 / ((p : ℝ) - 1))
  else localTerm n p

private lemma totient_modulusOf_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (modulusOf S).totient = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [modulusOf]
  | insert p s hp ih =>
    have hP := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    change (∏ q ∈ insert p s, q).totient = _
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul, Nat.totient_prime hP, ← ih hs]
    · rfl
    · refine Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hP (hs q hq)).mpr (fun e => hp (e ▸ hq))

private lemma div_gcd_modulusOf {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {d : ℕ} (hd : 0 < d) :
    modulusOf S / d.gcd (modulusOf S) = modulusOf (S.filter (fun p => ¬ p ∣ d)) := by
  let q := modulusOf S
  have hq : 0 < q := Finset.prod_pos fun p hp => (hS p hp).pos
  have hq_pf : q.primeFactors = S := Nat.primeFactors_prod hS
  have hq_sq : Squarefree q := by
    have h := Nat.squarefree_prod_primeFactors q
    rwa [hq_pf] at h
  let g := d.gcd q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hd
  have hg_sq : Squarefree g := hq_sq.squarefree_of_dvd (Nat.gcd_dvd_right d q)
  have hg_pf : g.primeFactors = S.filter (fun p => p ∣ d) := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, hg_pos.ne', ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hpg⟩
      have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_right d q)
      have hpS : p ∈ S := hq_pf ▸ Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩
      exact ⟨hpS, hpg.trans (Nat.gcd_dvd_left d q)⟩
    · rintro ⟨hpS, hpd⟩
      exact ⟨hS p hpS, Nat.dvd_gcd hpd (Finset.dvd_prod_of_mem id hpS)⟩
  have hg_eq : g = modulusOf (S.filter (fun p => p ∣ d)) := by
    have h := Nat.prod_primeFactors_of_squarefree hg_sq
    rw [hg_pf] at h
    exact h.symm
  have hsplit : q = modulusOf (S.filter (fun p => p ∣ d)) * modulusOf (S.filter (fun p => ¬ p ∣ d)) := by
    unfold q modulusOf
    exact (Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ d) id).symm
  change q / g = _
  rw [hsplit, hg_eq]
  exact Nat.mul_div_cancel_left _ (by rw [← hg_eq]; exact hg_pos)

private lemma S_pair_eq_of_squarefree {d1 d2 n : ℕ} (hd1 : 0 < d1) (hd1_2 : d1.Coprime 2)
    (hd2 : 0 < d2) (hd2_2 : d2.Coprime 2) {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    S_pair d1 d2 n (modulusOf S) =
      ((1 / ((d1.totient : ℝ) * (d2.totient : ℝ)) * ∏ p ∈ S, pairLocalTerm d1 d2 n p : ℝ) : ℂ) := by
  let q := modulusOf S
  have hq : 0 < q := Finset.prod_pos fun p hp => (hS p hp).pos
  have hq_pf : q.primeFactors = S := Nat.primeFactors_prod hS
  have hq_sq : Squarefree q := by
    have h := Nat.squarefree_prod_primeFactors q
    rwa [hq_pf] at h
  obtain ⟨t1, ht1_mod, ht1_amp⟩ := arcAmp_exists_shift hd1 hd1_2 hq hq_sq
  obtain ⟨t2, ht2_mod, ht2_amp⟩ := arcAmp_exists_shift hd2 hd2_2 hq hq_sq
  let q1' := q / d1.gcd q
  let q2' := q / d2.gcd q
  have hsum_eq : S_pair d1 d2 n q =
      (((moebius q1' : ℤ) : ℂ) / ((Nat.lcm d1 q).totient : ℂ)) *
      (((moebius q2' : ℤ) : ℂ) / ((Nat.lcm d2 q).totient : ℂ)) *
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), rationalPhase (n + 2 * t1 + 2 * t2) q a := by
    unfold S_pair
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hcop := (Finset.mem_filter.mp ha).2
    rw [ht1_amp a hcop, ht2_amp a hcop]
    have hph : rationalPhase (2 * t1) q a * rationalPhase (2 * t2) q a * rationalPhase n q a =
        rationalPhase (n + 2 * t1 + 2 * t2) q a := by
      unfold rationalPhase
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc (((moebius q1' : ℤ) : ℂ) / ((Nat.lcm d1 q).totient : ℂ) * rationalPhase (2 * t1) q a) *
          (((moebius q2' : ℤ) : ℂ) / ((Nat.lcm d2 q).totient : ℂ) * rationalPhase (2 * t2) q a) *
          rationalPhase n q a
        = (((moebius q1' : ℤ) : ℂ) / ((Nat.lcm d1 q).totient : ℂ)) *
          (((moebius q2' : ℤ) : ℂ) / ((Nat.lcm d2 q).totient : ℂ)) *
          (rationalPhase (2 * t1) q a * rationalPhase (2 * t2) q a * rationalPhase n q a) := by ring
      _ = _ := by rw [hph]
  rw [hsum_eq]
  have hram : (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), rationalPhase (n + 2 * t1 + 2 * t2) q a) =
      ∏ p ∈ S, ((if p ∣ n + 2 * t1 + 2 * t2 then (p : ℂ) else 0) - 1) :=
    squarefree_ramanujan_sum S hS (n + 2 * t1 + 2 * t2)
  rw [hram]
  have hfac_d : ∀ (d : ℕ), 0 < d →
      (((moebius (q / d.gcd q) : ℤ) : ℂ) / ((Nat.lcm d q).totient : ℂ)) =
        (1 / (d.totient : ℂ)) * ∏ p ∈ S, (if p ∣ d then (1 : ℂ) else (-1 : ℂ) / ((p : ℂ) - 1)) := by
    intro d hd
    let S' := S.filter (fun p => ¬ p ∣ d)
    have hq'_eq : q / d.gcd q = modulusOf S' := div_gcd_modulusOf hS hd
    have hS'_p : ∀ p ∈ S', Nat.Prime p := fun p hp => hS p (Finset.mem_filter.mp hp).1
    have hq'_pf : (modulusOf S').primeFactors = S' := Nat.primeFactors_prod hS'_p
    have hq'_sq : Squarefree (modulusOf S') := by
      have h := Nat.squarefree_prod_primeFactors (modulusOf S')
      rwa [hq'_pf] at h
    have hq'_pos : 0 < modulusOf S' := Finset.prod_pos fun p hp => (hS'_p p hp).pos
    have hmu : ((moebius (q / d.gcd q) : ℤ) : ℂ) = ∏ p ∈ S, if p ∣ d then (1 : ℂ) else (-1 : ℂ) := by
      rw [hq'_eq, ArithmeticFunction.moebius_apply_of_squarefree hq'_sq]
      have hcard : S'.card = ArithmeticFunction.cardFactors (modulusOf S') := by
        calc S'.card = (modulusOf S').primeFactors.card := by rw [hq'_pf]
          _ = ArithmeticFunction.cardDistinctFactors (modulusOf S') := rfl
          _ = ArithmeticFunction.cardFactors (modulusOf S') :=
              (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hq'_pos.ne').mpr hq'_sq
      push_cast
      rw [← hcard, ← Finset.prod_const]
      have hfilt : (∏ p ∈ S, if p ∣ d then (1 : ℂ) else (-1 : ℂ)) = ∏ p ∈ S', (-1 : ℂ) := by
        rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ d)
          (fun p => if p ∣ d then (1 : ℂ) else (-1 : ℂ))]
        have h1 : (∏ p ∈ S.filter (fun p => p ∣ d), if p ∣ d then (1 : ℂ) else (-1 : ℂ)) = 1 :=
          Finset.prod_eq_one fun p hp => by simp [(Finset.mem_filter.mp hp).2]
        have h2 : (∏ p ∈ S', if p ∣ d then (1 : ℂ) else (-1 : ℂ)) = ∏ p ∈ S', (-1 : ℂ) :=
          Finset.prod_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
        rw [h1, one_mul]; exact h2
      exact hfilt.symm
    have hphi : ((Nat.lcm d q).totient : ℂ) =
        (d.totient : ℂ) * ∏ p ∈ S, if p ∣ d then (1 : ℂ) else ((p : ℂ) - 1) := by
      obtain ⟨_, hcop_dq', hL_eq⟩ := coprime_gcd_div_of_squarefree (d := d) hq hq_sq
      rw [hL_eq, Nat.totient_mul hcop_dq', hq'_eq, totient_modulusOf_primes hS'_p, Nat.cast_mul, Nat.cast_prod]
      congr 1
      have hfilt : (∏ p ∈ S, if p ∣ d then (1 : ℂ) else ((p : ℂ) - 1)) = ∏ p ∈ S', ((p : ℂ) - 1) := by
        rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ d)
          (fun p => if p ∣ d then (1 : ℂ) else ((p : ℂ) - 1))]
        have h1 : (∏ p ∈ S.filter (fun p => p ∣ d), if p ∣ d then (1 : ℂ) else ((p : ℂ) - 1)) = 1 :=
          Finset.prod_eq_one fun p hp => by simp [(Finset.mem_filter.mp hp).2]
        have h2 : (∏ p ∈ S', if p ∣ d then (1 : ℂ) else ((p : ℂ) - 1)) = ∏ p ∈ S', ((p : ℂ) - 1) :=
          Finset.prod_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
        rw [h1, one_mul]; exact h2
      rw [hfilt]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (hS'_p p hp).one_le, Nat.cast_one]
    rw [hmu, hphi]
    have hdiv_prod : (∏ p ∈ S, if p ∣ d then (1 : ℂ) else (-1 : ℂ)) /
        (∏ p ∈ S, if p ∣ d then (1 : ℂ) else ((p : ℂ) - 1)) =
        ∏ p ∈ S, if p ∣ d then (1 : ℂ) else (-1 : ℂ) / ((p : ℂ) - 1) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p _ => by split_ifs <;> simp
    rw [← hdiv_prod]; ring
  rw [hfac_d d1 hd1, hfac_d d2 hd2]
  have hcombine :
      ((1 / (d1.totient : ℂ)) * ∏ p ∈ S, if p ∣ d1 then (1 : ℂ) else (-1 : ℂ) / ((p : ℂ) - 1)) *
      ((1 / (d2.totient : ℂ)) * ∏ p ∈ S, if p ∣ d2 then (1 : ℂ) else (-1 : ℂ) / ((p : ℂ) - 1)) *
      (∏ p ∈ S, ((if p ∣ n + 2 * t1 + 2 * t2 then (p : ℂ) else 0) - 1)) =
      (1 / ((d1.totient : ℂ) * (d2.totient : ℂ))) *
        ∏ p ∈ S, ((if p ∣ d1 then (1 : ℂ) else (-1 : ℂ) / ((p : ℂ) - 1)) *
          (if p ∣ d2 then (1 : ℂ) else (-1 : ℂ) / ((p : ℂ) - 1)) *
          ((if p ∣ n + 2 * t1 + 2 * t2 then (p : ℂ) else 0) - 1)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
  rw [hcombine]
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hP := hS p hp
  have hpq : p ∣ q := Finset.dvd_prod_of_mem id hp
  have hp1_ne : ((p : ℂ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hP.two_le
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre; linarith
  have hmod1 := ht1_mod p hP hpq
  have hmod2 := ht2_mod p hP hpq
  have hdvd_iff : ∀ (c : ℕ), (t1 : ZMod p) + (t2 : ZMod p) = (c : ZMod p) →
      (p ∣ n + 2 * t1 + 2 * t2 ↔ p ∣ n + 2 * c) := by
    intro c hc
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    push_cast
    have heq : (n : ZMod p) + 2 * (t1 : ZMod p) + 2 * (t2 : ZMod p) = (n : ZMod p) + 2 * (c : ZMod p) := by
      linear_combination 2 * hc
    rw [heq]
  unfold pairLocalTerm
  by_cases h1 : p ∣ d1 <;> by_cases h2 : p ∣ d2
  · have hc : (t1 : ZMod p) + (t2 : ZMod p) = ((2 : ℕ) : ZMod p) := by
      rw [hmod1.1 h1, hmod2.1 h2]; norm_num
    have hiff := hdvd_iff 2 hc
    simp only [h1, h2, and_self, ite_true, one_mul]
    rw [if_congr hiff rfl rfl]
    by_cases h4 : p ∣ n + 4 <;> simp [h4]
  · have hc : (t1 : ZMod p) + (t2 : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [hmod1.1 h1, hmod2.2 h2]; norm_num
    have hiff := hdvd_iff 1 hc
    simp only [h1, h2, and_false, ite_false, true_or, ite_true, one_mul]
    rw [if_congr (by simpa using hiff : p ∣ n + 2 * t1 + 2 * t2 ↔ p ∣ n + 2) rfl rfl]
    by_cases h2d : p ∣ n + 2
    · simp only [h2d, ite_true, Complex.ofReal_neg, Complex.ofReal_one]
      field_simp [hp1_ne]
    · simp only [h2d, ite_false, zero_sub, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_sub, Complex.ofReal_natCast]
      ring
  · have hc : (t1 : ZMod p) + (t2 : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [hmod1.2 h1, hmod2.1 h2]; norm_num
    have hiff := hdvd_iff 1 hc
    simp only [h1, h2, false_and, ite_false, false_or, ite_true, mul_one]
    rw [if_congr (by simpa using hiff : p ∣ n + 2 * t1 + 2 * t2 ↔ p ∣ n + 2) rfl rfl]
    by_cases h2d : p ∣ n + 2
    · simp only [h2d, ite_true, Complex.ofReal_neg, Complex.ofReal_one]
      field_simp [hp1_ne]
    · simp only [h2d, ite_false, zero_sub, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_sub, Complex.ofReal_natCast]
      ring
  · have hc : (t1 : ZMod p) + (t2 : ZMod p) = ((0 : ℕ) : ZMod p) := by
      rw [hmod1.2 h1, hmod2.2 h2]; norm_num
    have hiff := hdvd_iff 0 hc
    simp only [h1, h2, and_false, or_self, ite_false]
    rw [if_congr (by simpa using hiff : p ∣ n + 2 * t1 + 2 * t2 ↔ p ∣ n) rfl rfl]
    unfold localTerm
    by_cases hn : p ∣ n
    · simp only [hn, ite_true, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_natCast]
      field_simp [hp1_ne]
    · simp only [hn, ite_false, zero_sub, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_natCast]
      field_simp [hp1_ne]

private lemma pair_euler_product_eq_hJoint {P d1 d2 n : ℕ}
    (hd1_sq : Squarefree d1) (hd2_sq : Squarefree d2)
    (hd1_p : ∀ p ∈ d1.primeFactors, 5 ≤ p ∧ p ≤ P)
    (hd2_p : ∀ p ∈ d2.primeFactors, 5 ≤ p ∧ p ≤ P) :
    (1 / ((d1.totient : ℝ) * (d2.totient : ℝ))) *
        ∏ p ∈ primesThrough P, (1 + pairLocalTerm d1 d2 n p) =
      (∏ p ∈ primesThrough P, (1 + localTerm n p)) * hJoint n d1 d2 := by
  have hd1_pos : 0 < d1 := Nat.pos_of_ne_zero hd1_sq.ne_zero
  have hd2_pos : 0 < d2 := Nat.pos_of_ne_zero hd2_sq.ne_zero
  have hd1_sub : d1.primeFactors ⊆ primesThrough P := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hd1_p p hp).2), Nat.prime_of_mem_primeFactors hp⟩
  have hd2_sub : d2.primeFactors ⊆ primesThrough P := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hd2_p p hp).2), Nat.prime_of_mem_primeFactors hp⟩
  have hphi_prod : ∀ (d : ℕ), Squarefree d → d.primeFactors ⊆ primesThrough P →
      (d.totient : ℝ) = ∏ p ∈ primesThrough P, if p ∣ d then ((p : ℝ) - 1) else 1 := by
    intro d hdsq hdsub
    have hdpos : 0 < d := Nat.pos_of_ne_zero hdsq.ne_zero
    have heq : d = modulusOf d.primeFactors := (Nat.prod_primeFactors_of_squarefree hdsq).symm
    have h1 : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
      conv_lhs => rw [heq]
      rw [totient_modulusOf_primes (fun p hp => Nat.prime_of_mem_primeFactors hp), Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    rw [h1, ← Finset.prod_sdiff hdsub]
    have h2 : (∏ p ∈ primesThrough P \ d.primeFactors, if p ∣ d then ((p : ℝ) - 1) else 1) = 1 :=
      Finset.prod_eq_one fun p hp => by
        have hmem := Finset.mem_sdiff.mp hp
        have hnd : ¬ p ∣ d := fun h => hmem.2 (Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hmem.1).2, h, hdpos.ne'⟩)
        simp [hnd]
    have h3 : (∏ p ∈ d.primeFactors, if p ∣ d then ((p : ℝ) - 1) else 1) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) :=
      Finset.prod_congr rfl fun p hp => by simp [Nat.dvd_of_mem_primeFactors hp]
    rw [h2, one_mul, h3]
  have hhJoint_prod : hJoint n d1 d2 =
      ∏ p ∈ primesThrough P, (if p ∣ d1 ∧ p ∣ d2 then w12 n p else if p ∣ d1 ∨ p ∣ d2 then w1 n p else 1) := by
    unfold hJoint hJointSet
    let s1 := d1.primeFactors
    let s2 := d2.primeFactors
    have hu : (s1 \ s2) ∪ (s2 \ s1) ∪ (s1 ∩ s2) ⊆ primesThrough P :=
      Finset.union_subset (Finset.union_subset (Finset.sdiff_subset.trans hd1_sub) (Finset.sdiff_subset.trans hd2_sub))
        (Finset.inter_subset_left.trans hd1_sub)
    rw [← Finset.prod_sdiff hu]
    have hmem_iff1 : ∀ p ∈ primesThrough P, p ∣ d1 ↔ p ∈ s1 := fun p hp =>
      ⟨fun h => Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp).2, h, hd1_pos.ne'⟩, Nat.dvd_of_mem_primeFactors⟩
    have hmem_iff2 : ∀ p ∈ primesThrough P, p ∣ d2 ↔ p ∈ s2 := fun p hp =>
      ⟨fun h => Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp).2, h, hd2_pos.ne'⟩, Nat.dvd_of_mem_primeFactors⟩
    have hout : (∏ p ∈ primesThrough P \ ((s1 \ s2) ∪ (s2 \ s1) ∪ (s1 ∩ s2)),
        (if p ∣ d1 ∧ p ∣ d2 then w12 n p else if p ∣ d1 ∨ p ∣ d2 then w1 n p else 1)) = 1 :=
      Finset.prod_eq_one fun p hp => by
        have hm := Finset.mem_sdiff.mp hp
        have h1 : ¬ p ∈ s1 := fun h => by
          by_cases h2 : p ∈ s2
          · exact hm.2 (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, h2⟩))
          · exact hm.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, h2⟩)))
        have h2 : ¬ p ∈ s2 := fun h => by
          exact hm.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, h1⟩)))
        simp [(hmem_iff1 p hm.1).not.mpr h1, (hmem_iff2 p hm.1).not.mpr h2]
    rw [hout, one_mul]
    have hd_a : Disjoint (s1 \ s2) (s2 \ s1) := Finset.disjoint_left.mpr fun p h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hd_b : Disjoint ((s1 \ s2) ∪ (s2 \ s1)) (s1 ∩ s2) := Finset.disjoint_left.mpr fun p h1 h2 => by
      rcases Finset.mem_union.mp h1 with h | h
      · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h2).2
      · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h2).1
    rw [Finset.prod_union hd_b, Finset.prod_union hd_a]
    have hp1 : (∏ p ∈ s1 \ s2, (if p ∣ d1 ∧ p ∣ d2 then w12 n p else if p ∣ d1 ∨ p ∣ d2 then w1 n p else 1)) =
        ∏ p ∈ s1 \ s2, w1 n p := Finset.prod_congr rfl fun p hp => by
      have hm := Finset.mem_sdiff.mp hp
      have hpP := hd1_sub hm.1
      simp [(hmem_iff1 p hpP).mpr hm.1, (hmem_iff2 p hpP).not.mpr hm.2]
    have hp2 : (∏ p ∈ s2 \ s1, (if p ∣ d1 ∧ p ∣ d2 then w12 n p else if p ∣ d1 ∨ p ∣ d2 then w1 n p else 1)) =
        ∏ p ∈ s2 \ s1, w1 n p := Finset.prod_congr rfl fun p hp => by
      have hm := Finset.mem_sdiff.mp hp
      have hpP := hd2_sub hm.1
      simp [(hmem_iff1 p hpP).not.mpr hm.2, (hmem_iff2 p hpP).mpr hm.1]
    have hp3 : (∏ p ∈ s1 ∩ s2, (if p ∣ d1 ∧ p ∣ d2 then w12 n p else if p ∣ d1 ∨ p ∣ d2 then w1 n p else 1)) =
        ∏ p ∈ s1 ∩ s2, w12 n p := Finset.prod_congr rfl fun p hp => by
      have hm := Finset.mem_inter.mp hp
      have hpP := hd1_sub hm.1
      simp [(hmem_iff1 p hpP).mpr hm.1, (hmem_iff2 p hpP).mpr hm.2]
    rw [hp1, hp2, hp3]
  rw [hphi_prod d1 hd1_sq hd1_sub, hphi_prod d2 hd2_sq hd2_sub, hhJoint_prod,
    ← Finset.prod_mul_distrib, one_div_mul_eq_div, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hP := (Finset.mem_filter.mp hp).2
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hP.two_le
  unfold pairLocalTerm
  by_cases h1 : p ∣ d1 <;> by_cases h2 : p ∣ d2
  · have hp5 : 5 ≤ p := (hd1_p p (Nat.mem_primeFactors.mpr ⟨hP, h1, hd1_pos.ne'⟩)).1
    have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    simp only [h1, h2, and_self, ite_true]
    unfold w12 w1 localTerm
    by_cases h4 : p ∣ n + 4
    · have hnd2 : ¬ p ∣ n + 2 := fun h => by
        have : p ∣ 2 := by simpa [show n + 4 - (n + 2) = 2 by omega] using Nat.dvd_sub h4 h
        have := Nat.le_of_dvd (by norm_num) this; omega
      have hnd0 : ¬ p ∣ n := fun h => by
        have : p ∣ 4 := by simpa [show n + 4 - n = 4 by omega] using Nat.dvd_sub h4 h
        have := Nat.le_of_dvd (by norm_num) this; omega
      simp only [h4, hnd2, hnd0, ite_true, ite_false]
      field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith), (show (p : ℝ) - 2 ≠ 0 by linarith)]; ring
    · simp [h4]
  · have hp5 : 5 ≤ p := (hd1_p p (Nat.mem_primeFactors.mpr ⟨hP, h1, hd1_pos.ne'⟩)).1
    have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    simp only [h1, h2, and_false, ite_false, true_or, ite_true, mul_one]
    unfold w1 localTerm
    by_cases h2d : p ∣ n + 2
    · simp [h2d]
    · by_cases h0 : p ∣ n
      · simp only [h2d, h0, ite_false, ite_true]
        field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]
      · simp only [h2d, h0, ite_false]
        field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith), (show (p : ℝ) - 2 ≠ 0 by linarith)]; ring
  · have hp5 : 5 ≤ p := (hd2_p p (Nat.mem_primeFactors.mpr ⟨hP, h2, hd2_pos.ne'⟩)).1
    have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    simp only [h1, h2, false_and, ite_false, false_or, ite_true, one_mul]
    unfold w1 localTerm
    by_cases h2d : p ∣ n + 2
    · simp [h2d]
    · by_cases h0 : p ∣ n
      · simp only [h2d, h0, ite_false, ite_true]
        field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]
      · simp only [h2d, h0, ite_false]
        field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith), (show (p : ℝ) - 2 ≠ 0 by linarith)]; ring
  · simp [h1, h2]

private lemma pow_card_primeFactors_le (C_b ε : ℝ) (hCb : 1 ≤ C_b) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 1 ≤ m → C_b ^ m.primeFactors.card ≤ K * (m : ℝ) ^ ε := by
  let B : ℕ := ⌈C_b ^ (1 / ε)⌉₊
  refine ⟨C_b ^ (B + 1), by positivity, fun m hm => ?_⟩
  let S1 := m.primeFactors.filter (fun p => p ≤ B)
  let S2 := m.primeFactors.filter (fun p => ¬ p ≤ B)
  have hcard : m.primeFactors.card = S1.card + S2.card := (Finset.card_filter_add_card_filter_not _).symm
  rw [hcard, pow_add]
  have hS1_le : S1.card ≤ B + 1 := by
    have hsub : S1 ⊆ Finset.range (B + 1) := fun p hp =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
    simpa using Finset.card_le_card hsub
  have h1 : C_b ^ S1.card ≤ C_b ^ (B + 1) := pow_le_pow_right₀ hCb hS1_le
  have h2 : C_b ^ S2.card ≤ (m : ℝ) ^ ε := by
    rw [← Finset.prod_const]
    have hstep : (∏ _p ∈ S2, C_b) ≤ ∏ p ∈ S2, (p : ℝ) ^ ε := by
      refine Finset.prod_le_prod₀ (fun _ _ => by linarith) fun p hp => ?_
      have hgt : B < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hB_le : C_b ^ (1 / ε) ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hgt.le)
      have hpow := Real.rpow_le_rpow (by positivity) hB_le hε.le
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hε.ne', Real.rpow_one] at hpow
      exact hpow
    refine hstep.trans ?_
    have hprod_rpow : ∀ U : Finset ℕ, (∏ p ∈ U, (p : ℝ) ^ ε) = (∏ p ∈ U, (p : ℝ)) ^ ε := by
      intro U; induction U using Finset.induction_on with
      | empty => simp
      | insert a U ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
          Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
    rw [hprod_rpow]
    have hprod_le : (∏ p ∈ S2, (p : ℝ)) ≤ (m : ℝ) := by
      have hdvd : (∏ p ∈ S2, p) ∣ m :=
        (Finset.prod_dvd_prod_of_subset S2 m.primeFactors id (Finset.filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd m)
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hm hdvd
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hprod_le hε.le
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

private noncomputable def pairLocalTriple (P5z : Finset ℕ) (n p : ℕ) : ℝ :=
  ∑ a1 : Bool, ∑ a2 : Bool, ∑ b : Bool,
    if (a1 && decide (p ∉ P5z)) || (a2 && decide (p ∉ P5z)) then 0
    else
      (if a1 then 1 / ((p : ℝ) - 1) else 1) *
      (if a2 then 1 / ((p : ℝ) - 1) else 1) *
      (if b then Real.sqrt (p : ℝ) *
        (if a1 && a2 then (if p ∣ n + 4 then (p : ℝ) - 1 else 1)
         else if a1 || a2 then (if p ∣ n + 2 then 1 else 1 / ((p : ℝ) - 1))
         else |localTerm n p|)
       else 1)

private lemma pairLocalTriple_nonneg (P5z : Finset ℕ) (n p : ℕ) (hp : 2 ≤ p) :
    0 ≤ pairLocalTriple P5z n p := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  unfold pairLocalTriple
  refine Finset.sum_nonneg fun a1 _ => Finset.sum_nonneg fun a2 _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs <;> positivity

private lemma pairLocalTriple_bound (P5z : Finset ℕ) (hP5z : ∀ p ∈ P5z, 5 ≤ p) (n p : ℕ) (hp : Nat.Prime p) :
    pairLocalTriple P5z n p ≤
      if p < 5 then 3
      else if p ∣ n * (n + 2) * (n + 4) then 6
      else 1 + 9 / (p : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  by_cases hlt5 : p < 5
  · rw [ite_eq_left hlt5]
    have hnot : p ∉ P5z := fun h => by have := hP5z p h; omega
    have heval : pairLocalTriple P5z n p = Real.sqrt (p : ℝ) * |localTerm n p| + 1 := by
      unfold pairLocalTriple
      simp [hnot]
    rw [heval]
    have hloc_le : |localTerm n p| ≤ 1 / ((p : ℝ) - 1) := by
      unfold localTerm
      by_cases h : p ∣ n
      · rw [ite_eq_left h, abs_of_pos (by positivity)]
      · rw [ite_eq_right h, neg_div, abs_neg, abs_of_pos (by positivity)]
        exact div_le_div_of_nonneg_left (by norm_num) hp1 (by nlinarith)
    have hsq_le : Real.sqrt (p : ℝ) ≤ 2 := by
      have hp4 : (p : ℝ) ≤ 4 := by exact_mod_cast (show p ≤ 4 by omega)
      calc Real.sqrt (p : ℝ) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hp4
        _ = 2 := by norm_num
    have hmul : Real.sqrt (p : ℝ) * |localTerm n p| ≤ 2 := by
      calc Real.sqrt (p : ℝ) * |localTerm n p| ≤ 2 * (1 / ((p : ℝ) - 1)) :=
            mul_le_mul hsq_le hloc_le (abs_nonneg _) (by norm_num)
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hp1).mpr (by linarith)) (by norm_num)
        _ = 2 := by ring
    linarith only [hmul]
  · rw [ite_eq_right hlt5]
    have hp5 : 5 ≤ p := by omega
    have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    set r : ℝ := 1 / ((p : ℝ) - 1)
    set s : ℝ := Real.sqrt (p : ℝ)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_le : r ≤ 1 / 4 := by dsimp [r]; rw [div_le_div_iff₀ hp1 (by norm_num)]; linarith
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_le : s ≤ (p : ℝ) - 1 := by
      rw [← Real.sqrt_sq hp1.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hsr_le : s * r ≤ 1 := by dsimp [r]; rw [mul_one_div, div_le_one hp1]; exact hs_le
    have hsr2_le : s * r ^ 2 ≤ r := by nlinarith only [hsr_le, hr_pos]
    have hr2_le : r ^ 2 ≤ r := by nlinarith only [hr_pos, hr_le]
    have hdrop : pairLocalTriple P5z n p ≤
        ∑ a1 : Bool, ∑ a2 : Bool, ∑ b : Bool,
          (if a1 then r else 1) * (if a2 then r else 1) *
          (if b then s *
            (if a1 && a2 then (if p ∣ n + 4 then (p : ℝ) - 1 else 1)
             else if a1 || a2 then (if p ∣ n + 2 then 1 else r)
             else |localTerm n p|)
           else 1) := by
      unfold pairLocalTriple
      refine Finset.sum_le_sum fun a1 _ => Finset.sum_le_sum fun a2 _ => Finset.sum_le_sum fun b _ => ?_
      by_cases hcond : ((a1 && decide (p ∉ P5z)) || (a2 && decide (p ∉ P5z))) = true
      · rw [ite_eq_left hcond]; split_ifs <;> positivity
      · rw [ite_eq_right hcond]
    apply hdrop.trans
    have hsum8 : (∑ a1 : Bool, ∑ a2 : Bool, ∑ b : Bool,
          (if a1 then r else 1) * (if a2 then r else 1) *
          (if b then s *
            (if a1 && a2 then (if p ∣ n + 4 then (p : ℝ) - 1 else 1)
             else if a1 || a2 then (if p ∣ n + 2 then 1 else r)
             else |localTerm n p|)
           else 1)) =
        r * r * (s * (if p ∣ n + 4 then (p : ℝ) - 1 else 1)) + r * r +
        2 * (r * (s * (if p ∣ n + 2 then 1 else r)) + r) +
        (s * |localTerm n p| + 1) := by
      simp; ring
    rw [hsum8]
    by_cases hdiv : p ∣ n * (n + 2) * (n + 4)
    · rw [ite_eq_left hdiv]
      have hloc_le : |localTerm n p| ≤ r := by
        unfold localTerm
        by_cases h : p ∣ n
        · rw [ite_eq_left h, abs_of_pos hr_pos]
        · rw [ite_eq_right h, neg_div, abs_neg, abs_of_pos (by positivity)]
          have : 1 / ((p : ℝ) - 1) ^ 2 = r ^ 2 := by dsimp [r]; field_simp [hp1.ne']
          rw [this]; exact hr2_le
      have h4_le : (if p ∣ n + 4 then (p : ℝ) - 1 else 1) ≤ (p : ℝ) - 1 := by split_ifs <;> linarith
      have h2_le : (if p ∣ n + 2 then (1 : ℝ) else r) ≤ 1 := by split_ifs <;> linarith
      have h_tt : r * r * (s * (if p ∣ n + 4 then (p : ℝ) - 1 else 1)) ≤ s * r := by
        have h1 : r * r * (s * (if p ∣ n + 4 then (p : ℝ) - 1 else 1)) ≤ r * r * (s * ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4_le hs_pos.le) (by positivity)
        have h2 : r * r * (s * ((p : ℝ) - 1)) = s * r := by dsimp [r]; field_simp [hp1.ne']
        linarith only [h1, h2]
      have h_tf : r * (s * (if p ∣ n + 2 then (1 : ℝ) else r)) ≤ s * r := by
        have h1 : r * (s * (if p ∣ n + 2 then (1 : ℝ) else r)) ≤ r * (s * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2_le hs_pos.le) hr_pos.le
        linarith only [h1]
      have h_ff : s * |localTerm n p| ≤ s * r := mul_le_mul_of_nonneg_left hloc_le hs_pos.le
      nlinarith only [h_tt, h_tf, h_ff, hsr_le, hr_le, hr2_le, hr_pos]
    · rw [ite_eq_right hdiv]
      have hnd0 : ¬ p ∣ n := fun h => hdiv (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
      have hnd2 : ¬ p ∣ n + 2 := fun h => hdiv (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
      have hnd4 : ¬ p ∣ n + 4 := fun h => hdiv (dvd_mul_of_dvd_right h _)
      have hloc_eq : |localTerm n p| = r ^ 2 := by
        unfold localTerm
        rw [ite_eq_right hnd0, neg_div, abs_neg, abs_of_pos (by positivity)]
        dsimp [r]; field_simp [hp1.ne']
      simp only [hnd4, hnd2, ite_false, hloc_eq, mul_one]
      have h7r : 7 * r ≤ 9 / (p : ℝ) := by
        dsimp [r]; rw [mul_one_div, div_le_div_iff₀ hp1 (by linarith)]; linarith
      nlinarith only [hsr2_le, hr2_le, h7r, hr_pos]

private lemma pair_triple_euler_bound :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ (P z n : ℕ), 2 ≤ P → z ≤ P → 1 ≤ n →
      let P5z := (primesUpTo z).filter (fun p => 5 ≤ p)
      (∑ s1 ∈ P5z.powerset, ∑ s2 ∈ P5z.powerset, ∑ S ∈ (primesThrough P).powerset,
        (Real.sqrt (modulusOf S) / (((modulusOf s1).totient : ℝ) * ((modulusOf s2).totient : ℝ))) *
          |∏ p ∈ S, pairLocalTerm (modulusOf s1) (modulusOf s2) n p|) ≤
        C_tail * (Real.log (P : ℝ)) ^ 9 * ((n * (n + 2) * (n + 4) : ℕ) : ℝ) ^ (1 / 64 : ℝ) := by
  obtain ⟨Cm, hCm, hMert⟩ := mertensSecond
  obtain ⟨Kpf, hKpf, hpf⟩ := pow_card_primeFactors_le 6 (1 / 64 : ℝ) (by norm_num) (by norm_num)
  let C_mert : ℝ := Real.exp (9 * (mertensSecondConstant + Cm / Real.log 2))
  refine ⟨9 * Kpf * C_mert, by positivity, fun P z n hP2 hzP hn1 => ?_⟩
  intro P5z
  have hP5z_sub : P5z ⊆ primesThrough P := fun p hp => by
    have hm := mem_primesUpTo.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hm.2.trans hzP)), hm.1⟩
  have hP5z_5 : ∀ p ∈ P5z, 5 ≤ p := fun p hp => (Finset.mem_filter.mp hp).2
  have hPT_p : ∀ p ∈ primesThrough P, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  -- Rewrite triple sum as ∏ p ∈ primesThrough P, pairLocalTriple P5z n p
  have hexpand :
      (∑ s1 ∈ P5z.powerset, ∑ s2 ∈ P5z.powerset, ∑ S ∈ (primesThrough P).powerset,
        (Real.sqrt (modulusOf S) / (((modulusOf s1).totient : ℝ) * ((modulusOf s2).totient : ℝ))) *
          |∏ p ∈ S, pairLocalTerm (modulusOf s1) (modulusOf s2) n p|) =
      ∏ p ∈ primesThrough P, pairLocalTriple P5z n p := by
    let PT := primesThrough P
    let f : (p : PT) → Bool × Bool × Bool → ℝ := fun p t =>
      if (t.1 && decide (p.1 ∉ P5z)) || (t.2.1 && decide (p.1 ∉ P5z)) then 0
      else
        (if t.1 then 1 / ((p.1 : ℝ) - 1) else 1) *
        (if t.2.1 then 1 / ((p.1 : ℝ) - 1) else 1) *
        (if t.2.2 then Real.sqrt (p.1 : ℝ) *
          (if t.1 && t.2.1 then (if p.1 ∣ n + 4 then (p.1 : ℝ) - 1 else 1)
           else if t.1 || t.2.1 then (if p.1 ∣ n + 2 then 1 else 1 / ((p.1 : ℝ) - 1))
           else |localTerm n p.1|)
         else 1)
    have hprod_eq : (∏ p ∈ PT, pairLocalTriple P5z n p) = ∑ ω : (p : PT) → Bool × Bool × Bool, ∏ p : PT, f p (ω p) := by
      rw [← Finset.prod_coe_sort PT (pairLocalTriple P5z n), ← Fintype.prod_sum f]
      refine Finset.prod_congr rfl fun p _ => ?_
      unfold pairLocalTriple; simp only [Fintype.sum_prod_type, f]
    rw [hprod_eq]
    let valid : ((p : PT) → Bool × Bool × Bool) → Prop :=
      fun ω => ∀ p : PT, ((ω p).1 = true → p.1 ∈ P5z) ∧ ((ω p).2.1 = true → p.1 ∈ P5z)
    have hfilt : (∑ ω : (p : PT) → Bool × Bool × Bool, ∏ p : PT, f p (ω p)) =
        ∑ ω ∈ Finset.univ.filter valid, ∏ p : PT, f p (ω p) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ω _ hnv => ?_
      have hnv' : ¬ valid ω := fun h => hnv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      unfold valid at hnv'; push Not at hnv'
      obtain ⟨p, hp_bad⟩ := hnv'
      refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
      dsimp only [f]
      by_cases h1 : (ω p).1 = true ∧ p.1 ∉ P5z
      · simp [h1.1, h1.2]
      · have h2 : (ω p).2.1 = true ∧ p.1 ∉ P5z := hp_bad fun h => by
          by_contra hnot; exact h1 ⟨h, hnot⟩
        simp [h2.1, h2.2]
    rw [hfilt, ← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_nbij
      (fun (x : (Finset ℕ × Finset ℕ) × Finset ℕ) (p : PT) =>
        (decide (p.1 ∈ x.1.1), decide (p.1 ∈ x.1.2), decide (p.1 ∈ x.2))) ?_ ?_ ?_ ?_
    · intro x hx
      have hx1 := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).1).1
      have hx2 := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p => ⟨fun h => hx1 (of_decide_eq_true h), fun h => hx2 (of_decide_eq_true h)⟩⟩
    · intro x hx y hy heq
      have hx' := Finset.mem_product.mp (Finset.mem_coe.mp hx)
      have hx12 := Finset.mem_product.mp hx'.1
      have hy' := Finset.mem_product.mp (Finset.mem_coe.mp hy)
      have hy12 := Finset.mem_product.mp hy'.1
      have h1 : x.1.1 = y.1.1 := by
        ext p; constructor <;> intro hp
        · have hpPT := hP5z_sub ((Finset.mem_powerset.mp hx12.1) hp)
          have h := congrArg (fun g => (g ⟨p, hpPT⟩).1) heq
          simpa [hp] using h.symm
        · have hpPT := hP5z_sub ((Finset.mem_powerset.mp hy12.1) hp)
          have h := congrArg (fun g => (g ⟨p, hpPT⟩).1) heq
          simpa [hp] using h
      have h2 : x.1.2 = y.1.2 := by
        ext p; constructor <;> intro hp
        · have hpPT := hP5z_sub ((Finset.mem_powerset.mp hx12.2) hp)
          have h := congrArg (fun g => (g ⟨p, hpPT⟩).2.1) heq
          simpa [hp] using h.symm
        · have hpPT := hP5z_sub ((Finset.mem_powerset.mp hy12.2) hp)
          have h := congrArg (fun g => (g ⟨p, hpPT⟩).2.1) heq
          simpa [hp] using h
      have h3 : x.2 = y.2 := by
        ext p; constructor <;> intro hp
        · have hpPT := (Finset.mem_powerset.mp hx'.2) hp
          have h := congrArg (fun g => (g ⟨p, hpPT⟩).2.2) heq
          simpa [hp] using h.symm
        · have hpPT := (Finset.mem_powerset.mp hy'.2) hp
          have h := congrArg (fun g => (g ⟨p, hpPT⟩).2.2) heq
          simpa [hp] using h
      exact Prod.ext (Prod.ext h1 h2) h3
    · intro ω hω
      have hval := (Finset.mem_filter.mp (Finset.mem_coe.mp hω)).2
      let s1 := PT.filter (fun p => if h : p ∈ PT then (ω ⟨p, h⟩).1 else false)
      let s2 := PT.filter (fun p => if h : p ∈ PT then (ω ⟨p, h⟩).2.1 else false)
      let S := PT.filter (fun p => if h : p ∈ PT then (ω ⟨p, h⟩).2.2 else false)
      refine ⟨((s1, s2), S), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩), ?_⟩
      · exact Finset.mem_powerset.mpr fun p hp => by
          have hm := Finset.mem_filter.mp hp
          exact (hval ⟨p, hm.1⟩).1 (by simpa [hm.1] using hm.2)
      · exact Finset.mem_powerset.mpr fun p hp => by
          have hm := Finset.mem_filter.mp hp
          exact (hval ⟨p, hm.1⟩).2 (by simpa [hm.1] using hm.2)
      · exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      · funext p
        ext <;> simp [s1, s2, S, p.2]
    · intro ⟨⟨s1, s2⟩, S⟩ hx
      have hx' := Finset.mem_product.mp hx
      have hx12 := Finset.mem_product.mp hx'.1
      have hs1_sub : s1 ⊆ P5z := Finset.mem_powerset.mp hx12.1
      have hs2_sub : s2 ⊆ P5z := Finset.mem_powerset.mp hx12.2
      have hS_sub : S ⊆ PT := Finset.mem_powerset.mp hx'.2
      have hs1_p : ∀ p ∈ s1, Nat.Prime p := fun p hp => hPT_p p (hP5z_sub (hs1_sub hp))
      have hs2_p : ∀ p ∈ s2, Nat.Prime p := fun p hp => hPT_p p (hP5z_sub (hs2_sub hp))
      have hS_p : ∀ p ∈ S, Nat.Prime p := fun p hp => hPT_p p (hS_sub hp)
      have hinv_phi : ∀ (s : Finset ℕ), s ⊆ P5z →
          1 / ((modulusOf s).totient : ℝ) = ∏ p : PT, if p.1 ∈ s then 1 / ((p.1 : ℝ) - 1) else 1 := by
        intro s hs
        have hsp : ∀ p ∈ s, Nat.Prime p := fun p hp => hPT_p p (hP5z_sub (hs hp))
        rw [totient_modulusOf_primes hsp, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib,
          Finset.prod_coe_sort PT (fun p => if p ∈ s then 1 / ((p : ℝ) - 1) else 1),
          ← Finset.prod_sdiff (hs.trans hP5z_sub)]
        have hout : (∏ p ∈ PT \ s, if p ∈ s then 1 / ((p : ℝ) - 1) else 1) = 1 :=
          Finset.prod_eq_one fun p hp => by simp [(Finset.mem_sdiff.mp hp).2]
        rw [hout, one_mul]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [ite_eq_left hp, one_div, Nat.cast_sub (hsp p hp).one_le, Nat.cast_one]
      have hsqrt_prod : Real.sqrt (modulusOf S) * |∏ p ∈ S, pairLocalTerm (modulusOf s1) (modulusOf s2) n p| =
          ∏ p : PT, if p.1 ∈ S then Real.sqrt (p.1 : ℝ) * |pairLocalTerm (modulusOf s1) (modulusOf s2) n p.1| else 1 := by
        have hsq_gen : ∀ U : Finset ℕ, Real.sqrt (modulusOf U) = ∏ p ∈ U, Real.sqrt (p : ℝ) := by
          intro U; unfold modulusOf
          induction U using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a), ih]
        have hsq : Real.sqrt (modulusOf S) = ∏ p ∈ S, Real.sqrt (p : ℝ) := hsq_gen S
        rw [hsq, Finset.abs_prod, ← Finset.prod_mul_distrib,
          Finset.prod_coe_sort PT (fun p => if p ∈ S then Real.sqrt (p : ℝ) * |pairLocalTerm (modulusOf s1) (modulusOf s2) n p| else 1),
          ← Finset.prod_sdiff hS_sub]
        have hout : (∏ p ∈ PT \ S, if p ∈ S then Real.sqrt (p : ℝ) * |pairLocalTerm (modulusOf s1) (modulusOf s2) n p| else 1) = 1 :=
          Finset.prod_eq_one fun p hp => by simp [(Finset.mem_sdiff.mp hp).2]
        rw [hout, one_mul]
        exact Finset.prod_congr rfl fun p hp => by simp [hp]
      have hrew : (Real.sqrt (modulusOf S) / (((modulusOf s1).totient : ℝ) * ((modulusOf s2).totient : ℝ))) *
            |∏ p ∈ S, pairLocalTerm (modulusOf s1) (modulusOf s2) n p| =
          (1 / ((modulusOf s1).totient : ℝ)) * (1 / ((modulusOf s2).totient : ℝ)) *
            (Real.sqrt (modulusOf S) * |∏ p ∈ S, pairLocalTerm (modulusOf s1) (modulusOf s2) n p|) := by ring
      rw [hrew, hinv_phi s1 hs1_sub, hinv_phi s2 hs2_sub, hsqrt_prod,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      dsimp only [f]
      have h1_ok : ¬ (decide (p.1 ∈ s1) && decide (p.1 ∉ P5z)) = true := by
        by_cases h : p.1 ∈ s1 <;> simp [h, fun hh => hs1_sub hh]
      have h2_ok : ¬ (decide (p.1 ∈ s2) && decide (p.1 ∉ P5z)) = true := by
        by_cases h : p.1 ∈ s2 <;> simp [h, fun hh => hs2_sub hh]
      have hor_ok : ((decide (p.1 ∈ s1) && decide (p.1 ∉ P5z)) || (decide (p.1 ∈ s2) && decide (p.1 ∉ P5z))) = false := by
        cases h1 : (decide (p.1 ∈ s1) && decide (p.1 ∉ P5z)) <;>
        cases h2 : (decide (p.1 ∈ s2) && decide (p.1 ∉ P5z)) <;> simp_all
      simp only [hor_ok, Bool.false_eq_true, ite_false]
      have hdvd1 : p.1 ∣ modulusOf s1 ↔ p.1 ∈ s1 := by
        have hpf1 := Nat.primeFactors_prod hs1_p
        have hpos1 : 0 < modulusOf s1 := Finset.prod_pos fun q hq => (hs1_p q hq).pos
        exact ⟨fun h => hpf1 ▸ Nat.mem_primeFactors.mpr ⟨hPT_p p.1 p.2, h, hpos1.ne'⟩, Finset.dvd_prod_of_mem id⟩
      have hdvd2 : p.1 ∣ modulusOf s2 ↔ p.1 ∈ s2 := by
        have hpf2 := Nat.primeFactors_prod hs2_p
        have hpos2 : 0 < modulusOf s2 := Finset.prod_pos fun q hq => (hs2_p q hq).pos
        exact ⟨fun h => hpf2 ▸ Nat.mem_primeFactors.mpr ⟨hPT_p p.1 p.2, h, hpos2.ne'⟩, Finset.dvd_prod_of_mem id⟩
      have hp2R : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (hPT_p p.1 p.2).two_le
      have hp1R : (0 : ℝ) < (p.1 : ℝ) - 1 := by linarith
      have hplt_abs : |pairLocalTerm (modulusOf s1) (modulusOf s2) n p.1| =
          if decide (p.1 ∈ s1) && decide (p.1 ∈ s2) then (if p.1 ∣ n + 4 then (p.1 : ℝ) - 1 else 1)
          else if decide (p.1 ∈ s1) || decide (p.1 ∈ s2) then (if p.1 ∣ n + 2 then 1 else 1 / ((p.1 : ℝ) - 1))
          else |localTerm n p.1| := by
        unfold pairLocalTerm
        simp only [hdvd1, hdvd2]
        by_cases h1 : p.1 ∈ s1 <;> by_cases h2 : p.1 ∈ s2
        · simp only [h1, h2, and_self, ite_true, decide_true, Bool.and_self]
          by_cases h4 : p.1 ∣ n + 4
          · simp [h4, abs_of_pos hp1R]
          · simp [h4]
        · simp only [h1, h2, and_false, ite_false, true_or, ite_true, decide_true, decide_false, Bool.and_false, Bool.true_or]
          by_cases h2d : p.1 ∣ n + 2
          · simp [h2d]
          · simp [h2d]; exact (hPT_p p.1 p.2).one_le
        · simp only [h1, h2, false_and, ite_false, false_or, ite_true, decide_false, decide_true, Bool.false_and, Bool.false_or]
          by_cases h2d : p.1 ∣ n + 2
          · simp [h2d]
          · simp [h2d]; exact (hPT_p p.1 p.2).one_le
        · simp [h1, h2]
      rw [hplt_abs]
      by_cases h1 : p.1 ∈ s1 <;> by_cases h2 : p.1 ∈ s2 <;> by_cases h3 : p.1 ∈ S <;> simp [h1, h2, h3]
  rw [hexpand]
  -- Bound the product over primesThrough P
  let m : ℕ := n * (n + 2) * (n + 4)
  have hm1 : 1 ≤ m := Nat.mul_pos (Nat.mul_pos hn1 (by omega)) (by omega)
  have hprod_le : (∏ p ∈ primesThrough P, pairLocalTriple P5z n p) ≤
      ∏ p ∈ primesThrough P, (if p < 5 then (3 : ℝ) else if p ∣ m then 6 else 1 + 9 / (p : ℝ)) :=
    Finset.prod_le_prod₀ (fun p hp => pairLocalTriple_nonneg P5z n p (hPT_p p hp).two_le)
      (fun p hp => pairLocalTriple_bound P5z hP5z_5 n p (hPT_p p hp))
  apply hprod_le.trans
  let A1 := (primesThrough P).filter (fun p => p < 5)
  let A2 := ((primesThrough P).filter (fun p => ¬ p < 5)).filter (fun p => p ∣ m)
  let A3 := ((primesThrough P).filter (fun p => ¬ p < 5)).filter (fun p => ¬ p ∣ m)
  have hsplit1 := (Finset.prod_filter_mul_prod_filter_not (primesThrough P) (fun p => p < 5)
    (fun p => if p < 5 then (3 : ℝ) else if p ∣ m then 6 else 1 + 9 / (p : ℝ))).symm
  have hsplit2 := (Finset.prod_filter_mul_prod_filter_not ((primesThrough P).filter (fun p => ¬ p < 5))
    (fun p => p ∣ m) (fun p => if p < 5 then (3 : ℝ) else if p ∣ m then 6 else 1 + 9 / (p : ℝ))).symm
  rw [hsplit1, hsplit2]
  have hA1 : (∏ p ∈ A1, (if p < 5 then (3 : ℝ) else if p ∣ m then 6 else 1 + 9 / (p : ℝ))) ≤ 9 := by
    have heq : (∏ p ∈ A1, (if p < 5 then (3 : ℝ) else if p ∣ m then 6 else 1 + 9 / (p : ℝ))) = (3 : ℝ) ^ A1.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
    rw [heq]
    have hsub : A1 ⊆ {2, 3} := fun p hp => by
      have hp' := Finset.mem_filter.mp hp
      have hpr := hPT_p p hp'.1
      have : p = 2 ∨ p = 3 := by
        have := hpr.two_le
        have h4 : p ≠ 4 := fun h => by subst h; norm_num at hpr
        omega
      simp [this]
    have hcard : A1.card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
    exact (pow_le_pow_right₀ (by norm_num) hcard).trans (by norm_num)
  have hA2 : (∏ p ∈ A2, (if p < 5 then (3 : ℝ) else if p ∣ m then 6 else 1 + 9 / (p : ℝ))) ≤
      Kpf * (m : ℝ) ^ (1 / 64 : ℝ) := by
    have heq : (∏ p ∈ A2, (if p < 5 then (3 : ℝ) else if p ∣ m then 6 else 1 + 9 / (p : ℝ))) = (6 : ℝ) ^ A2.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun p hp => by
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_filter.mp h1.1
        simp [h2.2, h1.2]
    rw [heq]
    have hsub : A2 ⊆ m.primeFactors := fun p hp => by
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_filter.mp h1.1
      exact Nat.mem_primeFactors.mpr ⟨hPT_p p h2.1, h1.2, by omega⟩
    exact (pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hsub)).trans (hpf m hm1)
  have hA3 : (∏ p ∈ A3, (if p < 5 then (3 : ℝ) else if p ∣ m then 6 else 1 + 9 / (p : ℝ))) ≤
      C_mert * (Real.log (P : ℝ)) ^ 9 := by
    have heq : (∏ p ∈ A3, (if p < 5 then (3 : ℝ) else if p ∣ m then 6 else 1 + 9 / (p : ℝ))) =
        ∏ p ∈ A3, (1 + 9 / (p : ℝ)) :=
      Finset.prod_congr rfl fun p hp => by
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_filter.mp h1.1
        simp [h2.2, h1.2]
    rw [heq]
    have hexp : (∏ p ∈ A3, (1 + 9 / (p : ℝ))) ≤ Real.exp (9 * primeReciprocalSum P) := by
      calc (∏ p ∈ A3, (1 + 9 / (p : ℝ)))
          ≤ ∏ p ∈ A3, Real.exp (9 / (p : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
              linarith only [Real.add_one_le_exp (9 / (p : ℝ))]
        _ = Real.exp (∑ p ∈ A3, 9 / (p : ℝ)) := (Real.exp_sum ..).symm
        _ ≤ Real.exp (9 * primeReciprocalSum P) := by
            apply Real.exp_le_exp.mpr
            unfold primeReciprocalSum
            rw [Finset.mul_sum]
            have hsub : A3 ⊆ primesUpTo P := fun p hp => by
              have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
              have h2 := Finset.mem_filter.mp h1.1
              exact mem_primesUpTo.mpr ⟨h2.2, Nat.lt_succ_iff.mp (Finset.mem_range.mp h2.1)⟩
            have h1 : (∑ p ∈ A3, 9 / (p : ℝ)) = ∑ p ∈ A3, 9 * (1 / (p : ℝ)) :=
              Finset.sum_congr rfl fun p _ => by ring
            rw [h1]
            exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 9 * (1 / (p : ℝ))) hsub
              fun _ _ _ => by positivity
    apply hexp.trans
    have hPR : (2 : ℝ) ≤ P := by exact_mod_cast hP2
    have hlogP : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmert_P := (abs_le.mp (hMert (P : ℝ) hPR)).2
    rw [Nat.floor_natCast] at hmert_P
    have hCm_le : Cm / Real.log (P : ℝ) ≤ Cm / Real.log 2 :=
      div_le_div_of_nonneg_left hCm.le hlog2 (Real.log_le_log (by norm_num) hPR)
    have hsum_le : primeReciprocalSum P ≤ Real.log (Real.log (P : ℝ)) + (mertensSecondConstant + Cm / Real.log 2) := by
      linarith only [hmert_P, hCm_le]
    calc Real.exp (9 * primeReciprocalSum P)
        ≤ Real.exp (9 * (Real.log (Real.log (P : ℝ)) + (mertensSecondConstant + Cm / Real.log 2))) :=
          Real.exp_le_exp.mpr (by linarith only [hsum_le])
      _ = Real.exp (9 * Real.log (Real.log (P : ℝ))) * C_mert := by
          dsimp [C_mert]; rw [← Real.exp_add]; congr 1; ring
      _ = C_mert * (Real.log (P : ℝ)) ^ 9 := by
          rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hlogP]; ring
  have h1_nn : 0 ≤ ∏ p ∈ A1, (if p < 5 then (3 : ℝ) else if p ∣ m then 6 else 1 + 9 / (p : ℝ)) :=
    Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity
  have h2_nn : 0 ≤ ∏ p ∈ A2, (if p < 5 then (3 : ℝ) else if p ∣ m then 6 else 1 + 9 / (p : ℝ)) :=
    Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity
  have h3_nn : 0 ≤ ∏ p ∈ A3, (if p < 5 then (3 : ℝ) else if p ∣ m then 6 else 1 + 9 / (p : ℝ)) :=
    Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity
  calc _ ≤ 9 * ((Kpf * (m : ℝ) ^ (1 / 64 : ℝ)) * (C_mert * (Real.log (P : ℝ)) ^ 9)) :=
        mul_le_mul hA1 (mul_le_mul hA2 hA3 h3_nn (by positivity)) (mul_nonneg h2_nn h3_nn) (by norm_num)
    _ = 9 * Kpf * C_mert * (Real.log (P : ℝ)) ^ 9 * (m : ℝ) ^ (1 / 64 : ℝ) := by ring

private noncomputable def V_comb (X : ℝ) (P D : ℕ) (lam : ℕ → ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ d ∈ Finset.Icc 1 D, (lam d : ℂ) * V_ap X P d x

private lemma V_comb_measurable {X : ℝ} (hX : 0 < X) (P D : ℕ) (lam : ℕ → ℝ) :
    Measurable (V_comb X P D lam) := by
  have : V_comb X P D lam = fun x => ∑ d ∈ Finset.Icc 1 D, (lam d : ℂ) * V_ap X P d x := rfl
  rw [this]
  exact Finset.measurable_fun_sum _ fun d _ =>
    measurable_const.mul (arcModel2_measurable X P P _ (majorProfile_ap_continuous hX d))

private lemma V_comb_memLp {X : ℝ} (hX : 0 < X) (P D : ℕ) (lam : ℕ → ℝ) (p : ENNReal) :
    MemLp (V_comb X P D lam) p haarAddCircle :=
  memLp_finsetSum (Finset.Icc 1 D) (f := fun d x => (lam d : ℂ) * V_ap X P d x) fun d _ =>
    (arcModel2_memLp X P P (majorProfile_ap X d) (majorProfile_ap_continuous hX d) p).const_mul (lam d : ℂ)

private lemma major_comb_coeff_approx {C_tail : ℝ}
    (htail : ∀ (P z n : ℕ), 2 ≤ P → z ≤ P → 1 ≤ n →
      let P5z := (primesUpTo z).filter (fun p => 5 ≤ p)
      (∑ s1 ∈ P5z.powerset, ∑ s2 ∈ P5z.powerset, ∑ S ∈ (primesThrough P).powerset,
        (Real.sqrt (modulusOf S) / (((modulusOf s1).totient : ℝ) * ((modulusOf s2).totient : ℝ))) *
          |∏ p ∈ S, pairLocalTerm (modulusOf s1) (modulusOf s2) n p|) ≤
        C_tail * (Real.log (P : ℝ)) ^ 9 * ((n * (n + 2) * (n + 4) : ℕ) : ℝ) ^ (1 / 64 : ℝ))
    {X : ℝ} (hX : 0 < X) {P z D n : ℕ} (hP2 : 2 ≤ P) (hzP : z ≤ P) (hn1 : 1 ≤ n)
    (hsmall : 2 * (P : ℝ) * P < X)
    {lam1 lam2 : ℕ → ℝ} {K1 K2 : ℝ} (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hlam1_bd : ∀ d, |lam1 d| ≤ K1) (hlam2_bd : ∀ d, |lam2 d| ≤ K2)
    (hlam1_sup : ∀ d, lam1 d ≠ 0 → 1 ≤ d ∧ d ≤ D ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, 5 ≤ p ∧ p ≤ z)
    (hlam2_sup : ∀ d, lam2 d ≠ 0 → 1 ≤ d ∧ d ≤ D ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, 5 ≤ p ∧ p ≤ z) :
    ‖fourierCoeff (fun x => V_comb X P D lam1 x * V_comb X P D lam2 x) (n : ℤ) -
      (((n : ℝ) * Real.exp (-(n : ℝ) / X) * (∏ p ∈ primesThrough P, (1 + localTerm n p)) *
        ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, lam1 d1 * lam2 d2 * hJoint n d1 d2 : ℝ) : ℂ)‖ ≤
      K1 * K2 * ((2 * X + (n : ℝ) * Real.exp (-(n : ℝ) / X)) / Real.sqrt (P : ℝ)) *
        (C_tail * (Real.log (P : ℝ)) ^ 9 * ((n * (n + 2) * (n + 4) : ℕ) : ℝ) ^ (1 / 64 : ℝ)) := by
  let P5z := (primesUpTo z).filter (fun p => 5 ≤ p)
  have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hPs : 0 < Real.sqrt (P : ℝ) := Real.sqrt_pos.mpr hPr
  let v : ℂ := (((n : ℝ) * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ)
  -- Expand fourierCoeff (V_comb lam1 * V_comb lam2)
  have hfc : fourierCoeff (fun x => V_comb X P D lam1 x * V_comb X P D lam2 x) (n : ℤ) =
      ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D,
        (lam1 d1 * lam2 d2 : ℂ) * fourierCoeff (fun x => V_ap X P d1 x * V_ap X P d2 x) (n : ℤ) := by
    have hfun : (fun x => V_comb X P D lam1 x * V_comb X P D lam2 x) =
        ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D,
          fun x => (lam1 d1 * lam2 d2 : ℂ) * (V_ap X P d1 x * V_ap X P d2 x) := by
      funext x
      simp only [V_comb, Finset.sum_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d2 _ => by ring
    have hint : ∀ d1 d2 : ℕ, Integrable (fun x => (lam1 d1 * lam2 d2 : ℂ) * (V_ap X P d1 x * V_ap X P d2 x)) haarAddCircle := by
      intro d1 d2
      have h1 := arcModel2_memLp X P P (majorProfile_ap X d1) (majorProfile_ap_continuous hX d1) 2
      have h2 := arcModel2_memLp X P P (majorProfile_ap X d2) (majorProfile_ap_continuous hX d2) 2
      exact (memLp_one_iff_integrable.mp (h1.fun_mul h2)).const_mul _
    have hint_sum : ∀ (s : Finset ℕ) (g : ℕ → AddCircle (1 : ℝ) → ℂ),
        (∀ d ∈ s, Integrable (g d) haarAddCircle) → Integrable (∑ d ∈ s, g d) haarAddCircle := by
      intro s g hg
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a t)).add (ih fun d hd => hg d (Finset.mem_insert_of_mem hd))
    rw [hfun, fourierCoeff.sum _ _ (fun d1 _ => hint_sum (Finset.Icc 1 D) _ (fun d2 _ => hint d1 d2)), Finset.sum_apply]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [fourierCoeff.sum _ _ (fun d2 _ => hint d1 d2), Finset.sum_apply]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    simp only [fourierCoeff, smul_eq_mul, mul_left_comm (fourier (-(n : ℤ)) _), integral_const_mul]
  rw [hfc]
  -- For each active (d1, d2), bound the difference between its major-arc coeff and full Euler product
  let diffPair : ℕ → ℕ → ℂ := fun d1 d2 =>
    fourierCoeff (fun x => V_ap X P d1 x * V_ap X P d2 x) (n : ℤ) -
      v * (((∏ p ∈ primesThrough P, (1 + localTerm n p)) * hJoint n d1 d2 : ℝ) : ℂ)
  have hsub_eq :
      (∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D,
        (lam1 d1 * lam2 d2 : ℂ) * fourierCoeff (fun x => V_ap X P d1 x * V_ap X P d2 x) (n : ℤ)) -
      (((n : ℝ) * Real.exp (-(n : ℝ) / X) * (∏ p ∈ primesThrough P, (1 + localTerm n p)) *
        ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, lam1 d1 * lam2 d2 * hJoint n d1 d2 : ℝ) : ℂ) =
      ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, (lam1 d1 * lam2 d2 : ℂ) * diffPair d1 d2 := by
    have hmain : (((n : ℝ) * Real.exp (-(n : ℝ) / X) * (∏ p ∈ primesThrough P, (1 + localTerm n p)) *
          ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, lam1 d1 * lam2 d2 * hJoint n d1 d2 : ℝ) : ℂ) =
        ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D,
          (lam1 d1 * lam2 d2 : ℂ) * (v * (((∏ p ∈ primesThrough P, (1 + localTerm n p)) * hJoint n d1 d2 : ℝ) : ℂ)) := by
      dsimp only [v]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d2 _ => by ring
    rw [hmain, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d2 _ => by dsimp only [diffPair]; ring
  rw [hsub_eq]
  have hpair_bd : ∀ d1 d2 : ℕ, lam1 d1 ≠ 0 → lam2 d2 ≠ 0 →
      ‖diffPair d1 d2‖ ≤ ((2 * X + (n : ℝ) * Real.exp (-(n : ℝ) / X)) / Real.sqrt (P : ℝ)) *
        ∑ S ∈ (primesThrough P).powerset,
          (Real.sqrt (modulusOf S) / ((d1.totient : ℝ) * (d2.totient : ℝ))) *
            |∏ p ∈ S, pairLocalTerm d1 d2 n p| := by
    intro d1 d2 hne1 hne2
    obtain ⟨hd1_1, _, hd1_sq, hd1_p⟩ := hlam1_sup d1 hne1
    obtain ⟨hd2_1, _, hd2_sq, hd2_p⟩ := hlam2_sup d2 hne2
    have hd1_2 : d1.Coprime 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h => by
      have := (hd1_p 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, by omega⟩)).1; omega) |>.symm
    have hd2_2 : d2.Coprime 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h => by
      have := (hd2_p 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, by omega⟩)).1; omega) |>.symm
    have hcoeff_S : fourierCoeff (fun x => V_ap X P d1 x * V_ap X P d2 x) (n : ℤ) =
        ∑ S ∈ (primesThrough P).powerset,
          if modulusOf S ≤ P then
            ((1 / ((d1.totient : ℝ) * (d2.totient : ℝ)) * ∏ p ∈ S, pairLocalTerm d1 d2 n p : ℝ) : ℂ) *
              dampedArcIntegral X P (modulusOf S) n
          else 0 := by
      rw [V_ap_mul_coeff P d1 d2 n hX hsmall]
      let T := (Finset.Icc 1 P).filter Squarefree
      let U := (primesThrough P).powerset.filter (fun S => modulusOf S ≤ P)
      have hU_p : ∀ S ∈ U, ∀ p ∈ S, Nat.Prime p := fun S hS p hp =>
        (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hp)).2
      have hU_pf : ∀ S ∈ U, (modulusOf S).primeFactors = S := fun S hS => Nat.primeFactors_prod (hU_p S hS)
      have heqTU : T = U.image modulusOf := by
        ext q; constructor
        · intro h
          obtain ⟨hi, hsq⟩ := Finset.mem_filter.mp h
          obtain ⟨_, hqu⟩ := Finset.mem_Icc.mp hi
          have hm : modulusOf q.primeFactors = q := Nat.prod_primeFactors_of_squarefree hsq
          refine Finset.mem_image.mpr ⟨q.primeFactors, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, by rwa [hm]⟩, hm⟩
          intro p hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hqu)),
            Nat.prime_of_mem_primeFactors hp⟩
        · intro h
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h
          have hsqp := Nat.squarefree_prod_primeFactors (modulusOf S)
          rw [hU_pf S hS] at hsqp
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (hU_p S hS p hp).pos,
            (Finset.mem_filter.mp hS).2⟩, hsqp⟩
      have hinj : Set.InjOn modulusOf (U : Set (Finset ℕ)) := fun S hS S' hS' he =>
        (hU_pf S hS).symm.trans ((congrArg Nat.primeFactors he).trans (hU_pf S' hS'))
      calc (∑ q ∈ Finset.Icc 1 P, S_pair d1 d2 n q * dampedArcIntegral X P q n)
          = ∑ q ∈ T, S_pair d1 d2 n q * dampedArcIntegral X P q n := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnq => ?_
            have hnsq : ¬ Squarefree q := fun h => hnq (Finset.mem_filter.mpr ⟨hq, h⟩)
            rw [S_pair_eq_zero_of_not_squarefree hd1_1 hd1_sq (Finset.mem_Icc.mp hq).1 hnsq, zero_mul]
        _ = ∑ S ∈ U, S_pair d1 d2 n (modulusOf S) * dampedArcIntegral X P (modulusOf S) n := by
            rw [heqTU, Finset.sum_image hinj]
        _ = ∑ S ∈ U, ((1 / ((d1.totient : ℝ) * (d2.totient : ℝ)) * ∏ p ∈ S, pairLocalTerm d1 d2 n p : ℝ) : ℂ) *
              dampedArcIntegral X P (modulusOf S) n :=
            Finset.sum_congr rfl fun S hS => by rw [S_pair_eq_of_squarefree hd1_1 hd1_2 hd2_1 hd2_2 (hU_p S hS)]
        _ = _ := Finset.sum_filter _ _
    have hfull_S : v * (((∏ p ∈ primesThrough P, (1 + localTerm n p)) * hJoint n d1 d2 : ℝ) : ℂ) =
        ∑ S ∈ (primesThrough P).powerset,
          ((1 / ((d1.totient : ℝ) * (d2.totient : ℝ)) * ∏ p ∈ S, pairLocalTerm d1 d2 n p : ℝ) : ℂ) * v := by
      rw [← pair_euler_product_eq_hJoint hd1_sq hd2_sq
        (fun p hp => ⟨(hd1_p p hp).1, (hd1_p p hp).2.trans hzP⟩)
        (fun p hp => ⟨(hd2_p p hp).1, (hd2_p p hp).2.trans hzP⟩),
        Finset.prod_one_add, Finset.mul_sum]
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    dsimp only [diffPair]
    rw [hcoeff_S, hfull_S, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have hS_p : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp ((Finset.mem_powerset.mp hS) hp)).2
    have hq_pos : 0 < modulusOf S := Finset.prod_pos fun p hp => (hS_p p hp).pos
    have hqr : (0 : ℝ) < (modulusOf S : ℝ) := Nat.cast_pos.mpr hq_pos
    have hcoeff_nn : 0 ≤ 1 / ((d1.totient : ℝ) * (d2.totient : ℝ)) := by positivity
    by_cases hle : modulusOf S ≤ P
    · rw [ite_eq_left hle, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg hcoeff_nn]
      have hcut := truncated_archimedean_error (inv_pos.mpr hX) (Nat.cast_pos.mpr hn1)
        (div_pos hPr (mul_pos hqr hX))
      have hv_eq : (n : ℂ) * Complex.exp ((-(X⁻¹ : ℝ) : ℂ) * (n : ℂ)) = v := by
        dsimp only [v]; push_cast; congr 2; ring
      simp only [Complex.ofReal_natCast] at hcut
      rw [hv_eq] at hcut
      have hcut' : ‖dampedArcIntegral X P (modulusOf S) n - v‖ ≤ 2 * (modulusOf S : ℝ) * X / (P : ℝ) :=
        hcut.trans_eq (by field_simp)
      have hsqrt_le : Real.sqrt (modulusOf S : ℝ) ≤ Real.sqrt (P : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hle)
      have hbd1 : 2 * (modulusOf S : ℝ) * X / (P : ℝ) ≤
          (2 * X / Real.sqrt (P : ℝ)) * Real.sqrt (modulusOf S : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hPr hPs]
        have hsqP := Real.sq_sqrt hPr.le
        have hsqq := Real.sq_sqrt hqr.le
        have ht := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg (modulusOf S : ℝ))
        calc 2 * (modulusOf S : ℝ) * X * Real.sqrt (P : ℝ)
            = (2 * X * Real.sqrt (P : ℝ)) * (Real.sqrt (modulusOf S : ℝ) * Real.sqrt (modulusOf S : ℝ)) := by
              rw [← sq, hsqq]; ring
          _ ≤ (2 * X * Real.sqrt (P : ℝ)) * (Real.sqrt (modulusOf S : ℝ) * Real.sqrt (P : ℝ)) :=
              mul_le_mul_of_nonneg_left ht (by positivity)
          _ = 2 * X * Real.sqrt (modulusOf S : ℝ) * (P : ℝ) := by
              linear_combination (2 * X * Real.sqrt (modulusOf S : ℝ)) * hsqP
      have hbd2 : (2 * X / Real.sqrt (P : ℝ)) * Real.sqrt (modulusOf S : ℝ) ≤
          ((2 * X + (n : ℝ) * Real.exp (-(n : ℝ) / X)) / Real.sqrt (P : ℝ)) * Real.sqrt (modulusOf S : ℝ) := by
        gcongr; linarith only [mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos (-(n : ℝ) / X)).le]
      calc (1 / ((d1.totient : ℝ) * (d2.totient : ℝ)) * |∏ p ∈ S, pairLocalTerm d1 d2 n p|) *
            ‖dampedArcIntegral X P (modulusOf S) n - v‖
          ≤ (1 / ((d1.totient : ℝ) * (d2.totient : ℝ)) * |∏ p ∈ S, pairLocalTerm d1 d2 n p|) *
            (((2 * X + (n : ℝ) * Real.exp (-(n : ℝ) / X)) / Real.sqrt (P : ℝ)) * Real.sqrt (modulusOf S : ℝ)) :=
            mul_le_mul_of_nonneg_left (hcut'.trans (hbd1.trans hbd2)) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hle, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg hcoeff_nn]
      have hv_norm : ‖v‖ = (n : ℝ) * Real.exp (-(n : ℝ) / X) := by
        dsimp only [v]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hv_norm]
      have h1_le : 1 ≤ Real.sqrt (modulusOf S : ℝ) / Real.sqrt (P : ℝ) :=
        (one_le_div hPs).mpr (Real.sqrt_le_sqrt (by exact_mod_cast (not_le.mp hle).le))
      have hbd : (n : ℝ) * Real.exp (-(n : ℝ) / X) ≤
          ((2 * X + (n : ℝ) * Real.exp (-(n : ℝ) / X)) / Real.sqrt (P : ℝ)) * Real.sqrt (modulusOf S : ℝ) := by
        have h1 : (n : ℝ) * Real.exp (-(n : ℝ) / X) ≤
            ((n : ℝ) * Real.exp (-(n : ℝ) / X)) * (Real.sqrt (modulusOf S : ℝ) / Real.sqrt (P : ℝ)) :=
          le_mul_of_one_le_right (by positivity) h1_le
        have h2 : ((n : ℝ) * Real.exp (-(n : ℝ) / X)) * (Real.sqrt (modulusOf S : ℝ) / Real.sqrt (P : ℝ)) =
            ((n : ℝ) * Real.exp (-(n : ℝ) / X) / Real.sqrt (P : ℝ)) * Real.sqrt (modulusOf S : ℝ) := by ring
        rw [h2] at h1
        exact h1.trans (by gcongr; linarith)
      calc (1 / ((d1.totient : ℝ) * (d2.totient : ℝ)) * |∏ p ∈ S, pairLocalTerm d1 d2 n p|) *
            ((n : ℝ) * Real.exp (-(n : ℝ) / X))
          ≤ (1 / ((d1.totient : ℝ) * (d2.totient : ℝ)) * |∏ p ∈ S, pairLocalTerm d1 d2 n p|) *
            (((2 * X + (n : ℝ) * Real.exp (-(n : ℝ) / X)) / Real.sqrt (P : ℝ)) * Real.sqrt (modulusOf S : ℝ)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = _ := by ring
  -- Sum over active d1, d2 and inject into P5z.powerset
  let A1 := (Finset.Icc 1 D).filter (fun d => lam1 d ≠ 0)
  let A2 := (Finset.Icc 1 D).filter (fun d => lam2 d ≠ 0)
  have hsum_active :
      ‖∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, (lam1 d1 * lam2 d2 : ℂ) * diffPair d1 d2‖ ≤
      K1 * K2 * ((2 * X + (n : ℝ) * Real.exp (-(n : ℝ) / X)) / Real.sqrt (P : ℝ)) *
        ∑ d1 ∈ A1, ∑ d2 ∈ A2, ∑ S ∈ (primesThrough P).powerset,
          (Real.sqrt (modulusOf S) / ((d1.totient : ℝ) * (d2.totient : ℝ))) *
            |∏ p ∈ S, pairLocalTerm d1 d2 n p| := by
    have hfilt : (∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, (lam1 d1 * lam2 d2 : ℂ) * diffPair d1 d2) =
        ∑ d1 ∈ A1, ∑ d2 ∈ A2, (lam1 d1 * lam2 d2 : ℂ) * diffPair d1 d2 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun d => lam1 d ≠ 0) (Finset.Icc 1 D))]
      · refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [← Finset.sum_subset (Finset.filter_subset (fun d => lam2 d ≠ 0) (Finset.Icc 1 D))]
        intro d2 hd2 hn2
        have h0 : lam2 d2 = 0 := by by_contra h; exact hn2 (Finset.mem_filter.mpr ⟨hd2, h⟩)
        simp [h0]
      · intro d1 hd1 hn1
        have h0 : lam1 d1 = 0 := by by_contra h; exact hn1 (Finset.mem_filter.mpr ⟨hd1, h⟩)
        simp [h0]
    rw [hfilt]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d1 hd1 => ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d2 hd2 => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hlam_bd : |lam1 d1| * |lam2 d2| ≤ K1 * K2 :=
      mul_le_mul (hlam1_bd d1) (hlam2_bd d2) (abs_nonneg _) hK1
    calc |lam1 d1| * |lam2 d2| * ‖diffPair d1 d2‖
        ≤ (K1 * K2) * (((2 * X + (n : ℝ) * Real.exp (-(n : ℝ) / X)) / Real.sqrt (P : ℝ)) *
          ∑ S ∈ (primesThrough P).powerset,
            (Real.sqrt (modulusOf S) / ((d1.totient : ℝ) * (d2.totient : ℝ))) *
              |∏ p ∈ S, pairLocalTerm d1 d2 n p|) :=
          mul_le_mul hlam_bd (hpair_bd d1 d2 (Finset.mem_filter.mp hd1).2 (Finset.mem_filter.mp hd2).2)
            (norm_nonneg _) (mul_nonneg hK1 hK2)
      _ = _ := by ring
  apply hsum_active.trans
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hterm_nn : ∀ s1 s2 : Finset ℕ,
      0 ≤ ∑ S ∈ (primesThrough P).powerset,
        (Real.sqrt (modulusOf S) / (((modulusOf s1).totient : ℝ) * ((modulusOf s2).totient : ℝ))) *
          |∏ p ∈ S, pairLocalTerm (modulusOf s1) (modulusOf s2) n p| := fun _ _ =>
    Finset.sum_nonneg fun _ _ => by positivity
  have hinj1 : Set.InjOn Nat.primeFactors (A1 : Set ℕ) := fun a ha b hb h => by
    have ha_sq := (hlam1_sup a (Finset.mem_filter.mp ha).2).2.2.1
    have hb_sq := (hlam1_sup b (Finset.mem_filter.mp hb).2).2.2.1
    rw [← Nat.prod_primeFactors_of_squarefree ha_sq, ← Nat.prod_primeFactors_of_squarefree hb_sq, h]
  have hinj2 : Set.InjOn Nat.primeFactors (A2 : Set ℕ) := fun a ha b hb h => by
    have ha_sq := (hlam2_sup a (Finset.mem_filter.mp ha).2).2.2.1
    have hb_sq := (hlam2_sup b (Finset.mem_filter.mp hb).2).2.2.1
    rw [← Nat.prod_primeFactors_of_squarefree ha_sq, ← Nat.prod_primeFactors_of_squarefree hb_sq, h]
  have himg1 : A1.image Nat.primeFactors ⊆ P5z.powerset := fun s hs => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_powerset.mpr fun p hp => ?_
    have hsup := (hlam1_sup d (Finset.mem_filter.mp hd).2).2.2.2 p hp
    exact Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨Nat.prime_of_mem_primeFactors hp, hsup.2⟩, hsup.1⟩
  have himg2 : A2.image Nat.primeFactors ⊆ P5z.powerset := fun s hs => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_powerset.mpr fun p hp => ?_
    have hsup := (hlam2_sup d (Finset.mem_filter.mp hd).2).2.2.2 p hp
    exact Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨Nat.prime_of_mem_primeFactors hp, hsup.2⟩, hsup.1⟩
  have hsum_embed :
      (∑ d1 ∈ A1, ∑ d2 ∈ A2, ∑ S ∈ (primesThrough P).powerset,
        (Real.sqrt (modulusOf S) / ((d1.totient : ℝ) * (d2.totient : ℝ))) *
          |∏ p ∈ S, pairLocalTerm d1 d2 n p|) ≤
      ∑ s1 ∈ P5z.powerset, ∑ s2 ∈ P5z.powerset, ∑ S ∈ (primesThrough P).powerset,
        (Real.sqrt (modulusOf S) / (((modulusOf s1).totient : ℝ) * ((modulusOf s2).totient : ℝ))) *
          |∏ p ∈ S, pairLocalTerm (modulusOf s1) (modulusOf s2) n p| := by
    have heq1 : (∑ d1 ∈ A1, ∑ d2 ∈ A2, ∑ S ∈ (primesThrough P).powerset,
          (Real.sqrt (modulusOf S) / ((d1.totient : ℝ) * (d2.totient : ℝ))) *
            |∏ p ∈ S, pairLocalTerm d1 d2 n p|) =
        ∑ s1 ∈ A1.image Nat.primeFactors, ∑ s2 ∈ A2.image Nat.primeFactors,
          ∑ S ∈ (primesThrough P).powerset,
            (Real.sqrt (modulusOf S) / (((modulusOf s1).totient : ℝ) * ((modulusOf s2).totient : ℝ))) *
              |∏ p ∈ S, pairLocalTerm (modulusOf s1) (modulusOf s2) n p| := by
      rw [Finset.sum_image hinj1]
      refine Finset.sum_congr rfl fun d1 hd1 => ?_
      rw [Finset.sum_image hinj2]
      refine Finset.sum_congr rfl fun d2 hd2 => ?_
      have hm1 : modulusOf d1.primeFactors = d1 :=
        Nat.prod_primeFactors_of_squarefree (hlam1_sup d1 (Finset.mem_filter.mp hd1).2).2.2.1
      have hm2 : modulusOf d2.primeFactors = d2 :=
        Nat.prod_primeFactors_of_squarefree (hlam2_sup d2 (Finset.mem_filter.mp hd2).2).2.2.1
      rw [hm1, hm2]
    rw [heq1]
    refine (Finset.sum_le_sum fun s1 _ => Finset.sum_le_sum_of_subset_of_nonneg himg2 (fun s2 _ _ => hterm_nn s1 s2)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg himg1 fun s1 _ _ => Finset.sum_nonneg fun s2 _ => hterm_nn s1 s2
  exact hsum_embed.trans (htail P z n hP2 hzP hn1)

private lemma local_singular_identity (n p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (1 + localTerm n p) * (1 - wUnion n p) =
      (1 - nu4 n p) / (1 - 1 / (p : ℝ)) ^ 2 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have : NeZero p := ⟨hp0⟩
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h => by
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h4ne0 : (4 : ZMod p) ≠ 0 := fun h => by
    have : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h0_ne_m2 : (0 : ZMod p) ≠ -2 := fun h => h2ne0 (by linear_combination h)
  have hm2_ne_2 : (-2 : ZMod p) ≠ 2 := fun h => h4ne0 (by linear_combination -h)
  have hm2_ne_m4 : (-2 : ZMod p) ≠ -4 := fun h => h2ne0 (by linear_combination h)
  have h0_ne_m4 : (0 : ZMod p) ≠ -4 := fun h => h4ne0 (by linear_combination h)
  have hbad_eq : badRes4 n p = ({0, -2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)) := by
    unfold badRes4; simp [hp0]
  unfold nu4 localTerm wUnion w12 w1
  rw [hbad_eq]
  by_cases h0 : p ∣ n
  · have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr h0
    have hnd2 : ¬ p ∣ n + 2 := fun h => by
      have : p ∣ 2 := by simpa [show n + 2 - n = 2 by omega] using Nat.dvd_sub h h0
      have := Nat.le_of_dvd (by norm_num) this; omega
    have hnd4 : ¬ p ∣ n + 4 := fun h => by
      have : p ∣ 4 := by simpa [show n + 4 - n = 4 by omega] using Nat.dvd_sub h h0
      have := Nat.le_of_dvd (by norm_num) this; omega
    have hset : ({0, -2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)) = {0, -2, 2} := by
      rw [hn0, zero_add]; ext x; simp; tauto
    have hcard : ({0, -2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)).card = 3 := by
      rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.mpr hm2_ne_2
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h0_ne_m2, h2ne0.symm⟩
    rw [hcard]; simp only [h0, hnd2, hnd4, ite_true, ite_false]
    push_cast
    field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
  · by_cases h2 : p ∣ n + 2
    · have hnm2 : (n : ZMod p) = -2 := by
        have h := (ZMod.natCast_eq_zero_iff (n + 2) p).mpr h2
        push_cast at h; linear_combination h
      have hset : ({0, -2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)) = {0, -2} := by
        rw [hnm2, neg_add_cancel]; ext x; simp; tauto
      have hcard : ({0, -2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)).card = 2 := by
        rw [hset, Finset.card_insert_of_notMem, Finset.card_singleton]; exact Finset.notMem_singleton.mpr h0_ne_m2
      rw [hcard]; simp only [h0, h2, ite_true, ite_false, ite_self]
      push_cast
      field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
    · by_cases h4 : p ∣ n + 4
      · have hnm4 : (n : ZMod p) = -4 := by
          have h := (ZMod.natCast_eq_zero_iff (n + 4) p).mpr h4
          push_cast at h; linear_combination h
        have hset : ({0, -2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)) = {0, -2, -4} := by
          rw [hnm4, show (-4 : ZMod p) + 2 = -2 by ring]; ext x; simp; tauto
        have hcard : ({0, -2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)).card = 3 := by
          rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · exact Finset.notMem_singleton.mpr hm2_ne_m4
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨h0_ne_m2, h0_ne_m4⟩
        rw [hcard]; simp only [h0, h2, h4, ite_true, ite_false]
        push_cast
        field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith),
          (show (p : ℝ) - 2 ≠ 0 by linarith)]; ring
      · have hn_ne0 : (n : ZMod p) ≠ 0 := fun h => h0 ((ZMod.natCast_eq_zero_iff n p).mp h)
        have hn_nem2 : (n : ZMod p) ≠ -2 := fun h => h2 ((ZMod.natCast_eq_zero_iff (n + 2) p).mp (by push_cast; linear_combination h))
        have hn2_ne0 : (n : ZMod p) + 2 ≠ 0 := fun h => h2 ((ZMod.natCast_eq_zero_iff (n + 2) p).mp (by push_cast; exact h))
        have hn2_nem2 : (n : ZMod p) + 2 ≠ -2 := fun h => h4 ((ZMod.natCast_eq_zero_iff (n + 4) p).mp (by push_cast; linear_combination h))
        have hn_nen2 : (n : ZMod p) ≠ (n : ZMod p) + 2 := fun h => h2ne0 (by linear_combination -h)
        have hcard : ({0, -2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · exact Finset.notMem_singleton.mpr hn_nen2
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hn_nem2.symm, hn2_nem2.symm⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨h0_ne_m2, hn_ne0.symm, hn2_ne0.symm⟩
        rw [hcard]; simp only [h0, h2, h4, ite_false]
        push_cast
        field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith),
          (show (p : ℝ) - 2 ≠ 0 by linarith)]; ring

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hai0 := ha0 i (Finset.mem_insert_self i t)
    have hai1 := ha1 i (Finset.mem_insert_self i t)
    have ht := ih (fun j hj => ha0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => ha1 j (Finset.mem_insert_of_mem hj))
    have hsum_nn : 0 ≤ ∑ j ∈ t, a j := Finset.sum_nonneg fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
    nlinarith only [hai0, hai1, ht, hsum_nn]

private lemma singular_tail_ge_half (n z P : ℕ) (hz4 : 4 ≤ z) :
    (1 / 2 : ℝ) ≤ ∏ p ∈ (primesThrough P).filter (fun p => z < p), (1 + localTerm n p) := by
  let S := (primesThrough P).filter (fun p => z < p)
  have h1 : (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤ ∏ p ∈ S, (1 + localTerm n p) := by
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hp5 : (5 : ℝ) ≤ p := by
        have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 5 ≤ p by omega)
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
      linarith
    · unfold localTerm; split_ifs
      · have hp5 : (5 : ℝ) ≤ p := by
          have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 5 ≤ p by omega)
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have h1 : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
        have h2 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
        linarith
      · rw [neg_div]; linarith
  refine le_trans ?_ h1
  have hbern := one_sub_sum_le_prod_one_sub S (fun p => 1 / ((p : ℝ) - 1) ^ 2)
    (fun _ _ => by positivity)
    (fun p hp => by
      have hp5 : (5 : ℝ) ≤ p := by
        have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 5 ≤ p by omega)
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      exact (div_le_one (by positivity)).mpr (by nlinarith))
  refine le_trans ?_ hbern
  have hsum_le : (∑ p ∈ S, 1 / ((p : ℝ) - 1) ^ 2) ≤ 1 / 3 := by
    have hsub : S ⊆ Finset.Icc 5 (max P 5) := fun p hp => by
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp h1.1).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc (∑ p ∈ S, 1 / ((p : ℝ) - 1) ^ 2)
        ≤ ∑ k ∈ Finset.Icc 5 (max P 5), 1 / ((k : ℝ) - 1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => 1 / ((k : ℝ) - 1) ^ 2) hsub
            fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ Finset.Icc 5 (max P 5), (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by linarith
          have hsub_eq : 1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) = 1 / (((k : ℝ) - 2) * ((k : ℝ) - 1)) := by
            field_simp [hk2.ne', hk1.ne']; ring
          rw [hsub_eq]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ = 1 / 3 - 1 / (((max P 5 : ℕ) : ℝ) - 1) := by
          let m := max P 5 - 5
          have hm : max P 5 = 5 + m := by omega
          have htel : ∀ t : ℕ, (∑ k ∈ Finset.Icc 5 (5 + t), (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1))) =
              1 / 3 - 1 / (((5 + t : ℕ) : ℝ) - 1) := by
            intro t; induction t with
            | zero => simp; norm_num
            | succ t ih =>
              have hIcc : Finset.Icc 5 (5 + (t + 1)) = insert (5 + (t + 1)) (Finset.Icc 5 (5 + t)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp), ih]
              push_cast; ring
          rw [hm]; exact htel m
      _ ≤ 1 / 3 := by
          have h5 : (5 : ℝ) ≤ ((max P 5 : ℕ) : ℝ) := by exact_mod_cast le_max_right P 5
          have hpos : (0 : ℝ) < ((max P 5 : ℕ) : ℝ) - 1 := by linarith
          have : 0 ≤ 1 / (((max P 5 : ℕ) : ℝ) - 1) := by positivity
          linarith
  linarith

private lemma singular_main_lower (B1 : ℕ) (hB1 : 4096 ≤ B1) :
    ∃ c_sing : ℝ, 0 < c_sing ∧ ∀ (X P n : ℕ),
      let z := X.sqrt.sqrt.sqrt.sqrt.sqrt
      let P5z := (primesUpTo z).filter (fun p => 5 ≤ p)
      B1 < z → z ≤ P → n.mod 6 = 4 →
        c_sing * (Real.log (X : ℝ)) ^ 2 * (∏ p ∈ (primesUpTo z).filter (fun p => B1 < p), (1 - nu4 n p)) ≤
          (∏ p ∈ primesThrough P, (1 + localTerm n p)) * (∏ p ∈ P5z, (1 - wUnion n p)) := by
  obtain ⟨Cm, hCm, hMert⟩ := mertensSecond
  let P0 := (primesUpTo B1).filter (fun p => 5 ≤ p)
  let c0 : ℝ := ∏ p ∈ P0, (1 / (p : ℝ))
  have hc0 : 0 < c0 := Finset.prod_pos fun p hp => by
    have := (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1.pos; positivity
  let c_log : ℝ := (Real.exp (mertensSecondConstant - Cm / Real.log 2 - 5 / 6) / 64) ^ 2
  have hclog : 0 < c_log := by positivity
  refine ⟨(3 / 4 : ℝ) * c0 * c_log, by positivity, fun X P n => ?_⟩
  intro z P5z hB1z hzP hmod6
  have hz5 : 5 ≤ z := by omega
  have hX_ge : 4097 ^ 32 ≤ X := (Nat.pow_le_pow_left (by omega : 4097 ≤ z) 32).trans (iter5_sqrt_pow_le X)
  have hX2_32 : 2 ^ 32 ≤ X := le_trans (Nat.pow_le_pow_left (by norm_num) 32) hX_ge
  have hlogz_ge : Real.log (X : ℝ) / 64 ≤ Real.log (z : ℝ) := (iter5_sqrt_log_bounds hX2_32).1
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  -- Split primesThrough P into {2, 3}, P5z, and tail (z < p ≤ P)
  let PT := primesThrough P
  let S23 : Finset ℕ := {2, 3}
  let Stail := PT.filter (fun p => z < p)
  have hPT_union : PT = S23 ∪ P5z ∪ Stail := by
    ext p
    simp only [PT, primesThrough, S23, P5z, Stail, Finset.mem_union, Finset.mem_filter,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, mem_primesUpTo]
    constructor
    · rintro ⟨hlt, hp⟩
      by_cases h5 : 5 ≤ p
      · by_cases hle : p ≤ z
        · exact Or.inl (Or.inr ⟨⟨hp, hle⟩, h5⟩)
        · exact Or.inr ⟨⟨hlt, hp⟩, by omega⟩
      · have h23 : p = 2 ∨ p = 3 := by
          have := hp.two_le
          have h4 : p ≠ 4 := fun h => by subst h; norm_num at hp
          omega
        exact Or.inl (Or.inl h23)
    · rintro (((rfl | rfl) | ⟨⟨hp, hle⟩, _⟩) | ⟨⟨hlt, hp⟩, _⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, Nat.prime_three⟩
      · exact ⟨by omega, hp⟩
      · exact ⟨hlt, hp⟩
  have hd1 : Disjoint S23 P5z := Finset.disjoint_left.mpr fun p h1 h2 => by
    have := (Finset.mem_filter.mp h2).2
    simp only [S23, Finset.mem_insert, Finset.mem_singleton] at h1; omega
  have hd2 : Disjoint (S23 ∪ P5z) Stail := Finset.disjoint_left.mpr fun p h1 h2 => by
    have hgt := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h
    · simp only [S23, Finset.mem_insert, Finset.mem_singleton] at h; omega
    · have := (mem_primesUpTo.mp (Finset.mem_filter.mp h).1).2; omega
  have hprod_split : (∏ p ∈ PT, (1 + localTerm n p)) =
      (∏ p ∈ S23, (1 + localTerm n p)) * (∏ p ∈ P5z, (1 + localTerm n p)) * (∏ p ∈ Stail, (1 + localTerm n p)) := by
    rw [hPT_union, Finset.prod_union hd2, Finset.prod_union hd1]
  have h23_val : (∏ p ∈ S23, (1 + localTerm n p)) = 3 / 2 := by
    have h2dvd : 2 ∣ n := by
      have : n = 6 * (n / 6) + n.mod 6 := (Nat.div_add_mod n 6).symm
      rw [hmod6] at this; omega
    have h3nd : ¬ 3 ∣ n := by
      have : n = 6 * (n / 6) + n.mod 6 := (Nat.div_add_mod n 6).symm
      rw [hmod6] at this; omega
    rw [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
    unfold localTerm
    simp only [h2dvd, h3nd, ite_true, ite_false]; norm_num
  have htail_ge : (1 / 2 : ℝ) ≤ ∏ p ∈ Stail, (1 + localTerm n p) := singular_tail_ge_half n z P (by omega)
  -- Local identity on P5z
  have hP5z_id : (∏ p ∈ P5z, (1 + localTerm n p)) * (∏ p ∈ P5z, (1 - wUnion n p)) =
      (∏ p ∈ P5z, (1 - nu4 n p)) * (∏ p ∈ P5z, (1 - 1 / (p : ℝ))⁻¹) ^ 2 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := (mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1
    have hp5 := (Finset.mem_filter.mp hp).2
    rw [local_singular_identity n p hpr hp5, div_eq_mul_inv, inv_pow]
  -- Split P5z into P0 (≤ B1) and P_hi (B1 < p ≤ z)
  let Phi := (primesUpTo z).filter (fun p => B1 < p)
  have hP5z_split : P5z = P0 ∪ Phi := by
    ext p
    simp only [P5z, P0, Phi, Finset.mem_union, Finset.mem_filter, mem_primesUpTo]
    constructor
    · rintro ⟨⟨hp, hlez⟩, h5⟩
      by_cases hB : p ≤ B1
      · exact Or.inl ⟨⟨hp, hB⟩, h5⟩
      · exact Or.inr ⟨⟨hp, hlez⟩, by omega⟩
    · rintro (⟨⟨hp, hB⟩, h5⟩ | ⟨⟨hp, hlez⟩, hB⟩)
      · exact ⟨⟨hp, by omega⟩, h5⟩
      · exact ⟨⟨hp, hlez⟩, by omega⟩
  have hd0hi : Disjoint P0 Phi := Finset.disjoint_left.mpr fun p h1 h2 => by
    have := (mem_primesUpTo.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_filter.mp h2).2; omega
  have hP0_ge : c0 ≤ ∏ p ∈ P0, (1 - nu4 n p) := by
    refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
    have hp5 := (Finset.mem_filter.mp hp).2
    have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    have hnu : nu4 n p ≤ 4 / (p : ℝ) := by
      unfold nu4
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_badRes4_le_four n p) (by linarith)
    have h4 : 1 / (p : ℝ) ≤ 1 - 4 / (p : ℝ) := by
      rw [le_sub_iff_add_le, ← add_div, div_le_one (by linarith)]; linarith
    linarith only [hnu, h4]
  have hPhi_nn : 0 ≤ ∏ p ∈ Phi, (1 - nu4 n p) := Finset.prod_nonneg fun p hp => by
    have hp5 : (5 : ℝ) ≤ p := by have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 5 ≤ p by omega)
    have hnu : nu4 n p ≤ 4 / (p : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast card_badRes4_le_four n p) (by linarith)
    have : 4 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith only [hnu, this]
  -- Lower bound on ∏ p ∈ P5z, (1 - 1 / p)⁻¹ via Mertens
  have heuler_ge : (Real.exp (mertensSecondConstant - Cm / Real.log 2 - 5 / 6) / 64) * Real.log (X : ℝ) ≤
      ∏ p ∈ P5z, (1 - 1 / (p : ℝ))⁻¹ := by
    have hzR : (5 : ℝ) ≤ z := by exact_mod_cast hz5
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith)
    have hsum_P5z : ∑ p ∈ P5z, 1 / (p : ℝ) = primeReciprocalSum z - 5 / 6 := by
      unfold primeReciprocalSum
      have hun : primesUpTo z = S23 ∪ P5z := by
        ext p; simp only [S23, P5z, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, mem_primesUpTo]
        constructor
        · rintro ⟨hp, hle⟩
          by_cases h5 : 5 ≤ p
          · exact Or.inr ⟨⟨hp, hle⟩, h5⟩
          · have := hp.two_le; have h4 : p ≠ 4 := fun h => by subst h; norm_num at hp
            exact Or.inl (by omega)
        · rintro ((rfl | rfl) | ⟨h, _⟩)
          · exact ⟨Nat.prime_two, by omega⟩
          · exact ⟨Nat.prime_three, by omega⟩
          · exact h
      rw [hun, Finset.sum_union hd1, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
      norm_num
    have hstep1 : Real.exp (∑ p ∈ P5z, 1 / (p : ℝ)) ≤ ∏ p ∈ P5z, (1 - 1 / (p : ℝ))⁻¹ := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      have h1m : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hp5
        linarith
      have hexp := Real.add_one_le_exp (-(1 / (p : ℝ)))
      have hle : 1 - 1 / (p : ℝ) ≤ Real.exp (-(1 / (p : ℝ))) := by linarith only [hexp]
      rw [Real.exp_neg] at hle
      simpa using inv_anti₀ h1m hle
    have hmert_z := (abs_le.mp (hMert (z : ℝ) (by linarith))).1
    rw [Nat.floor_natCast] at hmert_z
    have hCm_le : Cm / Real.log (z : ℝ) ≤ Cm / Real.log 2 :=
      div_le_div_of_nonneg_left hCm.le hlog2 (Real.log_le_log (by norm_num) (by linarith))
    have hsum_low : Real.log (Real.log (z : ℝ)) + (mertensSecondConstant - Cm / Real.log 2 - 5 / 6) ≤
        ∑ p ∈ P5z, 1 / (p : ℝ) := by rw [hsum_P5z]; linarith only [hmert_z, hCm_le]
    calc (Real.exp (mertensSecondConstant - Cm / Real.log 2 - 5 / 6) / 64) * Real.log (X : ℝ)
        = Real.exp (mertensSecondConstant - Cm / Real.log 2 - 5 / 6) * (Real.log (X : ℝ) / 64) := by ring
      _ ≤ Real.exp (mertensSecondConstant - Cm / Real.log 2 - 5 / 6) * Real.log (z : ℝ) :=
          mul_le_mul_of_nonneg_left hlogz_ge (Real.exp_pos _).le
      _ = Real.exp (Real.log (Real.log (z : ℝ)) + (mertensSecondConstant - Cm / Real.log 2 - 5 / 6)) := by
          rw [Real.exp_add, Real.exp_log hlogz]; ring
      _ ≤ Real.exp (∑ p ∈ P5z, 1 / (p : ℝ)) := Real.exp_le_exp.mpr hsum_low
      _ ≤ ∏ p ∈ P5z, (1 - 1 / (p : ℝ))⁻¹ := hstep1
  have heuler_sq : c_log * (Real.log (X : ℝ)) ^ 2 ≤ (∏ p ∈ P5z, (1 - 1 / (p : ℝ))⁻¹) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) heuler_ge 2
    rwa [mul_pow] at hsq
  have hP5z_prod_ge : c0 * (∏ p ∈ Phi, (1 - nu4 n p)) ≤ ∏ p ∈ P5z, (1 - nu4 n p) := by
    rw [hP5z_split, Finset.prod_union hd0hi]
    exact mul_le_mul_of_nonneg_right hP0_ge hPhi_nn
  have hmid : c0 * c_log * (Real.log (X : ℝ)) ^ 2 * (∏ p ∈ Phi, (1 - nu4 n p)) ≤
      (∏ p ∈ P5z, (1 + localTerm n p)) * (∏ p ∈ P5z, (1 - wUnion n p)) := by
    rw [hP5z_id]
    calc c0 * c_log * (Real.log (X : ℝ)) ^ 2 * (∏ p ∈ Phi, (1 - nu4 n p))
        = (c0 * (∏ p ∈ Phi, (1 - nu4 n p))) * (c_log * (Real.log (X : ℝ)) ^ 2) := by ring
      _ ≤ (∏ p ∈ P5z, (1 - nu4 n p)) * (∏ p ∈ P5z, (1 - 1 / (p : ℝ))⁻¹) ^ 2 :=
          mul_le_mul hP5z_prod_ge heuler_sq (by positivity) (le_trans (mul_nonneg hc0.le hPhi_nn) hP5z_prod_ge)
  rw [hprod_split, h23_val]
  calc (3 / 4 : ℝ) * c0 * c_log * (Real.log (X : ℝ)) ^ 2 * (∏ p ∈ Phi, (1 - nu4 n p))
      = ((3 / 2 : ℝ) * (1 / 2 : ℝ)) * (c0 * c_log * (Real.log (X : ℝ)) ^ 2 * (∏ p ∈ Phi, (1 - nu4 n p))) := by ring
    _ ≤ ((3 / 2 : ℝ) * (∏ p ∈ Stail, (1 + localTerm n p))) *
          ((∏ p ∈ P5z, (1 + localTerm n p)) * (∏ p ∈ P5z, (1 - wUnion n p))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left htail_ge (by norm_num)) hmid (mul_nonneg (by positivity) hPhi_nn) (by positivity)
    _ = (3 / 2 : ℝ) * (∏ p ∈ P5z, (1 + localTerm n p)) * (∏ p ∈ Stail, (1 + localTerm n p)) *
          (∏ p ∈ P5z, (1 - wUnion n p)) := by ring

/-! ### Section 6A: Bilinear Window Large Sieve, GRH Local Energy for AP, and L2 Energy Bounds -/

private lemma window_bilinear (A B_fn : AddCircle (1 : ℝ) → ℂ)
    (hA : MemLp A 2 haarAddCircle) (hB : MemLp B_fn 2 haarAddCircle)
    (hAm : Measurable A) {N : ℕ} (hN : 0 < N) (X0 : ℕ) {B_loc E : ℝ} (hBloc : 0 < B_loc)
    (hloc : ∀ x, ∫⁻ b in Icc (-(1 / (N : ℝ))) (1 / (N : ℝ)),
      ENNReal.ofReal (‖A (x + ((b : ℝ) : AddCircle (1 : ℝ)))‖ ^ 2) ≤ ENNReal.ofReal B_loc)
    (hE : ∫ x, ‖B_fn x‖ ^ 2 ∂haarAddCircle ≤ E) :
    ∑ k ∈ Finset.range N, ‖fourierCoeff (fun t => A t * B_fn t) ((X0 + k : ℕ) : ℤ)‖ ^ 2 ≤
      14 * (N : ℝ) * B_loc * E := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  let g := fun t => A t * B_fn t
  let d := fun k : ℕ => fourierCoeff g ((X0 + k : ℕ) : ℤ)
  let S_sum := ∑ k ∈ Finset.range N, ‖d k‖ ^ 2
  have hS_nn : 0 ≤ S_sum := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : Integrable g haarAddCircle := memLp_one_iff_integrable.mp (hA.fun_mul hB)
  let S := WindowL2.trig N d
  have hS : Continuous S := WindowL2.trig_continuous N d
  have hdual : ∫ x, g x * (fourier (-(X0 : ℤ)) x * conj (S x)) ∂haarAddCircle = (S_sum : ℂ) := by
    have e1 (x : AddCircle (1 : ℝ)) : g x * (fourier (-(X0 : ℤ)) x * conj (S x)) =
        ∑ k ∈ Finset.range N, conj (d k) * (fourier (-((X0 + k : ℕ) : ℤ)) x • g x) := by
      dsimp only [S, WindowL2.trig]
      rw [map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, ← fourier_neg, show (-((X0 + k : ℕ) : ℤ)) = -(X0 : ℤ) + -(k : ℤ) by push_cast; ring,
        fourier_add, smul_eq_mul]
      ring
    simp only [e1]
    rw [integral_finsetSum _ (fun k _ => (hg.fourier_smul _).const_mul _)]
    have e2 (k : ℕ) : ∫ x, conj (d k) * (fourier (-((X0 + k : ℕ) : ℤ)) x • g x) ∂haarAddCircle = ((‖d k‖ ^ 2 : ℝ) : ℂ) := by
      rw [integral_const_mul]
      change conj (d k) * fourierCoeff g ((X0 + k : ℕ) : ℤ) = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [e2]
    dsimp only [S_sum]
    push_cast; rfl
  let K := 14 * (N : ℝ) * B_loc
  have hK : 0 < K := by dsimp [K]; positivity
  let R := fun x => ENNReal.ofReal (‖A x‖ ^ 2)
  have hRm : Measurable R := ENNReal.measurable_ofReal.comp (hAm.norm.pow_const 2)
  have hsieve := WindowL2.window_sieve R hRm hN hBloc.le hloc d
  obtain ⟨Cs, hCs⟩ : ∃ C, ∀ x, ‖S x‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hS.continuousOn
    exact ⟨C, fun x => hC x (mem_univ x)⟩
  have hRS : Integrable (fun x => ‖A x‖ ^ 2 * ‖S x‖ ^ 2) haarAddCircle := by
    apply (hA.norm.integrable_sq.mul_const (Cs ^ 2)).mono'
    · exact ((hAm.norm.pow_const 2).mul (hS.norm.measurable.pow_const 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hCs x) 2) (sq_nonneg _)
  have hI : ∫ x, ‖A x‖ ^ 2 * ‖S x‖ ^ 2 ∂haarAddCircle ≤ K * S_sum := by
    have h := ofReal_integral_eq_lintegral_ofReal hRS (Eventually.of_forall fun x => by positivity)
    have he : ∫⁻ x, ENNReal.ofReal (‖A x‖ ^ 2 * ‖S x‖ ^ 2) ∂haarAddCircle ≤ ENNReal.ofReal (14 * (N : ℝ) * S_sum * B_loc) := by
      simp only [ENNReal.ofReal_mul (sq_nonneg _)]
      exact hsieve
    rw [← h] at he
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
    apply this.trans_eq
    dsimp [K]; ring
  have hBi := hB.norm.integrable_sq
  have hbound : S_sum ≤ ∫ x, ((1 / (2 * K)) * (‖A x‖ ^ 2 * ‖S x‖ ^ 2) + (K / 2) * ‖B_fn x‖ ^ 2) ∂haarAddCircle := by
    have h1 : S_sum = ‖∫ x, g x * (fourier (-(X0 : ℤ)) x * conj (S x)) ∂haarAddCircle‖ := by
      rw [hdual, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nn]
    rw [h1]
    apply norm_integral_le_of_norm_le ((hRS.const_mul _).add (hBi.const_mul _))
    refine Eventually.of_forall fun x => ?_
    have hn : ‖fourier (-(X0 : ℤ)) x‖ = 1 := by simp
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_mul, hn, one_mul, RCLike.norm_conj]
    set a := ‖A x‖ * ‖S x‖
    set b := ‖B_fn x‖
    have e : ‖A x‖ * b * ‖S x‖ = b * a := by dsimp [a]; ring
    have e2 : ‖A x‖ ^ 2 * ‖S x‖ ^ 2 = a ^ 2 := by dsimp [a]; ring
    change ‖A x‖ * b * ‖S x‖ ≤ (1 / (2 * K)) * (‖A x‖ ^ 2 * ‖S x‖ ^ 2) + (K / 2) * b ^ 2
    rw [e, e2]
    have h3 : (1 / (2 * K)) * a ^ 2 + (K / 2) * b ^ 2 - b * a = (1 / (2 * K)) * (a - K * b) ^ 2 := by
      field_simp; ring
    have h4 : 0 ≤ (1 / (2 * K)) * (a - K * b) ^ 2 := by positivity
    linarith
  have hsplit : ∫ x, ((1 / (2 * K)) * (‖A x‖ ^ 2 * ‖S x‖ ^ 2) + (K / 2) * ‖B_fn x‖ ^ 2) ∂haarAddCircle =
      (1 / (2 * K)) * (∫ x, ‖A x‖ ^ 2 * ‖S x‖ ^ 2 ∂haarAddCircle) + (K / 2) * ∫ x, ‖B_fn x‖ ^ 2 ∂haarAddCircle := by
    rw [integral_add (hRS.const_mul _) (hBi.const_mul _), integral_const_mul, integral_const_mul]
  rw [hsplit] at hbound
  have h5 : (1 / (2 * K)) * (∫ x, ‖A x‖ ^ 2 * ‖S x‖ ^ 2 ∂haarAddCircle) ≤ S_sum / 2 := by
    calc _ ≤ (1 / (2 * K)) * (K * S_sum) := by gcongr
      _ = _ := by field_simp
  have h6 : (K / 2) * ∫ x, ‖B_fn x‖ ^ 2 ∂haarAddCircle ≤ (K / 2) * E := by gcongr
  change S_sum ≤ K * E
  linarith

private lemma charCoefficient_sq_sum_general {q : ℕ} [NeZero q] (g : (ZMod q)ˣ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖charCoefficient g χ‖ ^ 2 =
      (∑ u : (ZMod q)ˣ, ‖g u‖ ^ 2) / (q.totient : ℝ) := by
  classical
  have hconj (χ : DirichletCharacter ℂ q) :
      conj (charCoefficient g χ) = (∑ u : (ZMod q)ˣ, conj (g u) * χ (u : ZMod q)) / (q.totient : ℂ) := by
    simp [charCoefficient]
  have he : (∑ χ : DirichletCharacter ℂ q, charCoefficient g χ * conj (charCoefficient g χ)) =
      (∑ u : (ZMod q)ˣ, ((‖g u‖ ^ 2 : ℝ) : ℂ)) / (q.totient : ℂ) := by
    simp_rw [hconj, mul_div_assoc', Finset.mul_sum, ← mul_assoc, mul_right_comm (charCoefficient g _) (conj _)]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, charCoefficient_inversion, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have he' : ((∑ χ : DirichletCharacter ℂ q, ‖charCoefficient g χ‖ ^ 2 : ℝ) : ℂ) =
      (((∑ u : (ZMod q)ˣ, ‖g u‖ ^ 2) / (q.totient : ℝ) : ℝ) : ℂ) := by
    simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum,
      Complex.ofReal_div, Complex.ofReal_natCast] using he
  exact Complex.ofReal_injective he'

private lemma g_ap_sq_sum_le {d q : ℕ} (a : ℕ) (hd : 0 < d) (hq : 0 < q)
    [NeZero (Nat.lcm d q)] [NeZero q] :
    (∑ u : (ZMod (Nat.lcm d q))ˣ, ‖g_ap d q a (u : ZMod (Nat.lcm d q))‖ ^ 2) ≤ (q : ℝ) := by
  let L := Nat.lcm d q
  have : NeZero d := ⟨hd.ne'⟩
  have hpt : ∀ u : (ZMod L)ˣ, ‖g_ap d q a (u : ZMod L)‖ ^ 2 ≤
      if ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d) (u : ZMod L) = (-2 : ZMod d) then (1 : ℝ) else 0 := by
    intro u
    unfold g_ap
    split_ifs
    · rw [norm_rationalAdditivePhase]; norm_num
    · simp
  have hsum_le : (∑ u : (ZMod L)ˣ, ‖g_ap d q a (u : ZMod L)‖ ^ 2) ≤
      ((Finset.univ.filter (fun u : (ZMod L)ˣ =>
        ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d) (u : ZMod L) = (-2 : ZMod d))).card : ℝ) := by
    refine (Finset.sum_le_sum fun u _ => hpt u).trans_eq ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine hsum_le.trans ?_
  have hcard_le : (Finset.univ.filter (fun u : (ZMod L)ˣ =>
        ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d) (u : ZMod L) = (-2 : ZMod d))).card ≤
      ((Finset.range L).filter (fun m : ℕ => (m : ZMod d) = (-2 : ZMod d))).card := by
    refine Finset.card_le_card_of_injOn (fun u : (ZMod L)ˣ => (u : ZMod L).val) ?_ ?_
    · intro u hu
      have hcd := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩)
      have h1 : ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d) (((u : ZMod L).val : ℕ) : ZMod L) = (-2 : ZMod d) := by
        rw [ZMod.natCast_zmod_val]; exact hcd
      rwa [map_natCast] at h1
    · intro u1 _ u2 _ h
      apply Units.ext
      exact ZMod.val_injective L h
  have hrange := card_range_zmod_eq d L (-2 : ZMod d)
  have hmod0 : Nat.mod L d = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_lcm_left d q)
  rw [hmod0] at hrange
  simp only [Nat.not_lt_zero, ite_false, add_zero] at hrange
  have hL_le : L ≤ d * q :=
    Nat.le_of_dvd (Nat.mul_pos hd hq) (Nat.lcm_dvd (dvd_mul_right d q) (dvd_mul_left q d))
  have hdiv_le : L / d ≤ q := Nat.div_le_of_le_mul hL_le
  exact_mod_cast hcard_le.trans (hrange ▸ hdiv_le)

private lemma rational_expansion_error_le (q : ℕ) [NeZero q] (g : ZMod q → ℂ) (hg : ∀ u, ‖g u‖ ≤ 1)
    {X : ℝ} (hX : 1 ≤ X) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = ‖mangoldtWeight X n‖) :
    ‖(∑' n : ℕ, g (n : ZMod q) * w n) -
      ∑ χ : DirichletCharacter ℂ q, charCoefficient (fun u => g (u : ZMod q)) χ * sequenceTwist χ w‖ ≤
      badMass q X := by
  classical
  let c := charCoefficient (fun u : (ZMod q)ˣ => g (u : ZMod q))
  have hs : Summable (fun n => ‖w n‖) := by simp_rw [hw]; exact mangoldtWeight_summable hX
  have hunit : ∀ (f : ℕ → ℂ), (∀ n, ‖f n‖ ≤ 1) → Summable (fun n => f n * w n) := fun f hf =>
    (hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hf n))).of_norm
  have hsχ (χ : DirichletCharacter ℂ q) := hunit (fun n => χ (n : ZMod q)) (fun _ => χ.norm_le_one _)
  have hs' (χ : DirichletCharacter ℂ q) := (hsχ χ).mul_left (c χ)
  have heq : (∑ χ, c χ * sequenceTwist χ w) =
      ∑' n : ℕ, (∑ χ : DirichletCharacter ℂ q, c χ * χ (n : ZMod q)) * w n := by
    simp only [sequenceTwist, ← tsum_mul_left, ← mul_assoc, Finset.sum_mul]
    exact (Summable.tsum_finsetSum (fun χ _ => by simpa only [mul_assoc] using hs' χ)).symm
  change ‖_ - (∑ χ, c χ * sequenceTwist χ w)‖ ≤ _
  rw [heq]
  have hG := hunit (fun n => g (n : ZMod q)) (fun n => hg _)
  have hF : Summable (fun n : ℕ => (∑ χ : DirichletCharacter ℂ q, c χ * χ (n : ZMod q)) * w n) := by
    simp only [Finset.sum_mul, mul_assoc]
    exact summable_sum (s := Finset.univ) fun χ _ => hs' χ
  rw [← hG.tsum_sub hF]
  refine (norm_tsum_le_tsum_norm (hG.sub hF).norm).trans ?_
  refine (hG.sub hF).norm.tsum_le_tsum (fun n => ?_) (badMass_summable q hX)
  by_cases h : n.Coprime q
  · have hi := charCoefficient_inversion (fun u : (ZMod q)ˣ => g (u : ZMod q)) (ZMod.unitOfCoprime n h)
    simp only [ZMod.coe_unitOfCoprime] at hi
    simp only [c, hi, sub_self, norm_zero, ite_eq_left h, le_refl]
  · have hz (χ : DirichletCharacter ℂ q) : χ (n : ZMod q) = 0 :=
      MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp h)
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_mul, sub_zero, norm_mul, hw, damped_norm, ite_eq_right h]
    exact mul_le_of_le_one_left (mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le) (hg _)

private lemma additive_pointwise_ap (d q a : ℕ) (hd : 0 < d) [NeZero q] [NeZero (Nat.lcm d q)]
    {X : ℝ} (hX : 1 ≤ X) (b : ℝ) :
    ‖F_ap d X ((b + arcCenter (q, a) : ℝ) : AddCircle (1 : ℝ)) - majorProfile_ap X d (q, a) b‖ ^ 2 ≤
      (2 + 4 * (q : ℝ)) * badMass (Nat.lcm d q) X ^ 2 +
      4 * ((q : ℝ) / ((Nat.lcm d q).totient : ℝ)) * ∑ χ : DirichletCharacter ℂ (Nat.lcm d q),
        (haveI : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos (Nat.lcm d q))).ne'⟩
         ‖WindowL2.twistError χ.primitiveCharacter (WindowL2.zpt X b)‖ ^ 2) := by
  classical
  let L := Nat.lcm d q
  have hq : 0 < q := NeZero.pos q
  have hLφ : (0 : ℝ) < (L.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos L))
  let z := WindowL2.zpt X b
  let w := arcDampedWeight z
  let g := g_ap d q a
  have hw (n : ℕ) : ‖w n‖ = ‖mangoldtWeight X n‖ := norm_arcDampedWeight X b n
  have hg (u : ZMod L) : ‖g u‖ ≤ 1 := norm_g_ap_le d q a u
  let c := charCoefficient (fun u : (ZMod L)ˣ => g (u : ZMod L))
  let m := badMass L X
  have hm : 0 ≤ m := tsum_nonneg fun n => by split_ifs <;> positivity [vonMangoldt_nonneg (n := n)]
  let A := fun χ : DirichletCharacter ℂ L => sequenceTwist χ w - (if χ = 1 then z⁻¹ else 0)
  let E := fun χ : DirichletCharacter ℂ L =>
    (haveI : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos L)).ne'⟩
     ‖WindowL2.twistError χ.primitiveCharacter z‖)
  have hA (χ : DirichletCharacter ℂ L) : ‖A χ‖ ≤ m + E χ := by
    have : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos L)).ne'⟩
    have hc := sequenceTwist_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hX w hw
    rw [χ.changeLevel_primitiveCharacter] at hc
    have h1 : χ = 1 ↔ χ.primitiveCharacter = 1 := by
      simpa only [χ.changeLevel_primitiveCharacter] using
        (DirichletCharacter.changeLevel_eq_one_iff (χ := χ.primitiveCharacter) χ.conductor_dvd_level)
    have hs : sequenceTwist χ.primitiveCharacter w = smoothedTwist χ.primitiveCharacter z := by
      simp only [sequenceTwist, smoothedTwist, w, arcDampedWeight, mul_assoc]
    dsimp only [A, E]
    simp only [h1]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (sequenceTwist χ.primitiveCharacter w) _).trans (add_le_add hc ?_)
    rw [hs, WindowL2.twistError]
  have hexp := rational_expansion_error_le L g hg hX w hw
  have hmain : (∑ χ, c χ * sequenceTwist χ w) - majorProfile_ap X d (q, a) b = ∑ χ, c χ * A χ := by
    have h1 : ∑ χ, c χ * A χ = ∑ χ, c χ * sequenceTwist χ w - c 1 * z⁻¹ := by
      dsimp only [A]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      simp [mul_ite]
    rw [h1]
    congr 1
    dsimp only [c, g]
    rw [← arcAmp_eq_charCoeff a hd, majorProfile_ap, div_eq_mul_inv]
    rfl
  have hCS : ‖∑ χ, c χ * A χ‖ ^ 2 ≤ ((q : ℝ) / (L.totient : ℝ)) * ∑ χ, ‖A χ‖ ^ 2 := by
    have h1 : ‖∑ χ, c χ * A χ‖ ≤ ∑ χ, ‖c χ‖ * ‖A χ‖ := by
      refine (norm_sum_le _ _).trans_eq ?_; simp_rw [norm_mul]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun χ => ‖c χ‖) (fun χ => ‖A χ‖)
    have h3 : (∑ χ : DirichletCharacter ℂ L, ‖c χ‖ ^ 2) ≤ (q : ℝ) / (L.totient : ℝ) := by
      rw [charCoefficient_sq_sum_general]
      exact div_le_div_of_nonneg_right (g_ap_sq_sum_le a hd hq) hLφ.le
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (h2.trans (mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hcard : (Fintype.card (DirichletCharacter ℂ L) : ℝ) = (L.totient : ℝ) := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hsum : ∑ χ, ‖A χ‖ ^ 2 ≤ 2 * (L.totient : ℝ) * m ^ 2 + 2 * ∑ χ, E χ ^ 2 := by
    calc _ ≤ ∑ χ, (2 * m ^ 2 + 2 * E χ ^ 2) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          have h := pow_le_pow_left₀ (norm_nonneg _) (hA χ) 2
          nlinarith only [h, sq_nonneg (m - E χ)]
      _ = (Fintype.card (DirichletCharacter ℂ L) : ℝ) * (2 * m ^ 2) + 2 * ∑ χ, E χ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
      _ = 2 * (L.totient : ℝ) * m ^ 2 + 2 * ∑ χ, E χ ^ 2 := by rw [hcard]; ring
  have hCS_comb : ‖∑ χ, c χ * A χ‖ ^ 2 ≤
      2 * (q : ℝ) * m ^ 2 + 2 * ((q : ℝ) / (L.totient : ℝ)) * ∑ χ, E χ ^ 2 := by
    have h1 := hCS.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    have h2 : ((q : ℝ) / (L.totient : ℝ)) * (2 * (L.totient : ℝ) * m ^ 2 + 2 * ∑ χ, E χ ^ 2) =
        2 * (q : ℝ) * m ^ 2 + 2 * ((q : ℝ) / (L.totient : ℝ)) * ∑ χ, E χ ^ 2 := by
      field_simp [hLφ.ne']
    linarith only [h1, h2]
  have hser := local_mangoldtAP_sum X b d q a
  rw [hser]
  have htri : ‖(∑' n : ℕ, g (n : ZMod L) * w n) - majorProfile_ap X d (q, a) b‖ ≤ m + ‖∑ χ, c χ * A χ‖ := by
    rw [← hmain]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hexp le_rfl)
  have hfin := pow_le_pow_left₀ (norm_nonneg _) htri 2
  change _ ≤ (2 + 4 * (q : ℝ)) * m ^ 2 + 4 * ((q : ℝ) / (L.totient : ℝ)) * ∑ χ, E χ ^ 2
  nlinarith only [hfin, hCS_comb, sq_nonneg (m - ‖∑ χ, c χ * A χ‖)]

private lemma arc_energy_ap (hGRH : WindowL2.GRHyp) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X ξ : ℝ) (d q a : ℕ), 1 ≤ X → 0 < d → 0 < q → (d : ℝ) * (q : ℝ) ≤ X →
      1 ≤ X * ξ → ξ ≤ 1 →
      ∫⁻ b in Icc (-ξ) ξ, ENNReal.ofReal (‖F_ap d X
        ((b + arcCenter (q, a) : ℝ) : AddCircle (1 : ℝ)) - majorProfile_ap X d (q, a) b‖ ^ 2) ≤
      ENNReal.ofReal (C * X ^ (1 + 3 * η) * ((q : ℝ) * ξ)) := by
  obtain ⟨K, hK, hlogp⟩ := WindowL2.log_power hη
  obtain ⟨K2, hK2, hlogp2⟩ := WindowL2.log_power (half_pos hη)
  have hAC : 0 < WindowL2.areaC η := by unfold WindowL2.areaC; linarith [WindowL2.rayC_pos hη]
  refine ⟨64 * K2 ^ 2 + 256 * WindowL2.areaC η * K, by positivity, ?_⟩
  intro X ξ d q a hX hd hq hdqX hξ hξ1
  let L := Nat.lcm d q
  have hLpos : 0 < L := Nat.lcm_pos hd hq
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero L := ⟨hLpos.ne'⟩
  have hLX : (L : ℝ) ≤ X := by
    have hL_le : L ≤ d * q :=
      Nat.le_of_dvd (Nat.mul_pos hd hq) (Nat.lcm_dvd (dvd_mul_right d q) (dvd_mul_left q d))
    exact (by exact_mod_cast hL_le : (L : ℝ) ≤ (d : ℝ) * (q : ℝ)).trans hdqX
  have hLφ : (0 : ℝ) < (L.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hLpos)
  have hX0 : 0 < X := by linarith
  have hξ0 : 0 < ξ := (mul_pos_iff_of_pos_left hX0).mp (by linarith)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let m := badMass L X
  let E := fun (χ : DirichletCharacter ℂ L) (b : ℝ) =>
    (haveI : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hLpos).ne'⟩
     WindowL2.errSq χ.primitiveCharacter (WindowL2.zpt X b))
  have hEm (χ : DirichletCharacter ℂ L) : Measurable (E χ) := by
    have : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hLpos).ne'⟩
    exact (WindowL2.errSq_measurable χ.primitiveCharacter).comp (WindowL2.zpt_continuous X).measurable
  let V := (2 + 4 * (q : ℝ)) * m ^ 2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  let coef : ℝ := 4 * ((q : ℝ) / (L.totient : ℝ))
  have hcoef : 0 ≤ coef := by dsimp [coef]; positivity
  have hpt (b : ℝ) : ENNReal.ofReal (‖F_ap d X
        ((b + arcCenter (q, a) : ℝ) : AddCircle (1 : ℝ)) - majorProfile_ap X d (q, a) b‖ ^ 2) ≤
      ENNReal.ofReal V + ENNReal.ofReal coef * ∑ χ : DirichletCharacter ℂ L, E χ b := by
    refine (ENNReal.ofReal_le_ofReal (additive_pointwise_ap d q a hd hX b)).trans ?_
    rw [ENNReal.ofReal_add hV (mul_nonneg hcoef (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
      ENNReal.ofReal_mul hcoef, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    gcongr with χ
    have : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hLpos).ne'⟩
    dsimp only [E]
    rw [WindowL2.errSq, ite_eq_left (by rw [WindowL2.zpt_re]; positivity)]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ (fun χ _ => hEm χ)]
  let LogB := (Real.log X + 6) ^ 2
  let W := 8 * WindowL2.areaC η * (8 * LogB) * X ^ (1 + 2 * η) * ξ
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hW : 0 ≤ W := by dsimp [W, LogB]; positivity
  have hχ (χ : DirichletCharacter ℂ L) : ∫⁻ b in Icc (-ξ) ξ, E χ b ≤ ENNReal.ofReal W := by
    have : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hLpos).ne'⟩
    have h := WindowL2.line_energy χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
      (hGRH χ.conductor χ.primitiveCharacter) hη hη' hX hξ
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcd : (χ.conductor : ℝ) ≤ X :=
      (by exact_mod_cast Nat.le_of_dvd hLpos χ.conductor_dvd_level : (χ.conductor : ℝ) ≤ L).trans hLX
    have hcd1 : (1 : ℝ) ≤ χ.conductor := by exact_mod_cast Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hLpos
    have hlog : Real.log ((χ.conductor : ℝ) * (2 + 64 * (X * ξ))) ≤ 2 * (Real.log X + 6) - 1 := by
      have h1 : (χ.conductor : ℝ) * (2 + 64 * (X * ξ)) ≤ X * (66 * X) := by
        have : X * ξ ≤ X := mul_le_of_le_one_right hX0.le hξ1
        exact mul_le_mul hcd (by linarith) (by positivity) hX0.le
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hX0.ne' (by positivity), Real.log_mul (by norm_num) hX0.ne'] at h2
      have h66 : Real.log 66 ≤ 11 := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 66) (show (66 : ℝ) ≤ 2 ^ 7 by norm_num)
        rw [Real.log_pow] at this
        have hl2 := Real.log_two_lt_d9
        push_cast at this; linarith
      linarith
    have hl0 : 0 ≤ Real.log ((χ.conductor : ℝ) * (2 + 64 * (X * ξ))) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hcd1 (by linarith))
    have hsq : Real.log ((χ.conductor : ℝ) * (2 + 64 * (X * ξ))) ^ 2 + 1 ≤ 8 * LogB := by
      have := pow_le_pow_left₀ hl0 hlog 2
      dsimp only [LogB]; nlinarith only [this, hlX]
    dsimp only [W]; gcongr
  have hcard : (Fintype.card (DirichletCharacter ℂ L) : ℝ) = (L.totient : ℝ) := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hsum : ∑ χ : DirichletCharacter ℂ L, ∫⁻ b in Icc (-ξ) ξ, E χ b ≤ ENNReal.ofReal ((L.totient : ℝ) * W) := by
    refine (Finset.sum_le_sum fun χ _ => hχ χ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), hcard]
  refine (add_le_add le_rfl (mul_le_mul_right hsum _)).trans ?_
  rw [← ENNReal.ofReal_mul hV, ← ENNReal.ofReal_mul hcoef,
    ← ENNReal.ofReal_add (mul_nonneg hV (by linarith)) (mul_nonneg hcoef (mul_nonneg hLφ.le hW))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm0 : 0 ≤ m := tsum_nonneg fun n => by split_ifs <;> positivity [vonMangoldt_nonneg (n := n)]
  have hmb : m ≤ 2 * (K2 * X ^ (η / 2)) := by
    have h := badMass_bound L hX
    have hlL := Real.log_le_log (by exact_mod_cast hLpos) hLX
    have hl2 := Real.log_two_gt_d9
    have h1 : (Real.log L / Real.log 2) * (Real.log X + 1) ≤ 2 * (Real.log X + 6) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have a1 : Real.log L * (Real.log X + 1) ≤ (Real.log X + 6) * (Real.log X + 6) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      nlinarith only [a1, hl2, sq_nonneg (Real.log X + 6)]
    exact h.trans (h1.trans (mul_le_mul_of_nonneg_left (hlogp2 X hX) (by norm_num)))
  have hmsq : m ^ 2 ≤ 4 * K2 ^ 2 * X ^ η := by
    have h := pow_le_pow_left₀ hm0 hmb 2
    refine h.trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (X ^ (η / 2)) 2, ← Real.rpow_mul hX0.le,
      show η / 2 * ((2 : ℕ) : ℝ) = η by push_cast; ring]
    ring
  have hXη : X ^ η ≤ X ^ (1 + 3 * η) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hXe : X ^ (1 + 2 * η) * X ^ η = X ^ (1 + 3 * η) := by rw [← Real.rpow_add hX0]; congr 1; ring
  have hLb : LogB ≤ K * X ^ η := hlogp X hX
  have t1 : V * (ξ - -ξ) ≤ 64 * K2 ^ 2 * X ^ (1 + 3 * η) * ((q : ℝ) * ξ) := by
    have hv : V ≤ (6 * (q : ℝ)) * (4 * K2 ^ 2 * X ^ (1 + 3 * η)) := by
      dsimp only [V]
      exact mul_le_mul (by linarith) (hmsq.trans (mul_le_mul_of_nonneg_left hXη (by positivity)))
        (sq_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hv (show 0 ≤ ξ - -ξ by linarith)
    have h3 : 0 ≤ K2 ^ 2 * X ^ (1 + 3 * η) * ((q : ℝ) * ξ) := by positivity
    nlinarith only [h2, h3]
  have t2 : coef * ((L.totient : ℝ) * W) ≤ 256 * WindowL2.areaC η * K * X ^ (1 + 3 * η) * ((q : ℝ) * ξ) := by
    have hcancel : coef * ((L.totient : ℝ) * W) = 4 * ((q : ℝ) * W) := by
      dsimp only [coef]; field_simp [hLφ.ne']
    rw [hcancel]
    dsimp only [W]
    rw [← hXe]
    have h1 : WindowL2.areaC η * X ^ (1 + 2 * η) * ((q : ℝ) * ξ) * LogB ≤
        WindowL2.areaC η * X ^ (1 + 2 * η) * ((q : ℝ) * ξ) * (K * X ^ η) :=
      mul_le_mul_of_nonneg_left hLb (by positivity)
    nlinarith only [h1]
  calc _ ≤ 64 * K2 ^ 2 * X ^ (1 + 3 * η) * ((q : ℝ) * ξ) +
          256 * WindowL2.areaC η * K * X ^ (1 + 3 * η) * ((q : ℝ) * ξ) := add_le_add t1 t2
    _ = _ := by ring

private lemma profile_energy_ap {X : ℝ} (hX : 0 < X) {d q a : ℕ} (hd : 0 < d) (hdsq : Squarefree d)
    (hd2 : d.Coprime 2) (hq : 0 < q) (hcop : a.Coprime q) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∫⁻ b in Icc (-ξ) ξ, ENNReal.ofReal (‖majorProfile_ap X d (q, a) b‖ ^ 2) ≤
      ENNReal.ofReal (Real.pi * X / (q.totient : ℝ) ^ 2) := by
  rw [WindowL2.lint_Icc (f := fun b => ‖majorProfile_ap X d (q, a) b‖ ^ 2)
    ((majorProfile_ap_continuous hX d (q, a)).norm.pow 2) (fun _ => sq_nonneg _) hξ]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpt : ∀ b ∈ Set.uIcc (-ξ) ξ,
      ‖majorProfile_ap X d (q, a) b‖ ^ 2 = ‖arcAmp d q a‖ ^ 2 * ‖majorProfile X 1 b‖ ^ 2 := by
    intro b _
    unfold majorProfile_ap majorProfile
    rw [norm_div, norm_div, norm_div, div_pow, div_pow]
    have h1 : ‖((moebius 1 : ℤ) : ℂ)‖ = 1 := by simp
    have h2 : ‖((Nat.totient 1 : ℕ) : ℂ)‖ = 1 := by simp
    rw [h1, h2, div_one, one_pow]; ring
  have heq_int : (∫ b in -ξ..ξ, ‖majorProfile_ap X d (q, a) b‖ ^ 2) =
      ‖arcAmp d q a‖ ^ 2 * ∫ b in -ξ..ξ, ‖majorProfile X 1 b‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr hpt
  rw [heq_int]
  have hamp := norm_arcAmp_le_inv_totient_q hd hdsq hd2 hq hcop
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hamp 2
  rw [div_pow, one_pow] at hsq
  have hbase := majorProfile_interval_energy hX one_pos hξ
  simp only [Nat.totient_one, Nat.cast_one, one_pow, div_one] at hbase
  calc ‖arcAmp d q a‖ ^ 2 * ∫ b in -ξ..ξ, ‖majorProfile X 1 b‖ ^ 2
      ≤ (1 / (q.totient : ℝ) ^ 2) * (Real.pi * X) :=
        mul_le_mul hsq hbase (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)) (by positivity)
    _ = Real.pi * X / (q.totient : ℝ) ^ 2 := by ring

private lemma profile_outside_ap {X h : ℝ} (hX : 0 < X) (hh : 0 < h) (d : ℕ) (i : ℕ × ℕ)
    {b : ℝ} (hb : h ≤ |b|) :
    ‖majorProfile_ap X d i b‖ ^ 2 ≤ 2 * ‖majorProfile_ap (1 / h) d i b‖ ^ 2 := by
  have hn (Y : ℝ) : ‖((Y⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I‖ ^ 2 = (Y⁻¹) ^ 2 + (2 * Real.pi * b) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re, Complex.mul_im]; ring
  have hb0 : 0 < |b| := hh.trans_le hb
  have hbsq : 0 < b ^ 2 := by rw [← sq_abs]; positivity
  have hhb : h ^ 2 ≤ b ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ hh.le hb 2
  let N := ‖arcAmp d i.1 i.2‖ ^ 2
  have hm (Y : ℝ) : ‖majorProfile_ap Y d i b‖ ^ 2 = N / ((Y⁻¹) ^ 2 + (2 * Real.pi * b) ^ 2) := by
    unfold majorProfile_ap
    rw [norm_div, div_pow, hn]
  rw [hm, hm, one_div, inv_inv]
  have hN : 0 ≤ N := sq_nonneg _
  have hπ : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have h1 : 0 < (2 * Real.pi * b) ^ 2 := by rw [mul_pow]; positivity
  have h2 : b ^ 2 ≤ (2 * Real.pi * b) ^ 2 := by rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg b) hπ
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : h ^ 2 + (2 * Real.pi * b) ^ 2 ≤ 2 * ((X⁻¹) ^ 2 + (2 * Real.pi * b) ^ 2) := by
    nlinarith only [h2, hhb, sq_nonneg (X⁻¹)]
  nlinarith only [mul_le_mul_of_nonneg_left h3 hN]

private lemma local_energy_ap_tail {η T X ξ : ℝ} (hη : 0 < η) (hT : 0 < T) (hX : 1 ≤ X) (hξ0 : 0 < ξ)
    (htot : ∀ q : ℕ, 0 < q → (q : ℝ) / (q.totient : ℝ) ≤ T * (q : ℝ) ^ η)
    {P d q a : ℕ} (hP : 0 < P) (hd : 0 < d) (hdsq : Squarefree d) (hd2 : d.Coprime 2)
    (hq : 0 < q) (hcop : a.Coprime q) (hqX : (q : ℝ) ≤ X) :
    let w := (P : ℝ) / ((q : ℝ) * X)
    let mi := fun β : ℝ => if q ≤ P ∧ |β| ≤ w then (0 : ℂ) else majorProfile_ap X d (q, a) β
    ∫⁻ β in Icc (-ξ) ξ, ENNReal.ofReal (‖mi β‖ ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi * T ^ 2 * X ^ (1 + 2 * η) / (P : ℝ)) := by
  intro w mi
  have hX0 : 0 < X := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hw0 : 0 < w := by dsimp [w]; positivity
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hrat : ((q : ℝ) / (q.totient : ℝ)) ^ 2 ≤ T ^ 2 * X ^ (2 * η) := by
    have h := (htot q hq).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hqX hη.le) hT.le)
    have h' := pow_le_pow_left₀ (by positivity) h 2
    refine h'.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (X ^ η) 2, ← Real.rpow_mul hX0.le]
    congr 2; push_cast; ring
  have hkey : 2 * Real.pi * (((q : ℝ) / (q.totient : ℝ)) ^ 2 * (X / (P : ℝ))) ≤
      2 * Real.pi * T ^ 2 * X ^ (1 + 2 * η) / (P : ℝ) := by
    rw [Real.rpow_add hX0, Real.rpow_one]
    calc _ ≤ 2 * Real.pi * ((T ^ 2 * X ^ (2 * η)) * (X / (P : ℝ))) := by gcongr
      _ = _ := by ring
  by_cases hqP : q ≤ P
  · have hb : ∀ β ∈ Icc (-ξ) ξ, ENNReal.ofReal (‖mi β‖ ^ 2) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (‖majorProfile_ap (1 / w) d (q, a) β‖ ^ 2) := by
      intro β _
      rw [← ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [mi]
      split_ifs with hc
      · rw [norm_zero, zero_pow two_ne_zero]; positivity
      · exact profile_outside_ap hX0 hw0 d (q, a) (by by_contra hlt; exact hc ⟨hqP, (not_le.mp hlt).le⟩)
    refine (setLIntegral_mono' measurableSet_Icc hb).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (profile_energy_ap (one_div_pos.mpr hw0) hd hdsq hd2 hq hcop hξ0.le) _).trans ?_
    rw [← ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hkey)
    have e : 2 * (Real.pi * (1 / w) / (q.totient : ℝ) ^ 2) =
        2 * Real.pi * (((q : ℝ) / (q.totient : ℝ)) ^ 2 * (X / (P : ℝ))) / (q : ℝ) := by
      dsimp only [w]; field_simp
    rw [e]
    exact div_le_self (by positivity) hq1
  · have hb : ∀ β ∈ Icc (-ξ) ξ, ENNReal.ofReal (‖mi β‖ ^ 2) ≤ ENNReal.ofReal (‖majorProfile_ap X d (q, a) β‖ ^ 2) := by
      intro β _
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [mi]
      rw [ite_eq_right (by tauto)]
    refine (setLIntegral_mono' measurableSet_Icc hb).trans ?_
    refine (profile_energy_ap hX0 hd hdsq hd2 hq hcop hξ0.le).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hkey))
    have hPq : (P : ℝ) ≤ q := by exact_mod_cast (not_le.mp hqP).le
    have e : Real.pi * X / (q.totient : ℝ) ^ 2 = (Real.pi * X / (q.totient : ℝ) ^ 2 / (P : ℝ)) * (P : ℝ) := by field_simp
    have e2 : 2 * Real.pi * (((q : ℝ) / (q.totient : ℝ)) ^ 2 * (X / (P : ℝ))) =
        (Real.pi * X / (q.totient : ℝ) ^ 2 / (P : ℝ)) * (2 * (q : ℝ) ^ 2) := by field_simp
    rw [e, e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith only [hPq, hq1]

private lemma local_energy_ap (hGRH : WindowL2.GRHyp) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X δ : ℝ) (M P d : ℕ), 1 ≤ X → 0 < d → Squarefree d → d.Coprime 2 →
      0 < P → 4 * P ≤ M → 4 * (M : ℝ) * P ≤ X → (d : ℝ) * (M : ℝ) ≤ X →
      1 ≤ X * δ → δ * (M : ℝ) ^ 2 ≤ 1 → ∀ x : AddCircle (1 : ℝ),
      ∫⁻ b in Icc (-δ) δ, ENNReal.ofReal (‖F_ap d X (x + ((b : ℝ) : AddCircle (1 : ℝ))) -
        V_ap X P d (x + ((b : ℝ) : AddCircle (1 : ℝ)))‖ ^ 2) ≤
      ENNReal.ofReal (C * X ^ (1 + 3 * η) / (P : ℝ)) := by
  obtain ⟨A, hA, harc⟩ := arc_energy_ap hGRH hη hη'
  obtain ⟨T, hT, htot⟩ := totient_ratio_bound hη
  refine ⟨2 * A + 4 * Real.pi * T ^ 2, by positivity, ?_⟩
  intro X δ M P d hX hd hdsq hd2 hP hPM hMX hdMX hXδ hδM x
  have hX0 : 0 < X := by linarith
  have hδ : 0 < δ := (mul_pos_iff_of_pos_left hX0).mp (by linarith)
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hPM' : 4 * (P : ℝ) ≤ M := by exact_mod_cast hPM
  have hM0 : 0 < M := by omega
  have hM : (4 : ℝ) ≤ M := by linarith
  have hMX' : (M : ℝ) ≤ X := by nlinarith
  obtain ⟨i, hi, β0, hx, hβ0⟩ := exists_rational_arc_approximation x M hM0
  obtain ⟨hq, hqM, ha, hcop⟩ := mem_majorArcIndices.mp hi
  let q := i.1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqM' : (q : ℝ) ≤ M := by exact_mod_cast hqM
  let ξ := 1 / (((M : ℝ) + 1) * q) + δ
  have hξδ : δ ≤ ξ := by
    dsimp [ξ]
    have : 0 < 1 / (((M : ℝ) + 1) * q) := by positivity
    linarith
  have hξ0 : 0 < ξ := hδ.trans_le hξδ
  have hδM2 : δ * M ≤ 1 / M := by rw [le_div_iff₀ (by linarith)]; nlinarith only [hδM]
  have hqξ : q * ξ ≤ 2 / M := by
    have e : q * ξ = 1 / ((M : ℝ) + 1) + q * δ := by dsimp only [ξ]; field_simp
    have h1 : 1 / ((M : ℝ) + 1) ≤ 1 / M := one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 : q * δ ≤ δ * M := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hqM' hδ.le
    rw [e]
    calc 1 / ((M : ℝ) + 1) + (q : ℝ) * δ ≤ 1 / (M : ℝ) + 1 / (M : ℝ) := by linarith
      _ = 2 / (M : ℝ) := by ring
  have hξ1 : ξ ≤ 1 := by
    have h1 : ξ ≤ q * ξ := le_mul_of_one_le_left hξ0.le hq1
    have h2 : 2 / (M : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hXξ : 1 ≤ X * ξ := hXδ.trans (mul_le_mul_of_nonneg_left hξδ hX0.le)
  let h := fun β : ℝ => ENNReal.ofReal (‖F_ap d X ((β + arcCenter i : ℝ) : AddCircle (1 : ℝ)) -
    V_ap X P d ((β + arcCenter i : ℝ) : AddCircle (1 : ℝ))‖ ^ 2)
  have hshift : ∫⁻ b in Icc (-δ) δ, ENNReal.ofReal (‖F_ap d X (x + ((b : ℝ) : AddCircle (1 : ℝ))) -
        V_ap X P d (x + ((b : ℝ) : AddCircle (1 : ℝ)))‖ ^ 2) ≤
      ∫⁻ β in Icc (-ξ) ξ, h β := by
    have hb (b : ℝ) : ENNReal.ofReal (‖F_ap d X (x + ((b : ℝ) : AddCircle (1 : ℝ))) -
        V_ap X P d (x + ((b : ℝ) : AddCircle (1 : ℝ)))‖ ^ 2) = h (β0 + b) := by
      have e : x + ((b : ℝ) : AddCircle (1 : ℝ)) = ((β0 + b + arcCenter i : ℝ) : AddCircle (1 : ℝ)) := by
        rw [hx, ← AddCircle.coe_add]; congr 1; ring
      dsimp only [h]; rw [e]
    simp only [hb]
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_add_left_eq_self ((Icc (-ξ) ξ).indicator h) β0]
    refine lintegral_mono fun b => ?_
    by_cases hbm : b ∈ Icc (-δ) δ
    · rw [indicator_of_mem hbm]
      change h (β0 + b) ≤ (Icc (-ξ) ξ).indicator h (β0 + b)
      rw [indicator_of_mem]
      have := abs_le.mp hβ0
      dsimp only [ξ, q]
      constructor <;> linarith [hbm.1, hbm.2, this.1, this.2]
    · rw [indicator_of_notMem hbm]; exact zero_le
  refine hshift.trans ?_
  let w := (P : ℝ) / ((q : ℝ) * X)
  let mi := fun β : ℝ => if q ≤ P ∧ |β| ≤ w then (0 : ℂ) else majorProfile_ap X d (q, i.2) β
  have hVv (β : ℝ) (hβ : β ∈ Icc (-ξ) ξ) : V_ap X P d ((β + arcCenter i : ℝ) : AddCircle (1 : ℝ)) =
      majorProfile_ap X d (q, i.2) β - mi β := by
    have hβ' : |β| ≤ ξ := abs_le.mpr hβ
    have h2PP : 2 * (P : ℝ) * P < X := by nlinarith
    by_cases hmaj : q ≤ P ∧ |β| ≤ w
    · have hiP : i ∈ majorArcIndices P := mem_majorArcIndices.mpr ⟨hq, hmaj.1, ha, hcop⟩
      have hwl : arcWidth X P i.1 < 1 / 2 := arcWidth_lt_half hX0 (Nat.cast_nonneg P) h2PP hq hmaj.1
      have hco : arcCoordinate i ((β + arcCenter i : ℝ) : AddCircle (1 : ℝ)) = β :=
        arcCoordinate_of_lift (lt_of_le_of_lt hmaj.2 hwl) rfl
      have hm := arcModel2_eq_of_mem (majorProfile_ap X d) hX0 (Nat.cast_nonneg P) h2PP
        ((β + arcCenter i : ℝ) : AddCircle (1 : ℝ)) hiP (by rw [hco]; exact hmaj.2)
      dsimp only [V_ap, mi]
      rw [hm, hco, ite_eq_left hmaj, sub_zero]
    · dsimp only [V_ap, mi]
      rw [ite_eq_right hmaj, sub_self]
      refine arcModel2_eq_zero_of_not_mem _ _ fun j hj => ?_
      by_contra hcon
      rw [not_lt] at hcon
      obtain ⟨hr, hrP, _, _⟩ := mem_majorArcIndices.mp hj
      have hr0 : (0 : ℝ) < j.1 := by exact_mod_cast hr
      have hrP' : (j.1 : ℝ) ≤ P := by exact_mod_cast hrP
      have hsm : (ξ + arcWidth X P j.1) * i.1 * j.1 < 1 := by
        have e : (ξ + arcWidth X P j.1) * i.1 * j.1 = (q * ξ) * j.1 + P * q / X := by
          unfold arcWidth; dsimp only [q]; field_simp
        rw [e]
        have h1 : (q * ξ) * j.1 ≤ 1 / 2 :=
          (mul_le_mul hqξ hrP' hr0.le (by positivity)).trans (by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith)
        have h2 : P * q / X ≤ 1 / 4 := by
          rw [div_le_iff₀ hX0]
          have := mul_le_mul_of_nonneg_left hqM' (Nat.cast_nonneg (α := ℝ) P)
          linarith
        linarith
      obtain ⟨hij, hst⟩ := WindowL2.asym_unique hi hj hβ' hcon hsm (lift_arcCoordinate j _).symm
      apply hmaj; subst hij; rw [← hst] at hcon; exact ⟨hrP, hcon⟩
  have hpt : ∀ β ∈ Icc (-ξ) ξ, h β ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (‖F_ap d X ((β + arcCenter (q, i.2) : ℝ) : AddCircle (1 : ℝ)) -
        majorProfile_ap X d (q, i.2) β‖ ^ 2) +
      ENNReal.ofReal 2 * ENNReal.ofReal (‖mi β‖ ^ 2) := by
    intro β hβ
    rw [← ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num), ← ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hVv β hβ]
    let u : ℂ := F_ap d X ((β + arcCenter i : ℝ) : AddCircle (1 : ℝ)) - majorProfile_ap X d (q, i.2) β
    have e : F_ap d X ((β + arcCenter i : ℝ) : AddCircle (1 : ℝ)) - (majorProfile_ap X d (q, i.2) β - mi β) =
      u + mi β := by dsimp only [u]; ring
    change ‖F_ap d X ((β + arcCenter i : ℝ) : AddCircle (1 : ℝ)) - (majorProfile_ap X d (q, i.2) β - mi β)‖ ^ 2 ≤ _
    rw [e]
    have hnorm := pow_le_pow_left₀ (norm_nonneg (u + mi β)) (norm_add_le u (mi β)) 2
    nlinarith only [hnorm, sq_nonneg (‖u‖ - ‖mi β‖)]
  refine (setLIntegral_mono' measurableSet_Icc hpt).trans ?_
  have hmim : Measurable (fun β => ENNReal.ofReal (‖mi β‖ ^ 2)) := by
    have : Measurable mi := by
      refine Measurable.ite ?_ measurable_const (majorProfile_ap_continuous hX0 d (q, i.2)).measurable
      by_cases hqP : q ≤ P
      · simp only [hqP, true_and]; exact measurableSet_le measurable_id.abs measurable_const
      · simp [hqP]
    exact ENNReal.measurable_ofReal.comp (this.norm.pow_const 2)
  rw [lintegral_add_right _ (hmim.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hdqX : (d : ℝ) * (q : ℝ) ≤ X := (mul_le_mul_of_nonneg_left hqM' (Nat.cast_nonneg d)).trans hdMX
  have h1 := harc X ξ d q i.2 hX hd hq hdqX hXξ hξ1
  have h2 := local_energy_ap_tail hη hT hX hξ0 htot hP hd hdsq hd2 hq hcop (hqM'.trans hMX')
  refine (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)).trans ?_
  rw [← ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num), ← ENNReal.ofReal_mul (p := (2 : ℝ)) (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hXe : X ^ (1 + 2 * η) ≤ X ^ (1 + 3 * η) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hqξP : (q : ℝ) * ξ ≤ 1 / (P : ℝ) := hqξ.trans (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith)
  calc _ ≤ 2 * (A * X ^ (1 + 3 * η) * (1 / (P : ℝ))) + 2 * (2 * Real.pi * T ^ 2 * X ^ (1 + 3 * η) / (P : ℝ)) := by gcongr
    _ = _ := by ring

private noncomputable def combWeight (D : ℕ) (lam : ℕ → ℝ) (X : ℝ) (k : ℕ) : ℂ :=
  ((evalDivisor D lam (k + 2) : ℝ) : ℂ) * mangoldtWeight X k

private lemma combWeight_summable (D : ℕ) (lam : ℕ → ℝ) {X : ℝ} (hX : 1 ≤ X) :
    Summable (fun k => ‖combWeight D lam X k‖) := by
  let M_bd : ℝ := ∑ d ∈ Finset.Icc 1 D, |lam d|
  have hbd : ∀ k : ℕ, ‖combWeight D lam X k‖ ≤ M_bd * ‖mangoldtWeight X k‖ := by
    intro k
    rw [combWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold evalDivisor
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    split_ifs <;> simp
  exact ((mangoldtWeight_summable hX).mul_left M_bd).of_nonneg_of_le (fun _ => norm_nonneg _) hbd

private noncomputable def F_comb (D : ℕ) (lam : ℕ → ℝ) (X : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ d ∈ Finset.Icc 1 D, (lam d : ℂ) * F_ap d X x

private lemma F_comb_eq_series (D : ℕ) (lam : ℕ → ℝ) {X : ℝ} (hX : 1 ≤ X) :
    F_comb D lam X = positiveFrequencySeries (combWeight D lam X) := by
  funext x
  unfold F_comb F_ap positiveFrequencySeries
  have hs : ∀ d ∈ Finset.Icc 1 D, Summable (fun k : ℕ => (lam d : ℂ) * (mangoldtAPWeight d X k * fourier (k : ℤ) x)) := by
    intro d _
    have h1 : Summable (fun k : ℕ => ‖mangoldtAPWeight d X k * fourier (k : ℤ) x‖) := by
      simpa using mangoldtAPWeight_summable d hX
    exact h1.of_norm.mul_left (lam d : ℂ)
  calc (∑ d ∈ Finset.Icc 1 D, (lam d : ℂ) * ∑' k : ℕ, mangoldtAPWeight d X k * fourier (k : ℤ) x)
      = ∑ d ∈ Finset.Icc 1 D, ∑' k : ℕ, (lam d : ℂ) * (mangoldtAPWeight d X k * fourier (k : ℤ) x) :=
        Finset.sum_congr rfl fun d _ => tsum_mul_left.symm
    _ = ∑' k : ℕ, ∑ d ∈ Finset.Icc 1 D, (lam d : ℂ) * (mangoldtAPWeight d X k * fourier (k : ℤ) x) :=
        (Summable.tsum_finsetSum hs).symm
    _ = ∑' k : ℕ, combWeight D lam X k * fourier (k : ℤ) x := by
        refine tsum_congr fun k => ?_
        unfold combWeight evalDivisor mangoldtAPWeight
        push_cast
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases h : d ∣ k + 2
        · simp only [h, ite_true]; ring
        · simp [h]

private lemma F_comb_continuous (D : ℕ) (lam : ℕ → ℝ) {X : ℝ} (hX : 1 ≤ X) :
    Continuous (F_comb D lam X) := by
  rw [F_comb_eq_series D lam hX]
  exact series_continuous (combWeight_summable D lam hX)

private lemma F_comb_memLp (D : ℕ) (lam : ℕ → ℝ) {X : ℝ} (hX : 1 ≤ X) :
    MemLp (F_comb D lam X) 2 haarAddCircle :=
  (F_comb_continuous D lam hX).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma F_comb_mul_coeff (D : ℕ) (lam1 lam2 : ℕ → ℝ) {X : ℝ} (hX : 1 ≤ X) (n : ℕ) :
    fourierCoeff (fun x => F_comb D lam1 X x * F_comb D lam2 X x) (n : ℤ) =
      (((Real.exp (-(n : ℝ) / X) *
        ∑ k ∈ Finset.range (n + 1),
          evalDivisor D lam1 (k + 2) * evalDivisor D lam2 (n - k + 2) *
            (vonMangoldt k * vonMangoldt (n - k)) : ℝ) : ℂ)) := by
  rw [F_comb_eq_series D lam1 hX, F_comb_eq_series D lam2 hX,
    mul_series_coefficient (combWeight_summable D lam1 hX) (combWeight_summable D lam2 hX) n]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  unfold combWeight mangoldtWeight
  push_cast
  have hexpC : Complex.exp (-(k : ℂ) / (X : ℂ)) * Complex.exp (-((n - k : ℕ) : ℂ) / (X : ℂ)) =
      Complex.exp (-(n : ℂ) / (X : ℂ)) := by
    rw [← Complex.exp_add, Nat.cast_sub hkn]; congr 1; ring
  calc (↑(evalDivisor D lam1 (k + 2)) * (↑(vonMangoldt k) * Complex.exp (-(k : ℂ) / (X : ℂ)))) *
        (↑(evalDivisor D lam2 (n - k + 2)) * (↑(vonMangoldt (n - k)) * Complex.exp (-((n - k : ℕ) : ℂ) / (X : ℂ))))
      = (Complex.exp (-(k : ℂ) / (X : ℂ)) * Complex.exp (-((n - k : ℕ) : ℂ) / (X : ℂ))) *
          (↑(evalDivisor D lam1 (k + 2)) * ↑(evalDivisor D lam2 (n - k + 2)) *
            (↑(vonMangoldt k) * ↑(vonMangoldt (n - k)))) := by ring
    _ = _ := by rw [hexpC]

private lemma local_energy_comb (hGRH : WindowL2.GRHyp) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X δ : ℝ) (M P D : ℕ) (lam : ℕ → ℝ) (K : ℝ),
      1 ≤ X → 0 < P → 4 * P ≤ M → 4 * (M : ℝ) * P ≤ X → (D : ℝ) * (M : ℝ) ≤ X →
      1 ≤ X * δ → δ * (M : ℝ) ^ 2 ≤ 1 → 0 ≤ K →
      (∀ d, |lam d| ≤ K) →
      (∀ d, lam d ≠ 0 → 1 ≤ d ∧ d ≤ D ∧ Squarefree d ∧ d.Coprime 2) →
      ∀ x : AddCircle (1 : ℝ),
      ∫⁻ b in Icc (-δ) δ, ENNReal.ofReal (‖F_comb D lam X (x + ((b : ℝ) : AddCircle (1 : ℝ))) -
        V_comb X P D lam (x + ((b : ℝ) : AddCircle (1 : ℝ)))‖ ^ 2) ≤
      ENNReal.ofReal (C * K ^ 2 * (D : ℝ) ^ 2 * X ^ (1 + 3 * η) / (P : ℝ)) := by
  obtain ⟨C, hC, hloc⟩ := local_energy_ap hGRH hη hη'
  refine ⟨C, hC, ?_⟩
  intro X δ M P D lam K hX hP hPM hMX hDMX hXδ hδM hK hlam_bd hlam_sup x
  have hX0 : 0 < X := by linarith
  let A := (Finset.Icc 1 D).filter (fun d => lam d ≠ 0)
  have hA_card : (A.card : ℝ) ≤ (D : ℝ) := by
    have hle := Finset.card_le_card (Finset.filter_subset (fun d => lam d ≠ 0) (Finset.Icc 1 D))
    rw [Nat.card_Icc] at hle
    exact_mod_cast (hle.trans (by omega))
  have hpt : ∀ b : ℝ, ENNReal.ofReal (‖F_comb D lam X (x + ((b : ℝ) : AddCircle (1 : ℝ))) -
        V_comb X P D lam (x + ((b : ℝ) : AddCircle (1 : ℝ)))‖ ^ 2) ≤
      ENNReal.ofReal ((D : ℝ) * K ^ 2) * ∑ d ∈ A, ENNReal.ofReal (‖F_ap d X (x + ((b : ℝ) : AddCircle (1 : ℝ))) -
        V_ap X P d (x + ((b : ℝ) : AddCircle (1 : ℝ)))‖ ^ 2) := by
    intro b
    let y := x + ((b : ℝ) : AddCircle (1 : ℝ))
    have hdiff : F_comb D lam X y - V_comb X P D lam y =
        ∑ d ∈ A, (lam d : ℂ) * (F_ap d X y - V_ap X P d y) := by
      unfold F_comb V_comb
      rw [← Finset.sum_sub_distrib]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun d hd hnd => ?_) |>.trans
        (Finset.sum_congr rfl fun d _ => by ring)
      have h0 : lam d = 0 := by by_contra h; exact hnd (Finset.mem_filter.mpr ⟨hd, h⟩)
      simp [h0]
    have hsq : ‖F_comb D lam X y - V_comb X P D lam y‖ ^ 2 ≤
        ((D : ℝ) * K ^ 2) * ∑ d ∈ A, ‖F_ap d X y - V_ap X P d y‖ ^ 2 := by
      rw [hdiff]
      have h1 : ‖∑ d ∈ A, (lam d : ℂ) * (F_ap d X y - V_ap X P d y)‖ ≤
          ∑ d ∈ A, K * ‖F_ap d X y - V_ap X P d y‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hlam_bd d) (norm_nonneg _)
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => K) (fun d => ‖F_ap d X y - V_ap X P d y‖)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA_card (sq_nonneg K))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  have hmeas_d : ∀ d ∈ A, Measurable (fun b : ℝ => ENNReal.ofReal (‖F_ap d X (x + ((b : ℝ) : AddCircle (1 : ℝ))) -
      V_ap X P d (x + ((b : ℝ) : AddCircle (1 : ℝ)))‖ ^ 2)) := by
    intro d _
    have hshift : Measurable (fun b : ℝ => x + ((b : ℝ) : AddCircle (1 : ℝ))) :=
      measurable_const.add (AddCircle.continuous_mk' 1).measurable
    have hFc : Measurable (F_ap d X) := (series_continuous (mangoldtAPWeight_summable d hX)).measurable
    have hVc : Measurable (V_ap X P d) := arcModel2_measurable X P P _ (majorProfile_ap_continuous hX0 d)
    exact ENNReal.measurable_ofReal.comp (((hFc.sub hVc).comp hshift).norm.pow_const 2)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum A hmeas_d]
  have hsum_le : (∑ d ∈ A, ∫⁻ b in Icc (-δ) δ, ENNReal.ofReal (‖F_ap d X (x + ((b : ℝ) : AddCircle (1 : ℝ))) -
        V_ap X P d (x + ((b : ℝ) : AddCircle (1 : ℝ)))‖ ^ 2)) ≤
      ENNReal.ofReal ((D : ℝ) * (C * X ^ (1 + 3 * η) / (P : ℝ))) := by
    have hterm : ∀ d ∈ A, ∫⁻ b in Icc (-δ) δ, ENNReal.ofReal (‖F_ap d X (x + ((b : ℝ) : AddCircle (1 : ℝ))) -
          V_ap X P d (x + ((b : ℝ) : AddCircle (1 : ℝ)))‖ ^ 2) ≤
        ENNReal.ofReal (C * X ^ (1 + 3 * η) / (P : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdD, hdsq, hd2⟩ := hlam_sup d (Finset.mem_filter.mp hd).2
      have hdMX : (d : ℝ) * (M : ℝ) ≤ X :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hdD) (Nat.cast_nonneg M)).trans hDMX
      exact hloc X δ M P d hX hd1 hdsq hd2 hP hPM hMX hdMX hXδ hδM x
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA_card (by positivity))
  refine (mul_le_mul_right hsum_le _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); ring

private lemma energy_F_comb {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ (X : ℝ) (D : ℕ) (lam : ℕ → ℝ) (K : ℝ),
      1 ≤ X → 0 ≤ K → (∀ d, |lam d| ≤ K) →
      ∫ x, ‖F_comb D lam X x‖ ^ 2 ∂haarAddCircle ≤ C_F * K ^ 2 * X ^ (1 + η) := by
  obtain ⟨Cd, hCd, hdiv⟩ := divisor_card_bound (half_pos (half_pos hη))
  obtain ⟨Kl, hKl, hlogp⟩ := WindowL2.log_power (half_pos hη)
  refine ⟨6 * Cd ^ 2 * Kl, by positivity, fun X D lam K hX hK hlam_bd => ?_⟩
  have hX0 : 0 < X := by linarith
  rw [F_comb_eq_series D lam hX, series_energy (combWeight_summable D lam hX)]
  let r : ℝ := Real.exp (-(1 : ℝ) / X)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hX0)
  have hgeom := summable_geometric_of_lt_one hr_pos.le hr_lt1
  have hterm : ∀ k : ℕ, ‖combWeight D lam X k‖ ^ 2 ≤ (3 * Cd ^ 2 * Kl * K ^ 2 * X ^ η) * r ^ k := by
    intro k
    have hk2_pos : 0 < k + 2 := by omega
    have hk2_1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
    have heval : |evalDivisor D lam (k + 2)| ≤ K * ((k + 2).divisors.card : ℝ) := by
      unfold evalDivisor
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub : (Finset.Icc 1 D).filter (fun d => d ∣ k + 2) ⊆ (k + 2).divisors := fun d hd =>
        Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hk2_pos.ne'⟩
      have h1 : (∑ d ∈ Finset.Icc 1 D, |if d ∣ k + 2 then lam d else 0|) =
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ k + 2), |lam d| := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
      rw [h1]
      calc (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ k + 2), |lam d|)
          ≤ ∑ _d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ k + 2), K := Finset.sum_le_sum fun d _ => hlam_bd d
        _ = (((Finset.Icc 1 D).filter (fun d => d ∣ k + 2)).card : ℝ) * K := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k + 2).divisors.card : ℝ) * K := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hK
        _ = K * ((k + 2).divisors.card : ℝ) := by ring
    have heval_sq : |evalDivisor D lam (k + 2)| ^ 2 ≤ K ^ 2 * Cd ^ 2 * ((k + 2 : ℕ) : ℝ) ^ (η / 2) := by
      have h1 := heval.trans (mul_le_mul_of_nonneg_left (hdiv (k + 2) hk2_pos) hK)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (((k + 2 : ℕ) : ℝ) ^ (η / 2 / 2)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg _), show η / 2 / 2 * ((2 : ℕ) : ℝ) = η / 2 by push_cast; ring]
      ring
    have hlam_sq : (vonMangoldt k) ^ 2 ≤ Kl * ((k + 2 : ℕ) : ℝ) ^ (η / 2) := by
      have hvm : vonMangoldt k ≤ Real.log ((k + 2 : ℕ) : ℝ) + 6 := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [ArithmeticFunction.map_zero, zero_add, Nat.cast_ofNat]
          linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
          have hle := ArithmeticFunction.vonMangoldt_le_log (n := k)
          have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
            Real.log_le_log (by linarith) (by exact_mod_cast (show k ≤ k + 2 by omega))
          linarith
      exact (pow_le_pow_left₀ vonMangoldt_nonneg hvm 2).trans (hlogp ((k + 2 : ℕ) : ℝ) hk2_1)
    have hcomb_norm : ‖combWeight D lam X k‖ ^ 2 =
        |evalDivisor D lam (k + 2)| ^ 2 * (vonMangoldt k) ^ 2 * Real.exp (-(2 * (k : ℝ) / X)) := by
      rw [combWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs, damped_norm, mul_pow, mul_pow,
        ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-(k : ℝ) / X) = -(2 * (k : ℝ) / X) by push_cast; ring]
      ring
    have hexp_bd : ((k + 2 : ℕ) : ℝ) ^ η * Real.exp (-(2 * (k : ℝ) / X)) ≤ 3 * X ^ η * r ^ k := by
      have hrpow_le : (((k + 2 : ℕ) : ℝ) / X) ^ η ≤ 3 * Real.exp ((k : ℝ) / X) := by
        have hbase_nn : 0 ≤ ((k + 2 : ℕ) : ℝ) / X := by positivity
        have hkX_nn : 0 ≤ (k : ℝ) / X := by positivity
        have hge1_or : (((k + 2 : ℕ) : ℝ) / X) ^ η ≤ 1 + ((k + 2 : ℕ) : ℝ) / X := by
          by_cases h1 : ((k + 2 : ℕ) : ℝ) / X ≤ 1
          · have : (((k + 2 : ℕ) : ℝ) / X) ^ η ≤ 1 := Real.rpow_le_one hbase_nn h1 hη.le
            linarith
          · push Not at h1
            have : (((k + 2 : ℕ) : ℝ) / X) ^ η ≤ (((k + 2 : ℕ) : ℝ) / X) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1.le hη1
            rw [Real.rpow_one] at this; linarith
        have h3 : 1 + ((k + 2 : ℕ) : ℝ) / X ≤ 3 * Real.exp ((k : ℝ) / X) := by
          have h1 : ((k + 2 : ℕ) : ℝ) / X ≤ 2 + (k : ℝ) / X := by
            push_cast; rw [add_div]; linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 2) hX]
          have h2 := Real.add_one_le_exp ((k : ℝ) / X)
          linarith only [h1, h2, hkX_nn]
        exact hge1_or.trans h3
      have hsplit : ((k + 2 : ℕ) : ℝ) ^ η = X ^ η * (((k + 2 : ℕ) : ℝ) / X) ^ η := by
        rw [Real.div_rpow (Nat.cast_nonneg _) hX0.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hX0 η).ne']
      have hrk : r ^ k = Real.exp (-(k : ℝ) / X) := by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_mul : Real.exp ((k : ℝ) / X) * Real.exp (-(2 * (k : ℝ) / X)) = r ^ k := by
        rw [hrk, ← Real.exp_add]; congr 1; ring
      rw [hsplit]
      calc X ^ η * (((k + 2 : ℕ) : ℝ) / X) ^ η * Real.exp (-(2 * (k : ℝ) / X))
          ≤ X ^ η * (3 * Real.exp ((k : ℝ) / X)) * Real.exp (-(2 * (k : ℝ) / X)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) (Real.exp_pos _).le
        _ = 3 * X ^ η * (Real.exp ((k : ℝ) / X) * Real.exp (-(2 * (k : ℝ) / X))) := by ring
        _ = 3 * X ^ η * r ^ k := by rw [hexp_mul]
    rw [hcomb_norm]
    have hprod_rpow : ((k + 2 : ℕ) : ℝ) ^ (η / 2) * ((k + 2 : ℕ) : ℝ) ^ (η / 2) = ((k + 2 : ℕ) : ℝ) ^ η := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    calc |evalDivisor D lam (k + 2)| ^ 2 * vonMangoldt k ^ 2 * Real.exp (-(2 * (k : ℝ) / X))
        ≤ (K ^ 2 * Cd ^ 2 * ((k + 2 : ℕ) : ℝ) ^ (η / 2)) * (Kl * ((k + 2 : ℕ) : ℝ) ^ (η / 2)) *
            Real.exp (-(2 * (k : ℝ) / X)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul heval_sq hlam_sq (sq_nonneg _) (by positivity)) (Real.exp_pos _).le
      _ = (Cd ^ 2 * Kl * K ^ 2) * (((k + 2 : ℕ) : ℝ) ^ η * Real.exp (-(2 * (k : ℝ) / X))) := by
          rw [← hprod_rpow]; ring
      _ ≤ (Cd ^ 2 * Kl * K ^ 2) * (3 * X ^ η * r ^ k) :=
          mul_le_mul_of_nonneg_left hexp_bd (by positivity)
      _ = (3 * Cd ^ 2 * Kl * K ^ 2 * X ^ η) * r ^ k := by ring
  have htsum_le : (∑' k : ℕ, ‖combWeight D lam X k‖ ^ 2) ≤
      (3 * Cd ^ 2 * Kl * K ^ 2 * X ^ η) * (1 - r)⁻¹ := by
    have hsm := hgeom.mul_left (3 * Cd ^ 2 * Kl * K ^ 2 * X ^ η)
    have hLHS_s : Summable (fun k : ℕ => ‖combWeight D lam X k‖ ^ 2) :=
      hsm.of_nonneg_of_le (fun _ => sq_nonneg _) hterm
    refine (hLHS_s.tsum_le_tsum hterm hsm).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
  have hinv_le : (1 - r)⁻¹ ≤ 2 * X := by
    have h1 : r ≤ X / (X + 1) := by
      have hexp := Real.add_one_le_exp (1 / X)
      have hinv : (Real.exp (1 / X))⁻¹ ≤ (1 / X + 1)⁻¹ := inv_anti₀ (by positivity) hexp
      have hr_eq : r = (Real.exp (1 / X))⁻¹ := by dsimp [r]; rw [← Real.exp_neg]; congr 1; ring
      rw [hr_eq]
      exact hinv.trans_eq (by field_simp [hX0.ne', (show X + 1 ≠ 0 by linarith)]; ring)
    have hsub : 1 / (X + 1) ≤ 1 - r := by
      have : 1 - X / (X + 1) = 1 / (X + 1) := by field_simp [(show X + 1 ≠ 0 by linarith)]; ring
      linarith only [h1, this]
    have h2 := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (X + 1)) hsub
    rw [one_div, inv_inv] at h2
    linarith only [h2, hX]
  calc (∑' k : ℕ, ‖combWeight D lam X k‖ ^ 2)
      ≤ (3 * Cd ^ 2 * Kl * K ^ 2 * X ^ η) * (2 * X) :=
        htsum_le.trans (mul_le_mul_of_nonneg_left hinv_le (by positivity))
    _ = 6 * Cd ^ 2 * Kl * K ^ 2 * (X * X ^ η) := by ring
    _ = 6 * Cd ^ 2 * Kl * K ^ 2 * X ^ (1 + η) := by rw [Real.rpow_add hX0, Real.rpow_one]

private lemma energy_V_comb_amp_bd {η Cd Cφ X : ℝ} (hη : 0 < η) (hCd : 0 < Cd) (hX : 1 ≤ X)
    (hdiv : ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ Cd * (m : ℝ) ^ (η / 3))
    (hφsum : ∀ (D : ℕ) (Y : ℝ), 1 ≤ Y → (D : ℝ) ≤ Y → (∑ m ∈ Finset.Icc 1 D, (m.totient : ℝ)⁻¹) ≤ Cφ * Y ^ (η / 3))
    {D q a : ℕ} (hq : 0 < q) (hcop : a.Coprime q) (hqX : (q : ℝ) ≤ X) (hDX : (D : ℝ) ≤ X)
    {lam : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hlam_bd : ∀ d, |lam d| ≤ K)
    (hlam_sup : ∀ d, lam d ≠ 0 → 1 ≤ d ∧ d ≤ D ∧ Squarefree d ∧ d.Coprime 2) :
    ‖∑ d ∈ Finset.Icc 1 D, (lam d : ℂ) * arcAmp d q a‖ ≤
      (Cd * Cφ * K * X ^ (2 * η / 3)) / (q.totient : ℝ) := by
  have hX0 : 0 < X := by linarith
  have hqφ : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  let A := (Finset.Icc 1 D).filter (fun d => lam d ≠ 0)
  have hamp_A : (∑ d ∈ Finset.Icc 1 D, (lam d : ℂ) * arcAmp d q a) =
      ∑ d ∈ A, (lam d : ℂ) * arcAmp d q a := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
    have h0 : lam d = 0 := by by_contra h; exact hnd (Finset.mem_filter.mpr ⟨hd, h⟩)
    simp [h0]
  rw [hamp_A]
  have hsum1 : ‖∑ d ∈ A, (lam d : ℂ) * arcAmp d q a‖ ≤
      (K / (q.totient : ℝ)) * ∑ d ∈ A, ((d / d.gcd q).totient : ℝ)⁻¹ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨hd1, _, hdsq, hd2⟩ := hlam_sup d (Finset.mem_filter.mp hd).2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnorm := norm_arcAmp_le hd1 hdsq hd2 hq hcop
    obtain ⟨_, hcop_d'q, hL_eq⟩ := coprime_gcd_div_of_squarefree (d := q) hd1 hdsq
    have hgcd_comm : q.gcd d = d.gcd q := Nat.gcd_comm q d
    have hlcm_comm : q.lcm d = Nat.lcm d q := Nat.lcm_comm q d
    rw [hgcd_comm] at hcop_d'q hL_eq
    rw [hlcm_comm] at hL_eq
    have hphi_eq : ((Nat.lcm d q).totient : ℝ) = (q.totient : ℝ) * ((d / d.gcd q).totient : ℝ) := by
      rw [hL_eq, Nat.totient_mul hcop_d'q, Nat.cast_mul]
    rw [hphi_eq] at hnorm
    calc |lam d| * ‖arcAmp d q a‖
        ≤ K * (1 / ((q.totient : ℝ) * ((d / d.gcd q).totient : ℝ))) :=
          mul_le_mul (hlam_bd d) hnorm (norm_nonneg _) hK
      _ = K / (q.totient : ℝ) * ((d / d.gcd q).totient : ℝ)⁻¹ := by ring
  refine hsum1.trans ?_
  let f_inj : ℕ → ℕ × ℕ := fun d => (d.gcd q, d / d.gcd q)
  have hf_maps : ∀ d ∈ A, f_inj d ∈ q.divisors ×ˢ Finset.Icc 1 D := by
    intro d hd
    obtain ⟨hd1, hdD, _, _⟩ := hlam_sup d (Finset.mem_filter.mp hd).2
    have hdiv_pos : 0 < d / d.gcd q := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left d q))
      (Nat.gcd_pos_of_pos_left q hd1)
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d q, hq.ne'⟩,
      Finset.mem_Icc.mpr ⟨hdiv_pos, (Nat.div_le_self d _).trans hdD⟩⟩
  have hf_inj : Set.InjOn f_inj (A : Set ℕ) := by
    intro d1 _ d2 _ heq
    have h1 : d1.gcd q = d2.gcd q := congrArg Prod.fst heq
    have h2 : d1 / d1.gcd q = d2 / d2.gcd q := congrArg Prod.snd heq
    calc d1 = d1.gcd q * (d1 / d1.gcd q) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 q)).symm
      _ = d2.gcd q * (d2 / d2.gcd q) := by rw [h2, h1]
      _ = d2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d2 q)
  have hsum_A : (∑ d ∈ A, ((d / d.gcd q).totient : ℝ)⁻¹) ≤
      (q.divisors.card : ℝ) * ∑ m ∈ Finset.Icc 1 D, (m.totient : ℝ)⁻¹ := by
    have himg_sub : A.image f_inj ⊆ q.divisors ×ˢ Finset.Icc 1 D := fun p hp => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp; exact hf_maps d hd
    calc (∑ d ∈ A, ((d / d.gcd q).totient : ℝ)⁻¹)
        = ∑ p ∈ A.image f_inj, (p.2.totient : ℝ)⁻¹ :=
            (Finset.sum_image (f := fun p : ℕ × ℕ => (p.2.totient : ℝ)⁻¹) hf_inj).symm
      _ ≤ ∑ p ∈ q.divisors ×ˢ Finset.Icc 1 D, (p.2.totient : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
      _ = ∑ _g ∈ q.divisors, ∑ m ∈ Finset.Icc 1 D, (m.totient : ℝ)⁻¹ := Finset.sum_product _ _ _
      _ = (q.divisors.card : ℝ) * ∑ m ∈ Finset.Icc 1 D, (m.totient : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hq_div : (q.divisors.card : ℝ) ≤ Cd * X ^ (η / 3) :=
    (hdiv q hq).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hqX (by positivity)) hCd.le)
  have hD_sum : (∑ m ∈ Finset.Icc 1 D, (m.totient : ℝ)⁻¹) ≤ Cφ * X ^ (η / 3) := hφsum D X hX hDX
  have hpow2 : X ^ (η / 3) * X ^ (η / 3) = X ^ (2 * η / 3) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  calc (K / (q.totient : ℝ)) * ∑ d ∈ A, ((d / d.gcd q).totient : ℝ)⁻¹
      ≤ (K / (q.totient : ℝ)) * ((Cd * X ^ (η / 3)) * (Cφ * X ^ (η / 3))) :=
        mul_le_mul_of_nonneg_left (hsum_A.trans (mul_le_mul hq_div hD_sum
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))) (by positivity)
    _ = (Cd * Cφ * K * (X ^ (η / 3) * X ^ (η / 3))) / (q.totient : ℝ) := by ring
    _ = (Cd * Cφ * K * X ^ (2 * η / 3)) / (q.totient : ℝ) := by rw [hpow2]

private lemma energy_V_comb {η : ℝ} (hη : 0 < η) :
    ∃ C_V : ℝ, 0 < C_V ∧ ∀ (X : ℝ) (P D : ℕ) (lam : ℕ → ℝ) (K : ℝ),
      1 ≤ X → 0 < P → (P : ℝ) ≤ X → (D : ℝ) ≤ X → 2 * (P : ℝ) * P < X → 0 ≤ K →
      (∀ d, |lam d| ≤ K) →
      (∀ d, lam d ≠ 0 → 1 ≤ d ∧ d ≤ D ∧ Squarefree d ∧ d.Coprime 2) →
      ∫ x, ‖V_comb X P D lam x‖ ^ 2 ∂haarAddCircle ≤ C_V * K ^ 2 * X ^ (1 + 2 * η) := by
  obtain ⟨Cd, hCd, hdiv⟩ := divisor_card_bound (show 0 < η / 3 by positivity)
  obtain ⟨Cφ, hCφ, hφsum⟩ := sum_inv_totient_le (show 0 < η / 3 by positivity)
  refine ⟨Real.pi * (Cd * Cφ) ^ 2 * Cφ, by positivity, fun X P D lam K hX hP hPX hDX h2PP hK hlam_bd hlam_sup => ?_⟩
  have hX0 : 0 < X := by linarith
  let amp : ℕ × ℕ → ℂ := fun i => ∑ d ∈ Finset.Icc 1 D, (lam d : ℂ) * arcAmp d i.1 i.2
  let W : ℕ × ℕ → ℝ → ℂ := fun i b => amp i / (((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I)
  have hden_cont : Continuous (fun b : ℝ => ((X⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * I) := by fun_prop
  have hW_cont : ∀ i, Continuous (W i) := fun i =>
    (continuous_const : Continuous (fun _ : ℝ => amp i)).div hden_cont (phase_den_ne hX0)
  have hV_eq : V_comb X P D lam = arcModel2 X P P W := by
    funext x
    unfold V_comb V_ap arcModel2 arcTerm2 majorProfile_ap W amp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun d _ => by ring
    · simp
  rw [hV_eq, arcModel2_energy X P P W hW_cont hX0 (Nat.cast_nonneg P) h2PP]
  have hterm_bd : ∀ i ∈ majorArcIndices P,
      (∫ t in -(arcWidth X P i.1)..arcWidth X P i.1, ‖W i t‖ ^ 2) ≤
        (Real.pi * X * (Cd * Cφ * K * X ^ (2 * η / 3)) ^ 2) / (i.1.totient : ℝ) ^ 2 := by
    intro i hi
    obtain ⟨hq, hqP, _, hcop⟩ := mem_majorArcIndices.mp hi
    have hqX : (i.1 : ℝ) ≤ X := (Nat.cast_le.mpr hqP).trans hPX
    have hw_nn : 0 ≤ arcWidth X P i.1 := by unfold arcWidth; positivity
    have hpt : ∀ t ∈ Set.uIcc (-(arcWidth X P i.1)) (arcWidth X P i.1),
        ‖W i t‖ ^ 2 = ‖amp i‖ ^ 2 * ‖majorProfile X 1 t‖ ^ 2 := by
      intro t _
      dsimp only [W]; unfold majorProfile
      rw [norm_div, norm_div, norm_div, div_pow, div_pow]
      have h1 : ‖((moebius 1 : ℤ) : ℂ)‖ = 1 := by simp
      have h2 : ‖((Nat.totient 1 : ℕ) : ℂ)‖ = 1 := by simp
      rw [h1, h2, div_one, one_pow]; ring
    have heq_int : (∫ t in -(arcWidth X P i.1)..arcWidth X P i.1, ‖W i t‖ ^ 2) =
        ‖amp i‖ ^ 2 * ∫ t in -(arcWidth X P i.1)..arcWidth X P i.1, ‖majorProfile X 1 t‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr hpt
    rw [heq_int]
    have hbase := majorProfile_interval_energy hX0 one_pos hw_nn
    simp only [Nat.totient_one, Nat.cast_one, one_pow, div_one] at hbase
    have hamp := energy_V_comb_amp_bd hη hCd hX hdiv hφsum hq hcop hqX hDX hK hlam_bd hlam_sup
    have hamp_sq := pow_le_pow_left₀ (norm_nonneg _) hamp 2
    rw [div_pow] at hamp_sq
    calc ‖amp i‖ ^ 2 * (∫ t in -(arcWidth X P i.1)..arcWidth X P i.1, ‖majorProfile X 1 t‖ ^ 2)
        ≤ ((Cd * Cφ * K * X ^ (2 * η / 3)) ^ 2 / (i.1.totient : ℝ) ^ 2) * (Real.pi * X) :=
          mul_le_mul hamp_sq hbase (intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm_bd).trans ?_
  rw [sum_arcIndices]
  have hsum_q : (∑ q ∈ Finset.Icc 1 P, ∑ _a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        (Real.pi * X * (Cd * Cφ * K * X ^ (2 * η / 3)) ^ 2) / (q.totient : ℝ) ^ 2) =
      (Real.pi * X * (Cd * Cφ * K * X ^ (2 * η / 3)) ^ 2) * ∑ q ∈ Finset.Icc 1 P, (q.totient : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_pos : 0 < q := (Finset.mem_Icc.mp hq).1
    have hqφ : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
    have hcard : ((Finset.range q).filter (fun a => a.Coprime q)).card = q.totient := by
      unfold Nat.totient; congr 1; ext a; simp [Nat.coprime_comm]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp [hqφ.ne']
  rw [hsum_q]
  have hP_sum := hφsum P X hX hPX
  have hpow_comb : X * (X ^ (2 * η / 3)) ^ 2 * X ^ (η / 3) ≤ X ^ (1 + 2 * η) := by
    rw [← Real.rpow_natCast (X ^ (2 * η / 3)) 2, ← Real.rpow_mul hX0.le,
      ← Real.rpow_one_add' hX0.le (by positivity), ← Real.rpow_add hX0]
    refine Real.rpow_le_rpow_of_exponent_le hX ?_
    push_cast; linarith
  calc (Real.pi * X * (Cd * Cφ * K * X ^ (2 * η / 3)) ^ 2) * ∑ q ∈ Finset.Icc 1 P, (q.totient : ℝ)⁻¹
      ≤ (Real.pi * X * (Cd * Cφ * K * X ^ (2 * η / 3)) ^ 2) * (Cφ * X ^ (η / 3)) :=
        mul_le_mul_of_nonneg_left hP_sum (by positivity)
    _ = Real.pi * (Cd * Cφ) ^ 2 * Cφ * K ^ 2 * (X * (X ^ (2 * η / 3)) ^ 2 * X ^ (η / 3)) := by ring
    _ ≤ Real.pi * (Cd * Cφ) ^ 2 * Cφ * K ^ 2 * X ^ (1 + 2 * η) :=
        mul_le_mul_of_nonneg_left hpow_comb (by positivity)

/-! ### Section 6B: Window Bilinear Error, Prime-Power Comparison, and Final Theorem -/

private lemma window_sieve_L2_error (hGRH : WindowL2.GRHyp) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ C_err : ℝ, 0 < C_err ∧ ∀ (X : ℝ) (N M P D X0 : ℕ) (lam1 lam2 : ℕ → ℝ) (K1 K2 : ℝ),
      1 ≤ X → 0 < N → 0 < P → 4 * P ≤ M → 4 * (M : ℝ) * P ≤ X → (D : ℝ) * (M : ℝ) ≤ X →
      (N : ℝ) ≤ X → (M : ℝ) ^ 2 ≤ (N : ℝ) → 0 < K1 → 0 < K2 →
      (∀ d, |lam1 d| ≤ K1) → (∀ d, |lam2 d| ≤ K2) →
      (∀ d, lam1 d ≠ 0 → 1 ≤ d ∧ d ≤ D ∧ Squarefree d ∧ d.Coprime 2) →
      (∀ d, lam2 d ≠ 0 → 1 ≤ d ∧ d ≤ D ∧ Squarefree d ∧ d.Coprime 2) →
      ∑ k ∈ Finset.range N,
        ‖fourierCoeff (fun t => F_comb D lam1 X t * F_comb D lam2 X t) ((X0 + k : ℕ) : ℤ) -
          fourierCoeff (fun t => V_comb X P D lam1 t * V_comb X P D lam2 t) ((X0 + k : ℕ) : ℤ)‖ ^ 2 ≤
        C_err * K1 ^ 2 * K2 ^ 2 * (N : ℝ) * (D : ℝ) ^ 2 * X ^ (2 + 5 * η) / (P : ℝ) := by
  obtain ⟨Cloc, hCloc, hloc⟩ := local_energy_comb hGRH hη hη'
  obtain ⟨CF, hCF, hEF⟩ := energy_F_comb hη (by linarith)
  obtain ⟨CV, hCV, hEV⟩ := energy_V_comb hη
  refine ⟨28 * Cloc * (CF + CV), by positivity, ?_⟩
  intro X N M P D X0 lam1 lam2 K1 K2 hX hN hP hPM hMX hDMX hNX hMN hK1 hK2 hbd1 hbd2 hsup1 hsup2
  have hX0 : 0 < X := by linarith
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM0 : 0 < M := by omega
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM0
  have hPr : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hPX : (P : ℝ) ≤ X := by nlinarith
  have hDX : (D : ℝ) ≤ X := by nlinarith
  have h2PP : 2 * (P : ℝ) * P < X := by
    have h4 : 4 * (P : ℝ) ≤ M := by exact_mod_cast hPM
    nlinarith
  have hXδ : 1 ≤ X * (1 / (N : ℝ)) := by rw [mul_one_div, le_div_iff₀ hNr, one_mul]; exact hNX
  have hδM : (1 / (N : ℝ)) * (M : ℝ) ^ 2 ≤ 1 := by rw [one_div_mul_eq_div, div_le_one hNr]; exact hMN
  let F1 := F_comb D lam1 X
  let F2 := F_comb D lam2 X
  let V1 := V_comb X P D lam1
  let V2 := V_comb X P D lam2
  have hF1_m : MemLp F1 2 haarAddCircle := F_comb_memLp D lam1 hX
  have hF2_m : MemLp F2 2 haarAddCircle := F_comb_memLp D lam2 hX
  have hV1_m : MemLp V1 2 haarAddCircle := V_comb_memLp hX0 P D lam1 2
  have hV2_m : MemLp V2 2 haarAddCircle := V_comb_memLp hX0 P D lam2 2
  have hF1_ms : Measurable F1 := (F_comb_continuous D lam1 hX).measurable
  have hF2_ms : Measurable F2 := (F_comb_continuous D lam2 hX).measurable
  have hV1_ms : Measurable V1 := V_comb_measurable hX0 P D lam1
  have hV2_ms : Measurable V2 := V_comb_measurable hX0 P D lam2
  have hsplit_coeff : ∀ k : ℕ,
      fourierCoeff (fun t => F1 t * F2 t) ((X0 + k : ℕ) : ℤ) -
        fourierCoeff (fun t => V1 t * V2 t) ((X0 + k : ℕ) : ℤ) =
      fourierCoeff (fun t => (F1 t - V1 t) * F2 t) ((X0 + k : ℕ) : ℤ) +
        fourierCoeff (fun t => (F2 t - V2 t) * V1 t) ((X0 + k : ℕ) : ℤ) := by
    intro k
    have hi1 : Integrable (fun t => F1 t * F2 t) haarAddCircle := memLp_one_iff_integrable.mp (hF1_m.fun_mul hF2_m)
    have hi2 : Integrable (fun t => V1 t * V2 t) haarAddCircle := memLp_one_iff_integrable.mp (hV1_m.fun_mul hV2_m)
    have hi3 : Integrable (fun t => (F1 t - V1 t) * F2 t) haarAddCircle := memLp_one_iff_integrable.mp ((hF1_m.sub hV1_m).fun_mul hF2_m)
    have hi4 : Integrable (fun t => (F2 t - V2 t) * V1 t) haarAddCircle := memLp_one_iff_integrable.mp ((hF2_m.sub hV2_m).fun_mul hV1_m)
    simp only [fourierCoeff]
    rw [← integral_sub (hi1.fourier_smul _) (hi2.fourier_smul _), ← integral_add (hi3.fourier_smul _) (hi4.fourier_smul _)]
    congr 1; funext t; simp only [smul_eq_mul]; ring
  have hsq_split : (∑ k ∈ Finset.range N, ‖fourierCoeff (fun t => F1 t * F2 t) ((X0 + k : ℕ) : ℤ) -
        fourierCoeff (fun t => V1 t * V2 t) ((X0 + k : ℕ) : ℤ)‖ ^ 2) ≤
      2 * (∑ k ∈ Finset.range N, ‖fourierCoeff (fun t => (F1 t - V1 t) * F2 t) ((X0 + k : ℕ) : ℤ)‖ ^ 2) +
      2 * (∑ k ∈ Finset.range N, ‖fourierCoeff (fun t => (F2 t - V2 t) * V1 t) ((X0 + k : ℕ) : ℤ)‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hsplit_coeff k]
    let u : ℂ := fourierCoeff (fun t => (F1 t - V1 t) * F2 t) ((X0 + k : ℕ) : ℤ)
    let v : ℂ := fourierCoeff (fun t => (F2 t - V2 t) * V1 t) ((X0 + k : ℕ) : ℤ)
    have h1 := pow_le_pow_left₀ (norm_nonneg (u + v)) (norm_add_le u v) 2
    nlinarith only [h1, sq_nonneg (‖u‖ - ‖v‖)]
  by_cases hD0 : D = 0
  · subst hD0
    have hF10 : F1 = 0 := by funext x; simp [F1, F_comb]
    have hV10 : V1 = 0 := by funext x; simp [V1, V_comb]
    have hzero : ∀ k ∈ Finset.range N, ‖fourierCoeff (fun t => F1 t * F2 t) ((X0 + k : ℕ) : ℤ) -
        fourierCoeff (fun t => V1 t * V2 t) ((X0 + k : ℕ) : ℤ)‖ ^ 2 = 0 := by
      intro k _; rw [hF10, hV10]; simp [fourierCoeff]
    rw [Finset.sum_eq_zero hzero]; positivity
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
  have hB1_pos : 0 < Cloc * K1 ^ 2 * (D : ℝ) ^ 2 * X ^ (1 + 3 * η) / (P : ℝ) := by positivity
  have hB2_pos : 0 < Cloc * K2 ^ 2 * (D : ℝ) ^ 2 * X ^ (1 + 3 * η) / (P : ℝ) := by positivity
  have hloc1 := hloc X (1 / (N : ℝ)) M P D lam1 K1 hX hP hPM hMX hDMX hXδ hδM hK1.le hbd1 hsup1
  have hloc2 := hloc X (1 / (N : ℝ)) M P D lam2 K2 hX hP hPM hMX hDMX hXδ hδM hK2.le hbd2 hsup2
  have hE_F2 := hEF X D lam2 K2 hX hK2.le hbd2
  have hE_V1 := hEV X P D lam1 K1 hX hP hPX hDX h2PP hK1.le hbd1 hsup1
  have hwin1 := window_bilinear (fun t => F1 t - V1 t) F2 (hF1_m.sub hV1_m) hF2_m (hF1_ms.sub hV1_ms)
    hN X0 hB1_pos hloc1 hE_F2
  have hwin2 := window_bilinear (fun t => F2 t - V2 t) V1 (hF2_m.sub hV2_m) hV1_m (hF2_ms.sub hV2_ms)
    hN X0 hB2_pos hloc2 hE_V1
  have hXe1 : X ^ (1 + 3 * η) * X ^ (1 + η) ≤ X ^ (2 + 5 * η) := by
    rw [← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hXe2 : X ^ (1 + 3 * η) * X ^ (1 + 2 * η) = X ^ (2 + 5 * η) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have ht1 : 2 * (14 * (N : ℝ) * (Cloc * K1 ^ 2 * (D : ℝ) ^ 2 * X ^ (1 + 3 * η) / (P : ℝ)) * (CF * K2 ^ 2 * X ^ (1 + η))) ≤
      28 * Cloc * CF * K1 ^ 2 * K2 ^ 2 * (N : ℝ) * (D : ℝ) ^ 2 * X ^ (2 + 5 * η) / (P : ℝ) := by
    have hrew : 2 * (14 * (N : ℝ) * (Cloc * K1 ^ 2 * (D : ℝ) ^ 2 * X ^ (1 + 3 * η) / (P : ℝ)) * (CF * K2 ^ 2 * X ^ (1 + η))) =
        (28 * Cloc * CF * K1 ^ 2 * K2 ^ 2 * (N : ℝ) * (D : ℝ) ^ 2 / (P : ℝ)) * (X ^ (1 + 3 * η) * X ^ (1 + η)) := by ring
    rw [hrew]
    calc _ ≤ (28 * Cloc * CF * K1 ^ 2 * K2 ^ 2 * (N : ℝ) * (D : ℝ) ^ 2 / (P : ℝ)) * X ^ (2 + 5 * η) :=
          mul_le_mul_of_nonneg_left hXe1 (by positivity)
      _ = _ := by ring
  have ht2 : 2 * (14 * (N : ℝ) * (Cloc * K2 ^ 2 * (D : ℝ) ^ 2 * X ^ (1 + 3 * η) / (P : ℝ)) * (CV * K1 ^ 2 * X ^ (1 + 2 * η))) =
      28 * Cloc * CV * K1 ^ 2 * K2 ^ 2 * (N : ℝ) * (D : ℝ) ^ 2 * X ^ (2 + 5 * η) / (P : ℝ) := by
    calc _ = (28 * Cloc * CV * K1 ^ 2 * K2 ^ 2 * (N : ℝ) * (D : ℝ) ^ 2 / (P : ℝ)) * (X ^ (1 + 3 * η) * X ^ (1 + 2 * η)) := by ring
      _ = (28 * Cloc * CV * K1 ^ 2 * K2 ^ 2 * (N : ℝ) * (D : ℝ) ^ 2 / (P : ℝ)) * X ^ (2 + 5 * η) := by rw [hXe2]
      _ = _ := by ring
  refine hsq_split.trans ?_
  calc 2 * (∑ k ∈ Finset.range N, ‖fourierCoeff (fun t => (F1 t - V1 t) * F2 t) ((X0 + k : ℕ) : ℤ)‖ ^ 2) +
        2 * (∑ k ∈ Finset.range N, ‖fourierCoeff (fun t => (F2 t - V2 t) * V1 t) ((X0 + k : ℕ) : ℤ)‖ ^ 2)
      ≤ 2 * (14 * (N : ℝ) * (Cloc * K1 ^ 2 * (D : ℝ) ^ 2 * X ^ (1 + 3 * η) / (P : ℝ)) * (CF * K2 ^ 2 * X ^ (1 + η))) +
        2 * (14 * (N : ℝ) * (Cloc * K2 ^ 2 * (D : ℝ) ^ 2 * X ^ (1 + 3 * η) / (P : ℝ)) * (CV * K1 ^ 2 * X ^ (1 + 2 * η))) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hwin1 (by norm_num)) (mul_le_mul_of_nonneg_left hwin2 (by norm_num))
    _ ≤ 28 * Cloc * CF * K1 ^ 2 * K2 ^ 2 * (N : ℝ) * (D : ℝ) ^ 2 * X ^ (2 + 5 * η) / (P : ℝ) +
        28 * Cloc * CV * K1 ^ 2 * K2 ^ 2 * (N : ℝ) * (D : ℝ) ^ 2 * X ^ (2 + 5 * η) / (P : ℝ) := by
        exact add_le_add ht1 ht2.le
    _ = _ := by ring

private lemma prime_power_not_prime_card_le (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)).card ≤
      (Nat.sqrt n + 1) * (Nat.log 2 n + 1) := by
  let S := (Finset.range (n + 1)).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)
  let dom := Finset.range (Nat.sqrt n + 1) ×ˢ Finset.range (Nat.log 2 n + 1)
  have hsub : S ⊆ dom.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2) := by
    intro m hm
    obtain ⟨hmr, hpp, hnp⟩ := Finset.mem_filter.mp hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmr)
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, e, hp, he_pos, rfl⟩ := hpp
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      subst he1; rw [pow_one] at hnp; exact hnp hp
    have hp_sq : p * p ≤ n := (show p * p = p ^ 2 by ring) ▸ (Nat.pow_le_pow_right hp.pos he2).trans hmn
    have hp_le : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr hp_sq
    have h2e : 2 ^ e ≤ n := (Nat.pow_le_pow_left hp.two_le e).trans hmn
    have he_le : e ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h2e
    exact Finset.mem_image.mpr ⟨(p, e), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le), Finset.mem_range.mpr (Nat.lt_succ_of_le he_le)⟩, rfl⟩
  calc S.card ≤ (dom.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2)).card := Finset.card_le_card hsub
    _ ≤ dom.card := Finset.card_image_le
    _ = (Nat.sqrt n + 1) * (Nat.log 2 n + 1) := by simp [dom]

private lemma prime_gt3_mod6 {p : ℕ} (hp : Nat.Prime p) (h3 : 3 < p) :
    p.mod 6 = 1 ∨ p.mod 6 = 5 := by
  have h2nd : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have h3nd : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  have hdiv : p = 6 * (p / 6) + p.mod 6 := (Nat.div_add_mod p 6).symm
  have hlt : p.mod 6 < 6 := Nat.mod_lt p (by norm_num)
  by_contra h
  have hcases : p.mod 6 = 0 ∨ p.mod 6 = 2 ∨ p.mod 6 = 3 ∨ p.mod 6 = 4 := by omega
  rcases hcases with h0 | h2 | h3' | h4
  · exact h2nd ⟨3 * (p / 6), by omega⟩
  · exact h2nd ⟨3 * (p / 6) + 1, by omega⟩
  · exact h3nd ⟨2 * (p / 6) + 1, by omega⟩
  · exact h2nd ⟨3 * (p / 6) + 2, by omega⟩

private lemma sieved_mangoldt_upper_vs_R (n z : ℕ) (hmod6 : n.mod 6 = 4) (hn4 : 4 ≤ n) :
    let P5z := (primesUpTo z).filter (fun p => 5 ≤ p)
    let R_cnt := ({k ∈ Finset.range (n + 1) |
      Nat.Prime k ∧ z < (k + 2).minFac ∧ Nat.Prime (n - k) ∧ z < (n - k + 2).minFac}).card
    (∑ k ∈ Finset.range (n + 1),
        if ∀ p ∈ P5z, ¬ p ∣ k + 2 ∧ ¬ p ∣ n - k + 2 then vonMangoldt k * vonMangoldt (n - k) else 0) ≤
      (Real.log (n : ℝ)) ^ 2 * (R_cnt : ℝ) +
        2 * (4 + ((Nat.sqrt n + 1) * (Nat.log 2 n + 1) : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
  intro P5z R_cnt
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hvm_le : ∀ m : ℕ, m ≤ n → vonMangoldt m ≤ Real.log (n : ℝ) := by
    intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [ArithmeticFunction.map_zero]; exact hlog_nn
    · exact (ArithmeticFunction.vonMangoldt_le_log (n := m)).trans
        (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm0) (by exact_mod_cast hm))
  let Good := (Finset.range (n + 1)).filter fun k =>
    Nat.Prime k ∧ Nat.Prime (n - k) ∧ 3 < k ∧ 3 < n - k ∧ ∀ p ∈ P5z, ¬ p ∣ k + 2 ∧ ¬ p ∣ n - k + 2
  let Bad := (Finset.range (n + 1)).filter fun k =>
    IsPrimePow k ∧ IsPrimePow (n - k) ∧ ¬ (Nat.Prime k ∧ Nat.Prime (n - k) ∧ 3 < k ∧ 3 < n - k)
  have hGood_sub : Good ⊆ {k ∈ Finset.range (n + 1) |
      Nat.Prime k ∧ z < (k + 2).minFac ∧ Nat.Prime (n - k) ∧ z < (n - k + 2).minFac} := by
    intro k hk
    obtain ⟨hkr, hpk, hpnk, hk3, hnk3, hsieve⟩ := Finset.mem_filter.mp hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    have hkm := prime_gt3_mod6 hpk hk3
    have hnkm := prime_gt3_mod6 hpnk hnk3
    have hdiv_n : n = 6 * (n / 6) + n.mod 6 := (Nat.div_add_mod n 6).symm
    have hdiv_k : k = 6 * (k / 6) + k.mod 6 := (Nat.div_add_mod k 6).symm
    have hdiv_nk : n - k = 6 * ((n - k) / 6) + (n - k).mod 6 := (Nat.div_add_mod (n - k) 6).symm
    have hmod5 : k.mod 6 = 5 ∧ (n - k).mod 6 = 5 := by
      rcases hkm with h1 | h1 <;> rcases hnkm with h2 | h2 <;> omega
    have hmin_gt : ∀ m : ℕ, m.mod 6 = 5 → (∀ p ∈ P5z, ¬ p ∣ m + 2) → z < (m + 2).minFac := by
      intro m hm5 hns
      have hm2_ne1 : m + 2 ≠ 1 := by omega
      have hmp : (m + 2).minFac.Prime := Nat.minFac_prime hm2_ne1
      have hmdvd : (m + 2).minFac ∣ m + 2 := Nat.minFac_dvd (m + 2)
      have hdiv_m : m = 6 * (m / 6) + m.mod 6 := (Nat.div_add_mod m 6).symm
      have h2nd : ¬ 2 ∣ m + 2 := by omega
      have h3nd : ¬ 3 ∣ m + 2 := by omega
      have hge5 : 5 ≤ (m + 2).minFac := by
        have h2 := hmp.two_le
        have hne2 : (m + 2).minFac ≠ 2 := fun h => h2nd (Nat.dvd_trans (dvd_of_eq h.symm) hmdvd)
        have hne3 : (m + 2).minFac ≠ 3 := fun h => h3nd (Nat.dvd_trans (dvd_of_eq h.symm) hmdvd)
        have hne4 : (m + 2).minFac ≠ 4 := fun h => by rw [h] at hmp; norm_num at hmp
        omega
      by_contra hle
      exact hns (m + 2).minFac (Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨hmp, by omega⟩, hge5⟩) hmdvd
    exact Finset.mem_filter.mpr ⟨hkr, hpk, hmin_gt k hmod5.1 (fun p hp => (hsieve p hp).1),
      hpnk, hmin_gt (n - k) hmod5.2 (fun p hp => (hsieve p hp).2)⟩
  have hBad_card : (Bad.card : ℝ) ≤ 2 * (4 + ((Nat.sqrt n + 1) * (Nat.log 2 n + 1) : ℝ)) := by
    let B0 := (Finset.range (n + 1)).filter fun m => (IsPrimePow m ∧ ¬ Nat.Prime m) ∨ m ≤ 3
    let B1 := B0.image (fun m => n - m)
    have hBad_sub : Bad ⊆ B0 ∪ B1 := by
      intro k hk
      obtain ⟨hkr, hpp1, hpp2, hnot⟩ := Finset.mem_filter.mp hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
      by_cases h1 : ¬ Nat.Prime k ∨ k ≤ 3
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkr, ?_⟩)
        rcases h1 with hnp | hle3
        · exact Or.inl ⟨hpp1, hnp⟩
        · exact Or.inr hle3
      · push Not at h1
        have h2 : ¬ Nat.Prime (n - k) ∨ n - k ≤ 3 := by
          by_contra hc; push Not at hc; exact hnot ⟨h1.1, hc.1, h1.2, hc.2⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n - k, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩)
        rcases h2 with hnp | hle3
        · exact Or.inl ⟨hpp2, hnp⟩
        · exact Or.inr hle3
    have hB0_sub : B0 ⊆ ((Finset.range (n + 1)).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)) ∪ Finset.range 4 := by
      intro m hm
      obtain ⟨hmr, hcond⟩ := Finset.mem_filter.mp hm
      rcases hcond with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmr, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    have hB0_card : B0.card ≤ (Nat.sqrt n + 1) * (Nat.log 2 n + 1) + 4 := by
      calc B0.card ≤ (((Finset.range (n + 1)).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)) ∪ Finset.range 4).card :=
            Finset.card_le_card hB0_sub
        _ ≤ ((Finset.range (n + 1)).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)).card + (Finset.range 4).card :=
            Finset.card_union_le _ _
        _ ≤ (Nat.sqrt n + 1) * (Nat.log 2 n + 1) + 4 := by
            rw [Finset.card_range]; exact Nat.add_le_add_right (prime_power_not_prime_card_le n) 4
    have hBad_nat : Bad.card ≤ 2 * (4 + (Nat.sqrt n + 1) * (Nat.log 2 n + 1)) := by
      calc Bad.card ≤ (B0 ∪ B1).card := Finset.card_le_card hBad_sub
        _ ≤ B0.card + B1.card := Finset.card_union_le _ _
        _ ≤ B0.card + B0.card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ 2 * (4 + (Nat.sqrt n + 1) * (Nat.log 2 n + 1)) := by omega
    exact_mod_cast hBad_nat
  have hpt_le : ∀ k ∈ Finset.range (n + 1),
      (if ∀ p ∈ P5z, ¬ p ∣ k + 2 ∧ ¬ p ∣ n - k + 2 then vonMangoldt k * vonMangoldt (n - k) else 0) ≤
      (if k ∈ Good then (Real.log (n : ℝ)) ^ 2 else 0) + (if k ∈ Bad then (Real.log (n : ℝ)) ^ 2 else 0) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hs : ∀ p ∈ P5z, ¬ p ∣ k + 2 ∧ ¬ p ∣ n - k + 2
    · rw [ite_eq_left hs]
      by_cases hpp : IsPrimePow k ∧ IsPrimePow (n - k)
      · have hprod_le : vonMangoldt k * vonMangoldt (n - k) ≤ (Real.log (n : ℝ)) ^ 2 := by
          rw [sq]; exact mul_le_mul (hvm_le k hkn) (hvm_le (n - k) (Nat.sub_le n k)) vonMangoldt_nonneg hlog_nn
        by_cases hgood : Nat.Prime k ∧ Nat.Prime (n - k) ∧ 3 < k ∧ 3 < n - k
        · have hmem : k ∈ Good := Finset.mem_filter.mpr ⟨hk, hgood.1, hgood.2.1, hgood.2.2.1, hgood.2.2.2, hs⟩
          rw [ite_eq_left hmem]
          have : 0 ≤ if k ∈ Bad then (Real.log (n : ℝ)) ^ 2 else 0 := by split_ifs <;> positivity
          linarith
        · have hmem : k ∈ Bad := Finset.mem_filter.mpr ⟨hk, hpp.1, hpp.2, hgood⟩
          rw [ite_eq_left hmem]
          have : 0 ≤ if k ∈ Good then (Real.log (n : ℝ)) ^ 2 else 0 := by split_ifs <;> positivity
          linarith
      · have h0 : vonMangoldt k * vonMangoldt (n - k) = 0 := by
          by_cases h1 : IsPrimePow k
          · have h2 : ¬ IsPrimePow (n - k) := fun h => hpp ⟨h1, h⟩
            rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h2, mul_zero]
          · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h1, zero_mul]
        rw [h0]; split_ifs <;> positivity
    · rw [ite_eq_right hs]; split_ifs <;> positivity
  refine (Finset.sum_le_sum hpt_le).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hfG : (Finset.range (n + 1)).filter (fun k => k ∈ Good) = Good := by
    ext k; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
  have hfB : (Finset.range (n + 1)).filter (fun k => k ∈ Bad) = Bad := by
    ext k; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
  rw [hfG, hfB, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hGc : (Good.card : ℝ) ≤ (R_cnt : ℝ) := by exact_mod_cast Finset.card_le_card hGood_sub
  calc (Good.card : ℝ) * (Real.log (n : ℝ)) ^ 2 + (Bad.card : ℝ) * (Real.log (n : ℝ)) ^ 2
      ≤ (R_cnt : ℝ) * (Real.log (n : ℝ)) ^ 2 +
          (2 * (4 + ((Nat.sqrt n + 1) * (Nat.log 2 n + 1) : ℝ))) * (Real.log (n : ℝ)) ^ 2 := by
        exact add_le_add (mul_le_mul_of_nonneg_right hGc (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hBad_card (sq_nonneg _))
    _ = _ := by ring

private lemma localTerm_add_one_nonneg (n : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    0 ≤ 1 + localTerm n p := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  unfold localTerm; split_ifs
  · have : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hpR]
    positivity
  · rw [neg_div]
    have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith only [hpR]
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := (div_le_one (by linarith only [hsq])).mpr hsq
    linarith only [this]

private lemma pointwise_margin_to_fourier {B1 X P D n : ℕ} {c_sing C_tail : ℝ}
    (hc_sing : 0 < c_sing) (hX16 : 16 ≤ X) (hXn : X ≤ n) (hn2X : n ≤ 2 * X) (hmod6 : n.mod 6 = 4)
    (hP2 : 2 ≤ P)
    (hsmall : 2 * (P : ℝ) * P < (X : ℝ))
    (htail : ∀ (P0 z0 n0 : ℕ), 2 ≤ P0 → z0 ≤ P0 → 1 ≤ n0 →
      let P5z := (primesUpTo z0).filter (fun p => 5 ≤ p)
      (∑ s1 ∈ P5z.powerset, ∑ s2 ∈ P5z.powerset, ∑ S ∈ (primesThrough P0).powerset,
        (Real.sqrt (modulusOf S) / (((modulusOf s1).totient : ℝ) * ((modulusOf s2).totient : ℝ))) *
          |∏ p ∈ S, pairLocalTerm (modulusOf s1) (modulusOf s2) n0 p|) ≤
        C_tail * (Real.log (P0 : ℝ)) ^ 9 * ((n0 * (n0 + 2) * (n0 + 4) : ℕ) : ℝ) ^ (1 / 64 : ℝ))
    (hzP : X.sqrt.sqrt.sqrt.sqrt.sqrt ≤ P)
    {lamU lamL : ℕ → ℝ}
    (hU_sup : ∀ d, lamU d ≠ 0 → 1 ≤ d ∧ d ≤ D ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, 5 ≤ p ∧ p ≤ X.sqrt.sqrt.sqrt.sqrt.sqrt)
    (hL_sup : ∀ d, lamL d ≠ 0 → 1 ≤ d ∧ d ≤ D ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, 5 ≤ p ∧ p ≤ X.sqrt.sqrt.sqrt.sqrt.sqrt)
    (hU_bd : ∀ d, |lamU d| ≤ 1) (hL_bd : ∀ d, |lamL d| ≤ 3)
    (hpt_sieve : ∀ a b : ℕ,
      evalDivisor D lamL (a + 2) * evalDivisor D lamU (b + 2) +
      evalDivisor D lamU (a + 2) * evalDivisor D lamL (b + 2) -
      evalDivisor D lamU (a + 2) * evalDivisor D lamU (b + 2) ≤
        if (∀ p ∈ (primesUpTo X.sqrt.sqrt.sqrt.sqrt.sqrt).filter (fun p => 5 ≤ p), ¬ p ∣ a + 2 ∧ ¬ p ∣ b + 2) then 1 else 0)
    (hexp_sieve : (1 / 10 : ℝ) * (∏ p ∈ (primesUpTo X.sqrt.sqrt.sqrt.sqrt.sqrt).filter (fun p => 5 ≤ p), (1 - wUnion n p)) ≤
      ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D,
        (lamL d1 * lamU d2 + lamU d1 * lamL d2 - lamU d1 * lamU d2) * hJoint n d1 d2)
    (hM_up : (({m ∈ Finset.range (n + 1) |
        X.sqrt.sqrt.sqrt.sqrt.sqrt < m.minFac ∧ X.sqrt.sqrt.sqrt.sqrt.sqrt < (m + 2).minFac ∧
        X.sqrt.sqrt.sqrt.sqrt.sqrt < (n - m).minFac ∧ X.sqrt.sqrt.sqrt.sqrt.sqrt < (n - m + 2).minFac}).card : ℝ) ≤
      5 * (n : ℝ) * ∏ p ∈ (primesUpTo X.sqrt.sqrt.sqrt.sqrt.sqrt).filter (fun p => B1 < p), (1 - nu4 n p))
    (hsing_lo : c_sing * (Real.log (X : ℝ)) ^ 2 *
        (∏ p ∈ (primesUpTo X.sqrt.sqrt.sqrt.sqrt.sqrt).filter (fun p => B1 < p), (1 - nu4 n p)) ≤
      (∏ p ∈ primesThrough P, (1 + localTerm n p)) *
        (∏ p ∈ (primesUpTo X.sqrt.sqrt.sqrt.sqrt.sqrt).filter (fun p => 5 ≤ p), (1 - wUnion n p)))
    (herr_small :
      2 * (4 + ((Nat.sqrt n + 1) * (Nat.log 2 n + 1) : ℝ)) * (Real.log (n : ℝ)) ^ 2 +
      7 * ((2 * (X : ℝ) + (n : ℝ) * Real.exp (-(n : ℝ) / (X : ℝ))) / Real.sqrt (P : ℝ)) *
        (C_tail * (Real.log (P : ℝ)) ^ 9 * ((n * (n + 2) * (n + 4) : ℕ) : ℝ) ^ (1 / 64 : ℝ)) ≤
      (1 / 20 : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / (X : ℝ)) * c_sing * (Real.log (X : ℝ)) ^ 2 *
        ∏ p ∈ (primesUpTo X.sqrt.sqrt.sqrt.sqrt.sqrt).filter (fun p => B1 < p), (1 - nu4 n p)) :
    let z := X.sqrt.sqrt.sqrt.sqrt.sqrt
    let lamW : ℕ → ℝ := fun d => 2 * lamL d - lamU d
    let M_cnt := ({m ∈ Finset.range (n + 1) | z < m.minFac ∧ z < (m + 2).minFac ∧ z < (n - m).minFac ∧ z < (n - m + 2).minFac}).card
    let R_cnt := ({k ∈ Finset.range (n + 1) | Nat.Prime k ∧ z < (k + 2).minFac ∧ Nat.Prime (n - k) ∧ z < (n - k + 2).minFac}).card
    4 * Real.exp (-2) * (Real.log (X : ℝ)) ^ 2 * Max.max (0 : ℝ) ((c_sing / 400) * (M_cnt : ℝ) - (R_cnt : ℝ)) ≤
      ‖fourierCoeff (fun x => F_comb D lamW (X : ℝ) x * F_comb D lamU (X : ℝ) x) (n : ℤ) -
        fourierCoeff (fun x => V_comb (X : ℝ) P D lamW x * V_comb (X : ℝ) P D lamU x) (n : ℤ)‖ := by
  intro z lamW M_cnt R_cnt
  let P5z := (primesUpTo z).filter (fun p => 5 ≤ p)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hX0 : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hn1 : 1 ≤ n := by omega
  have hW_bd : ∀ d, |lamW d| ≤ 7 := fun d => by
    dsimp only [lamW]
    calc |2 * lamL d - lamU d| ≤ |2 * lamL d| + |lamU d| := abs_sub _ _
      _ = 2 * |lamL d| + |lamU d| := by rw [abs_mul]; norm_num
      _ ≤ 2 * 3 + 1 := by linarith only [hL_bd d, hU_bd d]
      _ = 7 := by norm_num
  have hW_sup : ∀ d, lamW d ≠ 0 → 1 ≤ d ∧ d ≤ D ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, 5 ≤ p ∧ p ≤ z := fun d hd => by
    by_cases hL0 : lamL d ≠ 0
    · exact hL_sup d hL0
    · push Not at hL0
      have hU0 : lamU d ≠ 0 := fun hU0 => hd (by dsimp [lamW]; rw [hL0, hU0]; ring)
      exact hU_sup d hU0
  -- Step 1: Identify ∑ d1, d2, lamW d1 * lamU d2 * hJoint = symmetric sieve sum
  have hsym_hJoint :
      (∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, lamW d1 * lamU d2 * hJoint n d1 d2) =
      ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D,
        (lamL d1 * lamU d2 + lamU d1 * lamL d2 - lamU d1 * lamU d2) * hJoint n d1 d2 := by
    have hsw : (∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, lamU d1 * lamL d2 * hJoint n d1 d2) =
        ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, lamL d1 * lamU d2 * hJoint n d1 d2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
      rw [show hJoint n d2 d1 = hJoint n d1 d2 from hJointSet_symm n d2.primeFactors d1.primeFactors]; ring
    have hsplit1 : (∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, lamW d1 * lamU d2 * hJoint n d1 d2) =
        2 * (∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, lamL d1 * lamU d2 * hJoint n d1 d2) -
        ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, lamU d1 * lamU d2 * hJoint n d1 d2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d2 _ => by dsimp only [lamW]; ring
    have hsplit2 : (∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D,
          (lamL d1 * lamU d2 + lamU d1 * lamL d2 - lamU d1 * lamU d2) * hJoint n d1 d2) =
        (∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, lamL d1 * lamU d2 * hJoint n d1 d2) +
        (∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, lamU d1 * lamL d2 * hJoint n d1 d2) -
        ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, lamU d1 * lamU d2 * hJoint n d1 d2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d2 _ => by ring
    rw [hsplit1, hsplit2, hsw]; ring
  -- Step 2: Lower bound on MainTerm
  let e_n : ℝ := Real.exp (-(n : ℝ) / (X : ℝ))
  have he_nn : 0 < e_n := Real.exp_pos _
  have he_ge : Real.exp (-2) ≤ e_n := Real.exp_le_exp.mpr (by
    rw [le_div_iff₀ hX0]
    have h2X : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn2X
    linarith only [h2X])
  have he_le1 : e_n ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hX0.le)
  let MainTerm : ℝ := (n : ℝ) * e_n * (∏ p ∈ primesThrough P, (1 + localTerm n p)) *
    ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D, lamW d1 * lamU d2 * hJoint n d1 d2
  have hPT_nn : 0 ≤ ∏ p ∈ primesThrough P, (1 + localTerm n p) :=
    Finset.prod_nonneg fun p hp => localTerm_add_one_nonneg n (Finset.mem_filter.mp hp).2
  have hMain_ge : (1 / 10 : ℝ) * (n : ℝ) * e_n * c_sing * (Real.log (X : ℝ)) ^ 2 *
      (∏ p ∈ (primesUpTo z).filter (fun p => B1 < p), (1 - nu4 n p)) ≤ MainTerm := by
    dsimp only [MainTerm]
    rw [hsym_hJoint]
    calc (1 / 10 : ℝ) * (n : ℝ) * e_n * c_sing * (Real.log (X : ℝ)) ^ 2 *
          (∏ p ∈ (primesUpTo z).filter (fun p => B1 < p), (1 - nu4 n p))
        = (n : ℝ) * e_n * ((1 / 10 : ℝ) * (c_sing * (Real.log (X : ℝ)) ^ 2 *
            (∏ p ∈ (primesUpTo z).filter (fun p => B1 < p), (1 - nu4 n p)))) := by ring
      _ ≤ (n : ℝ) * e_n * ((1 / 10 : ℝ) * ((∏ p ∈ primesThrough P, (1 + localTerm n p)) *
            (∏ p ∈ P5z, (1 - wUnion n p)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsing_lo (by norm_num)) (by positivity)
      _ = (n : ℝ) * e_n * (∏ p ∈ primesThrough P, (1 + localTerm n p)) *
            ((1 / 10 : ℝ) * (∏ p ∈ P5z, (1 - wUnion n p))) := by ring
      _ ≤ (n : ℝ) * e_n * (∏ p ∈ primesThrough P, (1 + localTerm n p)) *
            ∑ d1 ∈ Finset.Icc 1 D, ∑ d2 ∈ Finset.Icc 1 D,
              (lamL d1 * lamU d2 + lamU d1 * lamL d2 - lamU d1 * lamU d2) * hJoint n d1 d2 :=
          mul_le_mul_of_nonneg_left hexp_sieve (mul_nonneg (by positivity) hPT_nn)
  -- Step 3: Upper bound on F_comb * F_comb coefficient via sieved_mangoldt_upper_vs_R
  let S_sieve : ℝ := ∑ k ∈ Finset.range (n + 1),
    evalDivisor D lamW (k + 2) * evalDivisor D lamU (n - k + 2) * (vonMangoldt k * vonMangoldt (n - k))
  have hS_sym : S_sieve = ∑ k ∈ Finset.range (n + 1),
      (evalDivisor D lamL (k + 2) * evalDivisor D lamU (n - k + 2) +
       evalDivisor D lamU (k + 2) * evalDivisor D lamL (n - k + 2) -
       evalDivisor D lamU (k + 2) * evalDivisor D lamU (n - k + 2)) * (vonMangoldt k * vonMangoldt (n - k)) := by
    have hsw : (∑ k ∈ Finset.range (n + 1),
          evalDivisor D lamU (k + 2) * evalDivisor D lamL (n - k + 2) * (vonMangoldt k * vonMangoldt (n - k))) =
        ∑ k ∈ Finset.range (n + 1),
          evalDivisor D lamL (k + 2) * evalDivisor D lamU (n - k + 2) * (vonMangoldt k * vonMangoldt (n - k)) := by
      refine Finset.sum_nbij (fun k => n - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 heq
        have h1 := Finset.mem_range.mp (Finset.mem_coe.mp hk1)
        have h2 := Finset.mem_range.mp (Finset.mem_coe.mp hk2)
        dsimp only at heq; omega
      · intro k hk
        have h1 := Finset.mem_range.mp (Finset.mem_coe.mp hk)
        exact ⟨n - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro k hk
        have h1 := Finset.mem_range.mp hk
        rw [show n - (n - k) = k by omega]; ring
    have hevW : ∀ m : ℕ, evalDivisor D lamW m = 2 * evalDivisor D lamL m - evalDivisor D lamU m := fun m => by
      unfold evalDivisor
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by dsimp only [lamW]; split_ifs <;> ring
    have h1 : S_sieve =
        2 * (∑ k ∈ Finset.range (n + 1),
          evalDivisor D lamL (k + 2) * evalDivisor D lamU (n - k + 2) * (vonMangoldt k * vonMangoldt (n - k))) -
        ∑ k ∈ Finset.range (n + 1),
          evalDivisor D lamU (k + 2) * evalDivisor D lamU (n - k + 2) * (vonMangoldt k * vonMangoldt (n - k)) := by
      dsimp only [S_sieve]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [hevW]; ring
    have h2 : (∑ k ∈ Finset.range (n + 1),
          (evalDivisor D lamL (k + 2) * evalDivisor D lamU (n - k + 2) +
           evalDivisor D lamU (k + 2) * evalDivisor D lamL (n - k + 2) -
           evalDivisor D lamU (k + 2) * evalDivisor D lamU (n - k + 2)) * (vonMangoldt k * vonMangoldt (n - k))) =
        (∑ k ∈ Finset.range (n + 1),
          evalDivisor D lamL (k + 2) * evalDivisor D lamU (n - k + 2) * (vonMangoldt k * vonMangoldt (n - k))) +
        (∑ k ∈ Finset.range (n + 1),
          evalDivisor D lamU (k + 2) * evalDivisor D lamL (n - k + 2) * (vonMangoldt k * vonMangoldt (n - k))) -
        ∑ k ∈ Finset.range (n + 1),
          evalDivisor D lamU (k + 2) * evalDivisor D lamU (n - k + 2) * (vonMangoldt k * vonMangoldt (n - k)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2, hsw]; ring
  have hS_le : S_sieve ≤ (Real.log (n : ℝ)) ^ 2 * (R_cnt : ℝ) +
      2 * (4 + ((Nat.sqrt n + 1) * (Nat.log 2 n + 1) : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
    rw [hS_sym]
    have h1 : (∑ k ∈ Finset.range (n + 1),
          (evalDivisor D lamL (k + 2) * evalDivisor D lamU (n - k + 2) +
           evalDivisor D lamU (k + 2) * evalDivisor D lamL (n - k + 2) -
           evalDivisor D lamU (k + 2) * evalDivisor D lamU (n - k + 2)) * (vonMangoldt k * vonMangoldt (n - k))) ≤
        ∑ k ∈ Finset.range (n + 1),
          if ∀ p ∈ P5z, ¬ p ∣ k + 2 ∧ ¬ p ∣ n - k + 2 then vonMangoldt k * vonMangoldt (n - k) else 0 := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hvm_nn : 0 ≤ vonMangoldt k * vonMangoldt (n - k) := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
      have hle := mul_le_mul_of_nonneg_right (hpt_sieve k (n - k)) hvm_nn
      simpa only [ite_mul, one_mul, zero_mul] using hle
    exact h1.trans (sieved_mangoldt_upper_vs_R n z hmod6 (by omega))
  have hlogn_le : (Real.log (n : ℝ)) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
    have hX16R : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
    have hlog2_le : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by linarith only [hX16R])
    have hlogn : Real.log (n : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have h1 : Real.log (n : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hn2X)
      rw [Real.log_mul (by norm_num) hX0.ne'] at h1
      linarith only [h1, hlog2_le]
    have hsq := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hn1)) hlogn 2
    linarith only [hsq]
  -- Step 4: Combine major_comb_coeff_approx and F_comb_mul_coeff
  have hV_approx := major_comb_coeff_approx htail hX0 hP2 hzP hn1 hsmall (by norm_num : (0 : ℝ) ≤ 7)
    (by norm_num : (0 : ℝ) ≤ 1) hW_bd hU_bd hW_sup hU_sup
  have hF_coeff := F_comb_mul_coeff D lamW lamU hX1 n
  let diff_re : ℝ := MainTerm - e_n * S_sieve
  have hnorm_ge : MainTerm - e_n * S_sieve -
      7 * ((2 * (X : ℝ) + (n : ℝ) * e_n) / Real.sqrt (P : ℝ)) *
        (C_tail * (Real.log (P : ℝ)) ^ 9 * ((n * (n + 2) * (n + 4) : ℕ) : ℝ) ^ (1 / 64 : ℝ)) ≤
      ‖fourierCoeff (fun x => F_comb D lamW (X : ℝ) x * F_comb D lamU (X : ℝ) x) (n : ℤ) -
        fourierCoeff (fun x => V_comb (X : ℝ) P D lamW x * V_comb (X : ℝ) P D lamU x) (n : ℤ)‖ := by
    have htri : ‖((MainTerm - e_n * S_sieve : ℝ) : ℂ)‖ ≤
        ‖fourierCoeff (fun x => F_comb D lamW (X : ℝ) x * F_comb D lamU (X : ℝ) x) (n : ℤ) -
          fourierCoeff (fun x => V_comb (X : ℝ) P D lamW x * V_comb (X : ℝ) P D lamU x) (n : ℤ)‖ +
        ‖fourierCoeff (fun x => V_comb (X : ℝ) P D lamW x * V_comb (X : ℝ) P D lamU x) (n : ℤ) - (MainTerm : ℂ)‖ := by
      have hid : ((MainTerm - e_n * S_sieve : ℝ) : ℂ) =
          -(fourierCoeff (fun x => F_comb D lamW (X : ℝ) x * F_comb D lamU (X : ℝ) x) (n : ℤ) -
            fourierCoeff (fun x => V_comb (X : ℝ) P D lamW x * V_comb (X : ℝ) P D lamU x) (n : ℤ)) -
          (fourierCoeff (fun x => V_comb (X : ℝ) P D lamW x * V_comb (X : ℝ) P D lamU x) (n : ℤ) - (MainTerm : ℂ)) := by
        rw [hF_coeff]; dsimp only [S_sieve, e_n]; push_cast; ring
      rw [hid]
      calc ‖-(fourierCoeff (fun x => F_comb D lamW (X : ℝ) x * F_comb D lamU (X : ℝ) x) (n : ℤ) -
              fourierCoeff (fun x => V_comb (X : ℝ) P D lamW x * V_comb (X : ℝ) P D lamU x) (n : ℤ)) -
            (fourierCoeff (fun x => V_comb (X : ℝ) P D lamW x * V_comb (X : ℝ) P D lamU x) (n : ℤ) - (MainTerm : ℂ))‖
          ≤ ‖-(fourierCoeff (fun x => F_comb D lamW (X : ℝ) x * F_comb D lamU (X : ℝ) x) (n : ℤ) -
              fourierCoeff (fun x => V_comb (X : ℝ) P D lamW x * V_comb (X : ℝ) P D lamU x) (n : ℤ))‖ +
            ‖fourierCoeff (fun x => V_comb (X : ℝ) P D lamW x * V_comb (X : ℝ) P D lamU x) (n : ℤ) - (MainTerm : ℂ)‖ :=
            norm_sub_le _ _
        _ = _ := by rw [norm_neg]
    have hre_le : MainTerm - e_n * S_sieve ≤ ‖((MainTerm - e_n * S_sieve : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    have hV' : ‖fourierCoeff (fun x => V_comb (X : ℝ) P D lamW x * V_comb (X : ℝ) P D lamU x) (n : ℤ) - (MainTerm : ℂ)‖ ≤
        7 * ((2 * (X : ℝ) + (n : ℝ) * e_n) / Real.sqrt (P : ℝ)) *
          (C_tail * (Real.log (P : ℝ)) ^ 9 * ((n * (n + 2) * (n + 4) : ℕ) : ℝ) ^ (1 / 64 : ℝ)) := by
      simpa only [mul_one] using hV_approx
    linarith only [hre_le, htri, hV']
  by_cases hpos : (c_sing / 400) * (M_cnt : ℝ) - (R_cnt : ℝ) ≤ 0
  · rw [max_eq_left hpos, mul_zero]; exact norm_nonneg _
  · push Not at hpos
    rw [max_eq_right hpos.le]
    have h1 : 4 * Real.exp (-2) * (Real.log (X : ℝ)) ^ 2 * ((c_sing / 400) * (M_cnt : ℝ) - (R_cnt : ℝ)) ≤
        4 * e_n * (Real.log (X : ℝ)) ^ 2 * ((c_sing / 400) * (M_cnt : ℝ) - (R_cnt : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_ge (by norm_num)) (sq_nonneg _)) hpos.le
    refine h1.trans ?_
    have hM_term : 4 * e_n * (Real.log (X : ℝ)) ^ 2 * ((c_sing / 400) * (M_cnt : ℝ)) ≤
        (1 / 20 : ℝ) * (n : ℝ) * e_n * c_sing * (Real.log (X : ℝ)) ^ 2 *
          ∏ p ∈ (primesUpTo z).filter (fun p => B1 < p), (1 - nu4 n p) := by
      have hmul := mul_le_mul_of_nonneg_left hM_up (show 0 ≤ e_n * c_sing * (Real.log (X : ℝ)) ^ 2 / 100 by positivity)
      linarith only [hmul]
    have hR_term : e_n * S_sieve ≤ 4 * e_n * (Real.log (X : ℝ)) ^ 2 * (R_cnt : ℝ) +
        2 * (4 + ((Nat.sqrt n + 1) * (Nat.log 2 n + 1) : ℝ)) * (Real.log (n : ℝ)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hS_le he_nn.le
      have h2 : e_n * ((Real.log (n : ℝ)) ^ 2 * (R_cnt : ℝ)) ≤ 4 * e_n * (Real.log (X : ℝ)) ^ 2 * (R_cnt : ℝ) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogn_le he_nn.le) (Nat.cast_nonneg R_cnt)
        linarith only [this]
      have h3 : e_n * (2 * (4 + ((Nat.sqrt n + 1) * (Nat.log 2 n + 1) : ℝ)) * (Real.log (n : ℝ)) ^ 2) ≤
          2 * (4 + ((Nat.sqrt n + 1) * (Nat.log 2 n + 1) : ℝ)) * (Real.log (n : ℝ)) ^ 2 :=
        mul_le_of_le_one_left (by positivity) he_le1
      linarith only [h1, h2, h3]
    linarith only [hMain_ge, hM_term, hR_term, herr_small, hnorm_ge]

private lemma main_asymptotic_thresholds {c_lo C_tail C_fin : ℝ}
    (hclo : 0 < c_lo) (hCtail : 0 < C_tail) (hCfin : 0 < C_fin) :
    ∃ (X_e1 X_e2 X_ew X_eP : ℝ),
      (∀ x : ℝ, X_e1 ≤ x →
        2 * (4 + (Real.sqrt (2 * x) + 1) * (Real.log (2 * x) / Real.log 2 + 1)) * (Real.log (2 * x)) ^ 2 ≤
          (c_lo / 2) * x / (Real.log x) ^ 2) ∧
      (∀ x : ℝ, X_e2 ≤ x →
        7 * (4 * x / (x ^ (1 / 8 : ℝ) / 5)) * (C_tail * (Real.log x) ^ 9 * (27 * x ^ 3) ^ (1 / 64 : ℝ)) ≤
          (c_lo / 2) * x / (Real.log x) ^ 2) ∧
      (∀ x : ℝ, X_ew ≤ x → C_fin * (Real.log x) ^ 4 ≤ x ^ (7 / 4000 : ℝ)) ∧
      (∀ x : ℝ, X_eP ≤ x →
        (x ^ (1 / 4 : ℝ) / 20 ≤ x ^ (1 / 4 : ℝ) / 16 - 2) ∧ (x ^ (1 / 32 : ℝ) ≤ x ^ (1 / 4 : ℝ) / 20)) := by
  have hev_err1 : ∀ᶠ x : ℝ in atTop,
      2 * (4 + (Real.sqrt (2 * x) + 1) * (Real.log (2 * x) / Real.log 2 + 1)) * (Real.log (2 * x)) ^ 2 ≤
        (c_lo / 2) * x / (Real.log x) ^ 2 := by
    have hlog := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)).bound (by positivity : 0 < c_lo / 1000)
    have hpow := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [hlog, hpow.eventually_ge_atTop 1000, eventually_ge_atTop (16 : ℝ)] with x hx hp hx16
    have hx0 : 0 < x := by linarith only [hx16]
    have hlx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (by linarith only [hx16, Real.exp_one_lt_d9])
    have hlx_pos : 0 < Real.log x := by linarith only [hlx]
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hl2x : Real.log (2 * x) ≤ 2 * Real.log x := by
      rw [Real.log_mul (by norm_num) hx0.ne']
      linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hx16] : (2 : ℝ) ≤ x)]
    have hlog2x_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith only [hx16])
    have hsq2x : Real.sqrt (2 * x) ≤ 2 * x ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow x]
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
    have h1 : Real.log (2 * x) / Real.log 2 + 1 ≤ 5 * Real.log x := by
      have h1a : Real.log (2 * x) / Real.log 2 ≤ 4 * Real.log x := by
        rw [div_le_iff₀ (by linarith only [hl2])]; nlinarith only [hl2, hl2x, hlx]
      linarith only [h1a, hlx]
    have h1_nn : 0 ≤ Real.log (2 * x) / Real.log 2 + 1 :=
      le_of_lt (lt_of_le_of_lt (div_nonneg hlog2x_nn (by linarith only [hl2])) (by linarith))
    have hx12 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith only [hx16]) (by norm_num)
    have h2 : 4 + (Real.sqrt (2 * x) + 1) * (Real.log (2 * x) / Real.log 2 + 1) ≤ 20 * x ^ (1 / 2 : ℝ) * Real.log x := by
      have ha : Real.sqrt (2 * x) + 1 ≤ 3 * x ^ (1 / 2 : ℝ) := by linarith only [hsq2x, hx12]
      have hb : (Real.sqrt (2 * x) + 1) * (Real.log (2 * x) / Real.log 2 + 1) ≤ (3 * x ^ (1 / 2 : ℝ)) * (5 * Real.log x) :=
        mul_le_mul ha h1 h1_nn (by positivity)
      have hc : 1 ≤ x ^ (1 / 2 : ℝ) * Real.log x := by
        simpa only [one_mul] using mul_le_mul hx12 hlx zero_le_one (Real.rpow_nonneg hx0.le _)
      nlinarith only [hb, hc]
    have h3 : (Real.log (2 * x)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
      have := pow_le_pow_left₀ hlog2x_nn hl2x 2; linarith only [this]
    have h4 : 2 * (4 + (Real.sqrt (2 * x) + 1) * (Real.log (2 * x) / Real.log 2 + 1)) * (Real.log (2 * x)) ^ 2 ≤
        160 * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 3 := by
      have h2m := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
      have hmul := mul_le_mul h2m h3 (sq_nonneg _) (by positivity)
      linarith only [hmul]
    have hl5 : (Real.log x) ^ 5 ≤ (c_lo / 1000) * x ^ (1 / 4 : ℝ) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx_pos.le _), Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
      simpa only [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hx
    have hxp : x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
    rw [le_div_iff₀ (sq_pos_of_pos hlx_pos)]
    calc 2 * (4 + (Real.sqrt (2 * x) + 1) * (Real.log (2 * x) / Real.log 2 + 1)) * (Real.log (2 * x)) ^ 2 * (Real.log x) ^ 2
        ≤ (160 * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 3) * (Real.log x) ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = 160 * x ^ (1 / 2 : ℝ) * (Real.log x) ^ 5 := by ring
      _ ≤ 160 * x ^ (1 / 2 : ℝ) * ((c_lo / 1000) * x ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hl5 (by positivity)
      _ ≤ (c_lo / 2) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by
          have hfac : 0 ≤ c_lo * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) := by positivity
          have h160 : (160 : ℝ) / 1000 ≤ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) := by linarith only [hp]
          nlinarith only [mul_le_mul_of_nonneg_right h160 hfac]
      _ = (c_lo / 2) * x := by rw [hxp]
  have hev_err2 : ∀ᶠ x : ℝ in atTop,
      7 * (4 * x / (x ^ (1 / 8 : ℝ) / 5)) * (C_tail * (Real.log x) ^ 9 * (27 * x ^ 3) ^ (1 / 64 : ℝ)) ≤
        (c_lo / 2) * x / (Real.log x) ^ 2 := by
    have hlog := (isLittleO_log_rpow_rpow_atTop (11 : ℝ) (show (0 : ℝ) < 5 / 64 by norm_num)).bound
      (by positivity : 0 < c_lo / (560 * C_tail))
    filter_upwards [hlog, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hx0 : 0 < x := by linarith only [hx16]
    have hlx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (by linarith only [hx16, Real.exp_one_lt_d9])
    have hlx_pos : 0 < Real.log x := by linarith only [hlx]
    have hl11 : (Real.log x) ^ 11 ≤ (c_lo / (560 * C_tail)) * x ^ (5 / 64 : ℝ) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlx_pos.le _), Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
      simpa only [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hx
    have h27 : (27 : ℝ) ^ (1 / 64 : ℝ) ≤ 2 := by
      have h1 : (27 : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ) := by norm_num
      have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 64)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
      norm_num at h2; exact h2
    have h27x : (27 * x ^ 3) ^ (1 / 64 : ℝ) ≤ 2 * x ^ (3 / 64 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast x 3, ← Real.rpow_mul hx0.le]
      norm_num; exact mul_le_mul_of_nonneg_right h27 (by positivity)
    have hxp : x ^ (3 / 64 : ℝ) * x ^ (5 / 64 : ℝ) = x ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    rw [le_div_iff₀ (sq_pos_of_pos hlx_pos)]
    calc 7 * (4 * x / (x ^ (1 / 8 : ℝ) / 5)) * (C_tail * (Real.log x) ^ 9 * (27 * x ^ 3) ^ (1 / 64 : ℝ)) * (Real.log x) ^ 2
        ≤ 7 * (4 * x / (x ^ (1 / 8 : ℝ) / 5)) * (C_tail * (Real.log x) ^ 9 * (2 * x ^ (3 / 64 : ℝ))) * (Real.log x) ^ 2 := by gcongr
      _ = 280 * C_tail * (x / x ^ (1 / 8 : ℝ)) * x ^ (3 / 64 : ℝ) * (Real.log x) ^ 11 := by ring
      _ ≤ 280 * C_tail * (x / x ^ (1 / 8 : ℝ)) * x ^ (3 / 64 : ℝ) * ((c_lo / (560 * C_tail)) * x ^ (5 / 64 : ℝ)) := by gcongr
      _ = (c_lo / 2) * x * ((x ^ (3 / 64 : ℝ) * x ^ (5 / 64 : ℝ)) / x ^ (1 / 8 : ℝ)) := by
          field_simp [hCtail.ne', (Real.rpow_pos_of_pos hx0 (1 / 8)).ne']; ring
      _ = (c_lo / 2) * x := by rw [hxp, div_self (Real.rpow_pos_of_pos hx0 (1 / 8)).ne', mul_one]
  have hev_win : ∀ᶠ x : ℝ in atTop, C_fin * (Real.log x) ^ 4 ≤ x ^ (7 / 4000 : ℝ) := by
    have hlog := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < 7 / 4000 by norm_num)).bound (inv_pos.mpr hCfin)
    filter_upwards [hlog, eventually_ge_atTop (2 : ℝ)] with x hx hx2
    have hx0 : 0 < x := by linarith only [hx2]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hx2])) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
    have h4 : (Real.log x) ^ 4 ≤ C_fin⁻¹ * x ^ (7 / 4000 : ℝ) := by
      simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hx
    calc C_fin * (Real.log x) ^ 4 ≤ C_fin * (C_fin⁻¹ * x ^ (7 / 4000 : ℝ)) := mul_le_mul_of_nonneg_left h4 hCfin.le
      _ = x ^ (7 / 4000 : ℝ) := by field_simp [hCfin.ne']
  have hev_P : ∀ᶠ x : ℝ in atTop, (x ^ (1 / 4 : ℝ) / 20 ≤ x ^ (1 / 4 : ℝ) / 16 - 2) ∧ (x ^ (1 / 32 : ℝ) ≤ x ^ (1 / 4 : ℝ) / 20) := by
    have h1 := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
    have h2 := tendsto_rpow_atTop (show (0 : ℝ) < 7 / 32 by norm_num)
    filter_upwards [h1.eventually_ge_atTop 200, h2.eventually_ge_atTop 20, eventually_gt_atTop (0 : ℝ)] with x h1x h2x hx0
    refine ⟨by linarith only [h1x], ?_⟩
    have he : x ^ (1 / 4 : ℝ) = x ^ (7 / 32 : ℝ) * x ^ (1 / 32 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    rw [he]; nlinarith only [h2x, Real.rpow_nonneg hx0.le (1 / 32 : ℝ)]
  obtain ⟨X_e1, hXe1⟩ := eventually_atTop.mp hev_err1
  obtain ⟨X_e2, hXe2⟩ := eventually_atTop.mp hev_err2
  obtain ⟨X_ew, hXew⟩ := eventually_atTop.mp hev_win
  obtain ⟨X_eP, hXeP⟩ := eventually_atTop.mp hev_P
  exact ⟨X_e1, X_e2, X_ew, X_eP, hXe1, hXe2, hXew, hXeP⟩

private lemma main_pointwise_error_bound {B1 X P n : ℕ} {c_sing C_tail cE : ℝ}
    (hc_sing : 0 < c_sing) (hCtail : 0 < C_tail) (hcE : 0 < cE)
    (hX16 : 16 ≤ X) (hB1 : 4096 ≤ B1) (hB1z : B1 < X.sqrt.sqrt.sqrt.sqrt.sqrt)
    (hP_pos : 0 < P) (hP_le_X : P ≤ X) (hP_ge : (X : ℝ) ^ (1 / 4 : ℝ) / 20 ≤ (P : ℝ))
    (hXn : X ≤ n) (hn2X : n ≤ 2 * X)
    (hFour : cE / (Real.log (X.sqrt.sqrt.sqrt.sqrt.sqrt : ℝ)) ^ 4 ≤
      ∏ p ∈ (primesUpTo X.sqrt.sqrt.sqrt.sqrt.sqrt).filter (fun p => B1 < p), (1 - nu4 n p))
    (hXe1_X : 2 * (4 + (Real.sqrt (2 * (X : ℝ)) + 1) * (Real.log (2 * (X : ℝ)) / Real.log 2 + 1)) * (Real.log (2 * (X : ℝ))) ^ 2 ≤
      (((1 / 20 : ℝ) * Real.exp (-2) * c_sing * cE) / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)
    (hXe2_X : 7 * (4 * (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 5)) * (C_tail * (Real.log (X : ℝ)) ^ 9 * (27 * (X : ℝ) ^ 3) ^ (1 / 64 : ℝ)) ≤
      (((1 / 20 : ℝ) * Real.exp (-2) * c_sing * cE) / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :
    2 * (4 + ((Nat.sqrt n + 1) * (Nat.log 2 n + 1) : ℝ)) * (Real.log (n : ℝ)) ^ 2 +
      7 * ((2 * (X : ℝ) + (n : ℝ) * Real.exp (-(n : ℝ) / (X : ℝ))) / Real.sqrt (P : ℝ)) *
        (C_tail * (Real.log (P : ℝ)) ^ 9 * ((n * (n + 2) * (n + 4) : ℕ) : ℝ) ^ (1 / 64 : ℝ)) ≤
      (1 / 20 : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / (X : ℝ)) * c_sing * (Real.log (X : ℝ)) ^ 2 *
        ∏ p ∈ (primesUpTo X.sqrt.sqrt.sqrt.sqrt.sqrt).filter (fun p => B1 < p), (1 - nu4 n p) := by
  let z : ℕ := X.sqrt.sqrt.sqrt.sqrt.sqrt
  let c_lo : ℝ := (1 / 20 : ℝ) * Real.exp (-2) * c_sing * cE
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX16R : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
  have hnr_lo : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hXn
  have hnr_hi : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn2X
  have hlogz_le : Real.log (z : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) (by exact_mod_cast (by
      have h1 : z ≤ z ^ 32 := Nat.le_self_pow (by norm_num) z
      exact h1.trans (iter5_sqrt_pow_le X)))
  have hFour_X : cE / (Real.log (X : ℝ)) ^ 4 ≤ ∏ p ∈ (primesUpTo z).filter (fun p => B1 < p), (1 - nu4 n p) := by
    refine le_trans ?_ hFour
    have hlz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    exact div_le_div_of_nonneg_left hcE.le (pow_pos hlz_pos 4) (pow_le_pow_left₀ hlz_pos.le hlogz_le 4)
  have hlx_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hMain_bot : c_lo * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤
      (1 / 20 : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / (X : ℝ)) * c_sing * (Real.log (X : ℝ)) ^ 2 *
        ∏ p ∈ (primesUpTo z).filter (fun p => B1 < p), (1 - nu4 n p) := by
    have he_ge : Real.exp (-2) ≤ Real.exp (-(n : ℝ) / (X : ℝ)) := Real.exp_le_exp.mpr (by
      rw [le_div_iff₀ hX0]; linarith only [hnr_hi])
    calc c_lo * (X : ℝ) / (Real.log (X : ℝ)) ^ 2
        = ((1 / 20 : ℝ) * (X : ℝ) * Real.exp (-2) * c_sing * (Real.log (X : ℝ)) ^ 2) * (cE / (Real.log (X : ℝ)) ^ 4) := by
          dsimp only [c_lo]; field_simp [hlx_pos.ne']
      _ ≤ ((1 / 20 : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ) / (X : ℝ)) * c_sing * (Real.log (X : ℝ)) ^ 2) *
            ∏ p ∈ (primesUpTo z).filter (fun p => B1 < p), (1 - nu4 n p) :=
          mul_le_mul (by gcongr) hFour_X (by positivity) (by positivity)
  have hterm1 : 2 * (4 + ((Nat.sqrt n + 1) * (Nat.log 2 n + 1) : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤
      (c_lo / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hsq_n : (Nat.sqrt n : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := by
      have hnsq : (Nat.sqrt n : ℝ) ^ 2 ≤ 2 * (X : ℝ) := by
        have h1 : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le n
        rw [sq]; linarith only [h1, hnr_hi]
      exact (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr hnsq
    have hlog2_n : (Nat.log 2 n : ℝ) ≤ Real.log (2 * (X : ℝ)) / Real.log 2 := by
      have h2pow : (2 : ℝ) ^ (Nat.log 2 n) ≤ 2 * (X : ℝ) :=
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0) : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ)).trans hnr_hi
      have hl := Real.log_le_log (by positivity) h2pow
      rw [Real.log_pow] at hl
      exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hl
    have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hln_le : Real.log (n : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hnr_hi
    have hl2X_nn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith only [hX16R])
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hstep : 2 * (4 + ((Nat.sqrt n + 1) * (Nat.log 2 n + 1) : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤
        2 * (4 + (Real.sqrt (2 * (X : ℝ)) + 1) * (Real.log (2 * (X : ℝ)) / Real.log 2 + 1)) * (Real.log (2 * (X : ℝ))) ^ 2 := by
      gcongr
    exact hstep.trans hXe1_X
  have hterm2 : 7 * ((2 * (X : ℝ) + (n : ℝ) * Real.exp (-(n : ℝ) / (X : ℝ))) / Real.sqrt (P : ℝ)) *
        (C_tail * (Real.log (P : ℝ)) ^ 9 * ((n * (n + 2) * (n + 4) : ℕ) : ℝ) ^ (1 / 64 : ℝ)) ≤
      (c_lo / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hnum : 2 * (X : ℝ) + (n : ℝ) * Real.exp (-(n : ℝ) / (X : ℝ)) ≤ 4 * (X : ℝ) := by
      have he1 : Real.exp (-(n : ℝ) / (X : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hX0.le)
      nlinarith only [hnr_hi, mul_le_of_le_one_right (Nat.cast_nonneg n) he1]
    have hsqP : (X : ℝ) ^ (1 / 8 : ℝ) / 5 ≤ Real.sqrt (P : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hP_ge
      have h2 : Real.sqrt ((X : ℝ) ^ (1 / 4 : ℝ) / 20) = (X : ℝ) ^ (1 / 8 : ℝ) / Real.sqrt 20 := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]; norm_num
      have h3 : Real.sqrt 20 ≤ 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      rw [h2] at h1
      exact (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by norm_num)) h3).trans h1
    have hlogP : Real.log (P : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hP_pos) (by exact_mod_cast hP_le_X)
    have hnnn : ((n * (n + 2) * (n + 4) : ℕ) : ℝ) ≤ 27 * (X : ℝ) ^ 3 := by
      have h1 : (n : ℝ) ≤ 3 * (X : ℝ) := by linarith only [hnr_hi, hX0]
      have h2 : (n : ℝ) + 2 ≤ 3 * (X : ℝ) := by linarith only [hnr_hi, hX16R]
      have h3 : (n : ℝ) + 4 ≤ 3 * (X : ℝ) := by linarith only [hnr_hi, hX16R]
      push_cast
      calc (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + 4) ≤ (3 * (X : ℝ)) * (3 * (X : ℝ)) * (3 * (X : ℝ)) :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
        _ = 27 * (X : ℝ) ^ 3 := by ring
    have hlP_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast hP_pos)
    have hd_le : (2 * (X : ℝ) + (n : ℝ) * Real.exp (-(n : ℝ) / (X : ℝ))) / Real.sqrt (P : ℝ) ≤
        4 * (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 5) :=
      div_le_div₀ (by positivity) hnum (by positivity) hsqP
    have hr_le : ((n * (n + 2) * (n + 4) : ℕ) : ℝ) ^ (1 / 64 : ℝ) ≤ (27 * (X : ℝ) ^ 3) ^ (1 / 64 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hnnn (by norm_num)
    have hlp9 : (Real.log (P : ℝ)) ^ 9 ≤ (Real.log (X : ℝ)) ^ 9 := pow_le_pow_left₀ hlP_nn hlogP 9
    have hstep : 7 * ((2 * (X : ℝ) + (n : ℝ) * Real.exp (-(n : ℝ) / (X : ℝ))) / Real.sqrt (P : ℝ)) *
          (C_tail * (Real.log (P : ℝ)) ^ 9 * ((n * (n + 2) * (n + 4) : ℕ) : ℝ) ^ (1 / 64 : ℝ)) ≤
        7 * (4 * (X : ℝ) / ((X : ℝ) ^ (1 / 8 : ℝ) / 5)) *
          (C_tail * (Real.log (X : ℝ)) ^ 9 * (27 * (X : ℝ) ^ 3) ^ (1 / 64 : ℝ)) := by
      gcongr
    exact hstep.trans hXe2_X
  have hsum_half : (c_lo / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
      (c_lo / 2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 = c_lo * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
  exact (add_le_add hterm1 hterm2).trans (hsum_half.le.trans hMain_bot)

private lemma main_window_rhs_bound {X H N P D_tot : ℕ} {C_err : ℝ}
    (hCerr : 0 < C_err) (hX16 : 16 ≤ X) (hH_pos : 0 < H) (hHX : H ≤ X) (hN_le_H : N ≤ H)
    (hP_pos : 0 < P) (hP_ge : (X : ℝ) ^ (1 / 4 : ℝ) / 20 ≤ (P : ℝ))
    (hD_rpow : (D_tot : ℝ) ≤ (X : ℝ) ^ (39 / 320 : ℝ))
    (hX_win : ((49 * C_err * 20) / (4 * Real.exp (-2)) ^ 2) * (Real.log (X : ℝ)) ^ 4 ≤ (X : ℝ) ^ (7 / 4000 : ℝ)) :
    (C_err * 7 ^ 2 * 1 ^ 2 * (N : ℝ) * (D_tot : ℝ) ^ 2 * (X : ℝ) ^ (2 + 5 * (1 / 2000 : ℝ)) / (P : ℝ)) /
        (4 * Real.exp (-2) * (Real.log (X : ℝ)) ^ 2) ^ 2 ≤
      (H : ℝ) ^ ((1 : ℝ) - 1 / 500) * ((X : ℝ) / Real.log (X : ℝ) ^ 4) ^ 2 := by
  let C_fin : ℝ := (49 * C_err * 20) / (4 * Real.exp (-2)) ^ 2
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlx_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hH0 : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
  have hNH_r : (N : ℝ) ≤ (H : ℝ) := by exact_mod_cast hN_le_H
  have hD2 : (D_tot : ℝ) ^ 2 ≤ (X : ℝ) ^ (39 / 160 : ℝ) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg D_tot) hD_rpow 2
    refine hsq.trans_eq ?_
    rw [← Real.rpow_natCast ((X : ℝ) ^ (39 / 320 : ℝ)) 2, ← Real.rpow_mul hX0.le]; norm_num
  have hinvP : 1 / (P : ℝ) ≤ 20 * (X : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hX0.le, ← div_eq_mul_inv, div_le_div_iff₀ (by exact_mod_cast hP_pos) (by positivity)]
    linarith only [hP_ge]
  have hcomb_X : (X : ℝ) ^ (39 / 160 : ℝ) * (X : ℝ) ^ (2 + 5 * (1 / 2000 : ℝ)) * (X : ℝ) ^ (-(1 / 4 : ℝ)) =
      (X : ℝ) ^ (2 : ℝ) * (X : ℝ) ^ (-(3 / 800 : ℝ)) := by
    rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]; congr 1; norm_num
  have hHX_rpow : (X : ℝ) ^ (-(1 / 500 : ℝ)) ≤ (H : ℝ) ^ (-(1 / 500 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hH0 (by exact_mod_cast hHX) (by norm_num)
  have hH_pow : (H : ℝ) ^ ((1 : ℝ) - 1 / 500) = (H : ℝ) * (H : ℝ) ^ (-(1 / 500 : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hH0, Real.rpow_one]
  have hX_split : (X : ℝ) ^ (-(3 / 800 : ℝ)) = (X : ℝ) ^ (-(1 / 500 : ℝ)) * ((X : ℝ) ^ (7 / 4000 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hX0.le, ← Real.rpow_add hX0]; congr 1; norm_num
  have hCfin_le : C_fin * (X : ℝ) ^ (-(3 / 800 : ℝ)) / (Real.log (X : ℝ)) ^ 4 ≤
      (H : ℝ) ^ (-(1 / 500 : ℝ)) / (Real.log (X : ℝ)) ^ 8 := by
    rw [hX_split, div_le_div_iff₀ (pow_pos hlx_pos 4) (pow_pos hlx_pos 8)]
    have h1 : C_fin * (Real.log (X : ℝ)) ^ 4 * ((X : ℝ) ^ (7 / 4000 : ℝ))⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos hX0 _), one_mul]; exact hX_win
    calc C_fin * ((X : ℝ) ^ (-(1 / 500 : ℝ)) * ((X : ℝ) ^ (7 / 4000 : ℝ))⁻¹) * (Real.log (X : ℝ)) ^ 8
        = (C_fin * (Real.log (X : ℝ)) ^ 4 * ((X : ℝ) ^ (7 / 4000 : ℝ))⁻¹) *
            ((X : ℝ) ^ (-(1 / 500 : ℝ)) * (Real.log (X : ℝ)) ^ 4) := by ring
      _ ≤ 1 * ((H : ℝ) ^ (-(1 / 500 : ℝ)) * (Real.log (X : ℝ)) ^ 4) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right hHX_rpow (by positivity)) (by positivity) (by norm_num)
      _ = (H : ℝ) ^ (-(1 / 500 : ℝ)) * (Real.log (X : ℝ)) ^ 4 := one_mul _
  calc (C_err * 7 ^ 2 * 1 ^ 2 * (N : ℝ) * (D_tot : ℝ) ^ 2 * (X : ℝ) ^ (2 + 5 * (1 / 2000 : ℝ)) / (P : ℝ)) /
          (4 * Real.exp (-2) * (Real.log (X : ℝ)) ^ 2) ^ 2
      = (49 * C_err / (4 * Real.exp (-2)) ^ 2) * (N : ℝ) *
          ((D_tot : ℝ) ^ 2 * (X : ℝ) ^ (2 + 5 * (1 / 2000 : ℝ)) * (1 / (P : ℝ))) / (Real.log (X : ℝ)) ^ 4 := by
        field_simp [hlx_pos.ne', (Real.exp_pos (-2)).ne']; ring
    _ ≤ (49 * C_err / (4 * Real.exp (-2)) ^ 2) * (H : ℝ) *
          ((X : ℝ) ^ (39 / 160 : ℝ) * (X : ℝ) ^ (2 + 5 * (1 / 2000 : ℝ)) * (20 * (X : ℝ) ^ (-(1 / 4 : ℝ)))) / (Real.log (X : ℝ)) ^ 4 := by
        gcongr
    _ = (H : ℝ) * (X : ℝ) ^ 2 * (C_fin * (X : ℝ) ^ (-(3 / 800 : ℝ)) / (Real.log (X : ℝ)) ^ 4) := by
        have hX2 : (X : ℝ) ^ (2 : ℝ) = (X : ℝ) ^ (2 : ℕ) := Real.rpow_natCast (X : ℝ) 2
        calc _ = (H : ℝ) * C_fin * ((X : ℝ) ^ (39 / 160 : ℝ) * (X : ℝ) ^ (2 + 5 * (1 / 2000 : ℝ)) * (X : ℝ) ^ (-(1 / 4 : ℝ))) / (Real.log (X : ℝ)) ^ 4 := by
              dsimp only [C_fin]; ring
          _ = (H : ℝ) * C_fin * ((X : ℝ) ^ (2 : ℝ) * (X : ℝ) ^ (-(3 / 800 : ℝ))) / (Real.log (X : ℝ)) ^ 4 := by rw [hcomb_X]
          _ = _ := by rw [hX2]; ring
    _ ≤ (H : ℝ) * (X : ℝ) ^ 2 * ((H : ℝ) ^ (-(1 / 500 : ℝ)) / (Real.log (X : ℝ)) ^ 8) :=
        mul_le_mul_of_nonneg_left hCfin_le (by positivity)
    _ = (H : ℝ) ^ ((1 : ℝ) - 1 / 500) * ((X : ℝ) / Real.log (X : ℝ) ^ 4) ^ 2 := by
        rw [hH_pow, div_pow, ← pow_mul]; norm_num; ring

private lemma main_theorem :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ x2 < (1 : ℝ) ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 →
      have x6 : ℕ := x4.sqrt.sqrt.sqrt.sqrt.sqrt;
      ∀ (x7 : ℕ), x4 ≤ x7 ^ (2 : ℕ) → x7 ≤ x4 →
        ∑ x10 ∈ Finset.Icc (x4 + (3 : ℕ) * x7 / (4 : ℕ) + (1 : ℕ)) (x4 + (7 : ℕ) * x7 / (8 : ℕ)) with x10.mod (6 : ℕ) = (4 : ℕ),
          Max.max (0 : ℝ) (x1 * ↑{x11 ∈ Finset.range (x10 + (1 : ℕ)) | x6 < x11.minFac ∧ x6 < (x11 + (2 : ℕ)).minFac ∧ x6 < (x10 - x11).minFac ∧ x6 < (x10 - x11 + (2 : ℕ)).minFac}.card -
            ↑{x11 ∈ Finset.range (x10 + (1 : ℕ)) | Nat.Prime x11 ∧ x6 < (x11 + (2 : ℕ)).minFac ∧ Nat.Prime (x10 - x11) ∧ x6 < (x10 - x11 + (2 : ℕ)).minFac}.card) ^ (2 : ℕ) ≤
          ↑x7 ^ ((1 : ℝ) - x2) * (↑x4 / Real.log ↑x4 ^ (4 : ℕ)) ^ (2 : ℕ) := by
  let η : ℝ := 1 / 2000
  have hη : 0 < η := by norm_num [η]
  have hη' : η ≤ 1 / 4 := by norm_num [η]
  obtain ⟨Cm, hCm, hMert⟩ := mertensSecond
  let B0 : ℕ := max 4096 (⌈Real.exp (2000 * Cm)⌉₊ + 1)
  have hB0_4096 : 4096 ≤ B0 := le_max_left _ _
  have hB0_log : ∀ C : ℝ, (∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ C / Real.log x) →
      ∃ B1 : ℕ, B0 ≤ B1 ∧ 2000 * C ≤ Real.log (B1 : ℝ) := by
    intro C _
    refine ⟨max B0 (⌈Real.exp (2000 * C)⌉₊ + 1), le_max_left _ _, ?_⟩
    have h1 : Real.exp (2000 * C) ≤ ((max B0 (⌈Real.exp (2000 * C)⌉₊ + 1) : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (2000 * C)⌉₊ ≤ max B0 (⌈Real.exp (2000 * C)⌉₊ + 1) by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  obtain ⟨B1, hB01, X_rough, hRough⟩ := rough4_upper_bound B0 hB0_4096 hB0_log
  have hB1_4096 : 4096 ≤ B1 := hB0_4096.trans hB01
  have hB1_log : 2000 * Cm ≤ Real.log (B1 : ℝ) := by
    have h1 : Real.exp (2000 * Cm) ≤ (B1 : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (2000 * Cm)⌉₊ ≤ B1 by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  obtain ⟨X_sieve, hSieve⟩ := hybrid_sieve_1d hCm hMert B1 hB1_4096 hB1_log
  obtain ⟨c_sing, hc_sing, hSing⟩ := singular_main_lower B1 hB1_4096
  obtain ⟨cE, hcE, hFourLow⟩ := four_prod_lower B1 hB1_4096
  obtain ⟨C_tail, hCtail, hTail⟩ := pair_triple_euler_bound
  obtain ⟨C_err, hCerr, hWinErr⟩ := window_sieve_L2_error LFunction_eq_zero_re hη hη'
  let c_lo : ℝ := (1 / 20 : ℝ) * Real.exp (-2) * c_sing * cE
  have hclo : 0 < c_lo := by positivity
  let C_fin : ℝ := (49 * C_err * 20) / (4 * Real.exp (-2)) ^ 2
  have hCfin : 0 < C_fin := by positivity
  obtain ⟨X_e1, X_e2, X_ew, X_eP, hXe1, hXe2, hXew, hXeP⟩ := main_asymptotic_thresholds hclo hCtail hCfin
  let X3 : ℕ := max (max (max X_rough X_sieve) (max ((B1 + 2) ^ 32) (20 ^ 12)))
    (max (max ⌈X_e1⌉₊ ⌈X_e2⌉₊) (max ⌈X_ew⌉₊ ⌈X_eP⌉₊))
  refine ⟨c_sing / 400, by positivity, 1 / 500, by norm_num, by norm_num, X3, fun X hX => ?_⟩
  intro z H hXH2 hHX
  have hX_rough : X_rough ≤ X := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hX
  have hX_sieve : X_sieve ≤ X := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hX
  have hX_B1 : (B1 + 2) ^ 32 ≤ X := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hX
  have hX_20 : 20 ^ 12 ≤ X := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hX
  have hX_e1 : X_e1 ≤ (X : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hX)
  have hX_e2 : X_e2 ≤ (X : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hX)
  have hX_ew : X_ew ≤ (X : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX)
  have hX_eP : X_eP ≤ (X : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX)
  have hX16 : 16 ≤ X := le_trans (by norm_num) hX_20
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hX0 : (0 : ℝ) < (X : ℝ) := by linarith only [hX1]
  have hB1z : B1 < z := by
    have := le_iter5_sqrt_of_pow_le hX_B1; omega
  have hH_ge : 20 ^ 6 ≤ H := by
    by_contra hlt
    have h1 : H ^ 2 < (20 ^ 6) ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    have h2 : (20 ^ 6) ^ 2 = 20 ^ 12 := by norm_num
    omega
  have hHr_ge : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) := by
    have h1 : (X : ℝ) ≤ (H : ℝ) ^ 2 := by exact_mod_cast hXH2
    have h2 := Real.rpow_le_rpow hX0.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast (H : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg H)] at h2
    norm_num at h2; exact h2
  let X0 : ℕ := X + 3 * H / 4 + 1
  let X1_end : ℕ := X + 7 * H / 8
  let N : ℕ := X1_end + 1 - X0
  let M : ℕ := Nat.sqrt N
  let P : ℕ := M / 4
  let D_tot : ℕ := ⌊(z : ℝ) ^ (39 / 10 : ℝ)⌋₊
  have hN_ge : H / 16 ≤ N := by dsimp only [N, X1_end, X0]; omega
  have hN_le_H : N ≤ H := by dsimp only [N, X1_end, X0]; omega
  have hN_pos : 0 < N := by omega
  have hN_le_X : N ≤ X := hN_le_H.trans hHX
  have hX0_end : X0 + N = X1_end + 1 := by dsimp only [N, X1_end, X0]; omega
  have hP_ge : (X : ℝ) ^ (1 / 4 : ℝ) / 20 ≤ (P : ℝ) := by
    have hM1 : (X : ℝ) ^ (1 / 4 : ℝ) / 4 ≤ (M : ℝ) + 1 := by
      have hsq_M : (N : ℝ) < ((M : ℝ) + 1) * ((M : ℝ) + 1) := by exact_mod_cast Nat.lt_succ_sqrt N
      have hsq_X : ((X : ℝ) ^ (1 / 4 : ℝ) / 4) * ((X : ℝ) ^ (1 / 4 : ℝ) / 4) = (X : ℝ) ^ (1 / 2 : ℝ) / 16 := by
        have hmul : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hX0]; norm_num
        calc ((X : ℝ) ^ (1 / 4 : ℝ) / 4) * ((X : ℝ) ^ (1 / 4 : ℝ) / 4)
            = ((X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) / 16 := by ring
          _ = (X : ℝ) ^ (1 / 2 : ℝ) / 16 := by rw [hmul]
      have hN_ge2 : (X : ℝ) ^ (1 / 2 : ℝ) / 16 ≤ (N : ℝ) := by
        have hH16_nat : H ≤ 16 * N := by dsimp only [N, X1_end, X0]; omega
        have hH16 : (H : ℝ) ≤ 16 * (N : ℝ) := by exact_mod_cast hH16_nat
        linarith only [hH16, hHr_ge]
      by_contra hlt; push Not at hlt
      have hmul := mul_lt_mul'' hlt hlt (by positivity) (by positivity)
      linarith only [hsq_M, hsq_X, hN_ge2, hmul]
    have hMP : (M : ℝ) + 1 ≤ 4 * (P : ℝ) + 4 := by exact_mod_cast (show M + 1 ≤ 4 * P + 4 by dsimp [P]; omega)
    have hP_eP := (hXeP (X : ℝ) hX_eP).1
    linarith only [hM1, hMP, hP_eP]
  have hP2 : 2 ≤ P := by
    have hX14 : (8000 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      have hnat : 8000 ^ 4 ≤ X := by
        have heq : 8000 ^ 4 = 20 ^ 12 := by norm_num
        omega
      have h1 : (8000 : ℝ) ^ (4 : ℕ) ≤ (X : ℝ) := by exact_mod_cast hnat
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
    have hP_r : (2 : ℝ) ≤ (P : ℝ) := by linarith only [hX14, hP_ge]
    exact_mod_cast hP_r
  have hP_pos : 0 < P := by omega
  have h4PM : 4 * P ≤ M := Nat.mul_div_le M 4
  have hMN : M * M ≤ N := Nat.sqrt_le N
  have h4MP : 4 * (M : ℝ) * (P : ℝ) ≤ (X : ℝ) := by
    have hnat : 4 * M * P ≤ X := by nlinarith only [h4PM, hMN, hN_le_X]
    exact_mod_cast hnat
  have h2PP : 2 * (P : ℝ) * (P : ℝ) < (X : ℝ) := by
    have hnat : 2 * P * P < X := by nlinarith only [h4PM, hMN, hN_le_X, hP2]
    exact_mod_cast hnat
  have hP_le_X : P ≤ X := by nlinarith only [h4PM, hMN, hN_le_X]
  have hz_rpow : (z : ℝ) ≤ (X : ℝ) ^ (1 / 32 : ℝ) := by
    have h1 : (z : ℝ) ^ (32 : ℕ) ≤ (X : ℝ) := by exact_mod_cast iter5_sqrt_pow_le X
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 32)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg z)] at h2; norm_num at h2; exact h2
  have hzP : z ≤ P := by
    have h1 := hz_rpow.trans ((hXeP (X : ℝ) hX_eP).2.trans hP_ge)
    exact_mod_cast h1
  have hD_rpow : (D_tot : ℝ) ≤ (X : ℝ) ^ (39 / 320 : ℝ) := by
    calc (D_tot : ℝ) ≤ (z : ℝ) ^ (39 / 10 : ℝ) := Nat.floor_le (by positivity)
      _ ≤ ((X : ℝ) ^ (1 / 32 : ℝ)) ^ (39 / 10 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg z) hz_rpow (by norm_num)
      _ = (X : ℝ) ^ (39 / 320 : ℝ) := by rw [← Real.rpow_mul hX0.le]; norm_num
  have hDMX : (D_tot : ℝ) * (M : ℝ) ≤ (X : ℝ) := by
    have hM_le : (M : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      have hnat : M ^ 2 ≤ X := by nlinarith only [hMN, hN_le_X]
      have h1 : (M : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) := by exact_mod_cast hnat
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)] at h2; norm_num at h2; exact h2
    calc (D_tot : ℝ) * (M : ℝ) ≤ (X : ℝ) ^ (39 / 320 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul hD_rpow hM_le (Nat.cast_nonneg M) (by positivity)
      _ = (X : ℝ) ^ (199 / 320 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  obtain ⟨lamU, lamL, hU_sup, hL_sup, hU_bd, hL_bd, hpt_sieve, hexp_sieve⟩ := hSieve X hX_sieve
  let lamW : ℕ → ℝ := fun d => 2 * lamL d - lamU d
  have hW_bd : ∀ d, |lamW d| ≤ 7 := fun d => by
    dsimp only [lamW]
    calc |2 * lamL d - lamU d| ≤ |2 * lamL d| + |lamU d| := abs_sub _ _
      _ = 2 * |lamL d| + |lamU d| := by rw [abs_mul]; norm_num
      _ ≤ 2 * 3 + 1 := by linarith only [hL_bd d, hU_bd d]
      _ = 7 := by norm_num
  have hcop2_of : ∀ (lam : ℕ → ℝ),
      (∀ d, lam d ≠ 0 → 1 ≤ d ∧ d ≤ D_tot ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, 5 ≤ p ∧ p ≤ z) →
      (∀ d, lam d ≠ 0 → 1 ≤ d ∧ d ≤ D_tot ∧ Squarefree d ∧ d.Coprime 2) := fun lam hsup d hd => by
    obtain ⟨h1, h2, h3, h4⟩ := hsup d hd
    refine ⟨h1, h2, h3, ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hdvd => ?_).symm⟩
    have := (h4 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, by omega⟩)).1; omega
  have hW_sup : ∀ d, lamW d ≠ 0 → 1 ≤ d ∧ d ≤ D_tot ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, 5 ≤ p ∧ p ≤ z := fun d hd => by
    by_cases hL0 : lamL d ≠ 0
    · exact hL_sup d hL0
    · push Not at hL0
      exact hU_sup d (fun hU0 => hd (by dsimp [lamW]; rw [hL0, hU0]; ring))
  have hM2_le_N : (M : ℝ) ^ 2 ≤ (N : ℝ) := by
    have hnat : M ^ 2 ≤ N := by rw [sq]; exact hMN
    exact_mod_cast hnat
  have hL2 := hWinErr (X : ℝ) N M P D_tot X0 lamW lamU 7 1 hX1 hN_pos hP_pos h4PM h4MP hDMX
    (by exact_mod_cast hN_le_X) hM2_le_N
    (by norm_num) (by norm_num) hW_bd hU_bd (hcop2_of lamW hW_sup) (hcop2_of lamU hU_sup)
  have hpt_win : ∀ n ∈ (Finset.Icc X0 X1_end).filter (fun n => n.mod 6 = 4),
      (4 * Real.exp (-2) * (Real.log (X : ℝ)) ^ 2) ^ 2 *
        Max.max (0 : ℝ) ((c_sing / 400) *
          ↑{m ∈ Finset.range (n + 1) | z < m.minFac ∧ z < (m + 2).minFac ∧ z < (n - m).minFac ∧ z < (n - m + 2).minFac}.card -
          ↑{k ∈ Finset.range (n + 1) | Nat.Prime k ∧ z < (k + 2).minFac ∧ Nat.Prime (n - k) ∧ z < (n - k + 2).minFac}.card) ^ 2 ≤
      ‖fourierCoeff (fun t => F_comb D_tot lamW (X : ℝ) t * F_comb D_tot lamU (X : ℝ) t) (n : ℤ) -
        fourierCoeff (fun t => V_comb (X : ℝ) P D_tot lamW t * V_comb (X : ℝ) P D_tot lamU t) (n : ℤ)‖ ^ 2 := by
    intro n hn
    obtain ⟨hnI, hmod6⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hnI
    have hXn : X ≤ n := by dsimp only [X0] at hnlo; omega
    have hn2X : n ≤ 2 * X := by dsimp only [X1_end] at hnhi; omega
    have hFour_n : cE / (Real.log (z : ℝ)) ^ 4 ≤
        ∏ p ∈ (primesUpTo z).filter (fun p => B1 < p), (1 - nu4 n p) := by
      refine (hFourLow z (by omega)).trans (Finset.prod_le_prod₀ ?_ ?_)
      · intro p hp
        have hpB : B1 < p := (Finset.mem_filter.mp hp).2
        have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 4 ≤ p by omega)
        have : 4 / (p : ℝ) ≤ 1 := (div_le_one (by linarith only [hp4])).mpr hp4
        linarith only [this]
      · intro p _
        have hle : nu4 n p ≤ 4 / (p : ℝ) := by
          unfold nu4
          exact div_le_div_of_nonneg_right (by exact_mod_cast card_badRes4_le_four n p) (Nat.cast_nonneg p)
        linarith only [hle]
    have herr_sm := main_pointwise_error_bound hc_sing hCtail hcE hX16 hB1_4096 hB1z hP_pos hP_le_X hP_ge
      hXn hn2X hFour_n (hXe1 (X : ℝ) hX_e1) (hXe2 (X : ℝ) hX_e2)
    have hpt := pointwise_margin_to_fourier hc_sing hX16 hXn hn2X hmod6 hP2 h2PP hTail hzP
      hU_sup hL_sup hU_bd hL_bd hpt_sieve (hexp_sieve n hXn hn2X) (hRough X hX_rough n hXn hn2X)
      (hSing X P n hB1z hzP hmod6) herr_sm
    have hsq := pow_le_pow_left₀ (by positivity) hpt 2
    rwa [mul_pow] at hsq
  let c_lhs : ℝ := (4 * Real.exp (-2) * (Real.log (X : ℝ)) ^ 2) ^ 2
  have hc_lhs : 0 < c_lhs := by
    have : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    dsimp [c_lhs]; positivity
  have hsub : (Finset.Icc X0 X1_end).filter (fun n => n.mod 6 = 4) ⊆ Finset.Ico X0 (X0 + N) := fun n hn => by
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Ico.mpr ⟨h1.1, by omega⟩
  have hsum_Ico := Finset.sum_Ico_eq_sum_range
    (fun n : ℕ => ‖fourierCoeff (fun t => F_comb D_tot lamW (X : ℝ) t * F_comb D_tot lamU (X : ℝ) t) (n : ℤ) -
      fourierCoeff (fun t => V_comb (X : ℝ) P D_tot lamW t * V_comb (X : ℝ) P D_tot lamU t) (n : ℤ)‖ ^ 2)
    X0 (X0 + N)
  rw [Nat.add_sub_cancel_left] at hsum_Ico
  have hsum_bd : c_lhs * (∑ n ∈ (Finset.Icc X0 X1_end).filter (fun n => n.mod 6 = 4),
        Max.max (0 : ℝ) ((c_sing / 400) *
          ↑{m ∈ Finset.range (n + 1) | z < m.minFac ∧ z < (m + 2).minFac ∧ z < (n - m).minFac ∧ z < (n - m + 2).minFac}.card -
          ↑{k ∈ Finset.range (n + 1) | Nat.Prime k ∧ z < (k + 2).minFac ∧ Nat.Prime (n - k) ∧ z < (n - k + 2).minFac}.card) ^ 2) ≤
      C_err * 7 ^ 2 * 1 ^ 2 * (N : ℝ) * (D_tot : ℝ) ^ 2 * (X : ℝ) ^ (2 + 5 * η) / (P : ℝ) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ n ∈ (Finset.Icc X0 X1_end).filter (fun n => n.mod 6 = 4),
              ‖fourierCoeff (fun t => F_comb D_tot lamW (X : ℝ) t * F_comb D_tot lamU (X : ℝ) t) (n : ℤ) -
                fourierCoeff (fun t => V_comb (X : ℝ) P D_tot lamW t * V_comb (X : ℝ) P D_tot lamU t) (n : ℤ)‖ ^ 2 :=
            Finset.sum_le_sum hpt_win
      _ ≤ ∑ n ∈ Finset.Ico X0 (X0 + N),
              ‖fourierCoeff (fun t => F_comb D_tot lamW (X : ℝ) t * F_comb D_tot lamU (X : ℝ) t) (n : ℤ) -
                fourierCoeff (fun t => V_comb (X : ℝ) P D_tot lamW t * V_comb (X : ℝ) P D_tot lamU t) (n : ℤ)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = ∑ k ∈ Finset.range N,
              ‖fourierCoeff (fun t => F_comb D_tot lamW (X : ℝ) t * F_comb D_tot lamU (X : ℝ) t) ((X0 + k : ℕ) : ℤ) -
                fourierCoeff (fun t => V_comb (X : ℝ) P D_tot lamW t * V_comb (X : ℝ) P D_tot lamU t) ((X0 + k : ℕ) : ℤ)‖ ^ 2 :=
            hsum_Ico
      _ ≤ _ := hL2
  have hRHS_bd := main_window_rhs_bound hCerr hX16 (show 0 < H by omega) hHX hN_le_H hP_pos hP_ge hD_rpow (hXew (X : ℝ) hX_ew)
  have hdiv := (le_div_iff₀' hc_lhs).mpr hsum_bd
  simpa only [X0, X1_end] using hdiv.trans hRHS_bd

end

end Task0a83664c

theorem Conjectures.Cuts.Task0a83664c6fa01bf1c458c676 :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ x2 < (1 : ℝ) ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → have x6 : ℕ := x4.sqrt.sqrt.sqrt.sqrt.sqrt; ∀ (x7 : ℕ), x4 ≤ x7 ^ (2 : ℕ) → x7 ≤ x4 → ∑ x10 ∈ Finset.Icc (x4 + (3 : ℕ) * x7 / (4 : ℕ) + (1 : ℕ)) (x4 + (7 : ℕ) * x7 / (8 : ℕ)) with x10.mod (6 : ℕ) = (4 : ℕ), Max.max (0 : ℝ) (x1 * ↑{x11 ∈ Finset.range (x10 + (1 : ℕ)) | x6 < x11.minFac ∧ x6 < (x11 + (2 : ℕ)).minFac ∧ x6 < (x10 - x11).minFac ∧ x6 < (x10 - x11 + (2 : ℕ)).minFac}.card - ↑{x11 ∈ Finset.range (x10 + (1 : ℕ)) | Nat.Prime x11 ∧ x6 < (x11 + (2 : ℕ)).minFac ∧ Nat.Prime (x10 - x11) ∧ x6 < (x10 - x11 + (2 : ℕ)).minFac}.card) ^ (2 : ℕ) ≤ ↑x7 ^ ((1 : ℝ) - x2) * (↑x4 / Real.log ↑x4 ^ (4 : ℕ)) ^ (2 : ℕ) :=
  Task0a83664c.main_theorem
