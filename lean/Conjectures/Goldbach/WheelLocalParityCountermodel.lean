import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.Goldbach.FareyInitialSieveLower

namespace WheelLocalP1
noncomputable section
open Finset Filter

def mu (n : ℕ) : ℝ := ArithmeticFunction.moebius n
def lam (n : ℕ) : ℝ := ArithmeticFunction.liouville n
def mg (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

def res (X q r : ℕ) : Finset ℕ := (Icc 1 X).filter (fun n => n % q = r)
def ap (f : ℕ → ℝ) (X q r : ℕ) : ℝ := ∑ n ∈ res X q r, f n
def budget (X B : ℕ) : ℝ := (X : ℝ) / (Real.log X) ^ B
def tests (X : ℕ) (θ : ℝ) : Finset ℕ := Icc 1 ⌊(X : ℝ) ^ θ⌋₊
def admissible (X K q r : ℕ) : Prop :=
  0 < q ∧ (q : ℝ) ≤ (Real.log X) ^ K ∧ r < q

def z (Y : ℕ) : ℝ := Real.exp ((Real.log (Real.log Y)) ^ 2)
def primes (Y : ℕ) : Finset ℕ :=
  (range (⌊(z Y) ^ 4⌋₊ + 1)).filter (fun p => p.Prime ∧ z Y < (p : ℝ))
def density (Y : ℕ) : ℝ := ∏ p ∈ primes Y, (1 - 1 / (p : ℝ))
def miss (Y n : ℕ) : ℝ := if (primes Y).filter (fun p => p ∣ n) = ∅ then 1 else 0
def h (Y n : ℕ) : ℝ := (miss Y n - density Y) / (1 - density Y)
def good (Y : ℕ) : Prop := z Y ^ 4 < (Y : ℝ) ∧ 0 ≤ density Y ∧ density Y ≤ 1 / 2
def blockBase (n : ℕ) : ℕ := 2 ^ Nat.log 2 n
open scoped Classical in
def weight (n : ℕ) : ℝ :=
  if 0 < n ∧ good (blockBase n) then 1 + lam n * h (blockBase n) n else 0

def ratio (q : ℕ) : ℝ := (q : ℝ) / q.totient
def kernel (q n : ℕ) : ℝ := mg n - ratio q
def KernelBounds : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    (∀ q : ℕ, 0 < q → 0 ≤ ratio q ∧ ratio q ≤ C * (1 + Real.log q)) ∧
    (∀ q n : ℕ, 0 < n →
      mu n * Real.log n = -(∑ v ∈ n.divisors, mu (n / v) * kernel q v)
        - (if n = 1 then ratio q else 0)) ∧
    (∀ X q r : ℕ, 0 < q → r < q → Nat.Coprime r q →
      |ap (kernel q) X q r| ≤
        C * (2 + (q : ℝ)) ^ 2 * Real.sqrt ((X : ℝ) + 1) *
          (1 + Real.log (2 + (q : ℝ) + X)) ^ 2)

def UnitSaving (s : ℕ) : Prop :=
  ∀ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ q r : ℕ, admissible X K q r →
    Nat.Coprime r q → |ap mu X q r| ≤ (X : ℝ) / (Real.sqrt (Real.log X)) ^ s
def Saving (f : ℕ → ℝ) : Prop :=
  ∀ K B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ q r : ℕ, admissible X K q r →
    |ap f X q r| ≤ budget X B

def shortRange (Y : ℕ) (δ : ℝ) : Finset ℕ := Icc 1 ⌊(Y : ℝ) ^ δ⌋₊
def multSum (L : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ l ∈ L.filter (fun l => l ∣ n), c l
def tauMass (L : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ l ∈ L, |c l| * (l.divisors.card : ℝ) / l

def Expansion : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ A H : ℕ,
    ∀ᶠ Y : ℕ in atTop, good Y ∧
      ∃ α β : ℕ → ℝ, let L := shortRange Y δ
        (∀ l ∈ L, |α l| ≤ C ∧ 0 ≤ β l ∧ β l ≤ C) ∧
        (∀ l ∈ L, α l ≠ 0 ∨ β l ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ l →
          (Real.log Y) ^ H < (p : ℝ)) ∧
        (∀ n : ℕ, |h Y n - multSum L α n| ≤ multSum L β n) ∧
        tauMass L α ≤ C ∧ tauMass L β ≤ 1 / (Real.log Y) ^ A ∧
        |∑ l ∈ L, α l / l| ≤ 1 / (Real.log Y) ^ A

end
end WheelLocalP1

namespace WheelLocalP1
noncomputable section

theorem h_abs_of_good {Y : ℕ} (hg : good Y) (n : ℕ) : |h Y n| ≤ 1 := by
  have hlo := hg.2.1
  have hhi := hg.2.2
  have hd : 0 < 1 - density Y := by linarith
  have hm : 0 ≤ miss Y n ∧ miss Y n ≤ 1 := by
    unfold miss
    split <;> norm_num
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ hd).2
    linarith [hm.1]
  · apply (div_le_iff₀ hd).2
    linarith [hm.2]

theorem weight_bounds (n : ℕ) : 0 ≤ weight n ∧ weight n ≤ 2 := by
  classical
  by_cases hg : 0 < n ∧ good (blockBase n)
  · have hl : |lam n| = 1 := by
      simp [lam, ArithmeticFunction.liouville_apply hg.1.ne', abs_pow]
    have hb : |lam n * h (blockBase n) n| ≤ 1 := by
      rw [abs_mul, hl, one_mul]
      exact h_abs_of_good hg.2 n
    rw [weight, ite_eq_left hg]
    obtain ⟨hlo, hhi⟩ := abs_le.mp hb
    constructor <;> linarith
  · simp [weight, hg]

theorem weight_prime (p : ℕ) (hp : Nat.Prime p) : weight p = 0 := by
  classical
  by_cases hg : 0 < p ∧ good (blockBase p)
  · let Y := blockBase p
    have hy : good Y := hg.2
    have hy_le : Y ≤ p := Nat.pow_log_le_self 2 hp.ne_zero
    have empty : (primes Y).filter (fun u => u ∣ p) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨huP, hud⟩ := Finset.mem_filter.mp hu
      obtain ⟨hur, hup, _⟩ := Finset.mem_filter.mp huP
      have heq : u = p := (Nat.prime_dvd_prime_iff_eq hup hp).mp hud
      have hfloor : u ≤ ⌊z Y ^ 4⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hur)
      have hur' : (u : ℝ) ≤ z Y ^ 4 := (Nat.le_floor_iff' hup.ne_zero).mp hfloor
      have hY : (Y : ℝ) ≤ p := by exact_mod_cast hy_le
      rw [heq] at hur'
      exact (not_lt_of_ge hur') (hy.1.trans_le hY)
    have hd : 1 - density Y ≠ 0 := by linarith [hy.2.2]
    have hone : h (blockBase p) p = 1 := by
      change h Y p = 1
      simp [h, miss, empty, hd]
    simp [weight, hg, hone, lam, ArithmeticFunction.liouville_apply hp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp]
  · simp [weight, hg]

end
end WheelLocalP1

namespace WheelLocalP1

open scoped BigOperators

def lanes (X : ℕ) : Finset ℕ :=
  Finset.range (Nat.log 2 X + 1)

def seg (X q r j : ℕ) : Finset ℕ :=
  (res X q r).filter (fun n => Nat.log 2 n = j)

theorem split_sum (X q r : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ res X q r, f n) = ∑ j ∈ lanes X, ∑ n ∈ seg X q r j, f n := by
  classical
  have hmap : ∀ n ∈ res X q r, Nat.log 2 n ∈ lanes X := by
    intro n hn
    have hnX : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hnX))
  exact (Finset.sum_fiberwise_of_maps_to hmap f).symm

theorem split_div_sum (X q r d : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ (res X q r).filter (fun n => d ∣ n), f n) =
      ∑ j ∈ lanes X, ∑ n ∈ (seg X q r j).filter (fun n => d ∣ n), f n := by
  classical
  simpa only [Finset.sum_filter] using
    split_sum X q r (fun n => if d ∣ n then f n else 0)

theorem gather (X : ℕ) (e : ℝ) (f : ℕ → ℝ)
    (h : ∀ j ∈ lanes X, f j ≤ e / ((lanes X).card : ℝ)) :
    (∑ j ∈ lanes X, f j) ≤ e := by
  have hcard : (lanes X).card ≠ 0 := by simp [lanes]
  have hn : ((lanes X).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
  calc
    _ ≤ ∑ _j ∈ lanes X, e / ((lanes X).card : ℝ) := Finset.sum_le_sum h
    _ = e := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [hn]

end WheelLocalP1

-- BEGIN kernel_bounds
namespace WheelLocalP1
open Finset

-- When p is added as the largest factor, the preceding k elements lie in [2,p).
-- Thus k + 2 ≤ p and multiplying the bound k + 1 by p/(p-1) costs at most one.
private theorem kernel_bounds_factor_product (s : Finset ℕ) :
    (∀ p ∈ s, 2 ≤ p) →
    (∏ p ∈ s, (p : ℝ) / (p - 1)) ≤ (s.card : ℝ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hmax ih =>
    intro h
    have hp := h p (mem_insert_self p s)
    have hs (a : ℕ) (ha : a ∈ s) : 2 ≤ a := h a (mem_insert_of_mem ha)
    have hsub : s ⊆ Ico 2 p := fun a ha => mem_Ico.mpr ⟨hs a ha, hmax a ha⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    have hcp : (s.card : ℝ) + 2 ≤ (p : ℝ) := by
      exact_mod_cast (show s.card + 2 ≤ p by omega)
    have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    have hnew : p ∉ s := fun ha => (lt_irrefl p) (hmax p ha)
    rw [prod_insert hnew, card_insert_of_notMem hnew, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (p : ℝ) / (p - 1) * (s.card + 1 : ℝ) :=
        mul_le_mul_of_nonneg_left (ih hs) (div_nonneg (by positivity) hpos.le)
      _ ≤ _ := by rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; nlinarith only [hcp]

private theorem kernel_bounds_ratio (q : ℕ) (hq : 0 < q) :
    ratio q ≤ 2 * (1 + Real.log q) := by
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hp (p : ℕ) (h : p ∈ q.primeFactors) : 2 ≤ p :=
    (Nat.prime_of_mem_primeFactors h).two_le
  have hprod : 0 < ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    apply prod_pos
    intro p h
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp p h
    linarith
  have he := congrArg (fun k : ℕ => (k : ℝ)) (Nat.totient_mul_prod_primeFactors q)
  push_cast at he
  have hcast : (∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ)) =
      ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    refine prod_congr rfl fun p h => ?_
    rw [Nat.cast_sub (by have := hp p h; omega), Nat.cast_one]
  have hratio : ratio q = ∏ p ∈ q.primeFactors, (p : ℝ) / (p - 1) := by
    rw [ratio, prod_div_distrib, div_eq_div_iff ht.ne' hprod.ne']
    rw [hcast] at he
    linarith only [he]
  -- The product of the distinct primes divides q, and each prime is at least two.
  have hpow : 2 ^ q.primeFactors.card ≤ q := calc
    2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ q.primeFactors, p := prod_le_prod hp
    _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hreal : (2 : ℝ) ^ q.primeFactors.card ≤ q := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow] at hlog
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hratio]
  apply (kernel_bounds_factor_product q.primeFactors hp).trans
  nlinarith only [hlog, mul_le_mul_of_nonneg_left hhalf
    (Nat.cast_nonneg q.primeFactors.card : (0 : ℝ) ≤ q.primeFactors.card)]

private theorem kernel_bounds_divisor_sum (n : ℕ) :
    (∑ v ∈ n.divisors, mu (n / v)) = if n = 1 then 1 else 0 := by
  rw [Nat.sum_div_divisors]
  change (∑ v ∈ n.divisors, (ArithmeticFunction.moebius v : ℝ)) = _
  rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  split <;> simp

private theorem kernel_bounds_convolution (q n : ℕ) (hn : 0 < n) :
    mu n * Real.log n = -(∑ v ∈ n.divisors, mu (n / v) * kernel q v)
      - (if n = 1 then ratio q else 0) := by
  have hsum (m : ℕ) (_ : 0 < m) :
      (∑ d ∈ m.divisors, mu d * Real.log d) = -mg m :=
    ArithmeticFunction.sum_moebius_mul_log_eq
  -- Invert the divisor sum before subtracting the constant from the kernel.
  have hinv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum n hn
  change (∑ ab ∈ n.divisorsAntidiagonal, mu ab.1 * -mg ab.2) = _ at hinv
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => mu a * -mg b)] at hinv
  simp only [mul_neg, sum_neg_distrib] at hinv
  simp only [kernel, mul_sub, sum_sub_distrib, ← sum_mul, kernel_bounds_divisor_sum]
  split <;> simp_all

private theorem kernel_bounds_card (X q r : ℕ) (hq : 0 < q) (hr : r < q) :
    |((res X q r).card : ℝ) - (X : ℝ) / q| ≤ 1 := by
  have hset : res X q r = (Ioc 0 X).filter (fun n => n ≡ r [MOD q]) := by
    ext n
    simp only [res, mem_filter, mem_Icc, mem_Ioc, Nat.ModEq, Nat.mod_eq_of_lt hr]
    omega
  -- The integer interval (0,X] counts the difference of the two floors exactly.
  let a : ℚ := ((X : ℚ) - r) / q
  let b : ℚ := (0 - (r : ℚ)) / q
  have hab : b ≤ a := by
    dsimp [a, b]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_nonneg (α := ℚ) X]
  have hcard := Nat.Ioc_filter_modEq_card 0 X hq r
  change (((Ioc 0 X).filter (fun n => n ≡ r [MOD q])).card : ℤ) =
    max (⌊a⌋ - ⌊b⌋) 0 at hcard
  rw [← hset, max_eq_left (sub_nonneg.mpr (Int.floor_mono hab))] at hcard
  have hcard' : ((res X q r).card : ℚ) = (⌊a⌋ : ℚ) - (⌊b⌋ : ℚ) := by exact_mod_cast hcard
  have hdiff : a - b = (X : ℚ) / q := by dsimp [a, b]; ring
  have hrat : |((res X q r).card : ℚ) - (X : ℚ) / q| ≤ 1 := by
    rw [hcard', ← hdiff, abs_le]
    constructor <;> linarith [Int.floor_le a, Int.floor_le b,
      Int.lt_floor_add_one a, Int.lt_floor_add_one b]
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one]
    using (Rat.cast_le (K := ℝ)).mpr hrat

private theorem kernel_bounds_prime_sum (X q r : ℕ) (hr : r < q) :
    ap mg X q r = ∑ n ∈ (range (X + 1)).filter (fun k => k % q = r % q),
      ArithmeticFunction.vonMangoldt n := by
  unfold ap mg
  rw [Nat.mod_eq_of_lt hr]
  apply sum_subset_zero_on_sdiff
  · intro n hn
    obtain ⟨hm, he⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hm).2; omega), he⟩
  · intro n hn
    obtain ⟨hmem, hout⟩ := mem_sdiff.mp hn
    obtain ⟨hm, he⟩ := mem_filter.mp hmem
    have hz : n = 0 := by
      by_contra hn
      exact hout (mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr hn, Nat.le_of_lt_succ (mem_range.mp hm)⟩, he⟩)
    simp [hz]
  · intros; rfl

private noncomputable def kernel_bounds_scale (X q : ℕ) : ℝ :=
  Real.sqrt ((X : ℝ) + 1) * (1 + Real.log (2 + (q : ℝ) + X)) ^ 2

private theorem kernel_bounds_scale_one (X q : ℕ) : 1 ≤ kernel_bounds_scale X q := by
  have hlog : 0 ≤ Real.log (2 + (q : ℝ) + X) := by
    apply Real.log_nonneg
    linarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) X]
  unfold kernel_bounds_scale
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by simp))
    (one_le_pow₀ (by linarith))

private theorem kernel_bounds_prime_error (D : ℝ) (hD : 0 < D) (X q r : ℕ)
    (hq : 0 < q) (hgrh : 2 ≤ X → |ap mg X q r - (X : ℝ) / q.totient| ≤
      D * Real.sqrt X * (Real.log (2 * (q : ℝ) * X)) ^ 2) :
    |ap mg X q r - (X : ℝ) / q.totient| ≤ (9 * D + 1) * kernel_bounds_scale X q := by
  by_cases hX : 2 ≤ X
  · let A : ℝ := 2 + (q : ℝ) + X
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
    have h2A : (2 : ℝ) ≤ A := by dsimp [A]; linarith
    have hqA : (q : ℝ) ≤ A := by dsimp [A]; linarith
    have hXA : (X : ℝ) ≤ A := by dsimp [A]; linarith
    have hXpos : 0 < (X : ℝ) := by linarith
    have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
    have hlog : Real.log (2 * (q : ℝ) * X) ≤ 3 * (1 + Real.log A) := by
      rw [Real.log_mul (by positivity) hXpos.ne', Real.log_mul (by norm_num) hq'.ne']
      linarith [Real.log_le_log (by norm_num) h2A,
        Real.log_le_log hq' hqA, Real.log_le_log hXpos hXA]
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hlog0 : 0 ≤ Real.log (2 * (q : ℝ) * X) := by
      apply Real.log_nonneg
      nlinarith [mul_le_mul hq1 hX' (by norm_num) hq'.le]
    calc
      _ ≤ D * Real.sqrt X * (Real.log (2 * (q : ℝ) * X)) ^ 2 := hgrh hX
      _ ≤ D * Real.sqrt ((X : ℝ) + 1) * (3 * (1 + Real.log A)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hD.le)
          (pow_le_pow_left₀ hlog0 hlog 2) (sq_nonneg _) (by positivity)
      _ = (9 * D) * kernel_bounds_scale X q := by unfold kernel_bounds_scale; dsimp [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith)
        (zero_le_one.trans (kernel_bounds_scale_one X q))
  · have hsum : ap mg X q r = 0 := by
      apply sum_eq_zero
      intro n hn
      have hmem := mem_Icc.mp (mem_filter.mp hn).1
      have hn1 : n = 1 := by omega
      simp [mg, hn1]
    have ht : (1 : ℝ) ≤ q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
    have hx1 : (X : ℝ) ≤ 1 := by exact_mod_cast (show X ≤ 1 by omega)
    rw [hsum, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 1 := (div_le_one (by linarith)).mpr (hx1.trans ht)
      _ ≤ _ := one_le_mul_of_one_le_of_one_le (by linarith) (kernel_bounds_scale_one X q)

private theorem kernel_bounds_count_error (X q r : ℕ) (hq : 0 < q) (hr : r < q) :
    |(X : ℝ) / q.totient - ((res X q r).card : ℝ) * ratio q| ≤ q := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have ht : (1 : ℝ) ≤ q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hratio : 0 ≤ ratio q := by unfold ratio; positivity
  have hmain : (X : ℝ) / q * ratio q = (X : ℝ) / q.totient := by
    unfold ratio
    field_simp [hq'.ne']
  rw [← hmain, ← sub_mul, abs_mul, abs_of_nonneg hratio, abs_sub_comm]
  calc
    _ ≤ 1 * ratio q := mul_le_mul_of_nonneg_right (kernel_bounds_card X q r hq hr) hratio
    _ ≤ q := by simpa [ratio] using div_le_self hq'.le ht

theorem kernel_bounds : KernelBounds := by
  obtain ⟨D, hD, hgrh⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨9 * D + 3, by linarith, ?_, kernel_bounds_convolution, ?_⟩
  · intro q hq
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
    exact ⟨by unfold ratio; positivity, (kernel_bounds_ratio q hq).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))⟩
  · intro X q r hq hr hcop
    have hmg := kernel_bounds_prime_error D hD X q r hq (fun hX => by
      rw [kernel_bounds_prime_sum X q r hr]
      exact hgrh q r X hq hcop hX)
    have hcount := kernel_bounds_count_error X q r hq hr
    have hsplit : ap (kernel q) X q r =
        ap mg X q r - ((res X q r).card : ℝ) * ratio q := by
      simp only [ap, kernel, sum_sub_distrib, sum_const, nsmul_eq_mul]
    let Q : ℝ := (2 + (q : ℝ)) ^ 2
    have hq0 := Nat.cast_nonneg (α := ℝ) q
    have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith [sq_nonneg (q : ℝ)]
    have hqQ : (q : ℝ) ≤ Q := by dsimp [Q]; nlinarith [sq_nonneg (q : ℝ)]
    have hcoef : 9 * D + 1 + q ≤ (9 * D + 3) * Q := by
      nlinarith only [hqQ, hQ, mul_nonneg (show 0 ≤ 9 * D + 1 by linarith) (sub_nonneg.mpr hQ)]
    have hscale := kernel_bounds_scale_one X q
    rw [hsplit]
    calc
      _ ≤ |ap mg X q r - (X : ℝ) / q.totient| +
            |(X : ℝ) / q.totient - ((res X q r).card : ℝ) * ratio q| := abs_sub_le _ _ _
      _ ≤ (9 * D + 1) * kernel_bounds_scale X q + q := add_le_add hmg hcount
      _ ≤ (9 * D + 1 + q) * kernel_bounds_scale X q := by
        rw [add_mul (9 * D + 1) (q : ℝ)]
        exact add_le_add_right (le_mul_of_one_le_right hq0 hscale) _
      _ ≤ ((9 * D + 3) * Q) * kernel_bounds_scale X q :=
        mul_le_mul_of_nonneg_right hcoef (zero_le_one.trans hscale)
      _ = _ := by unfold kernel_bounds_scale; dsimp [Q]; ring

end WheelLocalP1
-- END kernel_bounds

-- BEGIN unit_step
namespace WheelLocalP1
open Finset Filter

private theorem unit_step_mu (n : ℕ) : |mu n| ≤ 1 := by
  unfold mu
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private theorem unit_step_trivial (X q r : ℕ) : |ap mu X q r| ≤ X := by
  calc
    _ ≤ ∑ n ∈ res X q r, |mu n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ res X q r, (1 : ℝ) := sum_le_sum fun n _ => unit_step_mu n
    _ ≤ X := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (card_filter_le _ _).trans (show (Icc 1 X).card ≤ X by simp)

private def unit_step_fiber (f : ℕ → ℝ) (Y q r a : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 Y, if (a * n) % q = r then f n else 0

private theorem unit_step_class (q r a : ℕ) (hq : 0 < q) (hr : r < q)
    (hc : r.Coprime q) :
    (∀ f Y, unit_step_fiber f Y q r a = 0) ∨
      ∃ b < q, b.Coprime q ∧ ∀ f Y, unit_step_fiber f Y q r a = ap f Y q b := by
  classical
  by_cases he : ∃ n, (a * n) % q = r
  · obtain ⟨n, hn⟩ := he
    have hm : a * n ≡ r [MOD q] := hn.trans (Nat.mod_eq_of_lt hr).symm
    have hprod : (a * n).Coprime q := hm.gcd_eq.trans hc
    obtain ⟨ha, hnc⟩ := Nat.coprime_mul_iff_left.mp hprod
    refine Or.inr ⟨n % q, Nat.mod_lt _ hq, ?_, ?_⟩
    · exact (Nat.mod_modEq n q).gcd_eq.trans hnc
    · intro f Y
      unfold unit_step_fiber ap res
      rw [sum_filter]
      apply sum_congr rfl
      intro k _
      have iff' : (a * k) % q = r ↔ k % q = n % q :=
        ⟨fun h => Nat.ModEq.cancel_left_of_coprime ha.symm (h.trans hn.symm),
         fun h => Eq.trans (Nat.ModEq.mul_left a (show k ≡ n [MOD q] from h)) hn⟩
      simp only [iff']
  · exact Or.inl fun f Y => by simp [unit_step_fiber, fun n => not_exists.mp he n]

private theorem unit_step_harm (N : ℕ) :
    (∑ i ∈ Icc 1 N, (i : ℝ)⁻¹) ≤ 1 + Real.log N := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log N

private theorem unit_step_divsum (X : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 X, ∑ a ∈ n.divisors, F a (n / a)) =
    ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 (X / a), F a b := by
  classical
  let S := Icc 1 X
  have eqS : Ioc 0 X = S := by ext; simp [S]; omega
  calc
    _ = ∑ n ∈ S, ∑ p ∈ S ×ˢ S, if p.1 * p.2 = n then F p.1 p.2 else 0 := by
      apply sum_congr rfl
      intro n hn
      have hn' := mem_Icc.mp hn
      rw [← Nat.sum_divisorsAntidiagonal F,
        Nat.divisorsAntidiagonal_eq_prod_filter_of_le (by omega) hn'.2, eqS, sum_filter]
    _ = ∑ p ∈ S ×ˢ S, if p.1 * p.2 ≤ X then F p.1 p.2 else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      have ha := (mem_Icc.mp (mem_product.mp hp).1).1
      have hb := (mem_Icc.mp (mem_product.mp hp).2).1
      have hpos : 1 ≤ p.1 * p.2 := Nat.mul_pos ha hb
      simp [S, hpos]
    _ = _ := by
      rw [sum_product]
      apply sum_congr rfl
      intro a ha
      have hap := (mem_Icc.mp ha).1
      rw [← sum_filter]
      congr 1
      ext b
      simp only [S, mem_filter, mem_Icc, Nat.le_div_iff_mul_le hap]
      rw [mul_comm a b]
      have := Nat.div_le_self X a
      constructor
      · tauto
      · rintro ⟨hb, he⟩
        exact ⟨⟨hb, (Nat.le_div_iff_mul_le hap |>.2 he).trans this⟩, he⟩


private theorem unit_step_swap (n : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ a ∈ n.divisors, F a (n / a)) = ∑ b ∈ n.divisors, F (n / b) b := by
  rw [← Nat.sum_divisorsAntidiagonal F, Nat.sum_divisorsAntidiagonal' F]

private theorem unit_step_tail (f : ℕ → ℝ) (Y q r b U : ℕ) :
    (∑ a ∈ Icc 1 Y, if U < a ∧ (b * a) % q = r then f a else 0) =
      unit_step_fiber f Y q r b - unit_step_fiber f (min U Y) q r b := by
  classical
  unfold unit_step_fiber
  have hset : Icc 1 (min U Y) = (Icc 1 Y).filter (· ≤ U) := by
    ext; simp; omega
  rw [hset, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h : a ≤ U <;> simp [h, show (U < a) ↔ ¬a ≤ U by omega]

private theorem unit_step_split (X q r U : ℕ) (hU : U ≤ X)
    (hid : ∀ n : ℕ, 0 < n → mu n * Real.log n =
      -(∑ v ∈ n.divisors, mu (n / v) * kernel q v) - (if n = 1 then ratio q else 0)) :
    ap (fun n => mu n * Real.log n) X q r =
      -(∑ a ∈ Icc 1 U, kernel q a * unit_step_fiber mu (X / a) q r a) -
      (∑ b ∈ Icc 1 X, mu b * (unit_step_fiber (kernel q) (X / b) q r b -
        unit_step_fiber (kernel q) (min U (X / b)) q r b)) -
      (if 1 ∈ res X q r then ratio q else 0) := by
  classical
  let A := fun a b : ℕ => if a ≤ U ∧ (a * b) % q = r then kernel q a * mu b else 0
  let B := fun a b : ℕ => if U < a ∧ (a * b) % q = r then mu b * kernel q a else 0
  have hrow (n : ℕ) (_hn : n ∈ Icc 1 X) :
      (if n % q = r then ∑ a ∈ n.divisors, mu (n / a) * kernel q a else 0) =
      (∑ a ∈ n.divisors, A a (n / a)) + ∑ b ∈ n.divisors, B (n / b) b := by
    rw [← unit_step_swap n B, ← sum_add_distrib]
    trans ∑ a ∈ n.divisors, if n % q = r then mu (n / a) * kernel q a else 0
    · split <;> simp_all
    apply sum_congr rfl
    intro a ha
    have e := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
    by_cases h : a ≤ U <;> by_cases h' : n % q = r <;>
      simp [A, B, e, h, h', show (U < a) ↔ ¬a ≤ U by omega, mul_comm (kernel q a)]
  have hA : (∑ n ∈ Icc 1 X, ∑ a ∈ n.divisors, A a (n / a)) =
      ∑ a ∈ Icc 1 U, kernel q a * unit_step_fiber mu (X / a) q r a := by
    rw [unit_step_divsum]
    have hset : Icc 1 U = (Icc 1 X).filter (· ≤ U) := by ext; simp; omega
    rw [hset, sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases ha : a ≤ U
    · simp only [A, ha, true_and, ite_true, unit_step_fiber, mul_sum]
      apply sum_congr rfl
      intro b _
      split <;> simp_all
    · simp [A, ha]
  have hB : (∑ n ∈ Icc 1 X, ∑ b ∈ n.divisors, B (n / b) b) =
      ∑ b ∈ Icc 1 X, mu b * (unit_step_fiber (kernel q) (X / b) q r b -
        unit_step_fiber (kernel q) (min U (X / b)) q r b) := by
    rw [unit_step_divsum X (fun b a => B a b)]
    apply sum_congr rfl
    intro b _
    rw [← unit_step_tail, mul_sum]
    apply sum_congr rfl
    intro a _
    simp only [B, mul_comm a b, mul_ite, mul_zero]
  unfold ap
  simp_rw [sum_congr rfl (fun n (hn : n ∈ res X q r) => hid n (mem_Icc.mp (mem_filter.mp hn).1).1)]
  rw [sum_sub_distrib, sum_neg_distrib, sum_ite_eq', res, sum_filter]
  rw [sum_congr rfl hrow, sum_add_distrib, hA, hB]
  simp
  ring


private theorem unit_step_succ (f : ℕ → ℝ) (x q r : ℕ) :
    ap f (x + 1) q r = ap f x q r + (if (x + 1) % q = r then f (x + 1) else 0) := by
  simp only [ap, res, sum_filter, sum_Icc_succ_top (by omega : 1 ≤ x + 1)]

private noncomputable def unit_step_diff (k : ℕ) : ℝ := Real.log ((k : ℝ) + 1) - Real.log k

private theorem unit_step_abel_id (X q r : ℕ) :
    ap mu X q r * Real.log ((X : ℝ) + 1) = ap (fun k => mu k * Real.log k) X q r +
      ∑ k ∈ Icc 1 X, unit_step_diff k * ap mu k q r := by
  induction X with
  | zero => simp [ap, res]
  | succ X ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ X + 1)]
    simp only [unit_step_succ, unit_step_diff, Nat.cast_add, Nat.cast_one] at *
    split <;> linarith only [ih]

private theorem unit_step_diff_sum (X : ℕ) :
    ∑ k ∈ Icc 1 X, unit_step_diff k = Real.log ((X : ℝ) + 1) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ X + 1), ih]
    simp [unit_step_diff]

private theorem unit_step_diff_le (k : ℕ) (hk : 0 < k) :
    0 ≤ unit_step_diff k ∧ unit_step_diff k * k ≤ 1 := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hp (by linarith))
  · unfold unit_step_diff
    rw [← Real.log_div (by positivity) hp.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < k + 1) hp)
    calc
      _ ≤ (((k : ℝ) + 1) / k - 1) * k := by gcongr
      _ = 1 := by field_simp; ring

private theorem unit_step_abel (X q r : ℕ) (D T : ℝ) (hD : 0 ≤ D)
    (hpre : ∀ k ∈ Icc 1 X, |ap mu k q r| ≤ k * D + T) :
    |ap mu X q r| * Real.log X ≤ |ap (fun k => mu k * Real.log k) X q r| +
      X * D + Real.log ((X : ℝ) + 1) * T := by
  by_cases hx : X = 0
  · subst X
    simp [ap, res]
  have hX : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hx
  have hL : 0 ≤ Real.log ((X : ℝ) + 1) := Real.log_nonneg (by linarith)
  calc
    _ ≤ |ap mu X q r| * Real.log ((X : ℝ) + 1) := by
      gcongr
      linarith
    _ = |ap mu X q r * Real.log ((X : ℝ) + 1)| := by rw [abs_mul, abs_of_nonneg hL]
    _ ≤ _ := by
      rw [unit_step_abel_id]
      refine (abs_add_le _ _).trans ?_
      have hsum : |∑ k ∈ Icc 1 X, unit_step_diff k * ap mu k q r| ≤
          ∑ k ∈ Icc 1 X, (D + unit_step_diff k * T) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro k hk
        obtain ⟨hd, hk'⟩ := unit_step_diff_le k (mem_Icc.mp hk).1
        rw [abs_mul, abs_of_nonneg hd]
        calc
          _ ≤ unit_step_diff k * (k * D + T) := by gcongr; exact hpre k hk
          _ ≤ _ := by
            linarith only [mul_le_mul_of_nonneg_right hk' hD]
      rw [sum_add_distrib, ← sum_mul, unit_step_diff_sum] at hsum
      simp at hsum
      linarith


private theorem unit_step_harm_bound (N : ℕ) (f : ℕ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ i ∈ Icc 1 N, |f i| ≤ A * (i : ℝ)⁻¹) :
    |∑ i ∈ Icc 1 N, f i| ≤ A * (1 + Real.log N) := by
  calc
    _ ≤ ∑ i ∈ Icc 1 N, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Icc 1 N, A * (i : ℝ)⁻¹ := sum_le_sum hf
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (unit_step_harm N) hA

private theorem unit_step_root (U Y : ℕ) (h : U < Y) (V : ℝ)
    (hV : 0 < V) (hU : V ^ 2 ≤ U) :
    Real.sqrt ((Y : ℝ) + 1) ≤ 2 * Y / V := by
  have hY : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hUY : (U : ℝ) ≤ Y := by exact_mod_cast h.le
  apply (le_div_iff₀ hV).2
  calc
    _ ≤ Real.sqrt ((Y : ℝ) + 1) * Real.sqrt Y := by
      gcongr
      exact (Real.le_sqrt_of_sq_le (hU.trans hUY))
    _ ≤ Real.sqrt ((2 * (Y : ℝ)) ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      nlinarith only [sq_nonneg (Y : ℝ), mul_nonneg (sub_nonneg.mpr hY) (Nat.cast_nonneg Y)]
    _ = _ := Real.sqrt_sq (by positivity)

private theorem unit_step_weighted (X q r U : ℕ) (hU : U ≤ X)
    (D M P V : ℝ) (hD : 0 ≤ D) (hM : 0 ≤ M) (hP : 0 ≤ P) (hV : 0 < V)
    (hcut : V ^ 2 ≤ U) (hq : 0 ≤ ratio q)
    (hid : ∀ n : ℕ, 0 < n → mu n * Real.log n =
      -(∑ v ∈ n.divisors, mu (n / v) * kernel q v) - (if n = 1 then ratio q else 0))
    (hsmall : ∀ a ∈ Icc 1 U, |kernel q a| ≤ M ∧
      |unit_step_fiber mu (X / a) q r a| ≤ D * (X / a : ℕ))
    (hlarge : ∀ b Y : ℕ, Y ≤ X → |unit_step_fiber (kernel q) Y q r b| ≤
      P * Real.sqrt ((Y : ℝ) + 1)) :
    |ap (fun k => mu k * Real.log k) X q r| ≤
      M * D * X * (1 + Real.log U) + (4 * P / V) * X * (1 + Real.log X) + ratio q := by
  have sm := unit_step_harm_bound U (fun a => kernel q a * unit_step_fiber mu (X / a) q r a)
    (M * D * X) (by positivity) (by
      intro a ha
      obtain ⟨hk, hm⟩ := hsmall a ha
      rw [abs_mul]
      calc
        _ ≤ M * (D * ((X / a : ℕ) : ℝ)) := by gcongr
        _ ≤ M * (D * ((X : ℝ) / a)) := by gcongr; exact Nat.cast_div_le
        _ = _ := by ring)
  have lg := unit_step_harm_bound X (fun b => mu b * (unit_step_fiber (kernel q) (X / b) q r b -
      unit_step_fiber (kernel q) (min U (X / b)) q r b))
    (4 * P / V * X) (by positivity) (by
      intro b _
      let Y := X / b
      have hy : Y ≤ X := Nat.div_le_self _ _
      by_cases h : U < Y
      · have h1 := hlarge b Y hy
        have h2 := hlarge b U (h.le.trans hy)
        have hs : Real.sqrt ((U : ℝ) + 1) ≤ Real.sqrt ((Y : ℝ) + 1) := by
          gcongr
        have hr := unit_step_root U Y h V hV hcut
        rw [min_eq_left h.le, abs_mul]
        calc
          _ ≤ 1 * (|unit_step_fiber (kernel q) Y q r b| + |unit_step_fiber (kernel q) U q r b|) :=
            mul_le_mul (unit_step_mu b) (abs_sub _ _) (abs_nonneg _) (by norm_num)
          _ ≤ 1 * (P * (2 * Y / V) + P * (2 * Y / V)) := by
            exact mul_le_mul_of_nonneg_left (add_le_add
              (h1.trans (mul_le_mul_of_nonneg_left hr hP))
              (h2.trans (mul_le_mul_of_nonneg_left (hs.trans hr) hP))) zero_le_one
          _ = (4 * P / V) * Y := by ring
          _ ≤ (4 * P / V) * ((X : ℝ) / b) := by gcongr; exact Nat.cast_div_le
          _ = _ := by ring
      · rw [min_eq_right (le_of_not_gt h)]
        simp only [Y, sub_self, mul_zero, abs_zero]
        positivity)
  have hc : |if 1 ∈ res X q r then ratio q else 0| ≤ ratio q := by split <;> simp [abs_of_nonneg hq, hq]
  rw [unit_step_split X q r U hU hid]
  apply (abs_sub _ _).trans
  have hh := abs_sub (-(∑ a ∈ Icc 1 U, kernel q a * unit_step_fiber mu (X / a) q r a))
    (∑ b ∈ Icc 1 X, mu b * (unit_step_fiber (kernel q) (X / b) q r b -
      unit_step_fiber (kernel q) (min U (X / b)) q r b))
  rw [abs_neg] at hh
  linarith only [hh, sm, lg, hc]


private theorem unit_step_logpow (p : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ p ≤ Real.sqrt x := by
  have h := (isLittleO_log_rpow_rpow_atTop (p : ℝ) (by norm_num : (0 : ℝ) < 1/2)).bound
    (inv_pos.mpr hC)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  simp only [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_nonneg hx1) p), abs_of_nonneg (Real.sqrt_nonneg _)] at hx
  calc
    _ ≤ C * (C⁻¹ * Real.sqrt x) := mul_le_mul_of_nonneg_left hx hC.le
    _ = _ := by field_simp

private theorem unit_step_scale (X N K s : ℕ)
    (hX : 1 ≤ (X : ℝ)) (hN : (N : ℝ) ≤ Real.sqrt X)
    (hL : (2 : ℝ) ^ (K + 1) ≤ Real.log X)
    (hi : ∀ Y : ℕ, N ≤ Y → ∀ q r : ℕ, admissible Y (K + 1) q r →
      r.Coprime q → |ap mu Y q r| ≤ Y / (Real.sqrt (Real.log Y)) ^ s)
    (Y q r : ℕ) (hy : Real.sqrt X ≤ Y) (had : admissible X K q r) (hc : r.Coprime q) :
    |ap mu Y q r| ≤ ((2 : ℝ) ^ s / (Real.sqrt (Real.log X)) ^ s) * Y := by
  have hy1 : (1 : ℝ) ≤ Y := (Real.one_le_sqrt.mpr hX).trans hy
  have he : (X : ℝ) ≤ (Y : ℝ) ^ 2 := (Real.sqrt_le_iff.mp hy).2
  have hlog : Real.log X ≤ 2 * Real.log Y := by
    simpa [Real.log_pow] using Real.log_le_log (by linarith : (0 : ℝ) < X) he
  have hLpos : 0 < Real.log X := (by positivity : (0 : ℝ) < 2 ^ (K + 1)).trans_le hL
  have hyp : 0 < Real.log Y := by linarith
  have hq : (q : ℝ) ≤ Real.log Y ^ (K+1) := by
    apply had.2.1.trans
    have hcomp := pow_le_pow_left₀ hLpos.le hlog (K+1)
    rw [mul_pow, pow_succ (Real.log X)] at hcomp
    have hmul := mul_le_mul_of_nonneg_left hL (pow_nonneg hLpos.le K)
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ (K + 1))
    linarith only [hcomp, hmul]
  have hbase := hi Y (by exact_mod_cast hN.trans hy) q r ⟨had.1, hq, had.2.2⟩ hc
  refine hbase.trans ?_
  have hroot : Real.sqrt (Real.log X) ≤ 2 * Real.sqrt (Real.log Y) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith only [Real.sq_sqrt hyp.le, hlog, hyp]
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot s
  rw [mul_pow] at hp
  have hden := pow_pos (Real.sqrt_pos.mpr hLpos) s
  have hden' := pow_pos (Real.sqrt_pos.mpr hyp) s
  rw [div_mul_eq_mul_div, le_div_iff₀ hden, div_mul_eq_mul_div, div_le_iff₀ hden']
  linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) Y)]


private theorem unit_step_quot (X a : ℕ) (ha : 0 < a) (hX : 1 ≤ (X : ℝ))
    (hcut : 2 * (a : ℝ) ≤ Real.sqrt X) : Real.sqrt X ≤ (X / a : ℕ) := by
  have hp : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX
  have hdiv : 2 * Real.sqrt X ≤ (X : ℝ) / a := by
    apply (le_div_iff₀ hp).2
    nlinarith only [mul_le_mul_of_nonneg_left hcut (Real.sqrt_nonneg X),
      Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) X)]
  have hn := Nat.lt_floor_add_one ((X : ℝ) / a)
  rw [Nat.floor_div_eq_div] at hn
  linarith

private theorem unit_step_major (C L x q y : ℝ) (K : ℕ) (hC : 0 ≤ C)
    (hL : 1 ≤ L) (hx : 1 ≤ x) (hlog : Real.log x = L) (h4 : Real.log 4 ≤ L)
    (hq : 0 ≤ q) (hy : 0 ≤ y) (hqL : q ≤ L ^ K) (hqx : q ≤ x) (hyx : y ≤ x) :
    C * (2 + q) ^ 2 * Real.sqrt (y + 1) * (1 + Real.log (2 + q + y)) ^ 2 ≤
      (144 * C * (L ^ K) ^ 2 * L ^ 2) * Real.sqrt (y + 1) := by
  have hx' : 0 < x := by linarith
  have harg : 2 + q + y ≤ 4 * x := by linarith
  have hlog' := Real.log_le_log (by positivity) harg
  rw [Real.log_mul (by norm_num) hx'.ne', hlog] at hlog'
  have h1 : 2 + q ≤ 3 * L ^ K := by linarith [one_le_pow₀ hL (n := K)]
  have h2 : 1 + Real.log (2 + q + y) ≤ 4 * L := by linarith
  have h2p : 0 ≤ Real.log (2 + q + y) := Real.log_nonneg (by linarith)
  calc
    _ ≤ C * (3 * L ^ K) ^ 2 * Real.sqrt (y + 1) * (4 * L) ^ 2 := by gcongr
    _ = _ := by ring

private theorem unit_step_big_coeff (C L R : ℝ) (K s : ℕ) (hC : 0 ≤ C)
    (hL : 1 ≤ L) (hR : 0 ≤ R) (hRL : R ≤ L) :
    4 * (144 * C * (L ^ K) ^ 2 * L ^ 2) / L ^ (2*K+3+s) *
      (1 + L) * R ^ s ≤ 1152 * C := by
  have hp : 0 < L := by linarith
  calc
    _ ≤ 4 * (144 * C * (L ^ K) ^ 2 * L ^ 2) / L ^ (2*K+3+s) *
        (2 * L) * L ^ s := by gcongr; linarith
    _ = _ := by
      rw [pow_add, pow_add, mul_comm 2 K, pow_mul]
      field_simp
      ring

private theorem unit_step_coeff (M u J E B : ℝ) (s : ℕ)
    (hJ : 1 ≤ J) (_hE : 0 ≤ E) (hB : 0 ≤ B) (_hM : 0 ≤ M)
    (hu0 : 0 ≤ u) (hu : u ≤ E * J) (hm : M ≤ B * J) :
    (M * (1 + u) + 1) * 2 ^ s ≤ ((B * (1 + E) + 1) * 2 ^ s) * J ^ 2 := by
  have h1 : 1 + u ≤ (1 + E) * J := by linarith
  have hJ2 : 1 ≤ J ^ 2 := one_le_pow₀ hJ
  calc
    _ ≤ ((B * J) * ((1 + E) * J) + J ^ 2) * 2 ^ s := by gcongr
    _ = _ := by ring


private theorem unit_step_early (X L R C ρ l : ℝ) (s : ℕ)
    (hX : 1 ≤ X) (hC : 1 ≤ C) (hL : 1 ≤ L) (hR : 0 ≤ R) (hRL : R ≤ L)
    (hρ : ρ ≤ 2 * C * L) (hl : l ≤ 2 * L)
    (hcost : (2 * (C + 1)) * L ^ (s + 1) ≤ Real.sqrt X) :
    (ρ + l * Real.sqrt X) * R ^ s ≤ X := by
  have hT := Real.one_le_sqrt.mpr hX
  have he : ρ + l * Real.sqrt X ≤ 2 * (C + 1) * L * Real.sqrt X := by
    have hρ' := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 2 * C * L)
    linarith only [hρ, hρ', mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg X)]
  calc
    _ ≤ (2 * (C + 1) * L * Real.sqrt X) * L ^ s := by gcongr
    _ = ((2 * (C + 1)) * L ^ (s + 1)) * Real.sqrt X := by ring
    _ ≤ Real.sqrt X * Real.sqrt X := by gcongr
    _ = X := Real.mul_self_sqrt (by linarith)

private theorem unit_step_finish (X W L R D S M u G ρ l T F Z : ℝ) (s : ℕ)
    (hX : 0 ≤ X) (hR : 0 < R) (hS : 0 < S) (hR2 : R * R = L)
    (hDS : D * S = 2 ^ s)
    (hw : W * L ≤ M * D * X * (1 + u) + G * X * (1 + L) + ρ + X * D + l * T)
    (hsm : (M * (1 + u) + 1) * 2 ^ s ≤ F) (hlg : G * (1 + L) * S ≤ Z)
    (he : (ρ + l * T) * S ≤ X) (ht : F + Z + 1 ≤ R) : W ≤ X / (S * R) := by
  apply (le_div_iff₀ (mul_pos hS hR)).2
  apply le_of_mul_le_mul_right _ hR
  calc
    _ = (W * L) * S := by rw [← hR2]; ring
    _ ≤ (M * D * X * (1 + u) + G * X * (1 + L) + ρ + X * D + l * T) * S :=
      mul_le_mul_of_nonneg_right hw hS.le
    _ = X * ((M * (1 + u) + 1) * 2 ^ s + G * (1 + L) * S) + (ρ + l * T) * S := by
      rw [← hDS]
      ring
    _ ≤ X * (F + Z) + X := by gcongr
    _ = X * (F + Z + 1) := by ring
    _ ≤ X * R := mul_le_mul_of_nonneg_left ht hX


theorem unit_step (hk : KernelBounds) :
    UnitSaving 0 ∧ ∀ s : ℕ, UnitSaving s → UnitSaving (s + 1) := by
  classical
  constructor
  · intro K
    exact Eventually.of_forall fun X q r _ _ => by simpa using unit_step_trivial X q r
  intro s ih K
  obtain ⟨C, hC, hratio, hid, hkernel⟩ := hk
  obtain ⟨N, hi⟩ := eventually_atTop.mp (ih (K+1))
  let H := 2*K+3+s
  let E := 2*H+1
  let B : ℝ := E + C * (1 + K)
  let A : ℝ := (B * (1 + E) + 1) * 2 ^ s
  have hC0 : 0 < C := by linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hnat : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hnat
  filter_upwards [hnat.eventually (unit_step_logpow E 2 (by norm_num)),
    hnat.eventually (unit_step_logpow K 1 zero_lt_one),
    hnat.eventually (unit_step_logpow (s+1) (2*(C+1)) (by positivity)),
    hlog.eventually (unit_step_logpow 2 (A + 1152*C + 1) (by positivity)),
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1,
    hlog.eventually_ge_atTop ((2 : ℝ) ^ (K+1)),
    hlog.eventually_ge_atTop (max 2 (Real.log 4)),
    eventually_ge_atTop (max 1 (N^2))] with X hcut hmod hearly htotal hJ hLK hL4 hX
  let L := Real.log (X : ℝ)
  let J := Real.log L
  let R := Real.sqrt L
  let S := R ^ s
  let D := (2 : ℝ) ^ s / S
  let V := L ^ H
  let U := ⌈V ^ 2⌉₊
  change 2 * L ^ E ≤ Real.sqrt X at hcut
  change 1 * L ^ K ≤ Real.sqrt X at hmod
  change 1 ≤ J at hJ
  change max 2 (Real.log 4) ≤ L at hL4
  change (A + 1152*C + 1) * J ^ 2 ≤ R at htotal
  have hL2 := (le_max_left _ _).trans hL4
  have hL : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (le_max_left _ _).trans hX
  have hN : (N : ℝ) ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by
    exact_mod_cast (le_max_right _ _).trans hX)
  have hT : Real.sqrt X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hX1)
  have hR : 0 < R := Real.sqrt_pos.mpr hLp
  have hS : 0 < S := pow_pos hR s
  have hRL : R ≤ L := Real.sqrt_le_self_iff.mpr (Or.inr hL)
  have hV : 0 < V := pow_pos hLp H
  have hV1 : 1 ≤ V := one_le_pow₀ hL
  have hUV : V ^ 2 ≤ (U : ℝ) := Nat.le_ceil _
  have hU1 : 0 < (U : ℝ) := (sq_pos_of_pos hV).trans_le hUV
  have hUE : (U : ℝ) ≤ L ^ E := by
    calc
      _ ≤ V ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg V)).le
      _ ≤ V ^ 2 * L := by
        nlinarith only [one_le_pow₀ hV1 (n := 2), mul_nonneg (sq_nonneg V) (sub_nonneg.mpr hL2)]
      _ = L ^ E := by simp [E, V, pow_succ, pow_mul, Nat.mul_comm 2 H]
  have hUX : U ≤ X := by exact_mod_cast (show (U : ℝ) ≤ X by linarith only [hUE, hcut, hT, hU1])
  have hlogU : Real.log U ≤ (E : ℝ) * J := by
    simpa only [Real.log_pow] using Real.log_le_log hU1 hUE
  intro q r had hc
  have hqpos : (0 : ℝ) < q := by exact_mod_cast had.1
  have hqX : (q : ℝ) ≤ X := by linarith only [had.2.1, hmod, hT]
  have hqlog : Real.log q ≤ (K : ℝ) * J := by
    simpa only [Real.log_pow] using Real.log_le_log hqpos had.2.1
  obtain ⟨hρ, hρ'⟩ := hratio q had.1
  let M := Real.log U + ratio q
  let P := 144 * C * (L ^ K) ^ 2 * L ^ 2
  have hM : 0 ≤ M := add_nonneg (Real.log_natCast_nonneg U) hρ
  have hMB : M ≤ B * J := by
    dsimp only [M, B]
    linarith only [hlogU, hρ', mul_le_mul_of_nonneg_left hqlog hC0.le,
      mul_le_mul_of_nonneg_left hJ hC0.le]
  have hscale (Y b : ℕ) (hy : Real.sqrt X ≤ Y) (hb : b < q) (hbc : b.Coprime q) :
      |ap mu Y q b| ≤ D * Y :=
    unit_step_scale X N K s hX1 hN hLK hi Y q b hy ⟨had.1, had.2.1, hb⟩ hbc
  have hsm (a : ℕ) (ha : a ∈ Icc 1 U) :
      |kernel q a| ≤ M ∧ |unit_step_fiber mu (X / a) q r a| ≤ D * (X / a : ℕ) := by
    obtain ⟨ha1, haU⟩ := mem_Icc.mp ha
    have ha' : (a : ℝ) ≤ U := by exact_mod_cast haU
    constructor
    · have hg : 0 ≤ mg a := ArithmeticFunction.vonMangoldt_nonneg
      apply (abs_sub (mg a) (ratio q)).trans
      rw [abs_of_nonneg hg, abs_of_nonneg hρ]
      exact add_le_add (ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast ha1) ha')) le_rfl
    · rcases unit_step_class q r a had.1 had.2.2 hc with hz | ⟨b, hb, hbc, hb'⟩
      · rw [hz, abs_zero]
        positivity
      · rw [hb']
        exact hscale _ b (unit_step_quot X a ha1 hX1 (by linarith only [ha', hUE, hcut])) hb hbc
  have hlg (b Y : ℕ) (hy : Y ≤ X) :
      |unit_step_fiber (kernel q) Y q r b| ≤ P * Real.sqrt ((Y : ℝ) + 1) := by
    rcases unit_step_class q r b had.1 had.2.2 hc with hz | ⟨c, hcb, hcc, he⟩
    · rw [hz, abs_zero]
      positivity
    · rw [he]
      exact (hkernel Y q c had.1 hcb hcc).trans
        (unit_step_major C L X q Y K hC0.le hL hX1 rfl ((le_max_right _ _).trans hL4)
          hqpos.le (Nat.cast_nonneg _) had.2.1 hqX (by exact_mod_cast hy))
  have hw := unit_step_weighted X q r U hUX D M P V (by positivity) hM (by positivity)
    hV hUV hρ (hid q) hsm hlg
  have hab := unit_step_abel X q r D (Real.sqrt X) (by positivity) (by
    intro k _
    by_cases hy : Real.sqrt X ≤ k
    · linarith only [hscale k r hy had.2.2 hc, Real.sqrt_nonneg X]
    · have hpos : 0 ≤ (k : ℝ) * D := by positivity
      linarith only [unit_step_trivial k q r, lt_of_not_ge hy, hpos])
  have hcoef := unit_step_coeff M (Real.log U) J E B s hJ (Nat.cast_nonneg _) hB hM
    (Real.log_natCast_nonneg _) hlogU hMB
  have hρx : ratio q ≤ 2*C*L := by
    have hq' := Real.log_le_log hqpos hqX
    change Real.log q ≤ L at hq'
    linarith only [hρ', mul_le_mul_of_nonneg_left hq' hC0.le,
      mul_le_mul_of_nonneg_left hL hC0.le]
  have hlx : Real.log ((X : ℝ)+1) ≤ 2*L := by
    have hxx : (X : ℝ) + 1 ≤ (X : ℝ)^2 := by
      have hX2 : (2 : ℝ) ≤ X := by
        have hxlog := Real.log_le_sub_one_of_pos (by linarith : 0 < (X : ℝ))
        linarith only [hxlog, hL2]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hX2) (by positivity : 0 ≤ (X : ℝ)), hX2]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hxx
  rw [pow_succ]
  apply unit_step_finish X _ L R D S M (Real.log U) (4 * P / V) (ratio q)
    (Real.log ((X : ℝ)+1)) (Real.sqrt X) (A * J ^ 2) (1152*C) s
    (Nat.cast_nonneg _) hR hS (Real.mul_self_sqrt hLp.le) (div_mul_cancel₀ _ hS.ne')
  · linarith only [hab, hw]
  · exact hcoef
  · exact unit_step_big_coeff C L R K s hC0.le hL hR.le hRL
  · exact unit_step_early X L R C _ _ s hX1 hC hL hR.le hRL hρx hlx hearly
  · have hJ2 := one_le_pow₀ hJ (n := 2)
    nlinarith only [htotal, hJ2, mul_le_mul_of_nonneg_left hJ2 (by positivity : 0 ≤ 1152*C)]

end WheelLocalP1
-- END unit_step

-- BEGIN all_classes
namespace WheelLocalP1
open Finset Filter

private theorem all_classes_abs_mu (n : ℕ) : |mu n| ≤ 1 := by
  unfold mu
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

private theorem all_classes_abs_lam {n : ℕ} (hn : 0 < n) : |lam n| = 1 := by
  simp [lam, ArithmeticFunction.liouville_apply hn.ne', abs_pow]

private theorem all_classes_lam_mul (d m : ℕ) : lam (d * m) = lam d * lam m := by
  simp [lam, ArithmeticFunction.liouville_apply_mul]

private theorem all_classes_lam_sq {d : ℕ} (hd : 0 < d) (m : ℕ) :
    lam (d ^ 2 * m) = lam m := by
  have hs := congrArg (fun t : ℝ => t ^ 2) (all_classes_abs_lam hd)
  rw [sq_abs, one_pow] at hs
  simpa [pow_two, all_classes_lam_mul] using
    congrArg (fun t : ℝ => t * lam m) hs

private theorem all_classes_mu_piece {a d : ℕ} (ha : Squarefree a) (_hd : 0 < d) :
    mu (d ^ 2 * a) = if d = 1 then lam a else 0 := by
  by_cases h : d = 1
  · simp [h, mu, lam, ArithmeticFunction.moebius_apply_of_squarefree ha,
      ArithmeticFunction.liouville_apply ha.ne_zero]
  · have hns : ¬Squarefree (d ^ 2 * a) := by
      intro hs
      exact h (Nat.isUnit_iff.mp (hs d (by simp [← pow_two])))
    simp [h, mu, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]

-- In the decomposition e²a with a squarefree, the square divisors are exactly v² for v ∣ e.
private theorem all_classes_sq_dvd {v e a : ℕ} (hv : 0 < v) (he : 0 < e)
    (ha : Squarefree a) : v ^ 2 ∣ e ^ 2 * a ↔ v ∣ e := by
  constructor
  · intro h
    apply (Nat.factorization_le_iff_dvd hv.ne' he.ne').mp
    intro p
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hv.ne')
      (mul_ne_zero (pow_ne_zero 2 he.ne') ha.ne_zero)).mpr h p
    simp only [Nat.factorization_mul (pow_ne_zero 2 he.ne') ha.ne_zero,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul] at hle
    have := (Nat.squarefree_iff_factorization_le_one ha.ne_zero).mp ha p
    omega
  · intro h
    exact (pow_dvd_pow_of_dvd h 2).trans (dvd_mul_right _ _)

private theorem all_classes_divs {X e a : ℕ} (he : 0 < e) (ha : Squarefree a)
    (hX : e ^ 2 * a ≤ X) :
    (Icc 1 X).filter (fun v => v ^ 2 ∣ e ^ 2 * a) = e.divisors := by
  ext v
  simp only [mem_filter, mem_Icc, Nat.mem_divisors, ne_eq, he.ne', not_false_eq_true,
    and_true]
  constructor
  · rintro ⟨⟨hv, _⟩, h⟩
    exact (all_classes_sq_dvd hv he ha).mp h
  · intro h
    have hv := Nat.pos_of_dvd_of_pos h he
    have hle := Nat.le_of_dvd he h
    have hap := Nat.pos_of_ne_zero ha.ne_zero
    exact ⟨⟨hv, by nlinarith [Nat.mul_le_mul_left (e ^ 2) hap]⟩,
      (all_classes_sq_dvd hv he ha).mpr h⟩

private theorem all_classes_quot {v e a : ℕ} (hv : 0 < v) (h : v ∣ e) :
    e ^ 2 * a / v ^ 2 = (e / v) ^ 2 * a := by
  obtain ⟨k, rfl⟩ := h
  simp [mul_pow, mul_assoc, hv.ne']

private theorem all_classes_lam_conv {n X : ℕ} (hn : 0 < n) (hX : n ≤ X) :
    lam n = ∑ v ∈ (Icc 1 X).filter (fun v => v ^ 2 ∣ n), 1 * mu (n / v ^ 2) := by
  obtain ⟨a,e,_,he,rfl,ha⟩ := Nat.sq_mul_squarefree_of_pos hn
  rw [all_classes_divs he ha hX, all_classes_lam_sq he]
  symm
  rw [sum_eq_single e]
  · simp [all_classes_quot he (dvd_refl e), Nat.div_self he, mu, lam,
      ArithmeticFunction.moebius_apply_of_squarefree ha,
      ArithmeticFunction.liouville_apply ha.ne_zero]
  · intro v hv hne
    obtain ⟨h, _⟩ := Nat.mem_divisors.mp hv
    have hp := Nat.pos_of_dvd_of_pos h he
    have hq := Nat.div_pos (Nat.le_of_dvd he h) hp
    have h1 : e / v ≠ 1 := by
      intro h1
      have hmul := Nat.div_mul_cancel h
      simp [h1] at hmul
      exact hne hmul
    simp [all_classes_quot hp h, all_classes_mu_piece ha hq, h1]
  · simp [he.ne']

private theorem all_classes_mu_conv {n X : ℕ} (hn : 0 < n) (hX : n ≤ X) :
    mu n = ∑ v ∈ (Icc 1 X).filter (fun v => v ^ 2 ∣ n), mu v * lam (n / v ^ 2) := by
  obtain ⟨a,e,_,he,rfl,ha⟩ := Nat.sq_mul_squarefree_of_pos hn
  rw [all_classes_divs he ha hX, all_classes_mu_piece ha he]
  have hsum : (∑ v ∈ e.divisors, mu v) = if e = 1 then 1 else 0 := by
    have h := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta e
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    unfold mu
    split_ifs at * <;> exact_mod_cast h
  calc
    _ = (∑ v ∈ e.divisors, mu v) * lam a := by rw [hsum]; split_ifs <;> simp
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro v hv
      have h := (Nat.mem_divisors.mp hv).1
      have hp := Nat.pos_of_dvd_of_pos h he
      rw [all_classes_quot hp h, all_classes_lam_sq (Nat.div_pos (Nat.le_of_dvd he h) hp)]

private def all_classes_fiber (f : ℕ → ℝ) (Y c q r : ℕ) : ℝ :=
  ∑ m ∈ (Icc 1 Y).filter (fun m => (c * m) % q = r), f m

private theorem all_classes_dilate (f : ℕ → ℝ) (X c q r : ℕ) (hc : 0 < c) :
    (∑ n ∈ (res X q r).filter (fun n => c ∣ n), f (n / c)) =
      all_classes_fiber f (X / c) c q r := by
  unfold all_classes_fiber res
  symm
  apply sum_nbij' (fun m => c * m) (fun n => n / c)
  · intro m hm
    obtain ⟨⟨hm,hmX⟩, hr⟩ := (mem_filter.mp hm).imp_left mem_Icc.mp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hc hm,
      (Nat.mul_comm m c) ▸ (Nat.le_div_iff_mul_le hc).mp hmX⟩, hr⟩, dvd_mul_right c m⟩
  · intro n hn
    obtain ⟨hn, hc'⟩ := mem_filter.mp hn
    obtain ⟨hI,hr⟩ := mem_filter.mp hn
    have h := mem_Icc.mp hI
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h.1 hc') hc,
      Nat.div_le_div_right h.2⟩, by simpa [Nat.mul_div_cancel' hc'] using hr⟩
  · intro m _
    exact Nat.mul_div_cancel_left m hc
  · intro n h
    exact Nat.mul_div_cancel' (mem_filter.mp h).2
  · intro m _
    simp [hc.ne']

private theorem all_classes_ap_conv (f g w : ℕ → ℝ) (X q r : ℕ)
    (h : ∀ n, 0 < n → n ≤ X →
      g n = ∑ v ∈ (Icc 1 X).filter (fun v => v ^ 2 ∣ n), w v * f (n / v ^ 2)) :
    ap g X q r = ∑ v ∈ Icc 1 X, w v * all_classes_fiber f (X / v ^ 2) (v ^ 2) q r := by
  unfold ap
  calc
    _ = ∑ n ∈ res X q r, ∑ v ∈ Icc 1 X,
        if v ^ 2 ∣ n then w v * f (n / v ^ 2) else 0 := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hn1,hnX⟩ := mem_Icc.mp (mem_filter.mp hn).1
      rw [h n hn1 hnX, sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v hv
      rw [← sum_filter, ← mul_sum, all_classes_dilate _ _ _ _ _ (pow_pos (mem_Icc.mp hv).1 _)]

private theorem all_classes_fiber_trivial {f : ℕ → ℝ} (hf : ∀ n, 0 < n → |f n| ≤ 1)
    (Y c q r : ℕ) : |all_classes_fiber f Y c q r| ≤ Y := by
  unfold all_classes_fiber
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ (Icc 1 Y).filter (fun m => (c * m) % q = r), (1 : ℝ) :=
      sum_le_sum fun m hm => hf m (mem_Icc.mp (mem_filter.mp hm).1).1
    _ ≤ Y := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (card_filter_le ..).trans_eq (by simp : (Icc 1 Y).card = Y)

-- A solution t identifies the entire fiber modulo q / gcd(q,c).
private theorem all_classes_fiber_class (f : ℕ → ℝ) (Y c q r : ℕ) (hq : 0 < q)
    (hr : r < q) : all_classes_fiber f Y c q r = 0 ∨
    ∃ k b, 0 < k ∧ k ≤ q ∧ b < k ∧ (Nat.Coprime r q → Nat.Coprime b k) ∧
      all_classes_fiber f Y c q r = ap f Y k b := by
  by_cases hex : ∃ t, (c * t) % q = r
  · obtain ⟨t,ht⟩ := hex
    let d := q.gcd c
    let k := q / d
    have hd : 0 < d := Nat.gcd_pos_of_pos_left c hq
    have hdq : d ∣ q := Nat.gcd_dvd_left q c
    have hdc : d ∣ c := Nat.gcd_dvd_right q c
    have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hq hdq) hd
    have hdk : d * k = q := Nat.mul_div_cancel' hdq
    have hkq : k ∣ q := ⟨d, by rw [mul_comm, hdk]⟩
    have ht' : c * t ≡ r [MOD q] := ht.trans (Nat.mod_eq_of_lt hr).symm
    right
    refine ⟨k, t % k, hk, Nat.div_le_self q d, Nat.mod_lt _ hk, ?_, ?_⟩
    · intro hrq
      have hct : Nat.Coprime (c * t) q := ht'.gcd_eq.trans hrq
      have htk := (Nat.Coprime.coprime_dvd_right hkq (Nat.coprime_mul_iff_left.mp hct).2)
      exact (Nat.mod_modEq t k).gcd_eq.trans htk
    · unfold all_classes_fiber ap res
      congr 1
      apply filter_congr
      intro m _
      change (c * m) % q = r ↔ m ≡ t [MOD k]
      rw [← ht]
      constructor
      · exact fun h => Nat.ModEq.cancel_left_div_gcd hq h
      · intro h
        have h' := (h.mul_left' d).mul_left (c / d)
        rw [hdk, ← mul_assoc, ← mul_assoc, Nat.div_mul_cancel hdc] at h'
        exact h'
  · left
    push Not at hex
    simp [all_classes_fiber, hex]

private theorem all_classes_lam_reduce (X q r : ℕ) (hq : 0 < q) (hr : r < q) :
    ∃ Y k b, Y ≤ X ∧ 0 < k ∧ k ≤ q ∧ b < k ∧ Nat.Coprime b k ∧
      |ap lam X q r| = |ap lam Y k b| := by
  let d := r.gcd q
  let k := q / d
  let b := r / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right r hq
  have hdq : d ∣ q := Nat.gcd_dvd_right r q
  have hdr : d ∣ r := Nat.gcd_dvd_left r q
  have hq' : d * k = q := Nat.mul_div_cancel' hdq
  have hr' : d * b = r := Nat.mul_div_cancel' hdr
  have hbr : b < k := Nat.div_lt_div_of_lt_of_dvd hdq hr
  refine ⟨X / d, k, b, Nat.div_le_self .., Nat.div_pos (Nat.le_of_dvd hq hdq) hd,
    Nat.div_le_self .., hbr, Nat.coprime_div_gcd_div_gcd hd, ?_⟩
  have hmem (n : ℕ) (hn : n ∈ res X q r) : d ∣ n := by
    have h : n ≡ r [MOD q] := (mem_filter.mp hn).2.trans (Nat.mod_eq_of_lt hr).symm
    exact (h.dvd_iff hdq).mpr hdr
  have heq : ap lam X q r = lam d * ap lam (X / d) k b := by
    calc
      _ = lam d * ∑ n ∈ (res X q r).filter (fun n => d ∣ n), lam (n / d) := by
        rw [filter_true_of_mem hmem, mul_sum]
        apply sum_congr rfl
        intro n hn
        rw [← all_classes_lam_mul, Nat.mul_div_cancel' (hmem n hn)]
      _ = _ := by
        rw [all_classes_dilate _ _ _ _ _ hd]
        unfold all_classes_fiber ap res
        congr 2
        apply filter_congr
        intro m _
        rw [← hq', ← hr', Nat.mul_mod_mul_left, Nat.mul_right_inj hd.ne']
  rw [heq, abs_mul, all_classes_abs_lam hd, one_mul]

private def all_classes_saving (u : Prop) (f : ℕ → ℝ) : Prop :=
  ∀ K B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ q r : ℕ, admissible X K q r →
    (u → Nat.Coprime r q) → |ap f X q r| ≤ budget X B

private theorem all_classes_log_ge (a : ℝ) :
    ∀ᶠ X : ℕ in atTop, a ≤ Real.log X :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop a

private theorem all_classes_log_pow_le (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, (Real.log X) ^ A ≤ (X : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (A : ℝ) (s := 1) (by norm_num)).bound
    (show 0 < (1 : ℝ) by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, all_classes_log_ge 0] with X hx hlog
  simpa [Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg (Nat.cast_nonneg X : (0 : ℝ) ≤ X)] using hx

-- For X ≤ Y² compare logarithms. For Y² < X the trivial bound Y fits the budget.
private theorem all_classes_endpoints {u : Prop} {f : ℕ → ℝ}
    (hs : all_classes_saving u f) (hf : ∀ n, 0 < n → |f n| ≤ 1) (K A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ Y q r : ℕ, Y ≤ X → admissible X K q r →
      (u → Nat.Coprime r q) → |ap f Y q r| ≤ budget X A := by
  have hy := (hs (2 * K) (2 * A)).and (all_classes_log_ge 2)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hy
  filter_upwards [eventually_ge_atTop (N ^ 2 + 1), all_classes_log_ge 1,
    all_classes_log_pow_le (2 * A)] with X hX hlog hpow
  intro Y q r hYX had hr
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  by_cases hlarge : X ≤ Y ^ 2
  · have hyN : N ≤ Y := by nlinarith only [hX, hlarge]
    obtain ⟨hsY,hlogY⟩ := hN Y hyN
    have hxy : Real.log X ≤ (Real.log Y) ^ 2 := by
      have h := Real.log_le_log hx (show (X : ℝ) ≤ (Y : ℝ) ^ 2 by exact_mod_cast hlarge)
      rw [Real.log_pow] at h
      norm_num at h
      nlinarith [mul_nonneg (sub_nonneg.mpr hlogY) (by linarith : 0 ≤ Real.log Y)]
    have hmod : admissible Y (2 * K) q r :=
      ⟨had.1, had.2.1.trans (by rw [pow_mul]; gcongr), had.2.2⟩
    refine (hsY q r hmod hr).trans ?_
    unfold budget
    apply div_le_div₀ (by positivity) (by exact_mod_cast hYX) (by positivity)
    rw [pow_mul]
    gcongr
  · have htr : |ap f Y q r| ≤ Y := by
      simpa [all_classes_fiber, ap, res] using all_classes_fiber_trivial hf Y 1 q r
    refine htr.trans ((le_div_iff₀ (pow_pos (by linarith : 0 < Real.log X) A)).mpr ?_)
    have hy2 : (Y : ℝ) ^ 2 ≤ X := by exact_mod_cast (le_of_not_ge hlarge)
    rw [mul_comm 2 A, pow_mul] at hpow
    nlinarith only [hy2, hpow, sq_nonneg ((Y : ℝ) - (Real.log X) ^ A)]

private theorem all_classes_square_tail (D X : ℕ) :
    (∑ v ∈ Icc (D + 1) X, (X : ℝ) / (v : ℝ) ^ 2) ≤ 2 * X / (D + 1) := by
  by_cases hDX : D + 1 ≤ X
  · calc
      _ ≤ ∑ v ∈ Icc (D + 1) X,
          (-(2 * X : ℝ) / ((v + 1 : ℕ) : ℝ) - (-(2 * X : ℝ) / v)) := by
        apply sum_le_sum
        intro v hv
        have hv1 : 1 ≤ v := (Nat.le_add_left 1 D).trans (mem_Icc.mp hv).1
        have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv1
        push_cast
        field_simp
        nlinarith only [mul_nonneg (Nat.cast_nonneg X) (sub_nonneg.mpr hv')]
      _ = _ := (sum_Icc_sub hDX (fun v : ℕ => -(2 * X : ℝ) / v))
      _ ≤ _ := by push_cast; simp only [neg_div]; linarith [div_nonneg (show 0 ≤ 2 * (X : ℝ) by positivity)
                                           (show 0 ≤ (X : ℝ) + 1 by positivity)]
  · rw [Icc_eq_empty_of_lt (by omega), sum_empty]
    positivity

private theorem all_classes_split (F : ℕ → ℝ) (X D : ℕ) (U : ℝ) (hU : 0 ≤ U)
    (hs : ∀ v, 0 < v → v ≤ D → F v ≤ U)
    (ht : ∀ v, 0 < v → F v ≤ (X : ℝ) / (v : ℝ) ^ 2) :
    ∑ v ∈ Icc 1 X, F v ≤ D * U + 2 * X / (D + 1) := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 X) (fun v => v ≤ D)]
  apply add_le_add
  · calc
      _ ≤ ∑ _v ∈ (Icc 1 X).filter (fun v => v ≤ D), U :=
        sum_le_sum fun v hv => hs v (mem_Icc.mp (mem_filter.mp hv).1).1 (mem_filter.mp hv).2
      _ ≤ D * U := by
        simp only [sum_const, nsmul_eq_mul]
        gcongr
        have hsub : (Icc 1 X).filter (fun v => v ≤ D) ⊆ Icc 1 D := by
          intro v hv
          exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
        simpa using card_le_card hsub
  · have heq : (Icc 1 X).filter (fun v => ¬v ≤ D) = Icc (D + 1) X := by
      ext v
      simp only [mem_filter, mem_Icc]
      omega
    rw [heq]
    exact (sum_le_sum fun v hv => ht v (by have := (mem_Icc.mp hv).1; omega)).trans
      (all_classes_square_tail D X)

private theorem all_classes_transfer {u : Prop} {f g w : ℕ → ℝ}
    (hs : all_classes_saving u f) (hf : ∀ n, 0 < n → |f n| ≤ 1)
    (hw : ∀ n, |w n| ≤ 1)
    (hc : ∀ {n X : ℕ}, 0 < n → n ≤ X →
      g n = ∑ v ∈ (Icc 1 X).filter (fun v => v ^ 2 ∣ n), w v * f (n / v ^ 2)) :
    all_classes_saving u g := by
  intro K B
  filter_upwards [all_classes_endpoints hs hf K ((B + 1) * 2),
    all_classes_log_ge 3] with X hsave hlog
  intro q r had hr
  -- Up to Z use the stronger endpoint saving. Beyond Z sum the trivial X/v² bound.
  let Z := (Real.log X) ^ (B + 1)
  let D := ⌊Z⌋₊
  have hL : 0 < Real.log X := by linarith
  have hZ : 0 < Z := pow_pos hL _
  have hD : (D : ℝ) ≤ Z := Nat.floor_le hZ.le
  have hDZ : Z ≤ (D : ℝ) + 1 := (Nat.lt_floor_add_one Z).le
  let F := fun v : ℕ => all_classes_fiber f (X / v ^ 2) (v ^ 2) q r
  have hsmall (v : ℕ) : |F v| ≤ X / Z ^ 2 := by
    obtain h | ⟨k,b,hk,hkq,hb,hub,h⟩ :=
      all_classes_fiber_class f (X / v ^ 2) (v ^ 2) q r had.1 had.2.2
    · change |all_classes_fiber ..| ≤ _
      rw [h, abs_zero]
      positivity
    · have had' : admissible X K k b :=
        ⟨hk, (show (k : ℝ) ≤ q by exact_mod_cast hkq).trans had.2.1, hb⟩
      have hh := hsave (X / v ^ 2) k b (Nat.div_le_self ..) had' (fun hu => hub (hr hu))
      simpa only [F, h, budget, pow_mul, Z] using hh
  have htail (v : ℕ) : |F v| ≤ X / (v : ℝ) ^ 2 := by
    refine (all_classes_fiber_trivial hf _ _ _ _).trans ?_
    simpa using (Nat.cast_div_le : ((X / v ^ 2 : ℕ) : ℝ) ≤ X / ((v ^ 2 : ℕ) : ℝ))
  rw [all_classes_ap_conv f g w X q r (fun _ => hc)]
  calc
    _ ≤ ∑ v ∈ Icc 1 X, |w v * F v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ Icc 1 X, |F v| := by
      apply sum_le_sum
      intro v _
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw v)
    _ ≤ D * (X / Z ^ 2) + 2 * X / (D + 1) :=
      all_classes_split _ X D _ (by positivity) (fun v _ _ => hsmall v) (fun v _ => htail v)
    _ ≤ Z * (X / Z ^ 2) + 2 * X / Z := by gcongr
    _ = 3 * X / Z := by field_simp; ring
    _ ≤ budget X B := by
      unfold budget Z
      rw [pow_succ]
      apply (div_le_div_iff₀ (mul_pos (pow_pos hL _) hL) (pow_pos hL _)).mpr
      nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg X) (pow_pos hL B).le)
        (sub_nonneg.mpr hlog)]

theorem all_classes (hu : ∀ s : ℕ, UnitSaving s) : Saving mu ∧ Saving lam := by
  have hm : all_classes_saving True mu := by
    intro K B
    filter_upwards [hu (2 * B) K, all_classes_log_ge 0] with X hh hlog
    intro q r had hr
    simpa only [budget, pow_mul, Real.sq_sqrt hlog] using hh q r had (hr trivial)
  have hμ (n : ℕ) (_ : 0 < n) := all_classes_abs_mu n
  have hlam (n : ℕ) (hn : 0 < n) := (all_classes_abs_lam hn).le
  have hl : all_classes_saving True lam :=
    all_classes_transfer (w := fun _ => 1) hm hμ (by simp) all_classes_lam_conv
  have hl' : Saving lam := by
    intro K B
    filter_upwards [all_classes_endpoints hl hlam K B] with X hh
    intro q r had
    obtain ⟨Y,k,b,hYX,hk,hkq,hb,hbk,h⟩ := all_classes_lam_reduce X q r had.1 had.2.2
    rw [h]
    exact hh Y k b hYX ⟨hk, (show (k : ℝ) ≤ q by exact_mod_cast hkq).trans had.2.1, hb⟩
      (fun _ => hbk)
  refine ⟨?_,hl'⟩
  have hla : all_classes_saving False lam := by
    intro K B
    filter_upwards [hl' K B] with X hh q r had _
    exact hh q r had
  have hma := all_classes_transfer hla hlam all_classes_abs_mu all_classes_mu_conv
  intro K B
  filter_upwards [hma K B] with X hh q r had
  exact hh q r had False.elim

end WheelLocalP1
-- END all_classes

-- BEGIN wheel_expansion
namespace WheelLocalP1
noncomputable section
open Finset Filter Real ErdosStraus.RoughEstimates ErdosStraus.PrimeEstimates.Mertens

private lemma wheel_expansion_mem {p Y : ℕ} :
    p ∈ primes Y ↔ p.Prime ∧ z Y < p ∧ (p : ℝ) ≤ z Y ^ 4 := by
  simp only [primes, mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hb, hp, hl⟩
    exact ⟨hp, hl, (Nat.le_floor_iff' hp.ne_zero).mp hb⟩
  · rintro ⟨hp, hl, hb⟩
    exact ⟨Nat.le_floor hb, hp, hl⟩

private lemma wheel_expansion_mass :
    ∀ᶠ Y : ℕ in atTop, log 2 ≤ ∑ p ∈ primes Y, 1 / (p : ℝ) ∧
      (∑ p ∈ primes Y, 1 / (p : ℝ)) ≤ 3 := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  have hu := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hv : Tendsto (fun Y : ℕ => (log (log Y)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hu
  have hz : Tendsto z atTop atTop := tendsto_exp_atTop.comp hv
  have hlog : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [hz.eventually_ge_atTop 2, hv.eventually_ge_atTop (4*C/log 2)] with Y hY hlarge
  change 4*C/log 2 ≤ (log (log Y)) ^ 2 at hlarge
  rw [← show log (z Y) = (log (log Y)) ^ 2 from log_exp _] at hlarge
  have hpos : 0 < log (z Y) := log_pos (by linarith)
  have hpow : z Y ≤ z Y ^ 4 := le_self_pow₀ (by linarith) (by decide)
  have heq : primes Y = primesUpTo ⌊z Y ^ 4⌋₊ \ primesUpTo ⌊z Y⌋₊ := by
    ext p
    rw [wheel_expansion_mem, Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo]
    by_cases hp : p.Prime
    · simp only [hp, true_and, Nat.le_floor_iff' hp.ne_zero, not_le]
      exact and_comm
    · simp [hp]
  have hsub : primesUpTo ⌊z Y⌋₊ ⊆ primesUpTo ⌊z Y ^ 4⌋₊ := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_primesUpTo.mp hp
    exact mem_primesUpTo.mpr ⟨h1,h2.trans (Nat.floor_mono hpow)⟩
  have hs : (∑ p ∈ primes Y, 1 / (p : ℝ)) =
      primeReciprocalSum ⌊z Y ^ 4⌋₊ - primeReciprocalSum ⌊z Y⌋₊ := by
    rw [heq]
    exact eq_sub_of_add_eq (sum_sdiff hsub)
  have hlo := abs_le.mp (hM _ hY)
  have hhi := abs_le.mp (hM _ (hY.trans hpow))
  rw [log_pow, Nat.cast_ofNat, log_mul (by norm_num) hpos.ne'] at hhi
  have h4 : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have hsmall : C / log (z Y) ≤ log 2 / 4 := by
    apply (div_le_iff₀ hpos).2
    linarith [(div_le_iff₀ hlog).mp hlarge]
  have hsmall' : C / (4 * log (z Y)) ≤ C / log (z Y) :=
    div_le_div_of_nonneg_left hC.le hpos (by linarith)
  rw [hs]
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma wheel_expansion_density (Y : ℕ)
    (hY : log 2 ≤ ∑ p ∈ primes Y, 1 / (p : ℝ)) :
    0 ≤ density Y ∧ density Y ≤ 1 / 2 := by
  have hfac (p : ℕ) (hp : p ∈ primes Y) : 0 ≤ 1 - 1 / (p : ℝ) := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (wheel_expansion_mem.mp hp).1.two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).2 (by linarith))
  refine ⟨prod_nonneg hfac, ?_⟩
  calc
    density Y ≤ ∏ p ∈ primes Y, exp (-(1 / (p : ℝ))) :=
      Finset.prod_le_prod₀ hfac fun p _ => by linarith [add_one_le_exp (-(1 / (p : ℝ)))]
    _ = exp (-(∑ p ∈ primes Y, 1 / (p : ℝ))) := by rw [← exp_sum, sum_neg_distrib]
    _ ≤ exp (-log 2) := exp_le_exp.mpr (neg_le_neg hY)
    _ = 1 / 2 := by rw [exp_neg, exp_log (by norm_num)]; norm_num

private def wheel_expansion_rank (Y : ℕ) := ⌊(log (log Y)) ^ 2⌋₊

private lemma wheel_expansion_scale {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y : ℕ in atTop, (z Y ^ 4) ^ (wheel_expansion_rank Y + 1) < (Y : ℝ) ^ δ := by
  have hu := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hu
  filter_upwards [hu.eventually_ge_atTop 1, ht.eventually_lt_const (show 0 < δ/8 by positivity),
    eventually_ge_atTop (2 : ℕ)] with Y h1 he hY
  let u := log (log (Y : ℝ))
  change 1 ≤ u at h1
  change u ^ 4 * exp (-u) < δ / 8 at he
  have hlog : 0 < log (Y : ℝ) := log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hU : exp u = log Y := exp_log hlog
  rw [exp_neg, ← div_eq_mul_inv] at he
  have h4 := (div_lt_iff₀ (exp_pos u)).mp he
  have hk : (wheel_expansion_rank Y : ℝ) ≤ u ^ 2 := Nat.floor_le (sq_nonneg u)
  rw [Real.rpow_def_of_pos (by positivity : 0 < (Y : ℝ)), z, ← exp_nat_mul, ← exp_nat_mul,
    exp_lt_exp]
  change _ * (4 * u ^ 2) < log Y * δ
  push_cast
  have hb : (wheel_expansion_rank Y : ℝ) + 1 ≤ 2 * u ^ 2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 4 * u ^ 2)
  rw [hU] at h4
  nlinarith only [hh, h4]

private lemma wheel_expansion_thresholds (A H : ℕ) :
    ∀ᶠ Y : ℕ in atTop, (log Y) ^ H < z Y ∧
      2 * exp (6 * exp 1) / exp ((wheel_expansion_rank Y + 1 : ℕ) : ℝ) ≤
        1 / (log Y) ^ A := by
  have hu := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hu.eventually_ge_atTop ((A : ℝ) + H + 6 * exp 1 + 4),
    eventually_ge_atTop (2 : ℕ)] with Y hU hY
  let u := log (log (Y : ℝ))
  change (A : ℝ) + H + 6 * exp 1 + 4 ≤ u at hU
  have he := exp_pos 1
  have hA : 0 ≤ (A : ℝ) := by positivity
  have hH : 0 ≤ (H : ℝ) := by positivity
  have h1 : 1 ≤ u := by linarith
  have hlog : 0 < log (Y : ℝ) := log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hex (i : ℕ) : (log (Y : ℝ)) ^ i = exp ((i : ℝ) * u) := by
    rw [exp_nat_mul, show exp u = log Y from exp_log hlog]
  have hk : u ^ 2 < (wheel_expansion_rank Y : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · rw [hex, z, exp_lt_exp]
    change (H : ℝ) * u < u ^ 2
    nlinarith [mul_pos (show 0 < u - H by linarith) (show 0 < u by linarith)]
  · rw [hex, div_le_div_iff₀ (exp_pos _) (exp_pos _), one_mul]
    calc
      2 * exp (6 * exp 1) * exp ((A : ℝ) * u)
          ≤ exp 1 * exp (6 * exp 1) * exp ((A : ℝ) * u) := by
        gcongr
        linarith [add_one_le_exp (1 : ℝ)]
      _ ≤ _ := by
        rw [← exp_add, ← exp_add, exp_le_exp]
        push_cast
        nlinarith [mul_nonneg (show 0 ≤ u - A - 6 * exp 1 - 2 by linarith)
            (show 0 ≤ u by linarith), mul_nonneg (show 0 ≤ u - 1 by linarith)
            (show 0 ≤ 6 * exp 1 + 2 by positivity)]

private def wheel_expansion_val (s : Finset ℕ) := ∏ p ∈ s, p

private lemma wheel_expansion_factors {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (wheel_expansion_val s).primeFactors = s := Nat.primeFactors_prod hs

private lemma wheel_expansion_tau (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (wheel_expansion_val s).divisors.card = 2 ^ s.card := by
  classical
  unfold wheel_expansion_val
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hrest : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hprime (hrest q hq)).mpr (fun e => hp (e ▸ hq))
    rw [prod_insert hp, hc.card_divisors_mul, ih hrest, hprime.divisors, card_insert_of_notMem hp,
      pow_succ]
    simp [Ne.symm hprime.ne_one, mul_comm]

private lemma wheel_expansion_hit (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℕ) :
    (if wheel_expansion_val s ∣ n then (1 : ℝ) else 0) =
      ∏ p ∈ s, (if p ∣ n then (1 : ℝ) else 0) := by
  rw [prod_boole]
  have he : wheel_expansion_val s ∣ n ↔ ∀ p ∈ s, p ∣ n := by
    refine ⟨fun hd p hp => (dvd_prod_of_mem id hp).trans hd, fun hall => ?_⟩
    by_cases hn : n = 0
    · simp [hn]
    · exact (prod_dvd_prod_of_subset s n.primeFactors id (fun p hp =>
        Nat.mem_primeFactors.mpr ⟨hs p hp, hall p hp, hn⟩)).trans n.prod_primeFactors_dvd
  simp only [he]

private def wheel_expansion_upto (P : Finset ℕ) (k : ℕ) :=
  (range (k + 1)).biUnion (fun j => P.powersetCard j)

private lemma wheel_expansion_upto_mem {s P : Finset ℕ} {k : ℕ} :
    s ∈ wheel_expansion_upto P k ↔ s ⊆ P ∧ s.card ≤ k := by
  simp [wheel_expansion_upto, mem_powersetCard]
  exact and_comm

private def wheel_expansion_coeff (F : Finset (Finset ℕ)) (c : Finset ℕ → ℝ) (l : ℕ) :=
  if l ∈ F.image wheel_expansion_val then c l.primeFactors else 0

private lemma wheel_expansion_sum (F : Finset (Finset ℕ)) (L : Finset ℕ)
    (hf : ∀ s ∈ F, ∀ p ∈ s, p.Prime) (hl : ∀ s ∈ F, wheel_expansion_val s ∈ L)
    (c : Finset ℕ → ℝ) (g : ℕ → ℝ → ℝ) (hg : ∀ l, g l 0 = 0) :
    (∑ l ∈ L, g l (wheel_expansion_coeff F c l)) =
      ∑ s ∈ F, g (wheel_expansion_val s) (c s) := by
  classical
  have hsub : F.image wheel_expansion_val ⊆ L := by
    intro l hl'
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hl'
    exact hl s hs
  rw [← sum_subset hsub (fun l _ hnot => by simp [wheel_expansion_coeff, hnot, hg]),
    sum_image]
  · apply sum_congr rfl
    intro s hs
    simp [wheel_expansion_coeff, mem_image_of_mem _ hs, wheel_expansion_factors (hf s hs)]
  · intro s hs t ht he
    simpa only [wheel_expansion_factors (hf s hs), wheel_expansion_factors (hf t ht)]
      using congrArg Nat.primeFactors he

private lemma wheel_expansion_range {Y : ℕ} {δ : ℝ} {k : ℕ}
    (hsize : (z Y ^ 4) ^ (k + 1) ≤ (Y : ℝ) ^ δ)
    {s : Finset ℕ} (hs : s ⊆ primes Y) (hk : s.card ≤ k + 1) :
    wheel_expansion_val s ∈ shortRange Y δ := by
  have hprime (p : ℕ) (hp : p ∈ s) := (wheel_expansion_mem.mp (hs hp)).1
  have hz : 1 ≤ z Y := one_le_exp (sq_nonneg _)
  refine mem_Icc.mpr ⟨Finset.prod_pos (fun p hp => (hprime p hp).pos), Nat.le_floor ?_⟩
  calc
    (wheel_expansion_val s : ℝ) = ∏ p ∈ s, (p : ℝ) := by simp [wheel_expansion_val]
    _ ≤ ∏ _p ∈ s, z Y ^ 4 := Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p)
      (fun p hp => (wheel_expansion_mem.mp (hs hp)).2.2)
    _ = _ := prod_const _
    _ ≤ _ := (pow_le_pow_right₀ (one_le_pow₀ hz) hk).trans hsize

private def wheel_expansion_signed (d : ℝ) (s : Finset ℕ) : ℝ :=
  ((-1 : ℝ) ^ s.card - (if s = ∅ then d else 0)) / (1 - d)

private lemma wheel_expansion_signed_bound {d : ℝ} (hd : d ≤ 1/2) (s : Finset ℕ) :
    |wheel_expansion_signed d s| ≤ 2 := by
  have hpos : 0 < 1-d := by linarith
  by_cases hs : s = ∅
  · simp [wheel_expansion_signed, hs, hpos.ne']
  · simp only [wheel_expansion_signed, ite_eq_right hs, sub_zero, abs_div, abs_pow, abs_neg,
      abs_one, one_pow, abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr (by linarith)

private lemma wheel_expansion_signed_sum (P : Finset ℕ) (k : ℕ) (d : ℝ) (w : ℕ → ℝ) :
    (∑ s ∈ wheel_expansion_upto P k, wheel_expansion_signed d s * ∏ p ∈ s, w p) =
      (truncation P w k - d) / (1 - d) := by
  classical
  have htr : (∑ s ∈ wheel_expansion_upto P k, (-1 : ℝ) ^ s.card * ∏ p ∈ s, w p) =
      truncation P w k := by
    rw [wheel_expansion_upto, sum_biUnion (fun i _ j _ hij => disjoint_powersetCard_of_ne hij P P)]
    apply sum_congr rfl
    intro j _
    rw [elementary, mul_sum]
    exact sum_congr rfl fun s hs => by rw [(mem_powersetCard.mp hs).2]
  have he : ∅ ∈ wheel_expansion_upto P k := wheel_expansion_upto_mem.mpr (by simp)
  simp only [wheel_expansion_signed, div_mul_eq_mul_div, sub_mul, ite_mul, zero_mul,
    ← sum_div, sum_sub_distrib, htr]
  simp [he]

private lemma wheel_expansion_bon (P : Finset ℕ) (w : ℕ → ℝ) (k : ℕ)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) :
    |(∏ p ∈ P, (1 - w p)) - truncation P w k| ≤ elementary P w (k+1) := by
  obtain ⟨hlo,hhi⟩ := bonferroni P w hw k
  rw [← abs_of_nonneg hlo, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_sub_comm] at hhi
  exact hhi

private lemma wheel_expansion_miss (Y n : ℕ) :
    miss Y n = ∏ p ∈ primes Y, (1 - (if p ∣ n then (1 : ℝ) else 0)) := by
  classical
  have he (p : ℕ) : (1 - (if p ∣ n then (1 : ℝ) else 0)) = if ¬p ∣ n then 1 else 0 := by
    by_cases hp : p ∣ n <;> simp [hp]
  simp only [he, prod_boole, miss, filter_eq_empty_iff]

private lemma wheel_expansion_tail (P : Finset ℕ) (w : ℕ → ℝ) (m : ℕ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hm : (∑ p ∈ P, w p) ≤ 6) :
    elementary P w m ≤ exp (6 * exp 1) / exp (m : ℝ) := by
  refine (elementary_le_sum_pow_div_factorial P w hw m).trans ?_
  apply (le_div_iff₀ (exp_pos _)).2
  have hpow := pow_le_pow_left₀ (sum_nonneg hw) hm m
  calc
    (∑ p ∈ P, w p) ^ m / (m.factorial : ℝ) * exp (m : ℝ)
        ≤ 6 ^ m / (m.factorial : ℝ) * exp (m : ℝ) := by gcongr
    _ = (6 * exp 1) ^ m / (m.factorial : ℝ) := by
      rw [mul_pow, ← exp_nat_mul]; simp; ring
    _ ≤ _ := Real.pow_div_factorial_le_exp _ (by positivity) m

private lemma wheel_expansion_mass_sum (F : Finset (Finset ℕ)) (L : Finset ℕ)
    (hf : ∀ s ∈ F, ∀ p ∈ s, p.Prime) (hl : ∀ s ∈ F, wheel_expansion_val s ∈ L)
    (c : Finset ℕ → ℝ) :
    tauMass L (wheel_expansion_coeff F c) = ∑ s ∈ F, |c s| * ∏ p ∈ s, (2 / (p : ℝ)) := by
  unfold tauMass
  rw [wheel_expansion_sum F L hf hl c (fun l a => |a| * (l.divisors.card : ℝ) / l)
    (fun l => by simp)]
  apply sum_congr rfl
  intro s hs
  rw [wheel_expansion_tau s (hf s hs), prod_div_distrib]
  simp [wheel_expansion_val, mul_div_assoc]

private lemma wheel_expansion_coeff_limit (F : Finset (Finset ℕ)) (c : Finset ℕ → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hc : ∀ s, |c s| ≤ b) (l : ℕ) :
    |wheel_expansion_coeff F c l| ≤ b := by
  unfold wheel_expansion_coeff
  split
  · exact hc _
  · simpa using hb

private lemma wheel_expansion_support (P : Finset ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ s ∈ F, s ⊆ P) (hp : ∀ p ∈ P, p.Prime) (c : Finset ℕ → ℝ)
    {l : ℕ} (hl : wheel_expansion_coeff F c l ≠ 0) {p : ℕ}
    (hpp : p.Prime) (hd : p ∣ l) : p ∈ P := by
  classical
  by_cases hmem : l ∈ F.image wheel_expansion_val
  · obtain ⟨s,hs,rfl⟩ := mem_image.mp hmem
    have hps (q : ℕ) (hq : q ∈ s) := hp q (hF s hs hq)
    have hpos : 0 < wheel_expansion_val s := prod_pos fun q hq => (hps q hq).pos
    have h := Nat.mem_primeFactors.mpr ⟨hpp,hd,hpos.ne'⟩
    rw [wheel_expansion_factors hps] at h
    exact hF s hs h
  · simp [wheel_expansion_coeff, hmem] at hl

private lemma wheel_expansion_mult (L : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) :
    multSum L c n = ∑ l ∈ L, c l * (if l ∣ n then (1 : ℝ) else 0) := by
  classical
  simp [multSum, sum_filter, mul_ite]

theorem wheel_expansion : Expansion := by
  classical
  let C := 2 * exp 6
  have hC : 2 ≤ C := by
    dsimp [C]
    linarith [one_le_exp (by norm_num : (0 : ℝ) ≤ 6)]
  refine ⟨C, by linarith, ?_⟩
  intro δ hδ A H
  filter_upwards [wheel_expansion_mass, wheel_expansion_scale hδ,
    wheel_expansion_scale (δ := 1) zero_lt_one, wheel_expansion_thresholds A H]
    with Y hm hsize hsize1 hth
  let P := primes Y
  let k := wheel_expansion_rank Y
  let L := shortRange Y δ
  let d := density Y
  have hden := wheel_expansion_density Y hm.1
  have hd : d ≤ 1/2 := hden.2
  have hpos : 0 < 1-d := by linarith
  have hinv : 1 / (1-d) ≤ 2 := (div_le_iff₀ hpos).2 (by linarith)
  have hz : 1 ≤ z Y := one_le_exp (sq_nonneg _)
  have hgood : good Y := by
    refine ⟨?_,hden⟩
    rw [Real.rpow_one] at hsize1
    exact lt_of_le_of_lt (le_self_pow₀ (one_le_pow₀ hz) (by omega)) hsize1
  refine ⟨hgood, ?_⟩
  let F := wheel_expansion_upto P k
  let G := P.powersetCard (k+1)
  let a := wheel_expansion_signed d
  let b := fun _ : Finset ℕ => (2 : ℝ)
  let α := wheel_expansion_coeff F a
  let β := wheel_expansion_coeff G b
  have hF (s : Finset ℕ) (hs : s ∈ F) := wheel_expansion_upto_mem.mp hs
  have hG (s : Finset ℕ) (hs : s ∈ G) := mem_powersetCard.mp hs
  have hP (p : ℕ) (hp : p ∈ P) := (wheel_expansion_mem.mp hp).1
  have hfp (s : Finset ℕ) (hs : s ∈ F) (p : ℕ) (hp : p ∈ s) := hP p ((hF s hs).1 hp)
  have hgp (s : Finset ℕ) (hs : s ∈ G) (p : ℕ) (hp : p ∈ s) := hP p ((hG s hs).1 hp)
  have hfl (s : Finset ℕ) (hs : s ∈ F) : wheel_expansion_val s ∈ L :=
    wheel_expansion_range hsize.le (hF s hs).1 (Nat.le_succ_of_le (hF s hs).2)
  have hgl (s : Finset ℕ) (hs : s ∈ G) : wheel_expansion_val s ∈ L :=
    wheel_expansion_range hsize.le (hG s hs).1 (hG s hs).2.le
  have hα (w W : ℕ → ℝ) (hw : ∀ s ∈ F, W (wheel_expansion_val s) = ∏ p ∈ s, w p) :
      (∑ l ∈ L, α l * W l) = (truncation P w k - d) / (1-d) := by
    rw [wheel_expansion_sum F L hfp hfl a (fun l t => t * W l) (by simp)]
    exact (sum_congr rfl fun s hs => by rw [hw s hs]).trans (wheel_expansion_signed_sum P k d w)
  have hβ (w W : ℕ → ℝ) (hw : ∀ s ∈ G, W (wheel_expansion_val s) = ∏ p ∈ s, w p) :
      (∑ l ∈ L, β l * W l) = 2 * elementary P w (k+1) := by
    rw [wheel_expansion_sum G L hgp hgl b (fun l t => t * W l) (by simp), elementary, mul_sum]
    exact sum_congr rfl fun s hs => by rw [hw s hs]
  have hweighted : (∑ p ∈ P, 2 / (p : ℝ)) ≤ 6 := by
    calc
      (∑ p ∈ P, 2 / (p : ℝ)) = 2 * ∑ p ∈ P, 1 / (p : ℝ) := by
        rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ 6 := by change _ * (∑ p ∈ primes Y, 1 / (p : ℝ)) ≤ _; linarith [hm.2]
  have herr (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (hmass : (∑ p ∈ P, w p) ≤ 6) :
      2 * elementary P w (k+1) ≤ 1 / (log Y) ^ A := by
    calc
      2 * elementary P w (k+1) ≤ 2 * (exp (6 * exp 1) / exp ((k+1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (wheel_expansion_tail P w _ hw hmass) (by norm_num)
      _ ≤ _ := by rw [← mul_div_assoc]; exact hth.2
  have hnorm (x e : ℝ) (hbnd : |x| ≤ e) : |x / (1-d)| ≤ 2*e := by
    rw [abs_div, abs_of_pos hpos, div_eq_mul_inv]
    rw [one_div] at hinv
    calc
      |x| * (1-d)⁻¹ ≤ e * 2 := mul_le_mul hbnd hinv (inv_nonneg.mpr hpos.le)
        ((abs_nonneg _).trans hbnd)
      _ = _ := mul_comm _ _
  refine ⟨α, β, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l _
    refine ⟨(wheel_expansion_coeff_limit F a (by norm_num : (0 : ℝ) ≤ 2)
      (wheel_expansion_signed_bound hd) l).trans hC, ?_, ?_⟩
    · dsimp [β, wheel_expansion_coeff, b]
      split <;> norm_num
    · dsimp [β, wheel_expansion_coeff, b]
      split <;> linarith
  · intro l _ hl p hp hpl
    have hmem : p ∈ P := hl.elim
      (fun ha => wheel_expansion_support P F (fun s hs => (hF s hs).1) hP a ha hp hpl)
      (fun hb => wheel_expansion_support P G (fun s hs => (hG s hs).1) hP b hb hp hpl)
    exact hth.1.trans (wheel_expansion_mem.mp hmem).2.1
  · intro n
    let w := fun p : ℕ => if p ∣ n then (1 : ℝ) else 0
    have hw (p : ℕ) (_ : p ∈ P) : 0 ≤ w p ∧ w p ≤ 1 := by
      dsimp [w]; split <;> norm_num
    have ha := hα w w (fun s hs => wheel_expansion_hit s (hfp s hs) n)
    have hb := hβ w w (fun s hs => wheel_expansion_hit s (hgp s hs) n)
    rw [wheel_expansion_mult, wheel_expansion_mult]
    change |h Y n - ∑ l ∈ L, α l * w l| ≤ ∑ l ∈ L, β l * w l
    rw [ha, hb, h, wheel_expansion_miss]
    change |((∏ p ∈ P, (1-w p))-d)/(1-d) - _| ≤ _
    rw [← sub_div, sub_sub_sub_cancel_right]
    exact hnorm _ _ (wheel_expansion_bon P w k hw)
  · rw [wheel_expansion_mass_sum F L hfp hfl a]
    calc
      (∑ s ∈ F, |a s| * ∏ p ∈ s, (2 / (p : ℝ))) ≤
          ∑ s ∈ F, 2 * ∏ p ∈ s, (2 / (p : ℝ)) := by
        apply sum_le_sum
        intro s _
        exact mul_le_mul_of_nonneg_right (wheel_expansion_signed_bound hd s) (by positivity)
      _ ≤ ∑ s ∈ P.powerset, 2 * ∏ p ∈ s, (2 / (p : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (fun s hs => mem_powerset.mpr (hF s hs).1)
          (fun _ _ _ => by positivity)
      _ = 2 * ∏ p ∈ P, (1 + 2 / (p : ℝ)) := by rw [← mul_sum, prod_one_add]
      _ ≤ 2 * exp (∑ p ∈ P, 2 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)) (by norm_num)
      _ ≤ C := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hweighted) (by norm_num)
  · rw [wheel_expansion_mass_sum G L hgp hgl b]
    simpa [b, G, elementary, mul_sum] using herr (fun p => 2 / (p : ℝ))
      (fun _ _ => by positivity) hweighted
  · let w := fun p : ℕ => 1 / (p : ℝ)
    have hw (p : ℕ) (hp : p ∈ P) : 0 ≤ w p ∧ w p ≤ 1 := by
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
      refine ⟨by dsimp [w]; positivity, (div_le_one (by linarith)).2 (by linarith)⟩
    have ha := hα w w (fun s _ => by simp [w, wheel_expansion_val])
    have heq : (∑ l ∈ L, α l / (l : ℝ)) = (∑ l ∈ L, α l * w l) := by
      simp [w, div_eq_mul_inv]
    rw [heq, ha]
    apply (hnorm _ _ ?_).trans (herr w (fun p hp => (hw p hp).1) (hm.2.trans (by norm_num)))
    rw [abs_sub_comm]
    exact wheel_expansion_bon P w k hw

end
end WheelLocalP1
-- END wheel_expansion

-- BEGIN type_i
namespace WheelLocalP1
open Finset Filter

private theorem type_i_multiples (T k : ℕ) (hk : 0 < k) :
    ((Icc 1 T).filter (fun n => k ∣ n)) = (Icc 1 (T / k)).image (k * ·) := by
  ext n
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨hn, hT⟩, m, rfl⟩
    exact ⟨m, ⟨by by_contra! he; simp [show m = 0 by omega] at hn,
      (Nat.le_div_iff_mul_le hk).2 (by simpa [mul_comm] using hT)⟩, rfl⟩
  · rintro ⟨m, ⟨hm, hT⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hk hm, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hk).1 hT⟩,
      dvd_mul_right _ _⟩

private theorem type_i_count {S : Finset ℕ} {T k : ℕ} (hk : 0 < k) (hS : S ⊆ Icc 1 T) :
    (((S.filter (fun n => k ∣ n)).card : ℝ)) ≤ (T : ℝ) / k := by
  have hs := card_le_card (filter_subset_filter (p := fun n => k ∣ n) hS)
  rw [type_i_multiples _ _ hk] at hs
  have hc := hs.trans card_image_le
  have hdiv : (T / k : ℕ) * k ≤ T := Nat.div_mul_le_self _ _
  apply (le_div_iff₀ (by exact_mod_cast hk)).2
  have hcard : (S.filter (fun n => k ∣ n)).card ≤ T / k := by simpa [Nat.card_Icc] using hc
  exact_mod_cast (Nat.mul_le_mul_right k hcard).trans hdiv

private theorem type_i_harmonic (X g : ℕ) (hg : 0 < g) :
    (∑ d ∈ (Icc 1 X).filter (fun d => g ∣ d), (g : ℝ) / d) ≤ 1 + Real.log X := by
  rw [type_i_multiples _ _ hg, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hg h)]
  calc
    _ = ∑ m ∈ Icc 1 (X / g), ((m : ℝ)⁻¹) := by
      apply sum_congr rfl
      intro m hm
      rw [Nat.cast_mul]
      field_simp [show (g : ℝ) ≠ 0 by exact_mod_cast hg.ne',
        show (m : ℝ) ≠ 0 by exact_mod_cast (show 0 < m from (mem_Icc.mp hm).1).ne']
    _ ≤ ∑ m ∈ Icc 1 X, ((m : ℝ)⁻¹) := by
      apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self _ _))
      intros; positivity
    _ ≤ _ := by simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log X

private theorem type_i_lcm_sum {S : Finset ℕ} {X l : ℕ} (hl : 0 < l) (hS : S ⊆ Icc 1 X) :
    (∑ d ∈ S, 1 / (Nat.lcm d l : ℝ)) ≤ (l.divisors.card : ℝ) * (1 + Real.log X) / l := by
  classical
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  apply (le_div_iff₀ hlr).2
  rw [sum_mul]
  calc
    _ ≤ ∑ d ∈ S, ∑ g ∈ l.divisors, if g ∣ d then (g : ℝ) / d else 0 := by
      apply sum_le_sum
      intro d hd
      have hdpos : 0 < d := (mem_Icc.mp (hS hd)).1
      have hL := Nat.lcm_pos hdpos hl
      have he : (Nat.gcd d l : ℝ) * Nat.lcm d l = (d : ℝ) * l := by
        exact_mod_cast Nat.gcd_mul_lcm d l
      have hterm := single_le_sum (s := l.divisors)
        (f := fun g : ℕ => if g ∣ d then (g : ℝ) / d else 0)
        (fun g _ => by split <;> positivity) (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d l, hl.ne'⟩)
      rw [ite_eq_left (Nat.gcd_dvd_left d l)] at hterm
      apply le_trans (le_of_eq ?_) hterm
      field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast hdpos.ne',
        show (Nat.lcm d l : ℝ) ≠ 0 by exact_mod_cast hL.ne']
      linarith only [he]
    _ = ∑ g ∈ l.divisors, ∑ d ∈ S.filter (fun d => g ∣ d), (g : ℝ) / d := by
      rw [sum_comm]; simp only [sum_filter]
    _ ≤ ∑ _g ∈ l.divisors, (1 + Real.log X) := by
      apply sum_le_sum
      intro g hg
      apply le_trans _ (type_i_harmonic X g (Nat.pos_of_mem_divisors hg))
      apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hS)
      intros; positivity
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem type_i_mass {S L : Finset ℕ} {X : ℕ} (c : ℕ → ℝ) (u : ℝ)
    (hu : 0 ≤ u) (hS : S ⊆ Icc 1 X) (hL : ∀ l ∈ L, 0 < l) :
    (∑ d ∈ S, ∑ l ∈ L, |c l| * (u / Nat.lcm d l)) ≤
      u * (1 + Real.log X) * tauMass L c := by
  rw [sum_comm, tauMass, mul_sum]
  apply sum_le_sum
  intro l hl
  calc
    _ = (|c l| * u) * ∑ d ∈ S, 1 / (Nat.lcm d l : ℝ) := by
      rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (type_i_lcm_sum (hL l hl) hS) (by positivity)).trans_eq (by ring)

private theorem type_i_lam_abs {n : ℕ} (hn : 0 < n) : |lam n| = 1 := by
  simp [lam, ArithmeticFunction.liouville_apply hn.ne', abs_pow]

private theorem type_i_congruence {k q r m₀ : ℕ} (hq : 0 < q) (h₀ : k * m₀ % q = r) (m : ℕ) :
    k * m % q = r ↔ m % (q / q.gcd k) = m₀ % (q / q.gcd k) := by
  rw [← h₀]
  change k * m ≡ k * m₀ [MOD q] ↔ m ≡ m₀ [MOD q / q.gcd k]
  refine ⟨Nat.ModEq.cancel_left_div_gcd hq, fun h => ?_⟩
  let g := q.gcd k
  have he : g * (q / g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q k)
  have he' : g * (k / g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right q k)
  change m ≡ m₀ [MOD q / g] at h
  have hh := (h.mul_left (k / g)).mul_left' g
  simpa only [← Nat.mul_assoc, he, he'] using hh

private theorem type_i_ap_factor {T k q r m₀ : ℕ} (hk : 0 < k) (hq : 0 < q)
    (h₀ : k * m₀ % q = r) :
    (∑ n ∈ (res T q r).filter (fun n => k ∣ n), lam n) =
      lam k * ap lam (T / k) (q / q.gcd k) (m₀ % (q / q.gcd k)) := by
  classical
  have hs : (res T q r).filter (fun n => k ∣ n) =
      (((Icc 1 T).filter (fun n => k ∣ n)).filter (fun n => n % q = r)) := by
    ext; simp [res, and_comm, and_left_comm]
  rw [hs, type_i_multiples _ _ hk, filter_image, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hk h)]
  unfold ap res
  simp only [type_i_congruence hq h₀, mul_sum, lam,
    ArithmeticFunction.liouville_apply_mul, Int.cast_mul]

private theorem type_i_seg_mem {X q r j n : ℕ} (hn : n ∈ seg X q r j) :
    n ∈ Icc 1 X ∧ 2 ^ j ≤ n ∧ n < 2 * 2 ^ j := by
  obtain ⟨hr, hj⟩ := mem_filter.mp hn
  have hi := (mem_filter.mp hr).1
  have hn' : 0 < n := (mem_Icc.mp hi).1
  subst j
  exact ⟨hi, Nat.pow_log_le_self 2 hn'.ne', by
    simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n⟩

private theorem type_i_seg_sub {X q r j k : ℕ} (hY : 2 ^ j ≤ X) :
    (∑ n ∈ (seg X q r j).filter (fun n => k ∣ n), lam n) =
      (∑ n ∈ (res (min X (2 * 2 ^ j - 1)) q r).filter (fun n => k ∣ n), lam n) -
      (∑ n ∈ (res (2 ^ j - 1) q r).filter (fun n => k ∣ n), lam n) := by
  classical
  have hs : (res (2 ^ j - 1) q r).filter (fun n => k ∣ n) ⊆
      (res (min X (2 * 2 ^ j - 1)) q r).filter (fun n => k ∣ n) := by
    intro n
    simp only [res, mem_filter, mem_Icc, le_min_iff]
    omega
  suffices he : (seg X q r j).filter (fun n => k ∣ n) =
      (res (min X (2 * 2 ^ j - 1)) q r).filter (fun n => k ∣ n) \
        (res (2 ^ j - 1) q r).filter (fun n => k ∣ n) by
    rw [he]
    exact eq_sub_of_add_eq (sum_sdiff hs)
  apply Finset.ext
  intro n
  rw [Finset.mem_sdiff]
  simp only [seg, res, mem_filter, mem_Icc, le_min_iff]
  by_cases hn : 0 < n
  · have hj : Nat.log 2 n = j ↔ 2 ^ j ≤ n ∧ n < 2 * 2 ^ j := by
      rw [← Nat.le_log_iff_pow_le (by decide : 1 < 2) hn.ne',
        show 2 * 2 ^ j = 2 ^ (j + 1) by rw [pow_succ, mul_comm],
        ← Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hn.ne']
      omega
    rw [hj]
    have hypos : 0 < 2 ^ j := by positivity
    omega
  · omega


private theorem type_i_exchange (S L : Finset ℕ) (d : ℕ) (f c : ℕ → ℝ) :
    (∑ n ∈ S.filter (fun n => d ∣ n), f n * multSum L c n) =
      ∑ l ∈ L, c l * ∑ n ∈ S.filter (fun n => Nat.lcm d l ∣ n), f n := by
  classical
  simp only [multSum, sum_filter, mul_sum]
  calc
    _ = ∑ n ∈ S, ∑ l ∈ L, if d ∣ n ∧ l ∣ n then c l * f n else 0 := by
      apply sum_congr rfl
      intro n _
      by_cases hd : d ∣ n
      · simp only [hd, ite_true, true_and]
        apply sum_congr rfl
        intro l _
        by_cases hl : l ∣ n <;> simp [hl, mul_comm]
      · simp [hd]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro n _
      by_cases h : d ∣ n ∧ l ∣ n <;> simp [Nat.lcm_dvd_iff, h]

private theorem type_i_layer {X q r j d : ℕ} {L : Finset ℕ} {α β : ℕ → ℝ} {u : ℝ}
    (hg : good (2 ^ j)) (hd : 0 < d) (hL : ∀ l ∈ L, 0 < l)
    (hb : ∀ n, |h (2 ^ j) n - multSum L α n| ≤ multSum L β n)
    (hs : ∀ l ∈ L, |∑ n ∈ (seg X q r j).filter (fun n => Nat.lcm d l ∣ n), lam n| ≤
      u / Nat.lcm d l) :
    |∑ n ∈ (seg X q r j).filter (fun n => d ∣ n), (weight n - 1)| ≤
      (∑ l ∈ L, |α l| * (u / Nat.lcm d l)) +
      ∑ l ∈ L, |β l| * ((X : ℝ) / Nat.lcm d l) := by
  classical
  let S := seg X q r j
  let D := S.filter (fun n => d ∣ n)
  have hdiff : (∑ n ∈ D, (weight n - 1)) =
      (∑ n ∈ D, lam n * multSum L α n) +
      ∑ n ∈ D, lam n * (h (2 ^ j) n - multSum L α n) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    have hnS := (mem_filter.mp hn).1
    have hnpos : 0 < n := (mem_Icc.mp (type_i_seg_mem hnS).1).1
    have hj : blockBase n = 2 ^ j := congrArg (2 ^ ·) (mem_filter.mp hnS).2
    simp [weight, hnpos, hj, hg]
    ring
  rw [show (seg X q r j).filter (fun n => d ∣ n) = D from rfl, hdiff]
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [type_i_exchange S L d lam α]
    apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro l hl
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hs l hl) (abs_nonneg _)
  · calc
      _ ≤ ∑ n ∈ D, 1 * multSum L β n := by
        apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
        intro n hn
        have hp := (mem_Icc.mp (type_i_seg_mem (mem_filter.mp hn).1).1).1
        rw [abs_mul, type_i_lam_abs hp, one_mul, one_mul]
        exact hb n
      _ = _ := type_i_exchange S L d (fun _ => 1) β
      _ ≤ _ := by
        apply sum_le_sum
        intro l hl
        simp only [sum_const, nsmul_eq_mul, mul_one]
        exact mul_le_mul (le_abs_self _) (type_i_count (Nat.lcm_pos hd (hL l hl))
          (fun _ hn => (type_i_seg_mem hn).1)) (by positivity) (abs_nonneg _)

private theorem type_i_early {X q r j D : ℕ} (hD : D ≤ X) :
    (∑ d ∈ Icc 1 D, |∑ n ∈ (seg X q r j).filter (fun n => d ∣ n), (weight n - 1)|) ≤
      (2 * (2 ^ j : ℕ) : ℝ) * (1 + Real.log X) := by
  classical
  calc
    _ ≤ ∑ d ∈ Icc 1 D, (2 * (2 ^ j : ℕ) : ℝ) * (1 / d) := by
      apply sum_le_sum
      intro d hd
      let F := (seg X q r j).filter (fun n => d ∣ n)
      calc
        _ ≤ ∑ _n ∈ F, (1 : ℝ) := by
          apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
          intro n _
          exact abs_le.mpr (by have hb := weight_bounds n; constructor <;> linarith [hb.1, hb.2])
        _ ≤ _ := by
          simpa [F, div_eq_mul_inv] using
            type_i_count (mem_Icc.mp hd).1 (S := seg X q r j) (T := 2 * 2 ^ j)
              (fun n hn => mem_Icc.mpr ⟨(mem_Icc.mp (type_i_seg_mem hn).1).1,
                (type_i_seg_mem hn).2.2.le⟩)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hD) (fun _ _ _ => by positivity)).trans
      simpa using type_i_harmonic X 1 (by decide)


private theorem type_i_log_growth {c : ℝ} (hc : 0 < c) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, (Real.log X) ^ A ≤ (X : ℝ) ^ c := by
  have h := ((isLittleO_log_rpow_rpow_atTop (A : ℝ) hc).bound one_pos)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hX
  simpa [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg X),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) c)] using hX

private theorem type_i_transfer {c : ℝ} (hc : 0 < c) (A N₀ : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, (X : ℝ) ^ c ≤ N →
      N₀ ≤ N ∧ (Real.log X) ^ A ≤ (Real.log N) ^ (A + 1) := by
  have hg := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (1 / c ^ (A + 1))
  have ht := ((tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (N₀ : ℝ)
  filter_upwards [hg, ht, eventually_ge_atTop 2] with X hX hN h₂
  intro N h
  change 1 / c ^ (A + 1) ≤ Real.log X at hX
  change (N₀ : ℝ) ≤ (X : ℝ) ^ c at hN
  have hp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hp c) h
  rw [Real.log_rpow hp] at hl
  refine ⟨by exact_mod_cast hN.trans h, ?_⟩
  calc
    _ ≤ (Real.log X) ^ A * (c ^ (A + 1) * Real.log X) := by
      apply le_mul_of_one_le_right (pow_nonneg (Real.log_natCast_nonneg _) _)
      simpa [mul_comm] using (div_le_iff₀ (pow_pos hc _)).mp hX
    _ = (c * Real.log X) ^ (A + 1) := by rw [mul_pow, pow_succ (Real.log _)]; ring
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hc.le (Real.log_natCast_nonneg _)) hl _

private theorem type_i_ap_trivial (N q r : ℕ) : |ap lam N q r| ≤ N := by
  unfold ap
  calc
    _ ≤ ∑ _n ∈ res N q r, (1 : ℝ) := by
      apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
      exact fun n hn => (type_i_lam_abs (mem_Icc.mp (mem_filter.mp hn).1).1).le
    _ ≤ _ := by
      have hb := card_le_card (filter_subset (fun n => n % q = r) (Icc 1 N))
      simpa [res, Nat.card_Icc] using (show ((res N q r).card : ℝ) ≤ N by
        exact_mod_cast (show (res N q r).card ≤ N by simpa [res, Nat.card_Icc] using hb))

private theorem type_i_prefix_bound (ha : Saving lam) {c : ℝ} (hc : 0 < c) (K A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ T k q r : ℕ, T ≤ X → 0 < k →
      (k : ℝ) ≤ (X : ℝ) ^ (1 - 2 * c) → admissible X K q r →
      |∑ n ∈ (res T q r).filter (fun n => k ∣ n), lam n| ≤ budget X A / k := by
  classical
  obtain ⟨N₀, hs⟩ := eventually_atTop.mp (ha (K + 1) (A + 1))
  filter_upwards [type_i_transfer hc K N₀, type_i_transfer hc A 2,
    type_i_log_growth hc A, eventually_ge_atTop 2] with X hK hA hlog h₂
  intro T k q r hT hk hsize hq
  have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogpos := Real.log_pos hx
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  let N := T / k
  have hprod : (N : ℝ) * k ≤ X := by exact_mod_cast (Nat.div_mul_le_self T k).trans hT
  by_cases he : ∃ m, k * m % q = r
  · obtain ⟨m, hm⟩ := he
    rw [type_i_ap_factor hk hq.1 hm, abs_mul, type_i_lam_abs hk, one_mul]
    let Q := q / q.gcd k
    let b := m % Q
    change |ap lam N Q b| ≤ budget X A / k
    by_cases hbig : (X : ℝ) ^ c ≤ N
    · obtain ⟨hN₀, hK'⟩ := hK N hbig
      obtain ⟨hN, hA'⟩ := hA N hbig
      have hQ : 0 < Q := Nat.div_pos (Nat.gcd_le_left k hq.1) (Nat.gcd_pos_of_pos_left _ hq.1)
      have had : admissible N (K + 1) Q b := ⟨hQ,
        (show (Q : ℝ) ≤ q by exact_mod_cast Nat.div_le_self q (q.gcd k)).trans
          (hq.2.1.trans hK'), Nat.mod_lt _ hQ⟩
      apply (hs N hN₀ Q b had).trans
      unfold budget
      rw [div_div]
      apply (div_le_div_iff₀ (pow_pos (Real.log_pos (by exact_mod_cast (show 1 < N by omega))) _)
        (mul_pos (pow_pos hlogpos _) hkr)).2
      calc
        _ = ((N : ℝ) * k) * (Real.log X) ^ A := by ring
        _ ≤ _ := mul_le_mul hprod hA' (pow_nonneg hlogpos.le _) (Nat.cast_nonneg _)
    · apply (type_i_ap_trivial ..).trans
      unfold budget
      rw [div_div]
      apply (le_div_iff₀ (mul_pos (pow_pos hlogpos _) hkr)).2
      calc
        _ ≤ (X : ℝ) ^ c * ((X : ℝ) ^ c * (X : ℝ) ^ (1 - 2 * c)) := by
          gcongr
          exact (not_le.mp hbig).le
        _ = X := by
          rw [← Real.rpow_add (zero_lt_one.trans hx), ← Real.rpow_add (zero_lt_one.trans hx),
            show c + (c + (1 - 2 * c)) = 1 by ring, Real.rpow_one]
  · have hempty : (res T q r).filter (fun n => k ∣ n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hr, m, rfl⟩ := mem_filter.mp hn
      exact he ⟨m, (mem_filter.mp hr).2⟩
    simp [hempty, budget]
    positivity


private theorem type_i_budget (M : ℝ) (hM : 0 ≤ M) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, M * budget X (B + 3) * (1 + Real.log X) ≤
      budget X B / ((lanes X).card : ℝ) := by
  let J := 1 + 1 / Real.log 2
  have hJ : 0 < J := by dsimp [J]; positivity
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (2 * M * J)] with X h₁ h₂
  change 1 ≤ Real.log X at h₁
  change 2 * M * J ≤ Real.log X at h₂
  have hp : 0 < Real.log X := by linarith
  have hcard : ((lanes X).card : ℝ) ≤ J * Real.log X := by
    have h := Real.natLog_le_logb X 2
    simp only [lanes, card_range, Nat.cast_add, Nat.cast_one]
    rw [Real.logb] at h
    dsimp [J]
    push_cast at h
    calc
      _ ≤ Real.log X / Real.log 2 + Real.log X := add_le_add h h₁
      _ = _ := by ring
  have hcp : 0 < ((lanes X).card : ℝ) := by simp only [lanes, card_range]; positivity
  have hb : M * (1 + Real.log X) * ((lanes X).card : ℝ) ≤ (Real.log X) ^ 3 := by
    calc
      _ ≤ M * (2 * Real.log X) * (J * Real.log X) := by gcongr; linarith
      _ = (2 * M * J) * (Real.log X) ^ 2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans_eq (by ring)
  unfold budget
  rw [le_div_iff₀ hcp, pow_add]
  field_simp [ne_of_gt hp]
  nlinarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) X)]

theorem type_i (ha : Saving lam) (hw : Expansion)
    (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) (K B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ q r : ℕ, admissible X K q r → ∀ j ∈ lanes X,
      (∑ d ∈ tests X θ, |∑ n ∈ (seg X q r j).filter (fun n => d ∣ n),
        (weight n - 1)|) ≤ budget X B / ((lanes X).card : ℝ) := by
  classical
  let c := (1 - θ) / 3
  have hc : 0 < c := by dsimp [c]; linarith
  have hcc : c + c ≤ 1 := by dsimp [c]; linarith
  let A := B + 3
  obtain ⟨C, hC, hw'⟩ := hw
  obtain ⟨Y₀, hexp⟩ := eventually_atTop.mp (hw' c hc (A + 1) 0)
  have hM : 0 ≤ 2 * C + 1 := by linarith
  filter_upwards [type_i_budget (2 * C + 1) hM B, type_i_prefix_bound ha hc K A,
    type_i_transfer hc A Y₀, type_i_log_growth hc A, eventually_ge_atTop 2]
    with X hpay hprefix htransfer hgrowth h₂
  intro q r hq j hj
  apply le_trans _ hpay
  let Y := 2 ^ j
  have hx : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hpos := Real.log_pos hx
  have hY : Y ≤ X := Nat.pow_le_of_le_log (by omega : X ≠ 0)
    (Nat.lt_succ_iff.mp (mem_range.mp hj))
  have hD : ⌊(X : ℝ) ^ θ⌋₊ ≤ X := Nat.floor_le_of_le <| by
    calc
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le hθ'.le
      _ = _ := Real.rpow_one _
  have hS : tests X θ ⊆ Icc 1 X := Icc_subset_Icc_right hD
  have hu : 0 ≤ budget X A := by unfold budget; positivity
  have hH : 0 ≤ 1 + Real.log X := by linarith
  change _ ≤ (2 * C + 1) * budget X A * (1 + Real.log X)
  by_cases hlate : (X : ℝ) ^ c ≤ Y
  · obtain ⟨hy₀, hylog⟩ := htransfer Y hlate
    obtain ⟨hgood, α, β, _, _, herr, hα, hβ, _⟩ := hexp Y hy₀
    let L := shortRange Y c
    have hL : ∀ l ∈ L, 0 < l := fun _ hl => (mem_Icc.mp hl).1
    have hsize : ∀ d ∈ tests X θ, ∀ l ∈ L, (Nat.lcm d l : ℝ) ≤ (X : ℝ) ^ (1 - 2 * c) := by
      intro d hd l hl
      have hdp := (mem_Icc.mp hd).2
      have hlp := (mem_Icc.mp hl).2
      have hdr : (d : ℝ) ≤ (X : ℝ) ^ θ := (Nat.le_floor_iff (by positivity)).mp hdp
      have hlr : (l : ℝ) ≤ (Y : ℝ) ^ c := (Nat.le_floor_iff (by positivity)).mp hlp
      calc
        _ ≤ (d : ℝ) * l := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (mem_Icc.mp hd).1 (hL l hl)) (Nat.lcm_dvd (dvd_mul_right d l) (dvd_mul_left l d))
        _ ≤ (X : ℝ) ^ θ * (X : ℝ) ^ c := by
          gcongr
          exact hlr.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hY) hc.le)
        _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans hx), show θ + c = 1 - 2 * c by dsimp [c]; ring]
    have hblock (d : ℕ) (hd : d ∈ tests X θ) (l : ℕ) (hl : l ∈ L) :
        |∑ n ∈ (seg X q r j).filter (fun n => Nat.lcm d l ∣ n), lam n| ≤
        (2 * budget X A) / Nat.lcm d l := by
      have hp := Nat.lcm_pos (mem_Icc.mp hd).1 (hL l hl)
      have hbnd := fun T (hT : T ≤ X) => hprefix T (Nat.lcm d l) q r hT hp (hsize d hd l hl) hq
      rw [type_i_seg_sub hY]
      apply (abs_sub ..).trans
      exact (add_le_add (hbnd _ (min_le_left ..)) (hbnd _ (by dsimp [Y] at hY; omega))).trans_eq (by ring)
    calc
      _ ≤ ∑ d ∈ tests X θ, ((∑ l ∈ L, |α l| * ((2 * budget X A) / Nat.lcm d l)) +
          ∑ l ∈ L, |β l| * ((X : ℝ) / Nat.lcm d l)) := by
        apply sum_le_sum
        intro d hd
        exact type_i_layer hgood (mem_Icc.mp hd).1 hL herr (hblock d hd)
      _ ≤ 2 * budget X A * (1 + Real.log X) * tauMass L α +
          (X : ℝ) * (1 + Real.log X) * tauMass L β := by
        rw [sum_add_distrib]
        exact add_le_add (type_i_mass α _ (by positivity) hS hL)
          (type_i_mass β _ (Nat.cast_nonneg _) hS hL)
      _ ≤ 2 * budget X A * (1 + Real.log X) * C +
          (X : ℝ) * (1 + Real.log X) * (1 / (Real.log X) ^ A) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hα (by positivity))
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hβ.trans (one_div_le_one_div_of_le (pow_pos hpos _) hylog)
      _ = _ := by unfold budget; ring
  · have hy : (Y : ℝ) ≤ budget X A := by
      unfold budget
      apply (le_div_iff₀ (pow_pos hpos _)).2
      calc
        _ ≤ (X : ℝ) ^ c * (X : ℝ) ^ c :=
          mul_le_mul (not_le.mp hlate).le hgrowth (pow_nonneg hpos.le _) (by positivity)
        _ = (X : ℝ) ^ (c + c) := (Real.rpow_add (zero_lt_one.trans hx) ..).symm
        _ ≤ X := (Real.rpow_le_rpow_of_exponent_le hx.le hcc).trans_eq (Real.rpow_one _)
    apply (type_i_early hD).trans
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 2 * C + 1) hu)) hH

end WheelLocalP1
-- END type_i

-- BEGIN parity
namespace WheelLocalP1
open Finset Filter

private theorem parity_mu_abs (n : ℕ) : |mu n| ≤ 1 := by
  unfold mu
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

private theorem parity_lam_abs {n : ℕ} (hn : 0 < n) : |lam n| = 1 := by
  simp [lam, ArithmeticFunction.liouville_apply hn.ne', abs_pow]

private theorem parity_square_sum {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    lam n * mu n = ∑ v ∈ (Ioc 0 N).filter (fun v : ℕ => v ^ 2 ∣ n), mu v := by
  classical
  obtain ⟨b, d, hd, hsf⟩ := exists_sq_mul_squarefree n
  have hb : b ≠ 0 := by rintro rfl; simp_all
  have hb2 : b ^ 2 ∣ n := ⟨d, hd.symm⟩
  have hbn : b ∣ n := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hb2
  -- In the decomposition n = b²d with d squarefree, v² divides n exactly when v divides b.
  have hset : (Ioc 0 N).filter (fun v : ℕ => v ^ 2 ∣ n) = b.divisors := by
    ext v
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors, hb, ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨⟨hv, _⟩, hsq⟩
      apply (Nat.factorization_le_iff_dvd hv.ne' hb).mp
      intro p
      have hh := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hv.ne') hn.ne').mpr hsq p
      rw [← hd, Nat.factorization_mul (pow_ne_zero 2 hb) hsf.ne_zero] at hh
      simp only [Nat.factorization_pow, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at hh
      have := hsf.natFactorization_le_one p
      omega
    · intro hv
      have hvn := hv.trans hbn
      exact ⟨⟨Nat.pos_of_dvd_of_pos hvn hn, (Nat.le_of_dvd hn hvn).trans hnN⟩,
        (pow_dvd_pow_of_dvd hv 2).trans hb2⟩
  rw [hset]
  have hs : (∑ v ∈ b.divisors, mu v) = if b = 1 then 1 else 0 := by
    have he := DFunLike.congr_fun
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ)) b
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at he
    exact he
  rw [hs]
  by_cases h : b = 1
  · have hsn : Squarefree n := by rwa [← hd, h, one_pow, one_mul]
    rw [ite_eq_left h]
    have eq : lam n = mu n := by
      simp [lam, mu, ArithmeticFunction.liouville_apply hn.ne',
        ArithmeticFunction.moebius_apply_of_squarefree hsn]
    rw [eq, ← sq]
    unfold mu
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsn
  · have hsn : ¬ Squarefree n := fun hs => h (Nat.isUnit_iff.mp (hs b (by simpa [sq] using hb2)))
    simp [h, mu, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsn]

private theorem parity_count {a b m : ℕ} (hab : a ≤ b) (hm : 0 < m) (u : ℕ) :
    |(((Ioc a b).filter (fun n => n ≡ u [MOD m])).card : ℝ) -
      ((b : ℝ) - a) / m| ≤ 1 := by
  let x : ℚ := ((a : ℚ) - u) / m
  let y : ℚ := ((b : ℚ) - u) / m
  have hxy : x ≤ y := by dsimp [x,y]; gcongr
  have he := Nat.Ioc_filter_modEq_card a b hm u
  change _ = max (⌊y⌋ - ⌊x⌋) 0 at he
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hxy))] at he
  have he' : ((((Ioc a b).filter (fun n => n ≡ u [MOD m])).card : ℕ) : ℚ) =
      (⌊y⌋ : ℚ) - ⌊x⌋ := by exact_mod_cast he
  have hyx : y - x = ((b : ℚ) - a) / m := by dsimp [x,y]; ring
  have hh : |((((Ioc a b).filter (fun n => n ≡ u [MOD m])).card : ℕ) : ℚ) -
      ((b : ℚ) - a) / m| ≤ 1 := by
    rw [he', ← hyx]
    have hx₁ := Int.floor_le x
    have hx₂ := Int.lt_floor_add_one x
    have hy₁ := Int.floor_le y
    have hy₂ := Int.lt_floor_add_one y
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hr : ((|((((Ioc a b).filter (fun n => n ≡ u [MOD m])).card : ℕ) : ℚ) -
      ((b : ℚ) - a) / m| : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr hh
  push_cast at hr
  exact hr

private theorem parity_discrepancy {a b m l : ℕ} (hab : a ≤ b) (hm : 0 < m)
    (hl : 0 < l) (hc : m.Coprime l) (u : ℕ) :
    let S := (Ioc a b).filter (fun n => n ≡ u [MOD m])
    |((S.filter (fun n => l ∣ n)).card : ℝ) - (S.card : ℝ) / l| ≤ 2 := by
  intro S
  let w := Nat.chineseRemainder hc u 0
  have he : S.filter (fun n => l ∣ n) =
      (Ioc a b).filter (fun n => n ≡ w.val [MOD m * l]) := by
    ext n
    simp only [S, mem_filter, and_assoc, ← Nat.modEq_zero_iff_dvd,
      ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact and_congr_right fun _ => and_congr
      ⟨fun h => h.trans w.prop.1.symm, fun h => h.trans w.prop.1⟩
      ⟨fun h => h.trans w.prop.2.symm, fun h => h.trans w.prop.2⟩
  rw [he]
  have h₁ := parity_count hab (Nat.mul_pos hm hl) w.val
  have h₂ := parity_count hab hm u
  change |(S.card : ℝ) - _| ≤ 1 at h₂
  push_cast at h₁
  rw [← div_div] at h₁
  have h₃ : |(S.card : ℝ) / l - (((b : ℝ) - a) / m) / l| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos (by exact_mod_cast hl : (0 : ℝ) < l)]
    apply (div_le_iff₀ (by exact_mod_cast hl : (0 : ℝ) < l)).mpr
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1, (abs_le.mp h₃).2],
    by linarith [(abs_le.mp h₁).2, (abs_le.mp h₃).1]⟩


private theorem parity_linear (S L : Finset ℕ) (c : ℕ → ℝ) (C : ℝ)
    (hc : ∀ l ∈ L, |c l| ≤ C)
    (hd : ∀ l ∈ L, c l ≠ 0 →
      |((S.filter (fun n => l ∣ n)).card : ℝ) - (S.card : ℝ) / l| ≤ 2) :
    |(∑ n ∈ S, multSum L c n) - S.card * ∑ l ∈ L, c l / l| ≤ L.card * (2 * C) := by
  classical
  have he : (∑ n ∈ S, multSum L c n) =
      ∑ l ∈ L, c l * ((S.filter (fun n => l ∣ n)).card : ℝ) := by
    simp only [multSum, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    rw [← sum_filter]
    simp [mul_comm]
  rw [he, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _l ∈ L, 2 * C := by
      apply sum_le_sum
      intro l hl
      rw [show c l * _ - (S.card : ℝ) * (c l / l) =
        c l * (((S.filter (fun n => l ∣ n)).card : ℝ) - S.card / (l : ℝ)) by ring, abs_mul]
      by_cases hz : c l = 0
      · have := hc l hl
        simp [hz] at this ⊢
        linarith
      · calc
          _ ≤ C * 2 := mul_le_mul (hc l hl) (hd l hl hz) (abs_nonneg _) ((abs_nonneg _).trans (hc l hl))
          _ = _ := mul_comm _ _
    _ = _ := by simp

private theorem parity_center {a b q r t : ℕ} (hab : a ≤ b) (hq : 0 < q) (ht : 0 < t)
    {L : Finset ℕ} {α β : ℕ → ℝ} {C e : ℝ} {Y : ℕ} (he : 0 ≤ e)
    (hc : ∀ l ∈ L, |α l| ≤ C ∧ 0 ≤ β l ∧ β l ≤ C)
    (hl : ∀ l ∈ L, 0 < l)
    (hcop : ∀ l ∈ L, α l ≠ 0 ∨ β l ≠ 0 → (q.lcm t).Coprime l)
    (herr : ∀ n, |h Y n - multSum L α n| ≤ multSum L β n)
    (hmass : tauMass L β ≤ e) (hmean : |∑ l ∈ L, α l / l| ≤ e) :
    let S := (Ioc a b).filter (fun n => n ≡ r [MOD q] ∧ t ∣ n)
    |∑ n ∈ S, h Y n| ≤ 2 * b * e + 4 * C * L.card := by
  classical
  intro S
  have hcard : (S.card : ℝ) ≤ b := by
    have hs := card_le_card (filter_subset (fun n => n ≡ r [MOD q] ∧ t ∣ n) (Ioc a b))
    rw [Nat.card_Ioc] at hs
    exact_mod_cast hs.trans (Nat.sub_le _ _)
  have hdisc (l : ℕ) (hlL : l ∈ L) (hz : α l ≠ 0 ∨ β l ≠ 0) :
      |((S.filter (fun n => l ∣ n)).card : ℝ) - S.card / (l : ℝ)| ≤ 2 := by
    rcases S.eq_empty_or_nonempty with hem | ⟨w, hw⟩
    · simp [hem]
    -- A point of the intersection identifies its single class modulo the least common multiple.
    obtain ⟨_, hwr, hwt⟩ := mem_filter.mp hw
    have eqS : S = (Ioc a b).filter (fun n => n ≡ w [MOD q.lcm t]) := by
      ext n
      simp only [S, mem_filter, ← Nat.modEq_and_modEq_iff_modEq_lcm, ← Nat.modEq_zero_iff_dvd]
      exact and_congr_right fun _ => and_congr
        ⟨fun h => h.trans hwr.symm, fun h => h.trans hwr⟩
        ⟨fun h => h.trans (Nat.modEq_zero_iff_dvd.mpr hwt).symm,
          fun h => h.trans (Nat.modEq_zero_iff_dvd.mpr hwt)⟩
    rw [eqS]
    exact parity_discrepancy hab (Nat.lcm_pos hq ht) (hl l hlL) (hcop l hlL hz) w
  have hA := parity_linear S L α C (fun l h => (hc l h).1)
    (fun l h hz => hdisc l h (.inl hz))
  have hB := parity_linear S L β C (fun l h => by
    rw [abs_of_nonneg (hc l h).2.1]; exact (hc l h).2.2)
    (fun l h hz => hdisc l h (.inr hz))
  have hbmass : (∑ l ∈ L, β l / l) ≤ e := by
    refine le_trans (sum_le_sum (g := fun l => |β l| * (l.divisors.card : ℝ) / l) ?_) hmass
    intro l hL
    rw [abs_of_nonneg (hc l hL).2.1]
    have h1 : (1 : ℝ) ≤ l.divisors.card := by
      exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (hl l hL).ne'⟩
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (hc l hL).2.1 h1) (Nat.cast_nonneg _)
  have hdiff : |(∑ n ∈ S, h Y n) - ∑ n ∈ S, multSum L α n| ≤ ∑ n ∈ S, multSum L β n := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => herr n)
  have ha' := mul_le_mul_of_nonneg_left (abs_le.mp hmean).2 (Nat.cast_nonneg S.card)
  have ha'' := mul_le_mul_of_nonneg_left (abs_le.mp hmean).1 (Nat.cast_nonneg S.card)
  have hb' := mul_le_mul_of_nonneg_left hbmass (Nat.cast_nonneg S.card)
  have hce := mul_le_mul_of_nonneg_right hcard he
  rcases abs_le.mp hA with ⟨ha1,ha2⟩
  rcases abs_le.mp hdiff with ⟨hd1,hd2⟩
  have hb2 := (abs_le.mp hB).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem parity_square_tail {a b q r Y v : ℕ} (hv : 0 < v) (hg : good Y) :
    |mu v * ∑ n ∈ (Ioc a b).filter (fun n => n ≡ r [MOD q] ∧ v ^ 2 ∣ n), h Y n| ≤
      b * ((v : ℝ) ^ 2)⁻¹ := by
  let S := (Ioc a b).filter (fun n => n ≡ r [MOD q] ∧ v ^ 2 ∣ n)
  have hsub : S ⊆ (Ioc 0 b).filter (fun n => v ^ 2 ∣ n) := by
    intro n hn
    obtain ⟨hn, _, hd⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hb⟩, hd⟩
  have hc := card_le_card hsub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
  have hend : (S.card : ℝ) ≤ b * ((v : ℝ) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right (v ^ 2) hc).trans (Nat.div_mul_le_self _ _)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (parity_mu_abs v)).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (fun n _ => h_abs_of_good hg n)) ?_)
  simpa [S] using hend

private theorem parity_square_total {a b q r Y V : ℕ} (hV : V ≤ b) (hv : 0 < V)
    (hg : good Y) {E : ℝ}
    (hsmall : ∀ v ∈ Ioc 0 V,
      |∑ n ∈ (Ioc a b).filter (fun n => n ≡ r [MOD q] ∧ v ^ 2 ∣ n), h Y n| ≤ E) :
    |∑ n ∈ (Ioc a b).filter (fun n => n ≡ r [MOD q]), lam n * mu n * h Y n| ≤
      V * E + b / V := by
  classical
  let S := (Ioc a b).filter (fun n => n ≡ r [MOD q])
  let f (v : ℕ) := mu v * ∑ n ∈ (Ioc a b).filter
    (fun n => n ≡ r [MOD q] ∧ v ^ 2 ∣ n), h Y n
  have hswap : (∑ n ∈ S, lam n * mu n * h Y n) = ∑ v ∈ Ioc 0 b, f v := by
    calc
      _ = ∑ n ∈ S, ∑ v ∈ Ioc 0 b, if v ^ 2 ∣ n then mu v * h Y n else 0 := by
        apply sum_congr rfl
        intro n hn
        obtain ⟨han,hbn⟩ := mem_Ioc.mp (mem_filter.mp hn).1
        rw [parity_square_sum (by omega : 0 < n) hbn, sum_mul, sum_filter]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        simp only [f, S, ← sum_filter, filter_filter, mul_sum]
  change |∑ n ∈ S, _| ≤ _
  rw [hswap, ← sum_Ioc_consecutive _ (Nat.zero_le V) hV]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (g := fun _ => E) ?_) ?_)
    · intro v h
      exact (abs_mul _ _).le.trans ((mul_le_of_le_one_left (abs_nonneg _) (parity_mu_abs v)).trans (hsmall v h))
    · simp
  · refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (g := fun v : ℕ => b * ((v : ℝ) ^ 2)⁻¹) ?_) ?_)
    · intro v h
      exact parity_square_tail (hv.trans (mem_Ioc.mp h).1) hg
    · rw [← mul_sum, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg b)
      exact (sum_Ioc_inv_sq_le_sub hv.ne' hV).trans (sub_le_self _ (by positivity))

private theorem parity_log_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem parity_logpow (C : ℝ) (hC : 0 < C) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log n ^ p ≤ Real.sqrt n := by
  have he := (isLittleO_log_rpow_rpow_atTop (p : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show 0 < C⁻¹ from inv_pos.mpr hC)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually he,
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hlog := Real.log_nonneg (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
  simp only [Real.norm_eq_abs, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (pow_nonneg hlog p), abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  calc
    _ ≤ C * (C⁻¹ * Real.sqrt n) := mul_le_mul_of_nonneg_left hn hC.le
    _ = _ := by field_simp

private theorem parity_local (hw : Expansion) (J D : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ a b q r : ℕ, a ≤ b → Y ≤ b → b ≤ 2 * Y → 0 < q →
      (q : ℝ) ≤ Real.log Y ^ J →
      let S := (Ioc a b).filter (fun n => n ≡ r [MOD q])
      good Y ∧ |∑ n ∈ S, h Y n| ≤ budget Y D ∧
        |∑ n ∈ S, lam n * mu n * h Y n| ≤ budget Y D := by
  classical
  obtain ⟨C,hC,hex⟩ := hw
  let s := D + 1
  filter_upwards [hex (1/2) (by norm_num) (s * 2) (J + s),
    parity_logpow C (by linarith) (s * 2), parity_log_top.eventually_ge_atTop 12,
    eventually_ge_atTop (1 : ℕ)] with Y hdata hpow hlog hY
  obtain ⟨hg, α, β, hc, hsupp, herr, _, hβ, hα⟩ := hdata
  let L := shortRange Y (1/2)
  let P := Real.log Y ^ s
  -- Up to V every prime divisor of v lies below the support of the sieve coefficients.
  let V := ⌊P⌋₊
  have hl1 : 1 ≤ Real.log Y := by linarith
  have hP : 2 ≤ P := by
    dsimp [P,s]
    rw [pow_succ]
    nlinarith [one_le_pow₀ hl1 (n := D)]
  have hp : 0 < P := by linarith
  have hV : (V : ℝ) ≤ P := Nat.floor_le hp.le
  have hpV : P < V + (1 : ℝ) := Nat.lt_floor_add_one P
  have hv : 0 < V := by
    apply Nat.floor_pos.mpr
    linarith
  rw [pow_mul] at hpow hα hβ
  change C * P ^ 2 ≤ Real.sqrt Y at hpow
  have hcost : C * Real.sqrt Y ≤ (Y : ℝ) / P ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
    calc
      _ = C * P ^ 2 * Real.sqrt Y := by ring
      _ ≤ Real.sqrt Y * Real.sqrt Y := mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hVy : V ≤ Y := by
    have hy1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    have hsy : Real.sqrt Y ≤ Y := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hP2 : P ≤ P ^ 2 := by nlinarith
    have hCP := le_mul_of_one_le_left (sq_nonneg P) hC
    exact_mod_cast hV.trans (hP2.trans (hCP.trans (hpow.trans hsy)))
  have hL : (L.card : ℝ) ≤ Real.sqrt Y := by
    simp only [L, shortRange, Nat.card_Icc, Nat.add_sub_cancel, ← Real.sqrt_eq_rpow]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  intro a b q r hab hYb hb hq hqJ S
  have hbr : (b : ℝ) ≤ 2 * Y := by exact_mod_cast hb
  let E := 8 * (Y : ℝ) / P ^ 2
  have hE : 0 ≤ E := by positivity
  have small (v : ℕ) (hvm : v ∈ Ioc 0 V) :
      |∑ n ∈ (Ioc a b).filter (fun n => n ≡ r [MOD q] ∧ v ^ 2 ∣ n), h Y n| ≤ E := by
    obtain ⟨hv0,hvV⟩ := mem_Ioc.mp hvm
    have cop (l : ℕ) (hl : l ∈ L) (hz : α l ≠ 0 ∨ β l ≠ 0) : (q.lcm (v ^ 2)).Coprime l := by
      apply Nat.coprime_of_dvd
      intro p hpr hpm hpl
      have hplog := hsupp l hl hz p hpr hpl
      have hpm' := hpm.trans (Nat.lcm_dvd (dvd_mul_right q (v ^ 2)) (dvd_mul_left (v ^ 2) q))
      rcases hpr.dvd_mul.mp hpm' with h | h
      · have hpq : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq h
        exact (not_lt_of_ge (hpq.trans (hqJ.trans (pow_le_pow_right₀ hl1 (by omega : J ≤ J + s))))) hplog
      · have hpv : (p : ℝ) ≤ v := by exact_mod_cast Nat.le_of_dvd hv0 (hpr.dvd_of_dvd_pow h)
        have hvV' : (v : ℝ) ≤ V := by exact_mod_cast hvV
        exact (not_lt_of_ge (hpv.trans (hvV'.trans (hV.trans
          (pow_le_pow_right₀ hl1 (by omega : s ≤ J + s)))))) hplog
    have hmain := parity_center hab hq (pow_pos hv0 2) (r := r)
      (e := 1 / P ^ 2) (by positivity) hc (fun l hl => (mem_Icc.mp hl).1)
      cop herr hβ hα
    have hLC := mul_le_mul_of_nonneg_left hL (by linarith : 0 ≤ C)
    have hbe := mul_le_mul_of_nonneg_right hbr (by positivity : 0 ≤ 1 / P ^ 2)
    dsimp [E]
    apply hmain.trans
    change 2 * (b : ℝ) * (1 / P ^ 2) + 4 * C * L.card ≤ _
    simp only [div_eq_mul_inv, one_mul] at hbe hcost ⊢
    linarith only [hbe,hLC,hcost]
  have hsf := parity_square_total (q := q) (r := r) (hVy.trans hYb) hv hg small
  have ht : (b : ℝ) / V ≤ 4 * Y / P := by
    have hv' : (0 : ℝ) < V := by exact_mod_cast hv
    rw [div_le_div_iff₀ hv' hp]
    calc
      _ ≤ (2 * Y : ℝ) * P := mul_le_mul_of_nonneg_right hbr hp.le
      _ ≤ 4 * Y * V := by
        have hv1 : (1 : ℝ) ≤ V := by exact_mod_cast hv
        have hhalf : P ≤ 2 * (V : ℝ) := by linarith
        linarith only [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg Y)]
  have hboth : V * E + b / (V : ℝ) ≤ budget Y D := by
    have hVP := mul_le_mul_of_nonneg_right hV hE
    have hPE : P * E = 8 * (Y : ℝ) / P := by dsimp [E]; field_simp
    rw [hPE] at hVP
    have hlast : 12 * (Y : ℝ) / P ≤ budget Y D := by
      dsimp [budget,P,s]
      rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_nonneg (mul_nonneg (Nat.cast_nonneg Y) (pow_nonneg (by linarith : 0 ≤ Real.log Y) D)) (sub_nonneg.mpr hlog)
      linarith only [hh]
    calc
      _ ≤ 8 * (Y : ℝ) / P + 4 * Y / P := add_le_add hVP ht
      _ = 12 * (Y : ℝ) / P := by ring
      _ ≤ _ := hlast
  refine ⟨hg, ?_, hsf.trans hboth⟩
  have h1 := small 1 (mem_Ioc.mpr ⟨by decide,hv⟩)
  simp only [one_pow, one_dvd, and_true] at h1
  have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hv
  exact h1.trans ((le_add_of_le_of_nonneg (le_mul_of_one_le_left hE hV1) (by positivity)).trans hboth)

private theorem parity_sqrt_budget (C : ℝ) (hC : 0 < C) (D : ℕ) :
    ∀ᶠ X : ℕ in atTop, C * Real.sqrt X ≤ budget X D := by
  filter_upwards [parity_logpow C hC D, parity_log_top.eventually_ge_atTop 1] with X hh hlog
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < Real.log X) D)).mpr
  calc
    _ = (C * Real.log X ^ D) * Real.sqrt X := by ring
    _ ≤ Real.sqrt X * Real.sqrt X := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)

private theorem parity_scale (K D N : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, n ≤ X → Real.sqrt X ≤ n →
      N ≤ n ∧ Real.log X ^ K ≤ Real.log n ^ (K + 1) ∧ budget n (D + 1) ≤ budget X D := by
  filter_upwards [eventually_ge_atTop (max 1 (N ^ 2)),
    parity_log_top.eventually_ge_atTop (2 * ((2 : ℝ) ^ K + 2 ^ D))] with X hX hL
  intro n hn hs
  have hX1 := (le_max_left ..).trans hX
  have hN := (le_max_right ..).trans hX
  have hn1 : (1 : ℝ) ≤ n := (Real.one_le_sqrt.mpr (by exact_mod_cast hX1)).trans hs
  have hsq := (Real.sqrt_le_iff.mp hs).2
  have hN' : (N : ℝ) ^ 2 ≤ X := by exact_mod_cast hN
  have hcmp : Real.log X ≤ 2 * Real.log n := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log
      (by exact_mod_cast (show 0 < X by omega) : (0 : ℝ) < X) hsq
  have hxlog := Real.log_nonneg (by exact_mod_cast hX1 : (1 : ℝ) ≤ X)
  have hnlog := Real.log_nonneg hn1
  have hstep (p : ℕ) (h : (2 : ℝ) ^ p ≤ Real.log n) : Real.log X ^ p ≤ Real.log n ^ (p + 1) := by
    calc
      _ ≤ (2 * Real.log n) ^ p := pow_le_pow_left₀ hxlog hcmp p
      _ = Real.log n ^ p * 2 ^ p := by rw [mul_pow, mul_comm]
      _ ≤ Real.log n ^ p * Real.log n := mul_le_mul_of_nonneg_left h (pow_nonneg hnlog p)
      _ = _ := (pow_succ _ _).symm
  have hK : (2 : ℝ) ^ K ≤ Real.log n := by linarith only [hcmp,hL,pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) D]
  have hD : (2 : ℝ) ^ D ≤ Real.log n := by linarith only [hcmp,hL,pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K]
  have hxpos : 0 < Real.log X := by
    linarith only [hL, pow_pos (by norm_num : (0 : ℝ) < 2) K, pow_pos (by norm_num : (0 : ℝ) < 2) D]
  refine ⟨?_,hstep K hK,?_⟩
  · exact_mod_cast (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ N) (Nat.cast_nonneg n)).mp (hN'.trans hsq)
  · exact div_le_div₀ (Nat.cast_nonneg X) (by exact_mod_cast hn) (pow_pos hxpos D) (hstep D hD)

private theorem parity_uniform {f : ℕ → ℝ} (hf : Saving f) (habs : ∀ n, 0 < n → |f n| ≤ 1)
    (K D : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ q r : ℕ, admissible X K q r →
      ∀ n ≤ X, |ap f n q r| ≤ budget X D := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf (K+1) (D+1))
  filter_upwards [parity_scale K D N, parity_sqrt_budget 1 (by norm_num) D] with X hx he
  intro q r had n hn
  by_cases hs : Real.sqrt X ≤ n
  · obtain ⟨hNn,hq,he'⟩ := hx n hn hs
    exact (hN n hNn q r ⟨had.1,had.2.1.trans hq,had.2.2⟩).trans he'
  · have hc : (res n q r).card ≤ n := by
      simpa [res] using card_le_card (filter_subset (fun m => m % q = r) (Icc 1 n))
    have htr := (abs_sum_le_sum_abs f (res n q r)).trans (sum_le_sum (fun m hm =>
      habs m (mem_Icc.mp (mem_filter.mp hm).1).1))
    simp only [sum_const, nsmul_eq_mul, mul_one] at htr
    exact htr.trans ((by exact_mod_cast hc : ((res n q r).card : ℝ) ≤ n).trans
      ((le_of_not_ge hs).trans (by simpa only [one_mul] using he)))

private theorem parity_lane_budget (B : ℕ) : ∀ᶠ X : ℕ in atTop,
    3 * budget X (B + 2) ≤ budget X B / ((lanes X).card : ℝ) := by
  let c := (Real.log 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.log_pos (by norm_num))
  filter_upwards [parity_log_top.eventually_ge_atTop (3 * (c + 1))] with X hlog
  have hx : 1 ≤ Real.log X := by linarith
  have hcard : ((lanes X).card : ℝ) ≤ Real.log X * c + 1 := by
    simp only [lanes, card_range, Nat.cast_add, Nat.cast_one]
    have h := Real.natLog_le_logb X 2
    simpa only [Real.logb, Nat.cast_ofNat, div_eq_mul_inv, c, add_le_add_iff_right] using h
  have hpos : (0 : ℝ) < (lanes X).card := by simp [lanes]; positivity
  have hl : 3 * ((lanes X).card : ℝ) ≤ Real.log X ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_right hlog (show 0 ≤ Real.log X by linarith)
    linarith only [hcard,hx,h₁]
  unfold budget
  rw [le_div_iff₀ hpos, pow_add]
  have hd : 0 < Real.log X ^ B := pow_pos (by linarith) _
  have he : 0 < Real.log X ^ 2 := pow_pos (by linarith) _
  field_simp
  nlinarith only [mul_nonneg (Nat.cast_nonneg X) (sub_nonneg.mpr hl)]

private theorem parity_segment {X q r j : ℕ} (hr : r < q) :
    seg X q r j = (Ioc (2 ^ j - 1) (min X (2 * 2 ^ j - 1))).filter
      (fun n => n ≡ r [MOD q]) := by
  ext n
  have hY : 0 < 2 ^ j := by positivity
  simp only [seg, res, mem_filter, mem_Icc, mem_Ioc, le_min_iff,
    Nat.ModEq, Nat.mod_eq_of_lt hr]
  by_cases hn : n = 0
  · subst n; simp
  · rw [Nat.log_eq_iff (Or.inr ⟨(by decide : 1 < 2),hn⟩), pow_succ]
    omega

private theorem parity_interval {a b q r : ℕ} (hab : a ≤ b) (hr : r < q) (f : ℕ → ℝ) :
    (∑ n ∈ (Ioc a b).filter (fun n => n ≡ r [MOD q]), f n) =
      ap f b q r - ap f a q r := by
  have hsub : res a q r ⊆ res b q r := by
    intro n hn
    obtain ⟨hi,he⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hab⟩, he⟩
  have hd : (Ioc a b).filter (fun n => n ≡ r [MOD q]) = res b q r \ res a q r := by
    apply Finset.ext
    intro n
    rw [Finset.mem_sdiff]
    by_cases hn : n % q = r <;> simp [res, Nat.ModEq, Nat.mod_eq_of_lt hr, hn]
    omega
  rw [hd, eq_sub_iff_add_eq]
  exact sum_sdiff hsub

theorem parity (hm : Saving mu) (hl : Saving lam) (hw : Expansion) (K B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ q r : ℕ, admissible X K q r → ∀ j ∈ lanes X,
      |∑ n ∈ seg X q r j, weight n * mu n| ≤ budget X B / ((lanes X).card : ℝ) ∧
      |∑ n ∈ seg X q r j, weight n * lam n| ≤ budget X B / ((lanes X).card : ℝ) := by
  classical
  let D := B + 2
  obtain ⟨N,hN⟩ := eventually_atTop.mp (parity_local hw (K + 1) (D + 1))
  filter_upwards [parity_uniform hm (fun n _ => parity_mu_abs n) K D,
    parity_uniform hl (fun _ hn => (parity_lam_abs hn).le) K D,
    parity_scale K D N, parity_sqrt_budget 4 (by norm_num) D,
    parity_lane_budget B, eventually_ge_atTop (1 : ℕ),
    parity_log_top.eventually_ge_atTop 1] with X hmX hlX hsX heX hbX hX hlog
  intro q r had j hj
  let Y := 2 ^ j
  let a := Y - 1
  let b := min X (2 * Y - 1)
  let S := (Ioc a b).filter (fun n => n ≡ r [MOD q])
  have hseg : seg X q r j = S := parity_segment had.2.2
  have hj' : j ≤ Nat.log 2 X := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hyX : Y ≤ X := (Nat.pow_le_pow_right (by decide : 0 < 2) hj').trans
    (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
  have hyb : Y ≤ b := le_min hyX (by omega)
  have hab : a ≤ b := (Nat.sub_le _ _).trans hyb
  have hbY : b ≤ 2 * Y := (min_le_right ..).trans (Nat.sub_le _ _)
  have hbX' : b ≤ X := min_le_left ..
  have hxB : 0 ≤ budget X D := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  rw [hseg]
  have hnpos (n : ℕ) (hn : n ∈ S) : 0 < n := (Nat.zero_le a).trans_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
  by_cases hy : Real.sqrt X ≤ Y
  · obtain ⟨hNY,hqY,hcost⟩ := hsX Y hyX hy
    obtain ⟨hg,hord,hsq⟩ := hN Y hNY a b q r hab hyb hbY had.1 (had.2.1.trans hqY)
    have hwgt (n : ℕ) (hn : n ∈ S) : weight n = 1 + lam n * h Y n := by
      have hm' := (mem_filter.mp (hseg.symm ▸ hn)).2
      have hy' : blockBase n = Y := by simp only [blockBase,hm',Y]
      simp [weight,hy',hnpos n hn,hg]
    have hsign (f : ℕ → ℝ) (hf : ∀ n ≤ X, |ap f n q r| ≤ budget X D) :
        |∑ n ∈ S, f n| ≤ 2 * budget X D := by
      rw [show (∑ n ∈ S, f n) = _ from parity_interval hab had.2.2 f]
      exact (abs_sub _ _).trans (by linarith only [hf b hbX', hf a (hab.trans hbX')])
    have hsumM : (∑ n ∈ S, weight n * mu n) =
        (∑ n ∈ S, mu n) + ∑ n ∈ S, lam n * mu n * h Y n := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun n hn => by rw [hwgt n hn]; ring
    have hsumL : (∑ n ∈ S, weight n * lam n) =
        (∑ n ∈ S, lam n) + ∑ n ∈ S, h Y n := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro n hn
      have hsq' : lam n ^ 2 = 1 := by rw [← sq_abs, parity_lam_abs (hnpos n hn), one_pow]
      rw [hwgt n hn]
      linear_combination h Y n * hsq'
    rw [hsumM,hsumL]
    have join (u v : ℝ) (hu : |u| ≤ 2 * budget X D) (hv : |v| ≤ budget Y (D + 1)) :
        |u + v| ≤ budget X B / ((lanes X).card : ℝ) :=
      (abs_add_le _ _).trans ((by linarith only [hu,hv,hcost] :
        |u| + |v| ≤ 3 * budget X D).trans hbX)
    exact ⟨join _ _ (hsign mu (hmX q r had)) hsq, join _ _ (hsign lam (hlX q r had)) hord⟩
  · have hs : S.card ≤ b := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      exact (Nat.card_Ioc ..).le.trans (Nat.sub_le _ _)
    have hsmall (f : ℕ → ℝ) (hf : ∀ n ∈ S, |f n| ≤ 1) :
        |∑ n ∈ S, weight n * f n| ≤ budget X B / ((lanes X).card : ℝ) := by
      have hbound : |∑ n ∈ S, weight n * f n| ≤ ∑ _n ∈ S, (2 : ℝ) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro n hn
        rw [abs_mul, abs_of_nonneg (weight_bounds n).1]
        exact (mul_le_of_le_one_right (weight_bounds n).1 (hf n hn)).trans (weight_bounds n).2
      simp only [sum_const, nsmul_eq_mul] at hbound
      have hcard : (S.card : ℝ) ≤ 2 * Y := by exact_mod_cast hs.trans hbY
      have htr : |∑ n ∈ S, weight n * f n| ≤ 4 * Real.sqrt X := by
        linarith only [hbound,hcard,le_of_not_ge hy]
      exact (htr.trans heX).trans ((by linarith only [hxB] : budget X D ≤ 3 * budget X D).trans hbX)
    exact ⟨hsmall mu (fun n _ => parity_mu_abs n),
      hsmall lam (fun n hn => (parity_lam_abs (hnpos n hn)).le)⟩
end WheelLocalP1
-- END parity

namespace WheelLocalP1
open Finset Filter

theorem estimates (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) (K B : ℕ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ q r : ℕ, admissible X K q r →
      (∑ d ∈ tests X θ, |∑ n ∈ (res X q r).filter (fun n => d ∣ n),
        (weight n - 1)|) ≤ budget X B ∧
      |ap (fun n => weight n * mu n) X q r| ≤ budget X B ∧
      |ap (fun n => weight n * lam n) X q r| ≤ budget X B := by
  classical
  obtain ⟨hzero, hstep⟩ := unit_step kernel_bounds
  have hu (s : ℕ) : UnitSaving s := Nat.rec hzero hstep s
  obtain ⟨hm, hl⟩ := all_classes hu
  apply eventually_atTop.mp
  filter_upwards [type_i hl wheel_expansion θ hθ hθ' K B,
    parity hm hl wheel_expansion K B] with X hI hP
  intro q r hqr
  have joinSign (f : ℕ → ℝ)
      (hf : ∀ j ∈ lanes X, |∑ n ∈ seg X q r j, f n| ≤
        budget X B / ((lanes X).card : ℝ)) : |ap f X q r| ≤ budget X B := by
    unfold ap
    rw [split_sum X q r f]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (gather X _ _ hf)
  refine ⟨?_, joinSign _ (fun j hj => (hP q r hqr j hj).1),
    joinSign _ (fun j hj => (hP q r hqr j hj).2)⟩
  calc
    _ ≤ ∑ d ∈ tests X θ, ∑ j ∈ lanes X,
          |∑ n ∈ (seg X q r j).filter (fun n => d ∣ n), (weight n - 1)| := by
      apply Finset.sum_le_sum
      intro d hd
      rw [split_div_sum X q r d (fun n => weight n - 1)]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_comm
    _ ≤ budget X B := gather X _ _ (hI q r hqr)

theorem model :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n ∧ a n ≤ 2) ∧ (∀ p, Nat.Prime p → a p = 0) ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ K B : ℕ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X) ^ K → ∀ r : ℕ, r < q →
          (∑ d ∈ tests X θ, |∑ n ∈ (res X q r).filter (fun n => d ∣ n),
            (a n - 1)|) ≤ budget X B ∧
          |ap (fun n => a n * mu n) X q r| ≤ budget X B ∧
          |ap (fun n => a n * lam n) X q r| ≤ budget X B := by
  refine ⟨weight, weight_bounds, weight_prime, ?_⟩
  intro θ hθ hθ' K B
  obtain ⟨N, hN⟩ := estimates θ hθ hθ' K B
  exact ⟨N, fun X hX q hq hK r hr => hN X hX q r ⟨hq, hK, hr⟩⟩

end WheelLocalP1

theorem Conjectures.Goldbach.WheelLocalParityCountermodel : (by
  classical
  exact ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n ∧ a n ≤ 2) ∧ (∀ p, Nat.Prime p → a p = 0) ∧
    ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ K B : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log X)^K → ∀ r : ℕ, r < q →
        let S := (Finset.Icc 1 X).filter (fun n => n % q = r)
        let E := (X : ℝ) / (Real.log X)^B
        (∑ d ∈ Finset.Icc 1 ⌊(X : ℝ)^θ⌋₊,
          |∑ n ∈ S.filter (fun n => d ∣ n), (a n - 1)|) ≤ E ∧
        |∑ n ∈ S, a n * (ArithmeticFunction.moebius n : ℝ)| ≤ E ∧
        |∑ n ∈ S, a n * (ArithmeticFunction.liouville n : ℝ)| ≤ E) := by
  exact WheelLocalP1.model
