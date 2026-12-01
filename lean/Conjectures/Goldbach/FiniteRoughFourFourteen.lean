import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.FiniteRough58To316

open Finset FiniteRoughMean
open scoped BigOperators

namespace FiniteRoughFourFourteenAux

/-! ### Part 1: 14-factor bound on the entire range `4 ≤ n < exp(exp 5)` -/

private theorem quotient_odd {n d : ℕ} (hn : Odd n) (hd : d ∣ n) : Odd (n / d) :=
  hn.of_dvd_nat ⟨d, (Nat.div_mul_cancel hd).symm⟩

private theorem odd_card_bound (Y : ℕ) :
    ((Icc 1 Y).filter Odd).card ≤ (Y + 1) / 2 := by
  have hinj : ((Icc 1 Y).filter Odd).card ≤ (Icc 1 ((Y + 1) / 2)).card := by
    apply card_le_card_of_injOn (fun j : ℕ => (j + 1) / 2)
    · intro j hj
      have hj' := mem_Icc.mp (mem_filter.mp hj).1
      change (j + 1) / 2 ∈ Icc 1 ((Y + 1) / 2)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi j hj heq
      obtain ⟨a, ha⟩ := (mem_filter.mp hi).2
      obtain ⟨b, hb⟩ := (mem_filter.mp hj).2
      change (i + 1) / 2 = (j + 1) / 2 at heq
      omega
  simpa using hinj

private theorem odd_count_sum (Y : ℕ) :
    (∑ j ∈ Icc 1 Y, if Odd j then (1 : ℝ) else 0) ≤ ((Y : ℝ) + 1) / 2 := by
  rw [← Finset.sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  have hc : (((Icc 1 Y).filter Odd).card : ℝ) ≤ (((Y + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast odd_card_bound Y
  exact hc.trans (by simpa using (Nat.cast_div_le (α := ℝ) (m := Y + 1) (n := 2)))

private theorem odd_tau (Y : ℕ) :
    ∑ n ∈ (Icc 1 Y).filter Odd, (n.divisors.card : ℝ) ≤
      (Y : ℝ) * (1 + Real.log Y / 2) := by
  let f : ℕ → ℕ → ℝ := fun _ j => if Odd j then 1 else 0
  have nonnegative (d j : ℕ) : 0 ≤ f d j := by
    dsimp [f]
    split <;> norm_num
  calc
    _ = ∑ n ∈ (Icc 1 Y).filter Odd, ∑ d ∈ n.divisors, f d (n / d) := by
      apply sum_congr rfl
      intro n hn
      rw [show (n.divisors.card : ℝ) = ∑ _d ∈ n.divisors, (1 : ℝ) by simp]
      apply sum_congr rfl
      intro d hd
      simp [f, quotient_odd (mem_filter.mp hn).2 (Nat.dvd_of_mem_divisors hd)]
    _ ≤ ∑ n ∈ Icc 1 Y, ∑ d ∈ n.divisors, f d (n / d) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n _ _ =>
        sum_nonneg fun d _ => nonnegative d (n / d))
    _ = ∑ d ∈ Icc 1 Y, ∑ j ∈ Icc 1 (Y / d), f d j := sum_divisors Y f
    _ ≤ ∑ d ∈ Icc 1 Y, (((Y : ℝ) / d) + 1) / 2 := by
      apply sum_le_sum
      intro d _
      exact (odd_count_sum (Y / d)).trans
        (by linarith [Nat.cast_div_le (α := ℝ) (m := Y) (n := d)])
    _ = (Y : ℝ) * (harmonic Y : ℝ) / 2 + Y / 2 := by
      rw [show (∑ d ∈ Icc 1 Y, (((Y : ℝ) / d) + 1) / 2) =
         (∑ d ∈ Icc 1 Y, ((Y : ℝ) / d + 1)) / 2 by
           simp only [div_eq_mul_inv, Finset.sum_mul]]
      rw [sum_add_distrib]
      have h₁ : (∑ d ∈ Icc 1 Y, (Y : ℝ) / d) = (Y : ℝ) * (harmonic Y : ℝ) := by
        simp [harmonic_eq_sum_Icc, mul_sum, div_eq_mul_inv]
      have h₂ : (∑ _d ∈ Icc 1 Y, (1 : ℝ)) = (Y : ℝ) := by simp
      rw [h₁, h₂]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log Y) (Nat.cast_nonneg Y)
      linarith

private theorem improved_odd_weight_sum (X : ℕ) (hX : 1 ≤ X) :
    ∑ m ∈ (Icc 1 X).filter Odd, (2 : ℝ) ^ m.primeFactorsList.length ≤
      (X : ℝ) * (2 + Real.log X) := by
  let ko (d : ℕ) : ℝ := if Odd d then K d else 0
  let f (d j : ℕ) : ℝ := if Odd j then ko d * j.divisors.card else 0
  have hko (d : ℕ) : 0 ≤ ko d := by dsimp [ko]; split <;> first | exact K_nonneg _ | norm_num
  have nonnegative (d j : ℕ) : 0 ≤ f d j := by
    dsimp [f]
    split
    · exact mul_nonneg (hko d) (Nat.cast_nonneg _)
    · norm_num
  have ident (n : ℕ) (hn : n ∈ (Icc 1 X).filter Odd) :
      (2 : ℝ) ^ n.primeFactorsList.length = ∑ d ∈ n.divisors, f d (n / d) := by
    obtain ⟨hi, ho⟩ := mem_filter.mp hn
    rw [← W_pos (Nat.ne_of_gt (mem_Icc.mp hi).1), expand]
    apply sum_congr rfl
    intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    simp [f, ko, quotient_odd ho hdvd, ho.of_dvd_nat hdvd]
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have bound (d : ℕ) (hd : d ∈ Icc 1 X) :
      ∑ j ∈ Icc 1 (X / d), f d j ≤ ((X : ℝ) * (1 + Real.log X / 2)) * (ko d / d) := by
    have h1 : 1 ≤ X / d := Nat.div_pos (mem_Icc.mp hd).2 (mem_Icc.mp hd).1
    have h2 : X / d ≤ X := Nat.div_le_self ..
    have hg := Real.log_le_log
      (show (0 : ℝ) < ((X / d : ℕ) : ℝ) by exact_mod_cast (show 0 < X / d by omega))
      (show ((X / d : ℕ) : ℝ) ≤ X by exact_mod_cast h2)
    have hn := Real.log_nonneg (show (1 : ℝ) ≤ ((X / d : ℕ) : ℝ) by exact_mod_cast h1)
    calc
      _ = ko d * ∑ j ∈ (Icc 1 (X / d)).filter Odd, (j.divisors.card : ℝ) := by
        rw [mul_sum, Finset.sum_filter]
      _ ≤ ko d * (((X : ℝ) / d) * (1 + Real.log X / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (hko d)
        apply (odd_tau _).trans
        exact mul_le_mul Nat.cast_div_le (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  have mass : ∑ d ∈ Icc 1 X, ko d / d ≤ 2 := by
    simpa only [ko, Finset.sum_filter, ite_div, zero_div] using kernel_mass X
  calc
    _ = ∑ n ∈ (Icc 1 X).filter Odd, ∑ d ∈ n.divisors, f d (n / d) := sum_congr rfl ident
    _ ≤ ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, f d (n / d) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n _ _ =>
        sum_nonneg fun d _ => nonnegative d (n / d))
    _ = ∑ d ∈ Icc 1 X, ∑ j ∈ Icc 1 (X / d), f d j := sum_divisors X f
    _ ≤ ∑ d ∈ Icc 1 X, ((X : ℝ) * (1 + Real.log X / 2)) * (ko d / d) := sum_le_sum bound
    _ = ((X : ℝ) * (1 + Real.log X / 2)) * ∑ d ∈ Icc 1 X, ko d / d := (mul_sum ..).symm
    _ ≤ ((X : ℝ) * (1 + Real.log X / 2)) * 2 := mul_le_mul_of_nonneg_left mass (by positivity)
    _ = _ := by ring

private theorem log_lt_149 {n : ℕ} (hn : 0 < n) (hu : (n : ℝ) < Real.exp (Real.exp 5)) :
    Real.log (n : ℝ) < 149 := by
  have exp5 : Real.exp 5 < 149 := by
    calc
      Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.72 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 5
      _ < _ := by norm_num
  exact ((Real.log_lt_iff_lt_exp (by exact_mod_cast hn)).mpr hu).trans exp5

private theorem prime_budget {n : ℕ} (hn : 100000 ≤ n)
    (hu : (n : ℝ) < Real.exp (Real.exp 5)) :
    (n : ℝ) * (2 + Real.log n) < ((n - 2).primeCounting : ℝ) * (2 : ℝ) ^ 15 - (2 : ℝ) ^ 15 := by
  let m := n - 2
  have hm4 : 4 ≤ m := by dsimp [m]; omega
  have hm : (m : ℝ) + 2 = (n : ℝ) := by exact_mod_cast (show m + 2 = n by dsimp [m]; omega)
  have hml : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hn' : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have hln := log_lt_149 (show 0 < n by omega) hu
  have hlm : Real.log (m : ℝ) ≤ 149 :=
    (Real.log_le_log (by exact_mod_cast (show 0 < m by omega))
      (show (m : ℝ) ≤ n by linarith)).trans hln.le
  have hpi := (div_le_iff₀ hml).mp (Chebyshev.pi_ge_of_four_le hm4)
  have h2 : (m : ℝ) * (0.693 : ℝ) ≤ (m : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)
  have plenty : (n : ℝ) / 216 < (m.primeCounting : ℝ) - 1 := by
    by_contra! h
    have hc : (m.primeCounting : ℝ) * Real.log (m : ℝ) ≤ ((n : ℝ) / 216 + 1) * 149 :=
      mul_le_mul (by linarith) hlm hml.le (by positivity)
    linarith
  have hh : (n : ℝ) * (2 + Real.log n) ≤ (n : ℝ) * 151 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  change _ < (m.primeCounting : ℝ) * (2 : ℝ) ^ 15 - (2 : ℝ) ^ 15
  norm_num
  linarith

private theorem power_length_le_prod (base : ℕ) (xs : List ℕ)
    (h : ∀ a ∈ xs, base ≤ a) : base ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ]
    rw [Nat.mul_comm (base ^ xs.length)]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun d hd => h d (by simp [hd])))

private theorem small_fourteen {n : ℕ} (hn : 4 ≤ n) (he : Even n) (hu : n < 100000) :
    ∃ p : ℕ, p.Prime ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 14 := by
  by_cases h6 : n < 6
  · have h4 : n = 4 := by obtain ⟨k, hk⟩ := he; omega
    subst n
    exact ⟨2, Nat.prime_two, by decide, by norm_num [Nat.primeFactorsList_two]⟩
  have oddRem : Odd (n - 3) := by
    obtain ⟨k, hk⟩ := he
    exact ⟨k - 2, by omega⟩
  refine ⟨3, by decide, by omega, ?_⟩
  have h := power_length_le_prod 3 (n - 3).primeFactorsList (fun q hq => by
    have hp := (Nat.prime_of_mem_primeFactorsList hq).two_le
    have ho := oddRem.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList hq)
    obtain ⟨j, hj⟩ := ho
    omega)
  rw [Nat.prod_primeFactorsList (by omega)] at h
  by_contra! bad
  have hp := Nat.pow_le_pow_right (by decide : 0 < 3)
    (show 15 ≤ (n - 3).primeFactorsList.length by omega)
  norm_num at hp
  omega

private theorem fourteen_factors (n : ℕ) (hn : 4 ≤ n) (he : Even n)
    (hu : (n : ℝ) < Real.exp (Real.exp 5)) :
    ∃ p : ℕ, p.Prime ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 14 := by
  classical
  by_cases lo : n < 100000
  · exact small_fourteen hn he lo
  have large : 100000 ≤ n := by omega
  have budget := prime_budget (n := n) large hu
  have mean := improved_odd_weight_sum n (by omega)
  let P := ((n - 2).primesLE).erase 2
  let S := (Finset.Icc 1 n).filter Odd
  let wt := fun m : ℕ => (2 : ℝ) ^ m.primeFactorsList.length
  have two : 2 ∈ (n - 2).primesLE := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have c : ((P.card : ℕ) : ℝ) = ((n - 2).primeCounting : ℝ) - 1 := by
    have e : P.card + 1 = (n - 2).primeCounting :=
      (Finset.card_erase_add_one two).trans (Nat.primesLE_card_eq_primeCounting _)
    have er : (P.card : ℝ) + 1 = ((n - 2).primeCounting : ℝ) := by exact_mod_cast e
    linarith
  have data (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 ≤ n - p ∧ p ≤ n ∧ Odd p := by
    obtain ⟨ne, hm⟩ := Finset.mem_erase.mp hp
    obtain ⟨up, pr⟩ := Nat.mem_primesLE.mp hm
    exact ⟨pr, by omega, by omega, pr.odd_of_ne_two ne⟩
  have within : P.image (fun p => n - p) ⊆ S := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨_, lo, up, odd⟩ := data p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩, ?_⟩
    obtain ⟨a, ha⟩ := he
    obtain ⟨b, hb⟩ := odd
    exact ⟨a - (b + 1), by omega⟩
  have inj : Set.InjOn (fun p => n - p) (P : Set ℕ) := by
    intro p hp q hq eq
    change n - p = n - q at eq
    have p' := (data p hp).2.2.1
    have q' := (data q hq).2.2.1
    omega
  by_contra missing
  have first (p : ℕ) (hp : p ∈ P) : 15 ≤ (n - p).primeFactorsList.length := by
    by_contra! bad
    exact missing ⟨p, (data p hp).1, (data p hp).2.1, by omega⟩
  have bound : (P.card : ℝ) * (2 : ℝ) ^ 15 ≤ (n : ℝ) * (2 + Real.log n) := by
    calc
      _ = ∑ _p ∈ P, (2 : ℝ) ^ 15 := by simp
      _ ≤ ∑ p ∈ P, wt (n - p) :=
        Finset.sum_le_sum (fun p h => pow_le_pow_right₀ (by norm_num) (first p h))
      _ = ∑ m ∈ P.image (fun p => n - p), wt m := (Finset.sum_image inj).symm
      _ ≤ ∑ m ∈ S, wt m :=
        Finset.sum_le_sum_of_subset_of_nonneg within (fun _ _ _ => by dsimp [wt]; positivity)
      _ ≤ _ := mean
  nlinarith only [bound, c, budget]

/-! ### Part 2: 4-factor bound for `4 ≤ n < 23^5 = 6436343` -/

private def wheelBase (j : Fin 6) : ℕ := [13, 47, 71, 127, 23, 199].getD j 0
private def wheelCand (j : Fin 6) (i : Fin 5) : ℕ := wheelBase j + 210 * i
private def wheelModp (k : Fin 4) : ℕ := [11, 13, 17, 19].getD k 0

set_option maxRecDepth 20000 in
private theorem wheel_base_cover : ∀ t : Fin 210, t.val % 2 = 0 → ∃ j : Fin 6,
    t.val % 2 ≠ wheelBase j % 2 ∧ t.val % 3 ≠ wheelBase j % 3 ∧
    t.val % 5 ≠ wheelBase j % 5 ∧ t.val % 7 ≠ wheelBase j % 7 := by decide

set_option maxRecDepth 20000 in
private theorem wheel23 (n : ℕ) (hn : 1041 ≤ n) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ 2 ≤ n - p ∧ ∀ d ∈ (n - p).primeFactorsList, 23 ≤ d := by
  let t : Fin 210 := ⟨n % 210, Nat.mod_lt _ (by decide)⟩
  obtain ⟨j, h₂, h₃, h₅, h₇⟩ := wheel_base_cover t (by rcases he with ⟨m, hm⟩; dsimp [t]; omega)
  let bad (k : Fin 4) (i : Fin 5) : Prop := n % wheelModp k = wheelCand j i % wheelModp k
  classical
  let avoid (k : Fin 4) : Fin 5 := if h : ∃ i, bad k i then h.choose else 0
  have hf : ¬ Function.Surjective avoid := fun hs => by
    have hh := Fintype.card_le_of_surjective avoid hs
    simp at hh
  obtain ⟨i, hi⟩ : ∃ i, ∀ k, avoid k ≠ i := by simpa [Function.Surjective] using hf
  have hinj : ∀ (a : Fin 6) (k : Fin 4) (u v : Fin 5),
      wheelCand a u % wheelModp k = wheelCand a v % wheelModp k → u = v := by decide
  have hg (k : Fin 4) : ¬ bad k i := by
    intro h
    have hx : ∃ u, bad k u := ⟨i, h⟩
    apply hi k
    dsimp only [avoid]
    rw [dite_eq_left hx]
    exact hinj j k _ _ (hx.choose_spec.symm.trans h)
  have ht : ∀ (a : Fin 6) (u : Fin 5), (wheelCand a u).Prime ∧ wheelCand a u ≤ 1039 := by decide
  have hp := ht j i
  refine ⟨wheelCand j i, hp.1, by omega, ?_⟩
  intro d hd
  have hprime := Nat.prime_of_mem_primeFactorsList hd
  have hdiv := Nat.dvd_of_mem_primeFactorsList hd
  have hmod : wheelCand j i % d = n % d := (Nat.modEq_iff_dvd' (by omega)).2 hdiv
  by_contra! hlt
  have hsmall : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17 ∨ d = 19 := by
    have small : ∀ z : Fin 23, z.val.Prime → z.val = 2 ∨ z.val = 3 ∨ z.val = 5 ∨
        z.val = 7 ∨ z.val = 11 ∨ z.val = 13 ∨ z.val = 17 ∨ z.val = 19 := by decide
    exact small ⟨d, hlt⟩ hprime
  rcases hsmall with h | h | h | h | h | h | h | h <;> subst d
  · dsimp [wheelCand] at hmod; dsimp [t] at h₂; omega
  · dsimp [wheelCand] at hmod; dsimp [t] at h₃; omega
  · dsimp [wheelCand] at hmod; dsimp [t] at h₅; omega
  · dsimp [wheelCand] at hmod; dsimp [t] at h₇; omega
  · exact hg 0 hmod.symm
  · exact hg 1 hmod.symm
  · exact hg 2 hmod.symm
  · exact hg 3 hmod.symm

private theorem at_most_four_of_rough {n p base : ℕ} (hrem : 2 ≤ n - p) (hbase : 0 < base)
    (htop : n < base ^ 5) (hrough : ∀ d ∈ (n - p).primeFactorsList, base ≤ d) :
    (n - p).primeFactorsList.length ≤ 4 := by
  have hpow : base ^ (n - p).primeFactorsList.length ≤ n - p := by
    conv_rhs => rw [← Nat.prod_primeFactorsList (by omega : n - p ≠ 0)]
    exact power_length_le_prod base _ hrough
  by_contra! h
  have h₁ := Nat.pow_le_pow_right hbase (show 5 ≤ (n - p).primeFactorsList.length by omega)
  exact htop.not_ge (h₁.trans (hpow.trans (Nat.sub_le _ _)))

private theorem four_factors_below_23_pow_5 (n : ℕ) (hn : 4 ≤ n) (he : Even n)
    (htop : n < 6436343) :
    ∃ p : ℕ, p.Prime ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 4 := by
  by_cases hsmall : n < 1041
  · by_cases h8 : n < 8
    · have hcases : n = 4 ∨ n = 6 := by obtain ⟨k, hk⟩ := he; omega
      rcases hcases with rfl | rfl
      · exact ⟨2, Nat.prime_two, by decide, by norm_num [Nat.primeFactorsList_two]⟩
      · refine ⟨3, by decide, by decide, ?_⟩
        change (3 : ℕ).primeFactorsList.length ≤ 4
        rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 3)]
        decide
    have choose_prime : ∃ p : ℕ, p.Prime ∧ p ≤ 5 ∧ Odd p ∧ ¬ 3 ∣ n - p := by
      by_cases h : 3 ∣ n
      · exact ⟨5, by decide, by decide, ⟨2, by decide⟩, by omega⟩
      · exact ⟨3, by decide, by decide, ⟨1, by decide⟩, by omega⟩
    obtain ⟨p, hp, hp5, hpo, hn3⟩ := choose_prime
    have ho : Odd (n - p) := by
      obtain ⟨a, ha⟩ := he
      obtain ⟨b, hb⟩ := hpo
      exact ⟨a - (b + 1), by omega⟩
    refine ⟨p, hp, by omega, at_most_four_of_rough (base := 5) (by omega) (by decide) (by omega) ?_⟩
    intro d hd
    have hdvd := Nat.dvd_of_mem_primeFactorsList hd
    have hd2 := (Nat.prime_of_mem_primeFactorsList hd).two_le
    have hd3 : d ≠ 3 := fun h => hn3 (h ▸ hdvd)
    obtain ⟨k, hk⟩ := ho.of_dvd_nat hdvd
    omega
  · obtain ⟨p, hp, hrem, hrough⟩ := wheel23 n (by omega) he
    exact ⟨p, hp, hrem, at_most_four_of_rough (base := 23) hrem (by decide) (by omega) hrough⟩

/-! ### Part 3: Weighted sieve factor cap (r = 4) and GRH helpers -/

private theorem weighted_cap_four {n z y s : ℕ} (hz : 2 ≤ z) (hzy : z < y)
    (hs : 2 ≤ s) (hsn : s < n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ s → z ≤ p)
    (hzn : n ≤ z * y ^ 4)
    (hW : (0 : ℝ) < 2 - ((((Finset.Ico z y).filter Nat.Prime).filter (fun p => p ∣ s)).card : ℝ)
      - ((((Finset.Ico z y).filter Nat.Prime).filter (fun p => p ^ 2 ∣ s)).card : ℝ)) :
    s.primeFactorsList.length ≤ 4 := by
  classical
  set P : Finset ℕ := (Finset.Ico z y).filter Nat.Prime with hP
  set A : Finset ℕ := P.filter (fun p => p ∣ s) with hA
  set B : Finset ℕ := P.filter (fun p => p ^ 2 ∣ s) with hB
  have hAB : A.card + B.card ≤ 1 := by
    have hR : ((A.card + B.card : ℕ) : ℝ) < (2 : ℝ) := by
      push_cast
      linarith
    have hN : A.card + B.card < 2 := by exact_mod_cast hR
    omega
  have hs0 : s ≠ 0 := by omega
  set e : ℕ → ℕ := fun p => s.factorization p with he
  set supp : Finset ℕ := s.primeFactors with hsupp
  have hprod : s = ∏ p ∈ supp, p ^ e p := by
    rw [hsupp, he]; exact Nat.prod_primeFactors_pow_factorization hs0
  have hlen : s.primeFactorsList.length = ∑ p ∈ supp, e p := by
    rw [← List.sum_toFinset_count_eq_length s.primeFactorsList]
    simp only [Nat.toFinset_factors, hsupp, he]
    exact Finset.sum_congr rfl (fun p _ => Nat.primeFactorsList_count_eq)
  set low : Finset ℕ := supp.filter (fun p => p < y) with hlow
  set high : Finset ℕ := supp.filter (fun p => ¬ p < y) with hhigh
  have hlowA : ∀ p ∈ low, p ∈ A := by
    intro p hp
    rw [hlow, Finset.mem_filter] at hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp.1
    have hpdvd : p ∣ s := (Nat.mem_primeFactors.mp hp.1).2.1
    rw [hA, Finset.mem_filter, hP, Finset.mem_filter]
    exact ⟨⟨Finset.mem_Ico.mpr ⟨hprime p hpp hpdvd, hp.2⟩, hpp⟩, hpdvd⟩
  have hlow_e : ∀ p ∈ low, e p = 1 := by
    intro p hp
    have hpsupp : p ∈ supp := (Finset.mem_filter.mp (by rwa [hlow] at hp)).1
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpsupp
    have hpdvd : p ∣ s := (Nat.mem_primeFactors.mp hpsupp).2.1
    have he1 : 1 ≤ e p := (hpp.dvd_iff_one_le_factorization hs0).mp hpdvd
    by_contra hne
    have he2 : 2 ≤ e p := by omega
    have hp2 : p ^ 2 ∣ s := (hpp.pow_dvd_iff_le_factorization hs0).mpr he2
    have hpinB : p ∈ B := by
      have hpy : p < y := (Finset.mem_filter.mp hp).2
      rw [hB, Finset.mem_filter, hP, Finset.mem_filter]
      exact ⟨⟨Finset.mem_Ico.mpr ⟨hprime p hpp hpdvd, hpy⟩, hpp⟩, hp2⟩
    have hAcard : 1 ≤ A.card := Finset.card_pos.mpr ⟨p, hlowA p hp⟩
    have hBcard : 1 ≤ B.card := Finset.card_pos.mpr ⟨p, hpinB⟩
    omega
  have hlow_card : low.card ≤ 1 := by
    have := Finset.card_le_card (show low ⊆ A from hlowA)
    omega
  have hprod_high_le : y ^ (∑ p ∈ high, e p) ≤ ∏ p ∈ high, p ^ e p := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun p hp => ?_)
    have hpy : y ≤ p := by
      have := (Finset.mem_filter.mp (by rwa [hhigh] at hp)).2
      omega
    exact Nat.pow_le_pow_left hpy (e p)
  have hprodsplit : (∏ p ∈ low, p ^ e p) * (∏ p ∈ high, p ^ e p) = s := by
    rw [hlow, hhigh, Finset.prod_filter_mul_prod_filter_not supp (fun p => p < y) (fun p => p ^ e p)]
    exact hprod.symm
  have hlen_split : s.primeFactorsList.length = low.card + ∑ p ∈ high, e p := by
    rw [hlen, ← Finset.sum_filter_add_sum_filter_not supp (fun p => p < y) (fun p => e p)]
    have hlow_sum : (∑ p ∈ low, e p) = low.card := by
      rw [Finset.sum_congr rfl (fun p hp => hlow_e p hp)]
      simp
    rw [← hlow, ← hhigh, hlow_sum]
  by_contra! hgt
  have hny : n ≤ y ^ 5 := hzn.trans (by
    have := Nat.mul_le_mul_right (y ^ 4) hzy.le
    simpa [pow_succ'] using this)
  rcases Nat.eq_zero_or_pos low.card with h0 | hpos
  · have hm' : 5 ≤ ∑ p ∈ high, e p := by omega
    have hlowzero : (∏ p ∈ low, p ^ e p) = 1 := by
      rw [Finset.card_eq_zero.mp h0]; simp
    have hsge : y ^ 5 ≤ s := by
      calc y ^ 5 ≤ y ^ (∑ p ∈ high, e p) := Nat.pow_le_pow_right (by omega) hm'
        _ ≤ ∏ p ∈ high, p ^ e p := hprod_high_le
        _ = s := by rw [← hprodsplit, hlowzero, one_mul]
    omega
  · have h1 : low.card = 1 := by omega
    have hm' : 4 ≤ ∑ p ∈ high, e p := by omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hplow : p ∈ low := by rw [hp_eq]; simp
    have hpsupp : p ∈ supp := (Finset.mem_filter.mp (by rwa [hlow] at hplow)).1
    have hpz : z ≤ p := hprime p (Nat.prime_of_mem_primeFactors hpsupp)
      ((Nat.mem_primeFactors.mp hpsupp).2.1)
    have hlowprod : z ≤ ∏ x ∈ low, x ^ e x := by
      rw [hp_eq, Finset.prod_singleton, hlow_e p hplow, pow_one]
      exact hpz
    have hsge : z * y ^ 4 ≤ s := by
      calc z * y ^ 4 ≤ (∏ x ∈ low, x ^ e x) * y ^ (∑ x ∈ high, e x) :=
            Nat.mul_le_mul hlowprod (Nat.pow_le_pow_right (by omega) hm')
        _ ≤ (∏ x ∈ low, x ^ e x) * (∏ x ∈ high, x ^ e x) :=
            Nat.mul_le_mul_left _ hprod_high_le
        _ = s := hprodsplit
    omega

private lemma rh_from_grh :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hne
  have h := LFunction_ne_zero_of_half_lt_re (N := 1) (1 : DirichletCharacter ℂ 1) s hs (Or.inr hne)
  simpa [DirichletCharacter.LFunction_modOne_eq] using h

private lemma log_two_bounds : (0.693147 : ℝ) < Real.log 2 ∧ Real.log 2 < (0.693148 : ℝ) :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma log_three_gt : (1.09748 : ℝ) < Real.log 3 := by
  have hpow : ((2 : ℝ) ^ 19) < (3 : ℝ) ^ 12 := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith [log_two_bounds.1]

private lemma pi_gt_314159 : (3.14159 : ℝ) < Real.pi := by
  linarith [Real.pi_gt_d6]

private lemma log_le_of_pow4_le_two_pow {x : ℝ} {k : ℕ} (hx : 0 < x)
    (h : x ^ 4 ≤ (2 : ℝ) ^ k) : Real.log x ≤ ((k : ℝ) / 4) * 0.693148 := by
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have h2 := log_two_bounds.2
  nlinarith

private lemma sum_log_prime_dvd_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p ∣ n), Real.log (p : ℝ) ≤
      Real.log (n : ℝ) := by
  set S := (Finset.Icc 1 n).filter (fun p => p.Prime ∧ p ∣ n)
  have hsub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨_, hpp, hpd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩
  have hprod_pos : ∀ p ∈ S, (p : ℝ) ≠ 0 := by
    intro p hp
    have := (Finset.mem_filter.mp hp).2.1.pos
    positivity
  rw [← Real.log_prod hprod_pos]
  apply Real.log_le_log
  · exact Finset.prod_pos (fun p hp => by
      have := (Finset.mem_filter.mp hp).2.1.pos; positivity)
  · have hnat : ∏ p ∈ S, p ≤ n := by
      calc ∏ p ∈ S, p ≤ ∏ p ∈ n.primeFactors, p :=
            Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ =>
              (Nat.prime_of_mem_primeFactors hp).one_lt.le)
        _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    rw [← Nat.cast_prod]
    exact_mod_cast hnat

private noncomputable def thetaNat (m : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, Real.log (p : ℝ)

private lemma thetaNat_le_psiNat (m : ℕ) :
    thetaNat m ≤ ∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k := by
  unfold thetaNat
  calc
    ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, Real.log (p : ℝ)
        = ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, ArithmeticFunction.vonMangoldt p := by
          apply Finset.sum_congr rfl
          intro p hp
          exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private lemma thetaNat_le_1075 (m : ℕ) (hm : 1023 ≤ m) (hhi : m ≤ 45000) :
    thetaNat m ≤ 1.075 * (m : ℝ) := by
  have hmR : (73.2 : ℝ) ≤ (m : ℝ) := by
    have : (1023 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hsch := Conjectures.Goldbach.RhSchoenfeldPsi rh_from_grh (m : ℝ) hmR
  rw [Nat.floor_natCast] at hsch
  have hpsi : ∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k ≤
      (m : ℝ) + Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) := by
    linarith [(abs_le.mp hsch).2]
  have hle := (thetaNat_le_psiNat m).trans hpsi
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hpi := pi_gt_314159
  have hsq_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hfrac : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) ≤ 0.075 * (m : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    by_cases h2 : m ≤ 2048
    · have hlog : Real.log (m : ℝ) ≤ 11 * 0.693148 := by
        have hpow : (m : ℝ) ≤ (2 : ℝ) ^ 11 := by exact_mod_cast (show m ≤ 2048 by omega)
        have := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at this; push_cast at this; linarith [log_two_bounds.2]
      have hsq : (31.98 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : (1023 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hlogsq : (Real.log (m : ℝ)) ^ 2 ≤ (11 * 0.693148) ^ 2 := sq_le_sq' (by linarith) hlog
      have h1 : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 ≤
          Real.sqrt (m : ℝ) * (11 * 0.693148) ^ 2 :=
        mul_le_mul_of_nonneg_left hlogsq (Real.sqrt_nonneg _)
      nlinarith [hsq, hsq_sq, hpi, Real.sqrt_nonneg (m : ℝ)]
    · by_cases h8 : m ≤ 8192
      · have hlog : Real.log (m : ℝ) ≤ 13 * 0.693148 := by
          have hpow : (m : ℝ) ≤ (2 : ℝ) ^ 13 := by exact_mod_cast (show m ≤ 8192 by omega)
          have := Real.log_le_log (by positivity) hpow
          rw [Real.log_pow] at this; push_cast at this; linarith [log_two_bounds.2]
        have hsq : (45.25 : ℝ) ≤ Real.sqrt (m : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          have : (2048 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2048 ≤ m by omega)
          linarith
        have hlogsq : (Real.log (m : ℝ)) ^ 2 ≤ (13 * 0.693148) ^ 2 := sq_le_sq' (by linarith) hlog
        have h1 : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 ≤
            Real.sqrt (m : ℝ) * (13 * 0.693148) ^ 2 :=
          mul_le_mul_of_nonneg_left hlogsq (Real.sqrt_nonneg _)
        nlinarith [hsq, hsq_sq, hpi, Real.sqrt_nonneg (m : ℝ)]
      · have hlog : Real.log (m : ℝ) ≤ 16 * 0.693148 := by
          have hpow : (m : ℝ) ≤ (2 : ℝ) ^ 16 := by exact_mod_cast (show m ≤ 65536 by omega)
          have := Real.log_le_log (by positivity) hpow
          rw [Real.log_pow] at this; push_cast at this; linarith [log_two_bounds.2]
        have hsq : (90.5 : ℝ) ≤ Real.sqrt (m : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          have : (8192 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 8192 ≤ m by omega)
          linarith
        have hlogsq : (Real.log (m : ℝ)) ^ 2 ≤ (16 * 0.693148) ^ 2 := sq_le_sq' (by linarith) hlog
        have h1 : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 ≤
            Real.sqrt (m : ℝ) * (16 * 0.693148) ^ 2 :=
          mul_le_mul_of_nonneg_left hlogsq (Real.sqrt_nonneg _)
        nlinarith [hsq, hsq_sq, hpi, Real.sqrt_nonneg (m : ℝ)]
  linarith

private lemma thetaNat_1023_ge : (770 : ℝ) ≤ thetaNat 1023 := by
  have hsch := Conjectures.Goldbach.RhSchoenfeldPsi rh_from_grh (1023 : ℝ) (by norm_num)
  have hdiff := (Conjectures.Goldbach.ExplicitPsiSubTheta (1023 : ℝ) (by norm_num)).2
  dsimp only at hdiff
  rw [show ⌊(1023 : ℝ)⌋₊ = 1023 by norm_num] at hsch hdiff
  have hpsi_lo : (1023 : ℝ) - Real.sqrt 1023 * (Real.log 1023) ^ 2 / (8 * Real.pi) ≤
      ∑ k ∈ Finset.Icc 1 1023, ArithmeticFunction.vonMangoldt k := by
    linarith [(abs_le.mp hsch).1]
  have hlog : Real.log (1023 : ℝ) ≤ 10 * 0.693148 := by
    have h2 : (1023 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
    have := Real.log_le_log (by norm_num) h2
    rw [Real.log_pow] at this
    push_cast at this
    linarith [log_two_bounds.2]
  have hlog_nn : 0 ≤ Real.log (1023 : ℝ) := Real.log_nonneg (by norm_num)
  have hsq_hi : Real.sqrt (1023 : ℝ) ≤ 32 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hcube : (1023 : ℝ) ^ (1 / 3 : ℝ) ≤ 10.1 := by
    have h3 : (1023 : ℝ) ≤ (10.1 : ℝ) ^ (3 : ℕ) := by norm_num
    have h1 := Real.rpow_le_rpow (by norm_num) h3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    linarith
  have hlog4 : Real.log 4 ≤ 1.387 := by
    have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast; linarith [log_two_bounds.2]
  have hpi := pi_gt_314159
  have h1 : Real.sqrt 1023 * (Real.log 1023) ^ 2 / (8 * Real.pi) ≤ 62 := by
    rw [div_le_iff₀ (by positivity)]
    have hlogsq : (Real.log 1023) ^ 2 ≤ (10 * 0.693148) ^ 2 :=
      sq_le_sq' (by linarith) hlog
    nlinarith [hsq_hi, Real.sqrt_nonneg (1023 : ℝ), hpi]
  have h2 : Real.log 4 * Real.sqrt 1023 + 2 * (1023 : ℝ) ^ (1 / 3 : ℝ) * Real.log 1023 ≤ 190 := by
    nlinarith [hlog4, hsq_hi, Real.sqrt_nonneg (1023 : ℝ), hcube, hlog, hlog_nn]
  change (770 : ℝ) ≤ ∑ p ∈ (Finset.Icc 1 1023).filter Nat.Prime, Real.log (p : ℝ)
  linarith

/-! ### Part 4: GRH weighted sieve core -/

private lemma psi_sub_theta_bound {n : ℕ} {Lhi : ℝ} (hn : 6436343 ≤ n)
    (hL : Real.log (n : ℝ) ≤ Lhi) :
    (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) -
      (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) ≤
      (1.387 + (2 / 13 : ℝ) * Lhi) * Real.sqrt (n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hdiff := (Conjectures.Goldbach.ExplicitPsiSubTheta (n : ℝ) hn2).2
  dsimp only at hdiff
  rw [Nat.floor_natCast] at hdiff
  have hlog4 : Real.log 4 ≤ 1.387 := by
    have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast; linarith [log_two_bounds.2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- n^(1/3) <= sqrt(n) / 13 since 13^6 = 4826809 <= 6436343 <= n
  have hcube : (n : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (n : ℝ) / 13 := by
    have h6 : (13 : ℝ) ^ (6 : ℕ) ≤ (n : ℝ) := by
      have : 4826809 ≤ n := by omega
      have hR : (4826809 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith [show (13 : ℝ) ^ (6 : ℕ) = 4826809 by norm_num]
    have h16 : (13 : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) h6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      exact h1
    have hmul : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]
      norm_num
    rw [le_div_iff₀ (by norm_num)]
    calc (n : ℝ) ^ (1 / 3 : ℝ) * 13
        ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_left h16 (by positivity)
      _ = Real.sqrt (n : ℝ) := hmul
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have h1 : Real.log 4 * Real.sqrt (n : ℝ) ≤ 1.387 * Real.sqrt (n : ℝ) :=
    mul_le_mul_of_nonneg_right hlog4 (Real.sqrt_nonneg _)
  have h2 : 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) ≤
      ((2 / 13 : ℝ) * Lhi) * Real.sqrt (n : ℝ) := by
    calc 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)
        ≤ 2 * (Real.sqrt (n : ℝ) / 13) * Lhi := by
          have ha : 2 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) / 13) := by linarith
          exact mul_le_mul ha hL hlog_nn (by positivity)
      _ = ((2 / 13 : ℝ) * Lhi) * Real.sqrt (n : ℝ) := by ring
  linarith

private lemma select_residue_6 (n : ℕ) (he : Even n) :
    ∃ a : ℕ, a < 6 ∧ Nat.Coprime a 6 ∧ ∀ k ≤ n, k % 6 = a → ∀ p : ℕ, p.Prime → p ∣ n - k → 5 ≤ p := by
  obtain ⟨m, rfl⟩ := he
  by_cases h4 : (m + m) % 6 = 4
  · refine ⟨5, by decide, by decide, fun k hkn hka p hp hd => ?_⟩
    by_contra! hlt
    have h2 : p = 2 ∨ p = 3 := by
      have := hp.two_le
      interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp (by decide)
    rcases h2 with rfl | rfl <;> omega
  · refine ⟨1, by decide, by decide, fun k hkn hka p hp hd => ?_⟩
    by_contra! hlt
    have h2 : p = 2 ∨ p = 3 := by
      have := hp.two_le
      interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp (by decide)
    rcases h2 with rfl | rfl <;> omega

private def pickRes30 (r : ℕ) : ℕ :=
  match r with
  | 0 => 1 | 2 => 1 | 4 => 11 | 6 => 7 | 8 => 1 | 10 => 11 | 12 => 11 | 14 => 1
  | 16 => 17 | 18 => 11 | 20 => 1 | 22 => 11 | 24 => 7 | 26 => 13 | 28 => 11
  | _ => 1

private lemma pickRes30_ok : ∀ r : Fin 30, r.val % 2 = 0 →
    pickRes30 r.val < 30 ∧
    Nat.Coprime (pickRes30 r.val) 30 ∧
    (r.val + 30 - pickRes30 r.val) % 2 ≠ 0 ∧
    (r.val + 30 - pickRes30 r.val) % 3 ≠ 0 ∧
    (r.val + 30 - pickRes30 r.val) % 5 ≠ 0 := by decide

private lemma select_residue_30 (n : ℕ) (he : Even n) :
    ∃ a : ℕ, a < 30 ∧ Nat.Coprime a 30 ∧ ∀ k ≤ n, k % 30 = a → ∀ p : ℕ, p.Prime → p ∣ n - k → 7 ≤ p := by
  let r : Fin 30 := ⟨n % 30, Nat.mod_lt _ (by decide)⟩
  have hr2 : r.val % 2 = 0 := by obtain ⟨m, rfl⟩ := he; dsimp [r]; omega
  obtain ⟨hlt30, hcop, h2, h3, h5⟩ := pickRes30_ok r hr2
  have hlt30' : pickRes30 (n % 30) < 30 := hlt30
  have h2' : (n % 30 + 30 - pickRes30 (n % 30)) % 2 ≠ 0 := h2
  have h3' : (n % 30 + 30 - pickRes30 (n % 30)) % 3 ≠ 0 := h3
  have h5' : (n % 30 + 30 - pickRes30 (n % 30)) % 5 ≠ 0 := h5
  refine ⟨pickRes30 (n % 30), hlt30', hcop, fun k hkn hka p hp hd => ?_⟩
  by_contra! hlt
  have hsmall : p = 2 ∨ p = 3 ∨ p = 5 := by
    have := hp.two_le
    interval_cases p <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd hp (by decide)
  have hmod30 : (n - k) % 30 = (n % 30 + 30 - pickRes30 (n % 30)) % 30 := by omega
  rcases hsmall with rfl | rfl | rfl
  · have : (n - k) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  · have : (n - k) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
  · have : (n - k) % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    omega

private lemma coprime_M_prime {z M q : ℕ} (hM : (z = 5 ∧ M = 6) ∨ (z = 7 ∧ M = 30))
    (hq : q.Prime) (hzq : z ≤ q) : Nat.Coprime M q := by
  rw [Nat.coprime_comm]
  exact hq.coprime_iff_not_dvd.mpr (fun hd => by
    rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := Nat.le_of_dvd (by decide) hd
      interval_cases q <;> first | omega | exact absurd hq (by decide)
    · have := Nat.le_of_dvd (by decide) hd
      interval_cases q <;> first | omega | exact absurd hq (by decide))

private lemma modEq_card_le (n d b : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 n).filter (fun k => Nat.ModEq d k b)).card ≤ n / d + 1 := by
  have hinj : ((Finset.Icc 1 n).filter (fun k => Nat.ModEq d k b)).card ≤
      (Finset.range (n / d + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun k => k / d)
    · intro k hk
      have hkn : k ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hkn))
    · intro x hx y hy hdiv
      have hmx : x % d = b % d := (Finset.mem_filter.mp hx).2
      have hmy : y % d = b % d := (Finset.mem_filter.mp hy).2
      have hx' := Nat.div_add_mod x d
      have hy' := Nat.div_add_mod y d
      change x / d = y / d at hdiv
      rw [← hx', ← hy', hdiv, hmx, hmy]
  simpa using hinj

private lemma sum_inv_sq_tail_le (Q2 y : ℕ) (hQ : 1 ≤ Q2) :
    ∑ q ∈ Finset.Ico (Q2 + 1) y, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / (Q2 : ℝ) := by
  have hQpos : (0 : ℝ) < (Q2 : ℝ) := by exact_mod_cast (show 0 < Q2 by omega)
  induction y with
  | zero => simp
  | succ m _ =>
    by_cases hm : Q2 + 1 ≤ m
    · have hstep : ∀ k : ℕ, Q2 + 1 ≤ k →
          ∑ q ∈ Finset.Ico (Q2 + 1) k, (1 : ℝ) / ((q : ℝ) ^ 2) ≤
            1 / (Q2 : ℝ) - 1 / ((k - 1 : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => omega
        | succ j ihj =>
          intro hj
          by_cases hjeq : j = Q2
          · subst hjeq; simp
          · have hj' : Q2 + 1 ≤ j := by omega
            rw [Nat.Ico_succ_right_eq_insert_Ico hj', Finset.sum_insert (by simp)]
            have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]; simp
            have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
            have hjm1 : (0 : ℝ) < (j : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
              linarith
            have hfrac : (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) := by
              rw [div_sub_div _ _ hjm1.ne' hjpos.ne', one_mul, mul_one,
                div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have hprev := ihj hj'
            rw [hj1] at hprev
            simp only [Nat.add_sub_cancel]
            linarith
      have hfull := hstep (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hfull
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have h0 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
      linarith
    · have hemp : Finset.Ico (Q2 + 1) (m + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hemp]; simp

private noncomputable def gmErrCoeff (Lhi Ld : ℝ) : ℝ :=
  Lhi ^ 2 / (8 * 3.14159) + Ld * Lhi / (2 * 3.14159) + (3 / 4 : ℝ) * Lhi + (1 / 2 : ℝ) * Ld

private lemma gm_ap_bound {n d a : ℕ} {Lhi Ld : ℝ}
    (hn : 100 ≤ n) (hd : 3 ≤ d) (ha : Nat.Coprime a d)
    (hLn : Real.log (n : ℝ) ≤ Lhi) (hLd : Real.log (d : ℝ) ≤ Ld) :
    |(∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.ModEq d k a),
        ArithmeticFunction.vonMangoldt k) - (n : ℝ) / (d.totient : ℝ)| ≤
      Real.sqrt (n : ℝ) * gmErrCoeff Lhi Ld := by
  have hgm := Conjectures.Goldbach.GmUnsmoothPsiAp LFunction_ne_zero_of_half_lt_re
    (n : ℝ) d a (by exact_mod_cast hn) hd ha
  rw [Nat.floor_natCast] at hgm
  refine hgm.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  unfold gmErrCoeff
  have hpi := pi_gt_314159
  have hLn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hLd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have hLhi_nn : 0 ≤ Lhi := hLn_nn.trans hLn
  have hLd_hi_nn : 0 ≤ Ld := hLd_nn.trans hLd
  have h1 : (Real.log (n : ℝ)) ^ 2 / (8 * Real.pi) ≤ Lhi ^ 2 / (8 * 3.14159) := by
    apply div_le_div₀ (by positivity) (sq_le_sq' (by linarith) hLn) (by positivity) (by linarith)
  have h2 : Real.log (d : ℝ) * Real.log (n : ℝ) / (2 * Real.pi) ≤ Ld * Lhi / (2 * 3.14159) := by
    apply div_le_div₀ (by positivity)
      (mul_le_mul hLd hLn hLn_nn hLd_hi_nn) (by positivity) (by linarith)
  linarith

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + (∑ x ∈ s₂, f x) := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

set_option maxHeartbeats 800000 in
private lemma weighted_sieve_interval
    {z M y Q2 nlo nhi n : ℕ} {Lhi LM LMy LMQ2 s1Cap s2Cap piCap sqLo : ℝ}
    (hM : (z = 5 ∧ M = 6) ∨ (z = 7 ∧ M = 30))
    (he : Even n) (hnlo : nlo ≤ n) (hnhi : n ≤ nhi)
    (hnlo_ge : 6436343 ≤ nlo) (hzy : z < y) (hQ : z ≤ Q2) (hzn : nhi ≤ z * y ^ 4)
    (hLhi : Real.log (nhi : ℝ) ≤ Lhi)
    (hLM : Real.log (M : ℝ) ≤ LM)
    (hLMy : Real.log ((M * y : ℕ) : ℝ) ≤ LMy)
    (hLMQ2 : Real.log ((M * Q2 ^ 2 : ℕ) : ℝ) ≤ LMQ2)
    (hsqLo_pos : 0 < sqLo) (hsqLo : sqLo ≤ Real.sqrt (nlo : ℝ))
    (hs1 : ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ s1Cap)
    (hs2 : ∑ q ∈ ((Finset.Ico z y).filter Nat.Prime).filter (fun q => q ≤ Q2),
        (1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) ≤ s2Cap)
    (hpi : (((Finset.Ico z y).filter Nat.Prime).card : ℝ) ≤ piCap)
    {q2CardCap : ℝ}
    (hq2c : ((((Finset.Ico z y).filter Nat.Prime).filter (fun q => q ≤ Q2)).card : ℝ) ≤ q2CardCap)
    (hnet : s1Cap + s2Cap +
      ((M.totient : ℝ) / sqLo) *
        (2 * gmErrCoeff Lhi LM + piCap * gmErrCoeff Lhi LMy + q2CardCap * gmErrCoeff Lhi LMQ2 +
         2 * (1.387 + (2 / 13 : ℝ) * Lhi) + 4 * Lhi / sqLo) +
      (if y ≤ Q2 then (0 : ℝ) else
        ((M.totient : ℝ) / (M : ℝ)) * Lhi / (Q2 : ℝ) +
        ((M.totient : ℝ) / (nlo : ℝ)) * Lhi * piCap) < 2) :
    ∃ p : ℕ, p.Prime ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 4 := by
  classical
  have hsel : ∃ a : ℕ, a < M ∧ Nat.Coprime a M ∧
      ∀ k ≤ n, k % M = a → ∀ p : ℕ, p.Prime → p ∣ n - k → z ≤ p := by
    rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact select_residue_6 n he
    · exact select_residue_30 n he
  obtain ⟨a, haLt, haCop, haRough⟩ := hsel
  have hM3 : 3 ≤ M := by rcases hM with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hMpos : 0 < M := by omega
  have hphiPos : (0 : ℝ) < (M.totient : ℝ) := by
    have : 0 < M.totient := Nat.totient_pos.mpr hMpos
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hLn : Real.log (n : ℝ) ≤ Lhi :=
    (Real.log_le_log hn_pos (by exact_mod_cast hnhi)).trans hLhi
  have hLhi_nn : 0 ≤ Lhi :=
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))).trans hLn
  have hsqn : sqLo ≤ Real.sqrt (n : ℝ) := hsqLo.trans (Real.sqrt_le_sqrt (by exact_mod_cast hnlo))
  set P : Finset ℕ := (Finset.Ico z y).filter Nat.Prime with hPdef
  set B : Finset ℕ := (Finset.Icc 1 n).filter
    (fun k => k % M = a ∧ k.Prime ∧ ¬ (k ∣ n) ∧ 2 ≤ n - k) with hBdef
  let W : ℕ → ℝ := fun s =>
    2 - ((P.filter (fun q => q ∣ s)).card : ℝ) - ((P.filter (fun q => q ^ 2 ∣ s)).card : ℝ)
  -- Step 1: It suffices to show 0 < ∑ p ∈ B, Λ(p) * W(n - p)
  suffices hpos : (0 : ℝ) < ∑ p ∈ B, ArithmeticFunction.vonMangoldt p * W (n - p) by
    have hex : ∃ p ∈ B, (0 : ℝ) < ArithmeticFunction.vonMangoldt p * W (n - p) := by
      by_contra! hle
      have : ∑ p ∈ B, ArithmeticFunction.vonMangoldt p * W (n - p) ≤ 0 :=
        Finset.sum_nonpos (fun p hp => hle p hp)
      linarith
    obtain ⟨p, hpB, hpPos⟩ := hex
    obtain ⟨hpIcc, hpm, hpp, _, hp2⟩ := Finset.mem_filter.mp hpB
    have hpn : p ≤ n := (Finset.mem_Icc.mp hpIcc).2
    have hlamPos : 0 ≤ ArithmeticFunction.vonMangoldt p := ArithmeticFunction.vonMangoldt_nonneg
    have hWpos : (0 : ℝ) < W (n - p) := by
      by_contra! hWle
      have := mul_nonpos_of_nonneg_of_nonpos hlamPos hWle
      linarith
    have hz2 : 2 ≤ z := by rcases hM with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hp_pos : 0 < p := hpp.pos
    refine ⟨p, hpp, hp2, weighted_cap_four hz2 hzy hp2 (by omega) (haRough p hpn hpm) (hnhi.trans hzn) hWpos⟩
  -- Step 2: Expand weighted sum
  have hcard_sum : ∀ (φ : ℕ → Prop) [DecidablePred φ],
      ((P.filter φ).card : ℝ) = ∑ q ∈ P, if φ q then (1 : ℝ) else 0 := by
    intro φ _
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp
  have hexpand : ∑ p ∈ B, ArithmeticFunction.vonMangoldt p * W (n - p) =
      2 * (∑ p ∈ B, ArithmeticFunction.vonMangoldt p)
      - (∑ q ∈ P, ∑ p ∈ B.filter (fun p => q ∣ n - p), ArithmeticFunction.vonMangoldt p)
      - (∑ q ∈ P, ∑ p ∈ B.filter (fun p => q ^ 2 ∣ n - p), ArithmeticFunction.vonMangoldt p) := by
    have h1 : ∀ p ∈ B, ArithmeticFunction.vonMangoldt p * W (n - p) =
        2 * ArithmeticFunction.vonMangoldt p
        - (∑ q ∈ P, if q ∣ n - p then ArithmeticFunction.vonMangoldt p else 0)
        - (∑ q ∈ P, if q ^ 2 ∣ n - p then ArithmeticFunction.vonMangoldt p else 0) := by
      intro p _
      dsimp only [W]
      rw [hcard_sum (fun q => q ∣ n - p), hcard_sum (fun q => q ^ 2 ∣ n - p),
        mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_ite, mul_one, mul_zero]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hswap1 : (∑ p ∈ B, ∑ q ∈ P, if q ∣ n - p then ArithmeticFunction.vonMangoldt p else 0) =
        ∑ q ∈ P, ∑ p ∈ B.filter (fun p => q ∣ n - p), ArithmeticFunction.vonMangoldt p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun q _ => (Finset.sum_filter ..).symm)
    have hswap2 : (∑ p ∈ B, ∑ q ∈ P, if q ^ 2 ∣ n - p then ArithmeticFunction.vonMangoldt p else 0) =
        ∑ q ∈ P, ∑ p ∈ B.filter (fun p => q ^ 2 ∣ n - p), ArithmeticFunction.vonMangoldt p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun q _ => (Finset.sum_filter ..).symm)
    rw [hswap1, hswap2]
  rw [hexpand]
  -- Step 3: Lower bound on ∑ p ∈ B, Λ(p)
  set Sa : Finset ℕ := (Finset.Icc 1 n).filter (fun k => Nat.ModEq M k a) with hSadef
  have hB_sub_Sa : B ⊆ Sa := by
    intro k hk
    obtain ⟨hkIcc, hkm, _⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hkIcc, ?_⟩
    change k % M = a % M
    rw [Nat.mod_eq_of_lt haLt]
    exact hkm
  have hSa_lo : (n : ℝ) / (M.totient : ℝ) - Real.sqrt (n : ℝ) * gmErrCoeff Lhi LM ≤
      ∑ k ∈ Sa, ArithmeticFunction.vonMangoldt k := by
    have hgm := gm_ap_bound (show 100 ≤ n by omega) hM3 haCop hLn hLM
    linarith [(abs_le.mp hgm).1]
  have hdiff_B : (∑ k ∈ Sa, ArithmeticFunction.vonMangoldt k) -
      (∑ p ∈ B, ArithmeticFunction.vonMangoldt p) ≤
      (1.387 + (2 / 13 : ℝ) * Lhi) * Real.sqrt (n : ℝ) + 2 * Lhi := by
    have hsdiff : (∑ k ∈ Sa, ArithmeticFunction.vonMangoldt k) -
        (∑ p ∈ B, ArithmeticFunction.vonMangoldt p) =
        ∑ k ∈ Sa \ B, ArithmeticFunction.vonMangoldt k := by
      linarith [Finset.sum_sdiff hB_sub_Sa (f := fun k => ArithmeticFunction.vonMangoldt k)]
    rw [hsdiff]
    have hsub_sdiff : Sa \ B ⊆
        (((Finset.Icc 1 n).filter (fun k => ¬ k.Prime)) ∪
         ((Finset.Icc 1 n).filter (fun k => k.Prime ∧ k ∣ n))) ∪
        {n - 1} := by
      intro k hk
      obtain ⟨hkSa, hknB⟩ := Finset.mem_sdiff.mp hk
      obtain ⟨hkIcc, hkm⟩ := Finset.mem_filter.mp hkSa
      have hkm' : k % M = a := by
        change k % M = a % M at hkm
        rwa [Nat.mod_eq_of_lt haLt] at hkm
      have hk_le : k ≤ n := (Finset.mem_Icc.mp hkIcc).2
      by_cases hkp : k.Prime
      · by_cases hkd : k ∣ n
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkIcc, hkp, hkd⟩))
        · have h2 : ¬ (2 ≤ n - k) := by
            intro h2
            exact hknB (Finset.mem_filter.mpr ⟨hkIcc, hkm', hkp, hkd, h2⟩)
          have hne_n : k ≠ n := by
            intro hkn; subst hkn; exact hkd (dvd_refl _)
          have hkeq : k = n - 1 := by omega
          exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hkeq)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkIcc, hkp⟩))
    have hsum1 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k ≤
        (1.387 + (2 / 13 : ℝ) * Lhi) * Real.sqrt (n : ℝ) := by
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) Nat.Prime
        (fun k => ArithmeticFunction.vonMangoldt k)
      have hth : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, ArithmeticFunction.vonMangoldt p =
          ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) :=
        Finset.sum_congr rfl (fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2)
      have hbnd := psi_sub_theta_bound (show 6436343 ≤ n by omega) hLn
      linarith
    have hsum2 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k.Prime ∧ k ∣ n), ArithmeticFunction.vonMangoldt k ≤
        Lhi := by
      calc ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k.Prime ∧ k ∣ n), ArithmeticFunction.vonMangoldt k
          = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k.Prime ∧ k ∣ n), Real.log (k : ℝ) :=
            Finset.sum_congr rfl (fun k hk =>
              ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hk).2.1)
        _ ≤ Real.log (n : ℝ) := sum_log_prime_dvd_le n (by omega)
        _ ≤ Lhi := hLn
    have hsum3 : ∑ k ∈ ({n - 1} : Finset ℕ), ArithmeticFunction.vonMangoldt k ≤ Lhi := by
      rw [Finset.sum_singleton]
      exact (ArithmeticFunction.vonMangoldt_le_log).trans
        ((Real.log_le_log (by exact_mod_cast (show 0 < n - 1 by omega))
          (by exact_mod_cast (show n - 1 ≤ n by omega))).trans hLn)
    calc ∑ k ∈ Sa \ B, ArithmeticFunction.vonMangoldt k
        ≤ ∑ k ∈ (((Finset.Icc 1 n).filter (fun k => ¬ k.Prime)) ∪
            ((Finset.Icc 1 n).filter (fun k => k.Prime ∧ k ∣ n))) ∪ {n - 1},
            ArithmeticFunction.vonMangoldt k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_sdiff (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ (∑ k ∈ ((Finset.Icc 1 n).filter (fun k => ¬ k.Prime)) ∪
            ((Finset.Icc 1 n).filter (fun k => k.Prime ∧ k ∣ n)),
            ArithmeticFunction.vonMangoldt k) +
          ∑ k ∈ ({n - 1} : Finset ℕ), ArithmeticFunction.vonMangoldt k :=
          sum_union_le_of_nonneg (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ (∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k) +
          (∑ k ∈ (Finset.Icc 1 n).filter (fun k => k.Prime ∧ k ∣ n), ArithmeticFunction.vonMangoldt k) +
          ∑ k ∈ ({n - 1} : Finset ℕ), ArithmeticFunction.vonMangoldt k := by
          linarith [sum_union_le_of_nonneg (s₁ := (Finset.Icc 1 n).filter (fun k => ¬ k.Prime))
            (s₂ := (Finset.Icc 1 n).filter (fun k => k.Prime ∧ k ∣ n))
            (f := fun k => ArithmeticFunction.vonMangoldt k)
            (fun _ => ArithmeticFunction.vonMangoldt_nonneg)]
      _ ≤ (1.387 + (2 / 13 : ℝ) * Lhi) * Real.sqrt (n : ℝ) + 2 * Lhi := by linarith
  have hB_lo : (n : ℝ) / (M.totient : ℝ) - Real.sqrt (n : ℝ) * gmErrCoeff Lhi LM -
      (1.387 + (2 / 13 : ℝ) * Lhi) * Real.sqrt (n : ℝ) - 2 * Lhi ≤
      ∑ p ∈ B, ArithmeticFunction.vonMangoldt p := by linarith
  -- Step 4: Upper bound on ∑_{q ∈ P} ∑_{p ∈ B, q ∣ n - p} Λ(p)
  have hq1_each : ∀ q ∈ P,
      ∑ p ∈ B.filter (fun p => q ∣ n - p), ArithmeticFunction.vonMangoldt p ≤
        ((n : ℝ) / (M.totient : ℝ)) * ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) +
        Real.sqrt (n : ℝ) * gmErrCoeff Lhi LMy := by
    intro q hqP
    obtain ⟨hqIco, hqp⟩ := Finset.mem_filter.mp hqP
    obtain ⟨hzq, hqy⟩ := Finset.mem_Ico.mp hqIco
    by_cases hqn : q ∣ n
    · have hemp : B.filter (fun p => q ∣ n - p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hpB hqdvd
        obtain ⟨hpIcc, _, hpp, hpnd, _⟩ := Finset.mem_filter.mp hpB
        have hpn : p ≤ n := (Finset.mem_Icc.mp hpIcc).2
        have hqp_dvd : q ∣ p := (Nat.dvd_sub_iff_right hpn hqn).mp hqdvd
        have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hpp).mp hqp_dvd
        exact hpnd (hqeq ▸ hqn)
      rw [hemp, Finset.sum_empty]
      have hgm_nn : 0 ≤ gmErrCoeff Lhi LMy := by
        unfold gmErrCoeff
        have hLMy_nn : 0 ≤ LMy :=
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M * y by nlinarith))).trans hLMy
        positivity
      positivity
    · have hcopMq : Nat.Coprime M q := coprime_M_prime hM hqp hzq
      have hcopnq : Nat.Coprime n q := (hqp.coprime_iff_not_dvd.mpr hqn).symm
      let b : ℕ := (Nat.chineseRemainder hcopMq a n).1
      have hbM : Nat.ModEq M b a := (Nat.chineseRemainder hcopMq a n).2.1
      have hbq : Nat.ModEq q b n := (Nat.chineseRemainder hcopMq a n).2.2
      have hbcop : Nat.Coprime b (M * q) := by
        refine Nat.Coprime.mul_right ?_ ?_
        · exact (Nat.ModEq.gcd_eq hbM).trans haCop
        · exact (Nat.ModEq.gcd_eq hbq).trans hcopnq
      have hsub : B.filter (fun p => q ∣ n - p) ⊆
          (Finset.Icc 1 n).filter (fun k => Nat.ModEq (M * q) k b) := by
        intro p hp
        obtain ⟨hpB, hqdvd⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpIcc, hpm, _, _, _⟩ := Finset.mem_filter.mp hpB
        have hpn : p ≤ n := (Finset.mem_Icc.mp hpIcc).2
        refine Finset.mem_filter.mpr ⟨hpIcc, ?_⟩
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hcopMq]
        refine ⟨?_, ?_⟩
        · have h1 : Nat.ModEq M p a := by
            change p % M = a % M
            rw [Nat.mod_eq_of_lt haLt]; exact hpm
          exact h1.trans hbM.symm
        · have h2 : Nat.ModEq q p n := (Nat.modEq_iff_dvd' hpn).mpr hqdvd
          exact h2.trans hbq.symm
      have hLd : Real.log ((M * q : ℕ) : ℝ) ≤ LMy :=
        (Real.log_le_log (by exact_mod_cast (show 0 < M * q by nlinarith [hqp.pos]))
          (by exact_mod_cast (Nat.mul_le_mul_left M hqy.le))).trans hLMy
      have hgm := gm_ap_bound (show 100 ≤ n by omega) (by nlinarith [hqp.two_le]) hbcop hLn hLd
      have htot : ((M * q).totient : ℝ) = (M.totient : ℝ) * ((q - 1 : ℕ) : ℝ) := by
        rw [Nat.totient_mul hcopMq, Nat.totient_prime hqp]
        push_cast; rfl
      have hle1 : ∑ p ∈ B.filter (fun p => q ∣ n - p), ArithmeticFunction.vonMangoldt p ≤
          ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.ModEq (M * q) k b),
            ArithmeticFunction.vonMangoldt k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      have hle2 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.ModEq (M * q) k b),
          ArithmeticFunction.vonMangoldt k ≤
          (n : ℝ) / ((M * q).totient : ℝ) + Real.sqrt (n : ℝ) * gmErrCoeff Lhi LMy := by
        linarith [(abs_le.mp hgm).2]
      rw [htot, show (n : ℝ) / ((M.totient : ℝ) * ((q - 1 : ℕ) : ℝ)) =
        ((n : ℝ) / (M.totient : ℝ)) * ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) by ring] at hle2
      exact hle1.trans hle2
  have hq1_sum : ∑ q ∈ P, ∑ p ∈ B.filter (fun p => q ∣ n - p), ArithmeticFunction.vonMangoldt p ≤
      ((n : ℝ) / (M.totient : ℝ)) * s1Cap + piCap * (Real.sqrt (n : ℝ) * gmErrCoeff Lhi LMy) := by
    calc ∑ q ∈ P, ∑ p ∈ B.filter (fun p => q ∣ n - p), ArithmeticFunction.vonMangoldt p
        ≤ ∑ q ∈ P, (((n : ℝ) / (M.totient : ℝ)) * ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) +
            Real.sqrt (n : ℝ) * gmErrCoeff Lhi LMy) := Finset.sum_le_sum hq1_each
      _ = ((n : ℝ) / (M.totient : ℝ)) * (∑ q ∈ P, (1 : ℝ) / ((q - 1 : ℕ) : ℝ)) +
          (P.card : ℝ) * (Real.sqrt (n : ℝ) * gmErrCoeff Lhi LMy) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) / (M.totient : ℝ)) * s1Cap + piCap * (Real.sqrt (n : ℝ) * gmErrCoeff Lhi LMy) := by
          have hgm_nn : 0 ≤ Real.sqrt (n : ℝ) * gmErrCoeff Lhi LMy := by
            apply mul_nonneg (Real.sqrt_nonneg _)
            unfold gmErrCoeff
            have hLMy_nn : 0 ≤ LMy :=
              (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M * y by nlinarith))).trans hLMy
            positivity
          have h1 := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ (n : ℝ) / (M.totient : ℝ))
          have h2 := mul_le_mul_of_nonneg_right hpi hgm_nn
          linarith
  -- Step 5: Upper bound on ∑_{q ∈ P} ∑_{p ∈ B, q^2 ∣ n - p} Λ(p)
  set P1 : Finset ℕ := P.filter (fun q => q ≤ Q2) with hP1def
  set P2 : Finset ℕ := P.filter (fun q => ¬ q ≤ Q2) with hP2def
  have hP_split : ∑ q ∈ P, ∑ p ∈ B.filter (fun p => q ^ 2 ∣ n - p), ArithmeticFunction.vonMangoldt p =
      (∑ q ∈ P1, ∑ p ∈ B.filter (fun p => q ^ 2 ∣ n - p), ArithmeticFunction.vonMangoldt p) +
      (∑ q ∈ P2, ∑ p ∈ B.filter (fun p => q ^ 2 ∣ n - p), ArithmeticFunction.vonMangoldt p) :=
    (Finset.sum_filter_add_sum_filter_not P (fun q => q ≤ Q2) _).symm
  have hq2_grh_each : ∀ q ∈ P1,
      ∑ p ∈ B.filter (fun p => q ^ 2 ∣ n - p), ArithmeticFunction.vonMangoldt p ≤
        ((n : ℝ) / (M.totient : ℝ)) * ((1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ))) +
        Real.sqrt (n : ℝ) * gmErrCoeff Lhi LMQ2 := by
    intro q hqP1
    obtain ⟨hqP, hqQ2⟩ := Finset.mem_filter.mp hqP1
    obtain ⟨hqIco, hqp⟩ := Finset.mem_filter.mp hqP
    obtain ⟨hzq, _⟩ := Finset.mem_Ico.mp hqIco
    by_cases hqn : q ∣ n
    · have hemp : B.filter (fun p => q ^ 2 ∣ n - p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hpB hq2dvd
        obtain ⟨hpIcc, _, hpp, hpnd, _⟩ := Finset.mem_filter.mp hpB
        have hpn : p ≤ n := (Finset.mem_Icc.mp hpIcc).2
        have hqdvd : q ∣ n - p := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2dvd
        have hqp_dvd : q ∣ p := (Nat.dvd_sub_iff_right hpn hqn).mp hqdvd
        have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hpp).mp hqp_dvd
        exact hpnd (hqeq ▸ hqn)
      rw [hemp, Finset.sum_empty]
      have hgm_nn : 0 ≤ gmErrCoeff Lhi LMQ2 := by
        unfold gmErrCoeff
        have hLMQ2_nn : 0 ≤ LMQ2 :=
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M * Q2 ^ 2 by nlinarith [hqp.pos]))).trans hLMQ2
        positivity
      positivity
    · have hcopMq2 : Nat.Coprime M (q ^ 2) := (coprime_M_prime hM hqp hzq).pow_right 2
      have hcopnq2 : Nat.Coprime n (q ^ 2) := ((hqp.coprime_iff_not_dvd.mpr hqn).symm).pow_right 2
      let b : ℕ := (Nat.chineseRemainder hcopMq2 a n).1
      have hbM : Nat.ModEq M b a := (Nat.chineseRemainder hcopMq2 a n).2.1
      have hbq2 : Nat.ModEq (q ^ 2) b n := (Nat.chineseRemainder hcopMq2 a n).2.2
      have hbcop : Nat.Coprime b (M * q ^ 2) :=
        Nat.Coprime.mul_right ((Nat.ModEq.gcd_eq hbM).trans haCop) ((Nat.ModEq.gcd_eq hbq2).trans hcopnq2)
      have hsub : B.filter (fun p => q ^ 2 ∣ n - p) ⊆
          (Finset.Icc 1 n).filter (fun k => Nat.ModEq (M * q ^ 2) k b) := by
        intro p hp
        obtain ⟨hpB, hq2dvd⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpIcc, hpm, _, _, _⟩ := Finset.mem_filter.mp hpB
        have hpn : p ≤ n := (Finset.mem_Icc.mp hpIcc).2
        refine Finset.mem_filter.mpr ⟨hpIcc, ?_⟩
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hcopMq2]
        refine ⟨?_, ?_⟩
        · have h1 : Nat.ModEq M p a := by
            change p % M = a % M
            rw [Nat.mod_eq_of_lt haLt]; exact hpm
          exact h1.trans hbM.symm
        · exact ((Nat.modEq_iff_dvd' hpn).mpr hq2dvd).trans hbq2.symm
      have hLd : Real.log ((M * q ^ 2 : ℕ) : ℝ) ≤ LMQ2 :=
        (Real.log_le_log (by exact_mod_cast (show 0 < M * q ^ 2 by nlinarith [hqp.pos]))
          (by exact_mod_cast (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hqQ2 2)))).trans hLMQ2
      have hgm := gm_ap_bound (show 100 ≤ n by omega) (by nlinarith [hqp.two_le]) hbcop hLn hLd
      have htot : ((M * q ^ 2).totient : ℝ) = (M.totient : ℝ) * ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) := by
        rw [Nat.totient_mul hcopMq2, Nat.totient_prime_pow hqp (by decide : 0 < 2)]
        rw [show 2 - 1 = 1 by decide, pow_one]
        push_cast; ring
      have hle1 : ∑ p ∈ B.filter (fun p => q ^ 2 ∣ n - p), ArithmeticFunction.vonMangoldt p ≤
          ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.ModEq (M * q ^ 2) k b),
            ArithmeticFunction.vonMangoldt k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      have hle2 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.ModEq (M * q ^ 2) k b),
          ArithmeticFunction.vonMangoldt k ≤
          (n : ℝ) / ((M * q ^ 2).totient : ℝ) + Real.sqrt (n : ℝ) * gmErrCoeff Lhi LMQ2 := by
        linarith [(abs_le.mp hgm).2]
      rw [htot, show (n : ℝ) / ((M.totient : ℝ) * ((q : ℝ) * ((q - 1 : ℕ) : ℝ))) =
        ((n : ℝ) / (M.totient : ℝ)) * ((1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ))) by ring] at hle2
      exact hle1.trans hle2
  have hq2_grh_sum : ∑ q ∈ P1, ∑ p ∈ B.filter (fun p => q ^ 2 ∣ n - p), ArithmeticFunction.vonMangoldt p ≤
      ((n : ℝ) / (M.totient : ℝ)) * s2Cap + q2CardCap * (Real.sqrt (n : ℝ) * gmErrCoeff Lhi LMQ2) := by
    calc ∑ q ∈ P1, ∑ p ∈ B.filter (fun p => q ^ 2 ∣ n - p), ArithmeticFunction.vonMangoldt p
        ≤ ∑ q ∈ P1, (((n : ℝ) / (M.totient : ℝ)) * ((1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ))) +
            Real.sqrt (n : ℝ) * gmErrCoeff Lhi LMQ2) := Finset.sum_le_sum hq2_grh_each
      _ = ((n : ℝ) / (M.totient : ℝ)) * (∑ q ∈ P1, (1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ))) +
          (P1.card : ℝ) * (Real.sqrt (n : ℝ) * gmErrCoeff Lhi LMQ2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) / (M.totient : ℝ)) * s2Cap + q2CardCap * (Real.sqrt (n : ℝ) * gmErrCoeff Lhi LMQ2) := by
          have hgm_nn : 0 ≤ Real.sqrt (n : ℝ) * gmErrCoeff Lhi LMQ2 := by
            apply mul_nonneg (Real.sqrt_nonneg _)
            unfold gmErrCoeff
            have hQ1 : 1 ≤ Q2 := by rcases hM with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
            have hLMQ2_nn : 0 ≤ LMQ2 :=
              (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M * Q2 ^ 2 by nlinarith))).trans hLMQ2
            positivity
          have h1 := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ (n : ℝ) / (M.totient : ℝ))
          have h2 := mul_le_mul_of_nonneg_right hq2c hgm_nn
          linarith
  have hq2_triv_sum : ∑ q ∈ P2, ∑ p ∈ B.filter (fun p => q ^ 2 ∣ n - p), ArithmeticFunction.vonMangoldt p ≤
      ((n : ℝ) / (M.totient : ℝ)) *
        (if y ≤ Q2 then (0 : ℝ) else
          ((M.totient : ℝ) / (M : ℝ)) * Lhi / (Q2 : ℝ) +
          ((M.totient : ℝ) / (nlo : ℝ)) * Lhi * piCap) := by
    by_cases hyQ : y ≤ Q2
    · rw [if_pos hyQ, mul_zero]
      have hemp : P2 = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hqP
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hqP).1).2
        omega
      rw [hemp, Finset.sum_empty]
    · rw [if_neg hyQ]
      have hq2_each : ∀ q ∈ P2,
          ∑ p ∈ B.filter (fun p => q ^ 2 ∣ n - p), ArithmeticFunction.vonMangoldt p ≤
            Lhi * ((n : ℝ) / ((M : ℝ) * (q : ℝ) ^ 2) + 1) := by
        intro q hqP2
        obtain ⟨hqP, _⟩ := Finset.mem_filter.mp hqP2
        obtain ⟨hqIco, hqp⟩ := Finset.mem_filter.mp hqP
        obtain ⟨hzq, _⟩ := Finset.mem_Ico.mp hqIco
        have hcopMq2 : Nat.Coprime M (q ^ 2) := (coprime_M_prime hM hqp hzq).pow_right 2
        let b : ℕ := (Nat.chineseRemainder hcopMq2 a n).1
        have hbM : Nat.ModEq M b a := (Nat.chineseRemainder hcopMq2 a n).2.1
        have hbq2 : Nat.ModEq (q ^ 2) b n := (Nat.chineseRemainder hcopMq2 a n).2.2
        have hsub : B.filter (fun p => q ^ 2 ∣ n - p) ⊆
            (Finset.Icc 1 n).filter (fun k => Nat.ModEq (M * q ^ 2) k b) := by
          intro p hp
          obtain ⟨hpB, hq2dvd⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpIcc, hpm, _, _, _⟩ := Finset.mem_filter.mp hpB
          have hpn : p ≤ n := (Finset.mem_Icc.mp hpIcc).2
          refine Finset.mem_filter.mpr ⟨hpIcc, ?_⟩
          rw [← Nat.modEq_and_modEq_iff_modEq_mul hcopMq2]
          refine ⟨?_, ?_⟩
          · have h1 : Nat.ModEq M p a := by
              change p % M = a % M
              rw [Nat.mod_eq_of_lt haLt]; exact hpm
            exact h1.trans hbM.symm
          · exact ((Nat.modEq_iff_dvd' hpn).mpr hq2dvd).trans hbq2.symm
        have hcard := modEq_card_le n (M * q ^ 2) b (by nlinarith [hqp.pos])
        have hle_each : ∀ p ∈ B.filter (fun p => q ^ 2 ∣ n - p),
            ArithmeticFunction.vonMangoldt p ≤ Lhi := by
          intro p hp
          have hpIcc := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hpIcc).1
          have hpn : p ≤ n := (Finset.mem_Icc.mp hpIcc).2
          exact (ArithmeticFunction.vonMangoldt_le_log).trans
            ((Real.log_le_log (by exact_mod_cast (show 0 < p by omega))
              (by exact_mod_cast hpn)).trans hLn)
        calc ∑ p ∈ B.filter (fun p => q ^ 2 ∣ n - p), ArithmeticFunction.vonMangoldt p
            ≤ ∑ _p ∈ B.filter (fun p => q ^ 2 ∣ n - p), Lhi := Finset.sum_le_sum hle_each
          _ = ((B.filter (fun p => q ^ 2 ∣ n - p)).card : ℝ) * Lhi := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((Finset.Icc 1 n).filter (fun k => Nat.ModEq (M * q ^ 2) k b)).card : ℝ) * Lhi :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hLhi_nn
          _ ≤ ((n / (M * q ^ 2) + 1 : ℕ) : ℝ) * Lhi :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hLhi_nn
          _ ≤ ((n : ℝ) / ((M : ℝ) * (q : ℝ) ^ 2) + 1) * Lhi := by
              apply mul_le_mul_of_nonneg_right _ hLhi_nn
              push_cast
              have hd := Nat.cast_div_le (α := ℝ) (m := n) (n := M * q ^ 2)
              push_cast at hd
              linarith
          _ = Lhi * ((n : ℝ) / ((M : ℝ) * (q : ℝ) ^ 2) + 1) := by ring
      have hP2_sub_Ico : P2 ⊆ Finset.Ico (Q2 + 1) y := by
        intro q hq
        obtain ⟨hqP, hqgt⟩ := Finset.mem_filter.mp hq
        have hqIco := (Finset.mem_filter.mp hqP).1
        obtain ⟨_, hqy⟩ := Finset.mem_Ico.mp hqIco
        exact Finset.mem_Ico.mpr ⟨by omega, hqy⟩
      have hP2_card : (P2.card : ℝ) ≤ piCap :=
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset ..) : (P2.card : ℝ) ≤ (P.card : ℝ)).trans hpi
      have htail := (Finset.sum_le_sum_of_subset_of_nonneg hP2_sub_Ico
        (fun _ _ _ => by positivity)).trans (sum_inv_sq_tail_le Q2 y (by omega))
      calc ∑ q ∈ P2, ∑ p ∈ B.filter (fun p => q ^ 2 ∣ n - p), ArithmeticFunction.vonMangoldt p
          ≤ ∑ q ∈ P2, Lhi * ((n : ℝ) / ((M : ℝ) * (q : ℝ) ^ 2) + 1) := Finset.sum_le_sum hq2_each
        _ = Lhi * ((n : ℝ) / (M : ℝ)) * (∑ q ∈ P2, (1 : ℝ) / ((q : ℝ) ^ 2)) +
            Lhi * (P2.card : ℝ) := by
            have hrewrite : ∀ q ∈ P2, Lhi * ((n : ℝ) / ((M : ℝ) * (q : ℝ) ^ 2) + 1) =
                Lhi * ((n : ℝ) / (M : ℝ)) * ((1 : ℝ) / ((q : ℝ) ^ 2)) + Lhi := by
              intro q _; ring
            rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul, mul_comm (P2.card : ℝ) Lhi]
        _ ≤ Lhi * ((n : ℝ) / (M : ℝ)) * (1 / (Q2 : ℝ)) + Lhi * piCap := by
            have h1 := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ Lhi * ((n : ℝ) / (M : ℝ)))
            have h2 := mul_le_mul_of_nonneg_left hP2_card hLhi_nn
            linarith
        _ ≤ ((n : ℝ) / (M.totient : ℝ)) *
              (((M.totient : ℝ) / (M : ℝ)) * Lhi / (Q2 : ℝ) +
               ((M.totient : ℝ) / (nlo : ℝ)) * Lhi * piCap) := by
            have hn_ge_nlo : (nlo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnlo
            have hnlo_pos : (0 : ℝ) < (nlo : ℝ) := by exact_mod_cast (show 0 < nlo by omega)
            have hterm1 : Lhi * ((n : ℝ) / (M : ℝ)) * (1 / (Q2 : ℝ)) =
                ((n : ℝ) / (M.totient : ℝ)) * (((M.totient : ℝ) / (M : ℝ)) * Lhi / (Q2 : ℝ)) := by
              field_simp [hphiPos.ne']
            have hterm2 : Lhi * piCap ≤
                ((n : ℝ) / (M.totient : ℝ)) * (((M.totient : ℝ) / (nlo : ℝ)) * Lhi * piCap) := by
              have hpi_nn : 0 ≤ piCap := (Nat.cast_nonneg _).trans hpi
              have hratio : (1 : ℝ) ≤ (n : ℝ) / (nlo : ℝ) := (one_le_div hnlo_pos).mpr hn_ge_nlo
              have heq : ((n : ℝ) / (M.totient : ℝ)) * (((M.totient : ℝ) / (nlo : ℝ)) * Lhi * piCap) =
                  ((n : ℝ) / (nlo : ℝ)) * (Lhi * piCap) := by field_simp [hphiPos.ne']
              rw [heq]
              exact le_mul_of_one_le_left (mul_nonneg hLhi_nn hpi_nn) hratio
            rw [mul_add]
            linarith only [hterm1, hterm2]
  -- Step 6: Combine all bounds and conclude positivity!
  have hmain_pos : (0 : ℝ) < (n : ℝ) / (M.totient : ℝ) := by positivity
  have hsq_div : Real.sqrt (n : ℝ) / ((n : ℝ) / (M.totient : ℝ)) ≤ (M.totient : ℝ) / sqLo := by
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have heq : Real.sqrt (n : ℝ) / ((n : ℝ) / (M.totient : ℝ)) = (M.totient : ℝ) / Real.sqrt (n : ℝ) := by
      rw [div_div_eq_mul_div, div_eq_div_iff hn_pos.ne' hsq_pos.ne']
      calc Real.sqrt (n : ℝ) * (M.totient : ℝ) * Real.sqrt (n : ℝ)
          = (M.totient : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = (M.totient : ℝ) * (n : ℝ) := by rw [hsq_sq]
    rw [heq]
    exact div_le_div_of_nonneg_left hphiPos.le hsqLo_pos hsqn
  have hinv_n : (1 : ℝ) / ((n : ℝ) / (M.totient : ℝ)) ≤ ((M.totient : ℝ) / sqLo) * (1 / sqLo) := by
    have hsq_sq : sqLo * sqLo ≤ (n : ℝ) := by
      calc sqLo * sqLo ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul hsqn hsqn hsqLo_pos.le (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    rw [one_div_div]
    calc (M.totient : ℝ) / (n : ℝ) ≤ (M.totient : ℝ) / (sqLo * sqLo) :=
          div_le_div_of_nonneg_left hphiPos.le (by positivity) hsq_sq
      _ = ((M.totient : ℝ) / sqLo) * (1 / sqLo) := by ring
  have hC_nn : 0 ≤ 2 * gmErrCoeff Lhi LM + piCap * gmErrCoeff Lhi LMy +
      q2CardCap * gmErrCoeff Lhi LMQ2 + 2 * (1.387 + (2 / 13 : ℝ) * Lhi) := by
    have h1 : 0 ≤ gmErrCoeff Lhi LM := by
      unfold gmErrCoeff
      have : 0 ≤ LM := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))).trans hLM
      positivity
    have h2 : 0 ≤ gmErrCoeff Lhi LMy := by
      unfold gmErrCoeff
      have : 0 ≤ LMy := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M * y by nlinarith))).trans hLMy
      positivity
    have h3 : 0 ≤ gmErrCoeff Lhi LMQ2 := by
      unfold gmErrCoeff
      have hQ1 : 1 ≤ Q2 := by rcases hM with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have : 0 ≤ LMQ2 := (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M * Q2 ^ 2 by nlinarith))).trans hLMQ2
      positivity
    have hpi_nn : 0 ≤ piCap := (Nat.cast_nonneg _).trans hpi
    have hq2_nn : 0 ≤ q2CardCap := (Nat.cast_nonneg _).trans hq2c
    positivity
  have htot_err : Real.sqrt (n : ℝ) * (2 * gmErrCoeff Lhi LM + piCap * gmErrCoeff Lhi LMy +
      q2CardCap * gmErrCoeff Lhi LMQ2 + 2 * (1.387 + (2 / 13 : ℝ) * Lhi)) + 4 * Lhi ≤
      ((n : ℝ) / (M.totient : ℝ)) * (((M.totient : ℝ) / sqLo) *
        (2 * gmErrCoeff Lhi LM + piCap * gmErrCoeff Lhi LMy + q2CardCap * gmErrCoeff Lhi LMQ2 +
         2 * (1.387 + (2 / 13 : ℝ) * Lhi) + 4 * Lhi / sqLo)) := by
    have ha : Real.sqrt (n : ℝ) ≤ ((n : ℝ) / (M.totient : ℝ)) * ((M.totient : ℝ) / sqLo) :=
      (div_le_iff₀ hmain_pos).mp hsq_div |>.trans_eq (mul_comm _ _)
    have hb : (1 : ℝ) ≤ ((n : ℝ) / (M.totient : ℝ)) * (((M.totient : ℝ) / sqLo) * (1 / sqLo)) :=
      (div_le_iff₀ hmain_pos).mp hinv_n |>.trans_eq (mul_comm _ _)
    have hA := mul_le_mul_of_nonneg_right ha hC_nn
    have hB := mul_le_mul_of_nonneg_right hb (show 0 ≤ 4 * Lhi by linarith only [hLhi_nn])
    have hrhs : ((n : ℝ) / (M.totient : ℝ)) * ((M.totient : ℝ) / sqLo) *
        (2 * gmErrCoeff Lhi LM + piCap * gmErrCoeff Lhi LMy + q2CardCap * gmErrCoeff Lhi LMQ2 +
         2 * (1.387 + (2 / 13 : ℝ) * Lhi)) +
        ((n : ℝ) / (M.totient : ℝ)) * (((M.totient : ℝ) / sqLo) * (1 / sqLo)) * (4 * Lhi) =
        ((n : ℝ) / (M.totient : ℝ)) * (((M.totient : ℝ) / sqLo) *
        (2 * gmErrCoeff Lhi LM + piCap * gmErrCoeff Lhi LMy + q2CardCap * gmErrCoeff Lhi LMQ2 +
         2 * (1.387 + (2 / 13 : ℝ) * Lhi) + 4 * Lhi / sqLo)) := by ring
    linarith only [hA, hB, hrhs]
  have hcomb : ((n : ℝ) / (M.totient : ℝ)) * (2 - (s1Cap + s2Cap +
      ((M.totient : ℝ) / sqLo) *
        (2 * gmErrCoeff Lhi LM + piCap * gmErrCoeff Lhi LMy + q2CardCap * gmErrCoeff Lhi LMQ2 +
         2 * (1.387 + (2 / 13 : ℝ) * Lhi) + 4 * Lhi / sqLo) +
      (if y ≤ Q2 then (0 : ℝ) else
        ((M.totient : ℝ) / (M : ℝ)) * Lhi / (Q2 : ℝ) +
        ((M.totient : ℝ) / (nlo : ℝ)) * Lhi * piCap))) ≤
      2 * (∑ p ∈ B, ArithmeticFunction.vonMangoldt p)
      - (∑ q ∈ P, ∑ p ∈ B.filter (fun p => q ∣ n - p), ArithmeticFunction.vonMangoldt p)
      - (∑ q ∈ P, ∑ p ∈ B.filter (fun p => q ^ 2 ∣ n - p), ArithmeticFunction.vonMangoldt p) := by
    rw [hP_split]
    linarith only [hB_lo, hq1_sum, hq2_grh_sum, hq2_triv_sum, htot_err]
  have hpos_lhs : (0 : ℝ) < ((n : ℝ) / (M.totient : ℝ)) * (2 - (s1Cap + s2Cap +
      ((M.totient : ℝ) / sqLo) *
        (2 * gmErrCoeff Lhi LM + piCap * gmErrCoeff Lhi LMy + q2CardCap * gmErrCoeff Lhi LMQ2 +
         2 * (1.387 + (2 / 13 : ℝ) * Lhi) + 4 * Lhi / sqLo) +
      (if y ≤ Q2 then (0 : ℝ) else
        ((M.totient : ℝ) / (M : ℝ)) * Lhi / (Q2 : ℝ) +
        ((M.totient : ℝ) / (nlo : ℝ)) * Lhi * piCap))) :=
    mul_pos hmain_pos (by linarith only [hnet])
  linarith only [hcomb, hpos_lhs]

/-! ### Part 5: Prime sum upper bounds (fast `isRough31` kernel check + discrete Abel tail) -/

private def isRough31 (m : ℕ) : Bool :=
  m == 2 || m == 3 || m == 5 || m == 7 || m == 11 || m == 13 || m == 17 || m == 19 ||
  m == 23 || m == 29 || m == 31 ||
  (2 ≤ m && m % 2 != 0 && m % 3 != 0 && m % 5 != 0 && m % 7 != 0 && m % 11 != 0 &&
   m % 13 != 0 && m % 17 != 0 && m % 19 != 0 && m % 23 != 0 && m % 29 != 0 && m % 31 != 0)

private lemma prime_imp_isRough31 {q : ℕ} (hq : q.Prime) : isRough31 q = true := by
  unfold isRough31
  by_cases h2 : q = 2; · simp [h2]
  by_cases h3 : q = 3; · simp [h3]
  by_cases h5 : q = 5; · simp [h5]
  by_cases h7 : q = 7; · simp [h7]
  by_cases h11 : q = 11; · simp [h11]
  by_cases h13 : q = 13; · simp [h13]
  by_cases h17 : q = 17; · simp [h17]
  by_cases h19 : q = 19; · simp [h19]
  by_cases h23 : q = 23; · simp [h23]
  by_cases h29 : q = 29; · simp [h29]
  by_cases h31 : q = 31; · simp [h31]
  have nd (p : ℕ) (hp : p.Prime) (hne : q ≠ p) : q % p ≠ 0 := by
    intro hmod
    have hd : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
    exact hne heq.symm
  have hge2 : 2 ≤ q := hq.two_le
  have hmod2 : q % 2 = 1 := by have := nd 2 (by decide) h2; omega
  simp [h2, h3, h5, h7, h11, h13, h17, h19, h23, h29, h31, hge2, hmod2,
    nd 3 (by decide) h3, nd 5 (by decide) h5, nd 7 (by decide) h7,
    nd 11 (by decide) h11, nd 13 (by decide) h13, nd 17 (by decide) h17, nd 19 (by decide) h19,
    nd 23 (by decide) h23, nd 29 (by decide) h29, nd 31 (by decide) h31]

private def roughSum (f : ℕ → ℕ) (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => roughSum f z k + if isRough31 (z + k) then f (z + k) else 0

private lemma sum_primes_Ico_le_roughSum (f : ℕ → ℕ) (z k : ℕ) :
    ∑ q ∈ (Finset.Ico z (z + k)).filter Nat.Prime, f q ≤ roughSum f z k := by
  induction k with
  | zero => simp [roughSum]
  | succ m ih =>
    rw [show z + (m + 1) = (z + m) + 1 by omega,
        Nat.Ico_succ_right_eq_insert_Ico (by omega : z ≤ z + m),
        Finset.filter_insert]
    simp only [roughSum]
    split_ifs with hp hr
    · rw [Finset.sum_insert (by simp)]
      omega
    · exact False.elim (by rw [prime_imp_isRough31 hp] at hr; exact hr rfl)
    · omega
    · omega

private lemma card_primes_le_rough {z y Q2 N : ℕ} (hzy : z ≤ y)
    (hdec : roughSum (fun q => if q ≤ Q2 then 1 else 0) z (y - z) ≤ N) :
    ((((Finset.Ico z y).filter Nat.Prime).filter (fun q => q ≤ Q2)).card : ℝ) ≤ (N : ℝ) := by
  have hle : (((Finset.Ico z y).filter Nat.Prime).filter (fun q => q ≤ Q2)).card ≤ N := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have h := sum_primes_Ico_le_roughSum (fun q => if q ≤ Q2 then 1 else 0) z (y - z)
    rw [Nat.add_sub_of_le hzy] at h
    exact h.trans hdec
  exact_mod_cast hle

private lemma scaled_s1_bound {z y N : ℕ}
    (hdec : ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (1000000 / (q - 1) + 1) ≤ N) :
    ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ (N : ℝ) / 1000000 := by
  have hcast : (∑ q ∈ (Finset.Ico z y).filter Nat.Prime,
      ((1000000 / (q - 1) + 1 : ℕ) : ℝ)) ≤ (N : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hdec
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000), Finset.sum_mul]
  refine (Finset.sum_le_sum (fun q hq => ?_)).trans hcast
  have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2.two_le
  have hqm1 : 0 < q - 1 := by omega
  have hqR : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hqm1
  have hdiv : 1000000 < (1000000 / (q - 1) + 1) * (q - 1) := by
    have := Nat.div_add_mod 1000000 (q - 1)
    have hlt := Nat.mod_lt 1000000 hqm1
    nlinarith
  have hdivR : (1000000 : ℝ) ≤ ((1000000 / (q - 1) + 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast hdiv.le
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hqR]
  exact hdivR

private lemma scaled_s2_bound {z y Q2 N : ℕ}
    (hdec : ∑ q ∈ ((Finset.Ico z y).filter Nat.Prime).filter (fun q => q ≤ Q2),
      (1000000 / (q * (q - 1)) + 1) ≤ N) :
    ∑ q ∈ ((Finset.Ico z y).filter Nat.Prime).filter (fun q => q ≤ Q2),
      (1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) ≤ (N : ℝ) / 1000000 := by
  have hcast : (∑ q ∈ ((Finset.Ico z y).filter Nat.Prime).filter (fun q => q ≤ Q2),
      ((1000000 / (q * (q - 1)) + 1 : ℕ) : ℝ)) ≤ (N : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hdec
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000), Finset.sum_mul]
  refine (Finset.sum_le_sum (fun q hq => ?_)).trans hcast
  have hq2 : 2 ≤ q := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.two_le
  have hqm1 : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have hqR : (0 : ℝ) < (q : ℝ) * ((q - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((q * (q - 1) : ℕ) : ℝ) := by exact_mod_cast hqm1
    push_cast at this; exact this
  have hdiv : 1000000 < (1000000 / (q * (q - 1)) + 1) * (q * (q - 1)) := by
    have := Nat.div_add_mod 1000000 (q * (q - 1))
    have hlt := Nat.mod_lt 1000000 hqm1
    nlinarith
  have hdivR : (1000000 : ℝ) ≤ ((1000000 / (q * (q - 1)) + 1 : ℕ) : ℝ) * ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) := by
    have h' : (1000000 : ℝ) ≤ (((1000000 / (q * (q - 1)) + 1) * (q * (q - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hdiv.le
    rw [Nat.cast_mul, Nat.cast_mul] at h'; exact h'
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hqR]
  exact hdivR

private lemma scaled_s1_rough {z y N : ℕ} (hzy : z ≤ y)
    (hdec : roughSum (fun q => 1000000 / (q - 1) + 1) z (y - z) ≤ N) :
    ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ (N : ℝ) / 1000000 := by
  have hle : ∑ q ∈ (Finset.Ico z y).filter Nat.Prime, (1000000 / (q - 1) + 1) ≤ N := by
    have h := sum_primes_Ico_le_roughSum (fun q => 1000000 / (q - 1) + 1) z (y - z)
    rw [Nat.add_sub_of_le hzy] at h
    exact h.trans hdec
  exact scaled_s1_bound hle

private lemma scaled_s2_rough {z y Q2 N : ℕ} (hzy : z ≤ y)
    (hdec : roughSum (fun q => if q ≤ Q2 then 1000000 / (q * (q - 1)) + 1 else 0) z (y - z) ≤ N) :
    ∑ q ∈ ((Finset.Ico z y).filter Nat.Prime).filter (fun q => q ≤ Q2),
      (1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) ≤ (N : ℝ) / 1000000 := by
  have hle : ∑ q ∈ ((Finset.Ico z y).filter Nat.Prime).filter (fun q => q ≤ Q2),
      (1000000 / (q * (q - 1)) + 1) ≤ N := by
    rw [Finset.sum_filter]
    have h := sum_primes_Ico_le_roughSum
      (fun q => if q ≤ Q2 then 1000000 / (q * (q - 1)) + 1 else 0) z (y - z)
    rw [Nat.add_sub_of_le hzy] at h
    exact h.trans hdec
  exact scaled_s2_bound hle

private lemma scaled_s2_rough_plain {z y N : ℕ} (hzy : z ≤ y)
    (hdec : roughSum (fun q => 1000000 / (q * (q - 1)) + 1) z (y - z) ≤ N) :
    ∑ q ∈ (Finset.Ico z y).filter Nat.Prime,
      (1 : ℝ) / ((q : ℝ) * ((q - 1 : ℕ) : ℝ)) ≤ (N : ℝ) / 1000000 := by
  have hfilter : ((Finset.Ico z y).filter Nat.Prime).filter (fun q => q ≤ y) =
      (Finset.Ico z y).filter Nat.Prime := by
    ext q
    by_cases hp : q.Prime
    · simp [hp]; omega
    · simp [hp]
  rw [← hfilter]
  apply scaled_s2_rough (Q2 := y) hzy
  have heq : roughSum (fun q => if q ≤ y then 1000000 / (q * (q - 1)) + 1 else 0) z (y - z) =
      roughSum (fun q => 1000000 / (q * (q - 1)) + 1) z (y - z) := by
    have hgen : ∀ k ≤ y - z,
        roughSum (fun q => if q ≤ y then 1000000 / (q * (q - 1)) + 1 else 0) z k =
        roughSum (fun q => 1000000 / (q * (q - 1)) + 1) z k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ m ih =>
        simp only [roughSum, ih (by omega)]
        rw [ite_eq_left (by omega : z + m ≤ y)]
    exact hgen (y - z) le_rfl
  rwa [heq]

private lemma card_primes_rough {z y N : ℕ} (hzy : z ≤ y)
    (hdec : roughSum (fun _ => 1) z (y - z) ≤ N) :
    (((Finset.Ico z y).filter Nat.Prime).card : ℝ) ≤ (N : ℝ) := by
  have hle : ((Finset.Ico z y).filter Nat.Prime).card ≤ N := by
    have h := sum_primes_Ico_le_roughSum (fun _ => 1) z (y - z)
    rw [Nat.add_sub_of_le hzy, Finset.sum_const, smul_eq_mul, mul_one] at h
    exact h.trans hdec
  exact_mod_cast hle

private lemma block_s1_le {a b : ℕ} {La : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hLa_pos : 0 < La) (hLa : La ≤ Real.log (a : ℝ)) :
    ∑ q ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤
      (thetaNat (b - 1) - thetaNat (a - 1)) / (((a - 1 : ℕ) : ℝ) * La) := by
  have hdiff : thetaNat (b - 1) - thetaNat (a - 1) =
      ∑ q ∈ (Finset.Ico a b).filter Nat.Prime, Real.log (q : ℝ) := by
    unfold thetaNat
    have hdisj : Disjoint ((Finset.Icc 1 (a - 1)).filter Nat.Prime)
        ((Finset.Ico a b).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx1).1).2
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1).1
      omega
    have hunion : (Finset.Icc 1 (b - 1)).filter Nat.Prime =
        ((Finset.Icc 1 (a - 1)).filter Nat.Prime) ∪ ((Finset.Ico a b).filter Nat.Prime) := by
      ext x
      by_cases hp : x.Prime <;> simp [hp] <;> omega
    rw [hunion, Finset.sum_union hdisj]
    ring
  rw [hdiff, Finset.sum_div]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hqIco, _⟩ := Finset.mem_filter.mp hq
  obtain ⟨haq, _⟩ := Finset.mem_Ico.mp hqIco
  have ham1 : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - 1 by omega)
  have hqm1 : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
  have hle_m1 : ((a - 1 : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show a - 1 ≤ q - 1 by omega)
  have hle_log : La ≤ Real.log (q : ℝ) :=
    hLa.trans (Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast haq))
  rw [div_le_div_iff₀ hqm1 (by positivity)]
  nlinarith

private lemma tail_pi_le {y : ℕ} (hy1024 : 1024 ≤ y) (hy45 : y ≤ 45000) :
    (((Finset.Ico 7 y).filter Nat.Prime).card : ℝ) ≤
      (((Finset.Ico 7 1024).filter Nat.Prime).card : ℝ) +
      1.075 * ((y - 1 : ℕ) : ℝ) / (10 * 0.693147) := by
  have hsplit : ((Finset.Ico 7 y).filter Nat.Prime).card =
      ((Finset.Ico 7 1024).filter Nat.Prime).card +
      ((Finset.Ico 1024 y).filter Nat.Prime).card := by
    have hdisj : Disjoint ((Finset.Ico 7 1024).filter Nat.Prime)
        ((Finset.Ico 1024 y).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1).2
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1).1
      omega
    have hunion : (Finset.Ico 7 y).filter Nat.Prime =
        ((Finset.Ico 7 1024).filter Nat.Prime) ∪ ((Finset.Ico 1024 y).filter Nat.Prime) := by
      ext x
      by_cases hp : x.Prime <;> simp [hp] <;> omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  rw [hsplit, Nat.cast_add]
  have hlog1024 : (10 : ℝ) * 0.693147 ≤ Real.log (1024 : ℝ) := by
    have h2 : (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
    rw [h2, Real.log_pow]; push_cast; linarith [log_two_bounds.1]
  have htail_le : (((Finset.Ico 1024 y).filter Nat.Prime).card : ℝ) * (10 * 0.693147) ≤
      thetaNat (y - 1) := by
    have hsub : (Finset.Ico 1024 y).filter Nat.Prime ⊆ (Finset.Icc 1 (y - 1)).filter Nat.Prime := by
      intro x hx
      obtain ⟨hxIco, hxp⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hxIco
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxp⟩
    calc (((Finset.Ico 1024 y).filter Nat.Prime).card : ℝ) * (10 * 0.693147)
        = ∑ _q ∈ (Finset.Ico 1024 y).filter Nat.Prime, (10 * 0.693147 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ (Finset.Ico 1024 y).filter Nat.Prime, Real.log (q : ℝ) :=
          Finset.sum_le_sum (fun q hq => hlog1024.trans
            (Real.log_le_log (by norm_num) (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1)))
      _ ≤ thetaNat (y - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ =>
            Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1))
  have hth := thetaNat_le_1075 (y - 1) (by omega) (by omega)
  have hdiv : (((Finset.Ico 1024 y).filter Nat.Prime).card : ℝ) ≤
      1.075 * ((y - 1 : ℕ) : ℝ) / (10 * 0.693147) := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  linarith

private lemma log_grid_lb :
    (10 * 0.693147 : ℝ) ≤ Real.log 1024 ∧
    (1.09748 + 9 * 0.693147 : ℝ) ≤ Real.log 1536 ∧
    (11 * 0.693147 : ℝ) ≤ Real.log 2048 ∧
    (1.09748 + 10 * 0.693147 : ℝ) ≤ Real.log 3072 ∧
    (12 * 0.693147 : ℝ) ≤ Real.log 4096 ∧
    (1.09748 + 11 * 0.693147 : ℝ) ≤ Real.log 6144 ∧
    (13 * 0.693147 : ℝ) ≤ Real.log 8192 ∧
    (1.09748 + 12 * 0.693147 : ℝ) ≤ Real.log 12288 ∧
    (14 * 0.693147 : ℝ) ≤ Real.log 16384 ∧
    (1.09748 + 13 * 0.693147 : ℝ) ≤ Real.log 24576 ∧
    (15 * 0.693147 : ℝ) ≤ Real.log 32768 := by
  have h2 := log_two_bounds.1
  have h3 := log_three_gt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num, Real.log_pow]; push_cast; linarith
  · rw [show (1536 : ℝ) = 3 * (2 : ℝ) ^ 9 by norm_num, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]; push_cast; linarith
  · rw [show (2048 : ℝ) = (2 : ℝ) ^ 11 by norm_num, Real.log_pow]; push_cast; linarith
  · rw [show (3072 : ℝ) = 3 * (2 : ℝ) ^ 10 by norm_num, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]; push_cast; linarith
  · rw [show (4096 : ℝ) = (2 : ℝ) ^ 12 by norm_num, Real.log_pow]; push_cast; linarith
  · rw [show (6144 : ℝ) = 3 * (2 : ℝ) ^ 11 by norm_num, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]; push_cast; linarith
  · rw [show (8192 : ℝ) = (2 : ℝ) ^ 13 by norm_num, Real.log_pow]; push_cast; linarith
  · rw [show (12288 : ℝ) = 3 * (2 : ℝ) ^ 12 by norm_num, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]; push_cast; linarith
  · rw [show (16384 : ℝ) = (2 : ℝ) ^ 14 by norm_num, Real.log_pow]; push_cast; linarith
  · rw [show (24576 : ℝ) = 3 * (2 : ℝ) ^ 13 by norm_num, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]; push_cast; linarith
  · rw [show (32768 : ℝ) = (2 : ℝ) ^ 15 by norm_num, Real.log_pow]; push_cast; linarith

private lemma sum_Ico_prime_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ q ∈ (Finset.Ico a c).filter Nat.Prime, f q =
      (∑ q ∈ (Finset.Ico a b).filter Nat.Prime, f q) +
      (∑ q ∈ (Finset.Ico b c).filter Nat.Prime, f q) := by
  have hdisj : Disjoint ((Finset.Ico a b).filter Nat.Prime) ((Finset.Ico b c).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1).1
    omega
  have hunion : (Finset.Ico a c).filter Nat.Prime =
      ((Finset.Ico a b).filter Nat.Prime) ∪ ((Finset.Ico b c).filter Nat.Prime) := by
    ext x
    by_cases hp : x.Prime <;> simp [hp] <;> omega
  rw [hunion, Finset.sum_union hdisj]

set_option maxRecDepth 20000 in
private lemma s1_lo_1024 :
    ∑ q ∈ (Finset.Ico 7 1024).filter Nat.Prime, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ (1225142 : ℝ) / 1000000 :=
  scaled_s1_rough (by omega) (by decide +kernel)

set_option maxRecDepth 20000 in
private lemma pi_lo_1024 : (((Finset.Ico 7 1024).filter Nat.Prime).card : ℝ) ≤ 169 :=
  card_primes_rough (by omega) (by decide +kernel)

private lemma s1_tail_1210 :
    ∑ q ∈ (Finset.Ico 7 1210).filter Nat.Prime, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 1.300 := by
  rw [sum_Ico_prime_split (a := 7) (b := 1024) (c := 1210) (by omega) (by omega)]
  have hb := block_s1_le (a := 1024) (b := 1210) (by omega) (by omega) (by norm_num) log_grid_lb.1
  have h0 := thetaNat_1023_ge
  have h1 := thetaNat_le_1075 1209 (by omega) (by omega)
  have hlo := s1_lo_1024
  norm_num at hb h1 hlo ⊢
  linarith

private lemma s1_tail_2312 :
    ∑ q ∈ (Finset.Ico 7 2312).filter Nat.Prime, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 1.417 := by
  rw [sum_Ico_prime_split (a := 7) (b := 1024) (c := 2312) (by omega) (by omega),
      sum_Ico_prime_split (a := 1024) (b := 1536) (c := 2312) (by omega) (by omega),
      sum_Ico_prime_split (a := 1536) (b := 2048) (c := 2312) (by omega) (by omega)]
  have hb0 := block_s1_le (a := 1024) (b := 1536) (by omega) (by omega) (by norm_num) log_grid_lb.1
  have hb1 := block_s1_le (a := 1536) (b := 2048) (by omega) (by omega) (by norm_num) log_grid_lb.2.1
  have hb2 := block_s1_le (a := 2048) (b := 2312) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.1
  have h0 := thetaNat_1023_ge
  have h1 := thetaNat_le_1075 1535 (by omega) (by omega)
  have h2 := thetaNat_le_1075 2047 (by omega) (by omega)
  have h3 := thetaNat_le_1075 2311 (by omega) (by omega)
  have hlo := s1_lo_1024
  norm_num at hb0 hb1 hb2 h1 h2 h3 hlo ⊢
  linarith

private lemma s1_tail_4551 :
    ∑ q ∈ (Finset.Ico 7 4551).filter Nat.Prime, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 1.529 := by
  rw [sum_Ico_prime_split (a := 7) (b := 1024) (c := 4551) (by omega) (by omega),
      sum_Ico_prime_split (a := 1024) (b := 1536) (c := 4551) (by omega) (by omega),
      sum_Ico_prime_split (a := 1536) (b := 2048) (c := 4551) (by omega) (by omega),
      sum_Ico_prime_split (a := 2048) (b := 3072) (c := 4551) (by omega) (by omega),
      sum_Ico_prime_split (a := 3072) (b := 4096) (c := 4551) (by omega) (by omega)]
  have hb0 := block_s1_le (a := 1024) (b := 1536) (by omega) (by omega) (by norm_num) log_grid_lb.1
  have hb1 := block_s1_le (a := 1536) (b := 2048) (by omega) (by omega) (by norm_num) log_grid_lb.2.1
  have hb2 := block_s1_le (a := 2048) (b := 3072) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.1
  have hb3 := block_s1_le (a := 3072) (b := 4096) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.1
  have hb4 := block_s1_le (a := 4096) (b := 4551) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.1
  have h0 := thetaNat_1023_ge
  have h1 := thetaNat_le_1075 1535 (by omega) (by omega)
  have h2 := thetaNat_le_1075 2047 (by omega) (by omega)
  have h3 := thetaNat_le_1075 3071 (by omega) (by omega)
  have h4 := thetaNat_le_1075 4095 (by omega) (by omega)
  have h5 := thetaNat_le_1075 4550 (by omega) (by omega)
  have hlo := s1_lo_1024
  norm_num at hb0 hb1 hb2 hb3 hb4 h1 h2 h3 h4 h5 hlo ⊢
  linarith

private lemma s1_tail_9194 :
    ∑ q ∈ (Finset.Ico 7 9194).filter Nat.Prime, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 1.635 := by
  rw [sum_Ico_prime_split (a := 7) (b := 1024) (c := 9194) (by omega) (by omega),
      sum_Ico_prime_split (a := 1024) (b := 1536) (c := 9194) (by omega) (by omega),
      sum_Ico_prime_split (a := 1536) (b := 2048) (c := 9194) (by omega) (by omega),
      sum_Ico_prime_split (a := 2048) (b := 3072) (c := 9194) (by omega) (by omega),
      sum_Ico_prime_split (a := 3072) (b := 4096) (c := 9194) (by omega) (by omega),
      sum_Ico_prime_split (a := 4096) (b := 6144) (c := 9194) (by omega) (by omega),
      sum_Ico_prime_split (a := 6144) (b := 8192) (c := 9194) (by omega) (by omega)]
  have hb0 := block_s1_le (a := 1024) (b := 1536) (by omega) (by omega) (by norm_num) log_grid_lb.1
  have hb1 := block_s1_le (a := 1536) (b := 2048) (by omega) (by omega) (by norm_num) log_grid_lb.2.1
  have hb2 := block_s1_le (a := 2048) (b := 3072) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.1
  have hb3 := block_s1_le (a := 3072) (b := 4096) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.1
  have hb4 := block_s1_le (a := 4096) (b := 6144) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.1
  have hb5 := block_s1_le (a := 6144) (b := 8192) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.2.1
  have hb6 := block_s1_le (a := 8192) (b := 9194) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.2.2.1
  have h0 := thetaNat_1023_ge
  have h1 := thetaNat_le_1075 1535 (by omega) (by omega)
  have h2 := thetaNat_le_1075 2047 (by omega) (by omega)
  have h3 := thetaNat_le_1075 3071 (by omega) (by omega)
  have h4 := thetaNat_le_1075 4095 (by omega) (by omega)
  have h5 := thetaNat_le_1075 6143 (by omega) (by omega)
  have h6 := thetaNat_le_1075 8191 (by omega) (by omega)
  have h7 := thetaNat_le_1075 9193 (by omega) (by omega)
  have hlo := s1_lo_1024
  norm_num at hb0 hb1 hb2 hb3 hb4 hb5 hb6 h1 h2 h3 h4 h5 h6 h7 hlo ⊢
  linarith

private lemma s1_tail_19442 :
    ∑ q ∈ (Finset.Ico 7 19442).filter Nat.Prime, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 1.739 := by
  rw [sum_Ico_prime_split (a := 7) (b := 1024) (c := 19442) (by omega) (by omega),
      sum_Ico_prime_split (a := 1024) (b := 1536) (c := 19442) (by omega) (by omega),
      sum_Ico_prime_split (a := 1536) (b := 2048) (c := 19442) (by omega) (by omega),
      sum_Ico_prime_split (a := 2048) (b := 3072) (c := 19442) (by omega) (by omega),
      sum_Ico_prime_split (a := 3072) (b := 4096) (c := 19442) (by omega) (by omega),
      sum_Ico_prime_split (a := 4096) (b := 6144) (c := 19442) (by omega) (by omega),
      sum_Ico_prime_split (a := 6144) (b := 8192) (c := 19442) (by omega) (by omega),
      sum_Ico_prime_split (a := 8192) (b := 12288) (c := 19442) (by omega) (by omega),
      sum_Ico_prime_split (a := 12288) (b := 16384) (c := 19442) (by omega) (by omega)]
  have hb0 := block_s1_le (a := 1024) (b := 1536) (by omega) (by omega) (by norm_num) log_grid_lb.1
  have hb1 := block_s1_le (a := 1536) (b := 2048) (by omega) (by omega) (by norm_num) log_grid_lb.2.1
  have hb2 := block_s1_le (a := 2048) (b := 3072) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.1
  have hb3 := block_s1_le (a := 3072) (b := 4096) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.1
  have hb4 := block_s1_le (a := 4096) (b := 6144) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.1
  have hb5 := block_s1_le (a := 6144) (b := 8192) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.2.1
  have hb6 := block_s1_le (a := 8192) (b := 12288) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.2.2.1
  have hb7 := block_s1_le (a := 12288) (b := 16384) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.2.2.2.1
  have hb8 := block_s1_le (a := 16384) (b := 19442) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.2.2.2.2.1
  have h0 := thetaNat_1023_ge
  have h1 := thetaNat_le_1075 1535 (by omega) (by omega)
  have h2 := thetaNat_le_1075 2047 (by omega) (by omega)
  have h3 := thetaNat_le_1075 3071 (by omega) (by omega)
  have h4 := thetaNat_le_1075 4095 (by omega) (by omega)
  have h5 := thetaNat_le_1075 6143 (by omega) (by omega)
  have h6 := thetaNat_le_1075 8191 (by omega) (by omega)
  have h7 := thetaNat_le_1075 12287 (by omega) (by omega)
  have h8 := thetaNat_le_1075 16383 (by omega) (by omega)
  have h9 := thetaNat_le_1075 19441 (by omega) (by omega)
  have hlo := s1_lo_1024
  norm_num at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 h1 h2 h3 h4 h5 h6 h7 h8 h9 hlo ⊢
  linarith

private lemma s1_tail_43902 :
    ∑ q ∈ (Finset.Ico 7 43902).filter Nat.Prime, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) ≤ 1.844 := by
  rw [sum_Ico_prime_split (a := 7) (b := 1024) (c := 43902) (by omega) (by omega),
      sum_Ico_prime_split (a := 1024) (b := 1536) (c := 43902) (by omega) (by omega),
      sum_Ico_prime_split (a := 1536) (b := 2048) (c := 43902) (by omega) (by omega),
      sum_Ico_prime_split (a := 2048) (b := 3072) (c := 43902) (by omega) (by omega),
      sum_Ico_prime_split (a := 3072) (b := 4096) (c := 43902) (by omega) (by omega),
      sum_Ico_prime_split (a := 4096) (b := 6144) (c := 43902) (by omega) (by omega),
      sum_Ico_prime_split (a := 6144) (b := 8192) (c := 43902) (by omega) (by omega),
      sum_Ico_prime_split (a := 8192) (b := 12288) (c := 43902) (by omega) (by omega),
      sum_Ico_prime_split (a := 12288) (b := 16384) (c := 43902) (by omega) (by omega),
      sum_Ico_prime_split (a := 16384) (b := 24576) (c := 43902) (by omega) (by omega),
      sum_Ico_prime_split (a := 24576) (b := 32768) (c := 43902) (by omega) (by omega)]
  have hb0 := block_s1_le (a := 1024) (b := 1536) (by omega) (by omega) (by norm_num) log_grid_lb.1
  have hb1 := block_s1_le (a := 1536) (b := 2048) (by omega) (by omega) (by norm_num) log_grid_lb.2.1
  have hb2 := block_s1_le (a := 2048) (b := 3072) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.1
  have hb3 := block_s1_le (a := 3072) (b := 4096) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.1
  have hb4 := block_s1_le (a := 4096) (b := 6144) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.1
  have hb5 := block_s1_le (a := 6144) (b := 8192) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.2.1
  have hb6 := block_s1_le (a := 8192) (b := 12288) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.2.2.1
  have hb7 := block_s1_le (a := 12288) (b := 16384) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.2.2.2.1
  have hb8 := block_s1_le (a := 16384) (b := 24576) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.2.2.2.2.1
  have hb9 := block_s1_le (a := 24576) (b := 32768) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.2.2.2.2.2.1
  have hb10 := block_s1_le (a := 32768) (b := 43902) (by omega) (by omega) (by norm_num) log_grid_lb.2.2.2.2.2.2.2.2.2.2
  have h0 := thetaNat_1023_ge
  have h1 := thetaNat_le_1075 1535 (by omega) (by omega)
  have h2 := thetaNat_le_1075 2047 (by omega) (by omega)
  have h3 := thetaNat_le_1075 3071 (by omega) (by omega)
  have h4 := thetaNat_le_1075 4095 (by omega) (by omega)
  have h5 := thetaNat_le_1075 6143 (by omega) (by omega)
  have h6 := thetaNat_le_1075 8191 (by omega) (by omega)
  have h7 := thetaNat_le_1075 12287 (by omega) (by omega)
  have h8 := thetaNat_le_1075 16383 (by omega) (by omega)
  have h9 := thetaNat_le_1075 24575 (by omega) (by omega)
  have h10 := thetaNat_le_1075 32767 (by omega) (by omega)
  have h11 := thetaNat_le_1075 43901 (by omega) (by omega)
  have hlo := s1_lo_1024
  norm_num at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hlo ⊢
  linarith

/-! ### Part 6: Covering `[23^5, exp(exp(19/5)))` via 15 intervals and main theorem -/

private lemma exp_exp_19_div_5_lt : Real.exp (Real.exp (19 / 5 : ℝ)) < (26000000000000000000 : ℝ) := by
  have he1 : Real.exp 1 ≤ (2.7182818286 : ℝ) := Real.exp_one_lt_d9.le
  have h19 : Real.exp (19 / 5 : ℝ) < (44.702 : ℝ) := by
    by_contra! h
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 44.702) h 5
    rw [← Real.exp_nat_mul] at hpow
    have h19eq : (5 : ℕ) * (19 / 5 : ℝ) = (19 : ℝ) := by norm_num
    rw [h19eq] at hpow
    have h19ub : Real.exp (19 : ℝ) ≤ (2.7182818286 : ℝ) ^ 19 := by
      rw [show (19 : ℝ) = ((19 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 19
    have hnum : (2.7182818286 : ℝ) ^ 19 < (44.702 : ℝ) ^ 5 := by norm_num
    linarith
  have h44 : Real.exp (44 : ℝ) ≤ (2.7182818286 : ℝ) ^ 44 := by
    rw [show (44 : ℝ) = ((44 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 44
  have hfrac : Real.exp (0.702 : ℝ) ≤ (2.018 : ℝ) := by
    have hb := Real.exp_bound (x := (0.702 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 6, (0.702 : ℝ) ^ m / (m.factorial : ℝ)) +
        |(0.702 : ℝ)| ^ 6 * ((6 + 1 : ℕ) / ((6 : ℕ).factorial * 6 : ℝ)) ≤ 2.018 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [(abs_le.mp hb).2]
  have hsplit : Real.exp (44.702 : ℝ) = Real.exp (44 : ℝ) * Real.exp (0.702 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  have hprod : Real.exp (44.702 : ℝ) < (26000000000000000000 : ℝ) := by
    rw [hsplit]
    have h1 := mul_le_mul h44 hfrac (Real.exp_pos _).le (by positivity)
    have h2 : (2.7182818286 : ℝ) ^ 44 * (2.018 : ℝ) < (26000000000000000000 : ℝ) := by norm_num
    linarith
  exact (Real.exp_lt_exp.mpr h19).trans hprod

private lemma sq_le_sqrt_nat {a b : ℕ} (h : a * a ≤ b) : (a : ℝ) ≤ Real.sqrt (b : ℝ) := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have : ((a * a : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  push_cast at this
  nlinarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private lemma four_factors_mid (n : ℕ) (he : Even n)
    (hlo : 6436343 ≤ n) (hhi : n ≤ 1500000000000) :
    ∃ p : ℕ, p.Prime ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 4 := by
  by_cases h0 : n ≤ 15000000
  · exact weighted_sieve_interval (z := 5) (M := 6) (y := 42) (Q2 := 42)
      (nlo := 6436343) (nhi := 15000000)
      (Lhi := (96 / 4 : ℝ) * 0.693148) (LM := (11 / 4 : ℝ) * 0.693148)
      (LMy := (32 / 4 : ℝ) * 0.693148) (LMQ2 := (54 / 4 : ℝ) * 0.693148)
      (s1Cap := (885343 : ℝ) / 1000000) (s2Cap := (101560 : ℝ) / 1000000)
      (piCap := 11) (q2CardCap := 11) (sqLo := 2536)
      (Or.inl ⟨rfl, rfl⟩) he hlo h0 (by omega) (by omega) (by omega) (by omega)
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      (scaled_s1_rough (by omega) (by decide +kernel)) (scaled_s2_rough (by omega) (by decide +kernel))
      (card_primes_rough (by omega) (by decide +kernel))
      (card_primes_le_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 6 = 2 by decide])
  by_cases h1 : n ≤ 40000000
  · exact weighted_sieve_interval (z := 5) (M := 6) (y := 54) (Q2 := 54)
      (nlo := 15000000) (nhi := 40000000)
      (Lhi := (102 / 4 : ℝ) * 0.693148) (LM := (11 / 4 : ℝ) * 0.693148)
      (LMy := (34 / 4 : ℝ) * 0.693148) (LMQ2 := (57 / 4 : ℝ) * 0.693148)
      (s1Cap := (950124 : ℝ) / 1000000) (s2Cap := (102940 : ℝ) / 1000000)
      (piCap := 14) (q2CardCap := 14) (sqLo := 3872)
      (Or.inl ⟨rfl, rfl⟩) he (by omega) h1 (by omega) (by omega) (by omega) (by omega)
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      (scaled_s1_rough (by omega) (by decide +kernel)) (scaled_s2_rough (by omega) (by decide +kernel))
      (card_primes_rough (by omega) (by decide +kernel))
      (card_primes_le_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 6 = 2 by decide])
  by_cases h2 : n ≤ 120000000
  · exact weighted_sieve_interval (z := 5) (M := 6) (y := 70) (Q2 := 70)
      (nlo := 40000000) (nhi := 120000000)
      (Lhi := (108 / 4 : ℝ) * 0.693148) (LM := (11 / 4 : ℝ) * 0.693148)
      (LMy := (35 / 4 : ℝ) * 0.693148) (LMQ2 := (60 / 4 : ℝ) * 0.693148)
      (s1Cap := (999185 : ℝ) / 1000000) (s2Cap := (103734 : ℝ) / 1000000)
      (piCap := 17) (q2CardCap := 17) (sqLo := 6324)
      (Or.inl ⟨rfl, rfl⟩) he (by omega) h2 (by omega) (by omega) (by omega) (by omega)
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      (scaled_s1_rough (by omega) (by decide +kernel)) (scaled_s2_rough (by omega) (by decide +kernel))
      (card_primes_rough (by omega) (by decide +kernel))
      (card_primes_le_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 6 = 2 by decide])
  by_cases h3 : n ≤ 400000000
  · exact weighted_sieve_interval (z := 5) (M := 6) (y := 95) (Q2 := 95)
      (nlo := 120000000) (nhi := 400000000)
      (Lhi := (115 / 4 : ℝ) * 0.693148) (LM := (11 / 4 : ℝ) * 0.693148)
      (LMy := (37 / 4 : ℝ) * 0.693148) (LMQ2 := (63 / 4 : ℝ) * 0.693148)
      (s1Cap := (1063741 : ℝ) / 1000000) (s2Cap := (104565 : ℝ) / 1000000)
      (piCap := 22) (q2CardCap := 22) (sqLo := 10954)
      (Or.inl ⟨rfl, rfl⟩) he (by omega) h3 (by omega) (by omega) (by omega) (by omega)
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      (scaled_s1_rough (by omega) (by decide +kernel)) (scaled_s2_rough (by omega) (by decide +kernel))
      (card_primes_rough (by omega) (by decide +kernel))
      (card_primes_le_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 6 = 2 by decide])
  by_cases h4 : n ≤ 1500000000
  · exact weighted_sieve_interval (z := 5) (M := 6) (y := 132) (Q2 := 132)
      (nlo := 400000000) (nhi := 1500000000)
      (Lhi := (122 / 4 : ℝ) * 0.693148) (LM := (11 / 4 : ℝ) * 0.693148)
      (LMy := (39 / 4 : ℝ) * 0.693148) (LMQ2 := (67 / 4 : ℝ) * 0.693148)
      (s1Cap := (1137216 : ℝ) / 1000000) (s2Cap := (105245 : ℝ) / 1000000)
      (piCap := 30) (q2CardCap := 30) (sqLo := 20000)
      (Or.inl ⟨rfl, rfl⟩) he (by omega) h4 (by omega) (by omega) (by omega) (by omega)
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      (scaled_s1_rough (by omega) (by decide +kernel)) (scaled_s2_rough (by omega) (by decide +kernel))
      (card_primes_rough (by omega) (by decide +kernel))
      (card_primes_le_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 6 = 2 by decide])
  by_cases h5 : n ≤ 6000000000
  · exact weighted_sieve_interval (z := 5) (M := 6) (y := 187) (Q2 := 187)
      (nlo := 1500000000) (nhi := 6000000000)
      (Lhi := (130 / 4 : ℝ) * 0.693148) (LM := (11 / 4 : ℝ) * 0.693148)
      (LMy := (41 / 4 : ℝ) * 0.693148) (LMQ2 := (71 / 4 : ℝ) * 0.693148)
      (s1Cap := (1200837 : ℝ) / 1000000) (s2Cap := (105656 : ℝ) / 1000000)
      (piCap := 40) (q2CardCap := 40) (sqLo := 38729)
      (Or.inl ⟨rfl, rfl⟩) he (by omega) h5 (by omega) (by omega) (by omega) (by omega)
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      (scaled_s1_rough (by omega) (by decide +kernel)) (scaled_s2_rough (by omega) (by decide +kernel))
      (card_primes_rough (by omega) (by decide +kernel))
      (card_primes_le_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 6 = 2 by decide])
  by_cases h6 : n ≤ 30000000000
  · exact weighted_sieve_interval (z := 5) (M := 6) (y := 279) (Q2 := 279)
      (nlo := 6000000000) (nhi := 30000000000)
      (Lhi := (140 / 4 : ℝ) * 0.693148) (LM := (11 / 4 : ℝ) * 0.693148)
      (LMy := (43 / 4 : ℝ) * 0.693148) (LMQ2 := (76 / 4 : ℝ) * 0.693148)
      (s1Cap := (1275007 : ℝ) / 1000000) (s2Cap := (105991 : ℝ) / 1000000)
      (piCap := 57) (q2CardCap := 57) (sqLo := 77459)
      (Or.inl ⟨rfl, rfl⟩) he (by omega) h6 (by omega) (by omega) (by omega) (by omega)
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      (scaled_s1_rough (by omega) (by decide +kernel)) (scaled_s2_rough (by omega) (by decide +kernel))
      (card_primes_rough (by omega) (by decide +kernel))
      (card_primes_le_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 6 = 2 by decide])
  by_cases h7 : n ≤ 200000000000
  · exact weighted_sieve_interval (z := 5) (M := 6) (y := 448) (Q2 := 448)
      (nlo := 30000000000) (nhi := 200000000000)
      (Lhi := (151 / 4 : ℝ) * 0.693148) (LM := (11 / 4 : ℝ) * 0.693148)
      (LMy := (46 / 4 : ℝ) * 0.693148) (LMQ2 := (81 / 4 : ℝ) * 0.693148)
      (s1Cap := (1350528 : ℝ) / 1000000) (s2Cap := (106219 : ℝ) / 1000000)
      (piCap := 84) (q2CardCap := 84) (sqLo := 173205)
      (Or.inl ⟨rfl, rfl⟩) he (by omega) h7 (by omega) (by omega) (by omega) (by omega)
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      (scaled_s1_rough (by omega) (by decide +kernel)) (scaled_s2_rough (by omega) (by decide +kernel))
      (card_primes_rough (by omega) (by decide +kernel))
      (card_primes_le_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 6 = 2 by decide])
  by_cases h8 : n ≤ 1500000000000
  · exact weighted_sieve_interval (z := 5) (M := 6) (y := 741) (Q2 := 400)
      (nlo := 200000000000) (nhi := 1500000000000)
      (Lhi := (162 / 4 : ℝ) * 0.693148) (LM := (11 / 4 : ℝ) * 0.693148)
      (LMy := (49 / 4 : ℝ) * 0.693148) (LMQ2 := (80 / 4 : ℝ) * 0.693148)
      (s1Cap := (1428272 : ℝ) / 1000000) (s2Cap := (106170 : ℝ) / 1000000)
      (piCap := 129) (q2CardCap := 76) (sqLo := 447213)
      (Or.inl ⟨rfl, rfl⟩) he (by omega) h8 (by omega) (by omega) (by omega) (by omega)
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      (scaled_s1_rough (by omega) (by decide +kernel)) (scaled_s2_rough (by omega) (by decide +kernel))
      (card_primes_rough (by omega) (by decide +kernel))
      (card_primes_le_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 6 = 2 by decide])
  · exact False.elim (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private lemma four_factors_hi (n : ℕ) (he : Even n)
    (hlo : 1500000000000 ≤ n) (hhi : n ≤ 26000000000000000000) :
    ∃ p : ℕ, p.Prime ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 4 := by
  by_cases h9 : n ≤ 15000000000000
  · have hq2_eq : ((Finset.Ico 7 1210).filter Nat.Prime).filter (fun q => q ≤ 400) =
        (Finset.Ico 7 401).filter Nat.Prime := by
      ext q; by_cases hp : q.Prime <;> simp [hp] <;> omega
    exact weighted_sieve_interval (z := 7) (M := 30) (y := 1210) (Q2 := 400)
      (nlo := 1500000000000) (nhi := 15000000000000)
      (Lhi := (176 / 4 : ℝ) * 0.693148) (LM := (20 / 4 : ℝ) * 0.693148)
      (LMy := (61 / 4 : ℝ) * 0.693148) (LMQ2 := (89 / 4 : ℝ) * 0.693148)
      (s1Cap := 1.300) (s2Cap := (56169 : ℝ) / 1000000)
      (piCap := 358) (q2CardCap := 75) (sqLo := 1224744)
      (Or.inr ⟨rfl, rfl⟩) he (by omega) h9 (by omega) (by omega) (by omega) (by omega)
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      s1_tail_1210
      (by rw [hq2_eq]; exact scaled_s2_rough_plain (by omega) (by decide +kernel))
      ((tail_pi_le (by omega) (by omega)).trans (by linarith [pi_lo_1024]))
      (by rw [hq2_eq]; exact card_primes_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 30 = 8 by decide])
  by_cases h10 : n ≤ 200000000000000
  · have hq2_eq : ((Finset.Ico 7 2312).filter Nat.Prime).filter (fun q => q ≤ 500) =
        (Finset.Ico 7 501).filter Nat.Prime := by
      ext q; by_cases hp : q.Prime <;> simp [hp] <;> omega
    exact weighted_sieve_interval (z := 7) (M := 30) (y := 2312) (Q2 := 500)
      (nlo := 15000000000000) (nhi := 200000000000000)
      (Lhi := (191 / 4 : ℝ) * 0.693148) (LM := (20 / 4 : ℝ) * 0.693148)
      (LMy := (65 / 4 : ℝ) * 0.693148) (LMQ2 := (92 / 4 : ℝ) * 0.693148)
      (s1Cap := 1.417) (s2Cap := (56263 : ℝ) / 1000000)
      (piCap := 529) (q2CardCap := 92) (sqLo := 3872983)
      (Or.inr ⟨rfl, rfl⟩) he (by omega) h10 (by omega) (by omega) (by omega) (by omega)
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      s1_tail_2312
      (by rw [hq2_eq]; exact scaled_s2_rough_plain (by omega) (by decide +kernel))
      ((tail_pi_le (by omega) (by omega)).trans (by linarith [pi_lo_1024]))
      (by rw [hq2_eq]; exact card_primes_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 30 = 8 by decide])
  by_cases h11 : n ≤ 3000000000000000
  · have hq2_eq : ((Finset.Ico 7 4551).filter Nat.Prime).filter (fun q => q ≤ 600) =
        (Finset.Ico 7 601).filter Nat.Prime := by
      ext q; by_cases hp : q.Prime <;> simp [hp] <;> omega
    exact weighted_sieve_interval (z := 7) (M := 30) (y := 4551) (Q2 := 600)
      (nlo := 200000000000000) (nhi := 3000000000000000)
      (Lhi := (206 / 4 : ℝ) * 0.693148) (LM := (20 / 4 : ℝ) * 0.693148)
      (LMy := (69 / 4 : ℝ) * 0.693148) (LMQ2 := (94 / 4 : ℝ) * 0.693148)
      (s1Cap := 1.529) (s2Cap := (56316 : ℝ) / 1000000)
      (piCap := 876) (q2CardCap := 106) (sqLo := 14142135)
      (Or.inr ⟨rfl, rfl⟩) he (by omega) h11 (by omega) (by omega) (by omega) (by omega)
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      s1_tail_4551
      (by rw [hq2_eq]; exact scaled_s2_rough_plain (by omega) (by decide +kernel))
      ((tail_pi_le (by omega) (by omega)).trans (by linarith [pi_lo_1024]))
      (by rw [hq2_eq]; exact card_primes_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 30 = 8 by decide])
  by_cases h12 : n ≤ 50000000000000000
  · have hq2_eq : ((Finset.Ico 7 9194).filter Nat.Prime).filter (fun q => q ≤ 800) =
        (Finset.Ico 7 801).filter Nat.Prime := by
      ext q; by_cases hp : q.Prime <;> simp [hp] <;> omega
    exact weighted_sieve_interval (z := 7) (M := 30) (y := 9194) (Q2 := 800)
      (nlo := 3000000000000000) (nhi := 50000000000000000)
      (Lhi := (222 / 4 : ℝ) * 0.693148) (LM := (20 / 4 : ℝ) * 0.693148)
      (LMy := (73 / 4 : ℝ) * 0.693148) (LMQ2 := (97 / 4 : ℝ) * 0.693148)
      (s1Cap := 1.635) (s2Cap := (56393 : ℝ) / 1000000)
      (piCap := 1596) (q2CardCap := 136) (sqLo := 54772255)
      (Or.inr ⟨rfl, rfl⟩) he (by omega) h12 (by omega) (by omega) (by omega) (by omega)
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      s1_tail_9194
      (by rw [hq2_eq]; exact scaled_s2_rough_plain (by omega) (by decide +kernel))
      ((tail_pi_le (by omega) (by omega)).trans (by linarith [pi_lo_1024]))
      (by rw [hq2_eq]; exact card_primes_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 30 = 8 by decide])
  by_cases h13 : n ≤ 1000000000000000000
  · have hq2_eq : ((Finset.Ico 7 19442).filter Nat.Prime).filter (fun q => q ≤ 1000) =
        (Finset.Ico 7 1001).filter Nat.Prime := by
      ext q; by_cases hp : q.Prime <;> simp [hp] <;> omega
    exact weighted_sieve_interval (z := 7) (M := 30) (y := 19442) (Q2 := 1000)
      (nlo := 50000000000000000) (nhi := 1000000000000000000)
      (Lhi := (240 / 4 : ℝ) * 0.693148) (LM := (20 / 4 : ℝ) * 0.693148)
      (LMy := (77 / 4 : ℝ) * 0.693148) (LMQ2 := (100 / 4 : ℝ) * 0.693148)
      (s1Cap := 1.739) (s2Cap := (56451 : ℝ) / 1000000)
      (piCap := 3186) (q2CardCap := 165) (sqLo := 223606797)
      (Or.inr ⟨rfl, rfl⟩) he (by omega) h13 (by omega) (by omega) (by omega) (by omega)
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      s1_tail_19442
      (by rw [hq2_eq]; exact scaled_s2_rough_plain (by omega) (by decide +kernel))
      ((tail_pi_le (by omega) (by omega)).trans (by linarith [pi_lo_1024]))
      (by rw [hq2_eq]; exact card_primes_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 30 = 8 by decide])
  · have hq2_eq : ((Finset.Ico 7 43902).filter Nat.Prime).filter (fun q => q ≤ 1000) =
        (Finset.Ico 7 1001).filter Nat.Prime := by
      ext q; by_cases hp : q.Prime <;> simp [hp] <;> omega
    exact weighted_sieve_interval (z := 7) (M := 30) (y := 43902) (Q2 := 1000)
      (nlo := 1000000000000000000) (nhi := 26000000000000000000)
      (Lhi := (260 / 4 : ℝ) * 0.693148) (LM := (20 / 4 : ℝ) * 0.693148)
      (LMy := (82 / 4 : ℝ) * 0.693148) (LMQ2 := (100 / 4 : ℝ) * 0.693148)
      (s1Cap := 1.844) (s2Cap := (56451 : ℝ) / 1000000)
      (piCap := 6980) (q2CardCap := 165) (sqLo := 1000000000)
      (Or.inr ⟨rfl, rfl⟩) he (by omega) hhi (by omega) (by omega) (by omega) (by omega)
      (by
        have h2 : (26000000000000000000 : ℝ) ≤ (2 : ℝ) ^ 65 := by norm_num
        have := Real.log_le_log (by norm_num) h2
        rw [Real.log_pow] at this; push_cast at this; linarith [log_two_bounds.2])
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (log_le_of_pow4_le_two_pow (by norm_num) (by norm_num))
      (by norm_num) (sq_le_sqrt_nat (by norm_num))
      s1_tail_43902
      (by rw [hq2_eq]; exact scaled_s2_rough_plain (by omega) (by decide +kernel))
      ((tail_pi_le (by omega) (by omega)).trans (by linarith [pi_lo_1024]))
      (by rw [hq2_eq]; exact card_primes_rough (by omega) (by decide +kernel))
      (by norm_num [gmErrCoeff, show Nat.totient 30 = 8 by decide])

private lemma four_factors_large (n : ℕ) (he : Even n)
    (hlo : 6436343 ≤ n) (hhi : n ≤ 26000000000000000000) :
    ∃ p : ℕ, p.Prime ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 4 := by
  by_cases hmid : n ≤ 1500000000000
  · exact four_factors_mid n he hlo hmid
  · exact four_factors_hi n he (by omega) hhi

end FiniteRoughFourFourteenAux

theorem Conjectures.Goldbach.FiniteRoughFourFourteen :
    ∀ n : ℕ, 4 ≤ n → Even n → (n : ℝ) < Real.exp (Real.exp 5) →
      ∃ p : ℕ, Nat.Prime p ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 14 ∧
        ((n : ℝ) < Real.exp (Real.exp (19 / 5)) → (n - p).primeFactorsList.length ≤ 4) := by
  intro n hn he hupper
  by_cases hsmall : (n : ℝ) < Real.exp (Real.exp (19 / 5))
  · have hle26 : n ≤ 26000000000000000000 := by
      have hlt : (n : ℝ) < (26000000000000000000 : ℝ) :=
        hsmall.trans FiniteRoughFourFourteenAux.exp_exp_19_div_5_lt
      have hltN : n < 26000000000000000000 := by exact_mod_cast hlt
      omega
    by_cases h23 : n < 6436343
    · obtain ⟨p, hp, hrem, h4⟩ := FiniteRoughFourFourteenAux.four_factors_below_23_pow_5 n hn he h23
      exact ⟨p, hp, hrem, by omega, fun _ => h4⟩
    · obtain ⟨p, hp, hrem, h4⟩ := FiniteRoughFourFourteenAux.four_factors_large n he (by omega) hle26
      exact ⟨p, hp, hrem, by omega, fun _ => h4⟩
  · obtain ⟨p, hp, hrem, h14⟩ := FiniteRoughFourFourteenAux.fourteen_factors n hn he hupper
    exact ⟨p, hp, hrem, h14, fun h => False.elim (hsmall h)⟩


