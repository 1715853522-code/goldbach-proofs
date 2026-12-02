import Mathlib

open Finset ArithmeticFunction MeasureTheory
open scoped ArithmeticFunction.zeta

namespace SelbergTwinSUpperAux

private noncomputable def fromPowers (g : ℕ → ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod g, by simp⟩

private lemma fromPowers_apply {g : ℕ → ℕ → ℝ} {n : ℕ} (hn : n ≠ 0) :
    fromPowers g n = n.factorization.prod g := by
  simp [fromPowers, hn]

private lemma fromPowers_mul (g : ℕ → ℕ → ℝ) : (fromPowers g).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [fromPowers], ?_⟩
  intro a b ha hb hab
  simp only [fromPowers_apply ha, fromPowers_apply hb, fromPowers_apply (mul_ne_zero ha hb)]
  rw [Nat.factorization_mul_of_coprime hab, Finsupp.prod_add_index_of_disjoint]
  exact hab.disjoint_primeFactors

private lemma fromPowers_primePow {g : ℕ → ℕ → ℝ} {p : ℕ} (hp : p.Prime) (k : ℕ)
    (hg : g p 0 = 1) : fromPowers g (p ^ k) = g p k := by
  rw [fromPowers_apply (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  exact Finsupp.prod_single_index (h := g) hg

private noncomputable def localCoeff (p k : ℕ) : ℝ :=
  if k = 0 then 1 else if Odd p then
    if k = 1 then 2 / ((p : ℝ) - 2) else if k = 2 then -(p : ℝ) / ((p : ℝ) - 2) else 0
  else 0

private noncomputable def coeff : ArithmeticFunction ℝ := fromPowers localCoeff

private lemma coeff_primePow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    coeff (p ^ k) = localCoeff p k :=
  fromPowers_primePow hp k (by simp [localCoeff])

private noncomputable def oddUnit : ArithmeticFunction ℝ :=
  ⟨fun n => if Odd n then 1 else 0, by simp⟩

private lemma oddUnit_apply (n : ℕ) : oddUnit n = if Odd n then 1 else 0 := rfl

private lemma oddUnit_mul : oddUnit.IsMultiplicative := by
  refine ⟨by simp [oddUnit_apply], ?_⟩
  intro a b _
  simp only [oddUnit_apply, Nat.odd_mul]
  split_ifs <;> simp_all

private noncomputable def targetWeight : ArithmeticFunction ℝ :=
  ⟨fun n => if Odd n ∧ Squarefree n then
    ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 2) else 0, by simp⟩

private lemma targetWeight_apply (n : ℕ) : targetWeight n =
    if Odd n ∧ Squarefree n then ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 2) else 0 := rfl

private lemma targetWeight_mul : targetWeight.IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [targetWeight_apply], ?_⟩
  intro a b ha hb hab
  simp only [targetWeight_apply, Nat.odd_mul, Nat.squarefree_mul hab,
    Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]
  split_ifs <;> simp_all

private lemma dirichlet_primePow (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime)
    (k : ℕ) : (f * g) (p ^ k) = ∑ j ∈ range (k + 1), f (p ^ j) * g (p ^ (k-j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b),
    Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  rw [Nat.pow_div (by omega : j ≤ k) hp.pos]

private lemma localCoeff_sum {p : ℕ} (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    (∑ j ∈ range (k + 1), localCoeff p j) =
      if k = 0 then 1 else if k = 1 then (p : ℝ) / ((p : ℝ) - 2) else 0 := by
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (hp.odd_iff.mp ho)
  cases k with
  | zero => simp [localCoeff]
  | succ k =>
    cases k with
    | zero =>
      simp [localCoeff, ho, Finset.sum_range_succ]
      field_simp
      ring
    | succ k =>
      induction k with
      | zero =>
        simp [localCoeff, ho, Finset.sum_range_succ]
        field_simp
        ring
      | succ k ih =>
        rw [show k.succ.succ.succ + 1 = k.succ.succ + 1 + 1 by omega, Finset.sum_range_succ]
        simp [localCoeff] at ih ⊢
        exact ih

private lemma convolution : coeff * oddUnit = targetWeight := by
  have hc : coeff.IsMultiplicative := fromPowers_mul _
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (hc.mul oddUnit_mul) _ targetWeight_mul).mpr
  intro p k hp
  rcases eq_or_ne k 0 with rfl | hk
  · simpa only [pow_zero, targetWeight_mul.map_one] using (hc.mul oddUnit_mul).map_one
  rw [dirichlet_primePow _ _ hp]
  rcases hp.eq_two_or_odd' with rfl | ho
  · rw [targetWeight_apply, ite_eq_right (by simp [Nat.odd_pow_iff hk])]
    apply Finset.sum_eq_zero
    intro j hj
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [oddUnit_apply, Nat.odd_pow_iff hk]
    · simp [coeff_primePow Nat.prime_two, localCoeff, hj0]
  · simp only [coeff_primePow hp]
    have he (j : ℕ) : oddUnit (p ^ (k - j)) = 1 := by
      simp [oddUnit_apply, ho.pow]
    simp only [he, mul_one]
    rw [localCoeff_sum hp ho, targetWeight_apply]
    by_cases hk1 : k = 1
    · subst k
      simp [hp.squarefree, hp.primeFactors, ho]
    · have hsq : ¬Squarefree (p ^ k) := by
        rw [Nat.squarefree_iff_factorization_le_one (pow_ne_zero _ hp.ne_zero)]
        intro hb
        have hp1 := hb p
        simp [hp.factorization_pow] at hp1
        omega
      simp [hk, hk1, hsq]

private def oddPrimes (z : ℕ) : Finset ℕ :=
  (range z).filter fun p => p.Prime ∧ Odd p

private lemma mem_oddPrimes {z p : ℕ} : p ∈ oddPrimes z ↔ p < z ∧ p.Prime ∧ Odd p := by
  simp [oddPrimes]

private def squareProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, p ^ 2

private lemma squareProduct_ne_zero {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) :
    squareProduct s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p h => pow_ne_zero _ (hp p h).ne_zero

private lemma squareProduct_factorization {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) (p : ℕ) :
    (squareProduct s).factorization p = if p ∈ s then 2 else 0 := by
  classical
  unfold squareProduct
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hp q hq).ne_zero)]
  calc
    _ = ∑ q ∈ s, if q = p then (2 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      simp [Nat.Prime.factorization_pow (hp q hq), Finsupp.single_apply]
    _ = _ := by simp

private lemma coeff_support {d z : ℕ} (hdz : d < z) (hc : coeff d ≠ 0) :
    d ∈ (squareProduct (oddPrimes z)).divisors := by
  have hd : d ≠ 0 := by rintro rfl; exact hc coeff.map_zero
  have hm := squareProduct_ne_zero (s := oddPrimes z) fun p h => (mem_oddPrimes.mp h).2.1
  refine Nat.mem_divisors.mpr ⟨?_, hm⟩
  rw [← Nat.factorization_le_iff_dvd hd hm, Finsupp.le_def]
  intro p
  by_cases h0 : d.factorization p = 0
  · simp [h0]
  · have hpf : p ∈ d.primeFactors := Finsupp.mem_support_iff.mpr h0
    have hp := Nat.prime_of_mem_primeFactors hpf
    have hlt := (Nat.le_of_mem_primeFactors hpf).trans_lt hdz
    have hlocal : localCoeff p (d.factorization p) ≠ 0 := by
      intro hz
      apply hc
      rw [coeff, fromPowers_apply hd]
      exact Finset.prod_eq_zero hpf hz
    have hop : Odd p := by
      by_contra hn
      simp [localCoeff, h0, hn] at hlocal
    have he : d.factorization p ≤ 2 := by
      by_contra! ht
      have h1 : d.factorization p ≠ 1 := by omega
      have h2 : d.factorization p ≠ 2 := by omega
      simp [localCoeff, h0, hop, h1, h2] at hlocal
    rwa [squareProduct_factorization (fun q h => (mem_oddPrimes.mp h).2.1),
      ite_eq_left (mem_oddPrimes.mpr ⟨hlt, hp, hop⟩)]

private noncomputable def weightedCoeff (absolute : Bool) (s : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => (if absolute then |coeff n| else coeff n) / (n : ℝ)^s, by simp⟩

private lemma weightedCoeff_apply (absolute : Bool) (s : ℝ) (n : ℕ) :
    weightedCoeff absolute s n = (if absolute then |coeff n| else coeff n) / (n : ℝ)^s := rfl

private lemma weightedCoeff_mul (absolute : Bool) (s : ℝ) :
    (weightedCoeff absolute s).IsMultiplicative := by
  have hc : coeff.IsMultiplicative := fromPowers_mul _
  refine ⟨by simp [weightedCoeff_apply, hc.1], ?_⟩
  intro a b hab
  simp only [weightedCoeff_apply, hc.2 hab, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b), abs_mul]
  cases absolute <;> simp [div_mul_div_comm]

private lemma divisorEuler (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    (∑ d ∈ (squareProduct s).divisors, f d) = ∏ p ∈ s, (f 1 + f p + f (p^2)) := by
  have hz : (ζ : ArithmeticFunction ℝ).IsMultiplicative := isMultiplicative_zeta.natCast
  rw [← ArithmeticFunction.coe_mul_zeta_apply, squareProduct,
    (hf.mul hz).map_prod]
  · apply Finset.prod_congr rfl
    intro p h
    rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow (hp p h)]
    simp [Finset.sum_range_succ]
  · intro p hp' q hq' hne
    exact ((Nat.coprime_primes (hp p hp') (hp q hq')).mpr hne).pow _ _

private noncomputable def mainFactor (p : ℕ) : ℝ := 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))

private noncomputable def errorFactor (p : ℕ) : ℝ :=
  1 + (2 / ((p : ℝ) - 2)) / (p : ℝ) ^ (3 / 5 : ℝ) +
    ((p : ℝ) / ((p : ℝ) - 2)) / ((p : ℝ) ^ (3 / 5 : ℝ)) ^ (2 : ℕ)

private lemma mainEuler (z : ℕ) :
    (∑ d ∈ (squareProduct (oddPrimes z)).divisors, coeff d / (d : ℝ)) =
    ∏ p ∈ oddPrimes z, mainFactor p := by
  have h : ∀ d, coeff d / (d : ℝ) = weightedCoeff false 1 d := by
    intro d
    simp [weightedCoeff_apply]
  simp_rw [h]
  rw [divisorEuler _ (weightedCoeff_mul _ _) _ (fun p h => (mem_oddPrimes.mp h).2.1)]
  apply Finset.prod_congr rfl
  intro p h
  obtain ⟨_, hp, ho⟩ := mem_oddPrimes.mp h
  have hr : (2 : ℝ) < p := by exact_mod_cast hp.odd_iff.mp ho
  have hf : coeff p = localCoeff p 1 := by simpa using coeff_primePow hp 1
  have hh := (weightedCoeff_mul false 1).map_one
  simp [hh, weightedCoeff_apply, hf, coeff_primePow hp 2, localCoeff, ho, mainFactor]
  field_simp
  ring

private lemma errorEuler (z : ℕ) :
    (∑ d ∈ (squareProduct (oddPrimes z)).divisors, |coeff d| / (d : ℝ) ^ (3 / 5 : ℝ)) =
    ∏ p ∈ oddPrimes z, errorFactor p := by
  change (∑ d ∈ (squareProduct (oddPrimes z)).divisors, weightedCoeff true (3/5) d) = _
  rw [divisorEuler _ (weightedCoeff_mul _ _) _ (fun p h => (mem_oddPrimes.mp h).2.1)]
  apply Finset.prod_congr rfl
  intro p h
  obtain ⟨_, hp, ho⟩ := mem_oddPrimes.mp h
  have hr : (2 : ℝ) < p := by exact_mod_cast hp.odd_iff.mp ho
  have hf : coeff p = localCoeff p 1 := by simpa using coeff_primePow hp 1
  have hh := (weightedCoeff_mul true (3/5)).map_one
  rw [hh, weightedCoeff_apply, weightedCoeff_apply, hf, coeff_primePow hp 2]
  have h1 : 0 ≤ 2 / ((p : ℝ) - 2) := by positivity
  have h2 : 0 ≤ (p : ℝ) / ((p : ℝ) - 2) := by positivity
  have eq1 : localCoeff p 1 = 2 / ((p : ℝ) - 2) := by simp [localCoeff, ho]
  have eq2 : localCoeff p 2 = -((p : ℝ) / ((p : ℝ) - 2)) := by simp [localCoeff, ho, neg_div]
  simp only [ite_true, eq1, eq2, abs_neg, abs_of_nonneg h1, abs_of_nonneg h2, Nat.cast_pow,
    errorFactor, Real.rpow_pow_comm (Nat.cast_nonneg p : 0 ≤ (p : ℝ))]

private def oddCount (z d : ℕ) : ℕ := (z + d - 1) / (2*d)

private lemma oddCount_lt {z d j : ℕ} (hz : 0 < z) (hd : 0 < d) :
    j < oddCount z d ↔ d * (2*j+1) < z := by
  rw [oddCount, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by omega : 0 < 2*d)]
  change (j+1)*(2*d) ≤ z+d-1 ↔ d*(2*j+1) < z
  have he : (j+1) * (2*d) = d*(2*j+1) + d := by ring
  omega

private lemma oddCount_card {z d : ℕ} (hz : 0 < z) (hd : 0 < d) :
    #((Ioc 0 z).filter fun m => d*m < z ∧ Odd m) = oddCount z d := by
  let emb : ℕ ↪ ℕ := ⟨fun j => 2*j+1, by intro x y h; change 2*x+1 = 2*y+1 at h; omega⟩
  have he : (range (oddCount z d)).map emb = (Ioc 0 z).filter (fun m => d*m < z ∧ Odd m) := by
    ext m
    have hemb : ∀ j, emb j = 2*j+1 := fun _ => rfl
    simp only [Finset.mem_map, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc, hemb]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hm := (oddCount_lt hz hd).mp hj
      have hb : 2*j+1 ≤ d*(2*j+1) := by
        simpa using Nat.mul_le_mul_right (2*j+1) (show 1 ≤ d by omega)
      exact ⟨⟨by omega, (hb.trans hm.le)⟩, hm, ⟨j, rfl⟩⟩
    · rintro ⟨_, hlt, ho⟩
      obtain ⟨j, rfl⟩ := ho.exists_bit1
      exact ⟨j, (oddCount_lt hz hd).mpr hlt, rfl⟩
  rw [← he, Finset.card_map, Finset.card_range]

private lemma oddCount_zero {z d : ℕ} (hd : 0 < d) (hz : z ≤ d) : oddCount z d = 0 := by
  unfold oddCount
  apply Nat.div_eq_of_lt
  omega

private lemma oddCount_error {z d : ℕ} (hz : 0 < z) (hd : 0 < d) :
    |(oddCount z d : ℝ) - ((z : ℝ) / (2*(d : ℝ)))| ≤
      1/2 * ((z : ℝ) / (d : ℝ)) ^ (3/5 : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hzR : (0 : ℝ) ≤ z := by positivity
  have hr : 0 ≤ (z : ℝ) / (d : ℝ) := div_nonneg hzR hdR.le
  by_cases hsmall : z ≤ d
  · have h1 : (z : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hdR).mpr (by exact_mod_cast hsmall)
    have h := Real.rpow_le_rpow_of_exponent_ge' hr h1 (by norm_num : (0:ℝ) ≤ 3/5)
      (by norm_num : (3/5:ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    rw [oddCount_zero hd hsmall, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    rw [show (z : ℝ) / (2 * (d : ℝ)) = 1/2 * ((z : ℝ)/(d : ℝ)) by ring]
    gcongr
  · have h1 : 1 ≤ (z : ℝ) / (d : ℝ) := (one_le_div hdR).mpr (by exact_mod_cast Nat.le_of_lt (by omega : d < z))
    have hr1 : 1 ≤ ((z : ℝ) / d) ^ (3/5 : ℝ) :=
      Real.one_le_rpow h1 (by norm_num)
    apply (show _ ≤ (1/2 : ℝ) from ?_).trans (by linarith)
    have hup := Nat.div_mul_le_self (z+d-1) (2*d)
    have hlo := Nat.lt_mul_div_succ (z+d-1) (b := 2*d) (by omega)
    change oddCount z d * (2*d) ≤ z+d-1 at hup
    change z+d-1 < 2*d * (oddCount z d+1) at hlo
    rw [Nat.mul_add, Nat.mul_one] at hlo
    have hi : z+d ≤ 2*d*oddCount z d + 2*d := by omega
    have hs : oddCount z d * (2*d) ≤ z+d := hup.trans (Nat.sub_le ..)
    have hi' : (z : ℝ)+d ≤ 2*(d : ℝ)*(oddCount z d : ℝ)+2*(d : ℝ) := by exact_mod_cast hi
    have hs' : (oddCount z d : ℝ)*(2*(d : ℝ)) ≤ z+d := by exact_mod_cast hs
    have hh : (0:ℝ) < 2*(d : ℝ) := by positivity
    apply abs_le.mpr
    constructor
    · have hb : (z : ℝ) / (2*d) ≤ (oddCount z d : ℝ) + 1/2 := by
        apply (div_le_iff₀ hh).mpr
        nlinarith only [hi']
      linarith only [hb]
    · have hb : (oddCount z d : ℝ) - 1/2 ≤ (z : ℝ) / (2*d) := by
        apply (le_div_iff₀ hh).mpr
        nlinarith only [hs']
      linarith only [hb]

private lemma convolutionSum {z : ℕ} (hz : 0 < z) :
    (∑ n ∈ range z, targetWeight n) = ∑ d ∈ Ioc 0 z, coeff d * (oddCount z d : ℝ) := by
  classical
  let pairs := Ioc 0 z ×ˢ Ioc 0 z
  have hpair {n : ℕ} (hn : n ≤ z) :
      n.divisorsAntidiagonal = pairs.filter (fun pair => pair.1*pair.2=n) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · ext pair
      rcases pair with ⟨a,b⟩
      simp [pairs, Finset.mem_Ioc, mul_eq_zero]
      omega
    · exact Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn0 hn
  calc
    _ = ∑ n ∈ range z, ∑ pair ∈ pairs, if pair.1*pair.2=n then coeff pair.1*oddUnit pair.2 else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← convolution, ArithmeticFunction.mul_apply, hpair (Nat.le_of_lt (mem_range.mp hn)),
        Finset.sum_filter]
    _ = ∑ pair ∈ pairs, if pair.1*pair.2<z then coeff pair.1*oddUnit pair.2 else 0 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_range]
    _ = _ := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro d hd
      simp only [oddUnit_apply, mul_ite, mul_one, mul_zero, ← ite_and, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, oddCount_card hz (Finset.mem_Ioc.mp hd).1]
      ring

private lemma convolutionDivisors {z : ℕ} (hz : 0 < z) :
    (∑ n ∈ range z, targetWeight n) =
      ∑ d ∈ (squareProduct (oddPrimes z)).divisors, coeff d * (oddCount z d : ℝ) := by
  classical
  rw [convolutionSum hz]
  let dset := (squareProduct (oddPrimes z)).divisors
  let f : ℕ → ℝ := fun d => coeff d * (oddCount z d : ℝ)
  change ∑ d ∈ Ioc 0 z, f d = ∑ d ∈ dset, f d
  calc
    _ = ∑ d ∈ Ioc 0 z ∩ dset, f d := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro d hd hmem
      have hpd := (Finset.mem_Ioc.mp hd).1
      by_cases hdz : d < z
      · have he : coeff d = 0 := by
          by_contra hn
          exact hmem (Finset.mem_inter.mpr ⟨hd, coeff_support hdz hn⟩)
        simp [f, he]
      · simp [f, oddCount_zero hpd (Nat.le_of_not_gt hdz)]
    _ = _ := by
      apply Finset.sum_subset Finset.inter_subset_right
      intro d hd hmem
      have hpd := Nat.pos_of_mem_divisors hd
      have hzd : z ≤ d := by
        by_contra! hlt
        exact hmem (Finset.mem_inter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpd,hlt.le⟩,hd⟩)
      simp [f, oddCount_zero hpd hzd]

private def tailPrimes (z : ℕ) : Finset ℕ := (oddPrimes z).filter (601 ≤ ·)

private def residues : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

private lemma primeTailSum (z : ℕ) (r : ℝ) (hr : r < -1) :
    (∑ p ∈ tailPrimes z, (p : ℝ)^r) ≤ (571 : ℝ)^(r+1) / ((15/4) * -(r+1)) := by
  let f : ℝ → ℝ := fun t => (30*t+571)^r
  let index : ℕ → ℕ × ℕ := fun p => (p/30-20, p % 30)
  have hres (p : ℕ) (hp : p ∈ tailPrimes z) : p % 30 ∈ residues := by
    obtain ⟨hp0, hlow⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hprime, hodd⟩ := mem_oddPrimes.mp hp0
    have hd3 : ¬ 3 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hprime).mp hd with h | h <;> omega
    have hd5 : ¬ 5 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hprime).mp hd with h | h <;> omega
    rw [Nat.dvd_iff_mod_eq_zero] at hd3 hd5
    rw [Nat.odd_iff] at hodd
    have htwo : (p % 30) % 2 = 1 := (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 30)).trans hodd
    have hthree : (p % 30) % 3 ≠ 0 := fun hh => hd3 ((Nat.mod_mod_of_dvd p (by decide : 3 ∣ 30)).symm.trans hh)
    have hfive : (p % 30) % 5 ≠ 0 := fun hh => hd5 ((Nat.mod_mod_of_dvd p (by decide : 5 ∣ 30)).symm.trans hh)
    have hsmall : ∀ r : Fin 30, r.val % 2 = 1 → r.val % 3 ≠ 0 → r.val % 5 ≠ 0 → r.val ∈ residues := by
      decide +kernel
    exact hsmall ⟨p % 30, Nat.mod_lt p (by decide : 0 < 30)⟩ htwo hthree hfive
  have hsum : (∑ p ∈ tailPrimes z, (p : ℝ)^r) ≤
      8 * ∑ i ∈ range z, f (0 + ↑(i+1)) := by
    calc
      _ ≤ ∑ ij ∈ range z ×ˢ residues, f (0 + ↑(ij.1+1)) := by
        apply Finset.sum_le_sum_of_injOn index
        · intro p hp q hq he
          have hlo := (Finset.mem_filter.mp hp).2
          have hlo' := (Finset.mem_filter.mp hq).2
          have hfst := congrArg Prod.fst he
          have hmod : p % 30 = q % 30 := congrArg Prod.snd he
          change p/30-20=q/30-20 at hfst
          have hqut : p/30 = q/30 := by omega
          calc
            p = p % 30 + 30*(p/30) := (Nat.mod_add_div p 30).symm
            _ = q % 30 + 30*(q/30) := by rw [hmod, hqut]
            _ = q := Nat.mod_add_div q 30
        · intro ij h
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
          have hpz := (mem_oddPrimes.mp (Finset.mem_filter.mp hp).1).1
          apply Finset.mem_product.mpr
          change (p/30-20 ∈ range z) ∧ (p % 30 ∈ residues)
          simp only [Finset.mem_range]
          exact ⟨by omega, hres p hp⟩
        · intro p hp
          have hlo := (Finset.mem_filter.mp hp).2
          have hgrid : 571+30*((index p).1+1) ≤ p := by
            change 571+30*(p/30-20+1) ≤ p
            have hr := hres p hp
            simp only [residues, Finset.mem_insert, Finset.mem_singleton] at hr
            have hd := Nat.mod_add_div p 30
            omega
          have hg : 30*((index p).1+1:ℕ)+571 ≤ p := by omega
          rw [zero_add]
          apply Real.rpow_le_rpow_of_nonpos
          · positivity
          · exact_mod_cast hg
          · linarith
        · intro ij _ _
          dsimp [f]
          positivity
      _ = _ := by
        rw [Finset.sum_product, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hc : residues.card = 8 := by decide
        simp [Finset.sum_const, nsmul_eq_mul, hc]
  have hant : AntitoneOn f (Set.Icc (0:ℝ) (0+(z:ℝ))) := by
    intro x hx y hy hxy
    apply Real.rpow_le_rpow_of_nonpos
    · linarith [hx.1]
    · linarith
    · linarith
  have hint := hant.sum_le_integral
  refine hsum.trans ((mul_le_mul_of_nonneg_left hint (by norm_num : (0:ℝ) ≤ 8)).trans ?_)
  have hchange : (∫ x in (0:ℝ)..0+(z:ℝ), f x) =
      (30:ℝ)⁻¹ * ∫ x in (571:ℝ)..30*(z:ℝ)+571, x^r := by
    simpa only [mul_zero, zero_add, smul_eq_mul] using
      (intervalIntegral.integral_comp_mul_add (f := fun x : ℝ => x^r) (a := (0:ℝ)) (b := (z:ℝ))
        (c := (30:ℝ)) (by norm_num) (571:ℝ))
  rw [hchange]
  rw [integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
  · have hr' : 0 < -(r+1) := by linarith
    have hpos : 0 ≤ (30*(z:ℝ)+571)^(r+1) := by positivity
    have hrew : 8*((30:ℝ)⁻¹ * (((30*(z:ℝ)+571)^(r+1) - 571^(r+1))/(r+1))) =
        (571^(r+1) - (30*(z:ℝ)+571)^(r+1)) / ((15/4) * -(r+1)) := by
      have hn : r+1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith only [hpos]) (by positivity)
  · have h : (571:ℝ) ≤ 30*(z:ℝ)+571 := by
      linarith [(Nat.cast_nonneg z : (0:ℝ) ≤ z)]
    rw [Set.uIcc_of_le h]
    simp

private lemma le_fifthRoot {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^5 ≤ y) :
    x ≤ y ^ (1/5 : ℝ) := by
  rw [show (1/5 : ℝ) = (5:ℝ)⁻¹ by norm_num]
  apply (Real.le_rpow_inv_iff_of_pos hx hy (by norm_num : (0:ℝ) < 5)).mpr
  rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact h

private lemma pRatio {p : ℕ} (hp : 601 ≤ p) :
    (p : ℝ) / ((p : ℝ)-2) ≤ 1004/1000 := by
  have hr : (601:ℝ) ≤ p := by exact_mod_cast hp
  apply (div_le_iff₀ (by linarith : 0 < (p:ℝ)-2)).mpr
  linarith

private lemma mainTail (z : ℕ) :
    (∑ p ∈ tailPrimes z, (mainFactor p - 1)) ≤ (47/100000 : ℝ) := by
  have h := primeTailSum z (-2) (by norm_num)
  have ht : (∑ p ∈ tailPrimes z, (p:ℝ)^(-2 : ℝ)) ≤ (4/8565 : ℝ) := by
    convert h using 1
    rw [show (-2 : ℝ) + 1 = -(1:ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_one]
    norm_num
  calc
    _ ≤ ∑ p ∈ tailPrimes z, (1004/1000 : ℝ) * (p : ℝ)^(-2 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hr : (601:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      calc
        _ = ((p : ℝ) / ((p : ℝ)-2)) * (p : ℝ)^(-2 : ℝ) := by
          rw [show (-2:ℝ) = -(2:ℝ) by norm_num, Real.rpow_neg (by positivity)]
          rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, mainFactor]
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pRatio (Finset.mem_filter.mp hp).2) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left ht (by norm_num : 0 ≤ (1004/1000 : ℝ))]

set_option maxHeartbeats 800000 in
private lemma errorTail (z : ℕ) :
    (∑ p ∈ tailPrimes z, (errorFactor p - 1)) ≤ (101/250 : ℝ) := by
  let u := (571:ℝ)^(1/5 : ℝ)
  have hu : (7/2:ℝ) ≤ u := le_fifthRoot (by norm_num) (by norm_num) (by norm_num)
  have h8 := primeTailSum z (-8/5) (by norm_num)
  have h6 := primeTailSum z (-6/5) (by norm_num)
  have h8' : (∑ p ∈ tailPrimes z, (p:ℝ)^(-8/5 : ℝ)) ≤ (1/((7/2 : ℝ)^3))/((15/4)*(3/5)) := by
    rw [show (-8/5:ℝ)+1 = -((1/5)*((3:ℕ):ℝ)) by norm_num, neg_neg,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 571),
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 571), Real.rpow_natCast] at h8
    rw [show (1/5:ℝ)*((3:ℕ):ℝ) = 3/5 by norm_num] at h8
    refine h8.trans (div_le_div_of_nonneg_right ?_ (by norm_num : (0:ℝ) ≤ (15/4)*(3/5)))
    simpa only [one_div, u] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(7/2)^3)
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/2) hu 3)
  have h6' : (∑ p ∈ tailPrimes z, (p:ℝ)^(-6/5 : ℝ)) ≤ (1/(7/2 : ℝ))/((15/4)*(1/5)) := by
    rw [show (-6/5:ℝ)+1 = -(1/5:ℝ) by norm_num, neg_neg,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 571)] at h6
    refine h6.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    simpa only [one_div, u] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7/2) hu
  calc
    _ ≤ ∑ p ∈ tailPrimes z, (1004/1000 : ℝ) *
        (2 * (p:ℝ)^(-8/5 : ℝ) + (p:ℝ)^(-6/5 : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hr : (601:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      have hp0 : (0:ℝ) < p := by linarith
      calc
        _ = ((p : ℝ) / ((p : ℝ)-2)) *
            (2 * (p:ℝ)^(-8/5 : ℝ) + (p:ℝ)^(-6/5 : ℝ)) := by
          rw [show (-8/5:ℝ) = -((3/5:ℝ)+1) by norm_num,
            show (-6/5:ℝ) = -((3/5:ℝ)*((2:ℕ):ℝ)) by norm_num, Real.rpow_neg hp0.le,
            Real.rpow_neg hp0.le, Real.rpow_add hp0, Real.rpow_one,
            Real.rpow_mul hp0.le, Real.rpow_natCast, errorFactor]
          have hpow : 0 < (p:ℝ)^(3/5:ℝ) := by positivity
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pRatio (Finset.mem_filter.mp hp).2) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith only [h8', h6']

private lemma prod_le_inv_one_sub {s : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ p ∈ s, 0 ≤ f p) (hs : ∑ p ∈ s, f p < 1) :
    (∏ p ∈ s, (1+f p)) ≤ 1 / (1 - ∑ p ∈ s, f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 := hf a (Finset.mem_insert_self ..)
    have hx : ∀ p ∈ s, 0 ≤ f p := fun p h => hf p (Finset.mem_insert_of_mem h)
    have hsum : 0 ≤ ∑ p ∈ s, f p := Finset.sum_nonneg hx
    rw [Finset.sum_insert ha] at hs ⊢
    rw [Finset.prod_insert ha]
    have hls : ∑ p ∈ s, f p < 1 := by linarith
    refine (mul_le_mul_of_nonneg_left (ih hx hls) (by linarith : 0 ≤ 1+f a)).trans ?_
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by linarith : 0 < 1-∑ p ∈ s, f p) (by linarith : 0 < 1-(f a + ∑ p ∈ s, f p))).mpr
    have hm := mul_nonneg ha0 (add_nonneg ha0 hsum)
    nlinarith only [hm]

private noncomputable def factorAt (absolute : Bool) (p : ℕ) : ℝ :=
  if absolute then errorFactor p else mainFactor p

private lemma one_le_factorAt (absolute : Bool) {p : ℕ} (hp : 3 ≤ p) : 1 ≤ factorAt absolute p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  cases absolute <;> simp only [factorAt, errorFactor, mainFactor, Bool.false_eq_true, ite_false, ite_true]
  · have : 0 ≤ 1/((p:ℝ)*((p:ℝ)-2)) := by positivity
    linarith
  · have h1 : 0 ≤ 2/((p:ℝ)-2)/(p:ℝ)^(3/5:ℝ) := by positivity
    have h2 : 0 ≤ (p:ℝ)/((p:ℝ)-2)/((p:ℝ)^(3/5:ℝ))^(2:ℕ) := by positivity
    linarith

private def rootSearch (target : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | steps+1, lo, hi =>
    let mid := (lo+hi)/2
    if mid^5 ≤ target then rootSearch target steps mid hi else rootSearch target steps lo mid

private lemma rootSearch_spec (target steps lo hi : ℕ) (hlo : lo^5 ≤ target) (horder : lo ≤ hi) :
    lo ≤ rootSearch target steps lo hi ∧ (rootSearch target steps lo hi)^5 ≤ target := by
  induction steps generalizing lo hi with
  | zero => exact ⟨le_rfl, hlo⟩
  | succ steps ih =>
    rw [rootSearch]
    let mid := (lo+hi)/2
    have hloMid : lo ≤ mid := by dsimp [mid]; omega
    have hhiMid : mid ≤ hi := by dsimp [mid]; omega
    change lo ≤ (if mid^5 ≤ target then rootSearch target steps mid hi else rootSearch target steps lo mid) ∧
      (if mid^5 ≤ target then rootSearch target steps mid hi else rootSearch target steps lo mid)^5 ≤ target
    by_cases h : mid^5 ≤ target
    · simp only [ite_eq_left h]
      obtain ⟨hl, hpow⟩ := ih mid hi h hhiMid
      exact ⟨hloMid.trans hl, hpow⟩
    · simp only [ite_eq_right h]
      exact ih lo mid hlo hloMid

private def scaledRoot (p : ℕ) : ℕ :=
  if p = 0 then 0 else rootSearch (p^3 * 10000^5) 23 1 (p*10000)

private lemma scaledRoot_spec {p : ℕ} (hp : 0 < p) :
    1 ≤ scaledRoot p ∧ (scaledRoot p)^5 ≤ p^3 * 10000^5 := by
  rw [scaledRoot, ite_eq_right hp.ne']
  apply rootSearch_spec
  · exact Nat.succ_le_of_lt (by positivity)
  · exact Nat.succ_le_of_lt (by positivity)

private lemma scaledRoot_pos {p : ℕ} (hp : 3 ≤ p) : 0 < scaledRoot p := by
  exact (scaledRoot_spec (by omega : 0 < p)).1

private lemma scaledRoot_lower (p : ℕ) : (scaledRoot p : ℝ)/10000 ≤ (p:ℝ)^(3/5:ℝ) := by
  have h : (scaledRoot p)^5 ≤ p^3 * 10000^5 := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [scaledRoot]
    · exact (scaledRoot_spec hp).2
  have hc : (scaledRoot p : ℝ)^5 ≤ (p:ℝ)^3 * (10000:ℝ)^5 := by exact_mod_cast h
  rw [show (3/5:ℝ) = ((3:ℕ):ℝ)*(1/5:ℝ) by norm_num,
    Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  apply le_fifthRoot (by positivity) (by positivity)
  rw [div_pow]
  exact (div_le_iff₀ (by norm_num)).mpr hc

private def factorNumerator (absolute : Bool) (p : ℕ) : ℕ :=
  if absolute then
    (p-2)*(scaledRoot p)^2 + 2*10000*scaledRoot p + p*10000^2
  else p*(p-2)+1

private def factorDenominator (absolute : Bool) (p : ℕ) : ℕ :=
  if absolute then (p-2)*(scaledRoot p)^2 else p*(p-2)

private lemma factorDenominator_pos (absolute : Bool) {p : ℕ} (hp : 3 ≤ p) :
    0 < factorDenominator absolute p := by
  have : 0 < p-2 := by omega
  have : 0 < p := by omega
  have := scaledRoot_pos hp
  cases absolute <;> simp only [factorDenominator, Bool.false_eq_true, ite_false, ite_true] <;> positivity

private lemma factor_rational_upper (absolute : Bool) {p : ℕ} (hp : 3 ≤ p) :
    factorAt absolute p ≤ (factorNumerator absolute p : ℝ)/factorDenominator absolute p := by
  have hpR : (2:ℝ) < p := by exact_mod_cast hp
  have hroot : (0:ℝ) < scaledRoot p := by exact_mod_cast scaledRoot_pos hp
  have hsub := Nat.cast_sub (R := ℝ) (show 2 ≤ p by omega)
  cases absolute
  · simp [factorAt, mainFactor, factorNumerator, factorDenominator, hsub]
    field_simp
    norm_num
  · simp only [factorAt, errorFactor, factorNumerator, factorDenominator, ite_true,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hsub, Nat.cast_ofNat]
    calc
      _ ≤ 1 + (2 / ((p : ℝ) - 2)) / ((scaledRoot p : ℝ)/10000) +
          ((p : ℝ) / ((p : ℝ) - 2)) / (((scaledRoot p : ℝ)/10000)) ^ (2 : ℕ) := by
        have h := scaledRoot_lower p
        gcongr
      _ = _ := by field_simp

private def primeTest (p : ℕ) : Bool :=
  decide (3 ≤ p) && (Nat.mod p 2 == 1) && (p.minFac == p)

private lemma primeTest_iff {p : ℕ} : primeTest p = true ↔ p.Prime ∧ Odd p := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨hthree, hodd⟩, hmin⟩
    exact ⟨Nat.prime_def_minFac.mpr ⟨by omega, hmin⟩, Nat.odd_iff.mpr hodd⟩
  · rintro ⟨hp, ho⟩
    exact ⟨⟨hp.odd_iff.mp ho, Nat.odd_iff.mp ho⟩, hp.minFac_eq⟩

private def ceilQuotient (n d : ℕ) : ℕ := (n+d-1)/d

private lemma le_ceilQuotient_mul (n d : ℕ) (hd : 0 < d) : n ≤ ceilQuotient n d * d := by
  have h := Nat.lt_mul_div_succ (n+d-1) hd
  change n+d-1 < d*(ceilQuotient n d + 1) at h
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d (ceilQuotient n d)] at h
  omega

private def fixedScale : ℕ := 10^10

private def productUpper (absolute : Bool) : ℕ → ℕ
  | 0 => fixedScale
  | p+1 =>
    if primeTest p then
      ceilQuotient (productUpper absolute p * factorNumerator absolute p) (factorDenominator absolute p)
    else productUpper absolute p

private lemma productUpper_spec (absolute : Bool) (n : ℕ) :
    (∏ p ∈ oddPrimes n, factorAt absolute p) ≤ (productUpper absolute n : ℝ)/fixedScale := by
  have hs : (0:ℝ) < fixedScale := by norm_num [fixedScale]
  induction n with
  | zero => simp [oddPrimes, productUpper, fixedScale]
  | succ p ih =>
    by_cases h : p.Prime ∧ Odd p
    · have ht : primeTest p = true := primeTest_iff.mpr h
      have hp : 3 ≤ p := h.1.odd_iff.mp h.2
      have hD := factorDenominator_pos absolute hp
      have hDR : (0:ℝ) < factorDenominator absolute p := by exact_mod_cast hD
      rw [productUpper, ite_eq_left ht, oddPrimes, Finset.range_add_one, Finset.filter_insert,
        ite_eq_left h, Finset.prod_insert (by simp)]
      change factorAt absolute p * (∏ q ∈ oddPrimes p, factorAt absolute q) ≤ _
      rw [mul_comm]
      refine (mul_le_mul ih (factor_rational_upper absolute hp)
        (zero_le_one.trans (one_le_factorAt absolute hp)) (by positivity)).trans ?_
      rw [div_mul_div_comm, mul_comm (fixedScale : ℝ), ← div_div]
      apply div_le_div_of_nonneg_right _ hs.le
      apply (div_le_iff₀ hDR).mpr
      exact_mod_cast le_ceilQuotient_mul (productUpper absolute p * factorNumerator absolute p)
        (factorDenominator absolute p) hD
    · have ht : ¬primeTest p = true := fun hh => h (primeTest_iff.mp hh)
      rw [productUpper, ite_eq_right ht, oddPrimes, Finset.range_add_one, Finset.filter_insert, ite_eq_right h]
      exact ih

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma fixed_main : productUpper false 601 ≤ 15144400000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma fixed_error : productUpper true 601 ≤ 107450000000 := by decide +kernel

private lemma full_product_upper (absolute : Bool) (z : ℕ) (q : ℝ)
    (hq : q < 1) (ht : (∑ p ∈ tailPrimes z, (factorAt absolute p-1)) ≤ q) :
    (∏ p ∈ oddPrimes z, factorAt absolute p) ≤
      ((productUpper absolute 601 : ℝ)/fixedScale) * (1/(1-q)) := by
  classical
  let small := oddPrimes z ∩ oddPrimes 601
  have hsmall : small ⊆ oddPrimes z := Finset.inter_subset_left
  have htail : oddPrimes z \ small = tailPrimes z := by
    ext p
    constructor
    · intro h
      obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp h
      refine Finset.mem_filter.mpr ⟨hp, ?_⟩
      by_contra! hl
      exact hn (Finset.mem_inter.mpr ⟨hp, mem_oddPrimes.mpr ⟨hl, (mem_oddPrimes.mp hp).2⟩⟩)
    · intro h
      obtain ⟨hp, hl⟩ := Finset.mem_filter.mp h
      refine Finset.mem_sdiff.mpr ⟨hp, ?_⟩
      intro hh
      exact Nat.not_lt_of_ge hl (mem_oddPrimes.mp (Finset.mem_inter.mp hh).2).1
  have hfactor (p : ℕ) (hp : p ∈ oddPrimes z) : 1 ≤ factorAt absolute p := by
    obtain ⟨_, hP, hO⟩ := mem_oddPrimes.mp hp
    exact one_le_factorAt absolute (hP.odd_iff.mp hO)
  have htailPos (p : ℕ) (hp : p ∈ tailPrimes z) : 0 ≤ factorAt absolute p-1 :=
    sub_nonneg.mpr (hfactor p (Finset.mem_filter.mp hp).1)
  have htailProd : (∏ p ∈ tailPrimes z, factorAt absolute p) ≤ 1/(1-q) := by
    have hb := prod_le_inv_one_sub htailPos (ht.trans_lt hq)
    have h : ∀ p, 1+(factorAt absolute p-1) = factorAt absolute p := by intro p; ring
    simp_rw [h] at hb
    refine hb.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hsmallProd : (∏ p ∈ small, factorAt absolute p) ≤ (productUpper absolute 601 : ℝ)/fixedScale := by
    refine (Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right ?_ ?_).trans
      (productUpper_spec absolute 601)
    · intro p hp
      exact zero_le_one.trans (hfactor p (Finset.mem_inter.mp hp).1)
    · intro p hp _
      obtain ⟨_, hP, hO⟩ := mem_oddPrimes.mp hp
      exact one_le_factorAt absolute (hP.odd_iff.mp hO)
  rw [← Finset.prod_sdiff hsmall, htail, mul_comm]
  refine mul_le_mul hsmallProd htailProd (Finset.prod_nonneg fun p hp => ?_) (by positivity)
  exact zero_le_one.trans (hfactor p (Finset.mem_filter.mp hp).1)

private lemma full_main (z : ℕ) : (∏ p ∈ oddPrimes z, mainFactor p) ≤ (15152/10000 : ℝ) := by
  refine (full_product_upper false z (47/100000) (by norm_num) (mainTail z)).trans ?_
  have h : (productUpper false 601 : ℝ) ≤ 15144400000 := by exact_mod_cast fixed_main
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (by positivity))
    (by norm_num : 0 ≤ (1:ℝ)/(1-47/100000))).trans ?_
  norm_num [fixedScale]

private lemma full_error (z : ℕ) : (∏ p ∈ oddPrimes z, errorFactor p) ≤ (181/10 : ℝ) := by
  refine (full_product_upper true z (101/250) (by norm_num) (errorTail z)).trans ?_
  have h : (productUpper true 601 : ℝ) ≤ 107450000000 := by exact_mod_cast fixed_error
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (by positivity))
    (by norm_num : 0 ≤ (1:ℝ)/(1-101/250))).trans ?_
  norm_num [fixedScale]

private lemma sum_bound {z : ℕ} (hz : 0 < z) :
    (∑ n ∈ range z, targetWeight n) ≤
      (z:ℝ)/2 * (∏ p ∈ oddPrimes z, mainFactor p) +
      (z:ℝ)^(3/5:ℝ)/2 * (∏ p ∈ oddPrimes z, errorFactor p) := by
  rw [convolutionDivisors hz, ← mainEuler, ← errorEuler, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  have hdN : 0 < d := Nat.pos_of_mem_divisors hd
  have hdR : (0:ℝ) < d := by exact_mod_cast hdN
  have h := oddCount_error hz hdN
  rw [Real.div_rpow (by positivity) hdR.le] at h
  calc
    _ = (z:ℝ)/2 * (coeff d/(d:ℝ)) +
        coeff d*((oddCount z d : ℝ)-(z:ℝ)/(2*(d:ℝ))) := by
      field_simp
      ring
    _ ≤ _ := by
      apply add_le_add_right
      calc
        _ ≤ |coeff d * ((oddCount z d : ℝ)-(z:ℝ)/(2*(d:ℝ)))| := le_abs_self _
        _ ≤ |coeff d| * (1/2*((z:ℝ)^(3/5:ℝ)/(d:ℝ)^(3/5:ℝ))) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ = _ := by ring

private lemma decay_bound {z : ℕ} (hz : 10^9 ≤ z) :
    (z : ℝ)^(-2/5:ℝ) ≤ 252/10^6 := by
  have hbase : (10:ℝ)^9 ≤ z := by exact_mod_cast hz
  refine (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 10^9) hbase (by norm_num)).trans ?_
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ) < 5)).mp
  rw [← Real.rpow_mul (by norm_num : 0 ≤ (10:ℝ)^9), show (-2/5:ℝ)*5 = -(2:ℝ) by norm_num,
    Real.rpow_neg (by norm_num), show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_num

private lemma upper (z : ℕ) (hz : 10^9 ≤ z) : (∑ n ∈ range z, targetWeight n) ≤ 76/100 * (z:ℝ) := by
  have hzN : 0 < z := by omega
  have hzR : (0:ℝ) < z := by exact_mod_cast hzN
  have h := sum_bound hzN
  have h1 := add_le_add (mul_le_mul_of_nonneg_left (full_main z) (by positivity : 0 ≤ (z:ℝ)/2))
    (mul_le_mul_of_nonneg_left (full_error z) (by positivity : 0 ≤ (z:ℝ)^(3/5:ℝ)/2))
  have he : (z:ℝ)^(3/5:ℝ) = (z:ℝ)*(z:ℝ)^(-2/5:ℝ) := by
    rw [show (3/5:ℝ) = 1+(-2/5) by norm_num, Real.rpow_add hzR, Real.rpow_one]
  have hb := mul_le_mul_of_nonneg_left (decay_bound hz) hzR.le
  rw [← he] at hb
  linarith only [h.trans h1, hb]

end SelbergTwinSUpperAux

theorem Conjectures.Goldbach.SelbergTwinSUpper : (∀ z : ℕ, 10 ^ 9 ≤ z → ∑ k ∈ (Finset.range z).filter (fun k => Odd k ∧ Squarefree k), ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 2) ≤ 76 / 100 * (z : ℝ)) := by
  intro z hz
  rw [Finset.sum_filter]
  exact SelbergTwinSUpperAux.upper z hz
