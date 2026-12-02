import Mathlib

namespace Conjectures.OddPerfect.SingleDeficitSeeds_aux

open Finset

def HasOddDivisor (j p : ℕ) : Prop :=
  ∃ d, d ∣ p - 1 ∧ Odd d ∧ j < d

lemma summable_bad (j : ℕ) :
    Summable (fun p : {p : Nat.Primes // ¬ HasOddDivisor j p} =>
      (1 : ℝ) / (p.val : ℕ)) := by
  classical
  let B := {p : Nat.Primes // ¬ HasOddDivisor j p}
  have rep (p : B) : ∃ t u : ℕ, u ≤ j ∧ 0 < u ∧ (p.val : ℕ) = 2 ^ t * u + 1 := by
    obtain ⟨t, u, hu, heq⟩ := Nat.exists_eq_two_pow_mul_odd
      (show (p.val : ℕ) - 1 ≠ 0 by have := p.val.property.two_le; omega)
    have hd : u ∣ (p.val : ℕ) - 1 := by rw [heq]; exact dvd_mul_left _ _
    have hsmall : u ≤ j := by
      by_contra h
      exact p.property ⟨u, hd, hu, by omega⟩
    have hpos : 0 < u := by
      rcases hu with ⟨k, hk⟩
      omega
    exact ⟨t, u, hsmall, hpos, by have := p.val.property.two_le; omega⟩
  choose t u hu hupos hrep using rep
  let enc : B → Fin (j + 1) × ℕ := fun p => (⟨u p, Nat.lt_succ_of_le (hu p)⟩, t p)
  have hinj : Function.Injective enc := by
    intro p q hpq
    have ht : t p = t q := congrArg Prod.snd hpq
    have hu' : u p = u q := congrArg (fun z : Fin (j + 1) × ℕ => z.1.val) hpq
    apply Subtype.ext
    apply Subtype.ext
    calc
      (p.val : ℕ) = 2 ^ t p * u p + 1 := hrep p
      _ = 2 ^ t q * u q + 1 := by rw [ht, hu']
      _ = (q.val : ℕ) := (hrep q).symm
  have hmajor : Summable (fun z : Fin (j + 1) × ℕ => (1 / (2 : ℝ)) ^ z.2) := by
    exact (summable_prod_of_nonneg (fun _ => by positivity)).2
      ⟨fun _ => summable_geometric_two,
        summable_of_ne_finset_zero (s := univ) (by simp)⟩
  apply (hmajor.comp_injective hinj).of_nonneg_of_le (fun _ => by positivity)
  intro p
  change 1 / ((p.val : ℕ) : ℝ) ≤ (1 / (2 : ℝ)) ^ t p
  rw [one_div_pow]
  apply one_div_le_one_div_of_le (by positivity)
  have hnat : 2 ^ t p ≤ (p.val : ℕ) := by
    rw [hrep p]
    have := Nat.mul_le_mul_left (2 ^ t p) (hupos p)
    omega
  exact_mod_cast hnat

def Good (j c p : ℕ) : Prop := p.Prime ∧ c < p ∧ HasOddDivisor j p

noncomputable local instance (j c p : ℕ) : Decidable (Good j c p) := Classical.propDecidable _

lemma not_summable_good (j c : ℕ) :
    ¬ Summable (fun p : ℕ => if Good j c p then (1 : ℝ) / p else 0) := by
  classical
  intro hg
  have hb : Summable (fun p : ℕ =>
      if p.Prime then (if ¬ HasOddDivisor j p then (1 : ℝ) / p else 0) else 0) := by
    apply (Nat.Primes.summable_iff_summable_ite _).mp
    have hb' := (summable_subtype_iff_indicator
      (f := fun p : Nat.Primes => (1 : ℝ) / (p : ℕ))
      (s := {p | ¬ HasOddDivisor j p})).mp (summable_bad j)
    exact hb'.congr (fun p => by simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_not])
  have hc : Summable (fun p : ℕ => if p ≤ c then (1 : ℝ) / p else 0) := by
    apply summable_of_ne_finset_zero (s := range (c + 1))
    intro p hp
    simp only [mem_range, not_lt] at hp
    simp [show ¬ p ≤ c by omega]
  apply not_summable_one_div_on_primes
  apply (hg.add (hc.add hb)).of_nonneg_of_le
  · intro p
    exact Set.indicator_nonneg (fun n _ => by positivity) p
  · intro p
    by_cases hp : p.Prime <;> by_cases hcp : c < p <;>
      by_cases ho : HasOddDivisor j p <;>
      simp [Set.indicator, Good, hp, hcp, ho, show p ≤ c ↔ ¬ c < p from not_lt.symm]

noncomputable def factor (L p : ℕ) : ℝ :=
  ∑ i ∈ range L, (1 : ℝ) / (p : ℝ) ^ i

lemma factor_lower {L p : ℕ} (hL : 2 ≤ L) : 1 + (1 : ℝ) / p ≤ factor L p := by
  have hsum := sum_le_sum_of_subset_of_nonneg
    (show range 2 ⊆ range L from range_mono hL)
    (fun i _ _ => show 0 ≤ (1 : ℝ) / (p : ℝ) ^ i by positivity)
  simpa [factor, sum_range_succ] using hsum

lemma factor_pos (L p : ℕ) (hL : 0 < L) : 0 < factor L p := by
  apply sum_pos'
  · intro i hi
    positivity
  · exact ⟨0, mem_range.mpr hL, by simp⟩

lemma factor_upper {L p : ℕ} (hp : 1 < p) :
    factor L p ≤ (1 - (1 : ℝ) / p)⁻¹ := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hlt : (1 : ℝ) / p < 1 := (div_lt_one (by positivity)).2 hp'
  have hgeom := geom_sum_mul_neg ((1 : ℝ) / p) L
  have hpow : 0 ≤ ((1 : ℝ) / p) ^ L := by positivity
  have hsum : (∑ i ∈ range L, ((1 : ℝ) / p) ^ i) ≤ (1 - (1 : ℝ) / p)⁻¹ := by
    apply (mul_le_mul_iff_left₀ (sub_pos.mpr hlt)).mp
    rw [inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hlt))]
    linarith
  simpa [factor, div_pow] using hsum

lemma sum_le_product (S : Finset ℕ) {L : ℕ} (hL : 2 ≤ L) :
    1 + ∑ p ∈ S, (1 : ℝ) / p ≤ ∏ p ∈ S, factor L p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_insert hp, prod_insert hp]
    have hs : 0 ≤ ∑ q ∈ S, (1 : ℝ) / q := sum_nonneg (fun _ _ => by positivity)
    have hf := factor_lower (p := p) hL
    have hmul := mul_le_mul hf ih (by linarith)
      (le_trans (by positivity : 0 ≤ 1 + (1 : ℝ) / p) hf)
    have hc : 0 ≤ ((1 : ℝ) / p) * (∑ q ∈ S, (1 : ℝ) / q) := mul_nonneg (by positivity) hs
    nlinarith

lemma exists_large_product (j c L : ℕ) (hL : 2 ≤ L) (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Good j c p) ∧ B ≤ ∏ p ∈ S, factor L p := by
  classical
  have hex : ∃ S : Finset ℕ,
      B < ∑ p ∈ S, (if Good j c p then (1 : ℝ) / p else 0) := by
    by_contra! h
    exact not_summable_good j c
      (summable_of_sum_le (fun _ => by split_ifs <;> positivity) h)
  obtain ⟨S, hS⟩ := hex
  refine ⟨S.filter (Good j c), fun p hp => (mem_filter.mp hp).2, ?_⟩
  have hsum : B < ∑ p ∈ S.filter (Good j c), (1 : ℝ) / p := by
    simpa only [sum_filter] using hS
  have := sum_le_product (S.filter (Good j c)) hL
  linarith

lemma crossing (S : Finset ℕ) (f : ℕ → ℝ) (T U : ℝ) (hT : 1 < T)
    (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ U) (hS : T ≤ ∏ p ∈ S, f p) :
    ∃ A ⊆ S, (∏ p ∈ A, f p) < T ∧ T ≤ (∏ p ∈ A, f p) * U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS; linarith
  | @insert p S hp ih =>
    by_cases hsmall : T ≤ ∏ q ∈ S, f q
    · obtain ⟨A, hA, hlt, hle⟩ := ih (fun q hq => hf q (mem_insert_of_mem hq)) hsmall
      exact ⟨A, hA.trans (subset_insert _ _), hlt, hle⟩
    · refine ⟨S, subset_insert _ _, lt_of_not_ge hsmall, hS.trans ?_⟩
      rw [prod_insert hp, mul_comm]
      exact mul_le_mul_of_nonneg_left (hf p (mem_insert_self _ _)).2
        (prod_nonneg (fun q hq => (hf q (mem_insert_of_mem hq)).1))

lemma factor_small {L c p : ℕ} (hc : 0 < c) (hp : c < p) :
    factor L p ≤ 1 + (1 : ℝ) / c := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hcp : (c : ℝ) ≤ (p : ℝ) - 1 := by
    have : (c : ℝ) + 1 ≤ p := by exact_mod_cast (show c + 1 ≤ p by omega)
    linarith
  calc
    factor L p ≤ (1 - (1 : ℝ) / p)⁻¹ := factor_upper (by omega)
    _ = 1 + (1 : ℝ) / ((p : ℝ) - 1) := by
      field_simp
      ring
    _ ≤ 1 + (1 : ℝ) / c := by
      exact add_le_add_right (one_div_le_one_div_of_le hc' hcp) 1

lemma product_card_bound (A : Finset ℕ) (f : ℕ → ℝ) (r : ℝ)
    (hr1 : r ≤ 1)
    (hf : ∀ p ∈ A, 0 ≤ f p ∧ f p ≤ 1 + r)
    (hcard : (A.card : ℝ) * r ≤ 1 / 5) :
    (∏ p ∈ A, f p) ≤ 5 / 4 := by
  have hbase : 0 ≤ 1 - r := by linarith
  have hprod : (∏ p ∈ A, f p) * (1 - r) ^ A.card ≤ 1 := by
    calc
      _ = ∏ p ∈ A, (f p * (1 - r)) := by rw [prod_mul_distrib, prod_const]
      _ ≤ ∏ p ∈ A, (1 : ℝ) := by
        apply prod_le_prod₀
        · intro p hp
          exact mul_nonneg (hf p hp).1 hbase
        · intro p hp
          have := mul_le_mul_of_nonneg_right (hf p hp).2 hbase
          nlinarith [sq_nonneg r]
      _ = 1 := by simp
  have hbern := one_add_mul_le_pow (a := -r) (by linarith) A.card
  have hpow : (4 / 5 : ℝ) ≤ (1 - r) ^ A.card := by
    change 1 + (A.card : ℝ) * (-r) ≤ (1 - r) ^ A.card at hbern
    nlinarith
  have hnonneg : 0 ≤ ∏ p ∈ A, f p := prod_nonneg (fun p hp => (hf p hp).1)
  have := mul_le_mul_of_nonneg_left hpow hnonneg
  nlinarith

theorem exists_prime_set (j : ℕ) (hj : 0 < j) :
    ∃ (A : Finset ℕ) (L : ℕ),
      Nat.Prime L ∧ 3 ≤ L ∧ j < L ∧ L ≤ 2 * j + 1 ∧
      (∀ p ∈ A, Nat.Prime p ∧ 2 * j + 2 < p ∧ ∃ d, d ∣ p - 1 ∧ Odd d ∧ j < d) ∧
      4 * j + 2 ≤ A.card ∧
      (2 - 1 / (j : ℝ)) < (∏ p ∈ A, ∑ i ∈ Finset.range L, (1 : ℝ) / (p : ℝ) ^ i) ∧
      (∏ p ∈ A, ∑ i ∈ Finset.range L, (1 : ℝ) / (p : ℝ) ^ i) < 2 - 1 / (2 * (j : ℝ)) := by
  classical
  obtain ⟨L, hprime, hL3, hjL, hLupper⟩ :
      ∃ L : ℕ, L.Prime ∧ 3 ≤ L ∧ j < L ∧ L ≤ 2 * j + 1 := by
    by_cases hj1 : j = 1
    · subst j
      exact ⟨3, by norm_num, by omega, by omega, by omega⟩
    · obtain ⟨L, hprime, hjL, hLupper⟩ :=
        Nat.exists_prime_lt_and_le_two_mul j (by omega)
      exact ⟨L, hprime, by omega, hjL, by omega⟩
  let c : ℕ := 100 * (j + 1)
  let C : ℝ := 100 * ((j : ℝ) + 1)
  let r : ℝ := 1 / C
  let T : ℝ := 2 - 1 / (2 * (j : ℝ))
  have hJ : (0 : ℝ) < j := by exact_mod_cast hj
  have hJ1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by dsimp [c]; omega
  have hcast : (c : ℝ) = C := by simp [c, C]
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr100 : r ≤ 1 / 100 := by
    apply one_div_le_one_div_of_le (by norm_num)
    dsimp [C]
    linarith
  have hrecip : 0 < 1 / (2 * (j : ℝ)) := by positivity
  have hreciphalf : 1 / (2 * (j : ℝ)) ≤ (1 / 2 : ℝ) := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hT : 1 < T := by dsimp [T]; linarith
  have hTlower : (3 / 2 : ℝ) ≤ T := by dsimp [T]; linarith
  have hTupper : T < 2 := by dsimp [T]; linarith
  obtain ⟨S, hSgood, hSprod⟩ := exists_large_product j c L (by omega) T
  have hf (p : ℕ) (hp : p ∈ S) : 0 ≤ factor L p ∧ factor L p ≤ 1 + r := by
    refine ⟨(factor_pos L p (by omega)).le, ?_⟩
    have hb := factor_small (L := L) hc (hSgood p hp).2.1
    simpa only [hcast] using hb
  obtain ⟨A, hAS, hAlt, hAcross⟩ :=
    crossing S (factor L) T (1 + r) hT hf hSprod
  have hAgood (p : ℕ) (hp : p ∈ A) : Good j c p := hSgood p (hAS hp)
  have hPnonneg : 0 ≤ ∏ p ∈ A, factor L p :=
    prod_nonneg (fun p hp => (hf p (hAS hp)).1)
  have hPupper : (∏ p ∈ A, factor L p) < 2 := hAlt.trans hTupper
  have hPr : (∏ p ∈ A, factor L p) * r ≤ 2 * r :=
    mul_le_mul_of_nonneg_right hPupper.le hr
  have hPlower : (5 / 4 : ℝ) < ∏ p ∈ A, factor L p := by
    nlinarith
  have hcard : 4 * j + 2 ≤ A.card := by
    by_contra hcard
    have hcard' : (A.card : ℝ) ≤ 4 * (j : ℝ) + 1 := by
      exact_mod_cast (show A.card ≤ 4 * j + 1 by omega)
    have hsmall : (A.card : ℝ) * r ≤ 1 / 5 := by
      change (A.card : ℝ) * (1 / C) ≤ 1 / 5
      rw [mul_one_div, div_le_iff₀ hC]
      dsimp [C]
      linarith
    have hb := product_card_bound A (factor L) r (by linarith)
      (fun p hp => hf p (hAS hp)) hsmall
    linarith
  have hgap : 2 * r < 1 / (2 * (j : ℝ)) := by
    dsimp [r, C]
    rw [mul_one_div]
    apply (div_lt_div_iff₀ (by positivity : 0 < 100 * ((j : ℝ) + 1))
      (by positivity : 0 < 2 * (j : ℝ))).2
    nlinarith
  have hfinalLower : 2 - 1 / (j : ℝ) < ∏ p ∈ A, factor L p := by
    have hid : (1 : ℝ) / j = 2 * (1 / (2 * (j : ℝ))) := by field_simp
    dsimp [T] at hAcross
    nlinarith
  refine ⟨A, L, hprime, hL3, hjL, hLupper, ?_, hcard, hfinalLower, hAlt⟩
  intro p hp
  obtain ⟨hpprime, hcp, hpodd⟩ := hAgood p hp
  exact ⟨hpprime, by dsimp [c] at hcp; omega, hpodd⟩



/-- For a prime p and d ∣ p-1 there is a residue ρ mod p of multiplicative order exactly d. -/
theorem exists_prim_root (p d : ℕ) (hp : p.Prime) (hd : d ∣ p - 1) :
    ∃ ρ : ℕ, ρ < p ∧ (∀ k, 0 < k → k < d → ρ ^ k % p ≠ 1) ∧ ρ ^ d % p = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hg' : orderOf g = p - 1 := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card_units] using hg
  have hgn : orderOf g ≠ 0 := by
    rw [hg']
    have := hp.two_le
    omega
  have hd' : d ∣ orderOf g := by rwa [hg']
  let unitRoot : (ZMod p)ˣ := g ^ ((p - 1) / d)
  have hu : orderOf unitRoot = d := by
    simpa only [hg'] using orderOf_pow_orderOf_div hgn hd'
  let root : ZMod p := unitRoot
  have hr : orderOf root = d := orderOf_units.trans hu
  have translate (exponent : ℕ) : root.val ^ exponent % p = 1 ↔ root ^ exponent = 1 := by
    simpa only [Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one,
      Nat.mod_eq_of_lt hp.one_lt] using
      (ZMod.natCast_eq_natCast_iff' (root.val ^ exponent) 1 p).symm
  refine ⟨root.val, root.val_lt, ?_, ?_⟩
  · intro exponent hpos hlt heq
    exact pow_ne_one_of_lt_orderOf (Nat.ne_of_gt hpos) (hr ▸ hlt)
      ((translate exponent).mp heq)
  · apply (translate d).mpr
    rw [← hr]
    exact pow_orderOf_eq_one root

/-- Lifting: if x ≡ 1 mod p and p^k ∣ t then p^k ∣ x^t - 1. -/
theorem pow_sub_one_dvd (p x k t : ℕ) (hx : x % p = 1) (hpt : p ^ k ∣ t) :
    p ^ k ∣ x ^ t - 1 := by
  have hxpos : 1 ≤ x := by
    by_contra h
    have : x = 0 := by omega
    simp [this] at hx
  have hbaseNat : p ∣ x - 1 := by
    apply Nat.dvd_of_mod_eq_zero
    apply Nat.sub_mod_eq_zero_of_mod_eq
    show x % p = 1 % p
    rw [← hx, Nat.mod_mod]
  have hbase : (p : ℤ) ∣ (x : ℤ) - 1 := by
    exact_mod_cast hbaseNat
  have lifting : ∀ exponent : ℕ, (p : ℤ) ^ exponent ∣ (x : ℤ) ^ (p ^ exponent) - 1 := by
    intro exponent
    induction exponent with
    | zero => simp
    | succ exponent ih =>
      have hcong : (p : ℤ) ∣ (x : ℤ) ^ (p ^ exponent) - 1 :=
        hbase.trans (sub_one_dvd_pow_sub_one _ _)
      have hsum : (p : ℤ) ∣ ∑ i ∈ Finset.range p, ((x : ℤ) ^ (p ^ exponent)) ^ i := by
        simpa using (dvd_geom_sum₂_self (n := p) (y := (1 : ℤ)) hcong)
      rw [pow_succ]
      convert mul_dvd_mul ih hsum using 1
      rw [mul_geom_sum, ← pow_mul, Nat.pow_succ]
  have hfinal : (p : ℤ) ^ k ∣ (x : ℤ) ^ t - 1 :=
    (lifting k).trans (dvd_pow_sub_one_of_dvd hpt)
  have hxt : 1 ≤ x ^ t := one_le_pow₀ hxpos
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_sub hxt] at hfinal
  exact_mod_cast hfinal

/-- Divisibility of a geometric sum: if p^k ∣ q^M - 1 and p ∤ q-1 then p^k ∣ 1+q+...+q^(M-1). -/
theorem geom_sum_dvd (p q M k : ℕ) (hp : p.Prime) (h1 : p ^ k ∣ q ^ M - 1) (h2 : ¬ p ∣ q - 1) :
    p ^ k ∣ ∑ i ∈ Finset.range M, q ^ i := by
  have hq : 1 ≤ q := by
    by_contra h
    have : q = 0 := by omega
    simp [this] at h2
  have hcop : Nat.Coprime (p ^ k) (q - 1) :=
    (hp.coprime_iff_not_dvd.mpr h2).pow_left k
  apply hcop.dvd_of_dvd_mul_right
  rwa [geom_sum_mul_of_one_le hq M]


/-! ### The construction -/

def sig (n : ℕ) : ℕ := n.divisors.sum id

open Classical in
noncomputable def captured (D n : ℕ) : ℕ :=
  (n.primeFactors.filter fun q =>
    ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sig (p ^ n.factorization p) ∧
      ∃ h ∈ Finset.Icc 1 D, p ^ h % q = 1).card

def seed (j n r : ℕ) : Prop :=
  j < n ∧ Odd n ∧ (∃ e a s : ℕ, e.Prime ∧ e % 4 = 1 ∧ e.Coprime s ∧ n = e^(4*a+1)*s^2) ∧
  r.Prime ∧ j < r ∧ r ∣ n ∧ n ∣ r * sig n ∧ ¬n ∣ sig n ∧
  n < sig n ∧ sig n < 2*n ∧ j * (2*n - sig n) < n ∧
  2*(j+1)*(captured j n + 1) ≤ n.primeFactors.card

lemma factorization_pow_apply (n k p : ℕ) : (n ^ k).factorization p = k * n.factorization p := by
  simp [Nat.factorization_pow]

lemma prod_dvd_of_coprime_nat {A : Finset ℕ} {f : ℕ → ℕ} {z : ℕ}
    (hc : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → (f p).Coprime (f q)) (h1 : ∀ p ∈ A, f p ∣ z) :
    ∏ p ∈ A, f p ∣ z := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    rw [Finset.prod_insert hp]
    have hcop : (f p).Coprime (∏ q ∈ A, f q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact hc p (Finset.mem_insert_self _ _) q (Finset.mem_insert_of_mem hq)
        (fun h => hp (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (h1 p (Finset.mem_insert_self _ _))
      (ih (fun a ha b hb hab => hc a (Finset.mem_insert_of_mem ha) b
            (Finset.mem_insert_of_mem hb) hab)
        (fun a ha => h1 a (Finset.mem_insert_of_mem ha)))

lemma sig_prime_pow {p i : ℕ} (hp : p.Prime) :
    sig (p ^ i) = ∑ k ∈ Finset.range (i + 1), p ^ k := by
  rw [sig, Nat.divisors_prime_pow hp i, Finset.sum_map]
  rfl

lemma odd_prod {A : Finset ℕ} {f : ℕ → ℕ} (h : ∀ p ∈ A, Odd (f p)) :
    Odd (∏ p ∈ A, f p) := by
  rw [Nat.odd_iff, Finset.prod_nat_mod]
  have h1 : ∏ p ∈ A, f p % 2 = 1 := Finset.prod_eq_one fun p hp => by
    have := h p hp
    rwa [Nat.odd_iff] at this
  rw [h1, Nat.mod_eq_of_lt (by norm_num)]

lemma prime_dvd_prod_exists {A : Finset ℕ} {f : ℕ → ℕ} {q : ℕ} (hq : q.Prime)
    (h : q ∣ ∏ p ∈ A, f p) : ∃ p ∈ A, q ∣ f p := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    have hq2 : 2 ≤ q := hq.two_le
    have := Nat.le_of_dvd (by norm_num) h
    omega
  | @insert p A hp ih =>
    rw [Finset.prod_insert hp] at h
    rcases hq.dvd_mul.mp h with h1 | h2
    · exact ⟨p, Finset.mem_insert_self _ _, h1⟩
    · obtain ⟨p', hp', h'⟩ := ih h2
      exact ⟨p', Finset.mem_insert_of_mem hp', h'⟩

lemma prime_dvd_pow_imp {q p k : ℕ} (hq : q.Prime) (h : q ∣ p ^ k) : q ∣ p := by
  by_contra hnd
  have hcop : q.Coprime (p ^ k) := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnd).pow_right k
  have h1 : q ∣ 1 := hcop.dvd_of_dvd_mul_left (by rwa [mul_one])
  have := hq.one_lt
  have := Nat.le_of_dvd (by norm_num) h1
  omega

lemma pow_eq_one_modEq {q p L h : ℕ} (hL : L.Prime) (hh1 : 1 ≤ h) (hhL : h < L)
    (h1 : p ^ L ≡ 1 [MOD q]) (h2 : p ^ h ≡ 1 [MOD q]) : p ≡ 1 [MOD q] := by
  have hx1 : (p : ZMod q) ^ L = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    exact h1
  have hx2 : (p : ZMod q) ^ h = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    exact h2
  have hd1 : orderOf (p : ZMod q) ∣ L := orderOf_dvd_iff_pow_eq_one.mpr hx1
  have hd2 : orderOf (p : ZMod q) ∣ h := orderOf_dvd_iff_pow_eq_one.mpr hx2
  have hdg : orderOf (p : ZMod q) ∣ Nat.gcd L h := Nat.dvd_gcd hd1 hd2
  have hgcd : Nat.gcd L h = 1 := by
    rcases hL.eq_one_or_self_of_dvd (Nat.gcd L h) (Nat.gcd_dvd_left L h) with h1' | h2'
    · exact h1'
    · exfalso
      have hdvdh : L ∣ h := h2' ▸ Nat.gcd_dvd_right L h
      have := Nat.le_of_dvd (by omega) hdvdh
      omega
  rw [hgcd] at hdg
  have hord : orderOf (p : ZMod q) = 1 := Nat.eq_one_of_dvd_one hdg
  have hx : (p : ZMod q) = ((1 : ℕ) : ZMod q) := by
    rw [Nat.cast_one]
    exact orderOf_eq_one_iff.mp hord
  rw [ZMod.natCast_eq_natCast_iff'] at hx
  exact hx

lemma dvd_of_modEq_one_sum {q p L : ℕ} (h : p ≡ 1 [MOD q])
    (hdvd : q ∣ ∑ i ∈ Finset.range L, p ^ i) : q ∣ L := by
  have h1 : ∀ i : ℕ, p ^ i % q = 1 % q := fun i => by
    have := h.pow i
    rwa [one_pow] at this
  have h2 : (∑ i ∈ Finset.range L, p ^ i) % q = (∑ i ∈ Finset.range L, (1 : ℕ)) % q := by
    conv_lhs => rw [Finset.sum_nat_mod]
    have h3 : ∑ i ∈ Finset.range L, p ^ i % q = ∑ i ∈ Finset.range L, (1 : ℕ) % q :=
      Finset.sum_congr rfl (fun i _ => h1 i)
    rw [h3]
    conv_rhs => rw [Finset.sum_nat_mod]
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h2
  have h0 : (∑ i ∈ Finset.range L, p ^ i) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [h0] at h2
  exact Nat.dvd_of_mod_eq_zero h2.symm

lemma modEq_one_of_dvd_sub {q a : ℕ} (ha : 1 ≤ a) (h : q ∣ a - 1) : a ≡ 1 [MOD q] := by
  show a % q = 1 % q
  have h0 : (a - 1) % q = 0 := Nat.mod_eq_zero_of_dvd h
  have h2 : a % q = (a - 1 + 1) % q := by
    congr 1
    omega
  rw [h2, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]

lemma dvd_pow_sub_one_of_dvd_geom {q p L : ℕ} (hp : 1 ≤ p)
    (h : q ∣ ∑ i ∈ Finset.range L, p ^ i) : q ∣ p ^ L - 1 := by
  have h1 : (q : ℤ) ∣ ∑ i ∈ Finset.range L, (p : ℤ) ^ i := by
    have hcast : ((∑ i ∈ Finset.range L, p ^ i : ℕ) : ℤ) = ∑ i ∈ Finset.range L, (p : ℤ) ^ i := by
      push_cast
      rfl
    rw [← hcast]
    exact_mod_cast h
  have h2 : (q : ℤ) ∣ (∑ i ∈ Finset.range L, (p : ℤ) ^ i) * ((p : ℤ) - 1) :=
    dvd_mul_of_dvd_left h1 _
  rw [geom_sum_mul] at h2
  have h3 : ((p ^ L - 1 : ℕ) : ℤ) = (p : ℤ) ^ L - 1 := by
    rw [Nat.cast_sub (one_le_pow₀ (by omega))]
    push_cast
    ring
  rw [← h3] at h2
  exact_mod_cast h2

lemma coprime_of_dvd_add_one {a q : ℕ} (h : q ∣ a + 1) : a.Coprime q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 : Nat.gcd a q ∣ a := Nat.gcd_dvd_left a q
  have h2 : Nat.gcd a q ∣ q := Nat.gcd_dvd_right a q
  have h3 : Nat.gcd a q ∣ a + 1 := h2.trans h
  have h4 : Nat.gcd a q ∣ 1 := by
    have := Nat.dvd_sub h3 h1
    rwa [show a + 1 - a = 1 by omega] at this
  exact Nat.eq_one_of_dvd_one h4

lemma coprime_of_dvd_sub_one {a q : ℕ} (ha : 1 ≤ a) (h : q ∣ a - 1) : a.Coprime q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 : Nat.gcd a q ∣ a := Nat.gcd_dvd_left a q
  have h2 : Nat.gcd a q ∣ q := Nat.gcd_dvd_right a q
  have h3 : Nat.gcd a q ∣ a - 1 := h2.trans h
  have h4 : Nat.gcd a q ∣ 1 := by
    have := Nat.dvd_sub h1 h3
    rwa [show a - (a - 1) = 1 by omega] at this
  exact Nat.eq_one_of_dvd_one h4

lemma geom_div_pow {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range n, x ^ i) / x ^ (n - 1) = ∑ i ∈ Finset.range n, (1 / x) ^ i := by
  rw [← Finset.sum_range_reflect (fun i => x ^ i) n]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
  have h1 : x ^ (n - 1) = x ^ (n - 1 - i) * x ^ i := by
    rw [← pow_add]
    congr 1
    omega
  rw [h1, one_div_pow]
  field_simp

theorem main (j : ℕ) (hj : 0 < j) : ∃ n r : ℕ, seed j n r := by
  classical
  obtain ⟨A, L, hLprime, hL3, hjL, hLup, hAgood, hAcard, hPlo, hPhi⟩ := exists_prime_set j hj
  have hAprime : ∀ p ∈ A, p.Prime := fun p hp => (hAgood p hp).1
  have hAgt : ∀ p ∈ A, 2 * j + 2 < p := fun p hp => (hAgood p hp).2.1
  have hAgt2 : ∀ p ∈ A, 2 < p := fun p hp => by have := hAgt p hp; omega
  have hAne2 : ∀ p ∈ A, p ≠ 2 := fun p hp => by have := hAgt2 p hp; omega
  have hAodd : ∀ p ∈ A, Odd p := fun p hp => (hAprime p hp).odd_of_ne_two (hAne2 p hp)
  have hLodd : Odd L := hLprime.odd_of_ne_two (by omega)
  have hL1even : Even (L - 1) := by obtain ⟨k, hk⟩ := hLodd; exact ⟨k, by omega⟩
  have hL1pos : 1 ≤ L - 1 := by omega
  have hLpos : 1 ≤ L := by omega
  have hdex : ∀ p : ℕ, ∃ d : ℕ, p ∈ A → d ∣ p - 1 ∧ Odd d ∧ j < d := by
    intro p
    by_cases hp : p ∈ A
    · obtain ⟨d, h1, h2, h3⟩ := (hAgood p hp).2.2
      exact ⟨d, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨1, fun h => absurd h hp⟩
  choose d hd_spec using hdex
  have hd_dvd : ∀ p ∈ A, d p ∣ p - 1 := fun p hp => (hd_spec p hp).1
  have hd_odd : ∀ p ∈ A, Odd (d p) := fun p hp => (hd_spec p hp).2.1
  have hd_gt : ∀ p ∈ A, j < d p := fun p hp => (hd_spec p hp).2.2
  have hd_pos : ∀ p ∈ A, 0 < d p := fun p hp => by have := hd_gt p hp; omega
  have hd_ge2 : ∀ p ∈ A, 2 ≤ d p := fun p hp => by
    have := hd_gt p hp
    obtain ⟨k, hk⟩ := hd_odd p hp
    omega
  have hrho_ex : ∀ p : ℕ, ∃ ρ : ℕ, p ∈ A →
      ρ < p ∧ (∀ k, 0 < k → k < d p → ρ ^ k % p ≠ 1) ∧ ρ ^ (d p) % p = 1 := by
    intro p
    by_cases hp : p ∈ A
    · obtain ⟨ρ, h1, h2, h3⟩ := exists_prim_root p (d p) (hAprime p hp) (hd_dvd p hp)
      exact ⟨ρ, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose ρ hρ_spec using hrho_ex
  have hρ_lt : ∀ p ∈ A, ρ p < p := fun p hp => (hρ_spec p hp).1
  have hρ_ne : ∀ p ∈ A, ∀ k, 0 < k → k < d p → ρ p ^ k % p ≠ 1 := fun p hp => (hρ_spec p hp).2.1
  have hρ_pow : ∀ p ∈ A, ρ p ^ (d p) % p = 1 := fun p hp => (hρ_spec p hp).2.2
  let mA : ℕ := ∏ p ∈ A, p ^ (L - 1)
  let M : ℕ := ∏ p ∈ A, d p * p ^ (L - 1)
  let P1 : ℕ := ∏ p ∈ A, p
  have hmAne : mA ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (hAprime p hp).ne_zero
  have hP1ne : P1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hAprime p hp).ne_zero
  have hMne : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    mul_ne_zero (hd_pos p hp).ne' (pow_ne_zero _ (hAprime p hp).ne_zero)
  have hModd : Odd M := odd_prod fun p hp => (hd_odd p hp).mul (hAodd p hp).pow
  have hM2 : 2 ≤ M := by
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have hle : d p * p ^ (L - 1) ≤ M :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hMne) (Finset.dvd_prod_of_mem _ hp)
    have hge : 2 ≤ d p * p ^ (L - 1) := by
      have h1 : 1 ≤ p ^ (L - 1) := one_le_pow₀ (by have := hAgt2 p hp; omega)
      have h2 := hd_ge2 p hp
      nlinarith
    exact hge.trans hle
  have hMpos : 1 ≤ M := le_trans (by norm_num) hM2
  have hM1 : 1 ≤ M - 1 := by omega
  have hM1ne : M - 1 ≠ 0 := Nat.one_le_iff_ne_zero.mp hM1
  have hMeven : Even (M - 1) := by obtain ⟨k, hk⟩ := hModd; exact ⟨k, by omega⟩
  have hpair : (↑A : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun p : ℕ => p)) := by
    intro p hp q hq hpq
    simp only [Function.onFun]
    have hp1 : p ≠ 1 := by have := (hAprime p hp).one_lt; omega
    rw [Nat.Prime.coprime_iff_not_dvd (hAprime p hp)]
    intro h
    exact hpq (((hAprime q hq).dvd_iff_eq hp1).mp h).symm
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset ρ (fun p : ℕ => p) A
    (fun p hp => (hAprime p hp).ne_zero) hpair
  have hcop : k.Coprime P1 := by
    apply Nat.Coprime.prod_right
    intro p hp
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hAprime p hp)]
    intro hdvd
    have hmod : k % p = ρ p % p := hk p hp
    have hk0 : k % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hmod, Nat.mod_eq_of_lt (hρ_lt p hp)] at hk0
    have hdvdρ : p ∣ ρ p := by rw [hk0]; exact dvd_zero p
    have hρ0 : ρ p = 0 := by
      by_contra hne
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvdρ
      have := hρ_lt p hp
      omega
    have hbad := hρ_pow p hp
    rw [hρ0, zero_pow (hd_pos p hp).ne', Nat.zero_mod] at hbad
    omega
  obtain ⟨Q, hQgt, hQprime, hQmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (A.sup id + 16 * j + 2) hP1ne hcop
  have hQgtA : ∀ p ∈ A, p < Q := fun p hp => by
    have : p ≤ A.sup id := Finset.le_sup (f := id) hp
    omega
  have hQgt2 : 2 < Q := by omega
  have hQodd : Odd Q := hQprime.odd_of_ne_two (by omega)
  have hQmodp : ∀ p ∈ A, Q ≡ ρ p [MOD p] := fun p hp =>
    (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem id hp) hQmod).trans (hk p hp)
  have hQpow : ∀ p ∈ A, Q ^ (d p) % p = 1 := fun p hp => by
    have h : Q ^ (d p) % p = ρ p ^ (d p) % p := (hQmodp p hp).pow (d p)
    rw [hρ_pow p hp] at h
    exact h
  have hQnot1 : ∀ p ∈ A, ¬ p ∣ Q - 1 := by
    intro p hp h
    have h1 : Q % p = 1 % p := by
      have hpos : 1 ≤ Q := by omega
      conv_lhs => rw [show Q = Q - 1 + 1 by omega]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.zero_add, Nat.mod_mod]
    have h2 : Q % p = ρ p % p := hQmodp p hp
    rw [h1, Nat.mod_eq_of_lt (hρ_lt p hp)] at h2
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hAgt2 p hp; omega)
    rw [h1p] at h2
    have hρ1 : ρ p = 1 := by omega
    have hne := hρ_ne p hp 1 (by omega) (by have := hd_gt p hp; omega)
    rw [hρ1, pow_one, Nat.mod_eq_of_lt (by have := hAgt2 p hp; omega)] at hne
    exact hne rfl
  have hMdiv : ∀ p ∈ A, M = d p * (p ^ (L - 1) * ∏ q ∈ A.erase p, (d q * q ^ (L - 1))) := by
    intro p hp
    dsimp only [M]
    rw [← Finset.mul_prod_erase A (fun q => d q * q ^ (L - 1)) hp]
    ring
  have hkey : ∀ p ∈ A, p ^ (L - 1) ∣ ∑ i ∈ Finset.range M, Q ^ i := by
    intro p hp
    have hdvdM : d p ∣ M := by
      rw [hMdiv p hp]
      exact ⟨p ^ (L - 1) * ∏ q ∈ A.erase p, (d q * q ^ (L - 1)), by ring⟩
    have h1 : p ^ (L - 1) ∣ M / d p := by
      rw [hMdiv p hp, Nat.mul_div_cancel_left _ (hd_pos p hp)]
      exact ⟨∏ q ∈ A.erase p, (d q * q ^ (L - 1)), by ring⟩
    have h3 : p ^ (L - 1) ∣ (Q ^ (d p)) ^ (M / d p) - 1 :=
      pow_sub_one_dvd p (Q ^ (d p)) (L - 1) (M / d p) (hQpow p hp) h1
    have h4 : p ^ (L - 1) ∣ Q ^ M - 1 := by
      rwa [← pow_mul, Nat.mul_div_cancel' hdvdM] at h3
    exact geom_sum_dvd p Q M (L - 1) (hAprime p hp) h4 (hQnot1 p hp)
  have hmAdvd : mA ∣ ∑ i ∈ Finset.range M, Q ^ i := by
    apply prod_dvd_of_coprime_nat
    · intro p hp q hq hpq
      have hp1 : p ≠ 1 := by have := (hAprime p hp).one_lt; omega
      have hcopq : p.Coprime q := by
        rw [Nat.Prime.coprime_iff_not_dvd (hAprime p hp)]
        intro h
        exact hpq (((hAprime q hq).dvd_iff_eq hp1).mp h).symm
      exact hcopq.pow (L - 1) (L - 1)
    · intro p hp
      exact hkey p hp
  let sigQ : ℕ := ∑ i ∈ Finset.range M, Q ^ i
  let sigA : ℕ := ∏ p ∈ A, ∑ i ∈ Finset.range L, p ^ i
  have hsigQ1 : 1 ≤ sigQ := by
    have hmem : 0 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun i => Q ^ i) (fun i _ => Nat.zero_le _) hmem
    simpa using this
  have hsigA1 : 1 ≤ sigA := by
    apply Finset.one_le_prod
    intro p _
    have hmem : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun i => p ^ i) (fun i _ => Nat.zero_le _) hmem
    simpa using this
  have hsigQpos : 0 < sigQ := lt_of_lt_of_le Nat.zero_lt_one hsigQ1
  have hsigApos : 0 < sigA := lt_of_lt_of_le Nat.zero_lt_one hsigA1
  let modE : ℕ := Q ^ (M - 1)
  let modF : ℕ := 4 * P1
  have hmodE2 : 2 ≤ modE := by
    dsimp only [modE]
    have h1 : Q ^ 1 ≤ Q ^ (M - 1) := Nat.pow_le_pow_right (by omega) hM1
    have h2 : 2 ≤ Q ^ 1 := by rw [pow_one]; exact hQprime.two_le
    exact le_trans h2 h1
  have hcopEF : modE.Coprime modF := by
    have hQ4 : Q.Coprime 4 := by
      rw [Nat.Prime.coprime_iff_not_dvd hQprime]
      intro h
      have := Nat.le_of_dvd (by norm_num) h
      omega
    have hQP1 : Q.Coprime P1 := by
      apply Nat.Coprime.prod_right
      intro p hp
      rw [Nat.Prime.coprime_iff_not_dvd hQprime]
      intro h
      have := Nat.le_of_dvd (hAprime p hp).pos h
      have := hQgtA p hp
      omega
    exact (hQ4.mul_right hQP1).pow_left (M - 1)
  obtain ⟨k2, hk2a, hk2b⟩ := Nat.chineseRemainder hcopEF (modE - 1) 1
  have hP1pos : 0 < P1 := Nat.pos_of_ne_zero hP1ne
  have hmodF4 : 4 ≤ modF := by
    dsimp only [modF]
    exact Nat.le_mul_of_pos_right 4 hP1pos
  have hmodE1 : 1 ≤ modE := le_trans (by norm_num) hmodE2
  have hmodF1 : 1 ≤ modF := le_trans (by norm_num) hmodF4
  have hcopk2 : k2.Coprime (modE * modF) := by
    apply Nat.Coprime.mul_right
    · apply coprime_of_dvd_add_one
      have h1 : k2 + 1 ≡ modE [MOD modE] := by
        have := hk2a.add_right 1
        rwa [Nat.sub_add_cancel hmodE1] at this
      exact Nat.modEq_zero_iff_dvd.mp
        (h1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl modE)))
    · rw [Nat.coprime_iff_gcd_eq_one]
      exact (hk2b.gcd_eq).trans (Nat.gcd_one_left modF)
  have hmodG : modE * modF ≠ 0 := mul_ne_zero (pow_ne_zero _ hQprime.ne_zero) (mul_ne_zero (by norm_num) hP1ne)
  let B : ℕ := sigQ * sigA + Q + A.sup id + 16 * j + 2
  obtain ⟨e, hegt, heprime, hemod⟩ := Nat.forall_exists_prime_gt_and_modEq B hmodG hcopk2
  have hegtB : sigQ * sigA < e := by omega
  have hegtQ : Q < e := by omega
  have hegtA : ∀ p ∈ A, p < e := fun p hp => by
    have : p ≤ A.sup id := Finset.le_sup (f := id) hp
    omega
  have hegt2 : 2 < e := by omega
  have he_ne_Q : e ≠ Q := by omega
  have he_notA : e ∉ A := fun h => by have := hegtA e h; omega
  have he_odd : Odd e := heprime.odd_of_ne_two (by omega)
  have hemodE : e ≡ modE - 1 [MOD modE] :=
    (Nat.ModEq.of_dvd (dvd_mul_right modE modF) hemod).trans hk2a
  have hemodF : e ≡ 1 [MOD modF] :=
    (Nat.ModEq.of_dvd (dvd_mul_left modF modE) hemod).trans hk2b
  have hmodEdvd : modE ∣ e + 1 := by
    have h1 : e + 1 ≡ modE [MOD modE] := by
      have := hemodE.add_right 1
      rwa [Nat.sub_add_cancel hmodE1] at this
    exact Nat.modEq_zero_iff_dvd.mp
      (h1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl modE)))
  have hQdvd_e : Q ∣ e + 1 := (dvd_pow_self Q hM1ne).trans hmodEdvd
  have he4 : e % 4 = 1 := by
    have h4 : 4 ∣ modF := ⟨P1, by dsimp only [modF]⟩
    have h2 : e % 4 = 1 % 4 := Nat.ModEq.of_dvd h4 hemodF
    have h3 : (1 : ℕ) % 4 = 1 := by norm_num
    rw [h3] at h2
    exact h2
  have he_modp : ∀ p ∈ A, e ≡ 1 [MOD p] := fun p hp => by
    have h4 : p ∣ modF := ⟨4 * ∏ q ∈ A.erase p, q, by
      dsimp only [modF, P1]
      rw [← Finset.mul_prod_erase A (fun q => q) hp]
      ring⟩
    exact Nat.ModEq.of_dvd h4 hemodF
  let n : ℕ := e * Q ^ (M - 1) * mA
  have hnne : n ≠ 0 := by
    dsimp only [n]
    exact mul_ne_zero (mul_ne_zero heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)) hmAne
  have hpf : n.primeFactors = insert e (insert Q A) := by
    have h1 : n.primeFactors = (e * Q ^ (M - 1)).primeFactors ∪ mA.primeFactors :=
      Nat.primeFactors_mul (mul_ne_zero heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)) hmAne
    have h2 : (e * Q ^ (M - 1)).primeFactors = e.primeFactors ∪ (Q ^ (M - 1)).primeFactors :=
      Nat.primeFactors_mul heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)
    rw [h1, h2, heprime.primeFactors, Nat.primeFactors_pow Q hM1ne, hQprime.primeFactors]
    have h3 : mA.primeFactors = A := by
      ext q
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hdvd, _⟩
        obtain ⟨p, hp, hqp⟩ := prime_dvd_prod_exists hq hdvd
        have hqp' : q ∣ p := prime_dvd_pow_imp hq hqp
        have hq1 : q ≠ 1 := by have := hq.one_lt; omega
        have hpeq : p = q := ((hAprime p hp).dvd_iff_eq hq1).mp hqp'
        exact hpeq ▸ hp
      · intro hq
        refine ⟨hAprime q hq, ?_, hmAne⟩
        exact (dvd_pow_self q (by omega : L - 1 ≠ 0)).trans
          (Finset.dvd_prod_of_mem (fun p => p ^ (L - 1)) hq)
    rw [h3]
    ext q
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hpfcard : n.primeFactors.card = A.card + 2 := by
    have h1 : e ∉ insert Q A := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨he_ne_Q, he_notA⟩
    have h2 : Q ∉ A := fun h => by have := hQgtA Q h; omega
    rw [hpf, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
  have hfac : n.factorization = e.factorization + (Q ^ (M - 1)).factorization + mA.factorization := by
    dsimp only [n]
    rw [Nat.factorization_mul (mul_ne_zero heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)) hmAne,
        Nat.factorization_mul heprime.ne_zero (pow_ne_zero _ hQprime.ne_zero)]
  have hfac_e : n.factorization e = 1 := by
    rw [hfac]
    simp only [Finsupp.add_apply]
    have h1 : e.factorization e = 1 := heprime.factorization_self
    have h2 : (Q ^ (M - 1)).factorization e = 0 := by
      rw [factorization_pow_apply]
      have h0 : Q.factorization e = 0 := by
        by_contra h
        exact he_ne_Q (hQprime.eq_of_factorization_pos h).symm
      rw [h0, mul_zero]
    have h3 : mA.factorization e = 0 := by
      dsimp only [mA]
      rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (hAprime p hp).ne_zero)]
      apply Finset.sum_eq_zero
      intro p hp
      rw [factorization_pow_apply]
      have hne : p ≠ e := by have := hegtA p hp; omega
      have h0 : p.factorization e = 0 := by
        by_contra h
        exact hne ((hAprime p hp).eq_of_factorization_pos h)
      rw [h0, mul_zero]
    omega
  have hfac_Q : n.factorization Q = M - 1 := by
    rw [hfac]
    simp only [Finsupp.add_apply]
    have h1 : e.factorization Q = 0 := by
      by_contra h
      exact he_ne_Q (heprime.eq_of_factorization_pos h)
    have h2 : (Q ^ (M - 1)).factorization Q = M - 1 := Nat.factorization_pow_self hQprime
    have h3 : mA.factorization Q = 0 := by
      dsimp only [mA]
      rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (hAprime p hp).ne_zero)]
      apply Finset.sum_eq_zero
      intro p hp
      rw [factorization_pow_apply]
      have hne : p ≠ Q := by have := hQgtA p hp; omega
      have h0 : p.factorization Q = 0 := by
        by_contra h
        exact hne ((hAprime p hp).eq_of_factorization_pos h)
      rw [h0, mul_zero]
    omega
  have hfac_p : ∀ p ∈ A, n.factorization p = L - 1 := by
    intro p hp
    rw [hfac]
    simp only [Finsupp.add_apply]
    have h1 : e.factorization p = 0 := by
      by_contra h
      have := heprime.eq_of_factorization_pos h
      have := hegtA p hp
      omega
    have h2 : (Q ^ (M - 1)).factorization p = 0 := by
      rw [factorization_pow_apply]
      have hne : Q ≠ p := by have := hQgtA p hp; omega
      have h0 : Q.factorization p = 0 := by
        by_contra h
        exact hne (hQprime.eq_of_factorization_pos h)
      rw [h0, mul_zero]
    have h3 : mA.factorization p = L - 1 := by
      dsimp only [mA]
      rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hAprime q hq).ne_zero)]
      have hsum : ∑ q ∈ A, (q ^ (L - 1)).factorization p = ∑ q ∈ A, (L - 1) * q.factorization p := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [factorization_pow_apply]
      rw [hsum, ← Finset.mul_sum]
      have hsum2 : ∑ q ∈ A, q.factorization p = 1 := by
        have hsum3 : ∑ q ∈ A, q.factorization p = ∑ q ∈ A, (if q = p then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro q hq
          by_cases hqp : q = p
          · subst hqp
            rw [if_pos rfl]
            exact (hAprime q hq).factorization_self
          · rw [if_neg hqp]
            by_contra h
            exact hqp ((hAprime q hq).eq_of_factorization_pos h)
        rw [hsum3, Finset.sum_ite_eq' A p (fun _ => 1)]
        simp [hp]
      rw [hsum2, mul_one]
    omega
  have hsig : sig n = (e + 1) * sigQ * sigA := by
    rw [sig]
    have hsumid : n.divisors.sum id = ∑ d ∈ n.divisors, d := rfl
    rw [hsumid, Nat.sum_divisors hnne, hpf]
    have h1 : e ∉ insert Q A := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨he_ne_Q, he_notA⟩
    have h2 : Q ∉ A := fun h => by have := hQgtA Q h; omega
    rw [Finset.prod_insert h1, Finset.prod_insert h2]
    rw [hfac_e, hfac_Q, Nat.sub_add_cancel hMpos]
    have hA : ∏ p ∈ A, ∑ k ∈ Finset.range (n.factorization p + 1), p ^ k =
        ∏ p ∈ A, ∑ k ∈ Finset.range L, p ^ k := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hfac_p p hp, Nat.sub_add_cancel hLpos]
    rw [hA]
    dsimp only [sigQ, sigA]
    have he1 : (∑ k ∈ Finset.range (1 + 1), e ^ k) = e + 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    rw [he1]
    ring
  have hn_eq : n = e * (Q ^ (M - 1) * mA) := by dsimp only [n]; ring
  have hndvd : n ∣ e * sig n := by
    have hcopQmA : (Q ^ (M - 1)).Coprime mA := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hcopQ : Q.Coprime p := by
        rw [Nat.Prime.coprime_iff_not_dvd hQprime]
        intro h
        have := Nat.le_of_dvd (hAprime p hp).pos h
        have := hQgtA p hp
        omega
      exact hcopQ.pow (M - 1) (L - 1)
    have hmodEdvd' : Q ^ (M - 1) ∣ e + 1 := hmodEdvd
    have hmAdvd' : mA ∣ sigQ := hmAdvd
    have hdvd : Q ^ (M - 1) * mA ∣ (e + 1) * sigQ :=
      hcopQmA.mul_dvd_of_dvd_of_dvd (hmodEdvd'.trans (dvd_mul_right (e + 1) sigQ))
        (hmAdvd'.trans (dvd_mul_left sigQ (e + 1)))
    have hdvd2 : Q ^ (M - 1) * mA ∣ sig n := by
      rw [hsig]
      exact hdvd.trans (dvd_mul_right ((e + 1) * sigQ) sigA)
    have hndvd2 : e * (Q ^ (M - 1) * mA) ∣ e * sig n := Nat.mul_dvd_mul_left e hdvd2
    rwa [← hn_eq] at hndvd2
  have hnndvd : ¬ n ∣ sig n := by
    intro h
    have he1 : e ∣ sig n := by
      have : e ∣ n := by rw [hn_eq]; exact dvd_mul_right e _
      exact this.trans h
    rw [hsig] at he1
    rcases heprime.dvd_mul.mp he1 with h | h
    · rcases heprime.dvd_mul.mp h with h | h
      · have : e ∣ 1 := by
          have := Nat.dvd_sub h (dvd_refl e)
          rwa [show e + 1 - e = 1 by omega] at this
        have := Nat.le_of_dvd (by norm_num) this
        have := heprime.one_lt
        omega
      · have := Nat.le_of_dvd hsigQpos h
        have : sigQ ≤ sigQ * sigA := Nat.le_mul_of_pos_right sigQ hsigApos
        omega
    · have := Nat.le_of_dvd hsigApos h
      have : sigA ≤ sigQ * sigA := by
        rw [mul_comm sigQ sigA]
        exact Nat.le_mul_of_pos_right sigA hsigQpos
      omega
  have hsigQ_cast : (sigQ : ℝ) = ∑ i ∈ Finset.range M, (Q : ℝ) ^ i := by
    dsimp only [sigQ]
    push_cast
    rfl
  have hsigA_cast : (sigA : ℝ) = ∏ p ∈ A, ∑ i ∈ Finset.range L, (p : ℝ) ^ i := by
    dsimp only [sigA]
    push_cast
    rfl
  have hmA_cast : (mA : ℝ) = ∏ p ∈ A, (p : ℝ) ^ (L - 1) := by
    dsimp only [mA]
    push_cast
    rfl
  have hn_cast : (n : ℝ) = (e : ℝ) * (Q : ℝ) ^ (M - 1) * (mA : ℝ) := by
    dsimp only [n]
    push_cast
    ring
  have habund : (sig n : ℝ) / (n : ℝ) =
      ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ)) := by
    rw [hsig, hn_cast]
    have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast heprime.ne_zero
    have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQprime.ne_zero
    have hmA0 : (mA : ℝ) ≠ 0 := by exact_mod_cast hmAne
    push_cast
    field_simp
  have hG : (sigQ : ℝ) / (Q : ℝ) ^ (M - 1) ≤ 1 + 1 / ((Q : ℝ) - 1) := by
    rw [hsigQ_cast]
    have hQ1 : (1 : ℝ) < Q := by exact_mod_cast (by omega : 1 < Q)
    have hpos : 0 < (Q : ℝ) - 1 := by linarith
    have hgeom : (∑ i ∈ Finset.range M, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ M - 1 :=
      geom_sum_mul (Q : ℝ) M
    have hle : (∑ i ∈ Finset.range M, (Q : ℝ) ^ i) ≤ (Q : ℝ) ^ M / ((Q : ℝ) - 1) := by
      rw [le_div_iff₀ hpos]
      have : (∑ i ∈ Finset.range M, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) ≤ (Q : ℝ) ^ M := by
        rw [hgeom]
        exact sub_le_iff_le_add.mpr (le_add_of_nonneg_right zero_le_one)
      exact this
    calc (∑ i ∈ Finset.range M, (Q : ℝ) ^ i) / (Q : ℝ) ^ (M - 1)
        ≤ ((Q : ℝ) ^ M / ((Q : ℝ) - 1)) / (Q : ℝ) ^ (M - 1) :=
          div_le_div_of_nonneg_right hle (by positivity)
      _ = (Q : ℝ) / ((Q : ℝ) - 1) := by
          have hQpow : (Q : ℝ) ^ M = (Q : ℝ) ^ (M - 1) * (Q : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel hMpos]
          rw [hQpow]
          field_simp
      _ = 1 + 1 / ((Q : ℝ) - 1) := by field_simp; ring
  have hG1 : 1 ≤ (sigQ : ℝ) / (Q : ℝ) ^ (M - 1) := by
    rw [hsigQ_cast]
    have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    rw [le_div_iff₀ (by positivity)]
    have hmem : M - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum (f := fun i => (Q : ℝ) ^ i) (fun i _ => by positivity) hmem
    rw [one_mul]
    exact hsingle
  have hE1 : ((e : ℝ) + 1) / (e : ℝ) ≤ 1 + 1 / (16 * (j : ℝ)) := by
    have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    have hj : (0 : ℝ) < j := by exact_mod_cast hj
    have hsplit : ((e : ℝ) + 1) / (e : ℝ) = 1 + 1 / (e : ℝ) := by field_simp
    rw [hsplit]
    have hle : 1 / (e : ℝ) ≤ 1 / (16 * (j : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos (by norm_num) hj)
        (by exact_mod_cast (by omega : 16 * j ≤ e))
    exact add_le_add_right hle 1
  have hE1' : 1 ≤ ((e : ℝ) + 1) / (e : ℝ) := by
    have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
    rw [le_div_iff₀ he0, one_mul]
    exact le_add_of_nonneg_right zero_le_one
  have hG_bound : (sigQ : ℝ) / (Q : ℝ) ^ (M - 1) ≤ 1 + 1 / (16 * (j : ℝ)) := by
    have hle : 1 / ((Q : ℝ) - 1) ≤ 1 / (16 * (j : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h1 : 16 * j + 1 ≤ Q := by omega
      have hcast : ((16 * j + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h1
      push_cast at hcast
      exact le_sub_iff_add_le.mpr hcast
    exact le_trans hG (add_le_add_right hle 1)
  have hPA : (sigA : ℝ) / (mA : ℝ) = ∏ p ∈ A, ∑ i ∈ Finset.range L, (1 : ℝ) / (p : ℝ) ^ i := by
    rw [hsigA_cast, hmA_cast, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by have := hAgt2 p hp; omega : 0 < p)
    have h := geom_div_pow hp0 L (by omega)
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_div_pow]
  have hPA0 : 0 ≤ (sigA : ℝ) / (mA : ℝ) := by
    rw [hPA]
    apply Finset.prod_nonneg
    intro p hp
    apply Finset.sum_nonneg
    intro i _
    positivity
  have hub : (sig n : ℝ) / (n : ℝ) < 2 := by
    rw [habund]
    have hPA' : (sigA : ℝ) / (mA : ℝ) < 2 - 1 / (2 * (j : ℝ)) := by rw [hPA]; exact hPhi
    have hE0 : 0 ≤ ((e : ℝ) + 1) / (e : ℝ) :=
      div_nonneg (by positivity) (Nat.cast_nonneg e)
    have hG0 : 0 ≤ (sigQ : ℝ) / (Q : ℝ) ^ (M - 1) :=
      div_nonneg (Nat.cast_nonneg sigQ) (by positivity)
    have hb0 : 0 ≤ 1 + 1 / (16 * (j : ℝ)) := by
      have h16 : 0 ≤ 16 * (j : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg j)
      have : 0 ≤ 1 / (16 * (j : ℝ)) := div_nonneg (by norm_num) h16
      exact add_nonneg zero_le_one this
    have h1 : ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) ≤
        (1 + 1 / (16 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) :=
      mul_le_mul hE1 hG_bound hG0 hb0
    have h2a : ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ)) ≤
        ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * (2 - 1 / (2 * (j : ℝ))) :=
      mul_le_mul_of_nonneg_left (le_of_lt hPA') (mul_nonneg hE0 hG0)
    have h2b : 0 ≤ 2 - 1 / (2 * (j : ℝ)) := le_of_lt (lt_of_le_of_lt hPA0 hPA')
    have h2 : ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ)) ≤
        (1 + 1 / (16 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) * (2 - 1 / (2 * (j : ℝ))) :=
      le_trans h2a (mul_le_mul_of_nonneg_right h1 h2b)
    have hkey2 : (1 + 1 / (16 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) * (2 - 1 / (2 * (j : ℝ))) < 2 := by
      have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hjid : (1 : ℝ) / (2 * (j : ℝ)) = 8 * (1 / (16 * (j : ℝ))) := by field_simp; ring
      rw [hjid]
      set t : ℝ := 1 / (16 * (j : ℝ))
      have ht : 0 < t := by positivity
      have hid : (1 + t) * (1 + t) * (2 - 8 * t) = 2 - 4 * t - 14 * t ^ 2 - 8 * t ^ 3 := by ring
      rw [hid]
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have ht3 : 0 ≤ t ^ 3 := by positivity
      linarith
    calc ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ))
        ≤ (1 + 1 / (16 * (j : ℝ))) * (1 + 1 / (16 * (j : ℝ))) * (2 - 1 / (2 * (j : ℝ))) := h2
      _ < 2 := hkey2
  have hlb : (2 - 1 / (j : ℝ)) < (sig n : ℝ) / (n : ℝ) := by
    rw [habund]
    have hPA' : (2 - 1 / (j : ℝ)) < (sigA : ℝ) / (mA : ℝ) := by rw [hPA]; exact hPlo
    have h2 : 1 ≤ ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) :=
      one_le_mul_of_one_le_of_one_le hE1' hG1
    have h1 : (sigA : ℝ) / (mA : ℝ) ≤
        ((e : ℝ) + 1) / (e : ℝ) * ((sigQ : ℝ) / (Q : ℝ) ^ (M - 1)) * ((sigA : ℝ) / (mA : ℝ)) :=
      le_trans (le_of_eq (one_mul _).symm) (mul_le_mul_of_nonneg_right h2 hPA0)
    exact lt_of_lt_of_le hPA' h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hnne)
  have hsig_lt : sig n < 2 * n := by
    have h := (div_lt_iff₀ hn0).mp hub
    have h2 : (sig n : ℝ) < ((2 * n : ℕ) : ℝ) := by push_cast; exact h
    exact_mod_cast h2
  have hsig_gt : n < sig n := by
    have h := (lt_div_iff₀ hn0).mp hlb
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hle : 1 / (j : ℝ) ≤ 1 := by rw [div_le_one hj0]; exact hj1
    have hge1 : (1 : ℝ) ≤ 2 - 1 / (j : ℝ) := by
      have : 2 - 1 / (j : ℝ) = 1 + (1 - 1 / (j : ℝ)) := by ring
      rw [this]
      exact le_add_of_nonneg_right (sub_nonneg.mpr hle)
    have h1 : (n : ℝ) ≤ (2 - 1 / (j : ℝ)) * (n : ℝ) :=
      calc (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
        _ ≤ (2 - 1 / (j : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hge1 hn0.le
    have h2 : (n : ℝ) < (sig n : ℝ) := lt_of_le_of_lt h1 h
    exact_mod_cast h2
  have hjdef : j * (2 * n - sig n) < n := by
    have h := (lt_div_iff₀ hn0).mp hlb
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have h3 : (2 - 1 / (j : ℝ)) * (n : ℝ) < (sig n : ℝ) := h
    have h4 : (j : ℝ) * ((2 - 1 / (j : ℝ)) * (n : ℝ)) < (j : ℝ) * (sig n : ℝ) :=
      mul_lt_mul_of_pos_left h3 hj0
    have h5 : (j : ℝ) * ((2 - 1 / (j : ℝ)) * (n : ℝ)) = (2 * (j : ℝ) - 1) * (n : ℝ) := by
      field_simp
    rw [h5] at h4
    have h2 : (2 * (j : ℝ) - 1) * (n : ℝ) < (j : ℝ) * (sig n : ℝ) := h4
    have h6 : (2 * j - 1) * n < j * sig n := by
      have hc : ((2 * j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * j)]
        push_cast
        ring
      have h2' : ((2 * j - 1 : ℕ) : ℝ) * (n : ℝ) < (j : ℝ) * (sig n : ℝ) := by
        rw [hc]
        exact h2
      exact_mod_cast h2'
    have h7 : (2 * j - 1) * n = 2 * j * n - n := by rw [Nat.sub_mul, one_mul]
    have h8 : j * (2 * n - sig n) = 2 * j * n - j * sig n := by
      rw [Nat.mul_sub_left_distrib]
      ring
    omega
  have hodd_n : Odd n := by
    dsimp only [n]
    exact (he_odd.mul hQodd.pow).mul (odd_prod fun p hp => (hAodd p hp).pow)
  have heuler : ∃ e' a s : ℕ, e'.Prime ∧ e' % 4 = 1 ∧ e'.Coprime s ∧ n = e' ^ (4 * a + 1) * s ^ 2 := by
    refine ⟨e, 0, Q ^ ((M - 1) / 2) * ∏ p ∈ A, p ^ ((L - 1) / 2), heprime, he4, ?_, ?_⟩
    · apply Nat.Coprime.mul_right
      · apply Nat.Coprime.pow_right
        rw [Nat.Prime.coprime_iff_not_dvd heprime]
        intro h
        have := Nat.le_of_dvd hQprime.pos h
        omega
      · apply Nat.Coprime.prod_right
        intro p hp
        apply Nat.Coprime.pow_right
        rw [Nat.Prime.coprime_iff_not_dvd heprime]
        intro h
        have := Nat.le_of_dvd (hAprime p hp).pos h
        have := hegtA p hp
        omega
    · dsimp only [n]
      have h1 : (M - 1) / 2 * 2 = M - 1 := by obtain ⟨k, hk⟩ := hMeven; omega
      have h2 : (L - 1) / 2 * 2 = L - 1 := by obtain ⟨k, hk⟩ := hL1even; omega
      have hs : (Q ^ ((M - 1) / 2) * ∏ p ∈ A, p ^ ((L - 1) / 2)) ^ 2 =
          Q ^ (M - 1) * ∏ p ∈ A, p ^ (L - 1) := by
        rw [mul_pow]
        have hA2 : (∏ p ∈ A, p ^ ((L - 1) / 2)) ^ 2 = ∏ p ∈ A, p ^ (L - 1) := by
          rw [← Finset.prod_pow]
          apply Finset.prod_congr rfl
          intro p hp
          rw [← pow_mul, h2]
        have hQ2 : (Q ^ ((M - 1) / 2)) ^ 2 = Q ^ (M - 1) := by rw [← pow_mul, h1]
        rw [hA2, hQ2]
      have he1 : e ^ (4 * 0 + 1) = e := by norm_num
      rw [hs, he1]
      ring
  have hjn : j < n := by
    have hpos : 0 < Q ^ (M - 1) * mA :=
      mul_pos (pow_pos (by have := hQprime.one_lt; omega) _) (Nat.pos_of_ne_zero hmAne)
    have h1 : e ≤ n := by
      dsimp only [n]
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right e hpos
    omega
  have hcapq : ∀ q ∈ n.primeFactors,
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sig (p ^ n.factorization p) ∧
        ∃ h ∈ Finset.Icc 1 j, p ^ h % q = 1) → q = Q ∧ 2 ≤ j := by
    intro q hq ⟨p, hp, hpq, hdvd, ⟨h, hh, hord⟩⟩
    have hq' : q = e ∨ q = Q ∨ q ∈ A := by
      rw [hpf] at hq
      simpa using hq
    have hp' : p = e ∨ p = Q ∨ p ∈ A := by
      rw [hpf] at hp
      simpa using hp
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hhj : h ≤ j := (Finset.mem_Icc.mp hh).2
    have hL_gt_h : h < L := by omega
    rcases hq' with hqe | hqQ | hqA
    · rw [hqe] at hdvd hord hpq
      rcases hp' with hpe | hpQ | hpA
      · rw [hpe] at hpq
        exact absurd rfl hpq
      · rw [hpQ] at hdvd hord hpq
        exfalso
        rw [hfac_Q] at hdvd
        rw [sig_prime_pow hQprime] at hdvd
        rw [Nat.sub_add_cancel hMpos] at hdvd
        have := Nat.le_of_dvd hsigQpos hdvd
        have : sigQ ≤ sigQ * sigA := Nat.le_mul_of_pos_right sigQ hsigApos
        omega
      · exfalso
        rw [hfac_p p hpA] at hdvd
        rw [sig_prime_pow (hAprime p hpA)] at hdvd
        rw [Nat.sub_add_cancel hLpos] at hdvd
        have hle1 : ∑ k ∈ Finset.range L, p ^ k ≤ sigA := by
          apply Finset.single_le_prod (f := fun q => ∑ k ∈ Finset.range L, q ^ k)
          · intro q _
            have hmem : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
            have := Finset.single_le_sum (f := fun k => q ^ k) (fun k _ => Nat.zero_le _) hmem
            simpa using this
          · exact hpA
        have hsumpos : 0 < ∑ k ∈ Finset.range L, p ^ k := by
          have hmem : 0 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
          have := Finset.single_le_sum (f := fun k => p ^ k) (fun k _ => Nat.zero_le _) hmem
          have h1 : 1 ≤ ∑ k ∈ Finset.range L, p ^ k := by simpa using this
          omega
        have := Nat.le_of_dvd hsumpos hdvd
        have : sigA ≤ sigQ * sigA := by
          rw [mul_comm sigQ sigA]
          exact Nat.le_mul_of_pos_right sigA hsigQpos
        omega
    · rw [hqQ] at hdvd hord hpq
      rcases hp' with hpe | hpQ | hpA
      · rw [hpe] at hdvd hord hpq
        refine ⟨hqQ, ?_⟩
        by_contra hj1
        have hh1' : h = 1 := by omega
        rw [hfac_e] at hdvd
        rw [sig_prime_pow heprime] at hdvd
        have h1 : ∑ k ∈ Finset.range (1 + 1), e ^ k = e + 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
          ring
        rw [h1] at hdvd
        have hmod1 : e ≡ 1 [MOD Q] := by
          show e % Q = 1 % Q
          have h2 : e ^ h % Q = 1 := hord
          rw [hh1', pow_one] at h2
          rw [h2, Nat.mod_eq_of_lt (by have := hQgt2; omega)]
        have hmod2 : (e + 1) % Q = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hmod3 : (e + 1) % Q = 2 % Q :=
          hmod1.add (Nat.ModEq.refl (1 : ℕ))
        have hmod4 : (2 : ℕ) % Q = 0 := by rw [← hmod3, hmod2]
        have h5 : Q ∣ 2 := Nat.dvd_of_mod_eq_zero hmod4
        have := Nat.le_of_dvd (by norm_num) h5
        omega
      · rw [hpQ] at hpq
        exact absurd rfl hpq
      · exfalso
        rw [hfac_p p hpA] at hdvd
        rw [sig_prime_pow (hAprime p hpA)] at hdvd
        rw [Nat.sub_add_cancel hLpos] at hdvd
        have hdvd2 : Q ∣ p ^ L - 1 :=
          dvd_pow_sub_one_of_dvd_geom (by have := hAgt2 p hpA; omega) hdvd
        have hmod1 : p ^ L ≡ 1 [MOD Q] :=
          modEq_one_of_dvd_sub (one_le_pow₀ (by have := hAgt2 p hpA; omega)) hdvd2
        have hmod2 : p ^ h ≡ 1 [MOD Q] := by
          show p ^ h % Q = 1 % Q
          rw [hord, Nat.mod_eq_of_lt (by have := hQgt2; omega)]
        have hp1 : p ≡ 1 [MOD Q] := pow_eq_one_modEq hLprime hh1 hL_gt_h hmod1 hmod2
        have hdvd3 : Q ∣ p - 1 := by
          have h0 : (p - 1) % Q = 0 := Nat.sub_mod_eq_zero_of_mod_eq hp1
          exact Nat.dvd_of_mod_eq_zero h0
        have := Nat.le_of_dvd (by have := hAgt2 p hpA; omega : 0 < p - 1) hdvd3
        have := hQgtA p hpA
        omega
    · rcases hp' with hpe | hpQ | hpA
      · rw [hpe] at hdvd hord hpq
        exfalso
        rw [hfac_e] at hdvd
        rw [sig_prime_pow heprime] at hdvd
        have h1 : ∑ k ∈ Finset.range (1 + 1), e ^ k = e + 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
          ring
        rw [h1] at hdvd
        have h2 : e ≡ 1 [MOD q] := he_modp q hqA
        have hmod2 : (e + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hmod3 : (e + 1) % q = 2 % q := h2.add (Nat.ModEq.refl (1 : ℕ))
        have hmod4 : (2 : ℕ) % q = 0 := by rw [← hmod3, hmod2]
        have h5 : q ∣ 2 := Nat.dvd_of_mod_eq_zero hmod4
        have := Nat.le_of_dvd (by norm_num) h5
        have := hAgt q hqA
        omega
      · rw [hpQ] at hdvd hord hpq
        exfalso
        have hmod : Q ^ h ≡ ρ q ^ h [MOD q] := (hQmodp q hqA).pow h
        have h1 : ρ q ^ h % q ≠ 1 := hρ_ne q hqA h hh1 (by have := hd_gt q hqA; omega)
        have h2 : Q ^ h % q = ρ q ^ h % q := hmod
        rw [h2] at hord
        exact h1 hord
      · exfalso
        rw [hfac_p p hpA] at hdvd
        rw [sig_prime_pow (hAprime p hpA)] at hdvd
        rw [Nat.sub_add_cancel hLpos] at hdvd
        have hdvd2 : q ∣ p ^ L - 1 :=
          dvd_pow_sub_one_of_dvd_geom (by have := hAgt2 p hpA; omega) hdvd
        have hmod1 : p ^ L ≡ 1 [MOD q] :=
          modEq_one_of_dvd_sub (one_le_pow₀ (by have := hAgt2 p hpA; omega)) hdvd2
        have hmod2 : p ^ h ≡ 1 [MOD q] := by
          show p ^ h % q = 1 % q
          rw [hord, Nat.mod_eq_of_lt (by have := hAgt2 q hqA; omega)]
        have hp1 : p ≡ 1 [MOD q] := pow_eq_one_modEq hLprime hh1 hL_gt_h hmod1 hmod2
        have hdvdL : q ∣ L := dvd_of_modEq_one_sum hp1 hdvd
        have := Nat.le_of_dvd (by have := hL3; omega) hdvdL
        have := hAgt q hqA
        omega
  have hcapcard : captured j n ≤ 1 := by
    have hsub : (n.primeFactors.filter fun q =>
        ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sig (p ^ n.factorization p) ∧
          ∃ h ∈ Finset.Icc 1 j, p ^ h % q = 1) ⊆ {Q} := by
      intro q hq
      simp only [Finset.mem_filter] at hq
      rw [Finset.mem_singleton]
      exact (hcapq q hq.1 hq.2).1
    calc captured j n = (n.primeFactors.filter fun q =>
          ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sig (p ^ n.factorization p) ∧
            ∃ h ∈ Finset.Icc 1 j, p ^ h % q = 1).card := rfl
      _ ≤ ({Q} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton Q
  have hfinal : 2 * (j + 1) * (captured j n + 1) ≤ n.primeFactors.card := by
    rw [hpfcard]
    have h1 : 2 * (j + 1) * (captured j n + 1) ≤ 2 * (j + 1) * 2 := by
      apply Nat.mul_le_mul_left
      omega
    have h2 : 4 * (j + 1) ≤ A.card + 2 := by omega
    omega
  refine ⟨n, e, hjn, hodd_n, heuler, heprime, by omega, ?_, hndvd, hnndvd, hsig_gt, hsig_lt,
    hjdef, hfinal⟩
  dsimp only [n]
  rw [Nat.mul_assoc]
  exact dvd_mul_right e _

end Conjectures.OddPerfect.SingleDeficitSeeds_aux

theorem Conjectures.OddPerfect.SingleDeficitSeeds :
    by
      classical
      exact
        let sigma := fun n : ℕ => n.divisors.sum id
        let captured := fun D n : ℕ => (n.primeFactors.filter fun q =>
          ∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ sigma (p ^ n.factorization p) ∧
            ∃ h ∈ Finset.Icc 1 D, p ^ h % q = 1).card
        let seed := fun j n r : ℕ =>
          j < n ∧ Odd n ∧ (∃ e a s : ℕ, e.Prime ∧ e % 4 = 1 ∧ e.Coprime s ∧ n = e^(4*a+1)*s^2) ∧
          r.Prime ∧ j < r ∧ r ∣ n ∧ n ∣ r * sigma n ∧ ¬n ∣ sigma n ∧
          n < sigma n ∧ sigma n < 2*n ∧ j * (2*n - sigma n) < n ∧
          2*(j+1)*(captured j n + 1) ≤ n.primeFactors.card
        ∀ j : ℕ, 0 < j → ∃ n r : ℕ, seed j n r :=
  Conjectures.OddPerfect.SingleDeficitSeeds_aux.main
