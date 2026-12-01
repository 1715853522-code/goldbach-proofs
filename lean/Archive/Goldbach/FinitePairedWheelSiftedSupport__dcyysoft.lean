import Conjectures.Goldbach.FiniteRoughFactorPower

open Finset

namespace PairedWheelProof

private def row (lo hi : ℕ) (small H : Finset ℕ) : Finset ℕ :=
  (Icc lo hi).filter fun p => p.Prime ∧ ∀ q ∈ small, (q ∈ H ↔ q/2 < p % q)

private def one (S : Finset ℕ) (q : ℕ) : ℕ := (range q).sup fun a =>
  (S.filter (fun p => p % q = a)).card

private def two (S : Finset ℕ) (d : ℕ × ℕ) : ℕ := ((range d.1) ×ˢ (range d.2)).sup fun ab =>
  (S.filter (fun p => p % d.1 = ab.1 ∨ p % d.2 = ab.2)).card

private theorem one_bound (S : Finset ℕ) {q a : ℕ} (ha : a < q) :
    (S.filter (fun p => p % q = a)).card ≤ one S q :=
  le_sup (f := fun a => (S.filter (fun p => p % q = a)).card) (mem_range.mpr ha)

private theorem two_le_one (S : Finset ℕ) (d : ℕ × ℕ) :
    two S d ≤ one S d.1 + one S d.2 := by
  unfold two
  apply Finset.sup_le
  intro ab hab
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  rw [filter_or]
  exact (card_union_le _ _).trans
    (add_le_add (one_bound S (mem_range.mp ha)) (one_bound S (mem_range.mp hb)))

private theorem lowerBound
    (lo hi cutoff n : ℕ) (small singles : Finset ℕ) (pairs : Finset (ℕ × ℕ))
    (hn : hi + 2 ≤ n)
    (hspos : ∀ q ∈ singles, 0 < q)
    (hppos : ∀ d ∈ pairs, 0 < d.1 ∧ 0 < d.2)
    (classify : ∀ q : ℕ, q.Prime → q < cutoff →
      q ∈ small ∨ q ∈ singles ∨ (∃ d ∈ pairs, q = d.1 ∨ q = d.2) ∨ (q < lo ∧ q ∣ n)) :
    ∃ H ∈ small.powerset, ∃ T : Finset ℕ,
      (row lo hi small H).card -
        ((∑ q ∈ singles, one (row lo hi small H) q) +
         (∑ d ∈ pairs, two (row lo hi small H) d)) ≤ T.card ∧
      ∀ p ∈ T, p.Prime ∧ p ≤ hi ∧ 2 ≤ n-p ∧
        ∀ q : ℕ, q.Prime → q ∣ n-p → cutoff ≤ q := by
  let H := small.filter (fun q => ¬q/2 < n % q)
  let S := row lo hi small H
  let singleBad (q : ℕ) := S.filter fun p => p % q = n % q
  let pairedBad (d : ℕ × ℕ) := S.filter fun p => p % d.1 = n % d.1 ∨ p % d.2 = n % d.2
  let bad := singles.biUnion singleBad ∪ pairs.biUnion pairedBad
  let T := S \ bad
  have hH : H ∈ small.powerset := mem_powerset.mpr (filter_subset ..)
  refine ⟨H, hH, T, ?_, ?_⟩
  · have hbad : bad ⊆ S := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · obtain ⟨q, _, hq⟩ := mem_biUnion.mp h
        exact (mem_filter.mp hq).1
      · obtain ⟨d, _, hd⟩ := mem_biUnion.mp h
        exact (mem_filter.mp hd).1
    have hsingle : (singles.biUnion singleBad).card ≤ ∑ q ∈ singles, one S q :=
      card_biUnion_le.trans <| sum_le_sum fun q hq => one_bound S (Nat.mod_lt _ (hspos q hq))
    have hpair : (pairs.biUnion pairedBad).card ≤ ∑ d ∈ pairs, two S d := by
      refine card_biUnion_le.trans <| sum_le_sum fun d hd => ?_
      obtain ⟨h1, h2⟩ := hppos d hd
      exact le_sup (b := (n % d.1, n % d.2)) (f := fun ab : ℕ × ℕ =>
        (S.filter fun p => p % d.1 = ab.1 ∨ p % d.2 = ab.2).card)
        (mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt n h1), mem_range.mpr (Nat.mod_lt n h2)⟩)
    have hcost : bad.card ≤ (∑ q ∈ singles, one S q) + ∑ d ∈ pairs, two S d :=
      (card_union_le _ _).trans (add_le_add hsingle hpair)
    change _ ≤ (S \ bad).card
    rw [card_sdiff_of_subset hbad]
    exact Nat.sub_le_sub_left hcost _
  · intro p hp
    obtain ⟨hpS, hpbad⟩ := mem_sdiff.mp hp
    obtain ⟨hpi, hpPrime, hpH⟩ := mem_filter.mp hpS
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hpi
    have hpn : p ≤ n := by omega
    refine ⟨hpPrime, hhi, by omega, fun q hq hd => ?_⟩
    by_contra! hcut
    have hmod : p % q = n % q := (Nat.modEq_iff_dvd' hpn).mpr hd
    rcases classify q hq hcut with hs | hs | ⟨d, hdP, heq⟩ | ⟨hql, hqn⟩
    · have hr := hpH q hs
      change (q ∈ small.filter (fun a => ¬a/2 < n % a) ↔ q/2 < p % q) at hr
      rw [mem_filter, hmod] at hr
      tauto
    · exact hpbad (mem_union_left _ (mem_biUnion.mpr ⟨q, hs, mem_filter.mpr ⟨hpS, hmod⟩⟩))
    · have hh : p % d.1 = n % d.1 ∨ p % d.2 = n % d.2 := by
        rcases heq with h | h
        · exact Or.inl (h ▸ hmod)
        · exact Or.inr (h ▸ hmod)
      exact hpbad (mem_union_right _ (mem_biUnion.mpr ⟨d, hdP, mem_filter.mpr ⟨hpS, hh⟩⟩))
    · have hdvd := Nat.dvd_sub hqn hd
      rw [show n - (n-p) = p by omega] at hdvd
      have heq := (Nat.prime_dvd_prime_iff_eq hq hpPrime).mp hdvd
      omega

private def oddWheel : Finset ℕ := {7,11,13,17,19,23,29}
private def pairedWheel : Finset (ℕ × ℕ) :=
  {(31,37),(41,43),(47,53),(59,61),(67,71),(73,79),(83,89),(97,101),(103,107),(109,113)}
private def evenWheel : Finset ℕ := {3,5,7,11,13,17,19}

private theorem evenWheel_classify (q : Fin 20) :
    q.val.Prime → q.val = 2 ∨ q.val ∈ evenWheel := by
  revert q
  decide +kernel

set_option maxHeartbeats 500000 in
private theorem pairedWheel_classify (q : Fin 114) :
    q.val.Prime → q.val ∈ ({2,3,5} : Finset ℕ) ∨ q.val ∈ oddWheel ∨
      ∃ d ∈ pairedWheel, q.val = d.1 ∨ q.val = d.2 := by
  revert q
  decide +kernel

private theorem small_dvd (q : ℕ) (hq : q ∈ ({2,3,5} : Finset ℕ)) : q ∣ 30 := by
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> decide

private theorem paired_positive (d : ℕ × ℕ) (hd : d ∈ pairedWheel) : 0 < d.1 ∧ 0 < d.2 := by
  simp only [pairedWheel, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem even_bound (n : ℕ) (hn : 100000002 ≤ n) (he : Even n) :
    ∃ T : Finset ℕ,
      evenWheel.powerset.inf' (powerset_nonempty evenWheel)
        (fun H => (row 20 100000000 evenWheel H).card -
          ∑ q ∈ (Ico 20 1721).filter Nat.Prime, one (row 20 100000000 evenWheel H) q) ≤ T.card ∧
      ∀ p ∈ T, p.Prime ∧ p ≤ 100000000 ∧ 2 ≤ n-p ∧
        ∀ q : ℕ, q.Prime → q ∣ n-p → 1721 ≤ q := by
  obtain ⟨H, hH, T, hT, hp⟩ := lowerBound 20 100000000 1721 n evenWheel
    ((Ico 20 1721).filter Nat.Prime) ∅ hn
    (fun q hq => ((mem_filter.mp hq).2).pos) (by simp) (by
      intro q hq hcut
      by_cases hsmall : q < 20
      · rcases evenWheel_classify ⟨q, hsmall⟩ hq with heq | hmem
        · have heq' : q = 2 := heq
          refine Or.inr (Or.inr (Or.inr ⟨hsmall, ?_⟩))
          rw [heq']
          exact even_iff_two_dvd.mp he
        · exact Or.inl hmem
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hcut⟩, hq⟩)))
  rw [sum_empty, Nat.add_zero] at hT
  exact ⟨T, (inf'_le _ hH).trans hT, hp⟩

private def balance (H : Finset ℕ) : ℕ :=
  (row 30 1926574681 oddWheel H).card -
    ((∑ q ∈ (Ico 114 7643).filter Nat.Prime, one (row 30 1926574681 oddWheel H) q) +
     (∑ d ∈ pairedWheel, two (row 30 1926574681 oddWheel H) d))

private def pairedFloor : ℕ := oddWheel.powerset.inf' (powerset_nonempty oddWheel) balance

private theorem paired_bound (n : ℕ) (hn : 1926574683 ≤ n) (h30 : 30 ∣ n) :
    ∃ T : Finset ℕ, pairedFloor ≤ T.card ∧
      ∀ p ∈ T, p.Prime ∧ p ≤ 1926574681 ∧ 2 ≤ n-p ∧
        ∀ q : ℕ, q.Prime → q ∣ n-p → 7643 ≤ q := by
  obtain ⟨H, hH, T, hT, hp⟩ := lowerBound 30 1926574681 7643 n oddWheel
    ((Ico 114 7643).filter Nat.Prime) pairedWheel hn
    (fun q hq => ((mem_filter.mp hq).2).pos) paired_positive (by
      intro q hq hc
      by_cases hsmall : q < 114
      · rcases pairedWheel_classify ⟨q, hsmall⟩ hq with h | h | h
        · have h' : q ∈ ({2,3,5} : Finset ℕ) := h
          have hqlo : q < 30 := by
            simp only [mem_insert, mem_singleton] at h'
            omega
          exact Or.inr (Or.inr (Or.inr ⟨hqlo, (small_dvd q h').trans h30⟩))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hc⟩, hq⟩)))
  exact ⟨T, (inf'_le balance hH).trans hT, hp⟩

private theorem endpoint_lt :
    Real.exp (Real.exp (19/5)) < (7643 : ℝ)^5 := by
  have hinner : Real.exp (19/5) < 44 + 12/17 := by
    apply lt_of_pow_lt_pow_left₀ 5 (by norm_num)
    calc
      Real.exp (19/5) ^ 5 = Real.exp 1 ^ 19 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      _ < (2.7182818286 : ℝ)^19 :=
        pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide)
      _ < (44 + 12/17 : ℝ)^5 := by norm_num
  have htail : Real.exp (12/17) < 2.026 := by
    apply lt_of_pow_lt_pow_left₀ 17 (by norm_num)
    calc
      Real.exp (12/17) ^ 17 = Real.exp 1 ^ 12 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      _ < (2.7182818286 : ℝ)^12 :=
        pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide)
      _ < (2.026 : ℝ)^17 := by norm_num
  calc
    _ < Real.exp (44 + 12/17) := Real.exp_lt_exp.mpr hinner
    _ = Real.exp 1 ^ 44 * Real.exp (12/17) := by
      rw [Real.exp_add, ← Real.exp_nat_mul]
      norm_num
    _ ≤ (2.7182818286 : ℝ)^44 * 2.026 :=
      mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 44)
        htail.le (Real.exp_pos _).le (by positivity)
    _ < _ := by norm_num

private theorem final_bound (lower n : ℕ) (hn : 4000000000000000000 < n)
    (hend : (n : ℝ) < Real.exp (Real.exp (19/5)))
    (hbound : ∃ S : Finset ℕ, lower ≤ S.card ∧
      ∀ p ∈ S, p.Prime ∧ p ≤ 1926574681 ∧ 2 ≤ n-p ∧
        ∀ q : ℕ, q.Prime → q ∣ n-p → 7643 ≤ q) :
    ∃ T : Finset ℕ, lower - 4 ≤ T.card ∧
      ∀ p ∈ T, p.Prime ∧ p ≤ 1926574681 ∧ ¬p ∣ n ∧ 2 ≤ n-p ∧
        (n-p).primeFactorsList.length ≤ 4 ∧
          ((Ico 2 7643).filter (fun q => q.Prime ∧ q ∣ n-p)) = ∅ := by
  have hsize : n < (7643 : ℕ)^5 := by
    exact_mod_cast hend.trans endpoint_lt
  obtain ⟨S, hS, hs⟩ := hbound
  let bad := S.filter fun p => p ∣ n
  have hbsub : bad ⊆ S := filter_subset ..
  have hbdiv : bad ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hps, hpd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hs p hps).1, hpd, by omega⟩
  have hprod : (∏ p ∈ bad, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ id hbdiv).trans (Nat.prod_primeFactors_dvd n)
  have hbad (p : ℕ) (hp : p ∈ bad) : 7643 ≤ p := by
    obtain ⟨hps, hpd⟩ := mem_filter.mp hp
    exact (hs p hps).2.2.2 p (hs p hps).1 (Nat.dvd_sub hpd (dvd_refl p))
  have hbadCard : bad.card ≤ 4 := by
    by_contra! h
    exact (not_le_of_gt hsize) ((Nat.pow_le_pow_right (by decide) h).trans
      ((pow_card_le_prod bad id 7643 hbad).trans (Nat.le_of_dvd (by omega) hprod)))
  refine ⟨S \ bad, ?_, ?_⟩
  · rw [card_sdiff_of_subset hbsub]
    exact (Nat.sub_le_sub_right hS 4).trans (Nat.sub_le_sub_left hbadCard S.card)
  · intro p hp
    obtain ⟨hps, hpb⟩ := mem_sdiff.mp hp
    obtain ⟨hcp, hpmax, hrem, hrough⟩ := hs p hps
    have hnp : ¬p ∣ n := fun h => hpb (mem_filter.mpr ⟨hps, h⟩)
    refine ⟨hcp, hpmax, hnp, hrem, ?_, ?_⟩
    · by_contra! h
      have hpow := Conjectures.Goldbach.FiniteRoughFactorPower (n-p) 7643 hrem (by decide) hrough
      exact (not_le_of_gt hsize) ((Nat.pow_le_pow_right (by decide) h).trans
        (hpow.trans (Nat.sub_le _ _)))
    · apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hi, hprime, hdiv⟩ := mem_filter.mp hq
      exact (not_le_of_gt (mem_Ico.mp hi).2) (hrough q hprime hdiv)

private def separate (H : Finset ℕ) : ℕ :=
  (row 30 1926574681 oddWheel H).card -
    ((∑ q ∈ (Ico 114 7643).filter Nat.Prime, one (row 30 1926574681 oddWheel H) q) +
     (∑ d ∈ pairedWheel, (one (row 30 1926574681 oddWheel H) d.1 +
       one (row 30 1926574681 oddWheel H) d.2)))

private theorem individual_le :
    oddWheel.powerset.inf' (powerset_nonempty oddWheel) separate ≤ pairedFloor := by
  apply le_inf'
  intro H hH
  refine (inf'_le separate hH).trans ?_
  apply Nat.sub_le_sub_left
  exact Nat.add_le_add_left (sum_le_sum fun d _ => two_le_one _ d) _

end PairedWheelProof

open PairedWheelProof

set_option maxRecDepth 5000 in
theorem Conjectures.Goldbach.FinitePairedWheelSiftedSupport : (let small : Finset ℕ := {7,11,13,17,19,23,29}
let pairs : Finset (ℕ × ℕ) := {(31,37),(41,43),(47,53),(59,61),(67,71),(73,79),(83,89),(97,101),(103,107),(109,113)}
let singles : Finset ℕ := (Finset.Ico 114 7643).filter Nat.Prime
let row (H : Finset ℕ) : Finset ℕ := (Finset.Icc 30 1926574681).filter fun p =>
  p.Prime ∧ ∀ q∈small, (q∈H ↔ q/2<p % q)
let one (S : Finset ℕ) (q : ℕ) : ℕ := (Finset.range q).sup fun a =>
  (S.filter (fun p => p % q=a)).card
let two (S : Finset ℕ) (d : ℕ × ℕ) : ℕ := ((Finset.range d.1) ×ˢ (Finset.range d.2)).sup fun ab =>
  (S.filter (fun p => p % d.1=ab.1 ∨ p % d.2=ab.2)).card
let balance (H : Finset ℕ) : ℕ := (row H).card -
  ((∑ q∈singles,one (row H) q)+(∑ d∈pairs,two (row H) d))
let separate (H : Finset ℕ) : ℕ := (row H).card -
  ((∑ q∈singles,one (row H) q)+(∑ d∈pairs,(one (row H) d.1+one (row H) d.2)))
let floor : ℕ := small.powerset.inf' (Finset.powerset_nonempty small) balance
let individual : ℕ := small.powerset.inf' (Finset.powerset_nonempty small) separate
let evenSmall : Finset ℕ := {3,5,7,11,13,17,19}
let evenSingles : Finset ℕ := (Finset.Ico 20 1721).filter Nat.Prime
let evenRow (H : Finset ℕ) : Finset ℕ := (Finset.Icc 20 100000000).filter fun p =>
  p.Prime ∧ ∀ q∈evenSmall, (q∈H ↔ q/2<p % q)
let evenBalance (H : Finset ℕ) : ℕ := (evenRow H).card - ∑ q∈evenSingles,one (evenRow H) q
let evenFloor : ℕ := evenSmall.powerset.inf' (Finset.powerset_nonempty evenSmall) evenBalance
individual≤floor ∧
(∀ n : ℕ, 100000002≤n → Even n →
  ∃ T : Finset ℕ, evenFloor≤T.card ∧ ∀ p∈T, p.Prime ∧ p≤100000000 ∧ 2≤n-p ∧
    ∀ q : ℕ, q.Prime → q∣n-p → 1721≤q) ∧
(∀ n : ℕ, 1926574683≤n → 30∣n →
  ∃ T : Finset ℕ, floor≤T.card ∧ ∀ p∈T, p.Prime ∧ p≤1926574681 ∧ 2≤n-p ∧
    ∀ q : ℕ, q.Prime → q∣n-p → 7643≤q) ∧
(∀ n : ℕ, 4000000000000000000<n → 30∣n → (n:ℝ)<Real.exp (Real.exp (19/5)) →
  ∃ T : Finset ℕ, floor-4≤T.card ∧ ∀ p∈T, p.Prime ∧ p≤1926574681 ∧ ¬p∣n ∧ 2≤n-p ∧
    (n-p).primeFactorsList.length≤4 ∧ ((Finset.Ico 2 7643).filter
      (fun q => Nat.Prime q ∧ q∣n-p))=∅)) := by
  intro small pairs singles row one two balance separate floor individual evenSmall evenSingles evenRow evenBalance evenFloor
  refine ⟨individual_le, even_bound, paired_bound, ?_⟩
  intro n hn h30 hend
  exact final_bound floor n hn hend (paired_bound n (by omega) h30)
