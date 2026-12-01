import Mathlib
import Conjectures.Goldbach.FiniteRoughFactorPower

namespace PairedWheelProof
open Finset

private def small : Finset ℕ := {7,11,13,17,19,23,29}
private def pairs : Finset (ℕ × ℕ) :=
  {(31,37),(41,43),(47,53),(59,61),(67,71),(73,79),(83,89),(97,101),(103,107),(109,113)}
private def singles := (Ico 114 7643).filter Nat.Prime
private def evenSmall : Finset ℕ := {3,5,7,11,13,17,19}
private def evenSingles := (Ico 20 1721).filter Nat.Prime

private def row (lo hi : ℕ) (base H : Finset ℕ) := (Icc lo hi).filter fun p =>
  p.Prime ∧ ∀ q ∈ base, (q ∈ H ↔ q / 2 < p % q)
private def one (S : Finset ℕ) (q : ℕ) := (range q).sup fun a =>
  (S.filter fun p => p % q = a).card
private def two (S : Finset ℕ) (d : ℕ × ℕ) := (range d.1 ×ˢ range d.2).sup fun ab =>
  (S.filter fun p => p % d.1 = ab.1 ∨ p % d.2 = ab.2).card

private theorem two_le (S : Finset ℕ) (d : ℕ × ℕ) :
    two S d ≤ one S d.1 + one S d.2 := by
  apply Finset.sup_le
  intro ab hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  rw [Finset.filter_or]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.le_sup (f := fun a => (S.filter fun p => p % d.1 = a).card) ha)
    (Finset.le_sup (f := fun b => (S.filter fun p => p % d.2 = b).card) hb))

private def choiceRow (base : Finset ℕ) (n : ℕ) := base.filter fun q => n % q ≤ q / 2

private theorem avoid_base {base : Finset ℕ} {n lo hi p q : ℕ}
    (hp : p ∈ row lo hi base (choiceRow base n)) (hq : q ∈ base) :
    p % q ≠ n % q := by
  obtain ⟨_, _, h⟩ := Finset.mem_filter.mp hp
  have hh := h q hq
  simp only [choiceRow, Finset.mem_filter, hq, true_and] at hh
  intro heq
  rw [heq] at hh
  omega

private def forbidden (S : Finset ℕ) (n : ℕ) (sing : Finset ℕ) (ds : Finset (ℕ × ℕ)) :=
  (sing.biUnion fun q => S.filter fun p => p % q = n % q) ∪
  (ds.biUnion fun d => S.filter fun p => p % d.1 = n % d.1 ∨ p % d.2 = n % d.2)

private theorem remaining (S : Finset ℕ) (n : ℕ) (sing : Finset ℕ) (ds : Finset (ℕ × ℕ))
    (hs : ∀ q ∈ sing, 0 < q) (hd : ∀ d ∈ ds, 0 < d.1 ∧ 0 < d.2) :
    S.card - ((∑ q ∈ sing, one S q) + ∑ d ∈ ds, two S d) ≤
    (S \ forbidden S n sing ds).card := by
  apply le_trans _ (Finset.le_card_sdiff _ _)
  apply Nat.sub_le_sub_left
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro q hq
    exact Finset.le_sup (f := fun a => (S.filter fun p => p % q = a).card)
      (Finset.mem_range.mpr (Nat.mod_lt _ (hs q hq)))
  · apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro d hmem
    obtain ⟨h1,h2⟩ := hd d hmem
    exact Finset.le_sup (f := fun ab : ℕ × ℕ =>
      (S.filter fun p => p % d.1 = ab.1 ∨ p % d.2 = ab.2).card)
      (b := (n % d.1, n % d.2))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n h1),
        Finset.mem_range.mpr (Nat.mod_lt n h2)⟩)

private theorem avoid_single {S : Finset ℕ} {n p q : ℕ} {sing : Finset ℕ}
    {ds : Finset (ℕ × ℕ)} (hp : p ∈ S \ forbidden S n sing ds) (hq : q ∈ sing) :
    p % q ≠ n % q := by
  obtain ⟨hS, hnot⟩ := Finset.mem_sdiff.mp hp
  intro hh
  exact hnot (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨q,hq,Finset.mem_filter.mpr ⟨hS,hh⟩⟩))

private theorem avoid_pair {S : Finset ℕ} {n p : ℕ} {sing : Finset ℕ}
    {ds : Finset (ℕ × ℕ)} (hp : p ∈ S \ forbidden S n sing ds) {d : ℕ × ℕ}
    (hd : d ∈ ds) : ¬ (p % d.1 = n % d.1 ∨ p % d.2 = n % d.2) := by
  obtain ⟨hS, hnot⟩ := Finset.mem_sdiff.mp hp
  intro hh
  exact hnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨d,hd,Finset.mem_filter.mpr ⟨hS,hh⟩⟩))

private theorem even_cover (q : Fin 20) : q.val.Prime → q.val = 2 ∨ q.val ∈ evenSmall := by
  revert q
  decide

private theorem pair_cover (q : Fin 114) : q.val.Prime →
    q.val ∣ 30 ∨ q.val ∈ small ∨ ∃ d ∈ pairs, q.val = d.1 ∨ q.val = d.2 := by
  revert q
  decide

private theorem row_info {lo hi p : ℕ} {base H : Finset ℕ} (hp : p ∈ row lo hi base H) :
    lo ≤ p ∧ p ≤ hi ∧ p.Prime := by
  obtain ⟨hI, hprime, _⟩ := Finset.mem_filter.mp hp
  exact ⟨(mem_Icc.mp hI).1, (mem_Icc.mp hI).2, hprime⟩

private theorem supported (lo hi y n : ℕ) (base sing : Finset ℕ) (ds : Finset (ℕ × ℕ))
    (bound : ℕ)
    (budget : ∀ H ⊆ base, bound ≤ (row lo hi base H).card -
      ((∑ q ∈ sing, one (row lo hi base H) q) + ∑ d ∈ ds, two (row lo hi base H) d))
    (hn : hi + 2 ≤ n) (hsing : ∀ q ∈ sing, 0 < q)
    (hpair : ∀ d ∈ ds, 0 < d.1 ∧ 0 < d.2)
    (classify : ∀ q : ℕ, q.Prime → q < y → (q ∣ n ∧ q < lo) ∨ q ∈ base ∨
        q ∈ sing ∨ ∃ d ∈ ds, q = d.1 ∨ q = d.2) :
    ∃ T : Finset ℕ, bound ≤ T.card ∧
      ∀ p ∈ T, p.Prime ∧ p ≤ hi ∧ 2 ≤ n-p ∧
        ∀ q : ℕ, q.Prime → q ∣ n-p → y ≤ q := by
  let H := choiceRow base n
  let S := row lo hi base H
  let T := S \ forbidden S n sing ds
  refine ⟨T, ?_, ?_⟩
  · exact (budget H (filter_subset _ _)).trans (remaining S n sing ds hsing hpair)
  · intro p hp
    have hS : p ∈ S := Finset.sdiff_subset (s := S) (t := forbidden S n sing ds) hp
    obtain ⟨hl,hu,hprime⟩ := row_info (lo := lo) (hi := hi) (base := base) (H := H) hS
    refine ⟨hprime, hu, by omega, ?_⟩
    intro q hq hd
    have heq : p % q = n % q := (Nat.modEq_iff_dvd' (by omega : p ≤ n)).mpr hd
    by_contra! hlt
    rcases classify q hq hlt with ⟨hqn,hql⟩ | h | h | ⟨d,hh,h | h⟩
    · have hz : p % q = 0 := heq.trans (Nat.dvd_iff_mod_eq_zero.mp hqn)
      rcases (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero hz) with h1 | hqp
      · exact hq.ne_one h1
      · omega
    · exact avoid_base (lo := lo) (hi := hi) (base := base) (n := n) hS h heq
    · exact avoid_single (S := S) (n := n) (sing := sing) (ds := ds) hp h heq
    · exact avoid_pair (S := S) (n := n) (sing := sing) (ds := ds) hp hh (Or.inl (h ▸ heq))
    · exact avoid_pair (S := S) (n := n) (sing := sing) (ds := ds) hp hh (Or.inr (h ▸ heq))

private theorem even_case (bound : ℕ) (budget : ∀ H ⊆ evenSmall,
    bound ≤ (row 20 100000000 evenSmall H).card -
      ∑ q ∈ evenSingles, one (row 20 100000000 evenSmall H) q)
    (n : ℕ) (hn : 100000002 ≤ n) (he : Even n) :
    ∃ T : Finset ℕ, bound ≤ T.card ∧ ∀ p ∈ T, p.Prime ∧ p ≤ 100000000 ∧
      2 ≤ n-p ∧ ∀ q : ℕ, q.Prime → q ∣ n-p → 1721 ≤ q := by
  have classify (q : ℕ) (hq : q.Prime) (hy : q < 1721) :
      (q ∣ n ∧ q < 20) ∨ q ∈ evenSmall ∨ q ∈ evenSingles ∨
        ∃ d ∈ (∅ : Finset (ℕ × ℕ)), q = d.1 ∨ q = d.2 := by
    by_cases h20 : q < 20
    · rcases even_cover ⟨q,h20⟩ hq with h | h
      · change q = 2 at h
        subst q
        exact Or.inl ⟨he.two_dvd,by decide⟩
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hy⟩,hq⟩)))
  refine supported 20 100000000 1721 n evenSmall evenSingles ∅ bound ?_ hn
    (fun q hq => (Finset.mem_filter.mp hq).2.pos) (by simp) classify
  intro H hH
  rw [Finset.sum_empty,Nat.add_zero]
  exact budget H hH

private theorem pair_case (bound : ℕ) (budget : ∀ H ⊆ small,
    bound ≤ (row 30 1926574681 small H).card - ((∑ q ∈ singles, one (row 30 1926574681 small H) q) +
      ∑ d ∈ pairs, two (row 30 1926574681 small H) d))
    (n : ℕ) (hn : 1926574683 ≤ n) (h30 : 30 ∣ n) :
    ∃ T : Finset ℕ, bound ≤ T.card ∧ ∀ p ∈ T, p.Prime ∧ p ≤ 1926574681 ∧
      2 ≤ n-p ∧ ∀ q : ℕ, q.Prime → q ∣ n-p → 7643 ≤ q := by
  refine supported 30 1926574681 7643 n small singles pairs bound budget hn
    (fun q hq => (Finset.mem_filter.mp hq).2.pos) (by decide) ?_
  intro q hq hy
  by_cases h114 : q < 114
  · rcases pair_cover ⟨q,h114⟩ hq with h | h | h
    · have hle : q ≤ 30 := Nat.le_of_dvd (by decide) h
      have hne : q ≠ 30 := fun e => (by decide : ¬ Nat.Prime 30) (e ▸ hq)
      exact Or.inl ⟨h.trans h30,by omega⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hy⟩,hq⟩)))

private theorem const_bound : Real.exp (Real.exp (19/5)) < (7643:ℝ)^5 := by
  have he : Real.exp (19/5) < (44.702 : ℝ) := by
    by_contra! hf
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 44.702) hf 5
    rw [← Real.exp_nat_mul] at hp
    norm_num1 at hp
    have h19 : Real.exp 19 = Real.exp 1 ^ 19 := by
      simp
    rw [h19] at hp
    have h := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide : 19 ≠ 0)
    norm_num at hp h
    linarith
  have hlog : Real.log (7680:ℝ) = Real.log 3 + 9 * Real.log 2 + Real.log 5 := by
    rw [show (7680:ℝ) = (3*2^9)*5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hx := Real.log_le_sub_one_of_pos (by norm_num : 0 < (7680/7643:ℝ))
  rw [Real.log_div (by norm_num) (by norm_num)] at hx
  rw [← Real.exp_log (by positivity : 0 < (7643:ℝ)^5), Real.exp_lt_exp, Real.log_pow]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

private theorem trimmed (bound : ℕ)
    (sift : ∀ n : ℕ, 1926574683 ≤ n → 30 ∣ n → ∃ T : Finset ℕ, bound ≤ T.card ∧
      ∀ p ∈ T, p.Prime ∧ p ≤ 1926574681 ∧ 2 ≤ n-p ∧ ∀ q : ℕ, q.Prime → q ∣ n-p → 7643 ≤ q)
    (n : ℕ) (hn : 4000000000000000000 < n) (h30 : 30 ∣ n)
    (hcap : (n:ℝ) < Real.exp (Real.exp (19/5))) :
    ∃ T : Finset ℕ, bound-4 ≤ T.card ∧ ∀ p ∈ T, p.Prime ∧ p ≤ 1926574681 ∧
      ¬p ∣ n ∧ 2 ≤ n-p ∧ (n-p).primeFactorsList.length ≤ 4 ∧
      ((Ico 2 7643).filter (fun q => Nat.Prime q ∧ q ∣ n-p)) = ∅ := by
  obtain ⟨S,hS,hs⟩ := sift n (by omega) h30
  have hbound : n < 7643^5 := by exact_mod_cast hcap.trans const_bound
  let bad := S.filter fun p => p ∣ n
  have hbad : bad.card ≤ 4 := by
    have hsub : bad ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨hpS, hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(hs p hpS).1,hd,by omega⟩
    have hprod : (∏ p ∈ bad, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans n.prod_primeFactors_dvd
    have hpow : 7643 ^ bad.card ≤ ∏ p ∈ bad, p := by
      calc
        7643 ^ bad.card = ∏ _p ∈ bad, 7643 := by simp
        _ ≤ _ := Finset.prod_le_prod (fun p hp => by
          obtain ⟨hpS, hd⟩ := mem_filter.mp hp
          have h := hs p hpS
          exact h.2.2.2 p h.1 (Nat.dvd_sub hd (dvd_refl p)))
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 7643) (show 5 ≤ bad.card by omega)
    have hpn := Nat.le_of_dvd (by omega : 0 < n) hprod
    omega
  refine ⟨S \ bad, (show bound-4 ≤ S.card-bad.card by omega).trans (Finset.le_card_sdiff _ _), ?_⟩
  intro p hp
  obtain ⟨hpS,hb⟩ := mem_sdiff.mp hp
  obtain ⟨hprime,hu,hr,hrough⟩ := hs p hpS
  refine ⟨hprime,hu,(fun hd => hb (mem_filter.mpr ⟨hpS,hd⟩)),hr,?_,?_⟩
  · have hpow := Conjectures.Goldbach.FiniteRoughFactorPower (n-p) 7643 hr (by decide) hrough
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 7643)
      (show 5 ≤ (n-p).primeFactorsList.length by omega)
    omega
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hqI,hprime',hd⟩ := mem_filter.mp hq
    have := hrough q hprime' hd
    have := (mem_Ico.mp hqI).2
    omega

end PairedWheelProof

theorem Conjectures.Goldbach.FinitePairedWheelSiftedSupport :
let small : Finset ℕ := {7,11,13,17,19,23,29}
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
      (fun q => Nat.Prime q ∧ q∣n-p))=∅) := by
  intro sm ps ss rows fee1 fee2 bal sep fl individual esm ess erows ebal ef
  have hc (S : Finset ℕ) (d : ℕ × ℕ) : fee2 S d ≤ fee1 S d.1 + fee1 S d.2 :=
    PairedWheelProof.two_le S d
  have hb : individual ≤ fl := by
    apply Finset.le_inf'
    intro H hH
    refine (Finset.inf'_le sep hH).trans ?_
    exact Nat.sub_le_sub_left (Nat.add_le_add_left (Finset.sum_le_sum
      (fun d (_ : d ∈ ps) => hc (rows H) d)) _) _
  have evenBound (H : Finset ℕ) (hh : H ⊆ esm) : ef ≤ ebal H :=
    Finset.inf'_le ebal (Finset.mem_powerset.mpr hh)
  have pairBound (H : Finset ℕ) (hh : H ⊆ sm) : fl ≤ bal H :=
    Finset.inf'_le bal (Finset.mem_powerset.mpr hh)
  have sift := PairedWheelProof.pair_case fl pairBound
  exact ⟨hb, PairedWheelProof.even_case ef evenBound, sift, PairedWheelProof.trimmed fl sift⟩
