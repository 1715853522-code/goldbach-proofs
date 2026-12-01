import Mathlib

/-
Paired residue obstructions and the four-factor support of the sieve.

No computation with the tables is needed: the statement keeps the exact finite expressions, and
all four parts follow from the definitions.

* The paired charge is at most the separate charge: the fibre of a disjunction is covered by the
  two fibres, so each supremum over pairs of residues is at most the sum of the two suprema over
  single residues.
* For a target n, take the table H of the small primes q with n mod q in the lower half.  A prime
  p of this table has p mod q in the other half, so no small prime divides n - p.  Removing from
  the table, for every larger prime q of the sieve range, the fibre p = n mod q (for a pair of
  primes, the union of the two fibres) removes at most the supremum charged in the statement, and
  what is left has no prime factor in the sieve range.  The primes 2, 3, 5 (or 2 in the even
  case) divide n, so they cannot divide n - p unless they divide the prime p.
* Below exp(exp(19/5)) < 7643^5 a number with all prime factors at least 7643 has at most four of
  them, and at most four primes of the support can divide n.  The comparison of exp(exp(19/5))
  with 7643^5 uses exp 1 < 2.7182818286 and 1 + x + x^2/2 <= exp x.
-/

namespace PairedWheel

open Finset

/-- Sieve by forbidden fibres: a lower bound for the number of survivors. -/
theorem card_survivors (S : Finset ℕ) (ι₁ : Finset ℕ) (ι₂ : Finset (ℕ × ℕ)) (n : ℕ)
    (b₁ : ℕ → ℕ) (b₂ : ℕ × ℕ → ℕ)
    (h₁ : ∀ q ∈ ι₁, (S.filter (fun p => p % q = n % q)).card ≤ b₁ q)
    (h₂ : ∀ d ∈ ι₂, (S.filter (fun p => p % d.1 = n % d.1 ∨ p % d.2 = n % d.2)).card ≤ b₂ d) :
    S.card - ((∑ q ∈ ι₁, b₁ q) + (∑ d ∈ ι₂, b₂ d)) ≤
      (S.filter (fun p => (∀ q ∈ ι₁, p % q ≠ n % q) ∧
        (∀ d ∈ ι₂, p % d.1 ≠ n % d.1 ∧ p % d.2 ≠ n % d.2))).card := by
  classical
  have hsub : S ⊆ (S.filter (fun p => (∀ q ∈ ι₁, p % q ≠ n % q) ∧
        (∀ d ∈ ι₂, p % d.1 ≠ n % d.1 ∧ p % d.2 ≠ n % d.2))) ∪
      ((ι₁.biUnion (fun q => S.filter (fun p => p % q = n % q))) ∪
        (ι₂.biUnion (fun d => S.filter (fun p => p % d.1 = n % d.1 ∨ p % d.2 = n % d.2)))) := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hg : (∀ q ∈ ι₁, p % q ≠ n % q) ∧ (∀ d ∈ ι₂, p % d.1 ≠ n % d.1 ∧ p % d.2 ≠ n % d.2)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp, hg⟩)
    · right
      rw [not_and_or] at hg
      rcases hg with hg | hg
      · left
        push_neg at hg
        obtain ⟨q, hq, hpq⟩ := hg
        exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hp, hpq⟩⟩
      · right
        push_neg at hg
        obtain ⟨d, hd, hpd⟩ := hg
        refine Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hp, ?_⟩⟩
        by_cases h1 : p % d.1 = n % d.1
        · exact Or.inl h1
        · exact Or.inr (hpd h1)
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (S.filter (fun p => (∀ q ∈ ι₁, p % q ≠ n % q) ∧
        (∀ d ∈ ι₂, p % d.1 ≠ n % d.1 ∧ p % d.2 ≠ n % d.2)))
      ((ι₁.biUnion (fun q => S.filter (fun p => p % q = n % q))) ∪
        (ι₂.biUnion (fun d => S.filter (fun p => p % d.1 = n % d.1 ∨ p % d.2 = n % d.2))))
  have hc3 := Finset.card_union_le (ι₁.biUnion (fun q => S.filter (fun p => p % q = n % q)))
        (ι₂.biUnion (fun d => S.filter (fun p => p % d.1 = n % d.1 ∨ p % d.2 = n % d.2)))
  have hc4 : (ι₁.biUnion (fun q => S.filter (fun p => p % q = n % q))).card ≤ ∑ q ∈ ι₁, b₁ q :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum h₁)
  have hc5 : (ι₂.biUnion (fun d => S.filter (fun p => p % d.1 = n % d.1 ∨ p % d.2 = n % d.2))).card
      ≤ ∑ d ∈ ι₂, b₂ d :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum h₂)
  omega

theorem mod_eq_of_dvd_sub (n p q : ℕ) (hpn : p ≤ n) (h : q ∣ n - p) : p % q = n % q :=
  (Nat.modEq_iff_dvd' hpn).mpr h

theorem small_prime_cases (q : ℕ) (hq : q.Prime) (h : q < 114) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q ∈ ({7, 11, 13, 17, 19, 23, 29} : Finset ℕ) ∨
      ∃ d ∈ ({(31, 37), (41, 43), (47, 53), (59, 61), (67, 71), (73, 79), (83, 89), (97, 101),
        (103, 107), (109, 113)} : Finset (ℕ × ℕ)), q = d.1 ∨ q = d.2 := by
  interval_cases q <;> first | decide | (exfalso; norm_num at hq)

theorem even_small_prime_cases (q : ℕ) (hq : q.Prime) (h : q < 20) :
    q = 2 ∨ q ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by
  interval_cases q <;> first | decide | (exfalso; norm_num at hq)

theorem pairs_pos (d : ℕ × ℕ) (hd : d ∈ ({(31, 37), (41, 43), (47, 53), (59, 61), (67, 71),
    (73, 79), (83, 89), (97, 101), (103, 107), (109, 113)} : Finset (ℕ × ℕ))) :
    0 < d.1 ∧ 0 < d.2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem small_pos (q : ℕ) (hq : q ∈ ({7, 11, 13, 17, 19, 23, 29} : Finset ℕ)) : 0 < q := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The numerical comparison behind the four-factor bound. -/
theorem exp_exp_le : Real.exp (Real.exp (19 / 5)) ≤ (7643 : ℝ) ^ 5 := by
  have he := Real.exp_one_lt_d9
  have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  -- exp(19/5) is at most 44.705
  have hA : Real.exp (19 / 5) ≤ 44705 / 1000 := by
    have h1 : Real.exp (19 / 5) ^ 5 = Real.exp 1 ^ 19 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    have h2 : Real.exp 1 ^ 19 ≤ (2.7182818286 : ℝ) ^ 19 := pow_le_pow_left₀ he0.le he.le 19
    have h3 : (2.7182818286 : ℝ) ^ 19 ≤ (44705 / 1000 : ℝ) ^ 5 := by norm_num
    have h4 : Real.exp (19 / 5) ^ 5 ≤ (44705 / 1000 : ℝ) ^ 5 := by
      rw [h1]
      exact h2.trans h3
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4
  -- exp(8.941) is at most 7643
  have hB : Real.exp (8941 / 1000) ≤ 7643 := by
    have h1 : Real.exp (8941 / 1000) = Real.exp 1 ^ 9 / Real.exp (59 / 1000) := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      norm_num
    have h2 : Real.exp 1 ^ 9 ≤ (2.7182818286 : ℝ) ^ 9 := pow_le_pow_left₀ he0.le he.le 9
    have h3 : (1 : ℝ) + 59 / 1000 + (59 / 1000) ^ 2 / 2 ≤ Real.exp (59 / 1000) :=
      Real.quadratic_le_exp_of_nonneg (by norm_num)
    have h4 : (0 : ℝ) < Real.exp (59 / 1000) := Real.exp_pos _
    rw [h1, div_le_iff₀ h4]
    have h5 : (2.7182818286 : ℝ) ^ 9 ≤ 7643 * (1 + 59 / 1000 + (59 / 1000) ^ 2 / 2) := by norm_num
    have h6 : (7643 : ℝ) * (1 + 59 / 1000 + (59 / 1000) ^ 2 / 2) ≤ 7643 * Real.exp (59 / 1000) :=
      mul_le_mul_of_nonneg_left h3 (by norm_num)
    linarith
  have hC : Real.exp (44705 / 1000) ≤ (7643 : ℝ) ^ 5 := by
    have h1 : Real.exp (44705 / 1000) = Real.exp (8941 / 1000) ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hB 5
  exact le_trans (Real.exp_le_exp.mpr hA) hC

/-- A number below `z ^ 5` all of whose prime factors are at least `z` has at most four of them. -/
theorem rough_factor_count (m z : ℕ) (hm0 : m ≠ 0) (hz : 1 < z) (hm : m < z ^ 5)
    (h : ∀ q : ℕ, q.Prime → q ∣ m → z ≤ q) : m.primeFactorsList.length ≤ 4 := by
  have h1 : z ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod := by
    apply List.pow_card_le_prod
    intro q hq
    exact h q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)
  rw [Nat.prod_primeFactorsList hm0] at h1
  have h2 : z ^ m.primeFactorsList.length < z ^ 5 := lt_of_le_of_lt h1 hm
  have h3 := (Nat.pow_lt_pow_iff_right hz).mp h2
  omega

/-- At most four distinct primes that are at least `z` divide a number below `z ^ 5`. -/
theorem card_large_prime_divisors (n z : ℕ) (hn0 : n ≠ 0) (hz : 1 < z) (hn : n < z ^ 5)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ z ≤ p ∧ p ∣ n) : P.card ≤ 4 := by
  have h1 : z ^ P.card ≤ ∏ p ∈ P, p := Finset.pow_card_le_prod P (fun p => p) z (fun p hp => (hP p hp).2.1)
  have h2 : (∏ p ∈ P, p) ∣ n :=
    Finset.prod_primes_dvd n (fun p hp => (hP p hp).1.prime) (fun p hp => (hP p hp).2.2)
  have h3 : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h2
  have h4 : z ^ P.card < z ^ 5 := lt_of_le_of_lt (h1.trans h3) hn
  have h5 := (Nat.pow_lt_pow_iff_right hz).mp h4
  omega

end PairedWheel

open PairedWheel in
/-- The task statement. -/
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
  classical
  intro small pairs singles row one two balance separate floor individual evenSmall evenSingles
    evenRow evenBalance evenFloor
  -- the fibre counts are bounded by the suprema
  have hone : ∀ (S : Finset ℕ) (q n : ℕ), 0 < q →
      (S.filter (fun p => p % q = n % q)).card ≤ one S q := by
    intro S q n hq
    exact Finset.le_sup (f := fun a => (S.filter (fun p => p % q = a)).card)
      (Finset.mem_range.mpr (Nat.mod_lt n hq))
  have htwo : ∀ (S : Finset ℕ) (d : ℕ × ℕ) (n : ℕ), 0 < d.1 → 0 < d.2 →
      (S.filter (fun p => p % d.1 = n % d.1 ∨ p % d.2 = n % d.2)).card ≤ two S d := by
    intro S d n h1 h2
    exact Finset.le_sup (f := fun ab : ℕ × ℕ =>
      (S.filter (fun p => p % d.1 = ab.1 ∨ p % d.2 = ab.2)).card) (b := (n % d.1, n % d.2))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n h1),
        Finset.mem_range.mpr (Nat.mod_lt n h2)⟩)
  have htwo_le : ∀ (S : Finset ℕ) (d : ℕ × ℕ), two S d ≤ one S d.1 + one S d.2 := by
    intro S d
    apply Finset.sup_le
    intro ab hab
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
    have h1 : (S.filter (fun p => p % d.1 = ab.1)).card ≤ one S d.1 :=
      Finset.le_sup (f := fun a => (S.filter (fun p => p % d.1 = a)).card)
        (Finset.mem_range.mpr hab.1)
    have h2 : (S.filter (fun p => p % d.2 = ab.2)).card ≤ one S d.2 :=
      Finset.le_sup (f := fun a => (S.filter (fun p => p % d.2 = a)).card)
        (Finset.mem_range.mpr hab.2)
    have h3 : (S.filter (fun p => p % d.1 = ab.1 ∨ p % d.2 = ab.2)).card ≤
        (S.filter (fun p => p % d.1 = ab.1)).card + (S.filter (fun p => p % d.2 = ab.2)).card := by
      rw [Finset.filter_or]
      exact Finset.card_union_le _ _
    omega
  -- part 1
  have part1 : individual ≤ floor := by
    apply Finset.le_inf'
    intro H hH
    refine le_trans (Finset.inf'_le separate hH) ?_
    apply Nat.sub_le_sub_left
    apply Nat.add_le_add_left
    exact Finset.sum_le_sum fun d _ => htwo_le (row H) d
  -- part 2
  have part2 : ∀ n : ℕ, 100000002 ≤ n → Even n →
      ∃ T : Finset ℕ, evenFloor ≤ T.card ∧ ∀ p ∈ T, p.Prime ∧ p ≤ 100000000 ∧ 2 ≤ n - p ∧
        ∀ q : ℕ, q.Prime → q ∣ n - p → 1721 ≤ q := by
    intro n hn hne
    obtain ⟨H, hHdef⟩ : ∃ H : Finset ℕ, H = evenSmall.filter (fun q => n % q ≤ q / 2) := ⟨_, rfl⟩
    have hH : H ∈ evenSmall.powerset := by
      rw [hHdef, Finset.mem_powerset]
      exact Finset.filter_subset _ _
    have hfl : evenFloor ≤ evenBalance H := Finset.inf'_le evenBalance hH
    have hsurv := card_survivors (evenRow H) evenSingles (∅ : Finset (ℕ × ℕ)) n (one (evenRow H))
      (fun _ => 0) (fun q hq => hone (evenRow H) q n (by
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
        omega)) (fun d hd => absurd hd (Finset.notMem_empty d))
    rw [Finset.sum_empty, Nat.add_zero] at hsurv
    refine ⟨_, le_trans hfl hsurv, ?_⟩
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hprow, hsing, _⟩ := hp
    obtain ⟨hpI, hpprime, hrowsmall⟩ := Finset.mem_filter.mp hprow
    rw [Finset.mem_Icc] at hpI
    have hpn : p ≤ n := by omega
    refine ⟨hpprime, hpI.2, by omega, ?_⟩
    intro q hq hqd
    by_contra hlt
    push_neg at hlt
    have hmod := mod_eq_of_dvd_sub n p q hpn hqd
    rcases Nat.lt_or_ge q 20 with h20 | h20
    · rcases even_small_prime_cases q hq h20 with rfl | hsm
      · have h2p : 2 ∣ p := by
          have := Nat.dvd_sub hne.two_dvd hqd
          rwa [Nat.sub_sub_self hpn] at this
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpprime).mp h2p
        omega
      · have hiff := hrowsmall q hsm
        by_cases hqH : q ∈ H
        · have h1 : n % q ≤ q / 2 := by
            rw [hHdef, Finset.mem_filter] at hqH
            exact hqH.2
          have h2 := hiff.mp hqH
          omega
        · have h1 : ¬ n % q ≤ q / 2 := fun h => hqH (by
            rw [hHdef, Finset.mem_filter]
            exact ⟨hsm, h⟩)
          have h2 : ¬ q / 2 < p % q := fun h => hqH (hiff.mpr h)
          omega
    · exact hsing q (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h20, hlt⟩, hq⟩) hmod
  -- part 3
  have part3 : ∀ n : ℕ, 1926574683 ≤ n → 30 ∣ n →
      ∃ T : Finset ℕ, floor ≤ T.card ∧ ∀ p ∈ T, p.Prime ∧ p ≤ 1926574681 ∧ 2 ≤ n - p ∧
        ∀ q : ℕ, q.Prime → q ∣ n - p → 7643 ≤ q := by
    intro n hn h30
    obtain ⟨H, hHdef⟩ : ∃ H : Finset ℕ, H = small.filter (fun q => n % q ≤ q / 2) := ⟨_, rfl⟩
    have hH : H ∈ small.powerset := by
      rw [hHdef, Finset.mem_powerset]
      exact Finset.filter_subset _ _
    have hfl : floor ≤ balance H := Finset.inf'_le balance hH
    have hsurv := card_survivors (row H) singles pairs n (one (row H)) (two (row H))
      (fun q hq => hone (row H) q n (by
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
        omega))
      (fun d hd => htwo (row H) d n (pairs_pos d hd).1 (pairs_pos d hd).2)
    refine ⟨_, le_trans hfl hsurv, ?_⟩
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hprow, hsing, hpair⟩ := hp
    obtain ⟨hpI, hpprime, hrowsmall⟩ := Finset.mem_filter.mp hprow
    rw [Finset.mem_Icc] at hpI
    have hpn : p ≤ n := by omega
    refine ⟨hpprime, hpI.2, by omega, ?_⟩
    intro q hq hqd
    by_contra hlt
    push_neg at hlt
    have hmod := mod_eq_of_dvd_sub n p q hpn hqd
    have hsmallq : ∀ q' : ℕ, q'.Prime → q' ∣ 30 → q' ≤ 5 → q' ∣ n - p → False := by
      intro q' hq' hq30 hq5 hq'd
      have hq'n : q' ∣ n := hq30.trans h30
      have hq'p : q' ∣ p := by
        have := Nat.dvd_sub hq'n hq'd
        rwa [Nat.sub_sub_self hpn] at this
      have h1 := (Nat.prime_dvd_prime_iff_eq hq' hpprime).mp hq'p
      omega
    rcases Nat.lt_or_ge q 114 with h114 | h114
    · rcases small_prime_cases q hq h114 with rfl | rfl | rfl | hsm | ⟨d, hd, hqd'⟩
      · exact hsmallq 2 hq (by norm_num) (by norm_num) hqd
      · exact hsmallq 3 hq (by norm_num) (by norm_num) hqd
      · exact hsmallq 5 hq (by norm_num) (by norm_num) hqd
      · have hiff := hrowsmall q hsm
        by_cases hqH : q ∈ H
        · have h1 : n % q ≤ q / 2 := by
            rw [hHdef, Finset.mem_filter] at hqH
            exact hqH.2
          have h2 := hiff.mp hqH
          omega
        · have h1 : ¬ n % q ≤ q / 2 := fun h => hqH (by
            rw [hHdef, Finset.mem_filter]
            exact ⟨hsm, h⟩)
          have h2 : ¬ q / 2 < p % q := fun h => hqH (hiff.mpr h)
          omega
      · have hd' := hpair d hd
        rcases hqd' with rfl | rfl
        · exact hd'.1 hmod
        · exact hd'.2 hmod
    · exact hsing q (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h114, hlt⟩, hq⟩) hmod
  refine ⟨part1, part2, part3, ?_⟩
  -- part 4
  intro n hn h30 hexp
  obtain ⟨T₃, hT₃card, hT₃⟩ := part3 n (by omega) h30
  have hn5 : n < 7643 ^ 5 := by
    have h1 : (n : ℝ) < (7643 : ℝ) ^ 5 := lt_of_lt_of_le hexp exp_exp_le
    exact_mod_cast h1
  have hPcard : (T₃.filter (fun p => p ∣ n)).card ≤ 4 := by
    apply card_large_prime_divisors n 7643 (by omega) (by norm_num) hn5
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpT, hpn⟩ := hp
    obtain ⟨hpp, _, _, hrough⟩ := hT₃ p hpT
    exact ⟨hpp, hrough p hpp (Nat.dvd_sub hpn (dvd_refl p)), hpn⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := T₃) (fun p => p ∣ n)
  refine ⟨T₃.filter (fun p => ¬ p ∣ n), by omega, ?_⟩
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hpT, hpn⟩ := hp
  obtain ⟨hpp, hpB, hp2, hrough⟩ := hT₃ p hpT
  refine ⟨hpp, hpB, hpn, hp2, ?_, ?_⟩
  · exact rough_factor_count (n - p) 7643 (by omega) (by norm_num)
      (lt_of_le_of_lt (Nat.sub_le n p) hn5) hrough
  · apply Finset.filter_eq_empty_iff.mpr
    intro q hq hqq
    have h1 := hrough q hqq.1 hqq.2
    have h2 := (Finset.mem_Ico.mp hq).2
    omega
