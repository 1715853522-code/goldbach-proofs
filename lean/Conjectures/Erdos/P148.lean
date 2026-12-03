import Mathlib

/-
OpenAI, Short Egyptian fractions, September 25, 2026.
Original mathematics and formalization by OpenAI, Apache License 2.0.
Source is github.com/openai/math at adc7f1241b42e322a6451854ab7e4b4c146bf78a.
MiniMax-M78 adapted the counting consumer and proof for the frozen Erdős problem 148.
Changes include the counting-only entry, the frozen statement bridge and compatible source layout.
-/



namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337

def IsEgyptianExpansion {k : ℕ} (x : ℚ) (n : Fin k → ℕ) : Prop :=
  (∀ i, 2 ≤ n i) ∧ StrictMono n ∧
    (∑ i : Fin k, (1 : ℚ) / (n i : ℚ)) = x

def egyptianLengths (a b : ℕ) : Set ℕ :=
  {k | ∃ n : Fin k → ℕ,
    IsEgyptianExpansion ((a : ℚ) / (b : ℚ)) n}

def egyptianLength (a b : ℕ) : ℕ :=
  sInf (egyptianLengths a b)

def maxEgyptianLength (b : ℕ) : ℕ :=
  (Finset.range b).sup (fun a => if 1 ≤ a then egyptianLength a b else 0)

def IsOneExpansion {k : ℕ} (n : Fin k → ℕ) : Prop :=
  (∀ i, 1 ≤ n i) ∧ StrictMono n ∧
    (∑ i : Fin k, (1 : ℚ) / (n i : ℚ)) = 1

def OneExpansions (k : ℕ) : Set (Fin k → ℕ) :=
  {n | IsOneExpansion n}

def F (k : ℕ) : ℕ :=
  (OneExpansions k).ncard

def D (k : ℕ) : Set ℕ :=
  {m | 2 ≤ m ∧ ∃ n : Fin k → ℕ,
    IsOneExpansion n ∧ ∃ i : Fin k, n i = m}

def missingDenominators (k : ℕ) : Set ℕ :=
  {m : ℕ | 2 ≤ m} \ D k

def v (k : ℕ) : ℕ :=
  sInf (missingDenominators k)

def prescribedSlope (k : ℕ) : ℝ :=
  Real.log (Real.log (v k : ℝ)) / (k : ℝ)

end Problem337

end

end OAI



namespace OAI
open scoped BigOperators

namespace Problem337



theorem sum_den_dvd_prod {α : Type*} [DecidableEq α]
    (s : Finset α) (q : α → ℚ) :
    (∑ j ∈ s, q j).den ∣ ∏ j ∈ s, (q j).den := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul_left _ ih)


theorem one_div_le_of_den_dvd {q : ℚ} {P : ℕ}
    (hq : 0 < q) (hP : 0 < P) (hd : q.den ∣ P) :
    (1 : ℚ) / P ≤ q := by
  have hden : q.den ≤ P := Nat.le_of_dvd hP hd
  have hnum : (1 : ℚ) ≤ q.num := by
    exact_mod_cast (Rat.num_pos.mpr hq)
  calc
    (1 : ℚ) / P ≤ 1 / q.den := by
      exact one_div_le_one_div_of_le (by exact_mod_cast q.den_pos) (by exact_mod_cast hden)
    _ ≤ (q.num : ℚ) / q.den :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = q := Rat.num_div_den q



theorem prefix_remainder_gap {α : Type*} [DecidableEq α]
    (s : Finset α) (n : α → ℕ)
    (hn : ∀ j ∈ s, 0 < n j)
    (hrem : 0 < 1 - ∑ j ∈ s, (1 : ℚ) / (n j : ℚ)) :
    (1 : ℚ) / (∏ j ∈ s, n j : ℕ) ≤
      1 - ∑ j ∈ s, (1 : ℚ) / (n j : ℚ) := by
  apply one_div_le_of_den_dvd hrem
  · exact Finset.prod_pos hn
  · have hd := sum_den_dvd_prod s (fun j => (1 : ℚ) / (n j : ℚ))
    have heq : (∏ j ∈ s, ((1 : ℚ) / (n j : ℚ)).den) = ∏ j ∈ s, n j := by
      apply Finset.prod_congr rfl
      intro j hj
      simpa only [one_div] using Rat.inv_natCast_den_of_pos (hn j hj)
    simpa only [Rat.ofNat_sub_den, heq] using hd

end Problem337

end OAI



namespace OAI
namespace Problem337


theorem prefix_growth_bound (k t : ℕ) (P : ℕ → ℕ)
    (hzero : P 0 = 1)
    (hstep : ∀ i < t, P (i + 1) ≤ k * (P i) ^ 2) :
    ∀ i ≤ t, P i ≤ k ^ (2 ^ i - 1) := by
  intro i hi
  induction i with
  | zero => simp [hzero]
  | succ i ih =>
    have hit : i < t := by omega
    have hip := ih (by omega)
    have hpow : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by omega)
    have hexp : 1 + (2 ^ i - 1) * 2 = 2 ^ (i + 1) - 1 := by
      rw [pow_succ]
      omega
    calc
      P (i + 1) ≤ k * (P i) ^ 2 := hstep i hit
      _ ≤ k * (k ^ (2 ^ i - 1)) ^ 2 := Nat.mul_le_mul_left k (Nat.pow_le_pow_left hip 2)
      _ = k ^ (2 ^ (i + 1) - 1) := by
        rw [← pow_mul, ← pow_succ']
        congr 1
        omega


theorem denominator_growth_bound (k i P n : ℕ)
    (hP : P ≤ k ^ (2 ^ i - 1)) (hn : n ≤ k * P) :
    n ≤ k ^ (2 ^ i) := by
  have hpow : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by omega)
  calc
    n ≤ k * P := hn
    _ ≤ k * k ^ (2 ^ i - 1) := Nat.mul_le_mul_left k hP
    _ = k ^ (2 ^ i) := by
      rw [← pow_succ']
      congr 1
      omega

end Problem337

end OAI





namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337

 theorem ordered_unit_tail_bound {k : ℕ} (n : Fin k → ℕ)
    (hn : ∀ i, 0 < n i) (hmono : Monotone n)
    (hsum : (∑ j : Fin k, (1 : ℚ) / n j) = 1) (i : Fin k) :
    0 < 1 - ∑ j ∈ Finset.univ.filter (· < i), (1 : ℚ) / n j ∧
    1 - ∑ j ∈ Finset.univ.filter (· < i), (1 : ℚ) / n j ≤
      (k : ℚ) / n i := by
  let s : Finset (Fin k) := Finset.univ.filter (· < i)
  let t : Finset (Fin k) := Finset.univ.filter (i ≤ ·)
  have hsplit : (∑ j ∈ s, (1 : ℚ) / n j) + (∑ j ∈ t, (1 : ℚ) / n j) = 1 := by
    calc
      _ = ∑ j : Fin k, (1 : ℚ) / n j := by
        simpa [s, t, not_lt] using
          (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin k)))
            (p := fun j => j < i) (f := fun j => (1 : ℚ) / n j))
      _ = 1 := hsum
  have hrem : 1 - ∑ j ∈ s, (1 : ℚ) / n j = ∑ j ∈ t, (1 : ℚ) / n j := by
    linarith
  change 0 < 1 - ∑ j ∈ s, (1 : ℚ) / n j ∧ _
  rw [hrem]
  constructor
  · apply lt_of_lt_of_le (show 0 < (1 : ℚ) / n i from div_pos zero_lt_one (by exact_mod_cast hn i))
    apply Finset.single_le_sum (f := fun j => (1 : ℚ) / n j) (a := i)
    · intro j hj
      positivity
    · simp [t]
  · calc
      ∑ j ∈ t, (1 : ℚ) / n j ≤ ∑ _j ∈ t, (1 : ℚ) / n i := by
        apply Finset.sum_le_sum
        intro j hj
        apply one_div_le_one_div_of_le
        · exact_mod_cast hn i
        · exact_mod_cast hmono (by simpa [t] using hj)
      _ = (t.card : ℚ) / n i := by simp [div_eq_mul_inv]
      _ ≤ (k : ℚ) / n i := by
        apply div_le_div_of_nonneg_right
        · exact_mod_cast (show t.card ≤ k from (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_univ.trans (Fintype.card_fin k)))
        · positivity

 theorem denominator_le_prefix_product {k : ℕ} (n : Fin k → ℕ)
    (hn : ∀ i, 0 < n i) (hmono : Monotone n)
    (hsum : (∑ j : Fin k, (1 : ℚ) / n j) = 1) (i : Fin k)
    (hgap : (1 : ℚ) / (∏ j ∈ Finset.univ.filter (· < i), n j : ℕ) ≤
      1 - ∑ j ∈ Finset.univ.filter (· < i), (1 : ℚ) / n j) :
    n i ≤ k * ∏ j ∈ Finset.univ.filter (· < i), n j := by
  have hle := hgap.trans (ordered_unit_tail_bound n hn hmono hsum i).2
  have hp : (0 : ℚ) < (∏ j ∈ Finset.univ.filter (· < i), n j : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun j _ => hn j)
  have hi : (0 : ℚ) < n i := by exact_mod_cast hn i
  have hcross := (div_le_div_iff₀ hp hi).mp hle
  norm_num only [one_mul] at hcross
  exact_mod_cast hcross



theorem ordered_unit_denominator_bound {k : ℕ} (n : Fin k → ℕ)
    (hn : ∀ i, 0 < n i) (hmono : Monotone n)
    (hsum : (∑ j : Fin k, (1 : ℚ) / n j) = 1) :
    ∀ i : Fin k, n i ≤ k ^ (2 ^ i.val) := by
  let P : ℕ → ℕ := fun t => ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < t), n j
  have hrec : ∀ i : Fin k, n i ≤ k * P i.val := by
    intro i
    apply denominator_le_prefix_product n hn hmono hsum i
    exact prefix_remainder_gap _ n (fun j _ => hn j)
      (ordered_unit_tail_bound n hn hmono hsum i).1
  have hzero : P 0 = 1 := by simp [P]
  have hstep : ∀ t < k, P (t + 1) ≤ k * (P t) ^ 2 := by
    intro t ht
    let i : Fin k := ⟨t, ht⟩
    have hs : Finset.univ.filter (fun j : Fin k => j.val < t + 1) =
        insert i (Finset.univ.filter (fun j : Fin k => j.val < t)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        by_cases hji : j = i
        · exact Or.inl hji
        · right
          have hne : j.val ≠ t := by
            intro he
            apply hji
            apply Fin.ext
            exact he
          omega
      · rintro (rfl | hj)
        · exact Nat.lt_succ_self t
        · omega
    have hnot : i ∉ Finset.univ.filter (fun j : Fin k => j.val < t) := by
      simp [i]
    have heq : P (t + 1) = n i * P t := by
      simp only [P, hs, Finset.prod_insert hnot]
    calc
      P (t + 1) = n i * P t := heq
      _ ≤ (k * P t) * P t := Nat.mul_le_mul_right (P t) (hrec i)
      _ = k * (P t) ^ 2 := by ring
  intro i
  exact denominator_growth_bound k i.val (P i.val) (n i)
    (prefix_growth_bound k k P hzero hstep i.val i.isLt.le) (hrec i)

 theorem one_expansion_denominator_bound {k : ℕ} (n : Fin k → ℕ)
    (hn : IsOneExpansion n) : ∀ i : Fin k, n i ≤ k ^ (2 ^ i.val) :=
  ordered_unit_denominator_bound n (fun i => hn.1 i) hn.2.1.monotone hn.2.2

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


theorem finite_ncard_le_box {ι : Type*} [Fintype ι]
    (S : Set (ι → ℕ)) (B : ι → ℕ)
    (hS : ∀ n ∈ S, ∀ i, 1 ≤ n i ∧ n i ≤ B i) :
    S.Finite ∧ S.ncard ≤ ∏ i, B i := by
  classical
  have hsub : S ⊆ Set.pi Set.univ (fun i => Set.Icc 1 (B i)) := by
    intro n hn i _
    exact hS n hn i
  have hcard : (Set.pi Set.univ (fun i => Set.Icc 1 (B i))).encard =
      (∏ i, B i : ℕ) := by
    rw [Set.encard_pi_eq_prod_encard, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [← (Set.finite_Icc 1 (B i)).cast_ncard_eq]
    simp
  apply Set.encard_le_coe_iff_finite_ncard_le.mp
  rw [← hcard]
  exact Set.encard_le_encard hsub


theorem sum_two_pow_fin (k : ℕ) :
    (∑ i : Fin k, 2 ^ i.val) = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    have hpos : 0 < 2 ^ k := pow_pos (by decide) _
    omega


theorem prod_egyptian_bounds (k : ℕ) :
    (∏ i : Fin k, k ^ (2 ^ i.val)) = k ^ (2 ^ k - 1) := by
  rw [Finset.prod_pow_eq_pow_sum, sum_two_pow_fin]


theorem finite_ncard_le_egyptian_box (k : ℕ) (S : Set (Fin k → ℕ))
    (hpos : ∀ n ∈ S, ∀ i, 1 ≤ n i)
    (hbound : ∀ n ∈ S, ∀ i, n i ≤ k ^ (2 ^ i.val)) :
    S.Finite ∧ S.ncard ≤ k ^ (2 ^ k - 1) := by
  simpa only [prod_egyptian_bounds] using
    finite_ncard_le_box S (fun i => k ^ (2 ^ i.val))
      (fun n hn i => ⟨hpos n hn i, hbound n hn i⟩)

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


theorem egyptianLength_le_of_expansion {a b k : ℕ}
    (h : ∃ n : Fin k → ℕ, IsEgyptianExpansion ((a : ℚ) / (b : ℚ)) n) :
    egyptianLength a b ≤ k := by
  exact csInf_le' h


theorem egyptianLength_attained_of_exists {a b : ℕ}
    (h : ∃ k : ℕ, ∃ n : Fin k → ℕ,
      IsEgyptianExpansion ((a : ℚ) / (b : ℚ)) n) :
    ∃ n : Fin (egyptianLength a b) → ℕ,
      IsEgyptianExpansion ((a : ℚ) / (b : ℚ)) n := by
  have hs : (egyptianLengths a b).Nonempty := by
    rcases h with ⟨k, n, hn⟩
    have hk : k ∈ egyptianLengths a b := ⟨n, hn⟩
    exact ⟨k, hk⟩
  exact Nat.sInf_mem (s := egyptianLengths a b) hs


theorem egyptianLength_le_max {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    egyptianLength a b ≤ maxEgyptianLength b := by
  unfold maxEgyptianLength
  simpa only [ite_eq_left ha] using
    (Finset.le_sup (f := fun a => if 1 ≤ a then egyptianLength a b else 0)
      (Finset.mem_range.mpr hab))


theorem maxEgyptianLength_le_of_bound {b K : ℕ}
    (h : ∀ a : ℕ, 1 ≤ a → a < b → egyptianLength a b ≤ K) :
    maxEgyptianLength b ≤ K := by
  unfold maxEgyptianLength
  apply Finset.sup_le
  intro a ha
  split_ifs with ha'
  · exact h a ha' (Finset.mem_range.mp ha)
  · exact Nat.zero_le K

end Problem337

end

end OAI



namespace OAI
open scoped BigOperators

namespace Problem337


theorem exists_strict_unit_fraction_sum (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    ∃ k : ℕ, ∃ n : Fin k → ℕ,
      (∀ i, 2 ≤ n i) ∧ StrictMono n ∧
      (∑ i : Fin k, (1 : ℚ) / (n i : ℚ)) = (a : ℚ) / (b : ℚ) := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    have ha0 : 0 < a := ha
    have hb0 : 0 < b := lt_trans ha0 hab
    have hdiv := Nat.div_add_mod b a
    have hmod := Nat.mod_lt b ha0
    by_cases hr : b % a = 0
    · have hq : 2 ≤ b / a := by
        by_contra h
        have hq' : b / a ≤ 1 := by omega
        have hmul : a * (b / a) ≤ a := by nlinarith
        omega
      refine ⟨1, fun _ => b / a, (fun _ => hq), ?_, ?_⟩
      · intro i j hij
        have hi := i.isLt
        have hj := j.isLt
        omega
      · simp only [Fin.sum_univ_one]
        have heq : a * (b / a) = b := by omega
        have hq0 : ((b / a : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : b / a ≠ 0)
        have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
        have heq' : (a : ℚ) * (b / a : ℕ) = b := by exact_mod_cast heq
        apply (div_eq_div_iff hq0 hbq).2
        simpa [mul_comm] using heq'.symm
    · let d := b / a + 1
      let c := a - b % a
      have hd : 2 ≤ d := by
        have := Nat.div_pos (Nat.le_of_lt hab) ha0
        dsimp [d]
        omega
      have hd0 : 0 < d := by omega
      have hcpos : 1 ≤ c := by dsimp [c]; omega
      have hca : c < a := by dsimp [c]; omega
      have hcb : c < b * d := by nlinarith
      obtain ⟨k, n, hn, hmono, hsum⟩ := ih c hca (b * d) hcpos hcb
      have hbq : (0 : ℚ) < b := by exact_mod_cast hb0
      have hdq : (0 : ℚ) < d := by exact_mod_cast hd0
      have hdecomp : (1 : ℚ) / d + (c : ℚ) / (b * d : ℕ) = (a : ℚ) / b := by
        have hc : (c : ℚ) = a - (b % a : ℕ) := by
          dsimp [c]
          exact Nat.cast_sub (Nat.le_of_lt hmod)
        have hdivq : (a : ℚ) * (b / a : ℕ) + (b % a : ℕ) = b := by
          exact_mod_cast hdiv
        have hddef : (d : ℚ) = (b / a : ℕ) + 1 := by simp [d]
        push_cast
        field_simp
        nlinarith
      have hsmall : (c : ℚ) / (b * d : ℕ) < (1 : ℚ) / d := by
        have hcb' : (c : ℚ) < b := by exact_mod_cast (lt_trans hca hab)
        push_cast
        apply (div_lt_div_iff₀ (mul_pos hbq hdq) hdq).2
        nlinarith
      have hdn : ∀ i, d < n i := by
        intro i
        have hle : (1 : ℚ) / n i ≤ (c : ℚ) / (b * d : ℕ) := by
          rw [← hsum]
          exact Finset.single_le_sum (f := fun j : Fin k => (1 : ℚ) / n j) (fun j _ => by positivity) (Finset.mem_univ i)
        have hni : (0 : ℚ) < n i := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (hn i))
        have := (one_div_lt_one_div hni hdq).1 (lt_of_le_of_lt hle hsmall)
        exact_mod_cast this
      refine ⟨k + 1, Fin.cons d n, ?_, ?_, ?_⟩
      · intro i
        exact Fin.cases hd (fun j => hn j) i
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact False.elim ((lt_irrefl _) hij)
          | succ j => simpa using hdn j
        | succ i =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j => simpa using hmono (Fin.succ_lt_succ_iff.mp hij)
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hsum]
        exact hdecomp

end Problem337

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


theorem finset_increasing_enumeration (s : Finset ℕ) :
    ∃ n : Fin s.card → ℕ, StrictMono n ∧
      (∀ m, (∃ i, n i = m) ↔ m ∈ s) ∧
      (∀ f : ℕ → ℚ, (∑ i, f (n i)) = ∑ m ∈ s, f m) := by
  refine ⟨s.orderEmbOfFin rfl, (s.orderEmbOfFin rfl).strictMono, ?_, ?_⟩
  · intro m
    change m ∈ Set.range (s.orderEmbOfFin rfl) ↔ m ∈ s
    rw [Finset.range_orderEmbOfFin]
    rfl
  · intro f
    calc
      (∑ i, f ((s.orderEmbOfFin rfl) i)) =
          ∑ m ∈ Finset.univ.image (s.orderEmbOfFin rfl), f m := by
        rw [Finset.sum_image (fun a _ b _ h => (s.orderEmbOfFin rfl).injective h)]
      _ = ∑ m ∈ s, f m := by rw [Finset.image_orderEmbOfFin_univ]


theorem finset_unit_fraction_representation (s : Finset ℕ) (a : ℕ) (x : ℚ)
    (hpos : ∀ m ∈ s, a ≤ m) (hsum : (∑ m ∈ s, (1 : ℚ) / m) = x) :
    ∃ n : Fin s.card → ℕ, (∀ i, a ≤ n i) ∧ StrictMono n ∧
      (∑ i, (1 : ℚ) / n i) = x ∧
      (∀ m, (∃ i, n i = m) ↔ m ∈ s) := by
  obtain ⟨n, hmono, hmem, hsum'⟩ := finset_increasing_enumeration s
  refine ⟨n, ?_, hmono, ?_, hmem⟩
  · intro i
    exact hpos (n i) ((hmem _).mp ⟨i, rfl⟩)
  · exact (hsum' (fun m => (1 : ℚ) / m)).trans hsum



theorem finset_replace_unit_fraction (s : Finset ℕ) (d a b L : ℕ)
    (hd : d ∈ s) (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b)
    (hpos : ∀ m ∈ s, L ≤ m) (haL : L ≤ a) (hbL : L ≤ b)
    (hsplit : (1 : ℚ) / a + 1 / b = 1 / d) :
    ∃ t : Finset ℕ, t.card = s.card + 1 ∧
      (∀ m ∈ t, L ≤ m) ∧
      (∑ m ∈ t, (1 : ℚ) / m) = ∑ m ∈ s, (1 : ℚ) / m ∧
      (∀ m ∈ s, m ≠ d → m ∈ t) := by
  let t := insert a (insert b (s.erase d))
  have hae : a ∉ s.erase d := fun h => ha (Finset.mem_of_mem_erase h)
  have hbe : b ∉ s.erase d := fun h => hb (Finset.mem_of_mem_erase h)
  have hai : a ∉ insert b (s.erase d) := by simp [hab, hae]
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · dsimp [t]
    rw [Finset.card_insert_of_notMem hai, Finset.card_insert_of_notMem hbe,
      Finset.card_erase_of_mem hd]
    have := Finset.card_pos.mpr ⟨d, hd⟩
    omega
  · intro m hm
    simp only [t, Finset.mem_insert, Finset.mem_erase] at hm
    rcases hm with rfl | rfl | ⟨_, hm⟩
    · exact haL
    · exact hbL
    · exact hpos m hm
  · dsimp [t]
    rw [Finset.sum_insert hai, Finset.sum_insert hbe]
    have hsum := Finset.sum_erase_add s (fun m => (1 : ℚ) / m) hd
    linarith
  · intro m hm hmd
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hmd, hm⟩))


theorem increasing_unit_fraction_split {k : ℕ} (n : Fin k → ℕ)
    (hn : StrictMono n) (L : ℕ) (hpos : ∀ i, L ≤ n i)
    (d : Fin k) (a b : ℕ) (ha : ∀ i, n i ≠ a) (hb : ∀ i, n i ≠ b)
    (hab : a ≠ b) (haL : L ≤ a) (hbL : L ≤ b)
    (hsplit : (1 : ℚ) / a + 1 / b = 1 / n d) :
    ∃ n' : Fin (k + 1) → ℕ, (∀ i, L ≤ n' i) ∧ StrictMono n' ∧
      (∑ i, (1 : ℚ) / n' i) = ∑ i, (1 : ℚ) / n i ∧
      ∀ m, (∃ i, n i = m) → m ≠ n d → ∃ i, n' i = m := by
  classical
  let s := Finset.univ.image n
  have hcard : s.card = k := by
    dsimp [s]
    rw [Finset.card_image_of_injective _ hn.injective, Finset.card_univ,
      Fintype.card_fin]
  have hmem (m : ℕ) : m ∈ s ↔ ∃ i, n i = m := by simp [s]
  have hsum : (∑ m ∈ s, (1 : ℚ) / m) = ∑ i, (1 : ℚ) / n i := by
    dsimp [s]
    rw [Finset.sum_image (fun i _ j _ h => hn.injective h)]
  obtain ⟨t, htcard, htpos, htsum, htmem⟩ := finset_replace_unit_fraction
    s (n d) a b L ((hmem _).mpr ⟨d, rfl⟩)
    (by simpa [hmem] using not_exists.mpr ha)
    (by simpa [hmem] using not_exists.mpr hb) hab
    (fun m hm => by obtain ⟨i, rfl⟩ := (hmem m).mp hm; exact hpos i)
    haL hbL hsplit
  have htc : t.card = k + 1 := by omega
  obtain ⟨n', hn'pos, hn'mono, hn'sum, hn'mem⟩ :=
    finset_unit_fraction_representation t L (∑ i, (1 : ℚ) / n i)
      htpos (htsum.trans hsum)
  have hex : ∃ n' : Fin t.card → ℕ, (∀ i, L ≤ n' i) ∧ StrictMono n' ∧
      (∑ i, (1 : ℚ) / n' i) = ∑ i, (1 : ℚ) / n i ∧
      ∀ m, (∃ i, n i = m) → m ≠ n d → ∃ i, n' i = m := by
    refine ⟨n', hn'pos, hn'mono, hn'sum, ?_⟩
    intro m hm hmd
    exact (hn'mem m).mpr (htmem m ((hmem m).mpr hm) hmd)
  rw [htc] at hex
  exact hex

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337


theorem marker_length_ge_three {k m : ℕ} (hm : m ∈ D k) : 3 ≤ k := by
  rcases hm with ⟨hm, n, hn, i, hi⟩
  rcases hn with ⟨hpos, hmono, hsum⟩
  by_contra hk
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · exact Fin.elim0 i
  · have hi0 : i = 0 := Subsingleton.elim _ _
    subst i
    rw [Fin.sum_univ_one, hi] at hsum
    have hmQ : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hle : (1 : ℚ) / m ≤ 1 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmQ
    linarith
  · rw [Fin.sum_univ_two] at hsum
    have h01 : n 0 < n 1 := hmono (by decide)
    have hp0 := hpos 0
    have hp1 := hpos 1
    have hp1Q : (0 : ℚ) < n 1 := by exact_mod_cast (by omega : 0 < n 1)
    have hn0 : 2 ≤ n 0 := by
      by_contra h
      have heq : n 0 = 1 := by omega
      rw [heq] at hsum
      norm_num at hsum
      have := div_pos (by norm_num : (0 : ℚ) < 1) hp1Q
      linarith
    have hn1 : 3 ≤ n 1 := by omega
    have hle0 : (1 : ℚ) / n 0 ≤ 1 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn0)
    have hle1 : (1 : ℚ) / n 1 ≤ 1 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn1)
    linarith


theorem D_mono_of_padding
    (padding : ∀ r : ℕ, 3 ≤ r → ∀ n : Fin r → ℕ, IsOneExpansion n →
      ∀ m : ℕ, (∃ i : Fin r, n i = m) →
        ∃ n' : Fin (r + 1) → ℕ,
          IsOneExpansion n' ∧ ∃ i : Fin (r + 1), n' i = m) :
    Monotone D := by
  intro r k hrk m hm
  have hr : 3 ≤ r := marker_length_ge_three hm
  induction k, hrk using Nat.le_induction with
  | base => exact hm
  | succ k hrk ih =>
    rcases ih with ⟨hm2, n, hn, hmarker⟩
    obtain ⟨n', hn', hmarker'⟩ := padding k (by omega) n hn m hmarker
    exact ⟨hm2, n', hn', hmarker'⟩


theorem bounded_markers_eventually
    (hmono : Monotone D)
    (occurs : ∀ m : ℕ, 2 ≤ m → ∃ k : ℕ, m ∈ D k)
    (B : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ m : ℕ, 2 ≤ m → m ≤ B → m ∈ D k := by
  induction B with
  | zero =>
    exact ⟨0, by intro k hk m hm hB; omega⟩
  | succ B ih =>
    obtain ⟨K, hK⟩ := ih
    by_cases hB : 2 ≤ B + 1
    · obtain ⟨r, hr⟩ := occurs (B + 1) hB
      refine ⟨max K r, ?_⟩
      intro k hk m hm hmB
      by_cases hle : m ≤ B
      · exact hK k (le_trans (le_max_left _ _) hk) m hm hle
      · have heq : m = B + 1 := by omega
        rw [heq]
        exact hmono (le_trans (le_max_right _ _) hk) hr
    · exact ⟨K, by intro k hk m hm hmB; omega⟩

end Problem337

end

end OAI



namespace OAI
noncomputable section

namespace Problem337



theorem counting_loglog_upper_of_box (f : ℕ → ℕ)
    (hbox : ∀ k : ℕ, f k ≤ k ^ (2 ^ k - 1))
    (k : ℕ) (hk : 2 ≤ k) :
    Real.log (Real.log (f k : ℝ)) ≤ 3 * (k : ℝ) := by
  by_cases hf : f k ≤ 1
  · have hcases : f k = 0 ∨ f k = 1 := by omega
    rcases hcases with hzero | hone
    · simp [hzero]
    · simp [hone]
  · have hf2 : 2 ≤ f k := by omega
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hfR : (2 : ℝ) ≤ (f k : ℝ) := by exact_mod_cast hf2
    have hlogf : 0 < Real.log (f k : ℝ) := Real.log_pos (by linarith)
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hbox' : f k ≤ k ^ (2 ^ k) :=
      (hbox k).trans (pow_le_pow_right' (by omega : 1 ≤ k) (Nat.sub_le _ _))
    have hboxR : (f k : ℝ) ≤ (k : ℝ) ^ (2 ^ k) := by exact_mod_cast hbox'
    have hfirst : Real.log (f k : ℝ) ≤ (2 : ℝ) ^ k * Real.log (k : ℝ) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (f k : ℝ)) hboxR
      simpa only [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] using h
    have hsecond := Real.log_le_log hlogf hfirst
    rw [Real.log_mul (by positivity) (ne_of_gt hlogk), Real.log_pow] at hsecond
    have hlog2 : Real.log (2 : ℝ) ≤ 2 := Real.log_le_self (by norm_num)
    have hloglogk : Real.log (Real.log (k : ℝ)) ≤ (k : ℝ) :=
      (Real.log_le_self (le_of_lt hlogk)).trans (Real.log_le_self (by positivity))
    have hmul : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    linarith

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


theorem reciprocal_pair_replacement (m : ℕ) (hm : 3 ≤ m) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a < m ∧
      (1 : ℚ) / a + 1 / b = 1 / m + 1 / m := by
  rcases Nat.even_or_odd m with he | ho
  · rcases he with ⟨p, rfl⟩
    have hp : 2 ≤ p := by omega
    refine ⟨p + 1, p * (p + 1), by omega, by nlinarith, by omega, ?_⟩
    have hp0 : (p : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  · rcases ho with ⟨p, rfl⟩
    have hp : 1 ≤ p := by omega
    refine ⟨p + 1, (p + 1) * (2 * p + 1), by omega, by nlinarith, by omega, ?_⟩
    push_cast
    field_simp
    ring


theorem reciprocal_sum_update {k : ℕ} (n : Fin k → ℕ) (i : Fin k) (a : ℕ) :
    (∑ t, (1 : ℚ) / (Function.update n i a t : ℚ)) =
      (∑ t, (1 : ℚ) / (n t : ℚ)) + 1 / (a : ℚ) - 1 / (n i : ℚ) := by
  classical
  simp_rw [Function.apply_update (fun _ (v : ℕ) => (1 : ℚ) / v)]
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  ring


theorem reciprocal_sum_update_two {k : ℕ} (n : Fin k → ℕ) {i j : Fin k}
    (hij : i ≠ j) (a b : ℕ)
    (hab : (1 : ℚ) / a + 1 / b = 1 / n i + 1 / n j) :
    (∑ t, (1 : ℚ) / (Function.update (Function.update n i a) j b t : ℚ)) =
      ∑ t, (1 : ℚ) / (n t : ℚ) := by
  rw [reciprocal_sum_update, reciprocal_sum_update]
  simp only [Function.update_of_ne hij.symm]
  linarith


theorem lex_update_two_lt {k : ℕ} (n : Fin k → ℕ) {i j : Fin k}
    (hij : i < j) (a b : ℕ) (ha : a < n i) :
    Pi.Lex (· < ·) (· < ·) (Function.update (Function.update n i a) j b) n := by
  refine ⟨i, ?_, ?_⟩
  · intro t ht
    simp [Function.update_of_ne (ne_of_lt ht), Function.update_of_ne (ne_of_lt (ht.trans hij))]
  · simpa [Function.update_of_ne (ne_of_lt hij)] using ha


theorem exists_strictMono_of_two_replacements {k : ℕ}
    (P : (Fin k → ℕ) → Prop) (hP : ∃ n, P n)
    (hstep : ∀ n, P n → ∀ i j : Fin k, i < j → n j ≤ n i →
      ∃ a b : ℕ, a < n i ∧ P (Function.update (Function.update n i a) j b)) :
    ∃ n, P n ∧ StrictMono n := by
  have hwf : WellFounded (Pi.Lex (· < ·) (fun {i : Fin k} (a b : ℕ) => a < b)) :=
    Pi.Lex.wellFounded (· < ·)
  obtain ⟨n, hn, hminimal⟩ := hwf.has_min {n | P n} hP
  refine ⟨n, hn, ?_⟩
  intro i j hij
  by_contra! hnot
  obtain ⟨a, b, halt, hab⟩ := hstep n hn i j hij hnot
  exact hminimal _ hab (lex_update_two_lt n hij a b halt)



theorem remove_repetitions_below_one {k : ℕ} (x : ℚ)
    (hx : x < 1) (original : Fin k → ℕ)
    (hpos : ∀ i, 1 ≤ original i)
    (hsum : (∑ i, (1 : ℚ) / (original i : ℚ)) = x) :
    ∃ n : Fin k → ℕ, (∀ i, 2 ≤ n i) ∧ StrictMono n ∧
      (∑ i, (1 : ℚ) / (n i : ℚ)) = x := by
  classical
  let S : Set (Fin k → ℕ) :=
    {n | (∀ i, 1 ≤ n i) ∧ (∑ i, (1 : ℚ) / (n i : ℚ)) = x}
  have hwf : WellFounded (Pi.Lex (· < ·) (fun {i : Fin k} (a b : ℕ) => a < b)) :=
    Pi.Lex.wellFounded (· < ·)
  obtain ⟨n, hn, hminimal⟩ := hwf.has_min S ⟨original, hpos, hsum⟩
  change (∀ i, 1 ≤ n i) ∧ (∑ i, (1 : ℚ) / (n i : ℚ)) = x at hn
  have hreplace (i j : Fin k) (hij : i < j) (a b : ℕ)
      (ha : 1 ≤ a) (hb : 1 ≤ b) (halt : a < n i)
      (hab : (1 : ℚ) / a + 1 / b = 1 / n i + 1 / n j) : False := by
    apply hminimal (Function.update (Function.update n i a) j b) ?_
      (lex_update_two_lt n hij a b halt)
    constructor
    · intro t
      by_cases htj : t = j
      · subst t
        simpa using hb
      · by_cases hti : t = i
        · subst t
          simpa [Function.update_of_ne htj] using ha
        · simpa [Function.update_of_ne htj, Function.update_of_ne hti] using hn.1 t
    · rw [reciprocal_sum_update_two n hij.ne a b hab]
      exact hn.2
  have hsingle (i : Fin k) : (1 : ℚ) / n i ≤ x := by
    calc
      (1 : ℚ) / n i ≤ ∑ t : Fin k, (1 : ℚ) / n t := by
        exact Finset.single_le_sum (f := fun t : Fin k => (1 : ℚ) / n t) (fun t _ => by positivity) (Finset.mem_univ i)
      _ = x := hn.2
  have htwo : ∀ i, 2 ≤ n i := by
    intro i
    have hi := hn.1 i
    by_contra! h
    have heq : n i = 1 := by omega
    have := hsingle i
    norm_num [heq] at this
    linarith
  refine ⟨n, htwo, ?_, hn.2⟩
  intro i j hij
  by_contra! hnot
  rcases lt_or_eq_of_le hnot with hlt | heq
  · exact hreplace i j hij (n j) (n i) (hn.1 j) (hn.1 i) hlt (add_comm _ _)
  · have hpair : (1 : ℚ) / n i + 1 / n j ≤ x := by
      calc
        (1 : ℚ) / n i + 1 / n j = ∑ t ∈ ({i, j} : Finset (Fin k)), (1 : ℚ) / n t :=
          (Finset.sum_pair (f := fun t : Fin k => (1 : ℚ) / n t) hij.ne).symm
        _ ≤ ∑ t : Fin k, (1 : ℚ) / n t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
        _ = x := hn.2
    have hm : 3 ≤ n i := by
      have hi := htwo i
      by_contra! h
      have heq2 : n i = 2 := by omega
      rw [heq, heq2] at hpair
      norm_num at hpair
      linarith
    obtain ⟨a, b, ha, hb, halt, hab⟩ := reciprocal_pair_replacement (n i) hm
    exact hreplace i j hij a b ha hb halt (by simpa [heq] using hab)

end Problem337

end

end OAI




namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337


theorem marked_duplicate_replacement (m : ℕ) (hm : 3 ≤ m) :
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u < m ∧
      2 * m < u + v ∧
      (2 : ℚ) / (m : ℚ) = 1 / (u : ℚ) + 1 / (v : ℚ) ∧
      (∀ Q : ℕ, Odd Q → Q ∣ m → Q ∣ v) := by
  rcases Nat.even_or_odd m with heven | hodd
  · obtain ⟨p, rfl⟩ := heven
    have hp : 2 ≤ p := by omega
    refine ⟨p + 1, p * (p + 1), by omega, by nlinarith, by omega, ?_, ?_, ?_⟩
    · nlinarith [Nat.mul_le_mul_left p hp]
    · have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · intro Q hQ hdiv
      have hdiv' : Q ∣ 2 * p := by simpa [two_mul] using hdiv
      have hpdiv : Q ∣ p := hQ.coprime_two_right.dvd_of_dvd_mul_left hdiv'
      exact dvd_mul_of_dvd_left hpdiv (p + 1)
  · obtain ⟨p, rfl⟩ := hodd
    have hp : 1 ≤ p := by omega
    refine ⟨p + 1, (p + 1) * (2 * p + 1), by omega, by nlinarith, by omega, ?_, ?_, ?_⟩
    · nlinarith [Nat.mul_le_mul_left p hp]
    · have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
      have hp2 : 2 * (p : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · intro Q _ hdiv
      exact dvd_mul_of_dvd_right hdiv (p + 1)


theorem odd_marker_denominator_ge_three {Q n : ℕ} (hQ : Odd Q)
    (hQone : 1 < Q) (hn : 0 < n) (hdiv : Q ∣ n) : 3 ≤ n := by
  have hQthree : 3 ≤ Q := by
    obtain ⟨p, hp⟩ := hQ
    omega
  exact hQthree.trans (Nat.le_of_dvd hn hdiv)


theorem marked_sum_one_denominators_ge_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hsum : (∑ i, (1 : ℚ) / (n i : ℚ)) = 1)
    {Q : ℕ} (hQ : Odd Q) (hQone : 1 < Q) (hmarker : ∃ i, Q ∣ n i) :
    ∀ i, 2 ≤ n i := by
  obtain ⟨j, hj⟩ := hmarker
  have hjthree : 3 ≤ n j := odd_marker_denominator_ge_three hQ hQone (hn j) hj
  intro i
  by_contra hni
  have hione : n i = 1 := by have := hn i; omega
  have hji : j ≠ i := by intro h; subst j; omega
  have hlt : (1 : ℚ) / (n i : ℚ) < ∑ k, (1 : ℚ) / (n k : ℚ) := by
    apply Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j)
    · exact one_div_pos.mpr (by exact_mod_cast hn j)
    · intro k _ _
      exact le_of_lt (one_div_pos.mpr (by exact_mod_cast hn k))
  rw [hione, hsum] at hlt
  norm_num at hlt


theorem marked_sum_one_duplicate_ge_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hsum : (∑ i, (1 : ℚ) / (n i : ℚ)) = 1)
    {Q : ℕ} (hQ : Odd Q) (hQone : 1 < Q) (hmarker : ∃ i, Q ∣ n i)
    {i j : ι} (hij : i ≠ j) (heq : n i = n j) : 3 ≤ n i := by
  have htwo := marked_sum_one_denominators_ge_two n hn hsum hQ hQone hmarker i
  by_contra hthree
  have hitwo : n i = 2 := by omega
  have hjtwo : n j = 2 := by omega
  obtain ⟨k, hk⟩ := hmarker
  have hkthree := odd_marker_denominator_ge_three hQ hQone (hn k) hk
  have hki : k ≠ i := by intro h; subst k; omega
  have hkj : k ≠ j := by intro h; subst k; omega
  have hlt : (∑ l ∈ ({i, j} : Finset ι), (1 : ℚ) / (n l : ℚ)) <
      ∑ l, (1 : ℚ) / (n l : ℚ) := by
    apply Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ k)
      (by simp [hki, hkj])
    · exact one_div_pos.mpr (by exact_mod_cast hn k)
    · intro l _ _
      exact le_of_lt (one_div_pos.mpr (by exact_mod_cast hn l))
  rw [Finset.sum_pair hij, hitwo, hjtwo, hsum] at hlt
  norm_num at hlt


theorem marker_update_two {k Q : ℕ} (n : Fin k → ℕ) {i j : Fin k}
    (hij : i ≠ j) (a b : ℕ) (hmarker : ∃ t, Q ∣ n t)
    (hrestore : Q ∣ n i ∨ Q ∣ n j → Q ∣ a ∨ Q ∣ b) :
    ∃ t, Q ∣ Function.update (Function.update n i a) j b t := by
  obtain ⟨t, ht⟩ := hmarker
  by_cases hti : t = i
  · subst t
    rcases hrestore (Or.inl ht) with ha | hb
    · exact ⟨i, by simpa [Function.update_of_ne hij] using ha⟩
    · exact ⟨j, by simpa using hb⟩
  · by_cases htj : t = j
    · subst t
      rcases hrestore (Or.inr ht) with ha | hb
      · exact ⟨i, by simpa [Function.update_of_ne hij] using ha⟩
      · exact ⟨j, by simpa using hb⟩
    · exact ⟨t, by simpa [Function.update_of_ne htj, Function.update_of_ne hti] using ht⟩


theorem marked_cleanup_exact_length {k Q : ℕ} (hQ : Odd Q) (hQone : 1 < Q)
    (original : Fin k → ℕ) (hpos : ∀ i, 1 ≤ original i)
    (hsum : (∑ i, (1 : ℚ) / (original i : ℚ)) = 1)
    (hmarker : ∃ i, Q ∣ original i) :
    ∃ n : Fin k → ℕ, IsOneExpansion n ∧ ∃ i, Q ∣ n i := by
  classical
  let S : Set (Fin k → ℕ) :=
    {n | (∀ i, 1 ≤ n i) ∧ (∑ i, (1 : ℚ) / (n i : ℚ)) = 1 ∧ ∃ i, Q ∣ n i}
  have hwf : WellFounded (Pi.Lex (· < ·) (fun {i : Fin k} (a b : ℕ) => a < b)) :=
    Pi.Lex.wellFounded (· < ·)
  obtain ⟨n, hn, hminimal⟩ := hwf.has_min S ⟨original, hpos, hsum, hmarker⟩
  change (∀ i, 1 ≤ n i) ∧ (∑ i, (1 : ℚ) / (n i : ℚ)) = 1 ∧ (∃ i, Q ∣ n i) at hn
  have hreplace (i j : Fin k) (hij : i < j) (a b : ℕ)
      (ha : 1 ≤ a) (hb : 1 ≤ b) (halt : a < n i)
      (hab : (1 : ℚ) / a + 1 / b = 1 / n i + 1 / n j)
      (hrestore : Q ∣ n i ∨ Q ∣ n j → Q ∣ a ∨ Q ∣ b) : False := by
    apply hminimal (Function.update (Function.update n i a) j b) ?_
      (lex_update_two_lt n hij a b halt)
    refine ⟨?_, ?_, marker_update_two n hij.ne a b hn.2.2 hrestore⟩
    · intro t
      by_cases htj : t = j
      · subst t; simpa using hb
      · by_cases hti : t = i
        · subst t; simpa [Function.update_of_ne htj] using ha
        · simpa [Function.update_of_ne htj, Function.update_of_ne hti] using hn.1 t
    · rw [reciprocal_sum_update_two n hij.ne a b hab]
      exact hn.2.1
  refine ⟨n, ⟨hn.1, ?_, hn.2.1⟩, hn.2.2⟩
  intro i j hij
  by_contra! hnot
  rcases lt_or_eq_of_le hnot with hlt | heq
  · exact hreplace i j hij (n j) (n i) (hn.1 j) (hn.1 i) hlt
      (add_comm _ _) (fun h => h.elim Or.inr Or.inl)
  · have hm : 3 ≤ n i := marked_sum_one_duplicate_ge_three n hn.1 hn.2.1
      hQ hQone hn.2.2 hij.ne heq.symm
    obtain ⟨a, b, ha, hb, halt, _, hab, hdiv⟩ := marked_duplicate_replacement (n i) hm
    apply hreplace i j hij a b ha hb halt
    · rw [heq]
      calc
        (1 : ℚ) / a + 1 / b = 2 / (n i : ℚ) := hab.symm
        _ = 1 / (n i : ℚ) + 1 / (n i : ℚ) := by ring
    · intro h
      apply Or.inr
      apply hdiv Q hQ
      rcases h with hi | hj
      · exact hi
      · simpa [heq] using hj


theorem marked_cleanup {k Q : ℕ} (hQ : Odd Q) (hQone : 1 < Q)
    (original : Fin k → ℕ) (hpos : ∀ i, 1 ≤ original i)
    (hsum : (∑ i, (1 : ℚ) / (original i : ℚ)) = 1)
    (hmarker : ∃ i, Q ∣ original i) :
    ∃ r : ℕ, r ≤ k ∧ ∃ n : Fin r → ℕ, IsOneExpansion n ∧ ∃ i, Q ∣ n i := by
  obtain ⟨n, hn, hm⟩ := marked_cleanup_exact_length hQ hQone original hpos hsum hmarker
  exact ⟨k, le_rfl, n, hn, hm⟩

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337


def divisorSplitUpper (n d : ℕ) : ℕ := (n / d) * (n + d)

lemma divisorSplit_quotient_ge_two {n d : ℕ}
    (hd : 0 < d) (hdn : d ∣ n) (hlt : d < n) : 2 ≤ n / d := by
  have hmul : n / d * d = n := Nat.div_mul_cancel hdn
  by_contra h
  have hq : n / d ≤ 1 := by omega
  have : n / d * d ≤ d := by
    simpa using mul_le_mul_of_nonneg_right hq hd.le
  omega

lemma divisorSplit_order {n d : ℕ}
    (hd : 0 < d) (hdn : d ∣ n) (hlt : d < n) :
    n < n + d ∧ n + d < divisorSplitUpper n d := by
  have hq := divisorSplit_quotient_ge_two hd hdn hlt
  unfold divisorSplitUpper
  constructor
  · omega
  · have hp : 0 < n + d := by omega
    nlinarith

lemma divisorSplit_identity {n d : ℕ}
    (hd : 0 < d) (hdn : d ∣ n) (hn : 0 < n) :
    (1 : ℚ) / n = 1 / (n + d : ℕ) + 1 / divisorSplitUpper n d := by
  have hmul : n / d * d = n := Nat.div_mul_cancel hdn
  have hq : 0 < n / d := by
    by_contra h
    have hz : n / d = 0 := Nat.eq_zero_of_not_pos h
    simp [hz] at hmul
    omega
  have hnq : (n : ℚ) ≠ 0 := by positivity
  have hdq : (d : ℚ) ≠ 0 := by positivity
  have hpd : ((n + d : ℕ) : ℚ) ≠ 0 := by positivity
  have hqq : ((n / d : ℕ) : ℚ) ≠ 0 := by positivity
  have hmulq : ((n / d : ℕ) : ℚ) * d = n := by exact_mod_cast hmul
  unfold divisorSplitUpper
  push_cast
  field_simp
  nlinarith

lemma divisorSplitUpper_injOn {n : ℕ} (hn : 0 < n) :
    Set.InjOn (divisorSplitUpper n) {d : ℕ | 0 < d ∧ d ∣ n} := by
  intro d hd e he hde
  have hdi := divisorSplit_identity hd.1 hd.2 hn
  have hei := divisorSplit_identity he.1 he.2 hn
  have heq : (1 : ℚ) / (n + d : ℕ) = 1 / (n + e : ℕ) := by
    rw [hde] at hdi
    linarith
  have hnd : ((n + d : ℕ) : ℚ) ≠ 0 := by positivity
  have hne : ((n + e : ℕ) : ℚ) ≠ 0 := by positivity
  have hnat : n + d = n + e := by
    have hcast : ((n + d : ℕ) : ℚ) = (n + e : ℕ) := by
      field_simp at heq
      linarith
    exact_mod_cast hcast
  omega


def countingGoodSplitDivisors (n : ℕ) (s : Finset ℕ) : Finset ℕ :=
  n.properDivisors.filter (fun d => n + d ∉ s ∧ divisorSplitUpper n d ∉ s)


def countingDivisorSplitSet (n d : ℕ) (s : Finset ℕ) : Finset ℕ :=
  insert (n + d) (insert (divisorSplitUpper n d) s)

lemma countingGoodSplitDivisors_spec {n d : ℕ} {s : Finset ℕ}
    (hd : d ∈ countingGoodSplitDivisors n s) :
    0 < d ∧ d ∣ n ∧ d < n ∧ n + d ∉ s ∧ divisorSplitUpper n d ∉ s := by
  rcases Finset.mem_filter.mp hd with ⟨hp, ha, hb⟩
  exact ⟨Nat.pos_of_mem_properDivisors hp, (Nat.mem_properDivisors.mp hp).1,
    (Nat.mem_properDivisors.mp hp).2, ha, hb⟩

lemma countingDivisorSplitSet_card {n d : ℕ} {s : Finset ℕ}
    (hd : d ∈ countingGoodSplitDivisors n s) :
    (countingDivisorSplitSet n d s).card = s.card + 2 := by
  obtain ⟨hpos, hdvd, hlt, ha, hb⟩ := countingGoodSplitDivisors_spec hd
  have hne := (divisorSplit_order hpos hdvd hlt).2.ne
  simp [countingDivisorSplitSet, ha, hb, hne]

lemma countingDivisorSplitSet_sum {n d : ℕ} {s : Finset ℕ}
    (hd : d ∈ countingGoodSplitDivisors n s) :
    (∑ a ∈ countingDivisorSplitSet n d s, (1 : ℚ) / a) =
      (∑ a ∈ s, (1 : ℚ) / a) + 1 / n := by
  obtain ⟨hpos, hdvd, hlt, ha, hb⟩ := countingGoodSplitDivisors_spec hd
  have hne := (divisorSplit_order hpos hdvd hlt).2.ne
  have hi := divisorSplit_identity hpos hdvd (lt_trans hpos hlt)
  simp [countingDivisorSplitSet, ha, hb, hne]
  simp only [one_div, Nat.cast_add] at hi
  linarith

lemma countingDivisorSplitSet_injOn (n : ℕ) (s : Finset ℕ) :
    Set.InjOn (fun d => countingDivisorSplitSet n d s) (countingGoodSplitDivisors n s) := by
  intro d hd e he hde
  change countingDivisorSplitSet n d s = countingDivisorSplitSet n e s at hde
  obtain ⟨hdpos, hddvd, hdlt, hda, hdb⟩ := countingGoodSplitDivisors_spec hd
  obtain ⟨hepos, hedvd, helt, hea, heb⟩ := countingGoodSplitDivisors_spec he
  have hdo := (divisorSplit_order hdpos hddvd hdlt).2
  have heo := (divisorSplit_order hepos hedvd helt).2
  have hdm : n + d ∈ countingDivisorSplitSet n e s := by
    rw [← hde]
    simp [countingDivisorSplitSet]
  have hem : n + e ∈ countingDivisorSplitSet n d s := by
    rw [hde]
    simp [countingDivisorSplitSet]
  simp only [countingDivisorSplitSet, Finset.mem_insert] at hdm hem
  rcases hdm with h | h | h
  · omega
  · rcases hem with h' | h' | h'
    · omega
    · omega
    · exact (hea h').elim
  · exact (hda h).elim

lemma countingGoodSplitDivisors_card_bound (n : ℕ) (s : Finset ℕ) :
    n.properDivisors.card ≤ (countingGoodSplitDivisors n s).card + 2 * s.card := by
  by_cases hn : n = 0
  · simp [hn]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  let bad₁ := n.properDivisors.filter (fun d => n + d ∈ s)
  let bad₂ := n.properDivisors.filter (fun d => divisorSplitUpper n d ∈ s)
  have hb₁ : bad₁.card ≤ s.card := by
    apply Finset.card_le_card_of_injOn (fun d => n + d)
    · intro d hd
      exact (Finset.mem_filter.mp hd).2
    · intro d hd e he hde
      change n + d = n + e at hde
      omega
  have hb₂ : bad₂.card ≤ s.card := by
    apply Finset.card_le_card_of_injOn (divisorSplitUpper n)
    · intro d hd
      exact (Finset.mem_filter.mp hd).2
    · intro d hd e he hde
      have hdp := (Finset.mem_filter.mp hd).1
      have hep := (Finset.mem_filter.mp he).1
      exact divisorSplitUpper_injOn hnpos
        ⟨Nat.pos_of_mem_properDivisors hdp, (Nat.mem_properDivisors.mp hdp).1⟩
        ⟨Nat.pos_of_mem_properDivisors hep, (Nat.mem_properDivisors.mp hep).1⟩ hde
  have hcover : n.properDivisors ⊆ countingGoodSplitDivisors n s ∪ (bad₁ ∪ bad₂) := by
    intro d hd
    by_cases ha : n + d ∈ s
    · simp [bad₁, ha, hd]
    by_cases hb : divisorSplitUpper n d ∈ s
    · simp [bad₂, hb, hd]
    · simp [countingGoodSplitDivisors, hd, ha, hb]
  have hc := Finset.card_le_card hcover
  have hu := Finset.card_union_le (countingGoodSplitDivisors n s) (bad₁ ∪ bad₂)
  have hv := Finset.card_union_le bad₁ bad₂
  omega

lemma countingGoodSplitDivisors_card_lower (n : ℕ) (s : Finset ℕ) :
    n.divisors.card - 1 - 2 * s.card ≤ (countingGoodSplitDivisors n s).card := by
  have hb := countingGoodSplitDivisors_card_bound n s
  by_cases hn : n = 0
  · simp [hn]
  have hc : n.divisors.card = n.properDivisors.card + 1 := by
    rw [← Nat.insert_self_properDivisors hn]
    simp
  omega


lemma countingDivisorSplitSet_image_card (n : ℕ) (s : Finset ℕ) :
    ((countingGoodSplitDivisors n s).image (fun d => countingDivisorSplitSet n d s)).card =
      (countingGoodSplitDivisors n s).card := by
  exact Finset.card_image_of_injOn (countingDivisorSplitSet_injOn n s)

end Problem337

end

end OAI





namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337



lemma finset_family_card_le_F (family : Finset (Finset ℕ)) (k : ℕ)
    (hfinite : (OneExpansions k).Finite)
    (hfamily : ∀ s ∈ family, s.card = k ∧
      (∀ m ∈ s, 1 ≤ m) ∧ (∑ m ∈ s, (1 : ℚ) / m) = 1) :
    family.card ≤ F k := by
  classical
  have hex : ∀ s : family, ∃ n : Fin k → ℕ,
      IsOneExpansion n ∧ (∀ m, (∃ i, n i = m) ↔ m ∈ s.val) := by
    intro s
    obtain ⟨hc, hp, hs⟩ := hfamily s.val s.property
    have he := finset_unit_fraction_representation s.val 1 1 hp hs
    rw [hc] at he
    obtain ⟨n, hnp, hnm, hns, hnr⟩ := he
    exact ⟨n, ⟨hnp, hnm, hns⟩, hnr⟩
  let f : family → OneExpansions k := fun s =>
    ⟨Classical.choose (hex s), (Classical.choose_spec (hex s)).1⟩
  have hf : Function.Injective f := by
    intro s t hst
    have hn : Classical.choose (hex s) = Classical.choose (hex t) :=
      congrArg Subtype.val hst
    apply Subtype.ext
    apply Finset.ext
    intro m
    rw [← (Classical.choose_spec (hex s)).2 m,
      ← (Classical.choose_spec (hex t)).2 m, hn]
  let : Fintype (OneExpansions k) := hfinite.fintype
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Set.fintypeCard_eq_ncard, F] using hc

lemma countingDivisorSplitSet_positive {n d : ℕ} {s : Finset ℕ}
    (hd : d ∈ countingGoodSplitDivisors n s) (hs : ∀ m ∈ s, 1 ≤ m) :
    ∀ m ∈ countingDivisorSplitSet n d s, 1 ≤ m := by
  obtain ⟨hpos, hdvd, hlt, ha, hb⟩ := countingGoodSplitDivisors_spec hd
  have ho := divisorSplit_order hpos hdvd hlt
  intro m hm
  simp only [countingDivisorSplitSet, Finset.mem_insert] at hm
  rcases hm with rfl | rfl | hm
  · omega
  · omega
  · exact hs m hm


theorem divisor_branching_lower_bound (s : Finset ℕ) (n : ℕ)
    (hn : n ∈ s) (hpos : ∀ m ∈ s, 1 ≤ m)
    (hsum : (∑ m ∈ s, (1 : ℚ) / m) = 1)
    (hfinite : (OneExpansions (s.card + 1)).Finite) :
    n.divisors.card - 1 - 2 * (s.card - 1) ≤ F (s.card + 1) := by
  classical
  let t := s.erase n
  let family := (countingGoodSplitDivisors n t).image (fun d => countingDivisorSplitSet n d t)
  have htcard : t.card = s.card - 1 := Finset.card_erase_of_mem hn
  have hcpos : 0 < s.card := Finset.card_pos.mpr ⟨n, hn⟩
  have htpos : ∀ m ∈ t, 1 ≤ m := fun m hm => hpos m (Finset.mem_of_mem_erase hm)
  have htsum : (∑ m ∈ t, (1 : ℚ) / m) + 1 / n = 1 := by
    exact (Finset.sum_erase_add s (fun m => (1 : ℚ) / m) hn).trans hsum
  have hf : family.card ≤ F (s.card + 1) := by
    apply finset_family_card_le_F family (s.card + 1) hfinite
    intro u hu
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨?_, countingDivisorSplitSet_positive hd htpos, ?_⟩
    · rw [countingDivisorSplitSet_card hd, htcard]
      omega
    · exact (countingDivisorSplitSet_sum hd).trans htsum
  have hfamily : family.card = (countingGoodSplitDivisors n t).card :=
    countingDivisorSplitSet_image_card n t
  have hl := countingGoodSplitDivisors_card_lower n t
  rw [htcard] at hl
  rw [hfamily] at hf
  exact hl.trans hf

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.CountingPadding

def pad {k : ℕ} (n : Fin (k + 1) → ℕ) : Fin (k + 2) → ℕ :=
  Fin.snoc (Fin.snoc (fun i : Fin k => n i.castSucc) (n (Fin.last k) + 1))
    (n (Fin.last k) * (n (Fin.last k) + 1))

lemma strictMono_snoc {α : Type*} [LinearOrder α] {k : ℕ}
    (f : Fin k → α) (a : α) (hf : StrictMono f) (ha : ∀ i, f i < a) :
    StrictMono (Fin.snoc f a) := by
  intro i j hij
  cases i using Fin.lastCases with
  | last => exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
  | cast i =>
    cases j using Fin.lastCases with
    | last => simpa using ha i
    | cast j => simpa using hf (show i < j from hij)

lemma pad_strictMono {k : ℕ} (n : Fin (k + 1) → ℕ)
    (hn : StrictMono n) (hmax : 1 < n (Fin.last k)) : StrictMono (pad n) := by
  apply strictMono_snoc
  · apply strictMono_snoc
    · intro i j hij
      exact hn (show i.castSucc < j.castSucc from hij)
    · intro i
      exact lt_trans (hn i.castSucc_lt_last) (Nat.lt_succ_self _)
  · intro i
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      nlinarith
    | cast i =>
      simp only [Fin.snoc_castSucc]
      have hi := hn i.castSucc_lt_last
      nlinarith

lemma pad_positive {k : ℕ} (n : Fin (k + 1) → ℕ)
    (hn : ∀ i, 1 ≤ n i) : ∀ i, 1 ≤ pad n i := by
  intro i
  cases i using Fin.lastCases with
  | last =>
    simp only [pad, Fin.snoc_last]
    have h := hn (Fin.last k)
    nlinarith
  | cast i =>
    cases i using Fin.lastCases with
    | last => simp [pad]
    | cast i => simpa [pad] using hn i.castSucc

lemma pad_sum {k : ℕ} (n : Fin (k + 1) → ℕ)
    (hmax : 0 < n (Fin.last k)) :
    (∑ i : Fin (k + 2), (1 : ℚ) / (pad n i : ℚ)) =
      ∑ i : Fin (k + 1), (1 : ℚ) / (n i : ℚ) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [pad, Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hn : (n (Fin.last k) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hmax)
  have hn1 : (n (Fin.last k) : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma pad_injective {k : ℕ} : Function.Injective (@pad k) := by
  intro n m h
  have hparts := Fin.snoc_injective2 h
  have hparts' := Fin.snoc_injective2 hparts.1
  have hlast : n (Fin.last k) = m (Fin.last k) := Nat.add_right_cancel hparts'.2
  funext i
  cases i using Fin.lastCases with
  | last => exact hlast
  | cast i => exact congr_fun hparts'.1 i

lemma last_gt_one {k : ℕ} (hk : 1 ≤ k) (n : Fin (k + 1) → ℕ)
    (hn : IsOneExpansion n) : 1 < n (Fin.last k) := by
  let i : Fin k := ⟨0, hk⟩
  exact lt_of_le_of_lt (hn.1 i.castSucc) (hn.2.1 i.castSucc_lt_last)

lemma pad_isOneExpansion {k : ℕ} (hk : 1 ≤ k) (n : Fin (k + 1) → ℕ)
    (hn : IsOneExpansion n) : IsOneExpansion (pad n) := by
  refine ⟨pad_positive n hn.1, pad_strictMono n hn.2.1 (last_gt_one hk n hn), ?_⟩
  rw [pad_sum n (lt_of_lt_of_le Nat.zero_lt_one (hn.1 _))]
  exact hn.2.2

lemma F_succ_le {k : ℕ} (hk : 1 ≤ k) (hfinite : Set.Finite (OneExpansions (k + 2))) :
    F (k + 1) ≤ F (k + 2) := by
  refine Set.ncard_le_ncard_of_injOn (@pad k) ?_ pad_injective.injOn hfinite
  intro n hn
  exact pad_isOneExpansion hk n hn

lemma F_le_succ {k : ℕ} (hk : 2 ≤ k) (hfinite : Set.Finite (OneExpansions (k + 1))) :
    F k ≤ F (k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact F_succ_le (by omega) hfinite

lemma F_le_of_le (hfinite : ∀ k, Set.Finite (OneExpansions k))
    {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : F a ≤ F b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact le_trans ih (F_le_succ (by omega) (hfinite _))

end Problem337.CountingPadding

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
open Filter Real

namespace Problem337

lemma primeCounting_nth_prime (n : ℕ) :
    (Nat.nth Nat.Prime n).primeCounting = n + 1 := by
  exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n

lemma nth_prime_chebyshev_bound (n : ℕ) :
    (Nat.nth Nat.Prime n : ℝ) * Real.log 2 ≤
      ((n : ℝ) + 3) * Real.log (Nat.nth Nat.Prime n : ℝ) := by
  let p := Nat.nth Nat.Prime n
  have hp2 : 2 ≤ p := (Nat.prime_nth_prime n).two_le
  have hp2r : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hcheb := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge p)
  have hpi : (p.primeCounting : ℝ) = (n : ℝ) + 1 := by
    rw [show p.primeCounting = n + 1 from primeCounting_nth_prime n]
    push_cast
    rfl
  rw [hpi] at hcheb
  have hlogplus : Real.log ((p : ℝ) + 1) ≤ 2 * Real.log (p : ℝ) := by
    calc
      Real.log ((p : ℝ) + 1) ≤ Real.log ((p : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log (p : ℝ) := by rw [Real.log_pow]; norm_num
  dsimp [p] at *
  nlinarith

lemma tendsto_nth_prime_atTop :
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
  · intro n
    exact_mod_cast (Nat.add_two_le_nth_prime n).trans' (by omega)
  · exact tendsto_natCast_atTop_atTop

lemma eventually_log_nth_prime_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (Nat.nth Nat.Prime n : ℝ) ≤
        (1 + ε) * Real.log (n : ℝ) := by
  let r : ℝ := ε / (1 + ε)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrlt : r < 1 := by
    dsimp [r]
    apply (div_lt_one (by positivity)).2
    linarith
  have hc : 0 < Real.log 2 / 2 := by positivity
  have hsmall := (isLittleO_log_rpow_atTop hr).bound hc
  have hevent := tendsto_nth_prime_atTop.eventually hsmall
  filter_upwards [hevent, eventually_ge_atTop 3] with n hn hn3
  let p := (Nat.nth Nat.Prime n : ℝ)
  have hp : 0 < p := by
    dsimp [p]
    exact_mod_cast (Nat.prime_nth_prime n).pos
  have hp1 : 1 ≤ p := by
    dsimp [p]
    exact_mod_cast (Nat.prime_nth_prime n).one_lt.le
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hpR : 0 < p ^ r := Real.rpow_pos_of_pos hp r
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hlog2 : 0 < Real.log 2 := by positivity
  change ‖Real.log p‖ ≤ (Real.log 2 / 2) * ‖p ^ r‖ at hn
  have hbound : Real.log p ≤ (Real.log 2 / 2) * p ^ r := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlogp,
      abs_of_pos hpR] using hn
  have hcheb : p * Real.log 2 ≤ ((n : ℝ) + 3) * Real.log p :=
    nth_prime_chebyshev_bound n
  have hpre : p ≤ (n : ℝ) * p ^ r := by
    have h1 : ((n : ℝ) + 3) * Real.log p ≤ 2 * (n : ℝ) * Real.log p := by
      nlinarith
    have h2 : 2 * (n : ℝ) * Real.log p ≤
        2 * (n : ℝ) * ((Real.log 2 / 2) * p ^ r) := by
      gcongr
    nlinarith
  have hpow : p ^ (1 - r) ≤ (n : ℝ) := by
    rw [Real.rpow_sub hp, Real.rpow_one]
    exact (div_le_iff₀ hpR).2 hpre
  have hlogbound := Real.log_le_log (Real.rpow_pos_of_pos hp (1-r)) hpow
  rw [Real.log_rpow hp] at hlogbound
  have heq : (1 + ε) * (1 - r) = 1 := by
    dsimp [r]
    field_simp
    ring
  change Real.log p ≤ (1 + ε) * Real.log (n : ℝ)
  nlinarith


def primePrefixProduct (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

lemma primePrefixProduct_pos (n : ℕ) : 0 < primePrefixProduct n := by
  apply Finset.prod_pos
  intro i hi
  exact (Nat.prime_nth_prime i).pos

lemma primePrefixProduct_dvd_mono {m n : ℕ} (h : m ≤ n) :
    primePrefixProduct m ∣ primePrefixProduct n := by
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono h)

lemma two_pow_le_primePrefixProduct (n : ℕ) : 2 ^ n ≤ primePrefixProduct n := by
  calc
    2 ^ n = ∏ _i ∈ Finset.range n, 2 := by simp
    _ ≤ primePrefixProduct n := by
      apply Finset.prod_le_prod
      intro i hi
      exact (Nat.prime_nth_prime i).two_le

lemma log_primePrefixProduct_le (n : ℕ) :
    Real.log (primePrefixProduct n : ℝ) ≤
      (n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) := by
  unfold primePrefixProduct
  rw [Nat.cast_prod, Real.log_prod (by
    intro i hi
    exact_mod_cast (Nat.prime_nth_prime i).ne_zero)]
  calc
    (∑ i ∈ Finset.range n, Real.log (Nat.nth Nat.Prime i : ℝ)) ≤
        ∑ _i ∈ Finset.range n, Real.log (Nat.nth Nat.Prime n : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Real.log_le_log
      · exact_mod_cast (Nat.prime_nth_prime i).pos
      · exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime
          (Finset.mem_range.mp hi).le
    _ = (n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) := by simp

lemma eventually_log_primePrefixProduct_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (primePrefixProduct n : ℝ) ≤
        (1 + ε) * (n : ℝ) * Real.log (n : ℝ) := by
  filter_upwards [eventually_log_nth_prime_le hε] with n hn
  calc
    Real.log (primePrefixProduct n : ℝ) ≤
        (n : ℝ) * Real.log (Nat.nth Nat.Prime n : ℝ) := log_primePrefixProduct_le n
    _ ≤ (n : ℝ) * ((1 + ε) * Real.log (n : ℝ)) := by gcongr
    _ = _ := by ring

lemma card_divisors_primePrefixProduct (n : ℕ) :
    (primePrefixProduct n).divisors.card = 2 ^ n := by
  induction n with
  | zero => simp [primePrefixProduct]
  | succ n ih =>
    have hc : (primePrefixProduct n).Coprime (Nat.nth Nat.Prime n) := by
      apply Nat.Coprime.prod_left
      intro i hi
      apply (Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime n)).2
      exact ne_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Finset.mem_range.mp hi))
    have hstep : primePrefixProduct (n + 1) = primePrefixProduct n * Nat.nth Nat.Prime n := by
      simp [primePrefixProduct, Finset.prod_range_succ]
    rw [hstep, hc.card_divisors_mul, ih, (Nat.prime_nth_prime n).divisors]
    simp [(Nat.prime_nth_prime n).ne_one.symm, pow_succ]

end Problem337

end

end OAI



namespace OAI
open scoped BigOperators
noncomputable section
namespace Problem337

lemma card_divisors_prime_finset_product (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) : (∏ p ∈ s, p).divisors.card = 2 ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      have hprime := hs p (by simp)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        apply (Nat.coprime_primes hprime (hs q (by simp [hq]))).2
        intro heq
        exact hp (heq ▸ hq)
      rw [Finset.prod_insert hp, hcop.card_divisors_mul, hprime.divisors,
        ih (fun q hq => hs q (by simp [hq])), Finset.card_insert_of_notMem hp]
      rw [Finset.card_pair hprime.ne_one.symm]
      simp [pow_succ, mul_comm]


def oddPrimorial (r : ℕ) : ℕ := ∏ i ∈ Finset.range r, Nat.nth Nat.Prime (i + 1)

lemma oddPrimorial_pos (r : ℕ) : 0 < oddPrimorial r := by
  apply Finset.prod_pos
  intro i hi
  exact (Nat.prime_nth_prime (i+1)).pos

lemma oddPrimorial_odd (r : ℕ) : Odd (oddPrimorial r) := by
  apply Nat.Coprime.odd_of_left
  apply Nat.Coprime.prod_right
  intro i hi
  apply Odd.coprime_two_left
  apply (Nat.prime_nth_prime (i+1)).odd_iff.mpr
  have := Nat.add_two_le_nth_prime (i+1)
  omega

lemma oddPrimorial_divisors_card (r : ℕ) : (oddPrimorial r).divisors.card = 2 ^ r := by
  classical
  let f := fun i => Nat.nth Nat.Prime (i+1)
  have hf : Function.Injective f := by
    intro i j h
    have h' := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    omega
  have hs : ∀ p ∈ (Finset.range r).image f, p.Prime := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.prime_nth_prime (i+1)
  have h := card_divisors_prime_finset_product ((Finset.range r).image f) hs
  rw [Finset.prod_image (fun i hi j hj hij => hf hij), Finset.card_image_iff.mpr
    (fun i hi j hj hij => hf hij), Finset.card_range] at h
  exact h

lemma oddPrimorial_gt_one (r : ℕ) (hr : 1 ≤ r) : 1 < oddPrimorial r := by
  have hcard : 2 ≤ (oddPrimorial r).divisors.card := by
    rw [oddPrimorial_divisors_card]
    exact Nat.le_self_pow (by omega) 2
  have hle := Nat.card_divisors_le_self (oddPrimorial r)
  omega


lemma primePrefixProduct_succ_eq_two_mul_oddPrimorial (r : ℕ) :
    primePrefixProduct (r+1) = 2 * oddPrimorial r := by
  rw [primePrefixProduct, Finset.prod_range_succ']
  simp [oddPrimorial, mul_comm]

lemma oddPrimorial_le_primePrefixProduct (r : ℕ) :
    oddPrimorial r ≤ primePrefixProduct (r+1) := by
  rw [primePrefixProduct_succ_eq_two_mul_oddPrimorial]
  omega


lemma eventually_log_log_oddPrimorial_le :
    ∀ᶠ r : ℕ in Filter.atTop,
      Real.log (Real.log (oddPrimorial r : ℝ)) ≤ 4 * Real.log (r : ℝ) := by
  have he := (Filter.tendsto_add_atTop_nat 1).eventually
    (eventually_log_primePrefixProduct_le (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [he, Filter.eventually_ge_atTop 3] with r hr hr3
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have hQr : 1 < (oddPrimorial r : ℝ) := by
    exact_mod_cast oddPrimorial_gt_one r (by omega)
  have hlogQ : 0 < Real.log (oddPrimorial r : ℝ) := Real.log_pos hQr
  have hlog : Real.log (oddPrimorial r : ℝ) ≤ (r : ℝ)^4 := by
    calc
      Real.log (oddPrimorial r : ℝ) ≤ Real.log (primePrefixProduct (r+1) : ℝ) :=
        Real.log_le_log (by linarith) (by exact_mod_cast oddPrimorial_le_primePrefixProduct r)
      _ ≤ 2 * ((r : ℝ)+1) * Real.log ((r : ℝ)+1) := by
        simpa only [Nat.cast_add, Nat.cast_one, one_add_one_eq_two] using hr
      _ ≤ 2 * ((r : ℝ)+1)^2 := by
        have hh := Real.log_le_self (show 0 ≤ (r : ℝ)+1 by positivity)
        nlinarith
      _ ≤ 8 * (r : ℝ)^2 := by nlinarith
      _ ≤ (r : ℝ)^4 := by
        have hsq : 8 ≤ (r : ℝ)^2 := by nlinarith
        have hh := mul_le_mul_of_nonneg_right hsq (sq_nonneg (r : ℝ))
        nlinarith
  have h := Real.log_le_log hlogQ hlog
  simpa only [Real.log_pow, Nat.cast_ofNat] using h


theorem eventually_odd_primorial_supply :
    ∀ᶠ r : ℕ in Filter.atTop, ∃ Q : ℕ,
      1 < Q ∧ Odd Q ∧ 2^r ≤ Q.divisors.card ∧
      Real.log (Real.log (Q : ℝ)) ≤ 4 * Real.log (r : ℝ) := by
  filter_upwards [eventually_log_log_oddPrimorial_le, Filter.eventually_ge_atTop 1] with r hr hr1
  exact ⟨oddPrimorial r, oddPrimorial_gt_one r hr1, oddPrimorial_odd r,
    (oddPrimorial_divisors_card r).ge, hr⟩

end Problem337

end

end OAI



namespace OAI
noncomputable section
open Filter
open scoped Topology
namespace Problem337

theorem loglog_lower_of_two_pow_two_pow {t N : ℕ} (hN : 2 ^ (2 ^ t) ≤ N) :
    (t : ℝ) * Real.log 2 + Real.log (Real.log 2) ≤ Real.log (Real.log (N : ℝ)) := by
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hcast : (2 : ℝ) ^ (2 ^ t) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (2 ^ t)) hcast
  rw [Real.log_pow] at hlog
  have hpre : 0 < ((2 ^ t : ℕ) : ℝ) * Real.log 2 := mul_pos (by positivity) hl2
  have hll := Real.log_le_log hpre hlog
  rw [Real.log_mul (by positivity : ((2 ^ t : ℕ) : ℝ) ≠ 0) (ne_of_gt hl2)] at hll
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using hll



theorem counting_lower_transfer (f : ℕ → ℕ) {B : ℝ} (hB : 0 < B)
    (hmono : ∀ i j : ℕ, 2 ≤ i → i ≤ j → f i ≤ f j)
    (hsupply : ∀ᶠ r : ℕ in atTop, ∃ ell : ℕ, 2 ≤ ell ∧
      (ell : ℝ) ≤ B * Real.log (r : ℝ) ∧ 2 ^ (r - 1) ≤ f ell) :
    ∀ᶠ k : ℕ in atTop,
      (1 / (2 * B)) * (k : ℝ) ≤ Real.log (Real.log (f k : ℝ)) := by
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let A : ℝ := B * Real.log 2
  have hA : 0 < A := mul_pos hB hl2
  let C : ℝ := 2 * Real.log 2 + |Real.log (Real.log 2)|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨r0, hr0⟩ := eventually_atTop.mp hsupply
  let t : ℕ → ℕ := fun k => ⌊(k : ℝ) / A⌋₊
  have htend : Tendsto t atTop atTop :=
    tendsto_nat_floor_atTop.comp
      (Tendsto.atTop_div_const hA (tendsto_natCast_atTop_atTop (R := ℝ)))
  have htevent : ∀ᶠ k : ℕ in atTop, r0 + 2 ≤ t k :=
    htend.eventually (eventually_ge_atTop (r0 + 2))
  have hkevent : ∀ᶠ k : ℕ in atTop, 2 * B * C ≤ (k : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2 * B * C))
  filter_upwards [htevent, hkevent] with k htk hklarge
  let r : ℕ := 2 ^ t k
  have hr : r0 ≤ r := by
    have hpow : t k < 2 ^ t k := Nat.lt_two_pow_self
    dsimp [r]
    omega
  obtain ⟨ell, hell2, helllen, hellcount⟩ := hr0 r hr
  have htupper : (t k : ℝ) ≤ (k : ℝ) / A := Nat.floor_le (by positivity)
  have htupper' : (t k : ℝ) * A ≤ (k : ℝ) := (le_div_iff₀ hA).mp htupper
  have hellk : ell ≤ k := by
    have hlen : (ell : ℝ) ≤ B * ((t k : ℝ) * Real.log 2) := by
      simpa only [r, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using helllen
    have : (ell : ℝ) ≤ (k : ℝ) := by dsimp [A] at htupper'; nlinarith
    exact_mod_cast this
  have heq : 2 ^ (t k - 1) + 2 ^ (t k - 1) = 2 ^ t k := by
    have h := Nat.pow_sub_mul_pow 2 (by omega : 1 ≤ t k)
    norm_num at h
    omega
  have hexp : 2 ^ (t k - 1) ≤ r - 1 := by
    have hp : 1 ≤ 2 ^ (t k - 1) := Nat.one_le_pow _ _ (by decide)
    dsimp [r]
    omega
  have hcount : 2 ^ (2 ^ (t k - 1)) ≤ f k :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hexp).trans
      (hellcount.trans (hmono ell k hell2 hellk))
  have hll := loglog_lower_of_two_pow_two_pow hcount
  rw [Nat.cast_sub (by omega : 1 ≤ t k), Nat.cast_one] at hll
  have htlower : (k : ℝ) / A < (t k : ℝ) + 1 := Nat.lt_floor_add_one _
  have htlower' : (k : ℝ) < ((t k : ℝ) + 1) * A := (div_lt_iff₀ hA).mp htlower
  have hquot : (k : ℝ) / B < ((t k : ℝ) + 1) * Real.log 2 := by
    apply (div_lt_iff₀ hB).2
    dsimp [A] at htlower'
    nlinarith
  have hlogabs : -|Real.log (Real.log 2)| ≤ Real.log (Real.log 2) := neg_abs_le _
  have hlower : (k : ℝ) / B - C ≤ Real.log (Real.log (f k : ℝ)) := by
    dsimp [C]
    linarith
  have hhalf : C ≤ (k : ℝ) / (2 * B) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * B)).2
    nlinarith [hklarge]
  have hdouble : (k : ℝ) / B = 2 * ((k : ℝ) / (2 * B)) := by
    field_simp
  have hresult : (k : ℝ) / (2 * B) ≤ Real.log (Real.log (f k : ℝ)) := by
    linarith
  simpa only [one_div, mul_comm, div_eq_mul_inv, one_mul] using hresult

end Problem337

end

end OAI













namespace OAI
noncomputable section
open scoped BigOperators
open Filter

namespace Problem337


theorem marked_multiple_at_minimal_length (Q : ℕ) (hQ : Odd Q) (hQone : 1 < Q) :
    ∃ n : Fin (egyptianLength (Q - 1) Q + 1) → ℕ,
      IsOneExpansion n ∧ ∃ i, Q ∣ n i := by
  have hpos : 1 ≤ Q - 1 := by omega
  have hlt : Q - 1 < Q := by omega
  obtain ⟨n, hn⟩ := egyptianLength_attained_of_exists
    (exists_strict_unit_fraction_sum (Q - 1) Q hpos hlt)
  apply marked_cleanup_exact_length hQ hQone (Fin.cons Q n)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp; omega
    · simpa using (show 1 ≤ n j from (hn.1 j).trans' (by omega))
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hn.2.2]
    have hQzero : (Q : ℚ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ Q)]
    push_cast
    field_simp
    ring
  · exact ⟨0, by simp⟩


theorem marked_multiple_length_le_max (Q : ℕ) (hQ : Odd Q) (hQone : 1 < Q) :
    ∃ k : ℕ, ∃ n : Fin k → ℕ, IsOneExpansion n ∧ (∃ i, Q ∣ n i) ∧
      k ≤ maxEgyptianLength Q + 1 := by
  obtain ⟨n, hn, hm⟩ := marked_multiple_at_minimal_length Q hQ hQone
  refine ⟨egyptianLength (Q - 1) Q + 1, n, hn, hm, ?_⟩
  exact Nat.add_le_add_right (egyptianLength_le_max (by omega) (by omega)) 1


theorem divisor_branching_from_tuple {k : ℕ} (n : Fin k → ℕ)
    (hn : IsOneExpansion n) (i : Fin k)
    (hfinite : (OneExpansions (k + 1)).Finite) :
    (n i).divisors.card ≤ F (k + 1) + 1 + 2 * (k - 1) := by
  classical
  let s := Finset.univ.image n
  have hcard : s.card = k := by
    dsimp [s]
    rw [Finset.card_image_of_injective _ hn.2.1.injective, Finset.card_univ,
      Fintype.card_fin]
  have his : n i ∈ s := by simp [s]
  have hpos : ∀ d ∈ s, 1 ≤ d := by
    intro d hd
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
    exact hn.1 j
  have hsum : (∑ d ∈ s, (1 : ℚ) / d) = 1 := by
    dsimp [s]
    rw [Finset.sum_image (fun i _ j _ h => hn.2.1.injective h)]
    exact hn.2.2
  have hfinite' : (OneExpansions (s.card + 1)).Finite := by rw [hcard]; exact hfinite
  have hc := divisor_branching_lower_bound s (n i) his hpos hsum hfinite'
  rw [hcard] at hc
  omega


theorem divisor_branching_from_odd_marker {Q k : ℕ} (hQ : Odd Q) (hQone : 1 < Q)
    (n : Fin k → ℕ) (hn : IsOneExpansion n) (hm : ∃ i, Q ∣ n i)
    (hfinite : (OneExpansions (k + 1)).Finite) :
    3 ≤ k ∧ Q.divisors.card ≤ F (k + 1) + 1 + 2 * (k - 1) := by
  obtain ⟨i, hi⟩ := hm
  have hmi : 3 ≤ n i := odd_marker_denominator_ge_three hQ hQone (hn.1 i) hi
  have hDi : n i ∈ D k := ⟨by omega, n, hn, i, rfl⟩
  refine ⟨marker_length_ge_three hDi, ?_⟩
  have hcard : Q.divisors.card ≤ (n i).divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd (by have := hn.1 i; omega) hi)
  exact hcard.trans (divisor_branching_from_tuple n hn i hfinite)


theorem counting_from_uniform_max (Q : ℕ) (hQ : Odd Q) (hQone : 1 < Q)
    (hfinite : ∀ k, (OneExpansions k).Finite) :
    ∃ ell : ℕ, 4 ≤ ell ∧ ell ≤ maxEgyptianLength Q + 2 ∧
      Q.divisors.card ≤ F ell + 2 * ell := by
  obtain ⟨k, n, hn, hm, hk⟩ := marked_multiple_length_le_max Q hQ hQone
  obtain ⟨hkthree, hcount⟩ := divisor_branching_from_odd_marker hQ hQone n hn hm (hfinite _)
  refine ⟨k + 1, by omega, by omega, ?_⟩
  omega


theorem eventually_collision_budget (B : ℝ) (hB : 0 < B) :
    ∀ᶠ r : ℕ in atTop, 2 * B * Real.log (r : ℝ) ≤ (2 ^ (r - 1) : ℕ) := by
  have hlim : Tendsto (fun r : ℕ => (r : ℝ) / (2 : ℝ) ^ r) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2))
  have hsmall : ∀ᶠ r : ℕ in atTop, (r : ℝ) / (2 : ℝ) ^ r < 1 / (4 * B) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hsmall, eventually_ge_atTop 1] with r hr hrone
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hlog : Real.log (r : ℝ) ≤ r := Real.log_le_self (le_of_lt hrpos)
  have hcross := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ r)
    (by positivity : (0 : ℝ) < 4 * B)).mp hr
  have heq : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    nth_rw 1 [show r = (r - 1) + 1 by omega]
    rw [pow_succ]
    ring
  push_cast
  rw [heq] at hcross
  nlinarith


theorem short_counting_lengths_of_uniform_upper
    (hfinite : ∀ k, (OneExpansions k).Finite)
    (hupper : ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℕ in atTop,
      (maxEgyptianLength Q : ℝ) ≤ c * Real.log (Real.log (Q : ℝ)))
    (hsupply : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      ∃ Q : ℕ, Odd Q ∧ 1 < Q ∧ 2 ^ r ≤ Q.divisors.card ∧
        Real.log (Real.log (Q : ℝ)) ≤ C * Real.log (r : ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop,
      ∃ ell : ℕ, 2 ≤ ell ∧ (ell : ℝ) ≤ B * Real.log (r : ℝ) ∧
        2 ^ (r - 1) ≤ F ell := by
  obtain ⟨c, hc, hupper⟩ := hupper
  obtain ⟨C, hC, hsupply⟩ := hsupply
  obtain ⟨Q0, hQ0⟩ := eventually_atTop.mp hupper
  let B : ℝ := c * C + 2
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  have hlog : ∀ᶠ r : ℕ in atTop, 1 ≤ Real.log (r : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hsupply, eventually_collision_budget B hB, hlog,
    eventually_ge_atTop Q0, eventually_ge_atTop 1] with r hr hbudget hlogr hrQ0 hrone
  obtain ⟨Q, hQodd, hQone, hdivisors, hlogQ⟩ := hr
  have hrQ : r ≤ Q := by
    have hp := Nat.lt_two_pow_self (n := r)
    have hd := Nat.card_divisors_le_self Q
    omega
  obtain ⟨ell, helfour, hell, hcount⟩ := counting_from_uniform_max Q hQodd hQone hfinite
  have hmax := hQ0 Q (hrQ0.trans hrQ)
  have hellR : (ell : ℝ) ≤ B * Real.log (r : ℝ) := by
    have hell' : (ell : ℝ) ≤ maxEgyptianLength Q + 2 := by exact_mod_cast hell
    have hmul := mul_le_mul_of_nonneg_left hlogQ hc.le
    dsimp [B]
    nlinarith
  refine ⟨ell, by omega, hellR, ?_⟩
  have hlossR : (2 * ell : ℕ) ≤ (2 ^ (r - 1) : ℕ) := by
    have hreal : (2 : ℝ) * ell ≤ (2 ^ (r - 1) : ℕ) := by nlinarith
    exact_mod_cast hreal
  have hexp : 2 ^ r = 2 ^ (r - 1) * 2 := by
    nth_rw 1 [show r = (r - 1) + 1 by omega]
    rw [pow_succ]
  rw [hexp] at hdivisors
  omega



theorem short_counting_lengths_of_main_upper
    (hupper : ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℕ in atTop,
      (maxEgyptianLength Q : ℝ) ≤ c * Real.log (Real.log (Q : ℝ))) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ r : ℕ in atTop,
      ∃ ell : ℕ, 2 ≤ ell ∧ (ell : ℝ) ≤ B * Real.log (r : ℝ) ∧
        2 ^ (r - 1) ≤ F ell := by
  apply short_counting_lengths_of_uniform_upper
  · intro k
    exact (finite_ncard_le_egyptian_box k (OneExpansions k)
      (fun n hn => hn.1) (fun n hn => one_expansion_denominator_bound n hn)).1
  · exact hupper
  · refine ⟨4, by norm_num, ?_⟩
    filter_upwards [eventually_odd_primorial_supply] with r hr
    obtain ⟨Q, hQone, hQodd, hcount, hsize⟩ := hr
    exact ⟨Q, hQodd, hQone, hcount, hsize⟩



theorem counting_order_of_main_upper
    (hupper : ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℕ in atTop,
      (maxEgyptianLength Q : ℝ) ≤ c * Real.log (Real.log (Q : ℝ))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k0 : ℕ,
      ∀ k : ℕ, k0 ≤ k →
        c * (k : ℝ) ≤ Real.log (Real.log (F k : ℝ)) ∧
        Real.log (Real.log (F k : ℝ)) ≤ C * (k : ℝ) := by
  have hbox (k : ℕ) : (OneExpansions k).Finite ∧ F k ≤ k ^ (2 ^ k - 1) :=
    finite_ncard_le_egyptian_box k (OneExpansions k)
      (fun n hn => hn.1) (fun n hn => one_expansion_denominator_bound n hn)
  obtain ⟨B, hB, hsupply⟩ := short_counting_lengths_of_main_upper hupper
  have hmono : ∀ i j : ℕ, 2 ≤ i → i ≤ j → F i ≤ F j := by
    intro i j hi hij
    exact CountingPadding.F_le_of_le (fun k => (hbox k).1) hi hij
  have hlower := counting_lower_transfer F hB hmono hsupply
  refine ⟨1 / (2 * B), 3, by positivity, by norm_num, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [hlower, eventually_ge_atTop 2] with k hk hk2
  exact ⟨hk, counting_loglog_upper_of_box F (fun k => (hbox k).2) k hk2⟩

end Problem337

end

end OAI



namespace OAI
namespace Problem337



theorem descent_recurrence_bound
    (δ : ℕ → ℝ) (d : ℕ) (ε A α : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hA : 1 ≤ A)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : δ 0 = 0) (hδ : ∀ j ≤ d, 0 ≤ δ j)
    (hstep : ∀ j < d, δ (j + 1) ≤ ε + A * (δ j) ^ α) :
    δ d ≤ (d : ℝ) * A ^ (1 / (1 - α)) * ε ^ (α ^ d) := by
  let B : ℝ := A ^ (1 / (1 - α))
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hB1 : 1 ≤ B := Real.one_le_rpow hA (by positivity)
  have hB0 : 0 ≤ B := le_trans zero_le_one hB1
  have hBfixed : A * B ^ α = B := by
    dsimp [B]
    rw [← Real.rpow_mul hA0]
    calc
      A * A ^ (1 / (1 - α) * α) = A ^ (1 + 1 / (1 - α) * α) := by
        rw [Real.rpow_add hApos, Real.rpow_one]
      _ = A ^ (1 / (1 - α)) := by
        congr 1
        field_simp [show 1 - α ≠ 0 by linarith]
        ring
  have hbound : ∀ j ≤ d, δ j ≤ (j : ℝ) * B * ε ^ (α ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [hδ0]
    | succ j ih =>
      intro hj
      have hjd : j ≤ d := by omega
      have hjlt : j < d := by omega
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hpowε : 0 ≤ ε ^ (α ^ (j + 1)) := Real.rpow_nonneg hε0 _
      have hεsmall : ε ≤ ε ^ (α ^ (j + 1)) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge' hε0 hε1
          (pow_nonneg hα0.le _) (pow_le_one₀ hα0.le hα1.le)
      have hjpow : (j : ℝ) ^ α ≤ j := by
        cases j with
        | zero => simp [Real.zero_rpow hα0.ne']
        | succ j =>
          exact Real.rpow_le_self_of_one_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)) hα1.le
      have hpower : ((j : ℝ) * B * ε ^ (α ^ j)) ^ α =
          (j : ℝ) ^ α * B ^ α * ε ^ (α ^ (j + 1)) := by
        rw [Real.mul_rpow (mul_nonneg hj0 hB0) (Real.rpow_nonneg hε0 _),
          Real.mul_rpow hj0 hB0, ← Real.rpow_mul hε0, pow_succ]
      calc
        δ (j + 1) ≤ ε + A * (δ j) ^ α := hstep j hjlt
        _ ≤ ε + A * ((j : ℝ) * B * ε ^ (α ^ j)) ^ α := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hδ j hjd) (ih hjd) hα0.le) hA0)
        _ = ε + (j : ℝ) ^ α * B * ε ^ (α ^ (j + 1)) := by
          rw [hpower]
          calc
            ε + A * ((j : ℝ) ^ α * B ^ α * ε ^ (α ^ (j + 1))) =
                ε + (j : ℝ) ^ α * (A * B ^ α) * ε ^ (α ^ (j + 1)) := by ring
            _ = _ := by rw [hBfixed]
        _ ≤ ε ^ (α ^ (j + 1)) + (j : ℝ) * B * ε ^ (α ^ (j + 1)) := by
          exact add_le_add hεsmall
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjpow hB0) hpowε)
        _ ≤ (j + 1 : ℕ) * B * ε ^ (α ^ (j + 1)) := by
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hB1 hpowε]
  exact hbound d le_rfl



theorem descent_recurrence_bound_backward
    (δ : ℕ → ℝ) (d : ℕ) (ε A α : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hA : 1 ≤ A)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hδd : δ d = 0) (hδ : ∀ j ≤ d, 0 ≤ δ j)
    (hstep : ∀ j < d, δ j ≤ ε + A * (δ (j + 1)) ^ α) :
    δ 0 ≤ (d : ℝ) * A ^ (1 / (1 - α)) * ε ^ (α ^ d) := by
  have h := descent_recurrence_bound (fun j => δ (d - j)) d ε A α
    hε0 hε1 hA hα0 hα1 (by simpa using hδd)
    (fun j _ => hδ (d - j) (Nat.sub_le d j)) (by
      intro j hj
      have ht : d - (j + 1) < d := by omega
      have heq : d - (j + 1) + 1 = d - j := by omega
      simpa only [heq] using hstep (d - (j + 1)) ht)
  simpa using h


theorem descent_recurrence_exp_bound
    (δ : ℕ → ℝ) (d : ℕ) (a b α : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hα0 : 0 < α) (hα1 : α < 1)
    (hδd : δ d = 0) (hδ : ∀ j ≤ d, 0 ≤ δ j)
    (hstep : ∀ j < d,
      δ j ≤ Real.exp (-b) + Real.exp a * (δ (j + 1)) ^ α) :
    δ 0 ≤ (d : ℝ) * Real.exp (a / (1 - α) - b * α ^ d) := by
  have h := descent_recurrence_bound_backward δ d (Real.exp (-b)) (Real.exp a) α
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
    (Real.one_le_exp_iff.mpr ha) hα0 hα1 hδd hδ hstep
  calc
    δ 0 ≤ (d : ℝ) * (Real.exp a) ^ (1 / (1 - α)) *
        (Real.exp (-b)) ^ (α ^ d) := h
    _ = (d : ℝ) * Real.exp (a / (1 - α) - b * α ^ d) := by
      rw [← Real.exp_mul, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
      congr 2
      ring

end Problem337

end OAI



namespace OAI
namespace Problem337



theorem log_one_sub_reciprocal_lower (r : ℝ) (hr : 2 ≤ r) :
    -(2 / r) ≤ Real.log (1 - 1 / r) := by
  have hrpos : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hα : 0 < 1 - 1 / r := by
    have : 1 / r < (1 : ℝ) := (div_lt_one hrpos).mpr (by linarith)
    linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hα)
  rw [Real.log_inv] at hlog
  have hident : (1 - 1 / r)⁻¹ - 1 = 1 / (r - 1) := by
    field_simp
    ring
  have hfrac : 1 / (r - 1) ≤ 2 / r := by
    apply (div_le_div_iff₀ hr1 hrpos).mpr
    linarith
  rw [hident] at hlog
  linarith



theorem descent_power_lower
    (r K S : ℝ) (d : ℕ) (hr : 2 ≤ r) (hKr : 8 * K ≤ r)
    (hS : 1 ≤ S) (hd : (d : ℝ) ≤ K * Real.log S) :
    S ^ (-(1 / 4 : ℝ)) ≤ (1 - 1 / r) ^ d := by
  have hrpos : 0 < r := by linarith
  have hSpos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg hS
  have hα : 0 < 1 - 1 / r := by
    have : 1 / r < (1 : ℝ) := (div_lt_one hrpos).mpr (by linarith)
    linarith
  have hlog := log_one_sub_reciprocal_lower r hr
  have hlogmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hdepth : 2 * (d : ℝ) / r ≤ Real.log S / 4 := by
    apply (div_le_div_iff₀ hrpos (by norm_num : (0 : ℝ) < 4)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hKr hlogS]
  rw [Real.rpow_def_of_pos hSpos]
  apply (Real.le_log_iff_exp_le (pow_pos hα d)).mp
  rw [Real.log_pow]
  simp only [div_eq_mul_inv] at hlogmul hdepth ⊢
  nlinarith



theorem descent_density_exp_bound
    (δ : ℕ → ℝ) (d : ℕ) (r K S c m : ℝ)
    (hr : 2 ≤ r) (hKr : 8 * K ≤ r) (hS : 1 ≤ S)
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hd : (d : ℝ) ≤ K * Real.log S)
    (hδd : δ d = 0) (hδ : ∀ j ≤ d, 0 ≤ δ j)
    (hstep : ∀ j < d, δ j ≤ Real.exp (-c * m) +
      Real.exp (2 * S ^ (1 / 4 : ℝ)) * (δ (j + 1)) ^ (1 - 1 / r)) :
    δ 0 ≤ (d : ℝ) * Real.exp
      (2 * r * S ^ (1 / 4 : ℝ) - c * m * S ^ (-(1 / 4 : ℝ))) := by
  have hrpos : 0 < r := by linarith
  have hS0 : 0 ≤ S := le_trans zero_le_one hS
  have hα0 : 0 < 1 - 1 / r := by
    have : 1 / r < (1 : ℝ) := (div_lt_one hrpos).mpr (by linarith)
    linarith
  have hα1 : 1 - 1 / r < 1 := by
    have : 0 < 1 / r := div_pos zero_lt_one hrpos
    linarith
  have hrec := descent_recurrence_exp_bound δ d (2 * S ^ (1 / 4 : ℝ)) (c * m)
    (1 - 1 / r) (by positivity) (mul_nonneg hc hm) hα0 hα1 hδd hδ
    (by simpa only [neg_mul] using hstep)
  have hid : 2 * S ^ (1 / 4 : ℝ) / (1 - (1 - 1 / r)) =
      2 * r * S ^ (1 / 4 : ℝ) := by
    field_simp
    ring
  rw [hid] at hrec
  apply hrec.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  apply Real.exp_le_exp.mpr
  have hpow := descent_power_lower r K S d hr hKr hS hd
  nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hc hm)]

end Problem337

end OAI



namespace OAI
noncomputable section
open Filter
open scoped Topology

namespace Problem337.DescentDecay


theorem eventually_exponent_bound (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c) :
    ∀ᶠ S : ℝ in atTop,
      A * S ^ (1 / 4 : ℝ) - c * S ^ (3 / 4 : ℝ) / Real.log S ≤
        -(S ^ (1 / 4 : ℝ)) := by
  have hA1 : 0 < A + 1 := by linarith
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (div_pos hc hA1)
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with S hsmall hS
  have hS0 : 0 < S := lt_trans zero_lt_one hS
  have hlog : 0 < Real.log S := Real.log_pos hS
  rw [Real.norm_of_nonneg hlog.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hS0.le _)] at hsmall
  have hprod : (A + 1) * Real.log S ≤ c * S ^ (1 / 2 : ℝ) := by
    calc
      (A + 1) * Real.log S ≤
          (A + 1) * (c / (A + 1) * S ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsmall hA1.le
      _ = c * S ^ (1 / 2 : ℝ) := by field_simp
  have hp : S ^ (1 / 2 : ℝ) * S ^ (1 / 4 : ℝ) = S ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hS0]
    norm_num
  have hscaled : (A + 1) * S ^ (1 / 4 : ℝ) ≤
      c * S ^ (3 / 4 : ℝ) / Real.log S := by
    apply (le_div_iff₀ hlog).mpr
    calc
      (A + 1) * S ^ (1 / 4 : ℝ) * Real.log S =
          ((A + 1) * Real.log S) * S ^ (1 / 4 : ℝ) := by ring
      _ ≤ (c * S ^ (1 / 2 : ℝ)) * S ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hS0.le _)
      _ = c * S ^ (3 / 4 : ℝ) := by rw [mul_assoc, hp]
  nlinarith


theorem tendsto_density_envelope_zero (A c K : ℝ)
    (hA : 0 ≤ A) (hc : 0 < c) (hK : 0 ≤ K) :
    Tendsto (fun S : ℝ => K * Real.log S *
      Real.exp (A * S ^ (1 / 4 : ℝ) - c * S ^ (3 / 4 : ℝ) / Real.log S))
      atTop (𝓝 0) := by
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hmajor : Tendsto (fun S : ℝ => K *
      (S ^ (1 / 4 : ℝ) * Real.exp (-(S ^ (1 / 4 : ℝ))))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))
    simpa using h.const_mul K
  apply squeeze_zero' _ _ hmajor
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with S hS
    exact mul_nonneg (mul_nonneg hK (Real.log_nonneg hS)) (Real.exp_pos _).le
  · filter_upwards [hsmall, eventually_exponent_bound A c hA hc,
      eventually_gt_atTop (1 : ℝ)] with S hsmall hexp hS
    have hS0 : 0 ≤ S := by linarith
    have hlog : 0 ≤ Real.log S := Real.log_nonneg hS.le
    rw [Real.norm_of_nonneg hlog,
      Real.norm_of_nonneg (Real.rpow_nonneg hS0 _), one_mul] at hsmall
    calc
      K * Real.log S * Real.exp
          (A * S ^ (1 / 4 : ℝ) - c * S ^ (3 / 4 : ℝ) / Real.log S) ≤
          K * S ^ (1 / 4 : ℝ) * Real.exp (-(S ^ (1 / 4 : ℝ))) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hsmall hK) (Real.exp_le_exp.mpr hexp)
          (Real.exp_pos _).le (mul_nonneg hK (Real.rpow_nonneg hS0 _))
      _ = K * (S ^ (1 / 4 : ℝ) * Real.exp (-(S ^ (1 / 4 : ℝ)))) := by ring


theorem eventually_density_envelope_le_eighth (c K r : ℝ)
    (hc : 0 < c) (hK : 0 ≤ K) (hr : 0 ≤ r) :
    ∀ᶠ S : ℝ in atTop,
      K * Real.log S * Real.exp
        (2 * r * S ^ (1 / 4 : ℝ) - (c / 2) * S ^ (3 / 4 : ℝ) / Real.log S) ≤
          1 / 8 := by
  have h := (tendsto_density_envelope_zero (2 * r) (c / 2) K
    (by positivity) (by positivity) hK).eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 8)
  exact h.mono fun _ hS => hS.le


theorem eventually_descent_bound_le_eighth (c K r : ℝ)
    (hc : 0 < c) (hK : 0 ≤ K) (hr : 0 ≤ r) :
    ∀ᶠ S : ℝ in atTop, ∀ m d : ℝ,
      S / (2 * Real.log S) ≤ m → 0 ≤ d → d ≤ K * Real.log S →
      d * Real.exp (2 * r * S ^ (1 / 4 : ℝ) - c * m * S ^ (-1 / 4 : ℝ)) ≤
        1 / 8 := by
  filter_upwards [eventually_density_envelope_le_eighth c K r hc hK hr,
    eventually_gt_atTop (1 : ℝ)] with S hbound hS
  intro m d hm hd hdK
  have hS0 : 0 < S := by linarith
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hpower : S * S ^ (-1 / 4 : ℝ) = S ^ (3 / 4 : ℝ) := by
    calc
      S * S ^ (-1 / 4 : ℝ) = S ^ (1 : ℝ) * S ^ (-1 / 4 : ℝ) := by
        rw [Real.rpow_one]
      _ = S ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hS0]; norm_num
  have hm' : (c / 2) * S ^ (3 / 4 : ℝ) / Real.log S ≤
      c * m * S ^ (-1 / 4 : ℝ) := by
    calc
      (c / 2) * S ^ (3 / 4 : ℝ) / Real.log S =
          c * (S / (2 * Real.log S)) * S ^ (-1 / 4 : ℝ) := by
        rw [← hpower]
        ring
      _ ≤ c * m * S ^ (-1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hc.le)
          (Real.rpow_nonneg hS0.le _)
  apply le_trans _ hbound
  exact mul_le_mul hdK (Real.exp_le_exp.mpr (by linarith))
    (Real.exp_pos _).le (mul_nonneg hK hlog.le)

end Problem337.DescentDecay

end

end OAI



namespace OAI
open scoped BigOperators

namespace Problem337



theorem sum_le_card_rpow_mul_moment
    {ι : Type*} (H : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hr : 1 < r) (hf : ∀ i ∈ H, 0 ≤ f i) :
    (∑ i ∈ H, f i) ≤
      (H.card : ℝ) ^ (1 - 1 / r) * (∑ i ∈ H, f i ^ r) ^ (1 / r) := by
  have hpq := Real.HolderConjugate.conjExponent hr
  have hq : 1 / Real.conjExponent r = 1 - 1 / r := by
    have h := hpq.inv_add_inv_eq_one
    simp only [one_div] at *
    linarith
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg H hpq.symm
    (f := fun _ => (1 : ℝ)) (g := f) (by intro i hi; norm_num) hf
  simpa only [one_mul, Real.one_rpow, Finset.sum_const, nsmul_eq_mul,
    mul_one, hq] using h


theorem normalized_moment_factor
    (x Y E r : ℝ) (hx : 0 ≤ x) (hY : 0 < Y) :
    x ^ (1 - 1 / r) * (Y * Real.exp E) ^ (1 / r) =
      Y * Real.exp (E / r) * (x / Y) ^ (1 - 1 / r) := by
  rw [Real.mul_rpow hY.le (Real.exp_pos E).le, ← Real.exp_mul]
  rw [Real.div_rpow hx hY.le]
  have hpow : Y ^ (1 / r) = Y / Y ^ (1 - 1 / r) := by
    have he : 1 / r = 1 - (1 - 1 / r) := by ring
    conv_lhs => rw [he]
    rw [Real.rpow_sub hY, Real.rpow_one]
  rw [hpow]
  rw [div_eq_mul_inv E r]
  ring_nf



theorem descent_holder_bound
    {ι : Type*} (I H : Finset ι) (f : ι → ℝ) (Y E r : ℝ)
    (hHI : H ⊆ I) (hf : ∀ i ∈ I, 0 ≤ f i) (hY : 0 < Y) (hr : 1 < r)
    (hmoment : (∑ i ∈ I, f i ^ r) ≤ Y * Real.exp E) :
    (∑ i ∈ H, f i) ≤
      Y * Real.exp (E / r) * ((H.card : ℝ) / Y) ^ (1 - 1 / r) := by
  have hfH : ∀ i ∈ H, 0 ≤ f i := fun i hi => hf i (hHI hi)
  have hsum0 : 0 ≤ ∑ i ∈ H, f i ^ r :=
    Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (hfH i hi) r)
  have hsum : (∑ i ∈ H, f i ^ r) ≤ Y * Real.exp E := by
    apply le_trans _ hmoment
    exact Finset.sum_le_sum_of_subset_of_nonneg hHI
      (fun i hi _ => Real.rpow_nonneg (hf i hi) r)
  calc
    (∑ i ∈ H, f i) ≤
        (H.card : ℝ) ^ (1 - 1 / r) * (∑ i ∈ H, f i ^ r) ^ (1 / r) :=
      sum_le_card_rpow_mul_moment H f r hr hfH
    _ ≤ (H.card : ℝ) ^ (1 - 1 / r) * (Y * Real.exp E) ^ (1 / r) := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.rpow_le_rpow hsum0 hsum (by positivity)
      · exact Real.rpow_nonneg (by positivity) _
    _ = Y * Real.exp (E / r) * ((H.card : ℝ) / Y) ^ (1 - 1 / r) :=
      normalized_moment_factor _ Y E r (by positivity) hY



theorem indexed_descent_holder_bound
    {ι κ : Type*} (J : Finset ι) (I H : Finset κ) (f : ι → κ → ℝ)
    (Y E r : ℝ) (hHI : H ⊆ I) (hY : 0 < Y) (hr : 1 < r)
    (hf : ∀ j ∈ J, ∀ i ∈ I, 0 ≤ f j i)
    (hmoment : ∀ j ∈ J, (∑ i ∈ I, f j i ^ r) ≤ Y * Real.exp E) :
    (∑ j ∈ J, ∑ i ∈ H, f j i) ≤
      (J.card : ℝ) * (Y * Real.exp (E / r) *
        ((H.card : ℝ) / Y) ^ (1 - 1 / r)) := by
  calc
    (∑ j ∈ J, ∑ i ∈ H, f j i) ≤
        ∑ _j ∈ J, Y * Real.exp (E / r) * ((H.card : ℝ) / Y) ^ (1 - 1 / r) := by
      apply Finset.sum_le_sum
      intro j hj
      exact descent_holder_bound I H (f j) Y E r hHI (hf j hj) hY hr (hmoment j hj)
    _ = _ := by simp



theorem normalized_predecessor_bound
    (a B T X Y ρ ε E r J : ℝ) (hX : 0 < X) (hρ : 0 < ρ) (hJ : 0 < J)
    (hY : Y = ρ * X)
    (hpair : a ≤ X * ε + B + (2 / (ρ * J)) * T)
    (hsum : T ≤ J * (Y * Real.exp (E / r) * (B / Y) ^ (1 - 1 / r))) :
    a / X ≤ ε + ρ * (B / Y) + 2 * Real.exp (E / r) * (B / Y) ^ (1 - 1 / r) := by
  have hρJ : 0 ≤ 2 / (ρ * J) := by positivity
  have hbound : a ≤ X * ε + B + (2 / (ρ * J)) *
      (J * (Y * Real.exp (E / r) * (B / Y) ^ (1 - 1 / r))) := by
    apply hpair.trans
    exact add_le_add_right (mul_le_mul_of_nonneg_left hsum hρJ) (X * ε + B)
  apply (div_le_iff₀ hX).mpr
  apply le_trans hbound
  subst Y
  have hX0 := ne_of_gt hX
  have hρ0 := ne_of_gt hρ
  have hJ0 := ne_of_gt hJ
  apply le_of_eq
  field_simp



theorem absorb_inherited_proportion
    (δ ε ρ E r : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hρ1 : ρ ≤ 1) (hr : 1 < r) :
    ε + ρ * δ + 2 * Real.exp (E / r) * δ ^ (1 - 1 / r) ≤
      ε + (1 + 2 * Real.exp (E / r)) * δ ^ (1 - 1 / r) := by
  have hβ : 0 ≤ 1 / r := by positivity
  have hδ : δ ≤ δ ^ (1 - 1 / r) :=
    Real.self_le_rpow_of_le_one hδ0 hδ1 (by linarith)
  have hρδ : ρ * δ ≤ δ := by nlinarith
  nlinarith



theorem descent_coefficient_bound
    (E r : ℝ) (hE : 2 ≤ E) (hr : 1 ≤ r) :
    1 + 2 * Real.exp (E / r) ≤ Real.exp (2 * E) := by
  have hE0 : 0 ≤ E := by linarith
  have hsmall : Real.exp (E / r) ≤ Real.exp E :=
    Real.exp_le_exp.mpr (div_le_self hE0 hr)
  have hlarge : 3 ≤ Real.exp E := by
    have h := Real.add_one_le_exp E
    linarith
  have hproduct : 0 ≤ (Real.exp E - 3) * (Real.exp E + 1) :=
    mul_nonneg (by linarith) (by positivity)
  rw [show 2 * E = E + E by ring, Real.exp_add]
  nlinarith



theorem descent_recurrence_of_pair_and_moment
    (a B T X Y ρ ε E r J : ℝ) (hX : 0 < X) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hJ : 0 < J) (hY : Y = ρ * X)
    (hB0 : 0 ≤ B) (hBY : B ≤ Y) (hE : 2 ≤ E) (hr : 1 < r)
    (hpair : a ≤ X * ε + B + (2 / (ρ * J)) * T)
    (hsum : T ≤ J * (Y * Real.exp (E / r) * (B / Y) ^ (1 - 1 / r))) :
    a / X ≤ ε + Real.exp (2 * E) * (B / Y) ^ (1 - 1 / r) := by
  have hY0 : 0 < Y := by rw [hY]; positivity
  have hδ0 : 0 ≤ B / Y := div_nonneg hB0 hY0.le
  have hδ1 : B / Y ≤ 1 := (div_le_one hY0).mpr hBY
  calc
    a / X ≤ ε + ρ * (B / Y) +
        2 * Real.exp (E / r) * (B / Y) ^ (1 - 1 / r) :=
      normalized_predecessor_bound a B T X Y ρ ε E r J hX hρ hJ hY hpair hsum
    _ ≤ ε + (1 + 2 * Real.exp (E / r)) * (B / Y) ^ (1 - 1 / r) :=
      absorb_inherited_proportion (B / Y) ε ρ E r hδ0 hδ1 hρ1 hr
    _ ≤ ε + Real.exp (2 * E) * (B / Y) ^ (1 - 1 / r) := by
      gcongr
      exact descent_coefficient_bound E r hE hr.le

end Problem337

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337



theorem indexed_predecessor_count
    {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (U : Finset α) (H : Finset β) (I : Finset ι)
    (r : ι → α → β) (w : ι → β → ℝ) (L : ℝ) (hL : 0 < L)
    (hleft : ∀ u ∈ U, L ≤ ((I.filter (fun i => r i u ∈ H)).card : ℝ))
    (hright : ∀ i ∈ I, ∀ h ∈ H,
      ((U.filter (fun u => r i u = h)).card : ℝ) ≤ w i h) :
    (U.card : ℝ) ≤ (∑ i ∈ I, ∑ h ∈ H, w i h) / L := by
  classical
  have hswap : (∑ u ∈ U, (I.filter (fun i => r i u ∈ H)).card) =
      ∑ i ∈ I, (U.filter (fun u => r i u ∈ H)).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  apply (le_div_iff₀ hL).2
  calc
    (U.card : ℝ) * L = ∑ _u ∈ U, L := by simp
    _ ≤ ∑ u ∈ U, ((I.filter (fun i => r i u ∈ H)).card : ℝ) :=
      Finset.sum_le_sum hleft
    _ = ∑ i ∈ I, ((U.filter (fun u => r i u ∈ H)).card : ℝ) := by
      exact_mod_cast hswap
    _ = ∑ i ∈ I, ∑ h ∈ H, ((U.filter (fun u => r i u = h)).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter U H (r i)).symm
    _ ≤ ∑ i ∈ I, ∑ h ∈ H, w i h := by
      exact Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (hright i hi))


theorem indexed_predecessor_count_with_exceptions
    {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (S E B U : Finset α) (H : Finset β) (I : Finset ι)
    (r : ι → α → β) (w : ι → β → ℝ) (L : ℝ) (hL : 0 < L)
    (hcover : S ⊆ E ∪ B ∪ U)
    (hleft : ∀ u ∈ U, L ≤ ((I.filter (fun i => r i u ∈ H)).card : ℝ))
    (hright : ∀ i ∈ I, ∀ h ∈ H,
      ((U.filter (fun u => r i u = h)).card : ℝ) ≤ w i h) :
    (S.card : ℝ) ≤ (E.card : ℝ) + (B.card : ℝ) +
      (∑ i ∈ I, ∑ h ∈ H, w i h) / L := by
  have hcard : S.card ≤ E.card + B.card + U.card := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (E ∪ B) U
    have h3 := Finset.card_union_le E B
    omega
  have hcardR : (S.card : ℝ) ≤ (E.card : ℝ) + (B.card : ℝ) + (U.card : ℝ) := by
    exact_mod_cast hcard
  have hU := indexed_predecessor_count U H I r w L hL hleft hright
  linarith




theorem descent_bad_predecessor_count
    {ι : Type*} [DecidableEq ι]
    (H Hnext E : Finset ℕ) (I : Finset ι) (Y : ℝ) (ρ : ℝ)
    (r : ι → ℕ → ℕ) (w : ι → ℕ → ℝ)
    (hρ : 0 < ρ) (hI : I.Nonempty)
    (hinherit : ∀ u ∈ H, (u : ℝ) ≤ Y → u ∈ Hnext)
    (hleft : ∀ u ∈ H, u ∉ E → Y < (u : ℝ) →
      ρ * (I.card : ℝ) / 2 ≤ ((I.filter (fun i => r i u ∈ Hnext)).card : ℝ))
    (hright : ∀ i ∈ I, ∀ h ∈ Hnext,
      ((H.filter (fun u => r i u = h)).card : ℝ) ≤ w i h) :
    (H.card : ℝ) ≤ (E.card : ℝ) + (Hnext.card : ℝ) +
      (2 / (ρ * (I.card : ℝ))) * (∑ i ∈ I, ∑ h ∈ Hnext, w i h) := by
  classical
  let U := H.filter (fun u => u ∉ E ∧ Y < (u : ℝ))
  have hIpos : (0 : ℝ) < (I.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hI
  have hL : 0 < ρ * (I.card : ℝ) / 2 := by positivity
  have hcover : H ⊆ E ∪ Hnext ∪ U := by
    intro u hu
    by_cases huE : u ∈ E
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ huE)
    · by_cases huY : (u : ℝ) ≤ Y
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hinherit u hu huY))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, huE, lt_of_not_ge huY⟩)
  have h := indexed_predecessor_count_with_exceptions H E Hnext U Hnext I r w
    (ρ * (I.card : ℝ) / 2) hL hcover
    (fun u hu => by
      obtain ⟨huH, huE, huY⟩ := Finset.mem_filter.mp hu
      exact hleft u huH huE huY)
    (fun i hi h hh => by
      have hsub : U.filter (fun u => r i u = h) ⊆ H.filter (fun u => r i u = h) := by
        intro u hu
        obtain ⟨huU, hur⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huU).1, hur⟩
      have hcard : ((U.filter (fun u => r i u = h)).card : ℝ) ≤
          ((H.filter (fun u => r i u = h)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hcard.trans (hright i hi h hh))
  convert h using 1; ring



theorem predecessor_fiber_le_divisors
    (H : Finset ℕ) (X : ℝ) (N h : ℕ) (r : ℕ → ℕ)
    (hN : 0 < N) (hX : ∀ u ∈ H, (u : ℝ) ≤ X)
    (hdiv : ∀ u ∈ H, u ∣ N + r u) :
    (H.filter (fun u => r u = h)).card ≤
      ((N + h).divisors.filter (fun u : ℕ => (u : ℝ) ≤ X)).card := by
  apply Finset.card_le_card
  intro u hu
  obtain ⟨huH, hur⟩ := Finset.mem_filter.mp hu
  apply Finset.mem_filter.mpr
  constructor
  · apply Nat.mem_divisors.mpr
    constructor
    · simpa only [hur] using hdiv u huH
    · omega
  · exact hX u huH


theorem descent_bad_predecessor_divisor_count
    {ι : Type*} [DecidableEq ι]
    (H Hnext E : Finset ℕ) (I : Finset ι) (X Y ρ : ℝ)
    (r : ι → ℕ → ℕ) (N : ι → ℕ)
    (hρ : 0 < ρ) (hI : I.Nonempty)
    (hX : ∀ u ∈ H, (u : ℝ) ≤ X)
    (hN : ∀ i ∈ I, 0 < N i)
    (hdiv : ∀ i ∈ I, ∀ u ∈ H, u ∣ N i + r i u)
    (hinherit : ∀ u ∈ H, (u : ℝ) ≤ Y → u ∈ Hnext)
    (hleft : ∀ u ∈ H, u ∉ E → Y < (u : ℝ) →
      ρ * (I.card : ℝ) / 2 ≤ ((I.filter (fun i => r i u ∈ Hnext)).card : ℝ)) :
    (H.card : ℝ) ≤ (E.card : ℝ) + (Hnext.card : ℝ) +
      (2 / (ρ * (I.card : ℝ))) *
        (∑ i ∈ I, ∑ h ∈ Hnext,
          (((N i + h).divisors.filter (fun u : ℕ => (u : ℝ) ≤ X)).card : ℝ)) := by
  apply descent_bad_predecessor_count H Hnext E I Y ρ r _ hρ hI hinherit hleft
  intro i hi h hh
  exact_mod_cast predecessor_fiber_le_divisors H X (N i) h (r i)
    (hN i hi) hX (hdiv i hi)

end Problem337

end

end OAI



namespace OAI
open scoped BigOperators

namespace Problem337


theorem nat_ceiling_residue (N u : ℕ) (hN : 0 < N) (hu : 0 < u) :
    ∃ z h : ℕ, 0 < z ∧ h < u ∧ N + h = u * z := by
  let z := (N - 1) / u + 1
  let r := (N - 1) % u
  let h := u - (r + 1)
  have hr : r < u := Nat.mod_lt _ hu
  have hdiv : u * ((N - 1) / u) + r = N - 1 := Nat.div_add_mod _ _
  have hh : h + (r + 1) = u := Nat.sub_add_cancel (by omega)
  have hNpred : N - 1 + 1 = N := by omega
  refine ⟨z, h, Nat.succ_pos _, by omega, ?_⟩
  dsimp [z]
  nlinarith


theorem residue_step_identity (M Q u t z h : ℕ)
    (hM : 0 < M) (hQ : 0 < Q) (ht : 0 < t) (hz : 0 < z)
    (htM : t ∣ M) (hres : Q * t + h = u * z) :
    (u : ℚ) / (M * Q : ℕ) =
      (1 : ℚ) / ((M / t) * z : ℕ) +
        (1 : ℚ) / z * ((h : ℚ) / (M * Q : ℕ)) := by
  have hMt : M / t * t = M := Nat.div_mul_cancel htM
  have hMtpos : 0 < M / t := by nlinarith
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
  have htq : (0 : ℚ) < t := by exact_mod_cast ht
  have hzq : (0 : ℚ) < z := by exact_mod_cast hz
  have hMtq : (0 : ℚ) < (M / t : ℕ) := by exact_mod_cast hMtpos
  have heq : ((M / t : ℕ) : ℚ) * t = M := by exact_mod_cast hMt
  have hresq : (Q : ℚ) * t + h = (u : ℚ) * z := by exact_mod_cast hres
  push_cast
  field_simp
  nlinarith


theorem unit_fraction_list_scale {k : ℕ} (n : Fin k → ℕ) (z : ℕ)
    (hn : ∀ i, 0 < n i) (hz : 0 < z) :
    (∀ i, 0 < z * n i) ∧
      (∑ i : Fin k, (1 : ℚ) / (z * n i : ℕ)) =
        (1 : ℚ) / z * (∑ i : Fin k, (1 : ℚ) / (n i : ℚ)) := by
  refine ⟨fun i => Nat.mul_pos hz (hn i), ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  rw [one_div_mul_one_div]



theorem residue_step_list {k : ℕ} (M Q u t z h : ℕ)
    (hM : 0 < M) (hQ : 0 < Q) (ht : 0 < t) (hz : 0 < z)
    (htM : t ∣ M) (hres : Q * t + h = u * z)
    (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (hsum : (∑ i : Fin k, (1 : ℚ) / (n i : ℚ)) = (h : ℚ) / (M * Q : ℕ)) :
    ∃ n' : Fin (k + 1) → ℕ, (∀ i, 0 < n' i) ∧
      (∑ i : Fin (k + 1), (1 : ℚ) / (n' i : ℚ)) = (u : ℚ) / (M * Q : ℕ) := by
  have hMt : M / t * t = M := Nat.div_mul_cancel htM
  have hMtpos : 0 < M / t := by nlinarith
  obtain ⟨hpos, hscale⟩ := unit_fraction_list_scale n z hn hz
  refine ⟨Fin.cons ((M / t) * z) (fun i => z * n i), ?_, ?_⟩
  · intro i
    exact Fin.cases (Nat.mul_pos hMtpos hz) hpos i
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hscale, hsum]
    exact (residue_step_identity M Q u t z h hM hQ ht hz htM hres).symm



theorem unit_fraction_list_change_factor {k : ℕ} (M Q Qnext h : ℕ)
    (hM : 0 < M) (hQ : 0 < Q) (hQnext : 0 < Qnext) (hdiv : Qnext ∣ Q)
    (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (hsum : (∑ i : Fin k, (1 : ℚ) / (n i : ℚ)) =
      (h : ℚ) / (M * Qnext : ℕ)) :
    ∃ n' : Fin k → ℕ, (∀ i, 0 < n' i) ∧
      (∑ i : Fin k, (1 : ℚ) / (n' i : ℚ)) = (h : ℚ) / (M * Q : ℕ) := by
  have hfac : Q / Qnext * Qnext = Q := Nat.div_mul_cancel hdiv
  have hfacpos : 0 < Q / Qnext := by nlinarith
  obtain ⟨hpos, hscale⟩ := unit_fraction_list_scale n (Q / Qnext) hn hfacpos
  refine ⟨fun i => (Q / Qnext) * n i, hpos, ?_⟩
  rw [hscale, hsum]
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hQnextq : (0 : ℚ) < Qnext := by exact_mod_cast hQnext
  have hfacq : (0 : ℚ) < (Q / Qnext : ℕ) := by exact_mod_cast hfacpos
  have heq : ((Q / Qnext : ℕ) : ℚ) * Qnext = Q := by exact_mod_cast hfac
  push_cast
  field_simp
  nlinarith



theorem residue_step_list_change_factor {k : ℕ} (M Q Qnext u t z h : ℕ)
    (hM : 0 < M) (hQ : 0 < Q) (hQnext : 0 < Qnext)
    (ht : 0 < t) (hz : 0 < z) (htM : t ∣ M) (hdiv : Qnext ∣ Q)
    (hres : Q * t + h = u * z)
    (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (hsum : (∑ i : Fin k, (1 : ℚ) / (n i : ℚ)) =
      (h : ℚ) / (M * Qnext : ℕ)) :
    ∃ n' : Fin (k + 1) → ℕ, (∀ i, 0 < n' i) ∧
      (∑ i : Fin (k + 1), (1 : ℚ) / (n' i : ℚ)) = (u : ℚ) / (M * Q : ℕ) := by
  obtain ⟨n', hn', hsum'⟩ :=
    unit_fraction_list_change_factor M Q Qnext h hM hQ hQnext hdiv n hn hsum
  exact residue_step_list M Q u t z h hM hQ ht hz htM hres n' hn' hsum'



theorem unit_fraction_denominators_two_of_sum_lt_one {k : ℕ} (n : Fin k → ℕ)
    (hn : ∀ i, 0 < n i)
    (hsum : (∑ i : Fin k, (1 : ℚ) / (n i : ℚ)) < 1) :
    ∀ i, 2 ≤ n i := by
  intro i
  have hle : (1 : ℚ) / n i ≤ ∑ j : Fin k, (1 : ℚ) / n j :=
    Finset.single_le_sum (f := fun j : Fin k => (1 : ℚ) / n j) (fun j _ => by positivity) (Finset.mem_univ i)
  have hlt : (1 : ℚ) / n i < 1 := lt_of_le_of_lt hle hsum
  by_contra h
  have hni : n i = 1 := by have := hn i; omega
  simp [hni] at hlt

end Problem337

end OAI



namespace OAI
open scoped BigOperators

namespace Problem337.Descent



def UnitListAtMost (x : ℚ) (B : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ B ∧ ∃ n : Fin k → ℕ,
    (∀ i, 0 < n i) ∧ (∑ i : Fin k, (1 : ℚ) / (n i : ℚ)) = x

theorem UnitListAtMost.mono {x : ℚ} {B C : ℕ}
    (h : UnitListAtMost x B) (hBC : B ≤ C) : UnitListAtMost x C := by
  obtain ⟨k, hk, n, hn, hsum⟩ := h
  exact ⟨k, hk.trans hBC, n, hn, hsum⟩

theorem unitListAtMost_zero (B : ℕ) : UnitListAtMost 0 B := by
  refine ⟨0, Nat.zero_le _, Fin.elim0, ?_, ?_⟩
  · intro i; exact Fin.elim0 i
  · simp

theorem UnitListAtMost.change_factor {B M Q Qnext h : ℕ}
    (H : UnitListAtMost ((h : ℚ) / (M * Qnext : ℕ)) B)
    (hM : 0 < M) (hQ : 0 < Q) (hQnext : 0 < Qnext) (hdiv : Qnext ∣ Q) :
    UnitListAtMost ((h : ℚ) / (M * Q : ℕ)) B := by
  obtain ⟨k, hk, n, hn, hsum⟩ := H
  obtain ⟨n', hn', hsum'⟩ := unit_fraction_list_change_factor
    M Q Qnext h hM hQ hQnext hdiv n hn hsum
  exact ⟨k, hk, n', hn', hsum'⟩

theorem UnitListAtMost.residue_step {B M Q Qnext u t z h : ℕ}
    (H : UnitListAtMost ((h : ℚ) / (M * Qnext : ℕ)) B)
    (hM : 0 < M) (hQ : 0 < Q) (hQnext : 0 < Qnext)
    (ht : 0 < t) (hz : 0 < z) (htM : t ∣ M) (hdiv : Qnext ∣ Q)
    (hres : Q * t + h = u * z) :
    UnitListAtMost ((u : ℚ) / (M * Q : ℕ)) (B + 1) := by
  obtain ⟨k, hk, n, hn, hsum⟩ := H
  obtain ⟨n', hn', hsum'⟩ := residue_step_list_change_factor
    M Q Qnext u t z h hM hQ hQnext ht hz htM hdiv hres n hn hsum
  exact ⟨k + 1, Nat.add_le_add_right hk 1, n', hn', hsum'⟩




theorem backward_good_set_expansions
    (M d B : ℕ) (Q : ℕ → ℕ) (G : ℕ → Set ℕ)
    (hM : 0 < M) (hQ : ∀ j, j ≤ d → 0 < Q j)
    (hdiv : ∀ j, j < d → Q (j + 1) ∣ Q j)
    (hterminal : ∀ u ∈ G d,
      UnitListAtMost ((u : ℚ) / (M * Q d : ℕ)) B)
    (hstep : ∀ j, j < d → ∀ u ∈ G j,
      u ∈ G (j + 1) ∨ ∃ t z h : ℕ,
        0 < t ∧ t ∣ M ∧ 0 < z ∧ Q j * t + h = u * z ∧
          (h = 0 ∨ h ∈ G (j + 1))) :
    ∀ j, j ≤ d → ∀ u ∈ G j,
      UnitListAtMost ((u : ℚ) / (M * Q j : ℕ)) (B + (d - j)) := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
      intro u hu
      simpa using hterminal u hu
  | of_succ j hj ih =>
      intro u hu
      have hQj := hQ j (by omega)
      have hQnext := hQ (j + 1) (by omega)
      rcases hstep j hj u hu with hu' | ⟨t, z, h, ht, htM, hz, hres, hh⟩
      · exact ((ih u hu').change_factor hM hQj hQnext (hdiv j hj)).mono (by omega)
      · have H : UnitListAtMost ((h : ℚ) / (M * Q (j + 1) : ℕ))
            (B + (d - (j + 1))) := by
          rcases hh with rfl | hh
          · simpa using unitListAtMost_zero (B + (d - (j + 1)))
          · exact ih h hh
        exact (H.residue_step hM hQj hQnext ht hz htM (hdiv j hj) hres).mono (by omega)



theorem UnitListAtMost.denominators_two {x : ℚ} {B : ℕ}
    (H : UnitListAtMost x B) (hx : x < 1) :
    ∃ k : ℕ, k ≤ B ∧ ∃ n : Fin k → ℕ,
      (∀ i, 2 ≤ n i) ∧ (∑ i : Fin k, (1 : ℚ) / (n i : ℚ)) = x := by
  obtain ⟨k, hk, n, hn, hsum⟩ := H
  exact ⟨k, hk, n, unit_fraction_denominators_two_of_sum_lt_one n hn (hsum ▸ hx), hsum⟩

end Problem337.Descent

end OAI



namespace OAI
noncomputable section

namespace Problem337



private def goodNumeratorAux
    (X : ℕ → ℝ) (I : ℕ → Finset ℕ) (res : ℕ → ℕ → ℕ → ℕ) :
    ℕ → ℕ → Finset ℕ
  | 0, j => Finset.Icc 1 ⌊X j⌋₊
  | n + 1, j => by
      classical
      exact (Finset.Icc 1 ⌊X j⌋₊).filter (fun u =>
        u ∈ goodNumeratorAux X I res n (j + 1) ∨
        ∃ i ∈ I j, res j i u = 0 ∨ res j i u ∈ goodNumeratorAux X I res n (j + 1))

private theorem goodNumeratorAux_subset
    (X : ℕ → ℝ) (I : ℕ → Finset ℕ) (res : ℕ → ℕ → ℕ → ℕ) (n j : ℕ) :
    goodNumeratorAux X I res n j ⊆ Finset.Icc 1 ⌊X j⌋₊ := by
  cases n with
  | zero => exact Finset.Subset.refl _
  | succ n => exact Finset.filter_subset _ _



theorem exists_good_numerator_sets
    (d : ℕ) (X : ℕ → ℝ) (I : ℕ → Finset ℕ) (res : ℕ → ℕ → ℕ → ℕ) :
    ∃ G : ℕ → Finset ℕ,
      (∀ j ≤ d, G j ⊆ Finset.Icc 1 ⌊X j⌋₊) ∧
      G d = Finset.Icc 1 ⌊X d⌋₊ ∧
      (∀ j < d, ∀ u : ℕ, u ∈ G j ↔
        u ∈ Finset.Icc 1 ⌊X j⌋₊ ∧
        (u ∈ G (j + 1) ∨ ∃ i ∈ I j, res j i u = 0 ∨ res j i u ∈ G (j + 1))) := by
  classical
  let G : ℕ → Finset ℕ := fun j => goodNumeratorAux X I res (d - j) j
  refine ⟨G, fun j _ => goodNumeratorAux_subset X I res (d - j) j, ?_, ?_⟩
  · simp [G, goodNumeratorAux]
  · intro j hj u
    have hsub : d - j = (d - (j + 1)) + 1 := by omega
    change u ∈ goodNumeratorAux X I res (d - j) j ↔ _
    rw [hsub]
    simp only [goodNumeratorAux, Finset.mem_filter]
    rfl

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337



theorem descent_bad_predecessor_divisor_count_loss
    {ι : Type*} [DecidableEq ι]
    (H Hnext E : Finset ℕ) (I : Finset ι) (X Y ρ P : ℝ)
    (res : ι → ℕ → ℕ) (N : ι → ℕ)
    (hρ : 0 < ρ) (hP : 0 < P) (hI : I.Nonempty)
    (hX : ∀ u ∈ H, (u : ℝ) ≤ X)
    (hN : ∀ i ∈ I, 0 < N i)
    (hdiv : ∀ i ∈ I, ∀ u ∈ H, u ∣ N i + res i u)
    (hinherit : ∀ u ∈ H, (u : ℝ) ≤ Y → u ∈ Hnext)
    (hleft : ∀ u ∈ H, u ∉ E → Y < (u : ℝ) →
      ρ * (I.card : ℝ) / P ≤ ((I.filter (fun i => res i u ∈ Hnext)).card : ℝ)) :
    (H.card : ℝ) ≤ (E.card : ℝ) + (Hnext.card : ℝ) +
      (P / (ρ * (I.card : ℝ))) *
        (∑ i ∈ I, ∑ h ∈ Hnext,
          (((N i + h).divisors.filter (fun u : ℕ => (u : ℝ) ≤ X)).card : ℝ)) := by
  have hJ : (0 : ℝ) < I.card := by exact_mod_cast Finset.card_pos.mpr hI
  have h := descent_bad_predecessor_divisor_count H Hnext E I X Y (2 * ρ / P)
    res N (by positivity) hI hX hN hdiv hinherit (by
      intro u hu huE huY
      convert hleft u hu huE huY using 1
      ring)
  have hfac : 2 / ((2 * ρ / P) * (I.card : ℝ)) = P / (ρ * (I.card : ℝ)) := by
    field_simp
  simpa only [hfac] using h



theorem descent_recurrence_of_pair_and_moment_loss
    (a B T X Y ρ ε E r J P : ℝ) (hX : 0 < X) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hJ : 0 < J) (hP : 0 ≤ P) (hY : Y = ρ * X)
    (hB0 : 0 ≤ B) (hBY : B ≤ Y) (hr : 1 < r)
    (hcoeff : 1 + P * Real.exp (E / r) ≤ Real.exp (2 * E))
    (hpair : a ≤ X * ε + B + (P / (ρ * J)) * T)
    (hsum : T ≤ J * (Y * Real.exp (E / r) * (B / Y) ^ (1 - 1 / r))) :
    a / X ≤ ε + Real.exp (2 * E) * (B / Y) ^ (1 - 1 / r) := by
  have hY0 : 0 < Y := by rw [hY]; positivity
  have hδ0 : 0 ≤ B / Y := div_nonneg hB0 hY0.le
  have hδ1 : B / Y ≤ 1 := (div_le_one hY0).mpr hBY
  have hinv : 0 ≤ 1 / r := by positivity
  have hδ : B / Y ≤ (B / Y) ^ (1 - 1 / r) :=
    Real.self_le_rpow_of_le_one hδ0 hδ1 (by linarith)
  have hρδ : ρ * (B / Y) ≤ B / Y := by nlinarith
  have hpow : 0 ≤ (B / Y) ^ (1 - 1 / r) := Real.rpow_nonneg hδ0 _
  have hbound : a ≤ X * ε + B + (P / (ρ * J)) *
      (J * (Y * Real.exp (E / r) * (B / Y) ^ (1 - 1 / r))) := by
    exact hpair.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity)))
  have hnorm : a / X ≤ ε + ρ * (B / Y) +
      P * Real.exp (E / r) * (B / Y) ^ (1 - 1 / r) := by
    apply (div_le_iff₀ hX).mpr
    apply hbound.trans
    apply le_of_eq
    subst Y
    field_simp
  have hmul := mul_le_mul_of_nonneg_right hcoeff hpow
  nlinarith

end Problem337

end

end OAI









namespace OAI
noncomputable section
open scoped BigOperators
open Filter

namespace Problem337


def densityDivisorCount (X : ℝ) (N : ℕ) : ℝ :=
  ((N.divisors.filter (fun u : ℕ => (u : ℝ) ≤ X)).card : ℝ)




structure DensityBadFamily (S m ρ r c : ℝ) (d : ℕ) where
  cutoff : ℕ → ℝ
  bad : ℕ → Finset ℕ
  exceptional : ℕ → Finset ℕ
  indices : ℕ → Finset ℕ
  residue : ℕ → ℕ → ℕ → ℕ
  shift : ℕ → ℕ → ℕ
  loss : ℝ
  loss_pos : 0 < loss
  loss_bound : 1 + loss * Real.exp (S ^ (1 / 4 : ℝ) / r) ≤ Real.exp (2 * S ^ (1 / 4 : ℝ))
  cutoff_pos : ∀ j ≤ d, 0 < cutoff j
  cutoff_step : ∀ j < d, cutoff (j + 1) = ρ * cutoff j
  bad_bounded : ∀ j ≤ d, bad j ⊆ Finset.Icc 1 ⌊cutoff j⌋₊
  terminal_empty : bad d = ∅
  indices_nonempty : ∀ j < d, (indices j).Nonempty
  shift_pos : ∀ j < d, ∀ i ∈ indices j, 0 < shift j i
  residue_dvd : ∀ j < d, ∀ i ∈ indices j, ∀ u ∈ bad j,
    u ∣ shift j i + residue j i u
  inherited : ∀ j < d, ∀ u ∈ bad j,
    (u : ℝ) ≤ cutoff (j + 1) → u ∈ bad (j + 1)
  many_residues : ∀ j < d, ∀ u ∈ bad j, u ∉ exceptional j →
    cutoff (j + 1) < (u : ℝ) →
    ρ * ((indices j).card : ℝ) / loss ≤
      (((indices j).filter (fun i => residue j i u ∈ bad (j + 1))).card : ℝ)
  exception_bound : ∀ j < d,
    ((exceptional j).card : ℝ) ≤ cutoff j * Real.exp (-c * m)
  moment_bound : ∀ j < d, ∀ i ∈ indices j,
    (∑ h ∈ Finset.Icc 1 ⌊cutoff (j + 1)⌋₊,
      densityDivisorCount (cutoff j) (shift j i + h) ^ r) ≤
        cutoff (j + 1) * Real.exp (S ^ (1 / 4 : ℝ))

private theorem card_le_cutoff {H : Finset ℕ} {X : ℝ}
    (hX : 0 ≤ X) (hH : H ⊆ Finset.Icc 1 ⌊X⌋₊) : (H.card : ℝ) ≤ X := by
  have hcard : H.card ≤ ⌊X⌋₊ := by
    simpa using Finset.card_le_card hH
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hX)



theorem DensityBadFamily.recurrence
    {S m ρ r c : ℝ} {d : ℕ} (F : DensityBadFamily S m ρ r c d)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : 1 < r)
    (j : ℕ) (hj : j < d) :
    ((F.bad j).card : ℝ) / F.cutoff j ≤ Real.exp (-c * m) +
      Real.exp (2 * S ^ (1 / 4 : ℝ)) *
        (((F.bad (j + 1)).card : ℝ) / F.cutoff (j + 1)) ^ (1 - 1 / r) := by
  have hjle : j ≤ d := by omega
  have hjnext : j + 1 ≤ d := by omega
  have hX : 0 < F.cutoff j := F.cutoff_pos j hjle
  have hY : 0 < F.cutoff (j + 1) := F.cutoff_pos (j + 1) hjnext
  have hJ : (0 : ℝ) < (F.indices j).card := by
    exact_mod_cast Finset.card_pos.mpr (F.indices_nonempty j hj)
  have hbounded : ∀ u ∈ F.bad j, (u : ℝ) ≤ F.cutoff j := by
    intro u hu
    have huf : u ≤ ⌊F.cutoff j⌋₊ := (Finset.mem_Icc.mp (F.bad_bounded j hjle hu)).2
    exact (Nat.cast_le.mpr huf).trans (Nat.floor_le hX.le)
  have hpair := descent_bad_predecessor_divisor_count_loss (F.bad j) (F.bad (j + 1))
    (F.exceptional j) (F.indices j) (F.cutoff j) (F.cutoff (j + 1)) ρ F.loss
    (F.residue j) (F.shift j) hρ0 F.loss_pos (F.indices_nonempty j hj) hbounded
    (F.shift_pos j hj) (F.residue_dvd j hj) (F.inherited j hj) (F.many_residues j hj)
  change ((F.bad j).card : ℝ) ≤ ((F.exceptional j).card : ℝ) +
    ((F.bad (j + 1)).card : ℝ) + (F.loss / (ρ * (F.indices j).card)) *
      (∑ i ∈ F.indices j, ∑ h ∈ F.bad (j + 1),
        densityDivisorCount (F.cutoff j) (F.shift j i + h)) at hpair
  have hpair' : ((F.bad j).card : ℝ) ≤ F.cutoff j * Real.exp (-c * m) +
    ((F.bad (j + 1)).card : ℝ) + (F.loss / (ρ * (F.indices j).card)) *
      (∑ i ∈ F.indices j, ∑ h ∈ F.bad (j + 1),
        densityDivisorCount (F.cutoff j) (F.shift j i + h)) := by
    exact hpair.trans (add_le_add (add_le_add (F.exception_bound j hj) le_rfl) le_rfl)
  have hsum := indexed_descent_holder_bound (F.indices j)
    (Finset.Icc 1 ⌊F.cutoff (j + 1)⌋₊) (F.bad (j + 1))
    (fun i h => densityDivisorCount (F.cutoff j) (F.shift j i + h))
    (F.cutoff (j + 1)) (S ^ (1 / 4 : ℝ)) r (F.bad_bounded (j + 1) hjnext)
    hY hr (by intros; exact Nat.cast_nonneg _) (F.moment_bound j hj)
  exact descent_recurrence_of_pair_and_moment_loss _ _ _ _ _ _ _ _ _ _ _ hX hρ0 hρ1 hJ
    F.loss_pos.le (F.cutoff_step j hj) (Nat.cast_nonneg _)
    (card_le_cutoff hY.le (F.bad_bounded (j + 1) hjnext)) hr F.loss_bound hpair' hsum



theorem eventually_density_bad_card_le_eighth
    (c K r : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (hr : 2 ≤ r) (hKr : 8 * K ≤ r) :
    ∀ᶠ S : ℝ in atTop, ∀ (m ρ : ℝ) (d : ℕ) (F : DensityBadFamily S m ρ r c d),
      S / (2 * Real.log S) ≤ m → (d : ℝ) ≤ K * Real.log S →
      0 < ρ → ρ ≤ 1 → ((F.bad 0).card : ℝ) ≤ F.cutoff 0 / 8 := by
  filter_upwards [DescentDecay.eventually_descent_bound_le_eighth c K r hc hK
    (by linarith), eventually_gt_atTop (1 : ℝ)] with S hdecay hS
  intro m ρ d F hm hd hρ0 hρ1
  have hS0 : 0 < S := by linarith
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hm0 : 0 ≤ m := le_trans (by positivity) hm
  let δ : ℕ → ℝ := fun j => ((F.bad j).card : ℝ) / F.cutoff j
  have hδd : δ d = 0 := by simp [δ, F.terminal_empty]
  have hδ0 : ∀ j ≤ d, 0 ≤ δ j := by
    intro j hj
    exact div_nonneg (Nat.cast_nonneg _) (F.cutoff_pos j hj).le
  have hbound := descent_density_exp_bound δ d r K S c m hr hKr hS.le hc.le hm0 hd
    hδd hδ0 (fun j hj => F.recurrence hρ0 hρ1 (by linarith) j hj)
  have hsmall : δ 0 ≤ 1 / 8 := hbound.trans (by
    simpa only [neg_div] using hdecay m d hm (Nat.cast_nonneg d) hd)
  have hX : 0 < F.cutoff 0 := F.cutoff_pos 0 (Nat.zero_le d)
  have hcard := (div_le_iff₀ hX).mp hsmall
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hcard




structure DensityResidueFamily (S m ρ r c : ℝ) (d : ℕ) where
  cutoff : ℕ → ℝ
  exceptional : ℕ → Finset ℕ
  indices : ℕ → Finset ℕ
  residue : ℕ → ℕ → ℕ → ℕ
  denominator : ℕ
  factor : ℕ → ℕ
  divisor : ℕ → ℕ → ℕ
  quotient : ℕ → ℕ → ℕ → ℕ
  baseLength : ℕ
  loss : ℝ
  loss_pos : 0 < loss
  loss_bound : 1 + loss * Real.exp (S ^ (1 / 4 : ℝ) / r) ≤ Real.exp (2 * S ^ (1 / 4 : ℝ))
  cutoff_pos : ∀ j ≤ d, 0 < cutoff j
  cutoff_step : ∀ j < d, cutoff (j + 1) = ρ * cutoff j
  denominator_pos : 0 < denominator
  factor_pos : ∀ j ≤ d, 0 < factor j
  factor_dvd : ∀ j < d, factor (j + 1) ∣ factor j
  indices_nonempty : ∀ j < d, (indices j).Nonempty
  divisor_pos : ∀ j < d, ∀ i ∈ indices j, 0 < divisor j i
  divisor_dvd : ∀ j < d, ∀ i ∈ indices j, divisor j i ∣ denominator
  quotient_pos : ∀ j < d, ∀ i ∈ indices j, ∀ u ∈ Finset.Icc 1 ⌊cutoff j⌋₊,
    0 < quotient j i u
  residue_eq : ∀ j < d, ∀ i ∈ indices j, ∀ u ∈ Finset.Icc 1 ⌊cutoff j⌋₊,
    factor j * divisor j i + residue j i u = u * quotient j i u
  many_small_residues : ∀ j < d, ∀ u ∈ Finset.Icc 1 ⌊cutoff j⌋₊,
    u ∉ exceptional j → cutoff (j + 1) < (u : ℝ) →
    ρ * ((indices j).card : ℝ) / loss ≤
      (((indices j).filter (fun i => (residue j i u : ℝ) ≤ cutoff (j + 1))).card : ℝ)
  exception_bound : ∀ j < d,
    ((exceptional j).card : ℝ) ≤ cutoff j * Real.exp (-c * m)
  moment_bound : ∀ j < d, ∀ i ∈ indices j,
    (∑ h ∈ Finset.Icc 1 ⌊cutoff (j + 1)⌋₊,
      densityDivisorCount (cutoff j) (factor j * divisor j i + h) ^ r) ≤
        cutoff (j + 1) * Real.exp (S ^ (1 / 4 : ℝ))
  terminal_expansions : ∀ u ∈ Finset.Icc 1 ⌊cutoff d⌋₊,
    Descent.UnitListAtMost ((u : ℚ) / (denominator * factor d : ℕ)) baseLength



def DensityResidueFamily.GoodSets
    {S m ρ r c : ℝ} {d : ℕ} (F : DensityResidueFamily S m ρ r c d)
    (G : ℕ → Finset ℕ) : Prop :=
  (∀ j ≤ d, G j ⊆ Finset.Icc 1 ⌊F.cutoff j⌋₊) ∧
  G d = Finset.Icc 1 ⌊F.cutoff d⌋₊ ∧
  (∀ j < d, ∀ u : ℕ, u ∈ G j ↔
    u ∈ Finset.Icc 1 ⌊F.cutoff j⌋₊ ∧
    (u ∈ G (j + 1) ∨ ∃ i ∈ F.indices j,
      F.residue j i u = 0 ∨ F.residue j i u ∈ G (j + 1)))



def DensityResidueFamily.toBadFamily
    {S m ρ r c : ℝ} {d : ℕ} (F : DensityResidueFamily S m ρ r c d)
    (G : ℕ → Finset ℕ) (hG : F.GoodSets G) : DensityBadFamily S m ρ r c d := by
  classical
  let H : ℕ → Finset ℕ := fun j => Finset.Icc 1 ⌊F.cutoff j⌋₊ \ G j
  refine {
    cutoff := F.cutoff
    bad := H
    exceptional := F.exceptional
    indices := F.indices
    residue := F.residue
    shift := fun j i => F.factor j * F.divisor j i
    loss := F.loss
    loss_pos := F.loss_pos
    loss_bound := F.loss_bound
    cutoff_pos := F.cutoff_pos
    cutoff_step := F.cutoff_step
    bad_bounded := fun j _ => Finset.sdiff_subset
    terminal_empty := ?_
    indices_nonempty := F.indices_nonempty
    shift_pos := ?_
    residue_dvd := ?_
    inherited := ?_
    many_residues := ?_
    exception_bound := F.exception_bound
    moment_bound := F.moment_bound }
  · simp [H, hG.2.1]
  · intro j hj i hi
    exact Nat.mul_pos (F.factor_pos j (by omega)) (F.divisor_pos j hj i hi)
  · intro j hj i hi u hu
    exact ⟨F.quotient j i u, F.residue_eq j hj i hi u (Finset.mem_sdiff.mp hu).1⟩
  · intro j hj u hu hlow
    obtain ⟨huI, hunG⟩ := Finset.mem_sdiff.mp hu
    apply Finset.mem_sdiff.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp huI).1, Nat.le_floor hlow⟩
    · intro huG
      exact hunG ((hG.2.2 j hj u).mpr ⟨huI, Or.inl huG⟩)
  · intro j hj u hu huE hhigh
    obtain ⟨huI, hunG⟩ := Finset.mem_sdiff.mp hu
    apply (F.many_small_residues j hj u huI huE hhigh).trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hiI, hiSmall⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨hiI, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · have hne : F.residue j i u ≠ 0 := by
        intro hz
        exact hunG ((hG.2.2 j hj u).mpr ⟨huI, Or.inr ⟨i, hiI, Or.inl hz⟩⟩)
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hiSmall⟩
    · intro hiG
      exact hunG ((hG.2.2 j hj u).mpr ⟨huI, Or.inr ⟨i, hiI, Or.inr hiG⟩⟩)



theorem DensityResidueFamily.good_expansions
    {S m ρ r c : ℝ} {d : ℕ} (F : DensityResidueFamily S m ρ r c d)
    (G : ℕ → Finset ℕ) (hG : F.GoodSets G) :
    ∀ j ≤ d, ∀ u ∈ G j,
      Descent.UnitListAtMost ((u : ℚ) / (F.denominator * F.factor j : ℕ))
        (F.baseLength + (d - j)) := by
  apply Descent.backward_good_set_expansions F.denominator d F.baseLength F.factor
    (fun j => (G j : Set ℕ)) F.denominator_pos F.factor_pos F.factor_dvd
  · intro u hu
    exact F.terminal_expansions u (hG.2.1 ▸ hu)
  · intro j hj u hu
    obtain ⟨huI, huStep⟩ := (hG.2.2 j hj u).mp hu
    rcases huStep with huNext | ⟨i, hi, hres⟩
    · exact Or.inl huNext
    · exact Or.inr ⟨F.divisor j i, F.quotient j i u, F.residue j i u,
        F.divisor_pos j hj i hi, F.divisor_dvd j hj i hi,
        F.quotient_pos j hj i hi u huI, F.residue_eq j hj i hi u huI, hres⟩



theorem eventually_residue_family_dense
    (c K r : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (hr : 2 ≤ r) (hKr : 8 * K ≤ r) :
    ∀ᶠ S : ℝ in atTop, ∀ (m ρ : ℝ) (d : ℕ) (F : DensityResidueFamily S m ρ r c d),
      S / (2 * Real.log S) ≤ m → (d : ℝ) ≤ K * Real.log S →
      0 < ρ → ρ ≤ 1 →
      ∃ G : Finset ℕ, G ⊆ Finset.Icc 1 ⌊F.cutoff 0⌋₊ ∧
        ((Finset.Icc 1 ⌊F.cutoff 0⌋₊ \ G).card : ℝ) ≤ F.cutoff 0 / 8 ∧
        ∀ u ∈ G, Descent.UnitListAtMost
          ((u : ℚ) / (F.denominator * F.factor 0 : ℕ)) (F.baseLength + d) := by
  filter_upwards [eventually_density_bad_card_le_eighth c K r hc hK hr hKr] with S hS
  intro m ρ d F hm hd hρ0 hρ1
  obtain ⟨G, hG⟩ := exists_good_numerator_sets d F.cutoff F.indices F.residue
  have hGood : F.GoodSets G := hG
  refine ⟨G 0, hG.1 0 (Nat.zero_le d), ?_, ?_⟩
  · exact hS m ρ d (F.toBadFamily G hGood) hm hd hρ0 hρ1
  · intro u hu
    simpa using F.good_expansions G hGood 0 (Nat.zero_le d) u hu



theorem Descent.UnitListAtMost.to_density_list_two {x : ℚ} {B : ℕ}
    (H : Descent.UnitListAtMost x B) (hx : x < 1) :
    ∃ l : List ℕ, (∀ n ∈ l, 2 ≤ n) ∧ l.length ≤ B ∧
      (l.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))).sum = x := by
  obtain ⟨k, hk, n, hn, hsum⟩ := H.denominators_two hx
  refine ⟨List.ofFn n, ?_, by simpa using hk, ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hn i
  · simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using hsum




theorem eventually_residue_family_dense_lists
    (c K r : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (hr : 2 ≤ r) (hKr : 8 * K ≤ r) :
    ∀ᶠ S : ℝ in atTop, ∀ (m ρ L : ℝ) (d : ℕ) (F : DensityResidueFamily S m ρ r c d),
      S / (2 * Real.log S) ≤ m → (d : ℝ) ≤ K * Real.log S →
      0 < ρ → ρ ≤ 1 →
      ((F.baseLength + d : ℕ) : ℝ) ≤ L * Real.log S →
      F.cutoff 0 < ((F.denominator * F.factor 0 : ℕ) : ℝ) →
      ∃ G : Finset ℕ,
        ((Finset.Icc 1 ⌊F.cutoff 0⌋₊ \ G).card : ℝ) ≤ F.cutoff 0 / 8 ∧
        ∀ u ∈ G, ∃ ds : List ℕ,
          (∀ n ∈ ds, 2 ≤ n) ∧ (ds.length : ℝ) ≤ L * Real.log S ∧
          (ds.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))).sum =
            (u : ℚ) / (F.denominator * F.factor 0 : ℕ) := by
  filter_upwards [eventually_residue_family_dense c K r hc hK hr hKr] with S hS
  intro m ρ L d F hm hd hρ0 hρ1 hlen hfrac
  obtain ⟨G, hGI, hholes, hG⟩ := hS m ρ d F hm hd hρ0 hρ1
  refine ⟨G, hholes, ?_⟩
  intro u hu
  have huX : (u : ℝ) ≤ F.cutoff 0 :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp (hGI hu)).2).trans
      (Nat.floor_le (F.cutoff_pos 0 (Nat.zero_le d)).le)
  have huD : u < F.denominator * F.factor 0 := by exact_mod_cast huX.trans_lt hfrac
  have hD : (0 : ℚ) < (F.denominator * F.factor 0 : ℕ) := by
    exact_mod_cast Nat.mul_pos F.denominator_pos (F.factor_pos 0 (Nat.zero_le d))
  have huq : (u : ℚ) / (F.denominator * F.factor 0 : ℕ) < 1 :=
    (div_lt_one hD).mpr (by exact_mod_cast huD)
  obtain ⟨ds, hds, hdslen, hdssum⟩ := (hG u hu).to_density_list_two huq
  exact ⟨ds, hds, (Nat.cast_le.mpr hdslen).trans hlen, hdssum⟩

end Problem337

end

end OAI



namespace OAI
noncomputable section
namespace Problem337


theorem greedy_step_data (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hr : b % a ≠ 0) :
    ∃ z c : ℕ, 2 ≤ z ∧ 0 < c ∧ c < a ∧ c < b * z ∧
      (a : ℚ) / b = 1 / (z : ℚ) + (c : ℚ) / (b * z : ℕ) ∧
      (c : ℚ) / (b * z : ℕ) < 1 / (z : ℚ) := by
  let z := b / a + 1
  let c := a - b % a
  have hmod : b % a < a := Nat.mod_lt b ha
  have hquot : 1 ≤ b / a := Nat.one_le_div_iff ha |>.2 (by omega)
  have hz : 2 ≤ z := by dsimp [z]; omega
  have hc : 0 < c := by dsimp [c]; omega
  have hca : c < a := by dsimp [c]; omega
  have hcb : c < b := lt_trans hca hab
  have heq : a * z = b + c := by
    have hd := Nat.mod_add_div b a
    dsimp [z, c]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hcz : c < b * z := by nlinarith
  have hbq : (0 : ℚ) < b := by exact_mod_cast (lt_trans ha hab)
  have hzq : (0 : ℚ) < z := by exact_mod_cast (by omega : 0 < z)
  have heqq : (a : ℚ) * z = b + c := by exact_mod_cast heq
  refine ⟨z, c, hz, hc, hca, hcz, ?_, ?_⟩
  · push_cast
    field_simp
    nlinarith
  · push_cast
    apply (div_lt_div_iff₀ (mul_pos hbq hzq) hzq).2
    have hcbq : (c : ℚ) < b := by exact_mod_cast hcb
    nlinarith


theorem greedy_terminal_data (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (hr : b % a = 0) :
    2 ≤ b / a ∧ (a : ℚ) / b = 1 / (b / a : ℕ) := by
  have hd : a * (b / a) = b := by
    have h := Nat.mod_add_div b a
    omega
  have hq : 2 ≤ b / a := by
    by_contra h
    have : b / a ≤ 1 := by omega
    have : a * (b / a) ≤ a := by nlinarith
    omega
  refine ⟨hq, ?_⟩
  have hbq : (0 : ℚ) < b := by exact_mod_cast (lt_trans ha hab)
  have hqq : (0 : ℚ) < (b / a : ℕ) := by exact_mod_cast (by omega : 0 < b / a)
  have hdq : (a : ℚ) * (b / a : ℕ) = b := by exact_mod_cast hd
  field_simp
  exact hdq


theorem denominators_gt_of_sum_lt {k z : ℕ} (n : Fin k → ℕ)
    (hn : ∀ i, 0 < n i) (hz : 0 < z)
    (hs : (∑ i : Fin k, (1 : ℚ) / (n i : ℚ)) < 1 / (z : ℚ)) :
    ∀ i, z < n i := by
  intro i
  have hterm : (1 : ℚ) / (n i : ℚ) ≤ ∑ j : Fin k, 1 / (n j : ℚ) := by
    exact Finset.single_le_sum (f := fun j : Fin k => (1 : ℚ) / (n j : ℚ)) (fun j _ => by positivity) (Finset.mem_univ i)
  have hi : (0 : ℚ) < n i := by exact_mod_cast hn i
  have hzq : (0 : ℚ) < z := by exact_mod_cast hz
  have hlt := lt_of_le_of_lt hterm hs
  have he := (div_lt_div_iff₀ hi hzq).1 hlt
  exact_mod_cast (by simpa using he : (z : ℚ) < n i)

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337


def PreparedGreedyPrefix (a b : ℕ) (T : ℝ) (N : ℕ) : Prop :=
  ∃ (l : List ℕ) (A C : ℕ),
    l.length ≤ N ∧ (∀ d ∈ l, 2 ≤ d) ∧ A ≤ a ∧ 0 < C ∧
    (l.map (fun d => (1 : ℚ) / (d : ℚ))).sum + (A : ℚ) / (C : ℚ) =
      (a : ℚ) / (b : ℚ) ∧
    (A = 0 ∨ (1 ≤ A ∧ T ≤ (C : ℝ) ∧ (C : ℝ) < T ^ 2))


theorem ordinary_greedy_step_bounded (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    ∃ z c : ℕ, 2 ≤ z ∧ z ≤ b ∧ c < a ∧
      (a : ℚ) / (b : ℚ) = (1 : ℚ) / (z : ℚ) +
        (c : ℚ) / ((b * z : ℕ) : ℚ) ∧
      (c : ℝ) / ((b * z : ℕ) : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 ∧
      (c : ℝ) / ((b * z : ℕ) : ℝ) < 1 / 2 := by
  have hb : 0 < b := lt_trans ha hab
  by_cases hr : b % a = 0
  · obtain ⟨hz, hsplit⟩ := greedy_terminal_data a b ha hab hr
    refine ⟨b / a, 0, hz, Nat.div_le_self b a, ha, ?_, ?_, ?_⟩
    · simpa using hsplit
    · simp only [Nat.cast_zero, zero_div]
      positivity
    · norm_num
  · obtain ⟨z, c, hz, hc, hca, hcbz, hsplit, htail⟩ :=
      greedy_step_data a b ha hab hr
    have hz0 : 0 < z := by omega
    have hbQ : (b : ℚ) ≠ 0 := by positivity
    have hzQ : (z : ℚ) ≠ 0 := by positivity
    have heqQ : (a : ℚ) * z = b + c := by
      push_cast at hsplit
      field_simp at hsplit
      nlinarith
    have heq : a * z = b + c := by exact_mod_cast heqQ
    have hzb : z ≤ b := by
      by_contra h
      have hz' : b + 1 ≤ z := by omega
      have hmul := Nat.mul_le_mul_left a hz'
      have hba : b ≤ a * b := by nlinarith
      nlinarith
    have hbR : (0 : ℝ) < b := by positivity
    have hzR : (0 : ℝ) < z := by positivity
    have hcaR : (c : ℝ) < a := by exact_mod_cast hca
    have habR : (a : ℝ) < b := by exact_mod_cast hab
    have hz2R : (2 : ℝ) ≤ z := by exact_mod_cast hz
    have heqR : (a : ℝ) * z = b + c := by exact_mod_cast heq
    have haR : (0 : ℝ) < a := by positivity
    have hcR : (0 : ℝ) < c := by positivity
    refine ⟨z, c, hz, hzb, hca, hsplit, ?_, ?_⟩
    · push_cast
      rw [div_pow]
      apply (div_le_div_iff₀ (mul_pos hbR hzR) (pow_pos hbR 2)).2
      have hh : (c : ℝ) * b ≤ (a : ℝ) ^ 2 * z := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hh hbR.le]
    · push_cast
      apply (div_lt_iff₀ (mul_pos hbR hzR)).2
      nlinarith


theorem greedy_preparation_of_squaring
    (step : ∀ a b : ℕ, 0 < a → a < b →
      ∃ z c : ℕ, 2 ≤ z ∧ z ≤ b ∧ c < a ∧
        (a : ℚ) / (b : ℚ) = (1 : ℚ) / (z : ℚ) +
          (c : ℚ) / ((b * z : ℕ) : ℚ) ∧
        (c : ℝ) / ((b * z : ℕ) : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2)
    (N : ℕ) :
    ∀ (a b : ℕ) (T u : ℝ), 0 < a → a < b → 1 < T →
      (b : ℝ) < T ^ 2 → 0 ≤ u → (a : ℝ) / (b : ℝ) ≤ u →
      T * u ^ (2 ^ N) ≤ 1 → PreparedGreedyPrefix a b T N := by
  induction N with
  | zero =>
    intro a b T u ha hab hT hbT hu hxu hcap
    have hb : (0 : ℝ) < b := by exact_mod_cast (lt_trans ha hab)
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hmul : (a : ℝ) ≤ u * b := (div_le_iff₀ hb).1 hxu
    have hu0 : 0 < u := by nlinarith
    have hTb : T ≤ (b : ℝ) := by
      simp only [pow_zero, pow_one] at hcap
      nlinarith
    refine ⟨[], a, b, by simp, by simp, le_rfl, by omega, ?_, Or.inr ?_⟩
    · simp
    · exact ⟨ha, hTb, hbT⟩
  | succ N ih =>
    intro a b T u ha hab hT hbT hu hxu hcap
    by_cases hTb : T ≤ (b : ℝ)
    · refine ⟨[], a, b, by simp, by simp, le_rfl, by omega, ?_, Or.inr ?_⟩
      · simp
      · exact ⟨ha, hTb, hbT⟩
    have hb_lt : (b : ℝ) < T := lt_of_not_ge hTb
    obtain ⟨z, c, hz, hzb, hca, hsplit, hsq⟩ := step a b ha hab
    have hb : 0 < b := lt_trans ha hab
    have hz0 : 0 < z := by omega
    have hbz : 0 < b * z := Nat.mul_pos hb hz0
    by_cases hc : c = 0
    · refine ⟨[z], 0, 1, by simp, ?_, by omega, by omega, ?_, Or.inl rfl⟩
      · simpa using hz
      · simpa [hc] using hsplit.symm
    have hc0 : 0 < c := Nat.pos_of_ne_zero hc
    have hcbz : c < b * z := by nlinarith
    have hbzT : ((b * z : ℕ) : ℝ) < T ^ 2 := by
      have hbR : (0 : ℝ) < b := by exact_mod_cast hb
      have hzbR : (z : ℝ) ≤ b := by exact_mod_cast hzb
      push_cast
      nlinarith
    have hxu0 : 0 ≤ (a : ℝ) / (b : ℝ) := by positivity
    have hcu : (c : ℝ) / ((b * z : ℕ) : ℝ) ≤ u ^ 2 := by
      calc
        _ ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := hsq
        _ ≤ u ^ 2 := pow_le_pow_left₀ hxu0 hxu 2
    have hcap' : T * (u ^ 2) ^ (2 ^ N) ≤ 1 := by
      have hex : 2 * 2 ^ N = 2 ^ (N + 1) := by simp [pow_succ, Nat.mul_comm]
      rw [← pow_mul, hex]
      exact hcap
    obtain ⟨l, A, C, hlen, hden, hAa, hC, hsum, halt⟩ :=
      ih c (b * z) T (u ^ 2) hc0 hcbz hT hbzT (sq_nonneg u) hcu hcap'
    refine ⟨z :: l, A, C, ?_, ?_, le_trans hAa (Nat.le_of_lt hca), hC, ?_, halt⟩
    · simp only [List.length_cons]
      omega
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hz
      · exact hden d hd
    · change (1 : ℚ) / (z : ℚ) + (l.map (fun d => (1 : ℚ) / (d : ℚ))).sum +
        (A : ℚ) / (C : ℚ) = (a : ℚ) / (b : ℚ)
      linarith


theorem PreparedGreedyPrefix.prepend {a b z c N : ℕ} {T : ℝ}
    (h : PreparedGreedyPrefix c (b * z) T N) (hz : 2 ≤ z) (hca : c ≤ a)
    (hsplit : (a : ℚ) / (b : ℚ) = (1 : ℚ) / (z : ℚ) +
      (c : ℚ) / ((b * z : ℕ) : ℚ)) : PreparedGreedyPrefix a b T (N + 1) := by
  obtain ⟨l, A, C, hlen, hden, hAc, hC, hsum, halt⟩ := h
  refine ⟨z :: l, A, C, ?_, ?_, le_trans hAc hca, hC, ?_, halt⟩
  · simp only [List.length_cons]
    omega
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hz
    · exact hden d hd
  · change (1 : ℚ) / (z : ℚ) + (l.map (fun d => (1 : ℚ) / (d : ℚ))).sum +
      (A : ℚ) / (C : ℚ) = (a : ℚ) / (b : ℚ)
    linarith



theorem greedy_preparation_power (a b N : ℕ) (T : ℝ)
    (ha : 0 < a) (hab : a < b) (hbT : (b : ℝ) < T)
    (hTcap : T ≤ (2 : ℝ) ^ (2 ^ N)) : PreparedGreedyPrefix a b T (N + 1) := by
  obtain ⟨z, c, hz, hzb, hca, hsplit, hsq, hhalf⟩ := ordinary_greedy_step_bounded a b ha hab
  have hb : 0 < b := lt_trans ha hab
  have hz0 : 0 < z := by omega
  have hbz : 0 < b * z := Nat.mul_pos hb hz0
  have hT : 1 < T := by
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    linarith
  by_cases hc : c = 0
  · refine ⟨[z], 0, 1, by simp, ?_, by omega, by omega, ?_, Or.inl rfl⟩
    · simpa using hz
    · simpa [hc] using hsplit.symm
  have hc0 : 0 < c := Nat.pos_of_ne_zero hc
  have hcbz : c < b * z := by nlinarith
  have hbzT : ((b * z : ℕ) : ℝ) < T ^ 2 := by
    have hbR : (0 : ℝ) < b := by positivity
    have hzbR : (z : ℝ) ≤ b := by exact_mod_cast hzb
    push_cast
    nlinarith
  have hcap : T * (1 / 2 : ℝ) ^ (2 ^ N) ≤ 1 := by
    rw [one_div_pow, mul_one_div]
    exact (div_le_one (by positivity)).2 hTcap
  have step : ∀ a b : ℕ, 0 < a → a < b →
      ∃ z c : ℕ, 2 ≤ z ∧ z ≤ b ∧ c < a ∧
        (a : ℚ) / (b : ℚ) = (1 : ℚ) / (z : ℚ) +
          (c : ℚ) / ((b * z : ℕ) : ℚ) ∧
        (c : ℝ) / ((b * z : ℕ) : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ 2 := by
    intro a b ha hab
    obtain ⟨z, c, hz, hzb, hca, hsplit, hsq, _⟩ := ordinary_greedy_step_bounded a b ha hab
    exact ⟨z, c, hz, hzb, hca, hsplit, hsq⟩
  have hp := greedy_preparation_of_squaring step N c (b * z) T (1 / 2)
    hc0 hcbz hT hbzT (by norm_num) (le_of_lt hhalf) hcap
  exact hp.prepend hz (Nat.le_of_lt hca) hsplit


theorem greedy_preparation (a b N : ℕ) (T : ℝ)
    (ha : 0 < a) (hab : a < b) (hbT : (b : ℝ) < T)
    (hcap : T * (1 / 2 : ℝ) ^ (2 ^ N) ≤ 1) :
    PreparedGreedyPrefix a b T (N + 1) := by
  apply greedy_preparation_power a b N T ha hab hbT
  rw [one_div_pow, mul_one_div] at hcap
  exact (div_le_one (by positivity)).1 hcap

end Problem337

end

end OAI



namespace OAI
noncomputable section

namespace Problem337



theorem exists_logarithmic_greedy_budget (D S : ℝ)
    (hS : Real.exp 1 ≤ S) (hDS : D ≤ S * Real.log 2) :
    ∃ N : ℕ,
      ((N + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2 + 2) * Real.log S ∧
      Real.exp (D * S) * (1 / 2 : ℝ) ^ (2 ^ N) ≤ 1 := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS0 : 0 < S := (Real.exp_pos 1).trans_le hS
  have hlogS : 1 ≤ Real.log S := by
    have := Real.log_le_log (Real.exp_pos 1) hS
    simpa using this
  let N : ℕ := ⌈2 * Real.log S / Real.log 2⌉₊
  have harg : 0 ≤ 2 * Real.log S / Real.log 2 := by positivity
  have hNlower : 2 * Real.log S ≤ (N : ℝ) * Real.log 2 := by
    exact (div_le_iff₀ htwo).mp (Nat.le_ceil _)
  have hNupper : (N : ℝ) < 2 * Real.log S / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one harg
  have hpow : S ^ 2 ≤ (2 : ℝ) ^ N := by
    calc
      S ^ 2 = Real.exp (2 * Real.log S) := by
        rw [show (2 : ℝ) = (2 : ℕ) from rfl, Real.exp_nat_mul, Real.exp_log hS0]
      _ ≤ Real.exp ((N : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hNlower
      _ = (2 : ℝ) ^ N := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  refine ⟨N, ?_, ?_⟩
  · push_cast
    have heq : 2 * Real.log S / Real.log 2 = (2 / Real.log 2) * Real.log S := by ring
    rw [heq] at hNupper
    nlinarith
  · have hcap : D * S ≤ (2 : ℝ) ^ N * Real.log 2 := by
      calc
        D * S ≤ (S * Real.log 2) * S := mul_le_mul_of_nonneg_right hDS hS0.le
        _ = S ^ 2 * Real.log 2 := by ring
        _ ≤ (2 : ℝ) ^ N * Real.log 2 := mul_le_mul_of_nonneg_right hpow htwo.le
    have hpositive : 0 < Real.exp (D * S) * (1 / 2 : ℝ) ^ (2 ^ N) := by positivity
    apply (Real.log_le_log_iff hpositive zero_lt_one).mp
    rw [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp, Real.log_pow,
      Real.log_one]
    have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
      ring
    rw [hhalf]
    norm_num only [Nat.cast_pow, Nat.cast_ofNat]
    nlinarith



theorem eventually_logarithmic_greedy_budget (D : ℝ) :
    ∃ b0 : ℕ, ∀ b : ℕ, b0 ≤ b →
      ∃ N : ℕ,
        ((N + 1 : ℕ) : ℝ) ≤
          (2 / Real.log 2 + 2) * Real.log (Real.log (b : ℝ)) ∧
        Real.exp (D * Real.log (b : ℝ)) * (1 / 2 : ℝ) ^ (2 ^ N) ≤ 1 := by
  have ht : Filter.Tendsto (fun b : ℕ => Real.log (b : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : ∀ᶠ b : ℕ in Filter.atTop,
      Real.exp 1 ≤ Real.log (b : ℝ) ∧ D / Real.log 2 ≤ Real.log (b : ℝ) :=
    (ht.eventually_ge_atTop (Real.exp 1)).and (ht.eventually_ge_atTop (D / Real.log 2))
  obtain ⟨b0, hb0⟩ := Filter.eventually_atTop.mp he
  refine ⟨b0, fun b hb => ?_⟩
  exact exists_logarithmic_greedy_budget D (Real.log (b : ℝ)) (hb0 b hb).1
    ((div_le_iff₀ htwo).mp (hb0 b hb).2)

end Problem337

end

end OAI



namespace OAI
noncomputable section

namespace Problem337



theorem dense_preparation_ranges (DM S : ℝ) (hDM : 1 < DM) (hS : 1 ≤ S) :
    1 < Real.exp (4 * (DM + 2) * S) ∧
    Real.exp S < Real.exp (4 * (DM + 2) * S) ∧
    4 < Real.exp ((DM + 2) * S) ∧
    (Real.exp (4 * (DM + 2) * S)) ^ 2 =
      Real.exp (2 * (4 * (DM + 2)) * S) ∧
    (∀ A M : ℝ, 0 ≤ A → A ≤ Real.exp S →
      0 ≤ M → M ≤ Real.exp (DM * S) →
      A * M ≤ Real.exp ((DM + 2) * S)) := by
  have hS0 : 0 < S := by linarith
  have hDM0 : 0 < DM := by linarith
  have hDX : 3 < (DM + 2) * S := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Real.one_lt_exp_iff.mpr
    positivity
  · apply Real.exp_lt_exp.mpr
    nlinarith
  · have := Real.add_one_le_exp ((DM + 2) * S)
    linarith
  · rw [sq, ← Real.exp_add]
    congr 1
    ring
  · intro A M hA hAb hM hMM
    calc
      A * M ≤ Real.exp S * Real.exp (DM * S) :=
        mul_le_mul hAb hMM hM (Real.exp_pos S).le
      _ = Real.exp (S + DM * S) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((DM + 2) * S) := Real.exp_le_exp.mpr (by nlinarith)



theorem eventually_dense_preparation_ranges (DM S0 : ℝ) (hDM : 1 < DM) :
    ∃ b0 : ℕ, ∀ b : ℕ, b0 ≤ b →
      2 ≤ b ∧ S0 ≤ Real.log (b : ℝ) ∧ 1 ≤ Real.log (b : ℝ) ∧
      (b : ℝ) < Real.exp (4 * (DM + 2) * Real.log (b : ℝ)) ∧
      4 < Real.exp ((DM + 2) * Real.log (b : ℝ)) := by
  have ht : Filter.Tendsto (fun b : ℕ => Real.log (b : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := (Filter.eventually_ge_atTop (2 : ℕ)).and
    ((ht.eventually_ge_atTop S0).and (ht.eventually_ge_atTop 1))
  obtain ⟨b0, hb0⟩ := Filter.eventually_atTop.mp he
  refine ⟨b0, fun b hb => ?_⟩
  obtain ⟨hb2, hS0, hS1⟩ := hb0 b hb
  have hr := dense_preparation_ranges DM (Real.log (b : ℝ)) hDM hS1
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  exact ⟨hb2, hS0, hS1, by simpa [Real.exp_log hbpos] using hr.2.1, hr.2.2.1⟩

end Problem337

end

end OAI



namespace OAI
namespace Problem337




theorem dense_pairing {N n : ℕ} (G : Finset ℕ) (hn : n ≤ N)
    (hcard : 2 * (Finset.Icc 1 N \ G).card < n - 1) :
    ∃ u ∈ G, ∃ v ∈ G, u + v = n := by
  classical
  by_contra h
  push Not at h
  let H := Finset.Icc 1 N \ G
  have hsub : Finset.Icc 1 (n - 1) ⊆ H ∪ H.image (fun u => n - u) := by
    intro u hu
    have hu' := Finset.mem_Icc.mp hu
    have hun : u ≤ n := by omega
    by_cases huG : u ∈ G
    · have hvG : n - u ∉ G := by
        intro hv
        exact h u huG (n - u) hv (by omega)
      have hvH : n - u ∈ H := by
        apply Finset.mem_sdiff.mpr
        exact ⟨Finset.mem_Icc.mpr (by omega), hvG⟩
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨n - u, hvH, by omega⟩
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (by omega), huG⟩
  have hc := calc
    (Finset.Icc 1 (n - 1)).card ≤ (H ∪ H.image (fun u => n - u)).card :=
      Finset.card_le_card hsub
    _ ≤ H.card + (H.image (fun u => n - u)).card := Finset.card_union_le _ _
    _ ≤ H.card + H.card := Nat.add_le_add_left Finset.card_image_le _
  have hI : (Finset.Icc 1 (n - 1)).card = n - 1 := by simp
  rw [hI] at hc
  dsimp [H] at hc
  omega


theorem dense_pairing_real (X : ℝ) (G : Finset ℕ) (n : ℕ)
    (hX : 4 < X) (hnlow : X / 2 ≤ (n : ℝ)) (hnup : (n : ℝ) ≤ X)
    (hbad : ((Finset.Icc 1 ⌊X⌋₊ \ G).card : ℝ) ≤ X / 8) :
    ∃ u ∈ G, ∃ v ∈ G, u + v = n := by
  apply dense_pairing G (Nat.le_floor hnup)
  have hc : (2 * (Finset.Icc 1 ⌊X⌋₊ \ G).card + 1 : ℝ) < (n : ℝ) := by
    nlinarith
  have hc' : 2 * (Finset.Icc 1 ⌊X⌋₊ \ G).card + 1 < n := by
    exact_mod_cast hc
  omega



theorem floor_multiple_bounds {X a : ℝ} (ha : 0 < a) (haX : a ≤ X) :
    X / 2 ≤ (⌊X / a⌋₊ : ℝ) * a ∧ (⌊X / a⌋₊ : ℝ) * a ≤ X := by
  have ht : 1 ≤ X / a := (le_div_iff₀ ha).mpr (by simpa using haX)
  have hfloor : 1 ≤ ⌊X / a⌋₊ := Nat.le_floor (by simpa using ht)
  have hfloorR : (1 : ℝ) ≤ (⌊X / a⌋₊ : ℝ) := by exact_mod_cast hfloor
  have hlt := Nat.lt_floor_add_one (X / a)
  have hhalf : X / a ≤ 2 * (⌊X / a⌋₊ : ℝ) := by linarith
  have hmul := (div_le_iff₀ ha).mp hhalf
  have hupper := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity : 0 ≤ X / a))
  constructor <;> nlinarith

end Problem337

end OAI



namespace OAI
namespace Problem337



theorem reciprocal_sum_map_mul (ds : List ℕ) (g : ℕ) :
    ((ds.map (fun d : ℕ => g * d)).map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum =
      (ds.map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum / (g : ℚ) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.cast_mul]
      rw [add_div]
      congr 1
      rw [mul_comm, div_mul_eq_div_div]




theorem dense_expansion_of_lists
    (X : ℝ) (a C M L : ℕ) (G : Finset ℕ)
    (ha : 0 < a) (hC : 0 < C) (hM : 0 < M) (hX : 4 < X)
    (haM : ((a * M : ℕ) : ℝ) ≤ X)
    (hdense : ((Finset.Icc 1 ⌊X⌋₊ \ G).card : ℝ) ≤ X / 8)
    (hG : ∀ u ∈ G, ∃ ds : List ℕ,
      (∀ d ∈ ds, 2 ≤ d) ∧ ds.length ≤ L ∧
      (ds.map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum =
        (u : ℚ) / ((M * C : ℕ) : ℚ)) :
    ∃ ds : List ℕ, (∀ d ∈ ds, 2 ≤ d) ∧ ds.length ≤ 2 * L ∧
      (ds.map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum = (a : ℚ) / (C : ℚ) := by
  classical
  let d := a * M
  let g := ⌊X / (d : ℝ)⌋₊
  have hd : 0 < d := Nat.mul_pos ha hM
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdX : (d : ℝ) ≤ X := haM
  have hg : 1 ≤ g := Nat.le_floor ((le_div_iff₀ hdR).mpr (by simpa using hdX))
  have hbounds := floor_multiple_bounds hdR hdX
  have hnlow : X / 2 ≤ ((g * d : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul] using hbounds.1
  have hnup : ((g * d : ℕ) : ℝ) ≤ X := by
    simpa only [Nat.cast_mul] using hbounds.2
  obtain ⟨u, hu, v, hv, huv⟩ := dense_pairing_real X G (g * d) hX hnlow hnup hdense
  obtain ⟨us, hus, hlenU, hsumU⟩ := hG u hu
  obtain ⟨vs, hvs, hlenV, hsumV⟩ := hG v hv
  refine ⟨(us ++ vs).map (fun q => g * q), ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    have hr2 : 2 ≤ r := (List.mem_append.mp hr).elim (hus r) (hvs r)
    have : r ≤ g * r := by simpa using Nat.mul_le_mul_right r hg
    omega
  · simp only [List.length_map, List.length_append]
    omega
  · rw [reciprocal_sum_map_mul]
    simp only [List.map_append, List.sum_append, hsumU, hsumV]
    have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
    have hC0 : (C : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
    have hcast : (u : ℚ) + (v : ℚ) = (g : ℚ) * ((a : ℚ) * (M : ℚ)) := by
      exact_mod_cast huv
    push_cast
    rw [← add_div, hcast]
    field_simp

end Problem337

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


theorem egyptian_expansion_length_numerator (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    ∃ n : Fin a → ℕ, IsEgyptianExpansion ((a : ℚ) / b) n := by
  have hb : 0 < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  have hx : (a : ℚ) / b < 1 := (div_lt_one hb).2 (by exact_mod_cast hab)
  exact remove_repetitions_below_one ((a : ℚ) / b) hx (fun _ => b)
    (fun _ => by omega) (by simp [div_eq_mul_inv])


theorem egyptianLengths_nonempty_cleanup (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    (egyptianLengths a b).Nonempty :=
  ⟨a, egyptian_expansion_length_numerator a b ha hab⟩


theorem egyptian_expansion_of_list (x : ℚ) (hx : x < 1) (l : List ℕ)
    (hpos : ∀ d ∈ l, 1 ≤ d)
    (hsum : (l.map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum = x) :
    ∃ n : Fin l.length → ℕ, IsEgyptianExpansion x n := by
  apply remove_repetitions_below_one x hx l.get
  · intro i
    exact hpos _ (l.get_mem i)
  · have h := hsum
    rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn] at h
    exact h

end Problem337

end

end OAI








namespace OAI
noncomputable section

namespace Problem337



def DenseEgyptianFamily (DM L S : ℝ) (C : ℕ) : Prop :=
  ∃ (M : ℕ) (G : Finset ℕ),
    Real.exp S < (M : ℝ) ∧ (M : ℝ) ≤ Real.exp (DM * S) ∧
    ((Finset.Icc 1 ⌊Real.exp ((DM + 2) * S)⌋₊ \ G).card : ℝ) ≤
      Real.exp ((DM + 2) * S) / 8 ∧
    ∀ u ∈ G, ∃ ds : List ℕ,
      (∀ d ∈ ds, 2 ≤ d) ∧ (ds.length : ℝ) ≤ L * Real.log S ∧
      (ds.map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum =
        (u : ℚ) / ((M * C : ℕ) : ℚ)


theorem egyptianLength_le_list_length {a b : ℕ} (hab : a < b)
    (l : List ℕ) (hden : ∀ d ∈ l, 2 ≤ d)
    (hsum : (l.map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum =
      (a : ℚ) / (b : ℚ)) : egyptianLength a b ≤ l.length := by
  have hb : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  obtain ⟨n, hn⟩ := egyptian_expansion_of_list ((a : ℚ) / (b : ℚ))
    ((div_lt_one hb).mpr (by exact_mod_cast hab)) l
    (fun d hd => le_trans (by decide) (hden d hd)) hsum
  exact Nat.sInf_le (show l.length ∈ egyptianLengths a b from ⟨n, hn⟩)



theorem egyptianLength_upper_of_dense_at
    (DM L : ℝ) (hDM : 1 < DM) (hL : 0 < L)
    (b N : ℕ) (hb : 2 ≤ b) (hS : Real.exp 1 ≤ Real.log (b : ℝ))
    (hbudget : ((N + 1 : ℕ) : ℝ) ≤
      (2 / Real.log 2 + 2) * Real.log (Real.log (b : ℝ)))
    (hcap : Real.exp (4 * (DM + 2) * Real.log (b : ℝ)) *
      (1 / 2 : ℝ) ^ (2 ^ N) ≤ 1)
    (hdensity : ∀ C : ℕ,
      Real.exp (4 * (DM + 2) * Real.log (b : ℝ)) ≤ (C : ℝ) →
      (C : ℝ) ≤ Real.exp (2 * (4 * (DM + 2)) * Real.log (b : ℝ)) →
      DenseEgyptianFamily DM L (Real.log (b : ℝ)) C) :
    ∀ a : ℕ, 1 ≤ a → a < b →
      (egyptianLength a b : ℝ) ≤
        (2 / Real.log 2 + 2 + 2 * L + 2) * Real.log (Real.log (b : ℝ)) := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hloglog : 1 ≤ Real.log (Real.log (b : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos 1) hS
    simpa using this
  have hS1 : 1 ≤ Real.log (b : ℝ) := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hrange := dense_preparation_ranges DM (Real.log (b : ℝ)) hDM hS1
  have hbT : (b : ℝ) < Real.exp (4 * (DM + 2) * Real.log (b : ℝ)) := by
    simpa [Real.exp_log hbpos] using hrange.2.1
  intro a ha hab
  obtain ⟨l, A, C, hlen, hden, hAa, hC, hsum, halt⟩ :=
    greedy_preparation a b N (Real.exp (4 * (DM + 2) * Real.log (b : ℝ)))
      ha hab hbT hcap
  simp only [List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap,
    List.map_map, Function.comp_def] at hsum
  rcases halt with hA0 | ⟨hA, hClow, hCup⟩
  · have hsum' : (l.map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum =
        (a : ℚ) / (b : ℚ) := by simpa only [hA0, Nat.cast_zero, zero_div, add_zero] using hsum
    have hmin := egyptianLength_le_list_length hab l hden hsum'
    have hminR : (egyptianLength a b : ℝ) ≤ l.length := by exact_mod_cast hmin
    have hlenR : (l.length : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast hlen
    nlinarith
  · have hCup' : (C : ℝ) ≤
        Real.exp (2 * (4 * (DM + 2)) * Real.log (b : ℝ)) := by
      rw [hrange.2.2.2.1] at hCup
      exact hCup.le
    obtain ⟨M, G, hMlow, hMup, hholes, hG⟩ := hdensity C hClow hCup'
    have hM : 0 < M := by
      have : (0 : ℝ) < M := (Real.exp_pos _).trans hMlow
      exact_mod_cast this
    have hAM : ((A * M : ℕ) : ℝ) ≤ Real.exp ((DM + 2) * Real.log (b : ℝ)) := by
      push_cast
      apply hrange.2.2.2.2 A M (by positivity) ?_ (by positivity) hMup
      rw [Real.exp_log hbpos]
      exact_mod_cast (show A ≤ b by omega)
    let K : ℕ := ⌈L * Real.log (Real.log (b : ℝ))⌉₊
    have hGK : ∀ u ∈ G, ∃ ds : List ℕ,
        (∀ d ∈ ds, 2 ≤ d) ∧ ds.length ≤ K ∧
        (ds.map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum =
          (u : ℚ) / ((M * C : ℕ) : ℚ) := by
      intro u hu
      obtain ⟨ds, hd, hl, hs⟩ := hG u hu
      refine ⟨ds, hd, ?_, hs⟩
      have hh : (ds.length : ℝ) ≤ K := hl.trans (Nat.le_ceil _)
      exact_mod_cast hh
    obtain ⟨tail, htail, htaillen, htailsum⟩ := dense_expansion_of_lists
      (Real.exp ((DM + 2) * Real.log (b : ℝ))) A C M K G hA hC hM
      hrange.2.2.1 hAM hholes hGK
    have hall : ∀ d ∈ l ++ tail, 2 ≤ d := by
      intro d hd
      exact (List.mem_append.mp hd).elim (hden d) (htail d)
    have hfullsum : ((l ++ tail).map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum =
        (a : ℚ) / (b : ℚ) := by
      rw [List.map_append, List.sum_append, htailsum]
      exact hsum
    have hmin := egyptianLength_le_list_length hab (l ++ tail) hall hfullsum
    have hminR : (egyptianLength a b : ℝ) ≤ (l.length : ℝ) + tail.length := by
      exact_mod_cast (show egyptianLength a b ≤ l.length + tail.length by simpa using hmin)
    have hlenR : (l.length : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast hlen
    have htailR : (tail.length : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast htaillen
    have hK : (K : ℝ) < L * Real.log (Real.log (b : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    nlinarith




theorem main_upper_of_dense_family
    (DM L S0 : ℝ) (hDM : 1 < DM) (hL : 0 < L)
    (hdensity : ∀ S : ℝ, S0 ≤ S → ∀ C : ℕ,
      Real.exp (4 * (DM + 2) * S) ≤ (C : ℝ) →
      (C : ℝ) ≤ Real.exp (2 * (4 * (DM + 2)) * S) →
      DenseEgyptianFamily DM L S C) :
    ∃ c2 : ℝ, 0 < c2 ∧ ∃ b0 : ℕ, ∀ b : ℕ, b0 ≤ b →
      (maxEgyptianLength b : ℝ) ≤ c2 * Real.log (Real.log (b : ℝ)) := by
  let c2 : ℝ := 2 / Real.log 2 + 2 + 2 * L + 2
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc2 : 0 < c2 := by dsimp [c2]; positivity
  obtain ⟨b1, hbudget⟩ := eventually_logarithmic_greedy_budget (4 * (DM + 2))
  obtain ⟨b2, hparams⟩ := eventually_dense_preparation_ranges DM (max S0 (Real.exp 1)) hDM
  refine ⟨c2, hc2, max b1 b2, fun b hb => ?_⟩
  obtain ⟨N, hN, hcap⟩ := hbudget b (le_trans (le_max_left _ _) hb)
  obtain ⟨hb2, hS, _, _, _⟩ := hparams b (le_trans (le_max_right _ _) hb)
  have hS0 : S0 ≤ Real.log (b : ℝ) := (le_max_left _ _).trans hS
  have hSexp : Real.exp 1 ≤ Real.log (b : ℝ) := (le_max_right _ _).trans hS
  have hupper : ∀ a : ℕ, 1 ≤ a → a < b →
      (egyptianLength a b : ℝ) ≤ c2 * Real.log (Real.log (b : ℝ)) :=
    egyptianLength_upper_of_dense_at DM L hDM hL b N hb2 hSexp hN hcap
      (hdensity (Real.log (b : ℝ)) hS0)
  have hloglog : 1 ≤ Real.log (Real.log (b : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos 1) hSexp
    simpa using this
  have hnonneg : 0 ≤ c2 * Real.log (Real.log (b : ℝ)) := by positivity
  have hmax : maxEgyptianLength b ≤ ⌊c2 * Real.log (Real.log (b : ℝ))⌋₊ := by
    unfold maxEgyptianLength
    apply Finset.sup_le
    intro a ha
    by_cases hapos : 1 ≤ a
    · rw [ite_eq_left hapos]
      exact Nat.le_floor (hupper a hapos (Finset.mem_range.mp ha))
    · simp [hapos]
  exact (show (maxEgyptianLength b : ℝ) ≤
    (⌊c2 * Real.log (Real.log (b : ℝ))⌋₊ : ℝ) by exact_mod_cast hmax).trans
      (Nat.floor_le hnonneg)

end Problem337

end

end OAI




namespace OAI
noncomputable section
open Filter

namespace Problem337




def RawDensitySupply (DM L c K r S : ℝ) (C : ℕ) : Prop :=
  ∃ (m ρ : ℝ) (d : ℕ) (F : DensityResidueFamily S m ρ r c d),
    S / (2 * Real.log S) ≤ m ∧ (d : ℝ) ≤ K * Real.log S ∧
    0 < ρ ∧ ρ ≤ 1 ∧
    ((F.baseLength + d : ℕ) : ℝ) ≤ L * Real.log S ∧
    F.cutoff 0 = Real.exp ((DM + 2) * S) ∧ F.factor 0 = C ∧
    Real.exp S < (F.denominator : ℝ) ∧
    (F.denominator : ℝ) ≤ Real.exp (DM * S)



theorem eventually_dense_family_of_raw_supply
    (DM L c K r : ℝ) (hDM : 1 < DM) (hc : 0 < c) (hK : 0 ≤ K)
    (hr : 2 ≤ r) (hKr : 8 * K ≤ r) :
    ∀ᶠ S : ℝ in atTop, ∀ C : ℕ,
      Real.exp (4 * (DM + 2) * S) ≤ (C : ℝ) →
      RawDensitySupply DM L c K r S C → DenseEgyptianFamily DM L S C := by
  filter_upwards [eventually_residue_family_dense_lists c K r hc hK hr hKr,
    eventually_ge_atTop (1 : ℝ)] with S hS hS1
  intro C hC hraw
  obtain ⟨m, ρ, d, F, hm, hd, hρ0, hρ1, hlen, hcut, hfactor, hMlow, hMup⟩ := hraw
  have hfrac : F.cutoff 0 < ((F.denominator * F.factor 0 : ℕ) : ℝ) := by
    rw [hcut, hfactor]
    have hX : Real.exp ((DM + 2) * S) < Real.exp (4 * (DM + 2) * S) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    have hMone : (1 : ℝ) ≤ F.denominator := by
      exact_mod_cast F.denominator_pos
    have hprod : (C : ℝ) ≤ ((F.denominator * C : ℕ) : ℝ) := by
      push_cast
      simpa using mul_le_mul_of_nonneg_right hMone (Nat.cast_nonneg C : (0 : ℝ) ≤ C)
    exact hX.trans_le (hC.trans hprod)
  obtain ⟨G, hholes, hG⟩ := hS m ρ L d F hm hd hρ0 hρ1 hlen hfrac
  refine ⟨F.denominator, G, hMlow, hMup, ?_, ?_⟩
  · simpa only [hcut] using hholes
  · simpa only [hfactor] using hG



theorem main_upper_of_raw_density_supply
    (DM L c K r : ℝ) (hDM : 1 < DM) (hL : 0 < L)
    (hc : 0 < c) (hK : 0 ≤ K) (hr : 2 ≤ r) (hKr : 8 * K ≤ r)
    (hsupply : ∀ᶠ S : ℝ in atTop, ∀ C : ℕ,
      Real.exp (4 * (DM + 2) * S) ≤ (C : ℝ) →
      (C : ℝ) ≤ Real.exp (2 * (4 * (DM + 2)) * S) →
      RawDensitySupply DM L c K r S C) :
    ∃ c2 : ℝ, 0 < c2 ∧ ∃ b0 : ℕ, ∀ b : ℕ, b0 ≤ b →
      (maxEgyptianLength b : ℝ) ≤ c2 * Real.log (Real.log (b : ℝ)) := by
  have hdense : ∀ᶠ S : ℝ in atTop, ∀ C : ℕ,
      Real.exp (4 * (DM + 2) * S) ≤ (C : ℝ) →
      (C : ℝ) ≤ Real.exp (2 * (4 * (DM + 2)) * S) →
      DenseEgyptianFamily DM L S C := by
    filter_upwards [hsupply,
      eventually_dense_family_of_raw_supply DM L c K r hDM hc hK hr hKr] with S hraw hS
    intro C hClow hCup
    exact hS C hClow (hraw C hClow hCup)
  obtain ⟨S0, hS0⟩ := eventually_atTop.mp hdense
  exact main_upper_of_dense_family DM L S0 hDM hL hS0

end Problem337


end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


theorem sum_pow_hammingDist {m : ℕ} (x : Fin m → Bool) (t : ℝ) :
    (∑ y : Fin m → Bool, t ^ hammingDist x y) = (1 + t) ^ m := by
  have hweight (y : Fin m → Bool) :
      t ^ hammingDist x y = ∏ i : Fin m, if x i ≠ y i then t else 1 := by
    rw [hammingDist, ← Finset.prod_filter]
    simp
  simp_rw [hweight]
  rw [← Fintype.prod_sum (fun i (b : Bool) => if x i ≠ b then t else 1)]
  have hcoordinate (i : Fin m) :
      (∑ b : Bool, if x i ≠ b then t else 1) = 1 + t := by
    cases x i <;> simp [add_comm]
  simp_rw [hcoordinate]
  simp


theorem sum_pairs_pow_hammingDist (m : ℕ) (t : ℝ) :
    (∑ xy : (Fin m → Bool) × (Fin m → Bool), t ^ hammingDist xy.1 xy.2) =
      (2 * (1 + t)) ^ m := by
  rw [Fintype.sum_prod_type (fun xy : (Fin m → Bool) × (Fin m → Bool) => t ^ hammingDist xy.1 xy.2)]
  simp_rw [sum_pow_hammingDist]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_pow]



theorem hamming_chernoff_factor (m : ℕ) :
    (2 : ℝ) ^ ((m : ℝ) / 4) * (3 / 4 : ℝ) ^ m ≤
      Real.exp (-(m : ℝ) / 16) := by
  have hpow : (3 / 4 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (3 / 4)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hpow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog2 : Real.log 2 ≤ (3 / 4 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog34 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith



theorem hamming_exception_count (m : ℕ) :
    ((Finset.univ.filter (fun xy : (Fin m → Bool) × (Fin m → Bool) =>
      (hammingDist xy.1 xy.2 : ℝ) < (m : ℝ) / 4)).card : ℝ) ≤
      (4 : ℝ) ^ m * Real.exp (-(m : ℝ) / 16) := by
  classical
  let E := Finset.univ.filter (fun xy : (Fin m → Bool) × (Fin m → Bool) =>
    (hammingDist xy.1 xy.2 : ℝ) < (m : ℝ) / 4)
  let C : ℝ := (2 : ℝ) ^ ((m : ℝ) / 4)
  have hweight (xy : (Fin m → Bool) × (Fin m → Bool)) (hxy : xy ∈ E) :
      (1 : ℝ) ≤ C * (1 / 2 : ℝ) ^ hammingDist xy.1 xy.2 := by
    have hd := (Finset.mem_filter.mp hxy).2
    have hp : (2 : ℝ) ^ hammingDist xy.1 xy.2 ≤ C := by
      exact (Real.rpow_natCast 2 _).symm ▸
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hd.le
    rw [one_div_pow, mul_one_div]
    exact (le_div_iff₀ (by positivity)).2 (by simpa using hp)
  have hcount : (E.card : ℝ) ≤ C * (3 : ℝ) ^ m := by
    calc
      (E.card : ℝ) = ∑ xy ∈ E, (1 : ℝ) := by simp
      _ ≤ ∑ xy ∈ E, C * (1 / 2 : ℝ) ^ hammingDist xy.1 xy.2 :=
        Finset.sum_le_sum hweight
      _ ≤ ∑ xy : (Fin m → Bool) × (Fin m → Bool),
          C * (1 / 2 : ℝ) ^ hammingDist xy.1 xy.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
        intro xy hxy hnot
        positivity
      _ = C * (3 : ℝ) ^ m := by
        rw [← Finset.mul_sum, sum_pairs_pow_hammingDist]
        norm_num
  have hmain : C * (3 : ℝ) ^ m ≤ (4 : ℝ) ^ m * Real.exp (-(m : ℝ) / 16) := by
    calc
      C * (3 : ℝ) ^ m = (4 : ℝ) ^ m * (C * (3 / 4 : ℝ) ^ m) := by
        rw [← mul_assoc, mul_comm ((4 : ℝ) ^ m) C, mul_assoc, ← mul_pow]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hamming_chernoff_factor m) (by positivity)
  exact hcount.trans hmain

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


def weightedCorrelation {Ω I : Type*} [Fintype Ω]
    (w : Ω → ℝ) (z : Ω → I → ℂ) (i j : I) : ℂ :=
  ∑ ω, (w ω : ℂ) * (z ω i * star (z ω j))

theorem norm_sum_sq_eq_sum_pair {I : Type*} [Fintype I] (z : I → ℂ) :
    ‖∑ i, z i‖ ^ 2 = ∑ ij : I × I, (z ij.1 * star (z ij.2)).re := by
  rw [Fintype.sum_prod_type]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add]
  simp_rw [Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

theorem weighted_second_moment_identity {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℝ) (z : Ω → I → ℂ) :
    (∑ ω, w ω * ‖∑ i, z ω i‖ ^ 2) =
      ∑ ij : I × I, (weightedCorrelation w z ij.1 ij.2).re := by
  have hreal (a : ℝ) (b : ℂ) : ((a : ℂ) * b).re = a * b.re := by simp
  simp only [weightedCorrelation, Complex.re_sum, hreal]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← norm_sum_sq_eq_sum_pair]



theorem second_moment_exceptional_bound {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℝ) (z : Ω → I → ℂ) (E : Finset (I × I)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hall : ∀ i j, ‖weightedCorrelation w z i j‖ ≤ 1)
    (hgood : ∀ i j, (i, j) ∉ E → ‖weightedCorrelation w z i j‖ ≤ δ) :
    (∑ ω, w ω * ‖∑ i, z ω i‖ ^ 2) ≤
      (E.card : ℝ) + (Fintype.card I : ℝ) ^ 2 * δ := by
  classical
  rw [weighted_second_moment_identity]
  calc
    (∑ ij : I × I, (weightedCorrelation w z ij.1 ij.2).re) ≤
        ∑ ij : I × I, ((if ij ∈ E then 1 else 0) + δ : ℝ) := by
      apply Finset.sum_le_sum
      intro ij hij
      by_cases h : ij ∈ E
      · simp only [ite_eq_left h]
        exact (Complex.re_le_norm _).trans ((hall _ _).trans (by linarith))
      · simp only [ite_eq_right h, zero_add]
        exact (Complex.re_le_norm _).trans (hgood _ _ h)
    _ = (E.card : ℝ) + (Fintype.card I : ℝ) ^ 2 * δ := by
      simp [Finset.sum_add_distrib, Fintype.card_prod, pow_two]



theorem weightedCorrelation_norm_le_one {Ω I : Type*} [Fintype Ω]
    (w : Ω → ℝ) (z : Ω → I → ℂ) (hw : ∀ ω, 0 ≤ w ω)
    (hmass : ∑ ω, w ω = 1) (hz : ∀ ω i, ‖z ω i‖ ≤ 1) (i j : I) :
    ‖weightedCorrelation w z i j‖ ≤ 1 := by
  calc
    ‖weightedCorrelation w z i j‖ ≤
        ∑ ω, ‖(w ω : ℂ) * (z ω i * star (z ω j))‖ := norm_sum_le _ _
    _ ≤ ∑ ω, w ω := by
      apply Finset.sum_le_sum
      intro ω hω
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw ω)]
      have hprod : ‖z ω i‖ * ‖z ω j‖ ≤ 1 := by
        nlinarith [norm_nonneg (z ω i), norm_nonneg (z ω j), hz ω i, hz ω j]
      nlinarith [hw ω]
    _ = 1 := hmass



theorem boolean_second_moment_bound {Ω : Type*} [Fintype Ω] (m : ℕ)
    (w : Ω → ℝ) (z : Ω → (Fin m → Bool) → ℂ)
    (hw : ∀ ω, 0 ≤ w ω) (hmass : ∑ ω, w ω = 1)
    (hz : ∀ ω i, ‖z ω i‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (hgood : ∀ i j, (m : ℝ) / 4 ≤ (hammingDist i j : ℝ) →
      ‖weightedCorrelation w z i j‖ ≤ δ) :
    (∑ ω, w ω * ‖∑ i, z ω i‖ ^ 2) / (4 : ℝ) ^ m ≤
      Real.exp (-(m : ℝ) / 16) + δ := by
  classical
  let E := Finset.univ.filter (fun ij : (Fin m → Bool) × (Fin m → Bool) =>
    (hammingDist ij.1 ij.2 : ℝ) < (m : ℝ) / 4)
  have hexc : (E.card : ℝ) ≤ (4 : ℝ) ^ m * Real.exp (-(m : ℝ) / 16) :=
    hamming_exception_count m
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) ^ 2 = (4 : ℝ) ^ m := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, pow_two]
    rw [← mul_pow]
    norm_num
  have hbound := second_moment_exceptional_bound w z E δ hδ
    (weightedCorrelation_norm_le_one w z hw hmass hz)
    (fun i j hij => hgood i j (by
      simpa only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hij))
  rw [hcard] at hbound
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ m)).2
  nlinarith



theorem weighted_exposure_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (f : Ω → ℂ) (B : Finset Ω) (a b : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hmass : ∑ ω, w ω = 1)
    (ha : 0 ≤ a) (hbad : ∑ ω ∈ B, w ω ≤ b)
    (hall : ∀ ω, ‖f ω‖ ≤ 1) (hgood : ∀ ω, ω ∉ B → ‖f ω‖ ≤ a) :
    ‖∑ ω, (w ω : ℂ) * f ω‖ ≤ a + b := by
  classical
  calc
    ‖∑ ω, (w ω : ℂ) * f ω‖ ≤ ∑ ω, ‖(w ω : ℂ) * f ω‖ := norm_sum_le _ _
    _ ≤ ∑ ω, (w ω * a + if ω ∈ B then w ω else 0) := by
      apply Finset.sum_le_sum
      intro ω hω
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw ω)]
      by_cases hb : ω ∈ B
      · simp only [ite_eq_left hb]
        nlinarith [hall ω, hw ω]
      · simp only [ite_eq_right hb, add_zero]
        exact mul_le_mul_of_nonneg_left (hgood ω hb) (hw ω)
    _ = a + ∑ ω ∈ B, w ω := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul]
      simp
    _ ≤ a + b := by linarith


theorem random_second_moment_absorption (m V : ℝ) (hlarge : 50 ≤ min m V) :
    Real.exp (-m / 16) + Real.exp (-V / 20) + Real.exp (-V / 5) ≤
      Real.exp (-min m V / 100) := by
  let w := min m V
  have hwm : w ≤ m := min_le_left _ _
  have hwV : w ≤ V := min_le_right _ _
  have hw : 50 ≤ w := hlarge
  have h1 : Real.exp (-m / 16) ≤ Real.exp (-w / 20) := by
    apply Real.exp_le_exp.mpr
    dsimp [w] at *
    nlinarith
  have h2 : Real.exp (-V / 20) ≤ Real.exp (-w / 20) := by
    apply Real.exp_le_exp.mpr
    linarith
  have h3 : Real.exp (-V / 5) ≤ Real.exp (-w / 20) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hlog3 : Real.log 3 ≤ (2 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at h ⊢
    exact h
  have habsorb : 3 * Real.exp (-w / 20) ≤ Real.exp (-w / 100) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  exact (by linarith : Real.exp (-m / 16) + Real.exp (-V / 20) +
    Real.exp (-V / 5) ≤ 3 * Real.exp (-w / 20)).trans habsorb



theorem boolean_random_second_moment_bound {Ω : Type*} [Fintype Ω] (m : ℕ) (V : ℝ)
    (w : Ω → ℝ) (z : Ω → (Fin m → Bool) → ℂ)
    (hw : ∀ ω, 0 ≤ w ω) (hmass : ∑ ω, w ω = 1)
    (hz : ∀ ω i, ‖z ω i‖ ≤ 1) (hlarge : 50 ≤ min (m : ℝ) V)
    (hgood : ∀ i j, (m : ℝ) / 4 ≤ (hammingDist i j : ℝ) →
      ‖weightedCorrelation w z i j‖ ≤ Real.exp (-V / 20) + Real.exp (-V / 5)) :
    (∑ ω, w ω * ‖∑ i, z ω i‖ ^ 2) / (4 : ℝ) ^ m ≤
      Real.exp (-min (m : ℝ) V / 100) := by
  have h := boolean_second_moment_bound m w z hw hmass hz
    (Real.exp (-V / 20) + Real.exp (-V / 5)) (by positivity) hgood
  have hfinal := random_second_moment_absorption (m : ℝ) V hlarge
  exact h.trans (by simpa only [add_assoc] using hfinal)

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


theorem expect_pi_partition {ι A M : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    [AddCommMonoid M] [Module ℚ≥0 M] (p : ι → Prop) [DecidablePred p]
    (F : (ι → A) → M) :
    (𝔼 f : ι → A, F f) =
      𝔼 a : {i // p i} → A, 𝔼 b : {i // ¬p i} → A,
        F (fun i => if h : p i then a ⟨i,h⟩ else b ⟨i,h⟩) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => A)
  calc
    (𝔼 f : ι → A, F f) = 𝔼 ab, F (e.symm ab) :=
      Fintype.expect_equiv e F (fun ab => F (e.symm ab)) (fun f => by simp)
    _ = _ := by
      simpa [e, Equiv.piEquivPiSubtypeProd] using
        Finset.expect_product Finset.univ Finset.univ (fun ab => F (e.symm ab))


theorem normalized_sum_pi_partition {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (p : ι → Prop) [DecidablePred p] (F : (ι → A) → ℂ) :
    (∑ f : ι → A, F f) / Fintype.card (ι → A) =
      (∑ a : {i // p i} → A,
        (∑ b : {i // ¬p i} → A,
          F (fun i => if h : p i then a ⟨i,h⟩ else b ⟨i,h⟩)) /
            Fintype.card ({i // ¬p i} → A)) / Fintype.card ({i // p i} → A) := by
  simpa only [Fintype.expect_eq_sum_div_card] using expect_pi_partition p F


lemma expect_finset_indicator {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (B : Finset Ω) :
    (𝔼 x : Ω, if x ∈ B then (1 : ℝ) else 0) =
      (B.card : ℝ) / Fintype.card Ω := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  simp



theorem conditional_average_norm_bound {Ω A : Type*} [Fintype Ω] [Fintype A]
    [Nonempty Ω] [Nonempty A] (F : Ω → A → ℂ) (B : Finset Ω) (δ : ℝ)
    (hδ : 0 ≤ δ) (hunit : ∀ ω a, ‖F ω a‖ ≤ 1)
    (hgood : ∀ ω, ω ∉ B → ‖𝔼 a : A, F ω a‖ ≤ δ) :
    ‖𝔼 ω : Ω, 𝔼 a : A, F ω a‖ ≤ (B.card : ℝ) / Fintype.card Ω + δ := by
  classical
  have hbound (ω : Ω) : ‖𝔼 a : A, F ω a‖ ≤ 1 := by
    calc
      _ ≤ 𝔼 a : A, ‖F ω a‖ := RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 _a : A, (1 : ℝ) := Finset.expect_le_expect (fun a _ => hunit ω a)
      _ = 1 := Fintype.expect_const 1
  calc
    _ ≤ 𝔼 ω : Ω, ‖𝔼 a : A, F ω a‖ := RCLike.norm_expect_le (K := ℂ)
    _ ≤ 𝔼 ω : Ω, ((if ω ∈ B then (1 : ℝ) else 0) + δ) := by
      apply Finset.expect_le_expect
      intro ω hω
      by_cases hb : ω ∈ B
      · simp only [ite_eq_left hb]
        linarith [hbound ω]
      · simpa only [ite_eq_right hb, zero_add] using hgood ω hb
    _ = _ := by
      rw [Finset.expect_add_distrib, expect_finset_indicator, Fintype.expect_const]


theorem expect_equiv_prod {Ω E A M : Type*} [Fintype Ω] [Fintype E] [Fintype A]
    [AddCommMonoid M] [Module ℚ≥0 M] (e : Ω ≃ E × A) (F : Ω → M) :
    (𝔼 ω : Ω, F ω) = 𝔼 x : E, 𝔼 a : A, F (e.symm (x,a)) := by
  calc
    (𝔼 ω : Ω, F ω) = 𝔼 xa, F (e.symm xa) :=
      Fintype.expect_equiv e F (fun xa => F (e.symm xa)) (fun ω => by simp)
    _ = _ := by
      simpa using Finset.expect_product Finset.univ Finset.univ (fun xa => F (e.symm xa))


theorem exposure_average_norm_bound {Ω E A : Type*}
    [Fintype Ω] [Fintype E] [Fintype A] [Nonempty E] [Nonempty A]
    (e : Ω ≃ E × A) (F : Ω → ℂ) (B : Finset E) (δ : ℝ)
    (hδ : 0 ≤ δ) (hunit : ∀ ω, ‖F ω‖ ≤ 1)
    (hgood : ∀ x, x ∉ B → ‖𝔼 a : A, F (e.symm (x,a))‖ ≤ δ) :
    ‖𝔼 ω : Ω, F ω‖ ≤ (B.card : ℝ) / Fintype.card E + δ := by
  rw [expect_equiv_prod e F]
  exact conditional_average_norm_bound (fun x a => F (e.symm (x,a))) B δ hδ
    (fun x a => hunit _) hgood


theorem conditional_average_phase_bound {Ω A : Type*} [Fintype Ω] [Fintype A]
    [Nonempty Ω] [Nonempty A] (F : Ω → A → ℂ) (phase : Ω → ℂ)
    (B : Finset Ω) (δ : ℝ) (hδ : 0 ≤ δ)
    (hphase : ∀ ω, ‖phase ω‖ ≤ 1) (hunit : ∀ ω a, ‖F ω a‖ ≤ 1)
    (hgood : ∀ ω, ω ∉ B → ‖𝔼 a : A, F ω a‖ ≤ δ) :
    ‖𝔼 ω : Ω, 𝔼 a : A, phase ω * F ω a‖ ≤
      (B.card : ℝ) / Fintype.card Ω + δ := by
  apply conditional_average_norm_bound _ B δ hδ
  · intro ω a
    rw [norm_mul]
    simpa using mul_le_mul (hphase ω) (hunit ω a) (norm_nonneg _) (by norm_num)
  · intro ω hω
    rw [← Finset.mul_expect, norm_mul]
    simpa using mul_le_mul (hphase ω) (hgood ω hω) (norm_nonneg _) (by norm_num)


theorem expect_restrict_coordinates {ι A M : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
    [AddCommMonoid M] [Module ℚ≥0 M] (p : ι → Prop) [DecidablePred p]
    (F : ({i // p i} → A) → M) :
    (𝔼 f : ι → A, F (fun i => f i)) = 𝔼 a : {i // p i} → A, F a := by
  rw [expect_pi_partition p]
  simp only [dite_eq_left, Subtype.property, Fintype.expect_const]


theorem expect_injective_coordinates {ι κ A M : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Nonempty A] [AddCommMonoid M] [Module ℚ≥0 M]
    (e : κ ↪ ι) (F : (κ → A) → M) :
    (𝔼 f : ι → A, F (fun k => f (e k))) = 𝔼 a : κ → A, F a := by
  classical
  let : Fintype (Set.range e) := Subtype.fintype (fun i => i ∈ Set.range e)
  let E := Equiv.ofInjective e e.injective
  have h := expect_restrict_coordinates (fun i => i ∈ Set.range e)
    (fun a => F (fun k => a (E k)))
  calc
    (𝔼 f : ι → A, F (fun k => f (e k))) =
        𝔼 a : (Set.range e) → A, F (fun k => a (E k)) := h
    _ = 𝔼 a : κ → A, F a := by
      apply Fintype.expect_equiv (Equiv.arrowCongr E.symm (Equiv.refl A))
      intro a
      rfl


theorem injective_coordinate_event_fraction {ι κ A : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Nonempty A] (e : κ ↪ ι) (R : (κ → A) → Prop) [DecidablePred R] :
    ((Finset.univ.filter (fun f : ι → A => R (fun k => f (e k)))).card : ℝ) /
        Fintype.card (ι → A) =
      ((Finset.univ.filter R).card : ℝ) / Fintype.card (κ → A) := by
  simpa only [Fintype.expect_eq_sum_div_card, Finset.sum_boole] using
    expect_injective_coordinates e (fun a => if R a then (1 : ℝ) else 0)

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337

theorem norm_expect_sq_eq_expect_pairs {I : Type*} [Fintype I] (z : I → ℂ) :
    ‖𝔼 i, z i‖ ^ 2 = 𝔼 ij : I × I, (z ij.1 * star (z ij.2)).re := by
  simp only [Fintype.expect_eq_sum_div_card, norm_div, norm_natCast]
  rw [div_pow, norm_sum_sq_eq_sum_pair]
  simp only [Fintype.card_prod, Nat.cast_mul, pow_two]

theorem uniform_second_moment_identity {Ω I : Type*} [Fintype Ω] [Fintype I]
    (z : Ω → I → ℂ) :
    (𝔼 ω, ‖𝔼 i, z ω i‖ ^ 2) =
      𝔼 ij : I × I, (𝔼 ω, z ω ij.1 * star (z ω ij.2)).re := by
  simp_rw [norm_expect_sq_eq_expect_pairs]
  rw [Finset.expect_comm]
  congr 1
  funext ij
  exact (map_expect (Complex.reCLM.toLinearMap.restrictScalars ℚ≥0) (fun ω => z ω ij.1 * star (z ω ij.2)) Finset.univ).symm


theorem uniform_boolean_second_moment_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (m : ℕ) (z : Ω → (Fin m → Bool) → ℂ)
    (hz : ∀ ω i, ‖z ω i‖ ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (hgood : ∀ i j, (m : ℝ) / 4 ≤ (hammingDist i j : ℝ) →
      ‖𝔼 ω, z ω i * star (z ω j)‖ ≤ δ) :
    (𝔼 ω, ‖𝔼 i, z ω i‖ ^ 2) ≤ Real.exp (-(m : ℝ) / 16) + δ := by
  classical
  let E := Finset.univ.filter (fun ij : (Fin m → Bool) × (Fin m → Bool) =>
    (hammingDist ij.1 ij.2 : ℝ) < (m : ℝ) / 4)
  have hall (i j : Fin m → Bool) : ‖𝔼 ω, z ω i * star (z ω j)‖ ≤ 1 := by
    calc
      _ ≤ 𝔼 ω, ‖z ω i * star (z ω j)‖ := RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 _ω : Ω, (1 : ℝ) := by
        apply Finset.expect_le_expect
        intro ω hω
        rw [norm_mul, norm_star]
        nlinarith [hz ω i, hz ω j, norm_nonneg (z ω i), norm_nonneg (z ω j)]
      _ = 1 := Fintype.expect_const 1
  have hexc : (E.card : ℝ) ≤ (4 : ℝ) ^ m * Real.exp (-(m : ℝ) / 16) :=
    hamming_exception_count m
  have hcard : (Fintype.card ((Fin m → Bool) × (Fin m → Bool)) : ℝ) = (4 : ℝ) ^ m := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_pow]
    norm_num
  rw [uniform_second_moment_identity]
  calc
    (𝔼 ij : (Fin m → Bool) × (Fin m → Bool),
        (𝔼 ω, z ω ij.1 * star (z ω ij.2)).re) ≤
        𝔼 ij : (Fin m → Bool) × (Fin m → Bool),
          ((if ij ∈ E then 1 else 0) + δ : ℝ) := by
      apply Finset.expect_le_expect
      intro ij hij
      by_cases hb : ij ∈ E
      · simp only [ite_eq_left hb]
        exact (Complex.re_le_norm _).trans ((hall _ _).trans (by linarith))
      · simp only [ite_eq_right hb, zero_add]
        apply (Complex.re_le_norm _).trans (hgood _ _ ?_)
        simpa only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hb
    _ = (E.card : ℝ) / (4 : ℝ) ^ m + δ := by
      rw [Finset.expect_add_distrib, expect_finset_indicator, Fintype.expect_const, hcard]
    _ ≤ Real.exp (-(m : ℝ) / 16) + δ := by
      have hdiv : (E.card : ℝ) / (4 : ℝ) ^ m ≤ Real.exp (-(m : ℝ) / 16) :=
        (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hexc)
      linarith



theorem uniform_boolean_random_second_moment_bound {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] (m : ℕ) (V : ℝ)
    (z : Ω → (Fin m → Bool) → ℂ) (hz : ∀ ω i, ‖z ω i‖ ≤ 1)
    (hlarge : 50 ≤ min (m : ℝ) V)
    (hgood : ∀ i j, (m : ℝ) / 4 ≤ (hammingDist i j : ℝ) →
      ‖𝔼 ω, z ω i * star (z ω j)‖ ≤ Real.exp (-V / 20) + Real.exp (-V / 5)) :
    (𝔼 ω, ‖𝔼 i, z ω i‖ ^ 2) ≤ Real.exp (-min (m : ℝ) V / 100) := by
  have h := uniform_boolean_second_moment_bound m z hz
    (Real.exp (-V / 20) + Real.exp (-V / 5)) (by positivity) hgood
  exact h.trans (by simpa only [add_assoc] using
    random_second_moment_absorption (m : ℝ) V hlarge)

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.RandomExposure


theorem exists_two_disjoint_subsets {α : Type*} [DecidableEq α]
    (D : Finset α) (s : ℕ) (hsize : 2 * s ≤ D.card) :
    ∃ A B : Finset α, A ⊆ D ∧ B ⊆ D ∧ Disjoint A B ∧ A.card = s ∧ B.card = s := by
  obtain ⟨A, hAD, hA⟩ := Finset.exists_subset_card_eq (show s ≤ D.card by omega)
  have hremain : s ≤ (D \ A).card := by
    rw [Finset.card_sdiff_of_subset hAD, hA]
    omega
  obtain ⟨B, hB, hBs⟩ := Finset.exists_subset_card_eq hremain
  refine ⟨A, B, hAD, hB.trans Finset.sdiff_subset, ?_, hA, hBs⟩
  apply Finset.disjoint_left.mpr
  intro i hiA hiB
  exact (Finset.mem_sdiff.mp (hB hiB)).2 hiA


theorem exists_differing_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I J : ι → Bool) (s : ℕ)
    (hsize : 2 * s ≤ (Finset.univ.filter fun i => I i ≠ J i).card) :
    ∃ A B : Finset ι, Disjoint A B ∧ A.card = s ∧ B.card = s ∧
      (∀ i ∈ A, I i ≠ J i) ∧ (∀ i ∈ B, I i ≠ J i) := by
  obtain ⟨A, B, hA, hB, hAB, hAs, hBs⟩ :=
    exists_two_disjoint_subsets (Finset.univ.filter fun i => I i ≠ J i) s hsize
  refine ⟨A, B, hAB, hAs, hBs, ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp (hA hi)).2
  · intro i hi
    exact (Finset.mem_filter.mp (hB hi)).2


def splitSample {α β : Type*} [DecidableEq α] (A B : Finset α) (hAB : Disjoint A B) :
    (α → β) ≃ ((A → β) × (B → β) × ({i : α // i ∉ A ∧ i ∉ B} → β)) where
  toFun f := (fun i => f i, fun i => f i, fun i => f i)
  invFun f i := if ha : i ∈ A then f.1 ⟨i, ha⟩ else
    if hb : i ∈ B then f.2.1 ⟨i, hb⟩ else f.2.2 ⟨i, ha, hb⟩
  left_inv f := by
    funext i
    dsimp
    split_ifs <;> rfl
  right_inv f := by
    rcases f with ⟨a, b, c⟩
    apply Prod.ext
    · funext i
      simp [i.property]
    apply Prod.ext
    · funext i
      have hiA : (i : α) ∉ A := fun h => (Finset.disjoint_left.mp hAB) h i.property
      simp [hiA, i.property]
    · funext i
      simp [i.property.1, i.property.2]

@[simp] theorem splitSample_symm_left {α β : Type*} [DecidableEq α]
    (A B : Finset α) (hAB : Disjoint A B)
    (a : A → β) (b : B → β) (c : {i : α // i ∉ A ∧ i ∉ B} → β) (i : A) :
    (splitSample A B hAB).symm (a, b, c) i = a i := by
  simp [splitSample, i.property]

@[simp] theorem splitSample_symm_right {α β : Type*} [DecidableEq α]
    (A B : Finset α) (hAB : Disjoint A B)
    (a : A → β) (b : B → β) (c : {i : α // i ∉ A ∧ i ∉ B} → β) (i : B) :
    (splitSample A B hAB).symm (a, b, c) i = b i := by
  have hiA : (i : α) ∉ A := fun h => Finset.disjoint_left.mp hAB h i.property
  simp [splitSample, hiA, i.property]

@[simp] theorem splitSample_symm_exposed {α β : Type*} [DecidableEq α]
    (A B : Finset α) (hAB : Disjoint A B)
    (a : A → β) (b : B → β) (c : {i : α // i ∉ A ∧ i ∉ B} → β)
    (i : {i : α // i ∉ A ∧ i ∉ B}) :
    (splitSample A B hAB).symm (a, b, c) i = c i := by
  simp [splitSample, i.property.1, i.property.2]


def splitSampleExposedFirst {α β : Type*} [DecidableEq α]
    (A B : Finset α) (hAB : Disjoint A B) :
    (α → β) ≃ (({i : α // i ∉ A ∧ i ∉ B} → β) × ((A → β) × (B → β))) :=
  (splitSample A B hAB).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _))

@[simp] theorem splitSampleExposedFirst_symm {α β : Type*} [DecidableEq α]
    (A B : Finset α) (hAB : Disjoint A B)
    (a : A → β) (b : B → β) (c : {i : α // i ∉ A ∧ i ∉ B} → β) :
    (splitSampleExposedFirst A B hAB).symm (c, a, b) =
      (splitSample A B hAB).symm (a, b, c) := rfl


theorem sum_splitSample {α β M : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [AddCommMonoid M] (A B : Finset α) (hAB : Disjoint A B) (F : (α → β) → M) :
    (∑ p, F p) = ∑ a : A → β, ∑ b : B → β,
      ∑ c : {i : α // i ∉ A ∧ i ∉ B} → β,
        F ((splitSample A B hAB).symm (a, b, c)) := by
  classical
  have h := (splitSample (β := β) A B hAB).symm.sum_comp F
  simpa only [Fintype.sum_prod_type] using h.symm


def selectedLabels {ι : Type*} [DecidableEq ι] (I : ι → Bool) (A : Finset ι) :
    Finset (ι × Bool) := A.image (fun i => (i, I i))

@[simp] theorem mem_selectedLabels {ι : Type*} [DecidableEq ι]
    (I : ι → Bool) (A : Finset ι) (i : ι) (b : Bool) :
    (i, b) ∈ selectedLabels I A ↔ i ∈ A ∧ b = I i := by
  simp [selectedLabels, Prod.mk.injEq, and_left_comm, eq_comm]

@[simp] theorem selectedLabels_card {ι : Type*} [DecidableEq ι]
    (I : ι → Bool) (A : Finset ι) : (selectedLabels I A).card = A.card := by
  apply Finset.card_image_of_injective
  intro i j h
  exact congrArg Prod.fst h

theorem selectedLabels_disjoint {ι : Type*} [DecidableEq ι]
    (I : ι → Bool) {A B : Finset ι} (hAB : Disjoint A B) :
    Disjoint (selectedLabels I A) (selectedLabels I B) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨i, b⟩ hiA hiB
  exact Finset.disjoint_left.mp hAB (mem_selectedLabels I A i b |>.mp hiA).1
    (mem_selectedLabels I B i b |>.mp hiB).1

theorem product_selectedLabels {ι M : Type*} [DecidableEq ι] [CommMonoid M]
    (I : ι → Bool) (A : Finset ι) (p : ι × Bool → M) :
    (∏ i ∈ A, p (i, I i)) = ∏ z : selectedLabels I A, p z := by
  rw [Finset.prod_coe_sort]
  symm
  apply Finset.prod_image
  intro i _ j _ h
  exact congrArg Prod.fst h


theorem selected_product_factorization {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [CommMonoid M] (I : ι → Bool) (A B : Finset ι) (hAB : Disjoint A B)
    (p : ι × Bool → M) :
    (∏ i, p (i, I i)) =
      (∏ i ∈ Finset.univ \ (A ∪ B), p (i, I i)) *
      (∏ i ∈ A, p (i, I i)) * (∏ i ∈ B, p (i, I i)) := by
  have h := Finset.prod_sdiff (f := fun i => p (i, I i)) (Finset.subset_univ (A ∪ B))
  rw [Finset.prod_union hAB] at h
  simpa only [mul_assoc] using h.symm


theorem other_word_exposed {ι : Type*} [DecidableEq ι]
    (I J : ι → Bool) (A : Finset ι) (hdiff : ∀ i ∈ A, I i ≠ J i) (i : ι) :
    (i, J i) ∉ selectedLabels I A := by
  rw [mem_selectedLabels]
  rintro ⟨hi, heq⟩
  exact hdiff i hi heq.symm


theorem other_product_invariant {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (I J : ι → Bool) (A B : Finset ι)
    (hA : ∀ i ∈ A, I i ≠ J i) (hB : ∀ i ∈ B, I i ≠ J i)
    (p q : ι × Bool → M)
    (hpq : ∀ z, z ∉ selectedLabels I A → z ∉ selectedLabels I B → p z = q z) :
    (∏ i, p (i, J i)) = ∏ i, q (i, J i) := by
  apply Finset.prod_congr rfl
  intro i _
  exact hpq (i, J i) (other_word_exposed I J A hA i) (other_word_exposed I J B hB i)


abbrev ExposedLabel {ι : Type*} [DecidableEq ι]
    (I : ι → Bool) (A B : Finset ι) :=
  {z : ι × Bool // z ∉ selectedLabels I A ∧ z ∉ selectedLabels I B}


def outsideSelectedLabel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ι → Bool) (A B : Finset ι) (i : ↥(Finset.univ \ (A ∪ B))) : ExposedLabel I A B := by
  have hiAB : (i : ι) ∉ A ∪ B := (Finset.mem_sdiff.mp i.property).2
  have hi : (i : ι) ∉ A ∧ (i : ι) ∉ B := by
    exact ⟨fun h => hiAB (Finset.mem_union_left B h), fun h => hiAB (Finset.mem_union_right A h)⟩
  exact ⟨(i, I i), by simpa using hi.1, by simpa using hi.2⟩

theorem outsideSelectedLabel_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ι → Bool) (A B : Finset ι) : Function.Injective (outsideSelectedLabel I A B) := by
  intro i j h
  apply Subtype.ext
  exact congrArg (fun z : ExposedLabel I A B => z.val.1) h

theorem outside_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Finset ι) (hAB : Disjoint A B) :
    (Finset.univ \ (A ∪ B)).card = Fintype.card ι - (A.card + B.card) := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_union_of_disjoint hAB, Finset.card_univ]


def exposedFirstProduct {ι β M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (v : β → M) (I : ι → Bool) (A B : Finset ι) (c : ExposedLabel I A B → β) : M :=
  ∏ i : ↥(Finset.univ \ (A ∪ B)), v (c (outsideSelectedLabel I A B i))


def exposedOtherProduct {ι β M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (v : β → M) (I J : ι → Bool) (A B : Finset ι)
    (hA : ∀ i ∈ A, I i ≠ J i) (hB : ∀ i ∈ B, I i ≠ J i)
    (c : ExposedLabel I A B → β) : M :=
  ∏ i, v (c ⟨(i, J i), other_word_exposed I J A hA i, other_word_exposed I J B hB i⟩)


theorem exposed_first_factor_formula {ι β M : Type*} [Fintype ι] [DecidableEq ι]
    [CommMonoid M] (v : β → M) (I : ι → Bool) (A B : Finset ι) (hAB : Disjoint A B)
    (a : selectedLabels I A → β) (b : selectedLabels I B → β) (c : ExposedLabel I A B → β) :
    (∏ i ∈ Finset.univ \ (A ∪ B),
      v ((splitSample _ _ (selectedLabels_disjoint I hAB)).symm (a, b, c) (i, I i))) =
      exposedFirstProduct v I A B c := by
  rw [← Finset.prod_coe_sort]
  unfold exposedFirstProduct
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg v (splitSample_symm_exposed _ _ _ a b c (outsideSelectedLabel I A B i))

theorem exposed_other_factor_formula {ι β M : Type*} [Fintype ι] [DecidableEq ι]
    [CommMonoid M] (v : β → M) (I J : ι → Bool) (A B : Finset ι) (hAB : Disjoint A B)
    (hA : ∀ i ∈ A, I i ≠ J i) (hB : ∀ i ∈ B, I i ≠ J i)
    (a : selectedLabels I A → β) (b : selectedLabels I B → β) (c : ExposedLabel I A B → β) :
    (∏ i, v ((splitSample _ _ (selectedLabels_disjoint I hAB)).symm (a, b, c) (i, J i))) =
      exposedOtherProduct v I J A B hA hB c := by
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg v (splitSample_symm_exposed _ _ _ a b c
    ⟨(i, J i), other_word_exposed I J A hA i, other_word_exposed I J B hB i⟩)



theorem exposed_product_factorization {ι β M : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty β] [CommMonoid M] (v : β → M)
    (I J : ι → Bool) (A B : Finset ι) (hAB : Disjoint A B)
    (hA : ∀ i ∈ A, I i ≠ J i) (hB : ∀ i ∈ B, I i ≠ J i) :
    let E := splitSample (β := β) (selectedLabels I A) (selectedLabels I B)
      (selectedLabels_disjoint I hAB)
    ∃ U V : ({z : ι × Bool // z ∉ selectedLabels I A ∧ z ∉ selectedLabels I B} → β) → M,
      ∀ a b c,
        (∏ i, v (E.symm (a, b, c) (i, I i))) =
          U c * (∏ z, v (a z)) * (∏ z, v (b z)) ∧
        (∏ i, v (E.symm (a, b, c) (i, J i))) = V c := by
  classical
  dsimp only
  let E := splitSample (β := β) (selectedLabels I A) (selectedLabels I B)
    (selectedLabels_disjoint I hAB)
  let d : β := Classical.choice inferInstance
  let p0 := fun c => E.symm ((fun _ => d), (fun _ => d), c)
  refine ⟨fun c => ∏ i ∈ Finset.univ \ (A ∪ B), v (p0 c (i, I i)),
    fun c => ∏ i, v (p0 c (i, J i)), ?_⟩
  intro a b c
  let p := E.symm (a, b, c)
  have heq : ∀ z, z ∉ selectedLabels I A → z ∉ selectedLabels I B →
      v (p z) = v (p0 c z) := by
    intro z hzA hzB
    simp [p, p0, E, splitSample, hzA, hzB]
  constructor
  · change (∏ i, (fun z => v (p z)) (i, I i)) = _
    rw [selected_product_factorization I A B hAB (fun z => v (p z))]
    have hexp : (∏ i ∈ Finset.univ \ (A ∪ B), v (p (i, I i))) =
        ∏ i ∈ Finset.univ \ (A ∪ B), v (p0 c (i, I i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi' : i ∉ A ∧ i ∉ B := by simpa using hi
      apply heq
      · simpa using hi'.1
      · simpa using hi'.2
    have hfreeA : (∏ i ∈ A, v (p (i, I i))) = ∏ z, v (a z) := by
      rw [product_selectedLabels I A (fun z => v (p z))]
      apply Finset.prod_congr rfl
      intro z _
      exact congrArg v (splitSample_symm_left _ _ _ a b c z)
    have hfreeB : (∏ i ∈ B, v (p (i, I i))) = ∏ z, v (b z) := by
      rw [product_selectedLabels I B (fun z => v (p z))]
      apply Finset.prod_congr rfl
      intro z _
      exact congrArg v (splitSample_symm_right _ _ _ a b c z)
    change (∏ i ∈ Finset.univ \ (A ∪ B), v (p (i, I i))) *
      (∏ i ∈ A, v (p (i, I i))) * (∏ i ∈ B, v (p (i, I i))) = _
    rw [hexp, hfreeA, hfreeB]
  · exact other_product_invariant I J A B hA hB (fun z => v (p z))
      (fun z => v (p0 c z)) heq

end Problem337.RandomExposure

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337


def residueFourier {q : ℕ} [NeZero q] (β : ZMod q → ℂ) (x : ZMod q) : ℂ :=
  ∑ y, β y * ZMod.stdAddChar (x * y)

lemma residue_character_orthogonality {q : ℕ} [NeZero q] (y z : ZMod q) :
    (∑ x : ZMod q, ZMod.stdAddChar (x * y) *
      (starRingEnd ℂ) (ZMod.stdAddChar (x * z))) =
      if y = z then (q : ℂ) else 0 := by
  simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← mul_neg, ← mul_add]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  simp only [add_neg_eq_zero, ZMod.card]
  split_ifs <;> simp


theorem residueFourier_parseval {q : ℕ} [NeZero q] (β : ZMod q → ℂ) :
    (∑ x : ZMod q, ‖residueFourier β x‖ ^ 2) =
      (q : ℝ) * ∑ y : ZMod q, ‖β y‖ ^ 2 := by
  have hc : (∑ x : ZMod q, residueFourier β x *
      (starRingEnd ℂ) (residueFourier β x)) =
      (q : ℂ) * ∑ y : ZMod q, β y * (starRingEnd ℂ) (β y) := by
    simp only [residueFourier, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    calc
      _ = ∑ z : ZMod q, (β z * (starRingEnd ℂ) (β y)) *
          ∑ x : ZMod q, ZMod.stdAddChar (x * z) *
            (starRingEnd ℂ) (ZMod.stdAddChar (x * y)) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = (q : ℂ) * (β y * (starRingEnd ℂ) (β y)) := by
        simp_rw [residue_character_orthogonality]
        simp [mul_comm]
  simpa only [Complex.mul_conj, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    ← Complex.ofReal_natCast, Complex.ofReal_inj, Complex.normSq_eq_norm_sq] using hc


theorem residueFourier_parseval_unit {q : ℕ} [NeZero q]
    (β : ZMod q → ℂ) (c : (ZMod q)ˣ) :
    (∑ x : ZMod q, ‖residueFourier β ((c : ZMod q) * x)‖ ^ 2) =
      (q : ℝ) * ∑ y : ZMod q, ‖β y‖ ^ 2 := by
  rw [show (∑ x : ZMod q, ‖residueFourier β ((c : ZMod q) * x)‖ ^ 2) =
      ∑ x : ZMod q, ‖residueFourier β x‖ ^ 2 from
    Equiv.sum_comp c.mulLeft (fun x => ‖residueFourier β x‖ ^ 2)]
  exact residueFourier_parseval β



theorem residue_bilinear_bound {q : ℕ} [NeZero q]
    (α β : ZMod q → ℂ) (c : (ZMod q)ˣ) :
    ‖∑ x : ZMod q, ∑ y : ZMod q,
      α x * β y * ZMod.stdAddChar ((c : ZMod q) * x * y)‖ ≤
      Real.sqrt (q : ℝ) * Real.sqrt (∑ x : ZMod q, ‖α x‖ ^ 2) *
        Real.sqrt (∑ y : ZMod q, ‖β y‖ ^ 2) := by
  have hsum : (∑ x : ZMod q, ∑ y : ZMod q,
      α x * β y * ZMod.stdAddChar ((c : ZMod q) * x * y)) =
      ∑ x : ZMod q, α x * residueFourier β ((c : ZMod q) * x) := by
    simp only [residueFourier, Finset.mul_sum, mul_assoc]
  rw [hsum]
  calc
    _ ≤ ∑ x : ZMod q, ‖α x * residueFourier β ((c : ZMod q) * x)‖ :=
      norm_sum_le _ _
    _ = ∑ x : ZMod q, ‖α x‖ * ‖residueFourier β ((c : ZMod q) * x)‖ := by
      simp only [norm_mul]
    _ ≤ Real.sqrt (∑ x : ZMod q, ‖α x‖ ^ 2) *
        Real.sqrt (∑ x : ZMod q, ‖residueFourier β ((c : ZMod q) * x)‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
      rw [residueFourier_parseval_unit, Real.sqrt_mul (by positivity)]
      ring


theorem residue_bilinear_finset_bound {q : ℕ} [NeZero q]
    (H : Finset (ZMod q)) (c : (ZMod q)ˣ) :
    ‖∑ x ∈ H, ∑ y ∈ H, ZMod.stdAddChar ((c : ZMod q) * x * y)‖ ≤
      Real.sqrt (q : ℝ) * (H.card : ℝ) := by
  classical
  let w : ZMod q → ℂ := fun x => if x ∈ H then 1 else 0
  have hw : (∑ x : ZMod q, ‖w x‖ ^ 2) = (H.card : ℝ) := by
    simp [w, apply_ite]
  have h := residue_bilinear_bound w w c
  have hs : (∑ x : ZMod q, ∑ y : ZMod q,
      w x * w y * ZMod.stdAddChar ((c : ZMod q) * x * y)) =
      ∑ x ∈ H, ∑ y ∈ H, ZMod.stdAddChar ((c : ZMod q) * x * y) := by
    simp [w, Finset.sum_ite_mem]
  rw [hs, hw] at h
  simpa only [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg H.card)] using h


lemma probability_sum_sq_le {ι : Type*} [Fintype ι]
    (α : ι → ℝ) (A : ℝ) (hα : ∀ x, 0 ≤ α x)
    (hA : ∀ x, α x ≤ A) (hsum : ∑ x, α x = 1) :
    ∑ x, α x ^ 2 ≤ A := by
  calc
    _ ≤ ∑ x, α x * A := Finset.sum_le_sum fun x _ => by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left (hA x) (hα x)
    _ = A := by rw [← Finset.sum_mul, hsum, one_mul]



theorem residue_bilinear_probability_bound {q : ℕ} [NeZero q]
    (α β : ZMod q → ℝ) (A B : ℝ) (c : (ZMod q)ˣ)
    (hα : ∀ x, 0 ≤ α x) (hβ : ∀ y, 0 ≤ β y)
    (hA : ∀ x, α x ≤ A) (hB : ∀ y, β y ≤ B)
    (hsα : ∑ x, α x = 1) (hsβ : ∑ y, β y = 1) :
    ‖∑ x : ZMod q, ∑ y : ZMod q,
      (α x : ℂ) * (β y : ℂ) * ZMod.stdAddChar ((c : ZMod q) * x * y)‖ ≤
      Real.sqrt (q : ℝ) * Real.sqrt A * Real.sqrt B := by
  have h := residue_bilinear_bound (fun x => (α x : ℂ)) (fun y => (β y : ℂ)) c
  have hαnorm : (∑ x : ZMod q, ‖(α x : ℂ)‖ ^ 2) = ∑ x, α x ^ 2 := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hα x)]
  have hβnorm : (∑ y : ZMod q, ‖(β y : ℂ)‖ ^ 2) = ∑ y, β y ^ 2 := by
    apply Finset.sum_congr rfl
    intro y _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hβ y)]
  rw [hαnorm, hβnorm] at h
  exact h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (probability_sum_sq_le α A hα hA hsα)) (Real.sqrt_nonneg _))
    (Real.sqrt_le_sqrt (probability_sum_sq_le β B hβ hB hsβ))
    (Real.sqrt_nonneg _) (by positivity))

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


lemma prime_list_fiber_card_le (S : Finset (List ℕ)) (s N : ℕ)
    (hlen : ∀ l ∈ S, l.length = s)
    (hprime : ∀ l ∈ S, ∀ p ∈ l, Nat.Prime p)
    (hprod : ∀ l ∈ S, l.prod = N) : S.card ≤ s.factorial := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
  · simp
  have hsub : S ⊆ l.permutations.toFinset := by
    intro a ha
    apply List.mem_toFinset.mpr
    apply List.mem_permutations.mpr
    exact (Nat.primeFactorsList_unique (hprod a ha) (hprime a ha)).trans
      (Nat.primeFactorsList_unique (hprod l hl) (hprime l hl)).symm
  calc
    S.card ≤ l.permutations.toFinset.card := Finset.card_le_card hsub
    _ ≤ l.permutations.length := List.toFinset_card_le _
    _ = s.factorial := by rw [List.length_permutations, hlen l hl]


lemma prime_tuple_fiber_card_le {s : ℕ} (S : Finset (Fin s → ℕ)) (N : ℕ)
    (hprime : ∀ a ∈ S, ∀ i, Nat.Prime (a i))
    (hprod : ∀ a ∈ S, (∏ i, a i) = N) : S.card ≤ s.factorial := by
  have h := prime_list_fiber_card_le (S.image List.ofFn) s N
  rw [Finset.card_image_of_injective S List.ofFn_injective] at h
  apply h
  · intro l hl
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
    exact List.length_ofFn
  · intro l hl p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hprime a ha i
  · intro l hl
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
    rw [List.prod_ofFn]
    exact hprod a ha


theorem prime_product_fiber_card (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (s N : ℕ) :
    (Finset.univ.filter (fun a : Fin s → ↥P => (∏ i, (a i : ℕ)) = N)).card ≤
      s.factorial := by
  classical
  let S := Finset.univ.filter (fun a : Fin s → ↥P => (∏ i, (a i : ℕ)) = N)
  let f : (Fin s → ↥P) → (Fin s → ℕ) := fun a i => a i
  have hf : Function.Injective f := by
    intro a b hab
    funext i
    apply Subtype.ext
    exact congrFun hab i
  have h := prime_tuple_fiber_card_le (S.image f) N
  rw [Finset.card_image_of_injective S hf] at h
  apply h
  · intro a ha i
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact hP (b i) (b i).property
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hb).2


theorem prime_product_mod_fiber_card (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (s q : ℕ) (hsmall : ∀ a : Fin s → ↥P, (∏ i, (a i : ℕ)) < q) (r : ZMod q) :
    (Finset.univ.filter (fun a : Fin s → ↥P => ((∏ i, (a i : ℕ)) : ZMod q) = r)).card ≤
      s.factorial := by
  classical
  apply le_trans (Finset.card_le_card ?_) (prime_product_fiber_card P hP s r.val)
  intro a ha
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ a, ?_⟩
  have h := congrArg ZMod.val (Finset.mem_filter.mp ha).2
  rw [← Nat.cast_prod, ZMod.val_natCast, Nat.mod_eq_of_lt (hsmall a)] at h
  exact h


def primeProductModMass (P : Finset ℕ) (s q : ℕ) (r : ZMod q) : ℝ :=
  ((Finset.univ.filter (fun a : Fin s → ↥P =>
    ((∏ i, (a i : ℕ)) : ZMod q) = r)).card : ℝ) / (P.card : ℝ)^s

lemma primeProductModMass_nonneg (P : Finset ℕ) (s q : ℕ) (r : ZMod q) :
    0 ≤ primeProductModMass P s q r := by
  unfold primeProductModMass
  positivity

lemma primeProductModMass_le (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (s q : ℕ) (hsmall : ∀ a : Fin s → ↥P, (∏ i, (a i : ℕ)) < q) (r : ZMod q) :
    primeProductModMass P s q r ≤ (s.factorial : ℝ) / (P.card : ℝ)^s := by
  apply div_le_div_of_nonneg_right
  · exact_mod_cast prime_product_mod_fiber_card P hP s q hsmall r
  · positivity

lemma sum_primeProductModMass (P : Finset ℕ) (hP : P.Nonempty)
    (s q : ℕ) [NeZero q] : (∑ r : ZMod q, primeProductModMass P s q r) = 1 := by
  classical
  have hcounts : (∑ r : ZMod q,
      (Finset.univ.filter (fun a : Fin s → ↥P => ((∏ i, (a i : ℕ)) : ZMod q) = r)).card)
      = P.card^s := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin s → ↥P)) (Finset.univ : Finset (ZMod q))
      (fun a => ((∏ i, (a i : ℕ)) : ZMod q))
  unfold primeProductModMass
  rw [← Finset.sum_div]
  have hcountsR := congrArg (fun x : ℕ => (x : ℝ)) hcounts
  push_cast at hcountsR
  rw [hcountsR]
  have hp : (0 : ℝ) < P.card := by exact_mod_cast Finset.card_pos.mpr hP
  exact div_self (by positivity)

lemma sum_sq_le_atom_bound {α : Type*} [Fintype α] (p : α → ℝ) (A : ℝ)
    (hpos : ∀ x, 0 ≤ p x) (hbound : ∀ x, p x ≤ A) (hsum : ∑ x, p x = 1) :
    (∑ x, (p x)^2) ≤ A := by
  calc
    (∑ x, (p x)^2) ≤ ∑ x, A * p x := by
      apply Finset.sum_le_sum
      intro x hx
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hbound x) (hpos x)
    _ = A := by rw [← Finset.mul_sum, hsum, mul_one]


theorem prime_product_mod_sum_sq_le (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hne : P.Nonempty) (s q : ℕ) [NeZero q]
    (hsmall : ∀ a : Fin s → ↥P, (∏ i, (a i : ℕ)) < q) :
    (∑ r : ZMod q, (primeProductModMass P s q r)^2) ≤
      (s.factorial : ℝ) / (P.card : ℝ)^s := by
  exact sum_sq_le_atom_bound _ _ (primeProductModMass_nonneg P s q)
    (primeProductModMass_le P hP s q hsmall) (sum_primeProductModMass P hne s q)


lemma factorial_ratio_le_rpow (s : ℕ) (S K P : ℝ) (hS : 1 ≤ S)
    (hs : (s : ℝ) ≤ S) (hP : S^(K-1) ≤ P) :
    (s.factorial : ℝ) / P^s ≤ S^((2-K)*(s : ℝ)) := by
  have hSpos : 0 < S := by linarith
  have hbase : 0 < S^(K-1) := Real.rpow_pos_of_pos hSpos _
  have hPpos : 0 < P := hbase.trans_le hP
  have hf : (s.factorial : ℝ) ≤ S^s := by
    calc
      (s.factorial : ℝ) ≤ (s : ℝ)^s := by exact_mod_cast Nat.factorial_le_pow s
      _ ≤ S^s := pow_le_pow_left₀ (by positivity) hs s
  have hden : (S^(K-1))^s ≤ P^s := pow_le_pow_left₀ hbase.le hP s
  calc
    (s.factorial : ℝ) / P^s ≤ S^s / P^s :=
      div_le_div_of_nonneg_right hf (by positivity)
    _ ≤ S^s / (S^(K-1))^s :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = (S / S^(K-1))^s := (div_pow _ _ _).symm
    _ = (S^(2-K))^s := by
      congr 1
      rw [show 2-K = 1-(K-1) by ring]
      simpa only [Real.rpow_one] using (Real.rpow_sub hSpos 1 (K-1)).symm
    _ = S^((2-K)*(s : ℝ)) := by
      rw [Real.rpow_mul hSpos.le, Real.rpow_natCast]


theorem prime_product_mod_sum_sq_le_rpow (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty) (s q : ℕ) [NeZero q]
    (hsmall : ∀ a : Fin s → ↥P, (∏ i, (a i : ℕ)) < q)
    (S K : ℝ) (hS : 1 ≤ S) (hs : (s : ℝ) ≤ S) (hcard : S^(K-1) ≤ P.card) :
    (∑ r : ZMod q, (primeProductModMass P s q r)^2) ≤ S^((2-K)*(s : ℝ)) :=
  (prime_product_mod_sum_sq_le P hP hne s q hsmall).trans
    (factorial_ratio_le_rpow s S K P.card hS hs hcard)

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337


lemma sum_fiber_card_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (g : κ → ℂ) :
    (∑ r : κ, ((Finset.univ.filter (fun a : ι => f a = r)).card : ℂ) * g r) =
      ∑ a : ι, g (f a) := by
  classical
  calc
    _ = ∑ r : κ, ∑ a ∈ Finset.univ.filter (fun a : ι => f a = r), g (f a) := by
      apply Finset.sum_congr rfl
      intro r _
      symm
      calc
        _ = ∑ a ∈ Finset.univ.filter (fun a : ι => f a = r), g r := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [(Finset.mem_filter.mp ha).2]
        _ = _ := by simp
    _ = _ := Finset.sum_fiberwise _ f (fun a => g (f a))


lemma primeProductModMass_average (P : Finset ℕ) (s q : ℕ) [NeZero q]
    (g : ZMod q → ℂ) :
    (∑ r : ZMod q, (primeProductModMass P s q r : ℂ) * g r) =
      (∑ a : Fin s → ↥P, g ((∏ i, (a i : ℕ)) : ZMod q)) / (P.card : ℂ)^s := by
  simp only [primeProductModMass, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_pow, div_mul_eq_mul_div]
  rw [← Finset.sum_div, sum_fiber_card_mul]


lemma primeProductModMass_double_average (P : Finset ℕ) (s q : ℕ) [NeZero q]
    (g : ZMod q → ZMod q → ℂ) :
    (∑ x : ZMod q, ∑ y : ZMod q,
      (primeProductModMass P s q x : ℂ) *
        (primeProductModMass P s q y : ℂ) * g x y) =
      (∑ a : Fin s → ↥P, ∑ b : Fin s → ↥P,
        g ((∏ i, (a i : ℕ)) : ZMod q) ((∏ i, (b i : ℕ)) : ZMod q)) /
          ((P.card : ℂ)^s)^2 := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [primeProductModMass_average]
  simp_rw [← Finset.sum_div]
  rw [div_div, pow_two]




theorem prime_product_bilinear_average_bound
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty)
    (s q : ℕ) [NeZero q]
    (hsmall : ∀ a : Fin s → ↥P, (∏ i, (a i : ℕ)) < q)
    (c : (ZMod q)ˣ) :
    ‖(∑ a : Fin s → ↥P, ∑ b : Fin s → ↥P,
      ZMod.stdAddChar ((c : ZMod q) * ((∏ i, (a i : ℕ)) : ZMod q) *
        ((∏ i, (b i : ℕ)) : ZMod q))) / ((P.card : ℂ)^s)^2‖ ≤
      Real.sqrt (q : ℝ) * ((s.factorial : ℝ) / (P.card : ℝ)^s) := by
  have h := residue_bilinear_probability_bound
    (primeProductModMass P s q) (primeProductModMass P s q)
    ((s.factorial : ℝ) / (P.card : ℝ)^s)
    ((s.factorial : ℝ) / (P.card : ℝ)^s) c
    (primeProductModMass_nonneg P s q) (primeProductModMass_nonneg P s q)
    (primeProductModMass_le P hP s q hsmall) (primeProductModMass_le P hP s q hsmall)
    (sum_primeProductModMass P hne s q) (sum_primeProductModMass P hne s q)
  rw [primeProductModMass_double_average] at h
  simpa only [mul_assoc, Real.mul_self_sqrt (by positivity :
      0 ≤ (s.factorial : ℝ) / (P.card : ℝ)^s)] using h

end Problem337

end

end OAI



namespace OAI
noncomputable section

namespace Problem337


lemma stdAddChar_natCast {q : ℕ} [NeZero q] (z : ℕ) :
    ZMod.stdAddChar (z : ZMod q) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (q : ℂ)) := by
  simpa using ZMod.stdAddChar_coe (N := q) (z : ℤ)



lemma stdAddChar_cancel_factor {g q : ℕ} [NeZero g] [NeZero q]
    [NeZero (g * q)] (c z : ℕ) :
    ZMod.stdAddChar ((g * c * z : ℕ) : ZMod (g * q)) =
      ZMod.stdAddChar ((c * z : ℕ) : ZMod q) := by
  rw [stdAddChar_natCast, stdAddChar_natCast]
  congr 1
  push_cast
  have hg : (g : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne g
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp

lemma reduced_modulus_pos (a u : ℕ) (hu : 0 < u) :
    0 < u / a.gcd u :=
  Nat.div_pos (Nat.gcd_le_right a hu) (Nat.gcd_pos_of_pos_right a hu)


def reducedFrequency (a u : ℕ) (hu : 0 < u) : (ZMod (u / a.gcd u))ˣ :=
  ZMod.unitOfCoprime (a / a.gcd u)
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a hu))

@[simp] lemma reducedFrequency_coe (a u : ℕ) (hu : 0 < u) :
    (reducedFrequency a u hu : ZMod (u / a.gcd u)) = (a / a.gcd u : ℕ) :=
  ZMod.coe_unitOfCoprime _ _



theorem stdAddChar_reduced (a u z : ℕ) (hu : 0 < u)
    [NeZero u] [NeZero (u / a.gcd u)] :
    ZMod.stdAddChar ((a * z : ℕ) : ZMod u) =
      ZMod.stdAddChar ((reducedFrequency a u hu : ZMod (u / a.gcd u)) *
        (z : ZMod (u / a.gcd u))) := by
  rw [reducedFrequency_coe, ← Nat.cast_mul]
  rw [stdAddChar_natCast, stdAddChar_natCast]
  congr 1
  have hgu : a.gcd u * (u / a.gcd u) = u :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right a u)
  have hga : a.gcd u * (a / a.gcd u) = a :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left a u)
  have hguC : (a.gcd u : ℂ) * ((u / a.gcd u : ℕ) : ℂ) = (u : ℂ) := by
    exact_mod_cast hgu
  have hgaC : (a.gcd u : ℂ) * ((a / a.gcd u : ℕ) : ℂ) = (a : ℂ) := by
    exact_mod_cast hga
  push_cast
  rw [← hguC, ← hgaC]
  have hg : (a.gcd u : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_right a hu).ne'
  have hq : ((u / a.gcd u : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (reduced_modulus_pos a u hu).ne'
  field_simp

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337



lemma norm_character_average_sub {ι : Type*} [Fintype ι]
    {u : ℕ} [NeZero u] (f : ι → ZMod u) (t : ZMod u) (D : ℂ) :
    ‖(∑ i : ι, ZMod.stdAddChar (f i - t)) / D‖ =
      ‖(∑ i : ι, ZMod.stdAddChar (f i)) / D‖ := by
  simp_rw [AddChar.map_sub_eq_div]
  rw [← Finset.sum_div, div_right_comm, norm_div, AddChar.norm_apply, div_one]




set_option maxHeartbeats 2000000 in
theorem exposed_prime_correlation_bound
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty)
    (s a u : ℕ) (hu : 0 < u) [NeZero u] [NeZero (u / a.gcd u)]
    (hsmall : ∀ w : Fin s → ↥P, (∏ i, (w i : ℕ)) < u / a.gcd u)
    (t : ZMod u) :
    ‖(∑ w₁ : Fin s → ↥P, ∑ w₂ : Fin s → ↥P,
      ZMod.stdAddChar
        (((a * (∏ i, (w₁ i : ℕ)) * (∏ i, (w₂ i : ℕ)) : ℕ) : ZMod u) - t)) /
        ((P.card : ℂ)^s)^2‖ ≤
      Real.sqrt ((u / a.gcd u : ℕ) : ℝ) *
        ((s.factorial : ℝ) / (P.card : ℝ)^s) := by
  have hshift :
      ‖(∑ w₁ : Fin s → ↥P, ∑ w₂ : Fin s → ↥P,
        ZMod.stdAddChar
          (((a * (∏ i, (w₁ i : ℕ)) * (∏ i, (w₂ i : ℕ)) : ℕ) : ZMod u) - t)) /
          ((P.card : ℂ)^s)^2‖ =
      ‖(∑ w₁ : Fin s → ↥P, ∑ w₂ : Fin s → ↥P,
        ZMod.stdAddChar
          ((a * (∏ i, (w₁ i : ℕ)) * (∏ i, (w₂ i : ℕ)) : ℕ) : ZMod u)) /
          ((P.card : ℂ)^s)^2‖ := by
    simp_rw [AddChar.map_sub_eq_div, ← Finset.sum_div]
    rw [div_right_comm, norm_div, AddChar.norm_apply, div_one]
  rw [hshift]
  have hp := prime_product_bilinear_average_bound P hP hne s
    (u / a.gcd u) hsmall (reducedFrequency a u hu)
  convert hp using 1
  refine congrArg (fun z : ℂ => ‖z / ((P.card : ℂ) ^ s) ^ 2‖) ?_
  apply Finset.sum_congr rfl
  intro w₁ _
  apply Finset.sum_congr rfl
  intro w₂ _
  rw [Nat.mul_assoc, stdAddChar_reduced a u _ hu, Nat.cast_mul, mul_assoc]
  simp only [Nat.cast_prod]



lemma sqrt_mul_atom_le_exp {q A V : ℝ}
    (hq : q ≤ Real.exp V) (hA : A ≤ Real.exp (-7 * V / 10)) (hA0 : 0 ≤ A) :
    Real.sqrt q * A ≤ Real.exp (-V / 5) := by
  have hsqrt : Real.sqrt q ≤ Real.exp (V / 2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le, ?_⟩
    have heq : Real.exp (V / 2) ^ 2 = Real.exp V := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [heq]
    exact hq
  calc
    _ ≤ Real.exp (V / 2) * Real.exp (-7 * V / 10) :=
      mul_le_mul hsqrt hA hA0 (Real.exp_pos _).le
    _ = Real.exp (-V / 5) := by
      rw [← Real.exp_add]
      congr 1
      ring



theorem exposed_prime_correlation_le_exp
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty)
    (s a u : ℕ) (hu : 0 < u) [NeZero u] [NeZero (u / a.gcd u)]
    (hsmall : ∀ w : Fin s → ↥P, (∏ i, (w i : ℕ)) < u / a.gcd u)
    (t : ZMod u) (V : ℝ) (huV : (u : ℝ) ≤ Real.exp V)
    (hatom : (s.factorial : ℝ) / (P.card : ℝ)^s ≤ Real.exp (-7 * V / 10)) :
    ‖(∑ w₁ : Fin s → ↥P, ∑ w₂ : Fin s → ↥P,
      ZMod.stdAddChar
        (((a * (∏ i, (w₁ i : ℕ)) * (∏ i, (w₂ i : ℕ)) : ℕ) : ZMod u) - t)) /
        ((P.card : ℂ)^s)^2‖ ≤ Real.exp (-V / 5) := by
  apply (exposed_prime_correlation_bound P hP hne s a u hu hsmall t).trans
  apply sqrt_mul_atom_le_exp _ hatom (by positivity)
  have hqu : ((u / a.gcd u : ℕ) : ℝ) ≤ (u : ℝ) := by
    exact_mod_cast Nat.div_le_self u (a.gcd u)
  exact hqu.trans huV

end Problem337

end

end OAI



namespace OAI
noncomputable section

namespace Problem337.RandomProducts



def freshLength (S V : ℝ) : ℕ := ⌊(3 / 4 : ℝ) * V / (100 * Real.log S)⌋₊

def blockLength (S : ℝ) : ℕ := ⌊S / Real.log S⌋₊

theorem freshLength_bounds {S V : ℝ} (hS : 1 < S)
    (hV : 100000 * Real.log S ≤ V) :
    (74 / 100 : ℝ) * V / (100 * Real.log S) ≤ freshLength S V ∧
    (freshLength S V : ℝ) ≤ (3 / 4 : ℝ) * V / (100 * Real.log S) := by
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hVpos : 0 < V := by nlinarith
  have hx : 0 ≤ (3 / 4 : ℝ) * V / (100 * Real.log S) := by positivity
  constructor
  · have hfloor := Nat.sub_one_lt_floor ((3 / 4 : ℝ) * V / (100 * Real.log S))
    dsimp [freshLength]
    have hdiff : (74 / 100 : ℝ) * V / (100 * Real.log S) ≤
        (3 / 4 : ℝ) * V / (100 * Real.log S) - 1 := by
      apply (le_sub_iff_add_le).mpr
      apply (le_div_iff₀ (by positivity : 0 < 100 * Real.log S)).mpr
      field_simp
      nlinarith
    linarith
  · exact Nat.floor_le hx

theorem freshLength_eight_le_blockLength {S V : ℝ} (hS : 1 < S)
    (hV : 100000 * Real.log S ≤ V) (hVS : V ≤ S) :
    8 * freshLength S V ≤ blockLength S := by
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hSpos : 0 < S := by linarith
  have hb : 2 ≤ S / Real.log S := by
    apply (le_div_iff₀ hlog).mpr
    nlinarith
  have hf := (freshLength_bounds hS hV).2
  have hfloor := Nat.sub_one_lt_floor (S / Real.log S)
  have hscale : (8 : ℝ) * freshLength S V ≤ (6 / 100 : ℝ) * (S / Real.log S) := by
    have := mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 8)
    have hdiv : V / Real.log S ≤ S / Real.log S := div_le_div_of_nonneg_right hVS hlog.le
    calc
      (8 : ℝ) * freshLength S V ≤ 8 * ((3 / 4 : ℝ) * V / (100 * Real.log S)) := this
      _ = (6 / 100 : ℝ) * (V / Real.log S) := by ring
      _ ≤ (6 / 100 : ℝ) * (S / Real.log S) := by gcongr
  have hreal : (8 : ℝ) * freshLength S V ≤ (blockLength S : ℝ) := by
    dsimp [blockLength]
    nlinarith
  exact_mod_cast hreal


theorem fresh_product_le_exp {S V : ℝ} (hS : 2 ≤ S)
    (hV : 100000 * Real.log S ≤ V) :
    (2 * S ^ 100) ^ freshLength S V ≤ Real.exp ((4 / 5 : ℝ) * V) := by
  have hSone : 1 < S := by linarith
  have hSpos : 0 < S := by linarith
  have hlog : 0 < Real.log S := Real.log_pos hSone
  have hVpos : 0 < V := by nlinarith
  have hlogtwo : Real.log 2 ≤ Real.log S := Real.log_le_log (by norm_num) hS
  have hf := (freshLength_bounds hSone hV).2
  have hcross := (le_div_iff₀ (by positivity : 0 < 100 * Real.log S)).mp hf
  apply (Real.log_le_iff_le_exp (by positivity : 0 < (2 * S ^ 100) ^ freshLength S V)).mp
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  have hs : (0 : ℝ) ≤ freshLength S V := Nat.cast_nonneg _
  have hlogscale := mul_le_mul_of_nonneg_left hlogtwo hs
  nlinarith


theorem fresh_factorial_atom_le_exp {S V : ℝ} (hS : 2 ≤ S)
    (hV : 100000 * Real.log S ≤ V) (hVS : V ≤ S) :
    ((freshLength S V).factorial : ℝ) / (S ^ 99) ^ freshLength S V ≤
      Real.exp (-(7 / 10 : ℝ) * V) := by
  have hSone : 1 < S := by linarith
  have hSpos : 0 < S := by linarith
  have hlog : 0 < Real.log S := Real.log_pos hSone
  have hVpos : 0 < V := by nlinarith
  have hloghalf : (1 / 2 : ℝ) ≤ Real.log S := by
    have htwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at htwo
    exact htwo.trans (Real.log_le_log (by norm_num) hS)
  obtain ⟨hflower, hfupper⟩ := freshLength_bounds hSone hV
  have hlo := (div_le_iff₀ (by positivity : 0 < 100 * Real.log S)).mp hflower
  have hhi := (le_div_iff₀ (by positivity : 0 < 100 * Real.log S)).mp hfupper
  have hsnonneg : (0 : ℝ) ≤ freshLength S V := Nat.cast_nonneg _
  have hs : (freshLength S V : ℝ) ≤ S := by
    have := mul_le_mul_of_nonneg_left hloghalf hsnonneg
    nlinarith
  have hfact : ((freshLength S V).factorial : ℝ) ≤ S ^ freshLength S V := by
    calc
      ((freshLength S V).factorial : ℝ) ≤
          (freshLength S V : ℝ) ^ freshLength S V := by
        exact_mod_cast Nat.factorial_le_pow (freshLength S V)
      _ ≤ S ^ freshLength S V := pow_le_pow_left₀ hsnonneg hs _
  have hfactlog := Real.log_le_log (by positivity : (0 : ℝ) < (freshLength S V).factorial) hfact
  rw [Real.log_pow] at hfactlog
  apply (Real.log_le_iff_le_exp (by positivity :
    0 < ((freshLength S V).factorial : ℝ) / (S ^ 99) ^ freshLength S V)).mp
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  nlinarith


theorem freshLength_pos {S V : ℝ} (hS : 1 < S)
    (hV : 100000 * Real.log S ≤ V) :
    1 ≤ freshLength S V := by
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hlo := (freshLength_bounds hS hV).1
  have hcross := (div_le_iff₀ (by positivity : 0 < 100 * Real.log S)).mp hlo
  by_contra h
  have hz : freshLength S V = 0 := by omega
  rw [hz] at hcross
  norm_num at hcross
  nlinarith


theorem fresh_factorial_atom_of_card {S V : ℝ} (P : ℕ) (hS : 2 ≤ S)
    (hV : 100000 * Real.log S ≤ V) (hVS : V ≤ S)
    (hP : S ^ 99 ≤ (P : ℝ)) :
    ((freshLength S V).factorial : ℝ) / (P : ℝ) ^ freshLength S V ≤
      Real.exp (-(7 / 10 : ℝ) * V) := by
  calc
    ((freshLength S V).factorial : ℝ) / (P : ℝ) ^ freshLength S V ≤
        ((freshLength S V).factorial : ℝ) / (S ^ 99) ^ freshLength S V := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hP _
    _ ≤ Real.exp (-(7 / 10 : ℝ) * V) := fresh_factorial_atom_le_exp hS hV hVS



theorem fresh_samples_product_le_exp {S V : ℝ} (hS : 2 ≤ S)
    (hV : 100000 * Real.log S ≤ V)
    (p : Fin (freshLength S V) → ℕ)
    (hp : ∀ i, (p i : ℝ) ≤ 2 * S ^ 100) :
    ((∏ i, p i : ℕ) : ℝ) ≤ Real.exp ((4 / 5 : ℝ) * V) := by
  calc
    ((∏ i, p i : ℕ) : ℝ) = ∏ i, (p i : ℝ) := by norm_cast
    _ ≤ ∏ _i : Fin (freshLength S V), (2 * S ^ 100) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun index _ => hp index)
    _ = (2 * S ^ 100) ^ freshLength S V := by simp
    _ ≤ Real.exp ((4 / 5 : ℝ) * V) := fresh_product_le_exp hS hV


def badGcdThreshold (S V : ℝ) : ℕ := ⌈(2 / 25 : ℝ) * V / (101 * Real.log S)⌉₊

theorem bad_gcd_implies_many_hits {S V G Q : ℝ} (B : ℕ)
    (hS : 1 < S) (hV : 0 ≤ V) (hG : 0 < G) (hQ : 0 < Q)
    (hproduct : G * Q = Real.exp V)
    (hsmall : Q < Real.exp ((9 / 10 : ℝ) * V))
    (hbound : G ≤ Real.exp (V / 200) * (S ^ 101) ^ B) :
    badGcdThreshold S V ≤ B := by
  have hSpos : 0 < S := by linarith
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hlogs : Real.log G + Real.log Q = V := by
    rw [← Real.log_mul hG.ne' hQ.ne', hproduct, Real.log_exp]
  have hQlog := Real.log_lt_log hQ hsmall
  rw [Real.log_exp] at hQlog
  have hGlog := Real.log_le_log hG hbound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_pow, Real.log_pow] at hGlog
  push_cast at hGlog
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (by positivity : 0 < 101 * Real.log S)).mpr
  nlinarith



set_option maxRecDepth 8192 in
theorem hit_tail_parameter_bound {S V : ℝ} (hS : 1 < S) (hV : 0 ≤ V)
    (m H P k : ℕ) (hm : (m : ℝ) ≤ S) (hH : (H : ℝ) ≤ S)
    (hP : S ^ 99 ≤ (P : ℝ))
    (hk : badGcdThreshold S V ≤ k) :
    ((m : ℝ) * (H : ℝ) / (P : ℝ)) ^ k ≤ Real.exp (-(1 / 20 : ℝ) * V) := by
  have hSpos : 0 < S := by linarith
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hPpos : 0 < (P : ℝ) := lt_of_lt_of_le (by positivity) hP
  have hnum : (m : ℝ) * (H : ℝ) ≤ S ^ 2 := by
    nlinarith [mul_le_mul hm hH (Nat.cast_nonneg H) hSpos.le]
  have hbase : (m : ℝ) * (H : ℝ) / (P : ℝ) ≤ S ^ 2 / S ^ 99 := by
    calc
      (m : ℝ) * (H : ℝ) / (P : ℝ) ≤ S ^ 2 / (P : ℝ) :=
        div_le_div_of_nonneg_right hnum hPpos.le
      _ ≤ S ^ 2 / S ^ 99 := div_le_div_of_nonneg_left (by positivity) (by positivity) hP
  have hkreal : (2 / 25 : ℝ) * V / (101 * Real.log S) ≤ (k : ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hcross := (div_le_iff₀ (by positivity : 0 < 101 * Real.log S)).mp hkreal
  calc
    ((m : ℝ) * (H : ℝ) / (P : ℝ)) ^ k ≤ (S ^ 2 / S ^ 99) ^ k :=
      pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ Real.exp (-(1 / 20 : ℝ) * V) := by
      apply (Real.log_le_iff_le_exp (by positivity : 0 < (S ^ 2 / S ^ 99) ^ k)).mp
      rw [Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      nlinarith

theorem blockLength_le_self {S : ℝ} (hS : Real.exp 1 ≤ S) :
    (blockLength S : ℝ) ≤ S := by
  have hSpos : 0 < S := lt_of_lt_of_le (Real.exp_pos _) hS
  have hlog : 1 ≤ Real.log S := by
    have := Real.log_le_log (Real.exp_pos 1) hS
    simpa using this
  calc
    (blockLength S : ℝ) ≤ S / Real.log S := Nat.floor_le (by positivity)
    _ ≤ S := div_le_self hSpos.le hlog



theorem fresh_samples_product_lt_modulus {S V : ℝ} (hS : 2 ≤ S)
    (hV : 100000 * Real.log S ≤ V) (q : ℕ)
    (hq : Real.exp ((9 / 10 : ℝ) * V) ≤ (q : ℝ))
    (p : Fin (freshLength S V) → ℕ)
    (hp : ∀ i, (p i : ℝ) ≤ 2 * S ^ 100) :
    (∏ i, p i) < q := by
  have hlog : 0 < Real.log S := Real.log_pos (by linarith)
  have hVpos : 0 < V := by nlinarith
  have hreal : ((∏ i, p i : ℕ) : ℝ) < (q : ℝ) := by
    calc
      ((∏ i, p i : ℕ) : ℝ) ≤ Real.exp ((4 / 5 : ℝ) * V) :=
        fresh_samples_product_le_exp hS hV p hp
      _ < Real.exp ((9 / 10 : ℝ) * V) := Real.exp_lt_exp.mpr (by nlinarith)
      _ ≤ (q : ℝ) := hq
  exact_mod_cast hreal


theorem bilinear_atom_parameter_bound {S V : ℝ} (P q : ℕ) (hS : 2 ≤ S)
    (hV : 100000 * Real.log S ≤ V) (hVS : V ≤ S)
    (hP : S ^ 99 ≤ (P : ℝ)) (hq : (q : ℝ) ≤ Real.exp V) :
    Real.sqrt (q : ℝ) * (((freshLength S V).factorial : ℝ) /
      (P : ℝ) ^ freshLength S V) ≤ Real.exp (-(1 / 5 : ℝ) * V) := by
  have hsqrt : Real.sqrt (q : ℝ) ≤ Real.exp (V / 2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le, ?_⟩
    calc
      (q : ℝ) ≤ Real.exp V := hq
      _ = Real.exp (V / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  calc
    Real.sqrt (q : ℝ) * (((freshLength S V).factorial : ℝ) /
        (P : ℝ) ^ freshLength S V) ≤
        Real.exp (V / 2) * Real.exp (-(7 / 10 : ℝ) * V) :=
      mul_le_mul hsqrt (fresh_factorial_atom_of_card P hS hV hVS hP)
        (by positivity) (by positivity)
    _ = Real.exp (-(1 / 5 : ℝ) * V) := by
      rw [← Real.exp_add]
      congr 1
      ring



theorem three_errors_le_final_scale {m V w : ℝ}
    (hwm : w ≤ m) (hwV : w ≤ V) (hw : 50 ≤ w) :
    Real.exp (-m / 16) + Real.exp (-V / 20) + Real.exp (-V / 5) ≤
      Real.exp (-w / 100) := by
  have h₁ : Real.exp (-m / 16) ≤ Real.exp (-w / 20) :=
    Real.exp_le_exp.mpr (by linarith)
  have h₂ : Real.exp (-V / 20) ≤ Real.exp (-w / 20) :=
    Real.exp_le_exp.mpr (by linarith)
  have h₃ : Real.exp (-V / 5) ≤ Real.exp (-w / 20) :=
    Real.exp_le_exp.mpr (by linarith)
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by
    convert Real.add_one_le_exp 2 using 1; norm_num
  calc
    Real.exp (-m / 16) + Real.exp (-V / 20) + Real.exp (-V / 5) ≤
        3 * Real.exp (-w / 20) := by linarith
    _ ≤ Real.exp 2 * Real.exp (-w / 20) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
    _ = Real.exp (2 - w / 20) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-w / 100) := Real.exp_le_exp.mpr (by linarith)



theorem fresh_samples_powerBound_le_exp {S V : ℝ} (hS : 1 < S)
    (hV : 100000 * Real.log S ≤ V)
    (p : Fin (freshLength S V) → ℕ)
    (hp : ∀ i, (p i : ℝ) ≤ S ^ 101) :
    ((∏ i, p i : ℕ) : ℝ) ≤ Real.exp ((4 / 5 : ℝ) * V) := by
  have hSpos : 0 < S := by linarith
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hVpos : 0 < V := by nlinarith
  have hf := (freshLength_bounds hS hV).2
  have hcross := (le_div_iff₀ (by positivity : 0 < 100 * Real.log S)).mp hf
  calc
    ((∏ i, p i : ℕ) : ℝ) = ∏ i, (p i : ℝ) := by norm_cast
    _ ≤ ∏ _i : Fin (freshLength S V), S ^ 101 :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun index _ => hp index)
    _ = (S ^ 101) ^ freshLength S V := by simp
    _ ≤ Real.exp ((4 / 5 : ℝ) * V) := by
      apply (Real.log_le_iff_le_exp (by positivity : 0 < (S ^ 101) ^ freshLength S V)).mp
      rw [Real.log_pow, Real.log_pow]
      push_cast
      nlinarith

theorem fresh_samples_powerBound_lt_modulus {S V : ℝ} (hS : 1 < S)
    (hV : 100000 * Real.log S ≤ V) (q : ℕ)
    (hq : Real.exp ((9 / 10 : ℝ) * V) ≤ (q : ℝ))
    (p : Fin (freshLength S V) → ℕ)
    (hp : ∀ i, (p i : ℝ) ≤ S ^ 101) :
    (∏ i, p i) < q := by
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hVpos : 0 < V := by nlinarith
  have hreal : ((∏ i, p i : ℕ) : ℝ) < (q : ℝ) := by
    calc
      ((∏ i, p i : ℕ) : ℝ) ≤ Real.exp ((4 / 5 : ℝ) * V) :=
        fresh_samples_powerBound_le_exp hS hV p hp
      _ < Real.exp ((9 / 10 : ℝ) * V) := Real.exp_lt_exp.mpr (by nlinarith)
      _ ≤ (q : ℝ) := hq
  exact_mod_cast hreal


theorem fresh_coordinates_fit {S V : ℝ} (hS : 1 < S)
    (hV : 100000 * Real.log S ≤ V) (hVS : V ≤ S)
    (B : ℕ) (hB : blockLength S ≤ 4 * B) :
    2 * freshLength S V ≤ B := by
  have := freshLength_eight_le_blockLength hS hV hVS
  omega

theorem blockLength_large {S V : ℝ} (hS : 1 < S)
    (hV : 100000 * Real.log S ≤ V) (hVS : V ≤ S) :
    100000 ≤ blockLength S := by
  apply Nat.le_floor
  apply (le_div_iff₀ (Real.log_pos hS)).mpr
  norm_num
  linarith



theorem random_errors_le_final_scale {S V : ℝ} (hS : 2 ≤ S)
    (hV : 100000 * Real.log S ≤ V) (hVS : V ≤ S) :
    Real.exp (-(blockLength S : ℝ) / 16) + Real.exp (-V / 20) +
      Real.exp (-V / 5) ≤ Real.exp (-min (blockLength S : ℝ) V / 100) := by
  apply three_errors_le_final_scale (min_le_left _ _) (min_le_right _ _)
  apply le_min
  · have := blockLength_large (by linarith : 1 < S) hV hVS
    have : (100000 : ℝ) ≤ blockLength S := by exact_mod_cast this
    linarith
  · have htwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at htwo
    have hlog := htwo.trans (Real.log_le_log (by norm_num) hS)
    nlinarith

end Problem337.RandomProducts

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337.RandomProducts




theorem correlation_of_exposed_products
    {Ω E A B : Type*} [Fintype Ω] [Fintype E] [Fintype A] [Fintype B]
    [Nonempty E] [Nonempty A] [Nonempty B]
    (e : Ω ≃ E × (A × B)) (pI pJ : Ω → ℕ)
    (U V : E → ℕ) (f : A → ℕ) (g : B → ℕ)
    (hI : ∀ c a b, pI (e.symm (c, (a, b))) = U c * f a * g b)
    (hJ : ∀ c a b, pJ (e.symm (c, (a, b))) = V c)
    (u l : ℕ) [NeZero u] (bad : Finset E) (ε δ : ℝ) (hδ : 0 ≤ δ)
    (hbad : (bad.card : ℝ) / Fintype.card E ≤ ε)
    (hgood : ∀ c, c ∉ bad →
      ‖𝔼 a : A, 𝔼 b : B,
        ZMod.stdAddChar (((l * U c * f a * g b : ℕ) : ZMod u) -
          ((l * V c : ℕ) : ZMod u))‖ ≤ δ) :
    ‖𝔼 ω : Ω, ZMod.stdAddChar (((l * pI ω : ℕ) : ZMod u) -
      ((l * pJ ω : ℕ) : ZMod u))‖ ≤ ε + δ := by
  have h := exposure_average_norm_bound e
    (fun ω : Ω => ZMod.stdAddChar (((l * pI ω : ℕ) : ZMod u) -
      ((l * pJ ω : ℕ) : ZMod u))) bad δ hδ
    (fun ω => (AddChar.norm_apply _ _).le) ?_
  · exact h.trans (by linarith)
  · intro c hc
    rw [show (𝔼 ab : A × B,
        ZMod.stdAddChar (((l * pI (e.symm (c, ab)) : ℕ) : ZMod u) -
          ((l * pJ (e.symm (c, ab)) : ℕ) : ZMod u))) =
        𝔼 a : A, 𝔼 b : B,
          ZMod.stdAddChar (((l * pI (e.symm (c, (a,b))) : ℕ) : ZMod u) -
            ((l * pJ (e.symm (c, (a,b))) : ℕ) : ZMod u)) by
      exact Finset.expect_product Finset.univ Finset.univ _]
    simp_rw [hI, hJ, ← Nat.mul_assoc]
    exact hgood c hc

end Problem337.RandomProducts

end

end OAI



namespace OAI
open scoped BigOperators

namespace Problem337.RandomProducts

variable {α : Type*} [DecidableEq α]


def sampleWords (P : Finset α) (t : ℕ) : Finset (Fin t → α) :=
  Fintype.piFinset (fun _ => P)


def hitWords (P H : Finset α) (t k : ℕ) : Finset (Fin t → α) :=
  (sampleWords P t).filter (fun f => k ≤ (Finset.univ.filter (fun i => f i ∈ H)).card)


def hitCylinder (P H : Finset α) {t : ℕ} (T : Finset (Fin t)) : Finset (Fin t → α) :=
  Fintype.piFinset (fun i => if i ∈ T then H else P)

omit [DecidableEq α] in
theorem card_hitCylinder (P H : Finset α) {t : ℕ} (T : Finset (Fin t)) :
    (hitCylinder P H T).card = H.card ^ T.card * P.card ^ (t - T.card) := by
  classical
  rw [hitCylinder, Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hc : (Finset.univ.filter (fun i : Fin t => i ∉ T)).card = t - T.card := by
    simpa only [Finset.card_compl, Fintype.card_fin] using congrArg Finset.card
      (show (Finset.univ.filter (fun i : Fin t => i ∉ T)) = Tᶜ by ext; simp)
  rw [hc]


theorem card_hitWords_le (P H : Finset α) (t k : ℕ) :
    (hitWords P H t k).card ≤ t.choose k * H.card ^ k * P.card ^ (t - k) := by
  classical
  have hcover : hitWords P H t k ⊆
      (Finset.univ.powersetCard k).biUnion (hitCylinder P H) := by
    intro f hf
    obtain ⟨hfP, hfk⟩ := Finset.mem_filter.mp hf
    obtain ⟨T, hT, hTk⟩ := Finset.exists_subset_card_eq hfk
    apply Finset.mem_biUnion.mpr
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTk⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ T
    · simp only [ite_eq_left hi]
      exact (Finset.mem_filter.mp (hT hi)).2
    · simp only [ite_eq_right hi]
      exact Fintype.mem_piFinset.mp hfP i
  calc
    (hitWords P H t k).card ≤
        ((Finset.univ.powersetCard k).biUnion (hitCylinder P H)).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ T ∈ Finset.univ.powersetCard k, (hitCylinder P H T).card :=
      Finset.card_biUnion_le
    _ = ∑ _T ∈ Finset.univ.powersetCard k, H.card ^ k * P.card ^ (t - k) := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [card_hitCylinder, (Finset.mem_powersetCard.mp hT).2]
    _ = t.choose k * H.card ^ k * P.card ^ (t - k) := by
      simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      ring


theorem hit_probability_le (P H : Finset α) (t k : ℕ) (hP : P.Nonempty) :
    ((hitWords P H t k).card : ℝ) / (P.card : ℝ) ^ t ≤
      ((t : ℝ) * (H.card : ℝ) / (P.card : ℝ)) ^ k := by
  have hPpos : 0 < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hP
  by_cases hk : k ≤ t
  · have hcard : (hitWords P H t k).card ≤ t ^ k * H.card ^ k * P.card ^ (t - k) :=
      (card_hitWords_le P H t k).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow t k)))
    have hcardR : ((hitWords P H t k).card : ℝ) ≤
        (t : ℝ) ^ k * (H.card : ℝ) ^ k * (P.card : ℝ) ^ (t - k) := by
      exact_mod_cast hcard
    calc
      ((hitWords P H t k).card : ℝ) / (P.card : ℝ) ^ t ≤
          ((t : ℝ) ^ k * (H.card : ℝ) ^ k * (P.card : ℝ) ^ (t - k)) /
            (P.card : ℝ) ^ t := div_le_div_of_nonneg_right hcardR (by positivity)
      _ = ((t : ℝ) * (H.card : ℝ) / (P.card : ℝ)) ^ k := by
        have hp : (P.card : ℝ) ^ t = (P.card : ℝ) ^ (t - k) * (P.card : ℝ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk]
        rw [hp, div_pow, mul_pow]
        field_simp
  · have hgt : t < k := Nat.lt_of_not_ge hk
    have hzero : (hitWords P H t k).card = 0 := by
      have h := card_hitWords_le P H t k
      simpa [Nat.choose_eq_zero_of_lt hgt] using h
    rw [hzero]
    simp only [Nat.cast_zero, zero_div]
    positivity



theorem gcd_prod_dvd_hit_prod (s : Finset α) (p : α → ℕ) (u : ℕ)
    (hprime : ∀ i ∈ s, Nat.Prime (p i)) :
    Nat.gcd u (∏ i ∈ s, p i) ∣ ∏ i ∈ s, if p i ∣ u then p i else 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hpa := hprime a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, Nat.Prime (p i) := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine (Nat.gcd_mul_right_dvd_mul_gcd u (p a) (∏ i ∈ s, p i)).trans ?_
    apply Nat.mul_dvd_mul _ (ih hps)
    by_cases h : p a ∣ u
    · simp only [ite_eq_left h]
      exact Nat.gcd_dvd_right u (p a)
    · simp only [ite_eq_right h]
      have hpco : (p a).Coprime u := hpa.coprime_iff_not_dvd.mpr h
      rw [Nat.gcd_comm, hpco.gcd_eq_one]


theorem gcd_prod_le_pow_hit_count (s : Finset α) (p : α → ℕ) (u B : ℕ)
    (hprime : ∀ i ∈ s, Nat.Prime (p i)) (hB : ∀ i ∈ s, p i ≤ B) :
    Nat.gcd u (∏ i ∈ s, p i) ≤ B ^ (s.filter (fun i => p i ∣ u)).card := by
  classical
  have hpos : 0 < ∏ i ∈ s, if p i ∣ u then p i else 1 := by
    apply Finset.prod_pos
    intro i hi
    split_ifs
    · exact (hprime i hi).pos
    · exact Nat.zero_lt_one
  calc
    Nat.gcd u (∏ i ∈ s, p i) ≤ ∏ i ∈ s, if p i ∣ u then p i else 1 :=
      Nat.le_of_dvd hpos (gcd_prod_dvd_hit_prod s p u hprime)
    _ = ∏ i ∈ s with p i ∣ u, p i := (Finset.prod_filter _ _).symm
    _ ≤ ∏ _i ∈ s with p _i ∣ u, B := by
      apply Finset.prod_le_prod
      intro i hi
      exact hB i (Finset.mem_filter.mp hi).1
    _ = B ^ (s.filter (fun i => p i ∣ u)).card := Finset.prod_const _



theorem gcd_probability_le (P : Finset ℕ) (t k u B : ℕ)
    (hP : P.Nonempty) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hB : ∀ p ∈ P, p ≤ B) (hBone : 1 ≤ B) :
    (((sampleWords P t).filter (fun f =>
      B ^ (k - 1) < Nat.gcd u (∏ i, f i))).card : ℝ) / (P.card : ℝ) ^ t ≤
      ((t : ℝ) * ((P.filter (fun p => p ∣ u)).card : ℝ) / (P.card : ℝ)) ^ k := by
  classical
  have hsub : (sampleWords P t).filter (fun f =>
      B ^ (k - 1) < Nat.gcd u (∏ i, f i)) ⊆
      hitWords P (P.filter (fun p => p ∣ u)) t k := by
    intro f hf
    obtain ⟨hfP, hlarge⟩ := Finset.mem_filter.mp hf
    have hfp : ∀ i, f i ∈ P := Fintype.mem_piFinset.mp hfP
    apply Finset.mem_filter.mpr
    refine ⟨hfP, ?_⟩
    have heq : (Finset.univ.filter (fun i => f i ∈ P.filter (fun p => p ∣ u))) =
        (Finset.univ.filter (fun i => f i ∣ u)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfp i]
    rw [heq]
    by_contra hnot
    have hc : (Finset.univ.filter (fun i => f i ∣ u)).card ≤ k - 1 := by omega
    have hg := gcd_prod_le_pow_hit_count Finset.univ f u B
      (fun i _ => hprime (f i) (hfp i)) (fun i _ => hB (f i) (hfp i))
    exact hlarge.not_ge (hg.trans (pow_le_pow_right₀ hBone hc))
  calc
    _ ≤ ((hitWords P (P.filter (fun p => p ∣ u)) t k).card : ℝ) / (P.card : ℝ) ^ t := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ _ := hit_probability_le P (P.filter (fun p => p ∣ u)) t k hP




theorem hit_probability_le_exp (P H : Finset α) (t k : ℕ) (S V : ℝ)
    (hP : P.Nonempty) (hS : 1 < S) (hV : 0 ≤ V)
    (ht : (t : ℝ) ≤ S) (hH : (H.card : ℝ) ≤ S)
    (hsize : S ^ 99 ≤ (P.card : ℝ))
    (hk : 8 * V ≤ 10100 * (k : ℝ) * Real.log S) :
    ((hitWords P H t k).card : ℝ) / (P.card : ℝ) ^ t ≤ Real.exp (-V / 20) := by
  have hSpos : 0 < S := by linarith
  have hprod : (t : ℝ) * (H.card : ℝ) ≤ S ^ 2 := by
    simpa only [pow_two] using mul_le_mul ht hH (Nat.cast_nonneg H.card) hSpos.le
  have hbase : (t : ℝ) * (H.card : ℝ) / (P.card : ℝ) ≤ 1 / S ^ 97 := by
    calc
      (t : ℝ) * (H.card : ℝ) / (P.card : ℝ) ≤ S ^ 2 / S ^ 99 :=
        div_le_div₀ (by positivity) hprod (by positivity) hsize
      _ = 1 / S ^ 97 := by
        rw [show (99 : ℕ) = 2 + 97 from rfl, pow_add]
        field_simp
  calc
    ((hitWords P H t k).card : ℝ) / (P.card : ℝ) ^ t ≤
        ((t : ℝ) * (H.card : ℝ) / (P.card : ℝ)) ^ k := hit_probability_le P H t k hP
    _ ≤ (1 / S ^ 97) ^ k := pow_le_pow_left₀ (by positivity) hbase k
    _ = Real.exp (-((97 * k : ℕ) : ℝ) * Real.log S) := by
      rw [one_div_pow, ← pow_mul, neg_mul, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log hSpos]
      simp only [one_div]
    _ ≤ Real.exp (-V / 20) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith

end Problem337.RandomProducts

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


theorem prime_gcd_eq_hit_gcd {ι : Type*} (s : Finset ι) (p : ι → ℕ) (u : ℕ)
    (hp : ∀ i ∈ s, Nat.Prime (p i)) :
    Nat.gcd (∏ i ∈ s, p i) u =
      Nat.gcd (∏ i ∈ s with p i ∣ u, p i) u := by
  classical
  have hcop : Nat.Coprime (∏ i ∈ s with ¬ p i ∣ u, p i) u := by
    apply Nat.Coprime.prod_left
    intro i hi
    obtain ⟨his, hnot⟩ := Finset.mem_filter.mp hi
    exact (hp i his).coprime_iff_not_dvd.mpr hnot
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun i => p i ∣ u) p]
  exact hcop.gcd_mul_right_cancel _

theorem prime_gcd_dvd_hit_product {ι : Type*} (s : Finset ι) (p : ι → ℕ) (u : ℕ)
    (hp : ∀ i ∈ s, Nat.Prime (p i)) :
    Nat.gcd (∏ i ∈ s, p i) u ∣ ∏ i ∈ s with p i ∣ u, p i := by
  classical
  rw [prime_gcd_eq_hit_gcd s p u hp]
  exact Nat.gcd_dvd_left _ _

theorem prime_gcd_le_hit_product {ι : Type*} (s : Finset ι) (p : ι → ℕ) (u : ℕ)
    (hp : ∀ i ∈ s, Nat.Prime (p i)) :
    Nat.gcd (∏ i ∈ s, p i) u ≤ ∏ i ∈ s with p i ∣ u, p i := by
  classical
  apply Nat.le_of_dvd _ (prime_gcd_dvd_hit_product s p u hp)
  exact Finset.prod_pos (fun i hi => (hp i (Finset.mem_filter.mp hi).1).pos)

theorem prime_gcd_le_pow_hit_count {ι : Type*} (s : Finset ι) (p : ι → ℕ) (u B : ℕ)
    (hp : ∀ i ∈ s, Nat.Prime (p i)) (hB : ∀ i ∈ s, p i ≤ B) :
    Nat.gcd (∏ i ∈ s, p i) u ≤ B ^ (s.filter (fun i => p i ∣ u)).card := by
  classical
  calc
    Nat.gcd (∏ i ∈ s, p i) u ≤ ∏ i ∈ s with p i ∣ u, p i :=
      prime_gcd_le_hit_product s p u hp
    _ ≤ ∏ _i ∈ s with p _i ∣ u, B :=
      Finset.prod_le_prod (fun i hi => hB i (Finset.mem_filter.mp hi).1)
    _ = B ^ (s.filter (fun i => p i ∣ u)).card := by simp



theorem prime_gcd_le_real_pow_hit_count {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (u : ℕ) (B : ℝ) (hp : ∀ i ∈ s, Nat.Prime (p i))
    (hB : ∀ i ∈ s, (p i : ℝ) ≤ B) :
    (Nat.gcd (∏ i ∈ s, p i) u : ℝ) ≤
      B ^ (s.filter (fun i => p i ∣ u)).card := by
  classical
  calc
    (Nat.gcd (∏ i ∈ s, p i) u : ℝ) ≤ (∏ i ∈ s with p i ∣ u, p i : ℕ) := by
      exact_mod_cast prime_gcd_le_hit_product s p u hp
    _ = ∏ i ∈ s with p i ∣ u, (p i : ℝ) := by push_cast; rfl
    _ ≤ ∏ _i ∈ s with p _i ∣ u, B := by
      apply Finset.prod_le_prod₀
      · intro i hi
        positivity
      · intro i hi
        exact hB i (Finset.mem_filter.mp hi).1
    _ = B ^ (s.filter (fun i => p i ∣ u)).card := by simp


theorem hit_count_large_of_gcd_large {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (u : ℕ) {B x : ℝ} (hp : ∀ i ∈ s, Nat.Prime (p i))
    (hB : ∀ i ∈ s, (p i : ℝ) ≤ B) (hB1 : 1 < B) (hx : 0 < x)
    (hlarge : x < (Nat.gcd (∏ i ∈ s, p i) u : ℝ)) :
    Real.log x / Real.log B < ((s.filter (fun i => p i ∣ u)).card : ℝ) := by
  classical
  have hlt := hlarge.trans_le (prime_gcd_le_real_pow_hit_count s p u B hp hB)
  have hlog := Real.log_lt_log hx hlt
  rw [Real.log_pow] at hlog
  exact (div_lt_iff₀ (Real.log_pos hB1)).2 hlog

end Problem337

end

end OAI



namespace OAI
open scoped BigOperators

namespace Problem337


theorem gcd_prod_dvd_prod_gcd {ι : Type*} (s : Finset ι) (p : ι → ℕ) (u : ℕ) :
    Nat.gcd (∏ i ∈ s, p i) u ∣ ∏ i ∈ s, Nat.gcd (p i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have h : Nat.gcd (p i * ∏ j ∈ s, p j) u ∣
          Nat.gcd (p i) u * Nat.gcd (∏ j ∈ s, p j) u := by
        simpa only [gcd_eq_nat_gcd, Nat.gcd_comm] using
          (gcd_mul_dvd_mul_gcd u (p i) (∏ j ∈ s, p j))
      exact h.trans (Nat.mul_dvd_mul_left _ ih)



theorem gcd_prime_product_dvd_hits {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (u : ℕ) (hp : ∀ i ∈ s, (p i).Prime) :
    Nat.gcd (∏ i ∈ s, p i) u ∣ ∏ i ∈ s.filter (fun i => p i ∣ u), p i := by
  classical
  have heq : (∏ i ∈ s, Nat.gcd (p i) u) =
      ∏ i ∈ s.filter (fun i => p i ∣ u), p i := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : p i ∣ u
    · simp [h, Nat.gcd_eq_left_iff_dvd.mpr h]
    · simp [h, ((hp i hi).coprime_iff_not_dvd.mpr h).gcd_eq_one]
  rw [← heq]
  exact gcd_prod_dvd_prod_gcd s p u


theorem gcd_prime_product_le_pow_hits {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (u B : ℕ) (hp : ∀ i ∈ s, (p i).Prime) (hB : ∀ i ∈ s, p i ≤ B) :
    Nat.gcd (∏ i ∈ s, p i) u ≤ B ^ (s.filter (fun i => p i ∣ u)).card := by
  classical
  have hpos : 0 < ∏ i ∈ s.filter (fun i => p i ∣ u), p i := by
    apply Finset.prod_pos
    intro i hi
    exact (hp i (Finset.mem_filter.mp hi).1).pos
  apply (Nat.le_of_dvd hpos (gcd_prime_product_dvd_hits s p u hp)).trans
  apply Finset.prod_le_pow_card
  intro i hi
  exact hB i (Finset.mem_filter.mp hi).1


theorem gcd_frequency_prime_product_le {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (u B l : ℕ) (hp : ∀ i ∈ s, (p i).Prime)
    (hB : ∀ i ∈ s, p i ≤ B) (hl : 0 < l) :
    Nat.gcd (l * ∏ i ∈ s, p i) u ≤ l * B ^ (s.filter (fun i => p i ∣ u)).card := by
  classical
  have hg : Nat.gcd (l * ∏ i ∈ s, p i) u ∣
      Nat.gcd l u * Nat.gcd (∏ i ∈ s, p i) u := by
    simpa only [gcd_eq_nat_gcd, Nat.gcd_comm] using
      gcd_mul_dvd_mul_gcd u l (∏ i ∈ s, p i)
  have hprod : 0 < ∏ i ∈ s, p i := Finset.prod_pos (fun i hi => (hp i hi).pos)
  have hpos : 0 < Nat.gcd l u * Nat.gcd (∏ i ∈ s, p i) u := by
    exact Nat.mul_pos (Nat.gcd_pos_of_pos_left u hl) (Nat.gcd_pos_of_pos_left u hprod)
  exact (Nat.le_of_dvd hpos hg).trans (Nat.mul_le_mul
    (Nat.gcd_le_left u hl) (gcd_prime_product_le_pow_hits s p u B hp hB))



theorem prime_divisor_population_pow_le (P : Finset ℕ) (u L : ℕ)
    (hu : 0 < u) (hp : ∀ p ∈ P, p.Prime) (hL : ∀ p ∈ P, L ≤ p) :
    L ^ (P.filter (fun p => p ∣ u)).card ≤ u := by
  have hsub : P.filter (fun p => p ∣ u) ⊆ u.primeFactors := by
    intro p h
    obtain ⟨hpP, hpu⟩ := Finset.mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨hp p hpP, hpu, hu.ne'⟩
  have hdvd : (∏ p ∈ P.filter (fun p => p ∣ u), p) ∣ u :=
    (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd u)
  calc
    L ^ (P.filter (fun p => p ∣ u)).card ≤
        ∏ p ∈ P.filter (fun p => p ∣ u), p := by
      apply Finset.pow_card_le_prod
      intro p h
      exact hL p (Finset.mem_filter.mp h).1
    _ ≤ u := Nat.le_of_dvd hu hdvd


theorem prime_divisor_population_log_le (P : Finset ℕ) (u L : ℕ)
    (hu : 0 < u) (hL1 : 1 < L)
    (hp : ∀ p ∈ P, p.Prime) (hL : ∀ p ∈ P, L ≤ p) :
    ((P.filter (fun p => p ∣ u)).card : ℝ) ≤
      Real.log (u : ℝ) / Real.log (L : ℝ) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hpow := prime_divisor_population_pow_le P u L hu hp hL
  have hreal : (L : ℝ) ^ (P.filter (fun p => p ∣ u)).card ≤ u := by
    exact_mod_cast hpow
  have hlog := Real.log_le_log (pow_pos hLpos _) hreal
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by exact_mod_cast hL1))).mpr hlog

end Problem337

end OAI





namespace OAI
open scoped BigOperators

namespace Problem337.RandomProducts



set_option maxRecDepth 8192 in
theorem large_gcd_probability_le_exp (P : Finset ℕ) (t u : ℕ) (S V : ℝ)
    (hP : P.Nonempty) (hS : 1 < S) (hV : 0 ≤ V)
    (hprime : ∀ p ∈ P, Nat.Prime p)
    (hmax : ∀ p ∈ P, (p : ℝ) ≤ S ^ 101)
    (ht : (t : ℝ) ≤ S) (hhits : ((P.filter (fun p => p ∣ u)).card : ℝ) ≤ S)
    (hsize : S ^ 99 ≤ (P.card : ℝ)) :
    (((sampleWords P t).filter (fun f =>
      Real.exp ((2 / 25 : ℝ) * V) < (Nat.gcd (∏ i, f i) u : ℝ))).card : ℝ) /
        (P.card : ℝ) ^ t ≤ Real.exp (-V / 20) := by
  classical
  let k : ℕ := ⌈((2 / 25 : ℝ) * V) / (101 * Real.log S)⌉₊
  let H := P.filter (fun p => p ∣ u)
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hk : ((2 / 25 : ℝ) * V) / (101 * Real.log S) ≤ (k : ℝ) := Nat.le_ceil _
  have hknum : 8 * V ≤ 10100 * (k : ℝ) * Real.log S := by
    have h := (div_le_iff₀ (by positivity : 0 < 101 * Real.log S)).mp hk
    nlinarith
  have hsub : (sampleWords P t).filter (fun f =>
      Real.exp ((2 / 25 : ℝ) * V) < (Nat.gcd (∏ i, f i) u : ℝ)) ⊆
      hitWords P H t k := by
    intro f hf
    obtain ⟨hfP, hlarge⟩ := Finset.mem_filter.mp hf
    have hfp : ∀ i, f i ∈ P := Fintype.mem_piFinset.mp hfP
    have hB : 1 < S ^ 101 := one_lt_pow₀ hS (by decide)
    have hcount := hit_count_large_of_gcd_large Finset.univ f u
      (fun i _ => hprime (f i) (hfp i)) (fun i _ => hmax (f i) (hfp i))
      hB (Real.exp_pos _) hlarge
    have hratio : ((2 / 25 : ℝ) * V) / (101 * Real.log S) <
        ((Finset.univ.filter (fun i => f i ∣ u)).card : ℝ) := by
      simpa only [Real.log_exp, Real.log_pow, Nat.cast_ofNat] using hcount
    have hkcount : k ≤ (Finset.univ.filter (fun i => f i ∣ u)).card :=
      Nat.ceil_le.mpr hratio.le
    apply Finset.mem_filter.mpr
    refine ⟨hfP, ?_⟩
    have heq : (Finset.univ.filter (fun i => f i ∈ H)) =
        (Finset.univ.filter (fun i => f i ∣ u)) := by
      ext i
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, hfp i]
    rw [heq]
    exact hkcount
  calc
    _ ≤ ((hitWords P H t k).card : ℝ) / (P.card : ℝ) ^ t := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ Real.exp (-V / 20) := hit_probability_le_exp P H t k S V hP hS hV ht hhits hsize hknum


theorem large_frequency_gcd_probability_le_exp (P : Finset ℕ) (t u l : ℕ) (S V : ℝ)
    (hP : P.Nonempty) (hS : 1 < S) (hV : 0 ≤ V)
    (hprime : ∀ p ∈ P, Nat.Prime p)
    (hmax : ∀ p ∈ P, (p : ℝ) ≤ S ^ 101)
    (ht : (t : ℝ) ≤ S) (hhits : ((P.filter (fun p => p ∣ u)).card : ℝ) ≤ S)
    (hsize : S ^ 99 ≤ (P.card : ℝ)) (hl : 0 < l)
    (hlbound : (l : ℝ) ≤ Real.exp (V / 200)) :
    (((sampleWords P t).filter (fun f =>
      Real.exp (V / 10) < (Nat.gcd (l * ∏ i, f i) u : ℝ))).card : ℝ) /
        (P.card : ℝ) ^ t ≤ Real.exp (-V / 20) := by
  classical
  have hsub : (sampleWords P t).filter (fun f =>
      Real.exp (V / 10) < (Nat.gcd (l * ∏ i, f i) u : ℝ)) ⊆
      (sampleWords P t).filter (fun f =>
      Real.exp ((2 / 25 : ℝ) * V) < (Nat.gcd (∏ i, f i) u : ℝ)) := by
    intro f hf
    obtain ⟨hfP, hlarge⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_filter.mpr ⟨hfP, ?_⟩
    have hfp : ∀ i, f i ∈ P := Fintype.mem_piFinset.mp hfP
    have hprod : 0 < ∏ i, f i := Finset.prod_pos (fun i _ => (hprime (f i) (hfp i)).pos)
    have hg : 0 < Nat.gcd (∏ i, f i) u := Nat.gcd_pos_of_pos_left u hprod
    have hdiv : Nat.gcd (l * ∏ i, f i) u ∣ l * Nat.gcd (∏ i, f i) u :=
      (Nat.gcd_mul_left_dvd_mul_gcd u l (∏ i, f i)).trans
        (Nat.mul_dvd_mul (Nat.gcd_dvd_left l u) dvd_rfl)
    have hnat := Nat.le_of_dvd (Nat.mul_pos hl hg) hdiv
    have hreal : (Nat.gcd (l * ∏ i, f i) u : ℝ) ≤
        (l : ℝ) * (Nat.gcd (∏ i, f i) u : ℝ) := by exact_mod_cast hnat
    by_contra hnot
    have hsmall := le_of_not_gt hnot
    have hcontr : (Nat.gcd (l * ∏ i, f i) u : ℝ) ≤ Real.exp (V / 10) := by
      calc
        _ ≤ (l : ℝ) * (Nat.gcd (∏ i, f i) u : ℝ) := hreal
        _ ≤ Real.exp (V / 200) * Real.exp ((2 / 25 : ℝ) * V) :=
          mul_le_mul hlbound hsmall (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (V / 200 + (2 / 25 : ℝ) * V) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (V / 10) := Real.exp_le_exp.mpr (by linarith)
    exact hlarge.not_ge hcontr
  calc
    _ ≤ (((sampleWords P t).filter (fun f =>
        Real.exp ((2 / 25 : ℝ) * V) < (Nat.gcd (∏ i, f i) u : ℝ))).card : ℝ) /
          (P.card : ℝ) ^ t := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ Real.exp (-V / 20) :=
      large_gcd_probability_le_exp P t u S V hP hS hV hprime hmax ht hhits hsize



theorem small_reduced_modulus_probability_le (P : Finset ℕ) (t u l : ℕ) (S V : ℝ)
    (hP : P.Nonempty) (hS : 1 < S) (hV : 0 ≤ V) (huexp : (u : ℝ) = Real.exp V)
    (hprime : ∀ p ∈ P, Nat.Prime p)
    (hmax : ∀ p ∈ P, (p : ℝ) ≤ S ^ 101)
    (ht : (t : ℝ) ≤ S) (hhits : ((P.filter (fun p => p ∣ u)).card : ℝ) ≤ S)
    (hsize : S ^ 99 ≤ (P.card : ℝ)) (hl : 0 < l)
    (hlbound : (l : ℝ) ≤ Real.exp (V / 200)) :
    (((sampleWords P t).filter (fun f =>
      ((u / Nat.gcd (l * ∏ i, f i) u : ℕ) : ℝ) < Real.exp (9 * V / 10))).card : ℝ) /
        (P.card : ℝ) ^ t ≤ Real.exp (-V / 20) := by
  classical
  have huR : 0 < (u : ℝ) := by rw [huexp]; exact Real.exp_pos _
  have hu : 0 < u := by exact_mod_cast huR
  have hsub : (sampleWords P t).filter (fun f =>
      ((u / Nat.gcd (l * ∏ i, f i) u : ℕ) : ℝ) < Real.exp (9 * V / 10)) ⊆
      (sampleWords P t).filter (fun f =>
      Real.exp (V / 10) < (Nat.gcd (l * ∏ i, f i) u : ℝ)) := by
    intro f hf
    obtain ⟨hfP, hsmall⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_filter.mpr ⟨hfP, ?_⟩
    have hg : 0 < Nat.gcd (l * ∏ i, f i) u := Nat.gcd_pos_of_pos_right _ hu
    have hgR : 0 < (Nat.gcd (l * ∏ i, f i) u : ℝ) := by exact_mod_cast hg
    rw [Nat.cast_div_charZero (Nat.gcd_dvd_right _ _), huexp] at hsmall
    have hmul := (div_lt_iff₀ hgR).mp hsmall
    by_contra hnot
    have hle := mul_le_mul_of_nonneg_left (le_of_not_gt hnot) (Real.exp_pos (9 * V / 10)).le
    have heq : Real.exp (9 * V / 10) * Real.exp (V / 10) = Real.exp V := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq] at hle
    exact hmul.not_ge hle
  calc
    _ ≤ (((sampleWords P t).filter (fun f =>
        Real.exp (V / 10) < (Nat.gcd (l * ∏ i, f i) u : ℝ))).card : ℝ) /
          (P.card : ℝ) ^ t := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ Real.exp (-V / 20) := large_frequency_gcd_probability_le_exp
      P t u l S V hP hS hV hprime hmax ht hhits hsize hl hlbound




theorem random_gcd_exception_bound (P : Finset ℕ) (t u l : ℕ) (S V : ℝ)
    (hP : P.Nonempty) (hS : 2 ≤ S) (hV : 0 ≤ V) (hVS : V ≤ S)
    (huexp : (u : ℝ) = Real.exp V) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hinterval : ∀ p ∈ P, S ^ 100 ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * S ^ 100)
    (ht : (t : ℝ) ≤ S) (hsize : S ^ 99 ≤ (P.card : ℝ)) (hl : 0 < l)
    (hlbound : (l : ℝ) ≤ Real.exp (V / 200)) :
    (((sampleWords P t).filter (fun f =>
      ((u / Nat.gcd (l * ∏ i, f i) u : ℕ) : ℝ) < Real.exp (9 * V / 10))).card : ℝ) /
        (P.card : ℝ) ^ t ≤ Real.exp (-V / 20) := by
  have hS1 : 1 < S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hmax : ∀ p ∈ P, (p : ℝ) ≤ S ^ 101 := by
    intro p hp
    calc
      (p : ℝ) ≤ 2 * S ^ 100 := (hinterval p hp).2
      _ ≤ S * S ^ 100 := mul_le_mul_of_nonneg_right hS (by positivity)
      _ = S ^ 101 := by rw [pow_succ]; ring
  have hmin : ∀ p ∈ P, 3 ≤ p := by
    intro p hp
    have hpow : (4 : ℝ) ≤ S ^ 100 := by
      calc
        4 = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hS 2
        _ ≤ S ^ 100 := pow_le_pow_right₀ hS1.le (by norm_num)
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by linarith [(hinterval p hp).1]
    exact_mod_cast hpR
  have huR : 0 < (u : ℝ) := by rw [huexp]; exact Real.exp_pos _
  have hu : 0 < u := by exact_mod_cast huR
  have hlog3 : 1 ≤ Real.log 3 := by
    have h := Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
    simpa only [Real.log_exp] using h
  have hpop := prime_divisor_population_log_le P u 3 hu (by norm_num) hprime hmin
  have hhits : ((P.filter (fun p => p ∣ u)).card : ℝ) ≤ S := by
    rw [huexp, Real.log_exp] at hpop
    exact hpop.trans ((div_le_self hV hlog3).trans hVS)
  exact small_reduced_modulus_probability_le P t u l S V hP hS1 hV huexp
    hprime hmax ht hhits hsize hl hlbound




theorem random_gcd_exception_bound_wide (P : Finset ℕ) (t u l : ℕ) (S V : ℝ)
    (hP : P.Nonempty) (hS : 2 ≤ S) (hV : 0 ≤ V) (hVS : V ≤ S)
    (huexp : (u : ℝ) = Real.exp V) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hinterval : ∀ p ∈ P, S ^ 100 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S ^ 101)
    (ht : (t : ℝ) ≤ S) (hsize : S ^ 99 ≤ (P.card : ℝ)) (hl : 0 < l)
    (hlbound : (l : ℝ) ≤ Real.exp (V / 200)) :
    (((sampleWords P t).filter (fun f =>
      ((u / Nat.gcd (l * ∏ i, f i) u : ℕ) : ℝ) < Real.exp (9 * V / 10))).card : ℝ) /
        (P.card : ℝ) ^ t ≤ Real.exp (-V / 20) := by
  have hS1 : 1 < S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hmax : ∀ p ∈ P, (p : ℝ) ≤ S ^ 101 := fun p hp => (hinterval p hp).2
  have hmin : ∀ p ∈ P, 3 ≤ p := by
    intro p hp
    have hpow : (4 : ℝ) ≤ S ^ 100 := by
      calc
        4 = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hS 2
        _ ≤ S ^ 100 := pow_le_pow_right₀ hS1.le (by norm_num)
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by linarith [(hinterval p hp).1]
    exact_mod_cast hpR
  have huR : 0 < (u : ℝ) := by rw [huexp]; exact Real.exp_pos _
  have hu : 0 < u := by exact_mod_cast huR
  have hlog3 : 1 ≤ Real.log 3 := by
    have h := Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
    simpa only [Real.log_exp] using h
  have hpop := prime_divisor_population_log_le P u 3 hu (by norm_num) hprime hmin
  have hhits : ((P.filter (fun p => p ∣ u)).card : ℝ) ≤ S := by
    rw [huexp, Real.log_exp] at hpop
    exact hpop.trans ((div_le_self hV hlog3).trans hVS)
  exact small_reduced_modulus_probability_le P t u l S V hP hS1 hV huexp
    hprime hmax ht hhits hsize hl hlbound

end Problem337.RandomProducts

end OAI



namespace OAI
open scoped BigOperators

namespace Problem337.RandomProducts


theorem typed_sample_event_card {α : Type*} [DecidableEq α]
    (P : Finset α) (t : ℕ) (R : (Fin t → α) → Prop) [DecidablePred R] :
    Fintype.card {f : Fin t → P // R (fun i => (f i : α))} =
      ((sampleWords P t).filter R).card := by
  classical
  let E : {f : Fin t → P // R (fun i => (f i : α))} ≃
      {f : Fin t → α // f ∈ (sampleWords P t).filter R} := {
    toFun := fun f => ⟨fun i => (f.1 i : α), Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr (fun i => (f.1 i).property), f.2⟩⟩
    invFun := fun f => ⟨fun i => ⟨f.1 i,
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp f.2).1 i⟩,
      (Finset.mem_filter.mp f.2).2⟩
    left_inv := by
      intro f
      apply Subtype.ext
      funext i
      apply Subtype.ext
      rfl
    right_inv := by
      intro f
      apply Subtype.ext
      rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr E


theorem typed_product_event_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset ℕ) (R : ℕ → Prop) [DecidablePred R] :
    Fintype.card {f : ι → P // R (∏ i, (f i : ℕ))} =
      ((sampleWords P (Fintype.card ι)).filter (fun f => R (∏ i, f i))).card := by
  classical
  let e := Fintype.equivFin ι
  let E : (ι → P) ≃ (Fin (Fintype.card ι) → P) := Equiv.piCongrLeft' (fun _ => P) e
  have hprod : ∀ f : ι → P, (∏ j, ((E f) j : ℕ)) = ∏ i, (f i : ℕ) := by
    intro f
    change (∏ j, (f (e.symm j) : ℕ)) = ∏ i, (f i : ℕ)
    exact e.symm.prod_comp (fun i => (f i : ℕ))
  have hcard : Fintype.card {f : ι → P // R (∏ i, (f i : ℕ))} =
      Fintype.card {f : Fin (Fintype.card ι) → P // R (∏ i, (f i : ℕ))} := by
    apply Fintype.card_congr
    exact E.subtypeEquiv (fun f => by rw [hprod])
  exact hcard.trans (typed_sample_event_card P (Fintype.card ι) (fun f => R (∏ i, f i)))


theorem typed_product_event_probability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset ℕ) (R : ℕ → Prop) [DecidablePred R] :
    (Fintype.card {f : ι → P // R (∏ i, (f i : ℕ))} : ℝ) /
        (Fintype.card (ι → P) : ℝ) =
      (((sampleWords P (Fintype.card ι)).filter (fun f => R (∏ i, f i))).card : ℝ) /
        (P.card : ℝ) ^ (Fintype.card ι) := by
  rw [typed_product_event_card]
  simp only [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow]


theorem restriction_event_probability {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [Nonempty β] (s : Finset ι) (R : (s → β) → Prop) [DecidablePred R] :
    (Fintype.card {f : ι → β // R (fun i : s => f i)} : ℝ) /
        (Fintype.card (ι → β) : ℝ) =
      (Fintype.card {g : s → β // R g} : ℝ) / (Fintype.card (s → β) : ℝ) := by
  classical
  let E := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ s) (fun _ => β)
  have hcard : Fintype.card {f : ι → β // R (fun i : s => f i)} =
      Fintype.card {g : s → β // R g} * Fintype.card ({i : ι // i ∉ s} → β) := by
    rw [← Fintype.card_prod]
    apply Fintype.card_congr
    exact (E.subtypeEquiv (fun f => Iff.rfl)).trans Equiv.prodSubtypeFstEquivSubtypeProd
  have htotal : Fintype.card (ι → β) =
      Fintype.card (s → β) * Fintype.card ({i : ι // i ∉ s} → β) := by
    simpa only [Fintype.card_prod] using Fintype.card_congr E
  rw [hcard, htotal]
  push_cast
  have hrest : (Fintype.card ({i : ι // i ∉ s} → β) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card ({i : ι // i ∉ s} → β) ≠ 0)
  exact mul_div_mul_right _ _ hrest


theorem restricted_product_event_probability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset ℕ) [Nonempty P] (s : Finset ι) (R : ℕ → Prop) [DecidablePred R] :
    (Fintype.card {f : ι → P // R (∏ i : s, (f i : ℕ))} : ℝ) /
        (Fintype.card (ι → P) : ℝ) =
      (((sampleWords P (Fintype.card s)).filter (fun f => R (∏ i, f i))).card : ℝ) /
        (P.card : ℝ) ^ (Fintype.card s) := by
  rw [restriction_event_probability s (fun g : s → P => R (∏ i, (g i : ℕ)))]
  exact typed_product_event_probability (ι := s) P R

end Problem337.RandomProducts

end OAI




namespace OAI
open scoped BigOperators

namespace Problem337.RandomProducts


theorem random_gcd_typed_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset ℕ) (u l : ℕ) (S V : ℝ)
    (hP : P.Nonempty) (hS : 2 ≤ S) (hV : 0 ≤ V) (hVS : V ≤ S)
    (huexp : (u : ℝ) = Real.exp V) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hinterval : ∀ p ∈ P, S ^ 100 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S ^ 101)
    (ht : (Fintype.card ι : ℝ) ≤ S) (hsize : S ^ 99 ≤ (P.card : ℝ))
    (hl : 0 < l) (hlbound : (l : ℝ) ≤ Real.exp (V / 200)) :
    (Fintype.card {f : ι → P //
      ((u / Nat.gcd (l * ∏ i, (f i : ℕ)) u : ℕ) : ℝ) < Real.exp (9 * V / 10)} : ℝ) /
        (Fintype.card (ι → P) : ℝ) ≤ Real.exp (-V / 20) := by
  rw [typed_product_event_probability P
    (fun n => ((u / Nat.gcd (l * n) u : ℕ) : ℝ) < Real.exp (9 * V / 10))]
  exact random_gcd_exception_bound_wide P (Fintype.card ι) u l S V
    hP hS hV hVS huexp hprime hinterval ht hsize hl hlbound




theorem random_gcd_marginal_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset ℕ) (A : Finset ι) (u l : ℕ) (S V : ℝ)
    (hP : P.Nonempty) (hS : 2 ≤ S) (hV : 0 ≤ V) (hVS : V ≤ S)
    (huexp : (u : ℝ) = Real.exp V) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hinterval : ∀ p ∈ P, S ^ 100 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S ^ 101)
    (ht : (A.card : ℝ) ≤ S) (hsize : S ^ 99 ≤ (P.card : ℝ))
    (hl : 0 < l) (hlbound : (l : ℝ) ≤ Real.exp (V / 200)) :
    (Fintype.card {f : ι → P //
      ((u / Nat.gcd (l * ∏ i : A, (f i : ℕ)) u : ℕ) : ℝ) < Real.exp (9 * V / 10)} : ℝ) /
        (Fintype.card (ι → P) : ℝ) ≤ Real.exp (-V / 20) := by
  classical
  let : Nonempty P := by obtain ⟨p, hp⟩ := hP; exact ⟨⟨p, hp⟩⟩
  rw [restricted_product_event_probability P A
    (fun n => ((u / Nat.gcd (l * n) u : ℕ) : ℝ) < Real.exp (9 * V / 10))]
  exact random_gcd_exception_bound_wide P (Fintype.card A) u l S V
    hP hS hV hVS huexp hprime hinterval (by simpa only [Fintype.card_coe] using ht)
    hsize hl hlbound

end Problem337.RandomProducts

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337.RandomProducts


lemma fresh_wide_product_le_exp {S V : ℝ} (hS : 1 < S)
    (hV : 100000 * Real.log S ≤ V) :
    (S ^ 101) ^ freshLength S V ≤ Real.exp ((4 / 5 : ℝ) * V) := by
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hSpos : 0 < S := by linarith
  have hVpos : 0 < V := by nlinarith
  have hf := (freshLength_bounds hS hV).2
  have hc := (le_div_iff₀ (by positivity : 0 < 100 * Real.log S)).mp hf
  apply (Real.log_le_iff_le_exp (by positivity :
    0 < (S ^ 101) ^ freshLength S V)).mp
  rw [Real.log_pow, Real.log_pow]
  push_cast
  nlinarith

lemma fresh_wide_samples_lt_modulus {S V : ℝ} (hS : 1 < S)
    (hV : 100000 * Real.log S ≤ V) (q : ℕ)
    (hq : Real.exp ((9 / 10 : ℝ) * V) ≤ (q : ℝ))
    (p : Fin (freshLength S V) → ℕ) (hp : ∀ i, (p i : ℝ) ≤ S ^ 101) :
    (∏ i, p i) < q := by
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hVpos : 0 < V := by nlinarith
  have hprod : ((∏ i, p i : ℕ) : ℝ) ≤ (S ^ 101) ^ freshLength S V := by
    push_cast
    calc
      (∏ i, (p i : ℝ)) ≤ ∏ _i : Fin (freshLength S V), S ^ 101 :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun index _ => hp index)
      _ = _ := by simp
  have h : ((∏ i, p i : ℕ) : ℝ) < (q : ℝ) := calc
    _ ≤ (S ^ 101) ^ freshLength S V := hprod
    _ ≤ Real.exp ((4 / 5 : ℝ) * V) := fresh_wide_product_le_exp hS hV
    _ < Real.exp ((9 / 10 : ℝ) * V) := Real.exp_lt_exp.mpr (by nlinarith)
    _ ≤ (q : ℝ) := hq
  exact_mod_cast h


theorem concrete_good_exposure_bound
    (S V : ℝ) (hS : 2 ≤ S) (hV : 100000 * Real.log S ≤ V) (hVS : V ≤ S)
    (P : Finset ℕ) (hPprime : ∀ p ∈ P, Nat.Prime p)
    (hPcard : S ^ 99 ≤ (P.card : ℝ))
    (hPupper : ∀ p ∈ P, (p : ℝ) ≤ S ^ 101)
    (a u : ℕ) (hu : 0 < u) [NeZero u]
    (huV : (u : ℝ) ≤ Real.exp V)
    (hq : Real.exp ((9 / 10 : ℝ) * V) ≤ ((u / a.gcd u : ℕ) : ℝ))
    (t : ZMod u) :
    ‖(∑ w₁ : Fin (freshLength S V) → ↥P,
      ∑ w₂ : Fin (freshLength S V) → ↥P,
      ZMod.stdAddChar
        (((a * (∏ i, (w₁ i : ℕ)) * (∏ i, (w₂ i : ℕ)) : ℕ) : ZMod u) - t)) /
        ((P.card : ℂ)^freshLength S V)^2‖ ≤ Real.exp (-V / 5) := by
  have hSpos : 0 < S := by linarith
  have hcardpos : 0 < (P.card : ℝ) := lt_of_lt_of_le (by positivity) hPcard
  have hne : P.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcardpos)
  let : NeZero (u / a.gcd u) := ⟨(reduced_modulus_pos a u hu).ne'⟩
  have hsmall (w : Fin (freshLength S V) → ↥P) :
      (∏ i, (w i : ℕ)) < u / a.gcd u :=
    fresh_wide_samples_lt_modulus (by linarith) hV _ hq
      (fun i => (w i : ℕ)) (fun i => hPupper _ (w i).property)
  apply exposed_prime_correlation_le_exp P hPprime hne (freshLength S V) a u hu hsmall t V huV
  have heq : -(7 / 10 : ℝ) * V = -7 * V / 10 := by ring
  simpa only [heq] using fresh_factorial_atom_of_card P.card hS hV hVS hPcard

end Problem337.RandomProducts

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.RandomProducts


lemma expect_product_reindex {A B X : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Fintype X] (e : A ≃ B) (g : X → ℕ) (F : ℕ → ℂ) :
    (𝔼 w : A → X, F (∏ i, g (w i))) =
      𝔼 w : B → X, F (∏ i, g (w i)) := by
  classical
  apply Fintype.expect_equiv (e.arrowCongr (Equiv.refl X))
  intro w
  congr 1
  simpa [Equiv.arrowCongr_apply, Function.comp_def] using
    (e.symm.prod_comp (fun i => g (w i))).symm



lemma double_expect_fin_eq_sum (P : Finset ℕ) (s : ℕ)
    (F : (Fin s → ↥P) → (Fin s → ↥P) → ℂ) :
    (𝔼 a : Fin s → ↥P, 𝔼 b : Fin s → ↥P, F a b) =
      (∑ a : Fin s → ↥P, ∑ b : Fin s → ↥P, F a b) /
        ((P.card : ℂ)^s)^2 := by
  classical
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [← Finset.sum_div, div_div]
  simp [pow_two]


lemma double_expect_product_reindex {A B C D X : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype X]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (eA : A ≃ C) (eB : B ≃ D) (g : X → ℕ) (F : ℕ → ℕ → ℂ) :
    (𝔼 a : A → X, 𝔼 b : B → X, F (∏ i, g (a i)) (∏ i, g (b i))) =
      𝔼 a : C → X, 𝔼 b : D → X, F (∏ i, g (a i)) (∏ i, g (b i)) := by
  classical
  calc
    _ = 𝔼 a : C → X, 𝔼 b : B → X, F (∏ i, g (a i)) (∏ i, g (b i)) :=
      expect_product_reindex eA g (fun x => 𝔼 b : B → X, F x (∏ i, g (b i)))
    _ = _ := by
      apply Finset.expect_congr rfl
      intro a ha
      exact expect_product_reindex eB g (fun y => F (∏ i, g (a i)) y)



theorem concrete_good_exposure_expect {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (S V : ℝ) (hA : Fintype.card A = freshLength S V)
    (hB : Fintype.card B = freshLength S V)
    (hS : 2 ≤ S) (hV : 100000 * Real.log S ≤ V) (hVS : V ≤ S)
    (P : Finset ℕ) (hPprime : ∀ p ∈ P, Nat.Prime p)
    (hPcard : S ^ 99 ≤ (P.card : ℝ))
    (hPupper : ∀ p ∈ P, (p : ℝ) ≤ S ^ 101)
    (c u : ℕ) (hu : 0 < u) [NeZero u]
    (huV : (u : ℝ) ≤ Real.exp V)
    (hq : Real.exp ((9 / 10 : ℝ) * V) ≤ ((u / c.gcd u : ℕ) : ℝ))
    (t : ZMod u) :
    ‖𝔼 a : A → ↥P, 𝔼 b : B → ↥P,
      ZMod.stdAddChar
        (((c * (∏ i, (a i : ℕ)) * (∏ i, (b i : ℕ)) : ℕ) : ZMod u) - t)‖ ≤
      Real.exp (-V / 5) := by
  classical
  let F : ℕ → ℕ → ℂ := fun x y =>
    ZMod.stdAddChar (((c * x * y : ℕ) : ZMod u) - t)
  change ‖𝔼 a : A → ↥P, 𝔼 b : B → ↥P,
    F (∏ i, (a i : ℕ)) (∏ i, (b i : ℕ))‖ ≤ _
  rw [double_expect_product_reindex
    (Fintype.equivFinOfCardEq hA) (Fintype.equivFinOfCardEq hB)
    (fun p : ↥P => (p : ℕ)) F]
  rw [double_expect_fin_eq_sum]
  exact concrete_good_exposure_bound S V hS hV hVS P hPprime hPcard hPupper
    c u hu huV hq t

end Problem337.RandomProducts

end

end OAI









namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337.RandomProducts

def sampledProduct {m : ℕ} {P : Finset ℕ}
    (p : (Fin m × Bool) → P) (I : Fin m → Bool) : ℕ :=
  ∏ j, (p (j, I j) : ℕ)

def sampledPhase {m : ℕ} {P : Finset ℕ} (u l : ℕ) [NeZero u]
    (p : (Fin m × Bool) → P) (I : Fin m → Bool) : ℂ :=
  ZMod.stdAddChar ((l * sampledProduct p I : ℕ) : ZMod u)

@[simp] theorem norm_sampledPhase {m : ℕ} {P : Finset ℕ} (u l : ℕ) [NeZero u]
    (p : (Fin m × Bool) → P) (I : Fin m → Bool) : ‖sampledPhase u l p I‖ = 1 := by
  exact AddChar.norm_apply _ _

theorem sampledPhase_correlation {m : ℕ} {P : Finset ℕ} (u l : ℕ) [NeZero u]
    (p : (Fin m × Bool) → P) (I J : Fin m → Bool) :
    sampledPhase u l p I * star (sampledPhase u l p J) =
      ZMod.stdAddChar (((l * sampledProduct p I : ℕ) : ZMod u) -
        ((l * sampledProduct p J : ℕ) : ZMod u)) := by
  unfold sampledPhase
  rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  simp only [sub_eq_add_neg]

open RandomExposure

theorem sampledProduct_split_first {m : ℕ} {P : Finset ℕ}
    (I : Fin m → Bool) (A B : Finset (Fin m)) (hAB : Disjoint A B)
    (a : selectedLabels I A → P) (b : selectedLabels I B → P)
    (c : ExposedLabel I A B → P) :
    sampledProduct ((splitSampleExposedFirst (selectedLabels I A) (selectedLabels I B)
      (selectedLabels_disjoint I hAB)).symm (c, (a,b))) I =
      exposedFirstProduct (fun p : P => (p : ℕ)) I A B c *
        (∏ z, (a z : ℕ)) * (∏ z, (b z : ℕ)) := by
  unfold sampledProduct
  rw [splitSampleExposedFirst_symm]
  rw [selected_product_factorization I A B hAB
    (fun z => (((splitSample (selectedLabels I A) (selectedLabels I B)
      (selectedLabels_disjoint I hAB)).symm (a,b,c)) z : ℕ))]
  rw [exposed_first_factor_formula (fun p : P => (p : ℕ)) I A B hAB a b c]
  congr 1
  · congr 1
    rw [product_selectedLabels I A (fun z => (((splitSample (selectedLabels I A)
      (selectedLabels I B) (selectedLabels_disjoint I hAB)).symm (a,b,c)) z : ℕ))]
    apply Finset.prod_congr rfl
    intro z hz
    simp
  · rw [product_selectedLabels I B (fun z => (((splitSample (selectedLabels I A)
      (selectedLabels I B) (selectedLabels_disjoint I hAB)).symm (a,b,c)) z : ℕ))]
    apply Finset.prod_congr rfl
    intro z hz
    simp

theorem sampledProduct_split_other {m : ℕ} {P : Finset ℕ}
    (I J : Fin m → Bool) (A B : Finset (Fin m)) (hAB : Disjoint A B)
    (hA : ∀ i ∈ A, I i ≠ J i) (hB : ∀ i ∈ B, I i ≠ J i)
    (a : selectedLabels I A → P) (b : selectedLabels I B → P)
    (c : ExposedLabel I A B → P) :
    sampledProduct ((splitSampleExposedFirst (selectedLabels I A) (selectedLabels I B)
      (selectedLabels_disjoint I hAB)).symm (c, (a,b))) J =
      exposedOtherProduct (fun p : P => (p : ℕ)) I J A B hA hB c := by
  unfold sampledProduct
  rw [splitSampleExposedFirst_symm]
  exact exposed_other_factor_formula _ I J A B hAB hA hB a b c


theorem sampled_pair_bound_of_good_bad {m : ℕ} {P : Finset ℕ}
    (hne : P.Nonempty) (I J : Fin m → Bool) (A B : Finset (Fin m))
    (hAB : Disjoint A B) (hA : ∀ i ∈ A, I i ≠ J i) (hB : ∀ i ∈ B, I i ≠ J i)
    (u l : ℕ) [NeZero u] (bad : Finset (ExposedLabel I A B → P))
    (ε δ : ℝ) (hδ : 0 ≤ δ)
    (hbad : (bad.card : ℝ) / Fintype.card (ExposedLabel I A B → P) ≤ ε)
    (hgood : ∀ c, c ∉ bad →
      ‖𝔼 a : selectedLabels I A → P, 𝔼 b : selectedLabels I B → P,
        ZMod.stdAddChar
          (((l * exposedFirstProduct (fun p : P => (p : ℕ)) I A B c *
            (∏ z, (a z : ℕ)) * (∏ z, (b z : ℕ)) : ℕ) : ZMod u) -
            ((l * exposedOtherProduct (fun p : P => (p : ℕ)) I J A B hA hB c : ℕ) : ZMod u))‖ ≤ δ) :
    ‖𝔼 p : (Fin m × Bool) → P,
      ZMod.stdAddChar (((l * sampledProduct p I : ℕ) : ZMod u) -
        ((l * sampledProduct p J : ℕ) : ZMod u))‖ ≤ ε + δ := by
  let : Nonempty P := hne.to_subtype
  apply correlation_of_exposed_products
    (splitSampleExposedFirst (selectedLabels I A) (selectedLabels I B)
      (selectedLabels_disjoint I hAB))
    (fun p => sampledProduct p I) (fun p => sampledProduct p J)
    (exposedFirstProduct (fun p : P => (p : ℕ)) I A B)
    (exposedOtherProduct (fun p : P => (p : ℕ)) I J A B hA hB)
    (fun a => ∏ z, (a z : ℕ)) (fun b => ∏ z, (b z : ℕ))
    (fun c a b => sampledProduct_split_first I A B hAB a b c)
    (fun c a b => sampledProduct_split_other I J A B hAB hA hB a b c)
    u l bad ε δ hδ hbad hgood



theorem sampled_product_second_moment_of_correlations {P : Finset ℕ}
    (hne : P.Nonempty) (m u l : ℕ) [NeZero u] (V : ℝ)
    (hlarge : 50 ≤ min (m : ℝ) V)
    (hpair : ∀ I J : Fin m → Bool,
      (m : ℝ) / 4 ≤ (hammingDist I J : ℝ) →
      ‖𝔼 p : (Fin m × Bool) → P,
        ZMod.stdAddChar (((l * sampledProduct p I : ℕ) : ZMod u) -
          ((l * sampledProduct p J : ℕ) : ZMod u))‖ ≤
        Real.exp (-V / 20) + Real.exp (-V / 5)) :
    (𝔼 p : (Fin m × Bool) → P, ‖𝔼 I : Fin m → Bool, sampledPhase u l p I‖ ^ 2) ≤
      Real.exp (-min (m : ℝ) V / 100) := by
  let : Nonempty P := hne.to_subtype
  apply uniform_boolean_random_second_moment_bound m V (sampledPhase u l)
    (fun p I => (norm_sampledPhase u l p I).le) hlarge
  intro I J hIJ
  simpa only [sampledPhase_correlation] using hpair I J hIJ


theorem sampled_pair_fresh_blocks {S V : ℝ} (hS : 1 < S)
    (hV : 100000 * Real.log S ≤ V) (hVS : V ≤ S)
    (I J : Fin (blockLength S) → Bool)
    (hIJ : (blockLength S : ℝ) / 4 ≤ (hammingDist I J : ℝ)) :
    ∃ A B : Finset (Fin (blockLength S)), Disjoint A B ∧
      A.card = freshLength S V ∧ B.card = freshLength S V ∧
      (∀ i ∈ A, I i ≠ J i) ∧ (∀ i ∈ B, I i ≠ J i) := by
  apply exists_differing_blocks
  apply fresh_coordinates_fit hS hV hVS
  have hreal : (blockLength S : ℝ) ≤ 4 * (hammingDist I J : ℝ) := by linarith
  exact_mod_cast hreal


theorem exposed_coordinate_card_le {S : ℝ} (hS : Real.exp 1 ≤ S)
    (A B : Finset (Fin (blockLength S))) :
    (Fintype.card ↥(Finset.univ \ (A ∪ B)) : ℝ) ≤ S := by
  have hcard : (Finset.univ \ (A ∪ B)).card ≤ blockLength S := by
    simpa using Finset.card_le_card (Finset.sdiff_subset :
      (Finset.univ \ (A ∪ B)) ⊆ Finset.univ)
  have hreal : ((Finset.univ \ (A ∪ B)).card : ℝ) ≤ blockLength S := by
    exact_mod_cast hcard
  simpa only [Fintype.card_coe] using hreal.trans (blockLength_le_self hS)


theorem random_min_large {S V : ℝ} (hS : 2 ≤ S)
    (hV : 100000 * Real.log S ≤ V) (hVS : V ≤ S) :
    50 ≤ min (blockLength S : ℝ) V := by
  apply le_min
  · have h := blockLength_large (by linarith : 1 < S) hV hVS
    have : (100000 : ℝ) ≤ blockLength S := by exact_mod_cast h
    linarith
  · have htwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at htwo
    have hlog := htwo.trans (Real.log_le_log (by norm_num) hS)
    nlinarith



set_option maxRecDepth 8192 in
theorem exposed_bad_gcd_fraction (S V : ℝ) (hS : 3 ≤ S)
    (hV : 100000 * Real.log S ≤ V) (hVS : V ≤ S)
    (P : Finset ℕ) (hP : P.Nonempty) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hinterval : ∀ p ∈ P, S ^ 100 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S ^ 101)
    (hsize : S ^ 99 ≤ (P.card : ℝ)) (u l : ℕ)
    (huexp : (u : ℝ) = Real.exp V) (hl : 0 < l)
    (hlbound : (l : ℝ) ≤ Real.exp (V / 200))
    (I : Fin (blockLength S) → Bool) (A B : Finset (Fin (blockLength S))) :
    ((Finset.univ.filter (fun c : ExposedLabel I A B → P =>
      ((u / Nat.gcd (l * exposedFirstProduct (fun p : P => (p : ℕ)) I A B c) u : ℕ) : ℝ)
        < Real.exp (9 * V / 10))).card : ℝ) /
      Fintype.card (ExposedLabel I A B → P) ≤ Real.exp (-V / 20) := by
  classical
  let : Nonempty P := hP.to_subtype
  let e : ↥(Finset.univ \ (A ∪ B)) ↪ ExposedLabel I A B :=
    ⟨outsideSelectedLabel I A B, outsideSelectedLabel_injective I A B⟩
  let R : (↥(Finset.univ \ (A ∪ B)) → P) → Prop := fun a =>
    ((u / Nat.gcd (l * ∏ i, (a i : ℕ)) u : ℕ) : ℝ) < Real.exp (9 * V / 10)
  change ((Finset.univ.filter (fun c : ExposedLabel I A B → P =>
    R (fun k => c (e k)))).card : ℝ) / _ ≤ _
  rw [injective_coordinate_event_fraction e R]
  have hV0 : 0 ≤ V := by
    have := Real.log_pos (show 1 < S by linarith)
    nlinarith
  have hSexp : Real.exp 1 ≤ S := Real.exp_one_lt_three.le.trans hS
  have h := random_gcd_typed_bound (ι := ↥(Finset.univ \ (A ∪ B)))
    P u l S V hP (by linarith) hV0 hVS huexp hprime hinterval
    (exposed_coordinate_card_le hSexp A B) hsize hl hlbound
  simpa only [Fintype.card_subtype, R] using h



theorem sampled_product_second_moment_bound
    (S V : ℝ) (hS : 3 ≤ S) (hV : 100000 * Real.log S ≤ V) (hVS : V ≤ S)
    (P : Finset ℕ) (hprime : ∀ p ∈ P, Nat.Prime p)
    (hinterval : ∀ p ∈ P, S ^ 100 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S ^ 101)
    (hsize : S ^ 99 ≤ (P.card : ℝ)) (u l : ℕ) [NeZero u]
    (huexp : (u : ℝ) = Real.exp V) (hl : 0 < l)
    (hlbound : (l : ℝ) ≤ Real.exp (V / 200)) :
    (𝔼 p : (Fin (blockLength S) × Bool) → P,
      ‖𝔼 I : Fin (blockLength S) → Bool, sampledPhase u l p I‖ ^ 2) ≤
        Real.exp (-min (blockLength S : ℝ) V / 100) := by
  classical
  have hS2 : 2 ≤ S := by linarith
  have hSpos : 0 < S := by linarith
  have hcardpos : 0 < (P.card : ℝ) := lt_of_lt_of_le (by positivity) hsize
  have hP : P.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcardpos)
  have hu : 0 < u := Nat.pos_of_ne_zero (NeZero.ne u)
  apply sampled_product_second_moment_of_correlations hP _ u l V
    (random_min_large hS2 hV hVS)
  intro I J hIJ
  obtain ⟨A, B, hAB, hAs, hBs, hA, hB⟩ :=
    sampled_pair_fresh_blocks (by linarith : 1 < S) hV hVS I J hIJ
  let bad : Finset (ExposedLabel I A B → P) := Finset.univ.filter fun c =>
    ((u / Nat.gcd (l * exposedFirstProduct (fun p : P => (p : ℕ)) I A B c) u : ℕ) : ℝ)
      < Real.exp (9 * V / 10)
  apply sampled_pair_bound_of_good_bad hP I J A B hAB hA hB u l bad
    (Real.exp (-V / 20)) (Real.exp (-V / 5)) (Real.exp_pos _).le
  · exact exposed_bad_gcd_fraction S V hS hV hVS P hP hprime hinterval hsize
      u l huexp hl hlbound I A B
  · intro c hc
    have hq : Real.exp ((9 / 10 : ℝ) * V) ≤
        ((u / Nat.gcd (l * exposedFirstProduct (fun p : P => (p : ℕ)) I A B c) u : ℕ) : ℝ) := by
      have hn : ¬ ((u / Nat.gcd
          (l * exposedFirstProduct (fun p : P => (p : ℕ)) I A B c) u : ℕ) : ℝ) <
          Real.exp (9 * V / 10) := by simpa only [bad, Finset.mem_filter,
            Finset.mem_univ, true_and] using hc
      simpa only [show (9 / 10 : ℝ) * V = 9 * V / 10 by ring] using le_of_not_gt hn
    have hAc : Fintype.card (selectedLabels I A) = freshLength S V := by
      simpa only [Fintype.card_coe, selectedLabels_card] using hAs
    have hBc : Fintype.card (selectedLabels I B) = freshLength S V := by
      simpa only [Fintype.card_coe, selectedLabels_card] using hBs
    exact concrete_good_exposure_expect S V hAc hBc hS2 hV hVS P hprime hsize
      (fun p hp => (hinterval p hp).2)
      (l * exposedFirstProduct (fun p : P => (p : ℕ)) I A B c) u hu
      huexp.le hq ((l * exposedOtherProduct (fun p : P => (p : ℕ)) I J A B hA hB c : ℕ) : ZMod u)


theorem sampled_product_second_moment_log_bound
    (S : ℝ) (hS : 3 ≤ S) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, Nat.Prime p)
    (hinterval : ∀ p ∈ P, S ^ 100 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S ^ 101)
    (hsize : S ^ 99 ≤ (P.card : ℝ)) (u l : ℕ) [NeZero u]
    (hV : 100000 * Real.log S ≤ Real.log (u : ℝ))
    (hVS : Real.log (u : ℝ) ≤ S) (hl : 0 < l)
    (hlbound : (l : ℝ) ≤ Real.exp (min (blockLength S : ℝ) (Real.log (u : ℝ)) / 200)) :
    (𝔼 p : (Fin (blockLength S) × Bool) → P,
      ‖𝔼 I : Fin (blockLength S) → Bool, sampledPhase u l p I‖ ^ 2) ≤
        Real.exp (-min (blockLength S : ℝ) (Real.log (u : ℝ)) / 100) := by
  apply sampled_product_second_moment_bound S (Real.log (u : ℝ)) hS hV hVS
    P hprime hinterval hsize u l
  · exact (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne u))).symm
  · exact hl
  · exact hlbound.trans (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))

end Problem337.RandomProducts

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337



theorem card_exists_large_score_mul_le {α β : Type*}
    (U : Finset α) (L : Finset β) (g : α → β → ℝ) (a : ℝ)
    (hg : ∀ u ∈ U, ∀ l ∈ L, 0 ≤ g u l) :
    ((U.filter (fun u => ∃ l ∈ L, a < g u l)).card : ℝ) * a ≤
      ∑ l ∈ L, ∑ u ∈ U, g u l := by
  classical
  let bad := U.filter (fun u => ∃ l ∈ L, a < g u l)
  calc
    (bad.card : ℝ) * a = ∑ _u ∈ bad, a := by simp
    _ ≤ ∑ u ∈ bad, ∑ l ∈ L, g u l := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨huU, l, hl, hlarge⟩ := Finset.mem_filter.mp hu
      exact hlarge.le.trans (Finset.single_le_sum (hg u huU) hl)
    _ ≤ ∑ u ∈ U, ∑ l ∈ L, g u l := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro u hu _
      exact Finset.sum_nonneg (hg u hu)
    _ = ∑ l ∈ L, ∑ u ∈ U, g u l := Finset.sum_comm



theorem card_exists_large_norm_sq_mul_le {α β : Type*}
    (U : Finset α) (L : Finset β) (f : α → β → ℂ) (a : ℝ) (ha : 0 ≤ a) :
    ((U.filter (fun u => ∃ l ∈ L, a < ‖f u l‖)).card : ℝ) * a ^ 2 ≤
      ∑ l ∈ L, ∑ u ∈ U, ‖f u l‖ ^ 2 := by
  classical
  have hfilter : U.filter (fun u => ∃ l ∈ L, a < ‖f u l‖) =
      U.filter (fun u => ∃ l ∈ L, a ^ 2 < ‖f u l‖ ^ 2) := by
    apply Finset.filter_congr
    intro u _
    apply exists_congr
    intro l
    exact and_congr_right (fun _ => by
      constructor
      · intro h
        nlinarith [norm_nonneg (f u l)]
      · intro h
        nlinarith [norm_nonneg (f u l)])
  rw [hfilter]
  apply card_exists_large_score_mul_le
  intros
  positivity



theorem exists_simultaneous_below_thresholds {Ω J : Type*}
    (samples : Finset Ω) (tests : Finset J)
    (score : Ω → J → ℝ) (threshold : J → ℝ)
    (hnonneg : ∀ ω ∈ samples, ∀ j ∈ tests, 0 ≤ score ω j)
    (hpos : ∀ j ∈ tests, 0 < threshold j)
    (hbudget : (∑ j ∈ tests, (∑ ω ∈ samples, score ω j) / threshold j) <
      (samples.card : ℝ)) :
    ∃ ω ∈ samples, ∀ j ∈ tests, score ω j < threshold j := by
  have htotal : (∑ ω ∈ samples, ∑ j ∈ tests, score ω j / threshold j) <
      ∑ _ω ∈ samples, (1 : ℝ) := by
    calc
      (∑ ω ∈ samples, ∑ j ∈ tests, score ω j / threshold j) =
          ∑ j ∈ tests, (∑ ω ∈ samples, score ω j) / threshold j := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_div]
      _ < (samples.card : ℝ) := hbudget
      _ = ∑ _ω ∈ samples, (1 : ℝ) := by simp
  obtain ⟨ω, hω, hsmall⟩ := Finset.exists_lt_of_sum_lt htotal
  refine ⟨ω, hω, ?_⟩
  intro j hj
  have hsingle : score ω j / threshold j ≤
      ∑ i ∈ tests, score ω i / threshold i := by
    apply Finset.single_le_sum _ hj
    intro i hi
    exact div_nonneg (hnonneg ω hω i hi) (hpos i hi).le
  have hratio : score ω j / threshold j < 1 := hsingle.trans_lt hsmall
  exact (div_lt_iff₀ (hpos j hj)).mp hratio |>.trans_eq (one_mul _)


theorem exists_simultaneous_of_mean_bounds {Ω J : Type*}
    (samples : Finset Ω) (tests : Finset J) (hsamples : samples.Nonempty)
    (score : Ω → J → ℝ) (threshold ε : J → ℝ)
    (hnonneg : ∀ ω ∈ samples, ∀ j ∈ tests, 0 ≤ score ω j)
    (hpos : ∀ j ∈ tests, 0 < threshold j)
    (hmean : ∀ j ∈ tests,
      (∑ ω ∈ samples, score ω j) ≤ (samples.card : ℝ) * ε j * threshold j)
    (hε : (∑ j ∈ tests, ε j) < 1) :
    ∃ ω ∈ samples, ∀ j ∈ tests, score ω j < threshold j := by
  apply exists_simultaneous_below_thresholds samples tests score threshold hnonneg hpos
  have hcard : (0 : ℝ) < samples.card := by exact_mod_cast hsamples.card_pos
  calc
    (∑ j ∈ tests, (∑ ω ∈ samples, score ω j) / threshold j) ≤
        ∑ j ∈ tests, (samples.card : ℝ) * ε j := by
      apply Finset.sum_le_sum
      intro j hj
      exact (div_le_iff₀ (hpos j hj)).2 (hmean j hj)
    _ = (samples.card : ℝ) * ∑ j ∈ tests, ε j := by rw [Finset.mul_sum]
    _ < (samples.card : ℝ) * 1 := mul_lt_mul_of_pos_left hε hcard
    _ = (samples.card : ℝ) := mul_one _


theorem card_exists_large_norm_le_of_moments {α β : Type*}
    (U : Finset α) (L : Finset β) (f : α → β → ℂ) (a E : ℝ)
    (ha : 0 < a) (hE : ∀ l ∈ L, (∑ u ∈ U, ‖f u l‖ ^ 2) ≤ E) :
    ((U.filter (fun u => ∃ l ∈ L, a < ‖f u l‖)).card : ℝ) ≤
      (L.card : ℝ) * E / a ^ 2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_pos ha)).2
  calc
    ((U.filter (fun u => ∃ l ∈ L, a < ‖f u l‖)).card : ℝ) * a ^ 2 ≤
        ∑ l ∈ L, ∑ u ∈ U, ‖f u l‖ ^ 2 :=
      card_exists_large_norm_sq_mul_le U L f a ha.le
    _ ≤ ∑ _l ∈ L, E := Finset.sum_le_sum hE
    _ = (L.card : ℝ) * E := by simp





theorem exists_product_sample_avoiding {ι Ω J : Type*} [Fintype ι]
    (allowed : ι → Finset Ω) (tests : Finset J) (bad : J → ι → Finset Ω)
    (hbudget : (∑ j ∈ tests, ∏ i, (bad j i).card) < ∏ i, (allowed i).card) :
    ∃ sample : ι → Ω, (∀ i, sample i ∈ allowed i) ∧
      ∀ j ∈ tests, ∃ i, sample i ∉ bad j i := by
  classical
  let allBad : Finset (ι → Ω) := tests.biUnion (fun j => Fintype.piFinset (bad j))
  have hcard : allBad.card < (Fintype.piFinset allowed).card := by
    calc
      allBad.card ≤ ∑ j ∈ tests, (Fintype.piFinset (bad j)).card := Finset.card_biUnion_le
      _ = ∑ j ∈ tests, ∏ i, (bad j i).card := by simp only [Fintype.card_piFinset]
      _ < ∏ i, (allowed i).card := hbudget
      _ = (Fintype.piFinset allowed).card := (Fintype.card_piFinset allowed).symm
  obtain ⟨sample, hsample, havoid⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨sample, Fintype.mem_piFinset.mp hsample, ?_⟩
  intro j hj
  by_contra h
  push Not at h
  exact havoid (Finset.mem_biUnion.mpr ⟨j, hj, Fintype.mem_piFinset.mpr h⟩)



theorem exists_repeated_samples_avoiding {Ω J : Type*}
    (samples : Finset Ω) (tests : Finset J) (bad : J → Finset Ω) (R : ℕ)
    (hbudget : (∑ j ∈ tests, (bad j).card ^ R) < samples.card ^ R) :
    ∃ sample : Fin R → Ω, (∀ i, sample i ∈ samples) ∧
      ∀ j ∈ tests, ∃ i, sample i ∉ bad j := by
  apply exists_product_sample_avoiding (fun _ : Fin R => samples) tests
    (fun j _ => bad j)
  simpa using hbudget

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.IndependentBlockSelection


theorem card_all_bad_vectors {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : Finset Ω) (R : ℕ) :
    (Finset.univ.filter (fun f : Fin R → Ω => ∀ i, f i ∈ B)).card = B.card ^ R := by
  classical
  calc
    (Finset.univ.filter (fun f : Fin R → Ω => ∀ i, f i ∈ B)).card =
        Fintype.card {f : Fin R → Ω // ∀ i, f i ∈ B} := by
      rw [Fintype.card_subtype]
    _ = Fintype.card (Fin R → B) :=
      Fintype.card_congr Equiv.subtypePiEquivPi
    _ = B.card ^ R := by simp




theorem exists_blocks_of_bad_card_sum_lt {Ω U : Type*} [Fintype Ω]
    (s : Finset U) (B : U → Finset Ω) (R : ℕ)
    (hsmall : (∑ u ∈ s, (B u).card ^ R) < Fintype.card Ω ^ R) :
    ∃ f : Fin R → Ω, ∀ u ∈ s, ∃ i : Fin R, f i ∉ B u := by
  classical
  let bad : U → Finset (Fin R → Ω) := fun u =>
    Finset.univ.filter (fun f => ∀ i, f i ∈ B u)
  have hcard : (s.biUnion bad).card < (Finset.univ : Finset (Fin R → Ω)).card := by
    calc
      (s.biUnion bad).card ≤ ∑ u ∈ s, (bad u).card := Finset.card_biUnion_le
      _ = ∑ u ∈ s, (B u).card ^ R := by
        apply Finset.sum_congr rfl
        intro u hu
        exact card_all_bad_vectors (B u) R
      _ < Fintype.card Ω ^ R := hsmall
      _ = (Finset.univ : Finset (Fin R → Ω)).card := by simp
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨f, ?_⟩
  intro u hu
  by_contra h
  push Not at h
  apply hf
  exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩⟩


theorem exists_blocks_of_probability_sum_lt {Ω U : Type*} [Fintype Ω] [Nonempty Ω]
    (s : Finset U) (B : U → Finset Ω) (R : ℕ) (p : U → ℝ)
    (hbad : ∀ u ∈ s, ((B u).card : ℝ) / Fintype.card Ω ≤ p u)
    (hsmall : (∑ u ∈ s, p u ^ R) < 1) :
    ∃ f : Fin R → Ω, ∀ u ∈ s, ∃ i : Fin R, f i ∉ B u := by
  apply exists_blocks_of_bad_card_sum_lt s B R
  have hΩ : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast Fintype.card_pos
  have hpow : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ R := pow_pos hΩ R
  have hsum : (∑ u ∈ s, ((B u).card : ℝ) ^ R) /
      (Fintype.card Ω : ℝ) ^ R < 1 := by
    calc
      (∑ u ∈ s, ((B u).card : ℝ) ^ R) / (Fintype.card Ω : ℝ) ^ R =
          ∑ u ∈ s, (((B u).card : ℝ) / Fintype.card Ω) ^ R := by
        simp only [div_pow, Finset.sum_div]
      _ ≤ ∑ u ∈ s, p u ^ R := by
        apply Finset.sum_le_sum
        intro u hu
        exact pow_le_pow_left₀ (by positivity) (hbad u hu) R
      _ < 1 := hsmall
  have hreal : (∑ u ∈ s, ((B u).card : ℝ) ^ R) <
      (Fintype.card Ω : ℝ) ^ R := (div_lt_one hpow).mp hsum
  exact_mod_cast hreal


theorem finite_tail_sum_lt_of_summable (f : ℕ → ℝ) (hf : Summable f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : Finset ℕ, (∀ u ∈ s, N ≤ u) → (∑ u ∈ s, f u) < ε := by
  obtain ⟨t, ht⟩ := hf.vanishing (Iio_mem_nhds hε)
  refine ⟨t.sup id + 1, ?_⟩
  intro s hs
  apply ht s
  apply Finset.disjoint_left.mpr
  intro u hus hut
  have hu : u ≤ t.sup id := Finset.le_sup (f := id) hut
  have hv := hs u hus
  omega


theorem finite_inverse_fifth_tail_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ s : Finset ℕ, (∀ u ∈ s, N ≤ u) →
      (∑ u ∈ s, (1 : ℝ) / (u : ℝ) ^ 5) < ε := by
  apply finite_tail_sum_lt_of_summable _ _ hε
  exact Real.summable_one_div_nat_pow.mpr (by norm_num)


theorem exists_terminal_blocks :
    ∃ N : ℕ, ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω]
      (s : Finset ℕ) (B : ℕ → Finset Ω) (R : ℕ) (p : ℕ → ℝ),
      (∀ u ∈ s, N ≤ u) →
      (∀ u ∈ s, ((B u).card : ℝ) / Fintype.card Ω ≤ p u) →
      (∀ u ∈ s, p u ^ R ≤ (1 : ℝ) / (u : ℝ) ^ 5) →
      ∃ f : Fin R → Ω, ∀ u ∈ s, ∃ i : Fin R, f i ∉ B u := by
  obtain ⟨N, hN⟩ := finite_inverse_fifth_tail_lt (show (0 : ℝ) < 1 by norm_num)
  refine ⟨N, ?_⟩
  intro Ω _ _ s B R p hs hbad herr
  apply exists_blocks_of_probability_sum_lt s B R p hbad
  exact (Finset.sum_le_sum herr).trans_lt (hN s hs)


theorem exists_blocks_avoiding_global_bad_of_card_sum_lt
    {Ω U : Type*} [Fintype Ω] (s : Finset U) (B : U → Finset Ω)
    (R : ℕ) (E : Finset (Fin R → Ω))
    (hsmall : E.card + (∑ u ∈ s, (B u).card ^ R) < Fintype.card Ω ^ R) :
    ∃ f : Fin R → Ω, f ∉ E ∧ ∀ u ∈ s, ∃ i : Fin R, f i ∉ B u := by
  classical
  let bad : U → Finset (Fin R → Ω) := fun u =>
    Finset.univ.filter (fun f => ∀ i, f i ∈ B u)
  have hcard : (E ∪ s.biUnion bad).card <
      (Finset.univ : Finset (Fin R → Ω)).card := by
    calc
      (E ∪ s.biUnion bad).card ≤ E.card + (s.biUnion bad).card :=
        Finset.card_union_le _ _
      _ ≤ E.card + ∑ u ∈ s, (bad u).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
      _ = E.card + ∑ u ∈ s, (B u).card ^ R := by
        congr 1
        apply Finset.sum_congr rfl
        intro u hu
        exact card_all_bad_vectors (B u) R
      _ < Fintype.card Ω ^ R := hsmall
      _ = (Finset.univ : Finset (Fin R → Ω)).card := by simp
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨f, fun h => hf (Finset.mem_union_left _ h), ?_⟩
  intro u hu
  by_contra h
  push Not at h
  apply hf
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩⟩



theorem exists_blocks_avoiding_global_bad_of_probability_sum_lt
    {Ω U : Type*} [Fintype Ω] [Nonempty Ω] (s : Finset U)
    (B : U → Finset Ω) (R : ℕ) (E : Finset (Fin R → Ω)) (p : U → ℝ)
    (hbad : ∀ u ∈ s, ((B u).card : ℝ) / Fintype.card Ω ≤ p u)
    (hsmall : (E.card : ℝ) / (Fintype.card Ω : ℝ) ^ R +
      (∑ u ∈ s, p u ^ R) < 1) :
    ∃ f : Fin R → Ω, f ∉ E ∧ ∀ u ∈ s, ∃ i : Fin R, f i ∉ B u := by
  apply exists_blocks_avoiding_global_bad_of_card_sum_lt s B R E
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hpow : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ R := pow_pos hΩ R
  have hsum : ((E.card : ℝ) + ∑ u ∈ s, ((B u).card : ℝ) ^ R) /
      (Fintype.card Ω : ℝ) ^ R < 1 := by
    calc
      ((E.card : ℝ) + ∑ u ∈ s, ((B u).card : ℝ) ^ R) /
          (Fintype.card Ω : ℝ) ^ R =
          (E.card : ℝ) / (Fintype.card Ω : ℝ) ^ R +
          ∑ u ∈ s, (((B u).card : ℝ) / Fintype.card Ω) ^ R := by
        simp only [add_div, div_pow, Finset.sum_div]
      _ ≤ (E.card : ℝ) / (Fintype.card Ω : ℝ) ^ R + ∑ u ∈ s, p u ^ R := by
        apply add_le_add (le_refl _)
        apply Finset.sum_le_sum
        intro u hu
        exact pow_le_pow_left₀ (by positivity) (hbad u hu) R
      _ < 1 := hsmall
  have hreal := (div_lt_one hpow).mp hsum
  exact_mod_cast hreal



theorem exists_terminal_blocks_with_global_bad (δ : ℝ) (hδ : δ < 1) :
    ∃ N : ℕ, ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω]
      (s : Finset ℕ) (B : ℕ → Finset Ω) (R : ℕ)
      (E : Finset (Fin R → Ω)) (p : ℕ → ℝ),
      (∀ u ∈ s, N ≤ u) →
      ((E.card : ℝ) / (Fintype.card Ω : ℝ) ^ R ≤ δ) →
      (∀ u ∈ s, ((B u).card : ℝ) / Fintype.card Ω ≤ p u) →
      (∀ u ∈ s, p u ^ R ≤ (1 : ℝ) / (u : ℝ) ^ 5) →
      ∃ f : Fin R → Ω, f ∉ E ∧ ∀ u ∈ s, ∃ i : Fin R, f i ∉ B u := by
  obtain ⟨N, hN⟩ := finite_inverse_fifth_tail_lt (sub_pos.mpr hδ)
  refine ⟨N, ?_⟩
  intro Ω _ _ s B R E p hs hE hbad herr
  apply exists_blocks_avoiding_global_bad_of_probability_sum_lt s B R E p hbad
  have htail := (Finset.sum_le_sum herr).trans_lt (hN s hs)
  linarith



theorem thousand_blocks_rpow (u : ℕ) :
    ((u : ℝ) ^ (-(1 / 200 : ℝ))) ^ 1000 = (1 : ℝ) / (u : ℝ) ^ 5 := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg u)]
  norm_num


theorem exists_thousand_terminal_blocks_with_global_bad (δ : ℝ) (hδ : δ < 1) :
    ∃ N : ℕ, ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω]
      (s : Finset ℕ) (B : ℕ → Finset Ω) (E : Finset (Fin 1000 → Ω)),
      (∀ u ∈ s, N ≤ u) →
      ((E.card : ℝ) / (Fintype.card Ω : ℝ) ^ 1000 ≤ δ) →
      (∀ u ∈ s, ((B u).card : ℝ) / Fintype.card Ω ≤
        (u : ℝ) ^ (-(1 / 200 : ℝ))) →
      ∃ f : Fin 1000 → Ω, f ∉ E ∧ ∀ u ∈ s, ∃ i : Fin 1000, f i ∉ B u := by
  obtain ⟨N, hN⟩ := exists_terminal_blocks_with_global_bad δ hδ
  refine ⟨N, ?_⟩
  intro Ω _ _ s B E hs hE hbad
  exact hN Ω s B 1000 E (fun u => (u : ℝ) ^ (-(1 / 200 : ℝ)))
    hs hE hbad (fun u _ => (thousand_blocks_rpow u).le)


theorem card_bad_first_block {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : Finset Ω) (R : ℕ) :
    (Finset.univ.filter (fun f : Fin (R + 1) → Ω => f 0 ∈ B)).card =
      B.card * Fintype.card Ω ^ R := by
  classical
  let e : {f : Fin (R + 1) → Ω // f 0 ∈ B} ≃ B × (Fin R → Ω) :=
    { toFun := fun f => (⟨f.1 0, f.2⟩, Fin.tail f.1)
      invFun := fun p => ⟨Fin.cons p.1.1 p.2, p.1.2⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      right_inv := by
        intro p
        rcases p with ⟨b, f⟩
        rfl }
  calc
    (Finset.univ.filter (fun f : Fin (R + 1) → Ω => f 0 ∈ B)).card =
        Fintype.card {f : Fin (R + 1) → Ω // f 0 ∈ B} := by
      rw [Fintype.card_subtype]
    _ = Fintype.card (B × (Fin R → Ω)) := Fintype.card_congr e
    _ = B.card * Fintype.card Ω ^ R := by simp



theorem bad_first_block_fraction {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (B : Finset Ω) (R : ℕ) :
    ((Finset.univ.filter (fun f : Fin (R + 1) → Ω => f 0 ∈ B)).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ (R + 1) = (B.card : ℝ) / Fintype.card Ω := by
  rw [card_bad_first_block]
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Ω))
  push_cast
  rw [pow_succ]
  field_simp



theorem exists_middle_and_terminal_blocks (δ : ℝ) (hδ : δ < 1) :
    ∃ N : ℕ, ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω]
      (s : Finset ℕ) (B : ℕ → Finset Ω) (middleBad : Finset Ω),
      (∀ u ∈ s, N ≤ u) →
      ((middleBad.card : ℝ) / Fintype.card Ω ≤ δ) →
      (∀ u ∈ s, ((B u).card : ℝ) / Fintype.card Ω ≤
        (u : ℝ) ^ (-(1 / 200 : ℝ))) →
      ∃ f : Fin 1000 → Ω, f 0 ∉ middleBad ∧
        ∀ u ∈ s, ∃ i : Fin 1000, f i ∉ B u := by
  classical
  obtain ⟨N, hN⟩ := exists_thousand_terminal_blocks_with_global_bad δ hδ
  refine ⟨N, ?_⟩
  intro Ω _ _ s B middleBad hs hmiddle hbad
  let E : Finset (Fin 1000 → Ω) :=
    Finset.univ.filter (fun f => f 0 ∈ middleBad)
  have hE : (E.card : ℝ) / (Fintype.card Ω : ℝ) ^ 1000 ≤ δ := by
    exact (bad_first_block_fraction middleBad 999).trans_le hmiddle
  obtain ⟨f, hf, hterminal⟩ := hN Ω s B E hs hE hbad
  refine ⟨f, ?_, hterminal⟩
  simpa only [E, Finset.mem_filter, Finset.mem_univ, true_and] using hf

end Problem337.IndependentBlockSelection

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.RandomSelection


theorem bad_threshold_fraction_le {Ω J : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] (tests : Finset J) (score : Ω → J → ℝ)
    (threshold ε : J → ℝ)
    (hnonneg : ∀ ω, ∀ j ∈ tests, 0 ≤ score ω j)
    (hpos : ∀ j ∈ tests, 0 < threshold j)
    (hmean : ∀ j ∈ tests, (∑ ω, score ω j) ≤
      (Fintype.card Ω : ℝ) * ε j * threshold j) :
    ((Finset.univ.filter (fun ω => ∃ j ∈ tests, threshold j < score ω j)).card : ℝ) /
      Fintype.card Ω ≤ ∑ j ∈ tests, ε j := by
  classical
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hfilter :
      Finset.univ.filter (fun ω => ∃ j ∈ tests, threshold j < score ω j) =
      Finset.univ.filter (fun ω => ∃ j ∈ tests, 1 < score ω j / threshold j) := by
    apply Finset.filter_congr
    intro ω _
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    rw [lt_div_iff₀ (hpos j hj), one_mul]
  rw [hfilter]
  apply (div_le_iff₀ hΩ).2
  have hmarkov := card_exists_large_score_mul_le Finset.univ tests
    (fun ω j => score ω j / threshold j) 1
    (fun ω _ j hj => div_nonneg (hnonneg ω j hj) (hpos j hj).le)
  simp only [mul_one] at hmarkov
  calc
    ((Finset.univ.filter (fun ω => ∃ j ∈ tests, 1 < score ω j / threshold j)).card : ℝ) ≤
        ∑ j ∈ tests, ∑ ω, score ω j / threshold j := hmarkov
    _ = ∑ j ∈ tests, (∑ ω, score ω j) / threshold j := by
      simp_rw [Finset.sum_div]
    _ ≤ ∑ j ∈ tests, (Fintype.card Ω : ℝ) * ε j := by
      apply Finset.sum_le_sum
      intro j hj
      exact (div_le_iff₀ (hpos j hj)).2 (hmean j hj)
    _ = (∑ j ∈ tests, ε j) * Fintype.card Ω := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring



theorem exists_middle_thresholds_and_terminal_blocks (δ : ℝ) (hδ : δ < 1) :
    ∃ N : ℕ, ∀ (Ω J : Type) [Fintype Ω] [Nonempty Ω]
      (tests : Finset J) (score : Ω → J → ℝ) (threshold ε : J → ℝ)
      (s : Finset ℕ) (B : ℕ → Finset Ω),
      (∀ ω, ∀ j ∈ tests, 0 ≤ score ω j) →
      (∀ j ∈ tests, 0 < threshold j) →
      (∀ j ∈ tests, (∑ ω, score ω j) ≤
        (Fintype.card Ω : ℝ) * ε j * threshold j) →
      (∑ j ∈ tests, ε j) ≤ δ →
      (∀ u ∈ s, N ≤ u) →
      (∀ u ∈ s, ((B u).card : ℝ) / Fintype.card Ω ≤
        (u : ℝ) ^ (-(1 / 200 : ℝ))) →
      ∃ f : Fin 1000 → Ω, (∀ j ∈ tests, score (f 0) j ≤ threshold j) ∧
        ∀ u ∈ s, ∃ i : Fin 1000, f i ∉ B u := by
  classical
  obtain ⟨N, hN⟩ := IndependentBlockSelection.exists_middle_and_terminal_blocks δ hδ
  refine ⟨N, ?_⟩
  intro Ω J _ _ tests score threshold ε s B hnonneg hpos hmean hε hs hbad
  let middleBad := Finset.univ.filter (fun ω => ∃ j ∈ tests, threshold j < score ω j)
  have hmiddle : (middleBad.card : ℝ) / Fintype.card Ω ≤ δ :=
    (bad_threshold_fraction_le tests score threshold ε hnonneg hpos hmean).trans hε
  obtain ⟨f, hf, hterminal⟩ := hN Ω s B middleBad hs hmiddle hbad
  refine ⟨f, ?_, hterminal⟩
  intro j hj
  by_contra h
  apply hf
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, lt_of_not_ge h⟩

end Problem337.RandomSelection

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.FourierFailureBounds



theorem failure_fraction_le_exp {Ω L : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] (freq : Finset L) (phase : Ω → L → ℂ) (m w : ℝ)
    (hfreq : (freq.card : ℝ) ≤ Real.exp (4 * m / 10000))
    (hmoment : ∀ l ∈ freq, (∑ ω, ‖phase ω l‖ ^ 2) ≤
      (Fintype.card Ω : ℝ) * Real.exp (-w / 100)) :
    ((Finset.univ.filter (fun ω => ∃ l ∈ freq,
      Real.exp (-3 * m / 10000) < ‖phase ω l‖)).card : ℝ) /
      Fintype.card Ω ≤ Real.exp (m / 1000 - w / 100) := by
  classical
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hΩ).2
  have hmarkov := card_exists_large_norm_le_of_moments Finset.univ freq phase
    (Real.exp (-3 * m / 10000))
    ((Fintype.card Ω : ℝ) * Real.exp (-w / 100)) (Real.exp_pos _) hmoment
  calc
    ((Finset.univ.filter (fun ω => ∃ l ∈ freq,
        Real.exp (-3 * m / 10000) < ‖phase ω l‖)).card : ℝ) ≤
        (freq.card : ℝ) * ((Fintype.card Ω : ℝ) * Real.exp (-w / 100)) /
          Real.exp (-3 * m / 10000) ^ 2 := hmarkov
    _ ≤ Real.exp (4 * m / 10000) *
        ((Fintype.card Ω : ℝ) * Real.exp (-w / 100)) /
          Real.exp (-3 * m / 10000) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hfreq (by positivity)
    _ = Real.exp (m / 1000 - w / 100) * Fintype.card Ω := by
      have he : Real.exp (4 * m / 10000) * Real.exp (-w / 100) /
          Real.exp (-3 * m / 10000) ^ 2 = Real.exp (m / 1000 - w / 100) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
        congr 1
        ring
      calc
        _ = (Real.exp (4 * m / 10000) * Real.exp (-w / 100) /
          Real.exp (-3 * m / 10000) ^ 2) * Fintype.card Ω := by ring
        _ = _ := by rw [he]



theorem middle_failure_fraction_le {Ω L : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] (freq : Finset L) (phase : Ω → L → ℂ) (m w : ℝ)
    (hm : 0 ≤ m) (hw : (9999 / 10000 : ℝ) * m ≤ w)
    (hfreq : (freq.card : ℝ) ≤ Real.exp (4 * m / 10000))
    (hmoment : ∀ l ∈ freq, (∑ ω, ‖phase ω l‖ ^ 2) ≤
      (Fintype.card Ω : ℝ) * Real.exp (-w / 100)) :
    ((Finset.univ.filter (fun ω => ∃ l ∈ freq,
      Real.exp (-3 * m / 10000) < ‖phase ω l‖)).card : ℝ) /
      Fintype.card Ω ≤ Real.exp (-m / 200) := by
  apply (failure_fraction_le_exp freq phase m w hfreq hmoment).trans
  apply Real.exp_le_exp.mpr
  linarith



theorem terminal_failure_fraction_le {Ω L : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] (freq : Finset L) (phase : Ω → L → ℂ) (u : ℝ)
    (hu : 1 ≤ u)
    (hfreq : (freq.card : ℝ) ≤ Real.exp (4 * Real.log u / 10000))
    (hmoment : ∀ l ∈ freq, (∑ ω, ‖phase ω l‖ ^ 2) ≤
      (Fintype.card Ω : ℝ) * Real.exp (-Real.log u / 100)) :
    ((Finset.univ.filter (fun ω => ∃ l ∈ freq,
      Real.exp (-3 * Real.log u / 10000) < ‖phase ω l‖)).card : ℝ) /
      Fintype.card Ω ≤ u ^ (-(1 / 200 : ℝ)) := by
  apply (failure_fraction_le_exp freq phase (Real.log u) (Real.log u) hfreq hmoment).trans
  have hupos : 0 < u := by linarith
  rw [Real.rpow_def_of_pos hupos]
  apply Real.exp_le_exp.mpr
  have hlog := Real.log_nonneg hu
  linarith

end Problem337.FourierFailureBounds

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.LevelFailureMean


theorem sum_failure_counts {Ω U : Type*} [Fintype Ω] [DecidableEq Ω]
    (level : Finset U) (bad : Ω → U → Prop) [DecidableRel bad] :
    (∑ ω, ((level.filter (bad ω)).card : ℝ)) =
      ∑ u ∈ level, ((Finset.univ.filter (fun ω => bad ω u)).card : ℝ) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_comm



theorem level_failure_mean_le {Ω U : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] (level : Finset U) (bad : Ω → U → Prop) [DecidableRel bad]
    (X e : ℝ) (he : 0 ≤ e) (hlevel : (level.card : ℝ) ≤ X)
    (hbad : ∀ u ∈ level,
      ((Finset.univ.filter (fun ω => bad ω u)).card : ℝ) / Fintype.card Ω ≤ e) :
    (∑ ω, ((level.filter (bad ω)).card : ℝ)) ≤
      (Fintype.card Ω : ℝ) * e * X := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [sum_failure_counts]
  calc
    (∑ u ∈ level, ((Finset.univ.filter (fun ω => bad ω u)).card : ℝ)) ≤
        ∑ _u ∈ level, e * (Fintype.card Ω : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      exact (div_le_iff₀ hΩ).mp (hbad u hu)
    _ = (level.card : ℝ) * (e * Fintype.card Ω) := by simp
    _ ≤ X * (e * Fintype.card Ω) :=
      mul_le_mul_of_nonneg_right hlevel (by positivity)
    _ = (Fintype.card Ω : ℝ) * e * X := by ring


theorem middle_level_failure_mean_le {Ω U : Type*} [Fintype Ω] [Nonempty Ω]
    [DecidableEq Ω] (level : Finset U) (bad : Ω → U → Prop) [DecidableRel bad]
    (X m : ℝ) (hlevel : (level.card : ℝ) ≤ X)
    (hbad : ∀ u ∈ level,
      ((Finset.univ.filter (fun ω => bad ω u)).card : ℝ) / Fintype.card Ω ≤
        Real.exp (-m / 200)) :
    (∑ ω, ((level.filter (bad ω)).card : ℝ)) ≤ (Fintype.card Ω : ℝ) *
      Real.exp (-m / 250) * (X * Real.exp (-m / 1000)) := by
  have h := level_failure_mean_le level bad X (Real.exp (-m / 200))
    (Real.exp_pos _).le hlevel hbad
  have he : Real.exp (-m / 200) = Real.exp (-m / 250) * Real.exp (-m / 1000) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at h
  convert h using 1
  ring


theorem middle_level_budget_le_half (m : ℝ) (hm : 500000 ≤ m) :
    m * Real.exp (-m / 250) ≤ 1 / 2 := by
  have hm0 : 0 ≤ m := by linarith
  have hlin := Real.add_one_le_exp (m / 500)
  have hsq : (m / 500 + 1) ^ 2 ≤ Real.exp (m / 500) ^ 2 := by
    exact (sq_le_sq₀ (by positivity) (Real.exp_pos _).le).mpr hlin
  have heq : Real.exp (m / 500) ^ 2 = Real.exp (m / 250) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [heq] at hsq
  have hlarge : 2 * m ≤ Real.exp (m / 250) := by
    nlinarith
  rw [show -m / 250 = -(m / 250) by ring, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  linarith




theorem exists_good_levels_and_terminal_blocks :
    ∃ N : ℕ, ∀ (Ω J : Type) [Fintype Ω] [Nonempty Ω]
      (tests : Finset J) (level : J → Finset ℕ) (X : J → ℝ) (m : ℝ)
      (middleBad terminalBad : Ω → ℕ → Prop)
      [DecidableRel middleBad] [DecidableRel terminalBad] (terminal : Finset ℕ),
      500000 ≤ m → (tests.card : ℝ) ≤ m →
      (∀ j ∈ tests, 0 < X j) →
      (∀ j ∈ tests, ((level j).card : ℝ) ≤ X j) →
      (∀ j ∈ tests, ∀ u ∈ level j,
        ((Finset.univ.filter (fun ω => middleBad ω u)).card : ℝ) /
          Fintype.card Ω ≤ Real.exp (-m / 200)) →
      (∀ u ∈ terminal, N ≤ u) →
      (∀ u ∈ terminal,
        ((Finset.univ.filter (fun ω => terminalBad ω u)).card : ℝ) /
          Fintype.card Ω ≤ (u : ℝ) ^ (-(1 / 200 : ℝ))) →
      ∃ f : Fin 1000 → Ω,
        (∀ j ∈ tests,
          (((level j).filter (middleBad (f 0))).card : ℝ) ≤
            X j * Real.exp (-m / 1000)) ∧
        ∀ u ∈ terminal, ∃ i : Fin 1000, ¬ terminalBad (f i) u := by
  classical
  obtain ⟨N, hN⟩ := RandomSelection.exists_middle_thresholds_and_terminal_blocks
    (1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, ?_⟩
  intro Ω J _ _ tests level X m middleBad terminalBad _ _ terminal
    hm htests hX hlevel hmiddle hterminal hbad
  let score : Ω → J → ℝ := fun ω j => ((level j).filter (middleBad ω)).card
  let threshold : J → ℝ := fun j => X j * Real.exp (-m / 1000)
  let ε : J → ℝ := fun _ => Real.exp (-m / 250)
  let B : ℕ → Finset Ω := fun u => Finset.univ.filter (fun ω => terminalBad ω u)
  have hnonneg : ∀ ω, ∀ j ∈ tests, 0 ≤ score ω j := by
    intros
    exact Nat.cast_nonneg _
  have hpos : ∀ j ∈ tests, 0 < threshold j := by
    intro j hj
    exact mul_pos (hX j hj) (Real.exp_pos _)
  have hmean : ∀ j ∈ tests, (∑ ω, score ω j) ≤
      (Fintype.card Ω : ℝ) * ε j * threshold j := by
    intro j hj
    exact middle_level_failure_mean_le (level j) middleBad (X j) m
      (hlevel j hj) (hmiddle j hj)
  have herror : (∑ j ∈ tests, ε j) ≤ (1 / 2 : ℝ) := by
    dsimp [ε]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right htests (Real.exp_pos _).le).trans
      (middle_level_budget_le_half m hm)
  obtain ⟨f, hf, ht⟩ := hN Ω J tests score threshold ε terminal B
    hnonneg hpos hmean herror hterminal hbad
  refine ⟨f, hf, ?_⟩
  intro u hu
  obtain ⟨i, hi⟩ := ht u hu
  exact ⟨i, by simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using hi⟩

end Problem337.LevelFailureMean

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.FourierCommonRealization




theorem exists_common_fourier_realization :
    ∃ N : ℕ, ∀ (Ω J : Type) [Fintype Ω] [Nonempty Ω]
      (tests : Finset J) (level : J → Finset ℕ) (X : J → ℝ) (m : ℝ)
      (freq : Finset ℕ) (terminalFreq : ℕ → Finset ℕ)
      (phase : Ω → ℕ → ℕ → ℂ) (w : ℕ → ℝ) (terminal : Finset ℕ),
      500000 ≤ m → (tests.card : ℝ) ≤ m →
      (∀ j ∈ tests, 0 < X j) →
      (∀ j ∈ tests, ((level j).card : ℝ) ≤ X j) →
      ((freq.card : ℝ) ≤ Real.exp (4 * m / 10000)) →
      (∀ j ∈ tests, ∀ u ∈ level j, (9999 / 10000 : ℝ) * m ≤ w u) →
      (∀ j ∈ tests, ∀ u ∈ level j, ∀ l ∈ freq,
        (∑ ω, ‖phase ω u l‖ ^ 2) / Fintype.card Ω ≤ Real.exp (-w u / 100)) →
      (∀ u ∈ terminal, N ≤ u) →
      (∀ u ∈ terminal, ((terminalFreq u).card : ℝ) ≤
        Real.exp (4 * Real.log (u : ℝ) / 10000)) →
      (∀ u ∈ terminal, ∀ l ∈ terminalFreq u,
        (∑ ω, ‖phase ω u l‖ ^ 2) / Fintype.card Ω ≤
          Real.exp (-Real.log (u : ℝ) / 100)) →
      ∃ f : Fin 1000 → Ω,
        (∀ j ∈ tests,
          (((level j).filter (fun u => ∃ l ∈ freq,
            Real.exp (-3 * m / 10000) < ‖phase (f 0) u l‖)).card : ℝ) ≤
              X j * Real.exp (-m / 1000)) ∧
        ∀ u ∈ terminal, ∃ i : Fin 1000, ∀ l ∈ terminalFreq u,
          ‖phase (f i) u l‖ ≤ Real.exp (-3 * Real.log (u : ℝ) / 10000) := by
  classical
  obtain ⟨N, hN⟩ := LevelFailureMean.exists_good_levels_and_terminal_blocks
  refine ⟨max N 1, ?_⟩
  intro Ω J _ _ tests level X m freq terminalFreq phase w terminal
    hm htests hX hlevels hfreq hw hmoment hterminal htfreq htmoment
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  let middleBad : Ω → ℕ → Prop := fun ω u =>
    ∃ l ∈ freq, Real.exp (-3 * m / 10000) < ‖phase ω u l‖
  let terminalBad : Ω → ℕ → Prop := fun ω u =>
    ∃ l ∈ terminalFreq u,
      Real.exp (-3 * Real.log (u : ℝ) / 10000) < ‖phase ω u l‖
  have hmiddle : ∀ j ∈ tests, ∀ u ∈ level j,
      ((Finset.univ.filter (fun ω => middleBad ω u)).card : ℝ) /
        Fintype.card Ω ≤ Real.exp (-m / 200) := by
    intro j hj u hu
    apply FourierFailureBounds.middle_failure_fraction_le
      freq (fun ω l => phase ω u l) m (w u) (by linarith) (hw j hj u hu) hfreq
    intro l hl
    have h := (div_le_iff₀ hΩ).mp (hmoment j hj u hu l hl)
    simpa only [mul_comm] using h
  have htcut : ∀ u ∈ terminal, N ≤ u := by
    intro u hu
    exact (le_max_left N 1).trans (hterminal u hu)
  have hbad : ∀ u ∈ terminal,
      ((Finset.univ.filter (fun ω => terminalBad ω u)).card : ℝ) /
        Fintype.card Ω ≤ (u : ℝ) ^ (-(1 / 200 : ℝ)) := by
    intro u hu
    have hu1 : 1 ≤ u := (le_max_right N 1).trans (hterminal u hu)
    apply FourierFailureBounds.terminal_failure_fraction_le
      (terminalFreq u) (fun ω l => phase ω u l) (u : ℝ)
      (by exact_mod_cast hu1) (htfreq u hu)
    intro l hl
    have h := (div_le_iff₀ hΩ).mp (htmoment u hu l hl)
    simpa only [mul_comm] using h
  obtain ⟨f, hf, ht⟩ := hN Ω J tests level X m middleBad terminalBad terminal
    hm htests hX hlevels hmiddle htcut hbad
  refine ⟨f, hf, ?_⟩
  intro u hu
  obtain ⟨i, hi⟩ := ht u hu
  refine ⟨i, ?_⟩
  intro l hl
  exact le_of_not_gt (fun h => hi ⟨l, hl, h⟩)

end Problem337.FourierCommonRealization

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.RandomProducts


def sampledMean {m : ℕ} {P : Finset ℕ}
    (p : (Fin m × Bool) → P) (u l : ℕ) : ℂ :=
  if hu : u = 0 then 0 else
    letI : NeZero u := ⟨hu⟩
    𝔼 I : Fin m → Bool, sampledPhase u l p I

@[simp] theorem sampledMean_eq {m : ℕ} {P : Finset ℕ}
    (p : (Fin m × Bool) → P) (u l : ℕ) [NeZero u] :
    sampledMean p u l = 𝔼 I : Fin m → Bool, sampledPhase u l p I := by
  simp [sampledMean, NeZero.ne u]


theorem sampledMean_second_moment_bound
    (S : ℝ) (hS : 3 ≤ S) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, Nat.Prime p)
    (hinterval : ∀ p ∈ P, S ^ 100 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S ^ 101)
    (hsize : S ^ 99 ≤ (P.card : ℝ)) (u l : ℕ) (hu : 0 < u)
    (hV : 100000 * Real.log S ≤ Real.log (u : ℝ))
    (hVS : Real.log (u : ℝ) ≤ S) (hl : 0 < l)
    (hlbound : (l : ℝ) ≤ Real.exp (min (blockLength S : ℝ) (Real.log (u : ℝ)) / 200)) :
    (∑ p : (Fin (blockLength S) × Bool) → P, ‖sampledMean p u l‖ ^ 2) /
      Fintype.card ((Fin (blockLength S) × Bool) → P) ≤
        Real.exp (-min (blockLength S : ℝ) (Real.log (u : ℝ)) / 100) := by
  let : NeZero u := ⟨Nat.ne_of_gt hu⟩
  simpa only [sampledMean_eq, Fintype.expect_eq_sum_div_card] using
    sampled_product_second_moment_log_bound S hS P hprime hinterval hsize u l
      hV hVS hl hlbound



theorem exists_common_sampled_realization :
    ∃ N : ℕ, ∀ (S : ℝ) (P : Finset ℕ) (J : Type)
      (tests : Finset J) (level : J → Finset ℕ) (X : J → ℝ)
      (freq : Finset ℕ) (terminalFreq : ℕ → Finset ℕ) (terminal : Finset ℕ),
      3 ≤ S →
      (∀ p ∈ P, Nat.Prime p) →
      (∀ p ∈ P, S ^ 100 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S ^ 101) →
      S ^ 99 ≤ (P.card : ℝ) →
      500000 ≤ (blockLength S : ℝ) →
      (tests.card : ℝ) ≤ (blockLength S : ℝ) →
      (∀ j ∈ tests, 0 < X j) →
      (∀ j ∈ tests, ((level j).card : ℝ) ≤ X j) →
      (freq.card : ℝ) ≤ Real.exp (4 * (blockLength S : ℝ) / 10000) →
      (∀ j ∈ tests, ∀ u ∈ level j, 0 < u ∧
        100000 * Real.log S ≤ Real.log (u : ℝ) ∧ Real.log (u : ℝ) ≤ S ∧
        (9999 / 10000 : ℝ) * (blockLength S : ℝ) ≤ Real.log (u : ℝ)) →
      (∀ j ∈ tests, ∀ u ∈ level j, ∀ l ∈ freq, 0 < l ∧
        (l : ℝ) ≤ Real.exp (min (blockLength S : ℝ) (Real.log (u : ℝ)) / 200)) →
      (∀ u ∈ terminal, max N 1 ≤ u ∧
        100000 * Real.log S ≤ Real.log (u : ℝ) ∧
        Real.log (u : ℝ) ≤ min (blockLength S : ℝ) S) →
      (∀ u ∈ terminal, ((terminalFreq u).card : ℝ) ≤
        Real.exp (4 * Real.log (u : ℝ) / 10000)) →
      (∀ u ∈ terminal, ∀ l ∈ terminalFreq u, 0 < l ∧
        (l : ℝ) ≤ Real.exp (Real.log (u : ℝ) / 200)) →
      ∃ f : Fin 1000 → ((Fin (blockLength S) × Bool) → P),
        (∀ j ∈ tests,
          (((level j).filter (fun u => ∃ l ∈ freq,
            Real.exp (-3 * (blockLength S : ℝ) / 10000) <
              ‖sampledMean (f 0) u l‖)).card : ℝ) ≤
                X j * Real.exp (-(blockLength S : ℝ) / 1000)) ∧
        ∀ u ∈ terminal, ∃ i : Fin 1000, ∀ l ∈ terminalFreq u,
          ‖sampledMean (f i) u l‖ ≤ Real.exp (-3 * Real.log (u : ℝ) / 10000) := by
  classical
  obtain ⟨N, hN⟩ := FourierCommonRealization.exists_common_fourier_realization
  refine ⟨N, ?_⟩
  intro S P J tests level X freq terminalFreq terminal hS hp hi hs hm ht hX hlevel
    hf hmid hmf hterminal htf htl
  have hcard : 0 < (P.card : ℝ) := lt_of_lt_of_le (by positivity) hs
  have hP : P.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcard)
  let : Nonempty P := hP.to_subtype
  apply hN ((Fin (blockLength S) × Bool) → P) J tests level X
    (blockLength S : ℝ) freq terminalFreq sampledMean
    (fun u => min (blockLength S : ℝ) (Real.log (u : ℝ))) terminal
    hm ht hX hlevel hf
  · intro j hj u hu
    apply le_min
    · have : (0 : ℝ) ≤ blockLength S := Nat.cast_nonneg _
      nlinarith
    · exact (hmid j hj u hu).2.2.2
  · intro j hj u hu l hl
    exact sampledMean_second_moment_bound S hS P hp hi hs u l
      (hmid j hj u hu).1 (hmid j hj u hu).2.1 (hmid j hj u hu).2.2.1
      (hmf j hj u hu l hl).1 (hmf j hj u hu l hl).2
  · intro u hu
    exact (le_max_left N 1).trans (hterminal u hu).1
  · exact htf
  · intro u hu l hl
    have hmin : min (blockLength S : ℝ) (Real.log (u : ℝ)) = Real.log (u : ℝ) :=
      min_eq_right ((hterminal u hu).2.2.trans (min_le_left _ _))
    have hu0 : 0 < u := by have := (le_max_right N 1).trans (hterminal u hu).1; omega
    have hbound := (htl u hu l hl).2
    rw [← hmin] at hbound
    have h := sampledMean_second_moment_bound S hS P hp hi hs u l hu0
      (hterminal u hu).2.1 ((hterminal u hu).2.2.trans (min_le_right _ _))
      (htl u hu l hl).1 hbound
    simpa only [hmin] using h

end Problem337.RandomProducts

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.ResidueConstruction


theorem exists_binary_factor {x : ℝ} (hx : 1 ≤ x) :
    ∃ a : ℕ, x ≤ (2 : ℝ) ^ a ∧ (2 : ℝ) ^ a ≤ 2 * x ∧
      (a : ℝ) * Real.log 2 ≤ Real.log x + Real.log 2 := by
  obtain ⟨n, hn, hnx⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  have hxpos : 0 < x := by linarith
  have hpow : (2 : ℝ) ^ (n + 1) ≤ 2 * x := by
    rw [pow_succ]
    nlinarith
  refine ⟨n + 1, hnx.le, hpow, ?_⟩
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ (n + 1)) hpow
  rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hxpos)] at hlog
  linarith

theorem exists_binary_cutoff {S : ℝ} (hS : 1 ≤ S) (D : ℕ) :
    ∃ a : ℕ, S ^ D ≤ (2 : ℝ) ^ a ∧
      (a : ℝ) * Real.log 2 ≤ (D : ℝ) * Real.log S + Real.log 2 := by
  obtain ⟨a, ha, _, hlog⟩ := exists_binary_factor (one_le_pow₀ hS)
  refine ⟨a, ha, ?_⟩
  simpa only [Real.log_pow] using hlog


def auxiliaryDenominator {m R : ℕ} (a : ℕ) (p : Fin m → ℕ)
    (q : Fin R → Fin m → Fin 2 → ℕ) : ℕ :=
  2 ^ a * (∏ j, p j) * ∏ i, ∏ j, ∏ e, q i j e


def subsetEntry {m : ℕ} (p : Fin m → ℕ) (I : Fin m → Fin 2) : ℕ :=
  ∏ j, p j ^ (I j).val


def pairedEntry {m : ℕ} (q : Fin m → Fin 2 → ℕ) (I : Fin m → Fin 2) : ℕ :=
  ∏ j, q j (I j)

theorem subsetEntry_dvd_product {m : ℕ} (p : Fin m → ℕ) (I : Fin m → Fin 2) :
    subsetEntry p I ∣ ∏ j, p j := by
  apply Finset.prod_dvd_prod_of_dvd
  intro j hj
  have hI : (I j).val = 0 ∨ (I j).val = 1 := by omega
  rcases hI with hI | hI <;> simp [hI]


theorem prime_dvd_subsetEntry_iff {m : ℕ} (p : Fin m → ℕ)
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p)
    (I : Fin m → Fin 2) (j : Fin m) :
    p j ∣ subsetEntry p I ↔ (I j).val = 1 := by
  constructor
  · intro h
    obtain ⟨k, hk, hdiv⟩ :=
      ((Nat.prime_iff.mp (hp j)).dvd_finsetProd_iff (fun k => p k ^ (I k).val)).mp h
    have hjk : j = k := hinj (Nat.prime_eq_prime_of_dvd_pow (hp j) (hp k) hdiv)
    subst k
    have hI : (I j).val = 0 ∨ (I j).val = 1 := by omega
    rcases hI with hI | hI
    · simp only [hI, pow_zero] at hdiv
      exact False.elim ((hp j).not_dvd_one hdiv)
    · exact hI
  · intro hI
    apply dvd_trans (show p j ∣ p j ^ (I j).val by simp [hI])
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)


theorem subsetEntry_injective {m : ℕ} (p : Fin m → ℕ)
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) :
    Function.Injective (subsetEntry p) := by
  intro I J hIJ
  funext j
  apply Fin.ext
  have hiff : (I j).val = 1 ↔ (J j).val = 1 := by
    rw [← prime_dvd_subsetEntry_iff p hp hinj I j,
      ← prime_dvd_subsetEntry_iff p hp hinj J j, hIJ]
  have hi := (I j).isLt
  have hj := (J j).isLt
  omega

theorem subsetEntry_image_card {m : ℕ} (p : Fin m → ℕ)
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) :
    (Finset.univ.image (subsetEntry p)).card = 2 ^ m := by
  rw [Finset.card_image_of_injective _ (subsetEntry_injective p hp hinj)]
  simp

theorem pairedEntry_dvd_product {m : ℕ} (q : Fin m → Fin 2 → ℕ)
    (I : Fin m → Fin 2) : pairedEntry q I ∣ ∏ j, ∏ e, q j e := by
  apply Finset.prod_dvd_prod_of_dvd
  intro j hj
  exact Finset.dvd_prod_of_mem (q j) (Finset.mem_univ (I j))

theorem binary_factor_dvd_auxiliary {m R : ℕ} (a : ℕ) (p : Fin m → ℕ)
    (q : Fin R → Fin m → Fin 2 → ℕ) :
    2 ^ a ∣ auxiliaryDenominator a p q := by
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _


theorem ceiling_binary_factor_dvd_auxiliary {m R : ℕ} (a D : ℕ) (p : Fin m → ℕ)
    (q : Fin R → Fin m → Fin 2 → ℕ) {S : ℝ} (hS : 0 < S)
    (hcut : S ^ D ≤ (2 : ℝ) ^ a) :
    2 ^ ⌈(D : ℝ) * Real.log S / Real.log 2⌉₊ ∣ auxiliaryDenominator a p q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (pow_pos hS D) hcut
  rw [Real.log_pow, Real.log_pow] at hlog
  have hceil : ⌈(D : ℝ) * Real.log S / Real.log 2⌉₊ ≤ a := by
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ hlog2).mpr hlog
  exact (pow_dvd_pow 2 hceil).trans (binary_factor_dvd_auxiliary a p q)

theorem subsetEntry_dvd_auxiliary {m R : ℕ} (a : ℕ) (p : Fin m → ℕ)
    (q : Fin R → Fin m → Fin 2 → ℕ) (I : Fin m → Fin 2) :
    subsetEntry p I ∣ auxiliaryDenominator a p q := by
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (subsetEntry_dvd_product p I) _) _

theorem pairedEntry_dvd_auxiliary {m R : ℕ} (a : ℕ) (p : Fin m → ℕ)
    (q : Fin R → Fin m → Fin 2 → ℕ) (i : Fin R) (I : Fin m → Fin 2) :
    pairedEntry (q i) I ∣ auxiliaryDenominator a p q := by
  apply dvd_mul_of_dvd_right
  exact (pairedEntry_dvd_product (q i) I).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ j, ∏ e, q i j e) (Finset.mem_univ i))

theorem auxiliaryDenominator_pos {m R : ℕ} (a : ℕ) (p : Fin m → ℕ)
    (q : Fin R → Fin m → Fin 2 → ℕ) (hp : ∀ j, 0 < p j)
    (hq : ∀ i j e, 0 < q i j e) : 0 < auxiliaryDenominator a p q := by
  unfold auxiliaryDenominator
  apply Nat.mul_pos
  · exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun j _ => hp j))
  · exact Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ =>
      Finset.prod_pos (fun e _ => hq i j e)))

theorem subsetEntry_pos {m : ℕ} (p : Fin m → ℕ) (hp : ∀ j, 0 < p j)
    (I : Fin m → Fin 2) : 0 < subsetEntry p I := by
  exact Finset.prod_pos (fun j _ => pow_pos (hp j) _)

theorem pairedEntry_pos {m : ℕ} (q : Fin m → Fin 2 → ℕ)
    (hq : ∀ j e, 0 < q j e) (I : Fin m → Fin 2) : 0 < pairedEntry q I := by
  exact Finset.prod_pos (fun j _ => hq j (I j))

private theorem log_nat_product {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (hf : ∀ i, 0 < f i) :
    Real.log ((∏ i, f i : ℕ) : ℝ) = ∑ i, Real.log (f i : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod]
  intro i hi
  exact_mod_cast (Nat.ne_of_gt (hf i))

theorem log_auxiliaryDenominator {m R : ℕ} (a : ℕ) (p : Fin m → ℕ)
    (q : Fin R → Fin m → Fin 2 → ℕ) (hp : ∀ j, 0 < p j)
    (hq : ∀ i j e, 0 < q i j e) :
    Real.log (auxiliaryDenominator a p q : ℝ) =
      (a : ℝ) * Real.log 2 + (∑ j, Real.log (p j : ℝ)) +
        ∑ i, ∑ j, ∑ e, Real.log (q i j e : ℝ) := by
  have hP : (0 : ℝ) < (∏ j, p j : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun j _ => hp j)
  have hQ : (0 : ℝ) < (∏ i, ∏ j, ∏ e, q i j e : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ =>
      Finset.prod_pos (fun e _ => hq i j e)))
  have hqi : ∀ i, 0 < ∏ j, ∏ e, q i j e := fun i =>
    Finset.prod_pos (fun j _ => Finset.prod_pos (fun e _ => hq i j e))
  have hqj : ∀ i j, 0 < ∏ e, q i j e := fun i j =>
    Finset.prod_pos (fun e _ => hq i j e)
  have hlogQ : Real.log ((∏ i, ∏ j, ∏ e, q i j e : ℕ) : ℝ) =
      ∑ i, ∑ j, ∑ e, Real.log (q i j e : ℝ) := by
    rw [log_nat_product _ hqi]
    apply Finset.sum_congr rfl
    intro i hi
    rw [log_nat_product _ (hqj i)]
    apply Finset.sum_congr rfl
    intro j hj
    exact log_nat_product _ (hq i j)
  unfold auxiliaryDenominator
  rw [Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (mul_ne_zero (by positivity) (ne_of_gt hP)) (ne_of_gt hQ),
    Real.log_mul (by positivity) (ne_of_gt hP), Nat.cast_pow, Real.log_pow,
    log_nat_product p hp, hlogQ]
  norm_num


theorem log_auxiliaryDenominator_le {m R : ℕ} (a : ℕ) (p : Fin m → ℕ)
    (q : Fin R → Fin m → Fin 2 → ℕ) (hp : ∀ j, 0 < p j)
    (hq : ∀ i j e, 0 < q i j e) (U : ℝ)
    (hpU : ∀ j, Real.log (p j : ℝ) ≤ U)
    (hqU : ∀ i j e, Real.log (q i j e : ℝ) ≤ U) :
    Real.log (auxiliaryDenominator a p q : ℝ) ≤
      (a : ℝ) * Real.log 2 + (2 * (R : ℝ) + 1) * (m : ℝ) * U := by
  have hP : (∑ j, Real.log (p j : ℝ)) ≤ (m : ℝ) * U := by
    calc
      _ ≤ ∑ _j : Fin m, U := Finset.sum_le_sum (fun j _ => hpU j)
      _ = (m : ℝ) * U := by simp
  have hQ : (∑ i, ∑ j, ∑ e, Real.log (q i j e : ℝ)) ≤
      2 * (R : ℝ) * (m : ℝ) * U := by
    calc
      _ ≤ ∑ _i : Fin R, ∑ _j : Fin m, ∑ _e : Fin 2, U := by
        exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          Finset.sum_le_sum (fun e _ => hqU i j e)))
      _ = 2 * (R : ℝ) * (m : ℝ) * U := by simp; ring
  rw [log_auxiliaryDenominator a p q hp hq]
  nlinarith

theorem log_auxiliaryDenominator_ge {m R : ℕ} (a : ℕ) (p : Fin m → ℕ)
    (q : Fin R → Fin m → Fin 2 → ℕ) (hp : ∀ j, 0 < p j)
    (hq : ∀ i j e, 0 < q i j e) (L : ℝ)
    (hpL : ∀ j, L ≤ Real.log (p j : ℝ)) :
    (m : ℝ) * L ≤ Real.log (auxiliaryDenominator a p q : ℝ) := by
  have hP : (m : ℝ) * L ≤ ∑ j, Real.log (p j : ℝ) := by
    calc
      _ = ∑ _j : Fin m, L := by simp
      _ ≤ ∑ j, Real.log (p j : ℝ) := Finset.sum_le_sum (fun j _ => hpL j)
  have hQ : 0 ≤ ∑ i, ∑ j, ∑ e, Real.log (q i j e : ℝ) := by
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      Finset.sum_nonneg (fun e _ => Real.log_nonneg (by
        exact_mod_cast (show 1 ≤ q i j e from hq i j e)))))
  have ha : 0 ≤ (a : ℝ) * Real.log 2 := by positivity
  rw [log_auxiliaryDenominator a p q hp hq]
  linarith

theorem log_pairedEntry_le {m : ℕ} (q : Fin m → Fin 2 → ℕ)
    (hq : ∀ j e, 0 < q j e) (I : Fin m → Fin 2) (U : ℝ)
    (hqU : ∀ j e, Real.log (q j e : ℝ) ≤ U) :
    Real.log (pairedEntry q I : ℝ) ≤ (m : ℝ) * U := by
  rw [pairedEntry, log_nat_product _ (fun j => hq j (I j))]
  calc
    _ ≤ ∑ _j : Fin m, U := Finset.sum_le_sum (fun j _ => hqU j (I j))
    _ = (m : ℝ) * U := by simp

theorem log_subsetEntry_le {m : ℕ} (p : Fin m → ℕ) (hp : ∀ j, 0 < p j)
    (I : Fin m → Fin 2) (U : ℝ) (hU : 0 ≤ U)
    (hpU : ∀ j, Real.log (p j : ℝ) ≤ U) :
    Real.log (subsetEntry p I : ℝ) ≤ (m : ℝ) * U := by
  rw [subsetEntry, log_nat_product _ (fun j => pow_pos (hp j) _)]
  calc
    _ ≤ ∑ _j : Fin m, U := by
      apply Finset.sum_le_sum
      intro j hj
      have hI : (I j).val = 0 ∨ (I j).val = 1 := by omega
      rcases hI with hI | hI
      · simpa [hI] using hU
      · simpa [hI] using hpU j
    _ = (m : ℝ) * U := by simp



theorem residue_size_budget {S : ℝ} {m a : ℕ}
    (hlog : 1 ≤ Real.log S) (hlarge : 100 * Real.log S ≤ S)
    (hmLower : S - Real.log S ≤ (m : ℝ) * Real.log S)
    (hmUpper : (m : ℝ) * Real.log S ≤ S)
    (ha : (a : ℝ) * Real.log 2 ≤ 100000 * Real.log S + Real.log 2) :
    S < (m : ℝ) * (100 * Real.log S) ∧
      (a : ℝ) * Real.log 2 + (2 * (1000 : ℝ) + 1) * (m : ℝ) *
        (100 * Real.log S + Real.log 2) ≤ 204204 * S ∧
      (m : ℝ) * (100 * Real.log S + Real.log 2) ≤ 101 * S := by
  have htwo : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hmpos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm : (m : ℝ) ≤ S := by
    have := mul_le_mul_of_nonneg_left hlog hmpos
    nlinarith
  have hm2 : (m : ℝ) * Real.log 2 ≤ S := by
    have := mul_le_mul_of_nonneg_left htwo hmpos
    nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith


theorem auxiliaryDenominator_exp_bounds {m R : ℕ} (a : ℕ) (p : Fin m → ℕ)
    (q : Fin R → Fin m → Fin 2 → ℕ) (hp : ∀ j, 0 < p j)
    (hq : ∀ i j e, 0 < q i j e) (S L U D : ℝ)
    (hpL : ∀ j, L ≤ Real.log (p j : ℝ))
    (hpU : ∀ j, Real.log (p j : ℝ) ≤ U)
    (hqU : ∀ i j e, Real.log (q i j e : ℝ) ≤ U)
    (hLower : S < (m : ℝ) * L)
    (hUpper : (a : ℝ) * Real.log 2 + (2 * (R : ℝ) + 1) * (m : ℝ) * U ≤ D * S) :
    Real.exp S < (auxiliaryDenominator a p q : ℝ) ∧
      (auxiliaryDenominator a p q : ℝ) ≤ Real.exp (D * S) := by
  have hpos : (0 : ℝ) < auxiliaryDenominator a p q := by
    exact_mod_cast auxiliaryDenominator_pos a p q hp hq
  constructor
  · calc
      Real.exp S < Real.exp (Real.log (auxiliaryDenominator a p q : ℝ)) :=
        Real.exp_lt_exp.mpr (hLower.trans_le (log_auxiliaryDenominator_ge a p q hp hq L hpL))
      _ = (auxiliaryDenominator a p q : ℝ) := Real.exp_log hpos
  · calc
      (auxiliaryDenominator a p q : ℝ) = Real.exp (Real.log (auxiliaryDenominator a p q : ℝ)) :=
        (Real.exp_log hpos).symm
      _ ≤ Real.exp (D * S) := Real.exp_le_exp.mpr
        ((log_auxiliaryDenominator_le a p q hp hq U hpU hqU).trans hUpper)



theorem construct_residue_denominator {m : ℕ} (p : Fin m → ℕ)
    (q : Fin 1000 → Fin m → Fin 2 → ℕ) (hp : ∀ j, 0 < p j)
    (hq : ∀ i j e, 0 < q i j e) {S : ℝ}
    (hS : 1 ≤ S) (hlog : 1 ≤ Real.log S) (hlarge : 100 * Real.log S ≤ S)
    (hmLower : S - Real.log S ≤ (m : ℝ) * Real.log S)
    (hmUpper : (m : ℝ) * Real.log S ≤ S)
    (hpL : ∀ j, 100 * Real.log S ≤ Real.log (p j : ℝ))
    (hpU : ∀ j, Real.log (p j : ℝ) ≤ 100 * Real.log S + Real.log 2)
    (hqU : ∀ i j e, Real.log (q i j e : ℝ) ≤ 100 * Real.log S + Real.log 2) :
    ∃ M : ℕ, Real.exp S < (M : ℝ) ∧ (M : ℝ) ≤ Real.exp (204204 * S) ∧
      2 ^ ⌈100000 * Real.log S / Real.log 2⌉₊ ∣ M ∧
      (∀ I : Fin m → Fin 2, subsetEntry p I ∣ M ∧ 1 ≤ subsetEntry p I ∧
        (subsetEntry p I : ℝ) ≤ Real.exp (101 * S)) ∧
      (∀ i (I : Fin m → Fin 2), pairedEntry (q i) I ∣ M ∧ 1 ≤ pairedEntry (q i) I ∧
        (pairedEntry (q i) I : ℝ) ≤ Real.exp (101 * S)) := by
  obtain ⟨a, hcut, ha⟩ := exists_binary_cutoff hS 100000
  norm_num only [Nat.cast_ofNat] at ha
  obtain ⟨hLower, hUpper, hEntry⟩ := residue_size_budget hlog hlarge hmLower hmUpper ha
  obtain ⟨hMl, hMu⟩ := auxiliaryDenominator_exp_bounds a p q hp hq S
    (100 * Real.log S) (100 * Real.log S + Real.log 2) 204204
    hpL hpU hqU hLower (by simpa using hUpper)
  refine ⟨auxiliaryDenominator a p q, hMl, hMu, ?_, ?_, ?_⟩
  · simpa using ceiling_binary_factor_dvd_auxiliary a 100000 p q (by linarith : 0 < S) hcut
  · intro I
    have hpos := subsetEntry_pos p hp I
    refine ⟨subsetEntry_dvd_auxiliary a p q I, hpos, ?_⟩
    calc
      (subsetEntry p I : ℝ) = Real.exp (Real.log (subsetEntry p I : ℝ)) :=
        (Real.exp_log (by exact_mod_cast hpos)).symm
      _ ≤ Real.exp (101 * S) := Real.exp_le_exp.mpr
        ((log_subsetEntry_le p hp I _ (by positivity) hpU).trans hEntry)
  · intro i I
    have hpos := pairedEntry_pos (q i) (hq i) I
    refine ⟨pairedEntry_dvd_auxiliary a p q i I, hpos, ?_⟩
    calc
      (pairedEntry (q i) I : ℝ) = Real.exp (Real.log (pairedEntry (q i) I : ℝ)) :=
        (Real.exp_log (by exact_mod_cast hpos)).symm
      _ ≤ Real.exp (101 * S) := Real.exp_le_exp.mpr
        ((log_pairedEntry_le (q i) (hq i) I _ (hqU i)).trans hEntry)

end Problem337.ResidueConstruction

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337.ResidueConstruction


theorem residue_size_budget_wide {S : ℝ} {m a : ℕ}
    (hlog : 1 ≤ Real.log S) (hlarge : 100 * Real.log S ≤ S)
    (hmLower : S - Real.log S ≤ (m : ℝ) * Real.log S)
    (hmUpper : (m : ℝ) * Real.log S ≤ S)
    (ha : (a : ℝ) * Real.log 2 ≤ 100000 * Real.log S + Real.log 2) :
    S < (m : ℝ) * (100 * Real.log S) ∧
      (a : ℝ) * Real.log 2 + (2 * (1000 : ℝ) + 1) * (m : ℝ) *
        (101 * Real.log S) ≤ 204204 * S ∧
      (m : ℝ) * (101 * Real.log S) ≤ 101 * S := by
  have htwo : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  constructor
  · nlinarith
  constructor <;> nlinarith


theorem construct_residue_denominator_wide {m : ℕ} (p : Fin m → ℕ)
    (q : Fin 1000 → Fin m → Fin 2 → ℕ) (hp : ∀ j, 0 < p j)
    (hq : ∀ i j e, 0 < q i j e) {S : ℝ}
    (hS : 1 ≤ S) (hlog : 1 ≤ Real.log S) (hlarge : 100 * Real.log S ≤ S)
    (hmLower : S - Real.log S ≤ (m : ℝ) * Real.log S)
    (hmUpper : (m : ℝ) * Real.log S ≤ S)
    (hpL : ∀ j, 100 * Real.log S ≤ Real.log (p j : ℝ))
    (hpU : ∀ j, Real.log (p j : ℝ) ≤ 101 * Real.log S)
    (hqU : ∀ i j e, Real.log (q i j e : ℝ) ≤ 101 * Real.log S) :
    ∃ M : ℕ, Real.exp S < (M : ℝ) ∧ (M : ℝ) ≤ Real.exp (204204 * S) ∧
      2 ^ ⌈100000 * Real.log S / Real.log 2⌉₊ ∣ M ∧
      (∀ I : Fin m → Fin 2, subsetEntry p I ∣ M ∧ 1 ≤ subsetEntry p I ∧
        (subsetEntry p I : ℝ) ≤ Real.exp (101 * S)) ∧
      (∀ i (I : Fin m → Fin 2), pairedEntry (q i) I ∣ M ∧ 1 ≤ pairedEntry (q i) I ∧
        (pairedEntry (q i) I : ℝ) ≤ Real.exp (101 * S)) := by
  obtain ⟨a, hcut, ha⟩ := exists_binary_cutoff hS 100000
  norm_num only [Nat.cast_ofNat] at ha
  obtain ⟨hLower, hUpper, hEntry⟩ := residue_size_budget_wide hlog hlarge hmLower hmUpper ha
  obtain ⟨hMl, hMu⟩ := auxiliaryDenominator_exp_bounds a p q hp hq S
    (100 * Real.log S) (101 * Real.log S) 204204
    hpL hpU hqU hLower (by simpa using hUpper)
  refine ⟨auxiliaryDenominator a p q, hMl, hMu, ?_, ?_, ?_⟩
  · simpa using ceiling_binary_factor_dvd_auxiliary a 100000 p q (by linarith : 0 < S) hcut
  · intro I
    have hpos := subsetEntry_pos p hp I
    refine ⟨subsetEntry_dvd_auxiliary a p q I, hpos, ?_⟩
    calc
      (subsetEntry p I : ℝ) = Real.exp (Real.log (subsetEntry p I : ℝ)) :=
        (Real.exp_log (by exact_mod_cast hpos)).symm
      _ ≤ Real.exp (101 * S) := Real.exp_le_exp.mpr
        ((log_subsetEntry_le p hp I _ (by positivity) hpU).trans hEntry)
  · intro i I
    have hpos := pairedEntry_pos (q i) (hq i) I
    refine ⟨pairedEntry_dvd_auxiliary a p q i I, hpos, ?_⟩
    calc
      (pairedEntry (q i) I : ℝ) = Real.exp (Real.log (pairedEntry (q i) I : ℝ)) :=
        (Real.exp_log (by exact_mod_cast hpos)).symm
      _ ≤ Real.exp (101 * S) := Real.exp_le_exp.mpr
        ((log_pairedEntry_le (q i) (hq i) I _ (hqU i)).trans hEntry)

end Problem337.ResidueConstruction

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.RandomProducts



def residueWordEquiv (m : ℕ) : (Fin m → Fin 2) ≃ (Fin m → Bool) :=
  Equiv.arrowCongr (Equiv.refl (Fin m)) finTwoEquiv


def residueSamplePairs {m : ℕ} {P : Finset ℕ}
    (f : (Fin m × Bool) → P) : Fin m → Fin 2 → ℕ :=
  fun j e => (f (j, finTwoEquiv e) : ℕ)

@[simp] theorem pairedEntry_residueSamplePairs {m : ℕ} {P : Finset ℕ}
    (f : (Fin m × Bool) → P) (I : Fin m → Fin 2) :
    ResidueConstruction.pairedEntry (residueSamplePairs f) I =
      sampledProduct f (residueWordEquiv m I) := by
  rfl

@[simp] theorem sampledProduct_residueWordEquiv_symm {m : ℕ} {P : Finset ℕ}
    (f : (Fin m × Bool) → P) (I : Fin m → Bool) :
    ResidueConstruction.pairedEntry (residueSamplePairs f)
      ((residueWordEquiv m).symm I) = sampledProduct f I := by
  rw [pairedEntry_residueSamplePairs, Equiv.apply_symm_apply]



theorem expect_pairedEntry_eq_sampledProduct {m : ℕ} {P : Finset ℕ}
    (f : (Fin m × Bool) → P) {A : Type*} [AddCommMonoid A] [Module ℚ≥0 A]
    (g : ℕ → A) :
    (𝔼 I : Fin m → Fin 2, g (ResidueConstruction.pairedEntry (residueSamplePairs f) I)) =
      𝔼 I : Fin m → Bool, g (sampledProduct f I) := by
  apply Fintype.expect_equiv (residueWordEquiv m)
  intro I
  rfl



theorem card_pairedEntry_eq_sampledProduct {m : ℕ} {P : Finset ℕ}
    (f : (Fin m × Bool) → P) (R : ℕ → Prop) [DecidablePred R] :
    (Finset.univ.filter (fun I : Fin m → Fin 2 =>
      R (ResidueConstruction.pairedEntry (residueSamplePairs f) I))).card =
    (Finset.univ.filter (fun I : Fin m → Bool => R (sampledProduct f I))).card := by
  apply Finset.card_bij (fun I _ => residueWordEquiv m I)
  · intro I hI
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      pairedEntry_residueSamplePairs] using hI
  · intro I hI J hJ hIJ
    exact (residueWordEquiv m).injective hIJ
  · intro J hJ
    refine ⟨(residueWordEquiv m).symm J, ?_, Equiv.apply_symm_apply _ _⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      sampledProduct_residueWordEquiv_symm] using hJ





set_option maxRecDepth 8192 in
theorem construct_sampled_residue_denominator {m : ℕ} {P : Finset ℕ}
    (p : Fin m → ℕ) (f : Fin 1000 → ((Fin m × Bool) → P)) {S : ℝ}
    (hS : 1 ≤ S) (hlog : 1 ≤ Real.log S) (hlarge : 100 * Real.log S ≤ S)
    (hmLower : S - Real.log S ≤ (m : ℝ) * Real.log S)
    (hmUpper : (m : ℝ) * Real.log S ≤ S)
    (hp : ∀ j, S ^ 100 ≤ (p j : ℝ) ∧ (p j : ℝ) ≤ S ^ 101)
    (hP : ∀ q ∈ P, S ^ 100 ≤ (q : ℝ) ∧ (q : ℝ) ≤ S ^ 101) :
    ∃ M : ℕ, Real.exp S < (M : ℝ) ∧ (M : ℝ) ≤ Real.exp (204204 * S) ∧
      2 ^ ⌈100000 * Real.log S / Real.log 2⌉₊ ∣ M ∧
      (∀ I : Fin m → Fin 2, ResidueConstruction.subsetEntry p I ∣ M ∧
        1 ≤ ResidueConstruction.subsetEntry p I ∧
        (ResidueConstruction.subsetEntry p I : ℝ) ≤ Real.exp (101 * S)) ∧
      (∀ i (I : Fin m → Bool), sampledProduct (f i) I ∣ M ∧
        1 ≤ sampledProduct (f i) I ∧
        (sampledProduct (f i) I : ℝ) ≤ Real.exp (101 * S)) := by
  have hSpos : 0 < S := by linarith
  have hpPos : ∀ j, 0 < p j := by
    intro j
    exact_mod_cast (lt_of_lt_of_le (pow_pos hSpos 100) (hp j).1)
  have hqPos : ∀ i j e, 0 < residueSamplePairs (f i) j e := by
    intro i j e
    exact_mod_cast (lt_of_lt_of_le (pow_pos hSpos 100)
      (hP _ (f i (j, finTwoEquiv e)).property).1)
  have hpLower : ∀ j, 100 * Real.log S ≤ Real.log (p j : ℝ) := by
    intro j
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (pow_pos hSpos 100) (hp j).1
  have hpUpper : ∀ j, Real.log (p j : ℝ) ≤ 101 * Real.log S := by
    intro j
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by exact_mod_cast hpPos j) (hp j).2
  have hqUpper : ∀ i j e,
      Real.log (residueSamplePairs (f i) j e : ℝ) ≤ 101 * Real.log S := by
    intro i j e
    simpa only [Real.log_pow, Nat.cast_ofNat, residueSamplePairs] using
      Real.log_le_log (by exact_mod_cast hqPos i j e)
        (hP _ (f i (j, finTwoEquiv e)).property).2
  obtain ⟨M, hMl, hMu, hb, hfixed, hpaired⟩ :=
    ResidueConstruction.construct_residue_denominator_wide p
      (fun i => residueSamplePairs (f i)) hpPos hqPos hS hlog hlarge hmLower hmUpper
      hpLower hpUpper hqUpper
  refine ⟨M, hMl, hMu, hb, hfixed, ?_⟩
  intro i I
  simpa only [sampledProduct_residueWordEquiv_symm] using
    hpaired i ((residueWordEquiv m).symm I)



def residueSubsetProduct {m : ℕ} (p : Fin m → ℕ) (I : Fin m → Bool) : ℕ :=
  ResidueConstruction.subsetEntry p ((residueWordEquiv m).symm I)


theorem residueSubsetProduct_eq_prod {m : ℕ} (p : Fin m → ℕ) (I : Fin m → Bool) :
    residueSubsetProduct p I = ∏ j, if I j then p j else 1 := by
  unfold residueSubsetProduct ResidueConstruction.subsetEntry
  apply Finset.prod_congr rfl
  intro j hj
  change p j ^ (finTwoEquiv.symm (I j)).val = _
  cases I j <;> simp [finTwoEquiv]


theorem residueSubsetProduct_injective {m : ℕ} (p : Fin m → ℕ)
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) :
    Function.Injective (residueSubsetProduct p) := by
  exact (ResidueConstruction.subsetEntry_injective p hp hinj).comp
    (residueWordEquiv m).symm.injective


theorem expect_residueSubsetProduct {m : ℕ} (p : Fin m → ℕ)
    {A : Type*} [AddCommMonoid A] [Module ℚ≥0 A] (g : ℕ → A) :
    (𝔼 I : Fin m → Bool, g (residueSubsetProduct p I)) =
      𝔼 I : Fin m → Fin 2, g (ResidueConstruction.subsetEntry p I) := by
  apply Fintype.expect_equiv (residueWordEquiv m).symm
  intro I
  rfl



theorem construct_sampled_residue_denominator_common_index {m : ℕ} {P : Finset ℕ}
    (p : Fin m → ℕ) (f : Fin 1000 → ((Fin m × Bool) → P)) {S : ℝ}
    (hS : 1 ≤ S) (hlog : 1 ≤ Real.log S) (hlarge : 100 * Real.log S ≤ S)
    (hmLower : S - Real.log S ≤ (m : ℝ) * Real.log S)
    (hmUpper : (m : ℝ) * Real.log S ≤ S)
    (hp : ∀ j, S ^ 100 ≤ (p j : ℝ) ∧ (p j : ℝ) ≤ S ^ 101)
    (hP : ∀ q ∈ P, S ^ 100 ≤ (q : ℝ) ∧ (q : ℝ) ≤ S ^ 101) :
    ∃ M : ℕ, Real.exp S < (M : ℝ) ∧ (M : ℝ) ≤ Real.exp (204204 * S) ∧
      2 ^ ⌈100000 * Real.log S / Real.log 2⌉₊ ∣ M ∧
      (∀ I : Fin m → Bool, residueSubsetProduct p I ∣ M ∧
        1 ≤ residueSubsetProduct p I ∧
        (residueSubsetProduct p I : ℝ) ≤ Real.exp (101 * S)) ∧
      (∀ i (I : Fin m → Bool), sampledProduct (f i) I ∣ M ∧
        1 ≤ sampledProduct (f i) I ∧
        (sampledProduct (f i) I : ℝ) ≤ Real.exp (101 * S)) := by
  obtain ⟨M, hMl, hMu, hb, hfixed, hsampled⟩ :=
    construct_sampled_residue_denominator p f hS hlog hlarge hmLower hmUpper hp hP
  exact ⟨M, hMl, hMu, hb, (fun I => hfixed ((residueWordEquiv m).symm I)), hsampled⟩

end Problem337.RandomProducts

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
open Filter Asymptotics

namespace Problem337


theorem eventually_prime_count_lower :
    ∀ᶠ x : ℝ in atTop, x / (4 * Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hsmall := ((isLittleO_const_id_atTop (2 * Real.log 2)).add
    Real.isLittleO_log_id_atTop).bound (c := 1 / 4) (by norm_num)
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℝ)] with x hs hx
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have herror : 2 * Real.log 2 + Real.log x ≤ x / 4 := by
    have hh := (le_abs_self (2 * Real.log 2 + Real.log x)).trans (by simpa only [Real.norm_eq_abs] using hs)
    simpa [Real.norm_eq_abs, abs_of_nonneg hxpos.le, div_eq_mul_inv, mul_comm] using hh
  have hshift : Real.log (x + 2) ≤ Real.log 2 + Real.log x := by
    calc
      Real.log (x + 2) ≤ Real.log (2 * x) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hxpos.ne'
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  calc
    x / (4 * Real.log x) = (x / 4) / Real.log x := by ring
    _ ≤ ((x - 1) * Real.log 2 - Real.log (x + 2)) / Real.log x := by
      apply div_le_div_of_nonneg_right _ hlogpos.le
      nlinarith
    _ ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := Chebyshev.pi_ge' (by linarith)


theorem eventually_prime_count_upper :
    ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 5 * x / Real.log x := by
  have hsmall := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (c := 1) (by norm_num)
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℝ)] with x hs hx
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogsmall : Real.log x ≤ Real.sqrt x := by
    have hh := (le_abs_self (Real.log x)).trans (by simpa only [Real.norm_eq_abs] using hs)
    simpa [Real.norm_eq_abs, Real.sqrt_eq_rpow, abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] using hh
  have hsqrt : Real.sqrt x ≤ x / Real.log x := by
    apply (le_div_iff₀ hlogpos).mpr
    calc
      Real.sqrt x * Real.log x ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_left hlogsmall (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt hxpos.le
  have hlogfour : Real.log 4 ≤ 2 := by
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have heq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  calc
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ Real.log 4 * x / Real.log (Real.sqrt x) + Real.sqrt x :=
      Chebyshev.pi_le_log4_mul_div (by linarith)
    _ = 2 * Real.log 4 * x / Real.log x + Real.sqrt x := by
      rw [Real.log_sqrt hxpos.le]; ring
    _ ≤ 4 * x / Real.log x + x / Real.log x := by
      apply add_le_add _ hsqrt
      apply div_le_div_of_nonneg_right _ hlogpos.le
      nlinarith
    _ = 5 * x / Real.log x := by ring


def widePrimePool (x : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊64 * x⌋₊ \ Nat.primesLE ⌊x⌋₊

theorem eventually_wide_prime_pool_large :
    ∀ᶠ x : ℝ in atTop,
      x / Real.log x ≤ ((widePrimePool x).card : ℝ) := by
  have hscale : Tendsto (fun x : ℝ => 64 * x) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_id
  filter_upwards [hscale.eventually eventually_prime_count_lower,
    eventually_prime_count_upper, eventually_ge_atTop (64 : ℝ)] with x hl hu hx
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hloglargepos : 0 < Real.log (64 * x) := Real.log_pos (by nlinarith)
  have hloglarge : Real.log (64 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hxpos.ne']
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 64) hx
    linarith
  have hlow : 8 * x / Real.log x ≤ (Nat.primeCounting ⌊64 * x⌋₊ : ℝ) := by
    apply le_trans _ hl
    apply (div_le_div_iff₀ hlogpos (by positivity : 0 < 4 * Real.log (64 * x))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hloglarge (show 0 ≤ 32 * x by positivity)]
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊64 * x⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (by nlinarith))
  have hcards := Finset.card_le_card hsub
  rw [widePrimePool, Finset.card_sdiff_of_subset hsub, Nat.cast_sub hcards,
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hratio : 0 ≤ x / Real.log x := by positivity
  simp only [mul_div_assoc] at hu hlow
  linarith



theorem eventually_residue_prime_pool_large :
    ∀ᶠ S : ℝ in atTop,
      S ^ 99 ≤ ((widePrimePool (S ^ 100)).card : ℝ) := by
  have hp : Tendsto (fun S : ℝ => S ^ 100) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have hsmall := Real.isLittleO_log_id_atTop.bound (c := 1 / 100) (by norm_num)
  filter_upwards [hp.eventually eventually_wide_prime_pool_large,
    hsmall, eventually_ge_atTop (2 : ℝ)] with S hpool hs hS
  have hSpos : 0 < S := by linarith
  have hlogpos : 0 < Real.log S := Real.log_pos (by linarith)
  have hlogsmall : 100 * Real.log S ≤ S := by
    have hh := (le_abs_self (Real.log S)).trans (by simpa only [Real.norm_eq_abs] using hs)
    simp only [id_eq, abs_of_nonneg hSpos.le] at hh
    linarith
  apply le_trans _ hpool
  rw [Real.log_pow]
  norm_num
  apply (le_div_iff₀ (by positivity : 0 < 100 * Real.log S)).mpr
  calc
    S ^ 99 * (100 * Real.log S) ≤ S ^ 99 * S :=
      mul_le_mul_of_nonneg_left hlogsmall (by positivity)
    _ = S ^ 100 := by ring


theorem mem_widePrimePool_iff {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ widePrimePool x ↔ Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 64 * x := by
  simp only [widePrimePool, Finset.mem_sdiff, Nat.mem_primesLE,
    Nat.le_floor_iff (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) hx), Nat.le_floor_iff hx]
  constructor
  · rintro ⟨⟨hupper, hprime⟩, hnot⟩
    refine ⟨hprime, ?_, hupper⟩
    exact lt_of_not_ge (fun h => hnot ⟨h, hprime⟩)
  · rintro ⟨hprime, hlower, hupper⟩
    exact ⟨⟨hupper, hprime⟩, fun h => (not_le_of_gt hlower) h.1⟩


set_option maxRecDepth 8192 in
theorem eventually_residue_prime_pool_spec :
    ∀ᶠ S : ℝ in atTop,
      S ^ 99 ≤ ((widePrimePool (S ^ 100)).card : ℝ) ∧
      ∀ p ∈ widePrimePool (S ^ 100),
        Nat.Prime p ∧ S ^ 100 < (p : ℝ) ∧ (p : ℝ) ≤ S ^ 101 := by
  filter_upwards [eventually_residue_prime_pool_large,
    eventually_ge_atTop (64 : ℝ)] with S hcard hS
  refine ⟨hcard, ?_⟩
  intro p hp
  obtain ⟨hprime, hlower, hupper⟩ := (mem_widePrimePool_iff (by positivity)).mp hp
  refine ⟨hprime, hlower, hupper.trans ?_⟩
  calc
    64 * S ^ 100 ≤ S * S ^ 100 := mul_le_mul_of_nonneg_right hS (by positivity)
    _ = S ^ 101 := by ring

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
open Filter

namespace Problem337



theorem eventually_residue_prime_vector :
    ∀ᶠ S : ℝ in atTop,
      ∃ p : Fin ⌊S / Real.log S⌋₊ → ℕ,
        Function.Injective p ∧
        (∀ i, Nat.Prime (p i) ∧ S ^ 100 < (p i : ℝ) ∧ (p i : ℝ) ≤ S ^ 101) ∧
        Function.Injective (ResidueConstruction.subsetEntry p) ∧
        (Finset.univ.image (ResidueConstruction.subsetEntry p)).card = 2 ^ ⌊S / Real.log S⌋₊ := by
  filter_upwards [eventually_residue_prime_pool_spec,
    eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (Real.exp 1)] with S hpool hS hSexp
  have hSpos : 0 < S := by linarith
  have hlogS : 1 ≤ Real.log S := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 1) hSexp
  have hmreal : (⌊S / Real.log S⌋₊ : ℝ) ≤ S := by
    calc
      (⌊S / Real.log S⌋₊ : ℝ) ≤ S / Real.log S := Nat.floor_le (by positivity)
      _ ≤ S := div_le_self hSpos.le hlogS
  have hSpow : S ≤ S ^ 99 := by
    have hh : 1 ≤ S ^ 98 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ S)
    calc
      S = S * 1 := by ring
      _ ≤ S * S ^ 98 := mul_le_mul_of_nonneg_left hh hSpos.le
      _ = S ^ 99 := by ring
  have hmcard : ⌊S / Real.log S⌋₊ ≤ (widePrimePool (S ^ 100)).card := by
    exact_mod_cast hmreal.trans (hSpow.trans hpool.1)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin ⌊S / Real.log S⌋₊) (β := ↥(widePrimePool (S ^ 100))) (by simpa using hmcard)
  let p : Fin ⌊S / Real.log S⌋₊ → ℕ := fun i => (e i).val
  have hinj : Function.Injective p := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have hp : ∀ i, Nat.Prime (p i) ∧ S ^ 100 < (p i : ℝ) ∧ (p i : ℝ) ≤ S ^ 101 := by
    intro i
    exact hpool.2 (p i) (e i).property
  exact ⟨p, hinj, hp, ResidueConstruction.subsetEntry_injective p (fun i => (hp i).1) hinj,
    ResidueConstruction.subsetEntry_image_card p (fun i => (hp i).1) hinj⟩

end Problem337

end

end OAI



namespace OAI
noncomputable section

open Filter

namespace Problem337.ResidueLevels


def depth (A m η : ℝ) : ℕ := ⌈(A - m) / (η * m)⌉₊


def level (A m η : ℝ) (j : ℕ) : ℝ := Real.exp (A - η * m * j)

theorem before_depth_iff {A m η : ℝ} (hm : 0 < m) (hη : 0 < η) (j : ℕ) :
    j < depth A m η ↔ m < A - η * m * j := by
  rw [depth, Nat.lt_ceil, lt_div_iff₀ (mul_pos hη hm)]
  constructor <;> intro h <;> nlinarith

theorem depth_pos {A m η : ℝ} (hm : 0 < m) (hη : 0 < η) (hA : m < A) :
    0 < depth A m η := by
  rw [before_depth_iff hm hη]
  simpa using hA

theorem level_pos (A m η : ℝ) (j : ℕ) : 0 < level A m η j :=
  Real.exp_pos _

theorem level_strictAnti {A m η : ℝ} (hm : 0 < m) (hη : 0 < η) :
    StrictAnti (level A m η) := by
  intro i j hij
  apply Real.exp_lt_exp.mpr
  have hijR : (i : ℝ) < j := by exact_mod_cast hij
  have := mul_lt_mul_of_pos_left hijR (mul_pos hη hm)
  linarith

theorem level_above_cutoff {A m η : ℝ} (hm : 0 < m) (hη : 0 < η) (j : ℕ) :
    Real.exp m < level A m η j ↔ j < depth A m η := by
  rw [level, Real.exp_lt_exp, before_depth_iff hm hη]

theorem final_level_bounds {A m η : ℝ} (hm : 0 < m) (hη : 0 < η)
    (hA : m ≤ A) :
    Real.exp ((1 - η) * m) < level A m η (depth A m η) ∧
      level A m η (depth A m η) ≤ Real.exp m := by
  have hp : 0 < η * m := mul_pos hη hm
  have hx : 0 ≤ (A - m) / (η * m) := div_nonneg (sub_nonneg.mpr hA) hp.le
  have hl := Nat.le_ceil ((A - m) / (η * m))
  have hu := Nat.ceil_lt_add_one hx
  change (A - m) / (η * m) ≤ (depth A m η : ℝ) at hl
  change (depth A m η : ℝ) < (A - m) / (η * m) + 1 at hu
  have hl' := (div_le_iff₀ hp).1 hl
  have hu' := mul_lt_mul_of_pos_right hu hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne'] at hu'
  constructor
  · apply Real.exp_lt_exp.mpr
    nlinarith
  · apply Real.exp_le_exp.mpr
    nlinarith

theorem half_log_le_next {A m η : ℝ} (hm : 0 < m) (hη : 0 < η)
    (hηhalf : η ≤ 1 / 2) {j : ℕ} (hj : j < depth A m η) :
    (A - η * m * j) / 2 ≤ A - η * m * (j + 1 : ℕ) := by
  have hj' := (before_depth_iff hm hη j).1 hj
  have hηm := mul_le_mul_of_nonneg_right hηhalf hm.le
  push_cast
  nlinarith

theorem exp_half_le_next {A m η : ℝ} (hm : 0 < m) (hη : 0 < η)
    (hηhalf : η ≤ 1 / 2) {j : ℕ} (hj : j < depth A m η) :
    Real.exp ((A - η * m * j) / 2) ≤ level A m η (j + 1) := by
  exact Real.exp_le_exp.mpr (half_log_le_next hm hη hηhalf hj)

theorem sqrt_level_le_next {A m η : ℝ} (hm : 0 < m) (hη : 0 < η)
    (hηhalf : η ≤ 1 / 2) {j : ℕ} (hj : j < depth A m η) :
    Real.sqrt (level A m η j) ≤ level A m η (j + 1) := by
  rw [Real.sqrt_le_left (level_pos A m η (j + 1)).le]
  simp only [level, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h := half_log_le_next hm hη hηhalf hj
  norm_num at *
  linarith

theorem depth_upper {A m η : ℝ} (hm : 0 < m) (hη : 0 < η)
    (hA : m ≤ A) :
    (depth A m η : ℝ) < A / (η * m) + 1 := by
  have hp : 0 < η * m := mul_pos hη hm
  have hx : 0 ≤ (A - m) / (η * m) := div_nonneg (sub_nonneg.mpr hA) hp.le
  have hu := Nat.ceil_lt_add_one hx
  change (depth A m η : ℝ) < (A - m) / (η * m) + 1 at hu
  have hle : (A - m) / (η * m) ≤ A / (η * m) :=
    div_le_div_of_nonneg_right (by linarith) hp.le
  linarith

theorem depth_log_bound {S D m η : ℝ} (_hS : 0 < S) (hlog : 1 ≤ Real.log S)
    (hD : 1 ≤ D) (hm : 0 < m) (hη : 0 < η) (hηone : η ≤ 1)
    (hmlo : S / (2 * Real.log S) ≤ m) (hmhi : m ≤ D * S) :
    (depth (D * S) m η : ℝ) ≤ (3 * D / η) * Real.log S := by
  have hp : 0 < η * m := mul_pos hη hm
  have hlogpos : 0 < Real.log S := by linarith
  have hmlo' : S ≤ m * (2 * Real.log S) :=
    (div_le_iff₀ (by positivity : 0 < 2 * Real.log S)).1 hmlo
  have hratio : D * S / (η * m) ≤ (2 * D / η) * Real.log S := by
    apply (div_le_iff₀ hp).2
    have hmul := mul_le_mul_of_nonneg_left hmlo' (show 0 ≤ D by linarith)
    have heq : (2 * D / η) * Real.log S * (η * m) = D * (m * (2 * Real.log S)) := by
      field_simp
    rw [heq]
    exact hmul
  have hDone : 1 ≤ D / η := (le_div_iff₀ hη).2 (by linarith)
  have hbudget : 1 ≤ (D / η) * Real.log S := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hDone) (sub_nonneg.mpr hlog)]
  have hu := depth_upper hm hη hmhi
  have heq : (3 * D / η) * Real.log S =
      (2 * D / η) * Real.log S + (D / η) * Real.log S := by ring
  rw [heq]
  linarith


def factor (A m η S : ℝ) (C j : ℕ) : ℕ :=
  if Real.exp S < level A m η j then C else 1

theorem next_factor_dvd {A m η S : ℝ} (hm : 0 < m) (hη : 0 < η)
    (C j : ℕ) : factor A m η S C (j + 1) ∣ factor A m η S C j := by
  unfold factor
  split_ifs with hnext hcur hcur
  · exact dvd_refl C
  · have hdec := level_strictAnti (A := A) hm hη (Nat.lt_succ_self j)
    exact False.elim (hcur (hnext.trans hdec))
  · exact one_dvd C
  · exact dvd_refl 1


def scale (S : ℝ) : ℕ := ⌊S / Real.log S⌋₊

theorem tendsto_div_log : Tendsto (fun S : ℝ => S / Real.log S) atTop atTop := by
  have ht : Tendsto (fun S : ℝ => Real.log S / S) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  apply tendsto_atTop.2
  intro b
  let c : ℝ := max b 1
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [ht.eventually (gt_mem_nhds (one_div_pos.mpr hc)),
    eventually_gt_atTop (1 : ℝ)] with S hratio hS
  have hSp : 0 < S := by linarith
  have hlogp : 0 < Real.log S := Real.log_pos hS
  have hprod := (div_lt_div_iff₀ hSp hc).1 hratio
  have hlt : c < S / Real.log S := (lt_div_iff₀ hlogp).2 (by nlinarith)
  exact (le_max_left b 1).trans hlt.le

theorem scale_bounds {S : ℝ} (hS : 0 < S) (hlog : 0 < Real.log S)
    (hratio : 2 ≤ S / Real.log S) :
    S / (2 * Real.log S) ≤ (scale S : ℝ) ∧
      (scale S : ℝ) ≤ S / Real.log S := by
  have hx : 0 ≤ S / Real.log S := div_nonneg hS.le hlog.le
  have hfloor := Nat.lt_floor_add_one (S / Real.log S)
  have hle := Nat.floor_le hx
  change S / Real.log S < (scale S : ℝ) + 1 at hfloor
  change (scale S : ℝ) ≤ S / Real.log S at hle
  have heq : S / (2 * Real.log S) = (S / Real.log S) / 2 := by ring
  refine ⟨?_, hle⟩
  rw [heq]
  linarith

theorem eventually_scale_bounds : ∀ᶠ S : ℝ in atTop,
    1 ≤ Real.log S ∧ 2 ≤ scale S ∧
    S / (2 * Real.log S) ≤ (scale S : ℝ) ∧
    (scale S : ℝ) ≤ S / Real.log S := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_div_log.eventually (eventually_ge_atTop (2 : ℝ)),
    eventually_gt_atTop (1 : ℝ)] with S hlog hratio hS
  refine ⟨hlog, Nat.le_floor hratio, ?_⟩
  exact scale_bounds (by linarith) (by linarith) hratio

theorem tendsto_scale : Tendsto (fun S : ℝ => (scale S : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_div_log.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [eventually_scale_bounds] with S hS
  have heq : (S / Real.log S) / 2 = S / (2 * Real.log S) := by ring
  simpa only [heq] using hS.2.2.1

theorem tendsto_div_scale : Tendsto (fun S : ℝ => S / (scale S : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ Real.tendsto_log_atTop
  filter_upwards [eventually_scale_bounds] with S hS
  have hscale : (0 : ℝ) < scale S := by exact_mod_cast (show 0 < scale S by omega)
  have hlog : 0 < Real.log S := by linarith [hS.1]
  apply (le_div_iff₀ hscale).2
  have hprod := (le_div_iff₀ hlog).1 hS.2.2.2
  nlinarith

theorem eventually_depth_log_bound {D η : ℝ} (hD : 1 ≤ D) (hη : 0 < η)
    (hηone : η ≤ 1) : ∀ᶠ S : ℝ in atTop,
    (depth (D * S) (scale S) η : ℝ) ≤ (3 * D / η) * Real.log S := by
  filter_upwards [eventually_scale_bounds, eventually_gt_atTop (1 : ℝ)] with S hS hSp
  have hm : (0 : ℝ) < scale S := by exact_mod_cast (show 0 < scale S by omega)
  have hlog : 0 < Real.log S := by linarith [hS.1]
  have hratio : S / Real.log S ≤ S := by
    apply (div_le_iff₀ hlog).2
    nlinarith [hS.1]
  have hDS : S ≤ D * S := by nlinarith
  exact depth_log_bound (by linarith) hS.1 hD hm hη hηone hS.2.2.1
    (hS.2.2.2.trans (hratio.trans hDS))



theorem eventually_exp_absorb {a b c C : ℝ} (hab : a < b) (hc : 0 < c)
    (hC : 0 ≤ C) : ∀ᶠ S : ℝ in atTop,
    Real.exp (-b * scale S) + C * Real.exp (-c * S) ≤
      Real.exp (-a * scale S) := by
  have ht₁ : Tendsto (fun S : ℝ => Real.exp (-((b - a) * scale S))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_scale.const_mul_atTop (sub_pos.mpr hab))
  have ht₂ : Tendsto (fun S : ℝ => C * Real.exp (-(scale S : ℝ))) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_scale).const_mul C
  have hsmall : ∀ᶠ S : ℝ in atTop,
      Real.exp (-((b - a) * scale S)) + C * Real.exp (-(scale S : ℝ)) ≤ 1 := by
    apply Tendsto.eventually_le_const (by norm_num : (0 : ℝ) < 1)
    simpa using ht₁.add ht₂
  filter_upwards [hsmall, eventually_scale_bounds,
    tendsto_div_scale.eventually (eventually_ge_atTop ((a + 1) / c))] with S hs hm hr
  have hmp : (0 : ℝ) < scale S := by exact_mod_cast (show 0 < scale S by omega)
  have hr' := (le_div_iff₀ hmp).1 hr
  have hr'' := mul_le_mul_of_nonneg_left hr' hc.le
  have heq : c * ((a + 1) / c * (scale S : ℝ)) = (a + 1) * scale S := by
    field_simp
  rw [heq] at hr''
  have hexp : Real.exp (-c * S) ≤ Real.exp (-(a + 1) * scale S) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have heq₁ : Real.exp (-b * scale S) =
      Real.exp (-a * scale S) * Real.exp (-((b - a) * scale S)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have heq₂ : Real.exp (-(a + 1) * scale S) =
      Real.exp (-a * scale S) * Real.exp (-(scale S : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-b * scale S) + C * Real.exp (-c * S) ≤
        Real.exp (-b * scale S) + C * Real.exp (-(a + 1) * scale S) := by
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hexp hC)
    _ = Real.exp (-a * scale S) *
        (Real.exp (-((b - a) * scale S)) + C * Real.exp (-(scale S : ℝ))) := by
      rw [heq₁, heq₂]
      ring
    _ ≤ Real.exp (-a * scale S) := by
      simpa using mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

theorem eventually_deterministic_mean_bound {a c C : ℝ}
    (ha : a < Real.log 2) (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ S : ℝ in atTop,
      (1 / 2 : ℝ) ^ scale S + C * Real.exp (-c * S) ≤
        Real.exp (-a * scale S) := by
  filter_upwards [eventually_exp_absorb ha hc hC] with S hS
  have heq : Real.exp (-Real.log 2 * (scale S : ℝ)) = (1 / 2 : ℝ) ^ scale S := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp only [one_div]
  simpa only [heq] using hS

@[simp] theorem level_zero (A m η : ℝ) : level A m η 0 = Real.exp A := by
  simp [level]

theorem level_succ (A m η : ℝ) (j : ℕ) :
    level A m η (j + 1) = Real.exp (-η * m) * level A m η j := by
  simp only [level, Nat.cast_add, Nat.cast_one, ← Real.exp_add]
  congr 1
  ring

theorem final_factor_one {A m η S : ℝ} (hm : 0 < m) (hη : 0 < η)
    (hA : m ≤ A) (hmS : m ≤ S) (C : ℕ) :
    factor A m η S C (depth A m η) = 1 := by
  have hfinal := (final_level_bounds hm hη hA).2
  have hle : level A m η (depth A m η) ≤ Real.exp S :=
    hfinal.trans (Real.exp_le_exp.mpr hmS)
  simp only [factor, not_lt.mpr hle, ↓reduceIte]



theorem exists_interval_index {f : ℕ → ℝ} {d : ℕ} {u : ℝ}
    (hlo : f d < u) (hhi : u ≤ f 0) :
    ∃ j : ℕ, j < d ∧ f (j + 1) < u ∧ u ≤ f j := by
  induction d with
  | zero => exact False.elim (not_lt_of_ge hhi hlo)
  | succ d ih =>
      by_cases hdu : f d < u
      · obtain ⟨j, hj, hjlo, hjhi⟩ := ih hdu
        exact ⟨j, by omega, hjlo, hjhi⟩
      · exact ⟨d, Nat.lt_succ_self d, hlo, le_of_not_gt hdu⟩

theorem interval_index_unique {f : ℕ → ℝ} (hf : StrictAnti f)
    {u : ℝ} {i j : ℕ} (hi : f (i + 1) < u ∧ u ≤ f i)
    (hj : f (j + 1) < u ∧ u ≤ f j) : i = j := by
  apply Nat.le_antisymm
  · by_contra h
    have hji : j + 1 ≤ i := by omega
    have hle := hf.antitone hji
    linarith [hj.1, hi.2]
  · by_contra h
    have hij : i + 1 ≤ j := by omega
    have hle := hf.antitone hij
    linarith [hi.1, hj.2]

theorem exists_unique_level_interval {A m η : ℝ} (hm : 0 < m) (hη : 0 < η)
    {u : ℝ} (hlo : level A m η (depth A m η) < u) (hhi : u ≤ Real.exp A) :
    ∃! j : ℕ, j < depth A m η ∧ level A m η (j + 1) < u ∧
      u ≤ level A m η j := by
  obtain ⟨j, hj, hjlo, hjhi⟩ := exists_interval_index hlo (by simpa using hhi)
  refine ⟨j, ⟨hj, hjlo, hjhi⟩, ?_⟩
  intro i hi
  exact interval_index_unique (level_strictAnti hm hη) hi.2 ⟨hjlo, hjhi⟩


theorem factor_pos {A m η S : ℝ} {C : ℕ} (hC : 0 < C) (j : ℕ) :
    0 < factor A m η S C j := by
  unfold factor
  split_ifs <;> omega

theorem factor_le {A m η S : ℝ} {C : ℕ} (hC : 0 < C) (j : ℕ) :
    factor A m η S C j ≤ C := by
  unfold factor
  split_ifs <;> omega

theorem factor_zero {D S m η : ℝ} (hD : 1 < D) (hS : 0 < S) (C : ℕ) :
    factor (D * S) m η S C 0 = C := by
  have hlog : S < D * S := by nlinarith
  simp only [factor, level_zero, Real.exp_lt_exp.mpr hlog, ↓reduceIte]

theorem factor_eq_of_large_numerator {A m η S u : ℝ} {C j : ℕ}
    (hu : Real.exp S < u) (huj : u ≤ level A m η j) :
    factor A m η S C j = C := by
  simp only [factor, hu.trans_le huj, ↓reduceIte]



theorem scale_le_self {S : ℝ} (hS : 0 ≤ S) (hlog : 1 ≤ Real.log S) :
    (scale S : ℝ) ≤ S := by
  have hlogpos : 0 < Real.log S := by linarith
  have hratio : 0 ≤ S / Real.log S := div_nonneg hS hlogpos.le
  apply (Nat.floor_le hratio).trans
  apply (div_le_iff₀ hlogpos).2
  nlinarith

end Problem337.ResidueLevels

end

end OAI





namespace OAI
noncomputable section
open scoped BigOperators
open Filter

namespace Problem337.ResidueConstruction





set_option maxRecDepth 8192 in
theorem eventually_residue_denominator_certificate :
    ∀ᶠ S : ℝ in atTop,
      ∃ p : Fin (ResidueLevels.scale S) → ℕ,
        Function.Injective p ∧
        (∀ j, Nat.Prime (p j) ∧ S ^ 100 < (p j : ℝ) ∧ (p j : ℝ) ≤ S ^ 101) ∧
        Function.Injective (subsetEntry p) ∧
        ∀ q : Fin 1000 → Fin (ResidueLevels.scale S) → Fin 2 → ℕ,
          (∀ i j e, 0 < q i j e) →
          (∀ i j e, (q i j e : ℝ) ≤ S ^ 101) →
          ∃ M : ℕ, Real.exp S < (M : ℝ) ∧
            (M : ℝ) ≤ Real.exp (204204 * S) ∧
            2 ^ ⌈100000 * Real.log S / Real.log 2⌉₊ ∣ M ∧
            (∀ I : Fin (ResidueLevels.scale S) → Fin 2,
              subsetEntry p I ∣ M ∧ 1 ≤ subsetEntry p I ∧
                (subsetEntry p I : ℝ) ≤ Real.exp (101 * S)) ∧
            (∀ i (I : Fin (ResidueLevels.scale S) → Fin 2),
              pairedEntry (q i) I ∣ M ∧ 1 ≤ pairedEntry (q i) I ∧
                (pairedEntry (q i) I : ℝ) ≤ Real.exp (101 * S)) := by
  filter_upwards [eventually_residue_prime_vector,
    ResidueLevels.eventually_scale_bounds,
    ResidueLevels.tendsto_div_log.eventually (eventually_ge_atTop (100 : ℝ)),
    eventually_ge_atTop (3 : ℝ)] with S hp hscale hratio hS
  obtain ⟨p, hinj, hp, hsub, _⟩ := hp
  have hp' : ∀ j, Nat.Prime (p j) ∧ S ^ 100 < (p j : ℝ) ∧
      (p j : ℝ) ≤ S ^ 101 := hp
  refine ⟨p, hinj, hp', hsub, ?_⟩
  intro q hq hqU
  have hSp : 0 < S := by linarith
  have hlog : 0 < Real.log S := by linarith [hscale.1]
  have hlarge : 100 * Real.log S ≤ S := (le_div_iff₀ hlog).mp hratio
  have hmUpper : (ResidueLevels.scale S : ℝ) * Real.log S ≤ S :=
    (le_div_iff₀ hlog).mp hscale.2.2.2
  have hf := Nat.lt_floor_add_one (S / Real.log S)
  change S / Real.log S < (ResidueLevels.scale S : ℝ) + 1 at hf
  have hmLower : S - Real.log S ≤ (ResidueLevels.scale S : ℝ) * Real.log S := by
    have hf' := (div_lt_iff₀ hlog).mp hf
    nlinarith
  have hpPos : ∀ j, 0 < p j := fun j => (hp j).1.pos
  have hpLogLower : ∀ j, 100 * Real.log S ≤ Real.log (p j : ℝ) := by
    intro j
    have h := Real.log_le_log (pow_pos hSp 100) (hp j).2.1.le
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hpLogUpper : ∀ j, Real.log (p j : ℝ) ≤ 101 * Real.log S := by
    intro j
    have h := Real.log_le_log (by exact_mod_cast hpPos j) (hp j).2.2
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hqLogUpper : ∀ i j e, Real.log (q i j e : ℝ) ≤ 101 * Real.log S := by
    intro i j e
    have h := Real.log_le_log (by exact_mod_cast hq i j e) (hqU i j e)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  exact construct_residue_denominator_wide p q hpPos hq (by linarith) hscale.1
    hlarge hmLower hmUpper hpLogLower hpLogUpper hqLogUpper

end Problem337.ResidueConstruction

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
open Filter

namespace Problem337.RandomProducts







theorem eventually_sampled_denominator_certificate :
    ∀ᶠ S : ℝ in atTop,
      S ^ 99 ≤ ((widePrimePool (S ^ 100)).card : ℝ) ∧
      (∀ q ∈ widePrimePool (S ^ 100),
        Nat.Prime q ∧ S ^ 100 < (q : ℝ) ∧ (q : ℝ) ≤ S ^ 101) ∧
      ∃ p : Fin (blockLength S) → ℕ,
        Function.Injective p ∧
        (∀ j, Nat.Prime (p j) ∧ S ^ 100 < (p j : ℝ) ∧ (p j : ℝ) ≤ S ^ 101) ∧
        Function.Injective (ResidueConstruction.subsetEntry p) ∧
        ∀ f : Fin 1000 → ((Fin (blockLength S) × Bool) → widePrimePool (S ^ 100)),
          ∃ M : ℕ, Real.exp S < (M : ℝ) ∧
            (M : ℝ) ≤ Real.exp (204204 * S) ∧
            2 ^ ⌈100000 * Real.log S / Real.log 2⌉₊ ∣ M ∧
            (∀ I : Fin (blockLength S) → Fin 2,
              ResidueConstruction.subsetEntry p I ∣ M ∧
                1 ≤ ResidueConstruction.subsetEntry p I ∧
                (ResidueConstruction.subsetEntry p I : ℝ) ≤ Real.exp (101 * S)) ∧
            (∀ i (I : Fin (blockLength S) → Bool),
              sampledProduct (f i) I ∣ M ∧ 1 ≤ sampledProduct (f i) I ∧
                (sampledProduct (f i) I : ℝ) ≤ Real.exp (101 * S)) := by
  filter_upwards [ResidueConstruction.eventually_residue_denominator_certificate,
    eventually_residue_prime_pool_spec] with S hcert hpool
  obtain ⟨p, hpInj, hp, hsubset, hM⟩ := hcert
  refine ⟨hpool.1, hpool.2, p, hpInj, hp, hsubset, ?_⟩
  intro f
  have hpos : ∀ i j e, 0 < residueSamplePairs (f i) j e := by
    intro i j e
    exact (hpool.2 _ (f i (j, finTwoEquiv e)).property).1.pos
  have hupper : ∀ i j e, (residueSamplePairs (f i) j e : ℝ) ≤ S ^ 101 := by
    intro i j e
    exact (hpool.2 _ (f i (j, finTwoEquiv e)).property).2.2
  obtain ⟨M, hMl, hMu, hbin, hfixed, hpaired⟩ :=
    hM (fun i => residueSamplePairs (f i)) hpos hupper
  refine ⟨M, hMl, hMu, hbin, hfixed, ?_⟩
  intro i I
  have ht := hpaired i ((residueWordEquiv (blockLength S)).symm I)
  change ResidueConstruction.pairedEntry (residueSamplePairs (f i))
      ((residueWordEquiv (blockLength S)).symm I) ∣ M ∧
    1 ≤ ResidueConstruction.pairedEntry (residueSamplePairs (f i))
      ((residueWordEquiv (blockLength S)).symm I) ∧
    (ResidueConstruction.pairedEntry (residueSamplePairs (f i))
      ((residueWordEquiv (blockLength S)).symm I) : ℝ) ≤ Real.exp (101 * S) at ht
  have heq := sampledProduct_residueWordEquiv_symm (f i) I
  rw [heq] at ht
  exact ht

end Problem337.RandomProducts

end

end OAI



namespace OAI
noncomputable section

namespace Problem337



theorem residue_eq_neg_zmod_val {u N z h : ℕ} (hh : h < u)
    (heq : u * z = N + h) : h = (-(N : ZMod u)).val := by
  have hzmod := congrArg (fun a : ℕ => (a : ZMod u)) heq
  simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_mul] at hzmod
  have hcast : (h : ZMod u) = -(N : ZMod u) := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [add_comm] using hzmod.symm
  rw [← hcast, ZMod.val_natCast_of_lt hh]


theorem residue_div_eq_fract_neg {u N z h : ℕ} (hh : h < u)
    (heq : u * z = N + h) :
    (h : ℝ) / u = Int.fract (-(N : ℝ) / u) := by
  have hu : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  apply Eq.symm
  apply Int.fract_eq_iff.mpr
  refine ⟨by positivity, (div_lt_one hu).mpr (by exact_mod_cast hh), -(z : ℤ), ?_⟩
  have heqR : (u : ℝ) * z = N + h := by exact_mod_cast heq
  push_cast
  rw [← sub_div]
  apply (div_eq_iff (ne_of_gt hu)).2
  nlinarith


theorem natural_ceil_residue_spec (u N : ℕ) (hu : 0 < u) :
    N ≤ u * ⌈(N : ℝ) / u⌉₊ ∧
    u * ⌈(N : ℝ) / u⌉₊ = N + (u * ⌈(N : ℝ) / u⌉₊ - N) ∧
    u * ⌈(N : ℝ) / u⌉₊ - N < u := by
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hlo : (N : ℝ) / u ≤ (⌈(N : ℝ) / u⌉₊ : ℝ) := Nat.le_ceil _
  have hhi : (⌈(N : ℝ) / u⌉₊ : ℝ) < (N : ℝ) / u + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hN : N ≤ u * ⌈(N : ℝ) / u⌉₊ := by
    have h := (div_le_iff₀ huR).mp hlo
    exact_mod_cast (show (N : ℝ) ≤ (u : ℝ) * (⌈(N : ℝ) / u⌉₊ : ℝ) by nlinarith)
  have hNu : u * ⌈(N : ℝ) / u⌉₊ < N + u := by
    have hmul := mul_lt_mul_of_pos_right hhi huR
    have hcancel : (N : ℝ) / u * u = N := div_mul_cancel₀ _ (ne_of_gt huR)
    exact_mod_cast (show (u : ℝ) * (⌈(N : ℝ) / u⌉₊ : ℝ) < (N : ℝ) + u by nlinarith)
  exact ⟨hN, by omega, by omega⟩

theorem natural_ceil_residue_eq_neg_zmod_val (u N : ℕ) (hu : 0 < u) :
    u * ⌈(N : ℝ) / u⌉₊ - N = (-(N : ZMod u)).val := by
  obtain ⟨_, heq, hlt⟩ := natural_ceil_residue_spec u N hu
  exact residue_eq_neg_zmod_val hlt heq

theorem natural_ceil_residue_div_eq_fract_neg (u N : ℕ) (hu : 0 < u) :
    ((u * ⌈(N : ℝ) / u⌉₊ - N : ℕ) : ℝ) / u = Int.fract (-(N : ℝ) / u) := by
  obtain ⟨_, heq, hlt⟩ := natural_ceil_residue_spec u N hu
  exact residue_div_eq_fract_neg hlt heq



theorem residue_lt_iff_fract_lt {u N z h : ℕ} (hh : h < u)
    (heq : u * z = N + h) (δ : ℝ) :
    (h : ℝ) < δ * u ↔ Int.fract (-(N : ℝ) / u) < δ := by
  have hu : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  rw [← residue_div_eq_fract_neg hh heq]
  exact (div_lt_iff₀ hu).symm


theorem residue_lt_iff_neg_zmod_val_lt {u N z h : ℕ} (hh : h < u)
    (heq : u * z = N + h) (δ : ℝ) :
    (h : ℝ) < δ * u ↔ ((-(N : ZMod u)).val : ℝ) / u < δ := by
  have hu : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  rw [← residue_eq_neg_zmod_val hh heq]
  exact (div_lt_iff₀ hu).symm

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337.TerminalDescent


def UnitList (x : ℚ) (s : List ℕ) : Prop :=
  (∀ d ∈ s, 0 < d) ∧ (s.map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum = x

lemma reciprocal_sum_scale (s : List ℕ) (z : ℕ) :
    ((s.map (fun d => z * d)).map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum =
      (s.map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum / (z : ℚ) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_mul, ih, add_div]
    rw [div_div, mul_comm (z : ℚ)]

lemma UnitList.scale {x : ℚ} {s : List ℕ} (hs : UnitList x s)
    {z : ℕ} (hz : 0 < z) :
    UnitList (x / (z : ℚ)) (s.map (fun d => z * d)) := by
  constructor
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    exact Nat.mul_pos hz (hs.1 a ha)
  · rw [reciprocal_sum_scale, hs.2]

lemma unitList_zero : UnitList 0 [] := by simp [UnitList]


lemma log_potential_step {u h q : ℝ} (hu : 0 < u) (hh : 0 < h)
    (hq : 0 ≤ q) (hstep : h ≤ u ^ q) (N : ℕ) :
    q ^ N * Real.log h ≤ q ^ (N + 1) * Real.log u := by
  have hr := Real.log_le_log hh hstep
  rw [Real.log_rpow hu] at hr
  calc
    q ^ N * Real.log h ≤ q ^ N * (q * Real.log u) :=
      mul_le_mul_of_nonneg_left hr (pow_nonneg hq N)
    _ = q ^ (N + 1) * Real.log u := by rw [pow_succ]; ring



theorem short_unit_list_of_descent
    (M T U B : ℕ) (hT : 0 < T) (q : ℝ) (hq : 0 ≤ q)
    (hbase : ∀ u : ℕ, u ≤ U → u ≤ T →
      ∃ s : List ℕ, UnitList ((u : ℚ) / (M : ℚ)) s ∧ s.length ≤ B)
    (hstep : ∀ u : ℕ, u ≤ U → T < u →
      ∃ a z h : ℕ, 0 < a ∧ 0 < z ∧ h ≤ U ∧
        (h : ℝ) ≤ (u : ℝ) ^ q ∧
        (u : ℚ) / (M : ℚ) = (1 : ℚ) / (a : ℚ) +
          ((h : ℚ) / (M : ℚ)) / (z : ℚ)) :
    ∀ N u : ℕ, u ≤ U →
      q ^ N * Real.log (u : ℝ) ≤ Real.log (T : ℝ) →
      ∃ s : List ℕ, UnitList ((u : ℚ) / (M : ℚ)) s ∧ s.length ≤ B + N := by
  intro N
  induction N with
  | zero =>
    intro u hu hpot
    have huT : u ≤ T := by
      by_cases hu0 : u = 0
      · omega
      have huR : (0 : ℝ) < u := by exact_mod_cast (Nat.pos_of_ne_zero hu0)
      have hTR : (0 : ℝ) < T := by exact_mod_cast hT
      simp only [pow_zero, one_mul] at hpot
      exact_mod_cast (Real.log_le_log_iff huR hTR).mp hpot
    simpa using hbase u hu huT
  | succ N ih =>
    intro u hu hpot
    by_cases huT : u ≤ T
    · obtain ⟨s, hs, hlen⟩ := hbase u hu huT
      exact ⟨s, hs, by omega⟩
    have hTu : T < u := by omega
    obtain ⟨a, z, h, ha, hz, hhU, hsmall, hid⟩ := hstep u hu hTu
    have hex : ∃ s : List ℕ, UnitList ((h : ℚ) / (M : ℚ)) s ∧
        s.length ≤ B + N := by
      by_cases hh0 : h = 0
      · subst h
        exact ⟨[], by simpa using unitList_zero, by simp⟩
      apply ih h hhU
      have huR : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
      have hhR : (0 : ℝ) < h := by exact_mod_cast (Nat.pos_of_ne_zero hh0)
      exact (log_potential_step huR hhR hq hsmall N).trans hpot
    obtain ⟨s, hs, hlen⟩ := hex
    refine ⟨a :: s.map (fun d => z * d), ?_, ?_⟩
    · constructor
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ha
        · exact (hs.scale hz).1 d hd
      · simp only [List.map_cons, List.sum_cons]
        rw [(hs.scale hz).2]
        exact hid.symm
    · simp only [List.length_cons, List.length_map]
      omega

end Problem337.TerminalDescent

end

end OAI



namespace OAI
noncomputable section

namespace Problem337.TerminalDepth


def depth (α S : ℝ) : ℕ := ⌈Real.log S / (-Real.log α)⌉₊

theorem depth_contracts {α S : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hS : 1 ≤ S) : α ^ depth α S * S ≤ 1 := by
  have hlogα : 0 < -Real.log α := neg_pos.2 (Real.log_neg hα hα1)
  have hSpos : 0 < S := by linarith
  have hceil : Real.log S ≤ (depth α S : ℝ) * (-Real.log α) :=
    (div_le_iff₀ hlogα).1 (Nat.le_ceil _)
  have hpowpos : 0 < α ^ depth α S := pow_pos hα _
  apply (Real.log_le_log_iff (mul_pos hpowpos hSpos) (by norm_num : (0 : ℝ) < 1)).1
  rw [Real.log_mul (ne_of_gt hpowpos) (ne_of_gt hSpos), Real.log_pow, Real.log_one]
  nlinarith

theorem depth_budget {α S : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hlogS : 1 ≤ Real.log S) :
    (depth α S : ℝ) ≤ (1 / (-Real.log α) + 1) * Real.log S := by
  have hlogα : 0 < -Real.log α := neg_pos.2 (Real.log_neg hα hα1)
  have hceil : (depth α S : ℝ) < Real.log S / (-Real.log α) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hlogα.le)
  calc
    (depth α S : ℝ) ≤ Real.log S / (-Real.log α) + 1 := hceil.le
    _ ≤ (1 / (-Real.log α) + 1) * Real.log S := by
      rw [add_mul, one_mul, one_div_mul_eq_div]
      linarith


def binaryExponent (D S : ℝ) : ℕ := ⌈D * Real.log S / Real.log 2⌉₊

theorem binary_log_lower {D S : ℝ} (hD : 1 ≤ D) (hlogS : 1 ≤ Real.log S) :
    1 ≤ Real.log ((2 : ℝ) ^ binaryExponent D S) := by
  rw [Real.log_pow]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : D * Real.log S ≤ (binaryExponent D S : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).1 (Nat.le_ceil _)
  nlinarith

theorem terminal_length_budget {D α S : ℝ} (hD : 1 ≤ D)
    (hα : 0 < α) (hα1 : α < 1) (hlogS : 1 ≤ Real.log S) :
    ((binaryExponent D S + 1 + depth α S : ℕ) : ℝ) ≤
      (D / Real.log 2 + 1 / (-Real.log α) + 3) * Real.log S := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogα : 0 < -Real.log α := neg_pos.2 (Real.log_neg hα hα1)
  have hD0 : 0 ≤ D := by linarith
  have hS0 : 0 ≤ Real.log S := by linarith
  have ha : (binaryExponent D S : ℝ) < D * Real.log S / Real.log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hD0 hS0) hlog2.le)
  have hd : (depth α S : ℝ) < Real.log S / (-Real.log α) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hS0 hlogα.le)
  push_cast
  calc
    (binaryExponent D S : ℝ) + 1 + depth α S ≤
        D * Real.log S / Real.log 2 + Real.log S / (-Real.log α) + 3 := by linarith
    _ ≤ (D / Real.log 2 + 1 / (-Real.log α) + 3) * Real.log S := by
      rw [add_mul, add_mul]
      have h1 : D / Real.log 2 * Real.log S = D * Real.log S / Real.log 2 := by ring
      have h2 : 1 / (-Real.log α) * Real.log S = Real.log S / (-Real.log α) := by ring
      rw [h1, h2]
      linarith

theorem potential_bound {α S : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hS : 1 ≤ S) (u : ℕ) (hu : (u : ℝ) ≤ Real.exp S) :
    α ^ depth α S * Real.log (u : ℝ) ≤ 1 := by
  by_cases hu0 : u = 0
  · subst u
    norm_num
  have hupos : (0 : ℝ) < u := by exact_mod_cast (Nat.pos_of_ne_zero hu0)
  have hlogu : Real.log (u : ℝ) ≤ S := (Real.log_le_iff_le_exp hupos).2 hu
  exact (mul_le_mul_of_nonneg_left hlogu (pow_nonneg hα.le _)).trans
    (depth_contracts hα hα1 hS)

theorem rpow_le_binary {D S : ℝ} (hS : 0 < S) :
    S ^ D ≤ (2 : ℝ) ^ binaryExponent D S := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : D * Real.log S ≤ (binaryExponent D S : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).1 (Nat.le_ceil _)
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hS D) (by positivity)).1
  rw [Real.log_rpow hS, Real.log_pow]
  exact hceil

end Problem337.TerminalDepth

end

end OAI



namespace OAI
open scoped BigOperators

namespace Problem337



theorem binary_unit_fraction_list (u M a : ℕ) (huM : u < M)
    (hu : u < 2 ^ (a + 1)) (hdiv : 2 ^ a ∣ M) :
    ∃ l : List ℕ, (∀ d ∈ l, 2 ≤ d) ∧ l.length ≤ a + 1 ∧
      (l.map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum = (u : ℚ) / M := by
  let l := u.bitIndices.map (fun i => M / 2 ^ i)
  have hi : ∀ i ∈ u.bitIndices, i ≤ a := by
    intro i hi
    have hp := (Nat.two_pow_le_of_mem_bitIndices hi).trans_lt hu
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hp
    omega
  have hd : ∀ i ∈ u.bitIndices, 2 ^ i ∣ M := by
    intro i h
    exact (Nat.pow_dvd_pow 2 (hi i h)).trans hdiv
  have hM : (M : ℚ) ≠ 0 := by
    exact_mod_cast (show M ≠ 0 by omega)
  refine ⟨l, ?_, ?_, ?_⟩
  · intro d hdmem
    obtain ⟨i, himem, rfl⟩ := List.mem_map.mp hdmem
    have hpow : 2 ^ i ≤ u := Nat.two_pow_le_of_mem_bitIndices himem
    have hp : 0 < 2 ^ i := by positivity
    have hm : 2 ^ i < M := hpow.trans_lt huM
    have hmul := Nat.mul_div_cancel' (hd i himem)
    by_contra hlt
    have hle : M / 2 ^ i ≤ 1 := by omega
    have := Nat.mul_le_mul_left (2 ^ i) hle
    omega
  · change (u.bitIndices.map _).length ≤ _
    rw [List.length_map, ← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
    calc
      u.bitIndices.toFinset.card ≤ (Finset.range (a + 1)).card := by
        apply Finset.card_le_card
        intro i himem
        have := hi i (List.mem_toFinset.mp himem)
        simpa using this
      _ = a + 1 := Finset.card_range _
  · change ((u.bitIndices.map (fun i => M / 2 ^ i)).map (fun d : ℕ => (1 : ℚ) / (d : ℚ))).sum = _
    simp only [List.map_map, Function.comp_def]
    have heq : u.bitIndices.map (fun i => (1 : ℚ) / (M / 2 ^ i : ℕ)) =
        u.bitIndices.map (fun i => (2 : ℚ) ^ i * (M : ℚ)⁻¹) := by
      apply List.map_congr_left
      intro i himem
      have hp : ((2 ^ i : ℕ) : ℚ) ≠ 0 := by positivity
      rw [Nat.cast_div (hd i himem) hp, one_div_div]
      simp [div_eq_mul_inv]
    rw [heq, List.sum_map_mul_right]
    have hsum : (u.bitIndices.map (fun i => (2 : ℚ) ^ i)).sum = (u : ℚ) := by
      have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.sum_map_two_pow_bitIndices u)
      simpa only [Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using h
    rw [hsum, div_eq_mul_inv]

end Problem337

end OAI






namespace OAI
noncomputable section

namespace Problem337.TerminalAssembly




theorem terminal_expansion_of_residue_supply
    (M U : ℕ) (D α S : ℝ) (hUM : U < M)
    (hD : 1 ≤ D) (hα : 0 < α) (hα1 : α < 1)
    (hS : 1 ≤ S) (hlogS : 1 ≤ Real.log S)
    (hU : (U : ℝ) ≤ Real.exp S)
    (hdiv : 2 ^ TerminalDepth.binaryExponent D S ∣ M)
    (hstep : ∀ u : ℕ, u ≤ U → S ^ D < (u : ℝ) →
      ∃ t z h : ℕ, 0 < t ∧ 0 < z ∧ t ∣ M ∧
        (h : ℝ) ≤ (u : ℝ) ^ α ∧ t + h = u * z) :
    ∀ u : ℕ, u ≤ U → ∃ l : List ℕ,
      (∀ n ∈ l, 2 ≤ n) ∧
      (l.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))).sum = (u : ℚ) / M ∧
      (l.length : ℝ) ≤
        (D / Real.log 2 + 1 / (-Real.log α) + 3) * Real.log S := by
  let a := TerminalDepth.binaryExponent D S
  let T := 2 ^ a
  have hT : 0 < T := by dsimp [T]; positivity
  have hM : 0 < M := by omega
  have hbase : ∀ u : ℕ, u ≤ U → u ≤ T →
      ∃ l : List ℕ, TerminalDescent.UnitList ((u : ℚ) / M) l ∧ l.length ≤ a + 1 := by
    intro u hu huT
    have hpow : u < 2 ^ (a + 1) := by
      have : 0 < 2 ^ a := by positivity
      dsimp [T] at huT
      rw [pow_succ]
      omega
    obtain ⟨l, hl2, hlen, hsum⟩ := binary_unit_fraction_list u M a (hu.trans_lt hUM) hpow hdiv
    exact ⟨l, ⟨fun n hn => by have := hl2 n hn; omega, hsum⟩, hlen⟩
  have hstep' : ∀ u : ℕ, u ≤ U → T < u →
      ∃ d z h : ℕ, 0 < d ∧ 0 < z ∧ h ≤ U ∧ (h : ℝ) ≤ (u : ℝ) ^ α ∧
      (u : ℚ) / M = (1 : ℚ) / d + ((h : ℚ) / M) / z := by
    intro u hu huT
    have hSu : S ^ D < (u : ℝ) := by
      have hb := TerminalDepth.rpow_le_binary (D := D) (by linarith : 0 < S)
      have hTuR : (T : ℝ) < u := by exact_mod_cast huT
      have hb' : S ^ D ≤ (T : ℝ) := by
        simpa only [T, a, Nat.cast_pow, Nat.cast_ofNat] using hb
      exact hb'.trans_lt hTuR
    obtain ⟨t, z, h, ht, hz, htM, hsmall, heq⟩ := hstep u hu hSu
    have hupos : 1 ≤ u := by omega
    have hhu : h ≤ u := by
      have hpow : (u : ℝ) ^ α ≤ u := by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast hupos : (1 : ℝ) ≤ u) hα1.le
      exact_mod_cast hsmall.trans hpow
    have hhU := hhu.trans hu
    refine ⟨(M / t) * z, z, h,
      Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hM htM) ht) hz, hz, hhU, hsmall, ?_⟩
    have hid := residue_step_identity M 1 u t z h hM (by omega) ht hz htM (by simpa using heq)
    simpa only [mul_one, Nat.cast_mul, Nat.cast_one, one_mul, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using hid
  intro u hu
  have hlogT : 1 ≤ Real.log (T : ℝ) := by
    simpa only [T, Nat.cast_pow, Nat.cast_ofNat] using TerminalDepth.binary_log_lower hD hlogS
  have hpotential : α ^ TerminalDepth.depth α S * Real.log (u : ℝ) ≤ Real.log (T : ℝ) :=
    (TerminalDepth.potential_bound hα hα1 hS u
      ((by exact_mod_cast hu : (u : ℝ) ≤ U).trans hU)).trans hlogT
  obtain ⟨l, hl, hlen⟩ := TerminalDescent.short_unit_list_of_descent
    M T U (a + 1) hT α hα.le hbase hstep' (TerminalDepth.depth α S) u hu hpotential
  refine ⟨l, ?_, hl.2, ?_⟩
  · intro n hn
    have hn0 := hl.1 n hn
    by_contra hn2
    have hn1 : n = 1 := by omega
    subst n
    have hle : (1 : ℚ) ≤ (l.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))).sum := by
      apply List.single_le_sum
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        positivity
      · exact List.mem_map.2 ⟨1, hn, by norm_num⟩
    rw [hl.2] at hle
    have hlt : (u : ℚ) / M < 1 := by
      apply (div_lt_one (by exact_mod_cast hM : (0 : ℚ) < M)).2
      exact_mod_cast hu.trans_lt hUM
    linarith
  · have hlenR : (l.length : ℝ) ≤ ((a + 1 + TerminalDepth.depth α S : ℕ) : ℝ) := by
      exact_mod_cast hlen
    exact hlenR.trans (TerminalDepth.terminal_length_budget hD hα hα1 hlogS)

end Problem337.TerminalAssembly

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.Descent



theorem UnitListAtMost.of_list {x : ℚ} {B : ℕ} (l : List ℕ)
    (hlen : l.length ≤ B) (hpos : ∀ n ∈ l, 0 < n)
    (hsum : (l.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))).sum = x) :
    UnitListAtMost x B := by
  refine ⟨l.length, hlen, l.get, fun i => hpos _ (l.get_mem i), ?_⟩
  calc
    (∑ i : Fin l.length, (1 : ℚ) / (l.get i : ℚ)) =
        (l.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))).sum := by
      rw [← List.sum_ofFn]
      change (List.ofFn ((fun n : ℕ => (1 : ℚ) / (n : ℚ)) ∘ l.get)).sum = _
      rw [← List.map_ofFn, List.ofFn_get]
    _ = x := hsum


theorem UnitListAtMost.of_list_real {x : ℚ} {L : ℝ} (l : List ℕ)
    (hlen : (l.length : ℝ) ≤ L) (hpos : ∀ n ∈ l, 0 < n)
    (hsum : (l.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))).sum = x) :
    UnitListAtMost x ⌈L⌉₊ := by
  apply UnitListAtMost.of_list l _ hpos hsum
  exact_mod_cast hlen.trans (Nat.le_ceil L)



theorem UnitListAtMost.to_list {x : ℚ} {B : ℕ} (H : UnitListAtMost x B) :
    ∃ l : List ℕ, l.length ≤ B ∧ (∀ n ∈ l, 0 < n) ∧
      (l.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))).sum = x := by
  obtain ⟨k, hk, n, hn, hsum⟩ := H
  refine ⟨List.ofFn n, by simpa using hk, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    exact hn i
  · simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using hsum


theorem UnitListAtMost.to_list_two {x : ℚ} {B : ℕ} (H : UnitListAtMost x B)
    (hx : x < 1) :
    ∃ l : List ℕ, l.length ≤ B ∧ (∀ n ∈ l, 2 ≤ n) ∧
      (l.map (fun n : ℕ => (1 : ℚ) / (n : ℚ))).sum = x := by
  obtain ⟨k, hk, n, hn, hsum⟩ := H.denominators_two hx
  refine ⟨List.ofFn n, by simpa using hk, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    exact hn i
  · simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using hsum

end Problem337.Descent

end

end OAI




namespace OAI
noncomputable section

namespace Problem337.TerminalAssembly


def terminalCoefficient (D α : ℝ) : ℝ :=
  D / Real.log 2 + 1 / (-Real.log α) + 3

theorem terminalCoefficient_pos {D α : ℝ}
    (hD : 1 ≤ D) (hα : 0 < α) (hα1 : α < 1) :
    0 < terminalCoefficient D α := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogα : 0 < -Real.log α := neg_pos.2 (Real.log_neg hα hα1)
  have hD0 : 0 < D := by linarith
  unfold terminalCoefficient
  positivity


theorem ceiling_length_add_depth {B K S : ℝ} {d : ℕ}
    (hB : 0 ≤ B) (hlog : 1 ≤ Real.log S)
    (hd : (d : ℝ) ≤ K * Real.log S) :
    ((⌈B * Real.log S⌉₊ + d : ℕ) : ℝ) ≤ (B + K + 1) * Real.log S := by
  have hceil : (⌈B * Real.log S⌉₊ : ℝ) < B * Real.log S + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hB (by linarith))
  push_cast
  nlinarith



theorem terminal_finite_expansions
    (M : ℕ) (X D α S : ℝ) (hX : 0 ≤ X)
    (hXM : X < (M : ℝ)) (hXS : X ≤ Real.exp S)
    (hD : 1 ≤ D) (hα : 0 < α) (hα1 : α < 1)
    (hS : 1 ≤ S) (hlogS : 1 ≤ Real.log S)
    (hdiv : 2 ^ TerminalDepth.binaryExponent D S ∣ M)
    (hstep : ∀ u : ℕ, (u : ℝ) ≤ X → S ^ D < (u : ℝ) →
      ∃ t z h : ℕ, 0 < t ∧ 0 < z ∧ t ∣ M ∧
        (h : ℝ) ≤ (u : ℝ) ^ α ∧ t + h = u * z) :
    ∀ u ∈ Finset.Icc 1 ⌊X⌋₊,
      Descent.UnitListAtMost ((u : ℚ) / M)
        ⌈terminalCoefficient D α * Real.log S⌉₊ := by
  have hUM : ⌊X⌋₊ < M := by
    exact_mod_cast (Nat.floor_le hX).trans_lt hXM
  have hUS : (⌊X⌋₊ : ℝ) ≤ Real.exp S := (Nat.floor_le hX).trans hXS
  have hstep' : ∀ u : ℕ, u ≤ ⌊X⌋₊ → S ^ D < (u : ℝ) →
      ∃ t z h : ℕ, 0 < t ∧ 0 < z ∧ t ∣ M ∧
        (h : ℝ) ≤ (u : ℝ) ^ α ∧ t + h = u * z := by
    intro u hu
    exact hstep u ((Nat.cast_le.mpr hu).trans (Nat.floor_le hX))
  intro u hu
  obtain ⟨l, hl, hsum, hlen⟩ := terminal_expansion_of_residue_supply M ⌊X⌋₊ D α S
    hUM hD hα hα1 hS hlogS hUS hdiv hstep' u (Finset.mem_Icc.mp hu).2
  apply Descent.UnitListAtMost.of_list_real l hlen
  · intro n hn
    have := hl n hn
    omega
  · exact hsum



theorem terminal_finite_total_budget {D α K S : ℝ} {d : ℕ}
    (hD : 1 ≤ D) (hα : 0 < α) (hα1 : α < 1)
    (hlogS : 1 ≤ Real.log S) (hd : (d : ℝ) ≤ K * Real.log S) :
    ((⌈terminalCoefficient D α * Real.log S⌉₊ + d : ℕ) : ℝ) ≤
      (terminalCoefficient D α + K + 1) * Real.log S :=
  ceiling_length_add_depth (terminalCoefficient_pos hD hα hα1).le hlogS hd

end Problem337.TerminalAssembly

end

end OAI






namespace OAI
noncomputable section

open Filter
open scoped BigOperators

namespace Problem337


lemma positive_ceiling_quotient {N u : ℕ} (hN : 0 < N) (hu : 0 < u) :
    0 < ⌈(N : ℝ) / u⌉₊ := by
  have hNu : (0 : ℝ) < (N : ℝ) / u := div_pos (by exact_mod_cast hN)
    (by exact_mod_cast hu)
  exact Nat.ceil_pos.mpr hNu



lemma ceiling_residue_le_of_fract_lt {N u : ℕ} {ρ X : ℝ}
    (hu : 0 < u) (hρ : 0 ≤ ρ) (huX : (u : ℝ) ≤ X)
    (hsmall : Int.fract (-(N : ℝ) / u) < ρ) :
    ((u * ⌈(N : ℝ) / u⌉₊ - N : ℕ) : ℝ) ≤ ρ * X := by
  rw [← natural_ceil_residue_div_eq_fract_neg u N hu] at hsmall
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  exact ((div_lt_iff₀ huR).mp hsmall).le.trans
    (mul_le_mul_of_nonneg_left huX hρ)



lemma terminal_step_of_fract_lt {t u : ℕ} {η : ℝ}
    (ht : 0 < t) (hu : 0 < u)
    (hsmall : Int.fract (-(t : ℝ) / u) < (u : ℝ) ^ (-η)) :
    ∃ z h : ℕ, 0 < z ∧ (h : ℝ) ≤ (u : ℝ) ^ (1 - η) ∧
      t + h = u * z := by
  obtain ⟨_, heq, _⟩ := natural_ceil_residue_spec u t hu
  refine ⟨⌈(t : ℝ) / u⌉₊, u * ⌈(t : ℝ) / u⌉₊ - t,
    positive_ceiling_quotient ht hu, ?_, heq.symm⟩
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have h := ceiling_residue_le_of_fract_lt hu
    (Real.rpow_pos_of_pos huR (-η)).le (le_refl (u : ℝ)) hsmall
  have hp : (u : ℝ) ^ (-η) * u = (u : ℝ) ^ (1 - η) := by
    calc
      (u : ℝ) ^ (-η) * u = (u : ℝ) ^ (-η) * (u : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = (u : ℝ) ^ (-η + 1) := (Real.rpow_add huR _ _).symm
      _ = (u : ℝ) ^ (1 - η) := by congr 1; ring
  simpa only [hp] using h

namespace GeometricDensity

abbrev depth (DM η S : ℝ) : ℕ :=
  ResidueLevels.depth ((DM + 2) * S) (ResidueLevels.scale S) η

abbrev cutoff (DM η S : ℝ) (j : ℕ) : ℝ :=
  ResidueLevels.level ((DM + 2) * S) (ResidueLevels.scale S) η j

abbrev factor (DM η S : ℝ) (C j : ℕ) : ℕ :=
  ResidueLevels.factor ((DM + 2) * S) (ResidueLevels.scale S) η S C j

abbrev contraction (η S : ℝ) : ℝ := Real.exp (-η * ResidueLevels.scale S)





structure NormalizedResidueData (DM D₀ η c r S loss : ℝ) (C M : ℕ) where
  indices : ℕ → Finset ℕ
  divisor : ℕ → ℕ → ℕ
  exceptional : ℕ → Finset ℕ
  indices_nonempty : ∀ j < depth DM η S, (indices j).Nonempty
  divisor_pos : ∀ j < depth DM η S, ∀ i ∈ indices j, 0 < divisor j i
  divisor_dvd : ∀ j < depth DM η S, ∀ i ∈ indices j, divisor j i ∣ M
  many_residues : ∀ j < depth DM η S, ∀ u ∈ Finset.Icc 1 ⌊cutoff DM η S j⌋₊,
    u ∉ exceptional j → cutoff DM η S (j + 1) < (u : ℝ) →
    contraction η S * ((indices j).card : ℝ) / loss ≤
      (((indices j).filter (fun i =>
        Int.fract (-((factor DM η S C j * divisor j i : ℕ) : ℝ) / u) <
          contraction η S)).card : ℝ)
  exception_bound : ∀ j < depth DM η S,
    ((exceptional j).card : ℝ) ≤ cutoff DM η S j *
      Real.exp (-c * ResidueLevels.scale S)
  moment_bound : ∀ j < depth DM η S, ∀ i ∈ indices j,
    (∑ h ∈ Finset.Icc 1 ⌊cutoff DM η S (j + 1)⌋₊,
      densityDivisorCount (cutoff DM η S j)
        (factor DM η S C j * divisor j i + h) ^ r) ≤
      cutoff DM η S (j + 1) * Real.exp (S ^ (1 / 4 : ℝ))
  terminal_residue : ∀ u : ℕ, (u : ℝ) ≤ Real.exp (ResidueLevels.scale S) →
    S ^ D₀ < (u : ℝ) → ∃ t : ℕ, 0 < t ∧ t ∣ M ∧
      Int.fract (-(t : ℝ) / u) < (u : ℝ) ^ (-η)



structure ResidueData (DM D₀ η c r S loss : ℝ) (C M : ℕ) where
  indices : ℕ → Finset ℕ
  divisor : ℕ → ℕ → ℕ
  exceptional : ℕ → Finset ℕ
  indices_nonempty : ∀ j < depth DM η S, (indices j).Nonempty
  divisor_pos : ∀ j < depth DM η S, ∀ i ∈ indices j, 0 < divisor j i
  divisor_dvd : ∀ j < depth DM η S, ∀ i ∈ indices j, divisor j i ∣ M
  many_residues : ∀ j < depth DM η S, ∀ u ∈ Finset.Icc 1 ⌊cutoff DM η S j⌋₊,
    u ∉ exceptional j → cutoff DM η S (j + 1) < (u : ℝ) →
    contraction η S * ((indices j).card : ℝ) / loss ≤
      (((indices j).filter (fun i =>
        ((u * ⌈((factor DM η S C j * divisor j i : ℕ) : ℝ) / u⌉₊ -
          factor DM η S C j * divisor j i : ℕ) : ℝ) ≤ cutoff DM η S (j + 1))).card : ℝ)
  exception_bound : ∀ j < depth DM η S,
    ((exceptional j).card : ℝ) ≤ cutoff DM η S j *
      Real.exp (-c * ResidueLevels.scale S)
  moment_bound : ∀ j < depth DM η S, ∀ i ∈ indices j,
    (∑ h ∈ Finset.Icc 1 ⌊cutoff DM η S (j + 1)⌋₊,
      densityDivisorCount (cutoff DM η S j)
        (factor DM η S C j * divisor j i + h) ^ r) ≤
      cutoff DM η S (j + 1) * Real.exp (S ^ (1 / 4 : ℝ))
  terminal_residue : ∀ u : ℕ, (u : ℝ) ≤ Real.exp (ResidueLevels.scale S) →
    S ^ D₀ < (u : ℝ) → ∃ t : ℕ, 0 < t ∧ t ∣ M ∧
      ((u * ⌈(t : ℝ) / u⌉₊ - t : ℕ) : ℝ) ≤ (u : ℝ) ^ (1 - η)



def NormalizedResidueData.toResidueData {DM D₀ η c r S loss : ℝ} {C M : ℕ}
    (H : NormalizedResidueData DM D₀ η c r S loss C M) (hS : 0 < S) :
    ResidueData DM D₀ η c r S loss C M := by
  refine {
    indices := H.indices
    divisor := H.divisor
    exceptional := H.exceptional
    indices_nonempty := H.indices_nonempty
    divisor_pos := H.divisor_pos
    divisor_dvd := H.divisor_dvd
    many_residues := ?_
    exception_bound := H.exception_bound
    moment_bound := H.moment_bound
    terminal_residue := ?_ }
  · intro j hj u hu huE hhigh
    apply (H.many_residues j hj u hu huE hhigh).trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi, hsmall⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hi, ?_⟩
    have huX : (u : ℝ) ≤ cutoff DM η S j :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hu).2).trans
        (Nat.floor_le (ResidueLevels.level_pos _ _ _ j).le)
    have hsmall' := ceiling_residue_le_of_fract_lt (Finset.mem_Icc.mp hu).1
      (Real.exp_pos _).le huX hsmall
    simpa only [cutoff, contraction, ResidueLevels.level_succ] using hsmall'
  · intro u hu hSu
    obtain ⟨t, ht, htM, hsmall⟩ := H.terminal_residue u hu hSu
    have huR : (0 : ℝ) < u := (Real.rpow_pos_of_pos hS D₀).trans hSu
    have hu0 : 0 < u := by exact_mod_cast huR
    have hh := ceiling_residue_le_of_fract_lt hu0
      (Real.rpow_pos_of_pos huR (-η)).le (le_refl (u : ℝ)) hsmall
    have hp : (u : ℝ) ^ (-η) * u = (u : ℝ) ^ (1 - η) := by
      calc
        (u : ℝ) ^ (-η) * u = (u : ℝ) ^ (-η) * (u : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = (u : ℝ) ^ (-η + 1) := (Real.rpow_add huR _ _).symm
        _ = (u : ℝ) ^ (1 - η) := by congr 1; ring
    exact ⟨t, ht, htM, by simpa only [hp] using hh⟩




def ResidueData.toFamily {DM D₀ η c r S loss : ℝ} {C M : ℕ}
    (H : ResidueData DM D₀ η c r S loss C M)
    (hDM : 1 < DM) (hD₀ : 1 ≤ D₀) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hS : 1 ≤ S) (hlog : 1 ≤ Real.log S) (hscale : 2 ≤ ResidueLevels.scale S)
    (hC : 0 < C) (hM : Real.exp S < (M : ℝ))
    (hbinary : 2 ^ TerminalDepth.binaryExponent D₀ S ∣ M)
    (hloss : 0 < loss)
    (hloss_bound : 1 + loss * Real.exp (S ^ (1 / 4 : ℝ) / r) ≤
      Real.exp (2 * S ^ (1 / 4 : ℝ))) :
    DensityResidueFamily S (ResidueLevels.scale S) (contraction η S) r c
      (depth DM η S) := by
  have hSpos : 0 < S := by linarith
  have hm : (0 : ℝ) < ResidueLevels.scale S := by exact_mod_cast (by omega :
    0 < ResidueLevels.scale S)
  have hmS : (ResidueLevels.scale S : ℝ) ≤ S :=
    ResidueLevels.scale_le_self hSpos.le hlog
  have hmA : (ResidueLevels.scale S : ℝ) ≤ (DM + 2) * S := by nlinarith
  have hα : 0 < 1 - η := by linarith
  have hα1 : 1 - η < 1 := by linarith
  have hMpos : 0 < M := by
    exact_mod_cast (Real.exp_pos S).trans hM
  have hfinal : cutoff DM η S (depth DM η S) ≤ Real.exp (ResidueLevels.scale S) :=
    (ResidueLevels.final_level_bounds hm hη hmA).2
  have hfinalS : cutoff DM η S (depth DM η S) ≤ Real.exp S :=
    hfinal.trans (Real.exp_le_exp.mpr hmS)
  have hfactor : factor DM η S C (depth DM η S) = 1 :=
    ResidueLevels.final_factor_one hm hη hmA hmS C
  have hterminal := TerminalAssembly.terminal_finite_expansions M
    (cutoff DM η S (depth DM η S)) D₀ (1 - η) S
    (ResidueLevels.level_pos _ _ _ _).le (hfinalS.trans_lt hM) hfinalS
    hD₀ hα hα1 hS hlog hbinary (by
      intro u hu hSu
      obtain ⟨t, ht, htM, hsmall⟩ := H.terminal_residue u (hu.trans hfinal) hSu
      have hu0 : 0 < u := by
        exact_mod_cast (Real.rpow_pos_of_pos hSpos D₀).trans hSu
      refine ⟨t, ⌈(t : ℝ) / u⌉₊, u * ⌈(t : ℝ) / u⌉₊ - t,
        ht, positive_ceiling_quotient ht hu0, htM, hsmall, ?_⟩
      exact (natural_ceil_residue_spec u t hu0).2.1.symm)
  refine {
    cutoff := cutoff DM η S
    exceptional := H.exceptional
    indices := H.indices
    residue := fun j i u =>
      u * ⌈((factor DM η S C j * H.divisor j i : ℕ) : ℝ) / u⌉₊ -
        factor DM η S C j * H.divisor j i
    denominator := M
    factor := factor DM η S C
    divisor := H.divisor
    quotient := fun j i u =>
      ⌈((factor DM η S C j * H.divisor j i : ℕ) : ℝ) / u⌉₊
    baseLength := ⌈TerminalAssembly.terminalCoefficient D₀ (1 - η) * Real.log S⌉₊
    loss := loss
    loss_pos := hloss
    loss_bound := hloss_bound
    cutoff_pos := fun j _ => ResidueLevels.level_pos _ _ _ j
    cutoff_step := fun j _ => ResidueLevels.level_succ _ _ _ j
    denominator_pos := hMpos
    factor_pos := fun j _ => ResidueLevels.factor_pos hC j
    factor_dvd := fun j _ => ResidueLevels.next_factor_dvd hm hη C j
    indices_nonempty := H.indices_nonempty
    divisor_pos := H.divisor_pos
    divisor_dvd := H.divisor_dvd
    quotient_pos := ?_
    residue_eq := ?_
    many_small_residues := H.many_residues
    exception_bound := H.exception_bound
    moment_bound := H.moment_bound
    terminal_expansions := ?_ }
  · intro j hj i hi u hu
    have hu0 : 0 < u := (Finset.mem_Icc.mp hu).1
    exact positive_ceiling_quotient
      (Nat.mul_pos (ResidueLevels.factor_pos hC j) (H.divisor_pos j hj i hi)) hu0
  · intro j hj i hi u hu
    exact (natural_ceil_residue_spec u
      (factor DM η S C j * H.divisor j i) (Finset.mem_Icc.mp hu).1).2.1.symm
  · intro u hu
    simpa only [hfactor, mul_one] using hterminal u hu




theorem raw_density_supply_of_geometric_residues
    {DM D₀ η c r S loss : ℝ} {C M : ℕ}
    (H : ResidueData DM D₀ η c r S loss C M)
    (hDM : 1 < DM) (hD₀ : 1 ≤ D₀) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hS : 1 ≤ S) (hlog : 1 ≤ Real.log S) (hscale : 2 ≤ ResidueLevels.scale S)
    (hscale_lower : S / (2 * Real.log S) ≤ (ResidueLevels.scale S : ℝ))
    (hC : 0 < C) (hM : Real.exp S < (M : ℝ))
    (hMupper : (M : ℝ) ≤ Real.exp (DM * S))
    (hbinary : 2 ^ TerminalDepth.binaryExponent D₀ S ∣ M)
    (hloss : 0 < loss)
    (hloss_bound : 1 + loss * Real.exp (S ^ (1 / 4 : ℝ) / r) ≤
      Real.exp (2 * S ^ (1 / 4 : ℝ))) :
    RawDensitySupply DM
      (TerminalAssembly.terminalCoefficient D₀ (1 - η) + 3 * (DM + 2) / η + 1)
      c (3 * (DM + 2) / η) r S C := by
  have hSpos : 0 < S := by linarith
  have hm : (0 : ℝ) < ResidueLevels.scale S := by exact_mod_cast (by omega :
    0 < ResidueLevels.scale S)
  have hmS := ResidueLevels.scale_le_self hSpos.le hlog
  have hmA : (ResidueLevels.scale S : ℝ) ≤ (DM + 2) * S := by nlinarith
  have hηone : η ≤ 1 := by linarith
  have hd : (depth DM η S : ℝ) ≤ (3 * (DM + 2) / η) * Real.log S :=
    ResidueLevels.depth_log_bound hSpos hlog (by linarith) hm hη hηone
      hscale_lower hmA
  let F := H.toFamily hDM hD₀ hη hηhalf hS hlog hscale hC hM hbinary
    hloss hloss_bound
  refine ⟨ResidueLevels.scale S, contraction η S, depth DM η S, F,
    hscale_lower, hd, Real.exp_pos _, ?_, ?_, ?_, ?_, hM, hMupper⟩
  · apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) hm.le
  · exact TerminalAssembly.terminal_finite_total_budget hD₀
      (by linarith) (by linarith) hlog hd
  · exact ResidueLevels.level_zero _ _ _
  · exact ResidueLevels.factor_zero (by linarith) hSpos C

end GeometricDensity

end Problem337

end

end OAI



namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337.GeometricDensity






def residueData_of_two_lists
    {DM D₀ η c r S loss : ℝ} {C M : ℕ}
    (I : Finset ℕ) (hI : I.Nonempty) (t₀ t₁ : ℕ → ℕ)
    (hpos₀ : ∀ i ∈ I, 0 < t₀ i) (hpos₁ : ∀ i ∈ I, 0 < t₁ i)
    (hdvd₀ : ∀ i ∈ I, t₀ i ∣ M) (hdvd₁ : ∀ i ∈ I, t₁ i ∣ M)
    (E₀ E₁ : ℕ → Finset ℕ)
    (hcount₀ : ∀ j < depth DM η S, Real.exp S < cutoff DM η S j →
      ∀ u ∈ Finset.Icc 1 ⌊cutoff DM η S j⌋₊, u ∉ E₀ j →
        cutoff DM η S (j + 1) < (u : ℝ) →
        contraction η S * (I.card : ℝ) / loss ≤
          ((I.filter (fun i => Int.fract (-((C * t₀ i : ℕ) : ℝ) / u) <
            contraction η S)).card : ℝ))
    (hcount₁ : ∀ j < depth DM η S, cutoff DM η S j ≤ Real.exp S →
      ∀ u ∈ Finset.Icc 1 ⌊cutoff DM η S j⌋₊, u ∉ E₁ j →
        cutoff DM η S (j + 1) < (u : ℝ) →
        contraction η S * (I.card : ℝ) / loss ≤
          ((I.filter (fun i => Int.fract (-(t₁ i : ℝ) / u) <
            contraction η S)).card : ℝ))
    (herror₀ : ∀ j < depth DM η S, Real.exp S < cutoff DM η S j →
      ((E₀ j).card : ℝ) ≤ cutoff DM η S j * Real.exp (-c * ResidueLevels.scale S))
    (herror₁ : ∀ j < depth DM η S, cutoff DM η S j ≤ Real.exp S →
      ((E₁ j).card : ℝ) ≤ cutoff DM η S j * Real.exp (-c * ResidueLevels.scale S))
    (hmoment : ∀ j < depth DM η S, ∀ t : ℕ, 0 < t → t ∣ M →
      (∑ h ∈ Finset.Icc 1 ⌊cutoff DM η S (j + 1)⌋₊,
        densityDivisorCount (cutoff DM η S j) (factor DM η S C j * t + h) ^ r) ≤
          cutoff DM η S (j + 1) * Real.exp (S ^ (1 / 4 : ℝ)))
    (hterminal : ∀ u : ℕ, (u : ℝ) ≤ Real.exp (ResidueLevels.scale S) →
      S ^ D₀ < (u : ℝ) → ∃ t : ℕ, 0 < t ∧ t ∣ M ∧
        Int.fract (-(t : ℝ) / u) < (u : ℝ) ^ (-η)) :
    NormalizedResidueData DM D₀ η c r S loss C M := by
  classical
  let t : ℕ → ℕ → ℕ := fun j i =>
    if Real.exp S < cutoff DM η S j then t₀ i else t₁ i
  let E : ℕ → Finset ℕ := fun j =>
    if Real.exp S < cutoff DM η S j then E₀ j else E₁ j
  have hpos (j i : ℕ) (hi : i ∈ I) : 0 < t j i := by
    dsimp [t]
    split_ifs <;> first | exact hpos₀ i hi | exact hpos₁ i hi
  have hdvd (j i : ℕ) (hi : i ∈ I) : t j i ∣ M := by
    dsimp [t]
    split_ifs <;> first | exact hdvd₀ i hi | exact hdvd₁ i hi
  refine {
    indices := fun _ => I
    divisor := t
    exceptional := E
    indices_nonempty := fun _ _ => hI
    divisor_pos := fun j _ i hi => hpos j i hi
    divisor_dvd := fun j _ i hi => hdvd j i hi
    many_residues := ?_
    exception_bound := ?_
    moment_bound := fun j hj i hi => hmoment j hj (t j i) (hpos j i hi) (hdvd j i hi)
    terminal_residue := hterminal }
  · intro j hj u hu huE hunext
    by_cases hhigh : Real.exp S < cutoff DM η S j
    · have hnot : u ∉ E₀ j := by simpa only [E, ite_eq_left hhigh] using huE
      simpa only [t, ite_eq_left hhigh, factor, ResidueLevels.factor] using
        hcount₀ j hj hhigh u hu hnot hunext
    · have hnot : u ∉ E₁ j := by simpa only [E, ite_eq_right hhigh] using huE
      simpa only [t, ite_eq_right hhigh, factor, ResidueLevels.factor, one_mul] using
        hcount₁ j hj (le_of_not_gt hhigh) u hu hnot hunext
  · intro j hj
    by_cases hhigh : Real.exp S < cutoff DM η S j
    · simpa only [E, ite_eq_left hhigh] using herror₀ j hj hhigh
    · simpa only [E, ite_eq_right hhigh] using herror₁ j hj (le_of_not_gt hhigh)

end Problem337.GeometricDensity

end

end OAI



namespace OAI
noncomputable section

open Filter

namespace Problem337.RawDensityParameters


abbrev DM : ℝ := 204204

abbrev D₀ : ℝ := 100000

abbrev η : ℝ := 1 / 10000

abbrev c : ℝ := 1 / 1000

abbrev K : ℝ := 3 * (DM + 2) / η

abbrev r : ℝ := 8 * K

abbrev L : ℝ := TerminalAssembly.terminalCoefficient D₀ (1 - η) + K + 1

theorem DM_gt_one : 1 < DM := by norm_num [DM]
theorem D₀_ge_one : 1 ≤ D₀ := by norm_num [D₀]
theorem eta_pos : 0 < η := by norm_num [η]
theorem eta_le_half : η ≤ 1 / 2 := by norm_num [η]
theorem c_pos : 0 < c := by norm_num [c]
theorem K_nonneg : 0 ≤ K := by norm_num [K, DM, η]
theorem r_ge_two : 2 ≤ r := by norm_num [r, K, DM, η]
theorem eight_K_le_r : 8 * K ≤ r := le_rfl
theorem L_pos : 0 < L := by
  have h := TerminalAssembly.terminalCoefficient_pos D₀_ge_one
    (show 0 < 1 - η by norm_num [η]) (show 1 - η < 1 by norm_num [η])
  dsimp [L]
  linarith [K_nonneg]



theorem eventually_constructor_conditions : ∀ᶠ S : ℝ in atTop,
    1 ≤ S ∧ 1 ≤ Real.log S ∧ 2 ≤ ResidueLevels.scale S ∧
    S / (2 * Real.log S) ≤ (ResidueLevels.scale S : ℝ) ∧
    1 + 2 * Real.exp (S ^ (1 / 4 : ℝ) / r) ≤
      Real.exp (2 * S ^ (1 / 4 : ℝ)) := by
  have hpower : ∀ᶠ S : ℝ in atTop, (2 : ℝ) ≤ S ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    ResidueLevels.eventually_scale_bounds, hpower] with S hS hscale hpower
  exact ⟨hS, hscale.1, hscale.2.1, hscale.2.2.1,
    descent_coefficient_bound _ _ hpower (by linarith [r_ge_two])⟩




theorem eventually_raw_density_supply_of_residue_data :
    ∀ᶠ S : ℝ in atTop, ∀ C M : ℕ,
      Real.exp (4 * (DM + 2) * S) ≤ (C : ℝ) →
      Real.exp S < (M : ℝ) →
      (M : ℝ) ≤ Real.exp (DM * S) →
      2 ^ TerminalDepth.binaryExponent D₀ S ∣ M →
      GeometricDensity.ResidueData DM D₀ η c r S 2 C M →
      RawDensitySupply DM L c K r S C := by
  filter_upwards [eventually_constructor_conditions] with S hS
  intro C M hC hM hMupper hbinary H
  have hCpos : 0 < C := by
    exact_mod_cast (Real.exp_pos _).trans_le hC
  exact GeometricDensity.raw_density_supply_of_geometric_residues H
    DM_gt_one D₀_ge_one eta_pos eta_le_half hS.1 hS.2.1 hS.2.2.1
    hS.2.2.2.1 hCpos hM hMupper hbinary (by norm_num) hS.2.2.2.2

end Problem337.RawDensityParameters

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337



def residueIndices (α : Type*) [Fintype α] : Finset ℕ :=
  Finset.range (Fintype.card α)


def residueEntry {α β : Type*} [Fintype α] [Zero β] (f : α → β) (i : ℕ) : β :=
  if hi : i < Fintype.card α then f ((Fintype.equivFin α).symm ⟨i, hi⟩) else 0

@[simp] theorem residueIndices_card (α : Type*) [Fintype α] :
    (residueIndices α).card = Fintype.card α := by
  simp [residueIndices]

@[simp] theorem mem_residueIndices {α : Type*} [Fintype α] {i : ℕ} :
    i ∈ residueIndices α ↔ i < Fintype.card α := by
  simp [residueIndices]

@[simp] theorem residueEntry_equivFin {α β : Type*} [Fintype α] [Zero β]
    (f : α → β) (a : α) :
    residueEntry f (Fintype.equivFin α a).val = f a := by
  simp [residueEntry]


@[simp] theorem residueIndices_nonempty_iff (α : Type*) [Fintype α] :
    (residueIndices α).Nonempty ↔ Nonempty α := by
  rw [← Finset.card_pos, residueIndices_card, Fintype.card_pos_iff]


theorem forall_residueEntry_iff {α β : Type*} [Fintype α] [Zero β]
    (f : α → β) (P : β → Prop) :
    (∀ i ∈ residueIndices α, P (residueEntry f i)) ↔ ∀ a, P (f a) := by
  constructor
  · intro h a
    simpa using h (Fintype.equivFin α a).val (by simp)
  · intro h i hi
    have hi' : i < Fintype.card α := mem_residueIndices.mp hi
    simpa [residueEntry, hi'] using h ((Fintype.equivFin α).symm ⟨i, hi'⟩)


theorem sum_residueEntry {α β γ : Type*} [Fintype α] [Zero β]
    [AddCommMonoid γ] (f : α → β) (g : β → γ) :
    (∑ i ∈ residueIndices α, g (residueEntry f i)) = ∑ a, g (f a) := by
  rw [residueIndices, ← Fin.sum_univ_eq_sum_range]
  calc
    (∑ i : Fin (Fintype.card α), g (residueEntry f i.val)) =
        ∑ a : α, g (residueEntry f (Fintype.equivFin α a).val) :=
      (Equiv.sum_comp (Fintype.equivFin α) _).symm
    _ = ∑ a : α, g (f a) := by simp


theorem card_filter_residueEntry {α β : Type*} [Fintype α] [Zero β]
    (f : α → β) (P : β → Prop) [DecidablePred P] :
    ((residueIndices α).filter (fun i => P (residueEntry f i))).card =
      (Finset.univ.filter (fun a : α => P (f a))).card := by
  classical
  rw [Finset.card_filter, Finset.card_filter]
  exact sum_residueEntry f (fun x => if P x then 1 else 0)


theorem forall_residueEntry₂_iff {α β γ : Type*} [Fintype α] [Zero β] [Zero γ]
    (f : α → β) (g : α → γ) (P : β → γ → Prop) :
    (∀ i ∈ residueIndices α, P (residueEntry f i) (residueEntry g i)) ↔
      ∀ a, P (f a) (g a) := by
  constructor
  · intro h a
    simpa using h (Fintype.equivFin α a).val (by simp)
  · intro h i hi
    have hi' : i < Fintype.card α := mem_residueIndices.mp hi
    simpa [residueEntry, hi'] using h ((Fintype.equivFin α).symm ⟨i, hi'⟩)


@[simp] theorem residueEntry_apply {α β γ : Type*} [Fintype α] [Zero γ]
    (f : α → β → γ) (i : ℕ) (b : β) :
    residueEntry f i b = residueEntry (fun a => f a b) i := by
  unfold residueEntry
  split <;> rfl



theorem normalized_sum_residueEntry {α β : Type*} [Fintype α] [Zero β]
    (f : α → β) (phase : β → ℂ) :
    ((residueIndices α).card : ℂ)⁻¹ *
        (∑ i ∈ residueIndices α, phase (residueEntry f i)) =
      (Fintype.card α : ℂ)⁻¹ * ∑ a, phase (f a) := by
  rw [residueIndices_card, sum_residueEntry]

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


def truncatedDivisorCount (X : ℝ) (n : ℕ) : ℕ :=
  (n.divisors.filter (fun a : ℕ => (a : ℝ) ≤ X)).card


theorem divisor_gcd_pair_injective (d : ℕ) :
    Function.Injective (fun a : ℕ => (Nat.gcd a d, a / Nat.gcd a d)) := by
  intro a b hab
  have h := congrArg (fun p : ℕ × ℕ => p.1 * p.2) hab
  simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] using h


theorem divisor_div_gcd_dvd_quotient {a d n : ℕ} (ha : a ∣ n) (hd : d ∣ n) :
    a / Nat.gcd a d ∣ n / d := by
  apply (Nat.dvd_div_iff_mul_dvd hd).2
  have h := Nat.lcm_dvd ha hd
  rw [Nat.lcm_eq_mul_div, Nat.mul_comm a d,
    Nat.mul_div_assoc d (Nat.gcd_dvd_left a d)] at h
  exact h



theorem truncatedDivisorCount_factor_bound (X : ℝ) {d n : ℕ} (hd : d ∣ n) :
    truncatedDivisorCount X n ≤ d.divisors.card * truncatedDivisorCount X (n / d) := by
  by_cases hn : n = 0
  · simp [truncatedDivisorCount, hn]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hnpos
  have hquot : n / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hnpos hd) hdpos)
  unfold truncatedDivisorCount
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun a : ℕ => (Nat.gcd a d, a / Nat.gcd a d))
  · intro a ha
    obtain ⟨ha, haX⟩ := Finset.mem_filter.mp ha
    have hadvd : a ∣ n := (Nat.mem_divisors.mp ha).1
    apply Finset.mem_product.mpr
    constructor
    · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a d, Nat.ne_of_gt hdpos⟩
    · apply Finset.mem_filter.mpr
      constructor
      · exact Nat.mem_divisors.mpr ⟨divisor_div_gcd_dvd_quotient hadvd hd, hquot⟩
      · exact le_trans (by exact_mod_cast Nat.div_le_self a (Nat.gcd a d)) haX
  · exact (divisor_gcd_pair_injective d).injOn

end Problem337

end

end OAI





namespace OAI
noncomputable section
open scoped BigOperators
open Filter

namespace Problem337


theorem densityDivisorCount_eq_truncated (X : ℝ) (n : ℕ) :
    densityDivisorCount X n = (truncatedDivisorCount X n : ℝ) := rfl


def densityMomentParameter (DM : ℝ) : ℝ := 8 * (DM + 2) + DM + 1

theorem densityMomentParameter_ge_one {DM : ℝ} (hDM : 1 < DM) :
    1 ≤ densityMomentParameter DM := by
  unfold densityMomentParameter
  linarith


theorem residue_level_moment_window
    {DM S m η : ℝ} (hDM : 1 < DM) (hS : 0 ≤ S)
    (hm : 0 < m) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hmlo : S / (2 * Real.log S) ≤ m)
    {j : ℕ} (hj : j < ResidueLevels.depth ((DM + 2) * S) m η) :
    S / (2 * Real.log S) ≤
        Real.log (ResidueLevels.level ((DM + 2) * S) m η j) ∧
    Real.log (ResidueLevels.level ((DM + 2) * S) m η j) ≤
        densityMomentParameter DM * S ∧
    Real.sqrt (ResidueLevels.level ((DM + 2) * S) m η j) ≤
        ResidueLevels.level ((DM + 2) * S) m η (j + 1) ∧
    ResidueLevels.level ((DM + 2) * S) m η (j + 1) ≤
        ResidueLevels.level ((DM + 2) * S) m η j := by
  have hjlog := (ResidueLevels.before_depth_iff hm hη j).mp hj
  have hsub : 0 ≤ η * m * (j : ℝ) := by positivity
  have hDS : (DM + 2) * S ≤ densityMomentParameter DM * S := by
    apply mul_le_mul_of_nonneg_right _ hS
    unfold densityMomentParameter
    linarith
  refine ⟨?_, ?_, ResidueLevels.sqrt_level_le_next hm hη hηhalf hj, ?_⟩
  · simpa only [ResidueLevels.level, Real.log_exp] using hmlo.trans hjlog.le
  · simp only [ResidueLevels.level, Real.log_exp]
    linarith
  · exact (ResidueLevels.level_strictAnti hm hη (Nat.lt_succ_self j)).le



theorem residue_level_shift_bound
    {DM S m η : ℝ} (_hDM : 1 < DM) (hS : 0 ≤ S)
    {C M t : ℕ} (hCpos : 0 < C) (hMpos : 0 < M)
    (hC : (C : ℝ) ≤ Real.exp (8 * (DM + 2) * S))
    (hM : (M : ℝ) ≤ Real.exp (DM * S)) (ht : t ∣ M) (j : ℕ) :
    ((ResidueLevels.factor ((DM + 2) * S) m η S C j * t : ℕ) : ℝ) ≤
      Real.exp (densityMomentParameter DM * S) := by
  have htM : (t : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hMpos ht
  have hfactor : (ResidueLevels.factor ((DM + 2) * S) m η S C j : ℝ) ≤ C := by
    exact_mod_cast ResidueLevels.factor_le hCpos j
  calc
    _ ≤ (C : ℝ) * M := by
      push_cast
      exact mul_le_mul hfactor htM (Nat.cast_nonneg t) (Nat.cast_nonneg C)
    _ ≤ Real.exp (8 * (DM + 2) * S) * Real.exp (DM * S) :=
      mul_le_mul hC hM (Nat.cast_nonneg M) (Real.exp_pos _).le
    _ = Real.exp ((8 * (DM + 2) + DM) * S) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (densityMomentParameter DM * S) := by
      apply Real.exp_le_exp.mpr
      unfold densityMomentParameter
      nlinarith



theorem residue_level_moment_of_uniform
    {DM S m η r : ℝ} (hDM : 1 < DM) (hS : 0 ≤ S)
    (hm : 0 < m) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hmlo : S / (2 * Real.log S) ≤ m)
    (hmoment : ∀ (X Y : ℝ) (N : ℕ),
      S / (2 * Real.log S) ≤ Real.log X →
      Real.log X ≤ densityMomentParameter DM * S →
      Real.sqrt X ≤ Y → Y ≤ X →
      (N : ℝ) ≤ Real.exp (densityMomentParameter DM * S) →
      (∑ h ∈ Finset.Icc 1 ⌊Y⌋₊,
        (truncatedDivisorCount X (N + h) : ℝ) ^ r) ≤
          Y * Real.exp (S ^ (1 / 4 : ℝ)))
    {C M t : ℕ} (hCpos : 0 < C) (hMpos : 0 < M)
    (hC : (C : ℝ) ≤ Real.exp (8 * (DM + 2) * S))
    (hM : (M : ℝ) ≤ Real.exp (DM * S)) (ht : t ∣ M)
    {j : ℕ} (hj : j < ResidueLevels.depth ((DM + 2) * S) m η) :
    (∑ h ∈ Finset.Icc 1 ⌊ResidueLevels.level ((DM + 2) * S) m η (j + 1)⌋₊,
      densityDivisorCount (ResidueLevels.level ((DM + 2) * S) m η j)
        (ResidueLevels.factor ((DM + 2) * S) m η S C j * t + h) ^ r) ≤
      ResidueLevels.level ((DM + 2) * S) m η (j + 1) *
        Real.exp (S ^ (1 / 4 : ℝ)) := by
  obtain ⟨hlo, hhi, hsqrt, hnext⟩ :=
    residue_level_moment_window hDM hS hm hη hηhalf hmlo hj
  simpa only [densityDivisorCount_eq_truncated] using
    hmoment _ _ _ hlo hhi hsqrt hnext
      (residue_level_shift_bound hDM hS hCpos hMpos hC hM ht j)



theorem eventually_residue_level_moment_of_uniform
    (DM η r : ℝ) (hDM : 1 < DM) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hmoment : ∀ᶠ S : ℝ in atTop, ∀ (X Y : ℝ) (N : ℕ),
      S / (2 * Real.log S) ≤ Real.log X →
      Real.log X ≤ densityMomentParameter DM * S →
      Real.sqrt X ≤ Y → Y ≤ X →
      (N : ℝ) ≤ Real.exp (densityMomentParameter DM * S) →
      (∑ h ∈ Finset.Icc 1 ⌊Y⌋₊,
        (truncatedDivisorCount X (N + h) : ℝ) ^ r) ≤
          Y * Real.exp (S ^ (1 / 4 : ℝ))) :
    ∀ᶠ S : ℝ in atTop, ∀ C M : ℕ, 0 < C → 0 < M →
      (C : ℝ) ≤ Real.exp (8 * (DM + 2) * S) →
      (M : ℝ) ≤ Real.exp (DM * S) →
      ∀ j : ℕ, j < ResidueLevels.depth ((DM + 2) * S) (ResidueLevels.scale S) η →
      ∀ t : ℕ, t ∣ M →
      (∑ h ∈ Finset.Icc 1
          ⌊ResidueLevels.level ((DM + 2) * S) (ResidueLevels.scale S) η (j + 1)⌋₊,
        densityDivisorCount
          (ResidueLevels.level ((DM + 2) * S) (ResidueLevels.scale S) η j)
          (ResidueLevels.factor ((DM + 2) * S) (ResidueLevels.scale S) η S C j * t + h)
          ^ r) ≤
        ResidueLevels.level ((DM + 2) * S) (ResidueLevels.scale S) η (j + 1) *
          Real.exp (S ^ (1 / 4 : ℝ)) := by
  filter_upwards [hmoment, ResidueLevels.eventually_scale_bounds,
    eventually_ge_atTop (0 : ℝ)] with S hmoment hscale hS
  intro C M hCpos hMpos hC hM j hj t ht
  have hm : (0 : ℝ) < ResidueLevels.scale S := by
    exact_mod_cast (show 0 < ResidueLevels.scale S by omega)
  exact residue_level_moment_of_uniform hDM hS hm hη hηhalf hscale.2.2.1
    hmoment hCpos hMpos hC hM ht hj

end Problem337

end

end OAI



namespace OAI
namespace Problem337.DivisorMoment


def truncatedDivisors (X n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun a => a ≤ X)

@[simp] theorem mem_truncatedDivisors {X n a : ℕ} :
    a ∈ truncatedDivisors X n ↔ a ∣ n ∧ n ≠ 0 ∧ a ≤ X := by
  simp [truncatedDivisors, and_assoc]



theorem div_gcd_dvd_quotient {a d n : ℕ} (ha : a ∣ n) (hd : d ∣ n) :
    a / Nat.gcd a d ∣ n / d := by
  apply (Nat.dvd_div_iff_mul_dvd hd).2
  have hlcm : Nat.lcm a d = d * (a / Nat.gcd a d) := by
    rw [Nat.lcm_eq_mul_div, Nat.mul_comm a d,
      Nat.mul_div_assoc d (Nat.gcd_dvd_left a d)]
  rw [← hlcm]
  exact Nat.lcm_dvd ha hd


theorem gcd_split_injective (d : ℕ) :
    Function.Injective (fun a : ℕ => (Nat.gcd a d, a / Nat.gcd a d)) := by
  intro a b hab
  have h := congrArg (fun z : ℕ × ℕ => z.2 * z.1) hab
  simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left a d),
    Nat.div_mul_cancel (Nat.gcd_dvd_left b d)] using h



theorem truncated_card_le_mul {X n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    (truncatedDivisors X n).card ≤
      d.divisors.card * (truncatedDivisors X (n / d)).card := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hquotpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) hdpos
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun a : ℕ => (Nat.gcd a d, a / Nat.gcd a d))
  · intro a ha
    obtain ⟨han, _, haX⟩ := mem_truncatedDivisors.mp ha
    apply Finset.mem_product.mpr
    constructor
    · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a d, hdpos.ne'⟩
    · exact mem_truncatedDivisors.mpr
        ⟨div_gcd_dvd_quotient han hd, hquotpos.ne',
          (Nat.div_le_self a (Nat.gcd a d)).trans haX⟩
  · exact (gcd_split_injective d).injOn



theorem interval_multiples_card_le (N Y d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc N (N + Y)).filter (fun a => d ∣ a)).card ≤ Y / d + 1 := by
  have hcard : ((Finset.Ioc N (N + Y)).filter (fun a => d ∣ a)).card ≤
      (Finset.Ioc (N / d) ((N + Y) / d)).card := by
    apply Finset.card_le_card_of_injOn (fun a : ℕ => a / d)
    · intro a ha
      obtain ⟨haI, had⟩ := Finset.mem_filter.mp ha
      obtain ⟨hNa, haNY⟩ := Finset.mem_Ioc.mp haI
      apply Finset.mem_Ioc.mpr
      constructor
      · apply (Nat.div_lt_iff_lt_mul hd).mpr
        simpa only [Nat.div_mul_cancel had] using hNa
      · exact Nat.div_le_div_right haNY
    · intro a ha b hb hab
      have had := (Finset.mem_filter.mp ha).2
      have hbd := (Finset.mem_filter.mp hb).2
      have h := congrArg (fun q => q * d) hab
      simpa only [Nat.div_mul_cancel had, Nat.div_mul_cancel hbd] using h
  rw [Nat.card_Ioc, Nat.add_div hd] at hcard
  split_ifs at hcard
  · simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using hcard
  · have h : ((Finset.Ioc N (N + Y)).filter (fun a => d ∣ a)).card ≤ Y / d := by
      simpa only [Nat.add_zero, Nat.add_sub_cancel_left] using hcard
    exact h.trans (Nat.le_succ _)

theorem interval_multiples_card_le_real (N Y d : ℕ) (hd : 0 < d) :
    (((Finset.Ioc N (N + Y)).filter (fun a => d ∣ a)).card : ℝ) ≤
      (Y : ℝ) / d + 1 := by
  calc
    _ ≤ ((Y / d + 1 : ℕ) : ℝ) := by
      exact_mod_cast interval_multiples_card_le N Y d hd
    _ = ((Y / d : ℕ) : ℝ) + 1 := by norm_cast
    _ ≤ (Y : ℝ) / d + 1 := by
      have hcast : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / d := Nat.cast_div_le
      linarith

theorem interval_multiples_card_le_twice (N Y d : ℕ) (hd : 0 < d)
    (hdY : d ≤ Y) :
    (((Finset.Ioc N (N + Y)).filter (fun a => d ∣ a)).card : ℝ) ≤
      2 * (Y : ℝ) / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hratio : (1 : ℝ) ≤ (Y : ℝ) / d := by
    apply (le_div_iff₀ hdR).mpr
    simpa only [one_mul] using (show (d : ℝ) ≤ Y by exact_mod_cast hdY)
  calc
    _ ≤ (Y : ℝ) / d + 1 := interval_multiples_card_le_real N Y d hd
    _ ≤ 2 * ((Y : ℝ) / d) := by linarith
    _ = 2 * (Y : ℝ) / d := by ring



theorem interval_multiples_real_cutoff (N d : ℕ) (Y : ℝ) (hY : 0 ≤ Y)
    (hd : 0 < d) :
    (((Finset.Ioc N (N + ⌊Y⌋₊)).filter (fun a => d ∣ a)).card : ℝ) ≤
      Y / d + 1 := by
  calc
    _ ≤ (⌊Y⌋₊ : ℝ) / d + 1 := interval_multiples_card_le_real N ⌊Y⌋₊ d hd
    _ ≤ Y / d + 1 := by
      gcongr
      exact Nat.floor_le hY

theorem interval_multiples_real_cutoff_twice (N d : ℕ) (Y : ℝ) (hY : 0 ≤ Y)
    (hd : 0 < d) (hdY : (d : ℝ) ≤ Y) :
    (((Finset.Ioc N (N + ⌊Y⌋₊)).filter (fun a => d ∣ a)).card : ℝ) ≤
      2 * Y / d := by
  calc
    _ ≤ 2 * (⌊Y⌋₊ : ℝ) / d :=
      interval_multiples_card_le_twice N ⌊Y⌋₊ d hd (Nat.le_floor hdY)
    _ ≤ 2 * Y / d := by
      gcongr
      exact Nat.floor_le hY

end Problem337.DivisorMoment

end OAI



namespace OAI
open scoped BigOperators
namespace Problem337.DivisorMoment



theorem sum_le_assigned_divisor_majorant
    (N Y : ℕ) (A D : Finset ℕ) (pfx : ℕ → ℕ) (w a : ℕ → ℝ)
    (hA : A ⊆ Finset.Ioc N (N + Y))
    (hmap : ∀ n ∈ A, pfx n ∈ D)
    (hdvd : ∀ n ∈ A, pfx n ∣ n)
    (hweight : ∀ n ∈ A, w n ≤ a (pfx n))
    (ha : ∀ d ∈ D, 0 ≤ a d)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ Y) :
    (∑ n ∈ A, w n) ≤ 2 * (Y : ℝ) * ∑ d ∈ D, a d / d := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hmap w, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have hfiber : (A.filter (fun n => pfx n = d)) ⊆
      ((Finset.Ioc N (N + Y)).filter (fun n => d ∣ n)) := by
    intro n hn
    obtain ⟨hnA, hnd⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_filter.mpr
    refine ⟨hA hnA, ?_⟩
    simpa only [hnd] using hdvd n hnA
  have hcard : ((A.filter (fun n => pfx n = d)).card : ℝ) ≤
      2 * (Y : ℝ) / d := by
    calc
      _ ≤ (((Finset.Ioc N (N + Y)).filter (fun n => d ∣ n)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hfiber
      _ ≤ _ := interval_multiples_card_le_twice N Y d (hD d hd).1 (hD d hd).2
  calc
    (∑ n ∈ A with pfx n = d, w n) ≤
        ∑ _n ∈ A with pfx _n = d, a d := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hnA, hnd⟩ := Finset.mem_filter.mp hn
      simpa only [hnd] using hweight n hnA
    _ = ((A.filter (fun n => pfx n = d)).card : ℝ) * a d := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Y : ℝ) / d) * a d :=
      mul_le_mul_of_nonneg_right hcard (ha d hd)
    _ = 2 * (Y : ℝ) * (a d / d) := by ring



theorem sum_le_divisor_majorant
    (N Y : ℕ) (A D : Finset ℕ) (w a : ℕ → ℝ)
    (hA : A ⊆ Finset.Ioc N (N + Y))
    (hassign : ∀ n ∈ A, ∃ d ∈ D, d ∣ n ∧ w n ≤ a d)
    (ha : ∀ d ∈ D, 0 ≤ a d)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ Y) :
    (∑ n ∈ A, w n) ≤ 2 * (Y : ℝ) * ∑ d ∈ D, a d / d := by
  classical
  choose pfx hpD hpdvd hpw using fun n : A => hassign n n.property
  let p : ℕ → ℕ := fun n => if hn : n ∈ A then pfx ⟨n, hn⟩ else 0
  apply sum_le_assigned_divisor_majorant N Y A D p w a hA
  · intro n hn
    simpa only [p, dite_eq_left hn] using hpD ⟨n, hn⟩
  · intro n hn
    simpa only [p, dite_eq_left hn] using hpdvd ⟨n, hn⟩
  · intro n hn
    simpa only [p, dite_eq_left hn] using hpw ⟨n, hn⟩
  · exact ha
  · exact hD



theorem sum_le_divisor_majorant_real_cutoff
    (N : ℕ) (Y : ℝ) (A D : Finset ℕ) (w a : ℕ → ℝ) (hY : 0 ≤ Y)
    (hA : A ⊆ Finset.Ioc N (N + ⌊Y⌋₊))
    (hassign : ∀ n ∈ A, ∃ d ∈ D, d ∣ n ∧ w n ≤ a d)
    (ha : ∀ d ∈ D, 0 ≤ a d)
    (hD : ∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ Y) :
    (∑ n ∈ A, w n) ≤ 2 * Y * ∑ d ∈ D, a d / d := by
  have hbound := sum_le_divisor_majorant N ⌊Y⌋₊ A D w a hA hassign ha
    (fun d hd => ⟨(hD d hd).1, Nat.le_floor (hD d hd).2⟩)
  apply hbound.trans
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_left (Nat.floor_le hY) (by norm_num)
  · exact Finset.sum_nonneg (fun d hd => div_nonneg (ha d hd) (Nat.cast_nonneg d))

end Problem337.DivisorMoment

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337.DivisorMoment


theorem shifted_power_sum_le (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑ j ∈ Finset.range n, ((j : ℝ) + 2) ^ (α - 1)) ≤
      (((n : ℝ) + 1) ^ α - 1) / α := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ (α - 1))
      (Set.Icc 1 (1 + (n : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have hsum := hanti.sum_le_integral
  have hi : (∫ x in (1 : ℝ)..1 + (n : ℝ), x ^ (α - 1)) =
      (((n : ℝ) + 1) ^ α - 1) / α := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1))]
    simp only [sub_add_cancel, Real.one_rpow, add_comm 1 (n : ℝ)]
  rw [hi] at hsum
  simpa only [Nat.cast_add, Nat.cast_one, show ∀ j : ℕ,
    (1 : ℝ) + ((j : ℝ) + 1) = (j : ℝ) + 2 by intro j; ring] using hsum


theorem shifted_power_sum_le_div (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑ j ∈ Finset.range n, ((j : ℝ) + 2) ^ (α - 1)) ≤
      ((n : ℝ) + 1) ^ α / α := by
  refine (shifted_power_sum_le n hα0 hα1).trans ?_
  exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hα0.le


theorem finite_power_sum_le (T : ℕ) (s : Finset ℕ)
    (hs : ∀ a ∈ s, 2 ≤ a ∧ a ≤ T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑ a ∈ s, (a : ℝ) ^ (α - 1)) ≤ ((T : ℝ) + 1) ^ α / α := by
  have hsub : s ⊆ Finset.Ico 2 (T + 2) := by
    intro a ha
    obtain ⟨ha2, haT⟩ := hs a ha
    exact Finset.mem_Ico.mpr ⟨ha2, by omega⟩
  calc
    (∑ a ∈ s, (a : ℝ) ^ (α - 1)) ≤
        ∑ a ∈ Finset.Ico 2 (T + 2), (a : ℝ) ^ (α - 1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro a _ _
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ = ∑ j ∈ Finset.range T, ((j : ℝ) + 2) ^ (α - 1) := by
      simpa only [zero_add, Nat.Ico_zero_eq_range, Nat.cast_add, Nat.cast_ofNat, add_comm (2 : ℝ)] using
        (Finset.sum_Ico_add (fun a : ℕ => (a : ℝ) ^ (α - 1)) 0 T 2).symm
    _ ≤ ((T : ℝ) + 1) ^ α / α := shifted_power_sum_le_div T hα0 hα1


theorem log_inv_one_sub_le {x ρ : ℝ} (hx0 : 0 ≤ x) (hxρ : x ≤ ρ) (hρ : ρ < 1) :
    Real.log ((1 - x)⁻¹) ≤ x / (1 - ρ) := by
  have hx : 0 < 1 - x := by linarith
  have hρpos : 0 < 1 - ρ := by linarith
  calc
    Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    _ = x / (1 - x) := by field_simp; ring
    _ ≤ x / (1 - ρ) := div_le_div_of_nonneg_left hx0 hρpos (by linarith)


theorem log_geometric_product_le (T : ℕ) (s : Finset ℕ)
    (hs : ∀ a ∈ s, 2 ≤ a ∧ a ≤ T)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.log (∏ a ∈ s, (1 - (a : ℝ) ^ (α - 1))⁻¹) ≤
      ((T : ℝ) + 1) ^ α / (α * (1 - (2 : ℝ) ^ (α - 1))) := by
  let ρ : ℝ := (2 : ℝ) ^ (α - 1)
  have hρ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hρpos : 0 < 1 - ρ := by linarith
  have hx (a : ℕ) (ha : a ∈ s) : 0 ≤ (a : ℝ) ^ (α - 1) ∧
      (a : ℝ) ^ (α - 1) ≤ ρ := by
    refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast (hs a ha).1)
      (by linarith)
  have hfac (a : ℕ) (ha : a ∈ s) : 0 < (1 - (a : ℝ) ^ (α - 1))⁻¹ := by
    apply inv_pos.mpr
    have := (hx a ha).2
    linarith
  rw [Real.log_prod (fun a ha => (hfac a ha).ne')]
  calc
    (∑ a ∈ s, Real.log ((1 - (a : ℝ) ^ (α - 1))⁻¹)) ≤
        ∑ a ∈ s, (a : ℝ) ^ (α - 1) / (1 - ρ) := by
      apply Finset.sum_le_sum
      intro a ha
      exact log_inv_one_sub_le (hx a ha).1 (hx a ha).2 hρ
    _ = (∑ a ∈ s, (a : ℝ) ^ (α - 1)) / (1 - ρ) := by rw [Finset.sum_div]
    _ ≤ (((T : ℝ) + 1) ^ α / α) / (1 - ρ) :=
      div_le_div_of_nonneg_right (finite_power_sum_le T s hs hα0 hα1.le) hρpos.le
    _ = _ := by dsimp [ρ]; rw [div_div]


theorem log_geometric_product_le_real {U : ℝ} (hU : 1 ≤ U) (s : Finset ℕ)
    (hs : ∀ a ∈ s, 2 ≤ a ∧ (a : ℝ) ≤ U)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.log (∏ a ∈ s, (1 - (a : ℝ) ^ (α - 1))⁻¹) ≤
      ((2 : ℝ) ^ α / (α * (1 - (2 : ℝ) ^ (α - 1)))) * U ^ α := by
  have hU0 : 0 ≤ U := by linarith
  have hρ : (2 : ℝ) ^ (α - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 0 < α * (1 - (2 : ℝ) ^ (α - 1)) := by positivity
  have hnat : ∀ a ∈ s, 2 ≤ a ∧ a ≤ ⌊U⌋₊ := by
    intro a ha
    exact ⟨(hs a ha).1, Nat.le_floor (hs a ha).2⟩
  refine (log_geometric_product_le ⌊U⌋₊ s hnat hα0 hα1).trans ?_
  have hfloor : (⌊U⌋₊ : ℝ) + 1 ≤ 2 * U := by
    have := Nat.floor_le hU0
    linarith
  have hp : ((⌊U⌋₊ : ℝ) + 1) ^ α ≤ (2 * U) ^ α :=
    Real.rpow_le_rpow (by positivity) hfloor hα0.le
  calc
    ((⌊U⌋₊ : ℝ) + 1) ^ α / (α * (1 - (2 : ℝ) ^ (α - 1))) ≤
        (2 * U) ^ α / (α * (1 - (2 : ℝ) ^ (α - 1))) :=
      div_le_div_of_nonneg_right hp hden.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) hU0]; ring



theorem small_prime_rankin_product_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℝ), 1 ≤ S → ∀ s : Finset ℕ,
      (∀ p ∈ s, 2 ≤ p ∧ (p : ℝ) ≤ S ^ (4 : ℕ)) →
      Real.log (∏ p ∈ s, (1 - (p : ℝ) ^ (-(9 / 10 : ℝ)))⁻¹) ≤
        C * S ^ (2 / 5 : ℝ) := by
  let C : ℝ := (2 : ℝ) ^ (1 / 10 : ℝ) /
    ((1 / 10 : ℝ) * (1 - (2 : ℝ) ^ (-(9 / 10 : ℝ))))
  have hρ : (2 : ℝ) ^ (-(9 / 10 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro S hS s hs
  have hS0 : 0 ≤ S := by linarith
  have hU : 1 ≤ S ^ (4 : ℕ) := one_le_pow₀ hS
  have h := log_geometric_product_le_real hU s hs
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1)
  norm_num only [show (1 / 10 : ℝ) - 1 = -(9 / 10 : ℝ) by norm_num] at h
  change _ ≤ C * (S ^ (4 : ℕ)) ^ (1 / 10 : ℝ) at h
  have heq : (S ^ (4 : ℕ)) ^ (1 / 10 : ℝ) = S ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS0]
    norm_num
  simpa only [heq] using h

end Problem337.DivisorMoment

end

end OAI



namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337



theorem smooth_sum_le_euler_product
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hmul : ∀ {m n}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖f (p ^ j)‖))
    (N : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n ∈ N.smoothNumbers) :
    (∑ n ∈ s, f n) ≤ ∏ p ∈ N.primesBelow, ∑' j : ℕ, f (p ^ j) := by
  classical
  obtain ⟨_, hprod⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf1 hmul hsum N
  calc
    (∑ n ∈ s, f n) = ∑ n ∈ s.subtype (fun n => n ∈ N.smoothNumbers), f n :=
      (Finset.sum_subtype_of_mem f hs).symm
    _ ≤ ∑' n : N.smoothNumbers, f n :=
      hprod.summable.sum_le_tsum _ (fun n _ => hf n)
    _ = ∏ p ∈ N.primesBelow, ∑' j : ℕ, f (p ^ j) := hprod.tsum_eq


theorem rankin_weight_bound {V β : ℝ} {n : ℕ}
    (hβ : 0 ≤ β) (hn : Real.exp V ≤ (n : ℝ)) :
    1 ≤ Real.exp (-β * V) * (n : ℝ) ^ β := by
  have hpow := Real.rpow_le_rpow (le_of_lt (Real.exp_pos V)) hn hβ
  rw [← Real.exp_mul] at hpow
  have h := mul_le_mul_of_nonneg_left hpow (le_of_lt (Real.exp_pos (-β * V)))
  have hid : Real.exp (-β * V) * Real.exp (V * β) = 1 := by
    rw [← Real.exp_add]
    have : -β * V + V * β = 0 := by ring
    rw [this, Real.exp_zero]
  rwa [hid] at h



theorem smooth_rankin_bound
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hmul : ∀ {m n}, Nat.Coprime m n → f (m * n) = f m * f n)
    {V β : ℝ} (hβ : 0 ≤ β)
    (hsum : ∀ {p : ℕ}, p.Prime →
      Summable (fun j : ℕ => ‖f (p ^ j) * ((p ^ j : ℕ) : ℝ) ^ β‖))
    (N : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n ∈ N.smoothNumbers)
    (hlarge : ∀ n ∈ s, Real.exp V ≤ (n : ℝ)) :
    (∑ n ∈ s, f n) ≤ Real.exp (-β * V) *
      (∏ p ∈ N.primesBelow, ∑' j : ℕ, f (p ^ j) * ((p ^ j : ℕ) : ℝ) ^ β) := by
  have hg : ∀ n : ℕ, 0 ≤ f n * (n : ℝ) ^ β := by
    intro n
    exact mul_nonneg (hf n) (Real.rpow_nonneg (Nat.cast_nonneg n) β)
  have hg1 : f 1 * (1 : ℝ) ^ β = 1 := by simp [hf1]
  have hgmul : ∀ {m n : ℕ}, Nat.Coprime m n →
      f (m * n) * ((m * n : ℕ) : ℝ) ^ β =
        (f m * (m : ℝ) ^ β) * (f n * (n : ℝ) ^ β) := by
    intro m n hmn
    rw [hmul hmn, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  have heuler := smooth_sum_le_euler_product (fun n => f n * (n : ℝ) ^ β)
    hg (by simpa using hg1) hgmul hsum N s hs
  calc
    (∑ n ∈ s, f n) ≤ ∑ n ∈ s, Real.exp (-β * V) * (f n * (n : ℝ) ^ β) := by
      apply Finset.sum_le_sum
      intro n hn
      have h := mul_le_mul_of_nonneg_left (rankin_weight_bound hβ (hlarge n hn)) (hf n)
      nlinarith
    _ = Real.exp (-β * V) * ∑ n ∈ s, f n * (n : ℝ) ^ β := by rw [Finset.mul_sum]
    _ ≤ Real.exp (-β * V) *
        (∏ p ∈ N.primesBelow, ∑' j : ℕ, f (p ^ j) * ((p ^ j : ℕ) : ℝ) ^ β) :=
      mul_le_mul_of_nonneg_left heuler (le_of_lt (Real.exp_pos _))


def divisorHarmonicWeight (r n : ℕ) : ℝ :=
  (n.divisors.card : ℝ) ^ r / (n : ℝ)

theorem divisorHarmonicWeight_nonneg (r n : ℕ) : 0 ≤ divisorHarmonicWeight r n := by
  unfold divisorHarmonicWeight
  positivity

theorem divisorHarmonicWeight_one (r : ℕ) : divisorHarmonicWeight r 1 = 1 := by
  simp [divisorHarmonicWeight]

theorem divisorHarmonicWeight_mul (r : ℕ) {m n : ℕ} (h : m.Coprime n) :
    divisorHarmonicWeight r (m * n) = divisorHarmonicWeight r m * divisorHarmonicWeight r n := by
  simp only [divisorHarmonicWeight, h.card_divisors_mul, Nat.cast_mul, mul_pow]
  ring

theorem divisorHarmonicWeight_prime_power (r : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ)
    (β : ℝ) :
    divisorHarmonicWeight r (p ^ j) * ((p ^ j : ℕ) : ℝ) ^ β =
      ((j + 1 : ℕ) : ℝ) ^ r * ((p : ℝ) ^ (β - 1)) ^ j := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpow : (0 : ℝ) < (p : ℝ) ^ j := pow_pos hpR j
  simp only [divisorHarmonicWeight, Nat.divisors_prime_pow hp, Finset.card_map,
    Finset.card_range, Nat.cast_pow]
  rw [Real.rpow_pow_comm (le_of_lt hpR), Real.rpow_sub_one (ne_of_gt hpow)]
  ring

theorem summable_successor_pow_geometric (r : ℕ) {q : ℝ} (hq : 0 < q) (hqone : q < 1) :
    Summable (fun j : ℕ => ‖((j + 1 : ℕ) : ℝ) ^ r * q ^ j‖) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq] using hqone
  have h := (summable_norm_pow_mul_geometric_of_norm_lt_one r hnorm).comp_injective
    Nat.succ_injective
  have h' := h.mul_right q⁻¹
  apply h'.congr
  intro j
  change ‖((j + 1 : ℕ) : ℝ) ^ r * q ^ (j + 1)‖ * q⁻¹ =
    ‖((j + 1 : ℕ) : ℝ) ^ r * q ^ j‖
  rw [pow_succ, ← mul_assoc, norm_mul, Real.norm_eq_abs q, abs_of_pos hq]
  field_simp

theorem divisorHarmonicWeight_local_summable (r : ℕ) {β : ℝ} (hβ : β < 1)
    {p : ℕ} (hp : p.Prime) :
    Summable (fun j : ℕ => ‖divisorHarmonicWeight r (p ^ j) * ((p ^ j : ℕ) : ℝ) ^ β‖) := by
  simp_rw [divisorHarmonicWeight_prime_power r hp]
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact summable_successor_pow_geometric r (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_lt_one_of_one_lt_of_neg hpR (by linarith))


theorem divisor_smooth_rankin_bound (r : ℕ) {V β : ℝ} (hβ : 0 ≤ β) (hβone : β < 1)
    (N : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n ∈ N.smoothNumbers)
    (hlarge : ∀ n ∈ s, Real.exp V ≤ (n : ℝ)) :
    (∑ n ∈ s, (n.divisors.card : ℝ) ^ r / (n : ℝ)) ≤ Real.exp (-β * V) *
      (∏ p ∈ N.primesBelow, ∑' j : ℕ,
        ((j + 1 : ℕ) : ℝ) ^ r * ((p : ℝ) ^ (β - 1)) ^ j) := by
  have h := smooth_rankin_bound (divisorHarmonicWeight r) (divisorHarmonicWeight_nonneg r)
    (divisorHarmonicWeight_one r) (divisorHarmonicWeight_mul r) hβ
    (divisorHarmonicWeight_local_summable r hβone) N s hs hlarge
  change (∑ n ∈ s, divisorHarmonicWeight r n) ≤ _
  apply h.trans_eq
  apply congrArg (fun x : ℝ => Real.exp (-β * V) * x)
  apply Finset.prod_congr rfl
  intro p hp
  apply tsum_congr
  intro j
  exact divisorHarmonicWeight_prime_power r (Nat.prime_of_mem_primesBelow hp) j β


theorem divisor_harmonic_sum_le_euler_product (r N : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ∈ N.smoothNumbers) :
    (∑ n ∈ s, (n.divisors.card : ℝ) ^ r / (n : ℝ)) ≤
      ∏ p ∈ N.primesBelow, ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ r * ((p : ℝ)⁻¹) ^ j := by
  have hlarge : ∀ n ∈ s, Real.exp (0 : ℝ) ≤ (n : ℝ) := by
    intro n hn
    rw [Real.exp_zero]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_mem_smoothNumbers (hs n hn))
  simpa [Real.rpow_neg_one] using divisor_smooth_rankin_bound r (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 1)
    N s hs hlarge


def divisorEulerFactor (r p : ℕ) (β : ℝ) : ℝ :=
  ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ r * ((p : ℝ) ^ (β - 1)) ^ j

theorem divisorEulerFactor_one_le (r : ℕ) {p : ℕ} (hp : p.Prime) {β : ℝ}
    (hβ : β < 1) : 1 ≤ divisorEulerFactor r p β := by
  have hs := divisorHarmonicWeight_local_summable r hβ hp
  simp_rw [divisorHarmonicWeight_prime_power r hp] at hs
  have h := hs.of_norm.sum_le_tsum {0} (by
    intro j _
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity)
  simpa [divisorEulerFactor] using h




theorem divisor_smooth_rankin_log_bound (r : ℕ) {V β C : ℝ}
    (hβ : 0 ≤ β) (hβone : β < 1) (N : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ∈ N.smoothNumbers)
    (hlarge : ∀ n ∈ s, Real.exp V ≤ (n : ℝ))
    (hlocal : ∀ p ∈ N.primesBelow,
      Real.log (divisorEulerFactor r p β) ≤ C * (p : ℝ) ^ (β - 1)) :
    (∑ n ∈ s, (n.divisors.card : ℝ) ^ r / (n : ℝ)) ≤
      Real.exp (-β * V + C * ∑ p ∈ N.primesBelow, (p : ℝ) ^ (β - 1)) := by
  have hpos : ∀ p ∈ N.primesBelow, 0 < divisorEulerFactor r p β := by
    intro p hp
    have := divisorEulerFactor_one_le r (Nat.prime_of_mem_primesBelow hp) hβone
    linarith
  have hprodpos : 0 < ∏ p ∈ N.primesBelow, divisorEulerFactor r p β := Finset.prod_pos hpos
  have hlog : Real.log (∏ p ∈ N.primesBelow, divisorEulerFactor r p β) ≤
      C * ∑ p ∈ N.primesBelow, (p : ℝ) ^ (β - 1) := by
    rw [Real.log_prod (fun p hp => ne_of_gt (hpos p hp)), Finset.mul_sum]
    exact Finset.sum_le_sum hlocal
  have hprod := (Real.log_le_iff_le_exp hprodpos).mp hlog
  have hrank := divisor_smooth_rankin_bound r hβ hβone N s hs hlarge
  change (∑ n ∈ s, (n.divisors.card : ℝ) ^ r / (n : ℝ)) ≤
    Real.exp (-β * V) * ∏ p ∈ N.primesBelow, divisorEulerFactor r p β at hrank
  calc
    (∑ n ∈ s, (n.divisors.card : ℝ) ^ r / (n : ℝ)) ≤
        Real.exp (-β * V) * ∏ p ∈ N.primesBelow, divisorEulerFactor r p β := hrank
    _ ≤ Real.exp (-β * V) *
        Real.exp (C * ∑ p ∈ N.primesBelow, (p : ℝ) ^ (β - 1)) :=
      mul_le_mul_of_nonneg_left hprod (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-β * V + C * ∑ p ∈ N.primesBelow, (p : ℝ) ^ (β - 1)) :=
      (Real.exp_add _ _).symm

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337.DivisorMoment



theorem small_prime_smooth_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (S v : ℝ), 1 ≤ S → ∀ (N : ℕ),
      (N : ℝ) ≤ S ^ (4 : ℕ) + 1 → ∀ s : Finset ℕ,
      (∀ n ∈ s, n ∈ N.smoothNumbers) →
      (∀ n ∈ s, Real.exp (v / 5) ≤ (n : ℝ)) →
      (∑ n ∈ s, (1 : ℝ) / n) ≤ Real.exp (-v / 50 + C * S ^ (2 / 5 : ℝ)) := by
  obtain ⟨C, hC, hprodlog⟩ := small_prime_rankin_product_log_bound
  refine ⟨C, hC, ?_⟩
  intro S v hS N hN s hs hlarge
  have hprimes : ∀ p ∈ N.primesBelow, 2 ≤ p ∧ (p : ℝ) ≤ S ^ (4 : ℕ) := by
    intro p hp
    refine ⟨(Nat.prime_of_mem_primesBelow hp).two_le, ?_⟩
    have hpN := Nat.lt_of_mem_primesBelow hp
    have hpR : (p : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hpN
    linarith
  have hrpow (p : ℕ) (hp : p ∈ N.primesBelow) :
      0 ≤ (p : ℝ) ^ (-(9 / 10 : ℝ)) ∧ (p : ℝ) ^ (-(9 / 10 : ℝ)) < 1 := by
    refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  have hprodpos : 0 < ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-(9 / 10 : ℝ)))⁻¹ := by
    apply Finset.prod_pos
    intro p hp
    exact inv_pos.mpr (sub_pos.mpr (hrpow p hp).2)
  have hprod : (∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-(9 / 10 : ℝ)))⁻¹) ≤
      Real.exp (C * S ^ (2 / 5 : ℝ)) :=
    (Real.log_le_iff_le_exp hprodpos).mp (hprodlog S hS N.primesBelow hprimes)
  have heuler : (∏ p ∈ N.primesBelow, ∑' j : ℕ,
      ((j + 1 : ℕ) : ℝ) ^ (0 : ℕ) * ((p : ℝ) ^ ((1 / 10 : ℝ) - 1)) ^ j) =
      ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-(9 / 10 : ℝ)))⁻¹ := by
    apply Finset.prod_congr rfl
    intro p hp
    norm_num only [pow_zero, one_mul, show (1 / 10 : ℝ) - 1 = -(9 / 10 : ℝ) by norm_num]
    exact tsum_geometric_of_lt_one (hrpow p hp).1 (hrpow p hp).2
  have htail := Problem337.divisor_smooth_rankin_bound 0
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1)
    N s hs hlarge
  simp only [pow_zero] at htail heuler
  rw [heuler] at htail
  calc
    (∑ n ∈ s, (1 : ℝ) / n) ≤ Real.exp (-(1 / 10 : ℝ) * (v / 5)) *
        ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-(9 / 10 : ℝ)))⁻¹ := htail
    _ ≤ Real.exp (-(1 / 10 : ℝ) * (v / 5)) * Real.exp (C * S ^ (2 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (-v / 50 + C * S ^ (2 / 5 : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring


theorem small_prime_factor_tail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (S v : ℝ), 1 ≤ S → ∀ s : Finset ℕ,
      (∀ n ∈ s, ∀ p ∈ n.primeFactorsList, (p : ℝ) < S ^ (4 : ℕ)) →
      (∀ n ∈ s, Real.exp (v / 5) ≤ (n : ℝ)) →
      (∑ n ∈ s, (1 : ℝ) / n) ≤ Real.exp (-v / 50 + C * S ^ (2 / 5 : ℝ)) := by
  obtain ⟨C, hC, htail⟩ := small_prime_smooth_tail_bound
  refine ⟨C, hC, ?_⟩
  intro S v hS s hprime hlarge
  apply htail S v hS ⌈S ^ (4 : ℕ)⌉₊
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ S ^ (4 : ℕ))).le s
  · intro n hn
    apply Nat.mem_smoothNumbers.mpr
    refine ⟨?_, ?_⟩
    · have hnpos : 0 < (n : ℝ) := (Real.exp_pos _).trans_le (hlarge n hn)
      exact_mod_cast hnpos.ne'
    · intro p hp
      exact Nat.lt_ceil.mpr (hprime n hn p hp)
  · exact hlarge

end Problem337.DivisorMoment

end

end OAI




namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337.DivisorMoment



theorem divisor_class_sum_le_exp
    (N : ℕ) (Y R T : ℝ) (A D : Finset ℕ) (w : ℕ → ℝ)
    (hY : 0 ≤ Y) (hA : A ⊆ Finset.Ioc N (N + ⌊Y⌋₊))
    (hassign : ∀ n ∈ A, ∃ d ∈ D, d ∣ n)
    (hweight : ∀ n ∈ A, w n ≤ Real.exp R)
    (hD : ∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ Y)
    (htail : (∑ d ∈ D, 1 / (d : ℝ)) ≤ Real.exp T) :
    (∑ n ∈ A, w n) ≤ 2 * Y * Real.exp (T + R) := by
  have hbound := sum_le_divisor_majorant_real_cutoff N Y A D w
    (fun _ => Real.exp R) hY hA
    (fun n hn => by
      obtain ⟨d, hd, hdvd⟩ := hassign n hn
      exact ⟨d, hd, hdvd, hweight n hn⟩)
    (fun _ _ => (Real.exp_pos R).le) hD
  have hsum : (∑ d ∈ D, Real.exp R / (d : ℝ)) =
      Real.exp R * ∑ d ∈ D, 1 / (d : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hsum] at hbound
  calc
    (∑ n ∈ A, w n) ≤ 2 * Y * (Real.exp R * ∑ d ∈ D, 1 / (d : ℝ)) := hbound
    _ ≤ 2 * Y * (Real.exp R * Real.exp T) := by
      gcongr
    _ = 2 * Y * Real.exp (T + R) := by
      rw [← Real.exp_add, add_comm R T]



theorem shifted_divisor_class_sum_le_exp
    (N : ℕ) (Y R T : ℝ) (A D : Finset ℕ) (w : ℕ → ℝ)
    (hY : 0 ≤ Y) (hA : A ⊆ Finset.Icc 1 ⌊Y⌋₊)
    (hassign : ∀ h ∈ A, ∃ d ∈ D, d ∣ N + h)
    (hweight : ∀ h ∈ A, w (N + h) ≤ Real.exp R)
    (hD : ∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ Y)
    (htail : (∑ d ∈ D, 1 / (d : ℝ)) ≤ Real.exp T) :
    (∑ h ∈ A, w (N + h)) ≤ 2 * Y * Real.exp (T + R) := by
  classical
  let B := A.image (fun h => N + h)
  have hB : B ⊆ Finset.Ioc N (N + ⌊Y⌋₊) := by
    intro n hn
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hh1, hhY⟩ := Finset.mem_Icc.mp (hA hh)
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hsum : (∑ n ∈ B, w n) = ∑ h ∈ A, w (N + h) := by
    apply Finset.sum_image
    intro a _ b _ hab
    exact Nat.add_left_cancel hab
  rw [← hsum]
  apply divisor_class_sum_le_exp N Y R T B D w hY hB
  · intro n hn
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hn
    exact hassign h hh
  · intro n hn
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hn
    exact hweight h hh
  · exact hD
  · exact htail





theorem small_prime_class_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (S v R Y : ℝ), 1 ≤ S → 0 ≤ Y →
      ∀ (N P : ℕ), (P : ℝ) ≤ S ^ (4 : ℕ) + 1 →
      ∀ (A : Finset ℕ) (w : ℕ → ℝ),
      A ⊆ Finset.Ioc N (N + ⌊Y⌋₊) →
      (∀ n ∈ A, w n ≤ Real.exp R) →
      (∀ n ∈ A, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Y ∧ d ∣ n ∧
        d ∈ P.smoothNumbers ∧ Real.exp (v / 5) ≤ (d : ℝ)) →
      (∑ n ∈ A, w n) ≤
        2 * Y * Real.exp (-v / 50 + C * S ^ (2 / 5 : ℝ) + R) := by
  classical
  obtain ⟨C, hC, htail⟩ := small_prime_smooth_tail_bound
  refine ⟨C, hC, ?_⟩
  intro S v R Y hS hY N P hP A w hA hw hpfx
  let D : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter
    (fun d => d ∈ P.smoothNumbers ∧ Real.exp (v / 5) ≤ (d : ℝ))
  have hD (d : ℕ) (hd : d ∈ D) : 0 < d ∧ (d : ℝ) ≤ Y := by
    have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    exact ⟨hdI.1, (by exact_mod_cast hdI.2 : (d : ℝ) ≤ ⌊Y⌋₊).trans
      (Nat.floor_le hY)⟩
  apply divisor_class_sum_le_exp N Y R (-v / 50 + C * S ^ (2 / 5 : ℝ))
    A D w hY hA
  · intro n hn
    obtain ⟨d, hd0, hdY, hdvd, hds, hdlarge⟩ := hpfx n hn
    refine ⟨d, Finset.mem_filter.mpr ⟨?_, hds, hdlarge⟩, hdvd⟩
    exact Finset.mem_Icc.mpr ⟨hd0, Nat.le_floor hdY⟩
  · exact hw
  · exact hD
  · exact htail S v hS P hP D
      (fun d hd => (Finset.mem_filter.mp hd).2.1)
      (fun d hd => (Finset.mem_filter.mp hd).2.2)



theorem small_prime_class_shifted_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (S v R Y : ℝ), 1 ≤ S → 0 ≤ Y →
      ∀ (N P : ℕ), (P : ℝ) ≤ S ^ (4 : ℕ) + 1 →
      ∀ (A : Finset ℕ) (w : ℕ → ℝ), A ⊆ Finset.Icc 1 ⌊Y⌋₊ →
      (∀ h ∈ A, w (N + h) ≤ Real.exp R) →
      (∀ h ∈ A, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Y ∧ d ∣ N + h ∧
        d ∈ P.smoothNumbers ∧ Real.exp (v / 5) ≤ (d : ℝ)) →
      (∑ h ∈ A, w (N + h)) ≤
        2 * Y * Real.exp (-v / 50 + C * S ^ (2 / 5 : ℝ) + R) := by
  classical
  obtain ⟨C, hC, htail⟩ := small_prime_smooth_tail_bound
  refine ⟨C, hC, ?_⟩
  intro S v R Y hS hY N P hP A w hA hw hpfx
  let D : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter
    (fun d => d ∈ P.smoothNumbers ∧ Real.exp (v / 5) ≤ (d : ℝ))
  have hD (d : ℕ) (hd : d ∈ D) : 0 < d ∧ (d : ℝ) ≤ Y := by
    have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    exact ⟨hdI.1, (by exact_mod_cast hdI.2 : (d : ℝ) ≤ ⌊Y⌋₊).trans
      (Nat.floor_le hY)⟩
  apply shifted_divisor_class_sum_le_exp N Y R (-v / 50 + C * S ^ (2 / 5 : ℝ))
    A D w hY hA
  · intro n hn
    obtain ⟨d, hd0, hdY, hdvd, hds, hdlarge⟩ := hpfx n hn
    refine ⟨d, Finset.mem_filter.mpr ⟨?_, hds, hdlarge⟩, hdvd⟩
    exact Finset.mem_Icc.mpr ⟨hd0, Nat.le_floor hdY⟩
  · exact hw
  · exact hD
  · exact htail S v hS P hP D
      (fun d hd => (Finset.mem_filter.mp hd).2.1)
      (fun d hd => (Finset.mem_filter.mp hd).2.2)

end Problem337.DivisorMoment

end

end OAI



namespace OAI
noncomputable section
open Filter Topology

namespace Problem337.PrimePrefixSize


lemma log_prefix_lower {d p Y v : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hY : 0 < Y)
    (hYlog : v / 2 ≤ Real.log Y)
    (hcross : Real.sqrt Y < d * p)
    (hplog : Real.log p < v ^ (15 / 16 : ℝ))
    (hsmall : v ^ (15 / 16 : ℝ) ≤ v / 20) :
    v / 5 < Real.log d := by
  have hc := Real.log_lt_log (Real.sqrt_pos.2 hY) hcross
  rw [Real.log_sqrt hY.le, Real.log_mul hd.ne' hp.ne'] at hc
  linarith

lemma exp_prefix_lower {d p Y v : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hY : 0 < Y)
    (hYlog : v / 2 ≤ Real.log Y)
    (hcross : Real.sqrt Y < d * p)
    (hplog : Real.log p < v ^ (15 / 16 : ℝ))
    (hsmall : v ^ (15 / 16 : ℝ) ≤ v / 20) :
    Real.exp (v / 5) < d := by
  calc
    Real.exp (v / 5) < Real.exp (Real.log d) := Real.exp_lt_exp.mpr
      (log_prefix_lower hd hp hY hYlog hcross hplog hsmall)
    _ = d := Real.exp_log hd

lemma eventually_fifteen_sixteenths_small :
    ∀ᶠ v : ℝ in atTop, v ^ (15 / 16 : ℝ) ≤ v / 20 := by
  have hlim := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)
  have he := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with v hv hvpos
  calc
    v ^ (15 / 16 : ℝ) = v ^ (1 : ℝ) * v ^ (-(1 / 16 : ℝ)) := by
      rw [← Real.rpow_add hvpos]
      norm_num
    _ = v * v ^ (-(1 / 16 : ℝ)) := by rw [Real.rpow_one]
    _ ≤ v * (1 / 20) := mul_le_mul_of_nonneg_left hv.le hvpos.le
    _ = v / 20 := by ring


lemma eventually_uniform_lower_scale (V : ℝ) :
    ∀ᶠ S : ℝ in atTop, ∀ v : ℝ, S / (2 * Real.log S) ≤ v → V ≤ v := by
  let W := max V 1
  have hW : 0 < W := by dsimp [W]; positivity
  have he := Real.isLittleO_log_id_atTop.bound (by positivity : 0 < 1 / (2 * W))
  filter_upwards [he, eventually_ge_atTop (2 : ℝ)] with S hS hS2
  have hSpos : 0 < S := by linarith
  have hlog : 0 < Real.log S := Real.log_pos (by linarith)
  simp only [Real.norm_eq_abs, abs_of_pos hlog, id_eq, abs_of_pos hSpos] at hS
  have hmul : (2 * W) * Real.log S ≤ S := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * W)).1
      (show Real.log S ≤ S / (2 * W) by simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hS)
    nlinarith
  intro v hv
  have hWv : W ≤ S / (2 * Real.log S) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.log S)).2
    nlinarith
  exact (le_max_left _ _).trans (hWv.trans hv)


theorem eventually_uniform_prefix_large :
    ∀ᶠ S : ℝ in atTop, ∀ v d p Y : ℝ,
      S / (2 * Real.log S) ≤ v →
      0 < d → 0 < p → 0 < Y → v / 2 ≤ Real.log Y →
      Real.sqrt Y < d * p → Real.log p < v ^ (15 / 16 : ℝ) →
      Real.exp (v / 5) < d := by
  obtain ⟨V, hV⟩ := eventually_atTop.mp eventually_fifteen_sixteenths_small
  filter_upwards [eventually_uniform_lower_scale V] with S hS
  intro v d p Y hv hd hp hY hYlog hcross hplog
  exact exp_prefix_lower hd hp hY hYlog hcross hplog (hV v (hS v hv))

end Problem337.PrimePrefixSize

end

end OAI




namespace OAI
noncomputable section

open Filter Topology
open scoped BigOperators

namespace Problem337.DivisorMoment




theorem small_prime_selected_prefix_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ S : ℝ in atTop,
      ∀ (v R Y : ℝ), S / (2 * Real.log S) ≤ v →
      1 ≤ Y → v / 2 ≤ Real.log Y → ∀ (N : ℕ),
      ∀ (A : Finset ℕ) (w : ℕ → ℝ), A ⊆ Finset.Icc 1 ⌊Y⌋₊ →
      (∀ h ∈ A, w (N + h) ≤ Real.exp R) →
      (∀ h ∈ A, ∃ d p : ℕ, 0 < d ∧ 0 < p ∧ d ∣ N + h ∧
        (d : ℝ) ≤ Real.sqrt Y ∧ Real.sqrt Y < (d : ℝ) * p ∧
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d → ℓ ≤ p) ∧
        Real.log (p : ℝ) < v ^ (15 / 16 : ℝ) ∧
        Real.log (p : ℝ) < 4 * Real.log S) →
      (∑ h ∈ A, w (N + h)) ≤
        2 * Y * Real.exp (-v / 50 + C * S ^ (2 / 5 : ℝ) + R) := by
  obtain ⟨C, hC, hsum⟩ := small_prime_class_shifted_sum_bound
  refine ⟨C, hC, ?_⟩
  filter_upwards [Problem337.PrimePrefixSize.eventually_uniform_prefix_large,
    eventually_ge_atTop (1 : ℝ)] with S hpre hS
  intro v R Y hv hY hYlog N A w hA hw hpfx
  have hS0 : 0 < S := by linarith
  have hY0 : 0 < Y := by linarith
  have hsqrt : Real.sqrt Y ≤ Y := Real.sqrt_le_self_iff.mpr (Or.inr hY)
  apply hsum S v R Y hS hY0.le N ⌈S ^ (4 : ℕ)⌉₊
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ S ^ (4 : ℕ))).le
    A w hA hw
  intro h hh
  obtain ⟨d, p, hd, hp, hdvd, hdY, hcross, hpf, hplarge, hplog⟩ := hpfx h hh
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hlarge : Real.exp (v / 5) < (d : ℝ) :=
    hpre v d p Y hv hdR hpR hY0 hYlog hcross hplarge
  have hpS : (p : ℝ) < S ^ (4 : ℕ) := by
    apply (Real.log_lt_log_iff hpR (pow_pos hS0 4)).mp
    simpa only [Real.log_pow, Nat.cast_ofNat] using hplog
  refine ⟨d, hd, hdY.trans hsqrt, hdvd, ?_, hlarge.le⟩
  apply Nat.mem_smoothNumbers.mpr
  refine ⟨hd.ne', ?_⟩
  intro ℓ hℓ
  apply Nat.lt_ceil.mpr
  have hℓp := hpf ℓ (Nat.prime_of_mem_primeFactorsList hℓ)
    (Nat.dvd_of_mem_primeFactorsList hℓ)
  have hℓpR : (ℓ : ℝ) ≤ p := by exact_mod_cast hℓp
  exact hℓpR.trans_lt hpS

end Problem337.DivisorMoment

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337



theorem list_product_crossing (l : List ℕ) (d : ℕ) (y : ℝ)
    (hdy : (d : ℝ) ≤ y) (hy : y < (d * l.prod : ℕ)) :
    ∃ a : List ℕ, ∃ p : ℕ, ∃ b : List ℕ,
      l = a ++ p :: b ∧ (d * a.prod : ℕ) ≤ y ∧ y < (d * a.prod * p : ℕ) := by
  induction l generalizing d with
  | nil => simp only [List.prod_nil, mul_one] at hy; linarith
  | cons p l ih =>
    by_cases hp : y < (d * p : ℕ)
    · exact ⟨[], p, l, rfl, by simpa using hdy, by simpa using hp⟩
    · have hdp : (d * p : ℕ) ≤ y := le_of_not_gt hp
      have htail : y < ((d * p) * l.prod : ℕ) := by
        simpa only [List.prod_cons, Nat.mul_assoc] using hy
      obtain ⟨a, q, b, hl, ha, hq⟩ := ih (d * p) hdp htail
      refine ⟨p :: a, q, b, by simp [hl], ?_, ?_⟩
      · simpa only [List.prod_cons, Nat.mul_assoc] using ha
      · simpa only [List.prod_cons, Nat.mul_assoc] using hq




theorem prime_factor_prefix (n : ℕ) (y : ℝ) (hy : 1 ≤ y) (hyn : y < n) :
    ∃ d p : ℕ, 0 < d ∧ p.Prime ∧ d ∣ n ∧
      (d : ℝ) ≤ y ∧ y < (d * p : ℕ) ∧ p ∣ n / d ∧
      (∀ q : ℕ, q.Prime → q ∣ d → q ≤ p) ∧
      (∀ q : ℕ, q.Prime → q ∣ n / d → p ≤ q) := by
  have hnpos : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hprod := Nat.prod_primeFactorsList hnpos.ne'
  obtain ⟨a, p, b, hsplit, ha, hp⟩ := list_product_crossing n.primeFactorsList 1 y
    (by simpa using hy) (by simpa [hprod] using hyn)
  simp only [one_mul] at ha hp
  have hprimes : ∀ q ∈ a ++ p :: b, q.Prime := by
    intro q hq
    exact Nat.prime_of_mem_primeFactorsList (hsplit ▸ hq)
  have hpa : ∀ q ∈ a, q.Prime := fun q hq => hprimes q (List.mem_append_left _ hq)
  have hpb : ∀ q ∈ p :: b, q.Prime := fun q hq => hprimes q (List.mem_append_right _ hq)
  have hd : 0 < a.prod := List.prod_pos (fun q hq => (hpa q hq).pos)
  have he : 0 < (p :: b).prod := List.prod_pos (fun q hq => (hpb q hq).pos)
  have hmul : n = a.prod * (p :: b).prod := by
    rw [← hprod, hsplit, List.prod_append]
  have hdiv : n / a.prod = (p :: b).prod := by
    rw [hmul, Nat.mul_div_cancel_left _ hd]
  have hsort := (Nat.primeFactorsList_sorted n).pairwise
  rw [hsplit] at hsort
  obtain ⟨hasort, hbsort, hcross⟩ := List.pairwise_append.mp hsort
  refine ⟨a.prod, p, hd, hpb p (by simp), ⟨(p :: b).prod, hmul⟩,
    ha, hp, ?_, ?_, ?_⟩
  · rw [hdiv]
    exact List.dvd_prod (by simp)
  · intro q hq hqd
    have hqmem : q ∈ a := (Nat.primeFactorsList_unique rfl hpa).mem_iff.mpr
      ((Nat.mem_primeFactorsList hd.ne').mpr ⟨hq, hqd⟩)
    exact hcross q hqmem p (by simp)
  · intro q hq hqd
    rw [hdiv] at hqd
    have hqmem : q ∈ p :: b := (Nat.primeFactorsList_unique rfl hpb).mem_iff.mpr
      ((Nat.mem_primeFactorsList he.ne').mpr ⟨hq, hqd⟩)
    rcases List.mem_cons.mp hqmem with heq | hqb
    · omega
    · exact (List.pairwise_cons.mp hbsort).1 q hqb

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.DyadicBands


def InBand (a : ℝ) (j : ℕ) (x : ℝ) : Prop :=
  a * 2 ^ j ≤ x ∧ x < a * 2 ^ (j + 1)

instance (a : ℝ) (j : ℕ) (x : ℝ) : Decidable (InBand a j x) := by
  unfold InBand
  infer_instance


def bandCount (a B : ℝ) : ℕ :=
  ⌊Real.log (B / a) / Real.log 2⌋₊ + 1

lemma exists_band {a B x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxB : x ≤ B) :
    ∃ j : ℕ, j < bandCount a B ∧ InBand a j x := by
  have hratio : 1 ≤ x / a := (le_div_iff₀ ha).2 (by simpa using hax)
  obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hjB : (2 : ℝ) ^ j ≤ B / a :=
    hjlo.trans (div_le_div_of_nonneg_right hxB ha.le)
  have hjlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ j) hjB
  rw [Real.log_pow] at hjlog
  have hjbound : (j : ℝ) ≤ Real.log (B / a) / Real.log 2 :=
    (le_div_iff₀ hlog2).2 hjlog
  refine ⟨j, ?_, ?_, ?_⟩
  · exact Nat.lt_succ_of_le (Nat.le_floor hjbound)
  · have h := (le_div_iff₀ ha).1 hjlo
    nlinarith
  · have h := (div_lt_iff₀ ha).1 hjhi
    nlinarith

lemma bandCount_le {a B : ℝ} (ha : 0 < a) (haB : a ≤ B) :
    (bandCount a B : ℝ) ≤ 1 + Real.log (B / a) / Real.log 2 := by
  have hquot : 1 ≤ B / a := (le_div_iff₀ ha).2 (by simpa using haB)
  have hlog : 0 ≤ Real.log (B / a) := Real.log_nonneg hquot
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf := Nat.floor_le (div_nonneg hlog hlog2.le)
  unfold bandCount
  push_cast
  linarith




theorem sum_le_bandCount_mul {ι : Type*} (s : Finset ι)
    (x w : ι → ℝ) {a B A : ℝ} (ha : 0 < a)
    (hrange : ∀ i ∈ s, a ≤ x i ∧ x i ≤ B)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hband : ∀ j < bandCount a B,
      (∑ i ∈ s with InBand a j (x i), w i) ≤ A) :
    (∑ i ∈ s, w i) ≤ (bandCount a B : ℝ) * A := by
  classical
  have hcover : ∀ i ∈ s, w i ≤
      ∑ j ∈ Finset.range (bandCount a B), if InBand a j (x i) then w i else 0 := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := exists_band ha (hrange i hi).1 (hrange i hi).2
    have hh := Finset.single_le_sum
      (s := Finset.range (bandCount a B))
      (f := fun j => if InBand a j (x i) then w i else 0)
      (fun j hj => by split_ifs; exact hw i hi; exact le_rfl)
      (Finset.mem_range.mpr hj)
    simpa only [ite_eq_left hji] using hh
  calc
    (∑ i ∈ s, w i) ≤
        ∑ i ∈ s, ∑ j ∈ Finset.range (bandCount a B),
          if InBand a j (x i) then w i else 0 := Finset.sum_le_sum hcover
    _ = ∑ j ∈ Finset.range (bandCount a B),
        ∑ i ∈ s with InBand a j (x i), w i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_filter]
    _ ≤ ∑ _j ∈ Finset.range (bandCount a B), A := by
      apply Finset.sum_le_sum
      intro j hj
      exact hband j (Finset.mem_range.mp hj)
    _ = (bandCount a B : ℝ) * A := by simp


theorem sum_le_log_budget {ι : Type*} (s : Finset ι)
    (x w : ι → ℝ) {a B A : ℝ} (ha : 0 < a) (haB : a ≤ B) (hA : 0 ≤ A)
    (hrange : ∀ i ∈ s, a ≤ x i ∧ x i ≤ B)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hband : ∀ j < bandCount a B,
      (∑ i ∈ s with InBand a j (x i), w i) ≤ A) :
    (∑ i ∈ s, w i) ≤ (1 + Real.log (B / a) / Real.log 2) * A := by
  exact (sum_le_bandCount_mul s x w ha hrange hw hband).trans
    (mul_le_mul_of_nonneg_right (bandCount_le ha haB) hA)


lemma bandCount_le_log {a B S : ℝ} (ha : 1 ≤ a) (haB : a ≤ B)
    (hS : 2 ≤ S) (hB : B ≤ S ^ 2) :
    (bandCount a B : ℝ) ≤ (3 / Real.log 2) * Real.log S := by
  have ha0 : 0 < a := by linarith
  have hB0 : 0 < B := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogS : Real.log 2 ≤ Real.log S := Real.log_le_log (by norm_num) hS
  have hquot : B / a ≤ S ^ 2 := by
    calc
      B / a ≤ B / 1 := div_le_div_of_nonneg_left hB0.le (by norm_num) ha
      _ ≤ S ^ 2 := by simpa using hB
  have hquot0 : 0 < B / a := div_pos hB0 ha0
  have hlog := Real.log_le_log hquot0 hquot
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hlogdiv : Real.log (B / a) / Real.log 2 ≤
      (2 * Real.log S) / Real.log 2 :=
    div_le_div_of_nonneg_right hlog hlog2.le
  have hone : 1 ≤ Real.log S / Real.log 2 :=
    (le_div_iff₀ hlog2).2 (by simpa using hlogS)
  have hc := bandCount_le ha0 haB
  have hbudget : 1 + Real.log (B / a) / Real.log 2 ≤
      (3 / Real.log 2) * Real.log S := by
    simp only [div_eq_mul_inv] at hlogdiv hone ⊢
    nlinarith
  exact hc.trans hbudget


theorem sum_le_logS_budget {ι : Type*} (s : Finset ι)
    (x w : ι → ℝ) {a B S A : ℝ}
    (ha : 1 ≤ a) (haB : a ≤ B) (hS : 2 ≤ S) (hB : B ≤ S ^ 2)
    (hA : 0 ≤ A) (hrange : ∀ i ∈ s, a ≤ x i ∧ x i ≤ B)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hband : ∀ j < bandCount a B,
      (∑ i ∈ s with InBand a j (x i), w i) ≤ A) :
    (∑ i ∈ s, w i) ≤ (3 / Real.log 2) * Real.log S * A := by
  exact (sum_le_bandCount_mul s x w (by linarith) hrange hw hband).trans
    (mul_le_mul_of_nonneg_right (bandCount_le_log ha haB hS hB) hA)



theorem eventually_divisor_band_cover (D : ℝ) :
    ∀ᶠ S : ℝ in Filter.atTop, ∀ v : ℝ,
      S / (2 * Real.log S) ≤ v → v ≤ D * S →
      4 * Real.log S ≤ v ^ (15 / 16 : ℝ) →
      ∃ J : ℕ, (J : ℝ) ≤ (3 / Real.log 2) * Real.log S ∧
        ∀ w : ℝ, 4 * Real.log S ≤ w → w < v ^ (15 / 16 : ℝ) →
          ∃ j : ℕ, j < J ∧ InBand (4 * Real.log S) j w := by
  filter_upwards [Filter.eventually_ge_atTop (max D (Real.exp 4))] with S hS
  have hSD : D ≤ S := (le_max_left _ _).trans hS
  have hSe : Real.exp 4 ≤ S := (le_max_right _ _).trans hS
  have hSpos : 0 < S := (Real.exp_pos 4).trans_le hSe
  have hlog : 4 ≤ Real.log S := (Real.le_log_iff_exp_le hSpos).2 hSe
  have hS2 : 2 ≤ S := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hquad := Real.pow_div_factorial_le_exp (Real.log S) (by linarith) 2
  norm_num at hquad
  rw [Real.exp_log hSpos] at hquad
  have htwo : 2 * Real.log S ≤ S := by nlinarith
  have hlogpos : 0 < 2 * Real.log S := by positivity
  have hratio : 1 ≤ S / (2 * Real.log S) :=
    (le_div_iff₀ hlogpos).2 (by simpa using htwo)
  intro v hvlo hvhi haB
  have hv1 : 1 ≤ v := hratio.trans hvlo
  have hrpow : v ^ (15 / 16 : ℝ) ≤ v := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num : (15 / 16 : ℝ) ≤ 1)
  have hB : v ^ (15 / 16 : ℝ) ≤ S ^ 2 := by
    calc
      v ^ (15 / 16 : ℝ) ≤ v := hrpow
      _ ≤ D * S := hvhi
      _ ≤ S ^ 2 := by nlinarith
  refine ⟨bandCount (4 * Real.log S) (v ^ (15 / 16 : ℝ)),
    bandCount_le_log (by linarith) haB hS2 hB, ?_⟩
  intro w hwlo hwhi
  exact exists_band (by positivity) hwlo hwhi.le

end Problem337.DyadicBands

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.DivisorClasses

open scoped Classical


def PrefixWitness (n : ℕ) (Y : ℝ) (d p : ℕ) : Prop :=
  0 < d ∧ p.Prime ∧ d ∣ n ∧ (d : ℝ) ≤ Real.sqrt Y ∧
    Real.sqrt Y < (d * p : ℕ) ∧ p ∣ n / d ∧
    (∀ q : ℕ, q.Prime → q ∣ d → q ≤ p) ∧
    (∀ q : ℕ, q.Prime → q ∣ n / d → p ≤ q)

def LargeClass (n : ℕ) (v Y : ℝ) : Prop :=
  (n : ℝ) ≤ Real.sqrt Y ∨ ∃ d p : ℕ,
    PrefixWitness n Y d p ∧ v ^ (15 / 16 : ℝ) ≤ Real.log p

def SmallClass (n : ℕ) (S v Y : ℝ) : Prop :=
  ∃ d p : ℕ, PrefixWitness n Y d p ∧
    Real.log p < v ^ (15 / 16 : ℝ) ∧ Real.log p < 4 * Real.log S

def BandClass (n : ℕ) (S v Y : ℝ) (j : ℕ) : Prop :=
  ∃ d p : ℕ, PrefixWitness n Y d p ∧
    Real.log p < v ^ (15 / 16 : ℝ) ∧
    DyadicBands.InBand (4 * Real.log S) j (Real.log p)



theorem class_cover (n : ℕ) (S v Y : ℝ) (J : ℕ)
    (hY : 1 ≤ Real.sqrt Y)
    (hbands : ∀ w : ℝ, 4 * Real.log S ≤ w → w < v ^ (15 / 16 : ℝ) →
      ∃ j : ℕ, j < J ∧ DyadicBands.InBand (4 * Real.log S) j w) :
    LargeClass n v Y ∨ SmallClass n S v Y ∨
      ∃ j : ℕ, j < J ∧ BandClass n S v Y j := by
  by_cases hn : (n : ℝ) ≤ Real.sqrt Y
  · exact Or.inl (Or.inl hn)
  obtain ⟨d, p, hpref⟩ := prime_factor_prefix n (Real.sqrt Y) hY (lt_of_not_ge hn)
  have hw : PrefixWitness n Y d p := hpref
  by_cases hp : v ^ (15 / 16 : ℝ) ≤ Real.log p
  · exact Or.inl (Or.inr ⟨d, p, hw, hp⟩)
  have hphi : Real.log p < v ^ (15 / 16 : ℝ) := lt_of_not_ge hp
  by_cases hsmall : Real.log p < 4 * Real.log S
  · exact Or.inr (Or.inl ⟨d, p, hw, hphi, hsmall⟩)
  obtain ⟨j, hj, hband⟩ := hbands (Real.log p) (le_of_not_gt hsmall) hphi
  exact Or.inr (Or.inr ⟨j, hj, d, p, hw, hphi, hband⟩)


theorem band_scale_lt {n : ℕ} {S v Y : ℝ} {j : ℕ}
    (h : BandClass n S v Y j) :
    4 * Real.log S * 2 ^ j < v ^ (15 / 16 : ℝ) := by
  obtain ⟨d, p, _, hp, hband⟩ := h
  exact hband.1.trans_lt hp



theorem sum_le_class_bounds {ι : Type*} (H : Finset ι) (n : ι → ℕ)
    (w : ι → ℝ) (S v Y : ℝ) (J : ℕ) (L M A : ℝ)
    (hY : 1 ≤ Real.sqrt Y)
    (hbands : ∀ x : ℝ, 4 * Real.log S ≤ x → x < v ^ (15 / 16 : ℝ) →
      ∃ j : ℕ, j < J ∧ DyadicBands.InBand (4 * Real.log S) j x)
    (hw : ∀ i ∈ H, 0 ≤ w i)
    (hlarge : (∑ i ∈ H with LargeClass (n i) v Y, w i) ≤ L)
    (hsmall : (∑ i ∈ H with SmallClass (n i) S v Y, w i) ≤ M)
    (hband : ∀ j < J, (∑ i ∈ H with BandClass (n i) S v Y j, w i) ≤ A) :
    (∑ i ∈ H, w i) ≤ L + M + (J : ℝ) * A := by
  classical
  have hpoint : ∀ i ∈ H, w i ≤
      (if LargeClass (n i) v Y then w i else 0) +
      (if SmallClass (n i) S v Y then w i else 0) +
      ∑ j ∈ Finset.range J, if BandClass (n i) S v Y j then w i else 0 := by
    intro i hi
    have hl0 : 0 ≤ if LargeClass (n i) v Y then w i else 0 := by
      split_ifs <;> simp_all
    have hs0 : 0 ≤ if SmallClass (n i) S v Y then w i else 0 := by
      split_ifs <;> simp_all
    have hb0 : ∀ j : ℕ, 0 ≤ if BandClass (n i) S v Y j then w i else 0 := by
      intro j
      split_ifs <;> simp_all
    have hsum0 := Finset.sum_nonneg (s := Finset.range J) (fun j _ => hb0 j)
    rcases class_cover (n i) S v Y J hY hbands with hl | hs | ⟨j, hj, hb⟩
    · rw [ite_eq_left hl]
      linarith
    · rw [ite_eq_left hs]
      linarith
    · have hsingle := Finset.single_le_sum (s := Finset.range J)
        (fun j _ => hb0 j) (Finset.mem_range.mpr hj)
      rw [ite_eq_left hb] at hsingle
      linarith
  calc
    (∑ i ∈ H, w i) ≤ ∑ i ∈ H,
        ((if LargeClass (n i) v Y then w i else 0) +
        (if SmallClass (n i) S v Y then w i else 0) +
        ∑ j ∈ Finset.range J, if BandClass (n i) S v Y j then w i else 0) :=
      Finset.sum_le_sum hpoint
    _ = (∑ i ∈ H with LargeClass (n i) v Y, w i) +
        (∑ i ∈ H with SmallClass (n i) S v Y, w i) +
        ∑ j ∈ Finset.range J, ∑ i ∈ H with BandClass (n i) S v Y j, w i := by
      simp only [Finset.sum_add_distrib, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ L + M + ∑ _j ∈ Finset.range J, A := by
      apply add_le_add (add_le_add hlarge hsmall)
      exact Finset.sum_le_sum (fun j hj => hband j (Finset.mem_range.mp hj))
    _ = L + M + (J : ℝ) * A := by simp

end Problem337.DivisorClasses

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


theorem weighted_binomial_bound (L : ℕ) (t q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑ j ∈ (Finset.range (L + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t),
      (Nat.choose L j : ℝ)) ≤ q ^ (-t) * (1 + q) ^ L := by
  have hw : q ^ t *
      (∑ j ∈ (Finset.range (L + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t),
        (Nat.choose L j : ℝ)) ≤ (1 + q) ^ L := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ (Finset.range (L + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t),
          q ^ j * (Nat.choose L j : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        simpa only [Real.rpow_natCast] using
          Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j ∈ Finset.range (L + 1), q ^ j * (Nat.choose L j : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro j hj hnot
        positivity
      _ = (1 + q) ^ L := by
        rw [show 1 + q = q + 1 by ring, add_pow]
        simp
  have hqt : 0 < q ^ t := Real.rpow_pos_of_pos hq0 t
  have hdiv :
      (∑ j ∈ (Finset.range (L + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t),
        (Nat.choose L j : ℝ)) ≤ (1 + q) ^ L / q ^ t :=
    (le_div_iff₀ hqt).2 (by simpa only [mul_comm] using hw)
  simpa only [Real.rpow_neg hq0.le, div_eq_mul_inv, mul_comm] using hdiv


theorem weighted_binomial_exp_bound (L : ℕ) (t q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑ j ∈ (Finset.range (L + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t),
      (Nat.choose L j : ℝ)) ≤ Real.exp (-t * Real.log q + (L : ℝ) * q) := by
  apply (weighted_binomial_bound L t q hq0 hq1).trans
  have hqadd : 0 < 1 + q := by positivity
  rw [← Real.rpow_natCast (1 + q) L,
    Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hqadd, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log (1 + q) ≤ q := by
    simpa using Real.log_le_sub_one_of_pos hqadd
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


theorem truncatedDivisorCount_le_binomial_of_length (X t : ℝ) {n : ℕ} (hn : n ≠ 0)
    (hlen : ∀ a ∈ n.divisors, (a : ℝ) ≤ X → (a.primeFactorsList.length : ℝ) ≤ t) :
    truncatedDivisorCount X n ≤
      ∑ j ∈ (Finset.range (n.primeFactorsList.length + 1)).filter
          (fun j : ℕ => (j : ℝ) ≤ t), Nat.choose n.primeFactorsList.length j := by
  let S := (Finset.range (n.primeFactorsList.length + 1)).filter
    (fun j : ℕ => (j : ℝ) ≤ t)
  calc
    truncatedDivisorCount X n ≤
        (S.biUnion fun j => (n.primeFactorsList.sublistsLen j).toFinset).card := by
      apply Finset.card_le_card_of_injOn (fun a : ℕ => a.primeFactorsList)
      · intro a ha
        obtain ⟨had, haX⟩ := Finset.mem_filter.mp ha
        have hsub := Nat.primeFactorsList_sublist_of_dvd (Nat.mem_divisors.mp had).1 hn
        apply Finset.mem_biUnion.mpr
        refine ⟨a.primeFactorsList.length, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hsub.length_le; omega),
            hlen a had haX⟩
        · exact List.mem_toFinset.mpr (List.mem_sublistsLen.mpr ⟨hsub, rfl⟩)
      · intro a ha b hb hab
        have ha0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors (Finset.mem_filter.mp ha).1)
        have hb0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1)
        have hp := congrArg List.prod hab
        simpa only [Nat.prod_primeFactorsList ha0, Nat.prod_primeFactorsList hb0] using hp
    _ ≤ ∑ j ∈ S, (n.primeFactorsList.sublistsLen j).toFinset.card :=
      Finset.card_biUnion_le
    _ ≤ ∑ j ∈ S, Nat.choose n.primeFactorsList.length j := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [List.length_sublistsLen] using
        List.toFinset_card_le (n.primeFactorsList.sublistsLen j)

private theorem pow_length_le_nat_list_prod (z : ℝ) (hz : 0 ≤ z) (l : List ℕ)
    (hl : ∀ a ∈ l, z ≤ (a : ℝ)) : z ^ l.length ≤ (l.prod : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : z ≤ (a : ℝ) := hl a (by simp)
    have ht : z ^ l.length ≤ (l.prod : ℝ) := ih (by intro b hb; exact hl b (by simp [hb]))
    simpa only [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ, mul_comm z] using
      mul_le_mul ha ht (pow_nonneg hz _) (Nat.cast_nonneg a)


theorem primeFactorsList_length_le_log {n : ℕ} (hn : n ≠ 0) {z : ℝ} (hz : 1 < z)
    (hlarge : ∀ p ∈ n.primeFactorsList, z ≤ (p : ℝ)) :
    (n.primeFactorsList.length : ℝ) ≤ Real.log (n : ℝ) / Real.log z := by
  have hz0 : 0 < z := lt_trans zero_lt_one hz
  have hp := pow_length_le_nat_list_prod z hz0.le n.primeFactorsList hlarge
  rw [Nat.prod_primeFactorsList hn] at hp
  apply (le_div_iff₀ (Real.log_pos hz)).2
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos hz0 _) hp


theorem truncatedDivisorCount_large_primes_exp (X z q : ℝ) {n : ℕ} (hn : n ≠ 0)
    (hz : 1 < z) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hlarge : ∀ p ∈ n.primeFactorsList, z ≤ (p : ℝ)) :
    (truncatedDivisorCount X n : ℝ) ≤
      Real.exp (-(Real.log X / Real.log z) * Real.log q +
        (n.primeFactorsList.length : ℝ) * q) := by
  apply le_trans _ (weighted_binomial_exp_bound n.primeFactorsList.length
    (Real.log X / Real.log z) q hq0 hq1)
  have hcount := truncatedDivisorCount_le_binomial_of_length X
    (Real.log X / Real.log z) hn (by
      intro a ha haX
      have ha0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors ha)
      have hsub := Nat.primeFactorsList_subset_of_dvd (Nat.mem_divisors.mp ha).1 hn
      apply (primeFactorsList_length_le_log ha0 hz (by
        intro p hp; exact hlarge p (hsub hp))).trans
      apply div_le_div_of_nonneg_right _ (Real.log_pos hz).le
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_mem_divisors ha) haX)
  exact_mod_cast hcount


theorem truncatedDivisorCount_large_primes_bound (X z W : ℝ) {n : ℕ} (hn : n ≠ 0)
    (hX : 1 < X) (hz : 1 < z) (hXW : Real.log X ≤ W)
    (hnW : Real.log (n : ℝ) ≤ W)
    (hlarge : ∀ p ∈ n.primeFactorsList, z ≤ (p : ℝ)) :
    (truncatedDivisorCount X n : ℝ) ≤
      Real.exp ((1 + Real.log (W / Real.log X)) * Real.log X / Real.log z) := by
  have hv : 0 < Real.log X := Real.log_pos hX
  have hW : 0 < W := lt_of_lt_of_le hv hXW
  have hlz : 0 < Real.log z := Real.log_pos hz
  have hq0 : 0 < Real.log X / W := div_pos hv hW
  have hq1 : Real.log X / W ≤ 1 := (div_le_one hW).2 hXW
  apply (truncatedDivisorCount_large_primes_exp X z (Real.log X / W)
    hn hz hq0 hq1 hlarge).trans
  apply Real.exp_le_exp.mpr
  have hlen : (n.primeFactorsList.length : ℝ) ≤ W / Real.log z :=
    (primeFactorsList_length_le_log hn hz hlarge).trans
      (div_le_div_of_nonneg_right hnW hlz.le)
  calc
    _ ≤ -(Real.log X / Real.log z) * Real.log (Real.log X / W) +
        (W / Real.log z) * (Real.log X / W) := by
      linarith [mul_le_mul_of_nonneg_right hlen hq0.le]
    _ = _ := by
      rw [Real.log_div (ne_of_gt hv) (ne_of_gt hW),
        Real.log_div (ne_of_gt hW) (ne_of_gt hv)]
      field_simp
      ring


theorem truncatedDivisorCount_prefix_moment_bound (X z W r : ℝ) {n d : ℕ}
    (hn : n ≠ 0) (hd : d ∣ n) (hX : 1 < X) (hz : 1 < z)
    (hXW : Real.log X ≤ W) (hnW : Real.log (n : ℝ) ≤ W) (hr : 0 ≤ r)
    (hlarge : ∀ p ∈ (n / d).primeFactorsList, z ≤ (p : ℝ)) :
    (truncatedDivisorCount X n : ℝ) ^ r ≤ (d.divisors.card : ℝ) ^ r *
      Real.exp (r * ((1 + Real.log (W / Real.log X)) * Real.log X / Real.log z)) := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hnpos
  have hquotpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hnpos hd) hdpos
  have hquotW : Real.log ((n / d : ℕ) : ℝ) ≤ W := by
    apply le_trans _ hnW
    apply Real.log_le_log (by exact_mod_cast hquotpos)
    exact_mod_cast Nat.div_le_self n d
  have hbound : (truncatedDivisorCount X n : ℝ) ≤ (d.divisors.card : ℝ) *
      Real.exp ((1 + Real.log (W / Real.log X)) * Real.log X / Real.log z) := by
    calc
      _ ≤ (d.divisors.card : ℝ) * (truncatedDivisorCount X (n / d) : ℝ) := by
        exact_mod_cast truncatedDivisorCount_factor_bound X hd
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (truncatedDivisorCount_large_primes_bound X z W (Nat.ne_of_gt hquotpos)
          hX hz hXW hquotW hlarge) (Nat.cast_nonneg _)
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg _) hbound hr
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul] at hp
  simpa only [mul_comm r] using hp

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


theorem divisor_card_small_primes_bound (z W : ℝ) {n : ℕ} (hn : n ≠ 0)
    (hz : 0 ≤ z) (hnW : Real.log (n : ℝ) ≤ W)
    (hsmall : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ z) :
    (n.divisors.card : ℝ) ≤ Real.exp (z * Real.log (1 + W / Real.log 2)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hW0 : 0 ≤ W := le_trans (Real.log_nonneg hn1) hnW
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlen : (n.primeFactorsList.length : ℝ) ≤ W / Real.log 2 := by
    apply (primeFactorsList_length_le_log hn (by norm_num : (1 : ℝ) < 2) ?_).trans
      (div_le_div_of_nonneg_right hnW hlog2.le)
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactorsList hp).two_le
  have hcardNat : n.primeFactors.card ≤ ⌊z⌋₊ := by
    calc
      _ ≤ (Finset.Icc 1 ⌊z⌋₊).card := by
        apply Finset.card_le_card
        intro p hp
        apply Finset.mem_Icc.mpr
        constructor
        · exact (Nat.mem_primeFactors.mp hp).1.pos
        · exact (Nat.le_floor_iff hz).2 (hsmall p hp)
      _ = _ := by simp
  have hcard : (n.primeFactors.card : ℝ) ≤ z :=
    (by exact_mod_cast hcardNat : (n.primeFactors.card : ℝ) ≤ (⌊z⌋₊ : ℝ)).trans (Nat.floor_le hz)
  have hbase : 1 ≤ 1 + W / Real.log 2 := by have := div_nonneg hW0 hlog2.le; linarith
  have hbase0 : 0 < 1 + W / Real.log 2 := lt_of_lt_of_le zero_lt_one hbase
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn, Nat.cast_prod]
      simp
    _ ≤ ∏ p ∈ n.primeFactors, (1 + W / Real.log 2) := by
      apply Finset.prod_le_prod₀
      · intro p hp; positivity
      · intro p hp
        have hexp : (n.factorization p : ℝ) ≤ n.primeFactorsList.length := by
          exact_mod_cast (show n.factorization p ≤ n.primeFactorsList.length by
            rw [← Nat.primeFactorsList_count_eq]
            exact List.count_le_length)
        linarith
    _ = (1 + W / Real.log 2) ^ n.primeFactors.card := by simp
    _ ≤ (1 + W / Real.log 2) ^ z := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hbase hcard
    _ = _ := by rw [Real.rpow_def_of_pos hbase0]; congr 1; ring


theorem truncatedDivisorCount_pointwise_exp_bound (X z W : ℝ) {n : ℕ} (hn : n ≠ 0)
    (hX : 1 < X) (hz : 1 < z) (hXW : Real.log X ≤ W)
    (hnW : Real.log (n : ℝ) ≤ W) :
    (truncatedDivisorCount X n : ℝ) ≤
      Real.exp (z * Real.log (1 + W / Real.log 2) +
        (1 + Real.log (W / Real.log X)) * Real.log X / Real.log z) := by
  let a := n.primeFactorsList.filter (fun p : ℕ => (p : ℝ) < z)
  let b := n.primeFactorsList.filter (fun p : ℕ => ¬ (p : ℝ) < z)
  have hab : a.prod * b.prod = n := by
    have h := List.prod_map_filter_mul_prod_map_filter_not
      (fun p : ℕ => (p : ℝ) < z) id n.primeFactorsList
    simpa only [List.map_id, Nat.prod_primeFactorsList hn] using h
  have ha0 : a.prod ≠ 0 := by
    intro ha; rw [ha, zero_mul] at hab; exact hn hab.symm
  have hb0 : b.prod ≠ 0 := by
    intro hb; rw [hb, mul_zero] at hab; exact hn hab.symm
  have had : a.prod ∣ n := ⟨b.prod, hab.symm⟩
  have hbd : b.prod ∣ n := ⟨a.prod, by simpa [mul_comm] using hab.symm⟩
  have haW : Real.log (a.prod : ℝ) ≤ W := by
    apply le_trans _ hnW
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha0)
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) had
  have hbW : Real.log (b.prod : ℝ) ≤ W := by
    apply le_trans _ hnW
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hb0)
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hbd
  have haperm : a.Perm a.prod.primeFactorsList :=
    Nat.primeFactorsList_unique rfl (by
      intro p hp
      exact Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hp).1)
  have hbperm : b.Perm b.prod.primeFactorsList :=
    Nat.primeFactorsList_unique rfl (by
      intro p hp
      exact Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hp).1)
  have hasmall : ∀ p ∈ a.prod.primeFactors, (p : ℝ) ≤ z := by
    intro p hp
    have hpm := Nat.mem_primeFactors.mp hp
    have hpl : p ∈ a.prod.primeFactorsList :=
      (Nat.mem_primeFactorsList_iff_dvd ha0 hpm.1).2 hpm.2.1
    have hpa : p ∈ a := haperm.mem_iff.mpr hpl
    exact (of_decide_eq_true (List.mem_filter.mp hpa).2).le
  have hblarge : ∀ p ∈ b.prod.primeFactorsList, z ≤ (p : ℝ) := by
    intro p hp
    have hpb : p ∈ b := hbperm.mem_iff.mpr hp
    exact le_of_not_gt (of_decide_eq_true (List.mem_filter.mp hpb).2)
  have hquot : n / a.prod = b.prod := by
    rw [← hab, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0)]
  have hsmall := divisor_card_small_primes_bound z W ha0 (by linarith) haW hasmall
  have hlarge := truncatedDivisorCount_large_primes_bound X z W hb0 hX hz hXW hbW hblarge
  calc
    (truncatedDivisorCount X n : ℝ) ≤ (a.prod.divisors.card : ℝ) *
        (truncatedDivisorCount X b.prod : ℝ) := by
      have h := truncatedDivisorCount_factor_bound X had
      rw [hquot] at h
      exact_mod_cast h
    _ ≤ Real.exp (z * Real.log (1 + W / Real.log 2)) *
        Real.exp ((1 + Real.log (W / Real.log X)) * Real.log X / Real.log z) :=
      mul_le_mul hsmall hlarge (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm


theorem truncatedDivisorCount_pointwise_log_bound (X z W : ℝ) {n : ℕ} (hn : n ≠ 0)
    (hX : 1 < X) (hz : 1 < z) (hXW : Real.log X ≤ W)
    (hnW : Real.log (n : ℝ) ≤ W) :
    Real.log (truncatedDivisorCount X n : ℝ) ≤
      z * Real.log (1 + W / Real.log 2) +
        (1 + Real.log (W / Real.log X)) * Real.log X / Real.log z := by
  have hpos : 0 < truncatedDivisorCount X n := by
    apply Finset.card_pos.mpr
    refine ⟨1, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩
    · simpa using hX.le
  have h := Real.log_le_log (by exact_mod_cast hpos)
    (truncatedDivisorCount_pointwise_exp_bound X z W hn hX hz hXW hnW)
  simpa only [Real.log_exp] using h

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators Topology
open Filter
namespace Problem337


def divisorPointwiseError (E S : ℝ) : ℝ :=
  4 * (Real.log S) ^ 2 / Real.sqrt S +
    2 * (1 + Real.log (2 * E) + Real.log (Real.log S)) / Real.log S

theorem divisorPointwiseError_tendsto (E : ℝ) :
    Tendsto (divisorPointwiseError E) atTop (𝓝 0) := by
  have h1 : Tendsto (fun S : ℝ => (Real.log S) ^ 2 / Real.sqrt S) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun S : ℝ => Real.log (Real.log S) / Real.log S) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hc : Tendsto (fun S : ℝ => (1 + Real.log (2 * E)) / Real.log S) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h := (h1.const_mul 4).add ((hc.add h2).const_mul 2)
  convert h using 1
  · ext S
    simp only [divisorPointwiseError]
    ring
  · norm_num


theorem truncatedDivisorCount_pointwise_error_bound (E S X : ℝ) {n : ℕ}
    (hE : 1 ≤ E) (hS : 1 < S) (hES : 1 + E / Real.log 2 ≤ S)
    (hn : n ≠ 0) (hX : 1 < X)
    (hlo : S / (2 * Real.log S) ≤ Real.log X)
    (hhi : Real.log X ≤ E * S) (hnhi : Real.log (n : ℝ) ≤ E * S) :
    Real.log (truncatedDivisorCount X n : ℝ) ≤ divisorPointwiseError E S * Real.log X := by
  have hS0 : 0 < S := by linarith
  have hE0 : 0 < E := by linarith
  have hls : 0 < Real.log S := Real.log_pos hS
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv : 0 < Real.log X := Real.log_pos hX
  have hroot : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS0
  have hroot1 : 1 < Real.sqrt S := by
    nlinarith [Real.sq_sqrt hS0.le, Real.sqrt_nonneg S]
  have hsize : S ≤ Real.log X * (2 * Real.log S) :=
    (div_le_iff₀ (by positivity)).1 hlo
  have hbasePos : 0 < 1 + E * S / Real.log 2 := by positivity
  have hbase : 1 + E * S / Real.log 2 ≤ S ^ 2 := by
    have hcoef : E / Real.log 2 ≤ S - 1 := by linarith
    have hc := mul_le_mul_of_nonneg_right hcoef hS0.le
    have heq : E * S / Real.log 2 = (E / Real.log 2) * S := by ring
    rw [heq]
    nlinarith
  have hlogbase : Real.log (1 + E * S / Real.log 2) ≤ 2 * Real.log S := by
    have h := Real.log_le_log hbasePos hbase
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hterm1 : Real.sqrt S * Real.log (1 + E * S / Real.log 2) ≤
      (4 * (Real.log S) ^ 2 / Real.sqrt S) * Real.log X := by
    calc
      _ ≤ Real.sqrt S * (2 * Real.log S) :=
        mul_le_mul_of_nonneg_left hlogbase (Real.sqrt_nonneg S)
      _ = (2 * S * Real.log S) / Real.sqrt S := by
        apply (eq_div_iff hroot.ne').2
        nlinarith [Real.sq_sqrt hS0.le]
      _ ≤ (4 * (Real.log S) ^ 2 * Real.log X) / Real.sqrt S := by
        apply div_le_div_of_nonneg_right _ hroot.le
        have h := mul_le_mul_of_nonneg_right hsize (show 0 ≤ 2 * Real.log S by positivity)
        nlinarith
      _ = _ := by ring
  have hratio : E * S / Real.log X ≤ 2 * E * Real.log S := by
    apply (div_le_iff₀ hv).2
    have h := mul_le_mul_of_nonneg_left hsize hE0.le
    nlinarith
  have hB : 1 + Real.log (E * S / Real.log X) ≤
      1 + Real.log (2 * E) + Real.log (Real.log S) := by
    have h := Real.log_le_log (show 0 < E * S / Real.log X by positivity) hratio
    rw [Real.log_mul (by positivity : 2 * E ≠ 0) hls.ne'] at h
    linarith
  have hterm2 : (1 + Real.log (E * S / Real.log X)) * Real.log X /
      Real.log (Real.sqrt S) ≤
      (2 * (1 + Real.log (2 * E) + Real.log (Real.log S)) / Real.log S) * Real.log X := by
    rw [Real.log_sqrt hS0.le]
    calc
      _ ≤ (1 + Real.log (2 * E) + Real.log (Real.log S)) * Real.log X /
          (Real.log S / 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB hv.le) (by positivity)
      _ = _ := by ring
  have hbound := truncatedDivisorCount_pointwise_log_bound X (Real.sqrt S) (E * S)
    hn hX hroot1 hhi hnhi
  dsimp [divisorPointwiseError]
  nlinarith


theorem truncatedDivisorCount_uniform_subpower (E r ε : ℝ) (hE : 1 ≤ E)
    (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ S0 : ℝ, ∀ S : ℝ, S0 ≤ S → ∀ X : ℝ, ∀ n : ℕ,
      n ≠ 0 → 1 < X → S / (2 * Real.log S) ≤ Real.log X →
      Real.log X ≤ E * S → Real.log (n : ℝ) ≤ E * S →
      (truncatedDivisorCount X n : ℝ) ^ r ≤ Real.exp (ε * Real.log X) := by
  have herror : ∀ᶠ S : ℝ in atTop, r * divisorPointwiseError E S < ε := by
    apply Filter.Tendsto.eventually_lt_const hε
    simpa using (divisorPointwiseError_tendsto E).const_mul r
  have hevent : ∀ᶠ S : ℝ in atTop, ∀ X : ℝ, ∀ n : ℕ,
      n ≠ 0 → 1 < X → S / (2 * Real.log S) ≤ Real.log X →
      Real.log X ≤ E * S → Real.log (n : ℝ) ≤ E * S →
      (truncatedDivisorCount X n : ℝ) ^ r ≤ Real.exp (ε * Real.log X) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      eventually_ge_atTop (1 + E / Real.log 2), herror] with S hS hES herr
    intro X n hn hX hlo hhi hnhi
    have hcount : 0 < truncatedDivisorCount X n := by
      apply Finset.card_pos.mpr
      exact ⟨1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩,
        by simpa using hX.le⟩⟩
    rw [Real.rpow_def_of_pos (by exact_mod_cast hcount)]
    apply Real.exp_le_exp.mpr
    have hb := truncatedDivisorCount_pointwise_error_bound E S X hE hS hES hn hX hlo hhi hnhi
    have hbr := mul_le_mul_of_nonneg_right hb hr
    have he := mul_le_mul_of_nonneg_right herr.le (Real.log_pos hX).le
    nlinarith
  exact hevent.exists_forall_of_atTop


theorem truncatedDivisorCount_shifted_uniform_subpower (D r ε : ℝ) (hD : 1 ≤ D)
    (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ S0 : ℝ, ∀ S : ℝ, S0 ≤ S → ∀ X Y : ℝ, ∀ N h : ℕ,
      1 ≤ X → S / (2 * Real.log S) ≤ Real.log X →
      Real.log X ≤ D * S → (N : ℝ) ≤ Real.exp (D * S) →
      1 ≤ h → (h : ℝ) ≤ Y → Y ≤ X →
      (truncatedDivisorCount X (N + h) : ℝ) ^ r ≤ Real.exp (ε * Real.log X) := by
  obtain ⟨S0, hS0⟩ := truncatedDivisorCount_uniform_subpower (D + 1) r ε (by linarith) hr hε
  refine ⟨max S0 (max 2 (Real.log 2)), ?_⟩
  intro S hS X Y N h hX hlo hhi hN hh hhY hYX
  have hSS : S0 ≤ S := (le_max_left _ _).trans hS
  have hS2 : 2 ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans hS)
  have hSlog : Real.log 2 ≤ S := (le_max_right _ _).trans ((le_max_right _ _).trans hS)
  have hSpos : 0 < S := by linarith
  have hlogS : 0 < Real.log S := Real.log_pos (by linarith)
  have hlogX : 0 < Real.log X := lt_of_lt_of_le (by positivity) hlo
  have hXlt : 1 < X := by
    by_contra hx
    have hXe : X = 1 := by linarith
    simp [hXe] at hlogX
  have hXS : X ≤ Real.exp (D * S) := by
    have he := Real.exp_le_exp.mpr hhi
    simpa only [Real.exp_log (by linarith : 0 < X)] using he
  have htwo : (2 : ℝ) ≤ Real.exp S := by
    have he := Real.exp_le_exp.mpr hSlog
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using he
  have hnpos : 0 < N + h := by omega
  have hnle : ((N + h : ℕ) : ℝ) ≤ Real.exp ((D + 1) * S) := by
    have hhle : (h : ℝ) ≤ Real.exp (D * S) := hhY.trans (hYX.trans hXS)
    calc
      ((N + h : ℕ) : ℝ) ≤ 2 * Real.exp (D * S) := by push_cast; linarith
      _ ≤ Real.exp S * Real.exp (D * S) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hnlog : Real.log ((N + h : ℕ) : ℝ) ≤ (D + 1) * S := by
    have hl := Real.log_le_log (by exact_mod_cast hnpos) hnle
    simpa only [Real.log_exp] using hl
  exact hS0 S hSS X (N + h) (Nat.ne_of_gt hnpos) hXlt hlo
    (by nlinarith) hnlog

end Problem337

end

end OAI



namespace OAI
noncomputable section
open Filter
open scoped Topology

namespace Problem337



theorem eventually_affine_loglog_le_log (A B c : ℝ) (hc : 0 < c) :
    ∀ᶠ S : ℝ in atTop, A + B * Real.log (Real.log S) ≤ c * Real.log S := by
  have hratio : Tendsto (fun S : ℝ =>
      (A + B * Real.log (Real.log S)) / Real.log S) atTop (𝓝 0) := by
    have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      Real.tendsto_log_atTop
    have hconst : Tendsto (fun S : ℝ => A / Real.log S) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    convert hconst.add (hlog.const_mul B) using 1 <;> simp [add_div, mul_div_assoc]
  filter_upwards [hratio.eventually (gt_mem_nhds hc),
    (eventually_gt_atTop (1 : ℝ))] with S hratio hS
  have hlogS : 0 < Real.log S := Real.log_pos hS
  exact le_of_lt ((div_lt_iff₀ hlogS).mp hratio)




theorem eventually_intermediate_band_envelope
    (r C E : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) (hE : 0 < E) :
    ∀ᶠ S : ℝ in atTop, ∀ B Q L : ℝ,
      B ≤ 1 + Real.log (2 * E * Real.log S) →
      S ^ (1 / 32 : ℝ) ≤ Q → L ≤ 2 * Real.log S →
      r * B * Q - Q * Real.log Q / 50 + C * Q ^ (1 / 5 : ℝ) * L ≤
        -(Q * Real.log Q) / 100 := by
  have hsmall := eventually_affine_loglog_le_log
    (r * (1 + Real.log (2 * E))) r (1 / 6400) (by norm_num)
  have hlarge : ∀ᶠ S : ℝ in atTop, 12800 * C ≤ S ^ (1 / 40 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).eventually
      (eventually_ge_atTop (12800 * C))
  filter_upwards [hsmall, hlarge, eventually_gt_atTop (1 : ℝ)] with S hsmall hlarge hS
  intro B Q L hB hQ hL
  have hSpos : 0 < S := lt_trans (by norm_num) hS
  have hlogS : 0 < Real.log S := Real.log_pos hS
  have hQpos : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hSpos _) hQ
  have hlogQ : Real.log S / 32 ≤ Real.log Q := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hSpos (1 / 32)) hQ
    rw [Real.log_rpow hSpos] at h
    linarith
  have hB' : r * B ≤ Real.log S / 6400 := by
    have hlogmul : Real.log (2 * E * Real.log S) =
        Real.log (2 * E) + Real.log (Real.log S) :=
      Real.log_mul (by positivity) (ne_of_gt hlogS)
    rw [hlogmul] at hB
    have h := mul_le_mul_of_nonneg_left hB hr
    nlinarith
  have hfirst : r * B * Q ≤ Q * Real.log Q / 200 := by
    have h := mul_le_mul_of_nonneg_right hB' (le_of_lt hQpos)
    have h' := mul_le_mul_of_nonneg_left hlogQ (le_of_lt hQpos)
    nlinarith
  have hqpow : 12800 * C ≤ Q ^ (4 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hSpos _)) hQ
      (by norm_num : (0 : ℝ) ≤ 4 / 5)
    rw [← Real.rpow_mul (le_of_lt hSpos)] at h
    norm_num at h
    exact hlarge.trans h
  have hpowprod : Q ^ (1 / 5 : ℝ) * Q ^ (4 / 5 : ℝ) = Q := by
    rw [← Real.rpow_add hQpos]
    norm_num
  have hqpow' : 12800 * C * Q ^ (1 / 5 : ℝ) ≤ Q := by
    have h := mul_le_mul_of_nonneg_left hqpow
      (le_of_lt (Real.rpow_pos_of_pos hQpos (1 / 5)))
    rw [hpowprod] at h
    nlinarith
  have hsecond : C * Q ^ (1 / 5 : ℝ) * L ≤ Q * Real.log Q / 200 := by
    have h := mul_le_mul_of_nonneg_left hL
      (mul_nonneg hC (le_of_lt (Real.rpow_pos_of_pos hQpos (1 / 5))))
    have h' := mul_le_mul_of_nonneg_right hqpow' (le_of_lt hlogS)
    have h'' := mul_le_mul_of_nonneg_left hlogQ (le_of_lt hQpos)
    nlinarith
  linarith



theorem eventually_rpow_half_le_log_range :
    ∀ᶠ S : ℝ in atTop, S ^ (1 / 2 : ℝ) ≤ S / (2 * Real.log S) := by
  have hratio := (isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  filter_upwards [hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop (1 : ℝ)] with S hratio hS
  have hSpos : 0 < S := lt_trans (by norm_num) hS
  have hroot : 0 < S ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hSpos _
  have hlogS : 0 < Real.log S := Real.log_pos hS
  have hsmall : 2 * Real.log S ≤ S ^ (1 / 2 : ℝ) := by
    have h := (div_lt_iff₀ hroot).mp hratio
    linarith
  have hsquare : S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) = S := by
    rw [← Real.rpow_add hSpos]
    norm_num
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.log S)).2
  have h := mul_le_mul_of_nonneg_left hsmall (le_of_lt hroot)
  rw [hsquare] at h
  exact h



theorem eventually_divisor_intermediate_band_decay
    (D r C : ℝ) (hD : 1 ≤ D) (hr : 0 ≤ r) (hC : 0 ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ v t : ℝ,
      S / (2 * Real.log S) ≤ v → v ≤ D * S →
      4 * Real.log S ≤ t → t ≤ v ^ (15 / 16 : ℝ) →
      r * (1 + Real.log ((D + 1) * S / v)) * (v / t) -
          (v / t) * Real.log (v / t) / 50 +
          C * (v / t) ^ (1 / 5 : ℝ) * Real.log (2 * t) ≤
        -((v / t) * Real.log (v / t)) / 100 := by
  have hE : 0 < D + 1 := by linarith
  filter_upwards [eventually_intermediate_band_envelope r C (D + 1) hr hC hE,
    eventually_rpow_half_le_log_range, eventually_gt_atTop (1 : ℝ),
    eventually_ge_atTop (2 * D)] with S henv hroot hS hSD
  intro v t hvlow hvhigh htlow hthigh
  have hSpos : 0 < S := lt_trans (by norm_num) hS
  have hlogS : 0 < Real.log S := Real.log_pos hS
  have hvroot : S ^ (1 / 2 : ℝ) ≤ v := hroot.trans hvlow
  have hvpos : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hSpos _) hvroot
  have hvone : 1 ≤ v := by
    have h := Real.one_le_rpow (le_of_lt hS) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact h.trans hvroot
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) htlow
  apply henv (1 + Real.log ((D + 1) * S / v)) (v / t) (Real.log (2 * t))
  · apply add_le_add le_rfl
    apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ hvpos).2
    have h := (div_le_iff₀ (by positivity : 0 < 2 * Real.log S)).mp hvlow
    have h' := mul_le_mul_of_nonneg_left h (le_of_lt hE)
    nlinarith
  · have hvpower : S ^ (1 / 32 : ℝ) ≤ v ^ (1 / 16 : ℝ) := by
      have h := Real.rpow_le_rpow
        (le_of_lt (Real.rpow_pos_of_pos hSpos (1 / 2))) hvroot
        (by norm_num : (0 : ℝ) ≤ 1 / 16)
      rw [← Real.rpow_mul (le_of_lt hSpos)] at h
      norm_num at h
      exact h
    apply hvpower.trans
    apply (le_div_iff₀ htpos).2
    have h := mul_le_mul_of_nonneg_left hthigh
      (le_of_lt (Real.rpow_pos_of_pos hvpos (1 / 16)))
    have heq : v ^ (1 / 16 : ℝ) * v ^ (15 / 16 : ℝ) = v := by
      rw [← Real.rpow_add hvpos]
      norm_num
    rw [heq] at h
    exact h
  · have htv : t ≤ v := by
      apply hthigh.trans
      conv_rhs => rw [← Real.rpow_one v]
      exact Real.rpow_le_rpow_of_exponent_le hvone (by norm_num)
    have htsq : 2 * t ≤ S ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hSD (le_of_lt hSpos)
      nlinarith
    have h := Real.log_le_log (by positivity : 0 < 2 * t) htsq
    simpa only [Real.log_pow, Nat.cast_ofNat] using h


theorem eventually_affine_log_le_rpow (A B δ a : ℝ)
    (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ S : ℝ in atTop, A + B * Real.log S ≤ δ * S ^ a := by
  have hlog := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have hconst : Tendsto (fun S : ℝ => A / S ^ a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ha)
  have hratio : Tendsto (fun S : ℝ => (A + B * Real.log S) / S ^ a)
      atTop (𝓝 0) := by
    convert hconst.add (hlog.const_mul B) using 1 <;> simp [add_div, mul_div_assoc]
  filter_upwards [hratio.eventually (gt_mem_nhds hδ),
    eventually_gt_atTop (0 : ℝ)] with S hratio hS
  exact le_of_lt ((div_lt_iff₀ (Real.rpow_pos_of_pos hS a)).mp hratio)


theorem eventually_rpow_le_log_range (a : ℝ) (ha : a < 1) :
    ∀ᶠ S : ℝ in atTop, S ^ a ≤ S / (2 * Real.log S) := by
  have hsmall := eventually_affine_log_le_rpow 0 2 1 (1 - a)
    (by norm_num) (by linarith)
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with S hsmall hS
  have hSpos : 0 < S := lt_trans (by norm_num) hS
  have hlogS : 0 < Real.log S := Real.log_pos hS
  have h : 2 * Real.log S ≤ S ^ (1 - a) := by simpa using hsmall
  have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (Real.rpow_pos_of_pos hSpos a))
  have heq : S ^ a * S ^ (1 - a) = S := by
    rw [← Real.rpow_add hSpos]
    ring_nf
    exact Real.rpow_one S
  rw [heq] at hmul
  exact (le_div_iff₀ (by positivity : 0 < 2 * Real.log S)).2 hmul



theorem eventually_divisor_small_prime_absorption
    (E r C : ℝ) (hE : 0 < E) (hr : 0 ≤ r) (_hC : 0 ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ v : ℝ,
      S / (2 * Real.log S) ≤ v →
      C * S ^ (2 / 5 : ℝ) +
        r * (S ^ (1 / 2 : ℝ) * Real.log (1 + E * S / Real.log 2) +
          2 * (1 + Real.log (E * S / v)) * v / Real.log S) ≤ v / 100 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let k : ℝ := E / Real.log 2
  have hk : 0 < k := div_pos hE hlog2
  have hfirst := eventually_affine_log_le_rpow
    (r * Real.log (1 + k)) r (1 / 300) (1 / 4)
    (by norm_num) (by norm_num)
  have hmiddle := eventually_affine_loglog_le_log
    (2 * r * (1 + Real.log (2 * E))) (2 * r) (1 / 300) (by norm_num)
  have hlast : ∀ᶠ S : ℝ in atTop, 300 * C ≤ S ^ (7 / 20 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).eventually
      (eventually_ge_atTop (300 * C))
  filter_upwards [hfirst, hmiddle, hlast,
    eventually_rpow_le_log_range (3 / 4) (by norm_num),
    eventually_gt_atTop (1 : ℝ)] with S hfirst hmiddle hlast hroot hS
  intro v hv
  have hSpos : 0 < S := lt_trans (by norm_num) hS
  have hlogS : 0 < Real.log S := Real.log_pos hS
  have hvroot : S ^ (3 / 4 : ℝ) ≤ v := hroot.trans hv
  have hvpos : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hSpos _) hvroot
  have hlogbound : Real.log (1 + E * S / Real.log 2) ≤
      Real.log (1 + k) + Real.log S := by
    have harg : 1 + E * S / Real.log 2 = 1 + k * S := by dsimp [k]; ring
    rw [harg, ← Real.log_mul (by positivity : 1 + k ≠ 0) (ne_of_gt hSpos)]
    apply Real.log_le_log (by positivity)
    nlinarith
  have hfirst' : r * Real.log (1 + E * S / Real.log 2) ≤
      S ^ (1 / 4 : ℝ) / 300 := by
    have h := mul_le_mul_of_nonneg_left hlogbound hr
    nlinarith
  have hterm1 : r * (S ^ (1 / 2 : ℝ) * Real.log (1 + E * S / Real.log 2)) ≤
      v / 300 := by
    have h := mul_le_mul_of_nonneg_left hfirst'
      (le_of_lt (Real.rpow_pos_of_pos hSpos (1 / 2)))
    have heq : S ^ (1 / 2 : ℝ) * S ^ (1 / 4 : ℝ) = S ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hSpos]
      norm_num
    have h' : S ^ (1 / 2 : ℝ) * (S ^ (1 / 4 : ℝ) / 300) =
        S ^ (3 / 4 : ℝ) / 300 := by rw [← mul_div_assoc, heq]
    rw [h'] at h
    nlinarith
  have hB : 1 + Real.log (E * S / v) ≤
      1 + Real.log (2 * E) + Real.log (Real.log S) := by
    have harg : E * S / v ≤ 2 * E * Real.log S := by
      apply (div_le_iff₀ hvpos).2
      have h := (div_le_iff₀ (by positivity : 0 < 2 * Real.log S)).mp hv
      have h' := mul_le_mul_of_nonneg_left h (le_of_lt hE)
      nlinarith
    have h := Real.log_le_log (by positivity : 0 < E * S / v) harg
    rw [Real.log_mul (by positivity : 2 * E ≠ 0) (ne_of_gt hlogS)] at h
    linarith
  have hmid : 2 * r * (1 + Real.log (E * S / v)) ≤ Real.log S / 300 := by
    have h := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * r)
    nlinarith
  have hterm2 : r * (2 * (1 + Real.log (E * S / v)) * v / Real.log S) ≤
      v / 300 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hlogS).2
    have h := mul_le_mul_of_nonneg_right hmid (le_of_lt hvpos)
    nlinarith
  have hterm3 : C * S ^ (2 / 5 : ℝ) ≤ v / 300 := by
    have h := mul_le_mul_of_nonneg_right hlast
      (le_of_lt (Real.rpow_pos_of_pos hSpos (2 / 5)))
    have heq : S ^ (7 / 20 : ℝ) * S ^ (2 / 5 : ℝ) = S ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hSpos]
      norm_num
    rw [heq] at h
    nlinarith
  linarith



theorem eventually_uniform_in_log_range {P : ℝ → Prop}
    (hP : ∀ᶠ v : ℝ in atTop, P v) :
    ∀ᶠ S : ℝ in atTop, ∀ v : ℝ, S / (2 * Real.log S) ≤ v → P v := by
  obtain ⟨V, hV⟩ := eventually_atTop.1 hP
  have hlarge : ∀ᶠ S : ℝ in atTop, V ≤ S ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually
      (eventually_ge_atTop V)
  filter_upwards [hlarge, eventually_rpow_half_le_log_range] with S hlarge hroot
  intro v hv
  exact hV v (hlarge.trans (hroot.trans hv))



theorem eventually_divisor_prefix_gap :
    ∀ᶠ S : ℝ in atTop, ∀ v : ℝ, S / (2 * Real.log S) ≤ v →
      v / 5 < v / 4 - v ^ (15 / 16 : ℝ) := by
  apply eventually_uniform_in_log_range
  have hlarge : ∀ᶠ v : ℝ in atTop, 20 < v ^ (1 / 16 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually
      (eventually_gt_atTop 20)
  filter_upwards [hlarge, eventually_gt_atTop (0 : ℝ)] with v hlarge hv
  have h := mul_lt_mul_of_pos_left hlarge (Real.rpow_pos_of_pos hv (15 / 16))
  have heq : v ^ (15 / 16 : ℝ) * v ^ (1 / 16 : ℝ) = v := by
    rw [← Real.rpow_add hv]
    norm_num
  rw [heq] at h
  linarith



theorem eventually_divisor_band_rankin_parameter (D : ℝ) (_hD : 1 ≤ D) :
    ∀ᶠ S : ℝ in atTop, ∀ v t : ℝ,
      S / (2 * Real.log S) ≤ v → v ≤ D * S →
      4 * Real.log S ≤ t → t ≤ v ^ (15 / 16 : ℝ) →
      0 < Real.log (v / t) / (10 * t) ∧
        Real.log (v / t) / (10 * t) < 1 / 4 := by
  have hDlog : ∀ᶠ S : ℝ in atTop, D ≤ 4 * Real.log S := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (D / 4))]
      with S hS
    linarith
  filter_upwards [eventually_uniform_in_log_range (eventually_gt_atTop (1 : ℝ)),
    hDlog, eventually_gt_atTop (1 : ℝ)] with S hvlarge hDlog hS
  intro v t hvlow hvhigh htlow hthigh
  have hSpos : 0 < S := lt_trans (by norm_num) hS
  have hlogS : 0 < Real.log S := Real.log_pos hS
  have hvone : 1 < v := hvlarge v hvlow
  have hvpos : 0 < v := lt_trans (by norm_num) hvone
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) htlow
  have hqone : 1 < v / t := by
    have hpower : v ^ (15 / 16 : ℝ) < v := by
      conv_rhs => rw [← Real.rpow_one v]
      exact Real.rpow_lt_rpow_of_exponent_lt hvone (by norm_num)
    exact (one_lt_div htpos).2 (hthigh.trans_lt hpower)
  have hqS : v / t ≤ S := by
    apply (div_le_iff₀ htpos).2
    have h := mul_le_mul_of_nonneg_right hDlog (le_of_lt hSpos)
    have h' := mul_le_mul_of_nonneg_right htlow (le_of_lt hSpos)
    nlinarith
  have hlogq : Real.log (v / t) ≤ Real.log S :=
    Real.log_le_log (div_pos hvpos htpos) hqS
  constructor
  · exact div_pos (Real.log_pos hqone) (by positivity)
  · have h : Real.log (v / t) / (10 * t) ≤ 1 / 40 := by
      apply (div_le_iff₀ (by positivity : 0 < 10 * t)).2
      nlinarith
    linarith



theorem eventually_small_rankin_exponent_le (C : ℝ) :
    ∀ᶠ S : ℝ in atTop, ∀ v R : ℝ,
      S / (2 * Real.log S) ≤ v → R ≤ v / 200 →
      -v / 50 + C * S ^ (2 / 5 : ℝ) + R ≤ -v / 100 := by
  have hlarge : ∀ᶠ S : ℝ in atTop, 200 * C ≤ S ^ (7 / 20 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).eventually
      (eventually_ge_atTop (200 * C))
  filter_upwards [hlarge, eventually_rpow_le_log_range (3 / 4) (by norm_num),
    eventually_gt_atTop (0 : ℝ)] with S hlarge hroot hS
  intro v R hv hR
  have h := mul_le_mul_of_nonneg_right hlarge
    (le_of_lt (Real.rpow_pos_of_pos hS (2 / 5)))
  have heq : S ^ (7 / 20 : ℝ) * S ^ (2 / 5 : ℝ) = S ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hS]
    norm_num
  rw [heq] at h
  have hvroot := hroot.trans hv
  nlinarith

end Problem337

end

end OAI






namespace OAI
noncomputable section
open Filter Topology
open scoped BigOperators
namespace Problem337.DivisorMoment
open scoped Classical



theorem small_class_truncated_moment_bound (D r : ℝ) (hD : 1 ≤ D) (hr : 0 ≤ r) :
    ∀ᶠ S : ℝ in atTop, ∀ X Y : ℝ, ∀ N : ℕ,
      S / (2 * Real.log S) ≤ Real.log X →
      Real.log X ≤ D * S → Real.sqrt X ≤ Y → Y ≤ X →
      (N : ℝ) ≤ Real.exp (D * S) →
      (∑ h ∈ Finset.Icc 1 ⌊Y⌋₊ with
          DivisorClasses.SmallClass (N + h) S (Real.log X) Y,
        (truncatedDivisorCount X (N + h) : ℝ) ^ r) ≤
        2 * Y * Real.exp (-Real.log X / 100) := by
  obtain ⟨C, _hC, hclass⟩ := small_prime_selected_prefix_sum_bound
  obtain ⟨S0, hpoint⟩ := truncatedDivisorCount_shifted_uniform_subpower
    D r (1 / 200) hD hr (by norm_num)
  filter_upwards [hclass, eventually_small_rankin_exponent_le C,
    eventually_ge_atTop S0, eventually_ge_atTop (2 : ℝ)] with S hclass habs hS0 hS2
  intro X Y N hlo hhi hXY hYX hN
  have hSpos : 0 < S := by linarith
  have hlogS : 0 < Real.log S := Real.log_pos (by linarith)
  have hlogX : 0 < Real.log X := (by positivity : 0 < S / (2 * Real.log S)).trans_le hlo
  have hXnonneg : 0 ≤ X := (Real.sqrt_nonneg X).trans (hXY.trans hYX)
  have hX : 1 < X := (Real.log_pos_iff hXnonneg).mp hlogX
  have hXpos : 0 < X := by linarith
  have hsqrt1 : 1 ≤ Real.sqrt X := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hX.le
  have hY : 1 ≤ Y := hsqrt1.trans hXY
  have hYpos : 0 < Y := by linarith
  have hYlog : Real.log X / 2 ≤ Real.log Y := by
    have h := Real.log_le_log (Real.sqrt_pos.mpr hXpos) hXY
    simpa only [Real.log_sqrt hXnonneg] using h
  let A : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter
    (fun h => DivisorClasses.SmallClass (N + h) S (Real.log X) Y)
  have hA : A ⊆ Finset.Icc 1 ⌊Y⌋₊ := Finset.filter_subset _ _
  have hw : ∀ h ∈ A, (truncatedDivisorCount X (N + h) : ℝ) ^ r ≤
      Real.exp ((1 / 200 : ℝ) * Real.log X) := by
    intro h hh
    obtain ⟨hh1, hhY⟩ := Finset.mem_Icc.mp (hA hh)
    have hhYR : (h : ℝ) ≤ Y :=
      (by exact_mod_cast hhY : (h : ℝ) ≤ ⌊Y⌋₊).trans (Nat.floor_le hYpos.le)
    exact hpoint S hS0 X Y N h hX.le hlo hhi hN hh1 hhYR hYX
  have hpfx : ∀ h ∈ A, ∃ d p : ℕ, 0 < d ∧ 0 < p ∧ d ∣ N + h ∧
      (d : ℝ) ≤ Real.sqrt Y ∧ Real.sqrt Y < (d : ℝ) * p ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d → ℓ ≤ p) ∧
      Real.log (p : ℝ) < Real.log X ^ (15 / 16 : ℝ) ∧
      Real.log (p : ℝ) < 4 * Real.log S := by
    intro h hh
    obtain ⟨d, p, hpref, hplarge, hpsmall⟩ := (Finset.mem_filter.mp hh).2
    obtain ⟨hd, hp, hdvd, hdY, hcross, _hpdvd, hpf, _hrf⟩ := hpref
    exact ⟨d, p, hd, hp.pos, hdvd, hdY,
      by simpa only [Nat.cast_mul] using hcross, hpf, hplarge, hpsmall⟩
  have hbound := hclass (Real.log X) ((1 / 200 : ℝ) * Real.log X) Y hlo hY hYlog
    N A (fun n => (truncatedDivisorCount X n : ℝ) ^ r) hA hw hpfx
  have hexp := habs (Real.log X) ((1 / 200 : ℝ) * Real.log X) hlo
    (by ring_nf; exact le_rfl)
  exact hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
    (by positivity))

end Problem337.DivisorMoment

end

end OAI



namespace OAI
namespace Problem337.DivisorMoment



theorem summable_shifted_pow_geometric (r : ℕ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Summable (fun j : ℕ => ((j : ℝ) + 2) ^ r * ρ ^ j) := by
  have hn : ‖ρ‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hρ0] using hρ1
  have hbase := summable_pow_mul_geometric_of_norm_lt_one r hn
  have hshift := (summable_nat_add_iff 2).mpr hbase
  have hscaled := hshift.mul_left ((ρ ^ 2)⁻¹)
  apply hscaled.congr
  intro j
  simp only [Nat.cast_add, Nat.cast_ofNat, pow_add]
  field_simp



theorem local_factor_linear_bound (r : ℕ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ ρ →
      Summable (fun j : ℕ => ((j : ℝ) + 2) ^ r * x ^ (j + 1)) ∧
      (∑' j : ℕ, ((j : ℝ) + 2) ^ r * x ^ (j + 1)) ≤ C * x ∧
      Real.log (1 + ∑' j : ℕ, ((j : ℝ) + 2) ^ r * x ^ (j + 1)) ≤ C * x := by
  let A : ℝ := ∑' j : ℕ, ((j : ℝ) + 2) ^ r * ρ ^ j
  have hA0 : 0 ≤ A := tsum_nonneg (fun j => by positivity)
  have hsρ := summable_shifted_pow_geometric r hρ0 hρ1
  refine ⟨A + 1, by positivity, ?_⟩
  intro x hx0 hxρ
  have hle : ∀ j : ℕ, ((j : ℝ) + 2) ^ r * x ^ j ≤
      ((j : ℝ) + 2) ^ r * ρ ^ j := by
    intro j
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxρ j) (by positivity)
  have hsx : Summable (fun j : ℕ => ((j : ℝ) + 2) ^ r * x ^ j) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hle hsρ
  have hsum : (∑' j : ℕ, ((j : ℝ) + 2) ^ r * x ^ j) ≤ A :=
    Summable.tsum_le_tsum hle hsx hsρ
  have hsnext : Summable (fun j : ℕ => ((j : ℝ) + 2) ^ r * x ^ (j + 1)) := by
    simpa only [pow_succ, mul_assoc] using hsx.mul_right x
  have heq : (∑' j : ℕ, ((j : ℝ) + 2) ^ r * x ^ (j + 1)) =
      (∑' j : ℕ, ((j : ℝ) + 2) ^ r * x ^ j) * x := by
    simpa only [pow_succ, mul_assoc] using hsx.tsum_mul_right x
  have hbound : (∑' j : ℕ, ((j : ℝ) + 2) ^ r * x ^ (j + 1)) ≤ (A + 1) * x := by
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hsum.trans (by linarith)) hx0
  refine ⟨hsnext, hbound, ?_⟩
  have hnonneg : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 2) ^ r * x ^ (j + 1) :=
    tsum_nonneg (fun j => by positivity)
  have hlog := Real.log_le_sub_one_of_pos (by linarith :
    0 < 1 + ∑' j : ℕ, ((j : ℝ) + 2) ^ r * x ^ (j + 1))
  linarith


theorem local_factor_real_moment_bound (r : ℝ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ ρ →
      Summable (fun j : ℕ => ((j : ℝ) + 2) ^ r * x ^ (j + 1)) ∧
      (∑' j : ℕ, ((j : ℝ) + 2) ^ r * x ^ (j + 1)) ≤ C * x ∧
      Real.log (1 + ∑' j : ℕ, ((j : ℝ) + 2) ^ r * x ^ (j + 1)) ≤ C * x := by
  obtain ⟨R, hR⟩ := exists_nat_gt r
  obtain ⟨C, hC, hbound⟩ := local_factor_linear_bound R hρ0 hρ1
  refine ⟨C, hC, ?_⟩
  intro x hx0 hxρ
  obtain ⟨hsR, hsumR, _⟩ := hbound x hx0 hxρ
  have hle : ∀ j : ℕ, ((j : ℝ) + 2) ^ r * x ^ (j + 1) ≤
      ((j : ℝ) + 2) ^ R * x ^ (j + 1) := by
    intro j
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by have hj := Nat.cast_nonneg (α := ℝ) j; linarith) hR.le
  have hs : Summable (fun j : ℕ => ((j : ℝ) + 2) ^ r * x ^ (j + 1)) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hle hsR
  have hsum : (∑' j : ℕ, ((j : ℝ) + 2) ^ r * x ^ (j + 1)) ≤ C * x :=
    (Summable.tsum_le_tsum hle hs hsR).trans hsumR
  refine ⟨hs, hsum, ?_⟩
  have hnonneg : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 2) ^ r * x ^ (j + 1) :=
    tsum_nonneg (fun j => by positivity)
  have hlog := Real.log_le_sub_one_of_pos (by linarith :
    0 < 1 + ∑' j : ℕ, ((j : ℝ) + 2) ^ r * x ^ (j + 1))
  linarith



theorem divisor_local_factor_bound (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p σ : ℝ, 2 ≤ p → (3 / 4 : ℝ) ≤ σ →
      Summable (fun j : ℕ => ((j : ℝ) + 2) ^ r * (p ^ (-σ)) ^ (j + 1)) ∧
      Real.log (1 + ∑' j : ℕ, ((j : ℝ) + 2) ^ r * (p ^ (-σ)) ^ (j + 1)) ≤
        C * p ^ (-σ) := by
  let ρ : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  obtain ⟨C, hC, hbound⟩ := local_factor_real_moment_bound r hρ0 hρ1
  refine ⟨C, hC, ?_⟩
  intro p σ hp hσ
  have hx0 : 0 ≤ p ^ (-σ) := (Real.rpow_pos_of_pos (by linarith : 0 < p) _).le
  have hxρ : p ^ (-σ) ≤ ρ := by
    calc
      p ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp (by linarith)
      _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  obtain ⟨hs, _, hl⟩ := hbound (p ^ (-σ)) hx0 hxρ
  exact ⟨hs, hl⟩



theorem full_local_factor_bounds {r x B : ℝ} (hx : 0 ≤ x)
    (hs : Summable (fun j : ℕ => ((j : ℝ) + 2) ^ r * x ^ (j + 1)))
    (hlog : Real.log (1 + ∑' j : ℕ, ((j : ℝ) + 2) ^ r * x ^ (j + 1)) ≤ B) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ r * x ^ j) ∧
    Real.log (∑' j : ℕ, ((j : ℝ) + 1) ^ r * x ^ j) ≤ B ∧
    ∀ L : ℕ, Real.log (∑ j ∈ Finset.range (L + 1),
      ((j : ℝ) + 1) ^ r * x ^ j) ≤ B := by
  have hsfull : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ r * x ^ j) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hs
  have hfull : Real.log (∑' j : ℕ, ((j : ℝ) + 1) ^ r * x ^ j) ≤ B := by
    rw [hsfull.tsum_eq_zero_add]
    simpa only [Nat.cast_zero, zero_add, Real.one_rpow, pow_zero, one_mul,
      Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hlog
  refine ⟨hsfull, hfull, ?_⟩
  intro L
  have hpos : 0 < ∑ j ∈ Finset.range (L + 1), ((j : ℝ) + 1) ^ r * x ^ j := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, pow_zero, one_mul]
    have hn : 0 ≤ ∑ j ∈ Finset.range L, (((j + 1 : ℕ) : ℝ) + 1) ^ r * x ^ (j + 1) :=
      Finset.sum_nonneg (fun j _ => by positivity)
    linarith
  exact (Real.log_le_log hpos
    (hsfull.sum_le_tsum (Finset.range (L + 1)) (fun j _ => by positivity))).trans hfull




theorem divisor_full_local_factor_bound (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p σ : ℝ, 2 ≤ p → (3 / 4 : ℝ) ≤ σ →
      Summable (fun j : ℕ => ((j : ℝ) + 1) ^ r * (p ^ (-σ)) ^ j) ∧
      Real.log (∑' j : ℕ, ((j : ℝ) + 1) ^ r * (p ^ (-σ)) ^ j) ≤ C * p ^ (-σ) ∧
      ∀ L : ℕ, Real.log (∑ j ∈ Finset.range (L + 1),
        ((j : ℝ) + 1) ^ r * (p ^ (-σ)) ^ j) ≤ C * p ^ (-σ) := by
  obtain ⟨C, hC, hfactor⟩ := divisor_local_factor_bound r
  refine ⟨C, hC, ?_⟩
  intro p σ hp hσ
  obtain ⟨hs, hl⟩ := hfactor p σ hp hσ
  exact full_local_factor_bounds (Real.rpow_nonneg (by linarith) _) hs hl

end Problem337.DivisorMoment

end OAI




namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337



theorem uniform_divisor_smooth_rankin_bound (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β V : ℝ, 0 ≤ β → β ≤ 1 / 4 →
      ∀ N : ℕ, ∀ s : Finset ℕ,
      (∀ n ∈ s, n ∈ N.smoothNumbers) →
      (∀ n ∈ s, Real.exp V ≤ (n : ℝ)) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ r / (n : ℝ)) ≤
        Real.exp (-β * V + C * ∑ p ∈ N.primesBelow, (p : ℝ) ^ (β - 1)) := by
  obtain ⟨C, hC, hfactor⟩ := DivisorMoment.divisor_full_local_factor_bound (r : ℝ)
  refine ⟨C, hC, ?_⟩
  intro β V hβ hβquarter N s hs hlarge
  apply divisor_smooth_rankin_log_bound r hβ (by linarith) N s hs hlarge
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
  have h := (hfactor (p : ℝ) (1 - β) hp2 (by linarith)).2.1
  have hexp : -(1 - β) = β - 1 := by ring
  simpa only [divisorEulerFactor, Nat.cast_add, Nat.cast_one, Real.rpow_natCast, hexp] using h



theorem prime_rpow_sum_le_exp_mul_reciprocals {β W : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) (hN : (N : ℝ) ≤ Real.exp W) :
    (∑ p ∈ N.primesBelow, (p : ℝ) ^ (β - 1)) ≤
      Real.exp (β * W) * ∑ p ∈ N.primesBelow, (1 : ℝ) / (p : ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).pos
  have hpN : (p : ℝ) ≤ N := by exact_mod_cast (Nat.lt_of_mem_primesBelow hp).le
  have hpow := Real.rpow_le_rpow (le_of_lt hpR) (hpN.trans hN) hβ
  rw [← Real.exp_mul] at hpow
  rw [Real.rpow_sub_one (ne_of_gt hpR)]
  have h := div_le_div_of_nonneg_right hpow (le_of_lt hpR)
  simpa only [mul_comm W β, mul_one_div] using h




theorem uniform_divisor_smooth_rankin_reciprocal_bound (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β V W : ℝ, 0 ≤ β → β ≤ 1 / 4 →
      ∀ N : ℕ, (N : ℝ) ≤ Real.exp W → ∀ s : Finset ℕ,
      (∀ n ∈ s, n ∈ N.smoothNumbers) →
      (∀ n ∈ s, Real.exp V ≤ (n : ℝ)) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ r / (n : ℝ)) ≤
        Real.exp (-β * V + C * Real.exp (β * W) *
          ∑ p ∈ N.primesBelow, (1 : ℝ) / (p : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := uniform_divisor_smooth_rankin_bound r
  refine ⟨C, hC, ?_⟩
  intro β V W hβ hβquarter N hN s hs hlarge
  refine (hbound β V hβ hβquarter N s hs hlarge).trans (Real.exp_le_exp.mpr ?_)
  have h := mul_le_mul_of_nonneg_left (prime_rpow_sum_le_exp_mul_reciprocals hβ N hN) hC.le
  nlinarith

theorem rankin_band_negative_exponent {v t : ℝ} (ht : t ≠ 0) :
    -(Real.log (v / t) / (10 * t)) * (v / 5) =
      -(v / t) * Real.log (v / t) / 50 := by
  field_simp
  ring

theorem rankin_band_positive_exponent {v t : ℝ} (ht : 0 < t) (hv : 0 < v) :
    Real.exp ((Real.log (v / t) / (10 * t)) * (2 * t)) =
      (v / t) ^ (1 / 5 : ℝ) := by
  rw [Real.rpow_def_of_pos (div_pos hv ht)]
  congr 1
  field_simp
  ring

theorem log_one_add_two_mul_le (t : ℝ) (ht : 1 ≤ t) :
    Real.log (1 + 2 * t) ≤ 2 * Real.log (2 * t) := by
  have htpos : 0 < 2 * t := by linarith
  have hbound : 1 + 2 * t ≤ (2 * t) ^ 2 := by nlinarith
  have h := Real.log_le_log (show 0 < 1 + 2 * t by linarith) hbound
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

end Problem337

end

end OAI



namespace OAI
noncomputable section
open Filter Finset Set MeasureTheory
open scoped Topology BigOperators

namespace Problem337


theorem nat_rpow_series_le {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, (n : ℝ) ^ (-s)) ≤ 1 + 1 / (s - 1) := by
  have hsneg : -s < -1 := by linarith
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) :=
    Real.summable_nat_rpow.mpr hsneg
  have hsumshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s)) :=
    (summable_nat_add_iff 1).mpr hsum
  have htail : (∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-s)) ≤ 1 / (s - 1) := by
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Ici (1 : ℝ)) := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow_of_nonpos (by have hx1 : 1 ≤ x := hx; linarith) hxy (by linarith)
    have h := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-s)) 1
      (by simpa using hanti)
      (integrableOn_Ioi_rpow_of_lt hsneg (by norm_num))
      (by
        intro x hx
        apply Real.rpow_nonneg
        have hx1 : (1 : ℝ) < x := by simpa using hx
        linarith)
    rw [integral_Ioi_rpow_of_lt hsneg (by norm_num)] at h
    convert h using 1
    norm_num
    rw [show -s + 1 = -(s - 1) by ring, div_neg]
    ring
  rw [hsum.tsum_eq_zero_add, hsumshift.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Nat.cast_one, Real.zero_rpow (by linarith : -s ≠ 0),
    Real.one_rpow, zero_add]
  exact add_le_add_right htail 1


theorem prime_rpow_sum_le_log_zeta_bound (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {s : ℝ} (hs : 1 < s) :
    (∑ p ∈ P, (p : ℝ) ^ (-s)) ≤ Real.log (1 + 1 / (s - 1)) := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ (-s)
      map_one' := by simp
      map_mul' := by
        intro m n
        simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }
  have hsum : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hprod : (∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹) ≤ 1 + 1 / (s - 1) := by
    calc
      (∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹) =
          ∑' n : Nat.factoredNumbers P, (n.val : ℝ) ^ (-s) := by
        simpa [f, Finset.filter_true_of_mem hP] using
          (EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hsum P)
      _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) :=
        Summable.tsum_subtype_le _ _ (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _) hsum
      _ ≤ 1 + 1 / (s - 1) := nat_rpow_series_le hs
  have hfactor : ∀ p ∈ P, 0 < 1 - (p : ℝ) ^ (-s) := by
    intro p hp
    apply sub_pos.mpr
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (hP p hp).one_lt) (by linarith)
  calc
    (∑ p ∈ P, (p : ℝ) ^ (-s)) ≤ ∑ p ∈ P, Real.log ((1 - (p : ℝ) ^ (-s))⁻¹) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Real.log_inv]
      have := Real.log_le_sub_one_of_pos (hfactor p hp)
      linarith
    _ = Real.log (∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹) := by
      apply (Real.log_prod _).symm
      intro p hp
      exact inv_ne_zero (ne_of_gt (hfactor p hp))
    _ ≤ Real.log (1 + 1 / (s - 1)) :=
      Real.log_le_log (Finset.prod_pos (fun p hp => inv_pos.mpr (hfactor p hp))) hprod


theorem prime_reciprocal_sum_le (P : Finset ℕ) (T : ℝ) (hT : 2 ≤ T)
    (hP : ∀ p ∈ P, p.Prime) (hcap : ∀ p ∈ P, (p : ℝ) ≤ T) :
    (∑ p ∈ P, 1 / (p : ℝ)) ≤ Real.exp 1 * Real.log (1 + Real.log T) := by
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  let s : ℝ := 1 + 1 / Real.log T
  have hs : 1 < s := by
    dsimp [s]
    have : 0 < 1 / Real.log T := one_div_pos.mpr hlogT
    linarith
  have hterm : ∀ p ∈ P, 1 / (p : ℝ) ≤ Real.exp 1 * (p : ℝ) ^ (-s) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    have hpdelta : (p : ℝ) ^ (1 / Real.log T) ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos hp0]
      apply Real.exp_le_exp.mpr
      have hlog := Real.log_le_log hp0 (hcap p hp)
      have := (div_le_one hlogT).2 hlog
      simpa only [div_eq_mul_inv, one_mul] using this
    have hpow : (p : ℝ) ^ s ≤ Real.exp 1 * (p : ℝ) := by
      dsimp [s]
      rw [Real.rpow_add hp0, Real.rpow_one]
      nlinarith
    rw [Real.rpow_neg hp0.le, ← div_eq_mul_inv]
    exact (div_le_div_iff₀ hp0 (Real.rpow_pos_of_pos hp0 s)).2 (by simpa using hpow)
  calc
    (∑ p ∈ P, 1 / (p : ℝ)) ≤ ∑ p ∈ P, Real.exp 1 * (p : ℝ) ^ (-s) :=
      Finset.sum_le_sum hterm
    _ = Real.exp 1 * ∑ p ∈ P, (p : ℝ) ^ (-s) := by rw [Finset.mul_sum]
    _ ≤ Real.exp 1 * Real.log (1 + 1 / (s - 1)) :=
      mul_le_mul_of_nonneg_left (prime_rpow_sum_le_log_zeta_bound P hP hs) (Real.exp_pos 1).le
    _ = Real.exp 1 * Real.log (1 + Real.log T) := by
      simp [s]


theorem prime_weighted_reciprocal_sum_le (P : Finset ℕ) (T δ : ℝ)
    (hT : 2 ≤ T) (hδ : 0 ≤ δ) (hP : ∀ p ∈ P, p.Prime)
    (hcap : ∀ p ∈ P, (p : ℝ) ≤ T) :
    (∑ p ∈ P, (p : ℝ) ^ (-1 + δ)) ≤
      T ^ δ * Real.exp 1 * Real.log (1 + Real.log T) := by
  have hterm : ∀ p ∈ P, (p : ℝ) ^ (-1 + δ) ≤ T ^ δ * (1 / (p : ℝ)) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    rw [Real.rpow_add hp0, Real.rpow_neg_one]
    have hpow := Real.rpow_le_rpow hp0.le (hcap p hp) hδ
    simpa only [one_div, mul_comm] using mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hp0.le)
  calc
    (∑ p ∈ P, (p : ℝ) ^ (-1 + δ)) ≤ ∑ p ∈ P, T ^ δ * (1 / (p : ℝ)) :=
      Finset.sum_le_sum hterm
    _ = T ^ δ * (∑ p ∈ P, 1 / (p : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ T ^ δ * (Real.exp 1 * Real.log (1 + Real.log T)) :=
      mul_le_mul_of_nonneg_left (prime_reciprocal_sum_le P T hT hP hcap)
        (Real.rpow_nonneg (by linarith) _)
    _ = T ^ δ * Real.exp 1 * Real.log (1 + Real.log T) := by ring

end Problem337

end

end OAI




namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337


theorem uniform_divisor_smooth_rankin_loglog_bound (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ β V W : ℝ, 0 ≤ β → β ≤ 1 / 4 → 1 ≤ W →
      ∀ N : ℕ, (∀ p ∈ N.primesBelow, (p : ℝ) ≤ Real.exp W) → ∀ s : Finset ℕ,
      (∀ n ∈ s, n ∈ N.smoothNumbers) →
      (∀ n ∈ s, Real.exp V ≤ (n : ℝ)) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ r / (n : ℝ)) ≤
        Real.exp (-β * V + C * Real.exp (β * W) * Real.log (1 + W)) := by
  obtain ⟨C, hC, hbound⟩ := uniform_divisor_smooth_rankin_bound r
  refine ⟨C * Real.exp 1, by positivity, ?_⟩
  intro β V W hβ hβquarter hW N hN s hs hlarge
  have hT : 2 ≤ Real.exp W := by
    have := Real.add_one_le_exp W
    linarith
  have hprime := prime_weighted_reciprocal_sum_le N.primesBelow (Real.exp W) β hT hβ
    (fun p hp => Nat.prime_of_mem_primesBelow hp)
    hN
  rw [Real.log_exp, ← Real.exp_mul] at hprime
  simp only [show -1 + β = β - 1 by ring, mul_comm W β] at hprime
  refine (hbound β V hβ hβquarter N s hs hlarge).trans (Real.exp_le_exp.mpr ?_)
  have h := mul_le_mul_of_nonneg_left hprime hC.le
  nlinarith



theorem divisor_rankin_intermediate_band (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v t : ℝ, 1 ≤ t → t ≤ v →
      Real.log (v / t) / (10 * t) ≤ 1 / 4 →
      ∀ N : ℕ, (∀ p ∈ N.primesBelow, (p : ℝ) ≤ Real.exp (2 * t)) → ∀ s : Finset ℕ,
      (∀ n ∈ s, n ∈ N.smoothNumbers) →
      (∀ n ∈ s, Real.exp (v / 5) ≤ (n : ℝ)) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ r / (n : ℝ)) ≤
        Real.exp (-(v / t) * Real.log (v / t) / 50 +
          C * (v / t) ^ (1 / 5 : ℝ) * Real.log (2 * t)) := by
  obtain ⟨C, hC, hbound⟩ := uniform_divisor_smooth_rankin_loglog_bound r
  refine ⟨2 * C, by positivity, ?_⟩
  intro v t ht htv hβquarter N hN s hs hlarge
  have htpos : 0 < t := by linarith
  have hvpos : 0 < v := by linarith
  have hQ : 1 ≤ v / t := (one_le_div htpos).mpr htv
  have hβ : 0 ≤ Real.log (v / t) / (10 * t) :=
    div_nonneg (Real.log_nonneg hQ) (by positivity)
  have h := hbound (Real.log (v / t) / (10 * t)) (v / 5) (2 * t)
    hβ hβquarter (by linarith) N hN s hs hlarge
  rw [rankin_band_negative_exponent (ne_of_gt htpos),
    rankin_band_positive_exponent htpos hvpos] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hlog := mul_le_mul_of_nonneg_left (log_one_add_two_mul_le t ht)
    (mul_nonneg hC.le (Real.rpow_nonneg (le_of_lt (div_pos hvpos htpos)) (1 / 5 : ℝ)))
  nlinarith


theorem divisor_rankin_intermediate_band_of_prime_divisors (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v t : ℝ, 1 ≤ t → t ≤ v →
      Real.log (v / t) / (10 * t) ≤ 1 / 4 →
      ∀ s : Finset ℕ,
      (∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ Real.exp (2 * t)) →
      (∀ n ∈ s, Real.exp (v / 5) ≤ (n : ℝ)) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ r / (n : ℝ)) ≤
        Real.exp (-(v / t) * Real.log (v / t) / 50 +
          C * (v / t) ^ (1 / 5 : ℝ) * Real.log (2 * t)) := by
  obtain ⟨C, hC, hbound⟩ := divisor_rankin_intermediate_band r
  refine ⟨C, hC, ?_⟩
  intro v t ht htv hβ s hprimes hlarge
  let N : ℕ := ⌊Real.exp (2 * t)⌋₊ + 1
  have hcap : ∀ p ∈ N.primesBelow, (p : ℝ) ≤ Real.exp (2 * t) := by
    intro p hp
    have hpN := Nat.lt_of_mem_primesBelow hp
    have hpfloor : p ≤ ⌊Real.exp (2 * t)⌋₊ := by dsimp [N] at hpN; omega
    exact (show (p : ℝ) ≤ (⌊Real.exp (2 * t)⌋₊ : ℕ) by exact_mod_cast hpfloor).trans
      (Nat.floor_le (le_of_lt (Real.exp_pos _)))
  have hsmooth : ∀ n ∈ s, n ∈ N.smoothNumbers := by
    intro n hn
    apply Nat.mem_smoothNumbers'.mpr
    intro p hp hpn
    exact Nat.lt_succ_of_le (Nat.le_floor (hprimes n hn p hp hpn))
  exact hbound v t ht htv hβ N hcap s hsmooth hlarge

end Problem337

end

end OAI




namespace OAI
open scoped BigOperators

namespace Problem337.DivisorMoment


theorem sum_le_shifted_divisor_majorant_real_cutoff
    (N : ℕ) (Y : ℝ) (H D : Finset ℕ) (w a : ℕ → ℝ) (hY : 0 ≤ Y)
    (hH : H ⊆ Finset.Icc 1 ⌊Y⌋₊)
    (hassign : ∀ h ∈ H, ∃ d ∈ D, d ∣ N + h ∧ w h ≤ a d)
    (ha : ∀ d ∈ D, 0 ≤ a d)
    (hD : ∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ Y) :
    (∑ h ∈ H, w h) ≤ 2 * Y * ∑ d ∈ D, a d / d := by
  classical
  let A := H.image (fun h => N + h)
  have hA : A ⊆ Finset.Ioc N (N + ⌊Y⌋₊) := by
    intro n hn
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hh1, hhY⟩ := Finset.mem_Icc.mp (hH hh)
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hassignA : ∀ n ∈ A, ∃ d ∈ D, d ∣ n ∧ w (n - N) ≤ a d := by
    intro n hn
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hn
    simpa only [Nat.add_sub_cancel_left] using hassign h hh
  have hsum : (∑ n ∈ A, w (n - N)) = ∑ h ∈ H, w h := by
    dsimp [A]
    rw [Finset.sum_image (fun a _ b _ h => Nat.add_left_cancel h)]
    simp only [Nat.add_sub_cancel_left]
  have h := sum_le_divisor_majorant_real_cutoff N Y A D (fun n => w (n - N)) a
    hY hA hassignA ha hD
  rwa [hsum] at h




theorem intermediate_prime_class_bound (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Y v t R : ℝ) (H : Finset ℕ) (w : ℕ → ℝ),
      0 ≤ Y → 1 ≤ t → t ≤ v → Real.log (v / t) / (10 * t) ≤ 1 / 4 →
      H ⊆ Finset.Icc 1 ⌊Y⌋₊ →
      (∀ h ∈ H, ∃ d : ℕ, d ∣ N + h ∧ (d : ℝ) ≤ Y ∧
        Real.exp (v / 5) ≤ (d : ℝ) ∧
        (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.exp (2 * t)) ∧
        w h ≤ Real.exp R * (d.divisors.card : ℝ) ^ r) →
      (∑ h ∈ H, w h) ≤ 2 * Y *
        Real.exp (R - (v / t) * Real.log (v / t) / 50 +
          C * (v / t) ^ (1 / 5 : ℝ) * Real.log (2 * t)) := by
  classical
  obtain ⟨C, hC, hRankin⟩ := Problem337.divisor_rankin_intermediate_band r
  refine ⟨C, hC, ?_⟩
  intro N Y v t R H w hY ht htv hβ hH hprefix
  let K : ℕ := ⌊Real.exp (2 * t)⌋₊ + 1
  let D : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter
    (fun d => Real.exp (v / 5) ≤ (d : ℝ) ∧ d ∈ K.smoothNumbers)
  have hK : ∀ p ∈ K.primesBelow, (p : ℝ) ≤ Real.exp (2 * t) := by
    intro p hp
    have hpK := Nat.lt_of_mem_primesBelow hp
    have hpFloor : p ≤ ⌊Real.exp (2 * t)⌋₊ := by dsimp [K] at hpK; omega
    exact (Nat.cast_le.mpr hpFloor).trans (Nat.floor_le (Real.exp_pos _).le)
  have hD : ∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ Y := by
    intro d hd
    have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    exact ⟨by omega, (Nat.cast_le.mpr hdI.2).trans (Nat.floor_le hY)⟩
  have hassign : ∀ h ∈ H, ∃ d ∈ D, d ∣ N + h ∧
      w h ≤ Real.exp R * (d.divisors.card : ℝ) ^ r := by
    intro h hh
    obtain ⟨d, hdvd, hdY, hdlarge, hdprime, hdw⟩ := hprefix h hh
    have hdposR : (0 : ℝ) < d := (Real.exp_pos _).trans_le hdlarge
    have hdpos : 0 < d := by exact_mod_cast hdposR
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by omega, Nat.le_floor hdY⟩, hdlarge, ?_⟩, hdvd, hdw⟩
    apply Nat.mem_smoothNumbers'.mpr
    intro p hp hpd
    have hpFloor : p ≤ ⌊Real.exp (2 * t)⌋₊ := Nat.le_floor (hdprime p hp hpd)
    dsimp [K]
    omega
  have hcount := sum_le_shifted_divisor_majorant_real_cutoff N Y H D w
    (fun d => Real.exp R * (d.divisors.card : ℝ) ^ r) hY hH hassign
    (fun d _ => by positivity) hD
  have hrank := hRankin v t ht htv hβ K hK D
    (fun d hd => (Finset.mem_filter.mp hd).2.2)
    (fun d hd => (Finset.mem_filter.mp hd).2.1)
  calc
    (∑ h ∈ H, w h) ≤ 2 * Y *
        ∑ d ∈ D, (Real.exp R * (d.divisors.card : ℝ) ^ r) / d := hcount
    _ = 2 * Y * (Real.exp R * ∑ d ∈ D, (d.divisors.card : ℝ) ^ r / d) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ ≤ 2 * Y * (Real.exp R * Real.exp (-(v / t) * Real.log (v / t) / 50 +
          C * (v / t) ^ (1 / 5 : ℝ) * Real.log (2 * t))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrank (Real.exp_pos _).le)
        (by positivity)
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring


theorem intermediate_prime_class_bound_real (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Y v t R : ℝ) (H : Finset ℕ) (w : ℕ → ℝ),
      0 ≤ Y → 1 ≤ t → t ≤ v → Real.log (v / t) / (10 * t) ≤ 1 / 4 →
      H ⊆ Finset.Icc 1 ⌊Y⌋₊ →
      (∀ h ∈ H, ∃ d : ℕ, d ∣ N + h ∧ (d : ℝ) ≤ Y ∧
        Real.exp (v / 5) ≤ (d : ℝ) ∧
        (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.exp (2 * t)) ∧
        w h ≤ Real.exp R * (d.divisors.card : ℝ) ^ r) →
      (∑ h ∈ H, w h) ≤ 2 * Y *
        Real.exp (R - (v / t) * Real.log (v / t) / 50 +
          C * (v / t) ^ (1 / 5 : ℝ) * Real.log (2 * t)) := by
  obtain ⟨C, hC, hbound⟩ := intermediate_prime_class_bound ⌈r⌉₊
  refine ⟨C, hC, ?_⟩
  intro N Y v t R H w hY ht htv hβ hH hprefix
  apply hbound N Y v t R H w hY ht htv hβ hH
  intro h hh
  obtain ⟨d, hdvd, hdY, hdlarge, hdprime, hdw⟩ := hprefix h hh
  refine ⟨d, hdvd, hdY, hdlarge, hdprime, hdw.trans ?_⟩
  have hdposR : (0 : ℝ) < d := (Real.exp_pos _).trans_le hdlarge
  have hdne : d ≠ 0 := by exact_mod_cast (ne_of_gt hdposR)
  have hcard : (1 : ℝ) ≤ d.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hdne⟩
  have hpow := Real.rpow_le_rpow_of_exponent_le hcard (Nat.le_ceil r)
  rw [Real.rpow_natCast] at hpow
  exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le



theorem intermediate_prime_class_sqrt_bound (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Y v t R : ℝ) (H : Finset ℕ) (w : ℕ → ℝ),
      1 ≤ Y → 1 ≤ t → t ≤ v → Real.log (v / t) / (10 * t) ≤ 1 / 4 →
      H ⊆ Finset.Icc 1 ⌊Y⌋₊ →
      (∀ h ∈ H, ∃ d : ℕ, d ∣ N + h ∧ (d : ℝ) ≤ Real.sqrt Y ∧
        Real.exp (v / 5) ≤ (d : ℝ) ∧
        (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.exp (2 * t)) ∧
        w h ≤ Real.exp R * (d.divisors.card : ℝ) ^ r) →
      (∑ h ∈ H, w h) ≤ 2 * Y *
        Real.exp (R - (v / t) * Real.log (v / t) / 50 +
          C * (v / t) ^ (1 / 5 : ℝ) * Real.log (2 * t)) := by
  obtain ⟨C, hC, hbound⟩ := intermediate_prime_class_bound_real r
  refine ⟨C, hC, ?_⟩
  intro N Y v t R H w hY ht htv hβ hH hprefix
  apply hbound N Y v t R H w (by linarith) ht htv hβ hH
  intro h hh
  obtain ⟨d, hdvd, hdY, hdlarge, hdprime, hdw⟩ := hprefix h hh
  exact ⟨d, hdvd, hdY.trans (Real.sqrt_le_self_iff.mpr (Or.inr hY)),
    hdlarge, hdprime, hdw⟩

end Problem337.DivisorMoment

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


theorem rankin_band_exponent_admissible (S v t : ℝ)
    (hS : 1 < S) (ht : 1 ≤ t) (htv : t ≤ v)
    (hv : v ≤ S ^ 2) (hlow : 4 * Real.log S ≤ t) :
    Real.log (v / t) / (10 * t) ≤ 1 / 4 := by
  have hSpos : 0 < S := by linarith
  have htpos : 0 < t := by linarith
  have hvpos : 0 < v := by linarith
  have hquot : v / t ≤ S ^ 2 := by
    apply (div_le_iff₀ htpos).mpr
    nlinarith [sq_nonneg S]
  have hlog := Real.log_le_log (div_pos hvpos htpos) hquot
  rw [Real.log_pow] at hlog
  apply (div_le_iff₀ (by positivity : 0 < 10 * t)).mpr
  nlinarith


theorem divisor_rankin_intermediate_band_of_scale (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S v t : ℝ, 1 < S → 1 ≤ t → t ≤ v →
      v ≤ S ^ 2 → 4 * Real.log S ≤ t → ∀ s : Finset ℕ,
      (∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ Real.exp (2 * t)) →
      (∀ n ∈ s, Real.exp (v / 5) ≤ (n : ℝ)) →
      (∑ n ∈ s, (n.divisors.card : ℝ) ^ r / (n : ℝ)) ≤
        Real.exp (-(v / t) * Real.log (v / t) / 50 +
          C * (v / t) ^ (1 / 5 : ℝ) * Real.log (2 * t)) := by
  obtain ⟨C, hC, hbound⟩ := divisor_rankin_intermediate_band_of_prime_divisors r
  refine ⟨C, hC, ?_⟩
  intro S v t hS ht htv hv hlow s hprime hlarge
  exact hbound v t ht htv (rankin_band_exponent_admissible S v t hS ht htv hv hlow)
    s hprime hlarge

end Problem337

end

end OAI






namespace OAI
open scoped BigOperators Topology
open Filter

namespace Problem337.DivisorMoment



def IntermediatePrefixWitness (n d p : ℕ) (Y v t : ℝ) : Prop :=
  d ∣ n ∧ (d : ℝ) ≤ Real.sqrt Y ∧ Real.sqrt Y < (d : ℝ) * p ∧ p.Prime ∧
  Real.log (p : ℝ) < v ^ (15 / 16 : ℝ) ∧
  t ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 2 * t ∧
  (∀ q : ℕ, q.Prime → q ∣ d → q ≤ p) ∧
  (∀ q ∈ (n / d).primeFactorsList, p ≤ q)




theorem intermediate_selected_prefix_moment_bound (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (X Y v t W : ℝ) (H : Finset ℕ),
      1 < X → Real.log X = v → 1 ≤ Y → v / 2 ≤ Real.log Y →
      1 ≤ t → t ≤ v → Real.log (v / t) / (10 * t) ≤ 1 / 4 →
      v ^ (15 / 16 : ℝ) ≤ v / 20 → v ≤ W →
      H ⊆ Finset.Icc 1 ⌊Y⌋₊ →
      (∀ h ∈ H, Real.log ((N + h : ℕ) : ℝ) ≤ W) →
      (∀ h ∈ H, ∃ d p : ℕ, IntermediatePrefixWitness (N + h) d p Y v t) →
      (∑ h ∈ H, (truncatedDivisorCount X (N + h) : ℝ) ^ r) ≤ 2 * Y *
        Real.exp (r * ((1 + Real.log (W / v)) * v / t) -
          (v / t) * Real.log (v / t) / 50 +
          C * (v / t) ^ (1 / 5 : ℝ) * Real.log (2 * t)) := by
  obtain ⟨C, hC, hbound⟩ := intermediate_prime_class_sqrt_bound r
  refine ⟨C, hC, ?_⟩
  intro N X Y v t W H hX hXv hY hYlog ht htv hβ hsmall hvW hH hNW hpfx
  apply hbound N Y v t (r * ((1 + Real.log (W / v)) * v / t)) H
    (fun h => (truncatedDivisorCount X (N + h) : ℝ) ^ r)
    hY ht htv hβ hH
  intro h hh
  obtain ⟨d, p, hdvd, hdY, hcross, hp, hplog, htp, hpt, hdfactors, hqfactors⟩ := hpfx h hh
  have hnpos : 0 < N + h := by
    have hh1 := (Finset.mem_Icc.mp (hH hh)).1
    omega
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hnpos
  have hdposR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hplarge : Real.exp (v / 5) < (d : ℝ) :=
    PrimePrefixSize.exp_prefix_lower hdposR hppos (by linarith)
      hYlog hcross hplog hsmall
  have hpcap : (p : ℝ) ≤ Real.exp (2 * t) := by
    calc
      (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hppos).symm
      _ ≤ _ := Real.exp_le_exp.mpr hpt
  have hlowp : Real.exp t ≤ (p : ℝ) := by
    calc
      Real.exp t ≤ Real.exp (Real.log (p : ℝ)) := Real.exp_le_exp.mpr htp
      _ = _ := Real.exp_log hppos
  refine ⟨d, hdvd, hdY, hplarge.le, ?_, ?_⟩
  · intro q hq hqd
    exact (Nat.cast_le.mpr (hdfactors q hq hqd)).trans hpcap
  · have hmoment := truncatedDivisorCount_prefix_moment_bound X (Real.exp t) W r
      (Nat.ne_of_gt hnpos) hdvd hX (Real.one_lt_exp_iff.mpr (by linarith))
      (by simpa only [hXv] using hvW) (hNW h hh) hr (by
        intro q hq
        exact hlowp.trans (Nat.cast_le.mpr (hqfactors q hq)))
    simpa only [Real.log_exp, hXv, mul_comm] using hmoment



theorem eventually_intermediate_selected_prefix_moment_bound (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ S : ℝ in atTop,
      ∀ (N : ℕ) (X Y v t W : ℝ) (H : Finset ℕ),
      1 < X → Real.log X = v → 1 ≤ Y → v / 2 ≤ Real.log Y →
      S / (2 * Real.log S) ≤ v → v ≤ S ^ 2 →
      1 ≤ t → t ≤ v → 4 * Real.log S ≤ t → v ≤ W →
      H ⊆ Finset.Icc 1 ⌊Y⌋₊ →
      (∀ h ∈ H, Real.log ((N + h : ℕ) : ℝ) ≤ W) →
      (∀ h ∈ H, ∃ d p : ℕ, IntermediatePrefixWitness (N + h) d p Y v t) →
      (∑ h ∈ H, (truncatedDivisorCount X (N + h) : ℝ) ^ r) ≤ 2 * Y *
        Real.exp (r * ((1 + Real.log (W / v)) * v / t) -
          (v / t) * Real.log (v / t) / 50 +
          C * (v / t) ^ (1 / 5 : ℝ) * Real.log (2 * t)) := by
  obtain ⟨C, hC, hbound⟩ := intermediate_selected_prefix_moment_bound r hr
  obtain ⟨V, hV⟩ := eventually_atTop.mp PrimePrefixSize.eventually_fifteen_sixteenths_small
  refine ⟨C, hC, ?_⟩
  filter_upwards [PrimePrefixSize.eventually_uniform_lower_scale V,
    eventually_gt_atTop (1 : ℝ)] with S hS hSone
  intro N X Y v t W H hX hXv hY hYlog hvlow hvhigh ht htv htlow hvW hH hNW hpfx
  exact hbound N X Y v t W H hX hXv hY hYlog ht htv
    (Problem337.rankin_band_exponent_admissible S v t hSone ht htv hvhigh htlow)
    (hV v (hS v hvlow)) hvW hH hNW hpfx

end Problem337.DivisorMoment

end OAI



namespace OAI
noncomputable section
open Filter
open scoped Topology

namespace Problem337.DivisorMoment



theorem tendsto_loglog_coefficient (r K : ℝ) :
    Tendsto (fun v : ℝ => r * (K + Real.log (Real.log v)) / Real.log v)
      atTop (𝓝 0) := by
  have hc : Tendsto (fun v : ℝ => K / Real.log v) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hl : Tendsto (fun v : ℝ => Real.log (Real.log v) / Real.log v) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).tendsto_div_nhds_zero
  have hh := (hc.add hl).const_mul r
  simp only [add_zero, mul_zero] at hh
  convert hh using 1
  ext v
  ring


theorem eventually_intermediate_band_decay (r C K : ℝ) (hr : 0 ≤ r) (hC : 0 ≤ C) :
    ∀ᶠ v : ℝ in atTop, ∀ Q t B : ℝ,
      v ^ (1 / 16 : ℝ) ≤ Q → 0 < t → t ≤ v →
      B ≤ K + Real.log (Real.log v) →
      r * B * Q - Q * Real.log Q / 50 +
        C * Q ^ (1 / 5 : ℝ) * Real.log (2 * t) ≤ -Q * Real.log Q / 100 := by
  have hsmall : ∀ᶠ v : ℝ in atTop,
      r * (K + Real.log (Real.log v)) / Real.log v ≤ (1 / 3200 : ℝ) :=
    (tendsto_loglog_coefficient r K).eventually (eventually_le_nhds (by norm_num))
  have hpower : ∀ᶠ v : ℝ in atTop,
      6400 * C ≤ (v ^ (1 / 16 : ℝ)) ^ (4 / 5 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16))).eventually
        (eventually_ge_atTop (6400 * C))
  filter_upwards [hsmall, hpower, eventually_ge_atTop (2 : ℝ)] with v hvsmall hvpower hv2
  intro Q t B hQ ht htv hB
  have hvpos : 0 < v := by linarith
  have hvlog : 0 < Real.log v := Real.log_pos (by linarith)
  have hvrootpos : 0 < v ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hvpos _
  have hQpos : 0 < Q := hvrootpos.trans_le hQ
  have hQlog : (1 / 16 : ℝ) * Real.log v ≤ Real.log Q := by
    calc
      _ = Real.log (v ^ (1 / 16 : ℝ)) := (Real.log_rpow hvpos _).symm
      _ ≤ Real.log Q := Real.log_le_log hvrootpos hQ
  have hlogQpos : 0 < Real.log Q := by nlinarith
  have hBsmall : r * B ≤ Real.log Q / 200 := by
    have hh := (div_le_iff₀ hvlog).mp hvsmall
    have hb' : r * B ≤ r * (K + Real.log (Real.log v)) :=
      mul_le_mul_of_nonneg_left hB hr
    nlinarith
  have hlogtwo : Real.log 2 ≤ Real.log v :=
    Real.log_le_log (by norm_num) hv2
  have htlog : Real.log (2 * t) ≤ 32 * Real.log Q := by
    have hh : Real.log (2 * t) ≤ Real.log (2 * v) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by norm_num) hvpos.ne'] at hh
    nlinarith
  have hQpower : 6400 * C ≤ Q ^ (4 / 5 : ℝ) :=
    hvpower.trans (Real.rpow_le_rpow hvrootpos.le hQ (by norm_num))
  have hQfifth : 0 ≤ Q ^ (1 / 5 : ℝ) := (Real.rpow_pos_of_pos hQpos _).le
  have hQpowers : Q ^ (4 / 5 : ℝ) * Q ^ (1 / 5 : ℝ) = Q := by
    rw [← Real.rpow_add hQpos]
    norm_num
  have hscale : 6400 * C * Q ^ (1 / 5 : ℝ) ≤ Q := by
    nlinarith [mul_le_mul_of_nonneg_right hQpower hQfifth]
  have herror : C * Q ^ (1 / 5 : ℝ) * Real.log (2 * t) ≤ Q * Real.log Q / 200 := by
    have hll := mul_le_mul_of_nonneg_left htlog (mul_nonneg hC hQfifth)
    have hss := mul_le_mul_of_nonneg_right hscale hlogQpos.le
    nlinarith
  have hmain := mul_le_mul_of_nonneg_right hBsmall hQpos.le
  nlinarith



theorem eventually_uniform_intermediate_band_decay (E r C : ℝ)
    (hE : 2 ≤ E) (hr : 0 ≤ r) (hC : 0 ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ v t : ℝ,
      S / (2 * Real.log S) ≤ v → 0 < t → t ≤ v ^ (15 / 16 : ℝ) →
      r * (1 + Real.log (E * S / v)) * (v / t) -
        (v / t) * Real.log (v / t) / 50 +
        C * (v / t) ^ (1 / 5 : ℝ) * Real.log (2 * t) ≤
          -(v / t) * Real.log (v / t) / 100 := by
  obtain ⟨V, hV⟩ := eventually_atTop.mp
    (eventually_intermediate_band_decay r C (1 + Real.log (4 * E)) hr hC)
  have hroot : ∀ᶠ S : ℝ in atTop, max 2 V ≤ S ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually
      (eventually_ge_atTop (max 2 V))
  have hlogsmall : ∀ᶠ S : ℝ in atTop,
      ‖Real.log S‖ ≤ (1 / 2 : ℝ) * ‖S ^ (1 / 2 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).def (by norm_num)
  filter_upwards [hroot, hlogsmall, eventually_ge_atTop (2 : ℝ)] with S hroot hlogsmall hS
  intro v t hv ht htv
  have hSpos : 0 < S := by linarith
  have hlogS : 0 < Real.log S := Real.log_pos (by linarith)
  have hrootpos : 0 < S ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hSpos _
  have hrootsq : S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) = S := by
    rw [← Real.rpow_add hSpos]
    norm_num
  have hsmall : 2 * Real.log S ≤ S ^ (1 / 2 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_pos hlogS, abs_of_pos hrootpos] using
      (show 2 * ‖Real.log S‖ ≤ ‖S ^ (1 / 2 : ℝ)‖ by linarith)
  have hrootle : S ^ (1 / 2 : ℝ) ≤ S / (2 * Real.log S) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.log S)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsmall hrootpos.le]
  have hvroot : S ^ (1 / 2 : ℝ) ≤ v := hrootle.trans hv
  have hv2 : 2 ≤ v := (le_max_left 2 V).trans (hroot.trans hvroot)
  have hVv : V ≤ v := (le_max_right 2 V).trans (hroot.trans hvroot)
  have hvpos : 0 < v := by linarith
  have hlogv : 0 < Real.log v := Real.log_pos (by linarith)
  have hlogs : Real.log S ≤ 2 * Real.log v := by
    have hh := Real.log_le_log hrootpos hvroot
    rw [Real.log_rpow hSpos] at hh
    linarith
  have hratio : E * S / v ≤ 4 * E * Real.log v := by
    have hbase := (div_le_iff₀ (by positivity : 0 < 2 * Real.log S)).mp hv
    have hEpos : 0 < E := by linarith
    apply (div_le_iff₀ hvpos).mpr
    have hb := mul_le_mul_of_nonneg_left hbase hEpos.le
    have hl := mul_le_mul_of_nonneg_left hlogs (by positivity : 0 ≤ 2 * E * v)
    nlinarith
  have hB : 1 + Real.log (E * S / v) ≤
      (1 + Real.log (4 * E)) + Real.log (Real.log v) := by
    have hh := Real.log_le_log (by positivity : 0 < E * S / v) hratio
    rw [Real.log_mul (by positivity : 4 * E ≠ 0) hlogv.ne'] at hh
    linarith
  have htv' : t ≤ v := by
    calc
      t ≤ v ^ (15 / 16 : ℝ) := htv
      _ ≤ v ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = v := Real.rpow_one v
  have hQ : v ^ (1 / 16 : ℝ) ≤ v / t := by
    apply (le_div_iff₀ ht).mpr
    have hh := mul_le_mul_of_nonneg_left htv
      (Real.rpow_pos_of_pos hvpos (1 / 16 : ℝ)).le
    have heq : v ^ (1 / 16 : ℝ) * v ^ (15 / 16 : ℝ) = v := by
      rw [← Real.rpow_add hvpos]
      norm_num
    exact hh.trans_eq heq
  exact hV v hVv (v / t) t (1 + Real.log (E * S / v)) hQ ht htv' hB

end Problem337.DivisorMoment

end

end OAI





namespace OAI
open Filter
open scoped Topology BigOperators

namespace Problem337.DivisorMoment
open scoped Classical




theorem eventually_intermediate_band_budget (D r : ℝ) (hD : 1 ≤ D) (hr : 0 ≤ r) :
    ∀ᶠ S : ℝ in atTop, ∀ (v Y : ℝ) (N j : ℕ),
      S / (2 * Real.log S) ≤ v → v ≤ D * S →
      Real.exp (v / 2) ≤ Y → Y ≤ Real.exp v →
      (N : ℝ) ≤ Real.exp (D * S) →
      4 * Real.log S * 2 ^ j ≤ v ^ (15 / 16 : ℝ) →
      (∑ h ∈ (Finset.Icc 1 ⌊Y⌋₊).filter
        (fun h => DivisorClasses.BandClass (N + h) S v Y j),
        (truncatedDivisorCount (Real.exp v) (N + h) : ℝ) ^ r) ≤ 2 * Y := by
  classical
  obtain ⟨C, hC, hclass⟩ := eventually_intermediate_selected_prefix_moment_bound r hr
  have hdec := eventually_uniform_intermediate_band_decay (D + 1) r C
    (by linarith) hr hC.le
  filter_upwards [hclass, hdec, PrimePrefixSize.eventually_uniform_lower_scale 1,
    eventually_ge_atTop (max D (Real.exp 1)), eventually_ge_atTop (1 : ℝ)]
    with S hclass hdec hscale hS hSone
  intro v Y N j hvlow hvhigh hYlow hYhigh hN hj
  let t : ℝ := 4 * Real.log S * 2 ^ j
  let H : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter
    (fun h => DivisorClasses.BandClass (N + h) S v Y j)
  have hvone : 1 ≤ v := hscale v hvlow
  have hvpos : 0 < v := by linarith
  have hSpos : 0 < S := by linarith
  have hSD : D ≤ S := (le_max_left _ _).trans hS
  have hSexp : Real.exp 1 ≤ S := (le_max_right _ _).trans hS
  have hlogS : 1 ≤ Real.log S := (Real.le_log_iff_exp_le hSpos).mpr hSexp
  have htlow : 4 * Real.log S ≤ t := by
    have hpow : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    dsimp [t]
    nlinarith
  have htone : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have htv : t ≤ v := by
    calc
      t ≤ v ^ (15 / 16 : ℝ) := hj
      _ ≤ v := by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hvone (by norm_num : (15 / 16 : ℝ) ≤ 1)
  have hvSsq : v ≤ S ^ 2 := by nlinarith
  have hYone : 1 ≤ Y := (Real.one_le_exp (by linarith : 0 ≤ v / 2)).trans hYlow
  have hYpos : 0 < Y := by linarith
  have hYlog : v / 2 ≤ Real.log Y := (Real.le_log_iff_exp_le hYpos).mpr hYlow
  have hvW : v ≤ (D + 1) * S := by nlinarith
  have hH : H ⊆ Finset.Icc 1 ⌊Y⌋₊ := Finset.filter_subset _ _
  have hNW : ∀ h ∈ H, Real.log ((N + h : ℕ) : ℝ) ≤ (D + 1) * S := by
    intro h hh
    have hhI := Finset.mem_Icc.mp (hH hh)
    have hnhpos : (0 : ℝ) < ((N + h : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N + h by omega)
    have hhY : (h : ℝ) ≤ Y :=
      (Nat.cast_le.mpr hhI.2).trans (Nat.floor_le hYpos.le)
    have hhexp : (h : ℝ) ≤ Real.exp (D * S) :=
      hhY.trans (hYhigh.trans (Real.exp_le_exp.mpr hvhigh))
    apply (Real.log_le_iff_le_exp hnhpos).mpr
    calc
      ((N + h : ℕ) : ℝ) ≤ 2 * Real.exp (D * S) := by push_cast; linarith
      _ ≤ Real.exp S * Real.exp (D * S) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp S]
      _ = Real.exp ((D + 1) * S) := by rw [← Real.exp_add]; congr 1; ring
  have hpfx : ∀ h ∈ H, ∃ d p : ℕ,
      IntermediatePrefixWitness (N + h) d p Y v t := by
    intro h hh
    obtain ⟨d, p, hpref, hpsmall, hband⟩ := (Finset.mem_filter.mp hh).2
    obtain ⟨hdpos, hp, hdvd, hdY, hcross, hpd, hdprime, hqprime⟩ := hpref
    refine ⟨d, p, hdvd, hdY, ?_, hp, hpsmall, hband.1, ?_, hdprime, ?_⟩
    · simpa only [Nat.cast_mul] using hcross
    · have hhi := hband.2
      dsimp [t]
      rw [pow_succ] at hhi
      nlinarith
    · intro q hq
      exact hqprime q (Nat.prime_of_mem_primeFactorsList hq)
        (Nat.dvd_of_mem_primeFactorsList hq)
  have hbound := hclass N (Real.exp v) Y v t ((D + 1) * S) H
    (Real.one_lt_exp_iff.mpr hvpos) (Real.log_exp v) hYone hYlog
    hvlow hvSsq htone htv htlow hvW hH hNW hpfx
  have hdecay := hdec v t hvlow htpos hj
  have hQ : 1 ≤ v / t := (one_le_div htpos).mpr htv
  have hQlog : 0 ≤ (v / t) * Real.log (v / t) :=
    mul_nonneg (by linarith) (Real.log_nonneg hQ)
  have harg : r * ((1 + Real.log ((D + 1) * S / v)) * v / t) -
      (v / t) * Real.log (v / t) / 50 +
      C * (v / t) ^ (1 / 5 : ℝ) * Real.log (2 * t) ≤ 0 := by
    have heq : r * ((1 + Real.log ((D + 1) * S / v)) * v / t) =
        r * (1 + Real.log ((D + 1) * S / v)) * (v / t) := by ring
    rw [heq]
    linarith
  change (∑ h ∈ H, (truncatedDivisorCount (Real.exp v) (N + h) : ℝ) ^ r) ≤ _
  exact hbound.trans (by
    have he := Real.exp_le_one_iff.mpr harg
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * Y))

end Problem337.DivisorMoment

end OAI




namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337



def InLargePrefixClass (Z L : ℝ) (n : ℕ) : Prop :=
  (n : ℝ) ≤ Z ∨ ∃ d p : ℕ, d ∣ n ∧ (d : ℝ) ≤ Z ∧ p.Prime ∧
    L ≤ Real.log (p : ℝ) ∧
    ∀ q : ℕ, q.Prime → q ∣ n / d → p ≤ q


theorem large_prefix_class_majorant (X W r Z L : ℝ) {n : ℕ}
    (hn : 0 < n) (hX : 1 < X) (hXW : Real.log X ≤ W)
    (hnW : Real.log (n : ℝ) ≤ W) (hr : 0 ≤ r) (hL : 0 < L)
    (hclass : InLargePrefixClass Z L n) :
    ∃ d : ℕ, 0 < d ∧ d ∣ n ∧ (d : ℝ) ≤ Z ∧
      (truncatedDivisorCount X n : ℝ) ^ r ≤ (d.divisors.card : ℝ) ^ r *
        Real.exp (r * ((1 + Real.log (W / Real.log X)) * Real.log X / L)) := by
  have hv : 0 < Real.log X := Real.log_pos hX
  have hW : 0 < W := hv.trans_le hXW
  have hratio : 1 ≤ W / Real.log X := (le_div_iff₀ hv).2 (by simpa using hXW)
  have hB : 0 ≤ 1 + Real.log (W / Real.log X) := by
    have := Real.log_nonneg hratio
    linarith
  have hH : 0 ≤ r * ((1 + Real.log (W / Real.log X)) * Real.log X / L) := by positivity
  rcases hclass with hsmall | ⟨d, p, hd, hdZ, hp, hpL, hrough⟩
  · refine ⟨n, hn, dvd_refl n, hsmall, ?_⟩
    have hcount : truncatedDivisorCount X n ≤ n.divisors.card := by
      exact Finset.card_filter_le _ _
    have hpow : (truncatedDivisorCount X n : ℝ) ^ r ≤ (n.divisors.card : ℝ) ^ r :=
      Real.rpow_le_rpow (Nat.cast_nonneg (truncatedDivisorCount X n))
        (by exact_mod_cast hcount) hr
    apply hpow.trans
    have he : 1 ≤ Real.exp (r * ((1 + Real.log (W / Real.log X)) * Real.log X / L)) :=
      Real.one_le_exp hH
    simpa using mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (Nat.cast_nonneg _) r)
  · have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    refine ⟨d, hdpos, hd, hdZ, ?_⟩
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hbound := truncatedDivisorCount_prefix_moment_bound X (p : ℝ) W r
      hn.ne' hd hX hpR hXW hnW hr (by
        intro a ha
        exact_mod_cast hrough a (Nat.prime_of_mem_primeFactorsList ha)
          (Nat.dvd_of_mem_primeFactorsList ha))
    apply hbound.trans
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) r)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hr
    exact div_le_div_of_nonneg_left (by positivity) hL hpL


theorem large_prefix_class_moment_bound (X W r Z L Y : ℝ) (N : ℕ) (A : Finset ℕ)
    (hX : 1 < X) (hXW : Real.log X ≤ W) (hr : 0 ≤ r) (hL : 0 < L)
    (hZ : 1 ≤ Z) (hZY : Z ≤ Y)
    (hA : A ⊆ Finset.Ioc N (N + ⌊Y⌋₊))
    (hW : ∀ n ∈ A, Real.log (n : ℝ) ≤ W)
    (hclass : ∀ n ∈ A, InLargePrefixClass Z L n) :
    (∑ n ∈ A, (truncatedDivisorCount X n : ℝ) ^ r) ≤
      2 * Y * Real.exp (r * ((1 + Real.log (W / Real.log X)) * Real.log X / L)) *
        ∑ d ∈ Finset.Icc 1 ⌊Z⌋₊, (d.divisors.card : ℝ) ^ r / d := by
  classical
  let H := r * ((1 + Real.log (W / Real.log X)) * Real.log X / L)
  have hY : 0 ≤ Y := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hbound := DivisorMoment.sum_le_divisor_majorant_real_cutoff N Y A
    (Finset.Icc 1 ⌊Z⌋₊) (fun n => (truncatedDivisorCount X n : ℝ) ^ r)
    (fun d => (d.divisors.card : ℝ) ^ r * Real.exp H) hY hA
    (by
      intro n hn
      have hnpos : 0 < n := by have := (Finset.mem_Ioc.mp (hA hn)).1; omega
      obtain ⟨d, hdpos, hd, hdZ, hmajor⟩ :=
        large_prefix_class_majorant X W r Z L hnpos hX hXW (hW n hn) hr hL (hclass n hn)
      exact ⟨d, Finset.mem_Icc.mpr ⟨hdpos, Nat.le_floor hdZ⟩, hd, hmajor⟩)
    (by intro d hd; positivity)
    (by
      intro d hd
      obtain ⟨hdpos, hdZ⟩ := Finset.mem_Icc.mp hd
      exact ⟨hdpos, ((by exact_mod_cast hdZ : (d : ℝ) ≤ (⌊Z⌋₊ : ℝ)).trans
        (Nat.floor_le hZ0)).trans hZY⟩)
  calc
    _ ≤ 2 * Y * ∑ d ∈ Finset.Icc 1 ⌊Z⌋₊, (d.divisors.card : ℝ) ^ r * Real.exp H / d := hbound
    _ = 2 * Y * ((∑ d ∈ Finset.Icc 1 ⌊Z⌋₊, (d.divisors.card : ℝ) ^ r / d) * Real.exp H) := by
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ = _ := by dsimp [H]; ring


theorem large_prefix_class_sqrt_moment_bound (X W r Y : ℝ) (N : ℕ) (A : Finset ℕ)
    (hX : 1 < X) (hXW : Real.log X ≤ W) (hr : 0 ≤ r) (hY : 1 ≤ Y)
    (hA : A ⊆ Finset.Ioc N (N + ⌊Y⌋₊))
    (hW : ∀ n ∈ A, Real.log (n : ℝ) ≤ W)
    (hclass : ∀ n ∈ A, InLargePrefixClass (Real.sqrt Y) ((Real.log X) ^ (15 / 16 : ℝ)) n) :
    (∑ n ∈ A, (truncatedDivisorCount X n : ℝ) ^ r) ≤
      2 * Y * Real.exp (r * (1 + Real.log (W / Real.log X)) * (Real.log X) ^ (1 / 16 : ℝ)) *
        ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt Y⌋₊, (d.divisors.card : ℝ) ^ r / d := by
  have hv : 0 < Real.log X := Real.log_pos hX
  have hZ : 1 ≤ Real.sqrt Y := (Real.le_sqrt (by norm_num) (by linarith)).2 (by nlinarith)
  have hZY : Real.sqrt Y ≤ Y := by
    apply (Real.sqrt_le_iff).2
    constructor <;> nlinarith
  have hpow : Real.log X / (Real.log X) ^ (15 / 16 : ℝ) =
      (Real.log X) ^ (1 / 16 : ℝ) := by
    calc
      _ = (Real.log X) ^ (1 : ℝ) / (Real.log X) ^ (15 / 16 : ℝ) := by rw [Real.rpow_one]
      _ = (Real.log X) ^ ((1 : ℝ) - 15 / 16) := (Real.rpow_sub hv _ _).symm
      _ = _ := by norm_num
  have hb := large_prefix_class_moment_bound X W r (Real.sqrt Y)
    ((Real.log X) ^ (15 / 16 : ℝ)) Y N A hX hXW hr (by positivity) hZ hZY hA hW hclass
  convert hb using 1
  congr 3
  rw [mul_div_assoc, hpow]
  ring


theorem large_prefix_class_shifted_sqrt_moment_bound (X W r Y : ℝ) (N : ℕ) (A : Finset ℕ)
    (hX : 1 < X) (hXW : Real.log X ≤ W) (hr : 0 ≤ r) (hY : 1 ≤ Y)
    (hA : A ⊆ Finset.Icc 1 ⌊Y⌋₊)
    (hW : ∀ h ∈ A, Real.log ((N + h : ℕ) : ℝ) ≤ W)
    (hclass : ∀ h ∈ A, InLargePrefixClass (Real.sqrt Y)
      ((Real.log X) ^ (15 / 16 : ℝ)) (N + h)) :
    (∑ h ∈ A, (truncatedDivisorCount X (N + h) : ℝ) ^ r) ≤
      2 * Y * Real.exp (r * (1 + Real.log (W / Real.log X)) * (Real.log X) ^ (1 / 16 : ℝ)) *
        ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt Y⌋₊, (d.divisors.card : ℝ) ^ r / d := by
  classical
  have hb := large_prefix_class_sqrt_moment_bound X W r Y N
    (A.image (fun h => N + h)) hX hXW hr hY
    (by
      intro n hn
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hhlo, hhhi⟩ := Finset.mem_Icc.mp (hA hh)
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
    (by
      intro n hn
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hn
      exact hW h hh)
    (by
      intro n hn
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hn
      exact hclass h hh)
  rw [Finset.sum_image] at hb
  · exact hb
  · intro a ha b hb hab
    exact Nat.add_left_cancel hab

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.DivisorMoment


theorem sum_Icc_le_factorial_euler (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative) (hpos : ∀ n, 0 ≤ f n) (T : ℕ) :
    (∑ n ∈ Finset.Icc 1 T, f n) ≤
      ∏ p ∈ T.factorial.primeFactors,
        ∑ j ∈ Finset.range (T.factorial.factorization p + 1), f (p ^ j) := by
  have hsub : Finset.Icc 1 T ⊆ T.factorial.divisors := by
    intro n hn
    obtain ⟨hnpos, hnT⟩ := Finset.mem_Icc.mp hn
    exact Nat.mem_divisors.mpr
      ⟨Nat.dvd_factorial hnpos hnT, Nat.factorial_ne_zero T⟩
  calc
    (∑ n ∈ Finset.Icc 1 T, f n) ≤ ∑ n ∈ T.factorial.divisors, f n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hpos n)
    _ = (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) T.factorial :=
      ArithmeticFunction.coe_mul_zeta_apply.symm
    _ = ∏ p ∈ T.factorial.primeFactors,
        (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
          (p ^ T.factorial.factorization p) := by
      rw [(hf.mul ArithmeticFunction.isMultiplicative_zeta.natCast).multiplicative_factorization
        _ (Nat.factorial_ne_zero T)]
      rfl
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [ArithmeticFunction.coe_mul_zeta_apply,
        Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]


theorem sum_Icc_le_exp_prime_sum (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative) (hpos : ∀ n, 0 ≤ f n)
    (T : ℕ) (C : ℝ) (w : ℕ → ℝ)
    (hlocal : ∀ p, p.Prime → p ≤ T → ∀ L : ℕ,
      (∑ j ∈ Finset.range (L + 1), f (p ^ j)) ≤ Real.exp (C * w p)) :
    (∑ n ∈ Finset.Icc 1 T, f n) ≤
      Real.exp (C * ∑ p ∈ T.factorial.primeFactors, w p) := by
  apply (sum_Icc_le_factorial_euler f hf hpos T).trans
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    exact Finset.sum_nonneg (fun j _ => hpos (p ^ j))
  · intro p hp
    obtain ⟨hpprime, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact hlocal p hpprime (hpprime.dvd_factorial.mp hpdvd) _


def divisorMomentWeight (r : ℕ) (σ : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (n.divisors.card : ℝ) ^ r * (n : ℝ) ^ (-σ), by simp⟩

theorem divisorMomentWeight_nonneg (r : ℕ) (σ : ℝ) (n : ℕ) :
    0 ≤ divisorMomentWeight r σ n := by
  unfold divisorMomentWeight
  simp only [ArithmeticFunction.coe_mk]
  split_ifs
  · rfl
  · positivity

theorem divisorMomentWeight_multiplicative (r : ℕ) (σ : ℝ) :
    (divisorMomentWeight r σ).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [divisorMomentWeight]
  · intro m n hm hn hcop
    simp only [divisorMomentWeight, ArithmeticFunction.coe_mk, ite_eq_right hm, ite_eq_right hn,
      ite_eq_right (Nat.mul_ne_zero hm hn), hcop.card_divisors_mul, Nat.cast_mul, mul_pow,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring

theorem divisorMomentWeight_prime_pow (r : ℕ) (σ : ℝ) {p : ℕ}
    (hp : p.Prime) (j : ℕ) :
    divisorMomentWeight r σ (p ^ j) = (j + 1 : ℝ) ^ r * ((p : ℝ) ^ (-σ)) ^ j := by
  have hcard : (p ^ j).divisors.card = j + 1 := by
    rw [← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  simp only [divisorMomentWeight, ArithmeticFunction.coe_mk,
    ite_eq_right (pow_ne_zero j hp.ne_zero), hcard, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm (j : ℝ) (-σ),
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]


theorem divisor_moment_sum_le_euler (r T : ℕ) (σ : ℝ) :
    (∑ n ∈ Finset.Icc 1 T, (n.divisors.card : ℝ) ^ r * (n : ℝ) ^ (-σ)) ≤
      ∏ p ∈ T.factorial.primeFactors,
        ∑ j ∈ Finset.range (T.factorial.factorization p + 1),
          (j + 1 : ℝ) ^ r * ((p : ℝ) ^ (-σ)) ^ j := by
  have h := sum_Icc_le_factorial_euler (divisorMomentWeight r σ)
    (divisorMomentWeight_multiplicative r σ) (divisorMomentWeight_nonneg r σ) T
  convert h using 1
  · apply Finset.sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [divisorMomentWeight, hn0]
  · apply Finset.prod_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro j hj
    exact (divisorMomentWeight_prime_pow r σ (Nat.prime_of_mem_primeFactors hp) j).symm


def smoothRestriction (P : Finset ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n.primeFactors ⊆ P then f n else 0, by simp⟩

theorem smoothRestriction_multiplicative (P : Finset ℕ) (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative) : (smoothRestriction P f).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [smoothRestriction, hf.map_one]
  · intro m n hm hn hcop
    by_cases hmP : m.primeFactors ⊆ P <;> by_cases hnP : n.primeFactors ⊆ P <;>
      simp [smoothRestriction, Nat.primeFactors_mul hm hn, Finset.union_subset_iff,
        hmP, hnP, hf.map_mul_of_coprime hcop]

theorem smoothRestriction_nonneg (P : Finset ℕ) (f : ArithmeticFunction ℝ)
    (hpos : ∀ n, 0 ≤ f n) (n : ℕ) : 0 ≤ smoothRestriction P f n := by
  simp only [smoothRestriction, ArithmeticFunction.coe_mk]
  split_ifs
  · exact hpos n
  · rfl

theorem smoothRestriction_local (P : Finset ℕ) (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative) {p : ℕ} (hp : p.Prime) (L : ℕ) :
    (∑ j ∈ Finset.range (L + 1), smoothRestriction P f (p ^ j)) =
      if p ∈ P then ∑ j ∈ Finset.range (L + 1), f (p ^ j) else 1 := by
  rw [Finset.sum_range_succ']
  by_cases hpP : p ∈ P
  · rw [ite_eq_left hpP, Finset.sum_range_succ']
    simp [smoothRestriction, Nat.primeFactors_pow, hp.primeFactors, hpP]
  · rw [ite_eq_right hpP]
    simp [smoothRestriction, Nat.primeFactors_pow, hp.primeFactors, hpP, hf.map_one]


theorem sum_smooth_le_factorial_euler (P : Finset ℕ) (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative) (hpos : ∀ n, 0 ≤ f n) (T : ℕ) :
    (∑ n ∈ (Finset.Icc 1 T).filter (fun n => n.primeFactors ⊆ P), f n) ≤
      ∏ p ∈ T.factorial.primeFactors ∩ P,
        ∑ j ∈ Finset.range (T.factorial.factorization p + 1), f (p ^ j) := by
  have h := sum_Icc_le_factorial_euler (smoothRestriction P f)
    (smoothRestriction_multiplicative P f hf) (smoothRestriction_nonneg P f hpos) T
  rw [← Finset.prod_ite_mem]
  convert h using 1
  · simp only [Finset.sum_filter, smoothRestriction, ArithmeticFunction.coe_mk]
  · apply Finset.prod_congr rfl
    intro p hp
    exact (smoothRestriction_local P f hf (Nat.prime_of_mem_primeFactors hp) _).symm


theorem sum_smooth_le_exp_prime_sum (P : Finset ℕ) (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative) (hpos : ∀ n, 0 ≤ f n)
    (T : ℕ) (C : ℝ) (w : ℕ → ℝ)
    (hlocal : ∀ p, p.Prime → p ≤ T → p ∈ P → ∀ L : ℕ,
      (∑ j ∈ Finset.range (L + 1), f (p ^ j)) ≤ Real.exp (C * w p)) :
    (∑ n ∈ (Finset.Icc 1 T).filter (fun n => n.primeFactors ⊆ P), f n) ≤
      Real.exp (C * ∑ p ∈ T.factorial.primeFactors ∩ P, w p) := by
  apply (sum_smooth_le_factorial_euler P f hf hpos T).trans
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    exact Finset.sum_nonneg (fun j _ => hpos (p ^ j))
  · intro p hp
    obtain ⟨hpFac, hpP⟩ := Finset.mem_inter.mp hp
    obtain ⟨hpprime, hpdvd, _⟩ := Nat.mem_primeFactors.mp hpFac
    exact hlocal p hpprime (hpprime.dvd_factorial.mp hpdvd) hpP _

theorem local_divisor_sum_pos (r L : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 < ∑ j ∈ Finset.range (L + 1), (j + 1 : ℝ) ^ r * x ^ j := by
  have h := Finset.single_le_sum
    (s := Finset.range (L + 1)) (f := fun j : ℕ => (j + 1 : ℝ) ^ r * x ^ j)
    (fun j _ => by positivity) (show 0 ∈ Finset.range (L + 1) by simp)
  simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one] at h
  linarith


theorem divisor_moment_sum_le_exp (r T : ℕ) (σ C : ℝ)
    (hlocal : ∀ p, p.Prime → p ≤ T → ∀ L : ℕ,
      Real.log (∑ j ∈ Finset.range (L + 1),
        (j + 1 : ℝ) ^ r * ((p : ℝ) ^ (-σ)) ^ j) ≤ C * (p : ℝ) ^ (-σ)) :
    (∑ n ∈ Finset.Icc 1 T, (n.divisors.card : ℝ) ^ r * (n : ℝ) ^ (-σ)) ≤
      Real.exp (C * ∑ p ∈ T.factorial.primeFactors, (p : ℝ) ^ (-σ)) := by
  have h := sum_Icc_le_exp_prime_sum (divisorMomentWeight r σ)
    (divisorMomentWeight_multiplicative r σ) (divisorMomentWeight_nonneg r σ)
    T C (fun p => (p : ℝ) ^ (-σ)) (by
      intro p hp hpT L
      simp_rw [divisorMomentWeight_prime_pow r σ hp]
      have hpos := local_divisor_sum_pos r L ((p : ℝ) ^ (-σ)) (by positivity)
      calc
        _ = Real.exp (Real.log _) := (Real.exp_log hpos).symm
        _ ≤ _ := Real.exp_le_exp.mpr (hlocal p hp hpT L))
  convert h using 1
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp [divisorMomentWeight, hn0]


theorem smooth_divisor_moment_sum_le_exp (P : Finset ℕ) (r T : ℕ) (σ C : ℝ)
    (hlocal : ∀ p, p.Prime → p ≤ T → p ∈ P → ∀ L : ℕ,
      Real.log (∑ j ∈ Finset.range (L + 1),
        (j + 1 : ℝ) ^ r * ((p : ℝ) ^ (-σ)) ^ j) ≤ C * (p : ℝ) ^ (-σ)) :
    (∑ n ∈ (Finset.Icc 1 T).filter (fun n => n.primeFactors ⊆ P),
      (n.divisors.card : ℝ) ^ r * (n : ℝ) ^ (-σ)) ≤
      Real.exp (C * ∑ p ∈ T.factorial.primeFactors ∩ P, (p : ℝ) ^ (-σ)) := by
  have h := sum_smooth_le_exp_prime_sum P (divisorMomentWeight r σ)
    (divisorMomentWeight_multiplicative r σ) (divisorMomentWeight_nonneg r σ)
    T C (fun p => (p : ℝ) ^ (-σ)) (by
      intro p hp hpT hpP L
      simp_rw [divisorMomentWeight_prime_pow r σ hp]
      have hpos := local_divisor_sum_pos r L ((p : ℝ) ^ (-σ)) (by positivity)
      calc
        _ = Real.exp (Real.log _) := (Real.exp_log hpos).symm
        _ ≤ _ := Real.exp_le_exp.mpr (hlocal p hp hpT hpP L))
  convert h using 1
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
  simp [divisorMomentWeight, hn0]

end Problem337.DivisorMoment

end

end OAI



namespace OAI
open scoped BigOperators

namespace Problem337



theorem prime_reciprocal_dyadic_block (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE (2 ^ (n + 1)) \ Nat.primesLE (2 ^ n),
      (1 : ℝ) / p ≤ 4 / (n : ℝ) := by
  let s := Nat.primesLE (2 ^ (n + 1)) \ Nat.primesLE (2 ^ n)
  let A : ℝ := (2 : ℝ) ^ n * ((n : ℝ) * Real.log 2)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  have hpdata : ∀ p ∈ s, p.Prime ∧ 2 ^ n < p := by
    intro p hp
    obtain ⟨hp, hnot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpbound, hpprime⟩ := Nat.mem_primesLE.mp hp
    refine ⟨hpprime, ?_⟩
    by_contra h
    exact hnot (Nat.mem_primesLE.mpr ⟨by omega, hpprime⟩)
  have hterms : ∀ p ∈ s, (1 : ℝ) / p ≤ Real.log p / A := by
    intro p hp
    have hpdata' := hpdata p hp
    have hp : (0 : ℝ) < p := by exact_mod_cast hpdata'.1.pos
    have hple : (2 : ℝ) ^ n ≤ p := by exact_mod_cast hpdata'.2.le
    have hlogp : (n : ℝ) * Real.log 2 ≤ Real.log p := by
      calc
        (n : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ n) := (Real.log_pow _ _).symm
        _ ≤ Real.log p := Real.log_le_log (by positivity) hple
    apply (div_le_div_iff₀ hp hA).mpr
    simp only [one_mul]
    dsimp [A]
    nlinarith [mul_le_mul hple hlogp (by positivity : 0 ≤ (n : ℝ) * Real.log 2)
      hp.le]
  have hlogs : ∑ p ∈ s, Real.log (p : ℝ) ≤
      Chebyshev.theta (2 ^ (n + 1) : ℕ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
  have htheta := Chebyshev.theta_le_log4_mul_x
    (show (0 : ℝ) ≤ (2 ^ (n + 1) : ℕ) by positivity)
  have hfour : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    calc
      Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ 2) := by norm_num
      _ = 2 * Real.log 2 := Real.log_pow _ _
  change (∑ p ∈ s, (1 : ℝ) / p) ≤ _
  calc
    ∑ p ∈ s, (1 : ℝ) / p ≤ ∑ p ∈ s, Real.log (p : ℝ) / A :=
      Finset.sum_le_sum hterms
    _ = (∑ p ∈ s, Real.log (p : ℝ)) / A := (Finset.sum_div _ _ _).symm
    _ ≤ Chebyshev.theta (2 ^ (n + 1) : ℕ) / A :=
      div_le_div_of_nonneg_right hlogs hA.le
    _ ≤ (Real.log 4 * (2 ^ (n + 1) : ℕ)) / A :=
      div_le_div_of_nonneg_right htheta hA.le
    _ = 4 / (n : ℝ) := by
      push_cast
      simp only [pow_succ, hfour, A]
      field_simp
      ring


theorem prime_reciprocal_two_pow (n : ℕ) :
    ∑ p ∈ Nat.primesLE (2 ^ n), (1 : ℝ) / p ≤ 8 * (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num [Nat.primesLE_eq_filter_Icc_two, harmonic, Finset.filter_singleton, Nat.prime_two]
    have hn1 : 1 ≤ n := by omega
    have hblock := prime_reciprocal_dyadic_block n hn1
    have hsubset : Nat.primesLE (2 ^ n) ⊆ Nat.primesLE (2 ^ (n + 1)) :=
      Nat.primesLE_mono (Nat.pow_le_pow_right (by omega) (by omega))
    have hsplit := Finset.sum_sdiff (f := fun p : ℕ => (1 : ℝ) / p) hsubset
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hfrac : (4 : ℝ) / n ≤ 8 / (n + 1 : ℕ) := by
      apply (div_le_div_iff₀ hnpos (by positivity)).mpr
      norm_cast
      omega
    have hhar : (harmonic (n + 1) : ℝ) = harmonic n + 1 / (n + 1 : ℕ) := by
      simp [harmonic_succ, one_div]
    rw [hhar]
    simp only [div_eq_mul_inv] at hblock hfrac hsplit ih ⊢
    linarith



theorem prime_reciprocal_log_bound (T : ℕ) :
    ∑ p ∈ Nat.primesLE T, (1 : ℝ) / p ≤
      8 * (1 + Real.log ((Nat.log 2 T + 1 : ℕ) : ℝ)) := by
  have hT : T ≤ 2 ^ (Nat.log 2 T + 1) :=
    (Nat.lt_pow_succ_log_self (by omega : 1 < 2) T).le
  calc
    ∑ p ∈ Nat.primesLE T, (1 : ℝ) / p ≤
        ∑ p ∈ Nat.primesLE (2 ^ (Nat.log 2 T + 1)), (1 : ℝ) / p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hT)
      intro p _ _
      positivity
    _ ≤ 8 * (harmonic (Nat.log 2 T + 1) : ℝ) := prime_reciprocal_two_pow _
    _ ≤ 8 * (1 + Real.log ((Nat.log 2 T + 1 : ℕ) : ℝ)) := by
      gcongr
      exact harmonic_le_one_add_log _


theorem sum_prime_reciprocals_le_loglog (T : ℕ) (hT : 2 ≤ T) :
    ∑ p ∈ Nat.primesLE T, (1 : ℝ) / p ≤
      56 * Real.log (1 + Real.log (T : ℝ)) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hTzero : T ≠ 0 := by omega
  have hlogtwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢
    linarith
  have hlogtwo' : Real.log 2 ≤ (1 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this
    exact this
  have hlogT : (1 / 2 : ℝ) ≤ Real.log (T : ℝ) :=
    hlogtwo.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hT))
  have hnlog : (Nat.log 2 T : ℝ) * Real.log 2 ≤ Real.log (T : ℝ) := by
    calc
      _ = Real.log ((2 : ℝ) ^ Nat.log 2 T) := (Real.log_pow _ _).symm
      _ ≤ Real.log (T : ℝ) := Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 hTzero)
  have hnnonneg : (0 : ℝ) ≤ Nat.log 2 T := by positivity
  have hindex : ((Nat.log 2 T + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (T : ℝ)) := by
    push_cast
    nlinarith
  have hy : (1 / 3 : ℝ) ≤ Real.log (1 + Real.log (T : ℝ)) := by
    have hthree : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      norm_num at this ⊢
      exact this
    exact hthree.trans (Real.log_le_log (by norm_num) (by linarith))
  have hindexlog : Real.log ((Nat.log 2 T + 1 : ℕ) : ℝ) ≤
      1 + Real.log (1 + Real.log (T : ℝ)) := by
    calc
      _ ≤ Real.log (2 * (1 + Real.log (T : ℝ))) :=
        Real.log_le_log (by positivity) hindex
      _ = Real.log 2 + Real.log (1 + Real.log (T : ℝ)) :=
        Real.log_mul (by norm_num) (by linarith)
      _ ≤ 1 + Real.log (1 + Real.log (T : ℝ)) := by linarith
  have hh := prime_reciprocal_log_bound T
  linarith

end Problem337

end OAI





namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.DivisorMoment


theorem harmonic_divisor_moment_of_local_and_primes (r : ℕ) (C B : ℝ)
    (hC : 0 < C) (hB : 0 < B)
    (hlocal : ∀ p : ℕ, p.Prime → ∀ L : ℕ,
      Real.log (∑ j ∈ Finset.range (L + 1),
        (j + 1 : ℝ) ^ r * ((p : ℝ)⁻¹) ^ j) ≤ C / p)
    (hprimes : ∀ T : ℕ, 2 ≤ T →
      (∑ p ∈ T.factorial.primeFactors, (1 : ℝ) / p) ≤
        B * Real.log (1 + Real.log (T : ℝ))) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℕ, 2 ≤ T →
      (∑ n ∈ Finset.Icc 1 T, (n.divisors.card : ℝ) ^ r / n) ≤
        Real.exp (A * Real.log (1 + Real.log (T : ℝ))) := by
  refine ⟨C * B, mul_pos hC hB, ?_⟩
  intro T hT
  have heuler := divisor_moment_sum_le_exp r T 1 C (by
    intro p hp hpT L
    simpa only [Real.rpow_neg_one, div_eq_mul_inv] using hlocal p hp L)
  have hprime := mul_le_mul_of_nonneg_left (hprimes T hT) hC.le
  have hfinal := heuler.trans (Real.exp_le_exp.mpr (by
    simpa only [Real.rpow_neg_one, one_div] using hprime))
  simpa only [Real.rpow_neg_one, div_eq_mul_inv, mul_assoc] using hfinal


theorem factorial_primeFactors_eq_primesLE (T : ℕ) :
    T.factorial.primeFactors = Nat.primesLE T := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpprime, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpprime.dvd_factorial.mp hpdvd, hpprime⟩
  · intro hp
    obtain ⟨hpT, hpprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr
      ⟨hpprime, hpprime.dvd_factorial.mpr hpT, Nat.factorial_ne_zero T⟩


theorem harmonic_divisor_moment_bound (r : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℕ, 2 ≤ T →
      (∑ n ∈ Finset.Icc 1 T, (n.divisors.card : ℝ) ^ r / n) ≤
        Real.exp (A * Real.log (1 + Real.log (T : ℝ))) := by
  obtain ⟨C, hC, hfactor⟩ := divisor_full_local_factor_bound (r : ℝ)
  apply harmonic_divisor_moment_of_local_and_primes r C 56 hC (by norm_num)
  · intro p hp L
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h := (hfactor (p : ℝ) 1 hpR (by norm_num)).2.2 L
    simpa only [Real.rpow_natCast, Real.rpow_neg_one, div_eq_mul_inv] using h
  · intro T hT
    rw [factorial_primeFactors_eq_primesLE]
    exact Problem337.sum_prime_reciprocals_le_loglog T hT


theorem harmonic_divisor_real_moment_bound (r : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℕ, 2 ≤ T →
      (∑ n ∈ Finset.Icc 1 T, (n.divisors.card : ℝ) ^ r / n) ≤
        Real.exp (A * Real.log (1 + Real.log (T : ℝ))) := by
  obtain ⟨A, hA, hbound⟩ := harmonic_divisor_moment_bound ⌈r⌉₊
  refine ⟨A, hA, ?_⟩
  intro T hT
  apply le_trans _ (hbound T hT)
  apply Finset.sum_le_sum
  intro n hn
  have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
  have hcard : 1 ≤ n.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.ne_of_gt hnpos)⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hcard) (Nat.le_ceil r)


theorem harmonic_divisor_moment_real_cutoff (r : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ X : ℝ, 2 ≤ X →
      (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (n.divisors.card : ℝ) ^ r / n) ≤
        Real.exp (A * Real.log (1 + Real.log X)) := by
  obtain ⟨A, hA, hbound⟩ := harmonic_divisor_real_moment_bound r
  refine ⟨A, hA, ?_⟩
  intro X hX
  have hfloor : 2 ≤ ⌊X⌋₊ := Nat.le_floor hX
  apply (hbound ⌊X⌋₊ hfloor).trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hA.le
  have hfloorR : (2 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hfloor
  have hlognonneg : 0 ≤ Real.log (⌊X⌋₊ : ℝ) := Real.log_nonneg (by linarith)
  apply Real.log_le_log (by linarith)
  have hlogs := Real.log_le_log (by linarith : (0 : ℝ) < ⌊X⌋₊)
    (Nat.floor_le (by linarith : 0 ≤ X))
  linarith

end Problem337.DivisorMoment

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337.DivisorMoment


theorem harmonic_prefix_budget (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Y : ℕ) (A : Finset ℕ) (Z H : ℝ) (w : ℕ → ℝ),
      2 ≤ Z → ⌊Z⌋₊ ≤ Y → A ⊆ Finset.Ioc N (N + Y) →
      (∀ n ∈ A, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Z ∧ d ∣ n ∧
        w n ≤ Real.exp H * (d.divisors.card : ℝ) ^ r) →
      (∑ n ∈ A, w n) ≤
        2 * (Y : ℝ) * Real.exp (H + C * Real.log (1 + Real.log Z)) := by
  obtain ⟨C, hC, hharm⟩ := harmonic_divisor_moment_real_cutoff r
  refine ⟨C, hC, ?_⟩
  intro N Y A Z H w hZ hZY hA hprefix
  have hbase := sum_le_divisor_majorant N Y A (Finset.Icc 1 ⌊Z⌋₊) w
    (fun d => Real.exp H * (d.divisors.card : ℝ) ^ r) hA (by
      intro n hn
      obtain ⟨d, hd0, hdZ, hdn, hdw⟩ := hprefix n hn
      exact ⟨d, Finset.mem_Icc.mpr ⟨hd0, Nat.le_floor hdZ⟩, hdn, hdw⟩)
    (by intro d hd; positivity) (by
      intro d hd
      obtain ⟨hd0, hdZ⟩ := Finset.mem_Icc.mp hd
      refine ⟨hd0, ?_⟩
      exact hdZ.trans hZY)
  calc
    (∑ n ∈ A, w n) ≤ 2 * (Y : ℝ) *
        ∑ d ∈ Finset.Icc 1 ⌊Z⌋₊, (Real.exp H * (d.divisors.card : ℝ) ^ r) / d := hbase
    _ = 2 * (Y : ℝ) * (Real.exp H *
        ∑ d ∈ Finset.Icc 1 ⌊Z⌋₊, (d.divisors.card : ℝ) ^ r / d) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ ≤ 2 * (Y : ℝ) * (Real.exp H *
        Real.exp (C * Real.log (1 + Real.log Z))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hharm Z hZ) (Real.exp_pos H).le) (by positivity)
    _ = 2 * (Y : ℝ) * Real.exp (H + C * Real.log (1 + Real.log Z)) := by
      rw [Real.exp_add]


theorem shifted_harmonic_prefix_budget (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N Y : ℕ) (A : Finset ℕ) (Z H : ℝ) (w : ℕ → ℝ),
      2 ≤ Z → ⌊Z⌋₊ ≤ Y → A ⊆ Finset.Icc 1 Y →
      (∀ h ∈ A, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Z ∧ d ∣ N + h ∧
        w h ≤ Real.exp H * (d.divisors.card : ℝ) ^ r) →
      (∑ h ∈ A, w h) ≤
        2 * (Y : ℝ) * Real.exp (H + C * Real.log (1 + Real.log Z)) := by
  obtain ⟨C, hC, hbudget⟩ := harmonic_prefix_budget r
  refine ⟨C, hC, ?_⟩
  intro N Y A Z H w hZ hZY hA hprefix
  have h := hbudget N Y (A.image (fun h => N + h)) Z H
    (fun n => w (n - N)) hZ hZY (by
      intro n hn
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
      have haI := Finset.mem_Icc.mp (hA ha)
      exact Finset.mem_Ioc.mpr (by omega)) (by
      intro n hn
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
      simpa only [Nat.add_sub_cancel_left] using hprefix a ha)
  rw [Finset.sum_image] at h
  · simpa only [Nat.add_sub_cancel_left] using h
  · intro a ha b hb hab
    exact Nat.add_left_cancel hab


theorem real_shifted_harmonic_prefix_budget (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Y : ℝ) (A : Finset ℕ) (Z H : ℝ) (w : ℕ → ℝ),
      2 ≤ Z → Z ≤ Y → A ⊆ Finset.Icc 1 ⌊Y⌋₊ →
      (∀ h ∈ A, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Z ∧ d ∣ N + h ∧
        w h ≤ Real.exp H * (d.divisors.card : ℝ) ^ r) →
      (∑ h ∈ A, w h) ≤
        2 * Y * Real.exp (H + C * Real.log (1 + Real.log Z)) := by
  obtain ⟨C, hC, hbudget⟩ := shifted_harmonic_prefix_budget r
  refine ⟨C, hC, ?_⟩
  intro N Y A Z H w hZ hZY hA hprefix
  apply (hbudget N ⌊Y⌋₊ A Z H w hZ (Nat.floor_mono hZY) hA hprefix).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith : 0 ≤ Y)) (by norm_num)

end Problem337.DivisorMoment

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337



theorem large_prefix_class_harmonic_bound (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X W Z L Y : ℝ) (N : ℕ) (A : Finset ℕ),
      1 < X → Real.log X ≤ W → 0 < L → 2 ≤ Z → Z ≤ Y →
      A ⊆ Finset.Icc 1 ⌊Y⌋₊ →
      (∀ h ∈ A, Real.log ((N + h : ℕ) : ℝ) ≤ W) →
      (∀ h ∈ A, InLargePrefixClass Z L (N + h)) →
      (∑ h ∈ A, (truncatedDivisorCount X (N + h) : ℝ) ^ r) ≤
        2 * Y * Real.exp (r * ((1 + Real.log (W / Real.log X)) * Real.log X / L) +
          C * Real.log (1 + Real.log Z)) := by
  obtain ⟨C, hC, hbudget⟩ := DivisorMoment.real_shifted_harmonic_prefix_budget r
  refine ⟨C, hC, ?_⟩
  intro X W Z L Y N A hX hXW hL hZ hZY hA hW hclass
  apply hbudget N Y A Z
    (r * ((1 + Real.log (W / Real.log X)) * Real.log X / L))
    (fun h => (truncatedDivisorCount X (N + h) : ℝ) ^ r) hZ hZY hA
  intro h hh
  have hn : 0 < N + h := by
    have := (Finset.mem_Icc.mp (hA hh)).1
    omega
  obtain ⟨d, hd0, hd, hdZ, hmajor⟩ :=
    large_prefix_class_majorant X W r Z L hn hX hXW (hW h hh) hr hL (hclass h hh)
  exact ⟨d, hd0, hdZ, hd, by simpa only [mul_comm] using hmajor⟩



theorem large_prefix_class_sqrt_harmonic_bound (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X W Y : ℝ) (N : ℕ) (A : Finset ℕ),
      1 < X → Real.log X ≤ W → 4 ≤ Y →
      A ⊆ Finset.Icc 1 ⌊Y⌋₊ →
      (∀ h ∈ A, Real.log ((N + h : ℕ) : ℝ) ≤ W) →
      (∀ h ∈ A, InLargePrefixClass (Real.sqrt Y)
        ((Real.log X) ^ (15 / 16 : ℝ)) (N + h)) →
      (∑ h ∈ A, (truncatedDivisorCount X (N + h) : ℝ) ^ r) ≤
        2 * Y * Real.exp (r * (1 + Real.log (W / Real.log X)) *
          (Real.log X) ^ (1 / 16 : ℝ) +
          C * Real.log (1 + Real.log (Real.sqrt Y))) := by
  obtain ⟨C, hC, hbudget⟩ := large_prefix_class_harmonic_bound r hr
  refine ⟨C, hC, ?_⟩
  intro X W Y N A hX hXW hY hA hW hclass
  have hv : 0 < Real.log X := Real.log_pos hX
  have hZ : 2 ≤ Real.sqrt Y :=
    (Real.le_sqrt (by norm_num) (by linarith)).2 (by nlinarith)
  have hZY : Real.sqrt Y ≤ Y := by
    apply (Real.sqrt_le_iff).2
    constructor <;> nlinarith
  have hpow : Real.log X / (Real.log X) ^ (15 / 16 : ℝ) =
      (Real.log X) ^ (1 / 16 : ℝ) := by
    calc
      _ = (Real.log X) ^ (1 : ℝ) / (Real.log X) ^ (15 / 16 : ℝ) := by
        rw [Real.rpow_one]
      _ = (Real.log X) ^ ((1 : ℝ) - 15 / 16) := (Real.rpow_sub hv _ _).symm
      _ = _ := by norm_num
  have hH : r * ((1 + Real.log (W / Real.log X)) * Real.log X /
      (Real.log X) ^ (15 / 16 : ℝ)) =
      r * (1 + Real.log (W / Real.log X)) * (Real.log X) ^ (1 / 16 : ℝ) := by
    rw [mul_div_assoc, hpow]
    ring
  simpa only [hH] using hbudget X W (Real.sqrt Y)
    ((Real.log X) ^ (15 / 16 : ℝ)) Y N A hX hXW (by positivity) hZ hZY hA hW hclass

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
open Filter

namespace Problem337

open scoped Classical



theorem DivisorClasses.LargeClass.inLargePrefixClass {n : ℕ} {v Y : ℝ}
    (h : DivisorClasses.LargeClass n v Y) :
    InLargePrefixClass (Real.sqrt Y) (v ^ (15 / 16 : ℝ)) n := by
  rcases h with hsmall | ⟨d, p, hpref, hp⟩
  · exact Or.inl hsmall
  · obtain ⟨hd0, hprime, hd, hdY, hcross, hpd, hsmooth, hrough⟩ := hpref
    exact Or.inr ⟨d, p, hd, hdY, hprime, hp, hrough⟩



theorem shifted_log_le_enlarged_scale (D S X Y : ℝ) (N h : ℕ)
    (hSlog : Real.log 2 ≤ S) (hX : 0 < X)
    (hhi : Real.log X ≤ D * S) (hN : (N : ℝ) ≤ Real.exp (D * S))
    (hh : 1 ≤ h) (hhY : (h : ℝ) ≤ Y) (hYX : Y ≤ X) :
    Real.log ((N + h : ℕ) : ℝ) ≤ (D + 1) * S := by
  have hXS : X ≤ Real.exp (D * S) := by
    have he := Real.exp_le_exp.mpr hhi
    simpa only [Real.exp_log hX] using he
  have htwo : (2 : ℝ) ≤ Real.exp S := by
    have he := Real.exp_le_exp.mpr hSlog
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using he
  have hnpos : 0 < N + h := by omega
  have hnle : ((N + h : ℕ) : ℝ) ≤ Real.exp ((D + 1) * S) := by
    have hhle : (h : ℝ) ≤ Real.exp (D * S) := hhY.trans (hYX.trans hXS)
    calc
      ((N + h : ℕ) : ℝ) ≤ 2 * Real.exp (D * S) := by push_cast; linarith
      _ ≤ Real.exp S * Real.exp (D * S) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hl := Real.log_le_log (by exact_mod_cast hnpos) hnle
  simpa only [Real.log_exp] using hl




theorem eventually_large_class_moment_bound (D r : ℝ) (_hD : 1 ≤ D) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ S : ℝ in atTop, ∀ X Y : ℝ, ∀ N : ℕ,
      S / (2 * Real.log S) ≤ Real.log X → Real.log X ≤ D * S →
      Real.sqrt X ≤ Y → Y ≤ X → (N : ℝ) ≤ Real.exp (D * S) →
      (∑ h ∈ (Finset.Icc 1 ⌊Y⌋₊).filter
        (fun h => DivisorClasses.LargeClass (N + h) (Real.log X) Y),
        (truncatedDivisorCount X (N + h) : ℝ) ^ r) ≤
      2 * Y * Real.exp (r * (1 + Real.log (((D + 1) * S) / Real.log X)) *
        (Real.log X) ^ (1 / 16 : ℝ) + C * Real.log (1 + Real.log (Real.sqrt Y))) := by
  classical
  obtain ⟨C, hC, hbound⟩ := large_prefix_class_sqrt_harmonic_bound r hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 32),
    eventually_ge_atTop (Real.log 2)] with S hSe hSlog
  intro X Y N hlo hhi hXY hYX hN
  have hSpos : 0 < S := (Real.exp_pos 32).trans_le hSe
  have hlog32 : 32 ≤ Real.log S := (Real.le_log_iff_exp_le hSpos).2 hSe
  have hlogpos : 0 < 2 * Real.log S := by linarith
  have hquad := Real.pow_div_factorial_le_exp (Real.log S) (by linarith) 2
  norm_num at hquad
  rw [Real.exp_log hSpos] at hquad
  have hlarge : 16 * Real.log S ≤ S := by
    have hm := mul_nonneg (sub_nonneg.mpr hlog32) (show 0 ≤ Real.log S by linarith)
    nlinarith
  have hratio : 8 ≤ S / (2 * Real.log S) := (le_div_iff₀ hlogpos).2 (by linarith)
  have hlogX : 8 ≤ Real.log X := hratio.trans hlo
  have hX0 : 0 ≤ X := (Real.sqrt_nonneg X).trans (hXY.trans hYX)
  have hX1 : 1 < X := by
    by_contra hx
    have := Real.log_nonpos hX0 (le_of_not_gt hx)
    linarith
  have hXpos : 0 < X := by linarith
  have hXbig : 16 ≤ X := by
    have hexp : Real.exp 8 ≤ X := by
      simpa only [Real.exp_log hXpos] using Real.exp_le_exp.mpr hlogX
    have he := Real.pow_div_factorial_le_exp (8 : ℝ) (by norm_num) 2
    norm_num at he
    linarith
  have hY : 4 ≤ Y := by
    have hsqrt : 4 ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) hX0).2 (by norm_num; exact hXbig)
    exact hsqrt.trans hXY
  apply hbound X ((D + 1) * S) Y N
    ((Finset.Icc 1 ⌊Y⌋₊).filter
      (fun h => DivisorClasses.LargeClass (N + h) (Real.log X) Y))
    hX1 (by nlinarith) hY
  · exact Finset.filter_subset _ _
  · intro h hh
    obtain ⟨hhI, _⟩ := Finset.mem_filter.mp hh
    obtain ⟨hh1, hhY⟩ := Finset.mem_Icc.mp hhI
    have hhYR : (h : ℝ) ≤ Y :=
      (by exact_mod_cast hhY : (h : ℝ) ≤ (⌊Y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    exact shifted_log_le_enlarged_scale D S X Y N h hSlog hXpos hhi hN hh1 hhYR hYX
  · intro h hh
    exact (Finset.mem_filter.mp hh).2.inLargePrefixClass


theorem eventually_large_class_moment_bound_exp (D r : ℝ) (hD : 1 ≤ D) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ S : ℝ in atTop, ∀ v Y : ℝ, ∀ N : ℕ,
      S / (2 * Real.log S) ≤ v → v ≤ D * S →
      Real.exp (v / 2) ≤ Y → Y ≤ Real.exp v → (N : ℝ) ≤ Real.exp (D * S) →
      (∑ h ∈ (Finset.Icc 1 ⌊Y⌋₊).filter
        (fun h => DivisorClasses.LargeClass (N + h) v Y),
        (truncatedDivisorCount (Real.exp v) (N + h) : ℝ) ^ r) ≤
      2 * Y * Real.exp (r * (1 + Real.log (((D + 1) * S) / v)) *
        v ^ (1 / 16 : ℝ) + C * Real.log (1 + Real.log (Real.sqrt Y))) := by
  obtain ⟨C, hC, hbound⟩ := eventually_large_class_moment_bound D r hD hr
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with S hS
  intro v Y N hlo hhi hXY hYX hN
  have hsqrt : Real.sqrt (Real.exp v) = Real.exp (v / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  simpa only [Real.log_exp] using hS (Real.exp v) Y N
    (by simpa only [Real.log_exp] using hlo)
    (by simpa only [Real.log_exp] using hhi)
    (by simpa only [hsqrt] using hXY) hYX hN

end Problem337

end

end OAI



namespace OAI
noncomputable section
open Filter Asymptotics

namespace Problem337.DivisorMomentAbsorption


theorem large_exponent_majorant_littleO (A B : ℝ) :
    (fun S : ℝ => A * (S ^ (1 / 16 : ℝ) * Real.log S) + B * Real.log S)
      =o[atTop] (fun S : ℝ => S ^ (1 / 4 : ℝ)) := by
  have hprod := (isBigO_refl (fun S : ℝ => S ^ (1 / 16 : ℝ)) atTop).mul_isLittleO
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 3 / 16 by norm_num))
  have hprod' : (fun S : ℝ => S ^ (1 / 16 : ℝ) * Real.log S)
      =o[atTop] (fun S : ℝ => S ^ (1 / 4 : ℝ)) := by
    refine hprod.congr' (Filter.Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    rw [← Real.rpow_add hS]
    norm_num
  exact (hprod'.const_mul_left A).add
    ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul_left B)



theorem eventually_absorb_large_contribution (A B C : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ S : ℝ in atTop, ∀ u : ℝ, u ≤ 0 →
      Real.exp (A * S ^ (1 / 16 : ℝ) * Real.log (Real.log S) + B * Real.log S) +
        2 * Real.exp u + C * Real.log S ≤ Real.exp (S ^ (1 / 4 : ℝ)) := by
  have hmajor := (large_exponent_majorant_littleO A B).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hlog := ((isLittleO_log_rpow_atTop
    (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul_left C).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hg := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop 4
  filter_upwards [hmajor, hlog, hg, eventually_ge_atTop (2 : ℝ)] with S hmajor hlog hg hS
  intro u hu
  have hS0 : 0 < S := by linarith
  have hg0 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg hS0.le _
  have hlog0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hmajor' : A * (S ^ (1 / 16 : ℝ) * Real.log S) + B * Real.log S ≤
      S ^ (1 / 4 : ℝ) / 2 := by
    have := (Real.le_norm_self (A * (S ^ (1 / 16 : ℝ) * Real.log S) + B * Real.log S)).trans hmajor
    simpa only [Real.norm_eq_abs, abs_of_nonneg hg0, one_div_mul_eq_div] using this
  have hlog' : C * Real.log S ≤ S ^ (1 / 4 : ℝ) / 2 := by
    have := (Real.le_norm_self (C * Real.log S)).trans hlog
    simpa only [Real.norm_eq_abs, abs_of_nonneg hg0, one_div_mul_eq_div] using this
  have hexponent : A * S ^ (1 / 16 : ℝ) * Real.log (Real.log S) + B * Real.log S ≤
      S ^ (1 / 4 : ℝ) / 2 := by
    apply le_trans _ hmajor'
    have h := mul_le_mul_of_nonneg_left (Real.log_le_self hlog0)
      (mul_nonneg hA (Real.rpow_nonneg hS0.le (1 / 16 : ℝ)))
    nlinarith
  have hE : 3 ≤ Real.exp (S ^ (1 / 4 : ℝ) / 2) := by
    have := Real.add_one_le_exp (S ^ (1 / 4 : ℝ) / 2)
    linarith
  have hu' : Real.exp u ≤ 1 := by
    simpa using Real.exp_le_exp.mpr hu
  have hC : C * Real.log S ≤ Real.exp (S ^ (1 / 4 : ℝ) / 2) :=
    hlog'.trans (by linarith [Real.add_one_le_exp (S ^ (1 / 4 : ℝ) / 2)])
  have hExp : Real.exp (A * S ^ (1 / 16 : ℝ) * Real.log (Real.log S) + B * Real.log S) ≤
      Real.exp (S ^ (1 / 4 : ℝ) / 2) := Real.exp_le_exp.mpr hexponent
  have hSquare : Real.exp (S ^ (1 / 4 : ℝ)) =
      Real.exp (S ^ (1 / 4 : ℝ) / 2) * Real.exp (S ^ (1 / 4 : ℝ) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hSquare]
  nlinarith


theorem eventually_divisor_moment_absorption (A B C : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ S : ℝ in atTop,
      Real.exp (A * S ^ (1 / 16 : ℝ) * Real.log (Real.log S) + B * Real.log S) +
        2 * Real.exp (-S / (200 * Real.log S)) + C * Real.log S ≤
          Real.exp (S ^ (1 / 4 : ℝ)) := by
  filter_upwards [eventually_absorb_large_contribution A B C hA,
    eventually_ge_atTop (2 : ℝ)] with S h hS
  apply h
  apply div_nonpos_of_nonpos_of_nonneg
  · linarith
  · exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))



def largeCoefficient (D r : ℝ) : ℝ :=
  r * (2 + Real.log (2 * (D + 1))) * D ^ (1 / 16 : ℝ)

def harmonicCoefficient (D C : ℝ) : ℝ :=
  C * (1 + Real.log (D + 1)) + Real.log 2

theorem large_contribution_exponent_bound (D r C S v Z : ℝ)
    (hD : 1 ≤ D) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hS : 1 ≤ S) (hlogS : 1 ≤ Real.log S) (hloglogS : 1 ≤ Real.log (Real.log S))
    (hvlo : S / (2 * Real.log S) ≤ v) (hvhi : v ≤ D * S)
    (hZ : 2 ≤ Z) (hZhi : Real.log Z ≤ D * S) :
    Real.log 2 + r * (1 + Real.log ((D + 1) * S / v)) * v ^ (1 / 16 : ℝ) +
        C * Real.log (1 + Real.log Z) ≤
      largeCoefficient D r * S ^ (1 / 16 : ℝ) * Real.log (Real.log S) +
        harmonicCoefficient D C * Real.log S := by
  have hS0 : 0 < S := by linarith
  have hD0 : 0 < D := by linarith
  have hE0 : 0 < D + 1 := by linarith
  have hlS0 : 0 < Real.log S := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hvlo
  have hsize : S ≤ v * (2 * Real.log S) := (div_le_iff₀ (by positivity)).1 hvlo
  have hratio : (D + 1) * S / v ≤ 2 * (D + 1) * Real.log S := by
    apply (div_le_iff₀ hv0).2
    have := mul_le_mul_of_nonneg_left hsize hE0.le
    nlinarith
  have hB : 1 + Real.log ((D + 1) * S / v) ≤
      (2 + Real.log (2 * (D + 1))) * Real.log (Real.log S) := by
    have h := Real.log_le_log (show 0 < (D + 1) * S / v by positivity) hratio
    rw [Real.log_mul (by positivity : 2 * (D + 1) ≠ 0) hlS0.ne'] at h
    have hconst : 0 ≤ 1 + Real.log (2 * (D + 1)) := by
      have := Real.log_nonneg (show 1 ≤ 2 * (D + 1) by linarith)
      linarith
    have hm := mul_le_mul_of_nonneg_left hloglogS hconst
    nlinarith
  have hpow : v ^ (1 / 16 : ℝ) ≤ D ^ (1 / 16 : ℝ) * S ^ (1 / 16 : ℝ) := by
    have h := Real.rpow_le_rpow hv0.le hvhi (show (0 : ℝ) ≤ 1 / 16 by norm_num)
    simpa only [Real.mul_rpow hD0.le hS0.le] using h
  have hcoef : 0 ≤ (2 + Real.log (2 * (D + 1))) * Real.log (Real.log S) := by
    have := Real.log_nonneg (show 1 ≤ 2 * (D + 1) by linarith)
    positivity
  have hlarge : r * (1 + Real.log ((D + 1) * S / v)) * v ^ (1 / 16 : ℝ) ≤
      largeCoefficient D r * S ^ (1 / 16 : ℝ) * Real.log (Real.log S) := by
    calc
      _ ≤ r * ((2 + Real.log (2 * (D + 1))) * Real.log (Real.log S)) *
          v ^ (1 / 16 : ℝ) := by
        gcongr
      _ ≤ r * ((2 + Real.log (2 * (D + 1))) * Real.log (Real.log S)) *
          (D ^ (1 / 16 : ℝ) * S ^ (1 / 16 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hr hcoef)
      _ = _ := by unfold largeCoefficient; ring
  have hZ0 : 0 < 1 + Real.log Z := by
    have := Real.log_nonneg (show 1 ≤ Z by linarith)
    linarith
  have harg : 1 + Real.log Z ≤ (D + 1) * S := by nlinarith
  have hlogE : 0 ≤ Real.log (D + 1) := Real.log_nonneg (by linarith)
  have hharm : Real.log (1 + Real.log Z) ≤ (1 + Real.log (D + 1)) * Real.log S := by
    have h := Real.log_le_log hZ0 harg
    rw [Real.log_mul hE0.ne' hS0.ne'] at h
    have hm := mul_le_mul_of_nonneg_left hlogS hlogE
    nlinarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have htwo := mul_le_mul_of_nonneg_left hlogS hlog2
  have hch := mul_le_mul_of_nonneg_left hharm hC
  unfold harmonicCoefficient
  nlinarith

theorem largeCoefficient_nonneg {D r : ℝ} (hD : 1 ≤ D) (hr : 0 ≤ r) :
    0 ≤ largeCoefficient D r := by
  have := Real.log_nonneg (show 1 ≤ 2 * (D + 1) by linarith)
  unfold largeCoefficient
  positivity

theorem harmonicCoefficient_nonneg {D C : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C) :
    0 ≤ harmonicCoefficient D C := by
  have := Real.log_nonneg (show 1 ≤ D + 1 by linarith)
  have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  unfold harmonicCoefficient
  positivity



theorem eventually_large_contribution_bound (D r C : ℝ)
    (hD : 1 ≤ D) (hr : 0 ≤ r) (hC : 0 ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ v Z : ℝ,
      S / (2 * Real.log S) ≤ v → v ≤ D * S → 2 ≤ Z → Real.log Z ≤ D * S →
      2 * Real.exp (r * (1 + Real.log ((D + 1) * S / v)) * v ^ (1 / 16 : ℝ) +
          C * Real.log (1 + Real.log Z)) ≤
        Real.exp (largeCoefficient D r * S ^ (1 / 16 : ℝ) * Real.log (Real.log S) +
          harmonicCoefficient D C * Real.log S) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with S hS hlogS hloglogS
  intro v Z hvlo hvhi hZ hZhi
  have h := large_contribution_exponent_bound D r C S v Z hD hr hC
    hS hlogS hloglogS hvlo hvhi hZ hZhi
  calc
    _ = Real.exp (Real.log 2 +
        (r * (1 + Real.log ((D + 1) * S / v)) * v ^ (1 / 16 : ℝ) +
          C * Real.log (1 + Real.log Z))) := by
      rw [Real.exp_add (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Problem337.DivisorMomentAbsorption

end

end OAI



namespace OAI
open Filter

namespace Problem337.DivisorMomentFinalBudget



theorem eventually_sqrt_cutoff_window (D : ℝ) :
    ∀ᶠ S : ℝ in atTop, ∀ v Y : ℝ,
      S / (2 * Real.log S) ≤ v → v ≤ D * S →
      Real.exp (v / 2) ≤ Y → Y ≤ Real.exp v →
      0 ≤ v ∧ 2 ≤ Real.sqrt Y ∧ Real.log (Real.sqrt Y) ≤ D * S := by
  have hlog := Real.isLittleO_log_id_atTop.bound
    (show (0 : ℝ) < 1 / 12 by norm_num)
  filter_upwards [hlog, eventually_ge_atTop (2 : ℝ)] with S hlog hS
  intro v Y hvlow hvup hYlow hYup
  have hSpos : 0 < S := by linarith
  have hlogpos : 0 < Real.log S := Real.log_pos (by linarith)
  have hlogbound : Real.log S ≤ S / 12 := by
    simpa only [Real.norm_eq_abs, id_eq, abs_of_pos hSpos,
      abs_of_pos hlogpos, one_div_mul_eq_div] using hlog
  have hv6 : 6 ≤ v := by
    apply le_trans _ hvlow
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.log S)).mpr
    linarith
  have hY4 : 4 ≤ Y := by
    have := Real.add_one_le_exp (v / 2)
    linarith
  have hYpos : 0 < Y := by linarith
  have hlogY : Real.log Y ≤ v := (Real.log_le_iff_le_exp hYpos).mpr hYup
  refine ⟨by linarith, ?_, ?_⟩
  · apply Real.le_sqrt_of_sq_le
    norm_num
    exact hY4
  · rw [Real.log_sqrt hYpos.le]
    linarith




theorem final_budget_of_large_majorant
    (D r C A B : ℝ) (hA : 0 ≤ A)
    (hlarge : ∀ᶠ S : ℝ in atTop, ∀ v Z : ℝ,
      S / (2 * Real.log S) ≤ v → v ≤ D * S → 2 ≤ Z →
      Real.log Z ≤ D * S →
      2 * Real.exp (r * (1 + Real.log ((D + 1) * S / v)) *
        v ^ (1 / 16 : ℝ) + C * Real.log (1 + Real.log Z)) ≤
      Real.exp (A * S ^ (1 / 16 : ℝ) * Real.log (Real.log S) +
        B * Real.log S)) :
    ∀ᶠ S : ℝ in atTop, ∀ v Y : ℝ,
      S / (2 * Real.log S) ≤ v → v ≤ D * S →
      Real.exp (v / 2) ≤ Y → Y ≤ Real.exp v →
      2 * Real.exp (r * (1 + Real.log ((D + 1) * S / v)) *
        v ^ (1 / 16 : ℝ) + C * Real.log (1 + Real.log (Real.sqrt Y))) +
        2 * Real.exp (-v / 100) + (6 / Real.log 2) * Real.log S ≤
      Real.exp (S ^ (1 / 4 : ℝ)) := by
  filter_upwards [hlarge, eventually_sqrt_cutoff_window D,
    DivisorMomentAbsorption.eventually_absorb_large_contribution A B
      (6 / Real.log 2) hA] with S hlarge hwindow habsorb
  intro v Y hvlow hvup hYlow hYup
  obtain ⟨hv0, hZlow, hZup⟩ := hwindow v Y hvlow hvup hYlow hYup
  have hmajor := hlarge v (Real.sqrt Y) hvlow hvup hZlow hZup
  have hfinal := habsorb (-v / 100) (by linarith)
  linarith



theorem eventually_divisor_moment_final_budget
    (D r C : ℝ) (hD : 1 ≤ D) (hr : 0 ≤ r) (hC : 0 ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ v Y : ℝ,
      S / (2 * Real.log S) ≤ v → v ≤ D * S →
      Real.exp (v / 2) ≤ Y → Y ≤ Real.exp v →
      2 * Real.exp (r * (1 + Real.log ((D + 1) * S / v)) *
        v ^ (1 / 16 : ℝ) + C * Real.log (1 + Real.log (Real.sqrt Y))) +
        2 * Real.exp (-v / 100) + (6 / Real.log 2) * Real.log S ≤
      Real.exp (S ^ (1 / 4 : ℝ)) := by
  exact final_budget_of_large_majorant D r C
    (DivisorMomentAbsorption.largeCoefficient D r)
    (DivisorMomentAbsorption.harmonicCoefficient D C)
    (DivisorMomentAbsorption.largeCoefficient_nonneg hD hr)
    (DivisorMomentAbsorption.eventually_large_contribution_bound D r C hD hr hC)


theorem eventually_divisor_moment_weighted_budget
    (D r C : ℝ) (hD : 1 ≤ D) (hr : 0 ≤ r) (hC : 0 ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ v Y : ℝ,
      S / (2 * Real.log S) ≤ v → v ≤ D * S →
      Real.exp (v / 2) ≤ Y → Y ≤ Real.exp v →
      2 * Y * Real.exp (r * (1 + Real.log ((D + 1) * S / v)) *
        v ^ (1 / 16 : ℝ) + C * Real.log (1 + Real.log (Real.sqrt Y))) +
        2 * Y * Real.exp (-v / 100) +
        Y * ((6 / Real.log 2) * Real.log S) ≤
      Y * Real.exp (S ^ (1 / 4 : ℝ)) := by
  filter_upwards [eventually_divisor_moment_final_budget D r C hD hr hC]
    with S hS
  intro v Y hvlow hvup hYlow hYup
  have h := mul_le_mul_of_nonneg_left (hS v Y hvlow hvup hYlow hYup)
    ((Real.exp_pos (v / 2)).le.trans hYlow)
  nlinarith

end Problem337.DivisorMomentFinalBudget

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
open Filter

namespace Problem337.DivisorClasses

open scoped Classical




theorem eventually_class_budget_assembly (D r C : ℝ)
    (hD : 1 ≤ D) (hr : 0 ≤ r) (hC : 0 ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ v Y : ℝ,
      S / (2 * Real.log S) ≤ v → v ≤ D * S →
      Real.exp (v / 2) ≤ Y → Y ≤ Real.exp v →
      ∀ (H : Finset ℕ) (n : ℕ → ℕ) (w : ℕ → ℝ),
      (∀ i ∈ H, 0 ≤ w i) →
      (∑ i ∈ H with LargeClass (n i) v Y, w i) ≤
        2 * Y * Real.exp (r * (1 + Real.log ((D + 1) * S / v)) *
          v ^ (1 / 16 : ℝ) + C * Real.log (1 + Real.log (Real.sqrt Y))) →
      (∑ i ∈ H with SmallClass (n i) S v Y, w i) ≤
        2 * Y * Real.exp (-v / 100) →
      (∀ j : ℕ, (∑ i ∈ H with BandClass (n i) S v Y j, w i) ≤ 2 * Y) →
      (∑ i ∈ H, w i) ≤ Y * Real.exp (S ^ (1 / 4 : ℝ)) := by
  filter_upwards [DyadicBands.eventually_divisor_band_cover D,
    DivisorMomentFinalBudget.eventually_divisor_moment_weighted_budget D r C hD hr hC,
    DivisorMomentFinalBudget.eventually_sqrt_cutoff_window D,
    eventually_ge_atTop (2 : ℝ)] with S hcover hbudget hwindow hS
  intro v Y hvlo hvhi hYlo hYhi H n w hw hlarge hsmall hband
  have hY0 : 0 ≤ Y := (Real.exp_pos (v / 2)).le.trans hYlo
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexists : ∃ J : ℕ, (J : ℝ) ≤ (3 / Real.log 2) * Real.log S ∧
      ∀ x : ℝ, 4 * Real.log S ≤ x → x < v ^ (15 / 16 : ℝ) →
        ∃ j : ℕ, j < J ∧ DyadicBands.InBand (4 * Real.log S) j x := by
    by_cases hrange : 4 * Real.log S ≤ v ^ (15 / 16 : ℝ)
    · exact hcover v hvlo hvhi hrange
    · refine ⟨0, ?_, ?_⟩
      · simp only [Nat.cast_zero]
        positivity
      · intro x hx hxv
        exact (hrange (hx.trans hxv.le)).elim
  obtain ⟨J, hJ, hbands⟩ := hexists
  have hsqrt : 1 ≤ Real.sqrt Y := by
    have := (hwindow v Y hvlo hvhi hYlo hYhi).2.1
    linarith
  have hsum := sum_le_class_bounds H n w S v Y J
    (2 * Y * Real.exp (r * (1 + Real.log ((D + 1) * S / v)) *
      v ^ (1 / 16 : ℝ) + C * Real.log (1 + Real.log (Real.sqrt Y))))
    (2 * Y * Real.exp (-v / 100)) (2 * Y) hsqrt hbands hw hlarge hsmall
    (fun j _ => hband j)
  have hJY : (J : ℝ) * (2 * Y) ≤ Y * ((6 / Real.log 2) * Real.log S) := by
    calc
      _ ≤ (3 / Real.log 2) * Real.log S * (2 * Y) :=
        mul_le_mul_of_nonneg_right hJ (show 0 ≤ 2 * Y by positivity)
      _ = _ := by ring
  have hfinal := hbudget v Y hvlo hvhi hYlo hYhi
  linarith

end Problem337.DivisorClasses

end

end OAI






namespace OAI
noncomputable section

open Filter
open scoped BigOperators

namespace Problem337.DivisorMoment

open scoped Classical




theorem eventually_uniform_divisor_moment_exp (D r : ℝ)
    (hD : 1 ≤ D) (hr : 0 ≤ r) :
    ∀ᶠ S : ℝ in atTop, ∀ v Y : ℝ, ∀ N : ℕ,
      S / (2 * Real.log S) ≤ v → v ≤ D * S →
      Real.exp (v / 2) ≤ Y → Y ≤ Real.exp v →
      (N : ℝ) ≤ Real.exp (D * S) →
      (∑ h ∈ Finset.Icc 1 ⌊Y⌋₊,
        (truncatedDivisorCount (Real.exp v) (N + h) : ℝ) ^ r) ≤
        Y * Real.exp (S ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, hC, hlarge⟩ := eventually_large_class_moment_bound_exp D r hD hr
  filter_upwards [hlarge, small_class_truncated_moment_bound D r hD hr,
    eventually_intermediate_band_budget D r hD hr,
    DivisorClasses.eventually_class_budget_assembly D r C hD hr hC.le]
    with S hlarge hsmall hband hassemble
  intro v Y N hvlo hvhi hYlo hYhi hN
  have hYpos : 0 < Y := (Real.exp_pos (v / 2)).trans_le hYlo
  have hsqrt : Real.sqrt (Real.exp v) = Real.exp (v / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  apply hassemble v Y hvlo hvhi hYlo hYhi (Finset.Icc 1 ⌊Y⌋₊)
    (fun h => N + h) (fun h => (truncatedDivisorCount (Real.exp v) (N + h) : ℝ) ^ r)
  · intro h hh
    positivity
  · exact hlarge v Y N hvlo hvhi hYlo hYhi hN
  · simpa only [Real.log_exp] using hsmall (Real.exp v) Y N
      (by simpa only [Real.log_exp] using hvlo)
      (by simpa only [Real.log_exp] using hvhi)
      (by simpa only [hsqrt] using hYlo) hYhi hN
  · intro j
    by_cases hj : 4 * Real.log S * 2 ^ j ≤ v ^ (15 / 16 : ℝ)
    · exact hband v Y N j hvlo hvhi hYlo hYhi hN hj
    · have hempty : (Finset.Icc 1 ⌊Y⌋₊).filter
          (fun h => DivisorClasses.BandClass (N + h) S v Y j) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro h hh hb
        exact hj (DivisorClasses.band_scale_lt hb).le
      simp only [hempty, Finset.sum_empty]
      positivity



theorem eventually_uniform_divisor_moment (D r : ℝ)
    (hD : 1 ≤ D) (hr : 0 ≤ r) :
    ∀ᶠ S : ℝ in atTop, ∀ X Y : ℝ, ∀ N : ℕ,
      S / (2 * Real.log S) ≤ Real.log X → Real.log X ≤ D * S →
      Real.sqrt X ≤ Y → Y ≤ X → (N : ℝ) ≤ Real.exp (D * S) →
      (∑ h ∈ Finset.Icc 1 ⌊Y⌋₊,
        (truncatedDivisorCount X (N + h) : ℝ) ^ r) ≤
        Y * Real.exp (S ^ (1 / 4 : ℝ)) := by
  filter_upwards [eventually_uniform_divisor_moment_exp D r hD hr,
    eventually_ge_atTop (2 : ℝ)] with S hmoment hS
  intro X Y N hvlo hvhi hYlo hYhi hN
  have hSpos : 0 < S := by linarith
  have hlogS : 0 < Real.log S := Real.log_pos (by linarith)
  have hlogX : 0 < Real.log X :=
    (by positivity : 0 < S / (2 * Real.log S)).trans_le hvlo
  have hXnonneg : 0 ≤ X := (Real.sqrt_nonneg X).trans (hYlo.trans hYhi)
  have hX : 1 < X := (Real.log_pos_iff hXnonneg).mp hlogX
  have hXpos : 0 < X := by linarith
  have hsqrt : Real.exp (Real.log X / 2) = Real.sqrt X := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hXpos]
    congr 1
    ring
  simpa only [Real.exp_log hXpos] using hmoment (Real.log X) Y N hvlo hvhi
    (by simpa only [hsqrt] using hYlo)
    (by simpa only [Real.exp_log hXpos] using hYhi) hN

end Problem337.DivisorMoment

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
open Filter

namespace Problem337


theorem eventually_density_divisor_moment (D r : ℝ) (hD : 1 ≤ D) (hr : 0 ≤ r) :
    ∀ᶠ S : ℝ in atTop, ∀ (X Y : ℝ) (N : ℕ),
      S / (2 * Real.log S) ≤ Real.log X → Real.log X ≤ D * S →
      Real.sqrt X ≤ Y → Y ≤ X → (N : ℝ) ≤ Real.exp (D * S) →
      (∑ h ∈ Finset.Icc 1 ⌊Y⌋₊, densityDivisorCount X (N + h) ^ r) ≤
        Y * Real.exp (S ^ (1 / 4 : ℝ)) := by
  simpa only [densityDivisorCount_eq_truncated] using
    DivisorMoment.eventually_uniform_divisor_moment D r hD hr




theorem eventually_residue_level_moment
    (DM η r : ℝ) (hDM : 1 < DM) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hr : 0 ≤ r) :
    ∀ᶠ S : ℝ in atTop, ∀ C M : ℕ, 0 < C → 0 < M →
      (C : ℝ) ≤ Real.exp (8 * (DM + 2) * S) →
      (M : ℝ) ≤ Real.exp (DM * S) →
      ∀ j : ℕ, j < ResidueLevels.depth ((DM + 2) * S) (ResidueLevels.scale S) η →
      ∀ t : ℕ, t ∣ M →
      (∑ h ∈ Finset.Icc 1
          ⌊ResidueLevels.level ((DM + 2) * S) (ResidueLevels.scale S) η (j + 1)⌋₊,
        densityDivisorCount
          (ResidueLevels.level ((DM + 2) * S) (ResidueLevels.scale S) η j)
          (ResidueLevels.factor ((DM + 2) * S) (ResidueLevels.scale S) η S C j * t + h)
          ^ r) ≤
        ResidueLevels.level ((DM + 2) * S) (ResidueLevels.scale S) η (j + 1) *
          Real.exp (S ^ (1 / 4 : ℝ)) := by
  exact eventually_residue_level_moment_of_uniform DM η r hDM hη hηhalf
    (DivisorMoment.eventually_uniform_divisor_moment (densityMomentParameter DM) r
      (densityMomentParameter_ge_one hDM) hr)

end Problem337

end

end OAI



namespace OAI
open scoped BigOperators
open Complex ComplexConjugate

namespace Problem337

lemma re_finset_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ a ∈ s, f a).re = ∑ a ∈ s, (f a).re :=
  map_sum Complex.reAddGroupHom f s


theorem finite_complex_second_moment_identity {α β : Type*}
    (U : Finset α) (T : Finset β) (z : α → β → ℂ) :
    (∑ u ∈ U, ‖∑ t ∈ T, z u t‖ ^ 2) =
      ∑ t ∈ T, ∑ s ∈ T, (∑ u ∈ U, z u t * conj (z u s)).re := by
  have hpoint (u : α) : ‖∑ t ∈ T, z u t‖ ^ 2 =
      ∑ t ∈ T, ∑ s ∈ T, (z u t * conj (z u s)).re := by
    calc
      ‖∑ t ∈ T, z u t‖ ^ 2 =
          ((∑ t ∈ T, z u t) * conj (∑ t ∈ T, z u t)).re := by
            rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      _ = _ := by
        simp only [map_sum, Finset.sum_mul, Finset.mul_sum, re_finset_sum]
        rw [Finset.sum_comm]
  simp_rw [hpoint, re_finset_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.sum_comm]



theorem finite_complex_second_moment_bound {α β : Type*}
    (U : Finset α) (T : Finset β) (z : α → β → ℂ) (E : ℝ)
    (hunit : ∀ u ∈ U, ∀ t ∈ T, ‖z u t‖ = 1)
    (hcorr : ∀ t ∈ T, ∀ s ∈ T, t ≠ s →
      ‖∑ u ∈ U, z u t * conj (z u s)‖ ≤ E) :
    (∑ u ∈ U, ‖∑ t ∈ T, z u t‖ ^ 2) ≤
      (U.card : ℝ) * T.card + (T.card : ℝ) * (T.card - 1 : ℝ) * E := by
  classical
  rw [finite_complex_second_moment_identity]
  have hentry (t : β) (ht : t ∈ T) (s : β) (hs : s ∈ T) :
      (∑ u ∈ U, z u t * conj (z u s)).re ≤
        E + if t = s then (U.card : ℝ) - E else 0 := by
    by_cases hts : t = s
    · subst s
      have hd : (∑ u ∈ U, z u t * conj (z u t)).re = U.card := by
        simp only [re_finset_sum, Complex.mul_conj, Complex.ofReal_re]
        calc
          (∑ u ∈ U, Complex.normSq (z u t)) = ∑ _u ∈ U, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [Complex.normSq_eq_norm_sq, hunit u hu t ht]
            norm_num
          _ = _ := by simp
      simp [hd]
    · simpa [hts] using (Complex.re_le_norm (∑ u ∈ U, z u t * conj (z u s))).trans
        (hcorr t ht s hs hts)
  calc
    (∑ t ∈ T, ∑ s ∈ T, (∑ u ∈ U, z u t * conj (z u s)).re) ≤
        ∑ t ∈ T, ∑ s ∈ T, (E + if t = s then (U.card : ℝ) - E else 0) := by
      apply Finset.sum_le_sum
      intro t ht
      exact Finset.sum_le_sum (fun s hs => hentry t ht s hs)
    _ = (T.card : ℝ) * ((T.card : ℝ) * E + (U.card : ℝ) - E) := by
      have hrow (t : β) (ht : t ∈ T) :
          (∑ s ∈ T, (E + if t = s then (U.card : ℝ) - E else 0)) =
            (T.card : ℝ) * E + (U.card : ℝ) - E := by
        simp [Finset.sum_add_distrib, ht]
        ring
      simp_rw [Finset.sum_congr rfl hrow]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by ring


theorem finite_complex_second_moment_normalized {α β : Type*}
    (U : Finset α) (T : Finset β) (z : α → β → ℂ) (E : ℝ)
    (hU : U.Nonempty) (hT : T.Nonempty) (hE : 0 ≤ E)
    (hunit : ∀ u ∈ U, ∀ t ∈ T, ‖z u t‖ = 1)
    (hcorr : ∀ t ∈ T, ∀ s ∈ T, t ≠ s →
      ‖∑ u ∈ U, z u t * conj (z u s)‖ ≤ E) :
    (∑ u ∈ U, ‖(∑ t ∈ T, z u t) / (T.card : ℂ)‖ ^ 2) / (U.card : ℝ) ≤
      1 / (T.card : ℝ) + E / (U.card : ℝ) := by
  have hu : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have ht : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hraw := finite_complex_second_moment_bound U T z E hunit hcorr
  have hweak : (∑ u ∈ U, ‖∑ t ∈ T, z u t‖ ^ 2) ≤
      (U.card : ℝ) * T.card + (T.card : ℝ) ^ 2 * E := by
    nlinarith
  simp only [norm_div, Complex.norm_natCast, div_pow]
  rw [← Finset.sum_div]
  apply (div_le_iff₀ hu).mpr
  apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
  have heq : ((1 / (T.card : ℝ) + E / (U.card : ℝ)) * U.card) * (T.card : ℝ)^2 =
      (U.card : ℝ) * T.card + (T.card : ℝ)^2 * E := by
    field_simp
  rw [heq]
  exact hweak

end Problem337

end OAI



namespace OAI
open scoped BigOperators
open ComplexConjugate

namespace Problem337


theorem norm_sum_sq_le_card_mul_sum_norm_sq {α : Type*}
    (U : Finset α) (f : α → ℂ) :
    ‖∑ u ∈ U, f u‖ ^ 2 ≤ (U.card : ℝ) * ∑ u ∈ U, ‖f u‖ ^ 2 := by
  have hn := norm_sum_le U f
  have hs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun u => ‖f u‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hs



theorem averaged_columns_correlation_bound {α β : Type*}
    (U : Finset α) (T : Finset β) (z : α → β → ℂ)
    (S : ℂ) (D E : ℝ)
    (hcol : ∀ t ∈ T, ∑ u ∈ U, z u t = S)
    (hdiag : ∀ t ∈ T, ∑ u ∈ U, ‖z u t‖ ^ 2 ≤ D)
    (hcorr : ∀ t ∈ T, ∀ s ∈ T, t ≠ s →
      ‖∑ u ∈ U, z u t * conj (z u s)‖ ≤ E) :
    (T.card : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
      (U.card : ℝ) * ((T.card : ℝ) * D +
        (T.card : ℝ) * (T.card - 1 : ℝ) * E) := by
  classical
  have havg : (∑ u ∈ U, ∑ t ∈ T, z u t) = (T.card : ℂ) * S := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_congr rfl hcol]
    simp
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq U (fun u => ∑ t ∈ T, z u t)
  rw [havg, norm_mul, Complex.norm_natCast, mul_pow] at hcs
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [finite_complex_second_moment_identity]
  have hentry (t : β) (ht : t ∈ T) (s : β) (hs : s ∈ T) :
      (∑ u ∈ U, z u t * conj (z u s)).re ≤
        E + if t = s then D - E else 0 := by
    by_cases heq : t = s
    · subst s
      simp only [re_finset_sum, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, ite_true, add_sub_cancel]
      exact hdiag t ht
    · simpa [heq] using (Complex.re_le_norm _).trans (hcorr t ht s hs heq)
  calc
    (∑ t ∈ T, ∑ s ∈ T, (∑ u ∈ U, z u t * conj (z u s)).re) ≤
        ∑ t ∈ T, ∑ s ∈ T, (E + if t = s then D - E else 0) := by
      exact Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun s hs => hentry t ht s hs))
    _ = (T.card : ℝ) * D + (T.card : ℝ) * (T.card - 1 : ℝ) * E := by
      have hrow (t : β) (ht : t ∈ T) :
          (∑ s ∈ T, (E + if t = s then D - E else 0)) =
            (T.card : ℝ) * E + D - E := by
        simp [Finset.sum_add_distrib, ht]
        ring
      simp_rw [Finset.sum_congr rfl hrow]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring



theorem sum_shift_supported {M : Type*} [AddCommMonoid M]
    (a : ℤ → M) (N H : ℕ) (t : ℤ) (ht0 : 0 ≤ t) (htH : t ≤ H)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0) :
    (∑ n ∈ Finset.Icc (1 - (H : ℤ)) N, a (n + t)) =
      ∑ n ∈ Finset.Icc (1 : ℤ) N, a n := by
  classical
  apply Finset.sum_bij_ne_zero (fun n _ _ => n + t)
  · intro n hn hne
    by_contra hout
    exact hne (hsupport (n + t) hout)
  · intro n hn hn0 m hm hm0 heq
    omega
  · intro n hn hn0
    refine ⟨n - t, ?_, ?_, by omega⟩
    · simp only [Finset.mem_Icc] at hn ⊢
      omega
    · simpa using hn0
  · intros
    rfl



theorem van_der_corput_interval_exact
    (a : ℤ → ℂ) (N H : ℕ) (hH : 1 ≤ H) (E : ℝ) (hE : 0 ≤ E)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0)
    (hnorm : ∀ n : ℤ, ‖a n‖ ≤ 1)
    (hcorr : ∀ h : ℤ, -(H : ℤ) < h → h < H → h ≠ 0 →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a (n + h) * conj (a n)‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ^ 2 ≤
      ((N : ℝ) + H) * ((N : ℝ) / H + E) := by
  classical
  let U := Finset.Icc (1 - (H : ℤ)) (N : ℤ)
  let T := Finset.range H
  let z : ℤ → ℕ → ℂ := fun n t => a (n + t)
  have hcardU : (U.card : ℝ) = (N : ℝ) + H := by
    dsimp [U]
    rw [Int.card_Icc]
    have heq : (N : ℤ) + 1 - (1 - (H : ℤ)) = ((N + H : ℕ) : ℤ) := by omega
    rw [heq]
    norm_cast
  have hcol (t : ℕ) (ht : t ∈ T) :
      (∑ n ∈ U, z n t) = ∑ n ∈ Finset.Icc (1 : ℤ) N, a n := by
    exact sum_shift_supported a N H t (by omega) (by have := Finset.mem_range.mp ht; omega) hsupport
  have hdiag (t : ℕ) (ht : t ∈ T) : (∑ n ∈ U, ‖z n t‖ ^ 2) ≤ (N : ℝ) := by
    have hs : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → ‖a n‖ ^ 2 = 0 := by
      intro n hn
      simp [hsupport n hn]
    have heq := sum_shift_supported (fun n => ‖a n‖ ^ 2) N H t
      (by omega) (by have := Finset.mem_range.mp ht; omega) hs
    change (∑ n ∈ U, ‖a (n + t)‖ ^ 2) ≤ (N : ℝ)
    rw [heq]
    calc
      (∑ n ∈ Finset.Icc (1 : ℤ) N, ‖a n‖ ^ 2) ≤
          ∑ _n ∈ Finset.Icc (1 : ℤ) N, (1 : ℝ) := by
        exact Finset.sum_le_sum (fun n _ => by have := hnorm n; have := norm_nonneg (a n); nlinarith)
      _ = (N : ℝ) := by simp [Int.card_Icc]
  have hcorr' (t : ℕ) (ht : t ∈ T) (s : ℕ) (hs : s ∈ T) (hne : t ≠ s) :
      ‖∑ n ∈ U, z n t * conj (z n s)‖ ≤ E := by
    let b : ℤ → ℂ := fun n => a (n + ((t : ℤ) - s)) * conj (a n)
    have hb : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → b n = 0 := by
      intro n hn
      simp [b, hsupport n hn]
    have heq := sum_shift_supported b N H s (by omega)
      (by have := Finset.mem_range.mp hs; omega) hb
    have hz : (∑ n ∈ U, z n t * conj (z n s)) = ∑ n ∈ U, b (n + s) := by
      apply Finset.sum_congr rfl
      intro n hn
      simp [z, b]
    rw [hz, heq]
    apply hcorr
    · have := Finset.mem_range.mp ht
      have := Finset.mem_range.mp hs
      omega
    · have := Finset.mem_range.mp ht
      have := Finset.mem_range.mp hs
      omega
    · omega
  have hraw := averaged_columns_correlation_bound U T z
    (∑ n ∈ Finset.Icc (1 : ℤ) N, a n) N E hcol hdiag hcorr'
  have hHR : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  simp only [T, Finset.card_range, hcardU] at hraw
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hHR)).mp
  have hweak : (H : ℝ)^2 * ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖^2 ≤
      ((N : ℝ) + H) * ((H : ℝ) * N + (H : ℝ)^2 * E) := by
    apply hraw.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have heq : (((N : ℝ) + H) * ((N : ℝ) / H + E)) * (H : ℝ)^2 =
      ((N : ℝ) + H) * ((H : ℝ) * N + (H : ℝ)^2 * E) := by
    field_simp
  rw [heq]
  simpa [mul_comm] using hweak



theorem interval_correlation_neg (a : ℤ → ℂ) (N : ℕ) (h : ℤ)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0) :
    (∑ n ∈ Finset.Icc (1 : ℤ) N, a (n + -h) * conj (a n)) =
      conj (∑ n ∈ Finset.Icc (1 : ℤ) N, a (n + h) * conj (a n)) := by
  classical
  rw [map_sum]
  apply Finset.sum_bij_ne_zero (fun n _ _ => n - h)
  · intro n hn hn0
    by_contra hout
    have hz := hsupport (n - h) hout
    simp [sub_eq_add_neg] at hz
    simp [hz] at hn0
  · intro n hn hn0 m hm hm0 heq
    omega
  · intro n hn hn0
    have hmem : n + h ∈ Finset.Icc (1 : ℤ) N := by
      by_contra hout
      have hz := hsupport (n + h) hout
      simp [hz] at hn0
    refine ⟨n + h, hmem, ?_, by omega⟩
    simpa [map_mul, mul_comm] using hn0
  · intro n hn hn0
    simp [map_mul, sub_eq_add_neg, mul_comm]



theorem van_der_corput_interval
    (a : ℤ → ℂ) (N H : ℕ) (hH : 1 ≤ H) (hHN : H ≤ N)
    (E : ℝ) (hE : 0 ≤ E)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0)
    (hnorm : ∀ n : ℤ, ‖a n‖ ≤ 1)
    (hcorr : ∀ h : ℤ, 0 < h → h < H →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a (n + h) * conj (a n)‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ^ 2 ≤
      2 * (N : ℝ)^2 / H + 2 * (N : ℝ) * E := by
  have hsym : ∀ h : ℤ, -(H : ℤ) < h → h < H → h ≠ 0 →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a (n + h) * conj (a n)‖ ≤ E := by
    intro h hl hu hn
    by_cases hp : 0 < h
    · exact hcorr h hp hu
    · have hneg : 0 < -h := by omega
      have hnegb : -h < (H : ℤ) := by omega
      have heq := interval_correlation_neg a N (-h) hsupport
      simp only [neg_neg] at heq
      rw [heq, Complex.norm_conj]
      exact hcorr (-h) hneg hnegb
  have hraw := van_der_corput_interval_exact a N H hH E hE hsupport hnorm hsym
  have hHR : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hHNR : (H : ℝ) ≤ N := by exact_mod_cast hHN
  calc
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ^ 2 ≤
        ((N : ℝ) + H) * ((N : ℝ) / H + E) := hraw
    _ ≤ (2 * (N : ℝ)) * ((N : ℝ) / H + E) := by
      apply mul_le_mul_of_nonneg_right (by linarith)
      positivity
    _ = 2 * (N : ℝ)^2 / H + 2 * (N : ℝ) * E := by ring


theorem van_der_corput_interval_normalized
    (a : ℤ → ℂ) (N H : ℕ) (hH : 1 ≤ H) (hHN : H ≤ N)
    (E : ℝ) (hE : 0 ≤ E)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0)
    (hnorm : ∀ n : ℤ, ‖a n‖ ≤ 1)
    (hcorr : ∀ h : ℤ, 0 < h → h < H →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a (n + h) * conj (a n)‖ ≤ E) :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ^ 2 / (N : ℝ)^2 ≤
      2 / (H : ℝ) + 2 * E / N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hHR : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  apply (div_le_iff₀ (sq_pos_of_pos hNR)).mpr
  have hraw := van_der_corput_interval a N H hH hHN E hE hsupport hnorm hcorr
  have heq : (2 / (H : ℝ) + 2 * E / N) * (N : ℝ)^2 =
      2 * (N : ℝ)^2 / H + 2 * (N : ℝ) * E := by
    field_simp
  rw [heq]
  exact hraw

end Problem337

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
open ComplexConjugate
namespace Problem337


def correlationShift (a : ℤ → ℂ) (h : ℤ) : ℤ → ℂ :=
  fun n => a (n + h) * conj (a n)


def iteratedCorrelation (a : ℤ → ℂ) : List ℤ → ℤ → ℂ
  | [] => a
  | h :: hs => iteratedCorrelation (correlationShift a h) hs

theorem correlationShift_supported (a : ℤ → ℂ) (N : ℕ) (h : ℤ)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0) :
    ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → correlationShift a h n = 0 := by
  intro n hn
  simp [correlationShift, hsupport n hn]

theorem correlationShift_norm_le_one (a : ℤ → ℂ) (h : ℤ)
    (hnorm : ∀ n : ℤ, ‖a n‖ ≤ 1) :
    ∀ n : ℤ, ‖correlationShift a h n‖ ≤ 1 := by
  intro n
  simp only [correlationShift, norm_mul, Complex.norm_conj]
  have h := mul_le_mul (hnorm (n + h)) (hnorm n) (norm_nonneg (a n)) (by norm_num : (0 : ℝ) ≤ 1)
  simpa using h


def differencingBudget (H : ℕ) : ℕ → ℝ → ℝ
  | 0, B => B
  | r + 1, B => Real.sqrt (2 / (H : ℝ) + 2 * differencingBudget H r B)

theorem differencingBudget_nonneg (H r : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ differencingBudget H r B := by
  cases r with
  | zero => exact hB
  | succ r => exact Real.sqrt_nonneg _



theorem iterated_differencing_bound (r : ℕ) (N H : ℕ)
    (hH : 1 ≤ H) (hHN : H ≤ N) (B : ℝ) (hB : 0 ≤ B)
    (a : ℤ → ℂ)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0)
    (hnorm : ∀ n : ℤ, ‖a n‖ ≤ 1)
    (hterminal : ∀ hs : List ℤ, hs.length = r →
      (∀ h ∈ hs, 0 < h ∧ h < H) →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, iteratedCorrelation a hs n‖ / (N : ℝ) ≤ B) :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ / (N : ℝ) ≤ differencingBudget H r B := by
  induction r generalizing a with
  | zero =>
    simpa [differencingBudget, iteratedCorrelation] using
      hterminal [] rfl (by simp)
  | succ r ih =>
    have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hbudget : 0 ≤ differencingBudget H r B := differencingBudget_nonneg H r hB
    have hcorr (h : ℤ) (hh : 0 < h) (hhH : h < H) :
        ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a (n + h) * conj (a n)‖ ≤
          (N : ℝ) * differencingBudget H r B := by
      have hchild := ih (correlationShift a h)
        (correlationShift_supported a N h hsupport)
        (correlationShift_norm_le_one a h hnorm) (by
          intro hs hlen hgood
          simpa [iteratedCorrelation] using hterminal (h :: hs) (by simp [hlen])
            (by simpa only [List.mem_cons, forall_eq_or_imp] using And.intro (And.intro hh hhH) hgood))
      have := (div_le_iff₀ hNR).mp hchild
      simpa [correlationShift, mul_comm] using this
    have hvdc := van_der_corput_interval_normalized a N H hH hHN
      ((N : ℝ) * differencingBudget H r B) (mul_nonneg (le_of_lt hNR) hbudget)
      hsupport hnorm hcorr
    have hcancel : 2 * ((N : ℝ) * differencingBudget H r B) / N =
        2 * differencingBudget H r B := by field_simp
    rw [hcancel, ← div_pow] at hvdc
    exact (Real.le_sqrt (div_nonneg (norm_nonneg _) (le_of_lt hNR)) (by positivity)).mpr hvdc



theorem differencingBudget_le_rpow (H r : ℕ) {ε B : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hHB : 2 / (H : ℝ) ≤ ε)
    (hB : B ≤ ε) :
    differencingBudget H r B ≤ 3 * ε ^ (1 / (2 : ℝ)^r) := by
  induction r with
  | zero =>
    simp only [differencingBudget, pow_zero, div_one, Real.rpow_one]
    linarith
  | succ r ih =>
    have hpow : (0 : ℝ) < (2 : ℝ)^r := by positivity
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ)^r := one_le_pow₀ (by norm_num)
    have halpha : 1 / (2 : ℝ)^r ≤ 1 := (div_le_one hpow).mpr hpow1
    have heps : ε ≤ ε ^ (1 / (2 : ℝ)^r) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hε hε1 halpha
    have hpower : (ε ^ (1 / (2 : ℝ)^(r + 1)))^2 = ε ^ (1 / (2 : ℝ)^r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hε)]
      congr 1
      rw [pow_succ]
      field_simp
      norm_num
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · change 2 / (H : ℝ) + 2 * differencingBudget H r B ≤
        (3 * ε ^ (1 / (2 : ℝ)^(r + 1)))^2
      rw [mul_pow, hpower]
      have heps0 : 0 ≤ ε ^ (1 / (2 : ℝ)^r) := Real.rpow_nonneg (le_of_lt hε) _
      nlinarith


theorem iterated_differencing_power_bound (r : ℕ) (N H : ℕ)
    (hH : 1 ≤ H) (hHN : H ≤ N) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hHε : 2 / (H : ℝ) ≤ ε) (a : ℤ → ℂ)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0)
    (hnorm : ∀ n : ℤ, ‖a n‖ ≤ 1)
    (hterminal : ∀ hs : List ℤ, hs.length = r →
      (∀ h ∈ hs, 0 < h ∧ h < H) →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, iteratedCorrelation a hs n‖ / (N : ℝ) ≤ ε) :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ / (N : ℝ) ≤
      3 * ε ^ (1 / (2 : ℝ)^r) :=
  (iterated_differencing_bound r N H hH hHN ε (le_of_lt hε) a hsupport hnorm hterminal).trans
    (differencingBudget_le_rpow H r hε hε1 hHε le_rfl)

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators Topology
open Filter

namespace Problem337



theorem reciprocal_differencing_budget (r N : ℕ) (U α C : ℝ)
    (hU : 1 ≤ U) (_hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hcut : 4 ≤ U ^ α)
    (herror : C * U ^ (-(1 : ℝ) / 5) ≤ 4 * U ^ (-α))
    (hUN : U ≤ (N : ℝ)) (hNU : (N : ℝ) ≤ 3 * U)
    (a : ℤ → ℂ)
    (hsupport : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0)
    (hnorm : ∀ n : ℤ, ‖a n‖ ≤ 1)
    (hterminal : ∀ hs : List ℤ, hs.length = r →
      (∀ h ∈ hs, 0 < h ∧ h < (Nat.floor (U ^ α) : ℤ)) →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, iteratedCorrelation a hs n‖ ≤
        C * U ^ ((4 : ℝ) / 5)) :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ≤
      36 * U ^ (1 - α / (2 : ℝ) ^ r) := by
  let H : ℕ := Nat.floor (U ^ α)
  have hUpos : 0 < U := by linarith
  have hNpos : 0 < (N : ℝ) := hUpos.trans_le hUN
  have hp : 0 < U ^ α := Real.rpow_pos_of_pos hUpos α
  have hH : 1 ≤ H := (Nat.le_floor_iff hp.le).2 (by norm_num; linarith)
  have hHR : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hHle : (H : ℝ) ≤ U ^ α := Nat.floor_le hp.le
  have hHN : H ≤ N := by
    have hpU : U ^ α ≤ U := by
      simpa using Real.rpow_le_rpow_of_exponent_le hU hα1
    exact_mod_cast hHle.trans (hpU.trans hUN)
  have hhalf : U ^ α ≤ 2 * (H : ℝ) := by
    have hfloor : U ^ α < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have hone : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have hinv : U ^ (-α) = 1 / U ^ α := by rw [Real.rpow_neg hUpos.le, one_div]
  have hHerror : 2 / (H : ℝ) ≤ 4 * U ^ (-α) := by
    rw [hinv, mul_one_div]
    apply (div_le_div_iff₀ hHR hp).2
    nlinarith
  have heps : 0 < 4 * U ^ (-α) := by positivity
  have heps1 : 4 * U ^ (-α) ≤ 1 := by
    rw [hinv, mul_one_div]
    exact (div_le_one hp).2 hcut
  have hterminal' : ∀ hs : List ℤ, hs.length = r →
      (∀ h ∈ hs, 0 < h ∧ h < H) →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, iteratedCorrelation a hs n‖ / (N : ℝ) ≤
        4 * U ^ (-α) := by
    intro hs hlen hsteps
    calc
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, iteratedCorrelation a hs n‖ / (N : ℝ) ≤
          (C * U ^ ((4 : ℝ) / 5)) / (N : ℝ) :=
        div_le_div_of_nonneg_right (hterminal hs hlen hsteps) hNpos.le
      _ ≤ (C * U ^ ((4 : ℝ) / 5)) / U :=
        div_le_div_of_nonneg_left (by positivity) hUpos hUN
      _ = C * U ^ (-(1 : ℝ) / 5) := by
        have heq : U ^ ((4 : ℝ) / 5) / U = U ^ (-(1 : ℝ) / 5) := by
          calc
            U ^ ((4 : ℝ) / 5) / U = U ^ ((4 : ℝ) / 5) / U ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = U ^ ((4 : ℝ) / 5 - 1) := (Real.rpow_sub hUpos _ _).symm
            _ = U ^ (-(1 : ℝ) / 5) := by norm_num
        rw [mul_div_assoc, heq]
      _ ≤ 4 * U ^ (-α) := herror
  have hnormsum := iterated_differencing_power_bound r N H hH hHN
    (4 * U ^ (-α)) heps heps1 hHerror a hsupport hnorm hterminal'
  have hexp : 0 < 1 / (2 : ℝ) ^ r := by positivity
  have hexp1 : 1 / (2 : ℝ) ^ r ≤ 1 := by
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hfour : (4 : ℝ) ^ (1 / (2 : ℝ) ^ r) ≤ 4 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hexp1
  have hpower : (4 * U ^ (-α)) ^ (1 / (2 : ℝ) ^ r) ≤
      4 * U ^ (-α / (2 : ℝ) ^ r) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hUpos.le]
    have heq : -α * (1 / (2 : ℝ) ^ r) = -α / (2 : ℝ) ^ r := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hfour (by positivity)
  have hraw := (div_le_iff₀ hNpos).1 hnormsum
  calc
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ≤
        (3 * (4 * U ^ (-α)) ^ (1 / (2 : ℝ) ^ r)) * (N : ℝ) := hraw
    _ ≤ (3 * (4 * U ^ (-α / (2 : ℝ) ^ r))) * (3 * U) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpower (by norm_num))
        hNU hNpos.le (by positivity)
    _ = 36 * U ^ (1 - α / (2 : ℝ) ^ r) := by
      rw [sub_eq_add_neg, Real.rpow_add hUpos, Real.rpow_one]
      simp only [neg_div]
      ring


theorem reciprocal_differencing_budget_eventually (r : ℕ) (α C : ℝ)
    (hα : 0 < α) (hαsmall : α < (1 : ℝ) / 5) (hC : 0 ≤ C) :
    ∀ᶠ (U : ℝ) in atTop, ∀ N : ℕ,
      U ≤ (N : ℝ) → (N : ℝ) ≤ 3 * U → ∀ a : ℤ → ℂ,
      (∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → a n = 0) →
      (∀ n : ℤ, ‖a n‖ ≤ 1) →
      (∀ hs : List ℤ, hs.length = r →
        (∀ h ∈ hs, 0 < h ∧ h < (Nat.floor (U ^ α) : ℤ)) →
        ‖∑ n ∈ Finset.Icc (1 : ℤ) N, iteratedCorrelation a hs n‖ ≤
          C * U ^ ((4 : ℝ) / 5)) →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) N, a n‖ ≤
        36 * U ^ (1 - α / (2 : ℝ) ^ r) := by
  have hcut := (tendsto_rpow_atTop hα).eventually_ge_atTop (4 : ℝ)
  have hconst := (tendsto_rpow_atTop
    (show 0 < (1 : ℝ) / 5 - α by linarith)).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (1 : ℝ), hcut, hconst] with U hU hcut hconst
  have hUpos : 0 < U := by linarith
  have herror : C * U ^ (-(1 : ℝ) / 5) ≤ 4 * U ^ (-α) := by
    calc
      C * U ^ (-(1 : ℝ) / 5) ≤
          U ^ ((1 : ℝ) / 5 - α) * U ^ (-(1 : ℝ) / 5) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = U ^ (-α) := by
        rw [← Real.rpow_add hUpos]
        congr 1
        ring
      _ ≤ 4 * U ^ (-α) := by
        have : 0 ≤ U ^ (-α) := Real.rpow_nonneg hUpos.le _
        linarith
  intro N hUN hNU a hsupport hnorm hterminal
  exact reciprocal_differencing_budget r N U α C hU hα (by linarith)
    hC hcut herror hUN hNU a hsupport hnorm hterminal

end Problem337

end

end OAI



namespace OAI
noncomputable section

namespace Problem337


theorem reciprocal_phase_iteratedDeriv (k : ℕ) (Z x : ℝ) :
    iteratedDeriv k (fun y : ℝ => Z / y) x =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * Z / x ^ (k + 1) := by
  simp only [div_eq_mul_inv]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iter_deriv_inv]
  rw [show (-1 - (k : ℤ)) = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  ring

theorem abs_reciprocal_phase_iteratedDeriv (k : ℕ) (Z : ℝ) {x : ℝ} (hx : 0 < x) :
    |iteratedDeriv k (fun y : ℝ => Z / y) x| =
      (k.factorial : ℝ) * |Z| / x ^ (k + 1) := by
  rw [reciprocal_phase_iteratedDeriv]
  simp [abs_div, abs_mul, abs_pow, abs_of_pos hx]


theorem reciprocal_phase_derivative_bounds (k : ℕ) (Z : ℝ) {U x : ℝ}
    (hU : 0 < U) (hx : U ≤ x) (hx2 : x ≤ 2 * U) :
    (k.factorial : ℝ) * |Z| / (2 * U) ^ (k + 1) ≤
        |iteratedDeriv k (fun y : ℝ => Z / y) x| ∧
      |iteratedDeriv k (fun y : ℝ => Z / y) x| ≤
        (k.factorial : ℝ) * |Z| / U ^ (k + 1) := by
  have hx0 : 0 < x := hU.trans_le hx
  rw [abs_reciprocal_phase_iteratedDeriv k Z hx0]
  constructor
  · apply div_le_div_of_nonneg_left (by positivity) (pow_pos hx0 _)
    exact pow_le_pow_left₀ (by positivity) hx2 _
  · apply div_le_div_of_nonneg_left (by positivity) (pow_pos hU _)
    exact pow_le_pow_left₀ hU.le hx _



theorem reciprocal_phase_derivative_bounds_interval (k : ℕ) (Z : ℝ) {U V x : ℝ}
    (hU : 0 < U) (hx : U ≤ x) (hxV : x ≤ V) :
    (k.factorial : ℝ) * |Z| / V ^ (k + 1) ≤
        |iteratedDeriv k (fun y : ℝ => Z / y) x| ∧
      |iteratedDeriv k (fun y : ℝ => Z / y) x| ≤
        (k.factorial : ℝ) * |Z| / U ^ (k + 1) := by
  have hx0 : 0 < x := hU.trans_le hx
  rw [abs_reciprocal_phase_iteratedDeriv k Z hx0]
  constructor
  · apply div_le_div_of_nonneg_left (by positivity) (pow_pos hx0 _)
    exact pow_le_pow_left₀ hx0.le hxV _
  · apply div_le_div_of_nonneg_left (by positivity) (pow_pos hU _)
    exact pow_le_pow_left₀ hU.le hx _

end Problem337

end

end OAI



namespace OAI
noncomputable section
open Set
open scoped ContDiff Topology

namespace Problem337


def forwardDifference : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | h :: hs, f => fun x => forwardDifference hs f (x + h) - forwardDifference hs f x

theorem forwardDifference_contDiffOn (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (forwardDifference hs f) (Ioi 0) := by
  induction hs with
  | nil => exact hf
  | cons h hs ih =>
      have hh : 0 ≤ h := hhs h (by simp)
      have ih' := ih (fun d hd => hhs d (by simp [hd]))
      change ContDiffOn ℝ ∞ (fun x => forwardDifference hs f (x + h) - forwardDifference hs f x) (Ioi 0)
      apply ContDiffOn.sub _ ih'
      apply ih'.comp (contDiffOn_id.add contDiffOn_const)
      intro x hx
      change 0 < x + h
      change 0 < x at hx
      linarith

theorem deriv_forwardDifference (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    deriv (forwardDifference hs f) x = forwardDifference hs (deriv f) x := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
      have hh : 0 ≤ h := hhs h (by simp)
      have htail : ∀ d ∈ hs, 0 ≤ d := fun d hd => hhs d (by simp [hd])
      have hcont := forwardDifference_contDiffOn hs htail hf
      have hx' : 0 < x + h := by linarith
      have hdiff : DifferentiableAt ℝ (forwardDifference hs f) x :=
        (hcont.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)
      have hdiff' : DifferentiableAt ℝ (fun y => forwardDifference hs f (y + h)) x := by
        exact ((hcont.contDiffAt (isOpen_Ioi.mem_nhds hx')).differentiableAt (by simp)).comp x
          (differentiableAt_id.add_const h)
      change deriv (fun y => forwardDifference hs f (y + h) - forwardDifference hs f y) x = _
      rw [deriv_fun_sub hdiff' hdiff, deriv_comp_add_const]
      change deriv (forwardDifference hs f) (x + h) - deriv (forwardDifference hs f) x = _
      rw [ih htail, ih htail]
      rfl
      all_goals assumption



theorem forwardDifference_eq_derivative (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 < h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    ∃ ξ : ℝ, x ≤ ξ ∧ ξ ≤ x + hs.sum ∧
      forwardDifference hs f x = hs.prod * iteratedDeriv hs.length f ξ := by
  induction hs generalizing f x with
  | nil => exact ⟨x, le_rfl, by simp, by simp [forwardDifference]⟩
  | cons h hs ih =>
      have hh : 0 < h := hhs h (by simp)
      have htail : ∀ d ∈ hs, 0 < d := fun d hd => hhs d (by simp [hd])
      have hnonneg : ∀ d ∈ hs, 0 ≤ d := fun d hd => (htail d hd).le
      have hcont := forwardDifference_contDiffOn hs hnonneg hf
      have hcc : Icc x (x + h) ⊆ Ioi 0 := by intro y hy; exact hx.trans_le hy.1
      have hco : Ioo x (x + h) ⊆ Ioi 0 := Ioo_subset_Icc_self.trans hcc
      obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (forwardDifference hs f)
        (by linarith : x < x + h) (hcont.continuousOn.mono hcc)
        ((hcont.differentiableOn (by simp)).mono hco)
      have hc0 : 0 < c := hx.trans hc.1
      rw [deriv_forwardDifference hs hnonneg hf hc0] at hderiv
      have hden : x + h - x = h := by ring
      rw [hden] at hderiv
      have hmul : forwardDifference (h :: hs) f x = h * forwardDifference hs (deriv f) c := by
        have heq := (eq_div_iff hh.ne').1 hderiv
        dsimp [forwardDifference]
        nlinarith
      have hf' : ContDiffOn ℝ ∞ (deriv f) (Ioi 0) :=
        hf.deriv_of_isOpen isOpen_Ioi (by simp)
      obtain ⟨ξ, hcξ, hξ, heq⟩ := ih htail hf' hc0
      refine ⟨ξ, hc.1.le.trans hcξ, ?_, ?_⟩
      · simp only [List.sum_cons]
        linarith [hc.2]
      · rw [hmul, heq]
        simp only [List.prod_cons, List.length_cons, iteratedDeriv_succ']
        ring

theorem iteratedDeriv_forwardDifference (k : ℕ) (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (forwardDifference hs f) x = forwardDifference hs (iteratedDeriv k f) x := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
      have heq : deriv (forwardDifference hs f) =ᶠ[𝓝 x] forwardDifference hs (deriv f) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact deriv_forwardDifference hs hhs hf hy
      rw [iteratedDeriv_succ', heq.iteratedDeriv_eq k]
      rw [ih (hf.deriv_of_isOpen isOpen_Ioi (by simp))]
      rw [iteratedDeriv_succ']

private theorem smooth_iteratedDeriv_Ioi (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) : ContDiffOn ℝ ∞ (iteratedDeriv k f) (Ioi 0) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

private theorem iteratedDeriv_order_add (r k : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv r (iteratedDeriv k f) = iteratedDeriv (r + k) f := by
  induction r with
  | zero => simp
  | succ r ih => simp only [iteratedDeriv_succ, ih, Nat.succ_add]



theorem iteratedDeriv_forwardDifference_eq (k : ℕ) (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 < h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    ∃ ξ : ℝ, x ≤ ξ ∧ ξ ≤ x + hs.sum ∧
      iteratedDeriv k (forwardDifference hs f) x =
        hs.prod * iteratedDeriv (hs.length + k) f ξ := by
  rw [iteratedDeriv_forwardDifference k hs (fun h hh => (hhs h hh).le) hf hx]
  obtain ⟨ξ, hxξ, hξ, heq⟩ := forwardDifference_eq_derivative hs hhs
    (smooth_iteratedDeriv_Ioi k hf) hx
  refine ⟨ξ, hxξ, hξ, ?_⟩
  simpa only [iteratedDeriv_order_add] using heq



theorem reciprocal_forwardDifference_derivative_bounds (k : ℕ) (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 < h) (Z : ℝ) {U x : ℝ}
    (hU : 0 < U) (hx : U ≤ x) (hxend : x + hs.sum ≤ 2 * U) :
    hs.prod * ((hs.length + k).factorial : ℝ) * |Z| /
        (2 * U) ^ (hs.length + k + 1) ≤
      |iteratedDeriv k (forwardDifference hs (fun y => Z / y)) x| ∧
    |iteratedDeriv k (forwardDifference hs (fun y => Z / y)) x| ≤
      hs.prod * ((hs.length + k).factorial : ℝ) * |Z| /
        U ^ (hs.length + k + 1) := by
  have hf : ContDiffOn ℝ ∞ (fun y : ℝ => Z / y) (Ioi 0) :=
    contDiffOn_const.div contDiffOn_id (fun y hy => ne_of_gt hy)
  obtain ⟨ξ, hxξ, hξ, heq⟩ := iteratedDeriv_forwardDifference_eq k hs hhs hf (hU.trans_le hx)
  have hp : 0 ≤ hs.prod := List.prod_nonneg (fun h hh => (hhs h hh).le)
  rw [heq, abs_mul, abs_of_nonneg hp]
  obtain ⟨hl, hu⟩ := reciprocal_phase_derivative_bounds (hs.length + k) Z hU
    (hx.trans hxξ) (hξ.trans hxend)
  constructor
  · simpa only [mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_left hl hp
  · simpa only [mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_left hu hp



theorem reciprocal_forwardDifference_derivative_bounds_interval (k : ℕ) (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 < h) (Z : ℝ) {U V x : ℝ}
    (hU : 0 < U) (hx : U ≤ x) (hxend : x + hs.sum ≤ V) :
    hs.prod * ((hs.length + k).factorial : ℝ) * |Z| /
        V ^ (hs.length + k + 1) ≤
      |iteratedDeriv k (forwardDifference hs (fun y => Z / y)) x| ∧
    |iteratedDeriv k (forwardDifference hs (fun y => Z / y)) x| ≤
      hs.prod * ((hs.length + k).factorial : ℝ) * |Z| /
        U ^ (hs.length + k + 1) := by
  have hf : ContDiffOn ℝ ∞ (fun y : ℝ => Z / y) (Ioi 0) :=
    contDiffOn_const.div contDiffOn_id (fun y hy => ne_of_gt hy)
  obtain ⟨ξ, hxξ, hξ, heq⟩ := iteratedDeriv_forwardDifference_eq k hs hhs hf (hU.trans_le hx)
  have hp : 0 ≤ hs.prod := List.prod_nonneg (fun h hh => (hhs h hh).le)
  rw [heq, abs_mul, abs_of_nonneg hp]
  obtain ⟨hl, hu⟩ := reciprocal_phase_derivative_bounds_interval (hs.length + k) Z hU
    (hx.trans hxξ) (hξ.trans hxend)
  constructor
  · simpa only [mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_left hl hp
  · simpa only [mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_left hu hp

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
open ComplexConjugate
namespace Problem337


def differencingPhase (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

@[simp] theorem differencingPhase_norm (x : ℝ) : ‖differencingPhase x‖ = 1 := by
  simp [differencingPhase, Complex.norm_exp]

theorem differencingPhase_sub (x y : ℝ) :
    differencingPhase (x - y) = differencingPhase x * conj (differencingPhase y) := by
  simp only [differencingPhase, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring


def intervalPhase (f : ℝ → ℝ) (L U : ℤ) : ℤ → ℂ :=
  fun n => if L ≤ n ∧ n ≤ U then differencingPhase (f n) else 0

theorem correlationShift_intervalPhase (f : ℝ → ℝ) (L U h : ℤ) (hh : 0 ≤ h) :
    correlationShift (intervalPhase f L U) h =
      intervalPhase (fun x => f (x + h) - f x) L (U - h) := by
  funext n
  by_cases hn : L ≤ n ∧ n ≤ U - h
  · have hn0 : L ≤ n ∧ n ≤ U := by omega
    have hn1 : L ≤ n + h ∧ n + h ≤ U := by omega
    simp [correlationShift, intervalPhase, hn, hn0, hn1, differencingPhase_sub]
  · have hbad : ¬ (L ≤ n + h ∧ n + h ≤ U) ∨ ¬ (L ≤ n ∧ n ≤ U) := by omega
    rcases hbad with hbad | hbad
    · simp [correlationShift, intervalPhase, hn, hbad]
    · simp [correlationShift, intervalPhase, hn, hbad]

theorem forwardDifference_sub_input (hs : List ℝ) (f g : ℝ → ℝ) :
    forwardDifference hs (fun x => f x - g x) =
      fun x => forwardDifference hs f x - forwardDifference hs g x := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    funext x
    simp only [forwardDifference, ih]
    ring

theorem forwardDifference_translate_input (hs : List ℝ) (f : ℝ → ℝ) (h : ℝ) :
    forwardDifference hs (fun x => f (x + h)) =
      fun x => forwardDifference hs f (x + h) := by
  induction hs with
  | nil => rfl
  | cons t hs ih =>
    funext x
    simp only [forwardDifference, ih]
    congr 1
    congr 1
    ring

theorem forwardDifference_cons_input (hs : List ℝ) (f : ℝ → ℝ) (h : ℝ) :
    forwardDifference hs (fun x => f (x + h) - f x) =
      forwardDifference (h :: hs) f := by
  rw [forwardDifference_sub_input, forwardDifference_translate_input]
  rfl



theorem iteratedCorrelation_intervalPhase (hs : List ℤ) (f : ℝ → ℝ) (L U : ℤ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) :
    iteratedCorrelation (intervalPhase f L U) hs =
      intervalPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ))) f) L (U - hs.sum) := by
  induction hs generalizing f L U with
  | nil => simp [iteratedCorrelation, forwardDifference]
  | cons h hs ih =>
    have hh : 0 ≤ h := hhs h (by simp)
    have htail : ∀ t ∈ hs, 0 ≤ t := fun t ht => hhs t (by simp [ht])
    rw [iteratedCorrelation, correlationShift_intervalPhase f L U h hh,
      ih _ _ _ htail, forwardDifference_cons_input]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    omega



theorem intervalPhase_sum (f : ℝ → ℝ) (L U A B : ℤ)
    (hAL : A ≤ L) (hUB : U ≤ B) :
    (∑ n ∈ Finset.Icc A B, intervalPhase f L U n) =
      ∑ n ∈ Finset.Icc L U, differencingPhase (f n) := by
  classical
  have hsub : Finset.Icc L U ⊆ Finset.Icc A B := Finset.Icc_subset_Icc hAL hUB
  calc
    (∑ n ∈ Finset.Icc A B, intervalPhase f L U n) =
        ∑ n ∈ Finset.Icc L U, intervalPhase f L U n := by
      apply (Finset.sum_subset hsub _).symm
      intro n hn hnot
      simp only [Finset.mem_Icc] at hnot
      simp [intervalPhase, hnot]
    _ = ∑ n ∈ Finset.Icc L U, differencingPhase (f n) := by
      apply Finset.sum_congr rfl
      intro n hn
      simp [intervalPhase, Finset.mem_Icc.mp hn]


theorem iteratedCorrelation_intervalPhase_sum (hs : List ℤ) (f : ℝ → ℝ) (N : ℕ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) :
    (∑ n ∈ Finset.Icc (1 : ℤ) N, iteratedCorrelation (intervalPhase f 1 N) hs n) =
      ∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - hs.sum),
        differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ))) f n) := by
  rw [iteratedCorrelation_intervalPhase hs f 1 N hhs]
  apply intervalPhase_sum _ _ _ _ _ le_rfl
  have hsum : 0 ≤ hs.sum := List.sum_nonneg hhs
  omega



theorem interval_phase_iterated_power_bound (r N H : ℕ)
    (hH : 1 ≤ H) (hHN : H ≤ N) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hHε : 2 / (H : ℝ) ≤ ε) (f : ℝ → ℝ)
    (hterminal : ∀ hs : List ℤ, hs.length = r →
      (∀ h ∈ hs, 0 < h ∧ h < H) →
      ‖∑ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - hs.sum),
        differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ))) f n)‖ /
          (N : ℝ) ≤ ε) :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) N, differencingPhase (f n)‖ / (N : ℝ) ≤
      3 * ε ^ (1 / (2 : ℝ)^r) := by
  have hsupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → intervalPhase f 1 N n = 0 := by
    intro n hn
    simpa only [intervalPhase, Finset.mem_Icc, ite_eq_right_iff] using
      (fun h : (1 : ℤ) ≤ n ∧ n ≤ N => False.elim (hn (Finset.mem_Icc.mpr h)))
  have hnrm : ∀ n : ℤ, ‖intervalPhase f 1 N n‖ ≤ 1 := by
    intro n
    unfold intervalPhase
    split_ifs <;> simp
  have hbound := iterated_differencing_power_bound r N H hH hHN ε hε hε1 hHε
    (intervalPhase f 1 N) hsupp hnrm (by
      intro hs hlen hgood
      rw [iteratedCorrelation_intervalPhase_sum hs f N (fun h hh => (hgood h hh).1.le)]
      exact hterminal hs hlen hgood)
  rwa [intervalPhase_sum f 1 N 1 N le_rfl le_rfl] at hbound


theorem sum_integer_interval_translate {M : Type*} [AddCommMonoid M]
    (f : ℤ → M) (A B t : ℤ) :
    (∑ n ∈ Finset.Icc A B, f (n + t)) =
      ∑ n ∈ Finset.Icc (A + t) (B + t), f n := by
  classical
  apply Finset.sum_bij (fun n _ => n + t)
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro n hn m hm heq
    omega
  · intro n hn
    refine ⟨n - t, ?_, by omega⟩
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intros
    rfl

theorem phase_sum_integer_translate (f : ℝ → ℝ) (A B t : ℤ) :
    (∑ n ∈ Finset.Icc A B, differencingPhase (f ((n : ℝ) + t))) =
      ∑ n ∈ Finset.Icc (A + t) (B + t), differencingPhase (f n) := by
  simpa only [Int.cast_add] using
    sum_integer_interval_translate (fun n => differencingPhase (f n)) A B t


theorem translated_interval_phase_power_bound (r N H : ℕ) (L : ℤ)
    (hH : 1 ≤ H) (hHN : H ≤ N) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hHε : 2 / (H : ℝ) ≤ ε) (f : ℝ → ℝ)
    (hterminal : ∀ hs : List ℤ, hs.length = r →
      (∀ h ∈ hs, 0 < h ∧ h < H) →
      ‖∑ n ∈ Finset.Icc L (L + (N : ℤ) - 1 - hs.sum),
        differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ))) f n)‖ /
          (N : ℝ) ≤ ε) :
    ‖∑ n ∈ Finset.Icc L (L + (N : ℤ) - 1), differencingPhase (f n)‖ /
        (N : ℝ) ≤ 3 * ε ^ (1 / (2 : ℝ)^r) := by
  let g : ℝ → ℝ := fun x => f (x + ((L - 1 : ℤ) : ℝ))
  have hbound := interval_phase_iterated_power_bound r N H hH hHN ε hε hε1 hHε g (by
    intro hs hlen hgood
    simp only [g, forwardDifference_translate_input]
    rw [phase_sum_integer_translate]
    have hleft : (1 : ℤ) + (L - 1) = L := by omega
    have hright : ((N : ℤ) - hs.sum) + (L - 1) = L + (N : ℤ) - 1 - hs.sum := by omega
    rw [hleft, hright]
    exact hterminal hs hlen hgood)
  dsimp [g] at hbound
  rw [phase_sum_integer_translate] at hbound
  have hleft : (1 : ℤ) + (L - 1) = L := by omega
  have hright : (N : ℤ) + (L - 1) = L + (N : ℤ) - 1 := by omega
  rwa [hleft, hright] at hbound



theorem interval_phase_ambient_power_bound (r N H : ℕ) (L U : ℤ)
    (hL : 1 ≤ L) (hU : U ≤ N)
    (hH : 1 ≤ H) (hHN : H ≤ N) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hHε : 2 / (H : ℝ) ≤ ε) (f : ℝ → ℝ)
    (hterminal : ∀ hs : List ℤ, hs.length = r →
      (∀ h ∈ hs, 0 < h ∧ h < H) →
      ‖∑ n ∈ Finset.Icc L (U - hs.sum),
        differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ))) f n)‖ /
          (N : ℝ) ≤ ε) :
    ‖∑ n ∈ Finset.Icc L U, differencingPhase (f n)‖ / (N : ℝ) ≤
      3 * ε ^ (1 / (2 : ℝ)^r) := by
  have hsupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → intervalPhase f L U n = 0 := by
    intro n hn
    have hout : ¬ (L ≤ n ∧ n ≤ U) := by
      simp only [Finset.mem_Icc] at hn
      omega
    simp [intervalPhase, hout]
  have hnrm : ∀ n : ℤ, ‖intervalPhase f L U n‖ ≤ 1 := by
    intro n
    unfold intervalPhase
    split_ifs <;> simp
  have hbound := iterated_differencing_power_bound r N H hH hHN ε hε hε1 hHε
    (intervalPhase f L U) hsupp hnrm (by
      intro hs hlen hgood
      have hnonneg : ∀ h ∈ hs, 0 ≤ h := fun h hh => (hgood h hh).1.le
      rw [iteratedCorrelation_intervalPhase hs f L U hnonneg]
      have hsum : 0 ≤ hs.sum := List.sum_nonneg hnonneg
      rw [intervalPhase_sum _ L (U - hs.sum) 1 N hL (by omega)]
      exact hterminal hs hlen hgood)
  rwa [intervalPhase_sum f L U 1 N hL hU] at hbound

end Problem337

end

end OAI



namespace OAI
noncomputable section

namespace Problem337



theorem reciprocal_phase_order {U Z B : ℝ} (hU : 1 < U) (_hB : 4 ≤ B)
    (hlower : U ^ (4 : ℕ) ≤ |Z|) (hupper : |Z| ≤ U ^ B) :
    ∃ k : ℕ, 4 ≤ k ∧ k ≤ Nat.ceil B + 1 ∧
      U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)) ∧
      |Z| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2) := by
  have hU0 : 0 < U := by linarith
  have hlogU : 0 < Real.log U := Real.log_pos hU
  have hZ0 : 0 < |Z| := (pow_pos hU0 4).trans_le hlower
  let a : ℝ := Real.log |Z| / Real.log U
  have ha4 : 4 ≤ a := by
    apply (le_div_iff₀ hlogU).2
    have h := Real.log_le_log (pow_pos hU0 4) hlower
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have haB : a ≤ B := by
    apply (div_le_iff₀ hlogU).2
    have h := Real.log_le_log hZ0 hupper
    rwa [Real.log_rpow hU0] at h
  let k : ℕ := Nat.floor (a + 1 / 2)
  have ha0 : 0 ≤ a + 1 / 2 := by linarith
  have hklo : (k : ℝ) ≤ a + 1 / 2 := Nat.floor_le ha0
  have hkhi : a + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk4 : 4 ≤ k := (Nat.le_floor_iff ha0).2 (by norm_num; linarith)
  have hkB : k ≤ Nat.ceil B + 1 := by
    have hceil := Nat.le_ceil B
    have h : (k : ℝ) ≤ (Nat.ceil B : ℝ) + 1 := by linarith
    exact_mod_cast h
  have hZa : |Z| = U ^ a := by
    rw [Real.rpow_def_of_pos hU0]
    have heq : Real.log U * a = Real.log |Z| := by
      dsimp [a]
      field_simp
    rw [heq, Real.exp_log hZ0]
  refine ⟨k, hk4, hkB, ?_, ?_⟩ <;>
    rw [hZa, ← Real.rpow_add hU0]
  · exact Real.rpow_le_rpow_of_exponent_le hU.le (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hU.le (by linarith)


theorem reciprocal_shift_product {U : ℝ} (hU : 1 < U) {k : ℕ} (hk : 1 ≤ k)
    (hs : List ℝ) (hlen : hs.length ≤ k)
    (hhs : ∀ h ∈ hs, 1 ≤ h ∧ h ≤ U ^ (1 / (10 * (k : ℝ)))) :
    1 ≤ hs.prod ∧ hs.prod ≤ U ^ ((1 : ℝ) / 10) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hU0 : 0 < U := by linarith
  refine ⟨List.one_le_prod (fun h hh => (hhs h hh).1), ?_⟩
  have hp : hs.prod ≤ (U ^ (1 / (10 * (k : ℝ)))) ^ hs.length := by
    have h := List.prod_map_le_prod_map₀ (s := hs) (fun x : ℝ => x)
      (fun _ => U ^ (1 / (10 * (k : ℝ))))
      (fun h hh => le_trans (by norm_num) (hhs h hh).1)
      (fun h hh => (hhs h hh).2)
    simpa [List.map_const, List.prod_replicate] using h
  rw [← Real.rpow_mul_natCast hU0.le] at hp
  apply hp.trans
  apply Real.rpow_le_rpow_of_exponent_le hU.le
  have hlenR : (hs.length : ℝ) ≤ k := by exact_mod_cast hlen
  calc
    1 / (10 * (k : ℝ)) * (hs.length : ℝ) = (hs.length : ℝ) / (10 * (k : ℝ)) := by ring
    _ ≤ 1 / 10 := (div_le_iff₀ (by positivity)).2 (by nlinarith)


theorem reciprocal_phase_shift_scale {U Z : ℝ} (hU : 1 < U) {k : ℕ} (hk : 1 ≤ k)
    (hlower : U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)))
    (hupper : |Z| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2))
    (hs : List ℝ) (hlen : hs.length ≤ k)
    (hhs : ∀ h ∈ hs, 1 ≤ h ∧ h ≤ U ^ (1 / (10 * (k : ℝ)))) :
    U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)) * hs.prod ∧
    |Z| * U ^ (-((k : ℝ) + 1)) * hs.prod ≤ U ^ (-(2 : ℝ) / 5) := by
  have hU0 : 0 < U := by linarith
  obtain ⟨hplo, hphi⟩ := reciprocal_shift_product hU hk hs hlen hhs
  have hbase0 : 0 ≤ |Z| * U ^ (-((k : ℝ) + 1)) := by positivity
  constructor
  · exact hlower.trans (le_mul_of_one_le_right hbase0 hplo)
  · calc
      |Z| * U ^ (-((k : ℝ) + 1)) * hs.prod ≤
          U ^ (-(1 : ℝ) / 2) * U ^ ((1 : ℝ) / 10) :=
        mul_le_mul hupper hphi (by linarith) (by positivity)
      _ = U ^ (-(2 : ℝ) / 5) := by rw [← Real.rpow_add hU0]; norm_num

end Problem337

end

end OAI




namespace OAI
noncomputable section

namespace Problem337


theorem reciprocal_second_derivative_comparison (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 < h) (Z : ℝ) {U x : ℝ}
    (hU : 0 < U) (hx : U ≤ x) (hxend : x + hs.sum ≤ 2 * U) :
    let k := hs.length + 2
    let Λ := |Z| * U ^ (-((k : ℝ) + 1)) * hs.prod
    (k.factorial : ℝ) / (2 : ℝ) ^ (k + 1) * Λ ≤
      |iteratedDeriv 2 (forwardDifference hs (fun y => Z / y)) x| ∧
    |iteratedDeriv 2 (forwardDifference hs (fun y => Z / y)) x| ≤
      (k.factorial : ℝ) * Λ := by
  dsimp only
  have hpow : U ^ (-(((hs.length + 2 : ℕ) : ℝ) + 1)) = 1 / U ^ (hs.length + 2 + 1) := by
    rw [Real.rpow_neg hU.le]
    norm_cast
    simp only [one_div]
  rw [hpow]
  obtain ⟨hl, hu⟩ := reciprocal_forwardDifference_derivative_bounds 2 hs hhs Z hU hx hxend
  constructor
  · convert hl using 1
    rw [mul_pow]
    ring
  · convert hu using 1
    ring


theorem reciprocal_terminal_error_bound {U a b Λ : ℝ} (hU : 1 ≤ U)
    (ha : 0 < a) (hb : 0 ≤ b)
    (hlower : a * U ^ (-(3 : ℝ) / 2) ≤ Λ)
    (hupper : Λ ≤ b * U ^ (-(2 : ℝ) / 5)) :
    U * Λ ^ ((1 : ℝ) / 2) + Λ ^ (-(1 : ℝ) / 2) + 1 ≤
      (b ^ ((1 : ℝ) / 2) + a ^ (-(1 : ℝ) / 2) + 1) * U ^ ((4 : ℝ) / 5) := by
  have hU0 : 0 < U := by linarith
  have hΛ : 0 < Λ := (mul_pos ha (Real.rpow_pos_of_pos hU0 _)).trans_le hlower
  have hroot := Real.rpow_le_rpow hΛ.le hupper (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow hb (by positivity), ← Real.rpow_mul hU0.le] at hroot
  norm_num at hroot
  have hfirst : U * Λ ^ ((1 : ℝ) / 2) ≤ b ^ ((1 : ℝ) / 2) * U ^ ((4 : ℝ) / 5) := by
    calc
      U * Λ ^ ((1 : ℝ) / 2) ≤ U * (b ^ ((1 : ℝ) / 2) * U ^ (-(1 : ℝ) / 5)) :=
        mul_le_mul_of_nonneg_left (by simpa only [neg_div] using hroot) hU0.le
      _ = b ^ ((1 : ℝ) / 2) * U ^ ((4 : ℝ) / 5) := by
        rw [mul_left_comm]
        congr 1
        calc
          U * U ^ (-(1 : ℝ) / 5) = U ^ (1 : ℝ) * U ^ (-(1 : ℝ) / 5) := by rw [Real.rpow_one]
          _ = U ^ ((1 : ℝ) + -(1 : ℝ) / 5) := (Real.rpow_add hU0 _ _).symm
          _ = U ^ ((4 : ℝ) / 5) := by norm_num
  have hinv := Real.rpow_le_rpow_of_nonpos
    (mul_pos ha (Real.rpow_pos_of_pos hU0 _)) hlower
    (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
  rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_mul hU0.le] at hinv
  norm_num at hinv
  have hsecond : Λ ^ (-(1 : ℝ) / 2) ≤ a ^ (-(1 : ℝ) / 2) * U ^ ((4 : ℝ) / 5) := by
    simpa only [neg_div] using hinv.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hU (by norm_num : (3 : ℝ) / 4 ≤ 4 / 5)) (by positivity))
  have hone : 1 ≤ U ^ ((4 : ℝ) / 5) := Real.one_le_rpow hU (by norm_num)
  nlinarith



theorem reciprocal_second_derivative_comparison_general (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 < h) (Z C : ℝ) {U x : ℝ}
    (hU : 0 < U) (hx : U ≤ x) (hxend : x + hs.sum ≤ C * U) :
    let k := hs.length + 2
    let Λ := |Z| * U ^ (-((k : ℝ) + 1)) * hs.prod
    (k.factorial : ℝ) / C ^ (k + 1) * Λ ≤
      |iteratedDeriv 2 (forwardDifference hs (fun y => Z / y)) x| ∧
    |iteratedDeriv 2 (forwardDifference hs (fun y => Z / y)) x| ≤
      (k.factorial : ℝ) * Λ := by
  dsimp only
  have hpow : U ^ (-(((hs.length + 2 : ℕ) : ℝ) + 1)) = 1 / U ^ (hs.length + 2 + 1) := by
    rw [Real.rpow_neg hU.le]
    norm_cast
    simp only [one_div]
  rw [hpow]
  obtain ⟨hl, hu⟩ := reciprocal_forwardDifference_derivative_bounds_interval 2 hs hhs Z hU hx hxend
  constructor
  · convert hl using 1
    rw [mul_pow]
    ring
  · convert hu using 1
    ring

end Problem337

end

end OAI





namespace OAI
noncomputable section
open scoped BigOperators Topology
open Filter
namespace Problem337



theorem reciprocal_interval_budget_eventually (r : ℕ) (α C : ℝ)
    (hα : 0 < α) (hαsmall : α < (1 : ℝ) / 5) (hC : 0 ≤ C) :
    ∀ᶠ (U : ℝ) in atTop, ∀ (L R : ℤ), U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
      ∀ f : ℝ → ℝ,
      (∀ hs : List ℤ, hs.length = r →
        (∀ h ∈ hs, 0 < h ∧ h < (Nat.floor (U ^ α) : ℤ)) →
        ‖∑ n ∈ Finset.Icc L (R - hs.sum),
          differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ))) f n)‖ ≤
          C * U ^ ((4 : ℝ) / 5)) →
      ‖∑ n ∈ Finset.Icc L R, differencingPhase (f n)‖ ≤
        36 * U ^ (1 - α / (2 : ℝ) ^ r) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    reciprocal_differencing_budget_eventually r α C hα hαsmall hC] with U hU hbudget
  intro L R hUL hRU f hterminal
  let N : ℕ := Nat.ceil (2 * U)
  have hUN : U ≤ (N : ℝ) := by
    have hceil : 2 * U ≤ (N : ℝ) := Nat.le_ceil _
    linarith
  have hNU : (N : ℝ) ≤ 3 * U := by
    have hceil : (N : ℝ) < 2 * U + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hL : (1 : ℤ) ≤ L := by exact_mod_cast hU.trans hUL
  have hR : R ≤ (N : ℤ) := by
    have hceil : 2 * U ≤ (N : ℝ) := Nat.le_ceil _
    exact_mod_cast hRU.trans hceil
  have hsupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) N → intervalPhase f L R n = 0 := by
    intro n hn
    have hout : ¬ (L ≤ n ∧ n ≤ R) := by
      simp only [Finset.mem_Icc] at hn
      omega
    simp [intervalPhase, hout]
  have hnrm : ∀ n : ℤ, ‖intervalPhase f L R n‖ ≤ 1 := by
    intro n
    unfold intervalPhase
    split_ifs <;> simp
  have hb := hbudget N hUN hNU (intervalPhase f L R) hsupp hnrm (by
    intro hs hlen hsteps
    have hnonneg : ∀ h ∈ hs, 0 ≤ h := fun h hh => (hsteps h hh).1.le
    rw [iteratedCorrelation_intervalPhase hs f L R hnonneg]
    have hsum : 0 ≤ hs.sum := List.sum_nonneg hnonneg
    rw [intervalPhase_sum _ L (R - hs.sum) 1 N hL (by omega)]
    exact hterminal hs hlen hsteps)
  rwa [intervalPhase_sum f L R 1 N hL hR] at hb

end Problem337

end

end OAI



namespace OAI
noncomputable section
namespace Problem337




theorem finite_uniform_rpow_saving {ι α : Type*} (s : Finset ι)
    (f : ι → ℝ → α → ℝ) (P : ι → ℝ → α → Prop) (p : ℝ)
    (h : ∀ i ∈ s, ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∃ T : ℝ,
      ∀ U : ℝ, T ≤ U → ∀ z : α, P i U z → f i U z ≤ A * U ^ (p - δ)) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∃ T : ℝ, 1 ≤ T ∧
      ∀ i ∈ s, ∀ U : ℝ, T ≤ U → ∀ z : α,
        P i U z → f i U z ≤ A * U ^ (p - δ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, 1, by norm_num, by norm_num, 1, le_rfl, ?_⟩
    simp
  | @insert a s ha ih =>
    obtain ⟨A, δ, hA, hδ, T, hbound⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨B, ε, hB, hε, V, hV, hrest⟩ :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨max A B, min δ ε, lt_of_lt_of_le hA (le_max_left _ _),
      lt_min hδ hε, max T V, le_trans hV (le_max_right _ _), ?_⟩
    intro i hi U hU z hz
    have hUT : T ≤ U := le_trans (le_max_left _ _) hU
    have hUV : V ≤ U := le_trans (le_max_right _ _) hU
    have hU1 : 1 ≤ U := le_trans hV hUV
    have hpow : 0 ≤ U ^ (p - min δ ε) := Real.rpow_nonneg (by linarith) _
    rcases Finset.mem_insert.mp hi with hia | hi
    · subst i
      calc
        f a U z ≤ A * U ^ (p - δ) := hbound U hUT z hz
        _ ≤ A * U ^ (p - min δ ε) := by
          apply mul_le_mul_of_nonneg_left _ hA.le
          apply Real.rpow_le_rpow_of_exponent_le hU1
          exact sub_le_sub_left (min_le_left δ ε) p
        _ ≤ max A B * U ^ (p - min δ ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpow
    · calc
        f i U z ≤ B * U ^ (p - ε) := hrest i hi U hUV z hz
        _ ≤ B * U ^ (p - min δ ε) := by
          apply mul_le_mul_of_nonneg_left _ hB.le
          apply Real.rpow_le_rpow_of_exponent_le hU1
          exact sub_le_sub_left (min_le_right δ ε) p
        _ ≤ max A B * U ^ (p - min δ ε) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hpow



theorem finite_derivative_order_power_saving {α : Type*} (Q : ℕ)
    (f : ℕ → ℝ → α → ℝ) (P : ℕ → ℝ → α → Prop)
    (h : ∀ k : ℕ, 4 ≤ k → k ≤ Q →
      ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∃ T : ℝ,
        ∀ U : ℝ, T ≤ U → ∀ z : α, P k U z → f k U z ≤ A * U ^ (1 - δ)) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∃ T : ℝ, 1 ≤ T ∧
      ∀ k : ℕ, 4 ≤ k → k ≤ Q → ∀ U : ℝ, T ≤ U → ∀ z : α,
        P k U z → f k U z ≤ A * U ^ (1 - δ) := by
  obtain ⟨A, δ, hA, hδ, T, hT, hb⟩ :=
    finite_uniform_rpow_saving (Finset.Icc 4 Q) f P 1
      (fun k hk => h k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
  exact ⟨A, δ, hA, hδ, T, hT, fun k hk hQ => hb k (Finset.mem_Icc.mpr ⟨hk, hQ⟩)⟩

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators Topology
open Filter
namespace Problem337


def ReciprocalTerminalPowerBound (k : ℕ) (C U : ℝ) : Prop :=
  ∀ Z : ℝ,
    U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)) →
    |Z| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2) →
    ∀ L R : ℤ, U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
    ∀ hs : List ℤ, hs.length = k - 2 →
      (∀ h ∈ hs, 0 < h ∧ h < (Nat.floor (U ^ (1 / (10 * (k : ℝ)))) : ℤ)) →
      ‖∑ n ∈ Finset.Icc L (R - hs.sum),
        differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ)))
          (fun x => Z / x) n)‖ ≤ C * U ^ ((4 : ℝ) / 5)




theorem reciprocal_phase_uniform_of_terminal
    (hterminal : ∀ k : ℕ, 4 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ U : ℝ in atTop, ReciprocalTerminalPowerBound k C U)
    (B : ℝ) (hB : 4 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∀ᶠ U : ℝ in atTop, ∀ (Z : ℝ) (L R : ℤ),
        U ^ (4 : ℕ) ≤ |Z| → |Z| ≤ U ^ B →
        U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
        ‖∑ n ∈ Finset.Icc L R, differencingPhase (Z / (n : ℝ))‖ ≤
          A * U ^ (1 - δ) := by
  let F : ℕ → ℝ → (ℝ × ℤ × ℤ) → ℝ := fun _ _ z =>
    ‖∑ n ∈ Finset.Icc z.2.1 z.2.2, differencingPhase (z.1 / (n : ℝ))‖
  let P : ℕ → ℝ → (ℝ × ℤ × ℤ) → Prop := fun k U z =>
    U ^ (-(3 : ℝ) / 2) ≤ |z.1| * U ^ (-((k : ℝ) + 1)) ∧
    |z.1| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2) ∧
    U ≤ (z.2.1 : ℝ) ∧ (z.2.2 : ℝ) ≤ 2 * U
  have horders : ∀ k : ℕ, 4 ≤ k → k ≤ Nat.ceil B + 1 →
      ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∃ T : ℝ,
        ∀ U : ℝ, T ≤ U → ∀ z : ℝ × ℤ × ℤ,
          P k U z → F k U z ≤ A * U ^ (1 - δ) := by
    intro k hk _
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hkfour : (4 : ℝ) ≤ k := by exact_mod_cast hk
    let α : ℝ := 1 / (10 * (k : ℝ))
    have hα : 0 < α := by dsimp [α]; positivity
    have hαsmall : α < (1 : ℝ) / 5 := by
      dsimp [α]
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 10 * k)).2
      nlinarith
    obtain ⟨C, hC, hterm⟩ := hterminal k hk
    have hb := reciprocal_interval_budget_eventually (k - 2) α C hα hαsmall hC
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hterm.and hb)
    refine ⟨36, α / (2 : ℝ) ^ (k - 2), by norm_num, by positivity, T, ?_⟩
    intro U hU z hz
    obtain ⟨ht, hb⟩ := hT U hU
    exact hb z.2.1 z.2.2 hz.2.2.1 hz.2.2.2 (fun x => z.1 / x)
      (ht z.1 hz.1 hz.2.1 z.2.1 z.2.2 hz.2.2.1 hz.2.2.2)
  obtain ⟨A, δ, hA, hδ, T, _, hbound⟩ :=
    finite_derivative_order_power_saving (Nat.ceil B + 1) F P horders
  refine ⟨A, δ, hA, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (1 : ℝ)] with U hU hUone
  intro Z L R hlo hhi hL hR
  obtain ⟨k, hk, hkB, hklo, hkhi⟩ := reciprocal_phase_order hUone hB hlo hhi
  exact hbound k hk hkB U hU (Z, L, R) ⟨hklo, hkhi, hL, hR⟩

end Problem337

end

end OAI



namespace OAI
noncomputable section
open Set
open scoped ContDiff

namespace Problem337



theorem forwardDifference_iteratedDeriv_contDiffOn (k : ℕ) (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (iteratedDeriv k (forwardDifference hs f)) (Ioi 0) := by
  induction k with
  | zero => simpa using forwardDifference_contDiffOn hs hhs hf
  | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_Ioi (by simp)



theorem forwardDifference_iteratedDeriv_hasDerivAt (k : ℕ) (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDeriv k (forwardDifference hs f))
      (iteratedDeriv (k + 1) (forwardDifference hs f) x) x := by
  rw [iteratedDeriv_succ]
  exact ((forwardDifference_iteratedDeriv_contDiffOn k hs hhs hf).contDiffAt
    (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp) |>.hasDerivAt


theorem reciprocal_forwardDifference_hasDerivAt (k : ℕ) (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) (Z : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDeriv k (forwardDifference hs (fun y => Z / y)))
      (iteratedDeriv (k + 1) (forwardDifference hs (fun y => Z / y)) x) x := by
  apply forwardDifference_iteratedDeriv_hasDerivAt k hs hhs _ hx
  exact contDiffOn_const.div contDiffOn_id (fun y hy => ne_of_gt hy)


theorem reciprocal_forwardDifference_second_derivative_data (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) (Z : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (forwardDifference hs (fun y => Z / y))
      (iteratedDeriv 1 (forwardDifference hs (fun y => Z / y)) x) x ∧
    HasDerivAt (iteratedDeriv 1 (forwardDifference hs (fun y => Z / y)))
      (iteratedDeriv 2 (forwardDifference hs (fun y => Z / y)) x) x := by
  constructor
  · simpa using reciprocal_forwardDifference_hasDerivAt 0 hs hhs Z hx
  · exact reciprocal_forwardDifference_hasDerivAt 1 hs hhs Z hx

end Problem337

end

end OAI



namespace OAI
open scoped BigOperators

namespace Problem337.ExponentialSum

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

noncomputable def phaseWeight (x : ℝ) : ℂ :=
  -(1 : ℂ) / 2 - (Real.cot (Real.pi * x) : ℂ) * Complex.I / 2

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma cot_antitone_unit {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    Real.cot (Real.pi * y) ≤ Real.cot (Real.pi * x) := by
  have hpi := Real.pi_pos
  have hxpi : 0 < Real.pi * x := mul_pos hpi hx
  have hypi : 0 < Real.pi * y := by nlinarith
  have hxpi' : Real.pi * x < Real.pi := by nlinarith
  have hypi' : Real.pi * y < Real.pi := by nlinarith
  have hsx := Real.sin_pos_of_pos_of_lt_pi hxpi hxpi'
  have hsy := Real.sin_pos_of_pos_of_lt_pi hypi hypi'
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  apply (div_le_div_iff₀ hsy hsx).2
  have hs : 0 ≤ Real.sin (Real.pi * y - Real.pi * x) := by
    apply Real.sin_nonneg_of_mem_Icc
    constructor <;> nlinarith
  rw [Real.sin_sub] at hs
  nlinarith

lemma sin_pi_lower {β x : ℝ} (hβ : 0 < β) (hlo : β ≤ x) (hhi : x ≤ 1 - β) :
    2 * β ≤ Real.sin (Real.pi * x) := by
  have hp := Real.pi_pos
  by_cases hx : x ≤ 1 / 2
  · have h := Real.mul_le_sin (x := Real.pi * x) (by nlinarith) (by nlinarith)
    have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    rw [heq] at h
    linarith
  · have h := Real.mul_le_sin (x := Real.pi * (1 - x)) (by nlinarith) (by nlinarith)
    have heq : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    rw [heq] at h
    have harg : Real.pi * (1 - x) = Real.pi - Real.pi * x := by ring
    rw [harg, Real.sin_pi_sub] at h
    linarith

lemma abs_cot_pi_le {β x : ℝ} (hβ : 0 < β) (hlo : β ≤ x) (hhi : x ≤ 1 - β) :
    |Real.cot (Real.pi * x)| ≤ 1 / (2 * β) := by
  have hs := sin_pi_lower hβ hlo hhi
  have hsp : 0 < Real.sin (Real.pi * x) := by linarith
  rw [Real.cot_eq_cos_div_sin, abs_div, abs_of_pos hsp]
  exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hsp.le).trans
    (one_div_le_one_div_of_le (by positivity) hs)

lemma phaseWeight_identity {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    (phase x - 1) * phaseWeight x = 1 := by
  have hs : Real.sin (Real.pi * x) ≠ 0 := ne_of_gt
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
  unfold phase phaseWeight
  rw [Complex.exp_ofReal_mul_I]
  rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring]
  rw [Real.sin_two_mul, Real.cos_two_mul, Real.cot_eq_cos_div_sin]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_div]
  have hsc : (Real.sin (Real.pi * x) : ℂ) ^ 2 + (Real.cos (Real.pi * x) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi * x)
  have hsC : (Real.sin (Real.pi * x) : ℂ) ≠ 0 := by exact_mod_cast hs
  field_simp
  ring_nf
  norm_num only [Complex.ofReal_one, Complex.I_sq]
  linear_combination -2 * (Real.cos (Real.pi * x) : ℂ) * Complex.I * hsc

lemma phaseWeight_norm_le {β x : ℝ} (hβ : 0 < β) (hlo : β ≤ x) (hhi : x ≤ 1 - β) :
    ‖phaseWeight x‖ ≤ 1 / 2 + 1 / (4 * β) := by
  have hc := abs_cot_pi_le hβ hlo hhi
  have hn2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  calc
    ‖phaseWeight x‖ ≤ ‖-(1 : ℂ) / 2‖ + ‖(Real.cot (Real.pi * x) : ℂ) * Complex.I / 2‖ :=
      norm_sub_le _ _
    _ = 1 / 2 + |Real.cot (Real.pi * x)| / 2 := by
      simp only [norm_div, norm_neg, norm_one, norm_mul, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, hn2, mul_one]
    _ ≤ 1 / 2 + (1 / (2 * β)) / 2 := by gcongr
    _ = 1 / 2 + 1 / (4 * β) := by ring

lemma phaseWeight_difference_norm {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    ‖phaseWeight x - phaseWeight y‖ =
      (Real.cot (Real.pi * x) - Real.cot (Real.pi * y)) / 2 := by
  have hc := cot_antitone_unit hx hxy hy
  have heq : phaseWeight x - phaseWeight y =
      (((Real.cot (Real.pi * x) - Real.cot (Real.pi * y)) / 2 : ℝ) : ℂ) * (-Complex.I) := by
    unfold phaseWeight
    push_cast
    ring
  rw [heq, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]

lemma phase_step_weight (f : ℕ → ℝ) (i : ℕ)
    (hlo : 0 < f (i + 1) - f i) (hhi : f (i + 1) - f i < 1) :
    (phase (f (i + 1)) - phase (f i)) * phaseWeight (f (i + 1) - f i) = phase (f i) := by
  have heq : phase (f (i + 1)) = phase (f i) * phase (f (i + 1) - f i) := by
    rw [← phase_add]
    congr 1
    ring
  rw [heq]
  calc
    (phase (f i) * phase (f (i + 1) - f i) - phase (f i)) *
        phaseWeight (f (i + 1) - f i) =
      phase (f i) * ((phase (f (i + 1) - f i) - 1) * phaseWeight (f (i + 1) - f i)) := by ring
    _ = phase (f i) := by rw [phaseWeight_identity hlo hhi, mul_one]


lemma weighted_telescope (z w : ℕ → ℂ) (N : ℕ)
    (hstep : ∀ i < N, (z (i + 1) - z i) * w i = z i) :
    (∑ i ∈ Finset.range N, z i) = z N * w N - z 0 * w 0 +
      ∑ i ∈ Finset.range N, z (i + 1) * (w i - w (i + 1)) := by
  calc
    (∑ i ∈ Finset.range N, z i) =
        ∑ i ∈ Finset.range N,
          ((z (i + 1) * w (i + 1) - z i * w i) + z (i + 1) * (w i - w (i + 1))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := hstep i (Finset.mem_range.mp hi)
      linear_combination -h
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => z i * w i)]


lemma weighted_telescope_succ (z w : ℕ → ℂ) (N : ℕ)
    (hstep : ∀ i ≤ N, (z (i + 1) - z i) * w i = z i) :
    (∑ i ∈ Finset.range (N + 1), z i) = z (N + 1) * w N - z 0 * w 0 +
      ∑ i ∈ Finset.range N, z (i + 1) * (w i - w (i + 1)) := by
  rw [Finset.sum_range_succ, weighted_telescope z w N (fun i hi => hstep i hi.le)]
  have h := hstep N le_rfl
  linear_combination -h




theorem first_derivative_sum_bound (f : ℕ → ℝ) (N : ℕ) (β : ℝ) (hβ : 0 < β)
    (hlo : ∀ i ≤ N, β ≤ f (i + 1) - f i)
    (hhi : ∀ i ≤ N, f (i + 1) - f i ≤ 1 - β)
    (hmono : MonotoneOn (fun i => f (i + 1) - f i) (Set.Iic N)) :
    ‖∑ i ∈ Finset.range N, phase (f i)‖ ≤ 2 / β := by
  let d : ℕ → ℝ := fun i => f (i + 1) - f i
  let w : ℕ → ℂ := fun i => phaseWeight (d i)
  have hdlo : ∀ i ≤ N, 0 < d i := fun i hi => lt_of_lt_of_le hβ (hlo i hi)
  have hdhi : ∀ i ≤ N, d i < 1 := by intro i hi; have := hhi i hi; dsimp [d]; linarith
  have htel := weighted_telescope (fun i => phase (f i)) w N (by
    intro i hi
    exact phase_step_weight f i (hdlo i hi.le) (hdhi i hi.le))
  have hvariation : (∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖) =
      (Real.cot (Real.pi * d 0) - Real.cot (Real.pi * d N)) / 2 := by
    calc
      (∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖) =
          ∑ i ∈ Finset.range N,
            (Real.cot (Real.pi * d i) - Real.cot (Real.pi * d (i + 1))) / 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiN : i < N := Finset.mem_range.mp hi
        exact phaseWeight_difference_norm (hdlo i hiN.le)
          (hmono (show i ≤ N from hiN.le) (show i + 1 ≤ N by omega) (by omega)) (hdhi (i + 1) (by omega))
      _ = _ := by rw [← Finset.sum_div, Finset.sum_range_sub']
  have hc0 := abs_cot_pi_le hβ (hlo 0 (Nat.zero_le N)) (hhi 0 (Nat.zero_le N))
  have hcN := abs_cot_pi_le hβ (hlo N le_rfl) (hhi N le_rfl)
  have hvbound : (∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖) ≤ 1 / (2 * β) := by
    rw [hvariation]
    have h0 := (abs_le.mp hc0).2
    have hN := (abs_le.mp hcN).1
    change Real.cot (Real.pi * d 0) ≤ _ at h0
    change _ ≤ Real.cot (Real.pi * d N) at hN
    linarith
  have hw0 := phaseWeight_norm_le hβ (hlo 0 (Nat.zero_le N)) (hhi 0 (Nat.zero_le N))
  have hwN := phaseWeight_norm_le hβ (hlo N le_rfl) (hhi N le_rfl)
  have hsum : ‖∑ i ∈ Finset.range N, phase (f (i + 1)) * (w i - w (i + 1))‖ ≤
      ∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖ := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, ‖phase (f (i + 1)) * (w i - w (i + 1))‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul, phase_norm, one_mul]
  have hβle : β ≤ 1 := by have := hlo 0 (Nat.zero_le N); have := hhi 0 (Nat.zero_le N); linarith
  have hinv : 1 ≤ 1 / β := (le_div_iff₀ hβ).2 (by simpa using hβle)
  rw [htel]
  calc
    _ ≤ ‖phase (f N) * w N - phase (f 0) * w 0‖ +
        ‖∑ i ∈ Finset.range N, phase (f (i + 1)) * (w i - w (i + 1))‖ := norm_add_le _ _
    _ ≤ (‖phase (f N) * w N‖ + ‖phase (f 0) * w 0‖) +
        ∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖ := add_le_add (norm_sub_le _ _) hsum
    _ = (‖w N‖ + ‖w 0‖) + ∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖ := by
      simp only [norm_mul, phase_norm, one_mul]
    _ ≤ (1 / 2 + 1 / (4 * β)) + (1 / 2 + 1 / (4 * β)) + 1 / (2 * β) := by
      exact add_le_add (add_le_add hwN hw0) hvbound
    _ = 1 + 1 / β := by ring
    _ ≤ 1 / β + 1 / β := by simpa [add_comm] using add_le_add_right hinv (1 / β)
    _ = 2 / β := by ring


theorem first_derivative_sum_bound_succ (f : ℕ → ℝ) (N : ℕ) (β : ℝ) (hβ : 0 < β)
    (hlo : ∀ i ≤ N, β ≤ f (i + 1) - f i)
    (hhi : ∀ i ≤ N, f (i + 1) - f i ≤ 1 - β)
    (hmono : MonotoneOn (fun i => f (i + 1) - f i) (Set.Iic N)) :
    ‖∑ i ∈ Finset.range (N + 1), phase (f i)‖ ≤ 2 / β := by
  let d : ℕ → ℝ := fun i => f (i + 1) - f i
  let w : ℕ → ℂ := fun i => phaseWeight (d i)
  have hdlo : ∀ i ≤ N, 0 < d i := fun i hi => lt_of_lt_of_le hβ (hlo i hi)
  have hdhi : ∀ i ≤ N, d i < 1 := by intro i hi; have := hhi i hi; dsimp [d]; linarith
  have htel := weighted_telescope_succ (fun i => phase (f i)) w N (by
    intro i hi
    exact phase_step_weight f i (hdlo i hi) (hdhi i hi))
  have hvariation : (∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖) =
      (Real.cot (Real.pi * d 0) - Real.cot (Real.pi * d N)) / 2 := by
    calc
      (∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖) =
          ∑ i ∈ Finset.range N,
            (Real.cot (Real.pi * d i) - Real.cot (Real.pi * d (i + 1))) / 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiN : i < N := Finset.mem_range.mp hi
        exact phaseWeight_difference_norm (hdlo i hiN.le)
          (hmono (show i ≤ N from hiN.le) (show i + 1 ≤ N by omega) (by omega)) (hdhi (i + 1) (by omega))
      _ = _ := by rw [← Finset.sum_div, Finset.sum_range_sub']
  have hc0 := abs_cot_pi_le hβ (hlo 0 (Nat.zero_le N)) (hhi 0 (Nat.zero_le N))
  have hcN := abs_cot_pi_le hβ (hlo N le_rfl) (hhi N le_rfl)
  have hvbound : (∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖) ≤ 1 / (2 * β) := by
    rw [hvariation]
    have h0 := (abs_le.mp hc0).2
    have hN := (abs_le.mp hcN).1
    change Real.cot (Real.pi * d 0) ≤ _ at h0
    change _ ≤ Real.cot (Real.pi * d N) at hN
    linarith
  have hw0 := phaseWeight_norm_le hβ (hlo 0 (Nat.zero_le N)) (hhi 0 (Nat.zero_le N))
  have hwN := phaseWeight_norm_le hβ (hlo N le_rfl) (hhi N le_rfl)
  have hsum : ‖∑ i ∈ Finset.range N, phase (f (i + 1)) * (w i - w (i + 1))‖ ≤
      ∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖ := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, ‖phase (f (i + 1)) * (w i - w (i + 1))‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul, phase_norm, one_mul]
  have hβle : β ≤ 1 := by have := hlo 0 (Nat.zero_le N); have := hhi 0 (Nat.zero_le N); linarith
  have hinv : 1 ≤ 1 / β := (le_div_iff₀ hβ).2 (by simpa using hβle)
  rw [htel]
  calc
    _ ≤ ‖phase (f (N + 1)) * w N - phase (f 0) * w 0‖ +
        ‖∑ i ∈ Finset.range N, phase (f (i + 1)) * (w i - w (i + 1))‖ := norm_add_le _ _
    _ ≤ (‖phase (f (N + 1)) * w N‖ + ‖phase (f 0) * w 0‖) +
        ∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖ := add_le_add (norm_sub_le _ _) hsum
    _ = (‖w N‖ + ‖w 0‖) + ∑ i ∈ Finset.range N, ‖w i - w (i + 1)‖ := by
      simp only [norm_mul, phase_norm, one_mul]
    _ ≤ (1 / 2 + 1 / (4 * β)) + (1 / 2 + 1 / (4 * β)) + 1 / (2 * β) := by
      exact add_le_add (add_le_add hwN hw0) hvbound
    _ = 1 + 1 / β := by ring
    _ ≤ 1 / β + 1 / β := by simpa [add_comm] using add_le_add_right hinv (1 / β)
    _ = 2 / β := by ring

lemma phase_int (q : ℤ) : phase (q : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I q using 2
  push_cast
  ring

lemma phase_neg (x : ℝ) : phase (-x) = (starRingEnd ℂ) (phase x) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma phase_sub_int_mul (x : ℝ) (q : ℤ) (n : ℕ) :
    phase (x - (q : ℝ) * n) = phase x := by
  have heq : x - (q : ℝ) * n = x + ((-(q * (n : ℤ)) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [heq, phase_add, phase_int, mul_one]


theorem first_derivative_sum_bound_strip (f : ℕ → ℝ) (N : ℕ) (β : ℝ) (q : ℤ)
    (hβ : 0 < β)
    (hlo : ∀ i ≤ N, (q : ℝ) + β ≤ f (i + 1) - f i)
    (hhi : ∀ i ≤ N, f (i + 1) - f i ≤ (q : ℝ) + 1 - β)
    (hmono : MonotoneOn (fun i => f (i + 1) - f i) (Set.Iic N)) :
    ‖∑ i ∈ Finset.range N, phase (f i)‖ ≤ 2 / β := by
  let g : ℕ → ℝ := fun i => f i - (q : ℝ) * i
  have hg : ∀ i, g (i + 1) - g i = (f (i + 1) - f i) - q := by
    intro i
    dsimp [g]
    push_cast
    ring
  have H := first_derivative_sum_bound g N β hβ
    (by intro i hi; rw [hg]; have := hlo i hi; linarith)
    (by intro i hi; rw [hg]; have := hhi i hi; linarith)
    (by
      intro i hi j hj hij
      dsimp only
      rw [hg, hg]
      exact sub_le_sub_right (hmono hi hj hij) _)
  simpa only [g, phase_sub_int_mul] using H



theorem first_derivative_sum_bound_either (f : ℕ → ℝ) (N : ℕ) (β : ℝ) (q : ℤ)
    (hβ : 0 < β)
    (hlo : ∀ i ≤ N, (q : ℝ) + β ≤ f (i + 1) - f i)
    (hhi : ∀ i ≤ N, f (i + 1) - f i ≤ (q : ℝ) + 1 - β)
    (hmono : MonotoneOn (fun i => f (i + 1) - f i) (Set.Iic N) ∨
      AntitoneOn (fun i => f (i + 1) - f i) (Set.Iic N)) :
    ‖∑ i ∈ Finset.range N, phase (f i)‖ ≤ 2 / β := by
  rcases hmono with hmono | hanti
  · exact first_derivative_sum_bound_strip f N β q hβ hlo hhi hmono
  · have H := first_derivative_sum_bound_strip (fun i => -f i) N β (-q - 1) hβ
      (by intro i hi; push_cast; have := hhi i hi; linarith)
      (by intro i hi; push_cast; have := hlo i hi; linarith)
      (by
        intro i hi j hj hij
        have := hanti hi hj hij
        dsimp only
        linarith)
    simpa only [phase_neg, ← map_sum, Complex.norm_conj] using H

theorem first_derivative_sum_bound_strip_succ (f : ℕ → ℝ) (N : ℕ) (β : ℝ) (q : ℤ)
    (hβ : 0 < β)
    (hlo : ∀ i ≤ N, (q : ℝ) + β ≤ f (i + 1) - f i)
    (hhi : ∀ i ≤ N, f (i + 1) - f i ≤ (q : ℝ) + 1 - β)
    (hmono : MonotoneOn (fun i => f (i + 1) - f i) (Set.Iic N)) :
    ‖∑ i ∈ Finset.range (N + 1), phase (f i)‖ ≤ 2 / β := by
  let g : ℕ → ℝ := fun i => f i - (q : ℝ) * i
  have hg : ∀ i, g (i + 1) - g i = (f (i + 1) - f i) - q := by
    intro i
    dsimp [g]
    push_cast
    ring
  have H := first_derivative_sum_bound_succ g N β hβ
    (by intro i hi; rw [hg]; have := hlo i hi; linarith)
    (by intro i hi; rw [hg]; have := hhi i hi; linarith)
    (by
      intro i hi j hj hij
      dsimp only
      rw [hg, hg]
      exact sub_le_sub_right (hmono hi hj hij) _)
  simpa only [g, phase_sub_int_mul] using H



theorem first_derivative_sum_bound_either_succ (f : ℕ → ℝ) (N : ℕ) (β : ℝ) (q : ℤ)
    (hβ : 0 < β)
    (hlo : ∀ i ≤ N, (q : ℝ) + β ≤ f (i + 1) - f i)
    (hhi : ∀ i ≤ N, f (i + 1) - f i ≤ (q : ℝ) + 1 - β)
    (hmono : MonotoneOn (fun i => f (i + 1) - f i) (Set.Iic N) ∨
      AntitoneOn (fun i => f (i + 1) - f i) (Set.Iic N)) :
    ‖∑ i ∈ Finset.range (N + 1), phase (f i)‖ ≤ 2 / β := by
  rcases hmono with hmono | hanti
  · exact first_derivative_sum_bound_strip_succ f N β q hβ hlo hhi hmono
  · have H := first_derivative_sum_bound_strip_succ (fun i => -f i) N β (-q - 1) hβ
      (by intro i hi; push_cast; have := hhi i hi; linarith)
      (by intro i hi; push_cast; have := hlo i hi; linarith)
      (by
        intro i hi j hj hij
        have := hanti hi hj hij
        dsimp only
        linarith)
    simpa only [phase_neg, ← map_sum, Complex.norm_conj] using H


theorem first_derivative_sum_bound_Icc (f : ℕ → ℝ) (a b : ℕ) (β : ℝ) (q : ℤ)
    (hβ : 0 < β)
    (hlo : ∀ i, a ≤ i → i ≤ b → (q : ℝ) + β ≤ f (i + 1) - f i)
    (hhi : ∀ i, a ≤ i → i ≤ b → f (i + 1) - f i ≤ (q : ℝ) + 1 - β)
    (hmono : MonotoneOn (fun i => f (i + 1) - f i) (Set.Icc a b) ∨
      AntitoneOn (fun i => f (i + 1) - f i) (Set.Icc a b)) :
    ‖∑ i ∈ Finset.Icc a b, phase (f i)‖ ≤ 2 / β := by
  by_cases hab : a ≤ b
  · have H := first_derivative_sum_bound_either_succ (fun i => f (a + i)) (b - a) β q hβ
      (by
        intro i hi
        simpa only [Nat.add_assoc] using hlo (a + i) (by omega) (by omega))
      (by
        intro i hi
        simpa only [Nat.add_assoc] using hhi (a + i) (by omega) (by omega))
      (by
        rcases hmono with hm | hm
        · left
          intro i hi j hj hij
          dsimp only
          simpa only [Nat.add_assoc] using hm
            (show a + i ∈ Set.Icc a b by constructor <;> simp only [Set.mem_Iic] at hi hj <;> omega)
            (show a + j ∈ Set.Icc a b by constructor <;> simp only [Set.mem_Iic] at hi hj <;> omega)
            (show a + i ≤ a + j by omega)
        · right
          intro i hi j hj hij
          dsimp only
          simpa only [Nat.add_assoc] using hm
            (show a + i ∈ Set.Icc a b by constructor <;> simp only [Set.mem_Iic] at hi hj <;> omega)
            (show a + j ∈ Set.Icc a b by constructor <;> simp only [Set.mem_Iic] at hi hj <;> omega)
            (show a + i ≤ a + j by omega))
    have hset : Finset.Icc a b = Finset.Ico a (b + 1) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_Ico_eq_sum_range]
    have hlen : b + 1 - a = b - a + 1 := by omega
    rw [hlen]
    exact H
  · have he : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [he]
    simp only [Finset.sum_empty, norm_zero]
    positivity

end Problem337.ExponentialSum

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
open Classical
namespace Problem337


theorem separated_interval_card (s : Finset ℤ) (f : ℤ → ℝ)
    (lam u v : ℝ) (hlam : 0 < lam) (huv : u ≤ v)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → lam * ((j : ℝ) - i) ≤ f j - f i)
    (hrange : ∀ i ∈ s, u ≤ f i ∧ f i ≤ v) :
    (s.card : ℝ) ≤ (v - u) / lam + 1 := by
  classical
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have ha : a ∈ s := s.min'_mem hs
    have hb : b ∈ s := s.max'_mem hs
    have hab : a ≤ b := s.min'_le b hb
    have hsub : s ⊆ Finset.Icc a b := by
      intro i hi
      exact Finset.mem_Icc.mpr ⟨s.min'_le i hi, s.le_max' i hi⟩
    have hcard : (s.card : ℝ) ≤ (b : ℝ) - a + 1 := by
      calc
        (s.card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        _ = (b : ℝ) - a + 1 := by
          have h := Int.card_Icc_of_le a b (by omega)
          exact_mod_cast (show ((Finset.Icc a b).card : ℤ) = b - a + 1 by omega)
    have hg := hsep a ha b hb hab
    have ha' := (hrange a ha).1
    have hb' := (hrange b hb).2
    have hdiff : (b : ℝ) - a ≤ (v - u) / lam := by
      apply (le_div_iff₀ hlam).mpr
      nlinarith
    linarith
  · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [hempty, Finset.card_empty, Nat.cast_zero]
    positivity



theorem separated_near_integer_card (s : Finset ℤ) (f : ℤ → ℝ)
    (lam β L U : ℝ) (hlam : 0 < lam) (hβ : 0 ≤ β) (hLU : L ≤ U)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → lam * ((j : ℝ) - i) ≤ f j - f i)
    (hrange : ∀ i ∈ s, L ≤ f i ∧ f i ≤ U) :
    ((s.filter fun i => ∃ q : ℤ, |f i - q| ≤ β).card : ℝ) ≤
      (U - L + 2 * β + 1) * (2 * β / lam + 1) := by
  classical
  let centers : Finset ℤ := Finset.Icc ⌈L - β⌉ ⌊U + β⌋
  let fiber (q : ℤ) : Finset ℤ := s.filter fun i => |f i - q| ≤ β
  have hcover : (s.filter fun i => ∃ q : ℤ, |f i - q| ≤ β) ⊆ centers.biUnion fiber := by
    intro i hi
    obtain ⟨his, q, hq⟩ := Finset.mem_filter.mp hi
    have hq' := abs_le.mp hq
    have hi' := hrange i his
    apply Finset.mem_biUnion.mpr
    refine ⟨q, ?_, Finset.mem_filter.mpr ⟨his, hq⟩⟩
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.ceil_le.mpr
      linarith
    · apply Int.le_floor.mpr
      linarith
  have hfiber (q : ℤ) : ((fiber q).card : ℝ) ≤ 2 * β / lam + 1 := by
    have h := separated_interval_card (fiber q) f lam ((q : ℝ) - β) ((q : ℝ) + β)
      hlam (by linarith)
      (fun i hi j hj hij => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
      (fun i hi => by
        have h := abs_le.mp (Finset.mem_filter.mp hi).2
        constructor <;> linarith)
    convert h using 1; ring
  have hcenters : (centers.card : ℝ) ≤ U - L + 2 * β + 1 := by
    have h := separated_interval_card centers (fun q => (q : ℝ)) 1 (L - β) (U + β)
      (by norm_num) (by linarith) (fun i _ j _ _ => by ring_nf; exact le_rfl)
      (fun q hq => by
        have hq' := Finset.mem_Icc.mp hq
        exact ⟨Int.ceil_le.mp hq'.1, Int.le_floor.mp hq'.2⟩)
    convert h using 1; ring
  calc
    ((s.filter fun i => ∃ q : ℤ, |f i - q| ≤ β).card : ℝ) ≤
        ((centers.biUnion fiber).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ q ∈ centers, ((fiber q).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := centers) (t := fiber))
    _ ≤ ∑ _q ∈ centers, (2 * β / lam + 1) :=
      Finset.sum_le_sum (fun q _ => hfiber q)
    _ = (centers.card : ℝ) * (2 * β / lam + 1) := by
      simp
      ring
    _ ≤ (U - L + 2 * β + 1) * (2 * β / lam + 1) :=
      mul_le_mul_of_nonneg_right hcenters (by positivity)


theorem separated_near_integer_card_nat (s : Finset ℕ) (f : ℕ → ℝ)
    (lam β L U : ℝ) (hlam : 0 < lam) (hβ : 0 ≤ β) (hLU : L ≤ U)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → lam * ((j : ℝ) - i) ≤ f j - f i)
    (hrange : ∀ i ∈ s, L ≤ f i ∧ f i ≤ U) :
    ((s.filter fun i : ℕ => ∃ q : ℤ, |f i - q| ≤ β).card : ℝ) ≤
      (U - L + 2 * β + 1) * (2 * β / lam + 1) := by
  let t : Finset ℤ := s.image (fun i : ℕ => (i : ℤ))
  have h := separated_near_integer_card t (fun z => f z.toNat) lam β L U hlam hβ hLU
    (by
      intro i hi j hj hij
      obtain ⟨ii, hii, rfl⟩ := Finset.mem_image.mp (show i ∈ s.image (fun i : ℕ => (i : ℤ)) from hi)
      obtain ⟨jj, hjj, rfl⟩ := Finset.mem_image.mp (show j ∈ s.image (fun i : ℕ => (i : ℤ)) from hj)
      simpa using hsep ii hii jj hjj (by exact_mod_cast hij))
    (by
      intro i hi
      obtain ⟨ii, hii, rfl⟩ := Finset.mem_image.mp (show i ∈ s.image (fun i : ℕ => (i : ℤ)) from hi)
      simpa using hrange ii hii)
  simpa only [t, Finset.filter_image, Int.toNat_natCast,
    Finset.card_image_of_injective _ (Nat.cast_injective (R := ℤ))] using h


theorem slope_bounds_of_adjacent (f : ℕ → ℝ) (N : ℕ) (lam B : ℝ)
    (hstep : ∀ j < N, lam ≤ f (j + 1) - f j ∧ f (j + 1) - f j ≤ B) :
    ∀ j ≤ N, ∀ i ≤ j,
      lam * ((j : ℝ) - i) ≤ f j - f i ∧
      f j - f i ≤ B * ((j : ℝ) - i) := by
  intro j
  induction j with
  | zero =>
    intro hj i hi
    have : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    intro hj i hi
    by_cases hij : i = j + 1
    · subst i
      simp
    · have hi' : i ≤ j := by omega
      obtain ⟨hl, hu⟩ := ih (by omega) i hi'
      obtain ⟨hsl, hsu⟩ := hstep j (by omega)
      push_cast
      constructor <;> nlinarith


theorem adjacent_near_integer_card (f : ℕ → ℝ) (N : ℕ) (lam B β : ℝ)
    (hlam : 0 < lam) (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (hstep : ∀ j < N, lam ≤ f (j + 1) - f j ∧ f (j + 1) - f j ≤ B) :
    (((Finset.range N).filter fun i => ∃ q : ℤ, |f i - q| ≤ β).card : ℝ) ≤
      (B * N + 2 * β + 1) * (2 * β / lam + 1) := by
  have hslope := slope_bounds_of_adjacent f N lam B hstep
  have h := separated_near_integer_card_nat (Finset.range N) f lam β (f 0) (f 0 + B * N)
    hlam hβ (by
      have hBN : 0 ≤ B * (N : ℝ) := by positivity
      linarith)
    (fun i hi j hj hij => (hslope j (by simpa using (Finset.mem_range.mp hj).le) i hij).1)
    (by
      intro i hi
      have hi' : i ≤ N := (Finset.mem_range.mp hi).le
      obtain ⟨hl, hu⟩ := hslope i hi' 0 (Nat.zero_le i)
      have hmul : B * (i : ℝ) ≤ B * N := mul_le_mul_of_nonneg_left (by exact_mod_cast hi') hB
      have hnonneg : 0 ≤ lam * (i : ℝ) := by positivity
      norm_num at hl hu
      constructor <;> linarith)
  convert h using 1; ring



theorem derivative_near_integer_card (s : Finset ℤ) (g : ℝ → ℝ)
    (a b lam B β : ℝ) (hab : a ≤ b) (hlam : 0 < lam) (hβ : 0 ≤ β)
    (hg : ContinuousOn g (Set.Icc a b))
    (hg' : DifferentiableOn ℝ g (interior (Set.Icc a b)))
    (hderiv : ∀ x ∈ interior (Set.Icc a b), lam ≤ deriv g x ∧ deriv g x ≤ B)
    (hs : ∀ i ∈ s, (i : ℝ) ∈ Set.Icc a b) :
    ((s.filter fun i : ℤ => ∃ q : ℤ, |g (i : ℝ) - q| ≤ β).card : ℝ) ≤
      (B * (b - a) + 2 * β + 1) * (2 * β / lam + 1) := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hlow (x : ℝ) (hx : x ∈ Set.Icc a b) (y : ℝ) (hy : y ∈ Set.Icc a b)
      (hxy : x ≤ y) : lam * (y - x) ≤ g y - g x :=
    (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hg hg'
      (fun x hx => (hderiv x hx).1) x hx y hy hxy
  have hmono : MonotoneOn g (Set.Icc a b) := by
    intro x hx y hy hxy
    have h := hlow x hx y hy hxy
    have hp : 0 ≤ lam * (y - x) := mul_nonneg hlam.le (sub_nonneg.mpr hxy)
    linarith
  have hu := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hg hg'
    (fun x hx => (hderiv x hx).2) a ha b hb hab
  have h := separated_near_integer_card s (fun i => g i) lam β (g a) (g b)
    hlam hβ (hmono ha hb hab)
    (fun i hi j hj hij => hlow i (hs i hi) j (hs j hj) (by exact_mod_cast hij))
    (fun i hi => ⟨hmono ha (hs i hi) (hs i hi).1, hmono (hs i hi) hb (hs i hi).2⟩)
  calc
    _ ≤ (g b - g a + 2 * β + 1) * (2 * β / lam + 1) := h
    _ ≤ (B * (b - a) + 2 * β + 1) * (2 * β / lam + 1) := by
      apply mul_le_mul_of_nonneg_right
      · linarith
      · positivity



theorem near_integer_sqrt_budget (A T lam : ℝ) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    (A * lam * T + 2 * Real.sqrt lam + 1) * (2 * Real.sqrt lam / lam + 1) ≤
      3 * A * T * Real.sqrt lam + 2 / Real.sqrt lam + 7 := by
  have hx : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hx1 : Real.sqrt lam ≤ 1 := by simpa using Real.sqrt_le_sqrt hlam1
  have hsq := Real.sq_sqrt hlam.le
  have hlamx : lam ≤ Real.sqrt lam := by nlinarith
  have hal : A * T * lam ≤ A * T * Real.sqrt lam :=
    mul_le_mul_of_nonneg_left hlamx (mul_nonneg hA hT)
  have heq : (A * lam * T + 2 * Real.sqrt lam + 1) * (2 * Real.sqrt lam / lam + 1) =
      2 * A * T * Real.sqrt lam + A * T * lam + 5 + 2 * Real.sqrt lam + 2 / Real.sqrt lam := by
    field_simp
    nlinarith [hsq]
  rw [heq]
  linarith

end Problem337

end

end OAI



namespace OAI
open scoped BigOperators

namespace Problem337



theorem monotone_filter_range_eq_Ico {α : Type*} [LinearOrder α]
    (d : ℕ → α) (hd : Monotone d) (N : ℕ) (L R : α) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ N ∧
      (Finset.range N).filter (fun j => L ≤ d j ∧ d j ≤ R) = Finset.Ico a b := by
  classical
  let s := (Finset.range N).filter (fun j => L ≤ d j ∧ d j ≤ R)
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have ha : a ∈ s := Finset.min'_mem _ hs
    have hb : b ∈ s := Finset.max'_mem _ hs
    have hab : a ≤ b := Finset.min'_le _ _ hb
    have hbN : b < N := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    refine ⟨a, b + 1, by omega, by omega, ?_⟩
    change s = Finset.Ico a (b + 1)
    ext j
    constructor
    · intro hj
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hj, Nat.lt_succ_iff.mpr (Finset.le_max' _ _ hj)⟩
    · intro hj
      rcases Finset.mem_Ico.mp hj with ⟨haj, hjb⟩
      have hjb' : j ≤ b := Nat.lt_succ_iff.mp hjb
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (lt_of_le_of_lt hjb' hbN), ?_⟩
      exact ⟨(Finset.mem_filter.mp ha).2.1.trans (hd haj),
        (hd hjb').trans (Finset.mem_filter.mp hb).2.2⟩
  · refine ⟨0, 0, le_rfl, Nat.zero_le _, ?_⟩
    simpa only [Finset.Ico_self] using Finset.not_nonempty_iff_eq_empty.mp hs


theorem antitone_filter_range_eq_Ico {α : Type*} [LinearOrder α]
    (d : ℕ → α) (hd : Antitone d) (N : ℕ) (L R : α) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ N ∧
      (Finset.range N).filter (fun j => L ≤ d j ∧ d j ≤ R) = Finset.Ico a b := by
  classical
  obtain ⟨a, b, hab, hbN, heq⟩ :=
    monotone_filter_range_eq_Ico (α := OrderDual α) d hd N R L
  refine ⟨a, b, hab, hbN, ?_⟩
  calc
    _ = (Finset.range N).filter (fun j => d j ≤ R ∧ L ≤ d j) := by
      apply Finset.filter_congr
      intro j hj
      exact and_comm
    _ = _ := heq



theorem norm_sum_monotone_block_le {α : Type*} [LinearOrder α]
    (d : ℕ → α) (hd : Monotone d) (N : ℕ) (L R : α)
    (z : ℕ → ℂ) (C : ℝ)
    (hcancel : ∀ a b : ℕ, a ≤ b → b ≤ N →
      (∀ j ∈ Finset.Ico a b, L ≤ d j ∧ d j ≤ R) →
      ‖∑ j ∈ Finset.Ico a b, z j‖ ≤ C) :
    ‖∑ j ∈ (Finset.range N).filter (fun j => L ≤ d j ∧ d j ≤ R), z j‖ ≤ C := by
  classical
  obtain ⟨a, b, hab, hbN, heq⟩ := monotone_filter_range_eq_Ico d hd N L R
  rw [heq]
  apply hcancel a b hab hbN
  intro j hj
  rw [← heq] at hj
  exact (Finset.mem_filter.mp hj).2


noncomputable def phaseGoodBlock (d : ℕ → ℝ) (N : ℕ) (β : ℝ) (k : ℤ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun j => (k : ℝ) + β ≤ d j ∧ d j ≤ (k : ℝ) + 1 - β)

lemma phaseGoodBlock_pairwise_disjoint (d : ℕ → ℝ) (N : ℕ)
    (β : ℝ) (hβ : 0 < β) : Pairwise (fun k l : ℤ =>
      Disjoint (phaseGoodBlock d N β k) (phaseGoodBlock d N β l)) := by
  classical
  intro k l hkl
  apply Finset.disjoint_left.mpr
  intro j hjk hjl
  have hk := (Finset.mem_filter.mp hjk).2
  have hl := (Finset.mem_filter.mp hjl).2
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · have hgap : (k : ℝ) + 1 ≤ (l : ℝ) := by
      exact_mod_cast (show k + 1 ≤ l by omega)
    linarith
  · have hgap : (l : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (show l + 1 ≤ k by omega)
    linarith



theorem norm_sum_le_bad_card_add_good_blocks
    (d : ℕ → ℝ) (hd : Monotone d) (N : ℕ) (β : ℝ) (hβ : 0 < β)
    (K : Finset ℤ) (z : ℕ → ℂ) (C : ℝ)
    (hz : ∀ j < N, ‖z j‖ ≤ 1)
    (hcancel : ∀ k ∈ K, ∀ a b : ℕ, a ≤ b → b ≤ N →
      (∀ j ∈ Finset.Ico a b, (k : ℝ) + β ≤ d j ∧ d j ≤ (k : ℝ) + 1 - β) →
      ‖∑ j ∈ Finset.Ico a b, z j‖ ≤ C) :
    ‖∑ j ∈ Finset.range N, z j‖ ≤
      ((Finset.range N \ K.biUnion (phaseGoodBlock d N β)).card : ℝ) +
        (K.card : ℝ) * C := by
  classical
  let G := K.biUnion (phaseGoodBlock d N β)
  have hsub : G ⊆ Finset.range N := by
    intro j hj
    obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp hjk).1
  have hdisj : (K : Set ℤ).PairwiseDisjoint (phaseGoodBlock d N β) := by
    intro k hk l hl hkl
    exact phaseGoodBlock_pairwise_disjoint d N β hβ hkl
  have hgood : ‖∑ j ∈ G, z j‖ ≤ (K.card : ℝ) * C := by
    change ‖∑ j ∈ K.biUnion (phaseGoodBlock d N β), z j‖ ≤ _
    rw [Finset.sum_biUnion hdisj]
    calc
      _ ≤ ∑ k ∈ K, ‖∑ j ∈ phaseGoodBlock d N β k, z j‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ K, C := by
        apply Finset.sum_le_sum
        intro k hk
        exact norm_sum_monotone_block_le d hd N ((k : ℝ) + β) ((k : ℝ) + 1 - β)
          z C (hcancel k hk)
      _ = _ := by simp
  have hbad : ‖∑ j ∈ Finset.range N \ G, z j‖ ≤ ((Finset.range N \ G).card : ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range N \ G, ‖z j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N \ G, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hz j (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)
      _ = _ := by simp
  rw [← Finset.sum_sdiff hsub]
  exact (norm_add_le _ _).trans (add_le_add hbad hgood)



theorem floor_interval_card_le (L U : ℝ) (hLU : L ≤ U) :
    ((Finset.Icc ⌊L⌋ ⌊U⌋).card : ℝ) ≤ U - L + 2 := by
  have hfloor : ⌊L⌋ ≤ ⌊U⌋ := Int.floor_le_floor hLU
  have hcardZ := Int.card_Icc_of_le ⌊L⌋ ⌊U⌋ (show ⌊L⌋ ≤ ⌊U⌋ + 1 by omega)
  have hcard : ((Finset.Icc ⌊L⌋ ⌊U⌋).card : ℝ) = (⌊U⌋ : ℝ) + 1 - (⌊L⌋ : ℝ) := by
    exact_mod_cast hcardZ
  rw [hcard]
  have hU := Int.floor_le U
  have hL := Int.lt_floor_add_one L
  linarith


theorem phase_bad_near_integer (d : ℕ → ℝ) (N : ℕ) (β L U : ℝ)
    (hrange : ∀ j < N, L ≤ d j ∧ d j ≤ U) (j : ℕ)
    (hj : j ∈ Finset.range N \ (Finset.Icc ⌊L⌋ ⌊U⌋).biUnion (phaseGoodBlock d N β)) :
    ∃ k : ℤ, |d j - (k : ℝ)| < β := by
  classical
  have hjN : j < N := Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
  have hnotmem := (Finset.mem_sdiff.mp hj).2
  let k : ℤ := ⌊d j⌋
  have hk : k ∈ Finset.Icc ⌊L⌋ ⌊U⌋ :=
    Finset.mem_Icc.mpr ⟨Int.floor_le_floor (hrange j hjN).1,
      Int.floor_le_floor (hrange j hjN).2⟩
  have hnot : ¬((k : ℝ) + β ≤ d j ∧ d j ≤ (k : ℝ) + 1 - β) := by
    intro hgood
    apply hnotmem
    exact Finset.mem_biUnion.mpr ⟨k, hk,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hgood⟩⟩
  have hklo : (k : ℝ) ≤ d j := Int.floor_le _
  have hkhi : d j < (k : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases hleft : d j - (k : ℝ) < β
  · refine ⟨k, ?_⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr hklo)]
  · have hleft' : β ≤ d j - (k : ℝ) := le_of_not_gt hleft
    have hright : (k : ℝ) + 1 - β < d j := by
      apply lt_of_not_ge
      intro hupper
      exact hnot ⟨by linarith, hupper⟩
    refine ⟨k + 1, ?_⟩
    simp only [Int.cast_add, Int.cast_one]
    rw [abs_of_nonpos (by linarith : d j - ((k : ℝ) + 1) ≤ 0)]
    linarith

noncomputable def nearIntegerIndices (d : ℕ → ℝ) (N : ℕ) (β : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun j => ∃ k : ℤ, |d j - (k : ℝ)| < β)



theorem norm_sum_le_near_integer_bound
    (d : ℕ → ℝ) (hd : Monotone d) (N : ℕ) (β L U : ℝ) (hβ : 0 < β)
    (hLU : L ≤ U) (hrange : ∀ j < N, L ≤ d j ∧ d j ≤ U)
    (z : ℕ → ℂ) (B C : ℝ) (hC : 0 ≤ C)
    (hz : ∀ j < N, ‖z j‖ ≤ 1)
    (hbad : ((nearIntegerIndices d N β).card : ℝ) ≤ B)
    (hcancel : ∀ k ∈ Finset.Icc ⌊L⌋ ⌊U⌋, ∀ a b : ℕ, a ≤ b → b ≤ N →
      (∀ j ∈ Finset.Ico a b, (k : ℝ) + β ≤ d j ∧ d j ≤ (k : ℝ) + 1 - β) →
      ‖∑ j ∈ Finset.Ico a b, z j‖ ≤ C) :
    ‖∑ j ∈ Finset.range N, z j‖ ≤ B + (U - L + 2) * C := by
  classical
  have hsub : Finset.range N \ (Finset.Icc ⌊L⌋ ⌊U⌋).biUnion (phaseGoodBlock d N β) ⊆
      (Finset.range N).filter (fun j => ∃ k : ℤ, |d j - (k : ℝ)| < β) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1,
      phase_bad_near_integer d N β L U hrange j hj⟩
  have hcard : ((Finset.range N \ (Finset.Icc ⌊L⌋ ⌊U⌋).biUnion (phaseGoodBlock d N β)).card : ℝ) ≤
      ((nearIntegerIndices d N β).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hbad' := hcard.trans hbad
  have hmain := norm_sum_le_bad_card_add_good_blocks d hd N β hβ
    (Finset.Icc ⌊L⌋ ⌊U⌋) z C hz hcancel
  exact hmain.trans (add_le_add hbad' (mul_le_mul_of_nonneg_right (floor_interval_card_le L U hLU) hC))



theorem norm_sum_le_near_integer_bound_local
    (d : ℕ → ℝ) (N : ℕ) (hd : MonotoneOn d (Set.Iio N))
    (β L U : ℝ) (hβ : 0 < β) (hLU : L ≤ U)
    (hrange : ∀ j < N, L ≤ d j ∧ d j ≤ U)
    (z : ℕ → ℂ) (B C : ℝ) (hC : 0 ≤ C)
    (hz : ∀ j < N, ‖z j‖ ≤ 1)
    (hbad : ((nearIntegerIndices d N β).card : ℝ) ≤ B)
    (hcancel : ∀ k ∈ Finset.Icc ⌊L⌋ ⌊U⌋, ∀ a b : ℕ, a ≤ b → b ≤ N →
      (∀ j ∈ Finset.Ico a b, (k : ℝ) + β ≤ d j ∧ d j ≤ (k : ℝ) + 1 - β) →
      ‖∑ j ∈ Finset.Ico a b, z j‖ ≤ C) :
    ‖∑ j ∈ Finset.range N, z j‖ ≤ B + (U - L + 2) * C := by
  classical
  let e : ℕ → ℝ := fun j => d (min j (N - 1))
  have heq (j : ℕ) (hj : j < N) : e j = d j := by
    dsimp [e]
    rw [min_eq_left (by omega)]
  have hem : Monotone e := by
    intro i j hij
    by_cases hN : N = 0
    · simp [e, hN]
    · apply hd
      · change min i (N - 1) < N
        have := min_le_right i (N - 1)
        omega
      · change min j (N - 1) < N
        have := min_le_right j (N - 1)
        omega
      · exact min_le_min_right _ hij
  have hindices : nearIntegerIndices e N β = nearIntegerIndices d N β := by
    ext j
    by_cases hj : j < N
    · simp only [nearIntegerIndices, Finset.mem_filter, Finset.mem_range, hj, true_and, heq j hj]
    · simp only [nearIntegerIndices, Finset.mem_filter, Finset.mem_range, hj, false_and]
  apply norm_sum_le_near_integer_bound e hem N β L U hβ hLU
    (fun j hj => by simpa only [heq j hj] using hrange j hj) z B C hC hz
  · simpa only [hindices] using hbad
  · intro k hk a b hab hbN hstrip
    apply hcancel k hk a b hab hbN
    intro j hj
    have hjN : j < N := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hbN
    simpa only [heq j hjN] using hstrip j hj

end Problem337

end OAI



namespace OAI
namespace Problem337



theorem second_derivative_partition_sqrt_budget (A T lam : ℝ)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hlam : 0 < lam) (hlamone : lam ≤ 1) :
    (A * lam * T + 2 * Real.sqrt lam + 1) * (2 * Real.sqrt lam / lam + 1) +
      (A * lam * T + 2) * (2 / Real.sqrt lam + 1) ≤
        6 * A * T * Real.sqrt lam + 6 / Real.sqrt lam + 9 := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hsq : (Real.sqrt lam)^2 = lam := Real.sq_sqrt hlam.le
  have hsone : Real.sqrt lam ≤ 1 := by
    nlinarith
  have hlams : lam ≤ Real.sqrt lam := by nlinarith
  have hat : 0 ≤ A * T := mul_nonneg hA hT
  have hprod : A * T * lam ≤ A * T * Real.sqrt lam := mul_le_mul_of_nonneg_left hlams hat
  have hratio : Real.sqrt lam / lam = 1 / Real.sqrt lam := by
    apply (div_eq_div_iff hlam.ne' hs.ne').mpr
    nlinarith
  rw [mul_div_assoc, hratio]
  have heq :
      (A * lam * T + 2 * Real.sqrt lam + 1) * (2 * (1 / Real.sqrt lam) + 1) +
        (A * lam * T + 2) * (2 / Real.sqrt lam + 1) =
      4 * A * T * Real.sqrt lam + 2 * A * T * lam +
        2 * Real.sqrt lam + 6 / Real.sqrt lam + 7 := by
    field_simp
    nlinarith [mul_nonneg hat (sq_nonneg (Real.sqrt lam))]
  convert heq.le.trans (show 4 * A * T * Real.sqrt lam + 2 * A * T * lam +
      2 * Real.sqrt lam + 6 / Real.sqrt lam + 7 ≤
      6 * A * T * Real.sqrt lam + 6 / Real.sqrt lam + 9 by nlinarith) using 1

end Problem337

end OAI






namespace OAI
open scoped BigOperators

namespace Problem337


theorem nat_separated_near_integer_card (d : ℕ → ℝ) (N : ℕ)
    (lam β L U : ℝ) (hlam : 0 < lam) (hβ : 0 ≤ β) (hLU : L ≤ U)
    (hsep : ∀ i < N, ∀ j < N, i ≤ j → lam * ((j : ℝ) - i) ≤ d j - d i)
    (hrange : ∀ i < N, L ≤ d i ∧ d i ≤ U) :
    ((nearIntegerIndices d N β).card : ℝ) ≤
      (U - L + 2 * β + 1) * (2 * β / lam + 1) := by
  classical
  have h := separated_near_integer_card ((Finset.range N).image Int.ofNat)
    (fun i : ℤ => d i.toNat) lam β L U hlam hβ hLU
    (by
      intro i hi j hj hij
      rcases Finset.mem_image.mp hi with ⟨ii, hii, rfl⟩
      rcases Finset.mem_image.mp hj with ⟨jj, hjj, rfl⟩
      simpa only [Int.ofNat_eq_natCast, Int.toNat_natCast, Int.cast_natCast] using
        hsep ii (Finset.mem_range.mp hii) jj (Finset.mem_range.mp hjj)
          (Int.ofNat_le.mp (by simpa only [Int.ofNat_eq_natCast] using hij)))
    (by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨ii, hii, rfl⟩
      exact hrange ii (Finset.mem_range.mp hii))
  simp only [Finset.filter_image, Int.ofNat_eq_natCast, Int.toNat_natCast] at h
  rw [Finset.card_image_of_injective _ Int.ofNat_injective] at h
  have hsub : nearIntegerIndices d N β ⊆
      (Finset.range N).filter (fun i => ∃ q : ℤ, |d i - (q : ℝ)| ≤ β) := by
    intro i hi
    obtain ⟨hiN, q, hq⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hiN, q, hq.le⟩
  exact (show ((nearIntegerIndices d N β).card : ℝ) ≤
      (((Finset.range N).filter (fun i => ∃ q : ℤ, |d i - (q : ℝ)| ≤ β)).card : ℝ) by
    exact_mod_cast Finset.card_le_card hsub).trans h

namespace ExponentialSum



theorem first_derivative_Ico_bound (f : ℕ → ℝ) (a b : ℕ) (β : ℝ) (q : ℤ)
    (hab : a ≤ b) (hβ : 0 < β)
    (hlo : ∀ j ∈ Finset.Ico a b, (q : ℝ) + β ≤ f (j + 1) - f j)
    (hhi : ∀ j ∈ Finset.Ico a b, f (j + 1) - f j ≤ (q : ℝ) + 1 - β)
    (hmono : MonotoneOn (fun j => f (j + 1) - f j) (Set.Iio b)) :
    ‖∑ j ∈ Finset.Ico a b, phase (f j)‖ ≤ 2 / β + 1 := by
  by_cases heq : a = b
  · subst b
    simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]
    positivity
  have hab' : a < b := lt_of_le_of_ne hab heq
  let n := b - a - 1
  have hn : n + 1 = b - a := by dsimp [n]; omega
  let g : ℕ → ℝ := fun i => f (a + i)
  have hinc (i : ℕ) : g (i + 1) - g i = f (a + i + 1) - f (a + i) := by
    simp only [g, Nat.add_assoc]
  have hbound := first_derivative_sum_bound_strip g n β q hβ
    (by
      intro i hi
      rw [hinc]
      apply hlo
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (by
      intro i hi
      rw [hinc]
      apply hhi
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (by
      intro i hi j hj hij
      change g (i + 1) - g i ≤ g (j + 1) - g j
      rw [hinc, hinc]
      have hi' : i ≤ n := hi
      have hj' : j ≤ n := hj
      exact hmono (by change a + i < b; omega) (by change a + j < b; omega) (Nat.add_le_add_left hij a))
  rw [Finset.sum_Ico_eq_sum_range, ← hn, Finset.sum_range_succ]
  exact (norm_add_le _ _).trans (add_le_add hbound (le_of_eq (phase_norm _)))



theorem discrete_second_derivative_partition_bound (f : ℕ → ℝ) (N : ℕ)
    (lam β L U : ℝ) (hlam : 0 < lam) (hβ : 0 < β) (hLU : L ≤ U)
    (hmono : MonotoneOn (fun j => f (j + 1) - f j) (Set.Iio N))
    (hsep : ∀ i < N, ∀ j < N, i ≤ j →
      lam * ((j : ℝ) - i) ≤ (f (j + 1) - f j) - (f (i + 1) - f i))
    (hrange : ∀ j < N, L ≤ f (j + 1) - f j ∧ f (j + 1) - f j ≤ U) :
    ‖∑ j ∈ Finset.range N, phase (f j)‖ ≤
      (U - L + 2 * β + 1) * (2 * β / lam + 1) + (U - L + 2) * (2 / β + 1) := by
  apply norm_sum_le_near_integer_bound_local (fun j => f (j + 1) - f j) N hmono β L U hβ hLU hrange
    (fun j => phase (f j)) _ (2 / β + 1) (by positivity)
  · intro j hj
    exact le_of_eq (phase_norm _)
  · exact nat_separated_near_integer_card _ N lam β L U hlam hβ.le hLU hsep hrange
  · intro q hq a b hab hbN hstrip
    exact first_derivative_Ico_bound f a b β q hab hβ
      (fun j hj => (hstrip j hj).1) (fun j hj => (hstrip j hj).2)
      (by
        intro i hi j hj hij
        exact hmono (lt_of_lt_of_le hi hbN) (lt_of_lt_of_le hj hbN) hij)


theorem discrete_second_derivative_sqrt_bound (f : ℕ → ℝ) (N : ℕ)
    (lam A L : ℝ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hA : 0 ≤ A)
    (hmono : MonotoneOn (fun j => f (j + 1) - f j) (Set.Iio N))
    (hsep : ∀ i < N, ∀ j < N, i ≤ j →
      lam * ((j : ℝ) - i) ≤ (f (j + 1) - f j) - (f (i + 1) - f i))
    (hrange : ∀ j < N, L ≤ f (j + 1) - f j ∧ f (j + 1) - f j ≤ L + A * lam * N) :
    ‖∑ j ∈ Finset.range N, phase (f j)‖ ≤
      6 * A * N * Real.sqrt lam + 6 / Real.sqrt lam + 9 := by
  have h := discrete_second_derivative_partition_bound f N lam (Real.sqrt lam) L (L + A * lam * N)
    hlam (Real.sqrt_pos.mpr hlam) (le_add_of_nonneg_right (by positivity)) hmono hsep hrange
  have hb := second_derivative_partition_sqrt_budget A (N : ℝ) lam hA (Nat.cast_nonneg _) hlam hlam1
  exact h.trans (by simpa only [add_sub_cancel_left] using hb)

end ExponentialSum
end Problem337

end OAI



namespace OAI
open Set

namespace Problem337



theorem second_difference_eq_deriv (f f' f'' : ℝ → ℝ) (x h : ℝ) (hh : 0 < h)
    (hf : ∀ y ∈ Icc x (x + 2 * h), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc x (x + 2 * h), HasDerivAt f' (f'' y) y) :
    ∃ c ∈ Ioo x (x + 2 * h),
      f (x + 2 * h) - 2 * f (x + h) + f x = h ^ 2 * f'' c := by
  let g : ℝ → ℝ := fun y => f (y + h) - f y
  let g' : ℝ → ℝ := fun y => f' (y + h) - f' y
  have hg : ∀ y ∈ Icc x (x + h), HasDerivAt g (g' y) y := by
    intro y hy
    have hy1 : y ∈ Icc x (x + 2 * h) := ⟨hy.1, by linarith [hy.2]⟩
    have hy2 : y + h ∈ Icc x (x + 2 * h) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have htrans := (hf (y + h) hy2).comp_add_const y h
    exact htrans.fun_sub (hf y hy1)
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : x < x + h)
    (fun y hy => (hg y hy).continuousAt.continuousWithinAt)
    (fun y hy => hg y ⟨hy.1.le, hy.2.le⟩)
  have hinterval : Icc c (c + h) ⊆ Icc x (x + 2 * h) := by
    intro y hy
    constructor <;> linarith [hc.1, hc.2, hy.1, hy.2]
  obtain ⟨d, hd, hdeq⟩ := exists_hasDerivAt_eq_slope f' f'' (by linarith : c < c + h)
    (fun y hy => (hf' y (hinterval hy)).continuousAt.continuousWithinAt)
    (fun y hy => hf' y (hinterval ⟨hy.1.le, hy.2.le⟩))
  refine ⟨d, ⟨by linarith [hc.1, hd.1], by linarith [hc.2, hd.2]⟩, ?_⟩
  have heq' : g (x + h) - g x = h * g' c := by
    have : x + h - x = h := by ring
    rw [this] at heq
    exact (eq_div_iff (ne_of_gt hh)).mp heq |> (fun H => by nlinarith [H])
  have hdeq' : f' (c + h) - f' c = h * f'' d := by
    have : c + h - c = h := by ring
    rw [this] at hdeq
    have := (eq_div_iff (ne_of_gt hh)).mp hdeq
    nlinarith
  dsimp [g, g'] at heq'
  have hx : x + h + h = x + 2 * h := by ring
  rw [hx, hdeq'] at heq'
  nlinarith


theorem second_difference_bounds (f f' f'' : ℝ → ℝ) (x h L U : ℝ) (hh : 0 < h)
    (hf : ∀ y ∈ Icc x (x + 2 * h), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc x (x + 2 * h), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Icc x (x + 2 * h), L ≤ f'' y ∧ f'' y ≤ U) :
    h ^ 2 * L ≤ f (x + 2 * h) - 2 * f (x + h) + f x ∧
      f (x + 2 * h) - 2 * f (x + h) + f x ≤ h ^ 2 * U := by
  obtain ⟨c, hc, heq⟩ := second_difference_eq_deriv f f' f'' x h hh hf hf'
  rw [heq]
  have hb := hbound c ⟨hc.1.le, hc.2.le⟩
  exact ⟨mul_le_mul_of_nonneg_left hb.1 (sq_nonneg h),
    mul_le_mul_of_nonneg_left hb.2 (sq_nonneg h)⟩


theorem discrete_increment_bounds (d : ℕ → ℝ) (a b : ℕ) (L U : ℝ)
    (hab : a ≤ b)
    (hstep : ∀ j ∈ Finset.Ico a b, L ≤ d (j + 1) - d j ∧ d (j + 1) - d j ≤ U) :
    L * ((b : ℝ) - a) ≤ d b - d a ∧ d b - d a ≤ U * ((b : ℝ) - a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hprev : ∀ j ∈ Finset.Ico a b, L ≤ d (j + 1) - d j ∧ d (j + 1) - d j ≤ U := by
      intro j hj
      exact hstep j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
        (Finset.mem_Ico.mp hj).2.trans (Nat.lt_succ_self b)⟩)
    have hlast := hstep b (Finset.mem_Ico.mpr ⟨hab, by omega⟩)
    have hprior := ih hprev
    push_cast
    constructor <;> nlinarith [hprior.1, hprior.2, hlast.1, hlast.2]



theorem sampled_increment_bounds (f f' f'' : ℝ → ℝ) (a b : ℕ) (L U : ℝ)
    (hab : a ≤ b)
    (hf : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), L ≤ f'' y ∧ f'' y ≤ U) :
    L * ((b : ℝ) - a) ≤
        (f ((b : ℝ) + 1) - f b) - (f ((a : ℝ) + 1) - f a) ∧
      (f ((b : ℝ) + 1) - f b) - (f ((a : ℝ) + 1) - f a) ≤ U * ((b : ℝ) - a) := by
  apply discrete_increment_bounds (fun n => f ((n : ℝ) + 1) - f n) a b L U hab
  intro n hn
  have hna : (a : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hnb : (n : ℝ) + 1 ≤ b := by exact_mod_cast (Finset.mem_Ico.mp hn).2
  have hsub : Icc (n : ℝ) ((n : ℝ) + 2 * 1) ⊆ Icc (a : ℝ) ((b : ℝ) + 1) := by
    intro y hy
    constructor <;> linarith [hy.1, hy.2]
  have hh := second_difference_bounds f f' f'' (n : ℝ) 1 L U (by norm_num)
    (fun y hy => hf y (hsub hy)) (fun y hy => hf' y (hsub hy))
    (fun y hy => hbound y (hsub hy))
  norm_num only [one_pow, one_mul, mul_one] at hh
  push_cast
  have heq : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  rw [heq]
  constructor <;> linarith [hh.1, hh.2]



theorem second_derivative_signed_bounds (f' f'' : ℝ → ℝ) (s : Set ℝ)
    (hs : Convex ℝ s) (L U : ℝ) (hL : 0 < L)
    (hf' : ∀ x ∈ s, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ s, L ≤ |f'' x| ∧ |f'' x| ≤ U) :
    (∀ x ∈ s, L ≤ f'' x ∧ f'' x ≤ U) ∨
      (∀ x ∈ s, -U ≤ f'' x ∧ f'' x ≤ -L) := by
  have hn : ∀ x ∈ s, f'' x ≠ 0 := by
    intro x hx heq
    have := (hbound x hx).1
    rw [heq, abs_zero] at this
    linarith
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hs
      (fun x hx => (hf' x hx).hasDerivWithinAt) hn with hneg | hpos
  · right
    intro x hx
    have hb := hbound x hx
    rw [abs_of_neg (hneg x hx)] at hb
    constructor <;> linarith [hb.1, hb.2]
  · left
    intro x hx
    simpa only [abs_of_pos (hpos x hx)] using hbound x hx



theorem sampled_increment_abs_bounds (f f' f'' : ℝ → ℝ) (a b : ℕ) (L U : ℝ)
    (hab : a ≤ b) (hL : 0 < L)
    (hf : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), L ≤ |f'' y| ∧ |f'' y| ≤ U) :
    L * ((b : ℝ) - a) ≤
        |(f ((b : ℝ) + 1) - f b) - (f ((a : ℝ) + 1) - f a)| ∧
      |(f ((b : ℝ) + 1) - f b) - (f ((a : ℝ) + 1) - f a)| ≤
        U * ((b : ℝ) - a) := by
  have hba : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast hab)
  rcases second_derivative_signed_bounds f' f'' _ (convex_Icc _ _) L U hL hf' hbound
      with hpos | hneg
  · have hb := sampled_increment_bounds f f' f'' a b L U hab hf hf' hpos
    rw [abs_of_nonneg (mul_nonneg hL.le hba |>.trans hb.1)]
    exact hb
  · have hb := sampled_increment_bounds f f' f'' a b (-U) (-L) hab hf hf' hneg
    have hn : (f ((b : ℝ) + 1) - f b) - (f ((a : ℝ) + 1) - f a) ≤ 0 := by
      exact hb.2.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) hba)
    rw [abs_of_nonpos hn]
    constructor <;> nlinarith [hb.1, hb.2]



theorem sampled_increment_strictMono_or_strictAnti (f f' f'' : ℝ → ℝ)
    (a b : ℕ) (L U : ℝ) (hL : 0 < L)
    (hf : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Icc (a : ℝ) ((b : ℝ) + 1), L ≤ |f'' y| ∧ |f'' y| ≤ U) :
    StrictMonoOn (fun n : ℕ => f ((n : ℝ) + 1) - f n) (Icc a b) ∨
      StrictAntiOn (fun n : ℕ => f ((n : ℝ) + 1) - f n) (Icc a b) := by
  have hsub : ∀ i ∈ Icc a b, ∀ j ∈ Icc a b,
      Icc (i : ℝ) ((j : ℝ) + 1) ⊆ Icc (a : ℝ) ((b : ℝ) + 1) := by
    intro i hi j hj y hy
    have hai : (a : ℝ) ≤ i := by exact_mod_cast hi.1
    have hjb : (j : ℝ) ≤ b := by exact_mod_cast hj.2
    exact ⟨hai.trans hy.1, by linarith [hy.2]⟩
  rcases second_derivative_signed_bounds f' f'' _ (convex_Icc _ _) L U hL hf' hbound
      with hpos | hneg
  · left
    intro i hi j hj hij
    have hb := sampled_increment_bounds f f' f'' i j L U hij.le
      (fun y hy => hf y (hsub i hi j hj hy))
      (fun y hy => hf' y (hsub i hi j hj hy))
      (fun y hy => hpos y (hsub i hi j hj hy))
    have hr : 0 < (j : ℝ) - i := sub_pos.mpr (by exact_mod_cast hij)
    have := mul_pos hL hr
    linarith [hb.1]
  · right
    intro i hi j hj hij
    have hb := sampled_increment_bounds f f' f'' i j (-U) (-L) hij.le
      (fun y hy => hf y (hsub i hi j hj hy))
      (fun y hy => hf' y (hsub i hi j hj hy))
      (fun y hy => hneg y (hsub i hi j hj hy))
    have hr : 0 < (j : ℝ) - i := sub_pos.mpr (by exact_mod_cast hij)
    have := mul_pos hL hr
    nlinarith [hb.2]

end Problem337

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337


def affineTailPhase (f : ℕ → ℝ) (N n : ℕ) : ℝ :=
  f 0 + ∑ j ∈ Finset.range n,
    (f (min j (N - 1) + 1) - f (min j (N - 1)))

theorem affineTailPhase_increment (f : ℕ → ℝ) (N n : ℕ) :
    affineTailPhase f N (n + 1) - affineTailPhase f N n =
      f (min n (N - 1) + 1) - f (min n (N - 1)) := by
  simp only [affineTailPhase, Finset.sum_range_succ]
  ring

theorem affineTailPhase_eq (f : ℕ → ℝ) (N : ℕ) :
    ∀ n : ℕ, n ≤ N → affineTailPhase f N n = f n := by
  intro n
  induction n with
  | zero => simp [affineTailPhase]
  | succ n ih =>
    intro hn
    have hprev := ih (by omega)
    have hmin : min n (N - 1) = n := Nat.min_eq_left (by omega)
    have hinc := affineTailPhase_increment f N n
    rw [hmin] at hinc
    linarith

theorem affineTailPhase_increment_monotone (f : ℕ → ℝ) (N : ℕ) (hN : 0 < N)
    (hmono : MonotoneOn (fun j => f (j + 1) - f j) (Set.Iio N)) :
    Monotone (fun j => affineTailPhase f N (j + 1) - affineTailPhase f N j) := by
  intro i j hij
  dsimp only
  rw [affineTailPhase_increment, affineTailPhase_increment]
  apply hmono
  · change min i (N - 1) < N
    omega
  · change min j (N - 1) < N
    omega
  · omega

theorem affineTailPhase_increment_antitone (f : ℕ → ℝ) (N : ℕ) (hN : 0 < N)
    (hmono : AntitoneOn (fun j => f (j + 1) - f j) (Set.Iio N)) :
    Antitone (fun j => affineTailPhase f N (j + 1) - affineTailPhase f N j) := by
  intro i j hij
  dsimp only
  rw [affineTailPhase_increment, affineTailPhase_increment]
  apply hmono
  · change min i (N - 1) < N
    omega
  · change min j (N - 1) < N
    omega
  · omega

theorem affineTailPhase_increment_eq (f : ℕ → ℝ) (N j : ℕ) (hj : j < N) :
    affineTailPhase f N (j + 1) - affineTailPhase f N j = f (j + 1) - f j := by
  rw [affineTailPhase_increment, Nat.min_eq_left (by omega : j ≤ N - 1)]



theorem exists_monotone_increment_extension (f : ℕ → ℝ) (N : ℕ) (hN : 0 < N)
    (hmono : MonotoneOn (fun j => f (j + 1) - f j) (Set.Iio N)) :
    ∃ g : ℕ → ℝ, (∀ j, j ≤ N → g j = f j) ∧
      Monotone (fun j => g (j + 1) - g j) ∧
      (∀ j, j < N → g (j + 1) - g j = f (j + 1) - f j) := by
  exact ⟨affineTailPhase f N, affineTailPhase_eq f N,
    affineTailPhase_increment_monotone f N hN hmono,
    affineTailPhase_increment_eq f N⟩


theorem exists_antitone_increment_extension (f : ℕ → ℝ) (N : ℕ) (hN : 0 < N)
    (hmono : AntitoneOn (fun j => f (j + 1) - f j) (Set.Iio N)) :
    ∃ g : ℕ → ℝ, (∀ j, j ≤ N → g j = f j) ∧
      Antitone (fun j => g (j + 1) - g j) ∧
      (∀ j, j < N → g (j + 1) - g j = f (j + 1) - f j) := by
  exact ⟨affineTailPhase f N, affineTailPhase_eq f N,
    affineTailPhase_increment_antitone f N hN hmono,
    affineTailPhase_increment_eq f N⟩

end Problem337

end

end OAI





namespace OAI
open scoped BigOperators

namespace Problem337.ExponentialSum


theorem discrete_second_derivative_sqrt_bound_local (f : ℕ → ℝ) (N : ℕ)
    (lam A L : ℝ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hA : 0 ≤ A)
    (hmono : MonotoneOn (fun j => f (j + 1) - f j) (Set.Iio N))
    (hsep : ∀ i < N, ∀ j < N, i ≤ j →
      lam * ((j : ℝ) - i) ≤ (f (j + 1) - f j) - (f (i + 1) - f i))
    (hrange : ∀ j < N, L ≤ f (j + 1) - f j ∧
      f (j + 1) - f j ≤ L + A * lam * N) :
    ‖∑ j ∈ Finset.range N, phase (f j)‖ ≤
      6 * A * N * Real.sqrt lam + 6 / Real.sqrt lam + 9 := by
  by_cases hN : N = 0
  · subst N
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero, Nat.cast_zero, mul_zero,
      zero_mul, zero_add]
    positivity
  obtain ⟨g, hgf, hgm, hgd⟩ := exists_monotone_increment_extension f N
    (Nat.pos_of_ne_zero hN) hmono
  have h := discrete_second_derivative_sqrt_bound g N lam A L hlam hlam1 hA (hgm.monotoneOn _)
    (by
      intro i hi j hj hij
      rw [hgd i hi, hgd j hj]
      exact hsep i hi j hj hij)
    (by
      intro j hj
      rw [hgd j hj]
      exact hrange j hj)
  have heq : (∑ j ∈ Finset.range N, phase (g j)) =
      ∑ j ∈ Finset.range N, phase (f j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hgf j (Finset.mem_range.mp hj).le]
  rwa [heq] at h



theorem translated_sampled_increment_bounds (f f' f'' : ℝ → ℝ)
    (x : ℝ) (N i j : ℕ) (L U : ℝ) (_hi : i < N) (hj : j < N) (hij : i ≤ j)
    (hf : ∀ y ∈ Set.Icc x (x + N), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc x (x + N), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Set.Icc x (x + N), L ≤ f'' y ∧ f'' y ≤ U) :
    L * ((j : ℝ) - i) ≤
        (f (((j + 1 : ℕ) : ℝ) + x) - f ((j : ℝ) + x)) -
        (f (((i + 1 : ℕ) : ℝ) + x) - f ((i : ℝ) + x)) ∧
      (f (((j + 1 : ℕ) : ℝ) + x) - f ((j : ℝ) + x)) -
        (f (((i + 1 : ℕ) : ℝ) + x) - f ((i : ℝ) + x)) ≤ U * ((j : ℝ) - i) := by
  have hsupport (y : ℝ) (hy : y ∈ Set.Icc (i : ℝ) ((j : ℝ) + 1)) :
      y + x ∈ Set.Icc x (x + N) := by
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    constructor <;> linarith [hy.1, hy.2]
  have h := sampled_increment_bounds
    (fun y => f (y + x)) (fun y => f' (y + x)) (fun y => f'' (y + x))
    i j L U hij
    (fun y hy => (hf (y + x) (hsupport y hy)).comp_add_const y x)
    (fun y hy => (hf' (y + x) (hsupport y hy)).comp_add_const y x)
    (fun y hy => hbound (y + x) (hsupport y hy))
  simpa only [Nat.cast_add, Nat.cast_one] using h



theorem second_derivative_sqrt_bound_positive (f f' f'' : ℝ → ℝ)
    (x : ℝ) (N : ℕ) (lam A : ℝ)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hA : 0 ≤ A)
    (hf : ∀ y ∈ Set.Icc x (x + N), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc x (x + N), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Set.Icc x (x + N), lam ≤ f'' y ∧ f'' y ≤ A * lam) :
    ‖∑ j ∈ Finset.range N, phase (f ((j : ℝ) + x))‖ ≤
      6 * A * N * Real.sqrt lam + 6 / Real.sqrt lam + 9 := by
  by_cases hN : N = 0
  · subst N
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero, Nat.cast_zero, mul_zero,
      zero_mul, zero_add]
    positivity
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  let g : ℕ → ℝ := fun j => f ((j : ℝ) + x)
  have hb (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N) (hij : i ≤ j) :=
    translated_sampled_increment_bounds f f' f'' x N i j lam (A * lam)
      hi hj hij hf hf' hbound
  apply discrete_second_derivative_sqrt_bound_local g N lam A (g 1 - g 0)
    hlam hlam1 hA
  · intro i hi j hj hij
    have hh := (hb i hi j hj hij).1
    have hd : (0 : ℝ) ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij)
    have hp : 0 ≤ lam * ((j : ℝ) - i) := mul_nonneg hlam.le hd
    dsimp [g]
    linarith
  · intro i hi j hj hij
    exact (hb i hi j hj hij).1
  · intro j hj
    have hh := hb 0 hNpos j hj (Nat.zero_le j)
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj.le
    have hp : 0 ≤ A * lam := mul_nonneg hA hlam.le
    have ht := mul_le_mul_of_nonneg_left hjN hp
    have hj0 := Nat.cast_nonneg (α := ℝ) j
    have hl := mul_nonneg hlam.le hj0
    dsimp [g]
    norm_num only [Nat.cast_zero, Nat.cast_one, zero_add] at hh ⊢
    constructor <;> linarith [hh.1, hh.2]



theorem second_derivative_sqrt_bound (f f' f'' : ℝ → ℝ)
    (x : ℝ) (N : ℕ) (lam A : ℝ)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hA : 0 ≤ A)
    (hf : ∀ y ∈ Set.Icc x (x + N), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc x (x + N), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Set.Icc x (x + N), lam ≤ |f'' y| ∧ |f'' y| ≤ A * lam) :
    ‖∑ j ∈ Finset.range N, phase (f ((j : ℝ) + x))‖ ≤
      6 * A * N * Real.sqrt lam + 6 / Real.sqrt lam + 9 := by
  rcases second_derivative_signed_bounds f' f'' _ (convex_Icc _ _) lam (A * lam)
      hlam hf' hbound with hpos | hneg
  · exact second_derivative_sqrt_bound_positive f f' f'' x N lam A
      hlam hlam1 hA hf hf' hpos
  · have h := second_derivative_sqrt_bound_positive
      (fun y => -f y) (fun y => -f' y) (fun y => -f'' y) x N lam A
      hlam hlam1 hA
      (fun y hy => (hf y hy).neg) (fun y hy => (hf' y hy).neg)
      (by
        intro y hy
        have hh := hneg y hy
        constructor <;> linarith [hh.1, hh.2])
    simpa only [phase_neg, ← map_sum, Complex.norm_conj] using h


theorem second_derivative_sqrt_bound_Ico (f f' f'' : ℝ → ℝ)
    (a b : ℕ) (lam A : ℝ) (hab : a ≤ b)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hA : 0 ≤ A)
    (hf : ∀ y ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Set.Icc (a : ℝ) (b : ℝ), lam ≤ |f'' y| ∧ |f'' y| ≤ A * lam) :
    ‖∑ j ∈ Finset.Ico a b, phase (f j)‖ ≤
      6 * A * (b - a : ℕ) * Real.sqrt lam + 6 / Real.sqrt lam + 9 := by
  have hend : (a : ℝ) + (b - a : ℕ) = (b : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hab)
  have h := second_derivative_sqrt_bound f f' f'' (a : ℝ) (b - a) lam A
    hlam hlam1 hA (by simpa only [hend] using hf)
    (by simpa only [hend] using hf') (by simpa only [hend] using hbound)
  rw [Finset.sum_Ico_eq_sum_range]
  simpa only [Nat.cast_add, add_comm] using h



theorem second_derivative_test (f f' f'' : ℝ → ℝ)
    (x : ℝ) (N : ℕ) (lam A : ℝ) (hlam : 0 < lam) (hA : 0 ≤ A)
    (hf : ∀ y ∈ Set.Icc x (x + N), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc x (x + N), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Set.Icc x (x + N), lam ≤ |f'' y| ∧ |f'' y| ≤ A * lam) :
    ‖∑ j ∈ Finset.range N, phase (f ((j : ℝ) + x))‖ ≤
      (6 * A + 15) * ((N : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hNs : 0 ≤ (N : ℝ) * Real.sqrt lam := mul_nonneg (Nat.cast_nonneg _) hs.le
  have hinv : 0 ≤ 1 / Real.sqrt lam := by positivity
  by_cases hl1 : lam ≤ 1
  · have h := second_derivative_sqrt_bound f f' f'' x N lam A hlam hl1 hA hf hf' hbound
    have hs1 : Real.sqrt lam ≤ 1 := by nlinarith [Real.sq_sqrt hlam.le]
    have hi1 : 1 ≤ 1 / Real.sqrt lam := (le_div_iff₀ hs).2 (by simpa using hs1)
    have ha := mul_nonneg hA hinv
    apply h.trans
    have heq : 6 * A * N * Real.sqrt lam = 6 * A * ((N : ℝ) * Real.sqrt lam) := by ring
    rw [heq]
    simp only [div_eq_mul_inv, one_mul] at hi1 ha ⊢
    nlinarith
  · have hs1 : 1 ≤ Real.sqrt lam := by nlinarith [Real.sq_sqrt hlam.le]
    have hnorm : ‖∑ j ∈ Finset.range N, phase (f ((j : ℝ) + x))‖ ≤ (N : ℝ) := by
      calc
        _ ≤ ∑ j ∈ Finset.range N, ‖phase (f ((j : ℝ) + x))‖ := norm_sum_le _ _
        _ = (N : ℝ) := by simp only [phase_norm, Finset.sum_const, Finset.card_range,
                            nsmul_eq_mul, mul_one]
    apply hnorm.trans
    have hN := mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    have ha := mul_nonneg hA (add_nonneg hNs hinv)
    nlinarith


theorem second_derivative_test_Ico (f f' f'' : ℝ → ℝ)
    (a b : ℕ) (lam A : ℝ) (hab : a ≤ b) (hlam : 0 < lam) (hA : 0 ≤ A)
    (hf : ∀ y ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Set.Icc (a : ℝ) (b : ℝ), lam ≤ |f'' y| ∧ |f'' y| ≤ A * lam) :
    ‖∑ j ∈ Finset.Ico a b, phase (f j)‖ ≤
      (6 * A + 15) * (((b - a : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  have hend : (a : ℝ) + (b - a : ℕ) = (b : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hab)
  have h := second_derivative_test f f' f'' (a : ℝ) (b - a) lam A
    hlam hA (by simpa only [hend] using hf)
    (by simpa only [hend] using hf') (by simpa only [hend] using hbound)
  rw [Finset.sum_Ico_eq_sum_range]
  simpa only [Nat.cast_add, add_comm] using h

end Problem337.ExponentialSum

end OAI






namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337


theorem reciprocal_terminal_sqrt_budget {U a lam T : ℝ} (hU : 1 ≤ U)
    (ha : 0 < a) (hT : T ≤ 3 * U)
    (hlower : a * U ^ (-(3 : ℝ) / 2) ≤ lam)
    (hupper : lam ≤ a * U ^ (-(2 : ℝ) / 5)) :
    T * Real.sqrt lam + 1 / Real.sqrt lam ≤
      3 * (a ^ ((1 : ℝ) / 2) + a ^ (-(1 : ℝ) / 2) + 1) * U ^ ((4 : ℝ) / 5) := by
  have hlam : 0 < lam := (mul_pos ha (Real.rpow_pos_of_pos (by linarith) _)).trans_le hlower
  have h := reciprocal_terminal_error_bound hU ha ha.le hlower hupper
  have hinv : lam ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt lam := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
      Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow, one_div]
  rw [← Real.sqrt_eq_rpow, hinv] at h
  have hs := mul_le_mul_of_nonneg_right hT (Real.sqrt_nonneg lam)
  have hi : 0 ≤ 1 / Real.sqrt lam := by positivity
  nlinarith



theorem reciprocal_terminal_range_bound (k : ℕ) (hk : 4 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U Z x : ℝ) (N : ℕ) (hs : List ℝ),
      2 ≤ U → hs.length + 2 = k →
      (∀ h ∈ hs, 1 ≤ h ∧ h ≤ U ^ (1 / (10 * (k : ℝ)))) →
      U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)) →
      |Z| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2) →
      U ≤ x → x + N + hs.sum ≤ 3 * U → (N : ℝ) ≤ 3 * U →
      ‖∑ j ∈ Finset.range N,
        ExponentialSum.phase (forwardDifference hs (fun y => Z / y) ((j : ℝ) + x))‖ ≤
        C * U ^ ((4 : ℝ) / 5) := by
  let a : ℝ := (k.factorial : ℝ) / (3 : ℝ) ^ (k + 1)
  let A : ℝ := (3 : ℝ) ^ (k + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨(6 * A + 15) * (3 * (a ^ ((1 : ℝ) / 2) + a ^ (-(1 : ℝ) / 2) + 1)),
    by positivity, ?_⟩
  intro U Z x N hs hU hlen hhs hlo hhi hx hend hN
  have hU0 : 0 < U := by linarith
  have hhs0 : ∀ h ∈ hs, 0 ≤ h := fun h hh => by linarith [(hhs h hh).1]
  have hhspos : ∀ h ∈ hs, 0 < h := fun h hh => by linarith [(hhs h hh).1]
  let Λ := |Z| * U ^ (-((k : ℝ) + 1)) * hs.prod
  obtain ⟨hΛlo, hΛhi⟩ := reciprocal_phase_shift_scale (by linarith : 1 < U)
    (show 1 ≤ k by omega) hlo hhi hs (by omega) hhs
  have hΛpos : 0 < Λ := (Real.rpow_pos_of_pos hU0 _).trans_le hΛlo
  let lam := a * Λ
  have hlam : 0 < lam := mul_pos ha hΛpos
  have hbounds (y : ℝ) (hy : y ∈ Set.Icc x (x + N)) :
      lam ≤ |iteratedDeriv 2 (forwardDifference hs (fun z => Z / z)) y| ∧
      |iteratedDeriv 2 (forwardDifference hs (fun z => Z / z)) y| ≤ A * lam := by
    have hb := reciprocal_second_derivative_comparison_general hs hhspos Z 3 hU0
      (hx.trans hy.1) (show y + hs.sum ≤ 3 * U by linarith [hy.2])
    dsimp only at hb
    rw [hlen] at hb
    change a * Λ ≤ _ ∧ _ ≤ (k.factorial : ℝ) * Λ at hb
    have heq : A * lam = (k.factorial : ℝ) * Λ := by
      dsimp [A, lam, a]
      field_simp
    rwa [heq]
  have hh := ExponentialSum.second_derivative_test
    (forwardDifference hs (fun y => Z / y))
    (iteratedDeriv 1 (forwardDifference hs (fun y => Z / y)))
    (iteratedDeriv 2 (forwardDifference hs (fun y => Z / y)))
    x N lam A hlam hA.le
    (fun y hy => (reciprocal_forwardDifference_second_derivative_data hs hhs0 Z
      (hU0.trans_le (hx.trans hy.1))).1)
    (fun y hy => (reciprocal_forwardDifference_second_derivative_data hs hhs0 Z
      (hU0.trans_le (hx.trans hy.1))).2)
    hbounds
  have hb := reciprocal_terminal_sqrt_budget (by linarith : 1 ≤ U) ha hN
    (mul_le_mul_of_nonneg_left hΛlo ha.le)
    (mul_le_mul_of_nonneg_left hΛhi ha.le)
  exact hh.trans (by
    calc
      (6 * A + 15) * ((N : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) ≤
          (6 * A + 15) * (3 * (a ^ ((1 : ℝ) / 2) + a ^ (-(1 : ℝ) / 2) + 1) * U ^ ((4 : ℝ) / 5)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring)



theorem reciprocal_terminal_interval_bound (k : ℕ) (hk : 4 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U Z : ℝ) (L R : ℤ) (hs : List ℤ),
      2 ≤ U → hs.length = k - 2 →
      (∀ h ∈ hs, 0 < h ∧ h < (Nat.floor (U ^ (1 / (10 * (k : ℝ)))) : ℤ)) →
      U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)) →
      |Z| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2) →
      U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
      ‖∑ n ∈ Finset.Icc L (R - hs.sum),
        differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ)))
          (fun y => Z / y) n)‖ ≤ C * U ^ ((4 : ℝ) / 5) := by
  obtain ⟨C, hC, hbound⟩ := reciprocal_terminal_range_bound k hk
  refine ⟨C, hC, ?_⟩
  intro U Z L R hs hU hlen hhs hlo hhi hL hR
  have hU0 : 0 < U := by linarith
  have hsum : 0 ≤ hs.sum := List.sum_nonneg (fun h hh => (hhs h hh).1.le)
  by_cases hempty : R - hs.sum < L
  · rw [Finset.Icc_eq_empty (not_le_of_gt hempty), Finset.sum_empty, norm_zero]
    positivity
  have hne : L ≤ R - hs.sum := by omega
  let N := (R - hs.sum + 1 - L).toNat
  have hNi : (N : ℤ) = R - hs.sum + 1 - L := Int.toNat_of_nonneg (by omega)
  have hNr := congrArg (fun n : ℤ => (n : ℝ)) hNi
  push_cast at hNr
  have hsumR : ((hs.map (fun h : ℤ => (h : ℝ))).sum) = (hs.sum : ℝ) := by
    simp
  have hspos : (0 : ℝ) ≤ (hs.sum : ℝ) := by exact_mod_cast hsum
  have hh := hbound U Z L N (hs.map (fun h : ℤ => (h : ℝ))) hU
    (by simp only [List.length_map, hlen]; omega)
    (by
      intro h hh
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hh
      constructor
      · exact_mod_cast (show (1 : ℤ) ≤ j by have := (hhs j hj).1; omega)
      · have hh : (j : ℝ) < (Nat.floor (U ^ (1 / (10 * (k : ℝ)))) : ℝ) := by
          exact_mod_cast (hhs j hj).2
        exact hh.le.trans (Nat.floor_le (Real.rpow_nonneg hU0.le _)))
    hlo hhi hL
    (by rw [hsumR]; linarith)
    (by linarith)
  have heq : (∑ n ∈ Finset.Icc L (R - hs.sum),
        differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ)))
          (fun y => Z / y) n)) =
      ∑ j ∈ Finset.range N,
        ExponentialSum.phase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ)))
          (fun y => Z / y) ((j : ℝ) + L)) := by
    rw [Int.Icc_eq_finset_map, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply,
      addLeftEmbedding_apply, Int.cast_add, Int.cast_natCast]
    rw [add_comm]
    rfl
  rwa [heq]


theorem reciprocal_terminal_bound_eventually (k : ℕ) (hk : 4 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ U : ℝ in Filter.atTop, ∀ Z : ℝ,
      U ^ (-(3 : ℝ) / 2) ≤ |Z| * U ^ (-((k : ℝ) + 1)) →
      |Z| * U ^ (-((k : ℝ) + 1)) ≤ U ^ (-(1 : ℝ) / 2) →
      ∀ L R : ℤ, U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
      ∀ hs : List ℤ, hs.length = k - 2 →
      (∀ h ∈ hs, 0 < h ∧ h < (Nat.floor (U ^ (1 / (10 * (k : ℝ)))) : ℤ)) →
      ‖∑ n ∈ Finset.Icc L (R - hs.sum),
        differencingPhase (forwardDifference (hs.map (fun h : ℤ => (h : ℝ)))
          (fun y => Z / y) n)‖ ≤ C * U ^ ((4 : ℝ) / 5) := by
  obtain ⟨C, hC, hbound⟩ := reciprocal_terminal_interval_bound k hk
  refine ⟨C, hC, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with U hU
  intro Z hlo hhi L R hL hR hs hlen hhs
  exact hbound U Z L R hs hU hlen hhs hlo hhi hL hR

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators Topology
open Filter
namespace Problem337



theorem reciprocal_phase_local_power_saving (B : ℝ) (hB : 4 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∀ᶠ U : ℝ in atTop, ∀ (Z : ℝ) (L R : ℤ),
        U ^ (4 : ℕ) ≤ |Z| → |Z| ≤ U ^ B →
        U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
        ‖∑ n ∈ Finset.Icc L R, differencingPhase (Z / (n : ℝ))‖ ≤
          A * U ^ (1 - δ) := by
  exact reciprocal_phase_uniform_of_terminal reciprocal_terminal_bound_eventually B hB

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337


theorem sum_dyadic_shells {E : Type*} [AddCommMonoid E] (f : ℕ → E) (J : ℕ) :
    (∑ n ∈ Finset.Ico 1 (2 ^ J), f n) =
      ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (Finset.sum_Ico_consecutive f (m := 1) (n := 2 ^ J) (k := 2 ^ (J + 1))
      (Nat.succ_le_iff.mpr (by positivity : 0 < (2 : ℕ) ^ J))
      (Nat.pow_le_pow_right (by decide) (by omega))).symm


theorem norm_sum_dyadic_shells_le {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) (J : ℕ) (C : ℝ)
    (hlocal : ∀ j < J,
      ‖∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n‖ ≤ C * (2 : ℝ) ^ j) :
    ‖∑ n ∈ Finset.Ico 1 (2 ^ J), f n‖ ≤ C * ((2 : ℝ) ^ J - 1) := by
  rw [sum_dyadic_shells]
  calc
    ‖∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n‖
        ≤ ∑ j ∈ Finset.range J, ‖∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range J, C * (2 : ℝ) ^ j :=
      Finset.sum_le_sum (fun j hj => hlocal j (Finset.mem_range.mp hj))
    _ = C * ((2 : ℝ) ^ J - 1) := by
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      norm_num



theorem norm_sum_interval_le_of_dyadic {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) (Y X : ℕ) (hY : 1 ≤ Y) (C : ℝ) (hC : 0 ≤ C)
    (hlocal : ∀ j : ℕ,
      ‖∑ n ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1)) ∩ Finset.Icc Y X), f n‖
        ≤ C * (2 : ℝ) ^ j) :
    ‖∑ n ∈ Finset.Icc Y X, f n‖ ≤ 2 * C * X := by
  classical
  by_cases hX : X = 0
  · subst X
    have hempty : Finset.Icc Y 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simp [hempty]
  let J := Nat.log 2 X + 1
  let g : ℕ → E := fun n => if n ∈ Finset.Icc Y X then f n else 0
  have htop : X < 2 ^ J := Nat.lt_pow_succ_log_self (by decide) X
  have hsub : Finset.Icc Y X ⊆ Finset.Ico 1 (2 ^ J) := by
    intro n hn
    obtain ⟨hYn, hnX⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hsum : (∑ n ∈ Finset.Icc Y X, f n) = ∑ n ∈ Finset.Ico 1 (2 ^ J), g n := by
    calc
      (∑ n ∈ Finset.Icc Y X, f n) = ∑ n ∈ Finset.Icc Y X, g n := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [g, ite_eq_left hn]
      _ = ∑ n ∈ Finset.Ico 1 (2 ^ J), g n :=
        Finset.sum_subset hsub (fun n _ hn => by simp only [g, ite_eq_right hn])
  rw [hsum]
  have hblock (j : ℕ) :
      (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), g n) =
        ∑ n ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1)) ∩ Finset.Icc Y X), f n := by
    simp only [g, ← Finset.sum_filter]
    congr 1
  have hbound := norm_sum_dyadic_shells_le g J C (fun j _ => by
    rw [hblock]
    exact hlocal j)
  have hpow : (2 : ℝ) ^ J ≤ 2 * (X : ℝ) := by
    have hh := Nat.pow_log_le_self 2 hX
    have hn : 2 ^ J ≤ 2 * X := by
      dsimp [J]
      rw [pow_succ]
      omega
    exact_mod_cast hn
  apply hbound.trans
  nlinarith



theorem norm_sum_interval_le_of_local_intervals {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) (Y X : ℕ) (hY : 1 ≤ Y) (C : ℝ) (hC : 0 ≤ C)
    (hlocal : ∀ U : ℕ, 0 < U → Y ≤ 2 * U → U ≤ X →
      ‖∑ n ∈ (Finset.Ico U (2 * U) ∩ Finset.Icc Y X), f n‖ ≤ C * U) :
    ‖∑ n ∈ Finset.Icc Y X, f n‖ ≤ 2 * C * X := by
  apply norm_sum_interval_le_of_dyadic f Y X hY C hC
  intro j
  by_cases hempty : Finset.Ico (2 ^ j) (2 ^ (j + 1)) ∩ Finset.Icc Y X = ∅
  · rw [hempty]
    simp only [Finset.sum_empty, norm_zero]
    positivity
  · obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨hd, hi⟩ := Finset.mem_inter.mp hn
    obtain ⟨hUn, hnU⟩ := Finset.mem_Ico.mp hd
    obtain ⟨hYn, hnX⟩ := Finset.mem_Icc.mp hi
    have hYbound : Y ≤ 2 * 2 ^ j := by
      rw [pow_succ] at hnU
      omega
    have hupper : 2 ^ j ≤ X := hUn.trans hnX
    have hh := hlocal (2 ^ j) (by positivity) hYbound hupper
    simpa [pow_succ, Nat.mul_comm] using hh

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337



theorem deterministic_phase_window (S m D X U Z : ℝ)
    (hS : 0 ≤ S) (hSlarge : 10 * Real.log 2 ≤ S)
    (hm : m ≤ S) (hD : 255 ≤ D)
    (hXlower : Real.exp S ≤ X) (hXupper : X ≤ Real.exp (D * S / 4))
    (hUlower : Real.exp (-m / 10000) * X / 2 ≤ U) (hUupper : U ≤ X)
    (hZlower : Real.exp (D * S) ≤ |Z|)
    (hZupper : |Z| ≤ Real.exp ((2 * D + 102) * S)) :
    Real.exp (4 * S / 5) ≤ U ∧ U ^ 4 ≤ |Z| ∧ |Z| ≤ U ^ (3 * D) := by
  have hUexp : Real.exp (4 * S / 5) ≤ U := by
    calc
      Real.exp (4 * S / 5) ≤ Real.exp (S - m / 10000 - Real.log 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      _ = Real.exp (-m / 10000) * Real.exp S / 2 := by
        rw [Real.exp_sub, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          show -m / 10000 = -(m / 10000) by ring, Real.exp_neg]
        ring
      _ ≤ Real.exp (-m / 10000) * X / 2 := by
        gcongr
      _ ≤ U := hUlower
  have hUpos : 0 < U := (Real.exp_pos _).trans_le hUexp
  have hlogU : 4 * S / 5 ≤ Real.log U := by
    calc
      4 * S / 5 = Real.log (Real.exp (4 * S / 5)) := (Real.log_exp _).symm
      _ ≤ Real.log U := Real.log_le_log (Real.exp_pos _) hUexp
  refine ⟨hUexp, ?_, ?_⟩
  · calc
      U ^ 4 ≤ (Real.exp (D * S / 4)) ^ 4 := by
        gcongr
        exact hUupper.trans hXupper
      _ = Real.exp (D * S) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ |Z| := hZlower
  · apply hZupper.trans
    rw [Real.rpow_def_of_pos hUpos]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlogU (show 0 ≤ 3 * D by linarith),
      mul_nonneg (show 0 ≤ D - 255 by linarith) hS]



theorem power_saving_le_exponential (S U A δ : ℝ)
    (hU : Real.exp (4 * S / 5) ≤ U) (hA : 0 ≤ A) (hδ : 0 ≤ δ) :
    A * U ^ (1 - δ) ≤ A * U * Real.exp (-(4 * δ * S / 5)) := by
  have hUpos : 0 < U := (Real.exp_pos _).trans_le hU
  have hlogU : 4 * S / 5 ≤ Real.log U := by
    calc
      4 * S / 5 = Real.log (Real.exp (4 * S / 5)) := (Real.log_exp _).symm
      _ ≤ Real.log U := Real.log_le_log (Real.exp_pos _) hU
  have hdecay : U ^ (-δ) ≤ Real.exp (-(4 * δ * S / 5)) := by
    rw [Real.rpow_def_of_pos hUpos]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hlogU hδ]
  calc
    A * U ^ (1 - δ) = A * U * U ^ (-δ) := by
      rw [sub_eq_add_neg, Real.rpow_add hUpos, Real.rpow_one]
      ring
    _ ≤ A * U * Real.exp (-(4 * δ * S / 5)) :=
      mul_le_mul_of_nonneg_left hdecay (mul_nonneg hA hUpos.le)



theorem deterministic_frequency_bounds (S m D C l : ℝ) (t t' : ℕ)
    (hS : 0 ≤ S) (hm : m ≤ S) (hlower : 1 ≤ l)
    (hlupper : l ≤ Real.exp (m / 2500))
    (hClower : Real.exp (D * S) ≤ C) (hCupper : C ≤ Real.exp (2 * D * S))
    (ht : (t : ℝ) ≤ Real.exp (101 * S))
    (ht' : (t' : ℝ) ≤ Real.exp (101 * S)) (hne : t ≠ t') :
    Real.exp (D * S) ≤ |l * C * ((t : ℝ) - t')| ∧
      |l * C * ((t : ℝ) - t')| ≤ Real.exp ((2 * D + 102) * S) := by
  have hCpos : 0 < C := (Real.exp_pos _).trans_le hClower
  have hlpos : 0 < l := by linarith
  have hdiff : (1 : ℝ) ≤ |(t : ℝ) - t'| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hh : (t : ℝ) + 1 ≤ t' := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith : (t : ℝ) - t' ≤ 0)]
      linarith
    · have hh : (t' : ℝ) + 1 ≤ t := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith : 0 ≤ (t : ℝ) - t')]
      linarith
  have hdiffupper : |(t : ℝ) - t'| ≤ Real.exp (101 * S) := by
    apply abs_le.mpr
    constructor <;> linarith [show (0 : ℝ) ≤ t by positivity,
      show (0 : ℝ) ≤ t' by positivity]
  have hlupper' : l ≤ Real.exp S := hlupper.trans (Real.exp_le_exp.mpr (by linarith))
  rw [abs_mul, abs_of_pos (mul_pos hlpos hCpos)]
  constructor
  · calc
      Real.exp (D * S) ≤ C := hClower
      _ = 1 * C * 1 := by ring
      _ ≤ l * C * |(t : ℝ) - t'| := by gcongr
  · calc
      l * C * |(t : ℝ) - t'| ≤
          Real.exp S * Real.exp (2 * D * S) * Real.exp (101 * S) := by gcongr
      _ = Real.exp ((2 * D + 102) * S) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring


theorem deterministic_phase_sum_bound {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) (Y X : ℕ) (S A δ : ℝ) (hY : 1 ≤ Y)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hYlarge : Real.exp (4 * S / 5) ≤ (Y : ℝ) / 2)
    (hlocal : ∀ U : ℕ, 0 < U → Y ≤ 2 * U → U ≤ X →
      ‖∑ n ∈ (Finset.Ico U (2 * U) ∩ Finset.Icc Y X), f n‖ ≤
        A * (U : ℝ) ^ (1 - δ)) :
    ‖∑ n ∈ Finset.Icc Y X, f n‖ ≤
      2 * A * (X : ℝ) * Real.exp (-(4 * δ * S / 5)) := by
  have hh := norm_sum_interval_le_of_local_intervals f Y X hY
    (A * Real.exp (-(4 * δ * S / 5))) (by positivity) (fun U hU hYU hUX => by
      have hYUr : (Y : ℝ) ≤ 2 * U := by exact_mod_cast hYU
      have hUexp : Real.exp (4 * S / 5) ≤ (U : ℝ) :=
        hYlarge.trans (by linarith)
      apply (hlocal U hU hYU hUX).trans
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        (power_saving_le_exponential S U A δ hUexp hA hδ))
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hh

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
open Filter
namespace Problem337


lemma sum_nat_interval_eq_int (f : ℤ → ℂ) (L R : ℕ) :
    (∑ n ∈ Finset.Icc L R, f n) = ∑ n ∈ Finset.Icc (L : ℤ) (R : ℤ), f n := by
  apply Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ))
  · intro n hn
    obtain ⟨hL, hR⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hL, by exact_mod_cast hR⟩
  · intro n hn m hm h
    exact_mod_cast h
  · intro n hn
    obtain ⟨hL, hR⟩ := Finset.mem_Icc.mp hn
    have hn0 : 0 ≤ n := (Int.natCast_nonneg L).trans hL
    refine ⟨n.toNat, ?_, Int.toNat_of_nonneg hn0⟩
    apply Finset.mem_Icc.mpr
    constructor <;> omega
  · intro n hn
    rfl


lemma reciprocal_sum_dyadic_piece (A δ U Z : ℝ) (u L R : ℕ)
    (hu : 0 < u) (hU : U = (u : ℝ))
    (hlocal : ∀ L R : ℤ, U ≤ (L : ℝ) → (R : ℝ) ≤ 2 * U →
      ‖∑ n ∈ Finset.Icc L R, differencingPhase (Z / (n : ℝ))‖ ≤ A * U ^ (1 - δ)) :
    ‖∑ n ∈ (Finset.Ico u (2 * u) ∩ Finset.Icc L R),
      differencingPhase (Z / (n : ℝ))‖ ≤ A * U ^ (1 - δ) := by
  have heq : Finset.Ico u (2 * u) ∩ Finset.Icc L R =
      Finset.Icc (max u L) (min (2 * u - 1) R) := by
    ext n
    simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [heq]
  have hs := sum_nat_interval_eq_int
    (fun n => differencingPhase (Z / (n : ℝ))) (max u L) (min (2 * u - 1) R)
  simp only [Int.cast_natCast] at hs
  rw [hs]
  apply hlocal
  · subst U
    exact_mod_cast (le_max_left u L)
  · subst U
    have hh : min (2 * u - 1) R ≤ 2 * u := (min_le_left _ _).trans (Nat.sub_le _ _)
    exact_mod_cast hh




theorem deterministic_reciprocal_sum_bound (D : ℝ) (hD : 255 ≤ D) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ∀ᶠ S : ℝ in atTop, ∀ (m X Z : ℝ) (L R : ℕ),
        m ≤ S → Real.exp S ≤ X → X ≤ Real.exp (D * S / 4) →
        Real.exp (-m / 10000) * X ≤ (L : ℝ) → (R : ℝ) ≤ X →
        Real.exp (D * S) ≤ |Z| → |Z| ≤ Real.exp ((2 * D + 102) * S) →
        ‖∑ n ∈ Finset.Icc L R, differencingPhase (Z / (n : ℝ))‖ ≤
          A * X * Real.exp (-c * S) := by
  obtain ⟨A, δ, hA, hδ, hlocal⟩ := reciprocal_phase_local_power_saving (3 * D) (by linarith)
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp hlocal
  refine ⟨2 * A, 4 * δ / 5, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (10 * Real.log 2), eventually_ge_atTop (5 * U₀ / 4)] with S hS hSlarge hSU
  intro m X Z L R hm hXlo hXhi hL hR hZlo hZhi
  have hX : 0 < X := (Real.exp_pos S).trans_le hXlo
  have hUlarge : U₀ ≤ Real.exp (4 * S / 5) := by
    have he := Real.add_one_le_exp (4 * S / 5)
    linarith
  by_cases hempty : R < L
  · rw [Finset.Icc_eq_empty_of_lt hempty, Finset.sum_empty, norm_zero]
    positivity
  have hLR : L ≤ R := by omega
  have hLpos : 1 ≤ L := by
    have hh : (0 : ℝ) < L := (mul_pos (Real.exp_pos _) hX).trans_le hL
    exact_mod_cast (show 0 < L by exact_mod_cast hh)
  have hLupper : (L : ℝ) ≤ X := (Nat.cast_le.mpr hLR).trans hR
  have hhalf : Real.exp (4 * S / 5) ≤ (L : ℝ) / 2 :=
    (deterministic_phase_window S m D X ((L : ℝ) / 2) Z hS hSlarge hm hD
      hXlo hXhi (by linarith) (by linarith) hZlo hZhi).1
  have hsum := deterministic_phase_sum_bound (fun n => differencingPhase (Z / (n : ℝ)))
    L R S A δ hLpos hA.le hδ.le hhalf (by
      intro u hu hLu huR
      have hLu' : (L : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hLu
      have huX : (u : ℝ) ≤ X := (Nat.cast_le.mpr huR).trans hR
      obtain ⟨huexp, huZlo, huZhi⟩ := deterministic_phase_window S m D X u Z
        hS hSlarge hm hD hXlo hXhi (by linarith) huX hZlo hZhi
      apply reciprocal_sum_dyadic_piece A δ (u : ℝ) Z u L R hu rfl
      intro L' R'
      exact hU₀ u (hUlarge.trans huexp) Z L' R' huZlo huZhi)
  calc
    _ ≤ 2 * A * (R : ℝ) * Real.exp (-(4 * δ * S / 5)) := hsum
    _ ≤ (2 * A) * X * Real.exp (-(4 * δ / 5) * S) := by
      rw [show -(4 * δ / 5) * S = -(4 * δ * S / 5) by ring]
      gcongr

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
open Filter ComplexConjugate
namespace Problem337



theorem finite_second_moment_cutoff {α β : Type*}
    (U : Finset α) (T : Finset β) (z : α → β → ℂ) (X E : ℝ)
    (hT : T.Nonempty) (hX : 0 ≤ X) (hE : 0 ≤ E) (hU : (U.card : ℝ) ≤ X)
    (hunit : ∀ u ∈ U, ∀ t ∈ T, ‖z u t‖ = 1)
    (hcorr : ∀ t ∈ T, ∀ s ∈ T, t ≠ s →
      ‖∑ u ∈ U, z u t * conj (z u s)‖ ≤ X * E) :
    (∑ u ∈ U, ‖(∑ t ∈ T, z u t) / (T.card : ℂ)‖ ^ 2) ≤
      X * (1 / (T.card : ℝ) + E) := by
  have ht : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hraw := finite_complex_second_moment_bound U T z (X * E) hunit hcorr
  have hweak : (∑ u ∈ U, ‖∑ t ∈ T, z u t‖ ^ 2) ≤
      X * T.card + (T.card : ℝ) ^ 2 * (X * E) := by
    apply hraw.trans
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right hU ht.le
    · apply mul_le_mul_of_nonneg_right _ (mul_nonneg hX hE)
      nlinarith
  simp only [norm_div, Complex.norm_natCast, div_pow]
  rw [← Finset.sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
  have heq : X * (1 / (T.card : ℝ) + E) * (T.card : ℝ) ^ 2 =
      X * T.card + (T.card : ℝ) ^ 2 * (X * E) := by
    field_simp
  rw [heq]
  exact hweak




theorem deterministic_mean_two_errors (D : ℝ) (hD : 255 ≤ D) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ∀ᶠ S : ℝ in atTop, ∀ (m X C ell : ℝ),
        m ≤ S → Real.exp S ≤ X → X ≤ Real.exp (D * S / 4) →
        Real.exp (D * S) ≤ C → C ≤ Real.exp (2 * D * S) →
        1 ≤ ell → ell ≤ Real.exp (m / 2500) →
        ∀ {β : Type*} (T : Finset β) (t : β → ℕ),
          Set.InjOn t (T : Set β) →
          Real.exp (Real.log 2 * m) ≤ (T.card : ℝ) →
          (∀ i ∈ T, (t i : ℝ) ≤ Real.exp (101 * S)) →
          (∑ u ∈ Finset.Icc (⌊Real.exp (-m / 10000) * X⌋₊ + 1) ⌊X⌋₊,
            ‖(∑ i ∈ T, differencingPhase (ell * C * (t i : ℝ) / (u : ℝ))) /
              (T.card : ℂ)‖ ^ 2) ≤
            X * (Real.exp (-Real.log 2 * m) + A * Real.exp (-c * S)) := by
  obtain ⟨A, c, hA, hc, hglobal⟩ := deterministic_reciprocal_sum_bound D hD
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hglobal, eventually_ge_atTop (0 : ℝ)] with S hglobal hS
  intro m X C ell hm hXlo hXhi hClo hChi hell hellhi β T t ht hcard hsize
  have hX : 0 < X := (Real.exp_pos S).trans_le hXlo
  have hTpos : (0 : ℝ) < T.card := (Real.exp_pos _).trans_le hcard
  have hT : T.Nonempty := Finset.card_pos.mp (by exact_mod_cast hTpos)
  let U := Finset.Icc (⌊Real.exp (-m / 10000) * X⌋₊ + 1) ⌊X⌋₊
  let z : ℕ → β → ℂ := fun u i => differencingPhase (ell * C * (t i : ℝ) / (u : ℝ))
  have hUcard : (U.card : ℝ) ≤ X := by
    have hh : U.card ≤ ⌊X⌋₊ := by
      dsimp [U]
      rw [Nat.card_Icc]
      omega
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le hX.le)
  have hbound := finite_second_moment_cutoff U T z X (A * Real.exp (-c * S))
    hT hX.le (by positivity) hUcard (by intros; exact differencingPhase_norm _)
    (by
      intro i hi j hj hij
      have hne : t i ≠ t j := fun heq => hij (ht hi hj heq)
      obtain ⟨hZlo, hZhi⟩ := deterministic_frequency_bounds S m D C ell (t i) (t j)
        hS hm hell hellhi hClo hChi (hsize i hi) (hsize j hj) hne
      have hsum := hglobal m X (ell * C * ((t i : ℝ) - t j))
        (⌊Real.exp (-m / 10000) * X⌋₊ + 1) ⌊X⌋₊ hm hXlo hXhi
        (by
          simpa only [Nat.cast_add, Nat.cast_one] using
            (Nat.lt_floor_add_one (Real.exp (-m / 10000) * X)).le) (Nat.floor_le hX.le) hZlo hZhi
      have heq : (∑ u ∈ U, z u i * conj (z u j)) =
          ∑ u ∈ U, differencingPhase (ell * C * ((t i : ℝ) - t j) / (u : ℝ)) := by
        apply Finset.sum_congr rfl
        intro u hu
        dsimp [z]
        rw [← differencingPhase_sub]
        congr 1
        ring
      rw [heq]
      simpa only [U, mul_assoc, mul_comm, mul_left_comm] using hsum)
  have hinv : 1 / (T.card : ℝ) ≤ Real.exp (-Real.log 2 * m) := by
    calc
      1 / (T.card : ℝ) ≤ 1 / Real.exp (Real.log 2 * m) :=
        one_div_le_one_div_of_le (Real.exp_pos _) hcard
      _ = Real.exp (-Real.log 2 * m) := by rw [one_div, ← Real.exp_neg]; congr 1; ring
  apply hbound.trans
  exact mul_le_mul_of_nonneg_left (add_le_add hinv le_rfl) hX.le

end Problem337

end

end OAI



namespace OAI
noncomputable section
open Filter

namespace Problem337.ResidueLevels



theorem eventually_exp_absorb_real_scale {a b c C : ℝ}
    (hab : a < b) (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ m : ℝ,
      S / (2 * Real.log S) ≤ m → m ≤ S / Real.log S →
      Real.exp (-b * m) + C * Real.exp (-c * S) ≤ Real.exp (-a * m) := by
  have ht : Tendsto (fun S : ℝ => S / (2 * Real.log S)) atTop atTop := by
    convert tendsto_div_log.atTop_div_const (by norm_num : (0 : ℝ) < 2) using 1
    funext S
    ring
  have ht₁ : Tendsto
      (fun S : ℝ => Real.exp (-((b - a) * (S / (2 * Real.log S)))))
      atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (ht.const_mul_atTop (sub_pos.mpr hab))
  have ht₂ : Tendsto
      (fun S : ℝ => C * Real.exp (-(S / (2 * Real.log S))))
      atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul C
  have hsmall : ∀ᶠ S : ℝ in atTop,
      Real.exp (-((b - a) * (S / (2 * Real.log S)))) +
        C * Real.exp (-(S / (2 * Real.log S))) ≤ 1 := by
    apply Tendsto.eventually_le_const (by norm_num : (0 : ℝ) < 1)
    simpa using ht₁.add ht₂
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop ((a + 1) / c))] with S hs hS hlog
  intro m hmlo hmhi
  have hSp : 0 < S := by linarith
  have hlogp : 0 < Real.log S := Real.log_pos hS
  have hmp : 0 < m := (div_pos hSp (by positivity)).trans_le hmlo
  have hlogm : Real.log S * m ≤ S := by
    have hh := (le_div_iff₀ hlogp).1 hmhi
    nlinarith
  have hcm : (a + 1) * m ≤ c * S := by
    have hh := (div_le_iff₀ hc).1 hlog
    nlinarith [mul_le_mul_of_nonneg_right hh hmp.le,
      mul_le_mul_of_nonneg_left hlogm hc.le]
  have hsmallm : Real.exp (-((b - a) * m)) + C * Real.exp (-m) ≤ 1 := by
    apply le_trans _ hs
    apply add_le_add
    · apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hmlo (sub_pos.mpr hab).le]
    · apply mul_le_mul_of_nonneg_left _ hC
      exact Real.exp_le_exp.mpr (neg_le_neg hmlo)
  have hexp : Real.exp (-c * S) ≤ Real.exp (-(a + 1) * m) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc
    Real.exp (-b * m) + C * Real.exp (-c * S) ≤
        Real.exp (-b * m) + C * Real.exp (-(a + 1) * m) := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hexp hC)
    _ = Real.exp (-a * m) *
        (Real.exp (-((b - a) * m)) + C * Real.exp (-m)) := by
      rw [mul_add, ← Real.exp_add]
      have heq : -a * m + -((b - a) * m) = -b * m := by ring
      rw [heq]
      congr 1
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-a * m) := by
      simpa using mul_le_mul_of_nonneg_left hsmallm (Real.exp_pos _).le




theorem eventually_deterministic_mean_real_scale {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ S : ℝ in atTop, ∀ m N X : ℝ,
      S / (2 * Real.log S) ≤ m → m ≤ S / Real.log S →
      Real.exp (m * Real.log 2) ≤ N → 0 ≤ X →
      X / N + 2 * A * X * Real.exp (-(4 * δ * S / 5)) ≤
        X * Real.exp (-m / 100) := by
  have hlog : (1 / 100 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  filter_upwards [eventually_exp_absorb_real_scale
    (a := 1 / 100) (b := Real.log 2) (c := 4 * δ / 5) (C := 2 * A)
    hlog (by positivity) (by positivity)] with S hS
  intro m N X hmlo hmhi hN hX
  have hdiag : X / N ≤ X * Real.exp (-Real.log 2 * m) := by
    calc
      X / N ≤ X / Real.exp (m * Real.log 2) :=
        div_le_div_of_nonneg_left hX (Real.exp_pos _) hN
      _ = X * Real.exp (-Real.log 2 * m) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
        congr 2
        ring
  have hbound := mul_le_mul_of_nonneg_left (hS m hmlo hmhi) hX
  calc
    X / N + 2 * A * X * Real.exp (-(4 * δ * S / 5)) ≤
        X * Real.exp (-Real.log 2 * m) +
          2 * A * X * Real.exp (-(4 * δ * S / 5)) := add_le_add hdiag (le_refl _)
    _ ≤ X * Real.exp (-m / 100) := by
      have he : -(4 * δ * S / 5) = -(4 * δ / 5) * S := by ring
      have hf : -m / 100 = -(1 / 100 : ℝ) * m := by ring
      rw [he, hf]
      nlinarith

end Problem337.ResidueLevels

end

end OAI



namespace OAI
open scoped BigOperators

namespace Problem337.GeometricKernel


theorem norm_geometric_sum_le (h : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    ‖∑ j ∈ Finset.range h, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq hz1, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z ^ h - 1‖ ≤ ‖z ^ h‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by
      simp only [norm_pow, norm_one]
      exact add_le_add_left (pow_le_one₀ (norm_nonneg z) hz) 1
    _ = 2 := by norm_num


noncomputable def kernel (h : ℕ) (z : ℂ) : ℝ :=
  ‖∑ j ∈ Finset.range h, z ^ j‖ ^ 2 / (h : ℝ)

theorem kernel_nonneg (h : ℕ) (z : ℂ) : 0 ≤ kernel h z := by
  unfold kernel
  positivity

theorem kernel_le_degree (h : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    kernel h z ≤ h := by
  by_cases hh : h = 0
  · subst h
    simp [kernel]
  have hhR : (0 : ℝ) < h := by exact_mod_cast (Nat.pos_of_ne_zero hh)
  have hsum : ‖∑ j ∈ Finset.range h, z ^ j‖ ≤ (h : ℝ) := by
    calc
      ‖∑ j ∈ Finset.range h, z ^ j‖ ≤ ∑ j ∈ Finset.range h, ‖z ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range h, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg z) hz
      _ = h := by simp
  unfold kernel
  apply (div_le_iff₀ hhR).mpr
  nlinarith [norm_nonneg (∑ j ∈ Finset.range h, z ^ j)]


theorem kernel_le_four_div (h : ℕ) (hh : 0 < h) (z : ℂ)
    (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    kernel h z ≤ 4 / ((h : ℝ) * ‖z - 1‖ ^ 2) := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hsum := norm_geometric_sum_le h z hz hz1
  have hsquare : ‖∑ j ∈ Finset.range h, z ^ j‖ ^ 2 ≤ (2 / ‖z - 1‖) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hsum 2
  unfold kernel
  calc
    ‖∑ j ∈ Finset.range h, z ^ j‖ ^ 2 / (h : ℝ) ≤
        (2 / ‖z - 1‖) ^ 2 / (h : ℝ) :=
      div_le_div_of_nonneg_right hsquare hhR.le
    _ = 4 / ((h : ℝ) * ‖z - 1‖ ^ 2) := by ring

theorem cyclic_geometric_sum_eq {q : ℕ} [NeZero q] (h : ℕ) (x : ZMod q) :
    (∑ j ∈ Finset.range h, ZMod.stdAddChar ((j : ZMod q) * x)) =
      ∑ j ∈ Finset.range h, (ZMod.stdAddChar x) ^ j := by
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [nsmul_eq_mul] using ZMod.stdAddChar.map_nsmul_eq_pow j x

theorem norm_cyclic_geometric_sum_le {q : ℕ} [NeZero q]
    (h : ℕ) (x : ZMod q) (hx : x ≠ 0) :
    ‖∑ j ∈ Finset.range h, ZMod.stdAddChar ((j : ZMod q) * x)‖ ≤
      2 / ‖ZMod.stdAddChar x - 1‖ := by
  rw [cyclic_geometric_sum_eq]
  apply norm_geometric_sum_le
  · simp [ZMod.stdAddChar_apply]
  · intro h
    apply hx
    apply ZMod.injective_stdAddChar
    simpa using h

end Problem337.GeometricKernel

end OAI



namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.CyclicSmoothing



def window {G : Type*} [AddGroup G] (K : G → ℝ) (J : Finset G) (x : G) : ℝ :=
  ∑ y ∈ J, K (x - y)

lemma window_nonneg {G : Type*} [AddGroup G] (K : G → ℝ) (J : Finset G)
    (hK : ∀ x, 0 ≤ K x) (x : G) : 0 ≤ window K J x :=
  Finset.sum_nonneg (fun _ _ => hK _)

lemma window_le_one {G : Type*} [AddCommGroup G] [Fintype G]
    (K : G → ℝ) (J : Finset G) (hK : ∀ x, 0 ≤ K x) (hmass : ∑ x, K x = 1)
    (x : G) : window K J x ≤ 1 := by
  calc
    window K J x ≤ ∑ y, K (x - y) := Finset.sum_le_univ_sum_of_nonneg (fun _ => hK _)
    _ = ∑ y, K y := (Equiv.subLeft x).sum_comp K
    _ = 1 := hmass

lemma sum_window {G : Type*} [AddCommGroup G] [Fintype G]
    (K : G → ℝ) (J : Finset G) (hmass : ∑ x, K x = 1) :
    (∑ x, window K J x) = (J.card : ℝ) := by
  simp only [window]
  rw [Finset.sum_comm]
  have hshift (y : G) : (∑ x, K (x - y)) = 1 := by
    calc
      (∑ x, K (x - y)) = ∑ x, K x := (Equiv.subRight y).sum_comp K
      _ = 1 := hmass
  simp_rw [hshift]
  simp

lemma window_le_of_kernel_bound {G : Type*} [AddGroup G]
    (K : G → ℝ) (J : Finset G) (x : G) (η : ℝ)
    (h : ∀ y ∈ J, K (x - y) ≤ η) : window K J x ≤ (J.card : ℝ) * η := by
  calc
    window K J x ≤ ∑ _y ∈ J, η := Finset.sum_le_sum h
    _ = (J.card : ℝ) * η := by simp




theorem count_window_lower {G Ω : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (K : G → ℝ) (inner outer : Finset G) (samples : Finset Ω) (x : Ω → G)
    (E η : ℝ) (hK : ∀ y, 0 ≤ K y) (hmass : ∑ y, K y = 1) (hη : 0 ≤ η)
    (htail : ∀ z, z ∉ outer → ∀ y ∈ inner, K (z - y) ≤ η)
    (hmean : (samples.card : ℝ) * ((inner.card : ℝ) / Fintype.card G - E) ≤
      ∑ ω ∈ samples, window K inner (x ω)) :
    (samples.card : ℝ) * ((inner.card : ℝ) / Fintype.card G - E -
      (inner.card : ℝ) * η) ≤ ((samples.filter (fun ω => x ω ∈ outer)).card : ℝ) := by
  classical
  have hbound (ω : Ω) : window K inner (x ω) ≤
      (if x ω ∈ outer then (1 : ℝ) else 0) + (inner.card : ℝ) * η := by
    split_ifs with h
    · have hu := window_le_one K inner hK hmass (x ω)
      have hp : 0 ≤ (inner.card : ℝ) * η := by positivity
      linarith
    · simpa using window_le_of_kernel_bound K inner (x ω) η (htail _ h)
  have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ samples) => hbound ω)
  have hind : (∑ ω ∈ samples, if x ω ∈ outer then (1 : ℝ) else 0) =
      ((samples.filter (fun ω => x ω ∈ outer)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [Finset.sum_add_distrib, hind] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  nlinarith

end Problem337.CyclicSmoothing

end

end OAI





namespace OAI
noncomputable section
open scoped BigOperators
open ComplexConjugate

namespace Problem337.CyclicSmoothing

lemma conj_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_def, Complex.normSq_eq_norm_sq,
    AddChar.norm_apply]
  simp

lemma stdAddChar_pow {q : ℕ} [NeZero q] (r : ℕ) (x : ZMod q) :
    (ZMod.stdAddChar x) ^ r = ZMod.stdAddChar ((r : ZMod q) * x) := by
  simpa only [nsmul_eq_mul] using (ZMod.stdAddChar.map_nsmul_eq_pow r x).symm

lemma cyclic_power_correlation {q h : ℕ} [NeZero q]
    (hhq : h ≤ q) {r s : ℕ} (hr : r < h) (hs : s < h) :
    (∑ x : ZMod q, (ZMod.stdAddChar x)^r * conj ((ZMod.stdAddChar x)^s)) =
      if r = s then (q : ℂ) else 0 := by
  have hcast : (r : ZMod q) - (s : ZMod q) = 0 ↔ r = s := by
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff']
    rw [Nat.mod_eq_of_lt (hr.trans_le hhq), Nat.mod_eq_of_lt (hs.trans_le hhq)]
  have hpoint (x : ZMod q) :
      (ZMod.stdAddChar x)^r * conj ((ZMod.stdAddChar x)^s) =
        ZMod.stdAddChar (x * ((r : ZMod q) - (s : ZMod q))) := by
    rw [stdAddChar_pow, stdAddChar_pow, conj_stdAddChar, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hpoint]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  simp [hcast, ZMod.card]


theorem sum_cyclic_kernel {q h : ℕ} [NeZero q] (hh : 0 < h) (hhq : h ≤ q) :
    (∑ x : ZMod q, GeometricKernel.kernel h (ZMod.stdAddChar x)) = (q : ℝ) := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  simp only [GeometricKernel.kernel]
  rw [← Finset.sum_div]
  have hraw : (∑ x : ZMod q, ‖∑ r ∈ Finset.range h, (ZMod.stdAddChar x)^r‖ ^ 2) =
      (h : ℝ) * q := by
    rw [finite_complex_second_moment_identity]
    calc
      (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          (∑ x : ZMod q, (ZMod.stdAddChar x)^r * conj ((ZMod.stdAddChar x)^s)).re) =
          ∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
            (if r = s then (q : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro s hs
        rw [cyclic_power_correlation hhq (Finset.mem_range.mp hr) (Finset.mem_range.mp hs)]
        split_ifs <;> simp
      _ = ∑ _r ∈ Finset.range h, (q : ℝ) := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [Finset.mem_range.mp hr]
      _ = (h : ℝ) * q := by simp
  rw [hraw]
  field_simp


def normalizedKernel {q : ℕ} [NeZero q] (h : ℕ) (x : ZMod q) : ℝ :=
  GeometricKernel.kernel h (ZMod.stdAddChar x) / (q : ℝ)

lemma normalizedKernel_nonneg {q : ℕ} [NeZero q] (h : ℕ) (x : ZMod q) :
    0 ≤ normalizedKernel h x := by
  exact div_nonneg (GeometricKernel.kernel_nonneg _ _) (Nat.cast_nonneg q)

lemma sum_normalizedKernel {q h : ℕ} [NeZero q] (hh : 0 < h) (hhq : h ≤ q) :
    (∑ x : ZMod q, normalizedKernel h x) = 1 := by
  simp only [normalizedKernel]
  rw [← Finset.sum_div, sum_cyclic_kernel hh hhq]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  exact div_self hq

end Problem337.CyclicSmoothing

end

end OAI



namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337


theorem norm_geometric_sum_le_two_div {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1)
    (N : ℕ) : ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq hne, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [norm_pow, hz]


theorem norm_geometric_sum_le_card {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ (N : ℝ) := by
  calc
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ ∑ j ∈ Finset.range N, ‖z ^ j‖ := norm_sum_le _ _
    _ = (N : ℝ) := by simp [norm_pow, hz]


theorem geometric_fejer_le {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1)
    {N : ℕ} (hN : 0 < N) :
    ‖∑ j ∈ Finset.range N, z ^ j‖ ^ 2 / (N : ℝ) ≤
      4 / ((N : ℝ) * ‖z - 1‖ ^ 2) := by
  have hden : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.mpr hne)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hs := norm_geometric_sum_le_two_div hz hne N
  have hs2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  calc
    ‖∑ j ∈ Finset.range N, z ^ j‖ ^ 2 / (N : ℝ) ≤
        (2 / ‖z - 1‖) ^ 2 / (N : ℝ) := div_le_div_of_nonneg_right hs2 hNR.le
    _ = 4 / ((N : ℝ) * ‖z - 1‖ ^ 2) := by field_simp; ring


theorem norm_exp_phase_sub_one (x : ℝ) :
    ‖Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have heq : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [heq, Real.norm_eq_abs, abs_mul]
  norm_num


theorem norm_geometric_phase_sum_le {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0)
    (N : ℕ) :
    ‖∑ j ∈ Finset.range N, (Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))) ^ j‖ ≤
      1 / |Real.sin (Real.pi * x)| := by
  have habs : 0 < |Real.sin (Real.pi * x)| := abs_pos.2 hx
  have hne : Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) ≠ 1 := by
    intro h
    have hn := norm_exp_phase_sub_one x
    rw [h, sub_self, norm_zero] at hn
    linarith
  have hbound := norm_geometric_sum_le_two_div
    (Complex.norm_exp_I_mul_ofReal (2 * Real.pi * x)) hne N
  rw [norm_exp_phase_sub_one] at hbound
  convert hbound using 1
  field_simp


theorem sin_pi_mul_lower_on_middle {δ x : ℝ} (hδ : 0 < δ)
    (hleft : δ ≤ x) (hright : x ≤ 1 - δ) :
    2 * δ ≤ Real.sin (Real.pi * x) := by
  have hx0 : 0 ≤ x := le_trans hδ.le hleft
  have hx1 : 0 ≤ 1 - x := by linarith
  by_cases hx : x ≤ 1 / 2
  · have hs := Real.mul_le_sin (x := Real.pi * x)
      (mul_nonneg Real.pi_pos.le hx0) (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    rw [heq] at hs
    linarith
  · have hs := Real.mul_le_sin (x := Real.pi * (1 - x))
      (mul_nonneg Real.pi_pos.le hx1)
      (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    rw [heq, show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring,
      Real.sin_pi_sub] at hs
    linarith


theorem norm_geometric_phase_sum_le_middle {δ x : ℝ} (hδ : 0 < δ)
    (hleft : δ ≤ x) (hright : x ≤ 1 - δ) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, (Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))) ^ j‖ ≤
      1 / (2 * δ) := by
  have hs := sin_pi_mul_lower_on_middle hδ hleft hright
  have hspos : 0 < Real.sin (Real.pi * x) := by linarith
  calc
    _ ≤ 1 / |Real.sin (Real.pi * x)| := norm_geometric_phase_sum_le hspos.ne' N
    _ = 1 / Real.sin (Real.pi * x) := by rw [abs_of_pos hspos]
    _ ≤ 1 / (2 * δ) := one_div_le_one_div_of_le (by positivity) hs


theorem geometric_phase_fejer_le_middle {δ x : ℝ} (hδ : 0 < δ)
    (hleft : δ ≤ x) (hright : x ≤ 1 - δ) {N : ℕ} (hN : 0 < N) :
    ‖∑ j ∈ Finset.range N, (Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))) ^ j‖ ^ 2 /
      (N : ℝ) ≤ 1 / (4 * (N : ℝ) * δ ^ 2) := by
  have hs := norm_geometric_phase_sum_le_middle hδ hleft hright N
  have hs2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ (1 / (2 * δ)) ^ 2 / (N : ℝ) := div_le_div_of_nonneg_right hs2 hNR.le
    _ = 1 / (4 * (N : ℝ) * δ ^ 2) := by field_simp; ring


theorem stdAddChar_eq_normalized_phase {p : ℕ} [NeZero p] (a : ZMod p) :
    ZMod.stdAddChar a =
      Complex.exp (Complex.I * (2 * Real.pi * ((a.val : ℝ) / (p : ℝ)) : ℝ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  push_cast
  ring


theorem norm_stdAddChar_range_sum_le {p : ℕ} [NeZero p] (a : ZMod p)
    (ha : a ≠ 0) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, ZMod.stdAddChar ((j : ZMod p) * a)‖ ≤
      2 / ‖ZMod.stdAddChar a - 1‖ := by
  have hnorm : ‖ZMod.stdAddChar a‖ = 1 := Circle.norm_coe _
  have hne : ZMod.stdAddChar a ≠ 1 := by
    intro h
    apply ha
    apply ZMod.injective_stdAddChar
    simpa using h
  have hpow : ∀ j : ℕ, ZMod.stdAddChar ((j : ZMod p) * a) = (ZMod.stdAddChar a) ^ j := by
    intro j
    simpa only [nsmul_eq_mul] using ZMod.stdAddChar.map_nsmul_eq_pow j a
  simpa only [hpow] using norm_geometric_sum_le_two_div hnorm hne N


theorem norm_stdAddChar_range_sum_le_middle {p : ℕ} [NeZero p] (a : ZMod p)
    {δ : ℝ} (hδ : 0 < δ) (hleft : δ ≤ (a.val : ℝ) / p)
    (hright : (a.val : ℝ) / p ≤ 1 - δ) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, ZMod.stdAddChar ((j : ZMod p) * a)‖ ≤ 1 / (2 * δ) := by
  have hpow : ∀ j : ℕ, ZMod.stdAddChar ((j : ZMod p) * a) = (ZMod.stdAddChar a) ^ j := by
    intro j
    simpa only [nsmul_eq_mul] using ZMod.stdAddChar.map_nsmul_eq_pow j a
  simp_rw [hpow, stdAddChar_eq_normalized_phase]
  exact norm_geometric_phase_sum_le_middle hδ hleft hright N


theorem stdAddChar_fejer_le_middle {p : ℕ} [NeZero p] (a : ZMod p)
    {δ : ℝ} (hδ : 0 < δ) (hleft : δ ≤ (a.val : ℝ) / p)
    (hright : (a.val : ℝ) / p ≤ 1 - δ) {N : ℕ} (hN : 0 < N) :
    ‖∑ j ∈ Finset.range N, ZMod.stdAddChar ((j : ZMod p) * a)‖ ^ 2 / (N : ℝ) ≤
      1 / (4 * (N : ℝ) * δ ^ 2) := by
  have hpow : ∀ j : ℕ, ZMod.stdAddChar ((j : ZMod p) * a) = (ZMod.stdAddChar a) ^ j := by
    intro j
    simpa only [nsmul_eq_mul] using ZMod.stdAddChar.map_nsmul_eq_pow j a
  simp_rw [hpow, stdAddChar_eq_normalized_phase]
  exact geometric_phase_fejer_le_middle hδ hleft hright hN

end Problem337

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337



theorem cyclic_sub_val_margin {q : ℕ} [NeZero q]
    (x y : ZMod q) (d : ℕ) (hy : d ≤ y.val)
    (hgap : y.val + d ≤ x.val) :
    d ≤ (x - y).val ∧ (x - y).val + d ≤ q := by
  have hxq := ZMod.val_lt x
  rw [ZMod.val_sub (by omega : y.val ≤ x.val)]
  omega


theorem cyclic_sub_phase_margin {q : ℕ} [NeZero q]
    (x y : ZMod q) (d : ℕ) (hy : d ≤ y.val)
    (hgap : y.val + d ≤ x.val) :
    (d : ℝ) / q ≤ ((x - y).val : ℝ) / q ∧
    ((x - y).val : ℝ) / q ≤ 1 - (d : ℝ) / q := by
  obtain ⟨hlo, hhi⟩ := cyclic_sub_val_margin x y d hy hgap
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  constructor
  · apply div_le_div_of_nonneg_right _ hq.le
    exact_mod_cast hlo
  · apply (div_le_iff₀ hq).mpr
    have hh : ((x - y).val : ℝ) + d ≤ q := by exact_mod_cast hhi
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hq)]
    linarith



theorem cyclic_initial_interval_phase_margin {q : ℕ} [NeZero q]
    (x y : ZMod q) (d B : ℕ)
    (hx : B + d ≤ x.val) (hy : d ≤ y.val ∧ y.val ≤ B) :
    (d : ℝ) / q ≤ ((x - y).val : ℝ) / q ∧
    ((x - y).val : ℝ) / q ≤ 1 - (d : ℝ) / q :=
  cyclic_sub_phase_margin x y d hy.1 (by omega)


theorem cyclic_interval_eq_image {q : ℕ} [NeZero q] (a b : ℕ) (hb : b < q) :
    (Finset.univ.filter (fun x : ZMod q => a ≤ x.val ∧ x.val ≤ b)) =
      (Finset.Icc a b).image (fun n : ℕ => (n : ZMod q)) := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hx
    exact ⟨x.val, Finset.mem_Icc.mpr hx, ZMod.natCast_zmod_val x⟩
  · rintro ⟨n, hn, rfl⟩
    have hn' := Finset.mem_Icc.mp hn
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : n < q)] using hn'


theorem cyclic_interval_card {q : ℕ} [NeZero q] (a b : ℕ) (hb : b < q) :
    (Finset.univ.filter (fun x : ZMod q => a ≤ x.val ∧ x.val ≤ b)).card =
      b + 1 - a := by
  classical
  rw [cyclic_interval_eq_image a b hb]
  have hinj : Set.InjOn (fun n : ℕ => (n : ZMod q)) (Finset.Icc a b) := by
    intro n hn m hm hnm
    have hn' := Finset.mem_Icc.mp hn
    have hm' := Finset.mem_Icc.mp hm
    have h := congrArg ZMod.val hnm
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : n < q),
      Nat.mod_eq_of_lt (by omega : m < q)] using h
  rw [Finset.card_image_iff.mpr hinj, Nat.card_Icc]

end Problem337

end

end OAI



namespace OAI
noncomputable section
namespace Problem337


theorem cyclic_interval_floor_budget (δ : ℝ) (q : ℕ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hscale : 128 ≤ δ * q) :
    let d := ⌊δ * q / 8⌋₊
    1 ≤ d ∧ 7 * d < q ∧ (8 * d : ℕ) ≤ δ * q ∧
    δ / 16 ≤ (d : ℝ) / q ∧
    11 * δ / 16 ≤ ((6 * d + 1 : ℕ) : ℝ) / q ∧
    ((6 * d + 1 : ℕ) : ℝ) / q ≤ δ := by
  let d := ⌊δ * q / 8⌋₊
  change 1 ≤ d ∧ 7 * d < q ∧ (8 * d : ℕ) ≤ δ * q ∧
    δ / 16 ≤ (d : ℝ) / q ∧
    11 * δ / 16 ≤ ((6 * d + 1 : ℕ) : ℝ) / q ∧
    ((6 * d + 1 : ℕ) : ℝ) / q ≤ δ
  have hq : (0 : ℝ) < q := by
    by_contra h
    have hq0 : (q : ℝ) = 0 := le_antisymm (le_of_not_gt h) (Nat.cast_nonneg q)
    rw [hq0] at hscale
    norm_num at hscale
  have hdhi : (d : ℝ) ≤ δ * q / 8 := Nat.floor_le (by positivity)
  have hdlo : δ * q / 8 < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hδq : δ * q ≤ (q : ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hδ1 hq.le]
  have hd1 : 1 ≤ d := by exact_mod_cast (show (1 : ℝ) ≤ d by linarith)
  have hdb : 7 * d < q := by exact_mod_cast (show 7 * (d : ℝ) < q by linarith)
  refine ⟨hd1, hdb, ?_, ?_, ?_, ?_⟩
  · push_cast
    linarith
  · apply (le_div_iff₀ hq).mpr
    linarith
  · apply (le_div_iff₀ hq).mpr
    push_cast
    linarith
  · apply (div_le_iff₀ hq).mpr
    push_cast
    linarith


theorem fejer_degree_floor_budget (δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 65536) :
    let h := ⌊1 / (64 * δ ^ 3)⌋₊
    1 ≤ h ∧ 1 / (128 * δ ^ 3) ≤ (h : ℝ) ∧
    (h : ℝ) ≤ 1 / (64 * δ ^ 3) ∧
    64 / ((h : ℝ) * δ) ≤ δ / 8 ∧
    2 * (h : ℝ) * δ * δ ^ 3 ≤ δ / 32 := by
  let h := ⌊1 / (64 * δ ^ 3)⌋₊
  change 1 ≤ h ∧ 1 / (128 * δ ^ 3) ≤ (h : ℝ) ∧
    (h : ℝ) ≤ 1 / (64 * δ ^ 3) ∧
    64 / ((h : ℝ) * δ) ≤ δ / 8 ∧
    2 * (h : ℝ) * δ * δ ^ 3 ≤ δ / 32
  have hcube : 0 < δ ^ 3 := by positivity
  have hcubehi : δ ^ 3 ≤ (1 / 8 : ℝ) ^ 3 := by
    gcongr
    norm_num at *
    linarith
  have harg2 : (2 : ℝ) ≤ 1 / (64 * δ ^ 3) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * δ ^ 3)).mpr
    norm_num at hcubehi
    linarith
  have hhhi : (h : ℝ) ≤ 1 / (64 * δ ^ 3) := Nat.floor_le (by positivity)
  have hhlo : 1 / (64 * δ ^ 3) < (h : ℝ) + 1 := Nat.lt_floor_add_one _
  have hh1 : 1 ≤ h := by exact_mod_cast (show (1 : ℝ) ≤ h by linarith)
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have half : 1 / (128 * δ ^ 3) = (1 / (64 * δ ^ 3)) / 2 := by ring
  have hhalf : 1 / (128 * δ ^ 3) ≤ (h : ℝ) := by rw [half]; linarith
  refine ⟨hh1, hhalf, hhhi, ?_, ?_⟩
  · calc
      64 / ((h : ℝ) * δ) ≤ 64 / ((1 / (128 * δ ^ 3)) * δ) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_right hhalf hδ.le
      _ = 8192 * δ ^ 2 := by
        field_simp
        ring
      _ ≤ δ / 8 := by
        have hh := mul_le_mul_of_nonneg_right hsmall hδ.le
        nlinarith
  · calc
      2 * (h : ℝ) * δ * δ ^ 3 ≤ 2 * (1 / (64 * δ ^ 3)) * δ * δ ^ 3 := by
        gcongr
      _ = δ / 32 := by
        field_simp
        ring


theorem fejer_degree_frequency_bound (δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 65536) :
    ⌊1 / (64 * δ ^ 3)⌋₊ ≤ ⌊1 / δ ^ 4⌋₊ := by
  apply Nat.floor_mono
  apply one_div_le_one_div_of_le (by positivity)
  have hh := mul_le_mul_of_nonneg_right (show δ ≤ 64 by linarith)
    (show 0 ≤ δ ^ 3 by positivity)
  nlinarith


theorem fejer_localization_budget (δ mass inner error leakage : ℝ)
    (hδ : 0 ≤ δ) (hinner : 11 * δ / 16 ≤ inner)
    (herror : error ≤ δ / 32) (hleakage : leakage ≤ δ / 8)
    (hmass : inner - error - leakage ≤ mass) : δ / 2 ≤ mass := by
  linarith

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337.FejerSampleMean



theorem norm_sum_character_translate {q : ℕ} [NeZero q] {I : Type*}
    [Fintype I] (x : I → ZMod q) (a y : ZMod q) :
    ‖∑ t : I, ZMod.stdAddChar (a * (x t - y))‖ =
      ‖∑ t : I, ZMod.stdAddChar (a * x t)‖ := by
  simp_rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  rw [← Finset.sum_mul, norm_mul]
  simp


theorem norm_sum_character_neg {q : ℕ} [NeZero q] {I : Type*}
    [Fintype I] (x : I → ZMod q) (a : ZMod q) :
    ‖∑ t : I, ZMod.stdAddChar ((-a) * x t)‖ =
      ‖∑ t : I, ZMod.stdAddChar (a * x t)‖ := by
  simp_rw [neg_mul, AddChar.map_neg_eq_conj]
  rw [← map_sum (starRingEnd ℂ) (fun t : I => ZMod.stdAddChar (a * x t)) Finset.univ]
  exact Complex.norm_conj _



theorem packet_correlation_bound {q h : ℕ} [NeZero q] {I : Type*}
    [Fintype I] (x : I → ZMod q) (y : ZMod q) (E : ℝ)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l < h →
      ‖∑ t : I, ZMod.stdAddChar ((l : ZMod q) * x t)‖ ≤ E)
    (j k : Fin h) (hjk : j ≠ k) :
    ‖∑ t : I, ZMod.stdAddChar ((j.val : ZMod q) * (x t - y)) *
      (starRingEnd ℂ) (ZMod.stdAddChar ((k.val : ZMod q) * (x t - y)))‖ ≤ E := by
  have heq (t : I) :
      ZMod.stdAddChar ((j.val : ZMod q) * (x t - y)) *
          (starRingEnd ℂ) (ZMod.stdAddChar ((k.val : ZMod q) * (x t - y))) =
        ZMod.stdAddChar (((j.val : ZMod q) - (k.val : ZMod q)) * (x t - y)) := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [heq]
  rw [norm_sum_character_translate]
  have hne : j.val ≠ k.val := by intro he; exact hjk (Fin.ext he)
  by_cases hkj : k.val ≤ j.val
  · have hc : ((j.val : ZMod q) - (k.val : ZMod q)) = ((j.val - k.val : ℕ) : ZMod q) :=
      (Nat.cast_sub hkj).symm
    rw [hc]
    exact hfourier (j.val - k.val) (by omega) (by omega)
  · have hc : ((j.val : ZMod q) - (k.val : ZMod q)) = -((k.val - j.val : ℕ) : ZMod q) := by
      rw [Nat.cast_sub (by omega : j.val ≤ k.val)]
      ring
    rw [hc, norm_sum_character_neg]
    exact hfourier (k.val - j.val) (by omega) (by omega)



theorem second_moment_lower {α β : Type*}
    (U : Finset α) (T : Finset β) (z : α → β → ℂ) (E : ℝ)
    (hunit : ∀ u ∈ U, ∀ t ∈ T, ‖z u t‖ = 1)
    (hcorr : ∀ t ∈ T, ∀ s ∈ T, t ≠ s →
      ‖∑ u ∈ U, z u t * (starRingEnd ℂ) (z u s)‖ ≤ E) :
    (U.card : ℝ) * T.card - (T.card : ℝ) * (T.card - 1 : ℝ) * E ≤
      ∑ u ∈ U, ‖∑ t ∈ T, z u t‖ ^ 2 := by
  classical
  rw [finite_complex_second_moment_identity]
  have hentry (t : β) (ht : t ∈ T) (s : β) (hs : s ∈ T) :
      -E + (if t = s then (U.card : ℝ) + E else 0) ≤
        (∑ u ∈ U, z u t * (starRingEnd ℂ) (z u s)).re := by
    by_cases hts : t = s
    · subst s
      have hd : (∑ u ∈ U, z u t * (starRingEnd ℂ) (z u t)).re = U.card := by
        simp only [re_finset_sum, Complex.mul_conj, Complex.ofReal_re]
        calc
          (∑ u ∈ U, Complex.normSq (z u t)) = ∑ _u ∈ U, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro u hu
            rw [Complex.normSq_eq_norm_sq, hunit u hu t ht]
            norm_num
          _ = _ := by simp
      simp [hd]
    · have hc := hcorr t ht s hs hts
      have hn := Complex.re_le_norm (-(∑ u ∈ U, z u t * (starRingEnd ℂ) (z u s)))
      simp only [Complex.neg_re, norm_neg] at hn
      simp only [ite_eq_right hts, add_zero]
      linarith
  calc
    _ = ∑ t ∈ T, ∑ s ∈ T, (-E + if t = s then (U.card : ℝ) + E else 0) := by
      have hrow (t : β) (ht : t ∈ T) :
          (∑ s ∈ T, (-E + if t = s then (U.card : ℝ) + E else 0)) =
            -(T.card : ℝ) * E + (U.card : ℝ) + E := by
        simp [Finset.sum_add_distrib, ht]
        ring
      simp_rw [Finset.sum_congr rfl hrow]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun s hs => hentry t ht s hs))



theorem raw_packet_mean_lower {q h : ℕ} [NeZero q] {I : Type*}
    [Fintype I] [Nonempty I] (hh : 0 < h)
    (x : I → ZMod q) (y : ZMod q) (ε : ℝ)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l < h →
      ‖∑ t : I, ZMod.stdAddChar ((l : ZMod q) * x t)‖ ≤
        (Fintype.card I : ℝ) * ε) :
    1 - ((h : ℝ) - 1) * ε ≤
      (∑ t : I, ‖∑ j : Fin h,
        ZMod.stdAddChar ((j.val : ZMod q) * (x t - y))‖ ^ 2 / (h : ℝ)) /
        (Fintype.card I : ℝ) := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hraw := second_moment_lower Finset.univ Finset.univ
    (fun t : I => fun j : Fin h => ZMod.stdAddChar ((j.val : ZMod q) * (x t - y)))
    ((Fintype.card I : ℝ) * ε)
    (fun _ _ _ _ => by simp)
    (fun j _ k _ hjk => packet_correlation_bound x y _ hfourier j k hjk)
  simp only [Finset.card_univ, Fintype.card_fin] at hraw
  rw [← Finset.sum_div]
  apply (le_div_iff₀ hI).2
  apply (le_div_iff₀ hhR).2
  calc
    _ = (Fintype.card I : ℝ) * h -
        (h : ℝ) * ((h : ℝ) - 1) * ((Fintype.card I : ℝ) * ε) := by ring
    _ ≤ _ := hraw


theorem raw_packet_mean_upper {q h : ℕ} [NeZero q] {I : Type*}
    [Fintype I] [Nonempty I] (hh : 0 < h)
    (x : I → ZMod q) (y : ZMod q) (ε : ℝ)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l < h →
      ‖∑ t : I, ZMod.stdAddChar ((l : ZMod q) * x t)‖ ≤
        (Fintype.card I : ℝ) * ε) :
    (∑ t : I, ‖∑ j : Fin h,
      ZMod.stdAddChar ((j.val : ZMod q) * (x t - y))‖ ^ 2 / (h : ℝ)) /
      (Fintype.card I : ℝ) ≤ 1 + ((h : ℝ) - 1) * ε := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hraw := finite_complex_second_moment_bound Finset.univ Finset.univ
    (fun t : I => fun j : Fin h => ZMod.stdAddChar ((j.val : ZMod q) * (x t - y)))
    ((Fintype.card I : ℝ) * ε)
    (fun _ _ _ _ => by simp)
    (fun j _ k _ hjk => packet_correlation_bound x y _ hfourier j k hjk)
  simp only [Finset.card_univ, Fintype.card_fin] at hraw
  rw [← Finset.sum_div]
  apply (div_le_iff₀ hI).2
  apply (div_le_iff₀ hhR).2
  calc
    _ ≤ (Fintype.card I : ℝ) * h +
        (h : ℝ) * ((h : ℝ) - 1) * ((Fintype.card I : ℝ) * ε) := hraw
    _ = _ := by ring

theorem packet_eq_kernel {q h : ℕ} [NeZero q] (x : ZMod q) :
    ‖∑ j : Fin h, ZMod.stdAddChar ((j.val : ZMod q) * x)‖ ^ 2 / (h : ℝ) =
      GeometricKernel.kernel h (ZMod.stdAddChar x) := by
  unfold GeometricKernel.kernel
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ZMod.stdAddChar ((j : ZMod q) * x)) h,
    GeometricKernel.cyclic_geometric_sum_eq]



theorem fejer_sample_mean_lower {q h : ℕ} [NeZero q] {I : Type*}
    [Fintype I] [Nonempty I] (hh : 0 < h)
    (x : I → ZMod q) (y : ZMod q) (ε : ℝ)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l < h →
      ‖∑ t : I, ZMod.stdAddChar ((l : ZMod q) * x t)‖ ≤
        (Fintype.card I : ℝ) * ε) :
    1 - ((h : ℝ) - 1) * ε ≤
      (∑ t : I, GeometricKernel.kernel h (ZMod.stdAddChar (x t - y))) /
        (Fintype.card I : ℝ) := by
  simpa only [packet_eq_kernel] using raw_packet_mean_lower hh x y ε hfourier


theorem fejer_sample_mean_error {q h : ℕ} [NeZero q] {I : Type*}
    [Fintype I] [Nonempty I] (hh : 0 < h)
    (x : I → ZMod q) (y : ZMod q) (ε : ℝ)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l < h →
      ‖∑ t : I, ZMod.stdAddChar ((l : ZMod q) * x t)‖ ≤
        (Fintype.card I : ℝ) * ε) :
    |(∑ t : I, GeometricKernel.kernel h (ZMod.stdAddChar (x t - y))) /
        (Fintype.card I : ℝ) - 1| ≤ ((h : ℝ) - 1) * ε := by
  have hlo := fejer_sample_mean_lower hh x y ε hfourier
  have hhi := raw_packet_mean_upper hh x y ε hfourier
  simp only [packet_eq_kernel] at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩


theorem fejer_sample_mean_error_of_normalized {q h : ℕ} [NeZero q] {I : Type*}
    [Fintype I] [Nonempty I] (hh : 0 < h)
    (x : I → ZMod q) (y : ZMod q) (ε : ℝ)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l < h →
      ‖(∑ t : I, ZMod.stdAddChar ((l : ZMod q) * x t)) /
        (Fintype.card I : ℂ)‖ ≤ ε) :
    |(∑ t : I, GeometricKernel.kernel h (ZMod.stdAddChar (x t - y))) /
        (Fintype.card I : ℝ) - 1| ≤ ((h : ℝ) - 1) * ε := by
  apply fejer_sample_mean_error hh x y ε
  intro l hl hlh
  have h := hfourier l hl hlh
  rw [norm_div, Complex.norm_natCast] at h
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  simpa only [mul_comm] using (div_le_iff₀ hI).mp h

end Problem337.FejerSampleMean

end

end OAI







namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.CyclicSmoothing



theorem initial_interval_count_of_kernel_mean {q h d : ℕ} [NeZero q]
    {Ω : Type*} (samples : Finset Ω) (x : Ω → ZMod q) (ε : ℝ)
    (hh : 0 < h) (hhq : h ≤ q) (hd : 0 < d) (hdq : 7 * d < q)
    (hmean : ∀ y : ZMod q,
      (samples.card : ℝ) * (1 - ((h : ℝ) - 1) * ε) ≤
        ∑ ω ∈ samples, GeometricKernel.kernel h (ZMod.stdAddChar (x ω - y))) :
    (samples.card : ℝ) *
      (((6 * d + 1 : ℕ) : ℝ) / q -
        (((6 * d + 1 : ℕ) : ℝ) / q) * ((h : ℝ) - 1) * ε -
        (((6 * d + 1 : ℕ) : ℝ) / q) / (4 * (h : ℝ) * ((d : ℝ) / q)^2)) ≤
      ((samples.filter (fun ω => (x ω).val < 8 * d)).card : ℝ) := by
  classical
  let inner : Finset (ZMod q) := Finset.univ.filter (fun y => d ≤ y.val ∧ y.val ≤ 7 * d)
  let outer : Finset (ZMod q) := Finset.univ.filter (fun z => z.val < 8 * d)
  let A : ℝ := (inner.card : ℝ) / q
  let η : ℝ := (1 / (4 * (h : ℝ) * ((d : ℝ) / q)^2)) / q
  have hqR : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 < (d : ℝ) / q := div_pos hdR hqR
  have hcard : inner.card = 6 * d + 1 := by
    change (Finset.univ.filter (fun y : ZMod q => d ≤ y.val ∧ y.val ≤ 7 * d)).card = _
    rw [cyclic_interval_card d (7 * d) hdq]
    omega
  have htail : ∀ z : ZMod q, z ∉ outer → ∀ y ∈ inner,
      normalizedKernel h (z - y) ≤ η := by
    intro z hz y hy
    have hz' : 8 * d ≤ z.val := by simpa [outer] using hz
    have hy' : d ≤ y.val ∧ y.val ≤ 7 * d := by simpa [inner] using hy
    obtain ⟨hleft, hright⟩ := cyclic_initial_interval_phase_margin z y d (7 * d)
      (by omega) hy'
    have hb := stdAddChar_fejer_le_middle (z - y) hβ hleft hright hh
    rw [GeometricKernel.cyclic_geometric_sum_eq] at hb
    exact div_le_div_of_nonneg_right hb hqR.le
  have hsampled : (samples.card : ℝ) *
      ((inner.card : ℝ) / Fintype.card (ZMod q) - A * ((h : ℝ) - 1) * ε) ≤
      ∑ ω ∈ samples, window (normalizedKernel h) inner (x ω) := by
    have hsum := Finset.sum_le_sum (fun y (_ : y ∈ inner) => hmean y)
    have hdiv := div_le_div_of_nonneg_right hsum hqR.le
    simp only [Finset.sum_const, nsmul_eq_mul] at hdiv
    have hright : (∑ y ∈ inner, ∑ ω ∈ samples,
        GeometricKernel.kernel h (ZMod.stdAddChar (x ω - y))) / (q : ℝ) =
        ∑ ω ∈ samples, window (normalizedKernel h) inner (x ω) := by
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro ω hω
      simp only [window, normalizedKernel, Finset.sum_div]
    rw [hright] at hdiv
    convert hdiv using 1
    simp only [ZMod.card, A]
    ring
  have hcount := count_window_lower (normalizedKernel h) inner outer samples x
    (A * ((h : ℝ) - 1) * ε) η (normalizedKernel_nonneg h)
    (sum_normalizedKernel hh hhq) (by dsimp [η]; positivity) htail hsampled
  have hfilter : samples.filter (fun ω => x ω ∈ outer) =
      samples.filter (fun ω => (x ω).val < 8 * d) := by simp [outer]
  rw [hfilter] at hcount
  convert hcount using 1
  simp only [ZMod.card, A, η, hcard]
  ring



theorem cyclic_small_interval_of_kernel_mean {q : ℕ} [NeZero q]
    {Ω : Type*} (samples : Finset Ω) (x : Ω → ZMod q) (δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 65536) (hscale : 128 ≤ δ * q)
    (hdegree : ⌊1 / (64 * δ ^ 3)⌋₊ ≤ q)
    (hmean : ∀ y : ZMod q,
      (samples.card : ℝ) * (1 - ((⌊1 / (64 * δ ^ 3)⌋₊ : ℝ) - 1) * δ ^ 3) ≤
        ∑ ω ∈ samples, GeometricKernel.kernel ⌊1 / (64 * δ ^ 3)⌋₊
          (ZMod.stdAddChar (x ω - y))) :
    (δ / 2) * (samples.card : ℝ) ≤
      ((samples.filter (fun ω => ((x ω).val : ℝ) < δ * q)).card : ℝ) := by
  classical
  let h : ℕ := ⌊1 / (64 * δ ^ 3)⌋₊
  let d : ℕ := ⌊δ * q / 8⌋₊
  obtain ⟨hd1, hdq, hdouter, hdmargin, hinnerLo, hinnerHi⟩ :=
    cyclic_interval_floor_budget δ q hδ (by linarith) hscale
  obtain ⟨hh1, hhLo, hhHi, hleak, herror⟩ := fejer_degree_floor_budget δ hδ hsmall
  change 1 ≤ h at hh1
  change 1 ≤ d at hd1
  have hh : 0 < h := by omega
  have hd : 0 < d := by omega
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hhR1 : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hqR : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  let A : ℝ := ((6 * d + 1 : ℕ) : ℝ) / q
  let β : ℝ := (d : ℝ) / q
  have hβ : 0 < β := by dsimp [β]; positivity
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hAhi : A ≤ δ := hinnerHi
  have hAlo : 11 * δ / 16 ≤ A := hinnerLo
  have hβlo : δ / 16 ≤ β := hdmargin
  have hE : A * ((h : ℝ) - 1) * δ ^ 3 ≤ δ / 32 := by
    calc
      A * ((h : ℝ) - 1) * δ ^ 3 ≤ δ * (h : ℝ) * δ ^ 3 := by gcongr; linarith
      _ ≤ 2 * (h : ℝ) * δ * δ ^ 3 := by
        nlinarith [mul_nonneg (mul_nonneg hδ.le hhR.le) (show 0 ≤ δ ^ 3 by positivity)]
      _ ≤ δ / 32 := herror
  have hL : A / (4 * (h : ℝ) * β ^ 2) ≤ δ / 8 := by
    calc
      A / (4 * (h : ℝ) * β ^ 2) ≤ δ / (4 * (h : ℝ) * β ^ 2) := by
        exact div_le_div_of_nonneg_right hAhi (by positivity)
      _ ≤ δ / (4 * (h : ℝ) * (δ / 16) ^ 2) := by
        apply div_le_div_of_nonneg_left hδ.le (by positivity)
        gcongr
      _ = 64 / ((h : ℝ) * δ) := by field_simp; ring
      _ ≤ δ / 8 := hleak
  have hbudget : δ / 2 ≤ A - A * ((h : ℝ) - 1) * δ ^ 3 -
      A / (4 * (h : ℝ) * β ^ 2) :=
    fejer_localization_budget δ _ A _ _ hδ.le hAlo hE hL le_rfl
  have hcount := initial_interval_count_of_kernel_mean samples x (δ ^ 3)
    hh hdegree hd hdq hmean
  have hsubset : samples.filter (fun ω => (x ω).val < 8 * d) ⊆
      samples.filter (fun ω => ((x ω).val : ℝ) < δ * q) := by
    intro ω hω
    obtain ⟨hω, hval⟩ := Finset.mem_filter.mp hω
    refine Finset.mem_filter.mpr ⟨hω, ?_⟩
    have hv : ((x ω).val : ℝ) < (8 * d : ℕ) := by exact_mod_cast hval
    exact hv.trans_le hdouter
  calc
    (δ / 2) * (samples.card : ℝ) ≤ (samples.card : ℝ) *
        (A - A * ((h : ℝ) - 1) * δ ^ 3 - A / (4 * (h : ℝ) * β ^ 2)) := by
      simpa only [mul_comm (δ / 2)] using
        mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg samples.card)
    _ ≤ ((samples.filter (fun ω => (x ω).val < 8 * d)).card : ℝ) := hcount
    _ ≤ ((samples.filter (fun ω => ((x ω).val : ℝ) < δ * q)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset



theorem cyclic_small_interval_of_fourier {q : ℕ} [NeZero q]
    {Ω : Type*} [Fintype Ω] (x : Ω → ZMod q) (δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 65536) (hscale : 128 ≤ δ * q)
    (hdegree : ⌊1 / (64 * δ ^ 3)⌋₊ ≤ q)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊1 / δ ^ 4⌋₊ →
      ‖∑ ω : Ω, ZMod.stdAddChar ((l : ZMod q) * x ω)‖ ≤
        (Fintype.card Ω : ℝ) * δ ^ 3) :
    (δ / 2) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter (fun ω => ((x ω).val : ℝ) < δ * q)).card : ℝ) := by
  classical
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    let := h
    simp
  | inr h =>
    let := h
    have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    have hh : 0 < ⌊1 / (64 * δ ^ 3)⌋₊ := by
      have hb := (fejer_degree_floor_budget δ hδ hsmall).1
      omega
    have hfreq := fejer_degree_frequency_bound δ hδ hsmall
    apply cyclic_small_interval_of_kernel_mean Finset.univ x δ hδ hsmall hscale hdegree
    intro y
    have hm := FejerSampleMean.fejer_sample_mean_lower hh x y (δ ^ 3)
      (fun l hl hlh => hfourier l hl (by omega))
    have hm' := (le_div_iff₀ hN).mp hm
    simpa only [Finset.card_univ, mul_comm] using hm'


theorem cyclic_small_interval_of_fourier_finset {q : ℕ} [NeZero q]
    {Ω : Type*} (samples : Finset Ω) (x : Ω → ZMod q) (δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 65536) (hscale : 128 ≤ δ * q)
    (hdegree : ⌊1 / (64 * δ ^ 3)⌋₊ ≤ q)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊1 / δ ^ 4⌋₊ →
      ‖∑ ω ∈ samples, ZMod.stdAddChar ((l : ZMod q) * x ω)‖ ≤
        (samples.card : ℝ) * δ ^ 3) :
    (δ / 2) * (samples.card : ℝ) ≤
      ((samples.filter (fun ω => ((x ω).val : ℝ) < δ * q)).card : ℝ) := by
  classical
  have hF : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊1 / δ ^ 4⌋₊ →
      ‖∑ ω : samples, ZMod.stdAddChar ((l : ZMod q) * x ω)‖ ≤
        (Fintype.card samples : ℝ) * δ ^ 3 := by
    intro l hl hlH
    rw [Finset.sum_coe_sort samples (fun ω => ZMod.stdAddChar ((l : ZMod q) * x ω)),
      Fintype.card_coe]
    exact hfourier l hl hlH
  have hc := cyclic_small_interval_of_fourier (fun ω : samples => x ω) δ
    hδ hsmall hscale hdegree hF
  have hcard : (Finset.univ.filter (fun ω : samples =>
      ((x ω).val : ℝ) < δ * q)).card =
      (samples.filter (fun ω => ((x ω).val : ℝ) < δ * q)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Finset.sum_coe_sort samples (fun ω => if ((x ω).val : ℝ) < δ * q then 1 else 0)
  simpa only [Fintype.card_coe, hcard] using hc

end Problem337.CyclicSmoothing

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337



theorem modulus_gt_low_frequency_range {q : ℕ} [NeZero q]
    {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (x : ι → ZMod q)
    (H : ℕ) (ε : ℝ) (hε : ε < 1)
    (hfourier : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ H →
      ‖(∑ i ∈ I, ZMod.stdAddChar ((ℓ : ZMod q) * x i)) / (I.card : ℂ)‖ ≤ ε) :
    H < q := by
  by_contra h
  have hqH : q ≤ H := by omega
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h := hfourier q hq1 hqH
  have hcard : I.card ≠ 0 := ne_of_gt (Finset.card_pos.mpr hI)
  have hcardC : (I.card : ℂ) ≠ 0 := by exact_mod_cast hcard
  simp only [ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one,
    Finset.sum_const, nsmul_eq_mul, mul_one, div_self hcardC, norm_one] at h
  linarith



theorem low_frequency_gap_scale (δ : ℝ) (q : ℕ)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 65536)
    (hgap : ⌊1 / δ ^ 4⌋₊ < q) : 128 ≤ δ * q := by
  have hq : 1 / δ ^ 4 < (q : ℝ) := (Nat.floor_lt (by positivity)).mp hgap
  have hδ8 : δ ≤ (1 / 8 : ℝ) := by linarith
  have hcube : δ ^ 3 ≤ (1 / 8 : ℝ) ^ 3 := by gcongr
  have hbound : (128 : ℝ) ≤ δ * (1 / δ ^ 4) := by
    have heq : δ * (1 / δ ^ 4) = 1 / δ ^ 3 := by
      field_simp
    rw [heq]
    apply (le_div_iff₀ (by positivity : 0 < δ ^ 3)).mpr
    norm_num at hcube
    linarith
  exact hbound.trans (mul_le_mul_of_nonneg_left hq.le hδ.le)


theorem negative_character_average_norm {G ι : Type*} [Finite G] [AddCommGroup G]
    (ψ : AddChar G ℂ) (I : Finset ι) (x : ι → G) :
    ‖(∑ i ∈ I, ψ (-x i)) / (I.card : ℂ)‖ =
      ‖(∑ i ∈ I, ψ (x i)) / (I.card : ℂ)‖ := by
  calc
    _ = ‖(starRingEnd ℂ) ((∑ i ∈ I, ψ (x i)) / (I.card : ℂ))‖ := by
      simp [map_div₀, map_sum, AddChar.map_neg_eq_conj]
    _ = _ := Complex.norm_conj _



theorem difference_frequency_average_bound {q : ℕ} [NeZero q]
    {ι : Type*} (I : Finset ι) (x : ι → ZMod q) (H : ℕ) (ε : ℝ)
    (hfourier : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ H →
      ‖(∑ i ∈ I, ZMod.stdAddChar ((ℓ : ZMod q) * x i)) / (I.card : ℂ)‖ ≤ ε)
    (a b : ℕ) (ha : a ≤ H) (hb : b ≤ H) (hab : a ≠ b) :
    ‖(∑ i ∈ I, ZMod.stdAddChar (((a : ZMod q) - (b : ZMod q)) * x i)) / (I.card : ℂ)‖ ≤ ε := by
  by_cases hba : b ≤ a
  · have hdiff := hfourier (a - b) (by omega) (by omega)
    simpa only [Nat.cast_sub hba] using hdiff
  · have hab' : a ≤ b := by omega
    have hdiff := hfourier (b - a) (by omega) (by omega)
    have heq : (a : ZMod q) - (b : ZMod q) = -((b - a : ℕ) : ZMod q) := by
      rw [Nat.cast_sub hab']
      ring
    rw [heq]
    simp_rw [neg_mul]
    rw [negative_character_average_norm]
    exact hdiff

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.CyclicSmoothing



theorem cyclic_small_interval_of_fourier_automatic {q : ℕ} [NeZero q]
    {Ω : Type*} [Fintype Ω] (x : Ω → ZMod q) (δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 65536)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊1 / δ ^ 4⌋₊ →
      ‖∑ ω : Ω, ZMod.stdAddChar ((l : ZMod q) * x ω)‖ ≤
        (Fintype.card Ω : ℝ) * δ ^ 3) :
    (δ / 2) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter (fun ω => ((x ω).val : ℝ) < δ * q)).card : ℝ) := by
  classical
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    let := h
    simp
  | inr h =>
    let := h
    have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    have hε : δ ^ 3 < 1 := by
      have hδ1 : δ < 1 := by linarith
      exact pow_lt_one₀ hδ.le hδ1 (by decide)
    have hgap : ⌊1 / δ ^ 4⌋₊ < q :=
      modulus_gt_low_frequency_range Finset.univ Finset.univ_nonempty x _ _ hε
        (fun l hl hH => by
          simp only [Finset.card_univ, norm_div, Complex.norm_natCast]
          exact (div_le_iff₀ hN).mpr (by simpa [mul_comm] using hfourier l hl hH))
    have hscale := low_frequency_gap_scale δ q hδ hsmall hgap
    have hdegree : ⌊1 / (64 * δ ^ 3)⌋₊ ≤ q :=
      (fejer_degree_frequency_bound δ hδ hsmall).trans (Nat.le_of_lt hgap)
    exact cyclic_small_interval_of_fourier x δ hδ hsmall hscale hdegree hfourier

end Problem337.CyclicSmoothing

end

end OAI



namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337



theorem least_remainder_eq_neg_cast_val {u A z : ℕ} [NeZero u]
    (hlo : A ≤ u * z) (hhi : u * z < A + u) :
    u * z - A = (-(A : ZMod u)).val := by
  have hr : u * z - A < u := by omega
  have hc : ((u * z - A : ℕ) : ZMod u) = -(A : ZMod u) := by
    rw [Nat.cast_sub hlo, Nat.cast_mul]
    simp
  have hv := congrArg ZMod.val hc
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hr] using hv


theorem ceiling_remainder_eq_neg_cast_val {u A : ℕ} [NeZero u] :
    u * ⌈(A : ℚ) / (u : ℚ)⌉₊ - A = (-(A : ZMod u)).val := by
  have hu : (0 : ℚ) < u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne u)
  let z : ℕ := ⌈(A : ℚ) / (u : ℚ)⌉₊
  have hloQ : (A : ℚ) ≤ (u : ℚ) * z := by
    have h := (div_le_iff₀ hu).mp (Nat.le_ceil ((A : ℚ) / (u : ℚ)))
    simpa only [mul_comm] using h
  have hhiQ : (u : ℚ) * z < (A : ℚ) + u := by
    have h := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (by positivity : (0 : ℚ) ≤ (A : ℚ) / (u : ℚ))) hu
    dsimp [z]
    rw [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at h
    simpa only [mul_comm] using h
  exact least_remainder_eq_neg_cast_val (by exact_mod_cast hloQ) (by exact_mod_cast hhiQ)



theorem ceiling_remainder_lt_iff {u A : ℕ} [NeZero u] (B : ℝ) :
    ((u * ⌈(A : ℚ) / (u : ℚ)⌉₊ - A : ℕ) : ℝ) < B ↔
      (((-(A : ZMod u)).val : ℕ) : ℝ) < B := by
  rw [ceiling_remainder_eq_neg_cast_val]



theorem stdAddChar_nat_phase {u : ℕ} [NeZero u] (A : ℕ) :
    ZMod.stdAddChar (A : ZMod u) =
      Complex.exp (2 * Real.pi * Complex.I * (A : ℂ) / (u : ℂ)) := by
  simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N := u) (A : ℤ))



theorem stdAddChar_nat_product_phase {u : ℕ} [NeZero u] (l A : ℕ) :
    ZMod.stdAddChar ((l : ZMod u) * (A : ZMod u)) =
      Complex.exp (2 * Real.pi * Complex.I * (l * A : ℕ) / (u : ℂ)) := by
  rw [← Nat.cast_mul, stdAddChar_nat_phase]



theorem norm_neg_residue_fourier_eq {u : ℕ} [NeZero u]
    {I : Type*} [Fintype I] (A : I → ℕ) (l : ℕ) :
    ‖∑ t : I, ZMod.stdAddChar ((l : ZMod u) * (-(A t : ZMod u)))‖ =
      ‖∑ t : I, Complex.exp
        (2 * Real.pi * Complex.I * (l * A t : ℕ) / (u : ℂ))‖ := by
  simp_rw [mul_neg, AddChar.map_neg_eq_conj]
  rw [← map_sum (starRingEnd ℂ)
    (fun t : I => ZMod.stdAddChar ((l : ZMod u) * (A t : ZMod u))) Finset.univ]
  rw [Complex.norm_conj]
  simp_rw [stdAddChar_nat_product_phase]


theorem norm_neg_residue_fourier_average_eq {u : ℕ} [NeZero u]
    {I : Type*} [Fintype I] (A : I → ℕ) (l : ℕ) :
    ‖(∑ t : I, ZMod.stdAddChar ((l : ZMod u) * (-(A t : ZMod u)))) /
        (Fintype.card I : ℂ)‖ =
      ‖(∑ t : I, Complex.exp
        (2 * Real.pi * Complex.I * (l * A t : ℕ) / (u : ℂ))) /
          (Fintype.card I : ℂ)‖ := by
  rw [norm_div, norm_div, norm_neg_residue_fourier_eq]

end Problem337

end

end OAI




namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337



theorem ceiling_remainder_count_of_fourier {u : ℕ} [NeZero u]
    {Ω : Type*} [Fintype Ω] (A : Ω → ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 65536) (hscale : 128 ≤ δ * u)
    (hdegree : ⌊1 / (64 * δ ^ 3)⌋₊ ≤ u)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊1 / δ ^ 4⌋₊ →
      ‖∑ ω : Ω, Complex.exp
        (2 * Real.pi * Complex.I * (l * A ω : ℕ) / (u : ℂ))‖ ≤
          (Fintype.card Ω : ℝ) * δ ^ 3) :
    (δ / 2) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter (fun ω =>
        ((u * ⌈(A ω : ℚ) / (u : ℚ)⌉₊ - A ω : ℕ) : ℝ) < δ * u)).card : ℝ) := by
  classical
  have h := CyclicSmoothing.cyclic_small_interval_of_fourier
    (fun ω => -(A ω : ZMod u)) δ hδ hsmall hscale hdegree
    (fun l hl hld => by
      rw [norm_neg_residue_fourier_eq]
      exact hfourier l hl hld)
  simpa only [ceiling_remainder_eq_neg_cast_val] using h


theorem ceiling_remainder_count_of_fourier_average {u : ℕ} [NeZero u]
    {Ω : Type*} [Fintype Ω] (A : Ω → ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 65536) (hscale : 128 ≤ δ * u)
    (hdegree : ⌊1 / (64 * δ ^ 3)⌋₊ ≤ u)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊1 / δ ^ 4⌋₊ →
      ‖(∑ ω : Ω, Complex.exp
        (2 * Real.pi * Complex.I * (l * A ω : ℕ) / (u : ℂ))) /
          (Fintype.card Ω : ℂ)‖ ≤ δ ^ 3) :
    (δ / 2) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter (fun ω =>
        ((u * ⌈(A ω : ℚ) / (u : ℚ)⌉₊ - A ω : ℕ) : ℝ) < δ * u)).card : ℝ) := by
  classical
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    let := h
    simp
  | inr h =>
    let := h
    have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    apply ceiling_remainder_count_of_fourier A δ hδ hsmall hscale hdegree
    intro l hl hld
    have hf := hfourier l hl hld
    rw [norm_div, Complex.norm_natCast] at hf
    simpa only [mul_comm] using (div_le_iff₀ hN).mp hf



theorem ceiling_remainder_count_of_character_expect {u : ℕ} [NeZero u]
    {Ω : Type*} [Fintype Ω] (A : Ω → ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 65536) (hscale : 128 ≤ δ * u)
    (hdegree : ⌊1 / (64 * δ ^ 3)⌋₊ ≤ u)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊1 / δ ^ 4⌋₊ →
      ‖𝔼 ω : Ω, ZMod.stdAddChar ((l : ZMod u) * (A ω : ZMod u))‖ ≤ δ ^ 3) :
    (δ / 2) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter (fun ω =>
        ((u * ⌈(A ω : ℚ) / (u : ℚ)⌉₊ - A ω : ℕ) : ℝ) < δ * u)).card : ℝ) := by
  classical
  apply ceiling_remainder_count_of_fourier_average A δ hδ hsmall hscale hdegree
  intro l hl hld
  simpa only [Fintype.expect_eq_sum_div_card, stdAddChar_nat_product_phase] using
    hfourier l hl hld



theorem ceiling_remainder_count_of_character_expect_automatic {u : ℕ} [NeZero u]
    {Ω : Type*} [Fintype Ω] (A : Ω → ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 65536)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊1 / δ ^ 4⌋₊ →
      ‖𝔼 ω : Ω, ZMod.stdAddChar ((l : ZMod u) * (A ω : ZMod u))‖ ≤ δ ^ 3) :
    (δ / 2) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter (fun ω =>
        ((u * ⌈(A ω : ℚ) / (u : ℚ)⌉₊ - A ω : ℕ) : ℝ) < δ * u)).card : ℝ) := by
  classical
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    let := h
    simp
  | inr h =>
    let := h
    have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    have hc := CyclicSmoothing.cyclic_small_interval_of_fourier_automatic
      (fun ω => -(A ω : ZMod u)) δ hδ hsmall
      (fun l hl hld => by
        rw [norm_neg_residue_fourier_eq]
        have hf := hfourier l hl hld
        simp only [Fintype.expect_eq_sum_div_card, stdAddChar_nat_product_phase,
          norm_div, Complex.norm_natCast] at hf
        simpa only [mul_comm] using (div_le_iff₀ hN).mp hf)
    simpa only [ceiling_remainder_eq_neg_cast_val] using hc

end Problem337

end

end OAI






namespace OAI
noncomputable section
open scoped BigOperators
open Filter

namespace Problem337



def residueFourierAverage {Ω : Type*} [Fintype Ω]
    (A : Ω → ℕ) (u l : ℕ) : ℂ :=
  (∑ ω : Ω, Complex.exp
    (2 * Real.pi * Complex.I * (l * A ω : ℕ) / (u : ℂ))) /
      (Fintype.card Ω : ℂ)



theorem ceiling_remainder_count_of_exp_average {u : ℕ} [NeZero u]
    {Ω : Type*} [Fintype Ω] (A : Ω → ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 65536)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊1 / δ ^ 4⌋₊ →
      ‖residueFourierAverage A u l‖ ≤ δ ^ 3) :
    (δ / 2) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter (fun ω =>
        ((u * ⌈(A ω : ℚ) / (u : ℚ)⌉₊ - A ω : ℕ) : ℝ) < δ * u)).card : ℝ) := by
  apply ceiling_remainder_count_of_character_expect_automatic A δ hδ hsmall
  intro l hl hld
  simpa only [Fintype.expect_eq_sum_div_card, stdAddChar_nat_product_phase,
    residueFourierAverage] using hfourier l hl hld


def highResidueExceptions {Ω : Type*} [Fintype Ω]
    (U : Finset ℕ) (A : Ω → ℕ) (m : ℝ) : Finset ℕ := by
  classical
  exact U.filter (fun u => ∃ l ∈ Finset.Icc 1 ⌊Real.exp (m / 2500)⌋₊,
    Real.exp (-3 * m / 10000) < ‖residueFourierAverage A u l‖)



theorem highResidueExceptions_card_bound {Ω : Type*} [Fintype Ω]
    (U : Finset ℕ) (A : Ω → ℕ) (m X : ℝ) (hX : 0 ≤ X)
    (hmoment : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊Real.exp (m / 2500)⌋₊ →
      (∑ u ∈ U, ‖residueFourierAverage A u l‖ ^ 2) ≤ X * Real.exp (-m / 100)) :
    ((highResidueExceptions U A m).card : ℝ) ≤ X * Real.exp (-9 * m / 1000) := by
  classical
  have hmarkov := card_exists_large_norm_le_of_moments U
    (Finset.Icc 1 ⌊Real.exp (m / 2500)⌋₊) (residueFourierAverage A)
    (Real.exp (-3 * m / 10000)) (X * Real.exp (-m / 100))
    (Real.exp_pos _) (fun l hl => hmoment l (Finset.mem_Icc.mp hl).1
      (Finset.mem_Icc.mp hl).2)
  have hcard : ((Finset.Icc 1 ⌊Real.exp (m / 2500)⌋₊).card : ℝ) ≤
      Real.exp (m / 2500) := by
    simpa using Nat.floor_le (Real.exp_pos (m / 2500)).le
  calc
    ((highResidueExceptions U A m).card : ℝ) ≤
        ((Finset.Icc 1 ⌊Real.exp (m / 2500)⌋₊).card : ℝ) *
          (X * Real.exp (-m / 100)) / Real.exp (-3 * m / 10000) ^ 2 := by
      apply le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hmarkov
      intro u hu
      simpa only [highResidueExceptions, Finset.mem_filter] using hu
    _ ≤ Real.exp (m / 2500) * (X * Real.exp (-m / 100)) /
        Real.exp (-3 * m / 10000) ^ 2 := by gcongr
    _ = X * Real.exp (-9 * m / 1000) := by
      have he : Real.exp (m / 2500) * Real.exp (-m / 100) /
          Real.exp (-3 * m / 10000) ^ 2 = Real.exp (-9 * m / 1000) := by
        rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_sub]
        congr 1
        ring
      calc
        _ = X * (Real.exp (m / 2500) * Real.exp (-m / 100) /
            Real.exp (-3 * m / 10000) ^ 2) := by ring
        _ = _ := by rw [he]



theorem highResidueExceptions_fourier {Ω : Type*} [Fintype Ω]
    (U : Finset ℕ) (A : Ω → ℕ) (m : ℝ) {u : ℕ}
    (hu : u ∈ U) (hgood : u ∉ highResidueExceptions U A m) :
    ∀ l : ℕ, 1 ≤ l → l ≤ ⌊1 / Real.exp (-m / 10000) ^ 4⌋₊ →
      ‖residueFourierAverage A u l‖ ≤ Real.exp (-m / 10000) ^ 3 := by
  classical
  have hfreq : 1 / Real.exp (-m / 10000) ^ 4 = Real.exp (m / 2500) := by
    rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]
    congr 1
    ring
  have hthreshold : Real.exp (-m / 10000) ^ 3 = Real.exp (-3 * m / 10000) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  intro l hl hld
  rw [hthreshold]
  apply le_of_not_gt
  intro hlarge
  apply hgood
  simp only [highResidueExceptions, Finset.mem_filter]
  exact ⟨hu, l, Finset.mem_Icc.mpr ⟨hl, by simpa [hfreq] using hld⟩, hlarge⟩




theorem high_level_residues_of_second_moments {Ω : Type*} [Fintype Ω]
    (U : Finset ℕ) (A : Ω → ℕ) (m X : ℝ)
    (hm : 0 ≤ m) (hX : 0 ≤ X)
    (hsmall : Real.exp (-m / 10000) ≤ 1 / 65536)
    (hupos : ∀ u ∈ U, 0 < u) (hubound : ∀ u ∈ U, (u : ℝ) ≤ X)
    (hmoment : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊Real.exp (m / 2500)⌋₊ →
      (∑ u ∈ U, ‖residueFourierAverage A u l‖ ^ 2) ≤ X * Real.exp (-m / 100)) :
    ∃ E : Finset ℕ, E ⊆ U ∧ (E.card : ℝ) ≤ X * Real.exp (-m / 1000) ∧
      ∀ u ∈ U, u ∉ E →
        (Real.exp (-m / 10000) / 2) * (Fintype.card Ω : ℝ) ≤
          ((Finset.univ.filter (fun ω =>
            ((u * ⌈(A ω : ℚ) / (u : ℚ)⌉₊ - A ω : ℕ) : ℝ) ≤
              Real.exp (-m / 10000) * X)).card : ℝ) := by
  classical
  refine ⟨highResidueExceptions U A m, ?_, ?_, ?_⟩
  · intro u hu
    simp only [highResidueExceptions, Finset.mem_filter] at hu
    exact hu.1
  · exact (highResidueExceptions_card_bound U A m X hX hmoment).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hX)
  · intro u hu hgood
    let : NeZero u := ⟨Nat.ne_of_gt (hupos u hu)⟩
    have hc := ceiling_remainder_count_of_exp_average A (Real.exp (-m / 10000))
      (Real.exp_pos _) hsmall (highResidueExceptions_fourier U A m hu hgood)
    apply hc.trans
    exact_mod_cast Finset.card_le_card (show
      Finset.univ.filter (fun ω =>
        ((u * ⌈(A ω : ℚ) / (u : ℚ)⌉₊ - A ω : ℕ) : ℝ) <
          Real.exp (-m / 10000) * u) ⊆
      Finset.univ.filter (fun ω =>
        ((u * ⌈(A ω : ℚ) / (u : ℚ)⌉₊ - A ω : ℕ) : ℝ) ≤
          Real.exp (-m / 10000) * X) from by
        intro ω hω
        obtain ⟨hω, hrem⟩ := Finset.mem_filter.mp hω
        exact Finset.mem_filter.mpr ⟨hω, hrem.le.trans
          (mul_le_mul_of_nonneg_left (hubound u hu) (Real.exp_pos _).le)⟩)



theorem rational_ceiling_residue_lt_iff_fract_lt (u A : ℕ) (hu : 0 < u) (δ : ℝ) :
    ((u * ⌈(A : ℚ) / (u : ℚ)⌉₊ - A : ℕ) : ℝ) < δ * u ↔
      Int.fract (-(A : ℝ) / u) < δ := by
  let : NeZero u := ⟨Nat.ne_of_gt hu⟩
  rw [ceiling_remainder_eq_neg_cast_val,
    ← natural_ceil_residue_eq_neg_zmod_val u A hu]
  obtain ⟨_, heq, hlt⟩ := natural_ceil_residue_spec u A hu
  exact residue_lt_iff_fract_lt hlt heq δ


theorem fractional_residue_count_of_exp_average {Ω : Type*} [Fintype Ω]
    (A : Ω → ℕ) (u : ℕ) (hu : 0 < u) (δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 65536)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊1 / δ ^ 4⌋₊ →
      ‖residueFourierAverage A u l‖ ≤ δ ^ 3) :
    (δ / 2) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter (fun ω => Int.fract (-(A ω : ℝ) / u) < δ)).card : ℝ) := by
  let : NeZero u := ⟨Nat.ne_of_gt hu⟩
  have hc := ceiling_remainder_count_of_exp_average A δ hδ hsmall hfourier
  simpa only [rational_ceiling_residue_lt_iff_fract_lt u _ hu δ] using hc




theorem high_level_fractional_residues_of_second_moments
    {Ω : Type*} [Fintype Ω] (U : Finset ℕ) (A : Ω → ℕ) (m X : ℝ)
    (hm : 0 ≤ m) (hX : 0 ≤ X)
    (hsmall : Real.exp (-m / 10000) ≤ 1 / 65536)
    (hupos : ∀ u ∈ U, 0 < u)
    (hmoment : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊Real.exp (m / 2500)⌋₊ →
      (∑ u ∈ U, ‖residueFourierAverage A u l‖ ^ 2) ≤ X * Real.exp (-m / 100)) :
    ∃ E : Finset ℕ, E ⊆ U ∧ (E.card : ℝ) ≤ X * Real.exp (-m / 1000) ∧
      ∀ u ∈ U, u ∉ E →
        (Real.exp (-m / 10000) / 2) * (Fintype.card Ω : ℝ) ≤
          ((Finset.univ.filter (fun ω =>
            Int.fract (-(A ω : ℝ) / u) < Real.exp (-m / 10000))).card : ℝ) := by
  classical
  refine ⟨highResidueExceptions U A m, ?_, ?_, ?_⟩
  · intro u hu
    simp only [highResidueExceptions, Finset.mem_filter] at hu
    exact hu.1
  · exact (highResidueExceptions_card_bound U A m X hX hmoment).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hX)
  · intro u hu hgood
    exact fractional_residue_count_of_exp_average A u (hupos u hu)
      (Real.exp (-m / 10000)) (Real.exp_pos _) hsmall
      (highResidueExceptions_fourier U A m hu hgood)



theorem high_level_fractional_residues_finset
    {ι : Type*} (T : Finset ι) (A : ι → ℕ) (U : Finset ℕ) (m X : ℝ)
    (hm : 0 ≤ m) (hX : 0 ≤ X)
    (hsmall : Real.exp (-m / 10000) ≤ 1 / 65536)
    (hupos : ∀ u ∈ U, 0 < u)
    (hmoment : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊Real.exp (m / 2500)⌋₊ →
      (∑ u ∈ U, ‖(∑ i ∈ T, Complex.exp
        (2 * Real.pi * Complex.I * (l * A i : ℕ) / (u : ℂ))) /
          (T.card : ℂ)‖ ^ 2) ≤ X * Real.exp (-m / 100)) :
    ∃ E : Finset ℕ, E ⊆ U ∧ (E.card : ℝ) ≤ X * Real.exp (-m / 1000) ∧
      ∀ u ∈ U, u ∉ E →
        (Real.exp (-m / 10000) / 2) * (T.card : ℝ) ≤
          ((T.filter (fun i =>
            Int.fract (-(A i : ℝ) / u) < Real.exp (-m / 10000))).card : ℝ) := by
  classical
  have he (u l : ℕ) : residueFourierAverage (fun i : T => A i) u l =
      (∑ i ∈ T, Complex.exp
        (2 * Real.pi * Complex.I * (l * A i : ℕ) / (u : ℂ))) /
          (T.card : ℂ) := by
    unfold residueFourierAverage
    rw [Finset.sum_coe_sort T (fun i => Complex.exp
      (2 * Real.pi * Complex.I * (l * A i : ℕ) / (u : ℂ))), Fintype.card_coe]
  obtain ⟨E, hEU, hEc, hE⟩ := high_level_fractional_residues_of_second_moments
    U (fun i : T => A i) m X hm hX hsmall hupos (by
      intro l hl hlH
      simpa only [he] using hmoment l hl hlH)
  refine ⟨E, hEU, hEc, ?_⟩
  intro u hu hgood
  have hcard : (Finset.univ.filter (fun i : T =>
      Int.fract (-(A i : ℝ) / u) < Real.exp (-m / 10000))).card =
      (T.filter (fun i => Int.fract (-(A i : ℝ) / u) < Real.exp (-m / 10000))).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Finset.sum_coe_sort T (fun i =>
      if Int.fract (-(A i : ℝ) / u) < Real.exp (-m / 10000) then 1 else 0)
  simpa only [Fintype.card_coe, hcard] using hE u hu hgood



theorem eventually_high_residue_localization_scale :
    ∀ᶠ S : ℝ in atTop,
      Real.exp (-(ResidueLevels.scale S : ℝ) / 10000) ≤ 1 / 65536 := by
  have ht : Tendsto
      (fun S : ℝ => Real.exp (-((ResidueLevels.scale S : ℝ) / 10000)))
      atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (ResidueLevels.tendsto_scale.atTop_div_const (by norm_num))
  have he := ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 65536))
  filter_upwards [he] with S hS
  simpa only [neg_div] using hS.le

end Problem337

end

end OAI





namespace OAI
noncomputable section
open scoped BigOperators
open Filter

namespace Problem337



theorem eventually_high_residue_scale_window :
    ∀ᶠ S : ℝ in atTop, ∀ m : ℝ, S / (2 * Real.log S) ≤ m →
      0 ≤ m ∧ Real.exp (-m / 10000) ≤ 1 / 65536 := by
  have ht : Tendsto (fun S : ℝ => S / (2 * Real.log S)) atTop atTop := by
    convert ResidueLevels.tendsto_div_log.atTop_div_const
      (by norm_num : (0 : ℝ) < 2) using 1
    funext S
    ring
  have he : Tendsto
      (fun S : ℝ => Real.exp (-((S / (2 * Real.log S)) / 10000)))
      atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (ht.atTop_div_const (by norm_num))
  filter_upwards [ht.eventually (eventually_ge_atTop (0 : ℝ)),
    he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 65536))] with S hS hsmall
  intro m hm
  refine ⟨hS.trans hm, ?_⟩
  apply le_trans _ hsmall.le
  apply Real.exp_le_exp.mpr
  linarith



theorem natural_product_phase_eq_differencing (l C t u : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (l * (C * t) : ℕ) / (u : ℂ)) =
      differencingPhase ((l : ℝ) * C * t / (u : ℝ)) := by
  unfold differencingPhase
  congr 1
  push_cast
  ring





theorem deterministic_high_residue_distribution (D : ℝ) (hD : 255 ≤ D) :
    ∀ᶠ S : ℝ in atTop, ∀ (m X : ℝ) (C : ℕ),
      S / (2 * Real.log S) ≤ m → m ≤ S / Real.log S →
      Real.exp S ≤ X → X ≤ Real.exp (D * S / 4) →
      Real.exp (D * S) ≤ (C : ℝ) → (C : ℝ) ≤ Real.exp (2 * D * S) →
      ∀ {ι : Type*} (T : Finset ι) (t : ι → ℕ),
        Set.InjOn t (T : Set ι) →
        Real.exp (Real.log 2 * m) ≤ (T.card : ℝ) →
        (∀ i ∈ T, (t i : ℝ) ≤ Real.exp (101 * S)) →
        ∃ E : Finset ℕ,
          E ⊆ Finset.Icc (⌊Real.exp (-m / 10000) * X⌋₊ + 1) ⌊X⌋₊ ∧
          (E.card : ℝ) ≤ X * Real.exp (-m / 1000) ∧
          ∀ u ∈ Finset.Icc (⌊Real.exp (-m / 10000) * X⌋₊ + 1) ⌊X⌋₊,
            u ∉ E →
            Real.exp (-m / 10000) * (T.card : ℝ) / 2 ≤
              ((T.filter (fun i => Int.fract (-((C * t i : ℕ) : ℝ) / u) <
                Real.exp (-m / 10000))).card : ℝ) := by
  obtain ⟨A, c, hA, hc, hmean⟩ := deterministic_mean_two_errors D hD
  have hlogtwo : (1 / 100 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  filter_upwards [hmean, ResidueLevels.eventually_exp_absorb_real_scale
      (a := 1 / 100) (b := Real.log 2) (c := c) (C := A) hlogtwo hc hA.le,
    eventually_high_residue_scale_window, eventually_ge_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with S hmean habs hscale hS hlog
  intro m X C hmlo hmhi hXlo hXhi hClo hChi ι T t ht hcard hsize
  have hX : 0 ≤ X := (Real.exp_pos S).le.trans hXlo
  have hmS : m ≤ S := by
    apply hmhi.trans
    apply (div_le_iff₀ (by linarith : 0 < Real.log S)).mpr
    nlinarith
  obtain ⟨hm, hsmall⟩ := hscale m hmlo
  have hbound := high_level_fractional_residues_finset T (fun i => C * t i)
    (Finset.Icc (⌊Real.exp (-m / 10000) * X⌋₊ + 1) ⌊X⌋₊) m X hm hX hsmall
    (by intro u hu; have := (Finset.mem_Icc.mp hu).1; omega) (by
      intro l hl hlH
      have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
      have hlup : (l : ℝ) ≤ Real.exp (m / 2500) :=
        (Nat.cast_le.mpr hlH).trans (Nat.floor_le (Real.exp_pos _).le)
      have hmoment := hmean m X C l hmS hXlo hXhi hClo hChi hlR hlup
        T t ht hcard hsize
      simp only [natural_product_phase_eq_differencing]
      apply hmoment.trans
      have ha := mul_le_mul_of_nonneg_left (habs m hmlo hmhi) hX
      simpa only [show -(1 / 100 : ℝ) * m = -m / 100 by ring] using ha)
  obtain ⟨E, hEU, hEc, hE⟩ := hbound
  refine ⟨E, hEU, hEc, ?_⟩
  intro u hu hgood
  simpa only [div_mul_eq_mul_div] using hE u hu hgood

end Problem337

end

end OAI



namespace OAI
noncomputable section
open Filter
open scoped Topology

namespace Problem337.FejerParameters

lemma exp_neg_cube (t : ℝ) : Real.exp (-t) ^ 3 = Real.exp (-3 * t) := by
  rw [← Real.exp_nat_mul]
  congr 1
  norm_num

lemma exp_neg_inv_fourth (t : ℝ) : 1 / Real.exp (-t) ^ 4 = Real.exp (4 * t) := by
  rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]
  congr 1
  norm_num



lemma eventually_fejer_exponential_parameters (η : ℝ) (hη : 0 < η) :
    ∀ᶠ w : ℝ in atTop,
      0 < Real.exp (-η * w) ∧
      Real.exp (-η * w) ≤ 1 / 65536 ∧
      Real.exp (-η * w) ^ 3 = Real.exp (-3 * η * w) ∧
      1 / Real.exp (-η * w) ^ 4 = Real.exp (4 * η * w) := by
  filter_upwards [eventually_ge_atTop (Real.log 65536 / η)] with w hw
  have hmul : Real.log 65536 ≤ η * w := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hw
  have hsmall : Real.exp (-η * w) ≤ 1 / 65536 := by
    calc
      Real.exp (-η * w) ≤ Real.exp (-Real.log 65536) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 65536 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  refine ⟨Real.exp_pos _, hsmall, ?_, ?_⟩
  · rw [show -η * w = -(η * w) by ring,
      show -3 * η * w = -3 * (η * w) by ring]
    exact exp_neg_cube (η * w)
  · rw [show -η * w = -(η * w) by ring,
      show 4 * η * w = 4 * (η * w) by ring]
    exact exp_neg_inv_fourth (η * w)



lemma eventually_fejer_budget_general (η : ℝ) (hη : 0 < η) (hη3 : η ≤ 1 / 3) :
    ∀ᶠ w : ℝ in atTop, ∀ q : ℕ, w ≤ Real.log (q : ℝ) →
      Real.exp (-η * w) ≤ 1 / 65536 ∧
      128 ≤ Real.exp (-η * w) * (q : ℝ) ∧
      ⌊1 / (64 * Real.exp (-η * w) ^ 3)⌋₊ ≤ q := by
  have hη1 : 0 < 1 - η := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (Real.log 65536 / η),
    eventually_ge_atTop (Real.log 128 / (1 - η))] with w hw1 hwsmall hwlarge
  intro q hwq
  have hw0 : 0 ≤ w := by linarith
  have hq : 0 < q := by
    by_contra h
    have hq0 : q = 0 := by omega
    simp only [hq0, Nat.cast_zero, Real.log_zero] at hwq
    linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hexpw : Real.exp w ≤ (q : ℝ) := by
    calc
      Real.exp w ≤ Real.exp (Real.log (q : ℝ)) := Real.exp_le_exp.mpr hwq
      _ = _ := Real.exp_log hqR
  have hδpos : 0 < Real.exp (-η * w) := Real.exp_pos _
  have hsmall : Real.exp (-η * w) ≤ 1 / 65536 := by
    have hmul : Real.log 65536 ≤ η * w := by
      simpa only [mul_comm] using (div_le_iff₀ hη).mp hwsmall
    calc
      Real.exp (-η * w) ≤ Real.exp (-Real.log 65536) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 65536 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hlarge : 128 ≤ Real.exp (-η * w) * (q : ℝ) := by
    have hmul : Real.log 128 ≤ (1 - η) * w := by
      simpa only [mul_comm] using (div_le_iff₀ hη1).mp hwlarge
    calc
      (128 : ℝ) = Real.exp (Real.log 128) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((1 - η) * w) := Real.exp_le_exp.mpr hmul
      _ = Real.exp (-η * w) * Real.exp w := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-η * w) * (q : ℝ) :=
        mul_le_mul_of_nonneg_left hexpw hδpos.le
  have hprod : 1 ≤ Real.exp (-η * w) ^ 3 * Real.exp w := by
    calc
      (1 : ℝ) ≤ Real.exp ((1 - 3 * η) * w) :=
        Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) hw0)
      _ = Real.exp (-η * w) ^ 3 * Real.exp w := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        norm_num
        ring
  have hdegree : 1 / (64 * Real.exp (-η * w) ^ 3) ≤ Real.exp w := by
    apply (div_le_iff₀ (by positivity : 0 < 64 * Real.exp (-η * w) ^ 3)).mpr
    nlinarith
  exact ⟨hsmall, hlarge, Nat.floor_le_of_le (hdegree.trans hexpw)⟩


lemma eventually_fejer_budget :
    ∀ᶠ w : ℝ in atTop, ∀ q : ℕ, w ≤ Real.log (q : ℝ) →
      Real.exp (-(1 / 10000 : ℝ) * w) ≤ 1 / 65536 ∧
      128 ≤ Real.exp (-(1 / 10000 : ℝ) * w) * (q : ℝ) ∧
      ⌊1 / (64 * Real.exp (-(1 / 10000 : ℝ) * w) ^ 3)⌋₊ ≤ q := by
  exact eventually_fejer_budget_general (1 / 10000) (by norm_num) (by norm_num)

end Problem337.FejerParameters

end

end OAI






namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.RandomProducts



def sampledRemainder {m : ℕ} {P : Finset ℕ}
    (p : (Fin m × Bool) → P) (u : ℕ) (I : Fin m → Bool) : ℕ :=
  u * ⌈(sampledProduct p I : ℚ) / (u : ℚ)⌉₊ - sampledProduct p I



theorem sampled_remainder_count_of_fourier {m : ℕ} {P : Finset ℕ}
    (p : (Fin m × Bool) → P) (u : ℕ) (hu : 0 < u) (w : ℝ)
    (hw : 10000 * Real.log 65536 ≤ w)
    (hfourier : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊Real.exp (4 * w / 10000)⌋₊ →
      ‖sampledMean p u l‖ ≤ Real.exp (-3 * w / 10000)) :
    (Real.exp (-w / 10000) / 2) * (2 : ℝ) ^ m ≤
      ((Finset.univ.filter (fun I : Fin m → Bool =>
        (sampledRemainder p u I : ℝ) < Real.exp (-w / 10000) * u)).card : ℝ) := by
  classical
  let : NeZero u := ⟨Nat.ne_of_gt hu⟩
  have hsmall : Real.exp (-w / 10000) ≤ 1 / 65536 := by
    calc
      Real.exp (-w / 10000) ≤ Real.exp (-Real.log 65536) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hcube : Real.exp (-w / 10000) ^ 3 = Real.exp (-3 * w / 10000) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hfourth : 1 / Real.exp (-w / 10000) ^ 4 = Real.exp (4 * w / 10000) := by
    rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]
    congr 1
    norm_num
    ring
  have h := ceiling_remainder_count_of_character_expect_automatic
    (sampledProduct p) (Real.exp (-w / 10000)) (Real.exp_pos _) hsmall
    (fun l hl hlH => by
      rw [hfourth] at hlH
      rw [hcube]
      simpa only [sampledMean_eq, sampledPhase, Nat.cast_mul] using hfourier l hl hlH)
  convert h using 1 <;> simp [sampledRemainder]
  congr 1



theorem exists_sampled_terminal_remainder {m : ℕ} {P : Finset ℕ}
    (p : (Fin m × Bool) → P) (u : ℕ) (hu : 0 < u)
    (hw : 10000 * Real.log 65536 ≤ Real.log (u : ℝ))
    (hfourier : ∀ l : ℕ, 1 ≤ l →
      l ≤ ⌊Real.exp (4 * Real.log (u : ℝ) / 10000)⌋₊ →
      ‖sampledMean p u l‖ ≤ Real.exp (-3 * Real.log (u : ℝ) / 10000)) :
    ∃ I : Fin m → Bool,
      (sampledRemainder p u I : ℝ) < (u : ℝ) ^ (9999 / 10000 : ℝ) := by
  classical
  have h := sampled_remainder_count_of_fourier p u hu (Real.log (u : ℝ)) hw hfourier
  have hc : 0 < (Finset.univ.filter (fun I : Fin m → Bool =>
      (sampledRemainder p u I : ℝ) <
        Real.exp (-Real.log (u : ℝ) / 10000) * u)).card := by
    have hpos : (0 : ℝ) < (Real.exp (-Real.log (u : ℝ) / 10000) / 2) * (2 : ℝ) ^ m := by positivity
    exact_mod_cast hpos.trans_le h
  obtain ⟨I, hI⟩ := Finset.card_pos.mp hc
  refine ⟨I, ?_⟩
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hpower : Real.exp (-Real.log (u : ℝ) / 10000) * u =
      (u : ℝ) ^ (9999 / 10000 : ℝ) := by
    conv_lhs => rhs; rw [← Real.exp_log huR]
    rw [← Real.exp_add, Real.rpow_def_of_pos huR]
    congr 1
    ring
  simpa only [hpower] using (Finset.mem_filter.mp hI).2



def residueFrequencies (w : ℝ) : Finset ℕ :=
  Finset.Icc 1 ⌊Real.exp (4 * w / 10000)⌋₊




set_option maxRecDepth 8192 in
theorem exists_common_sampled_residue_realization :
    ∃ N : ℕ, ∀ (S : ℝ) (P : Finset ℕ) (J : Type)
      (tests : Finset J) (level : J → Finset ℕ) (X : J → ℝ)
      (terminal : Finset ℕ),
      3 ≤ S →
      (∀ p ∈ P, Nat.Prime p) →
      (∀ p ∈ P, S ^ 100 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S ^ 101) →
      S ^ 99 ≤ (P.card : ℝ) →
      500000 ≤ (blockLength S : ℝ) →
      10000 * Real.log 65536 ≤ (blockLength S : ℝ) →
      (tests.card : ℝ) ≤ (blockLength S : ℝ) →
      (∀ j ∈ tests, 0 < X j) →
      (∀ j ∈ tests, ((level j).card : ℝ) ≤ X j) →
      (∀ j ∈ tests, ∀ u ∈ level j, 0 < u ∧ (u : ℝ) ≤ X j ∧
        100000 * Real.log S ≤ Real.log (u : ℝ) ∧ Real.log (u : ℝ) ≤ S ∧
        (9999 / 10000 : ℝ) * (blockLength S : ℝ) ≤ Real.log (u : ℝ)) →
      (∀ u ∈ terminal, max N 1 ≤ u ∧
        100000 * Real.log S ≤ Real.log (u : ℝ) ∧
        Real.log (u : ℝ) ≤ min (blockLength S : ℝ) S ∧
        10000 * Real.log 65536 ≤ Real.log (u : ℝ)) →
      ∃ (f : Fin 1000 → ((Fin (blockLength S) × Bool) → P))
        (exceptional : J → Finset ℕ),
        (∀ j ∈ tests, exceptional j ⊆ level j ∧
          ((exceptional j).card : ℝ) ≤ X j * Real.exp (-(blockLength S : ℝ) / 1000) ∧
          ∀ u ∈ level j, u ∉ exceptional j →
            (Real.exp (-(blockLength S : ℝ) / 10000) / 2) *
                (2 : ℝ) ^ blockLength S ≤
              ((Finset.univ.filter (fun I : Fin (blockLength S) → Bool =>
                (sampledRemainder (f 0) u I : ℝ) ≤
                  Real.exp (-(blockLength S : ℝ) / 10000) * X j)).card : ℝ)) ∧
        ∀ u ∈ terminal, ∃ i : Fin 1000, ∃ I : Fin (blockLength S) → Bool,
          (sampledRemainder (f i) u I : ℝ) < (u : ℝ) ^ (9999 / 10000 : ℝ) := by
  classical
  obtain ⟨N, hN⟩ := exists_common_sampled_realization
  refine ⟨N, ?_⟩
  intro S P J tests level X terminal hS hp hi hs hm hsmallm ht hX hlevel hmid hterminal
  have hfreqcard (w : ℝ) : ((residueFrequencies w).card : ℝ) ≤
      Real.exp (4 * w / 10000) := by
    simpa [residueFrequencies] using Nat.floor_le (Real.exp_pos (4 * w / 10000)).le
  have hfreqmem {w : ℝ} {l : ℕ} (hl : l ∈ residueFrequencies w) :
      0 < l ∧ (l : ℝ) ≤ Real.exp (4 * w / 10000) := by
    obtain ⟨hl1, hlH⟩ := Finset.mem_Icc.mp hl
    exact ⟨hl1, (Nat.cast_le.mpr hlH).trans (Nat.floor_le (Real.exp_pos _).le)⟩
  have hmiddlefreq : ∀ j ∈ tests, ∀ u ∈ level j,
      ∀ l ∈ residueFrequencies (blockLength S : ℝ), 0 < l ∧
        (l : ℝ) ≤ Real.exp (min (blockLength S : ℝ) (Real.log (u : ℝ)) / 200) := by
    intro j hj u hu l hl
    obtain ⟨hl0, hlbound⟩ := hfreqmem hl
    refine ⟨hl0, hlbound.trans (Real.exp_le_exp.mpr ?_)⟩
    have hmin : (9999 / 10000 : ℝ) * (blockLength S : ℝ) ≤
        min (blockLength S : ℝ) (Real.log (u : ℝ)) :=
      le_min (by have := Nat.cast_nonneg (blockLength S) (α := ℝ); nlinarith) (hmid j hj u hu).2.2.2.2
    linarith
  have hterminalfreq : ∀ u ∈ terminal,
      ∀ l ∈ residueFrequencies (Real.log (u : ℝ)), 0 < l ∧
        (l : ℝ) ≤ Real.exp (Real.log (u : ℝ) / 200) := by
    intro u hu l hl
    obtain ⟨hl0, hlbound⟩ := hfreqmem hl
    refine ⟨hl0, hlbound.trans (Real.exp_le_exp.mpr ?_)⟩
    have hu1 : 1 ≤ u := (le_max_right N 1).trans (hterminal u hu).1
    have hlog : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast hu1)
    linarith
  obtain ⟨f, hmiddle, hterm⟩ := hN S P J tests level X
    (residueFrequencies (blockLength S : ℝ))
    (fun u => residueFrequencies (Real.log (u : ℝ))) terminal
    hS hp hi hs hm ht hX hlevel (hfreqcard _)
    (fun j hj u hu => ⟨(hmid j hj u hu).1, (hmid j hj u hu).2.2⟩)
    hmiddlefreq
    (fun u hu => ⟨(hterminal u hu).1, (hterminal u hu).2.1,
      (hterminal u hu).2.2.1⟩)
    (fun u _ => hfreqcard _) hterminalfreq
  let exceptional : J → Finset ℕ := fun j => (level j).filter (fun u =>
    ∃ l ∈ residueFrequencies (blockLength S : ℝ),
      Real.exp (-3 * (blockLength S : ℝ) / 10000) < ‖sampledMean (f 0) u l‖)
  refine ⟨f, exceptional, ?_, ?_⟩
  · intro j hj
    refine ⟨Finset.filter_subset _ _, hmiddle j hj, ?_⟩
    intro u hu hnot
    have hgood : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊Real.exp (4 * (blockLength S : ℝ) / 10000)⌋₊ →
        ‖sampledMean (f 0) u l‖ ≤ Real.exp (-3 * (blockLength S : ℝ) / 10000) := by
      intro l hl hlH
      by_contra hbad
      apply hnot
      exact Finset.mem_filter.mpr ⟨hu, l, Finset.mem_Icc.mpr ⟨hl, hlH⟩, lt_of_not_ge hbad⟩
    have hcount := sampled_remainder_count_of_fourier (f 0) u (hmid j hj u hu).1
      (blockLength S : ℝ) hsmallm hgood
    apply hcount.trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro I hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (Finset.mem_filter.mp hI).2.le.trans
      (mul_le_mul_of_nonneg_left (hmid j hj u hu).2.1 (Real.exp_pos _).le)
  · intro u hu
    obtain ⟨i, hi⟩ := hterm u hu
    have hu0 : 0 < u := by have := (le_max_right N 1).trans (hterminal u hu).1; omega
    obtain ⟨I, hI⟩ := exists_sampled_terminal_remainder (f i) u hu0
      (hterminal u hu).2.2.2 (fun l hl hlH => hi l (Finset.mem_Icc.mpr ⟨hl, hlH⟩))
    exact ⟨i, I, hI⟩


theorem sampledRemainder_eq_real_ceil {m : ℕ} {P : Finset ℕ}
    (p : (Fin m × Bool) → P) (u : ℕ) (hu : 0 < u) (I : Fin m → Bool) :
    sampledRemainder p u I =
      u * ⌈(sampledProduct p I : ℝ) / u⌉₊ - sampledProduct p I := by
  let : NeZero u := ⟨Nat.ne_of_gt hu⟩
  unfold sampledRemainder
  rw [ceiling_remainder_eq_neg_cast_val,
    natural_ceil_residue_eq_neg_zmod_val u (sampledProduct p I) hu]



theorem sampledRemainder_lt_iff_fract {m : ℕ} {P : Finset ℕ}
    (p : (Fin m × Bool) → P) (u : ℕ) (hu : 0 < u)
    (I : Fin m → Bool) (δ : ℝ) :
    (sampledRemainder p u I : ℝ) < δ * u ↔
      Int.fract (-(sampledProduct p I : ℝ) / u) < δ := by
  have hrem := sampledRemainder_eq_real_ceil p u hu I
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  rw [← natural_ceil_residue_div_eq_fract_neg u (sampledProduct p I) hu, ← hrem]
  exact (div_lt_iff₀ huR).symm




set_option maxRecDepth 8192 in
theorem exists_common_sampled_residue_realization_strict :
    ∃ N : ℕ, ∀ (S : ℝ) (P : Finset ℕ) (J : Type)
      (tests : Finset J) (level : J → Finset ℕ) (X : J → ℝ)
      (terminal : Finset ℕ),
      3 ≤ S →
      (∀ p ∈ P, Nat.Prime p) →
      (∀ p ∈ P, S ^ 100 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S ^ 101) →
      S ^ 99 ≤ (P.card : ℝ) →
      500000 ≤ (blockLength S : ℝ) →
      10000 * Real.log 65536 ≤ (blockLength S : ℝ) →
      (tests.card : ℝ) ≤ (blockLength S : ℝ) →
      (∀ j ∈ tests, 0 < X j) →
      (∀ j ∈ tests, ((level j).card : ℝ) ≤ X j) →
      (∀ j ∈ tests, ∀ u ∈ level j, 0 < u ∧ (u : ℝ) ≤ X j ∧
        100000 * Real.log S ≤ Real.log (u : ℝ) ∧ Real.log (u : ℝ) ≤ S ∧
        (9999 / 10000 : ℝ) * (blockLength S : ℝ) ≤ Real.log (u : ℝ)) →
      (∀ u ∈ terminal, max N 1 ≤ u ∧
        100000 * Real.log S ≤ Real.log (u : ℝ) ∧
        Real.log (u : ℝ) ≤ min (blockLength S : ℝ) S ∧
        10000 * Real.log 65536 ≤ Real.log (u : ℝ)) →
      ∃ (f : Fin 1000 → ((Fin (blockLength S) × Bool) → P))
        (exceptional : J → Finset ℕ),
        (∀ j ∈ tests, exceptional j ⊆ level j ∧
          ((exceptional j).card : ℝ) ≤ X j * Real.exp (-(blockLength S : ℝ) / 1000) ∧
          ∀ u ∈ level j, u ∉ exceptional j →
            (Real.exp (-(blockLength S : ℝ) / 10000) / 2) *
                (2 : ℝ) ^ blockLength S ≤
              ((Finset.univ.filter (fun I : Fin (blockLength S) → Bool =>
                (sampledRemainder (f 0) u I : ℝ) <
                  Real.exp (-(blockLength S : ℝ) / 10000) * u)).card : ℝ)) ∧
        ∀ u ∈ terminal, ∃ i : Fin 1000, ∃ I : Fin (blockLength S) → Bool,
          (sampledRemainder (f i) u I : ℝ) < (u : ℝ) ^ (9999 / 10000 : ℝ) := by
  classical
  obtain ⟨N, hN⟩ := exists_common_sampled_realization
  refine ⟨N, ?_⟩
  intro S P J tests level X terminal hS hp hi hs hm hsmallm ht hX hlevel hmid hterminal
  have hfreqcard (w : ℝ) : ((residueFrequencies w).card : ℝ) ≤
      Real.exp (4 * w / 10000) := by
    simpa [residueFrequencies] using Nat.floor_le (Real.exp_pos (4 * w / 10000)).le
  have hfreqmem {w : ℝ} {l : ℕ} (hl : l ∈ residueFrequencies w) :
      0 < l ∧ (l : ℝ) ≤ Real.exp (4 * w / 10000) := by
    obtain ⟨hl1, hlH⟩ := Finset.mem_Icc.mp hl
    exact ⟨hl1, (Nat.cast_le.mpr hlH).trans (Nat.floor_le (Real.exp_pos _).le)⟩
  have hmiddlefreq : ∀ j ∈ tests, ∀ u ∈ level j,
      ∀ l ∈ residueFrequencies (blockLength S : ℝ), 0 < l ∧
        (l : ℝ) ≤ Real.exp (min (blockLength S : ℝ) (Real.log (u : ℝ)) / 200) := by
    intro j hj u hu l hl
    obtain ⟨hl0, hlbound⟩ := hfreqmem hl
    refine ⟨hl0, hlbound.trans (Real.exp_le_exp.mpr ?_)⟩
    have hmin : (9999 / 10000 : ℝ) * (blockLength S : ℝ) ≤
        min (blockLength S : ℝ) (Real.log (u : ℝ)) :=
      le_min (by have := Nat.cast_nonneg (blockLength S) (α := ℝ); nlinarith) (hmid j hj u hu).2.2.2.2
    linarith
  have hterminalfreq : ∀ u ∈ terminal,
      ∀ l ∈ residueFrequencies (Real.log (u : ℝ)), 0 < l ∧
        (l : ℝ) ≤ Real.exp (Real.log (u : ℝ) / 200) := by
    intro u hu l hl
    obtain ⟨hl0, hlbound⟩ := hfreqmem hl
    refine ⟨hl0, hlbound.trans (Real.exp_le_exp.mpr ?_)⟩
    have hu1 : 1 ≤ u := (le_max_right N 1).trans (hterminal u hu).1
    have hlog : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast hu1)
    linarith
  obtain ⟨f, hmiddle, hterm⟩ := hN S P J tests level X
    (residueFrequencies (blockLength S : ℝ))
    (fun u => residueFrequencies (Real.log (u : ℝ))) terminal
    hS hp hi hs hm ht hX hlevel (hfreqcard _)
    (fun j hj u hu => ⟨(hmid j hj u hu).1, (hmid j hj u hu).2.2⟩)
    hmiddlefreq
    (fun u hu => ⟨(hterminal u hu).1, (hterminal u hu).2.1,
      (hterminal u hu).2.2.1⟩)
    (fun u _ => hfreqcard _) hterminalfreq
  let exceptional : J → Finset ℕ := fun j => (level j).filter (fun u =>
    ∃ l ∈ residueFrequencies (blockLength S : ℝ),
      Real.exp (-3 * (blockLength S : ℝ) / 10000) < ‖sampledMean (f 0) u l‖)
  refine ⟨f, exceptional, ?_, ?_⟩
  · intro j hj
    refine ⟨Finset.filter_subset _ _, hmiddle j hj, ?_⟩
    intro u hu hnot
    have hgood : ∀ l : ℕ, 1 ≤ l → l ≤ ⌊Real.exp (4 * (blockLength S : ℝ) / 10000)⌋₊ →
        ‖sampledMean (f 0) u l‖ ≤ Real.exp (-3 * (blockLength S : ℝ) / 10000) := by
      intro l hl hlH
      by_contra hbad
      apply hnot
      exact Finset.mem_filter.mpr ⟨hu, l, Finset.mem_Icc.mpr ⟨hl, hlH⟩, lt_of_not_ge hbad⟩
    have hcount := sampled_remainder_count_of_fourier (f 0) u (hmid j hj u hu).1
      (blockLength S : ℝ) hsmallm hgood
    exact hcount
  · intro u hu
    obtain ⟨i, hi⟩ := hterm u hu
    have hu0 : 0 < u := by have := (le_max_right N 1).trans (hterminal u hu).1; omega
    obtain ⟨I, hI⟩ := exists_sampled_terminal_remainder (f i) u hu0
      (hterminal u hu).2.2.2 (fun l hl hlH => hi l (Finset.mem_Icc.mpr ⟨hl, hlH⟩))
    exact ⟨i, I, hI⟩

end Problem337.RandomProducts

end

end OAI



namespace OAI
noncomputable section
open Filter

namespace Problem337.GeometricRandomRanges


def cutoff (D S : ℝ) (j : ℕ) : ℝ :=
  ResidueLevels.level (D * S) (ResidueLevels.scale S) (1 / 10000) j


def middleTests (D S : ℝ) : Finset ℕ :=
  (Finset.range (ResidueLevels.depth (D * S) (ResidueLevels.scale S) (1 / 10000))).filter
    (fun j => cutoff D S j ≤ Real.exp S)


def middleLevel (D S : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊cutoff D S j⌋₊).filter
    (fun u => cutoff D S (j + 1) < (u : ℝ))


def terminalRange (S : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.exp (ResidueLevels.scale S)⌋₊).filter
    (fun u => S ^ (100000 : ℝ) < (u : ℝ))




theorem eventually_log_mul_le_scale (K : ℝ) :
    ∀ᶠ S : ℝ in atTop, K * Real.log S ≤ (ResidueLevels.scale S : ℝ) := by
  let C : ℝ := max K 1
  have hC : 0 < C := by dsimp [C]; positivity
  have ht : Tendsto (fun S : ℝ => Real.log S ^ 2 / S) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have heps : 0 < 1 / (2 * C) := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds heps),
    ResidueLevels.eventually_scale_bounds, eventually_gt_atTop (1 : ℝ)] with S hsmall hm hS
  have hSpos : 0 < S := by linarith
  have hlog : 0 < Real.log S := Real.log_pos hS
  have hcross : 2 * C * Real.log S ^ 2 < S := by
    have h := (div_lt_div_iff₀ hSpos (by positivity : 0 < 2 * C)).mp hsmall
    nlinarith
  have hfloor := (div_le_iff₀ (by positivity : 0 < 2 * Real.log S)).mp hm.2.2.1
  have hCle : C * Real.log S ≤ (ResidueLevels.scale S : ℝ) := by
    nlinarith
  exact (mul_le_mul_of_nonneg_right (le_max_left K 1) hlog.le).trans hCle

theorem mem_middleTests {D S : ℝ} {j : ℕ} (hj : j ∈ middleTests D S) :
    j < ResidueLevels.depth (D * S) (ResidueLevels.scale S) (1 / 10000) ∧
      cutoff D S j ≤ Real.exp S := by
  simpa only [middleTests, Finset.mem_filter, Finset.mem_range] using hj

theorem mem_middleLevel {D S : ℝ} {j u : ℕ} (hu : u ∈ middleLevel D S j) :
    0 < u ∧ cutoff D S (j + 1) < (u : ℝ) ∧ (u : ℝ) ≤ cutoff D S j := by
  obtain ⟨huI, hlo⟩ := Finset.mem_filter.mp hu
  obtain ⟨hupos, huhi⟩ := Finset.mem_Icc.mp huI
  refine ⟨hupos, hlo, ?_⟩
  exact (Nat.cast_le.mpr huhi).trans
    (Nat.floor_le (ResidueLevels.level_pos _ _ _ _).le)

theorem middleLevel_card_le (D S : ℝ) (j : ℕ) :
    ((middleLevel D S j).card : ℝ) ≤ cutoff D S j := by
  have hcard : (middleLevel D S j).card ≤ ⌊cutoff D S j⌋₊ := by
    apply le_trans (Finset.card_filter_le _ _)
    simp
  exact (Nat.cast_le.mpr hcard).trans
    (Nat.floor_le (ResidueLevels.level_pos _ _ _ _).le)



theorem middle_log_bounds {D S : ℝ}
    (hm : 0 < (ResidueLevels.scale S : ℝ)) {j u : ℕ}
    (hj : j ∈ middleTests D S) (hu : u ∈ middleLevel D S j) :
    (9999 / 10000 : ℝ) * (ResidueLevels.scale S : ℝ) < Real.log (u : ℝ) ∧
      Real.log (u : ℝ) ≤ S := by
  obtain ⟨hjdepth, hjtop⟩ := mem_middleTests hj
  obtain ⟨hupos, hulow, huhi⟩ := mem_middleLevel hu
  have hur : (0 : ℝ) < u := by exact_mod_cast hupos
  have hbefore := (ResidueLevels.before_depth_iff hm
    (by norm_num : (0 : ℝ) < 1 / 10000) j).mp hjdepth
  have hloglower : D * S - (1 / 10000 : ℝ) * ResidueLevels.scale S * (j + 1 : ℕ) <
      Real.log (u : ℝ) := by
    exact (Real.lt_log_iff_exp_lt hur).mpr hulow
  have hnext : (9999 / 10000 : ℝ) * (ResidueLevels.scale S : ℝ) <
      D * S - (1 / 10000 : ℝ) * ResidueLevels.scale S * (j + 1 : ℕ) := by
    push_cast
    nlinarith
  refine ⟨hnext.trans hloglower, ?_⟩
  exact (Real.log_le_iff_le_exp hur).mpr (huhi.trans hjtop)

set_option maxRecDepth 8192 in
theorem mem_terminalRange {S : ℝ} {u : ℕ} (hu : u ∈ terminalRange S) :
    0 < u ∧ S ^ (100000 : ℝ) < (u : ℝ) ∧
      (u : ℝ) ≤ Real.exp (ResidueLevels.scale S) := by
  obtain ⟨huI, hlo⟩ := Finset.mem_filter.mp hu
  obtain ⟨hupos, huhi⟩ := Finset.mem_Icc.mp huI
  exact ⟨hupos, hlo, (Nat.cast_le.mpr huhi).trans
    (Nat.floor_le (Real.exp_pos _).le)⟩


set_option maxRecDepth 8192 in
theorem terminal_log_bounds {S : ℝ} (hS : 0 < S) {u : ℕ}
    (hu : u ∈ terminalRange S) :
    100000 * Real.log S < Real.log (u : ℝ) ∧
      Real.log (u : ℝ) ≤ (ResidueLevels.scale S : ℝ) := by
  obtain ⟨hupos, hlo, hhi⟩ := mem_terminalRange hu
  have hur : (0 : ℝ) < u := by exact_mod_cast hupos
  constructor
  · have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hS (100000 : ℝ)) hlo
    simpa only [Real.log_rpow hS] using hlog
  · exact (Real.log_le_iff_le_exp hur).mpr hhi




structure SelectionRanges (D S : ℝ) (N : ℕ) : Prop where
  parameter_large : 8 ≤ S
  scale_large : 500000 ≤ (ResidueLevels.scale S : ℝ)
  tests_card : ((middleTests D S).card : ℝ) ≤ (ResidueLevels.scale S : ℝ)
  cutoff_positive : ∀ j ∈ middleTests D S, 0 < cutoff D S j
  level_card : ∀ j ∈ middleTests D S, ((middleLevel D S j).card : ℝ) ≤ cutoff D S j
  middle_window : ∀ j ∈ middleTests D S, ∀ u ∈ middleLevel D S j,
    100000 * Real.log S ≤ Real.log (u : ℝ) ∧ Real.log (u : ℝ) ≤ S ∧
      (9999 / 10000 : ℝ) * (ResidueLevels.scale S : ℝ) ≤ Real.log (u : ℝ)
  terminal_threshold : ∀ u ∈ terminalRange S, N ≤ u
  terminal_window : ∀ u ∈ terminalRange S,
    100000 * Real.log S ≤ Real.log (u : ℝ) ∧
      Real.log (u : ℝ) ≤ (ResidueLevels.scale S : ℝ)




set_option maxRecDepth 8192 in
theorem eventually_selectionRanges (D : ℝ) (hD : 1 ≤ D) (N : ℕ) :
    ∀ᶠ S : ℝ in atTop, SelectionRanges D S N := by
  filter_upwards [ResidueLevels.eventually_scale_bounds,
    ResidueLevels.eventually_depth_log_bound hD (by norm_num : (0 : ℝ) < 1 / 10000)
      (by norm_num : (1 / 10000 : ℝ) ≤ 1),
    eventually_log_mul_le_scale (3 * D / (1 / 10000)),
    eventually_log_mul_le_scale 200000,
    ResidueLevels.tendsto_scale.eventually (eventually_ge_atTop (500000 : ℝ)),
    eventually_ge_atTop (8 : ℝ), eventually_ge_atTop (N : ℝ)]
    with S hscale hdepth hcount hlogscale hlarge hS8 hN
  have hS : 1 < S := by linarith
  have hm : 0 < (ResidueLevels.scale S : ℝ) := by linarith
  have hlog : 0 ≤ Real.log S := (Real.log_pos hS).le
  refine ⟨hS8, hlarge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcard : (middleTests D S).card ≤
        ResidueLevels.depth (D * S) (ResidueLevels.scale S) (1 / 10000) := by
      apply le_trans (Finset.card_filter_le _ _)
      simp
    exact (Nat.cast_le.mpr hcard).trans (hdepth.trans hcount)
  · intro j hj
    exact ResidueLevels.level_pos _ _ _ _
  · intro j hj
    exact middleLevel_card_le D S j
  · intro j hj u hu
    obtain ⟨hlo, hhi⟩ := middle_log_bounds hm hj hu
    exact ⟨by nlinarith, hhi, hlo.le⟩
  · intro u hu
    obtain ⟨_, hlo, _⟩ := mem_terminalRange hu
    have hpow : S ≤ S ^ (100000 : ℝ) :=
      Real.self_le_rpow_of_one_le hS.le (by norm_num)
    have hNu : (N : ℝ) ≤ u := hN.trans (hpow.trans hlo.le)
    exact_mod_cast hNu
  · intro u hu
    obtain ⟨hlo, hhi⟩ := terminal_log_bounds (by linarith : 0 < S) hu
    exact ⟨hlo.le, hhi⟩



theorem mem_middleLevel_iff {D S : ℝ} {j u : ℕ} :
    u ∈ middleLevel D S j ↔
      0 < u ∧ cutoff D S (j + 1) < (u : ℝ) ∧ (u : ℝ) ≤ cutoff D S j := by
  constructor
  · exact mem_middleLevel
  · rintro ⟨hu, hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu, Nat.le_floor hhi⟩, hlo⟩



set_option maxRecDepth 8192 in
theorem mem_terminalRange_iff {S : ℝ} {u : ℕ} :
    u ∈ terminalRange S ↔ 0 < u ∧ S ^ (100000 : ℝ) < (u : ℝ) ∧
      (u : ℝ) ≤ Real.exp (ResidueLevels.scale S) := by
  constructor
  · exact mem_terminalRange
  · rintro ⟨hu, hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu, Nat.le_floor hhi⟩, hlo⟩

theorem mem_middleTests_iff {D S : ℝ} {j : ℕ} :
    j ∈ middleTests D S ↔
      j < ResidueLevels.depth (D * S) (ResidueLevels.scale S) (1 / 10000) ∧
        cutoff D S j ≤ Real.exp S := by
  simp only [middleTests, Finset.mem_filter, Finset.mem_range]

end Problem337.GeometricRandomRanges

end

end OAI




namespace OAI
noncomputable section
open Filter
open scoped BigOperators

namespace Problem337.RandomProducts
open GeometricRandomRanges




set_option maxRecDepth 8192 in
theorem eventually_common_geometric_random_residues (D : ℝ) (hD : 1 ≤ D) :
    ∀ᶠ S : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p) →
      (∀ p ∈ P, S ^ 100 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S ^ 101) →
      S ^ 99 ≤ (P.card : ℝ) →
      ∃ (f : Fin 1000 → ((Fin (blockLength S) × Bool) → P))
        (exceptional : ℕ → Finset ℕ),
        (∀ j ∈ middleTests D S, exceptional j ⊆ middleLevel D S j ∧
          ((exceptional j).card : ℝ) ≤
            cutoff D S j * Real.exp (-(blockLength S : ℝ) / 1000) ∧
          ∀ u ∈ middleLevel D S j, u ∉ exceptional j →
            (Real.exp (-(blockLength S : ℝ) / 10000) / 2) *
                (2 : ℝ) ^ blockLength S ≤
              ((Finset.univ.filter (fun I : Fin (blockLength S) → Bool =>
                (sampledRemainder (f 0) u I : ℝ) ≤ cutoff D S (j + 1))).card : ℝ)) ∧
        ∀ u ∈ terminalRange S, ∃ i : Fin 1000, ∃ I : Fin (blockLength S) → Bool,
          (sampledRemainder (f i) u I : ℝ) < (u : ℝ) ^ (9999 / 10000 : ℝ) := by
  classical
  obtain ⟨N, hN⟩ := exists_common_sampled_residue_realization
  filter_upwards [eventually_selectionRanges D hD (max N 1),
    ResidueLevels.eventually_scale_bounds,
    ResidueLevels.tendsto_scale.eventually
      (eventually_ge_atTop (10000 * Real.log 65536)),
    Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (Real.log 65536 / 10))]
    with S hr hscale hsmallm hlogsmall
  intro P hp hi hs
  have hSpos : 0 < S := by linarith [hr.parameter_large]
  have hlogpos : 0 < Real.log S := by linarith [hscale.1]
  have hmS : (blockLength S : ℝ) ≤ S := by
    have hratio : S / Real.log S ≤ S := by
      apply (div_le_iff₀ hlogpos).mpr
      nlinarith [hscale.1]
    exact hscale.2.2.2.trans hratio
  have hsmallV : 10000 * Real.log 65536 ≤ 100000 * Real.log S := by
    linarith
  obtain ⟨f, exceptional, hmiddle, hterminal⟩ :=
    hN S P ℕ (middleTests D S) (middleLevel D S) (cutoff D S) (terminalRange S)
      (by linarith [hr.parameter_large]) hp hi hs hr.scale_large hsmallm
      hr.tests_card hr.cutoff_positive hr.level_card
      (fun j hj u hu => ⟨(mem_middleLevel hu).1, (mem_middleLevel hu).2.2,
        hr.middle_window j hj u hu⟩)
      (fun u hu => ⟨hr.terminal_threshold u hu, (hr.terminal_window u hu).1,
        le_min (hr.terminal_window u hu).2 ((hr.terminal_window u hu).2.trans hmS),
        hsmallV.trans (hr.terminal_window u hu).1⟩)
  refine ⟨f, exceptional, ?_, hterminal⟩
  intro j hj
  obtain ⟨hsub, hcard, hcount⟩ := hmiddle j hj
  refine ⟨hsub, hcard, ?_⟩
  intro u hu hnot
  have hstep : cutoff D S (j + 1) =
      Real.exp (-(blockLength S : ℝ) / 10000) * cutoff D S j := by
    unfold cutoff
    rw [ResidueLevels.level_succ]
    congr 2
    dsimp [blockLength, ResidueLevels.scale]
    ring
  simpa only [hstep] using hcount u hu hnot



set_option maxRecDepth 8192 in
theorem eventually_common_geometric_random_fractional_residues (D : ℝ) (hD : 1 ≤ D) :
    ∀ᶠ S : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, Nat.Prime p) →
      (∀ p ∈ P, S ^ 100 ≤ (p : ℝ) ∧ (p : ℝ) ≤ S ^ 101) →
      S ^ 99 ≤ (P.card : ℝ) →
      ∃ (f : Fin 1000 → ((Fin (blockLength S) × Bool) → P))
        (exceptional : ℕ → Finset ℕ),
        (∀ j ∈ middleTests D S, exceptional j ⊆ middleLevel D S j ∧
          ((exceptional j).card : ℝ) ≤
            cutoff D S j * Real.exp (-(blockLength S : ℝ) / 1000) ∧
          ∀ u ∈ middleLevel D S j, u ∉ exceptional j →
            (Real.exp (-(blockLength S : ℝ) / 10000) / 2) *
                (2 : ℝ) ^ blockLength S ≤
              ((Finset.univ.filter (fun I : Fin (blockLength S) → Bool =>
                Int.fract (-(sampledProduct (f 0) I : ℝ) / u) <
                  Real.exp (-(blockLength S : ℝ) / 10000))).card : ℝ)) ∧
        ∀ u ∈ terminalRange S, ∃ i : Fin 1000, ∃ I : Fin (blockLength S) → Bool,
          (sampledRemainder (f i) u I : ℝ) < (u : ℝ) ^ (9999 / 10000 : ℝ) := by
  classical
  obtain ⟨N, hN⟩ := exists_common_sampled_residue_realization_strict
  filter_upwards [eventually_selectionRanges D hD (max N 1),
    ResidueLevels.eventually_scale_bounds,
    ResidueLevels.tendsto_scale.eventually
      (eventually_ge_atTop (10000 * Real.log 65536)),
    Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (Real.log 65536 / 10))]
    with S hr hscale hsmallm hlogsmall
  intro P hp hi hs
  have hSpos : 0 < S := by linarith [hr.parameter_large]
  have hlogpos : 0 < Real.log S := by linarith [hscale.1]
  have hmS : (blockLength S : ℝ) ≤ S := by
    have hratio : S / Real.log S ≤ S := by
      apply (div_le_iff₀ hlogpos).mpr
      nlinarith [hscale.1]
    exact hscale.2.2.2.trans hratio
  have hsmallV : 10000 * Real.log 65536 ≤ 100000 * Real.log S := by
    linarith
  obtain ⟨f, exceptional, hmiddle, hterminal⟩ :=
    hN S P ℕ (middleTests D S) (middleLevel D S) (cutoff D S) (terminalRange S)
      (by linarith [hr.parameter_large]) hp hi hs hr.scale_large hsmallm
      hr.tests_card hr.cutoff_positive hr.level_card
      (fun j hj u hu => ⟨(mem_middleLevel hu).1, (mem_middleLevel hu).2.2,
        hr.middle_window j hj u hu⟩)
      (fun u hu => ⟨hr.terminal_threshold u hu, (hr.terminal_window u hu).1,
        le_min (hr.terminal_window u hu).2 ((hr.terminal_window u hu).2.trans hmS),
        hsmallV.trans (hr.terminal_window u hu).1⟩)
  refine ⟨f, exceptional, ?_, hterminal⟩
  intro j hj
  obtain ⟨hsub, hcard, hcount⟩ := hmiddle j hj
  refine ⟨hsub, hcard, ?_⟩
  intro u hu hnot
  simpa only [sampledRemainder_lt_iff_fract (f 0) u (mem_middleLevel hu).1] using
    hcount u hu hnot

end Problem337.RandomProducts

end

end OAI









namespace OAI
noncomputable section

open Filter
open scoped BigOperators

namespace Problem337

open RandomProducts





theorem eventually_common_residue_lists :
    ∀ᶠ S : ℝ in atTop,
      S ^ 99 ≤ ((widePrimePool (S ^ 100)).card : ℝ) ∧
      (∀ q ∈ widePrimePool (S ^ 100),
        Nat.Prime q ∧ S ^ 100 < (q : ℝ) ∧ (q : ℝ) ≤ S ^ 101) ∧
      ∃ t₀ : (Fin (ResidueLevels.scale S) → Bool) → ℕ,
        Function.Injective t₀ ∧
        ∀ f : Fin 1000 →
            ((Fin (ResidueLevels.scale S) × Bool) → widePrimePool (S ^ 100)),
          ∃ M : ℕ, Real.exp S < (M : ℝ) ∧
            (M : ℝ) ≤ Real.exp (RawDensityParameters.DM * S) ∧
            2 ^ TerminalDepth.binaryExponent RawDensityParameters.D₀ S ∣ M ∧
            (∀ I : Fin (ResidueLevels.scale S) → Bool,
              t₀ I ∣ M ∧ 0 < t₀ I ∧ (t₀ I : ℝ) ≤ Real.exp (101 * S)) ∧
            (∀ i (I : Fin (ResidueLevels.scale S) → Bool),
              sampledProduct (f i) I ∣ M ∧ 0 < sampledProduct (f i) I ∧
                (sampledProduct (f i) I : ℝ) ≤ Real.exp (101 * S)) := by
  filter_upwards [eventually_sampled_denominator_certificate] with S hS
  obtain ⟨hsize, hpool, p, hp, hprime, hsubset, hdenominator⟩ := hS
  let t₀ : (Fin (ResidueLevels.scale S) → Bool) → ℕ := fun I =>
    ResidueConstruction.subsetEntry p ((residueWordEquiv (ResidueLevels.scale S)).symm I)
  refine ⟨hsize, hpool, t₀, hsubset.comp (residueWordEquiv _).symm.injective, ?_⟩
  intro f
  obtain ⟨M, hMlo, hMhi, hbinary, hfixed, hsampled⟩ := hdenominator f
  refine ⟨M, hMlo, hMhi, hbinary, ?_, hsampled⟩
  intro I
  exact hfixed ((residueWordEquiv (ResidueLevels.scale S)).symm I)

open RawDensityParameters GeometricDensity in


theorem eventually_geometric_high_residue_lists :
    ∀ᶠ S : ℝ in atTop, ∀ C : ℕ,
      Real.exp (4 * (DM + 2) * S) ≤ (C : ℝ) →
      (C : ℝ) ≤ Real.exp (2 * (4 * (DM + 2)) * S) →
      ∀ t : (Fin (ResidueLevels.scale S) → Bool) → ℕ,
        Function.Injective t →
        (∀ I, (t I : ℝ) ≤ Real.exp (101 * S)) →
        ∃ E : ℕ → Finset ℕ, ∀ j < depth DM η S,
          Real.exp S < cutoff DM η S j →
          ((E j).card : ℝ) ≤ cutoff DM η S j *
              Real.exp (-c * ResidueLevels.scale S) ∧
          ∀ u ∈ Finset.Icc 1 ⌊cutoff DM η S j⌋₊, u ∉ E j →
            cutoff DM η S (j + 1) < (u : ℝ) →
            contraction η S * (2 : ℝ) ^ ResidueLevels.scale S / 2 ≤
              ((Finset.univ.filter (fun I : Fin (ResidueLevels.scale S) → Bool =>
                Int.fract (-((C * t I : ℕ) : ℝ) / u) < contraction η S)).card : ℝ) := by
  classical
  filter_upwards [deterministic_high_residue_distribution (4 * (DM + 2))
      (by norm_num [DM]), ResidueLevels.eventually_scale_bounds,
    eventually_ge_atTop (1 : ℝ)] with S hhigh hscale hS
  intro C hClo hChi t ht hsize
  have hm : (0 : ℝ) < ResidueLevels.scale S := by
    exact_mod_cast (show 0 < ResidueLevels.scale S by omega)
  have hη : 0 < η := eta_pos
  have hrho : Real.exp (-(ResidueLevels.scale S : ℝ) / 10000) = contraction η S := by
    unfold contraction η
    congr 1
    ring
  have herr : Real.exp (-(ResidueLevels.scale S : ℝ) / 1000) =
      Real.exp (-c * ResidueLevels.scale S) := by
    unfold c
    congr 1
    ring
  have hcard : Real.exp (Real.log 2 * (ResidueLevels.scale S : ℝ)) ≤
      ((Finset.univ : Finset (Fin (ResidueLevels.scale S) → Bool)).card : ℝ) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp
  have hlocal : ∀ j : ℕ, ∃ E : Finset ℕ,
      j < depth DM η S → Real.exp S < cutoff DM η S j →
        (E.card : ℝ) ≤ cutoff DM η S j * Real.exp (-c * ResidueLevels.scale S) ∧
        ∀ u ∈ Finset.Icc 1 ⌊cutoff DM η S j⌋₊, u ∉ E →
          cutoff DM η S (j + 1) < (u : ℝ) →
          contraction η S * (2 : ℝ) ^ ResidueLevels.scale S / 2 ≤
            ((Finset.univ.filter (fun I : Fin (ResidueLevels.scale S) → Bool =>
              Int.fract (-((C * t I : ℕ) : ℝ) / u) < contraction η S)).card : ℝ) := by
    intro j
    by_cases hj : j < depth DM η S
    · by_cases hlarge : Real.exp S < cutoff DM η S j
      · have hX : cutoff DM η S j ≤ Real.exp ((4 * (DM + 2)) * S / 4) := by
          have hmono := (ResidueLevels.level_strictAnti
            (A := (DM + 2) * S) hm hη).antitone (Nat.zero_le j)
          simpa only [ResidueLevels.level_zero,
            show 4 * (DM + 2) * S / 4 = (DM + 2) * S by ring] using hmono
        obtain ⟨E, hsub, hEc, hcount⟩ := hhigh (ResidueLevels.scale S)
          (cutoff DM η S j) C hscale.2.2.1 hscale.2.2.2 hlarge.le hX hClo hChi
          Finset.univ t (fun _ _ _ _ heq => ht heq) hcard (fun I _ => hsize I)
        refine ⟨E, fun _ _ => ⟨by simpa only [herr] using hEc, ?_⟩⟩
        intro u hu hnot hunext
        have hstep : cutoff DM η S (j + 1) =
            Real.exp (-(ResidueLevels.scale S : ℝ) / 10000) * cutoff DM η S j := by
          rw [hrho]
          exact ResidueLevels.level_succ _ _ _ j
        have hfloor : ⌊Real.exp (-(ResidueLevels.scale S : ℝ) / 10000) *
            cutoff DM η S j⌋₊ < u := by
          apply (Nat.floor_lt' (by have := (Finset.mem_Icc.mp hu).1; omega : u ≠ 0)).2
          simpa only [hstep] using hunext
        have hu' := Finset.mem_Icc.mpr
          ⟨show ⌊Real.exp (-(ResidueLevels.scale S : ℝ) / 10000) *
              cutoff DM η S j⌋₊ + 1 ≤ u by omega, (Finset.mem_Icc.mp hu).2⟩
        simpa only [hrho, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using hcount u hu' hnot
      · exact ⟨∅, fun _ hh => (hlarge hh).elim⟩
    · exact ⟨∅, fun h _ => (hj h).elim⟩
  choose E hE using hlocal
  exact ⟨E, hE⟩


theorem reindexed_boolean_residue_count {m : ℕ}
    (t : (Fin m → Bool) → ℕ) (ρ : ℝ) (u : ℕ)
    (h : ρ / 2 * (2 : ℝ) ^ m ≤
      ((Finset.univ.filter (fun a : Fin m → Bool =>
        Int.fract (-(t a : ℝ) / u) < ρ)).card : ℝ)) :
    ρ * ((residueIndices (Fin m → Bool)).card : ℝ) / 2 ≤
      (((residueIndices (Fin m → Bool)).filter (fun i =>
        Int.fract (-((residueEntry t i : ℕ) : ℝ) / u) < ρ)).card : ℝ) := by
  classical
  rw [card_filter_residueEntry t (fun n : ℕ => Int.fract (-(n : ℝ) / u) < ρ)]
  simp only [residueIndices_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  convert h using 1; ring

open RawDensityParameters GeometricDensity in



set_option maxRecDepth 8192 in
theorem eventually_raw_density_supply :
    ∀ᶠ S : ℝ in atTop, ∀ C : ℕ,
      Real.exp (4 * (DM + 2) * S) ≤ (C : ℝ) →
      (C : ℝ) ≤ Real.exp (2 * (4 * (DM + 2)) * S) →
      RawDensitySupply DM L c K r S C := by
  classical
  filter_upwards [eventually_common_residue_lists,
    eventually_geometric_high_residue_lists,
    eventually_common_geometric_random_fractional_residues (DM + 2)
      (by norm_num [DM]),
    eventually_residue_level_moment DM η r DM_gt_one eta_pos eta_le_half
      (by linarith [r_ge_two]),
    eventually_raw_density_supply_of_residue_data,
    eventually_ge_atTop (1 : ℝ)] with S hlists hhigh hrandom hmoment hconstruct hS
  intro C hClo hChi
  have hSpos : 0 < S := by linarith
  obtain ⟨hpoolsize, hpool, t₀, ht₀, hdenom⟩ := hlists
  obtain ⟨f, E₁, hmiddle, hterminal⟩ := hrandom (widePrimePool (S ^ 100))
    (fun q hq => (hpool q hq).1)
    (fun q hq => ⟨(hpool q hq).2.1.le, (hpool q hq).2.2⟩) hpoolsize
  obtain ⟨M, hMlo, hMhi, hbinary, hfixed, hsampled⟩ := hdenom f
  obtain ⟨E₀, hhighE⟩ := hhigh C hClo hChi t₀ ht₀ (fun I => (hfixed I).2.2)
  let t₁ : (Fin (ResidueLevels.scale S) → Bool) → ℕ :=
    fun a => sampledProduct (f 0) a
  let I : Finset ℕ := residueIndices (Fin (ResidueLevels.scale S) → Bool)
  have hI : I.Nonempty := residueIndices_nonempty_iff _ |>.mpr inferInstance
  have hIcard : (I.card : ℝ) = (2 : ℝ) ^ ResidueLevels.scale S := by
    simp [I]
  have hpos₀ : ∀ i ∈ I, 0 < residueEntry t₀ i :=
    (forall_residueEntry_iff t₀ (fun t : ℕ => 0 < t)).mpr (fun a => (hfixed a).2.1)
  have hpos₁ : ∀ i ∈ I, 0 < residueEntry t₁ i :=
    (forall_residueEntry_iff _ (fun t : ℕ => 0 < t)).mpr
      (fun a => (hsampled 0 a).2.1)
  have hdvd₀ : ∀ i ∈ I, residueEntry t₀ i ∣ M :=
    (forall_residueEntry_iff t₀ (fun t : ℕ => t ∣ M)).mpr (fun a => (hfixed a).1)
  have hdvd₁ : ∀ i ∈ I, residueEntry t₁ i ∣ M :=
    (forall_residueEntry_iff _ (fun t : ℕ => t ∣ M)).mpr
      (fun a => (hsampled 0 a).1)
  have hrho : Real.exp (-(ResidueLevels.scale S : ℝ) / 10000) = contraction η S := by
    unfold contraction η
    congr 1
    ring
  have herr : Real.exp (-(ResidueLevels.scale S : ℝ) / 1000) =
      Real.exp (-c * ResidueLevels.scale S) := by
    unfold c
    congr 1
    ring
  have hjmiddle (j : ℕ) (hj : j < depth DM η S)
      (hsmall : cutoff DM η S j ≤ Real.exp S) :
      j ∈ GeometricRandomRanges.middleTests (DM + 2) S := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hsmall⟩
  have hdata : NormalizedResidueData DM D₀ η c r S 2 C M := by
    apply residueData_of_two_lists I hI (residueEntry t₀)
      (residueEntry t₁) hpos₀ hpos₁ hdvd₀ hdvd₁ E₀ E₁
    · intro j hj hlarge u hu hnot hunext
      have hx := (hhighE j hj hlarge).2 u hu hnot hunext
      rw [hIcard]
      dsimp only [I]
      rw [card_filter_residueEntry t₀ (fun t : ℕ =>
        Int.fract (-((C * t : ℕ) : ℝ) / u) < contraction η S)]
      exact hx
    · intro j hj hsmall u hu hnot hunext
      have hu' : u ∈ GeometricRandomRanges.middleLevel (DM + 2) S j :=
        Finset.mem_filter.mpr ⟨hu, hunext⟩
      have hx := (hmiddle j (hjmiddle j hj hsmall)).2.2 u hu' hnot
      have hrho' : Real.exp (-(blockLength S : ℝ) / 10000) = contraction η S := hrho
      rw [hrho'] at hx
      have hx' : contraction η S / 2 * (2 : ℝ) ^ ResidueLevels.scale S ≤
          ((Finset.univ.filter (fun a : Fin (ResidueLevels.scale S) → Bool =>
            Int.fract (-(t₁ a : ℝ) / u) < contraction η S)).card : ℝ) := by
        dsimp only [t₁, blockLength, ResidueLevels.scale] at hx ⊢
        exact hx
      exact reindexed_boolean_residue_count t₁ (contraction η S) u hx'
    · intro j hj hlarge
      exact (hhighE j hj hlarge).1
    · intro j hj hsmall
      have hx := (hmiddle j (hjmiddle j hj hsmall)).2.1
      change ((E₁ j).card : ℝ) ≤ cutoff DM η S j *
        Real.exp (-(ResidueLevels.scale S : ℝ) / 1000) at hx
      simpa only [herr] using hx
    · intro j hj t ht htdvd
      apply hmoment C M
      · exact_mod_cast (Real.exp_pos _).trans_le hClo
      · exact_mod_cast (Real.exp_pos _).trans hMlo
      · simpa only [show 2 * (4 * (DM + 2)) * S = 8 * (DM + 2) * S by ring]
          using hChi
      · exact hMhi
      · exact hj
      · exact htdvd
    · intro u huhi hulo
      have huR : (0 : ℝ) < u := (Real.rpow_pos_of_pos hSpos D₀).trans hulo
      have hu : 0 < u := by exact_mod_cast huR
      have hu' : u ∈ GeometricRandomRanges.terminalRange S := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_Icc.mpr ⟨hu, Nat.le_floor huhi⟩, ?_⟩
        simpa only [D₀] using hulo
      obtain ⟨i, a, ha⟩ := hterminal u hu'
      refine ⟨sampledProduct (f i) a, (hsampled i a).2.1, (hsampled i a).1, ?_⟩
      apply (sampledRemainder_lt_iff_fract (f i) u hu a ((u : ℝ) ^ (-η))).mp
      have hpower : (u : ℝ) ^ (-η) * u = (u : ℝ) ^ (9999 / 10000 : ℝ) := by
        calc
          (u : ℝ) ^ (-η) * u = (u : ℝ) ^ (-η) * (u : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = (u : ℝ) ^ (-η + 1) := (Real.rpow_add huR _ _).symm
          _ = (u : ℝ) ^ (9999 / 10000 : ℝ) := by congr 1; norm_num [η]
      simpa only [hpower] using ha
  exact hconstruct C M hClo hMlo hMhi hbinary (hdata.toResidueData hSpos)



theorem exists_raw_density_supply :
    ∃ DM L c K r : ℝ, 1 < DM ∧ 0 < L ∧ 0 < c ∧ 0 ≤ K ∧
      2 ≤ r ∧ 8 * K ≤ r ∧
      ∀ᶠ S : ℝ in atTop, ∀ C : ℕ,
        Real.exp (4 * (DM + 2) * S) ≤ (C : ℝ) →
        (C : ℝ) ≤ Real.exp (2 * (4 * (DM + 2)) * S) →
        RawDensitySupply DM L c K r S C := by
  exact ⟨RawDensityParameters.DM, RawDensityParameters.L, RawDensityParameters.c,
    RawDensityParameters.K, RawDensityParameters.r, RawDensityParameters.DM_gt_one,
    RawDensityParameters.L_pos, RawDensityParameters.c_pos,
    RawDensityParameters.K_nonneg, RawDensityParameters.r_ge_two,
    RawDensityParameters.eight_K_le_r, eventually_raw_density_supply⟩

end Problem337

end

end OAI





namespace OAI

namespace Problem337

theorem counting_double_log_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k0 : ℕ,
  ∀ k : ℕ, k0 ≤ k →
    c * (k : ℝ) ≤ Real.log (Real.log (F k : ℝ)) ∧
    Real.log (Real.log (F k : ℝ)) ≤ C * (k : ℝ) := by
  apply counting_order_of_main_upper
  obtain ⟨DM, L, c, K, r, hDM, hL, hc, hK, hr, hKr, hsupply⟩ :=
    exists_raw_density_supply
  obtain ⟨c2, hc2, b0, hupper⟩ :=
    main_upper_of_raw_density_supply DM L c K r hDM hL hc hK hr hKr hsupply
  exact ⟨c2, hc2, Filter.eventually_atTop.2 ⟨b0, hupper⟩⟩

end Problem337

end OAI

open scoped BigOperators

theorem Conjectures.Erdos.P148 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let F (k : ℕ) := {a : Fin k → ℕ | StrictMono a ∧ (∀ i, 0 < a i) ∧
  (∑ i, (1 : ℚ)/a i) = 1}.ncard;
∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
  c*k ≤ Real.log (Real.log (F k)) ∧ Real.log (Real.log (F k)) ≤ C*k
) := by
  dsimp only
  have hF :
      (fun k : ℕ =>
        {a : Fin k → ℕ | StrictMono a ∧ (∀ i, 0 < a i) ∧
          (∑ i, (1 : ℚ) / a i) = 1}.ncard) =
      OAI.Problem337.F := by
    funext k
    unfold OAI.Problem337.F OAI.Problem337.OneExpansions
      OAI.Problem337.IsOneExpansion
    apply congrArg Set.ncard
    ext a
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hmono, hpos, hsum⟩
      exact ⟨fun i => Nat.succ_le_of_lt (hpos i), hmono, hsum⟩
    · rintro ⟨hone, hmono, hsum⟩
      exact ⟨hmono, fun i => lt_of_lt_of_le Nat.zero_lt_one (hone i), hsum⟩
  obtain ⟨c, C, hc, hC, k0, hbounds⟩ :=
    OAI.Problem337.counting_double_log_order
  refine ⟨c, hc, C, hC, ?_⟩
  refine Filter.Eventually.mono (Filter.eventually_ge_atTop k0) ?_
  intro k hk
  constructor
  · rw [congrFun hF k]
    exact (hbounds k hk).1
  · rw [congrFun hF k]
    exact (hbounds k hk).2
