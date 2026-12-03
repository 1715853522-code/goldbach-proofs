import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-
Refutation of L-erdos-p786 (distinct-factor equal-product density bound).
Adapted from WoshuaJolk/jig-verifier,
Submissions/Erdos786DistinctDensityRefuted/BadPrimes.lean
at commit fec530e32e3ad0a7d5f04b1a05955e2dd20fc33e.
Copyright 2026 The Conject Contributors.
Licensed under the Apache License, Version 2.0.
See also Erdos (1980), p. 114, reporting Ruzsa's negative result on distinct-factor density.
-/

open scoped BigOperators Topology
open Filter

namespace Erdos786Refute

def IsMulCardSet (A : Set ℕ) : Prop :=
  ∀ U V : Finset ℕ, (U : Set ℕ) ⊆ A → (V : Set ℕ) ⊆ A →
    U.prod id = V.prod id → U.card = V.card

def Good (A : Set ℕ) (p : ℕ) : Prop :=
  {x : ℕ | x ∈ A ∧ p * x ∈ A}.Infinite

def Bad (A : Set ℕ) (p : ℕ) : Prop := p.Prime ∧ ¬ Good A p

lemma realize_list (A : Set ℕ) (L : List ℕ)
    (hL : ∀ p ∈ L, p.Prime ∧ Good A p) (T : ℕ) :
    ∃ U V : Finset ℕ,
      (∀ u ∈ U, u ∈ A ∧ T < u) ∧
      (∀ v ∈ V, v ∈ A ∧ T < v) ∧
      U.card = V.card ∧ V.prod id = L.prod * U.prod id := by
  classical
  induction L with
  | nil => exact ⟨∅, ∅, by simp, by simp, by simp, by simp⟩
  | cons p L ih =>
    obtain ⟨U, V, hU, hV, hcard, hprod⟩ := ih (fun q hq => hL q (by simp [hq]))
    have hp := (hL p (by simp)).1
    obtain ⟨x, hxA, hx⟩ := (hL p (by simp)).2.exists_gt (T + U.sup id + V.sup id)
    have hxU : x ∉ U := by
      intro h
      have : x ≤ U.sup id := Finset.le_sup (f := id) h
      omega
    have hpxV : p * x ∉ V := by
      intro h
      have hv : p * x ≤ V.sup id := Finset.le_sup (f := id) h
      have : x ≤ p * x := Nat.le_mul_of_pos_left x hp.pos
      omega
    refine ⟨insert x U, insert (p * x) V, ?_, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ⟨hxA.1, by omega⟩
      · exact hU u hu
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ⟨hxA.2, lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left x hp.pos)⟩
      · exact hV v hv
    · simp [Finset.card_insert_of_notMem hxU, Finset.card_insert_of_notMem hpxV, hcard]
    · rw [Finset.prod_insert hpxV, Finset.prod_insert hxU, List.prod_cons, hprod]
      simp only [id_eq]
      ring

lemma bad_divisor (A : Set ℕ) (h0 : 0 ∉ A) (hA : IsMulCardSet A)
    {a : ℕ} (ha : a ∈ A) : ∃ p, Bad A p ∧ p ∣ a := by
  classical
  by_contra h
  push Not at h
  have ha0 : a ≠ 0 := by aesop
  have hg : ∀ p ∈ a.primeFactorsList, p.Prime ∧ Good A p := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    have hdvd := Nat.dvd_of_mem_primeFactorsList hp
    refine ⟨hprime, ?_⟩
    by_contra hb
    exact h p ⟨hprime, hb⟩ hdvd
  obtain ⟨U, V, hU, hV, hcard, hprod⟩ := realize_list A a.primeFactorsList hg a
  have haU : a ∉ U := by
    intro hm
    exact (lt_irrefl a) (hU a hm).2
  have hc := hA (insert a U) V (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact (hU x hx).1) (by
      intro x hx
      exact (hV x hx).1) (by
      rw [Finset.prod_insert haU, hprod, Nat.prod_primeFactorsList ha0]
      rfl)
  rw [Finset.card_insert_of_notMem haU, hcard] at hc
  omega

lemma three_sum_card_le (S : Finset ℕ) (F : ℕ → Finset ℕ) :
    3 * (∑ p ∈ S, (F p).card) ≤
      2 * (S.biUnion F).card + ∑ p ∈ S, ∑ q ∈ S, (F p ∩ F q).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hI : (F a ∩ S.biUnion F).card ≤ ∑ p ∈ S, (F a ∩ F p).card := by
      rw [Finset.inter_biUnion]
      exact Finset.card_biUnion_le
    have hU := Finset.card_union_add_card_inter (F a) (S.biUnion F)
    have hs : (∑ p ∈ S, (F p ∩ F a).card) = ∑ p ∈ S, (F a ∩ F p).card := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.inter_comm]
    simp only [Finset.sum_insert ha, Finset.biUnion_insert, Finset.inter_self,
      Finset.sum_add_distrib] at ⊢
    rw [hs]
    omega

noncomputable def elems (A : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun a => a ∈ A)

noncomputable def badPrimes (A : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter (Bad A)

noncomputable def count (A : Set ℕ) (N : ℕ) : ℕ := (elems A N).card

lemma mem_elems {A : Set ℕ} {N a : ℕ} : a ∈ elems A N ↔ 1 ≤ a ∧ a ≤ N ∧ a ∈ A := by
  classical
  simp only [elems, Finset.mem_filter, Finset.mem_Icc]
  tauto

lemma card_multiples_Icc (N p : ℕ) :
    ((Finset.Icc 1 N).filter fun a => p ∣ a).card = N / p := by
  classical
  rw [← Nat.card_multiples' N p]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  omega

lemma finite_bad_support_bound (A : Set ℕ) (h0 : 0 ∉ A) (hA : IsMulCardSet A) (N : ℕ) :
    (count A N : ℝ) ≤ N * ∑ p ∈ badPrimes A N, (1 / (p : ℝ)) := by
  classical
  let S := badPrimes A N
  let F := fun p => (Finset.Icc 1 N).filter fun a => p ∣ a
  have hsub : elems A N ⊆ S.biUnion F := by
    intro a ha
    obtain ⟨ha1, haN, haA⟩ := mem_elems.mp ha
    obtain ⟨p, hp, hd⟩ := bad_divisor A h0 hA haA
    apply Finset.mem_biUnion.mpr
    refine ⟨p, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have := Nat.le_of_dvd ha1 hd
        omega), hp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hd⟩
  have hb : count A N ≤ ∑ p ∈ S, N / p := by
    calc
      count A N ≤ (S.biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ S, (F p).card := Finset.card_biUnion_le
      _ = _ := by simp [F, card_multiples_Icc]
  calc
    (count A N : ℝ) ≤ ∑ p ∈ S, ((N / p : ℕ) : ℝ) := by exact_mod_cast hb
    _ ≤ ∑ p ∈ S, (N : ℝ) / p := Finset.sum_le_sum (fun _ _ => Nat.cast_div_le)
    _ = _ := by simp [S, Finset.mul_sum, div_eq_mul_inv]

lemma select_mass (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1 / 2)
    (hS : 1 / 2 ≤ ∑ p ∈ S, w p) :
    ∃ T ⊆ S, 1 / 2 ≤ ∑ p ∈ T, w p ∧ (∑ p ∈ T, w p) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS; linarith
  | @insert p S hp ih =>
    by_cases hs : 1 / 2 ≤ ∑ q ∈ S, w q
    · obtain ⟨T, hT, hTl, hTu⟩ := ih (fun q hq => hw q (Finset.mem_insert_of_mem hq)) hs
      exact ⟨T, hT.trans (Finset.subset_insert ..), hTl, hTu⟩
    · refine ⟨insert p S, Finset.Subset.refl _, hS, ?_⟩
      rw [Finset.sum_insert hp]
      have := (hw p (Finset.mem_insert_self p S)).2
      linarith

noncomputable def dilated (A : Set ℕ) (N p : ℕ) : Finset ℕ :=
  (elems A (N / p)).image (fun a => p * a)

lemma card_dilated (A : Set ℕ) (N p : ℕ) (hp : 0 < p) :
    (dilated A N p).card = count A (N / p) := by
  classical
  apply Finset.card_image_of_injective
  intro a b hab
  exact Nat.eq_of_mul_eq_mul_left hp hab

lemma dilated_subset {A : Set ℕ} {N p : ℕ} (hp : 0 < p) :
    dilated A N p ⊆ (Finset.Icc 1 N).filter (fun x => p ∣ x) := by
  classical
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ha1, haN, _⟩ := mem_elems.mp ha
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right p a⟩
  exact (Nat.mul_le_mul_left p haN).trans (Nat.mul_div_le N p)

lemma card_dilated_inter_le {A : Set ℕ} {N p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (dilated A N p ∩ dilated A N q).card ≤ N / (p * q) := by
  classical
  rw [← card_multiples_Icc N (p * q)]
  apply Finset.card_le_card
  intro x hx
  have hpx := Finset.mem_filter.mp (dilated_subset hp.pos (Finset.mem_inter.mp hx).1)
  have hqx := Finset.mem_filter.mp (dilated_subset hq.pos (Finset.mem_inter.mp hx).2)
  exact Finset.mem_filter.mpr ⟨hpx.1,
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).mpr hpq) hpx.2 hqx.2⟩

lemma bad_overlap_bound (A : Set ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Bad A p) :
    ∃ K : ℕ, ∀ p ∈ S, ∀ a ∈ A, p * a ∈ A → p * a ≤ K := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p S _ ih =>
    obtain ⟨K, hK⟩ := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    have hf : {x : ℕ | x ∈ A ∧ p * x ∈ A}.Finite :=
      Set.not_infinite.mp (hS p (Finset.mem_insert_self p S)).2
    obtain ⟨M, hM⟩ := hf.bddAbove
    refine ⟨max K (p * M), ?_⟩
    intro q hq a ha hqa
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact (Nat.mul_le_mul_left q (hM ⟨ha, hqa⟩)).trans (le_max_right ..)
    · exact (hK q hq a ha hqa).trans (le_max_left ..)

lemma count_union_bound (A : Set ℕ) (N K : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 0 < p)
    (hK : ∀ p ∈ S, ∀ a ∈ A, p * a ∈ A → p * a ≤ K) :
    count A N + (S.biUnion (dilated A N)).card ≤ N + K := by
  classical
  have hu : elems A N ∪ S.biUnion (dilated A N) ⊆ Finset.Icc 1 N := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_Icc.mpr ⟨(mem_elems.mp hx).1, (mem_elems.mp hx).2.1⟩
    · obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp (dilated_subset (hS p hp) hx)).1
  have hi : elems A N ∩ S.biUnion (dilated A N) ⊆ Finset.Icc 1 K := by
    intro x hx
    obtain ⟨hxA, hxU⟩ := Finset.mem_inter.mp hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hxU
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨(mem_elems.mp hxA).1,
      hK p hp a (mem_elems.mp ha).2.2 (mem_elems.mp hxA).2.2⟩
  have hu' : (elems A N ∪ S.biUnion (dilated A N)).card ≤ N := by
    simpa using Finset.card_le_card hu
  have hi' : (elems A N ∩ S.biUnion (dilated A N)).card ≤ K := by
    simpa using Finset.card_le_card hi
  have he := Finset.card_union_add_card_inter (elems A N) (S.biUnion (dilated A N))
  unfold count
  omega

lemma double_inter_bound (A : Set ℕ) (N : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∑ p ∈ S, ∑ q ∈ S, ((dilated A N p ∩ dilated A N q).card : ℝ)) ≤
      N * ((∑ p ∈ S, 1 / (p : ℝ)) + (∑ p ∈ S, 1 / (p : ℝ)) ^ 2) := by
  classical
  have hb : ∀ p ∈ S, ∀ q ∈ S,
      ((dilated A N p ∩ dilated A N q).card : ℝ) ≤
        (if p = q then (N : ℝ) / p else 0) + (N : ℝ) / (p * q) := by
    intro p hp q hq
    by_cases he : p = q
    · subst q
      rw [Finset.inter_self]; simp only [↓reduceIte]
      have hc : (dilated A N p).card ≤ N / p := by
        rw [← card_multiples_Icc]
        exact Finset.card_le_card (dilated_subset (hS p hp).pos)
      have hc' : ((dilated A N p).card : ℝ) ≤ (N : ℝ) / p := by
        calc
          _ ≤ ((N / p : ℕ) : ℝ) := by exact_mod_cast hc
          _ ≤ _ := Nat.cast_div_le
      exact hc'.trans (le_add_of_nonneg_right (by positivity))
    · simp only [he, ↓reduceIte, zero_add]
      have hc := card_dilated_inter_le (A := A) (N := N) (hS p hp) (hS q hq) he
      calc
        ((dilated A N p ∩ dilated A N q).card : ℝ) ≤ ((N / (p * q) : ℕ) : ℝ) := by exact_mod_cast hc
        _ ≤ (N : ℝ) / (p * q) := by simpa using (Nat.cast_div_le (m := N) (n := p * q) (α := ℝ))
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, ((if p = q then (N : ℝ) / p else 0) + (N : ℝ) / (p * q)) :=
      Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (hb p hp))
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp [Finset.mul_sum, pow_two, div_eq_mul_inv, mul_add, mul_comm]

lemma not_eventually_dense (A : Set ℕ) (h0 : 0 ∉ A) (hA : IsMulCardSet A)
    (N0 : ℕ) (hden : ∀ N ≥ N0, (7 / 8 : ℝ) * N ≤ count A N) : False := by
  classical
  let M := N0 + 1
  have hMpos : (0 : ℝ) < M := by dsimp [M]; positivity
  have hm := hden M (by dsimp [M]; omega)
  have hs := finite_bad_support_bound A h0 hA M
  have hmass : (1 / 2 : ℝ) ≤ ∑ p ∈ badPrimes A M, 1 / (p : ℝ) := by nlinarith
  have hbad : ∀ p ∈ badPrimes A M, Bad A p := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  obtain ⟨S, hsub, hSl, hSu⟩ := select_mass (badPrimes A M) (fun p => 1 / (p : ℝ))
    (by
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hbad p hp).1.two_le
      exact ⟨by positivity, (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by linarith)⟩)
    hmass
  have hS : ∀ p ∈ S, Bad A p := fun p hp => hbad p (hsub hp)
  obtain ⟨K, hK⟩ := bad_overlap_bound A S hS
  let L : ℕ := ∏ p ∈ S, p
  have hL : 0 < L := Finset.prod_pos (fun p hp => (hS p hp).1.pos)
  let T := N0 + 16 * K + 1
  let N := L * T
  have hT : T ≤ N := Nat.le_mul_of_pos_left T hL
  have hN : N0 ≤ N := by dsimp [T] at hT; omega
  have hNK : (16 : ℝ) * K < N := by
    have : 16 * K < N := by dsimp [T] at hT; omega
    exact_mod_cast this
  have hdiv : ∀ p ∈ S, p ∣ N ∧ N0 ≤ N / p := by
    intro p hp
    have hpL : p ∣ L := Finset.dvd_prod_of_mem id hp
    have hpl : p ≤ L := Nat.le_of_dvd hL hpL
    refine ⟨dvd_mul_of_dvd_left hpL T, ?_⟩
    have htdiv : T ≤ N / p := (Nat.le_div_iff_mul_le (hS p hp).1.pos).mpr (by
      dsimp [N]
      nlinarith)
    dsimp [T] at htdiv
    omega
  let lam : ℝ := ∑ p ∈ S, 1 / (p : ℝ)
  have hsum : (7 / 8 : ℝ) * N * lam ≤ ∑ p ∈ S, (count A (N / p) : ℝ) := by
    calc
      _ = ∑ p ∈ S, (7 / 8 : ℝ) * N / p := by
        dsimp [lam]
        simp [Finset.mul_sum, div_eq_mul_inv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        have hc := hden (N / p) (hdiv p hp).2
        rw [Nat.cast_div (hdiv p hp).1 (by exact_mod_cast (hS p hp).1.ne_zero)] at hc
        simpa only [mul_div_assoc] using hc
  have hthree := three_sum_card_le S (dilated A N)
  have hunion := count_union_bound A N K S (fun p hp => (hS p hp).1.pos) hK
  have hcards : (∑ p ∈ S, (dilated A N p).card) = ∑ p ∈ S, count A (N / p) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact card_dilated A N p (hS p hp).1.pos
  rw [hcards] at hthree
  have hfinite : 2 * count A N + 3 * (∑ p ∈ S, count A (N / p)) ≤
      2 * N + 2 * K + ∑ p ∈ S, ∑ q ∈ S, (dilated A N p ∩ dilated A N q).card := by omega
  have hreal : (2 : ℝ) * count A N + 3 * (∑ p ∈ S, (count A (N / p) : ℝ)) ≤
      2 * N + 2 * K + ∑ p ∈ S, ∑ q ∈ S, ((dilated A N p ∩ dilated A N q).card : ℝ) := by
    exact_mod_cast hfinite
  have hdouble := double_inter_bound A N S (fun p hp => (hS p hp).1)
  change _ ≤ (N : ℝ) * (lam + lam ^ 2) at hdouble
  have hmain : (7 / 4 : ℝ) * N + (21 / 8 : ℝ) * N * lam ≤ 2 * N + 2 * K + N * (lam + lam ^ 2) := by
    have hc := hden N hN
    nlinarith
  have hpoly : (5 / 16 : ℝ) ≤ 7 / 4 + 21 / 8 * lam - 2 - lam - lam ^ 2 := by
    have : 0 ≤ (lam - 1 / 2) * (9 / 8 - lam) := mul_nonneg (by dsimp [lam]; linarith)
      (by dsimp [lam]; linarith)
    nlinarith
  have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hscaled := mul_le_mul_of_nonneg_left hpoly hn0
  nlinarith

lemma count_eq_filter_card (A : Set ℕ) (n : ℕ) [DecidablePred (· ∈ A)] :
    ((Finset.Icc 1 n).filter (· ∈ A)).card = count A n := by
  unfold count
  congr 1
  ext a
  simp [mem_elems, and_assoc]

end Erdos786Refute

theorem Conjectures.Cuts.Refute50e2a36b99fdd75ccb600e1d : ¬ (
  open scoped Classical in
  letI := Classical.propDecidable;
  open Filter in
  open scoped Topology in
  let repeated (A : Set ℕ) := ∀ u v : List ℕ, (∀ a ∈ u, a ∈ A) → (∀ a ∈ v, a ∈ A) →
    u.prod = v.prod → u.length = v.length;
  let distinct (A : Set ℕ) := ∀ u v : Finset ℕ, (u : Set ℕ) ⊆ A → (v : Set ℕ) ⊆ A →
    u.prod id = v.prod id → u.card = v.card;
  let density (A : Set ℕ) (δ : ℝ) := Tendsto
    (fun n : ℕ => (((Finset.Icc 1 n).filter (· ∈ A)).card : ℝ)/n) atTop (𝓝 δ);
  let infiniteQuestion (P : Set ℕ → Prop) := ∀ ε > (0 : ℝ), ∃ (A : Set ℕ) (δ : ℝ),
    0 ∉ A ∧ 1-ε < δ ∧ density A δ ∧ P A;
  let finiteQuestion (P : Set ℕ → Prop) := ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∃ A ⊆ Finset.Icc 1 N, P (A : Set ℕ) ∧ (1-ε)*N ≤ A.card;
  (¬ infiniteQuestion repeated) ∧ (¬ finiteQuestion repeated) ∧ infiniteQuestion distinct ∧ finiteQuestion distinct
) := by
  letI := Classical.propDecidable
  intro h
  rcases h with ⟨_, _, hinf, _⟩
  obtain ⟨A, δ, h0, hd, hδ, hA⟩ := hinf (1 / 16 : ℝ) (by norm_num)
  have h78 : (7 / 8 : ℝ) < δ := by linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hδ).1 (7 / 8 : ℝ) h78)
  apply Erdos786Refute.not_eventually_dense A h0 hA (max N0 1)
  intro N hN
  have hN_ge_N0 : N0 ≤ N := le_trans (le_max_left N0 1) hN
  have hN_ge_1 : 1 ≤ N := le_trans (le_max_right N0 1) hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN_ge_1
  have hn := hN0 N hN_ge_N0
  rw [Erdos786Refute.count_eq_filter_card A N] at hn
  have hmul : (7 / 8 : ℝ) * N < Erdos786Refute.count A N := (lt_div_iff₀ hN_pos).mp hn
  linarith
